#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Peak memory, wall time and CPU time of provers and verifiers, each stage
in its own process.

Usage:
  python3 benchmarks/peak_mem.py run CASES.json --out DIR [--reps N]
      [--cpu C] [--par-cores K | --par-cpus LIST] [--cgroup auto|on|off]
      [--timeout S] [--stop-file PATH] [--var NAME=VALUE ...] [--repo DIR]
      [--commit SHA] [--only NAME,...]
  python3 benchmarks/peak_mem.py cgroup-check

The measured processes. A system (CASES.json's "systems") is a set of
command templates, one per stage:
  compile  builds the circuit and its per-circuit parameters and writes
           them to {artifacts} (run once per case and profile)
  prove    a fresh process: loads {artifacts}, builds the witness, commits
           and proves, writes the proof to {proof}
  verify   a fresh process: loads {artifacts} (and runs the verifier's own
           setup), reads {proof}, verifies; exit 0 accepts, exit 1 rejects
  inproc   optional: the prover with the compile in its own process (the
           same-process comparison)
so no measured prover or verifier shares a process with the compile, whose
high-water mark and retained allocator pages would otherwise count in it.
A system without a compile stage (a baseline that builds its circuit in its
prover) leaves "compile" out.

A template is a list of argument strings; each is formatted with the run's
variables: {build} and the other --var/"vars" entries, the case's fields
({exe}, ...), {profile}, {artifacts} (the case's compile directory), {proof}
(the proof's file), {threads} (single or multi). The argument "{args}"
expands to the case's "args" (a list, or a string split as by a shell). A
system's "threads_env" gives each threading mode's environment
(GordieHowe: GH_THREADS); its "phase_prefix" names the lines of the
child's own breakdown (GordieHowe: GH_SPLIT, lib/bench/bench_hook.h), whose
key=value numbers are recorded per run.

A case: {"name", "system", "profiles": [...], "threads": ["single",
"multi"], "env": {...}, "args": ..., plus any template field}. Profiles may
be strings or {"profile": ID, "label": L, "env": {...}} (e.g. a round
target through GH_ROUND_TARGET).

Measurement. Each process is forked by this driver, pinned before exec
(sched_setaffinity: single-threaded runs on --cpu, multi-threaded on the
--par-cores/--par-cpus set), and reaped with wait4, whose rusage is that
process's (and its reaped descendants') alone: ru_maxrss is its peak
resident set (the kernel's hiwater RSS, kB), ru_utime + ru_stime its CPU
time. Wall time is the parent's monotonic clock from fork to reap. With a
delegated cgroup v2 subtree (--cgroup on, or auto when available: the driver
re-executes itself in a `systemd-run --user --scope -p Delegate=yes` scope),
every process also runs in its own leaf cgroup and its memory.peak is
recorded: the cgroup's peak charge, which also counts page cache (the
artifacts it reads, the proof it writes) and kernel memory, so it is at
least the RSS figure. Every process runs under glibc's default malloc
(GLIBC_TUNABLES and MALLOC_* removed from its environment), with a timeout
(--timeout, killed with its process group).

Each (case, profile, threads) runs --reps rounds; a round runs prove, then
verify of that proof, then (when the system has one) inproc. One extra
verify of the last proof with one byte flipped must be rejected (exit 1);
its outcome is recorded as tamper_rejected.

Output in DIR: raw.jsonl (one record per process), summary.tsv (one row per
case, profile, threads and stage: host, commit, governor, cpus, reps, the
medians and every raw value), meta.json (host, kernel, CPU, governors,
method, cgroup status, load), logs/ (each process's output).
"""

import argparse
import datetime
import json
import os
import pathlib
import platform
import shlex
import shutil
import signal
import socket
import statistics
import subprocess
import sys
import threading
import time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import par_cores  # noqa: E402

CGROUP_ROOT = pathlib.Path("/sys/fs/cgroup")
REEXEC_MARK = "PEAK_MEM_IN_SCOPE"


# ------------------------------------------------------------- cgroups --

class Cgroups:
    """Per-process leaf cgroups under this process's own (delegated) cgroup,
    or off (with the reason)."""

    def __init__(self):
        self.base = None
        self.reason = "off"
        self.count = 0

    @staticmethod
    def own():
        for line in pathlib.Path("/proc/self/cgroup").read_text().splitlines():
            if line.startswith("0::"):
                return CGROUP_ROOT / line[3:].lstrip("/")
        return None

    def setup(self):
        """Moves this process into <own>/driver and enables the memory
        controller for sibling leaves. Returns whether it worked."""
        base = self.own()
        try:
            if base is None:
                raise OSError("no cgroup v2 hierarchy")
            if "memory" not in (base / "cgroup.controllers").read_text().split():
                raise OSError(f"memory controller not available in {base}")
            if not os.access(base / "cgroup.procs", os.W_OK):
                raise OSError(f"{base} is not delegated to this user")
            if base.name == "driver":
                base = base.parent
            else:
                (base / "driver").mkdir(exist_ok=True)
                (base / "driver" / "cgroup.procs").write_text(str(os.getpid()))
            (base / "cgroup.subtree_control").write_text("+memory")
            probe = base / "probe"
            probe.mkdir(exist_ok=True)
            ok = (probe / "memory.peak").exists()
            probe.rmdir()
            if not ok:
                raise OSError("memory.peak missing (kernel < 5.19)")
        except OSError as e:
            self.reason = f"unavailable: {e}"
            return False
        self.base = base
        self.reason = f"on: leaves under {base}"
        return True

    def leaf(self):
        if self.base is None:
            return None
        self.count += 1
        p = self.base / f"run-{os.getpid()}-{self.count}"
        p.mkdir()
        return p

    @staticmethod
    def peak_kb(leaf):
        try:
            return int((leaf / "memory.peak").read_text()) // 1024
        except (OSError, ValueError):
            return None

    @staticmethod
    def remove(leaf):
        for _ in range(50):
            try:
                leaf.rmdir()
                return
            except OSError:
                time.sleep(0.01)


def delegated():
    own = Cgroups.own()
    return own is not None and os.access(own / "cgroup.procs", os.W_OK)


def reexec_in_scope(argv):
    """Runs this driver again inside a delegated systemd user scope; returns
    its exit status, or None when no such scope can be made."""
    if shutil.which("systemd-run") is None:
        return None
    try:
        subprocess.run(["systemd-run", "--user", "--scope", "--quiet", "true"],
                       timeout=30, check=True, capture_output=True)
    except (OSError, subprocess.SubprocessError):
        return None
    env = dict(os.environ, **{REEXEC_MARK: "1"})
    cmd = ["systemd-run", "--user", "--scope", "--quiet", "-p", "Delegate=yes",
           sys.executable, os.path.abspath(__file__)] + argv
    return subprocess.call(cmd, env=env)


# --------------------------------------------------------- measurement --

def clean_env(extra):
    """The parent's environment under glibc's default malloc, plus EXTRA."""
    env = {k: v for k, v in os.environ.items()
           if k != "GLIBC_TUNABLES" and not k.startswith("MALLOC_")
           and k != REEXEC_MARK}
    env.update({k: str(v) for k, v in extra.items()})
    return env


def measure(argv, env, cpus, log, timeout, cgroups):
    """Runs ARGV in a fresh process and returns its record."""
    leaf = cgroups.leaf() if cgroups is not None else None
    log.parent.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()
    pid = os.fork()
    if pid == 0:
        try:
            os.setpgid(0, 0)
            if leaf is not None:
                (leaf / "cgroup.procs").write_text("0")
            if cpus:
                os.sched_setaffinity(0, cpus)
            fd = os.open(log, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
            os.dup2(fd, 1)
            os.dup2(fd, 2)
            os.execvpe(argv[0], argv, env)
        except BaseException as e:  # noqa: BLE001
            os.write(2, f"peak_mem: cannot start {argv[0]}: {e}\n".encode())
        os._exit(127)
    timed_out = threading.Event()

    def kill():
        timed_out.set()
        try:
            os.killpg(pid, signal.SIGKILL)
        except ProcessLookupError:
            pass

    timer = threading.Timer(timeout, kill)
    timer.start()
    _, status, ru = os.wait4(pid, 0)
    wall = time.monotonic() - t0
    timer.cancel()
    rec = {
        "argv": argv,
        "wall_s": wall,
        "user_s": ru.ru_utime,
        "sys_s": ru.ru_stime,
        "cpu_s": ru.ru_utime + ru.ru_stime,
        "maxrss_kb": ru.ru_maxrss,
        "minflt": ru.ru_minflt,
        "majflt": ru.ru_majflt,
        "exit": os.waitstatus_to_exitcode(status),
        "timed_out": timed_out.is_set(),
        "cgroup_peak_kb": None,
        "log": str(log),
    }
    if leaf is not None:
        rec["cgroup_peak_kb"] = Cgroups.peak_kb(leaf)
        Cgroups.remove(leaf)
    return rec


def phases(log, prefix):
    """The key=value numbers of the lines starting with PREFIX."""
    out = {}
    if not prefix:
        return out
    try:
        text = pathlib.Path(log).read_text(errors="replace")
    except OSError:
        return out
    for line in text.splitlines():
        if not line.startswith(prefix):
            continue
        for tok in line[len(prefix):].split():
            k, sep, v = tok.partition("=")
            if not sep:
                continue
            try:
                out[k] = float(v)
            except ValueError:
                out[k] = v
    return out


# ------------------------------------------------------------- driver --

def expand(template, vars_):
    out = []
    for a in template:
        if a == "{args}":
            args = vars_.get("args", [])
            out += shlex.split(args) if isinstance(args, str) else list(args)
        else:
            out.append(a.format(**vars_))
    return out


def governors(cpus):
    out = {}
    for c in sorted(set(cpus)):
        p = pathlib.Path(f"/sys/devices/system/cpu/cpu{c}/cpufreq/scaling_governor")
        try:
            out.setdefault(p.read_text().strip(), []).append(c)
        except OSError:
            out.setdefault("unknown", []).append(c)
    return {g: ",".join(map(str, cs)) for g, cs in out.items()}


def git_commit(repo):
    try:
        return subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"],
                              capture_output=True, text=True, timeout=30,
                              check=True).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        return "unknown"


def cpu_model():
    try:
        for line in pathlib.Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return platform.processor()


def profiles_of(case):
    out = []
    for p in case.get("profiles", [""]):
        if isinstance(p, str):
            p = {"profile": p}
        p = dict(p)
        p.setdefault("label", p["profile"])
        p.setdefault("env", {})
        out.append(p)
    return out


def flip_byte(src, dst):
    b = bytearray(pathlib.Path(src).read_bytes())
    if b:
        b[len(b) // 2] ^= 0x01
    pathlib.Path(dst).write_bytes(bytes(b))


def median(xs):
    xs = [x for x in xs if isinstance(x, (int, float))]
    return statistics.median(xs) if xs else None


SUMMARY_METRICS = ["maxrss_kb", "cgroup_peak_kb", "wall_s", "cpu_s", "user_s",
                   "sys_s"]


def run(args, spec):
    out = pathlib.Path(args.out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    cgroups = None
    cg_reason = "off (--cgroup off)"
    if args.cgroup != "off":
        cg = Cgroups()
        if cg.setup():
            cgroups = cg
        elif args.cgroup == "on":
            raise SystemExit(f"peak_mem: --cgroup on: {cg.reason}")
        cg_reason = cg.reason
    single = [args.cpu] if args.cpu is not None else []
    if args.par_cpus:
        multi = par_cores.cpus(args.par_cpus)
    elif args.par_cores:
        multi = par_cores.pick(args.cpu if args.cpu is not None else 0,
                               args.par_cores)
    else:
        multi = []
    vars_ = dict(spec.get("vars", {}))
    for kv in args.var:
        k, _, v = kv.partition("=")
        vars_[k] = v
    repo = pathlib.Path(args.repo or vars_.get("repo") or
                        pathlib.Path(__file__).resolve().parent.parent)
    commit = args.commit or git_commit(repo)
    host = socket.gethostname()
    gov = governors(single + multi)
    only = set(args.only.split(",")) if args.only else None
    meta = {
        "host": host,
        "date": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "kernel": platform.release(),
        "cpu": cpu_model(),
        "commit": commit,
        "repo": str(repo),
        "single_cpu": single,
        "multi_cpus": multi,
        "governors": gov,
        "reps": args.reps,
        "timeout_s": args.timeout,
        "method": "fork + sched_setaffinity + exec; wait4 rusage "
                  "(ru_maxrss, ru_utime + ru_stime); monotonic wall",
        "cgroup": cg_reason,
        "malloc": "glibc defaults (GLIBC_TUNABLES, MALLOC_* unset)",
        "loadavg_before": pathlib.Path("/proc/loadavg").read_text().strip(),
        "cases": spec,
    }
    raw = open(out / "raw.jsonl", "a")
    rows = []
    stopped = None

    def stop_requested():
        return args.stop_file and os.path.exists(args.stop_file)

    for case in spec["cases"]:
        if only is not None and case["name"] not in only:
            continue
        system = spec["systems"][case["system"]]
        for prof in profiles_of(case):
            label = f"{case['name']}.{prof['label']}"
            artifacts = out / "artifacts" / label
            base_vars = dict(vars_, **{k: v for k, v in case.items()
                                       if k not in ("env", "profiles",
                                                    "threads")})
            base_vars.update(profile=prof["profile"], artifacts=str(artifacts))
            env_case = dict(system.get("env", {}), **case.get("env", {}),
                            **prof["env"])
            results = {}

            def record(stage, threads, rep, rec):
                if stage == "tamper":
                    rec["tamper_rejected"] = rec["exit"] == 1
                rec.update(case=case["name"], profile=prof["label"],
                           profile_id=prof["profile"], threads=threads,
                           stage=stage, rep=rep, host=host, commit=commit)
                rec["phases"] = phases(rec["log"], system.get("phase_prefix"))
                raw.write(json.dumps(rec) + "\n")
                raw.flush()
                results.setdefault((threads, stage), []).append(rec)
                return rec

            if "compile" in system:
                if stop_requested():
                    stopped = f"stop file {args.stop_file} before {label}"
                    break
                shutil.rmtree(artifacts, ignore_errors=True)
                artifacts.mkdir(parents=True)
                th = "single"
                v = dict(base_vars, threads=th, proof="")
                env = clean_env(dict(env_case, **system.get(
                    "threads_env", {}).get(th, {})))
                rec = record("compile", th, 0, measure(
                    expand(system["compile"], v), env, single,
                    out / "logs" / f"{label}.compile.log", args.timeout,
                    cgroups))
                print(f"{label} compile exit={rec['exit']} "
                      f"maxrss={rec['maxrss_kb']} kB wall={rec['wall_s']:.2f}s",
                      flush=True)
                # A failed compile leaves nothing to prove; its row still
                # goes to the summary (and fails the run).
                compiled = rec["exit"] == 0
            else:
                compiled = True
            for th in case.get("threads", ["single"]) if compiled else []:
                cpus = single if th == "single" else multi
                env = clean_env(dict(env_case, **system.get(
                    "threads_env", {}).get(th, {})))
                proof = artifacts / f"proof.{th}"
                artifacts.mkdir(parents=True, exist_ok=True)
                v = dict(base_vars, threads=th, proof=str(proof))
                for r in range(args.reps):
                    if stop_requested():
                        stopped = f"stop file {args.stop_file} in {label}"
                        break
                    stages = ["prove", "verify"] + (
                        ["inproc"] if "inproc" in system and not args.no_inproc
                        else [])
                    for stage in stages:
                        vv = v if stage != "inproc" else dict(
                            v, proof=str(proof) + ".inproc")
                        rec = record(stage, th, r, measure(
                            expand(system[stage], vv), env, cpus,
                            out / "logs" / f"{label}.{th}.{stage}.{r}.log",
                            args.timeout, cgroups))
                        print(f"{label} {th} {stage} rep={r} exit={rec['exit']} "
                              f"maxrss={rec['maxrss_kb']} kB "
                              f"wall={rec['wall_s']:.2f}s", flush=True)
                        if stage == "prove" and rec["exit"] != 0:
                            break
                if stopped:
                    break
                # The tamper check: the last proof, one byte flipped.
                if "verify" in system and proof.exists():
                    bad = artifacts / f"proof.{th}.tampered"
                    flip_byte(proof, bad)
                    # The proof's statement, which GordieHowe's verifier reads
                    # beside it, unchanged.
                    st = pathlib.Path(f"{proof}.statement")
                    if st.exists():
                        shutil.copyfile(st, f"{bad}.statement")
                    rec = record("tamper", th, 0, measure(
                        expand(system["verify"], dict(v, proof=str(bad))), env,
                        cpus, out / "logs" / f"{label}.{th}.tamper.log",
                        args.timeout, cgroups))
                    print(f"{label} {th} tamper exit={rec['exit']} "
                          f"rejected={rec['tamper_rejected']}", flush=True)
            for (th, stage), recs in results.items():
                cpus = single if th == "single" else multi
                row = {
                    "host": host, "commit": commit[:12],
                    "governor": ";".join(f"{g}:{c}" for g, c in
                                         governors(cpus).items()) or "unknown",
                    "case": case["name"], "profile": prof["label"],
                    "threads": th, "cpus": ",".join(map(str, cpus)) or "any",
                    "stage": stage, "n": len(recs),
                    "exits": ",".join(str(r["exit"]) for r in recs),
                }
                for m in SUMMARY_METRICS:
                    vals = [r[m] for r in recs]
                    row[f"{m}_med"] = median(vals)
                    row[f"{m}_raw"] = ",".join(
                        "" if x is None else (f"{x:.4f}" if isinstance(x, float)
                                              else str(x)) for x in vals)
                keys = sorted({k for r in recs for k, x in r["phases"].items()
                               if isinstance(x, float)})
                row["phases_med"] = " ".join(
                    f"{k}={median([r['phases'].get(k) for r in recs]):g}"
                    for k in keys)
                rows.append(row)
            if stopped:
                break
        if stopped:
            break
    raw.close()
    meta["loadavg_after"] = pathlib.Path("/proc/loadavg").read_text().strip()
    meta["stopped"] = stopped
    (out / "meta.json").write_text(json.dumps(meta, indent=2) + "\n")
    write_summary(out / "summary.tsv", rows)
    bad = [r for r in rows if r["stage"] != "tamper"
           and any(e != "0" for e in r["exits"].split(","))]
    bad += [r for r in rows if r["stage"] == "tamper" and r["exits"] != "1"]
    return 1 if bad or stopped else 0


def write_summary(path, rows):
    cols = ["host", "commit", "governor", "case", "profile", "threads", "cpus",
            "stage", "n", "exits"]
    cols += [f"{m}_med" for m in SUMMARY_METRICS] + ["phases_med"]
    cols += [f"{m}_raw" for m in SUMMARY_METRICS]
    new = not path.exists()
    with open(path, "a") as f:
        if new:
            f.write("\t".join(cols) + "\n")
        for r in rows:
            f.write("\t".join("" if r.get(c) is None else
                              (f"{r[c]:.4f}" if isinstance(r[c], float)
                               else str(r[c])) for c in cols) + "\n")


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("cases")
    r.add_argument("--out", required=True)
    r.add_argument("--reps", type=int, default=3)
    r.add_argument("--cpu", type=int, default=None,
                   help="the single-threaded core (default: unpinned)")
    r.add_argument("--par-cores", type=int, default=0,
                   help="multi-threaded: K cores of one L3 group "
                        "(par_cores.py, after --cpu's)")
    r.add_argument("--par-cpus", default="", help="multi-threaded cpu list")
    r.add_argument("--cgroup", choices=["auto", "on", "off"], default="auto")
    r.add_argument("--timeout", type=float, default=1800)
    r.add_argument("--stop-file", default="",
                   help="stop before the next process when this file exists")
    r.add_argument("--var", action="append", default=[],
                   help="a template variable NAME=VALUE (overrides vars)")
    r.add_argument("--repo", default="")
    r.add_argument("--commit", default="")
    r.add_argument("--only", default="", help="case names, comma-separated")
    r.add_argument("--no-inproc", action="store_true",
                   help="skip the same-process comparison")
    sub.add_parser("cgroup-check")
    args = ap.parse_args(argv)
    want = args.cmd == "cgroup-check" or args.cgroup != "off"
    # A fresh scope holds this driver alone, as enabling the memory
    # controller for the leaves requires (no other process in the cgroup).
    if want and REEXEC_MARK not in os.environ:
        st = reexec_in_scope(argv)
        if st is not None:
            return st
    if args.cmd == "cgroup-check":
        cg = Cgroups()
        cg.setup()
        print(cg.reason)
        return 0
    spec = json.loads(pathlib.Path(args.cases).read_text())
    return run(args, spec)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
