#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""The non-Ligero round errors of a GordieHowe configuration, from its plan exports.

The plan export (GordieHoweCerts/Generated/<Lean name>/Plan.lean, lib/gordiehowe/plan_export.h) and
the realized program (Program.lean beside it, lib/gordiehowe/compiler/plan_program.h; plan_files
also reads the flat layout <Name>.lean and <Name>Program.lean) of a configuration hold every count
the Lean's round errors read. This module evaluates them with the Lean's formulas, exactly
(Fractions). Lean paths below are files of the Lean library.

Per domain d over the field K_d (|K_d| elements):
  commit    (B/(|K| - 1))^rho, rho the low-degree      Ligero/ListRadius.lean:448
            test's repetitions (ldtReps, 1 when
            absent)
  test      1/|K| (split masks), l/|K| (untested       GordieHowe/ProofSystem/Ligero/
            masks, l = listBound N (2k-2) a)           MaskRow/Layout.lean Masking.bounds
  column    ((A-1)_t + m_t)/(N)_t, m = 2k - 1 (split)
            or a = johnsonAgreement N (2k-2)
            (untested), plus the joint subfield         Numbers.proofError
            term (k-1)_t/(N)_t
  batches   the domain's batch errors, summed: per     ForkFigures.lean batchNum, mergedNum
            batch (r + D(w-1) + (D+1)r + 1)/|K| (r
            rounds, degree D, width w), (parts-1)/|K|
            when merged, and 2/|K| per round of its
            bit-index sumcheck (bitSumcheck, 4 rounds)
  gkr       each GKR round (gkr_errors below)          paper lem:gkr(1)
  combin.   |edges|/|K|, one per packing edge
(GordieHowe/ProofSystem/Program/*.lean of the Lean library.) Each of these is one round's error, checked
against the target on its own: no error is added to another's (thm:backend(2), FieldRoundsLe).
Per phase k (GordieHowe/Plan/Errors.lean:47-48, Realized.lean:364-372):
  phase_k   sum over the phase's challenges j of the source error degreeBound_j/|K_j| (source
            challenges only) and the realization error
            (sum over j's table groups of (N_g + T - 1) + sum over MACs keyed by j of chunks)
            / (|K_j| - tmax_j), tmax_j the table range the sampler avoids (0 for .full)
Per GKR circuit of a domain (paper lem:gkr(1); thm:backend(2) charges each challenge its error,
and each of these challenges is its own verifier message), with L the circuit's layers and m_j
the variables of wire layer j (layer 0 the output, layer L the input):
  initial point r^(0) in K^(m_0)          2 m_0/|K|
  (mu_j, beta_j), each layer j < L        2/|K|
  sumcheck round k of layer j             3/|K| for even k, 2/|K| for odd k (2 m_(j+1) rounds)
  input combination mu_in                 1/|K|
  summed: (2 m_0 + 2L + 5 sum_(j<L) m_(j+1) + 1)/|K|
With the single-hand sumcheck (the V2 parameters; lib/sumcheck/single_hand.h), per GKR circuit:
  layer 0's weights (outputs, assertions)  1/|K|
  alpha and the next layer's assertion     2/|K| (L - 1 points: alpha's one value and the
  weights, one point                       weights' one linear condition)
  sumcheck round, each of the m_(j+1)      2/|K| (degree 2)
  terminal challenge, each layer           2/(|K| - 1) (nonzero; two nonzero roots)
  input combination alpha                  1/|K|
  summed: (2L + 2 sum_(j<L) m_(j+1))/|K| + 2L/(|K| - 1)
and no round depends on m_0. The compiler charges a GKR round 3/|K| (compiled_domain.h's
own_rounds), which is at least 2/(|K| - 1).
With the product-free commitment (the V2 parameters): a batch of degree 2 ends in the linear
terminal (lib/gordiehowe/compiler/field_skip.h), one more challenge, nonzero, at 2/(|K| - 1); a
domain with squaring chains runs one Frobenius response (tree_zk.h's TreeRows::frobenius) at
1/|K|.
These are gkr_errors_single, batch_error's linear_terminal and frobenius_error below. case_errors
does not apply them: it reads a plan export, which the compiler does not write at the V2
parameters, and a published run relabelled at them keeps the published rounds. Without a plan
export, v2_rounds lists a V2 domain's rounds and their errors from its PQ_PARAMS record, which
carries the compiler's own list (the rounds it checks against the tableau's target); what it
cannot give, and the plan export does, is each phase's source and realization errors per
challenge (the record has each phase's sum in the domain's field), the challenges of a field no
domain hosts (the MAC between two odd domains), and the Fiat-Shamir points and hash queries
(k_q, D) of the compiled bound.
The plan export records L and wires = the sum over the layers of their input wires
(lib/gordiehowe/compiler/compiled_domain.h, report()), not each m_j or the output layer's m_0. So
m_(j+1) <= w = ceil(log2 max(wires, inputs)) (the Lean's Program.circuitWidth,
GordieHowe/Plan/Enforce.lean:290), and m_0 <= 40 = GKR_OUTPUT_VARS (the C++ verifier's
LayerProof::kMaxBindings, lib/sumcheck/circuit.h:112). Every GKR round is then charged at most
max(2 m_0, 3)/|K| = 80/|K|. The Lean bounds m_0 by w instead (Source.ShapeAtMost.outDim_le under
the trust's shape) and charges max(3, 2 gkrWidth)/|K| (Program.gkrRoundError), never more.

The Lean's kappa is the bound on every round error of the series-parallel composite
(the Lean library's GordieHowe/ProofSystem/Program/FieldFJ.lean fieldForkError_le): each phase is
charged its phaseError, and each domain's rounds their own terms (Program.FieldRoundsLe,
FieldDomain.lean): the commit round its commit error, each batch branch's rounds the domain's
batch errors summed (batchesError), each GKR round max(3, 2 gkrWidth)/|K| (gkrRoundError), the
join's combination rounds |edges|/|K|, Ligero's constraint challenge the test error and its
column query the column error with the joint subfield term. The "lean" charges of case_errors
are these.

The field profiles (lib/params/param_sets.h) are PROFILES below: a plan's configuration is
<config>-<profile> (plan_config), and the scripts that read a run (screen_run.py,
eval_params.py) take the run's profile by its id.
"""
import re

# The field profiles by id (lib/params/param_sets.h's AllProfiles): the per-round target in bits
# of the profile's GordieHowe domains (its kTargets.ligero_half / 2), the per-round target of
# the legacy baselines run beside it (kTargets.baseline_bits), and the model of its headline
# figure ("rom" or "qrom"), whether its proofs end with the seal (kFormat.seal), and the
# lengths its Merkle leaf salts may have, in digests (kFormat.leaf_salt_digests: two at the
# published sets; two at the V2 parameters by param_sets.h's kV2LeafSaltDigests, and one in
# the V2 runs recorded before 2026-11-14: the length is read from the run's hash record), and whether a domain's polynomial
# opening test may take the second batching (kFormat.second_batching; a run's PQ_PARAMS record
# says per domain whether it did, ligero.second_batch, and polynomial_rounds.py gives the rounds
# of either test). The V2 parameters hold their published siblings' targets: v2 the ROM
# parameters' (narrow), v2q the QROM parameters' (wide).
PROFILES = {
    "wide": {"target": 236, "baseline_target": 236, "model": "qrom", "seal": False,
             "leaf_salt_digests": (2,), "second_batching": False},
    "narrow": {"target": 113.5, "baseline_target": 108, "model": "rom", "seal": False,
               "leaf_salt_digests": (2,), "second_batching": False},
    "v2": {"target": 113.5, "baseline_target": 108, "model": "rom", "seal": True,
           "leaf_salt_digests": (1, 2), "second_batching": True},
    "v2q": {"target": 236, "baseline_target": 236, "model": "qrom", "seal": True,
            "leaf_salt_digests": (1, 2), "second_batching": True},
}

# The profiles whose domains run the single-hand GKR sumcheck and the product-free commitment
# (kFormat.single_hand, kFormat.product_free): the V2 parameters.
FRONT_END = {"v2": (True, True), "v2q": (True, True)}


def front_end(config):
    """(single_hand, product_free) of a plan's configuration, by its profile (FRONT_END): both
    False for a configuration that names no profile."""
    profile = config_profile(config) if config else None
    return FRONT_END.get(profile_base(profile), (False, False)) if profile else (False, False)


def profile_base(profile):
    """The profile of PROFILES that PROFILE is: itself, or for a variant <id>-<variant>
    (narrow-fp128, the RSA system's Fp128 arm) the profile <id>. Unknown profiles are an error."""
    if profile in PROFILES:
        return profile
    for base in sorted(PROFILES, key=len, reverse=True):
        if profile.startswith(base + "-"):
            return base
    raise SystemExit(f"unknown field profile {profile!r} (known: {', '.join(PROFILES)})")


def profile_spec(profile):
    """PROFILES' entry of PROFILE (a variant's is its base's)."""
    return PROFILES[profile_base(profile)]


def plan_config(config, profile):
    """The plan export's configuration name of CONFIG at PROFILE."""
    return f"{config}-{profile}"


def config_profile(cfg):
    """The profile a plan's configuration name ends with (<config>-<profile>, a variant
    included: rsa-...-narrow-fp128 gives narrow-fp128), none when it ends with no profile."""
    best = None
    for base in PROFILES:
        at = cfg.rfind("-" + base)
        while at >= 0:
            tail = cfg[at + 1:]
            if tail == base or tail.startswith(base + "-"):
                # The earliest match is the longest profile name.
                if best is None or len(tail) > len(best):
                    best = tail
            at = cfg.rfind("-" + base, 0, at)
    return best
from fractions import Fraction

# The bound on the output layer's variables m_0 (module docstring): LayerProof::kMaxBindings,
# lib/sumcheck/circuit.h:112.
# The plan export does not record m_0.
GKR_OUTPUT_VARS = 40


# ------------------------------------------------------------------ parsing --

def _field(block):
    m = re.search(r"field := \{ name := \"([^\"]+)\",\s*characteristic := (\d+),\s*degree := (\d+)",
                  block)
    if not m:
        raise ValueError("domain block without a field")
    return m.group(1), int(m.group(2)) ** int(m.group(3))


def parse_plan(text):
    """The plan export: its header, and per domain its field, tableau, packing edges, circuit and
    batches; the challenges' degree bounds by label."""
    head = {k: (re.search(rf'^\s*{k} := "([^"]*)"', text, re.M) or [None, None])[1]
            for k in ("config", "cppCommit", "runId", "digest", "hash")}
    starts = [m.start() for m in re.finditer(r'\{ name := "[A-Z]\w*",\n\s*field := \{', text)]
    end = re.search(r"^    requests := ", text, re.M)
    end = end.start() if end else len(text)
    doms = {}
    for i, s in enumerate(starts):
        blk = text[s:(starts[i + 1] if i + 1 < len(starts) else end)]
        name = re.match(r'\{ name := "(\w+)"', blk).group(1)
        fname, F = _field(blk)
        lig = re.search(r"ligero := \{(.*?)\}", blk, re.S).group(1)

        def g(key, src=lig):
            return int(re.search(rf"\b{key} := (\d+)", src).group(1))
        masking = re.search(r"masking := \.(\w+)", lig).group(1)
        pack = re.search(r"packing := \[(.*?)\],\n\s*(?:coords|circuits|params)", blk, re.S)
        circ = re.search(r'circuits := \[\{ name := "\w+", layers := (\d+), wires := (\d+)', blk)
        cl = re.search(r"circuits := \[(.*?)\]", blk, re.S)
        circs = [dict(name=c.group(1), layers=int(c.group(2)), wires=int(c.group(3)))
                 for c in re.finditer(r'\{ name := "(\w+)", layers := (\d+), wires := (\d+)',
                                      cl.group(1) if cl else "")]
        reps = re.search(r"\bldtReps := (\d+)", lig)
        inputs = re.search(r"^\s*inputs := (\d+),", blk, re.M)
        doms[name] = dict(name=name, field=fname, F=F, N=g("N"), k=g("k"), t=g("t"),
                          nrow=g("nrow"), masking=masking,
                          ldt_reps=int(reps.group(1)) if reps else 1,
                          edges=pack.group(1).count("child :=") if pack else 0,
                          circuit=(int(circ.group(1)), int(circ.group(2))) if circ else None,
                          circuits=circs,
                          inputs=int(inputs.group(1)) if inputs else 0)
    chal = re.search(r"^    challenges := \[(.*?)^    \w+ := ", text, re.S | re.M)
    degree = {}
    if chal:
        for c in re.finditer(r'label := "([^"]+)",.*?degreeBound := (\d+)', chal.group(1), re.S):
            degree[c.group(1)] = int(c.group(2))
    return dict(head=head, domains=doms, degree=degree)


def program_from_plan(text):
    """The realized program's counts rebuilt from the plan export alone, for a system whose
    program the exporter does not cover (the same dict as parse_program): fields and domains in
    the plan's domain order; one LogUp group per table, its needles the table's static and late
    needles; a challenge's excluded range tmax the largest table it samples around
    (field-minus-tables); the MACs' chunk counts (nch) keyed by their challenges; a challenge is
    a source challenge when no table and no MAC is keyed by it; the domains' batches; the
    domains' circuits, each with its domain's input count (the plan records the inputs per
    domain, so a domain with several circuits is refused); a batch on bits with its bit-index
    sumcheck (_plan_bit_phase).
    eval_params_test.py checks it against every program in formal/GordieHoweCerts/Generated."""
    plan = parse_plan(text)
    names = list(plan["domains"])
    fields = [plan["domains"][n]["F"] for n in names]
    chal = re.search(r"^    challenges := \[(.*?)(?:^    \w+ := |\Z)", text, re.S | re.M)
    challenges = []
    for c in re.finditer(r'label := "([^"]+)",\s*domain := "(\w+)",\s*phase := (\d+),'
                         r'\s*sampler := "([^"]+)"', chal.group(1) if chal else ""):
        challenges.append(dict(name=c.group(1), field=names.index(c.group(2)),
                               phase=int(c.group(3)), sampler=c.group(4), tmax=0, source=True))
    index = {c["name"]: j for j, c in enumerate(challenges)}
    tables = []
    tab = re.search(r"^    tables := \[(.*?)^    \w+ := ", text, re.S | re.M)
    for body in re.split(r'\{ domain := "', tab.group(1) if tab else "")[1:]:
        dom = body.split('"', 1)[0]

        def gi(key):
            return int(re.search(rf"\b{key} := (\d+)", body).group(1))
        j = index[re.search(r'challenge := "([^"]+)"', body).group(1)]
        tables.append(dict(name=re.search(r'name := "([^"]+)"', body).group(1),
                           domain=names.index(dom), size=gi("size"), alpha=j,
                           groups=[gi("staticNeedles") + gi("lateNeedles")]))
        challenges[j]["source"] = False
        if challenges[j]["sampler"] == "field-minus-tables":
            challenges[j]["tmax"] = max(challenges[j]["tmax"], gi("size"))
    macs = []
    mac = re.search(r"^    macs := \[(.*?)^    \w+ := ", text, re.S | re.M)
    for m in re.finditer(r"nch := (\d+),.*?challenge := \"([^\"]+)\"",
                         mac.group(1) if mac else "", re.S):
        j = index[m.group(2)]
        macs.append((j, int(m.group(1))))
        challenges[j]["source"] = False
    batches = []
    starts = [m.start() for m in re.finditer(r'\{ name := "[A-Z]\w*",\n\s*field := \{', text)]
    end = re.search(r"^    requests := ", text, re.M)
    end = end.start() if end else len(text)
    for i, st in enumerate(starts):
        blk = text[st:(starts[i + 1] if i + 1 < len(starts) else end)]
        bt = re.search(r"batches := \[(.*?)\],\n\s*streamPoints", blk, re.S)
        for b in re.finditer(r'\{ name := "([^"]+)",(\s*operandField := .*?)pads := \d+\b',
                             bt.group(1) if bt else "", re.S):
            def gb(key, body=b.group(2)):
                return int(re.search(rf"\b{key} := (\d+)", body).group(1))
            batches.append(dict(name=b.group(1), domain=i, degree=gb("degree"),
                                width=gb("width"), rounds=gb("rounds"),
                                instances=gb("instances"), merged=_merged(b.group(2)),
                                bit_phase=_plan_bit_phase(b.group(2))))
    circuits = []
    for i, n in enumerate(names):
        d = plan["domains"][n]
        if len(d["circuits"]) > 1:
            raise ValueError(f"domain {n}: {len(d['circuits'])} circuits; the plan records one "
                             "input count per domain")
        circuits += [dict(c, domain=i, inputCount=d["inputs"]) for c in d["circuits"]]
    phases = int(re.search(r"^    phases := (\d+)", text, re.M).group(1))
    return dict(phases=phases, fields=fields, domains=[(n, i) for i, n in enumerate(names)],
                tables=tables, challenges=challenges, batches=batches, macs=macs,
                circuits=circuits)


def _line(text, key):
    m = re.search(rf"^\s*(?:\{{ )?{key} := (.*)$", text, re.M)
    if not m:
        raise ValueError(f"program without {key}")
    return m.group(1)


def _items(line):
    """The top-level records of a one-line list, split at each '{ name := "'."""
    return [p for p in re.split(r'\{ name := "', line)[1:]]


def _merged(record):
    """A batch is merged when it has a merging challenge (Program.merged, `gamma.isSome`,
    GordieHowe/Plan/BatchRelation.lean); `gamma` defaults to `none` (Plan/IR.lean Batch)."""
    return re.search(r"\bgamma := (?:some )?\(?\d+", record) is not None


def _parts(record):
    """The batch's merged relations (`parts := [...]`, the Lean's Batch.parts), their count;
    None when the record has none."""
    m = re.search(r"\bparts := \[([^\]]*)\]", record)
    if not m:
        return None
    return len([x for x in m.group(1).split(",") if x.strip()])


def _bit_phase(record):
    """The batch's bit-index sumcheck rounds: 4 (the 4 bit-index variables of a GF(2^16) word)
    when the program's batch is on bits (`operands := .bits`, or `bitSumcheck := true` in an
    older export), else 0. The plan export does not record it (_plan_bit_phase)."""
    return 4 if re.search(r"\boperands := \.bits\b|\bbitSumcheck := true\b", record) else 0


def _plan_bit_phase(record):
    """A plan batch's bit-index sumcheck rounds, which the plan does not record: 4 for a batch
    on bits (`operandField := "bit"`), since the compiler runs it on every batch on bits by
    default (every export's program agrees), else 0."""
    return 4 if re.search(r'\boperandField := "bit"', record) else 0


def _circuits(text):
    """The program's GKR circuits (`circuits := [«c.X», ...]`), each from its `def «c.X» :
    Circuit`: its domain, inputCount, layers and wires, at the structure's defaults (inputCount
    1, layers 0, wires 0; Plan/IR.lean Circuit) where the export omits one."""
    lst = re.search(r"^    circuits := \[(.*?)\]", text, re.M | re.S)
    defs = {n: body for n, body in re.findall(
        r"^(?:noncomputable )?def «([^»]+)» : Circuit :=\n  (\{ name := .*)$", text, re.M)}
    out = []
    for n in re.findall(r"«([^»]+)»", lst.group(1) if lst else ""):
        body = defs[n]

        def g(key, default):
            m = re.search(rf"[{{,] {key} := (\d+)", body)
            return int(m.group(1)) if m else default
        out.append(dict(name=n, domain=g("domain", 0), inputCount=g("inputCount", 1),
                        layers=g("layers", 0), wires=g("wires", 0)))
    return out


def parse_program(text):
    """The realized program: fields, domains, tables (groups' needle counts), challenges
    (field, phase, sampler range, role), batches (with whether each is merged), the MACs' keys
    and chunk counts, and the GKR circuits' shapes (domain, inputCount, layers, wires)."""
    phases = int(re.search(r"\{ phases := (\d+),", text).group(1))
    fields = [int(c) ** int(d) for c, d in re.findall(
        r'\{ name := "[^"]+", characteristic := (\d+), degree := (\d+) \}', _line(text, "fields"))]
    domains = [(n, int(f)) for n, f in re.findall(r'\{ name := "(\w+)", field := (\d+)[ ,]',
                                                     _line(text, "domains"))]
    tables = []
    for it in _items(_line(text, "tables")):
        rows = re.search(r"rows := \.range (\d+)", it)
        groups = [sum(int(x) for x in re.findall(r"\(\d+, \d+, \d+, (\d+)\)", mem))
                  for mem in re.findall(r"members := \[([^\]]*)\]", it)]
        tables.append(dict(name=it.split('"', 1)[0],
                           domain=int(re.search(r"domain := (\d+)", it).group(1)),
                           size=int(rows.group(1)) if rows else 0,
                           alpha=int(re.search(r"alpha := (\d+)", it).group(1)),
                           groups=groups))
    challenges = []
    for it in _items(_line(text, "challenges")):
        tm = re.search(r"\.fieldMinusTables \(\.range (\d+)\)", it)
        challenges.append(dict(name=it.split('"', 1)[0],
                               field=int(re.search(r"field := (\d+)", it).group(1)),
                               phase=int(re.search(r"phase := (\d+)", it).group(1)),
                               tmax=int(tm.group(1)) if tm else 0,
                               source="role := .source" in it))
    batches = []
    for it in _items(_line(text, "batches")):
        def g(key):
            return int(re.search(rf"\b{key} := (\d+)", it).group(1))
        batches.append(dict(name=it.split('"', 1)[0], domain=g("domain"), degree=g("degree"),
                            width=g("width"), rounds=g("rounds"), instances=g("instances"),
                            merged=_merged(it), bit_phase=_bit_phase(it),
                            parts=_parts(it)))
    macs = [(int(k), int(c)) for k, c in
            re.findall(r"\.cross [^\n]*?key := (\d+),[^\n]*?chunks := (\d+)", text)]
    return dict(phases=phases, fields=fields, domains=domains, tables=tables,
                challenges=challenges, batches=batches, macs=macs, circuits=_circuits(text))


# ------------------------------------------------------------- the errors --

def phase_errors(prog, degree):
    """phase k (1-based) -> its error (Errors.lean:47-48): per challenge the source error
    degreeBound/|K| and the realization error (Realized.lean:364-372)."""
    out = {k: Fraction(0) for k in range(1, prog["phases"] + 1)}
    terms = {}
    for j, c in enumerate(prog["challenges"]):
        F = prog["fields"][c["field"]]
        e = Fraction(0)
        if c["source"]:
            if c["name"] not in degree:
                raise ValueError(f"source challenge {c['name']} has no degree bound in the plan")
            e += Fraction(degree[c["name"]], F)
        num = sum(n + t["size"] - 1 for t in prog["tables"] if t["alpha"] == j
                  for n in t["groups"])
        num += sum(ch for key, ch in prog["macs"] if key == j)
        if num:
            e += Fraction(num, F - c["tmax"])
        terms[c["name"]] = e
        out[c["phase"]] += e
    return out, terms


def batch_error(F, b, linear_terminal=False):
    """A batch's errors, summed (the Lean's batchNum and mergedNum,
    GordieHowe/ProofSystem/Program/ForkFigures.lean): (r + D(w-1) + (D+1)r + 1)/|K| (r rounds,
    degree D, width w), the merging challenge's (parts - 1)/|K| when merged, and with its
    bit-index sumcheck (bitSumcheck) 2/|K| for each of its rounds. With LINEAR_TERMINAL (the
    product-free commitment) a batch of degree 2 adds its terminal challenge's 2/(|K| - 1)."""
    r, w, D = b["rounds"], b["width"], b["degree"]
    num = r + D * (w - 1) + (D + 1) * r + 1 + 2 * b.get("bit_phase", 0)
    if b["merged"]:
        if b.get("parts") is None:
            raise ValueError(f"batch {b['name']}: merged, and its parts are not recorded")
        num += b["parts"] - 1
    e = Fraction(num, F)
    if linear_terminal and D == 2:
        e += Fraction(2, F - 1)
    return e


def gkr_width(layers, wires, inputs):
    """w = ceil(log2 max(wires, inputs)), the bound on every m_(j+1) (module docstring): a
    layer's input wires are at most wires, their sum over the layers."""
    if layers < 1:
        raise ValueError(f"a GKR circuit with {layers} layers")
    return max(1, (max(wires, inputs) - 1).bit_length())


def gkr_errors(F, layers, wires, inputs, m0=GKR_OUTPUT_VARS):
    """The GKR circuit's errors (paper lem:gkr(1), module docstring) at the plan's shape,
    exactly: each challenge kind's round error, their largest, and the sum over every challenge,
    at m_0 <= m0 and m_(j+1) <= w = gkr_width(layers, wires, inputs)."""
    w = gkr_width(layers, wires, inputs)
    if m0 > GKR_OUTPUT_VARS or w > GKR_OUTPUT_VARS:
        raise ValueError(f"a GKR circuit of width 2^{max(m0, w)}, above the verifier's 2^40")
    per = {"initial": Fraction(2 * m0, F), "layer": Fraction(2, F),
           "sumcheck_even": Fraction(3, F), "sumcheck_odd": Fraction(2, F),
           "input": Fraction(1, F)}
    return dict(per, round_max=max(per.values()),
                sum=Fraction(2 * m0 + 2 * layers + 5 * layers * w + 1, F),
                m0=m0, w=w, layers=layers)


def gkr_errors_single(F, layers, wires, inputs):
    """The single-hand GKR circuit's errors (module docstring) at the plan's shape, exactly: each
    challenge kind's round error, their largest, and the sum over every challenge, at
    m_(j+1) <= w = gkr_width(layers, wires, inputs)."""
    w = gkr_width(layers, wires, inputs)
    if w > GKR_OUTPUT_VARS:
        raise ValueError(f"a GKR circuit of width 2^{w}, above the verifier's 2^40")
    per = {"weights": Fraction(2, F), "sumcheck": Fraction(2, F),
           "terminal": Fraction(2, F - 1), "input": Fraction(1, F)}
    return dict(per, round_max=max(per.values()),
                sum=Fraction(2 * layers + 2 * layers * w, F) + Fraction(2 * layers, F - 1),
                w=w, layers=layers, rounds=layers * w)


def frobenius_error(F):
    """The Frobenius response's round error (module docstring): 1/|K|."""
    return Fraction(1, F)


def record_field(record):
    """|K| of a PQ_PARAMS record's domain: characteristic^degree of its protocol field id; for a
    field without one (the P-256 base field) the lower bound 2^(8 bytes - 1) on its size, which
    screen_run.py takes too (an error over it is an upper bound on the error over |K|)."""
    fd = record["half_params"]["field"]
    if fd.get("characteristic") is None:
        return 2 ** (8 * fd["bytes"] - 1)
    return fd["characteristic"] ** fd["degree"]


def round_error(r, F):
    """The error of one listed round R (front_end.own_rounds or opening_rounds) over the field of
    order F: (num/|K| + nonzero/(|K| - 1)) 2^-grind, exactly; grind (0 when absent) the w bits of
    the proof of work at the round's point (lib/random/transcript.h's grind)."""
    err = Fraction(r["num"], F) + Fraction(r["nonzero"], F - 1)
    return err / (1 << r.get("grind", 0))


def v2_rounds(record):
    """The rounds of one domain of a run at the V2 parameters, from its PQ_PARAMS record (the
    bench hook's half_params.front_end.own_rounds, which is compiled_domain.h's
    OwnRounds::rounds: what the compiler checks against the tableau's target), with their errors.

    Returns dict(F, rounds, opening, round_max, sum):
      rounds     name -> dict(count, error): COUNT rounds of error (num/|K| + nonzero/(|K| - 1))
                 2^-grind each, exactly (grind: the w bits a ground phase's round is ground by,
                 0 elsewhere). "batches" and "combinations" are sums charged as one round
                 (the Lean's batchesError and the join's |edges|/|K|); "gkr.weights", "gkr.point",
                 "gkr.round", "gkr.terminal", "gkr.alpha" are the single-hand sumcheck's challenge
                 points (gkr_errors_single's weights, sumcheck, terminal and input, layer 0's
                 weights and the last alpha at 1/|K|); "frobenius" is frobenius_error; "phase<k>"
                 the phase's challenges drawn in the domain's field
      opening    the opening test's rounds in bits, as the record prints them (batching,
                 constraint, column), None for one it does not print
      round_max  the largest error among ROUNDS
      sum        the sum of ROUNDS' errors over every round (count times error)
    A record without the object (a published profile's) is an error."""
    hp = record["half_params"]
    fe = hp.get("front_end")
    if fe is None:
        raise ValueError(f"the record of profile {record.get('profile')!r} has no front_end "
                         "object: not a run at the V2 parameters")
    F = record_field(record)
    rounds = {}
    seen = set()
    for r in fe["own_rounds"]:
        # A batch kind is listed once per numerator (compiled_domain.h's batch_rounds); its
        # later entries are keyed name#2, name#3, ...
        key = (r["name"], r["num"], r["nonzero"])
        if key in seen or (r["name"] in rounds and not r["name"].startswith("batch.")):
            raise ValueError(f"round {r['name']} listed twice")
        seen.add(key)
        if r["count"] < 1 or (r["num"] == 0 and r["nonzero"] == 0):
            raise ValueError(f"round {r['name']} with no count or no error")
        name, k = r["name"], 2
        while name in rounds:
            name, k = f"{r['name']}#{k}", k + 1
        rounds[name] = dict(count=r["count"], error=round_error(r, F))
    check_v2_shape(rounds, fe, hp.get("circuit") or {})
    lg = hp["ligero"]
    opening = {k: lg.get(k + "_bits") for k in ("batching", "constraint", "column")}
    return dict(F=F, rounds=rounds, opening=opening,
                round_max=max((r["error"] for r in rounds.values()), default=Fraction(0)),
                sum=sum((r["count"] * r["error"] for r in rounds.values()), Fraction(0)))


def v2_recompute(record):
    """The batches' and the phases' rounds of one V2 domain recomputed from the record's shape
    alone (half_params.front_end's batches and challenges; lib/bench/bench_hook.h), for
    comparison with the compiler's list (own_rounds).

    Per batch of degree D, skip width w, r zerocheck variables and p merged parts
    (lib/gordiehowe/compiler/field_skip.h, batch.h), each entry one challenge point:
      the point rho with gamma     (r + p - 1)/|K|; drawn by coordinates: gamma (p - 1)/|K| and r
                                   coordinates of 1/|K|
      the skip challenge           D (w - 1)/|K|
      r multilinear rounds         (D + 1)/|K|; D/|K| with the selector-free claim (the
                                   batch's selector_free)
      the linear terminal          2/(|K| - 1)
      the opening combination      1/|K|
      the bit phase's rounds       2/|K|
    Per phase, exactly: the sum over its challenges of num/(|K| - excluded), before the phase's
    grind.

    Returns dict(F, batches, phases, target):
      batches  (name, num, nonzero) -> count, entries of no error left out
      phases   phase -> dict(exact, plain): the exact error (a Fraction) and the challenges'
               numerators summed (one more for a challenge drawn outside a set, as the
               compiler lists it)
      target   the round target's numerator over |K| (0: none)
      goal     the round target as an exact number (front_end.round_target: half_bits, or
               num/den at the ladder's last rung), None in a record without it"""
    fe = record["half_params"].get("front_end")
    if fe is None or "batches" not in fe:
        raise ValueError("the record has no front_end.batches: not a run with the round "
                         "target's record")
    F = record_field(record)
    batches = {}

    def put(name, count, num, nonzero=0):
        if count and (num or nonzero):
            batches[(name, num, nonzero)] = batches.get((name, num, nonzero), 0) + count

    for b in fe["batches"]:
        D, w, r = b["degree"], b["width"], b["rounds"]
        merge = b["parts"] - 1 if b["parts"] > 1 else 0
        if b["coordinate_points"]:
            put("batch.gamma", 1, merge)
            put("batch.coordinate", r, 1)
        else:
            put("batch.point", 1, r + merge)
        put("batch.skip", 1, D * (w - 1))
        put("batch.round", r, D if b.get("selector_free") else D + 1)
        if b["linear_terminal"]:
            put("batch.terminal", 1, 0, 2)
        put("batch.opening", 1, 1)
        put("batch.bit", b["bit_phase"], 2)
    phases = {}
    for c in fe["challenges"]:
        ph = phases.setdefault(c["phase"], dict(exact=Fraction(0), plain=0))
        if c["excluded"] >= F:
            raise ValueError(f"challenge {c['label']}: excluded set out of range")
        ph["exact"] += Fraction(c["num"], F - c["excluded"])
        # A challenge drawn outside a set is listed n + 1 over |K| for n/(|K| - |U|).
        ph["plain"] += c["num"] + (1 if c["excluded"] else 0)
    return dict(F=F, batches=batches, phases=phases, target=fe.get("round_target_num", 0),
                goal=fe.get("round_target"))


def meets_round_target(error, goal):
    """Whether a round's error (a Fraction) is at most the target GOAL (front_end.round_target),
    exactly: at the last rung num/den, error <= num/den; at a half-bit rung 2^-(half_bits/2),
    error^2 2^half_bits <= 1."""
    if goal["num"]:
        return error <= Fraction(goal["num"], int(goal["den"]))
    return error * error * (1 << goal["half_bits"]) <= 1


def v2_opening_recompute(record):
    """The evaluation test's rounds between the batching and the column round of one V2 domain,
    recomputed from the tableau in the record (half_params.ligero's k, t, s, N, A;
    lib/gordiehowe/compiler/ligero_choice.h, lib/ligero/ligero_param.h), for comparison with the
    compiler's list (front_end.opening_rounds). None when the record's opening test is not the
    evaluation test.

    The cube is the kappa = k - t witness positions, nu = ceil(log2 kappa) sumcheck rounds:
      ligero.eval.beta     beta with alphal, one message      2/|K|
      ligero.eval.rho      rho                                 1/|K|
      ligero.eval.round1   the first round                     2/(|K| - 1) when kappa is no power
                                                               of two (its challenge is drawn
                                                               from K without 1), else 2/|K|
      ligero.eval.round    each of the other nu - 1 rounds     2/|K|
    The layout admits a cube that is a power of two or at least 2^(nu - 1) + 2 positions, with
    t <= k - 2, and the cutoff is k + 2s + 1 <= N.

    Returns dict(cube, rounds, restricted, list): list the (name, count, num, nonzero) entries in
    the protocol's order. A tableau the layout refuses is a ValueError."""
    lig = record["half_params"]["ligero"]
    if not lig.get("evaluation_test"):
        return None
    k, t, s, N = lig["k"], lig["t"], lig["s"], lig["N"]
    cube = k - t
    if cube < 2:
        raise ValueError(f"evaluation test: a cube of {cube} positions")
    nu = (cube - 1).bit_length()
    pow2 = cube == 1 << nu
    if not pow2 and cube < (1 << (nu - 1)) + 2:
        raise ValueError(f"evaluation test: the cube {cube} is one more than a power of two")
    if lig["A"] != k + 2 * s + 1 or lig["A"] > N:
        raise ValueError(f"evaluation test: the cutoff {lig['A']} is not k + 2s + 1 <= N")
    out = [("ligero.eval.beta", 1, 2, 0), ("ligero.eval.rho", 1, 1, 0),
           ("ligero.eval.round1", 1, 2, 0) if pow2 else ("ligero.eval.round1", 1, 0, 2)]
    if nu > 1:
        out.append(("ligero.eval.round", nu - 1, 2, 0))
    return dict(cube=cube, rounds=nu, restricted=not pow2, list=out)


def check_v2_recompute(record):
    """v2_recompute against the compiler's list in the same record: the batch rounds entry for
    entry; each phase's listed numerator is its challenges' sum and bounds the exact error, and
    its grind is at most 16 bits (lib/random/transcript.h's kMaxGrindBits); under a round target
    every listed round is within it: its error (round_error) compared exactly with the target
    (meets_round_target), and the record's numerators over_field and over_nonzero are the
    largest that meet it over |K| and over |K| - 1; in a record without the exact target, by
    the numerator bound num + nonzero + 1, over 2^grind rounded up, against round_target_num. With the evaluation test, its rounds
    between the batching and the columns (v2_opening_recompute) are the compiler's
    (front_end.opening_rounds; the record's eval_rounds, eval_cube and eval_first_restricted),
    and each is within the round target the same way. Returns the largest listed numerator
    bound. A mismatch is a ValueError."""
    fe = record["half_params"]["front_end"]
    rc = v2_recompute(record)
    F = rc["F"]
    listed = {}
    for r in fe["own_rounds"]:
        if r["name"].startswith("batch."):
            listed[(r["name"], r["num"], r["nonzero"])] = r["count"]
    if listed != rc["batches"]:
        raise ValueError(f"batch rounds: listed {sorted(listed.items())}, recomputed "
                         f"{sorted(rc['batches'].items())}")
    nphases = 0
    for r in fe["own_rounds"]:
        if not r["name"].startswith("phase"):
            continue
        nphases += 1
        ph = rc["phases"].get(int(r["name"][5:]))
        if ph is None:
            raise ValueError(f"{r['name']}: no challenge of that phase in the record")
        want = ph["plain"]
        if r["num"] != want or r["nonzero"] != 0:
            raise ValueError(f"{r['name']}: listed {r['num']}, recomputed {want}")
        if not 0 <= r.get("grind", 0) <= 16:
            raise ValueError(f"{r['name']}: a grind of {r['grind']} bits")
        if ph["exact"] > Fraction(r["num"], F):
            raise ValueError(f"{r['name']}: the exact error exceeds the listed {r['num']}/|K|")
    if nphases != len(rc["phases"]):
        raise ValueError("the phases listed and the phases of the record's challenges differ")
    listed_rounds = list(fe["own_rounds"])
    opening = v2_opening_recompute(record)
    if opening is None:
        if fe.get("opening_rounds"):
            raise ValueError("opening rounds listed without the evaluation test")
    else:
        lig = record["half_params"]["ligero"]
        got = [(r["name"], r["count"], r["num"], r["nonzero"])
               for r in fe.get("opening_rounds", [])]
        if got != opening["list"]:
            raise ValueError(f"opening rounds: listed {got}, recomputed {opening['list']}")
        if (lig["eval_rounds"], lig["eval_cube"], lig["eval_first_restricted"]) != (
                opening["rounds"], opening["cube"], opening["restricted"]):
            raise ValueError("the evaluation test's rounds, cube or first challenge in the "
                             "record differ from the tableau's")
        listed_rounds += fe["opening_rounds"]
    worst = 0
    for r in listed_rounds:
        bound = r["num"] + (r["nonzero"] + 1 if r["nonzero"] else 0)
        if Fraction(r["num"], F) + Fraction(r["nonzero"], F - 1) > Fraction(bound, F):
            raise ValueError(f"{r['name']}: the numerator bound {bound} does not bound the error")
        # A ground round's bound over |K| is the bound over 2^grind, rounded up.
        g = 1 << r.get("grind", 0)
        worst = max(worst, -(-bound // g))
    goal = rc["goal"]
    if rc["target"] and goal is not None:
        for r in listed_rounds:
            if not meets_round_target(round_error(r, F), goal):
                raise ValueError(f"{r['name']}: ({r['num']}/|K| + {r['nonzero']}/(|K| - 1)) "
                                 f"2^-{r.get('grind', 0)} exceeds the round target")
        for key, order in (("over_field", F), ("over_nonzero", F - 1)):
            b = goal[key]
            if b < 2 ** 64 - 1 and (not meets_round_target(Fraction(b, order), goal) or
                                    meets_round_target(Fraction(b + 1, order), goal)):
                raise ValueError(f"round target: {key} = {b} is not the largest numerator within "
                                 "the target")
        if goal["over_field"] != rc["target"]:
            raise ValueError("round target: over_field and round_target_num differ")
    elif rc["target"] and worst > rc["target"]:
        raise ValueError(f"a round of numerator {worst} exceeds the round target {rc['target']}")
    return worst


def check_v2_shape(rounds, fe, circuit):
    """The listed rounds against the record's own shape: with the single-hand sumcheck over L
    layers, one weights point, L - 1 later points, L terminals at 2/(|K| - 1) and one last
    alpha; a Frobenius round exactly when the record says the response runs."""
    layers = circuit.get("layers", 0)
    if fe.get("single_hand") and layers > 0:
        want = {"gkr.weights": 1, "gkr.terminal": layers, "gkr.alpha": 1}
        if layers > 1:
            want["gkr.point"] = layers - 1
        for name, count in want.items():
            got = rounds.get(name, {}).get("count", 0)
            if got != count:
                raise ValueError(f"{name}: {got} rounds listed, the circuit's {layers} layers "
                                 f"give {count}")
    if ("frobenius" in rounds) != bool(fe.get("frobenius")):
        raise ValueError("the Frobenius round and the record's frobenius flag differ")


def report_rounds(report):
    """The same lists from a compile report (compiled_domain.h's "own rounds list:" lines, one
    per domain in domain order): per domain a list of dict(name, count, num, nonzero)."""
    out = []
    for line in report.splitlines():
        m = re.match(r"\s*own rounds list:(.*)", line)
        if not m:
            continue
        items = re.findall(r"(\S+) x(\d+) (\d+)\+(\d+)nz", m.group(1))
        out.append([dict(name=n, count=int(c), num=int(a), nonzero=int(z))
                    for n, c, a, z in items])
    return out


def domain_gkr(dom):
    """The domain's GKR errors (gkr_errors), None when it has no circuit."""
    if dom["circuit"] is None:
        return None
    layers, wires = dom["circuit"]
    return gkr_errors(dom["F"], layers, wires, dom.get("inputs", 0))


def domain_ip(prog, dom, d_index):
    """The domain's masked-IP errors, summed: its batches, GKR's errors summed (gkr_errors),
    its combinations."""
    F = dom["F"]
    parts = {f"batch.{b['name']}": batch_error(F, b)
             for b in prog["batches"] if b["domain"] == d_index}
    gkr = domain_gkr(dom)
    if gkr is not None:
        parts["gkr"] = gkr["sum"]
    if dom["edges"]:
        parts["combinations"] = Fraction(dom["edges"], F)
    return parts


def plan_mismatch(plan, records):
    """None when the plan's tableaus, masking and circuit shapes equal the run's PQ_PARAMS
    records (half -> record), else the first difference."""
    if set(plan["domains"]) != set(records):
        return f"plan domains {sorted(plan['domains'])}, run {sorted(records)}"
    for h, e in sorted(records.items()):
        d = plan["domains"][h]
        lg, ci = e["half_params"]["ligero"], e["half_params"].get("circuit") or {}
        circuit = (ci.get("layers"), ci.get("wires"))
        # A domain without a circuit: its record's shape is (0, 0), its plan's none.
        if circuit == (0, 0):
            circuit = (None, None)
        run = (lg["N"], lg["k"], lg["t"], lg["nrow"], lg.get("ldt_reps", 1)) + circuit
        got = (d["N"], d["k"], d["t"], d["nrow"], d["ldt_reps"]) + (d["circuit"] or (None, None))
        if run != got:
            return (f"domain {h}: run (N, k, t, nrow, ldt_reps, layers, wires) {run}, "
                    f"plan {got}")
        if lg.get("masking") is not None and \
                (lg["masking"] == "split") != (d["masking"] == "split"):
            return f"domain {h}: run masking {lg['masking']}, plan {d['masking']}"
    return None


def gkr_round_lean(prog, dom, d_index):
    """The Lean's charge of a GKR round of the domain (Program.gkrRoundError,
    GordieHowe/ProofSystem/Program/FieldClaim.lean): max(3, 2 gkrWidth)/|K|, gkrWidth the largest
    circuitWidth = clog2 max(wires, inputCount) of its circuits; None without a circuit."""
    circs = [c for c in prog["circuits"] if c["domain"] == d_index]
    if not circs:
        return None
    w = max((max(c["wires"], c["inputCount"]) - 1).bit_length()
            if max(c["wires"], c["inputCount"]) > 1 else 0 for c in circs)
    return Fraction(max(3, 2 * w), dom["F"])


def case_errors(plan, prog, ligero):
    """Every error of a configuration. ligero: domain name -> dict(F, masking ('split' or
    'untested'), commit, test, column, subfield), the Ligero errors at the run's A and B (column
    without the subfield term).

    Returns dict(rounds, lean, domains, phases, terms):
      rounds      every round, or sub-protocol whose errors are summed (a batch, a phase), with
                  its error; "<domain>.gkr" is the largest GKR round (gkr_errors' round_max); the
                  per-round maximum is their largest
      lean        the charges of kappa (module docstring), each challenge charged its own error
                  (Program.FieldRoundsLe): phases, and per domain its commit, its batches summed,
                  a GKR round max(3, 2 gkrWidth)/|K| (gkr_round_lean), its combinations, the
                  test, and the column with the joint subfield term
      domains     per domain its masked inner-product parts (ip: each batch, GKR's summed
                  errors, the combinations) and Ligero parts (cp: test, column, subfield), and
                  its gkr_errors where it has a circuit
    Every domain is a tree domain, with one combination per packing edge, at either masking."""
    names = [n for n, _ in prog["domains"]]
    rounds, lean, domains = {}, {}, {}
    for i, n in enumerate(names):
        if n not in plan["domains"] or n not in ligero:
            raise ValueError(f"domain {n} is not in the plan and the run")
        lg = ligero[n]
        dom = dict(plan["domains"][n], F=lg["F"], config=plan["head"]["config"])
        untested = lg["masking"] != "split"
        ip = domain_ip(prog, dom, i)
        cp = {"test": lg["test"], "column": lg["column"], "subfield": lg["subfield"]}
        domains[n] = dict(ip=ip, cp=cp, untested=untested)
        rounds[f"{n}.commit"] = lg["commit"]
        rounds[f"{n}.test"] = lg["test"]
        rounds[f"{n}.column"] = lg["column"] + lg["subfield"]
        for key, v in ip.items():
            rounds[f"{n}.{key}"] = v
        # Each GKR round is charged its own error: the largest is the initial point's.
        gkr = domain_gkr(dom)
        if gkr is not None:
            rounds[f"{n}.gkr"] = gkr["round_max"]
            domains[n]["gkr"] = gkr
        lean[f"{n}.commit"] = lg["commit"]
        batches = sum(v for key, v in ip.items() if key.startswith("batch."))
        if batches:
            lean[f"{n}.batches"] = batches
        g = gkr_round_lean(prog, dom, i)
        if g is not None:
            lean[f"{n}.gkr"] = g
        if "combinations" in ip:
            lean[f"{n}.combinations"] = ip["combinations"]
        lean[f"{n}.test"] = lg["test"]
        lean[f"{n}.column"] = lg["column"] + lg["subfield"]
    phases, terms = phase_errors(prog, plan["degree"])
    for ph, v in phases.items():
        rounds[f"phase{ph}"] = lean[f"phase{ph}"] = v
    return dict(rounds=rounds, lean=lean, domains=domains, phases=phases, terms=terms)


def worst(errors):
    """The largest error of a dict and its key."""
    key = max(errors, key=errors.__getitem__)
    return errors[key], key


def read_lean(path):
    """The text of a .lean or .lean.gz file."""
    import gzip
    return (gzip.decompress(path.read_bytes()).decode() if path.suffix == ".gz"
            else path.read_text())


def plan_files(plans_dir):
    """[(plan, program) paths] of every plan export (.lean or .lean.gz) in the directory or below
    it, sorted: GordieHoweCerts/Generated/<Lean name>/Plan.lean with Program.lean beside it, or
    the flat layout <Name>.lean with <Name>Program.lean beside it. A configuration's other
    generated modules (Data, Figures, Tableau, its certificates and proofs) are not plans: in the
    directory layout only Plan.lean is, and in the flat layout only a file whose
    <Name>Program.lean companion is beside it. The program need not exist in the directory
    layout."""
    from pathlib import Path
    plans_dir = Path(plans_dir)
    out = []
    for p in sorted([*plans_dir.rglob("*.lean"), *plans_dir.rglob("*.lean.gz")]):
        stem, ext = p.name.split(".", 1)
        if stem == "Plan":
            out.append((p, p.with_name("Program." + ext)))
        elif not stem.endswith("Program") and p.with_name(stem + "Program." + ext).exists():
            out.append((p, p.with_name(stem + "Program." + ext)))
    return out


def load_plans(plans_dir):
    """config -> [(plan, program, path)] for every plan export of plan_files, with its realized
    program, or the counts rebuilt from the plan where it has none (lean/ring-<R>/ holds the rings
    at other sizes; the file names carry no ring size), none when the directory is missing."""
    from pathlib import Path
    out = {}
    plans_dir = Path(plans_dir) if plans_dir is not None else None
    if plans_dir is None or not plans_dir.is_dir():
        return out
    read = read_lean
    for p, prog in plan_files(plans_dir):
        text = read(p)
        plan = parse_plan(text)
        name = str(p.relative_to(plans_dir))
        if prog.exists() and prog.stat().st_size > 0:
            program = parse_program(read(prog))
        else:
            # No realized program (the exporter does not cover the system): its counts from the
            # plan (program_from_plan).
            program = program_from_plan(text)
            name += " (plan only)"
        out.setdefault(plan["head"]["config"], []).append((plan, program, name))
    return out


def find_plan(plans, cfg, records):
    """The first plan of configuration CFG matching the records, as (plan, program, path), or a
    string saying why there is none."""
    if cfg not in plans:
        return f"no plan export for {cfg}"
    why = []
    for plan, prog, name in plans[cfg]:
        w = plan_mismatch(plan, records)
        if w is None:
            return plan, prog, name
        why.append(f"{name}: {w}")
    return "no plan matches the run: " + "; ".join(why)
