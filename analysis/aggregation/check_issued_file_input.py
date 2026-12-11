"""Exercise a block producer and a fresh verifier using the archived V2 wallet."""

from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def check(exe, fixture):
    args = [exe, "private-leaves", "--profile", "v2", "--leaf-only",
            "--rate-denominator", "8", "--omit-terminal-coordinate"]
    with TemporaryDirectory() as directory:
        work = Path(directory)
        wallet = work / "received wallet.proof"
        statements = work / "public.bin"
        packet = work / "block.bin"
        manifest = work / "received.txt"
        shutil.copyfile(fixture.with_suffix(".proof"), wallet)
        shutil.copyfile(fixture.with_suffix(".statement"), statements)
        manifest.write_bytes(b"received wallet.proof\r\n")

        def run(expected, *options):
            result = subprocess.run([*args, "--statements-in", statements, *options],
                                    capture_output=True, text=True)
            if result.returncode != expected:
                raise RuntimeError(f"{result.args}: expected {expected}, got {result.returncode}\n"
                                   f"{result.stdout}{result.stderr}")

        run(0, "--wallet-list", manifest, "--proof-out", packet)
        original = wallet.read_bytes()
        wallet.unlink()
        run(0, "--verify-in", packet)
        public = statements.read_bytes()
        statements.write_bytes(public[:-1] + bytes([public[-1] ^ 1]))
        run(1, "--verify-in", packet)
        wallet.write_bytes(original)
        run(1, "--wallet-list", manifest)
        statements.write_bytes(public)
        wallet.write_bytes(original[:-1] + bytes([original[-1] ^ 1]))
        run(1, "--wallet-list", manifest)
        run(2, "--wallet-list", manifest, "--lanes", "2")
        manifest.write_text("received wallet.proof\nreceived wallet.proof\n")
        run(2, "--wallet-list", manifest)

        # Two distinct issued statements expose incorrect ordering at both endpoints.
        second = fixture.with_name("signed-v2-lane1-issued")
        shutil.copyfile(second.with_suffix(".proof"), work / "second.proof")
        second_statement = second.with_suffix(".statement").read_bytes()
        wallet.write_bytes(original)
        manifest.write_text("received wallet.proof\nsecond.proof\n")
        statements.write_bytes(public + second_statement)
        run(0, "--wallet-list", manifest, "--proof-out", packet)
        run(0, "--verify-in", packet)
        statements.write_bytes(second_statement + public)
        run(1, "--wallet-list", manifest)
        run(1, "--verify-in", packet)


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve(), Path(sys.argv[2]))
