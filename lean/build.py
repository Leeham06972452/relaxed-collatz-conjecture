"""Build the kernel proof in small batches, then audit its axioms.

The commands are ordinary Lake invocations. The only purpose of this
optional script is to keep multiple large branches from competing for RAM.
"""

import argparse
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PROOFS = ["Bands"] + [f"Plane{i}" for i in range(8)] + [f"Shorts{i}" for i in range(3)]


def run(*args, threads=None):
    env = os.environ.copy()
    if threads is not None:
        env["LEAN_NUM_THREADS"] = str(threads)
    print("+", *args, flush=True)
    subprocess.run(args, env=env, cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--batch",
        type=int,
        choices=[1, 2],
        default=1,
        help="Large branches to check concurrently. Default 1.",
    )
    parser.add_argument(
        "--replay",
        action="store_true",
        help="Also recheck the compiled declarations with leanchecker.",
    )
    args = parser.parse_args()
    if any(not (ROOT / "proofs" / f"{p}.bin").is_file() for p in PROOFS):
        run(sys.executable, "-B", "certificate.py")
    for i in range(1, len(PROOFS), args.batch):
        targets = ["RelaxedCollatz." + name for name in PROOFS[i : i + args.batch]]
        run("lake", "build", *targets)
    run("lake", "build")
    run("lake", "env", "lean", "-s65536", "Audit.lean")
    if args.replay:
        run("lake", "env", "leanchecker", "--verbose", "RelaxedCollatz", threads=2)


if __name__ == "__main__":
    main()
