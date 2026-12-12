"""Replay the statements, Lean proofs and finite tests. Python 3.10+, Lean 4.15.0."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile


PAPERS = {
    "projective-cubes": ("Statement", "CubeFree"),
    "radix-partitions": ("P6Statement", "PartitionMinima"),
}


def replay(name):
    paper = Path(__file__).resolve().parent / name
    source = paper / "lean"
    pin = (source / "lean-toolchain").read_text().strip().split(":v")[-1]
    statement, proof = PAPERS[name]
    print(f"Checking {name}", flush=True)
    with tempfile.TemporaryDirectory() as out:
        env = dict(os.environ, LEAN_PATH=out)
        version = subprocess.check_output(["lean", "--version"], cwd=source, env=env, text=True)
        if f"version {pin}," not in version:
            raise SystemExit(f"Expected Lean {pin}, got {version.strip()}")
        lean = ["lean", "--trust=0", "-DwarningAsError=true"]
        for args in [
            ["-R", "../audit", "-o", f"{out}/{statement}.olean", f"../audit/{statement}.lean"],
            ["-o", f"{out}/{proof}.olean", f"{proof}.lean"],
            ["../audit/Audit.lean"],
        ]:
            subprocess.run(lean + args, cwd=source, env=env, check=True)
    subprocess.run([sys.executable, "-B", "verify.py"], cwd=paper, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", nargs="?", choices=PAPERS)
    selected = parser.parse_args().paper
    for item in [selected] if selected else PAPERS:
        replay(item)
