"""Replay the exact 50-channel width theorem from an empty directory."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

MODULES = ['SquareFree50', 'ThreeLarge50', 'LargeSignatures50', 'DecicGroup', 'DecicGroupAnchor', 'GroupProjectionRank', 'DecicFourFields', 'DecicResidue', 'RemainingFields50', 'OddCaps50', 'IsolatedOdd50', 'FiveOddColumns50', 'OddGroupPrices50', 'QuadraticAxis50', 'FiveEvidence50', 'SexticPair50', 'SexticSingular50', 'SexticCapacity50', 'FiveResidues50', 'OriginalWidth50']

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("width46", "width47", "width48", "width49", "census", "planes", "exact", "planes50", "build"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    paths = [getattr(args, name).resolve() for name in ("planes50", "exact", "planes", "census", "width49", "width48", "width47", "width46")]
    for path, module in zip(paths, ("PlaneCensus50", "OriginalWidth49", "PlaneCensus49", "Endpoint49", "OcticFourFields", "OriginalWidth48", "OriginalWidth47", "PackingFrontierApplications")):
        if not (path / (module + ".olean")).is_file():
            parser.error("Missing checked prerequisite " + module)
    lean = shutil.which("lean")
    if not lean or "version 4.36.0," not in subprocess.check_output([lean, "--version"], text=True):
        parser.error("Use Lean 4.36.0 and the pinned Mathlib environment")
    src = Path(__file__).resolve().parent
    build = args.build.resolve()
    build.mkdir(parents=True, exist_ok=False)
    paths = [build, *paths, *(Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    for name in MODULES:
        filename = name + ".lean"
        shutil.copyfile(src / filename, build / filename)
        print("Checking", name, flush=True)
        subprocess.run([lean, "--threads=1", "--trust=0", "-DmaxHeartbeats=2000000",
                        "-o", name + ".olean", filename], cwd=build, env=env, check=True)

if __name__ == "__main__":
    main()
