"""Replay the 47-channel endpoint in the completed --original46 build from the parent directory."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

SOURCES = (
    "FieldColumnSubsets", "FieldSubsetCoordinates", "SurjectiveFieldShare", "OneSharedOutput",
    "OneSharedLine", "HyperplaneFieldShare", "HyperplaneSupport", "QuadraticChannelCut",
    "QuadraticCriticalShare", "ThreeSepticGroups", "ThinDecoderGroups", "QuadraticThreeSeptics",
    "QuarticCriticalShare", "QuarticGroupBudget", "QuarticThreeSeptics", "ExceptionalSepticCofactor",
    "CriticalDegree23", "CriticalDegree25", "Boundary47", "AssignedReaders47", "MirrorAt47",
    "CensusCuts47", "CertifyProfiles47", "SmallCharges47", "ReaderCharges47", "WeightedProfile47",
    "QuinticLift47", "Data47", "Width47Classification", "Witnesses47", "Boxes47", "Profiles47",
    "ConditionalWidth47", "OriginalWidth47",
)
GENERATED = {"Data47", "Witnesses47", "Boxes47", "Profiles47"}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width46_build", type=Path)
    parser.add_argument("build", type=Path)
    args = parser.parse_args()
    prior, build = args.width46_build.resolve(), args.build.resolve()
    source = Path(__file__).resolve().parent
    if not (prior / "PackingFrontierApplications.olean").is_file():
        parser.error("First run ../replay.py --original46 with the pinned public inputs.")
    lean = shutil.which("lean")
    if not lean or "version 4.36.0," not in subprocess.check_output([lean, "--version"], text=True):
        parser.error("Run inside the pinned Lean 4.36.0 Mathlib environment.")
    paths = [str(build), str(prior), *(str(Path(p).resolve()) for p in
             os.environ.get("LEAN_PATH", "").split(os.pathsep) if p)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
    build.mkdir(parents=True, exist_ok=False)
    subprocess.run([sys.executable, "-I", str(source / "generate-width-47.py")], cwd=build, check=True)
    for module in SOURCES:
        if module not in GENERATED:
            shutil.copyfile(source / (module + ".lean"), build / (module + ".lean"))
        print("Checking " + module, flush=True)
        subprocess.run([lean, "--threads=1", "--trust=0", "-DmaxHeartbeats=2000000",
                        "-o", module + ".olean", module + ".lean"], env=env, cwd=build, check=True)

if __name__ == "__main__":
    main()
