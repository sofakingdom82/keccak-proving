"""Replay the six exclusions for 49 channels at width 84 from an empty directory."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

MODULES = ['PlaneWords49', 'ManyBlockPlane', 'MarkedPlane49', 'BinaryPlaneBasis', 'HomogeneousWords', 'PlaceMaskModel', 'PlaneMaskCounts', 'LocalMaskWitness', 'OccupiedSites49', 'SmallPlaneProfiles49', 'Plane5Part0', 'Plane5Part1', 'Plane5Part2', 'Plane5Part3', 'Plane5Part4', 'Plane5Part5', 'Plane5Part6', 'Plane5Part7', 'Plane6Part0', 'Plane6Part1', 'Plane6Part2', 'Plane6Part3', 'Plane6Part4', 'Plane6Part5', 'Plane6Part6', 'Plane6Part7', 'PlaneCensus49']

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("width46", "width47", "width48", "width49", "census", "build"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    paths = [getattr(args, name).resolve() for name in ("census", "width49", "width48", "width47", "width46")]
    for path, module in zip(paths, ("Endpoint49", "OcticFourFields", "OriginalWidth48", "OriginalWidth47", "PackingFrontierApplications")):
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
