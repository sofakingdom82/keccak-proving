"""Replay the degree-profile reduction for 60 binary channels at width 105 from an empty directory."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

MODULES = ['ShiftInvariant', 'EqualDegreeShifts', 'ShiftProfile', 'KernelComplement', 'DivisorIncidence', 'ComplementProfile', 'CubicCosets', 'FifthWitness', 'Profile60Tree', 'Profile60Rows0', 'Profile60Rows10', 'Profile60Rows11', 'Profile60Rows12', 'Profile60Rows14', 'Profile60Rows15', 'Profile60Rows16', 'Profile60Rows17', 'Profile60Rows19', 'Profile60Rows20', 'Profile60Rows21', 'Profile60Rows4', 'Profile60Rows5', 'Profile60Rows6', 'Profile60Rows7', 'Profile60Rows8', 'Profile60Rows9', 'Profile60Boxes0', 'Profile60Boxes1', 'Profile60Rows13', 'Profile60Rows2', 'Profile60Rows3', 'Profile60Boxes2', 'Profile60Rows18', 'Profile60Boxes3', 'Profile60Boxes4', 'Profile60Boxes5', 'Profile60Boxes6', 'Profile60Boxes7', 'Profile60Boxes8', 'Profile60Boxes9', 'Profile60Boxes10', 'Profile60Rows1', 'Profile60Boxes11', 'Profile60Boxes12', 'Profile60Boxes13', 'Profile60Boxes14', 'Profile60Boxes15', 'Profile60Boxes16', 'Profile60Boxes17', 'Profile60Boxes18', 'Profile60Boxes19', 'Profile60Boxes20', 'Profile60Boxes21', 'Profile60Boxes22', 'Profile60Boxes23', 'Profile60Boxes24', 'Profile60Boxes25', 'Profile60Boxes26', 'Profile60Boxes27', 'Profile60Boxes28', 'Profile60Boxes29', 'Profile60Boxes30', 'Profile60Boxes31', 'Profile60Boxes32', 'Profile60Boxes33', 'Profile60Necessary', 'Original60Reduction', 'FourKernels', 'MixedShifts', 'MixedShiftProfile', 'SaturatedSlots', 'FourProfiles60', 'SepticParameters60', 'TwoPlanesOutside', 'RationalPlaneFlags', 'TwoQuinticProfile60', 'ThreeProfiles60']

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("width46", "width47", "width48", "width49", "census", "planes", "exact", "planes50", "exact50", "planes51", "factors51", "exact51", "width112", "diagonal63", "width113", "frontier59", "build"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    paths = [getattr(args, name).resolve() for name in ("frontier59", "width113", "diagonal63", "width112", "exact51", "factors51", "planes51", "exact50", "planes50", "exact", "planes", "census", "width49", "width48", "width47", "width46")]
    for path, module in zip(paths, ("Original59", "Width113", "Frontier63", "Width112", "OriginalWidth51", "ThreeResidues51", "SmallResidues51", "OriginalWidth50", "PlaneCensus50", "OriginalWidth49", "PlaneCensus49", "Endpoint49", "OcticFourFields", "OriginalWidth48", "OriginalWidth47", "PackingFrontierApplications")):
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
