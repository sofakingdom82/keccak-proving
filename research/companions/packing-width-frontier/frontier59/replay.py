"""Replay the 104-coefficient lower bound for 59 binary channels from an empty directory."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

MODULES = ['AffineFlagCount', 'SepticFlagProfile', 'TwoCubicQuintics', 'TwoCubicProfile', 'FourthWitness', 'Grid59Definitions', 'Grid59Rows0', 'Grid59Rows1', 'Grid59Rows2', 'Grid59Rows3', 'Grid59Rows4', 'Grid59Rows5', 'Grid59Rows6', 'Grid59Rows7', 'Grid59Rows8', 'Grid59Rows9', 'Grid59Rows10', 'Grid59Slice0T0', 'Grid59Slice0T1', 'Grid59Slice0T2', 'Grid59Slice0T3', 'Grid59Slice0T4', 'Grid59Slice0T5', 'Grid59Part0', 'Grid59Slice1T0', 'Grid59Slice1T1', 'Grid59Slice1T2', 'Grid59Slice1T3', 'Grid59Slice1T4', 'Grid59Slice1T5', 'Grid59Part1', 'Grid59Slice2T0', 'Grid59Slice2T1', 'Grid59Slice2T2', 'Grid59Slice2T3', 'Grid59Slice2T4', 'Grid59Slice2T5', 'Grid59Part2', 'Grid59Slice3T0', 'Grid59Slice3T1', 'Grid59Slice3T2', 'Grid59Slice3T3', 'Grid59Slice3T4', 'Grid59Slice3T5', 'Grid59Part3', 'Grid59Slice4T0', 'Grid59Slice4T1', 'Grid59Slice4T2', 'Grid59Slice4T3', 'Grid59Slice4T4', 'Grid59Slice4T5', 'Grid59Part4', 'Grid59Slice5T0', 'Grid59Slice5T1', 'Grid59Slice5T2', 'Grid59Slice5T3', 'Grid59Slice5T4', 'Grid59Slice5T5', 'Grid59Part5', 'Frontier59', 'Original59']

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("width46", "width47", "width48", "width49", "census", "planes", "exact", "planes50", "exact50", "planes51", "factors51", "exact51", "width112", "diagonal63", "width113", "build"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    paths = [getattr(args, name).resolve() for name in ("width113", "diagonal63", "width112", "exact51", "factors51", "planes51", "exact50", "planes50", "exact", "planes", "census", "width49", "width48", "width47", "width46")]
    for path, module in zip(paths, ("Width113", "Frontier63", "Width112", "OriginalWidth51", "ThreeResidues51", "SmallResidues51", "OriginalWidth50", "PlaneCensus50", "OriginalWidth49", "PlaneCensus49", "Endpoint49", "OcticFourFields", "OriginalWidth48", "OriginalWidth47", "PackingFrontierApplications")):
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
