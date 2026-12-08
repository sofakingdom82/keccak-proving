"""Replay the 106-coefficient lower bound for 60 binary channels from an empty directory."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

MODULES = ['SepticWordCheck', 'SepticWordBridge', 'SepticWordRows0', 'SepticWordRows1', 'SepticWordRows2', 'SepticWordRows3', 'SepticWordRows4', 'SepticWordRows5', 'SepticWordRows6', 'SepticWordRows7', 'SepticWordCertificate', 'QuinticRationalFreedom', 'SepticWordExclusion', 'Frontier60', 'Original60']

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("width46", "width47", "width48", "width49", "census", "planes", "exact", "planes50", "exact50", "planes51", "factors51", "exact51", "width112", "diagonal63", "width113", "frontier59", "profile60", "build"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    paths = [getattr(args, name).resolve() for name in ("profile60", "frontier59", "width113", "diagonal63", "width112", "exact51", "factors51", "planes51", "exact50", "planes50", "exact", "planes", "census", "width49", "width48", "width47", "width46")]
    for path, module in zip(paths, ("ThreeProfiles60", "Original59", "Width113", "Frontier63", "Width112", "OriginalWidth51", "ThreeResidues51", "SmallResidues51", "OriginalWidth50", "PlaneCensus50", "OriginalWidth49", "PlaneCensus49", "Endpoint49", "OcticFourFields", "OriginalWidth48", "OriginalWidth47", "PackingFrontierApplications")):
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
