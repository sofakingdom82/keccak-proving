"""Replay the uniform rate, four-endpoint reduction and octic-field bound."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width46_build", type=Path)
    parser.add_argument("width47_build", type=Path)
    parser.add_argument("width48_build", type=Path)
    parser.add_argument("build", type=Path)
    args = parser.parse_args()
    prior = [args.width48_build.resolve(), args.width47_build.resolve(), args.width46_build.resolve()]
    for path, name in zip(prior, ("OriginalWidth48", "OriginalWidth47", "PackingFrontierApplications")):
        if not (path / (name+".olean")).is_file():
            parser.error("Missing checked prerequisite " + name)
    lean = shutil.which("lean")
    if not lean or "version 4.36.0," not in subprocess.check_output([lean, "--version"], text=True):
        parser.error("Use the pinned Lean 4.36.0 Mathlib environment")
    source = Path(__file__).resolve().parent
    build = args.build.resolve()
    build.mkdir(parents=True, exist_ok=False)
    paths = [build, *prior, *(Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,paths)))
    for module in ("FrontierStep", "Width111Reduction", "OcticGroupAnchor", "OcticFourFields"):
        name = module + ".lean"
        shutil.copyfile(source / name, build / name)
        print("Checking", module, flush=True)
        subprocess.run([lean, "--threads=1", "--trust=0", "-DmaxHeartbeats=2000000",
                        "-o", module + ".olean", name], cwd=build, env=env, check=True)

if __name__ == "__main__":
    main()
