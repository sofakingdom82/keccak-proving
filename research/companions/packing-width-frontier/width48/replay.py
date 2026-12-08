"""Replay the 48-channel endpoint on the pinned width-46 and width-47 builds."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width46_build", type=Path)
    parser.add_argument("width47_build", type=Path)
    parser.add_argument("build", type=Path)
    args = parser.parse_args()
    prior = [args.width47_build.resolve(), args.width46_build.resolve()]
    for path, endpoint in zip(prior, ("OriginalWidth47", "PackingFrontierApplications")):
        if not (path / (endpoint + ".olean")).is_file():
            parser.error(f"Missing checked prerequisite {endpoint} in {path}")
    lean = shutil.which("lean")
    if not lean or "version 4.36.0," not in subprocess.check_output([lean, "--version"], text=True):
        parser.error("Use the pinned Lean 4.36.0 Mathlib environment")
    source = Path(__file__).resolve().parent
    build = args.build.resolve()
    build.mkdir(parents=True, exist_ok=False)
    paths = [build, *prior, *(Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    subprocess.run([sys.executable, "-I", str(source / "generate-census48.py")], cwd=build, check=True)

    checked = set()
    def check(module):
        if module in checked:
            return
        path = source / (module + ".lean")
        if module in {"Data48", "Witnesses48", "Boxes48", "Profiles48"}:
            path = build / (module + ".lean")
        if not path.is_file():
            if not any((p / (module + ".olean")).is_file() for p in prior):
                raise ValueError("Missing prerequisite " + module)
            return
        for dependency in re.findall(r"^import ([A-Za-z][A-Za-z0-9_.]*)$", path.read_text(), re.M):
            if dependency != "Init" and not dependency.startswith("Mathlib."):
                check(dependency)
        if path.parent != build:
            shutil.copyfile(path, build / path.name)
        print("Checking", module, flush=True)
        subprocess.run([lean, "--threads=1", "--trust=0", "-DmaxHeartbeats=2000000",
                        "-o", module + ".olean", module + ".lean"], cwd=build, env=env, check=True)
        checked.add(module)
    check("OriginalWidth48")

if __name__ == "__main__":
    main()
