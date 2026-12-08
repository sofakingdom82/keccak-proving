"""Replay the eight-alternative 49-channel reduction from an empty directory."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys

GENERATED = {'Data49.lean': '8956e44c22e44ad6c0261b8aa089f3cbcd5bc346b5cd6f14ae17e0ef617ee32e', 'Profiles49.lean': 'b298660846ed166eed9464416d100d4512ca9ca60a13ca019303e32998885323', 'Witnesses49.lean': '05ef58534279ba83959ee2209c7e3d8bcf0de500c35616558b580c31919e3588', 'Boxes49.lean': 'ec22ece0e0176747f5fd133703360f4aedd5c7c730e0f0e4ac20e20ca1d3ad42'}
MODULES = ['Boundary49', 'MirrorAt49', 'WeightedProfile49', 'AssignedReaders49', 'SmallCharges49', 'CensusCuts49', 'CertifyProfiles49', 'Data49', 'Boxes49', 'Witnesses49', 'Profiles49', 'ReaderCharges49', 'QuinticLift49', 'MiddleCharges49', 'FourFactorResidue', 'CleanSquareCut', 'FivePlaceShape', 'ExceptionalRows49', 'ProfileReduction49', 'Endpoint49']

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("width46", "width47", "width48", "width49", "build"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    paths = [getattr(args, name).resolve() for name in ("width49", "width48", "width47", "width46")]
    for path, module in zip(paths, ("OcticFourFields", "OriginalWidth48", "OriginalWidth47", "PackingFrontierApplications")):
        if not (path / (module + ".olean")).is_file():
            parser.error("Missing checked prerequisite " + module)
    lean = shutil.which("lean")
    if not lean or "version 4.36.0," not in subprocess.check_output([lean, "--version"], text=True):
        parser.error("Use Lean 4.36.0 and the pinned Mathlib environment")
    src = Path(__file__).resolve().parent
    build = args.build.resolve()
    build.mkdir(parents=True, exist_ok=False)
    with (build / "generation.log").open("w") as log:
        subprocess.run([sys.executable, "-I", str(src / "generate-census49.py")], cwd=build, stdout=log, check=True)
    for name, digest in GENERATED.items():
        if sha256((build / name).read_bytes()).hexdigest() != digest:
            raise ValueError("Unexpected generated source for " + name)
    paths = [build, *paths, *(Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    for name in MODULES:
        filename = name + ".lean"
        if filename not in GENERATED:
            shutil.copyfile(src / filename, build / filename)
        print("Checking", name, flush=True)
        subprocess.run([lean, "--threads=1", "--trust=0", "-DmaxHeartbeats=2000000",
                        "-o", name + ".olean", filename], cwd=build, env=env, check=True)

if __name__ == "__main__":
    main()
