"""Replay the dense coefficient theorem offline inside pinned Mathlib with two directory arguments."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

# Name, upstream artifact, SHA-256. Compile the same direct dependencies as the artifact.
INPUTS = (
    ("ReaderPacking", "cubic-reader-packing-obstruction", "85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914"),
    ("CubicPackage", "cubic-reader-capacity-eleven", "f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299"),
    ("Width37MinimalArtifact", "exclude-37-width-59", "1c56d7b868f7e001f8fd5963aa1e4ced584cb857771ed4579edd42ec3eb205b1"),
    ("PinnedLower203", "sharp-five-to-three-packing-law", "e2a7f9c1b230a006ac601d76f5901eec63922819d3eb533fb61bf5ce04dda3a9"),
    ("PinnedUpper34", "linked-polynomial-packing-width-family", "0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50"),
    ("PinnedRound10", "keccak-f1600-and-circuit", "4977dc73308c7cfc0d8f4bc71ae59ba0841c5a0ac64d364b365c83858a3ade35"),
)
PROOF_HASH = "2a66b04fe7d09d06189b01441429ebbdfbc82b3b560c95fc94463e8bb4f243b9"

def main():
    if len(sys.argv) != 3:
        raise SystemExit("Usage: lake env python3 replay.py INPUTS FRESH_BUILD")
    inputs, build = (Path(p).resolve() for p in sys.argv[1:])
    lean = shutil.which("lean")
    if not lean or "version 4.36.0," not in subprocess.check_output([lean, "--version"], text=True):
        raise SystemExit("Use the project's pinned Lean 4.36.0 environment")
    proof = Path(__file__).resolve().with_name("proof.json")
    files = [(module, inputs / (slug + ".json"), sha) for module, slug, sha in INPUTS]
    files.append(("FullRoundSubmitted", proof, PROOF_HASH))
    modules = {}
    sources = []
    for module, path, digest in files:
        raw = path.read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError("Unexpected artifact digest for " + path.name)
        bundle = json.loads(raw)
        if bundle["version"] != 2:
            raise ValueError("Expected a version-two Lean source")
        imports = list(bundle["imports"]) + [modules[d["bundle_hash"]] for d in bundle["dependencies"]]
        ns = "B_" + digest
        source = "".join("import " + name + "\n" for name in imports)
        source += "namespace " + ns + "\n" + bundle["source"] + "\nend " + ns + "\n"
        if module == "FullRoundSubmitted":
            source += "#print axioms " + ns + "." + bundle["theorem"] + "\n"
        sources.append((module, source))
        modules[digest] = module
    build.mkdir(parents=True, exist_ok=False)
    paths = [str(build), *(str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
    for module, source in sources:
        filename = module + ".lean"
        (build / filename).write_text(source)
        print("Checking " + module, flush=True)
        subprocess.run([lean, "--threads=1", "--trust=0", "-DmaxHeartbeats=2000000", "-o",
                        module + ".olean", filename], cwd=build, env=env, check=True)

if __name__ == "__main__":
    main()
