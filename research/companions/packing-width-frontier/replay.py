"""Replay the binary packing frontier proof offline with Lean 4.36.0 and Mathlib.

Use Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Run from that
Mathlib checkout after building the imported modules and obtaining the six
public JSON files below. The first argument is their directory. The second is
a new build directory that will contain generated Lean modules and objects.

    lake env python3 /path/to/replay.py /path/to/input-json /path/to/build

The source locations appear in PackingWidth.lean and PackingWidth37.lean. Every input
is checked against its public artifact digest before any Lean code is used.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

BUNDLES = {
    "ReaderPacking": ("cubic-reader-packing-obstruction", "85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914"),
    "PriorLinked": ("linked-polynomial-packing-width-family", "0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50"),
    "SmallFamilyArtifact": ("projective-packing-width-family", "ded67fd8e5b0723c6e85f0fa4388b416edbe80d1ac0f524d2c9bef6201b4f8bb"),
    "Field93": ("binary-field-packing-odd-degree-obstruction", "b8be82b2c874352f514578e03c52ec7bc2234bd5538b94117ead6090604a537c"),
    "CubicPackage": ("cubic-reader-capacity-eleven", "f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299"),
    "PriorMixed": ("mixed-place-reader-bound", "8bdf1a1e9c53bbd56bc9eed46c68a6d4213457f5cda54fa42a13de9273cf1c65"),
}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("build", type=Path)
    parser.add_argument("--exact32", action="store_true",
                        help="Rebuild the first chapter and report the exact 32-channel theorem and its axioms")
    parser.add_argument("--original32", action="store_true",
                        help="Replay exact width 52 against the full original PR 7 artifact and its PolyRMFE definition")
    parser.add_argument("--original44", action="store_true",
                        help="Replay exact width 75 and the 64-channel interval using PR 7's original definition")
    parser.add_argument("--original45", action="store_true",
                        help="Replay exact width 77 at 45 channels and the resulting lower bound for all k ≥ 45")
    parser.add_argument("--original46", action="store_true",
                        help="Replay the 45-channel prerequisites, exact width 79 at 46 channels, and the bound for k ≥ 46")
    args = parser.parse_args()
    if args.original46:
        args.original45 = True
    if (args.original44 or args.original45) and (args.exact32 or args.original32):
        parser.error("The 44-, 45-, and 46-channel options require the full frontier replay")
    if args.original32:
        args.exact32 = True
    build = args.build.resolve()
    build.mkdir(parents=True, exist_ok=False)
    lean = shutil.which("lean")
    if not lean:
        parser.error("Run inside the pinned Mathlib environment")
    version = subprocess.check_output([lean, "--version"], text=True)
    if "version 4.36.0," not in version:
        parser.error("Lean 4.36.0 is required")
    paths = [str(build)] + [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
    bundles = {name: item for name, item in BUNDLES.items()
               if not args.exact32 or name != "SmallFamilyArtifact"}
    if args.original32 or args.original44 or args.original45:
        bundles["OriginalTrack"] = ("crt-rmfe-32-53", "cbb34f0ab1e7024cade702c487583cb3458c483557ddd3b88902a129bae06081")
    checked = {}
    for name, (slug, digest) in bundles.items():
        raw = (args.inputs / (slug + ".json")).read_bytes()
        if sha256(raw).hexdigest() != digest:
            raise ValueError("Unexpected digest for " + slug)
        checked[name] = json.loads(raw)

    def compile_module(name):
        print("Checking " + name, flush=True)
        subprocess.run([lean, "--threads=1", "--trust=0", "-DmaxHeartbeats=2000000",
                        "-o", name + ".olean", name + ".lean"], cwd=build, env=env, check=True)

    for name, (_, digest) in bundles.items():
        bundle = checked[name]
        imports = list(bundle["imports"])
        source = bundle["source"]
        namespace = "B_" + digest
        if name == "OriginalTrack":
            namespace = "OriginalTrack"
        elif name == "CubicPackage":
            imports.insert(0, "ReaderPacking")
        elif name == "SmallFamilyArtifact":
            imports.insert(0, "PriorLinked")
        elif name == "PriorMixed":
            # PR 102's unchanged geometric prefix proves RankFive.capacity.
            # The later arithmetic theorem uses two further bundles that none
            # of the geometric declarations or the present proof needs.
            end = "end RankFive"
            if source.count(end) != 1:
                raise ValueError("Unexpected PR 102 module layout")
            source = source[:source.index(end) + len(end)]
            namespace = "PriorMixed"
            imports[:0] = ["ReaderPacking", "PriorLinked"]
        lines = ["import " + module for module in dict.fromkeys(imports)]
        (build / (name + ".lean")).write_text(
            "\n".join(lines) + "\nnamespace " + namespace + "\n" + source + "\nend " + namespace + "\n"
        )
        compile_module(name)
    chapters = ("PackingWidth", "TrackWidth32") if args.exact32 else (
        "PackingWidth", "PackingWidth33", "PackingWidth37", "PackingWidth39", "PackingWidth40", "PackingWidth41",
        "PackingMixedFields", "PackingWidth42", "PackingResidues17", "PackingWidth43",
        "TrackWidth32", "PackingSquareFactors", "PackingFourFactors", "PackingCensus44", "PackingQuarticPlaces",
        "PackingProfileChecks44", "PackingCensusCases44", "PackingWidth44")
    if args.original32 or args.original44 or args.original45:
        chapters += ("UpstreamModelAudit",)
    if args.original44:
        chapters += ("OriginalWidth44",)
    for name in chapters:
        filename = name + ".lean"
        shutil.copyfile(Path(__file__).with_name(filename), build / filename)
        compile_module(name)
    def check_endpoint(size, foundations):
        generator = Path(__file__).resolve().with_name(f"generate-width-{size}.py")
        subprocess.run([sys.executable, "-I", str(generator)], cwd=build, check=True)
        generated = tuple(f"{stem}{size}" for stem in ("Data", "Witnesses", "Boxes", "Profiles"))
        for name in (*foundations, *generated, f"OriginalWidth{size}"):
            if name not in generated:
                filename = name + ".lean"
                shutil.copyfile(Path(__file__).with_name(filename), build / filename)
            compile_module(name)
    if args.original45:
        check_endpoint(45, ("QuadraticScalar", "QuadraticResidual", "EvenDegreeScalar",
                            "PackingCriticalFrames", "PackingOddFactors", "PackingWidth45Counts"))
    if args.original46:
        check_endpoint(46, ("PackingOddDegree23", "PackingProjectiveRelations", "PackingWidth46Counts"))
        application = "PackingFrontierApplications"
        filename = application + ".lean"
        shutil.copyfile(Path(__file__).with_name(filename), build / filename)
        compile_module(application)
    if args.exact32:
        (build / "Exact32Audit.lean").write_text(
            "import TrackWidth32\n#check TrackWidth32.exact32\n#print axioms TrackWidth32.exact32\n")
        compile_module("Exact32Audit")

if __name__ == "__main__":
    main()
