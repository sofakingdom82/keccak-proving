"""Replay the clean-residue reduction for 51 binary channels at width 88 from an empty directory."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

MODULES = ['AssignedReaders51', 'Rows51', 'OccupiedSites51', 'CleanPlaces51', 'ReaderCharges51', 'MarkedPlane51', 'QuinticSlots51', 'PlaneOccupancy51', 'FrontierPlane51', 'Width51Plane5Part0', 'Width51Plane5Part1', 'Width51Plane5Part2', 'Width51Plane5Part3', 'Width51Plane5Part4', 'Width51Plane5Part5', 'Width51Plane5Part6', 'Width51Plane5Part7', 'Width51Plane6Part0', 'Width51Plane6Part1', 'Width51Plane6Part2', 'Width51Plane6Part3', 'Width51Plane6Part4', 'Width51Plane6Part5', 'Width51Plane6Part6', 'Width51Plane6Part7', 'FinitePlanes51', 'PossiblePlanes51', 'ExactSite51', 'Boundary51', 'SaturatedSeptic51', 'SepticBlock51', 'EighthDegreeIncidence', 'SeventhDegree51', 'MirrorAt51', 'CensusCuts51', 'CertifyProfiles51', 'Data51', 'Bounds51', 'Boxes51Part0', 'Boxes51Part1', 'Boxes51Part2', 'Boxes51Part3', 'Boxes51Part4', 'Boxes51Part5', 'Boxes51Part6', 'Boxes51Part7', 'Boxes51Part8', 'Boxes51Part9', 'Boxes51Part10', 'Boxes51Part11', 'Boxes51Part12', 'Boxes51Part13', 'Boxes51Part14', 'Boxes51Part15', 'Boxes51Part16', 'Boxes51Part17', 'Boxes51Part18', 'Boxes51Part19', 'Boxes51Part20', 'Boxes51Part21', 'Boxes51Part22', 'Boxes51Part23', 'Boxes51Part24', 'Boxes51Part25', 'Boxes51Part26', 'Boxes51Part27', 'Boxes51Part28', 'Boxes51Part29', 'Boxes51Part30', 'Boxes51Part31', 'Boxes51Part32', 'Boxes51Part33', 'Boxes51Part34', 'Boxes51Part35', 'Boxes51Part36', 'Boxes51Part37', 'Boxes51Part38', 'Boxes51Part39', 'Boxes51Part40', 'Boxes51Part41', 'Boxes51', 'Witnesses51Part0', 'Witnesses51Part1', 'Witnesses51Part2', 'Witnesses51Part3', 'Witnesses51Part4', 'Witnesses51Part5', 'Witnesses51Part6', 'Witnesses51Part7', 'Witnesses51Part8', 'Witnesses51Part9', 'Witnesses51Part10', 'Witnesses51Part11', 'Witnesses51Part12', 'Witnesses51Part13', 'Witnesses51Part14', 'Witnesses51Part15', 'Witnesses51Part16', 'Witnesses51Part17', 'Witnesses51Part18', 'Witnesses51Part19', 'Witnesses51Part20', 'Witnesses51Part21', 'Witnesses51Part22', 'Witnesses51Part23', 'Witnesses51Part24', 'Witnesses51Part25', 'Witnesses51Part26', 'Witnesses51Part27', 'Witnesses51Part28', 'Witnesses51Part29', 'Witnesses51Part30', 'Witnesses51Part31', 'Witnesses51Part32', 'Witnesses51Part33', 'Witnesses51Part34', 'Witnesses51Part35', 'Witnesses51Part36', 'Witnesses51Part37', 'Witnesses51Part38', 'Witnesses51Part39', 'Witnesses51Part40', 'Witnesses51Part41', 'Witnesses51Part42', 'Witnesses51Part43', 'Witnesses51Part44', 'Witnesses51Part45', 'Witnesses51', 'Profiles51', 'SmallCharges51', 'MiddleCharges51', 'WeightedProfile51', 'QuinticLift51', 'ProfileReduction51', 'ExceptionalRows51', 'Endpoint51', 'LocalPlane51', 'PlaneResidues51', 'AvailableSites51', 'ResourceSites51', 'PlaneEndpoint51', 'SlotCases51Part26', 'SlotCases51Part13', 'SlotCases51Part7', 'SlotCases51Part2', 'SlotCases51Part1', 'SlotFilter51', 'ThreePlanes51', 'SepticWords51', 'CubicChecks51', 'SepticFrobenius51', 'SepticCapacity51', 'MarkedCubic51', 'SmallResidues51']

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("width46", "width47", "width48", "width49", "census", "planes", "exact", "planes50", "exact50", "build"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    paths = [getattr(args, name).resolve() for name in ("exact50", "planes50", "exact", "planes", "census", "width49", "width48", "width47", "width46")]
    for path, module in zip(paths, ("OriginalWidth50", "PlaneCensus50", "OriginalWidth49", "PlaneCensus49", "Endpoint49", "OcticFourFields", "OriginalWidth48", "OriginalWidth47", "PackingFrontierApplications")):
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
