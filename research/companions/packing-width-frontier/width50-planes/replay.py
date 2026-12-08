"""Replay the 50-channel width-86 reduction from an empty directory."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

MODULES = ['ReaderProjectionBound', 'PrimitiveRelation', 'SupportedPlane50', 'LocalPlaneModel50', 'MarkedSeptic50', 'AssignedReaders50', 'Rows50', 'PlaneWords50', 'LocalMaskWitness50', 'OccupiedSites50', 'CleanPlaces50', 'ReaderCharges50', 'MarkedPlane50', 'SmallCharges50', 'MiddleCharges50', 'QuinticSlots50', 'PlaneOccupancy50', 'SmallPlane50', 'QuadraticPlane50', 'SepticReaderCRT', 'Boundary50', 'SaturatedSeptic50', 'SepticBlock50', 'MirrorAt50', 'CensusCuts50', 'CertifyProfiles50', 'Data50', 'Bounds50', 'Boxes50Part0', 'Boxes50Part1', 'Boxes50Part2', 'Boxes50Part3', 'Boxes50Part4', 'Boxes50Part5', 'Boxes50Part6', 'Boxes50Part7', 'Boxes50Part8', 'Boxes50Part9', 'Boxes50Part10', 'Boxes50Part11', 'Boxes50Part12', 'Boxes50Part13', 'Boxes50Part14', 'Boxes50Part15', 'Boxes50Part16', 'Boxes50Part17', 'Boxes50Part18', 'Boxes50Part19', 'Boxes50Part20', 'Boxes50Part21', 'Boxes50Part22', 'Boxes50Part23', 'Boxes50Part24', 'Boxes50Part25', 'Boxes50Part26', 'Boxes50Part27', 'Boxes50Part28', 'Boxes50Part29', 'Boxes50Part30', 'Boxes50Part31', 'Boxes50Part32', 'Boxes50', 'Witnesses50Part0', 'Witnesses50Part1', 'Witnesses50Part2', 'Witnesses50Part3', 'Witnesses50Part4', 'Witnesses50Part5', 'Witnesses50Part6', 'Witnesses50Part7', 'Witnesses50Part8', 'Witnesses50Part9', 'Witnesses50Part10', 'Witnesses50Part11', 'Witnesses50Part12', 'Witnesses50Part13', 'Witnesses50Part14', 'Witnesses50Part15', 'Witnesses50Part16', 'Witnesses50Part17', 'Witnesses50Part18', 'Witnesses50Part19', 'Witnesses50Part20', 'Witnesses50Part21', 'Witnesses50Part22', 'Witnesses50Part23', 'Witnesses50Part24', 'Witnesses50Part25', 'Witnesses50Part26', 'Witnesses50Part27', 'Witnesses50Part28', 'Witnesses50Part29', 'Witnesses50Part30', 'Witnesses50Part31', 'Witnesses50Part32', 'Witnesses50Part33', 'Witnesses50Part34', 'Witnesses50', 'Profiles50', 'WeightedProfile50', 'QuinticLift50', 'ProfileReduction50', 'ExceptionalRows50', 'Endpoint50', 'SeventhDegreeIncidence', 'SmallEndpoint50', 'Width50Plane5Part0', 'Width50Plane5Part1', 'Width50Plane5Part2', 'Width50Plane5Part3', 'Width50Plane5Part4', 'Width50Plane5Part5', 'Width50Plane5Part6', 'Width50Plane5Part7', 'Width50Plane6Part0', 'Width50Plane6Part1', 'Width50Plane6Part2', 'Width50Plane6Part3', 'Width50Plane6Part4', 'Width50Plane6Part5', 'Width50Plane6Part6', 'Width50Plane6Part7', 'PlaneCensus50']

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("width46", "width47", "width48", "width49", "census", "planes", "exact", "build"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    paths = [getattr(args, name).resolve() for name in ("exact", "planes", "census", "width49", "width48", "width47", "width46")]
    for path, module in zip(paths, ("OriginalWidth49", "PlaneCensus49", "Endpoint49", "OcticFourFields", "OriginalWidth48", "OriginalWidth47", "PackingFrontierApplications")):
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
