"""Replay the degree-profile reduction for 61 channels at width 107 from an empty directory."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

MODULES = ['Profile61Tree', 'Profile61Rows0', 'Profile61Rows29', 'Profile61Boxes0', 'Profile61Rows10', 'Profile61Rows12', 'Profile61Rows13', 'Profile61Rows15', 'Profile61Rows16', 'Profile61Rows21', 'Profile61Rows22', 'Profile61Rows26', 'Profile61Rows27', 'Profile61Rows30', 'Profile61Rows35', 'Profile61Rows38', 'Profile61Boxes1', 'Profile61Rows11', 'Profile61Rows19', 'Profile61Rows25', 'Profile61Rows8', 'Profile61Rows9', 'Profile61Boxes2', 'Profile61Rows20', 'Profile61Rows28', 'Profile61Rows31', 'Profile61Rows32', 'Profile61Rows36', 'Profile61Rows37', 'Profile61Rows6', 'Profile61Boxes3', 'Profile61Rows1', 'Profile61Rows23', 'Profile61Boxes4', 'Profile61Rows24', 'Profile61Boxes5', 'Profile61Boxes6', 'Profile61Boxes7', 'Profile61Rows17', 'Profile61Rows4', 'Profile61Boxes8', 'Profile61Rows18', 'Profile61Rows34', 'Profile61Boxes9', 'Profile61Rows5', 'Profile61Boxes10', 'Profile61Rows33', 'Profile61Boxes11', 'Profile61Rows7', 'Profile61Boxes12', 'Profile61Boxes13', 'Profile61Boxes14', 'Profile61Boxes15', 'Profile61Boxes16', 'Profile61Rows14', 'Profile61Boxes17', 'Profile61Boxes18', 'Profile61Boxes19', 'Profile61Boxes20', 'Profile61Boxes21', 'Profile61Boxes22', 'Profile61Boxes23', 'Profile61Boxes24', 'Profile61Boxes25', 'Profile61Boxes26', 'Profile61Boxes27', 'Profile61Rows2', 'Profile61Boxes28', 'Profile61Boxes29', 'Profile61Boxes30', 'Profile61Boxes31', 'Profile61Boxes32', 'Profile61Boxes33', 'Profile61Boxes34', 'Profile61Boxes35', 'Profile61Boxes36', 'Profile61Boxes37', 'Profile61Boxes38', 'Profile61Boxes39', 'Profile61Boxes40', 'Profile61Boxes41', 'Profile61Boxes42', 'Profile61Boxes43', 'Profile61Boxes44', 'Profile61Boxes45', 'Profile61Boxes46', 'Profile61Boxes47', 'Profile61Rows3', 'Profile61Boxes48', 'Profile61Boxes49', 'Profile61Boxes50', 'Profile61Boxes51', 'Profile61Boxes52', 'Profile61Boxes53', 'Profile61Boxes54', 'Profile61Boxes55', 'Profile61Boxes56', 'Profile61Boxes57', 'Profile61Boxes58', 'Profile61Boxes59', 'Profile61Boxes60', 'Profile61Boxes61', 'Profile61Boxes62', 'Profile61Boxes63', 'Profile61Boxes64', 'Profile61Boxes65', 'Profile61Boxes66', 'Profile61Boxes67', 'Profile61Boxes68', 'Profile61Boxes69', 'Profile61Boxes70', 'Profile61Boxes71', 'Profile61Rows39', 'Profile61Boxes72', 'Profile61Boxes73', 'Profile61Boxes74', 'Profile61Necessary', 'Original61Reduction', 'MixedShiftParameters', 'SepticParameters', 'NineSepticFlag', 'Profile61Cuts', 'Filtered61', 'QuinticSpread', 'QuinticSpreadProof', 'QuinticSpreadRows0', 'QuinticSpreadRows1', 'QuinticSpreadRows2', 'QuinticSpreadRows3', 'QuinticSpreadRows4', 'QuinticSpreadRows5', 'QuinticSpreadRows6', 'QuinticSpreadRows7', 'QuinticSpreadCertificate', 'FiveQuinticProfile61', 'FifteenProfiles61', 'FourteenSepticLines', 'OcticProfile61', 'FourteenProfiles61']

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("width46", "width47", "width48", "width49", "census", "planes", "exact", "planes50", "exact50", "planes51", "factors51", "exact51", "width112", "diagonal63", "width113", "frontier59", "profile60", "frontier60", "build"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    paths = [getattr(args, name).resolve() for name in ("frontier60", "profile60", "frontier59", "width113", "diagonal63", "width112", "exact51", "factors51", "planes51", "exact50", "planes50", "exact", "planes", "census", "width49", "width48", "width47", "width46")]
    for path, module in zip(paths, ("Original60", "ThreeProfiles60", "Original59", "Width113", "Frontier63", "Width112", "OriginalWidth51", "ThreeResidues51", "SmallResidues51", "OriginalWidth50", "PlaneCensus50", "OriginalWidth49", "PlaneCensus49", "Endpoint49", "OcticFourFields", "OriginalWidth48", "OriginalWidth47", "PackingFrontierApplications")):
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
