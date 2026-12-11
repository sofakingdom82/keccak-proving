"""Build the test-only #554 control from its published patch and a clean pinned layer.rs."""
from hashlib import sha1, sha256
from pathlib import Path
import argparse
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("published_patch", type=Path)
parser.add_argument("pinned_layer", type=Path)
parser.add_argument("new_control", type=Path)
args = parser.parse_args()
blob = args.published_patch.read_bytes()
assert sha256(blob).hexdigest() == "3a50dd1fae9c9c6ced9923e162b3a74753a66567a6a762f5638c511aa33d8dfd"
text = blob.decode()
layer_patch = text[:text.index("diff --git", 5)]
with tempfile.TemporaryDirectory() as temp:
    directory = Path(temp)
    patch_path = directory / "layer.patch"
    patch_path.write_text(layer_patch)
    patched = directory / "patched.rs"
    subprocess.run(["patch", "--batch", "--fuzz=0", "--output", str(patched),
                    str(args.pinned_layer.resolve()), "--input", str(patch_path)], check=True)
    data = patched.read_bytes()
    assert sha1(f"blob {len(data)}\0".encode() + data).hexdigest() == "963547d1817d68a5dd07b45dd37045e479e40129"
    reference = data.decode()
start = reference.index("fn prove_positions(")
end = reference.index("#[cfg(test)]", start)
code = reference[start:end].replace("fn prove_positions(", "pub(super) fn prove_positions(", 1)
with args.new_control.open("x") as out:
    out.write("use super::*;\nuse primitives::multilinear::fold;\n" + code)
