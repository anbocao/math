#!/usr/bin/env bash
# From the Lean directory, after installing the dependencies, run bash check.sh.
# The temporary directory isolates the mathematical proofs from local build artifacts.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
if [[ "${1:-}" != "--inside" ]]; then
  lake build Disk13Results
  exec lake env bash "$here/check.sh" --inside
fi
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/Disk13"
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
for m in Geometry Components Counting Price Enclosure Rays Lattice Cells LocalGeometry Sector Polar Projection Discrete Sixfold Unfold Area Reduction ShortGeometry RotateKernel ShortPoint Short Bounded Boxes BoxSound Tiles Retreat Opposite Paired Certificate Nearest Examples Fast Agg Range Pack Fold Sym FoldFan OuterError Trig Speed OuterProof PriceBin GridBound NatStepProof Inner SymBound PackProof Sweep RayProof ParProof LocalProof Shrink TabProof Complete FiniteCover; do
  echo "Checking Disk13/$m.lean"
  lean -o "$out"/Disk13/$m.olean Disk13/$m.lean
done
lean Disk13.lean
