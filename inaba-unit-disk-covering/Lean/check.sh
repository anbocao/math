#!/usr/bin/env bash
# Run from this directory under "lake env bash check.sh" after installing Mathlib.
# An isolated output directory ensures no stale local .olean is used.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/Disk13"
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
for m in Geometry Components Counting Enclosure Price Rays Lattice Cells LocalGeometry Sector Polar Projection Discrete Sixfold Unfold Area Reduction ShortGeometry RotateKernel ShortPoint Short Bounded Boxes BoxSound Tiles Retreat Opposite Paired Certificate Nearest Examples; do
  echo "Checking Disk13/$m.lean"
  lean -o "$out"/Disk13/$m.olean Disk13/$m.lean
done
lean Disk13.lean
