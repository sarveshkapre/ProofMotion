#!/bin/bash
# Check the released measurements. Optionally regenerate them in Blender.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONOPTIMIZE=0
mkdir -p build
case "${1:-proofs}" in
  proofs)
    cp artifacts/{before,after}.json build/
    cp artifacts/{Receipts,HangTime,BankShot}.lean build/
    python3 src/solve.py
    for example in Receipts HangTime BankShot; do
      python3 -B -c 'import sys; sys.path.insert(0,"src"); import prove; prove.run_lean(sys.argv[1])' "$example"
    done ;;
  blender)
    : "${BLENDER:?Set BLENDER to a Blender 5.3 executable}"
    bash src/blender.sh before
    python3 src/solve.py
    bash src/blender.sh compare
    bash src/blender.sh replay
    for file in before.json after.json before.f32 drop.f32; do cmp "build/$file" "build/replay/$file"; done
    python3 src/prove.py
    python3 src/tableproof.py
    python3 src/tests.py ;;
  *) echo 'Use proofs or blender' >&2; exit 2 ;;
esac
for file in before.json after.json repair.json bank.json; do cmp "artifacts/$file" "build/$file"; done
cp artifacts/Playback.lean build/
python3 -B -c 'import sys; sys.path.insert(0,"src"); import prove; prove.run_lean("Playback")'
for example in Receipts HangTime BankShot; do cmp "artifacts/$example.lean" "build/$example.lean"; done
echo 'Motion Lab replay passed.'
