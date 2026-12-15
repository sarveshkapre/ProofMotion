#!/bin/bash
# Work from a non-synced local copy. Dependencies must already be available
# locally for a fully offline build. This script never installs packages.
set -euo pipefail
cd "$(dirname "$0")/.."
mode="${1:---quick}"
if [[ $mode != --quick && $mode != --full ]]; then
  echo 'Use --quick or --full' >&2; exit 2
fi
export PYTHONDONTWRITEBYTECODE=1
export PYTHONOPTIMIZE=0
mkdir -p build
lake build ProofMotion BrokenCircle MotionLab proofmotion emit
lake env lean -s 65536 tools/Audit.lean >build/axioms.log
tail -n 3 build/axioms.log
grep -q 'Axiom check passed' build/axioms.log
python3 -m unittest discover -s tests -v
for name in MeshDemo TapeChecks Graze; do
  file=build/"$name".log
  if ! lake env lean -s 65536 examples/"$name".lean >"$file" 2>&1; then
    tail -45 "$file"; exit 1
  fi
  if grep -Eq 'warning:|sorryAx|ofReduceBool|error:' "$file"; then cat "$file"; exit 1; fi
  echo "Checked $name"
done
python3 film/motion.py
for name in control changed restored crossing graze eased physical elastic; do
  python3 pm.py replay artifacts/"$name".receipt.json --against examples/"$name".json >build/"$name".match.json
done
if test "$mode" = --full; then
  python3 tools/check_receipts.py
  python3 tools/check_negative.py
  for name in changed physical eased; do
    python3 pm.py replay artifacts/"$name".receipt.json --against examples/"$name".json --kernel
  done
  python3 tools/track.py verify examples/tilted.json artifacts/tilted.f32 --kernel
  python3 tools/replay_tape.py --input artifacts/camera.bin
else
  python3 tools/track.py verify examples/tilted.json artifacts/tilted.f32
  python3 tools/replay_tape.py --input artifacts/camera.bin --emit-only
fi
cmp artifacts/Recording.lean build/Recording.lean
if test -n "${BLENDER:-}"; then
  bash tools/blender.sh film/scene.py
  cmp artifacts/camera.bin build/camera.bin
  python3 pm.py run examples/drop.json >build/drop.solution.json
  bash tools/blender.sh examples/Keyframes.py
  cmp examples/eased.json build/eased.json
  cmp examples/physical.json build/physical.json
  echo 'Blender readback matched all camera bytes and both exported curves.'
fi
echo "Verified $mode"
