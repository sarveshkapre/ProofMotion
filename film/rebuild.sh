#!/bin/bash
# Recreate the movie from the exact setup in a local copy. macOS + Metal.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${PYTHON_MEDIA:=python3}"
export PYTHONDONTWRITEBYTECODE=1
export PYTHONOPTIMIZE=0
mkdir -p build/export
lake build ProofMotion BrokenCircle proofmotion emit
python3 film/motion.py
bash tools/blender.sh film/scene.py
python3 tools/replay_tape.py --input build/camera.bin
"$PYTHON_MEDIA" film/cards.py
"$PYTHON_MEDIA" film/audit.py --data build --prepare-text
"$PYTHON_MEDIA" film/score.py
bash film/sound.sh
bash film/picture.sh
bash film/mux.sh build/export
for mode in HD 4K; do
  name=The-Broken-Circle
  if test "$mode" = 4K; then name="$name-4K"; fi
  "$PYTHON_MEDIA" film/audit.py --data build "build/export/$name.mp4" --report "build/export/$mode.json"
done
ffmpeg -v error -nostdin -i build/export/The-Broken-Circle-4K.mp4 -frames:v 1 \
  -vf 'select=eq(n\,1446),format=rgb24' -fps_mode passthrough -compression_level 8 -y build/export/The-Broken-Circle.png
echo 'Film and per-edition reports written to build/export'
