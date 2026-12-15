#!/bin/bash
# Run a project script in a clean, offline Blender process.
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-}" in
  film/scene.py|examples/Keyframes.py) script="$1"; shift ;;
  *) echo 'Select film/scene.py or examples/Keyframes.py' >&2; exit 2 ;;
esac
: "${BLENDER:=/Applications/Blender.app/Contents/MacOS/Blender}"
mkdir -p build/blender/{home,scripts,config,cache}
HOME="$PWD/build/blender/home" BLENDER_USER_CONFIG="$PWD/build/blender/config" \
BLENDER_USER_SCRIPTS="$PWD/build/blender/scripts" XDG_CACHE_HOME="$PWD/build/blender/cache" \
  "$BLENDER" -b --factory-startup -noaudio --disable-autoexec --offline-mode \
    --python-exit-code 1 --python "$PWD/$script" "$@"
