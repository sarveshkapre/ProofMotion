#!/bin/bash
# Author, reopen or sample the project-owned scenes, without network or startup preferences.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${BLENDER:=/Applications/Blender.app/Contents/MacOS/Blender}"
mkdir -p build/blender/{home,config,scripts,cache}
env HOME="$PWD/build/blender/home" BLENDER_USER_CONFIG="$PWD/build/blender/config" \
    BLENDER_USER_SCRIPTS="$PWD/build/blender/scripts" XDG_CACHE_HOME="$PWD/build/blender/cache" \
    PYTHONDONTWRITEBYTECODE=1 PYTHONOPTIMIZE=0 "$BLENDER" -b --factory-startup --disable-autoexec \
    -noaudio --offline-mode --python-exit-code 1 --python "$PWD/src/stage.py" -- "$@"
