#!/bin/bash
# Build, install and exercise a fresh ZIP without changing the artist's preferences.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${BLENDER:=blender}"
mkdir -p build
sandbox=$(mktemp -d "$PWD/build/blender-profile.XXXXXXXX")
export HOME="$sandbox" BLENDER_USER_CONFIG="$sandbox/config" BLENDER_USER_SCRIPTS="$sandbox/scripts"
export BLENDER_USER_EXTENSIONS="$sandbox/extensions" XDG_CACHE_HOME="$sandbox/cache"
export PYTHONDONTWRITEBYTECODE=1
mkdir -p "$BLENDER_USER_CONFIG" "$BLENDER_USER_SCRIPTS" "$BLENDER_USER_EXTENSIONS" "$XDG_CACHE_HOME"
run_blender() {
  "$BLENDER" -b --offline-mode -noaudio --disable-autoexec --python-exit-code 1 "$@"
}
zip="$PWD/build/ProofMotion-0.2.0.zip"
run_blender --command extension build --source-dir "$PWD/blender/proofmotion" --output-filepath "$zip"
run_blender --command extension validate "$zip"
run_blender --command extension install-file -r user_default -e "$zip"
run_blender --python "$PWD/blender/test_install.py"
echo "Validated $zip"
