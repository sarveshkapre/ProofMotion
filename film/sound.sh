#!/bin/bash
# Encode one stereo master. Both picture editions reuse its exact AAC packets.
set -euo pipefail
cd "$(dirname "$0")/.."
ffmpeg -nostdin -v error -y -i build/score.wav -map 0:a:0 -af volume=-2.5dB \
  -c:a aac -b:a 320k -ar 48000 -movflags +faststart build/sound.m4a
ffmpeg -nostdin -hide_banner -nostats -i build/sound.m4a -af ebur128=peak=true \
  -f null - >build/level.log 2>&1
tail -n 13 build/level.log
