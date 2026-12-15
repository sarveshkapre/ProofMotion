#!/bin/bash
# Optionally pass a destination folder. No re-encoding of sound or picture.
set -euo pipefail
cd "$(dirname "$0")/.."
out="${1:-build/export}"
mkdir -p "$out"
for mode in HD 4K; do
  name=The-Broken-Circle
  codec=h264
  if [ "$mode" = 4K ]; then name="$name-4K"; codec=hevc; fi
  ffmpeg -nostdin -nostats -v error -y -i "build/picture-$mode.mp4" -i build/sound.m4a \
    -map 0:v:0 -map 1:a:0 -map_metadata -1 -c copy -movflags +faststart+write_colr \
    -bsf:v "${codec}_metadata=colour_primaries=1:transfer_characteristics=1:matrix_coefficients=1:video_full_range_flag=0" \
    -color_primaries bt709 -colorspace bt709 -color_trc bt709 -color_range tv \
    -metadata title='The Broken Circle' -metadata album=ProofMotion -metadata track=2 \
    -metadata comment='Five frictionless beads. A single change of five centimeters.' \
    "$out/$name.mp4"
  ffprobe -v error -show_entries stream=codec_name,width,height,nb_frames,duration,sample_rate,channels -of csv "$out/$name.mp4"
done
