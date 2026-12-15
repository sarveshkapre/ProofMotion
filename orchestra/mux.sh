#!/bin/bash
set -euo pipefail
ffmpeg -nostdin -v error -y -i build/score.wav -map_metadata -1 -c:a aac -b:a 320k -ar 48000 -ac 2 build/sound.m4a
for size in HD 4K; do
  file=The-Impossible-Orchestra
  if [[ $size == 4K ]]; then file=$file-4K; fi
  ffmpeg -nostdin -v error -y -i build/picture-$size.mp4 -i build/sound.m4a -i The-Impossible-Orchestra.en.vtt \
    -map 0:v:0 -map 1:a:0 -map 2:s:0 -map_metadata -1 -c:v copy -c:a copy -c:s mov_text \
    -metadata:s:s:0 language=eng -disposition:s:0 0 -metadata title='The Impossible Orchestra' \
    -metadata artist='ProofMotion' -movflags +faststart "$file.mp4"
done
