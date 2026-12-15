#!/bin/bash
# The RGB render is 8-bit. The 4K encode uses 10-bit YUV for conversion and HEVC.
# Run in a local working copy after the Blender and title passes.
set -euo pipefail
cd "$(dirname "$0")/.."
test "$(wc -c < build/camera.bin | tr -d ' ')" = 783360
test -s build/cards.txt
clang++ -O3 -std=c++17 -framework Metal -framework Foundation -fobjc-arc film/render.mm -o build/render
./build/render 3840 32 0 2880 1 2>build/render.log | \
ffmpeg -nostdin -hide_banner -loglevel warning -y \
  -f rawvideo -pixel_format rgba -video_size 3840x2160 -framerate 30 -i pipe:0 \
  -filter_complex_threads 4 -filter_complex \
  '[0:v]split=2[a][b];[a]scale=3840:2160:flags=accurate_rnd+full_chroma_int:in_range=full:out_range=limited:out_color_matrix=bt709,format=yuv420p10le[master];[b]scale=1920:1080:flags=lanczos+accurate_rnd+full_chroma_int:in_range=full:out_range=limited:out_color_matrix=bt709,format=yuv420p[view]' \
  -map '[master]' -an -c:v libx265 -tag:v hvc1 -crf 15 -preset fast -g 60 \
  -x265-params pools=6:frame-threads=3:log-level=warning:aq-mode=3 \
  -colorspace bt709 -color_primaries bt709 -color_trc bt709 build/picture-4K.mp4 \
  -map '[view]' -an -c:v libx264 -crf 14 -g 60 -preset slow -threads 5 \
  -colorspace bt709 -color_primaries bt709 -color_trc bt709 build/picture-HD.mp4
for film in build/picture-{4K,HD}.mp4; do
  ffprobe -v error -select_streams v -show_entries stream=width,height,codec_name,pix_fmt,nb_frames,duration -of csv "$film"
done
