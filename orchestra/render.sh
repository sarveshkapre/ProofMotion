#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
c=(-colorspace bt709 -color_primaries bt709 -color_trc bt709 -color_range tv)
./build/render 3840 6 0 3120 1 2>build/render.log | ffmpeg -nostdin -v warning -y -filter_complex_threads 6 -f rawvideo -pixel_format rgba -video_size 3840x2160 -framerate 60 -i pipe:0 -filter_complex '[0:v]split=2[sm][big];[sm]scale=1920:1080:flags=lanczos+accurate_rnd+full_chroma_int:in_range=full:out_range=limited:out_color_matrix=bt709,format=yuv420p[web];[big]scale=3840:2160:flags=accurate_rnd+full_chroma_int:in_range=full:out_range=limited:out_color_matrix=bt709,format=p010le[master]' -map '[master]' -an -c:v hevc_videotoolbox -profile:v main10 -b:v 26M -maxrate 39M -g 120 -tag:v hvc1 "${c[@]}" build/picture-4K.mp4 -map '[web]' -an -c:v libx264 -crf 14 -preset fast -threads 6 -g 60 -keyint_min 12 "${c[@]}" build/picture-HD.mp4
