#!/usr/bin/env python3
"""Re-render selected shots and compare their luma with exact HEVC timestamps.

Requires build/render, build/camera.bin and the generated title plates. All
decoded pixels are in the native resolution. This is an empirical check of the
renderer plus the delivered encode, separate from the Lean recording replay.
"""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = [50,390,618,1013,1446,1570,1740,1906,2120,2121,2449,2700,2800]
W,H = 3840,2160

def stream_clock(movie):
    info=json.loads(subprocess.check_output([
        'ffprobe','-v','error','-select_streams','v:0','-show_streams','-of','json',movie
    ]))['streams'][0]
    if (info['width'],info['height'],info['codec_name'],info['pix_fmt'],info['color_space'],
        info['r_frame_rate'],info['nb_frames'])!=(W,H,'hevc','yuv420p10le','bt709','30/1','2880'):
        raise ValueError('Use the 4K HEVC edition of The Broken Circle.')
    return Fraction(info['time_base'])

def observed(movie,frame,time_base):
    # A direct -ss near an open GOP can return a later random-access frame.
    # Seek three seconds early and require the exact original integer PTS.
    pts=Fraction(frame,30)/time_base
    if pts.denominator!=1:
        raise ValueError(f'Non-integral timestamp for frame {frame}')
    earlier=f'{max(0,frame-90)/30:.10f}'
    plane=subprocess.check_output([
        'ffmpeg','-nostdin','-xerror','-v','error','-copyts','-ss',earlier,'-i',movie,
        '-map','0:v:0','-frames:v','1','-vf',f'select=eq(pts\\,{pts.numerator}),extractplanes=y',
        '-fps_mode','passthrough','-pix_fmt','gray10le','-f','rawvideo','-'
    ])
    if len(plane)!=2*W*H:
        raise ValueError(f'No unique frame at PTS {pts}')
    return pts.numerator,np.frombuffer(plane,'<u2').astype(np.float32).reshape(H,W)/4

def measure(raw,movie,frame,tb):
    if len(raw)!=4*W*H:
        raise ValueError(f'Incomplete render for frame {frame}')
    pts,encoded=observed(movie,frame,tb)
    rgba=np.frombuffer(raw,np.uint8).reshape(H,W,4)
    light=(.2126*rgba[:,:,0].astype(np.float32)+.7152*rgba[:,:,1].astype(np.float32)
           +.0722*rgba[:,:,2].astype(np.float32))
    error=np.abs(encoded-(16.+(219/255)*light))
    row=dict(index=frame,pts=pts,rgba_sha256=hashlib.sha256(raw).hexdigest(),
             luma_mae=round(float(np.mean(error)),5),
             luma_rmse=round(float(np.sqrt(np.mean(error**2))),5),
             p99=round(float(np.quantile(error,.99)),5))
    if row['luma_mae']>=1.5 or row['luma_rmse']>=3:
        raise ValueError(f'Large luma discrepancy {row}')
    return row

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie',type=Path)
    parser.add_argument('--frames',type=int,nargs='+',default=DEFAULT)
    parser.add_argument('--report',type=Path)
    args=parser.parse_args()
    if not all(0<=i<2880 for i in args.frames) or len(args.frames)>2880:
        parser.error('Choose up to 2880 zero-based frame indices in 0..2879.')
    movie=args.movie.resolve(strict=True)
    tb=stream_clock(movie)
    cmd=[ROOT/'build/render','3840','32','frames',*map(str,args.frames)]
    rows=[]
    with subprocess.Popen(cmd,cwd=ROOT,stdout=subprocess.PIPE) as proc:
        try:
            for i in args.frames:
                row=measure(proc.stdout.read(4*W*H),movie,i,tb)
                rows.append(row)
                print(i,row['luma_mae'],row['luma_rmse'],flush=True)
            if proc.stdout.read(1) or proc.wait()!=0:
                raise ValueError('Unexpected renderer exit or extra output')
        finally:
            if proc.poll() is None:
                proc.terminate()
    result=dict(time_base=str(tb),description='New 4K renders versus encoded HEVC luma, Rec. 709 video range in 8-bit units',samples=rows)
    if args.report:
        args.report.write_text(json.dumps(result,indent=2)+'\n')

if __name__=='__main__':
    main()
