"""Save selected raw render frames and contact sheets outside the delivery."""
from pathlib import Path
import sys
from PIL import Image,ImageDraw
D=Path(__file__).resolve().parents[1]/'build'
width=int(sys.argv[1])
height=width*9//16
id=sys.argv[2]
frames=list(map(int,sys.argv[3:]))
thumb=min(width,608)
for i,f in enumerate(frames):
    if i%6==0:
        canvas=Image.new('RGB',(2*thumb,3*(thumb*9//16+25)),(18,23,27))
        draw=ImageDraw.Draw(canvas)
    data=sys.stdin.buffer.read(width*height*4)
    if len(data)!=width*height*4:raise SystemExit('missing raw frame %d'%f)
    im=Image.frombytes('RGBA',(width,height),data).convert('RGB')
    im.save(D/f'{id}-{f}.png')
    im.thumbnail((thumb,thumb*9//16))
    x=(i%2)*thumb;y=(i%6//2)*(thumb*9//16+25)
    canvas.paste(im,(x,y))
    draw.text((x+15,y+im.height+4),f'#{f}   {f/30:.3f} s',fill='white')
    if i%6==5 or i==len(frames)-1:
        canvas.save(D/f'{id}-sheet{i//6}.jpg',quality=95,subsampling=0)
if sys.stdin.buffer.read(1):raise SystemExit('extra render data')
