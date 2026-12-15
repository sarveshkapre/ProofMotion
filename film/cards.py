"""Original 4K typography. Install-free on macOS with the standard fonts."""
from pathlib import Path
from PIL import Image,ImageDraw,ImageFont
from functools import lru_cache
import json
D=Path(__file__).resolve().parent.parent/'build'
FPS=30
S=2
WHITE='#FFF8E9';WARM='#FED08A';CYAN='#6BEBF8';PALE='#DBE5E8'
styles={'roman':('Supplemental/Baskerville',0),'italic':('Supplemental/Baskerville',2),
        'sans':('Avenir Next',5),'medium':('Avenir Next',2),
        'display':('Supplemental/Bodoni 72',0),'di':('Supplemental/Bodoni 72',1)}
@lru_cache(None)
def font(name,size):
    f,i=styles[name]
    return ImageFont.truetype('/System/Library/Fonts/'+f+'.ttc',round(S*size),index=i)
def text(x,y,t,size,style='roman',color=WHITE,spacing=0,center=False):
    face=font(style,size)
    qx=x*S;qy=y*S
    length=face.getlength(t)
    if spacing:length=sum(face.getlength(c) for c in t)+(len(t)-1)*spacing*S
    if center:qx-=length/2
    assert qx>100 and qx+length<3740,(t,qx/S,(qx+length)/S)
    words.append(t)
    if spacing:
        for c in t:
            draw.text((qx,qy),c,font=face,fill=color,anchor='ls')
            qx+=face.getlength(c)+spacing*S
    else:
        draw.text((qx,qy),t,font=face,fill=color,anchor='ls')
def tag(x,y,t,color=WARM,center=False):
    text(x,y,t,24,'medium',color,4.5,center)
def start():
    global plate,draw,words
    plate=Image.new('RGBA',(3840,2160))
    draw=ImageDraw.Draw(plate)
    words=[]
logs=[];checks=[];captions=[]
def end(a,b,side='left',fade=.4,shift=13,shade=.66):
    i=len(logs)
    bbox=plate.getbbox()
    x,y,u,v=bbox[0]-8,bbox[1]-8,bbox[2]+8,bbox[3]+8
    assert 0<=x<u<=3840 and 0<=y<v<=2160
    (D/f'card{i}.rgba').write_bytes(plate.crop((x,y,u,v)).tobytes())
    first,last=round(a*FPS),round(b*FPS)
    if checks:assert first>=checks[-1]['last']
    checks.append(dict(first=first,last=last,bbox=[x,y,u,v],lines=words,side=side))
    logs.append(f'{first} {last} {round(fade*FPS)} {shift} {["","left","right","top","bottom","end"].index(side)} {shade} {x} {y} {u-x} {v-y}')
    captions.append((a,b,words))

start()
tag(148,355,'PROOFMOTION    /    II')
text(140,523,'The Broken',132,'display')
text(131,677,'Circle',166,'di',CYAN)
end(.28,4.12,fade=.68,shade=.70)

start()
text(127,477,'Five slopes.',92)
text(120,585,'One circle.',93,'italic',WARM)
text(130,676,'Frictionless beads, released from rest.',32,'sans',PALE)
end(4.42,8.05)

start()
tag(120,150,'SLOW MOTION')
end(8.17,10.65,fade=.3,shift=0,shade=.22)

start()
text(960,242,'All five arrive together.',83,center=True)
end(13.16,15.94,'top',fade=.29,shade=.84)

start()
text(1177,485,'Change just',91)
text(1175,589,'one start.',99,'italic',WARM)
end(16.05,18.93,'right',fade=.31,shade=.83)

start()
text(1176,531,'5 cm',146,'roman',CYAN)
text(1183,622,'Outward. Same height.',46,'sans')
end(19.02,23.39,'right',fade=.31,shade=.86)

start()
text(130,468,'Will the shortest',78)
text(130,565,'guide still tie?',83,'italic',WARM)
end(23.65,27.99)

start()
tag(120,147,'SLOW MOTION')
end(28.1,31.93,shade=.17)

start()
text(1160,454,'A gentler slope.',77)
text(1166,549,'Less of gravity pulls',43,'sans',CYAN)
text(1166,609,'along the guide.',43,'sans',CYAN)
end(32.48,36.41,'right',shade=.79)

start()
tag(124,375,'FOUR CENTERS')
text(123,501,'One shrinking',84)
text(119,613,'circle.',109,'italic',WARM)
end(39.37,43.63,shade=.73)

start()
tag(124,375,'THE FIFTH CENTER',CYAN)
text(123,501,'A larger',96)
text(119,613,'circle.',109,'italic',CYAN)
end(43.77,46.84,shade=.70)

start()
text(124,455,'Both shrink',84)
text(123,550,'at the same rate.',83,'italic',WARM)
text(128,654,'Their radii stay 10.3125 cm apart.',35,'sans',CYAN)
end(50.6,55.27,shade=.63)

start()
tag(123,367,'TIME PAUSED',WARM)
text(122,488,'Four at rest.',84)
text(119,606,'87.82 mm',108,'roman',CYAN)
text(126,681,'still to travel.',50,'sans')
end(58.46,61.65,'left',fade=.34,shade=.66)

start()
tag(960,169,'SLOW MOTION RESUMES',WARM,True)
end(62,63.44,'top',fade=.23,shift=0,shade=.67)

start()
tag(960,163,'THE SHORTEST GUIDE FINISHES LAST',CYAN,True)
text(960,285,'32.12 ms late.',102,center=True)
end(64.37,67.87,'top',shade=.87)

start()
tag(134,367,'AT REAL SPEED',CYAN)
text(130,490,'Listen for',100)
text(127,606,'the fifth.',109,'italic',CYAN)
end(68.05,73.75,shade=.74)

start()
text(125,488,'Can we keep',94)
text(124,594,'the new slope?',96,'italic',CYAN)
end(74.09,77.48,shade=.72)

start()
text(1171,471,'Move the',83)
text(1172,568,'start down.',89,'italic',WARM)
end(77.68,79.97,'right',fade=.24,shade=.84)

start()
text(1123,487,'87.82 mm',111,'roman',CYAN)
text(1133,585,'The distance left when',43,'sans')
text(1133,644,'the other four stopped.',43,'sans')
end(80.03,83.95,'right',fade=.35,shade=.91)

start()
tag(132,351,'SAME SLOPE',WARM)
text(132,413,'Same acceleration.',39,'sans',PALE)
text(128,549,'Back on',91)
text(126,659,'the circle.',104,'italic',WARM)
end(84.13,87.69,shade=.76)

start()
text(960,230,'Together.',90,'italic',WHITE,center=True)
end(90.05,91.94,'top',fade=.27,shade=.75)

start()
tag(142,386,'PROOFMOTION    /    II',CYAN)
text(138,541,'The Broken Circle',122,'display')
text(146,661,'Geometry and motion checked in Lean 4.',38,'sans',PALE)
end(92.06,95.87,'end',fade=.55,shade=.92)

(D/'cards.txt').write_text('\n'.join(logs)+'\n')
(D/'cards.json').write_text(json.dumps(checks,indent=2)+'\n')
print('Title plates',len(logs))

