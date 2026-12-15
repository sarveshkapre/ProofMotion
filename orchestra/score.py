"""The Impossible Orchestra. Coordinates in metres, frames at 60 Hz."""
FPS=60
RADIUS=.226
# lane, frame, MIDI pitch. Each tube plays once, including the closing chord.
NOTES=[(4,78,74),(7,108,81),(9,138,86),(8,153,84),(6,168,79),
       (2,213,69),(5,228,77),(10,258,88),(11,288,89),
       (0,354,62),(3,354,72),(1,354,65)]
DURATIONS=[52,39,26,39,52,39,26,26,39,52,39,52]
# Using this near-lunar field gives frame-exact 32/13 times. The UI shows 1.62.
LUNAR=9.81*(13/32)**2
TAKES=[("01   Earth",9.81,270),("02   Moon | unchanged",LUNAR,750),
       ("03   Moon | retuned",LUNAR,1470),("04   Mars",3.71,1950),
       ("05   Double gravity",19.62,2430)]
LENGTH=3120

def part(k,i):
    lane,beat,pitch=NOTES[i]
    d=DURATIONS[lane]
    start=beat-d
    end=start+(d//13*32 if k==1 else d)
    x=(lane-5.5)*1.06
    y=.046*x*x
    z=1.36+.029*(pitch-62)
    top=z+9.81*(d/FPS)**2/2
    return dict(lane=lane,x=x,y=y,z=z,top=top,midi=pitch,start=start,end=end,beat=beat)
