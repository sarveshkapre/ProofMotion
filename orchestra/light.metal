#include <metal_stdlib>
using namespace metal;
struct Config{ int w,h,ns,frame; };
struct Lane{float4 ball,key;};struct Shot{float4 eye,aim,stage,extra; Lane lanes[12];};
struct Sprite{int offset,w,h,x,y;float opacity;};
constant float PI=3.14159265359f;
constant float3 sun=float3(1,.797,.503);
constant float3 gold=float3(1,.568,.194);
constant float3 aqua=float3(.38,.89,1.0);
constant float3 ecru=float3(1,.955,.83);
constant float3 pink=float3(1,.085,.016);
constant float3 black=float3(.002,.005,.0058);
float pow2(float n){return n*n;}
float glow(float a){return exp2(-a*a);}
float sat(float a){return clamp(a,0.f,1.f);}
float hash(float2 p){
    float3 x=fract(float3(p.xyx)*float3(.1031,.103,.0973));
    x+=dot(x,x.yzx+33.33);
    return fract((x.x+x.y)*x.z);
}
float soft(float a,float b,float x){return smoothstep(a,b,x);}
float band(float a,float b,float e,float x){return soft(a-e,a+e,x)*(1-soft(b-e,b+e,x));}
float stroke(float a,float b,float x){return 1-soft(a,b,abs(x));}
float box(float2 p,float2 halfsize,float blur){
    float2 q=abs(p)-halfsize;
    return 1-soft(-blur,blur,max(q.x,q.y));
}
float noise(float2 p){
    float2 i=floor(p),q=fract(p);q=q*q*(3-2*q);
    return mix(mix(hash(i),hash(i+float2(1,0)),q.x),
               mix(hash(i+float2(0,1)),hash(i+1),q.x),q.y);
}
float2 rot(float2 x,float a){float c=cos(a),s=sin(a);return float2(c*x.x-s*x.y,s*x.x+c*x.y);}
// Distant flags and strip lights reflected by the curved lacquer and metal.
float3 studio(float3 v,float rough){
    float a=atan2(v.x+0.000001f,-v.y);
    float b=v.z;
    float2 q=float2(a,b);
    float3 col=.012*ecru+float3(.008,.036,.033)*(1+b);
    col+=.45*ecru*glow((b+.40)*5.3);
    col+=.54*aqua*glow((b-.6)*3)*glow((a-.35)*1.8);
    col+=14*ecru*box(rot(q-float2(-.93,.60),-.12),float2(.28,.15),rough);
    col+=4*sun*box(rot(q-float2(-.52,.60),-.14),float2(.034,.14),rough);
    col+=2.1*ecru*box(q-float2(-1.5,.31),float2(.12,.49),rough);
    col+=12.5*aqua*box(q-float2(1.68,.18),float2(.065,.69),rough);
    col+=3.3*aqua*box(q-float2(1.96,.12),float2(.15,.67),rough);
    col+=23*sun*box(q-float2(-2.27,.02),float2(.12,.72),rough);
    col+=12*ecru*box(q-float2(.14,.862),float2(.96,.055),rough);
    col+=3*sun*glow((b-.67)*10)*glow((abs(a)-PI+.07)*2.5);
    col+=.51*gold*glow((b+.72)*14);
    col+=5*ecru*soft(.94,.99,b);
    return col;
}
// Camera rays, the resonator bank and a flooded concert hall.
float3 tone(float k){
    if(k<.5)return float3(.10,.67,.72);
    if(k<1.5)return float3(.37,.53,.85);
    if(k<2.5)return float3(.16,.85,.92);
    if(k<3.5)return float3(1,.33,.15);
    return float3(.63,.42,1);
}
float3 hall(float3 o,float3 d,float4 scene,float k){
    float2 pt=(o+d*((9.-o.y)/d.y)).xz;
    float2 p=pt-float2(0,3.6);
    float a=atan2(p.x+0.000001f,p.y),r=length(p);
    float3 hue=tone(k);
    float space=soft(-1.2,7.,p.y);
    float3 col=float3(.002,.004,.007)+hue*(.006+.032*space+.028*glow(p.x*.18));
    // Large astronomical rings and fine engraved graduation marks
    float rad=abs(r-5.);
    float spoke=abs(fract(a*38.197186+.5)-.5);
    float tick=abs(fract(a*3.819719+.5)-.5);
    col+=gold*(.31*stroke(.004,.016,rad)+.18*stroke(.006,.025,rad-.112)
               +.16*stroke(.012,.025,rad-.52)+.17*stroke(.012,.017,r-6.04));
    col+=gold*(.18*stroke(.025,.15,spoke)*band(5.16,5.33,.02,r)
                +.40*stroke(.003,.022,tick)*band(5.14,5.48,.015,r));
    col+=hue*.13*glow((r-4.98)*2.9);
    float2 tile=float2(p.x*.95,p.y*.72);
    float off=fract(tile.x)-.5;
    float flute=soft(.39,.49,abs(off));
    float fl=hash(float2(floor(tile.x),7.));
    float edge=soft(5.82,6.0,r);
    col=mix(col,(.006+.025*fl)*hue+(.2*sun+.06*hue)*glow((off-.33)*23)*fl+
        hue*.12*glow((off+.27)*7)*fl,edge);
    col*=1-.56*flute*edge;
    // Light shafts and distant pin lights
    col+=hue*.046*space*(.4+noise(float2((pt.x+pt.y*.38)*3.4,3.)));
    for(int l=0;l<3;l++){
        float2 cloud=pt*(.61+.38*l)+scene.x*float2(.012*(l-1),-.039);
        float2 id=floor(cloud);
        float m=hash(id+37.71*l);
        float z=length(fract(cloud)-float2(hash(id-4.6),hash(id+15.))*.8-.1);
        float seed=pow(m,9.f);
        float b=.007+.015*seed+.023*float(l==0);
        col+=mix(sun,hue,.54*float(l))*seed*(.28*stroke(.5*b,1.2*b,z)+.095*glow(z*11))*
             (.59+.4*sin(scene.x*1.35+m*32));
    }
    return col;
}

float3 orb(float3 n,float3 d,float phase,float k,float pulse,float index){
    float3 h=reflect(d,n);
    float incidence=max(.001f,-dot(d,n));
    float fres=.046+.92*pow(1-incidence,4.f);
    float3 b=refract(d,n,1./1.49);
    float3 back=normalize(n-2*b*dot(b,n));
    float3 exit=refract(b,-back,1.49);
    float3 tint=mix(float3(.014,.40,.32),float3(.04,.33,.55),.5+.5*sin(index*2.6));
    tint=mix(tint,tone(k),.20);
    float3 glass=studio(exit,.12)*(.12+.25*incidence)*tint;
    float line=back.x+.34*sin(back.z*3+index*2.1)+.21*back.y;
    glass+=tint*(.14+.33*(1.-soft(-.8,.23,n.z))+1.18*glow((incidence-.39)*8));
    glass+=mix(gold,tint,.76)*glow((line-.24)*12)*(.24+.51*incidence);
    glass+=ecru*glow((line-.34)*77)*.49;
    glass+=2.4*sun*glow((h.z+.73)*18)*glow((h.x-.38)*2);
    glass+=3.1*tint*glow((n.z+.74)*7)*glow((n.x-.17)*3.1);
    glass+=pulse*mix(sun,tint,.54)*(.24+7*glow((n.z+.7)*1.6));
    glass=mix(glass,studio(h,.024),fres);
    glass+=ecru*(1.08*glow((incidence-.16)*16)+.09*glow((n.z-.51)*14));
    return glass;
}

struct Hit{float t,kind,rad; int id;float3 normal;};
void tube(thread Hit& hit,float3 o,float3 d,float lo,float hi,float r,float kind,int id){
    float u=dot(o.xy,d.xy);
    float v=dot(d.xy,d.xy);
    float det=u*u-v*(dot(o.xy,o.xy)-r*r);
    if(det<=0)return;
    float t=(-u-sqrt(det))/v;
    if(t>=hit.t)return;
    float z=o.z+t*d.z;
    if((z>hi&&d.z<0)||(z<lo&&d.z>0)){
        float v2=(z>hi?hi:lo);
        t=(v2-o.z)/d.z;
        if(t>0&&t<hit.t&&dot((o+d*t).xy,(o+d*t).xy)<r*r)
            hit=Hit{t,kind+.5f,r,id,float3(0,0,z>hi?1.:-1.)};
    }else if(t>0&&z>=lo&&z<=hi)hit=Hit{t,kind,r,id,float3((o.xy+d.xy*t)/r,0)};
}

float3 bank(float3 eye,float3 d,device const Shot& s){
    Hit hit=Hit{999.,0,0,0,float3(0)};
    float k=s.aim.w,f=s.stage.y;
    float3 light=0;
    float slope=d.x/d.y;
    float3 right=normalize(cross(d,float3(0,0,1)));
    float3 up=cross(right,d);
    for(int i=0;i<12;i++){
        Lane l=s.lanes[i];
        float3 o=eye-float3(l.ball.xy,0);
        float off=o.x-o.y*slope;
        if(abs(off)>1.65)continue;
        float z=l.ball.w-.226;
        float3 q=o-float3(0,0,l.ball.z);
        float3 a=o-float3(0,0,z);
        float delta=f-l.key.y;
        float kick=step(0.,delta)*exp(-.061*max(0.f,delta));
        float3 glowColor=mix(gold,tone(k),.21);
        float2 v=float2(dot(a,right),dot(a,up));
        light+=glowColor*kick*(.55*glow(length(v)*1.48)+
            1.6*glow(v.x*1.23)*glow(v.y*38)+.13*glow(v.x*.59)*glow(v.y*104));
        light+=tone(k)*.041*glow(length(cross(q,d))*2.9);
        // Inlaid release rail behind the marble path
        if(i<11){
            Lane m=s.lanes[i+1];
            float3 seg=float3(m.ball.xy-l.ball.xy,m.key.x-l.key.x);
            float3 base=o-float3(0,.46,l.key.x);
            float3 axis=normalize(seg);
            float3 n=cross(d,axis);
            float denom=dot(n,n);
            float u=dot(cross(base,d),n)/(-denom);
            if(u>0&&u<length(seg)){
                float dist=dot(base,n)*rsqrt(denom);
                float t=dot(axis*u-base,d);
                if(abs(dist)<.034&&t<hit.t)
                    hit=Hit{t,6,.034,i,normalize(n)*dist/.034-d*sqrt(max(0.f,1.-pow2(dist/.034)))};
            }
        }
        if(abs(off)>.91)continue;
        float b=dot(q,d);
        float h=pow2(.226f)-dot(cross(q,d),cross(q,d));
        if(h>0){
            float t=-b-sqrt(h);
            if(t>0&&t<hit.t)hit=Hit{t,1,.226,i,normalize(q+d*t)};
        }
        float3 aft=o-float3(0,.46,0);
        tube(hit,aft,d,0.,l.key.x+.14,.047,5,i);
        tube(hit,aft,d,l.key.x-.09,l.key.x+.09,.112,4,i);
        tube(hit,o,d,0.,z-.10,.285,2,i);
        tube(hit,o,d,z-.17,z-.04,.326,3,i);
        tube(hit,o,d,z-.08,z,.39,4,i);
    }
    if(hit.kind==0)return hall(eye,d,s.stage,k)+light;
    Lane l=s.lanes[hit.id];
    float3 point=eye+d*hit.t;
    float3 n=hit.normal;
    int kind=int(hit.kind);
    float delta=f-l.key.y;
    float pulse=step(0.,delta)*exp(-.066*max(0.f,delta));
    if(kind==1)return orb(n,d,s.stage.x,k,pulse,float(hit.id))+.44*light;
    float z=point.z;
    float crown=l.ball.w-.226-z;
    float rel=length(point.xy-l.ball.xy);
    float high=step(0.2f,fract(hit.kind));
    bool strike=kind==4&&z<l.ball.w+.1;
    float3 albedo=float3(.82,.41,.129);
    if(kind==3)albedo*=.11;
    if(kind==5||kind==6)albedo=mix(albedo,ecru,.19);
    if(kind==2){
        float banding=stroke(.009,.014,abs(crown-.225)-.018)+stroke(.011,.016,abs(z-.135)-.025);
        albedo=mix(albedo,1.6*sun,banding);
        float engraving=stroke(.002,.004,fract(crown*5.)-.5);
        albedo*=1.-.44*engraving;
    }
    if(high&&strike){
        float p=soft(.37,.39,rel);
        n=normalize(mix(n,float3((point.xy-l.ball.xy)/.39,0),p*.78));
    }
    float3 h=reflect(d,n);
    float3 env=studio(h,.089);
    float side=dot(n,normalize(float3(-.75,-.4,.55)));
    float theta=atan2(n.x+0.000001f,-n.y);
    float3 metal=albedo*(.018+.094*sat(side)+env*.35);
    metal+=albedo*.21*glow(7*(theta-.17));
    metal+=.08*tone(k)*glow((theta-.88)*8);
    float rough=hash(float2(floor(theta*6),floor(z*1600.)));
    metal*=.86+.25*rough;
    if(kind==2){
        float line=fract(theta*22);
        metal*=1.-.48*stroke(.018,.065,line-.5);
        metal*=.43+.57*soft(.18,.43,crown);
        metal+=albedo*.54*glow((crown-.196)*92);
        metal*=.58+.42*soft(.01,.37,z);
        metal+=.009*gold*glow((sin(point.z*32+theta*2.))*2);
    }
    if(strike){
        if(high){
            metal+=albedo*(.11+.18*pow2(sin(atan2(point.x-l.ball.x,point.y-l.ball.y)*3)));
            metal*=1.-.8*glow(rel*5)*glow((l.ball.z-l.ball.w)*2.9);
            metal+=.13*sun*glow((rel-.34)*172);
        }
        metal+=gold*(4.6*pulse+.73*glow(crown*212.));
    }
    if(kind==3)metal+=gold*(.76+4*pulse)*glow((crown-.13)*240);
    if(kind==4&&!strike)metal+=tone(k)*.68*glow((z-l.key.x)*74);
    return metal+light;
}
float3 ACES(float3 x){return saturate((x*(2.51*x+.03))/(x*(2.43*x+.59)+.14));}
float3 display(float3 x){
    x=ACES(max(float3(0),x));
    return select(x*12.92,1.055*pow(x,1.f/2.4f)-.055,x>.0031308);
}
kernel void expose(constant Config& c [[buffer(0)]],device const Shot* film [[buffer(1)]],
                   device half4* rgb [[buffer(2)]],uint2 g[[thread_position_in_grid]]){
    device const Shot& s=film[c.frame];
    float3 o=s.eye.xyz;
    float3 f=normalize(s.aim.xyz-o);
    float3 side=normalize(cross(f,float3(0,0,1)));
    float3 up=cross(side,f);
    float3 sum=0;
    float2 pix=(float2(g)+.5-float2(c.w,c.h)*.5)/float(c.h);
    for(int j=0;j<c.ns;j++){
        float2 jitter=float2(fract(.5+(j-(c.ns-1)*.5)*.75487767),(.5+j)/c.ns)-.5;
        float2 v=pix+jitter/float(c.h);
        float3 d=normalize(f*s.eye.w+v.x*side-v.y*up);
        float3 color=bank(o,d,s);
        if(d.z<0&&-o.z/d.z*d.y<o.y*(-1.)+4.5){
            float3 w=o-d*o.z/d.z;
            float2 uv=w.xy;
            float t=s.stage.x;
            float waves=noise(uv*float2(5,31)+float2(.45,.83)*t)+
                .45*noise(uv*float2(13,57)-float2(.32,-.56)*t);
            float2 wriggle=float2(.006*(waves-.75),.013*(waves-.75));
            for(int j=0;j<12;j++){
                float dt=(s.stage.y-s.lanes[j].key.y)/60.;
                float2 offset=uv-s.lanes[j].ball.xy;
                float r=length(offset);
                wriggle+=.009*offset/max(.01f,r)*sin(r*23.-dt*26.)*glow((r-1.24*dt)*2.3)*step(0.,dt);
            }
            float3 mirror=bank(float3(o.xy,-o.z),normalize(float3(d.xy,-d.z)+float3(wriggle.x,0,wriggle.y)),s);
            color=mix(color,float3(.004,.012,.015)+.29*mirror,1.-soft(-.38,.42,w.y-.046*w.x*w.x));
        }
        sum+=color;
    }
    float vignette=1.-.49*dot(pix,pix);
    rgb[g.y*c.w+g.x]=half4(half3(sum/c.ns*vignette),1);
}
kernel void glareH(constant Config& c [[buffer(0)]],device const half4* src [[buffer(2)]],
        device half4* dst [[buffer(3)]],uint2 g[[thread_position_in_grid]]){
    float3 a=0;
    float w=0;
    for(int j=-12;j<=12;j++){
        float tap=glow(j*.145);
        int ix=clamp(int(g.x)+int(round(j*c.w/1600.f)),0,c.w-1);
        a+=max(float3(0),min(float3(src[g.y*c.w+ix].xyz),4.f)-.43)*tap;
        w+=tap;
    }
    dst[g.y*c.w+g.x]=half4(half3(a/w),1);
}
kernel void glareV(constant Config& c [[buffer(0)]],device const half4* src [[buffer(3)]],
        device half4* dst [[buffer(4)]],uint2 g[[thread_position_in_grid]]){
    float3 a=0;
    float w=0;
    for(int j=-10;j<=10;j++){
        float tap=glow(j*.155);
        int iy=clamp(int(g.y)+int(round(j*c.w/1710.f)),0,c.h-1);
        a+=float3(src[iy*c.w+g.x].xyz)*tap;
        w+=tap;
    }
    dst[g.y*c.w+g.x]=half4(half3(a/w),1);
}
float4 fetch(device const uchar4* pixels,device const Sprite& item,int2 p){
    p=clamp(p,int2(0),int2(item.w-1,item.h-1));
    float4 color=float4(pixels[item.offset+p.y*item.w+p.x])*(1./255.);
    return float4(color.xyz*color.w,color.w);
}
kernel void printImage(constant Config& c [[buffer(0)]],device const Shot* film [[buffer(1)]],
        device const half4* im [[buffer(2)]],device const half4* bloom [[buffer(4)]],
        device const int2* hd [[buffer(5)]],device const Sprite* layers [[buffer(6)]],
        device const uchar4* pixels [[buffer(7)]],device uchar4* out [[buffer(8)]],
        uint2 g[[thread_position_in_grid]]){
    uint i=g.y*c.w+g.x;
    device const Shot& s=film[c.frame];
    float2 p=(float2(g)+.5)*(1920.f/c.w);
    float3 col=display(float3(im[i].xyz)+float3(bloom[i].xyz)*.205);
    float3 base=float3(.015,.026,.036);
    float dusk=(.89*(1.-soft(86.,231.,p.y))+.94*soft(751.,958.,p.y));
    col=mix(base,col,(1.-dusk)*s.stage.z);
    float t=s.stage.y;
    bool late=s.aim.w==1.;
    float end=late?540.:480.;
    float alpha=soft(0.,20.,t)*(1.-soft(end-20.,end,t));
    if(s.stage.z==1&&alpha>0&&p.y>=868&&p.y<=982){
        float x0=494.,x1=1554.,rate=(x1-x0)/460.;
        float baseY=910.;
        float play=x0+rate*min(460.f,t);
        float3 beat=float3(.77,.83,.87);
        float3 accent=late?float3(1.,.53,.28):float3(.33,.94,.87);
        float3 comp=col;
        float line=abs(abs(p.y-930.)-20.);
        comp=mix(comp,beat,.25*stroke(.35,1.25,line)*band(x0,x1,1.,p.x));
        comp+=beat*.74*stroke(.38,1.37,p.x-play)*band(895.,965.,1.,p.y);
        for(int j=0;j<12;j++){
            float4 key=s.lanes[j].key;
            for(int m=0;m<2;m++){
                float event=m==0?key.z:key.y;
                float2 pos=float2(x0+rate*event,910+40*m);
                float rad=length(p-pos);
                float flash=step(event,t)*exp(-max(0.f,t-event)*.10);
                float3 ink=m==0?beat:accent;
                comp=mix(comp,ink,stroke(4+flash*4,5.6+flash*4,rad)*(t>=event?1.:.39));
                comp+=ink*.51*flash*glow(rad*.055);
            }
        }
        col=mix(col,comp,alpha);
    }
    int2 head=hd[c.frame];
    for(int j=0;j<head.y;j++){
        device const Sprite& item=layers[head.x+j];
        float2 q=p*2-float2(item.x,item.y);
        if(q.x<0||q.y<0||q.x>=item.w||q.y>=item.h)continue;
        q-=.5;
        int2 a=int2(floor(q));float2 h=fract(q);
        float4 b=mix(mix(fetch(pixels,item,a),fetch(pixels,item,a+int2(1,0)),h.x),
                     mix(fetch(pixels,item,a+int2(0,1)),fetch(pixels,item,a+int2(1,1)),h.x),h.y);
        col=col*(1-b.w*item.opacity)+b.xyz*item.opacity;
    }
    float grain=hash(float2(g)+float2((c.frame*13)%193,(c.frame*17)%151))-.5;
    col+=grain*(.010+.014*col.y);
    col*=s.stage.w;
    out[i]=uchar4(uchar3(round(saturate(col)*255.f)),255);
}
