#include <metal_stdlib>
using namespace metal;
struct Camera{float4 origin,right,up,back,ball[5],start[5],time,style,dims;};
struct Config{int w,h,spp,frame;float opacity,ty,shade,level;int x,y,tw,th;};
constant float PI=3.14159265359;
constant float3 brass=float3(1,.58,.22);
constant float3 ice=float3(.41,.78,.94);
constant float3 gold=float3(1,.49,.098);
constant float3 aqua=float3(.008,.81,1.05);
constant float3 milk=float3(1,.92,.71);
float sat(float x){return clamp(x,0.f,1.f);}
float sq(float x){return x*x;}
float gauss(float x){return exp2(-x*x);}
float hash12(float2 p){float3 z=fract(float3(p.x,p.y,p.x)*float3(.1031,.1030,.0973));z+=dot(z,z.yzx+33.33f);return fract((z.x+z.y)*z.z);}
float noise(float2 p){float2 f=fract(p);p=floor(p);f=f*f*(3-2*f);return mix(mix(hash12(p),hash12(p+float2(1,0)),f.x),mix(hash12(p+float2(0,1)),hash12(p+1),f.x),f.y);}
float softbox(float2 v,float2 width,float soft){
    float2 e=abs(v)-width;return 1.-smoothstep(-soft,soft,max(e.x,e.y));
}
// Studio environment in reflection space. Soft rectangular sources, flags and strip lights.
float3 studio(float3 v,float rough,float t){
    float a=atan2(v.x,-v.y),b=v.z;
    float r=.017+rough;
    float3 col=.009+.015*ice;
    col+=.11*ice*smoothstep(-.12,.52,b);
    col+=.16*milk*gauss((b+.58)*4.9);
    col*=.13+.87*smoothstep(.02,.22,abs(b+.18));
    col+=9.5*float3(1,.91,.8)*softbox(float2(a+1.13,b-.49),float2(.20,.44),r);
    col+=2.5*float3(1,.85,.66)*softbox(float2(a+.84,b-.47),float2(.033,.46),r*.65);
    col+=4.6*ice*softbox(float2(a-1.77,b-.31),float2(.29,.51),r);
    col+=9.*ice*softbox(float2(a-2.18,b-.05),float2(.037,.72),r*.72);
    col+=11.*float3(1,.52,.17)*softbox(float2(a+2.48,b-.08),float2(.12,.71),r);
    col+=2.*gold*softbox(float2(a-.56,b+.47),float2(.51,.034),r);
    col+=3.1*milk*softbox(float2(a+.09,b-.8),float2(.62,.054),r);
    col+=3.9*float3(.85,.93,1)*smoothstep(.92-r*.6,.97+r*.2,b);
    col+=.24*ice*gauss((a-.36*sin(t*.29))*3.)*gauss((b-.18)*6);
    col+=1.5*ice*gauss((b+.86)*16)*gauss((a+1.6)*.9);
    col+=milk*4.1*gauss((abs(a)-3.12)*9)*gauss((b-.19)*1.9);
    return col;
}
struct Hit{float d;float3 n;float3 col;float focus;};
float3 finishMetal(float3 n,float3 ray,float3 tint,float rough,float t){
    float3 refl=reflect(ray,n);
    float f=pow(sat(1+dot(n,ray)),4.f);
    return studio(refl,rough,t)*mix(tint,float3(1),f)+(.012+f*.34)*tint;
}
void rail(thread Hit& hit,float3 p,float3 d,float3 a,float3 v,float L,float3 center,float t,float radius,float glow,bool blue){
    float3 q=p-a;
    float ad=dot(v,d);
    float den=max(.0000001f,1-ad*ad);
    float3 s=cross(v,d)*rsqrt(den);
    float y=dot(s,q);
    if(abs(y)>.029)return;
    float qa=dot(q,v),qd=dot(q,d);
    float td=(qa*ad-qd)/den;
    float loc=qa+ad*td;
    if(loc<-.205||loc>L+.205)return;
    for(int m=0;m<3;m++){
        float R=m==0?radius:m==1?.022:.028;
        if(abs(y)>R)continue;
        float lo=m==0?-.118:m==1?.060:.115;
        float hi=m==0?L+.118:m==1?.115:.131;
        if(m>0){
            if(loc<L*.5){float x=lo;lo=-hi;hi=-x;}
            else{lo+=L;hi+=L;}
        }
        float dt=sqrt(max(0.f,(R*R-y*y)/den));
        float tt=td-dt,z=qa+tt*ad;
        float3 n;
        if(z<lo||z>hi){
            if(abs(ad)<.00001)continue;
            tt=((ad<0?hi:lo)-qa)/ad;
            if(tt<td-dt||tt>td+dt)continue;
            n=ad<0?v:-v;
        }else n=normalize(y*s-dt*(d-ad*v));
        if(tt>=hit.d)continue;
        float3 pp=p+d*tt;
        float zz=abs(dot(pp-a,v));if(loc>L*.5)zz=abs(dot(pp-a,v)-L);
        float3 col=finishMetal(n,d,brass,.092,t);
        if(m==0){
            float edge=pow(abs(y/R),3.f);
            float light=.55+.45*sat(dot(n,normalize(float3(-.6,-.7,.8))));
            float glint=gauss((z/L-.5-.48*cos(1.4*t+L))*33);
            col=(.31*col+milk*light*(.145+.15*edge+.67*glint))*(.24+.76*smoothstep(.052,.102,distance(center,pp)));
        }else if(m==1){
            col+=brass*.07;
            if(abs(zz-.0915)<.0026)col=(blue?aqua:gold)*(2.9+12.*glow);
            if(abs(zz-.080)<.0011||abs(zz-.085)<.001)col*=.15;
        }else col=col*.22+.007*ice;
        hit.d=tt;hit.n=n;hit.col=col;hit.focus=abs(tt);
    }
}
// The ball is clipped at the two contact rims. Rays entering the
// 11 mm bore can reach its inner liner or the 9 mm rod.
void sphere(thread Hit &hit,float3 p,float3 d,float3 c,float R,float3 v,float t,bool blue,float glow){
    float3 m=p-c;
    float b=dot(m,d);
    float3 planar=m-d*b;
    float z=R*R-dot(planar,planar);
    if(z<0)return;
    float dep=-b-sqrt(z);
    if(dep>=hit.d)return;
    float3 n=normalize(planar-sqrt(z)*d);
    float a=dot(n,v);
    if(abs(a)*R>.060){
        float3 w=m-dot(v,m)*v,h=d-dot(v,d)*v;
        float f=dot(h,h),q=dot(h,w);
        float gap=q*q-f*(dot(w,w)-.011*.011);
        if(gap<=0||f<.0000001)return;
        dep=(-q+sqrt(gap))/f;
        if(abs(dot(m+d*dep,v))>.060||dep>=hit.d)return;
        n=-normalize(w+h*dep);
        hit.d=dep;hit.n=n;hit.col=finishMetal(n,d,brass,.18,t)*.18+brass*.028;hit.focus=abs(dep);
        return;
    }
    float3 r=reflect(d,n);
    float rim=pow(sat(1-dot(n,-d)),3.f);
    float3 col;
    float side=abs(a);
    float3 material=blue?aqua:milk;
    if(side>.858){
        float edge=side-.858;
        float3 nn=normalize(n+(v-a*n)*sign(a)*(.24*cos(55*edge)+.051*cos(369*edge)));
        col=finishMetal(nn,d,brass,.079,t)+.065*brass;
        if((edge<.009)||(edge>.037&&edge<.045)||edge>.116)col*=.105;
        if(edge>.077&&edge<.089)col=material*(.48+glow*2.4)+.17*col;
        col*=.965+.035*sq(cos(1930*edge));
    }else{
        float3 tint=blue?float3(.004,.415,.60):float3(.77,.854,.937);
        float h=dot(n,normalize(float3(-.63,-.4,.55)));
        col=finishMetal(n,d,tint,blue?.06:.034,t);
        if(blue){
            float3 tcol=float3(.002,.155,.234);
            float tri=.41+.31*sq(n.x)+.3*pow(sat(h),2.f);
            col+=tcol*(tri+.38*rim+.51*gauss((n.z+.51)*4.));
            col+=float3(.006,.065,.123)*pow(sat(-n.x+n.z*.42),2.f);
            col+=float3(.72,1,1)*.25*pow(sat(dot(r,normalize(float3(-1.,-.83,1.1)))),92.f);
            col+=float3(.03,1,1)*.73*rim;
        }else{
            col+=milk*.17*pow(sat(h),3.f)+ice*.075*pow(sat(n.x*.8+n.z*.2),3.f);
            col+=.51*ice*rim;
        }
        if(abs(side-.80)<.009)col=mix(col,.53*brass,.80);
        if(abs(side-.774)<.004)col*=.29;
        if(abs(side-.825)<.003)col*=.37;
        float glint=gauss((r.x+.55)*45)*gauss((r.z-.59)*45);
        col+=glint*10*milk;
        float wireReflection=gauss(dot(r,normalize(cross(v,n)))/.055);
        col*=1.-.20*wireReflection*smoothstep(.25,.63,side)*smoothstep(0.,.06,dot(r,v)*a);
    }
    col+=glow*material*(.12+.68*rim);
    hit.d=dep;hit.n=n;hit.col=col;hit.focus=abs(dep);
}
float3 hall(float3 p,float3 d,float t,float uvx){
    float a=atan2(-d.x,d.y);
    float u=dot(p,float3(d.y,-d.x,0))+a*1.95;
    float z=p.z;
    float v=u-.34*z;
    float grain=noise(float2(v*4,z*.47));
    float ribs=pow(sat(.5+.5*sin(u*29)),4.f);
    float3 col=float3(.0018,.0044,.0066);
    col+=ice*(.005+.018*grain+.006*ribs)*gauss((z-1.6)*.85);
    col+=float3(.09,.72,.77)*gauss((v+.97)*1.38)*gauss((z-1.98)*.72)*(.064+.062*grain);
    col+=float3(.19,.57,.65)*.018*gauss((v+1.6)*5);
    col+=brass*.049*gauss((u-1.32)*2.9)*gauss((z-.85)*1.27);
    for(int i=0;i<3;i++){
        float k=i*2.33;
        float x=u+1.83-k;
        col+=mix(ice,brass,float(i%2))*.055*gauss(x*14)*gauss((z-1.)*.75);
    }
    return col;
}
void dial(thread Hit& hit,float3 p,float3 d,float t,float px){
    if(d.y<.001)return;
    float dep=(.83-p.y)/d.y;
    if(dep>=hit.d)return;
    float2 m=(p+dep*d).xz-float2(0,1);
    float radius=length(m);
    float r=radius-.16;
    if(r<1.06||r>1.21)return;
    float a=atan2(m.x,m.y);
    float ir=abs(fract(120*a/(2*PI)+.5)-.5)*(.05236*r);
    float maj=abs(fract(24*a/(2*PI)+.5)-.5)*(.2618*r);
    float3 axis=float3(m.x,0,m.y)/radius;
    float3 col=0;
    float fade=.52+.48*sq(cos(a*2+.52));
    if(r<1.11){
        if(ir>.0021||r<(maj<.006?1.072:1.096))return;
        col=brass*(.54+.4*sq(sin(3*a)));
    }else{
        float u=(r-1.16)/.022;
        if(abs(u)>1){
            if(abs(r-1.108)<.0045)u=(r-1.114)/.0045;
            else if(abs(r-1.197)<.005)u=(r-1.197)/.005;
            else return;
        }
        float3 n=normalize(float3(0,-sqrt(max(.001f,1-u*u)),0)+axis*u);
        col=finishMetal(n,d,brass,.19,t)*.65+brass*.075;
        if(abs(u)<.47&&r>1.136&&r<1.184)col*=.165;
        if(r>1.149&&r<1.171)col+=.14*brass*gauss(maj/.01);
    }
    hit.d=dep;hit.col=col*fade*.86;hit.focus=abs(dep);
}
void baseplate(thread Hit& hit,float3 p,float3 d,float t){
    // The cylindrical edge is visible even in the level front view.
    float a=dot(d.xy,d.xy), b=dot(p.xy,d.xy)/a;
    float2 mid=p.xy-b*d.xy;
    float ds=dot(mid,mid);
    if(ds<1.44*1.44){
        float front=-b-sqrt((1.44*1.44-ds)/a);
        float z=p.z+d.z*front;
        if(front<hit.d&&z>=-.35&&z<=-.21){
            float3 n=normalize(float3(p.xy+front*d.xy,0));
            float3 k=finishMetal(n,d,brass,.22,t);
            hit.d=front;hit.focus=abs(front);
            hit.col=(z>-.235&&z<-.227)?k*.60+.13*brass:k*.029+ice*.014;
        }
    }
    if(d.z>-.001)return;
    float dep=(-.21-p.z)/d.z;
    if(dep>=hit.d)return;
    float3 pos=p+dep*d;
    float r=length(pos.xy);
    float3 c=ice*.024;
    if(r<1.44){
        c+=.018*studio(reflect(d,float3(0,0,1)),.4,t)*(.35+.65*gauss(r));
        c+=brass*.12*gauss((r-1.28)*460);
        c+=brass*.4*gauss((r-1.32)*240);
        c+=.016*ice*noise(pos.xy*float2(68.,6.));
        c*=.51+.49*smoothstep(.04,.3,abs(pos.x));
        if(r>1.424)c=brass*.28;
    }else return;
    hit.d=dep;hit.col=c;hit.focus=abs(dep);
}
float3 dust(float2 p,float t,float az,float scale){
    float3 sum=0;
    for(int i=0;i<3;i++){
        float2 c=(p*scale+float2(.4*az,-t*.007)*float(i+1)+float2(.021*cos(t*.25+i),.03*t*.08))*float(6+7*i);
        float2 a=floor(c);
        float w=hash12(a);
        float2 delta=fract(c)-.12-.76*float2(hash12(a+14),hash12(a+4));
        float rad=(i==0?.044:.013)*(.4+w);
        float h=gauss(length(delta)/rad);
        sum+=mix(ice,brass,w)*h*sq(w)*(.25+.75*sq(sin(t*.48+83*w)))*(i==0?.072:.42);
    }
    return sum;
}
void support(thread Hit &hit,float3 p,float3 d,float3 f,float t,float R){
    float2 m=p.xy-f.xy;
    float a=dot(d.xy,d.xy);
    float b=dot(d.xy,m)/a;
    float2 mid=m-b*d.xy;
    float ds=dot(mid,mid);
    if(ds>R*R*3.61)return;
    for(int i=0;i<3;i++){
        float r=R*(i==0?1.f:i==1?1.52f:1.9f);
        if(ds>=r*r)continue;
        float dep=-b-sqrt((r*r-ds)/a);
        float z=p.z+dep*d.z;
        float cap=i==0?f.z:i==1?-.166f:-.195f;
        float3 n=normalize(float3(m+d.xy*dep,0));
        if(z>cap&&d.z<-.001){
            dep=(cap-p.z)/d.z;
            if(length(m+d.xy*dep)>r)continue;
            n=float3(0,0,1);z=cap;
        }
        if(z<-.21||z>cap||dep>hit.d)continue;
        hit.d=dep;hit.focus=abs(dep);hit.col=.012*ice+finishMetal(n,d,brass,.17,t)*((i==0||i==2||z>-.174)?.61f:.08f);
    }
}
float ssLine(float2 p,float2 a,float2 b,float r){
    float2 t=b-a;
    float2 m=p-a-t*sat(dot(p-a,t)/max(dot(t,t),1.e-11f));
    return gauss(length(m)/r);
}
float3 filament(float2 p,float R,float alpha,float unit,float3 tint,float time,float drawing){
    if(alpha<.0001||R<=.000008)return 0;
    float2 u=p-float2(0,R);
    float dist=abs(length(u)-R);
    float angle=atan2(u.x,u.y);
    float arc=1.-smoothstep(.0,.145,abs(angle)/PI-alpha*1.17+.16);
    float shine=gauss(sin(angle-.28*time)*6.);
    float line=gauss(dist/(unit*(1.94-.65*drawing)));
    float3 core=(tint*2.55+float3(.24))*line;
    float3 bloom=tint*(.26*gauss(dist/(unit*6.6))+.086*gauss(dist/(unit*16.5)));
    return (core+bloom)*(1+shine*.49)*alpha*arc;
}
float3 measure(float2 p,float2 s,float2 e,float amount,float phase,float unit,bool down){
    if(amount<=.00001)return 0;
    float L=length(e-s);
    float2 v=(e-s)/L;
    float2 n=float2(-v.y,v.x);if(n.y<0)n=-n;
    float z=down?.09:.084;
    float2 a=s+n*z,b=e+n*z;
    float k=1.25*unit;
    float3 c=milk*.83*ssLine(p,a,b,k);
    for(int i=0;i<2;i++){
        float2 q=i?s:e;
        float2 dir=i?v:-v;
        float2 tip=q+z*n;
        float3 ink=i?milk:aqua;
        c+=ink*.57*ssLine(p,q+.007*n,q+n*(z+.005),k*.74);
        c+=ink*ssLine(p,tip,tip+.004*dir+.002*n,k);
        c+=ink*ssLine(p,tip,tip+.004*dir-.002*n,k);
        float r=length(p-q);
        c+=ink*(2.9*gauss(r/(k*2.8))+.42*gauss(r/(k*7)));
        c+=ink*gauss((r-.0028)/k);
    }
    float2 d=p-(phase>.5?s:e);
    float ang=atan2(d.x,d.y);
    float seg=smoothstep(-.4,.15,cos(ang*76.));
    float h=abs(length(d)-.061);
    c+=milk*seg*(.82*gauss(h/(k*.85))+.096*gauss(h/(k*3.9)));
    return c*amount;
}
float3 gaugeBracket(float2 p,float a,float b,float unit){
    float3 c=0;
    float2 x=float2(0,a),y=float2(0,b);
    float2 shift=float2(39*unit,0);
    c+=milk*.8*ssLine(p,x+shift,y+shift,unit);
    c+=aqua*(.55*ssLine(p,y,y+shift*1.22,unit*.85)+2.8*gauss(distance(p,y)/(unit*4)));
    c+=gold*(.66*ssLine(p,x,x+shift*1.22,unit*.85)+3.*gauss(distance(p,x)/(unit*4)));
    return c;
}
float3 tracing(float2 p,device const Camera &c,float unit){
    // A sectional drawing of the projected centers. Dots have a fixed
    // screen footprint. Rings are the actual recorded meter readings.
    float3 k=float3(.0026,.0088,.014);
    k+=ice*.014*gauss(length(p-float2(0,c.back.w))/(unit*440));
    float h=c.origin.w>1.03?.05:.025;
    float2 lines=abs(fract(p/h+.5)-.5)*h;
    k+=ice*.009*(gauss(lines.x/(.61*unit))+gauss(lines.y/(.61*unit)));
    k+=ice*.062*gauss(p.x/(.68*unit))+.032*milk*gauss(p.y/unit);
    for(int i=0;i<5;i++){
        float2 a=c.start[i].xz;
        float2 u=c.ball[i].xz;
        float3 tint=i?gold:aqua;
        k+=tint*(.034*ssLine(p,float2(0),a,.83*unit)+.094*ssLine(p,float2(0),u,1.07*unit));
    }
    return k;
}
float4 sampleScene(device const Camera &c,float2 xy,float px,float2 jitter,float3 bg){
    float3 d=-c.back.xyz;
    float3 p=c.origin.xyz+c.right.xyz*xy.x+c.up.xyz*xy.y;
    float t=c.time.x;
    float schema=c.style.y;
    float unit=c.origin.w/1920.f;
    d=normalize(d+jitter.x*c.right.xyz+jitter.y*c.up.xyz);
    Hit hit={150,float3(0),bg,2.};
    if(schema<.99999){
        dial(hit,p,d,t,px);
        baseplate(hit,p,d,t);
        support(hit,p,d,float3(0,.83,-.156),t,.044);
        for(int i=0;i<5;i++){
            float3 a=float3(0,c.start[i].y,0);
            float3 v=c.start[i].xyz-a;
            float L=length(v);v/=L;
            float3 center=c.ball[i].xyz;
            float pulse=i==0?c.style.w:c.style.z;
            support(hit,p,d,a-.1225*v,t,.018);
            rail(hit,p,d,a,v,L,center,t,c.start[i].w,pulse,i==0);
            sphere(hit,p,d,center,c.ball[i].w,v,t,i==0,pulse);
        }
    }
    float3 color=hit.col;
    if(schema>.00001)color=mix(color,tracing(p.xz,c,unit),schema);
    if(c.up.w>0||c.time.w>0){
        float fade=mix(hit.d<.67&&hit.d>-1.25?.043:1.,1.,schema);
        color+=filament(p.xz,c.back.w,c.up.w,unit,gold,t,schema)*fade;
        color+=filament(p.xz,c.time.z,c.time.w,unit,aqua,t+2.4,schema)*fade;
        float dots=smoothstep(43.73,45.,t)*(1-smoothstep(61.68,61.70,t));
        if(dots>0){
            for(int i=0;i<5;i++){
                float rr=length(p.xz-c.ball[i].xz)/unit;
                float3 tint=i==0?aqua:gold;
                float z=mix(3.,8.,schema);
                float cover=1.-smoothstep(z+1.,z+2.1,rr);
                color=mix(color,milk*.49+tint*2.7,cover*dots);
                color+=tint*dots*(.21*gauss(rr/(z*2))+schema*.086*gauss(rr/(z*4)));
            }
        }
    }
    if(t>58.15&&t<61.7){
        float2 u=c.ball[0].xz;
        float2 v=normalize(u);
        float2 n=float2(-v.y,v.x);
        float2 o=n*.016;
        float a=smoothstep(58.25,58.73,t)*(1.-smoothstep(61.45,61.69,t));
        float f=ssLine(p.xz,o,u+o,1.11*unit)*.82;
        f+=ssLine(p.xz,n*.004,n*.020,unit)*.61;
        f+=ssLine(p.xz,u+n*.004,u+n*.020,unit)*.61;
        for(int i=0;i<2;i++){
            float2 h=o+(i?u:float2(0));
            float2 l=v*(i?-.003:.003);
            f+=ssLine(p.xz,h,h+l+.0017*n,unit);
            f+=ssLine(p.xz,h,h+l-.0017*n,unit);
        }
        color+=f*a*milk;
    }
    if(c.dims.z>.0001)color+=gaugeBracket(p.xz,c.back.w,c.time.z,unit)*c.dims.z;
    if(c.dims.x>.0001)color+=measure(p.xz,float2(-.8,.4),float2(-.85,.4),c.dims.x,c.style.x,unit,false);
    if(c.dims.y>.0001)color+=measure(p.xz,float2(-.85,.4),float2(-272.f/353.f,128.f/353.f),c.dims.y,c.style.x-1,unit,true);
    return float4(color,min(hit.focus,2.f));
}
kernel void imagePass(device const Camera* frames [[buffer(0)]],constant Config& cfg [[buffer(1)]],device half4* im [[buffer(6)]],uint2 gid [[thread_position_in_grid]]){
    device const Camera& c=frames[cfg.frame];
    float2 unit=(float2(gid)+.5)/float2(cfg.w,cfg.h);
    float2 uv=float2(unit.x-.5,(.5-unit.y)*.5625);
    float t=c.time.x;
    float px=c.origin.w/cfg.w;
    float2 st=uv*c.origin.w;
    float3 p=c.origin.xyz+c.right.xyz*st.x+c.up.xyz*st.y;
    float3 bg=hall(p,-c.back.xyz,t,uv.x);
    float4 col=0;
    float2 s=fract(float2(hash12(float2(gid)),hash12(float2(gid)+483)));
    for(int k=0;k<cfg.spp;k++){
        float2 sub=fract(float2(.754877666,.56984029)*k+.33+.18*s)-.5;
        float angle=(k*.6180339+s.x)*2*PI;
        float2 lens=float2(cos(angle),sin(angle))*sqrt((k+s.y)/float(cfg.spp))*c.right.w*.00029;
        col+=min(sampleScene(c,st+px*sub,px,lens,bg),float4(11));
    }
    col/=float(cfg.spp);
    float3 motes=dust(uv,t,c.back.x,.51+.42*c.origin.w);
    col.xyz+=motes*.47*(1.-c.style.y);
    float pulse=max(c.style.z,c.style.w);
    if(pulse>.001){
        float3 k=gold*c.style.z+aqua*c.style.w;
        float2 cen=float2(dot(-c.origin.xyz,c.right.xyz),dot(-c.origin.xyz,c.up.xyz));
        float2 x=(st-cen)/c.origin.w;
        if(c.style.y>.5){
            col.xyz+=k*(1.4*gauss(length(x)*28)+.28*gauss(length(x)*9.)+.056*gauss(x.y*184)*gauss(x.x*3.7));
        }else{
            for(int i=0;i<5;i++){
                float3 stop=float3(0,c.start[i].y,0)-c.origin.xyz;
                float2 delta=(st-float2(dot(stop,c.right.xyz),dot(stop,c.up.xyz)))/c.origin.w;
                col.xyz+=(i==0?aqua*c.style.w:gold*c.style.z)*(.47*gauss(length(delta)*26)+.048*gauss(length(delta)*11.));
            }
            col.xyz+=k*(.014+.057*gauss(x.y*44.)*gauss(x.x*2.));
        }
    }
    float vign=1.-.62*smoothstep(.18,.61,length(uv*float2(1,1.29)));
    col.xyz*=vign;
    im[gid.y*cfg.w+gid.x]=half4(col);
}
// A shallow macro lens. The second pass filters only out-of-focus samples.
kernel void lensPass(device const Camera* frames [[buffer(0)]],constant Config& c [[buffer(1)]],device const half4 *src [[buffer(6)]],device half4* dst [[buffer(2)]],uint2 g [[thread_position_in_grid]]){
    device const Camera& a=frames[c.frame];
    int idx=g.y*c.w+g.x;
    float4 val=float4(src[idx]);
    float coc=min(20.f,max(0.f,val.a-.045f)*a.right.w*2.f)*(c.w/1920.f);
    if(coc<.48){dst[idx]=half4(val);return;}
    float3 acc=val.rgb;
    float total=1;
    int count=coc<3?12:46;
    float angle=hash12(float2(g))*PI*2;
    for(int i=0;i<count;i++){
        angle+=2.399963;
        float2 offset=float2(cos(angle),sin(angle))*coc*sqrt((i+.5f)/count);
        int2 xy=clamp(int2(g)+int2(round(offset)),int2(0),int2(c.w-1,c.h-1));
        float4 v=float4(src[xy.y*c.w+xy.x]);
        float weight=smoothstep(.04f,.20f,v.a)*smoothstep(-.36f,-.02f,v.a-val.a)*1.6;
        total+=weight;acc+=weight*v.rgb;
    }
    dst[idx]=half4(half3(acc/total),1);
}
kernel void vertical(constant Config &c [[buffer(1)]],device const half4 *im [[buffer(2)]],device half4* tmp [[buffer(3)]],uint2 g [[thread_position_in_grid]]){
    int pos=g.y*c.w+g.x;
    float3 bloom=0;
    float amount=0;
    for(int j=-12;j<=12;j++){
        float f=j/12.f;
        int y=clamp(int(g.y)+int(round(f*abs(f)*.019*c.w)),0,c.h-1);
        float3 color=float3(im[y*c.w+g.x].xyz);
        float w=gauss(f*1.55);
        bloom+=w*max(color-.13,float3(0));amount+=w;
    }
    tmp[pos]=half4(half3(bloom/amount),1);
}
float3 grade(float3 x){
    x=max(float3(0),x-.002)*.96;
    float3 film=(x*(2.51*x+.03))/(x*(2.43*x+.59)+.14);
    return pow(clamp(film,0.f,1.f),float3(.48));
}
kernel void finishPass(constant Config& c [[buffer(1)]],device const half4* im [[buffer(2)]],device const half4* tmp [[buffer(3)]],device uchar4* out [[buffer(4)]],device const uchar4* title [[buffer(5)]],uint2 g [[thread_position_in_grid]]){
    int pos=g.y*c.w+g.x;
    float3 bloom=0;
    float amount=0;
    for(int j=-12;j<=12;j++){
        float f=j/12.f;
        int x=clamp(int(g.x)+int(round(f*abs(f)*.019*c.w)),0,c.w-1);
        float w=gauss(f*1.55);
        bloom+=w*float3(tmp[g.y*c.w+x].xyz);amount+=w;
    }
    float3 col=float3(im[pos].xyz)+.16*bloom/amount;
    float t=c.frame/30.f;
    float2 uv=(float2(g)+.5)/float2(c.w,c.h);
    float3 base=grade(col);
    if(c.opacity>.0001){
        float shade=0.;
        if(c.shade==1.)shade=1.-smoothstep(.19,.54,uv.x);
        if(c.shade==2.)shade=smoothstep(.43,.68,uv.x);
        if(c.shade==3.)shade=1.-smoothstep(.18,.40,uv.y);
        if(c.shade==5.)shade=1.-smoothstep(.43,.65,uv.x);
        if(c.shade==4.)shade=smoothstep(.55,.84,uv.y);
        base*=1.-shade*c.level*min(1.f,c.opacity*1.45f);
        float2 q=uv*float2(3840,2160)-float2(c.x,c.y+c.ty)-.5;
        int2 ij=int2(floor(q));
        float2 z=fract(q);
        if(ij.x>=0&&ij.y>=0&&ij.x<c.tw-1&&ij.y<c.th-1){
            int at=ij.y*c.tw+ij.x;
            float4 a=mix(float4(title[at]),float4(title[at+1]),z.x);
            float4 b=mix(float4(title[at+c.tw]),float4(title[at+c.tw+1]),z.x);
            float4 text=mix(a,b,z.y)/255.f;
            base=mix(base,text.xyz,text.w*c.opacity);
        }
    }
    float grain=hash12(float2(g)+float2(31*c.frame%317,13*c.frame%87))-.5;
    base+=.011*grain;
    float fade=smoothstep(0.f,.66f,t)*(1-smoothstep(95.14f,95.94f,t));
    out[pos]=uchar4(uchar3(clamp(base*fade*255+.5,0.f,255.f)),255);
}
