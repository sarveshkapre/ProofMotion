// The Broken Circle. Local deterministic Metal render of Blender shot data.
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <charconv>
#include <vector>
#include <array>
#include <algorithm>
#include <chrono>
#include <fstream>
#include <cstring>
using namespace std;

struct Config{int w,h,spp,frame;float opacity,ty,shade,level;int x,y,tw,th;};
struct Card{int first,last;float fade,shift,shade,level;int x,y,w,h;id<MTLBuffer> data;};
static NSData *readFile(NSString *path){
  NSData *d=[NSData dataWithContentsOfFile:path]; if(!d){NSLog(@"Missing %@",path);exit(1);}return d;
}
static float smooth(float v){float x=fmaxf(0,fminf(1,v));return x*x*(3-2*x);}
static int number(const char *arg){
  int v=0;
  const char *end=arg+strlen(arg);
  auto result=std::from_chars(arg,end,v);
  return result.ec==std::errc{} && result.ptr==end && v>=0 ? v : -1;
}
int main(int argc,const char**argv){@autoreleasepool{
  if(argc<5||(strcmp(argv[3],"frames")!=0&&argc!=6)){fprintf(stderr,"usage: render width samples first end-exclusive step | render width samples frames f0 [f1 ...]\n");return 1;}
  int w=number(argv[1]),ns=number(argv[2]);
  if(w<32||w>3840||w%16||ns<1||ns>64)return 1;
  int h=w*9/16;
  vector<int> ids;
  if(strcmp(argv[3],"frames")==0){
    for(int j=4;j<argc;j++)ids.push_back(number(argv[j]));
  }else{
    int from=number(argv[3]),to=number(argv[4]),step=number(argv[5]);
    if(from<0||step<1||to>2880||from>=to)return 1;
    for(int i=from;i<to;i+=min(step,2880))ids.push_back(i);
  }
  for(int f:ids)if(f<0||f>=2880)return 1;
  id<MTLDevice> dev=MTLCreateSystemDefaultDevice();
  if(!dev){fprintf(stderr,"Metal device unavailable\n");return 2;}
  id<MTLCommandQueue> queue=[dev newCommandQueue];
  NSString *src=[[NSString alloc] initWithData:readFile(@"film/circle.metal") encoding:NSUTF8StringEncoding];
  NSError *err=nil;
  MTLCompileOptions *opts=[MTLCompileOptions new];
  id<MTLLibrary> lib=[dev newLibraryWithSource:src options:opts error:&err];
  if(err||!lib)NSLog(@"%@",err);if(!lib)return 3;
  id<MTLComputePipelineState> pipes[4]; int k=0;
  for(NSString *name in @[@"imagePass",@"lensPass",@"vertical",@"finishPass"]){
    pipes[k]=[dev newComputePipelineStateWithFunction:[lib newFunctionWithName:name] error:&err];
    if(!pipes[k++]){NSLog(@"%@",err);return 4;}
  }
  auto alloc=[&](size_t bytes){
    id<MTLBuffer> v=[dev newBufferWithLength:bytes options:MTLResourceStorageModeShared];
    if(!v){fprintf(stderr,"allocation failed\n");exit(5);}return v;
  };
  auto load=[&](NSString *path){NSData *d=readFile(path);auto v=alloc(d.length);memcpy(v.contents,d.bytes,d.length);return v;};
  id<MTLBuffer> cam=load(@"build/camera.bin");if(cam.length!=2880*272)return 6;
  id<MTLBuffer> blank=alloc(16);memset(blank.contents,0,16);
  vector<Card> cards;Card c;int index=0;
  ifstream sheet("build/cards.txt");
  if(!sheet)return 7;
  while(sheet>>c.first>>c.last>>c.fade>>c.shift>>c.shade>>c.level>>c.x>>c.y>>c.w>>c.h){
    if(c.first<0||c.last>2880||c.first>=c.last||c.w<1||c.h<1||c.w>3840||c.h>2160||c.fade<=0)return 7;
    if(!cards.empty()&&cards.back().last>c.first)return 7;
    c.data=load([NSString stringWithFormat:@"build/card%d.rgba",index++]);
    if(c.data.length!=c.w*c.h*4)return 7;
    cards.push_back(c);
  }
  if(cards.empty())return 7;
  id<MTLBuffer> img=alloc(w*h*8),tmp=alloc(w*h*8),raw=alloc(w*h*8),out[3]={alloc(w*h*4),alloc(w*h*4),alloc(w*h*4)};
  id<MTLCommandBuffer> cmds[3]={nil,nil,nil};
  MTLSize grid=MTLSizeMake(w,h,1),groups=MTLSizeMake(16,8,1);
  auto start=chrono::steady_clock::now();
  int total=int(ids.size());
  for(int j=0;j<total+2;j++){@autoreleasepool{
    int slot=j%3;
    if(j<total){
      int frame=ids[j];Config cfg={w,h,ns,frame,0,0,0,0,0,0,0,0};
      id<MTLBuffer> title=blank;
      for(auto& v:cards)if(frame>=v.first && frame<v.last){
        float a=smooth((frame-v.first)/v.fade),b=smooth((v.last-frame)/v.fade);
        cfg.opacity=a*b;cfg.ty=(1-a)*v.shift-(1-b)*v.shift*.33;
        cfg.shade=v.shade;cfg.level=v.level;cfg.x=v.x;cfg.y=v.y;cfg.tw=v.w;cfg.th=v.h;title=v.data;
      }
      cmds[slot]=[queue commandBuffer];
      for(int m=0;m<4;m++){
        id<MTLComputeCommandEncoder> enc=[cmds[slot] computeCommandEncoder];
        [enc setComputePipelineState:pipes[m]];
        [enc setBuffer:cam offset:0 atIndex:0];[enc setBytes:&cfg length:sizeof(cfg) atIndex:1];
        [enc setBuffer:img offset:0 atIndex:2];[enc setBuffer:tmp offset:0 atIndex:3];
        [enc setBuffer:raw offset:0 atIndex:6];[enc setBuffer:out[slot] offset:0 atIndex:4];
        [enc setBuffer:title offset:0 atIndex:5];[enc dispatchThreads:grid threadsPerThreadgroup:groups];[enc endEncoding];
      }
      [cmds[slot] commit];
    }
    if(j>=2){
      int i=(j-2)%3;
      [cmds[i] waitUntilCompleted];if(cmds[i].error){NSLog(@"%@",cmds[i].error);return 8;}
      if(fwrite(out[i].contents,4,w*h,stdout)!=w*h)return 9;
      if((j-1)%60==0||j==total+1)fprintf(stderr,"%d/%d %.2fs\n",j-1,total,chrono::duration<double>(chrono::steady_clock::now()-start).count());
    }
  }}
  return 0;
}}
