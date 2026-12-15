// Objective-C++ Metal renderer. Instanced optics for the musical stage.
// Raw 8-bit RGBA frames to stdout. Logs to stderr. Assets are local.
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <algorithm>
#include <array>
#include <charconv>
#include <chrono>
#include <cstdio>
#include <cstring>
#include <vector>
#include <cstdlib>
using namespace std;
struct Config {int w,h,ns,frame;};
struct Shot {float vectors[28][4];};
struct Sprite {int offset,w,h,x,y;float opacity;};
struct Head {int first,count;};
static int number(const char* x){
    int n=0;auto v=from_chars(x,x+strlen(x),n);
    return (v.ec==errc{}&&v.ptr==x+strlen(x)&&n>=0)?n:-1;
}
static NSData *file(NSString *p){
    NSData *d=[NSData dataWithContentsOfFile:p];
    if(!d || !d.length){NSLog(@"Cannot read %@",p);exit(3);}return d;
}
static bool validate(NSData *hd,NSData *spr,NSData *pix,int nf){
    if(hd.length!=sizeof(Head)*nf || spr.length%sizeof(Sprite)!=0 || pix.length%4)return false;
    auto hs=static_cast<const Head*>(hd.bytes);
    auto ss=static_cast<const Sprite*>(spr.bytes);
    for(int i=0;i<nf;i++){
        Head h=hs[i];
        if(h.first<0||h.count<0||h.count>32||size_t(h.first)+h.count>spr.length/sizeof(Sprite))return false;
        for(int k=0;k<h.count;k++){
            auto s=ss[h.first+k]; if(s.offset<0||s.w<1||s.w>3840||s.h<1||s.h>2160||
                size_t(s.offset)+size_t(s.w)*s.h>pix.length/4||s.opacity<0||s.opacity>1)return false;
        }
    }return true;
}
int main(int argc,const char**argv){@autoreleasepool{
    if(argc<5||(strcmp(argv[3],"frames")&&argc!=6)){
        fprintf(stderr,"render width spp first end step | render width spp frames i [j ...]\n");return 1;}
    int w=number(argv[1]),ns=number(argv[2]);if(w<320||w>3840||w%16||ns<1||ns>32)return 1;
    int h=w*9/16;
    NSData *shots=file(@"build/shots.bin");
    if(shots.length%sizeof(Shot)||shots.length/sizeof(Shot)>10000)return 3;
    int nf=(int)(shots.length/sizeof(Shot));
    vector<int> ids;
    if(strcmp(argv[3],"frames")==0){
        for(int j=4;j<argc;j++)ids.push_back(number(argv[j]));
    }else{
        int a=number(argv[3]),b=number(argv[4]),step=number(argv[5]);
        if(a<0||a>=b||b>nf||step<1)return 1;
        for(int i=a;i<b;i+=min(step,nf))ids.push_back(i);
    }
    for(auto n:ids)if(n<0||n>=nf)return 1;
    id<MTLDevice> gpu=MTLCreateSystemDefaultDevice();if(!gpu)return 2;
    id<MTLCommandQueue> queue=[gpu newCommandQueue];
    NSError *err=nil;
    auto source=[[NSString alloc] initWithData:file(@"light.metal") encoding:NSUTF8StringEncoding];
    id<MTLLibrary> lib=[gpu newLibraryWithSource:source options:nil error:&err];
    if(err||!lib)NSLog(@"%@",err);if(!lib)return 5;
    id<MTLComputePipelineState> passes[4];int j=0;
    for(NSString *entry in @[@"expose",@"glareH",@"glareV",@"printImage"]){
        auto fn=[lib newFunctionWithName:entry];
        if(!fn)return 5;
        passes[j]=[gpu newComputePipelineStateWithFunction:fn error:&err];
        if(!passes[j++]){NSLog(@"%@",err);return 5;}
    }
    auto alloc=[&](size_t n){id<MTLBuffer> b=[gpu newBufferWithLength:n options:MTLResourceStorageModeShared];
        if(!b)exit(4);return b;};
    auto load=[&](NSData *d){auto b=alloc(d.length);memcpy(b.contents,d.bytes,d.length);return b;};
    NSData *heads=file(@"build/index.bin"),*sprites=file(@"build/layers.bin"),*pixels=file(@"build/titles.rgba");
    if(!validate(heads,sprites,pixels,nf))return 6;
    id<MTLBuffer> data[7]={load(shots),alloc(w*h*8),alloc(w*h*8),alloc(w*h*8),load(heads),load(sprites),load(pixels)};
    id<MTLBuffer> buf[3]={alloc(w*h*4),alloc(w*h*4),alloc(w*h*4)};
    id<MTLCommandBuffer> pending[3]={nil,nil,nil};
    const auto started=chrono::steady_clock::now();
    for(int r=0;r<int(ids.size())+2;r++){@autoreleasepool{
        int i=r%3;
        if(r<int(ids.size())){
            Config cfg={w,h,ns,ids[r]};
            pending[i]=[queue commandBuffer];
            for(int p=0;p<4;p++){
                auto enc=[pending[i] computeCommandEncoder];
                [enc setComputePipelineState:passes[p]];
                [enc setBytes:&cfg length:sizeof(cfg) atIndex:0];
                for(int k=0;k<7;k++)[enc setBuffer:data[k] offset:0 atIndex:k+1];
                [enc setBuffer:buf[i] offset:0 atIndex:8];
                [enc dispatchThreads:MTLSizeMake(w,h,1) threadsPerThreadgroup:MTLSizeMake(16,8,1)];
                [enc endEncoding];
            }
            [pending[i] commit];
        }
        if(r>=2){
            int n=(r-2)%3;
            [pending[n] waitUntilCompleted];
            if(pending[n].error){NSLog(@"%@",pending[n].error);return 7;}
            if(fwrite(buf[n].contents,4,w*h,stdout)!=w*h)return 8;
            if((r-1)%60==0||r==int(ids.size())+1)
                fprintf(stderr,"%d/%zu %.2fs\n",r-1,ids.size(),chrono::duration<double>(chrono::steady_clock::now()-started).count());
        }
    }}
    return fflush(stdout)?8:0;
}}
