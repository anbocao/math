// g++ -std=c++17 -O3 -fopenmp sector.cpp -o nine
// Interval proof for 14 points with all mutual distances at least 0.38.
 // The negative part is used only on disjoint rotation intervals for a fixed ray.
 // See README.md for the change of coordinates in the two chosen sectors.
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <array>
#include <utility>
#include <cstdint>
using namespace std;
using I=int64_t;
using Z=__int128_t;
constexpr I U=1000000, V=10000000000LL, W=1000000000000000LL;
constexpr I PI=3141592653589793LL, ROOT=1732051;
I sq(I a) {return a*a;}
I up(I n,I d) {return (n+d-1)/d;} // nonnegative
// For angles pi*a/b in [0,pi/2], error <1.01/scale per coordinate.
pair<I,I> dir(I a,I b,I scale) {
    assert(0<=a && 2*a<=b);
    assert(W%scale==0);
    I t=Z(PI)*a/b;
    I x=W,y=0,z=W;
    for(int k=1;k<=24;k++){
        z=Z(z)*t/(W*k);
        if(k%4==0)x+=z;
        if(k%4==1)y+=z;
        if(k%4==2)x-=z;
        if(k%4==3)y-=z;
    }
    return {x/(W/scale),y/(W/scale)};
}
struct Vec{I a,b,t;};
struct Arc{I u,v,price,cap; bool chosen;};
struct Kernel{
    int L; I step;
    vector<Arc> arcs;
    Kernel(int l):L(l),step(up(3141593,L)){
        assert(L%120==0 && L>=1200 && L<=100000);
        for(int j=0;j<L;j++){
            int h=j%(L/4),k=j%(L/6);
            auto [u,v]=dir(2*h+1,L,U);
            for(int t=0;t<j/(L/4);t++){I x=u;u=-v;v=x;}
            k=min(k,L/6-1-k);
            auto [x,y]=dir(2*k,L,U);
            auto [s,t]=dir(2*k+2,L,U);
            I lo=sq(max(I(0),y-2))*U/(2*sq(x+2));
            I hi=up(sq(t+2)*U,2*sq(s-2));
            arcs.push_back({u,v,min(I(30000),hi),lo,120*j>=111*L || (120*j>=89*L && 120*j<90*L)});
        }
    }
    // An upper bound in units of 1e-8 for a ball of radius error/U.
    int bound(I x,I y,I error,bool eligible=false)const{
        assert(-1001000<=x && x<=1001000 && 0<=y && y<=868000 && error<=2000);
        I d=error+1; // rounding of the vertical lattice spacing
        Vec list[20];int n=0;
        for(int j=-1;j<=1;j++)for(int i=-2;i<=2;i++){
            I a=x+(2*i+j)*U,b=y+j*ROOT,t=sq(a)+sq(b);
            if(t<=sq(2320000))list[n++]={a,b,t};
        }
        sort(list,list+n,[](Vec a,Vec b){return a.t<b.t;});
        I sum=0;
        for(auto [u,v,price,cap,chosen]:arcs){
            I m=cap;
            for(int i=0;i<n;i++){
                auto [a,b,t]=list[i];
                // Upper bound on the dot product on a whole angle interval.
                I slack=6*U+2*sq(step)+up(abs(a*v-b*u)*step,U);
                I best=a*u+b*v+slack;
                I least=a*u+b*v-slack;
                I gap=t-2*best;
                // The entire bin stays closer to this copy than to 0.
                if(t-2*least< -2*U*d){m=-1;break;}
                // Otherwise bound from below the radial distance to the
                // bisector. Until radius 1+z the nominal copy stays at
                // distance >= 1+z+d/U, even at the worst direction.
                I den=2*(best+U*d);
                if(den<=0)continue;
                I num=gap-2*U*d-sq(d);
                if(num<=0){m=0;continue;}
                if(m && num*U<m*den) {
                    I z=num*U/den;
                    m=min(m,z+sq(z)/(2*U));
                }
            }
            // m is a lower bound on loss density. The signed cost
            // is increasing in price and decreasing in loss.
            if(m>=0)sum+=price>=m?(price-m):((eligible && chosen)?price-m:0);
        }
        Z a=Z(sum)*2*(sum>=0?PI+1:PI-1)*100;
        Z b=Z(W)*L;
        return int(a>=0?(a+b-1)/b:a/b);
    }
};
pair<I,I> fold(I r,I u,I v){
    I x=r*u/V, y=r*v/V;
    I j=(y+ROOT/2)/ROOT;
    y-=j*ROOT;x-=j*U;
    x=abs(x)%(2*U);
    return {min(x,2*U-x),abs(y)};
}
constexpr int NX=2001, NY=1735;
int tab[NX][NY];
int local(int a, int b, int target);
void full(){
    Kernel K(7200);
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<NX;i++)for(int j=0;j<NY;j++)
        tab[i][j]=K.bound(i*500,j*500,660);
    cout<<"Table ready"<<endl;
    int maxval=-100000000,maxr=0,fail=0;
    for(int block=1;block<=52;block++){
        int N=1310*block;
        vector<pair<I,I>> a;
        for(int i=0;i<N;i++)a.push_back(dir(2*i+1,12*N,V));
        int local=-100000000,rr=0;
        #pragma omp parallel for schedule(dynamic) reduction(+:fail)
        for(int k=0;k<2500;k++){
            int r=(block-1)*1000000+400*k+200;
            if(r<380000 || (r>1940000 && r<2060000))continue;
            I s=0;
            for(auto [u,v]:a){
                auto [x,y]=fold(r,u,v);
                s+=tab[(x+250)/500][(y+250)/500];
            }
            int value=int(s/N+(s%N>0));
            if(value>425300){
                if (block>8){cerr<<"Unexpected radial refinement"<<endl;exit(2);}
                value=::local(r-200,r+200,425300);
                if(value>425300)++fail;
            }
            #pragma omp critical
            { if(value>local){local=value;rr=r;} }
        }
        if(local>maxval){maxval=local;maxr=rr;}
        cout<<block<<" "<<rr<<" "<<local<<" failed "<<fail<<endl;
    }
    cout<<"Ordinary: max "<<maxval<<" at "<<maxr<<" failures "<<fail<<endl;
    if(fail)exit(1);
}
// Each interval is covered at its midpoint. Refine only inconclusive bounds.
int local(int a, int b, int target) {
    int r=(a+b)/2, h=b-r;
    int w=min(h,r/24);
    assert(w>=1);
    int N=up(I(b)*2618,10000*w);
    I d=up(1415*I(h),1000)+6;
    int L=h>=400?7200:(h>=150?9600:(h>=70?14400:28800));
    Kernel K(L);
    I sum=0;
    for(int i=0;i<N;i++){
        auto [u,v]=dir(2*i+1,12*N,V);
        auto [x,y]=fold(r,u,v);
        bool near=(3*(i+1)<=N && a>=1940000 && b<=2060000);
        // Reflecting a coordinate would change the selected directions.
        // Translate only, retaining the sign of the x coordinate.
        if(near){x=r*u/V-2*U;y=r*v/V;}
        sum+=K.bound(x,y,d,near);
    }
    int value=int(sum/N+(sum%N>0));
    if(value>target && h<=5){cerr<<"Unresolved "<<a<<" "<<b<<" "<<value<<endl;exit(3);}
    if(value<=target) {
        #pragma omp critical
        cout<<"interval "<<a<<" "<<b<<" "<<N<<" "<<L<<" "<<d<<" "<<value<<endl;
        return value;
    }
    return max(local(a,r,target),local(r,b,target));
}
void special() {
    int window=-100000000;
    #pragma omp parallel for schedule(dynamic) reduction(max:window)
    for(int i=0;i<120;i++){
        int a=1940000+1000*i;
        window=max(window,local(a,a+1000,425300));
    }
    cout<<"Window: "<<window<<endl;
}
int main(){
    full();
    special();
    cout<<"All radial intervals certified."<<endl;
}
