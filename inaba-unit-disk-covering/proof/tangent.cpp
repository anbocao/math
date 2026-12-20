// Independent upper enclosure of A(r). All decisions use integer arithmetic.
// Tangent parameter on 12 sectors. No trigonometric library or Taylor calls.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <cstdlib>
#include <cmath>
using namespace std;
using I = int64_t;
using Z = __int128_t;
constexpr I U=1000000, V=10000000000LL, W=1000000000000LL;
I sq(I x){return x*x;}
I ceildiv(I a,I b){return a/b + (a%b>0);}
I floorroot(Z a,Z b=1) {
  assert(a>=0 && b>0);
  I n=I(sqrt((long double)a/(long double)b));
  while(Z(n)*n*b>a)--n;
  while(Z(n+1)*(n+1)*b<=a)++n;
  return n;
}
// x component is sqrt(3)*p / (2 sqrt(3 M^2+i^2)), y component q/(2 sqrt(...)).
struct XY {I x,y;};
XY unit(I M,I i,int sector,int side,I scale){
  const int c[]={2,1,-1,-2,-1,1},s[]={0,1,1,0,-1,-1};
  I p=M*c[sector]-s[sector]*side*i, q=3*M*s[sector]+c[sector]*side*i;
  I b=4*(3*M*M+i*i);
  auto round=[&](I a,int r){I t=floorroot(Z(scale)*scale*a*a*r,b);return a<0?-t:t;};
  return {round(p,3),round(q,1)};
}
// Enclose the Jacobian  d theta / d(i/M) = sqrt(3)/(3+(i/M)^2).
struct Weights {
  I lo,hi;
  Weights(I M,I i) {
    Z a=Z(3)*M*M*W*W;
    lo=floorroot(a,Z(3*M*M+sq(i+1))*(3*M*M+sq(i+1)));
    hi=floorroot(a,Z(3*M*M+sq(i))*(3*M*M+sq(i)))+1;
  }
  I upper(I x)const{return x>0?hi*x:lo*x;}
};
struct Ray { XY u,v; I cap,price; Weights wt; };
struct Copy {I x,y,a,b;};
struct Envelope {
  vector<Ray> rays;
  I slack;
  Envelope(I M){
    slack=4*U+ceildiv(sq(U),9*M*M); // endpoint error + interpolation
    for(int k=0;k<6;k++)for(int side:{-1,1}){
      auto u=unit(M,0,k,side,U);
      for(int j=0;j<M;j++){
        auto v=unit(M,j+1,k,side,U);
        rays.push_back({u,v,U*sq(j)/(6*M*M),min(U/50,ceildiv(U*sq(j+1),6*M*M)),Weights(M,j)});
        u=v;
      }
    }
  }
  I value(I x,I y,I rad)const{
    assert(abs(x)<=U+1000 && abs(y)<=867000 && rad<=2000);
    const I d=rad+1;
    Copy ws[25];int n=0;
    for(int j=-2;j<=2;j++)for(int i=-2;i<=2;i++){
      I a=x+(2*i+j)*U,b=y+1732051*j;
      if(sq(a)+sq(b)>sq(2330000))continue;
      I t=floorroot(sq(a)+sq(b));
      ws[n++]={a,b,sq(max(I(0),t-d)),sq(t+d+1)};
    }
    sort(ws,ws+n,[](Copy a,Copy b){return a.a<b.a;});
    I sum=0;
    for(auto &z:rays){
      I m=z.cap;
      for(int h=0;h<n;h++){
        auto [a,b,lo,hi]=ws[h];
        I r=a*z.u.x+b*z.u.y,s=a*z.v.x+b*z.v.y;
        I e=slack+d*U;
        if(2*(min(r,s)-e)>hi){m=-1;break;}
        if(!m)continue;
        I den=2*(max(r,s)+e);
        if(den<=0)continue;
        if(lo<=den){m=0;continue;}
        if((lo-den)*U>=den*m)continue;
        I f=(lo-den)*U/den;
        m=min(m,f+sq(f)/(2*U));
      }
      if(m>=0)sum+=z.wt.upper(z.price<m?z.price-m:12*(z.price-m));
    }
    return ceildiv(sum,12*(W/100)); // units 1e-8
  }
};
struct Outer {
  vector<XY> u; vector<Weights> w;
  Outer(int m){
    for(int i=0;i<m;i++){
      u.push_back(unit(2*m,2*i+1,0,1,V)); w.emplace_back(m,i);
    }
  }
  template<typename F> I average(I r,F eval)const{
    I sum=0;
    for(size_t j=0;j<u.size();j++){
      I x=r*u[j].x/V,y=r*u[j].y/V;
      I row=(y+866025)/1732051;
      y=abs(y-row*1732051);
      x=abs(x-U*row)%(2*U);x=min(x,2*U-x);
      sum+=w[j].upper(eval(x,y));
    }
    // 3.1415926 < pi < 3.1415927. Use signed upward rounding.
    Z a=Z(6)*sum,b=sum>=0?3141592600000LL:3141592700000LL;
    return I(a/b+(a%b>0));
  }
};
constexpr int X=2501,Y=2167;
int lut[X][Y];
void ordinary(int start,int stop,int STEP,int width,int budget,int count,I M){
  Envelope E(M);
  #pragma omp parallel for schedule(dynamic)
  for(int i=0;i<=U/STEP;i++)for(int j=0;j<=866025/STEP+1;j++)lut[i][j]=E.value(STEP*i,STEP*j,budget);
  cout<<"table complete"<<endl;
  I worst=-100000000;int failed=0;
  for(I k=start;k<=stop;k++){
    Outer O(count*k);
    I top=-100000000;int rr=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:failed)
    for(int i=0;i<U/width;i++){
      I r=(k-1)*U+width*i+width/2;
      if(r<20000 || (1940000<r && r<2060000)) continue;
      auto bound=O.average(r,[STEP](I x,I y){
        I a=(x+STEP/2)/STEP,b=(y+STEP/2)/STEP;
        assert(0<=a && a<=U/STEP && 0<=b && b<=866025/STEP+1);
        return lut[a][b];});
      if(bound>240000)failed++;
      #pragma omp critical
      if(bound>top){top=bound;rr=r;}
    }
    worst=max(worst,top);
    cout<<"block "<<k<<" peak "<<top<<" cell "<<rr<<" failures "<<failed<<endl;
  }
  cout<<"regular "<<worst<<endl;
  if(failed)exit(2);
}
I refine(I a,I b,I limit){
  I mid=(a+b)/2,h=b-mid;
  int M=h>=200?384:(h>=80?576:(h>=40?840:1440));
  int N=ceildiv(b*289,h*1000);
  Outer O(N);Envelope E(M);
  I d=ceildiv(1415*h,1000)+6;
  I q=O.average(mid,[&](I x,I y){return E.value(x,y,d);});
  if(q<=limit || h<=8) {
    #pragma omp critical
    cout<<"interval "<<a<<" "<<b<<" "<<M<<" "<<N<<" "<<d<<" "<<q<<endl;
    return q;
  }
  return max(refine(a,mid,limit),refine(mid,b,limit));
}
void special(){
  I close=-100000000,window=-100000000;
  #pragma omp parallel for schedule(dynamic) reduction(max:close,window)
  for(int k=0;k<139;k++){
    if(k<19)close=max(close,refine(1000+1000*k,2000+1000*k,240000));
    else window=max(window,refine(1940000+1000*(k-19),1941000+1000*(k-19),340000));
  }
  cout<<"short "<<close<<" window "<<window<<endl;
  if(close>240000||window>340000)exit(3);
}
int main(){
  special();
  ordinary(1,2,400,200,450,2900,480);
  ordinary(3,48,625,400,740,1450,384);
}
