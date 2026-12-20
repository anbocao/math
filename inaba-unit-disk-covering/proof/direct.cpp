// Direct verification of the 39 points, scaled by 10^8.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <utility>

using I = std::int64_t;
using Point = std::pair<I,I>;
constexpr int N = 39;
constexpr I Q = 100000000, R = 100000000, S = 2*Q;
constexpr I sq(I x) { return x*x; }
struct Box { I l, r, b, t; int anchor; };
std::array<Point,N> points;
std::array<Box,N> boxes;
I splits=0, forced=0, misses=0, collisions=0;

I nearest2(Point p, const Box& a) {
    I x = std::max({a.l-p.first, p.first-a.r, I(0)});
    I y = std::max({a.b-p.second, p.second-a.t, I(0)});
    return sq(x)+sq(y);
}
I farthest2(const Box& a, const Box& b) {
    return std::max(sq(a.r-b.l),sq(b.r-a.l)) +
           std::max(sq(a.t-b.b),sq(b.t-a.b));
}

// True means that all completions of this branch have been excluded.
// Only the last changed box needs rechecking. The others were checked
// in the parent node. Every recursive split restores the original box.
bool exclude(int n, int last) {
    if (last>=0) {
        const Box& a=boxes[last];
        if (nearest2(points[a.anchor],a)>sq(R)) {
            ++misses;
            return true;
        }
        for (int i=0;i<n;++i) {
            if (i!=last && farthest2(a,boxes[i])<sq(S)) {
                ++collisions;
                return true;
            }
        }
    }

    // Choose any point that forces a new center. Scores only choose
    // the order of splits. They never reject a branch.
    int add=-1;
    I best=0;
    int score[N]={};
    for (int j=0;j<N;++j) {
        I low=INT64_MAX;
        int possible[N], count=0;
        bool inside=false;
        for (int i=0;i<n;++i) {
            const Box& a=boxes[i];
            I d=nearest2(points[j],a);
            low=std::min(low,d);
            if (d<=sq(R)) {
                possible[count++]=i;
                auto [x,y]=points[j];
                if (farthest2(a,{x,x,y,y,j})<=sq(R)) {
                    inside=true;
                    break;
                }
            }
        }
        if (inside) continue;
        if (!count) {
            if (add<0 || low<best) { best=low; add=j; }
        } else if (count==1) {
            if (boxes[possible[0]].anchor!=j) score[possible[0]]+=10;
        } else {
            for (int h=0;h<count;++h) score[possible[h]]+=3;
        }
    }
    if (add>=0) {
        if (n==N) return false;
        auto [x,y]=points[add];
        boxes[n]={x-R,x+R,y-R,y+R,add};
        ++forced;
        return exclude(n+1,n);
    }

    int k=-1;
    I priority=0;
    for (int i=0;i<n;++i) {
        const Box& a=boxes[i];
        I span=std::max(a.r-a.l,a.t-a.b);
        I value=span*(10+score[i]);
        if (span>1 && value>priority) { priority=value; k=i; }
    }
    if (k<0) return false; // Insufficient resolution: inconclusive.
    ++splits;
    Box old=boxes[k], left=old, right=old;
    if (old.r-old.l>=old.t-old.b)
        left.r=right.l=old.l+(old.r-old.l)/2;
    else
        left.t=right.b=old.b+(old.t-old.b)/2;
    boxes[k]=left;
    bool first=exclude(n,k);
    boxes[k]=right;
    bool second=first && exclude(n,k);
    boxes[k]=old;
    return first && second;
}

int main() {
Point P[]={
    {-680,-382},{-471,-416},{-174,-387},{57,-346},{268,-376},{501,-403},
    {704,-360},{-798,-174},{-583,-218},{-361,-232},{-175,-164},{-19,-119},
    {162,-144},{372,-210},{578,-189},{803,-181},{-718,10},{-505,-17},
    {-317,-4},{318,-4},{529,3},{734,6},{-796,186},{-558,187},
    {-360,226},{-179,160},{-13,124},{169,142},{386,191},{586,211},
    {805,194},{-698,351},{-527,411},{-251,434},{-79,381},{92,347},
    {274,372},{493,415},{699,386}
};

    static_assert(sizeof P/sizeof *P == N);
    for(int i=0;i<N;i++) points[i]={P[i].first*(Q/800),P[i].second*(Q/800)};
    std::swap(points[0],points[11]);
    if(!exclude(0,-1) || splits+1!=misses+collisions) return 1;
    std::cout<<"No cover. Splits "<<splits<<" forced "<<forced
             <<" misses "<<misses<<" collisions "<<collisions<<std::endl;
}
