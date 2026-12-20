// Exact box proof for the supplied unit disk examples. C++17, standard library only.
// Compile: g++ -std=c++17 -O3 box_check.cpp -o box_check
// Run:     ./box_check < points39.txt
// Input: the common denominator D, then pairs of integer numerators.
// Each point (x,y) in the file represents (x/D,y/D).
//
// Assume each covered point chooses one disk as its owner, and discard
// disks with no owners. We consider every possible resulting partition.
// Distinct centers must be at least 2 apart. A point strictly inside a
// disk cannot be owned by another disk, by the triangle inequality.
// Points exactly on either boundary can be assigned to either disk.
//
// Only integers occur. The endpoints represent CLOSED intervals of REAL
// coordinates. No rounding of a possible center to a grid point is made.
// At the precision limit the algorithm returns inconclusive, never a proof.

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <utility>
#include <vector>
using namespace std;
using I = int64_t;
using Mask = uint64_t;
struct Point { I x, y; };
struct Box { I left, right, low, high; };
struct Group { Mask mask; Box box; };
vector<Point> points;
map<Mask,Box> bounds;
vector<vector<Group>> options;
vector<Group> assigned;
I R, tiles = 0, complete = 0, nodes = 0;
I sq(I x) { return x*x; }
I width(Box a) { return max(a.right-a.left, a.high-a.low); }

I minimum2(Box a, Box b) {
    return sq(max({I(0), a.left-b.right, b.left-a.right}))
         + sq(max({I(0), a.low-b.high, b.low-a.high}));
}
I maximum2(Box a, Box b) {
    return max(sq(a.left-b.right), sq(a.right-b.left))
         + max(sq(a.low-b.high), sq(a.high-b.low));
}
Box singleton(Point p) { return {p.x,p.x,p.y,p.y}; }
pair<Box,Box> split(Box a) {
    Box b = a;
    if (a.right-a.left >= a.high-a.low)
        a.right = b.left = a.left + (a.right-a.left)/2;
    else
        a.high = b.low = a.low + (a.high-a.low)/2;
    return {a,b};
}

// Any disk with a nonempty group has its center in [-3R,3R]^2.
// Collect all possible group masks in each tile. The stopping threshold
// affects speed only. The list may include geometrically impossible masks.
// For each mask store a box enclosing all the tiles that could yield it.
void collect(Box a) {
    ++tiles;
    Mask must = 0, may = 0;
    for (size_t i=0; i<points.size(); ++i) {
        Box p = singleton(points[i]);
        if (minimum2(a,p) <= sq(R)) may |= Mask(1)<<i;
        if (maximum2(a,p) <  sq(R)) must |= Mask(1)<<i;
    }
    if (!may) return;
    Mask undecided = may ^ must;
    if (width(a)>1 && (width(a)>R/32 || __builtin_popcountll(undecided)>2)) {
        auto [b,c] = split(a);
        collect(b);
        collect(c);
        return;
    }
    for (Mask subset=undecided; ; subset=(subset-1)&undecided) {
        Mask m = must | subset;
        if (m) {
            auto [it, fresh] = bounds.emplace(m,a);
            if (!fresh) {
                Box& b = it->second;
                b.left = min(b.left,a.left);
                b.right = max(b.right,a.right);
                b.low = min(b.low,a.low);
                b.high = max(b.high,a.high);
            }
        }
        if (!subset) break;
    }
}

// Reject if a point owned by this disk is unreachable, or a point
// assigned elsewhere must be strictly inside this disk.
bool excluded(const Group& g) {
    for (size_t i=0; i<points.size(); ++i) {
        Box p = singleton(points[i]);
        if ((g.mask>>i)&1) {
            if (minimum2(g.box,p)>sq(R)) return true;
        } else if (maximum2(g.box,p)<sq(R)) return true;
    }
    return false;
}

// Integer square root for arguments from 0 through 4R^2.
I root(I x) {
    I lo=0, hi=2*R+1;
    while (hi-lo>1) {
        I mid=lo+(hi-lo)/2;
        if (sq(mid)<=x) lo=mid;
        else hi=mid;
    }
    return lo;
}

// If |x-y| >= sqrt(d) is necessary, either x >= y+sqrt(d) or
// y >= x+sqrt(d). If only one order is possible, propagate that order.
// Replacing sqrt(d) by its floor only weakens the condition.
bool separate(I& l, I& r, I& u, I& v, I d) {
    if (d<=0) return true;
    if (sq(max(r-u,v-l))<d) return false;
    I t=root(d);
    if (r-u<t) { r=min(r,v-t); u=max(u,l+t); }
    else if (v-l<t) { l=max(l,u+t); v=min(v,r-t); }
    return l<=r && u<=v;
}

// Bound every disk center by its distances to the points it owns,
// and every pair of centers by their necessary separation. Stopping
// early leaves larger boxes, which is safe.
bool tighten(Box* a,int n) {
    for (int pass=0;pass<5;++pass) {
        for (int i=0;i<n;++i) {
            Box& b=a[i];
            for (Mask m=assigned[i].mask; m; m&=m-1) {
                Point p=points[__builtin_ctzll(m)];
                I dx=max({I(0),p.x-b.right,b.left-p.x});
                I dy=max({I(0),p.y-b.high,b.low-p.y});
                if (sq(dx)+sq(dy)>sq(R)) return false;
                I rx=root(sq(R)-sq(dy))+1, ry=root(sq(R)-sq(dx))+1;
                b.left=max(b.left,p.x-rx); b.right=min(b.right,p.x+rx);
                b.low=max(b.low,p.y-ry); b.high=min(b.high,p.y+ry);
                if (b.left>b.right || b.low>b.high) return false;
            }
            for (int j=0;j<i;++j) {
                Box& c=a[j];
                I dx2=sq(2*R)-max(sq(b.low-c.high),sq(b.high-c.low));
                if (!separate(b.left,b.right,c.left,c.right,dx2)) return false;
                I dy2=sq(2*R)-max(sq(b.left-c.right),sq(b.right-c.left));
                if (!separate(b.low,b.high,c.low,c.high,dy2)) return false;
            }
        }
    }
    return true;
}

// A full partition is eliminated only if all its center tuples fail.
// A split includes the common boundary in both children.
bool refute(const Box* input,int n) {
    if (++nodes>100000000) return false;
    Box a[60];
    copy(input,input+n,a);
    if (!tighten(a,n)) return true;
    int choice=-1;
    I best=1;
    for (int i=0;i<n;++i) {
        if (excluded({assigned[i].mask,a[i]})) return true;
        for (int j=0;j<i;++j) {
            I w=max(width(a[i]),width(a[j]));
            if (w>best && minimum2(a[i],a[j])<sq(2*R)) {
                best=w;
                choice=width(a[i])>width(a[j]) ? i : j;
            }
        }
    }
    if (choice<0) return false;
    auto [b,c]=split(a[choice]);
    a[choice]=b;
    if (!refute(a,n)) return false;
    a[choice]=c;
    return refute(a,n);
}

// Always take the group of the first unassigned point. All its indices
// must be unassigned, so the first bit of its mask is exactly that point.
// Prune a partial partition only if a pair is forced to overlap.
bool enumerate(Mask left) {
    if (!left) {
        ++complete;
        Box boxes[60];
        for (size_t i=0;i<assigned.size();++i) boxes[i]=assigned[i].box;
        return refute(boxes,int(assigned.size()));
    }
    for (const Group& g : options[__builtin_ctzll(left)]) {
        if (g.mask & ~left) continue;
        bool clash=false;
        for (const Group& h : assigned)
            if (maximum2(g.box,h.box)<sq(2*R)) { clash=true; break; }
        if (clash) continue;
        assigned.push_back(g);
        if (!enumerate(left^g.mask)) return false;
        assigned.pop_back();
    }
    return true;
}

int main() {
    I d;
    if (!(cin>>d) || d<1 || d>10000) return 2;
    // 2^26 <= R < 2^27. All coordinates stay in [-3R,3R], so the
    // largest squared distance is at most 72 R^2, which fits int64.
    I scale=1;
    while (scale*d < (I(1)<<26)) scale*=2;
    R=scale*d;
    I x,y;
    while (cin>>x) {
        if (!(cin>>y) || x < -2*d || x > 2*d || y < -2*d || y > 2*d) return 2;
        points.push_back({x*scale,y*scale});
    }
    if (!cin.eof() || points.empty() || points.size()>60) return 2;
    sort(points.begin(),points.end(),[](Point a, Point b) {
        return a.x==b.x ? a.y<b.y : a.x<b.x;
    });
    collect({-3*R,3*R,-3*R,3*R});
    options.resize(points.size());
    for (auto [mask,box] : bounds) options[__builtin_ctzll(mask)].push_back({mask,box});
    bool ok=enumerate((Mask(1)<<points.size())-1);
    cout << "Box method: " << points.size() << " points, denominator " << d
         << ", " << tiles << " tiles visited, " << bounds.size() << " candidate groups, "
         << complete << " full partitions after pruning, " << nodes << " product boxes.\n";
    cout << (ok ? "PROVED: no cover.\n" : "INCONCLUSIVE.\n");
    return ok ? 0 : 1;
}
