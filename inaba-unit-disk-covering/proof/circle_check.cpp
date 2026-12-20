// Exact arrangement method. Adapted from the method of S. Bundo and
// T. Nakai, arXiv:2612.13642, Section 3.1, for closed unit disks.
// g++ -O3 -std=c++17 circle_check.cpp -o circle_check
// ./circle_check < points39.txt
// This implementation uses the GCC/Clang signed __int128 extension.
// Input starts with the common denominator, followed by integer x y pairs.
// Only a strict contradiction eliminates a region. All predicates are exact.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
using namespace std;

using Int = int64_t;
using Mask = uint64_t;
Int U; // Unit radius for the arrangement calculation.
Int R; // Unit radius for subdivision.
constexpr Int sq(Int x) { return x * x; }
struct Point { Int x, y; };
struct Box { Int left, right, bottom, top; };
struct Group { Mask mask; Box box; };

vector<Point> points, scaled;
vector<vector<Group>> by_first;
int first(Mask bits) { return __builtin_ctzll(bits); }  // Only for nonzero bits.
Int partitions = 0, nodes = 0;

// Exact sign of a + b sqrt(c/d). Here d > 0 and c >= 0.
// Input bound |coordinate| <= 2U and U <= 10000 imply |a|,|b| <= 128 U^2.
// The final product has magnitude at most 4*128^2 U^6, within 128 bits.
int sign_radical(Int a, Int b, Int c, Int d) {
    auto sign = [](Int x) { return (x > 0) - (x < 0); };
    if (!b || !c) return sign(a);
    if (!a || sign(a) == sign(b)) return sign(b);
    __int128 v = __int128(a) * a * d - __int128(b) * b * c;
    return sign(a) * ((v > 0) - (v < 0));
}

// In the plane of possible disk centers, draw one unit circle around each
// input point. The sets inside, outside, and on the rim are constant along
// each open face or arc. Every relevant face or arc has a vertex in its
// closure, since each circle crosses another. At that vertex all strictly
// interior points must have belonged to the group, and any assigned point
// is inside or on the rim by continuity. Enumerating every subset of rim
// points thus includes every possible group, even at a shared tangency.
set<Mask> candidates() {
    set<Mask> result;
    for (Point a : points) for (Point b : points) {
        const Int dx = b.x - a.x, dy = b.y - a.y;
        const Int d = sq(dx) + sq(dy), c = sq(2 * U) - d;
        if (!d || c < 0) continue;
        // Twice the intersection is a + b + (-dy,dx) sqrt(c/d).
        // Swapping a and b gives the other intersection.
        Mask inside = 0, rim = 0;
        for (unsigned k = 0; k < points.size(); ++k) {
            Int x = a.x + b.x - 2 * points[k].x;
            Int y = a.y + b.y - 2 * points[k].y;
            int cmp = sign_radical(sq(x) + sq(y) - d, 2 * (y * dx - x * dy), c, d);
            if (cmp < 0) inside |= 1ULL << k;
            if (cmp == 0) rim |= 1ULL << k;
        }
        for (Mask j = rim; ; j = (j - 1) & rim) {
            if (inside | j) result.insert(inside | j);
            if (!j) break;
        }
    }
    return result;
}

// All boxes are contained in [-3R,3R]^2, so squared distances are at most
// 72 R^2 < 2^63. Equality with radius R or center separation 2R is allowed.
Int gap(Int x, Int lo, Int hi) { return max({Int(0), lo - x, x - hi}); }
Int min_dist2(Point p, Box a) {
    return sq(gap(p.x, a.left, a.right)) + sq(gap(p.y, a.bottom, a.top));
}
Int max_dist2(Box a, Box b) {
    return max(sq(a.left - b.right), sq(a.right - b.left))
         + max(sq(a.bottom - b.top), sq(a.top - b.bottom));
}
bool impossible(Mask group, Box a) {
    for (Mask m = group; m; m &= m - 1)
        if (min_dist2(scaled[first(m)], a) > sq(R)) return true;
    return false;
}

// If w covers the entire group and is safe for ALL remaining center
// positions, any solution can put this center at w without disturbing others.
bool safe_corner(Point w, const vector<Group>& parts, int i) {
    for (Mask m = parts[i].mask; m; m &= m - 1) {
        Point p = scaled[first(m)];
        if (sq(w.x - p.x) + sq(w.y - p.y) > sq(R)) return false;
    }
    for (int j = 0; j < int(parts.size()); ++j)
        if (i != j && min_dist2(w, parts[j].box) < sq(2 * R)) return false;
    return true;
}

// Return true only when no simultaneous choice of centers is possible.
bool refute(vector<Group>& parts) {
    ++nodes;
    int split = -1;
    Int width = 1;
    for (int i = 0; i < int(parts.size()); ++i) {
        Box a = parts[i].box;
        for (int j = 0; j < i; ++j)
            if (max_dist2(a, parts[j].box) < sq(2 * R)) return true;
        Int w = max(a.right - a.left, a.top - a.bottom);
        if (w > width) { width = w; split = i; }
    }
    if (split < 0) return false;  // Insufficient resolution, never a rejection.
    Group& g = parts[split];
    Box old = g.box;
    for (Int x : {old.left, old.right}) for (Int y : {old.bottom, old.top}) {
        if (safe_corner({x, y}, parts, split)) {
            g.box = {x, x, y, y};
            bool ok = refute(parts);
            g.box = old;
            return ok;
        }
    }
    // Both closed children include the dividing line.
    Box low = old, high = old;
    if (old.right - old.left >= old.top - old.bottom)
        low.right = high.left = old.left + (old.right - old.left) / 2;
    else
        low.top = high.bottom = old.bottom + (old.top - old.bottom) / 2;
    for (Box child : {low, high}) {
        g.box = child;
        if (!impossible(g.mask, child) && !refute(parts)) {
            g.box = old;
            return false;
        }
    }
    g.box = old;
    return true;
}

// Assign the first unassigned point to each possible disjoint group in turn.
// Any cover has such a partition after choosing one owner per covered point
// and discarding unneeded disks. There is no fixed number of disks.
bool enumerate(Mask remaining, vector<Group>& parts) {
    if (!remaining) {
        ++partitions;
        return refute(parts);
    }
    for (const auto& group : by_first[first(remaining)]) {
        if ((remaining & group.mask) != group.mask) continue;
        parts.push_back(group);
        if (!enumerate(remaining ^ group.mask, parts)) return false;
        parts.pop_back();
    }
    return true;
}

int main() {
    if (!(cin >> U) || U<1 || U>10000) return 2;
    R=U;
    while (R < (Int(1)<<26)) R*=2;  // final R < 2^27
    Int x,y;
    while (cin>>x) {
        if (!(cin>>y) || x < -2*U || x > 2*U || y < -2*U || y > 2*U) return 2;
        points.push_back({x,y});
    }
    if (!cin.eof() || points.size()<2 || points.size()>60) return 2;
    // The arrangement argument requires each circle to meet another.
    for (size_t i=0;i<points.size();++i) {
        bool crossing=false;
        for (size_t j=0;j<points.size();++j) if (i!=j) {
            Int d=sq(points[i].x-points[j].x)+sq(points[i].y-points[j].y);
            if (d==0) return 2;
            if (d<sq(2*U)) crossing=true;
        }
        if (!crossing) return 2;
    }
    for (Point p : points) scaled.push_back({p.x * (R / U), p.y * (R / U)});
    auto sets = candidates();
    by_first.resize(points.size());
    for (Mask m : sets) {
        Box a = {-3 * R, 3 * R, -3 * R, 3 * R};
        for (Mask j = m; j; j &= j - 1) {
            Point p = scaled[first(j)];
            a.left = max(a.left, p.x - R);
            a.right = min(a.right, p.x + R);
            a.bottom = max(a.bottom, p.y - R);
            a.top = min(a.top, p.y + R);
        }
        by_first[first(m)].push_back({m, a});
    }
    vector<Group> parts;
    bool ok = enumerate((1ULL << points.size()) - 1, parts);
    cout << "Circle method: " << points.size() << " points, denominator " << U << ", " << sets.size() << " candidate sets, "
         << partitions << " partitions visited, " << nodes << " rectangle nodes.\n";
    if (!ok) {
        cout << "INCONCLUSIVE. Unresolved partition (bit masks):\n";
        for (const auto& p : parts) cout << p.mask << "\n";
        return 1;
    }
    cout << "PROVED: no cover.\n";
    return 0;
}
