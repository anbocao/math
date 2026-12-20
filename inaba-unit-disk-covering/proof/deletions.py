"""Verify all one-point deletion covers with Python's arbitrary-precision integers."""
from pathlib import Path
from itertools import combinations

base = Path(__file__).resolve().parent

def rows(name):
    lines = (base / name).read_text(encoding="ascii").splitlines()
    return int(lines[0]), [tuple(map(int,line.split())) for line in lines[1:]]

def check(n):
    d, pts = rows(f"points{n}.txt")
    q, covers = rows(f"remove{n}.txt")
    if len(pts)!=n or len(set(pts))!=n or len(covers)!=n or d<=0 or q<=0:
        raise ValueError("bad input size or scale")
    sizes=[]
    for index, row in enumerate(covers, start=1):
        if row[0]!=index or len(row) not in (3,5,7):
            raise ValueError(f"malformed cover on row {index}")
        centers=list(zip(row[1::2],row[2::2]))
        sizes.append(len(centers))
        for (x,y),(u,v) in combinations(centers,2):
            if (x-u)**2+(y-v)**2 <= (2*q)**2:
                raise ValueError(f"disks touch or overlap on row {index}")
        for j,(x,y) in enumerate(pts, start=1):
            near=min((q*x-d*u)**2+(q*y-d*v)**2 for u,v in centers)
            if j!=index and near >= (d*q)**2:
                raise ValueError(f"point {j} not strictly covered on row {index}")
            if j==index and near <= (d*q)**2:
                raise ValueError(f"unexpected full cover on row {index}")
    print(f"{n} points: verified all {n} deletions. Witnesses use "
          f"{sizes.count(2)} two-disk and {sizes.count(3)} three-disk placements.")

if __name__=="__main__":
    for n in (39,):
        check(n)
