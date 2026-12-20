"""Recheck the arithmetic, radial coverage and ordinary and exceptional maxima.
Usage: python3 check-nine.py nine-run.txt
"""
from fractions import Fraction as F
from pathlib import Path
import sys

def check(test):
    if not test:
        raise ValueError("failed check")

def atan(x):
    s=sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(16))
    return s,s+x**33/33

a,b=atan(F(1,5))
c,d=atan(F(1,239))
pi=16*a-4*d
rt=F(1732050808,10**9)
check(rt**2>3 and pi>F(3141592653589793,10**15))
x,y=F(24494897427,10**11),F(24494897428,10**11)
check(x**2<F(3,50)<y**2)
A=atan(y)[1]
price=6*(x-A)+F(36,100)*(pi/6-A)
lower=14*(price+pi)-26*rt
check(lower>F(77451,100000))

# Tiny-distance bounds for the minimizing copy with lattice part of length 2.
# cos(1/4) is at most 1 - t^2/2 + t^4/24. sin(.00055) > .0005.
t=F(1,4)
e=F(55,100000)
b=F(99948,100000)
check(e-e**3/6 > F(1,2000))
check(F(103,100)**2>F(106,100))
check(1-(2*F(103,100)*F(1,1000)+F(1,1000)**2)/4>b)
check(1-t*t/2+t**4/24 < b/F(103,100))
check(F(106,200)*(1/b**2-1)<F(56,100000))
check(F(3,100)*2*e +6*2*t*F(56,100000)<F(2,1000))

file=Path(sys.argv[1])
lo,hi,ordinary,exceptional,n = (1990000,2026000,399000,665000,9)
rows=[]
blocks=[]
lines=file.read_text().splitlines()
check(lines[-1]=='All radial intervals certified.')
for line in lines:
    v=line.split()
    if v[0]=='interval':
        a,b,N,L,D,cost=map(int,v[1:])
        h=b-(a+b)//2
        check(0<h<=500 and L%12==0)
        check(D==(1415*h+999)//1000+6)
        w=min(h,((a+b)//2)//24)
        check(N*10000*w>=2618*b)
        check(1000<=a<b<=2060000 and (a>=hi or b<=lo or lo<=a<b<=hi))
        check(cost<=(exceptional if lo<=a<hi else ordinary))
        rows.append((a,b,cost))
    elif v[0].isdigit():
        k,r,m,_,fail=v
        check(int(fail)==0 and int(m)<=ordinary)
        blocks.append((int(k),int(m)))
check([k for k,m in blocks]==list(range(1,53)))
for aa,bb in [(1000,20000),(1940000,2060000)]:
    end=aa
    for a,b,q in sorted(rows):
        if aa<=a<bb:
            check(end==a and b<=bb)
            end=b
    check(end==bb)
check(all((b<=20000 or a>=1940000 or b<=1940000 and a>=20000) for a,b,q in rows))
check(all(a>=end for (_,end,_),(a,_,_) in zip(sorted(rows),sorted(rows)[1:])))
m=max([q for a,b,q in rows if a<lo or a>=hi]+[q for k,q in blocks])
k=max(q for a,b,q in rows if lo<=a<hi)
upper=2*F((91-n)*ordinary+n*exceptional,10**8)
check(upper<F(77451,100000)<lower)
print('52 ordinary blocks and',len(rows),'local intervals checked.')
print('Ordinary and exceptional maxima in units of 1e-8:',m,k)
print('Exceptional distance endpoints in units of 1e-6:',lo,hi)
print('With at most',n,'exceptional pairs the ordered sum is at most',upper,'< 0.77451.')
