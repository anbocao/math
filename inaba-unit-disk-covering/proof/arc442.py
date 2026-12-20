"""Exact rational regression test for the discarded arc in the original PDF.
Run with Python 3. No external dependencies or floating-point decisions.
"""
from fractions import Fraction as Q
from math import factorial

def check(x):
    if not x:
        raise ArithmeticError("Arc test failed")

def cos_range(x, y):
    # Cos decreases on [0, pi/2]. Alternating remainders after degrees 14,16.
    def partial(t, n):
        return sum((-1)**k * t**(2*k)/factorial(2*k) for k in range(n+1))
    return partial(y, 7), partial(x, 8)

# Machin's identity with alternating remainder bounds.
def atan(n):
    s = sum(Q((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(16))
    return s, s+Q(1,33*n**33)
al,ah=atan(5)
bl,bh=atan(239)
pl,ph=16*al-4*bh,16*ah-4*bl
U,W,L,j,a,d = 10**6,10**15,2400,442,800000,1301
P=3141592653589793
check(Q(P,W) < pl < ph < Q(P+1,W))
# Reproduce dir and both arc tests for the copy (.8, 0).
x=z=W
y=0
t=P*(2*j+1)//L
for k in range(1,25):
    z=z*t//(W*k)
    x += (1,0,-1,0)[k%4]*z
    y += (0,1,0,-1)[k%4]*z
u,v=x//(W//U),y//(W//U)
step=(3141593+L-1)//L
slack=6*U+2*step**2+(a*v*step+U-1)//U
old=a*a-2*(a*u+slack)
new=a*a-2*(a*u-slack)
check(old < -2*d*U < new)
print("midpoint", u,v,"old",old,"cutoff",-2*d*U,"new",new)
# A whole subarc, in radians, with positive cost.
lo,hi=Q(115970,100000),Q(115972,100000)
check(2*j*ph/L < lo < hi < 2*(j+1)*pl/L)
check(lo-ph/3>Q(11,100) and hi<5*pl/12)
cl,ch=cos_range(lo,hi)
c0,c1=Q(3995,10000),Q(3997,10000)
s0,s1=Q(916,1000),Q(917,1000)
check(c0<cl<ch<c1 and s0**2<1-c1**2 and 1-c0**2<s1**2)
root0,root1=Q(1732,1000),Q(1733,1000)
check(root0**2<3<root1**2)
# Show all bisectors exceed 1. For |k|>=2 the vertical coordinate exceeds 2
# in absolute value. For |k|<=1 and |i|>=3 the horizontal coordinate does too.
for k in (-1,0,1):
    for i in range(-2,3):
        x=Q(4,5)+2*i+k
        dot=max(x*c0,x*c1)+max(k*r*s for r in (root0,root1) for s in (s0,s1))
        check(x*x+3*k*k>2*dot)
# rho is at most the bisector for (.8,0). phi>.11 and tan(phi)>=phi.
rmax=Q(2,5)/c0
pmin=Q(11,100)**2/2
check(pmin<Q(1,50) and pmin-(rmax*rmax-1)/2>Q(47,10000))
print("On [1.15970, 1.15972] the exact integrand is greater than 0.0047.")
