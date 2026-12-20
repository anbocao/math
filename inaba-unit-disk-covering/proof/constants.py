"""Elementary rational checks and consistency of the two coordinate inputs."""
import re
from fractions import Fraction as F
from pathlib import Path

def demand(test):
    if not test:
        raise ArithmeticError("Check failed")

def atan_inv(d):
    # Alternating power series for arctan(1/d) at two consecutive partial sums.
    s = sum(F((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(16))
    return (s, s+F(1,33*d**33))

def check():
    a,b=atan_inv(5)
    c,d=atan_inv(239)
    pi_lo, pi_hi = 16*a-4*d,16*b-4*c
    demand(F(3141592653589793,10**15)<pi_lo<pi_hi<F(3141592653589794,10**15))
    v,w=F(1732050807,10**9),F(1732050808,10**9)
    demand(v**2<3<w**2)
    price = 6*(F(1,5)-b)+F(12,50)*(pi_lo/6-b)
    threshold = 13*(price+pi_lo)-24*w
    demand(threshold>F(49238,100000)>2*(56*F(34,10000)+22*F(24,10000)))
    root = Path(__file__).resolve().parent
    lines=(root/'points39.txt').read_text().splitlines()
    pairs=[tuple(map(int,s.split())) for s in lines[1:]]
    source=(root/'direct.cpp').read_text().split('Point P[]={')[1].split('};')[0]
    embedded=[(int(x),int(y)) for x,y in re.findall(r'\{(-?\d+),(-?\d+)\}',source)]
    demand(lines[0]=='800' and len(set(pairs))==39 and pairs==embedded)
    print('Rational constants, final strict inequality and 39 input coordinates verified.')

if __name__=='__main__':
    check()
