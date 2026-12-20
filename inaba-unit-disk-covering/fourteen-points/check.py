"""Check complete interval logs and exact constants for the two 14-point tests."""
from pathlib import Path
from fractions import Fraction as F
import sys

def require(p, label):
    if not p:
        raise ValueError(label)

def arctan_bounds(x):
    s=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(16))
    return s,s+x**33/33

def constants():
    a,b=arctan_bounds(F(1,5))
    c,d=arctan_bounds(F(1,239))
    pi=16*a-4*d
    upper=16*b-4*c
    require(F(3141592653589793,10**15)<pi<upper<F(3141592653589794,10**15),'pi')
    rt=F(1732050808,10**9)
    require((rt-F(1,10**9))**2<3<rt**2,'sqrt(3)')
    x,y=F(24494897427,10**11),F(24494897428,10**11)
    require(x*x<F(3,50)<y*y,'sqrt(0.06)')
    t=arctan_bounds(y)[1]
    price=6*(x-t)+F(36,100)*(pi/6-t)
    threshold=14*(price+pi)-26*rt
    require(price < 2*rt-pi,'price sanity')
    require(threshold>F(77451,100000),'lower bound')
    # An extremal rotation arc has length pi/18. 2(1-cos w) <= w^2.
    require(F(12,100)**2+(F(206,100)*upper/18)**2 < F(38,100)**2,'separation')
    require(182*F(425300,10**8)==F(774046,10**6)<F(77451,100000),'upper bound')
    require(2*F(82*399000+9*665000,10**8)<F(77451,100000),'nine exceptional edges')
    # Displacement budgets in scaled coordinates, U = 10^6.
    require(200**2+(10**6*upper/(12*1310))**2<283**2,'ordinary arcs')
    require(2*250**2<354**2 and 283+354+12<=660,'table')
    require(upper/12<F(2618,10000) and F(1415,1000)**2>2,'refined arcs')

def verify(filename):
    constants()
    rows=[]
    blocks=[]
    lines=Path(filename).read_text().splitlines()
    require(lines[0]=='Table ready' and lines[-1]=='All radial intervals certified.','incomplete')
    for line in lines:
        v=line.split()
        if v[0]=='interval':
            a,b,N,L,D,cost=map(int,v[1:])
            m=(a+b)//2
            h=b-m
            require(0<h<=500 and L%120==0 and (380000<=a<b<=8000000),'bad interval')
            require(D==(1415*h+999)//1000+6,'displacement budget')
            w=min(h,m//24)
            require(N*10000*w>=2618*b and 0<=cost<=425300,'local cost')
            require(b<=1940000 or a>=2060000 or (1940000<=a<b<=2060000),'window crossing')
            rows.append((a,b,cost))
        elif v[0].isdigit():
            k,r,m,_,fail=v
            require(int(fail)==0 and 0<=int(m)<=425300,'block result')
            blocks.append((int(k),int(m)))
    require([k for k,m in blocks]==list(range(1,53)),'missing block')
    rows.sort()
    require(all(b<=x for (a,b,q),(x,y,z) in zip(rows,rows[1:])),'overlap')
    end=1940000
    for a,b,cost in rows:
        if 1940000<=a<2060000:
            require(end==a,'gap in annulus')
            end=b
    require(end==2060000,'incomplete annulus')
    print('Blocks:',len(blocks),'Local intervals:',len(rows))
    print('Ordinary maximum:',max(m for k,m in blocks))
    print('Annulus maximum:',max(q for a,b,q in rows if 1940000<=a<2060000))
    print('All checks passed. Ordered cost <= 0.774046 < 0.77451.')

if __name__=='__main__':
    verify(sys.argv[1])
