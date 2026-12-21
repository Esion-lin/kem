"""R13 reuse of R10 integer price certificate and variance proxy. Floats used for proposals only."""
from math import isqrt,log2,ceil
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
from collections import Counter
import sys,re
BASE=Path(__file__).resolve().parent
S=1<<20;G=2048;T=11;B=25
MIN=48;MAX=128;Q=131072
ONE=1<<160
def check(c):
    if not c:raise ArithmeticError("invalid certificate")
def ceilq(v):return -((-v.numerator)//v.denominator)
hi=[2*ONE];lo=hi[:]
for _ in range(24):
    hi.append(isqrt(hi[-1]*ONE-1)+1)
    lo.append(isqrt(lo[-1]*ONE))
@lru_cache(maxsize=250000)
def pow2(a,upper=True):
    """Directed bound for 2^(a/S) multiplied by ONE."""
    k,r=divmod(a,S)
    z=ONE
    while r:
        bit=r&-r;i=21-bit.bit_length()
        z=(z*hi[i]+ONE-1)//ONE if upper else (z*lo[i])//ONE
        r-=bit
    if k>=0:return z<<k
    return ((z-1)>>(-k))+1 if upper else z>>(-k)
def histogram():
    p=Counter({(0,0):1})
    for _ in range(T):
        y=Counter()
        for (s,q),v in p.items():
            for e in range(-3,4):y[(s+e,q+e*e)]+=v
        p=y
    h=Counter()
    for (s,q),v in p.items():h[(T+1)*q-s*s]+=v
    check(h[0]==1 and min(h)==0 and sum(h.values())==7**T)
    return h
def proposals():
    tab=[];mom=[]
    h=histogram()
    for j in range(MIN,MAX+1):
        A=j/8
        mom.append(ceil(S*log2(sum(n*2**(-A*v/(T+1)) for v,n in h.items())))+3)
        tab.append([ceil(S*log2(1+sum(2**(-A*u) for u in (1-2*i/G,1+2*i/G,4-4*i/G))))+1 for i in range(G//2+1)])
    return tab,mom
def render(tab,mom):
    s=[f'constexpr int bins={G}, scale={S}, budget={B}*scale, slopeMin={MIN}, slopeMax={MAX};',
       'constexpr int logMoment[]={'+','.join(map(str,mom))+'};',
       'constexpr int offsetTable[][bins/2+1]={']
    for row in tab:
        s.append('{'+','.join(map(str,row))+'},')
    return '\n'.join(s+['};'])+'\n'
def read_tables():
    text=(BASE.parent / 'src' / 'prices10.inc').read_text()
    def ints(line):return list(map(int,re.findall(r'\d+',line)))
    lines=text.splitlines()
    tab=[ints(x) for x in lines[3:-1]]
    mom=ints(lines[1])
    check(render(tab,mom)==text)
    return tab,mom
def verify(verbose=True):
    pr=print if verbose else (lambda *a:None)
    tab,mom=read_tables()
    check(len(tab)==len(mom)==MAX-MIN+1)
    h=histogram()
    for j,row,v in zip(range(MIN,MAX+1),tab,mom):
        check(len(row)==G//2+1 and 0<v<2*S)
        # Each directed exponential is first rounded in the exponent.
        m=sum(n*pow2(-(S*j*q//(8*(T+1)))) for q,n in h.items())
        check(m<=pow2(v,False))
        for i,c in enumerate(row):
            check(0<c<2*S)
            diffs=(G-2*i,G+2*i,4*G-4*i)
            args=[-S*j*a//(8*G) for a in diffs]
            check(all(S*j*a%(8*G)==0 for a in diffs))
            check(ONE+sum(pow2(e) for e in args)<=pow2(c,False))
            check(ONE+sum(pow2(e,False) for e in args)>=pow2(c-2))
    pr('Exact directed checks:',len(tab)*len(tab[0]),'normalizers,',len(mom),'moments,',sum(h.values()),'tuples per slope')
    ln=2*sum(F(1,(2*i+1)*3**(2*i+1)) for i in range(12))+F(2,25*3**25)*F(9,8)
    check(514**2>2*ln*190575 and 210*ln<146)
    check(190575>2300*82)
    check(190575*256>=257*2300*72)
    # At each grid node: <=2 units overhead. Linear interpolation:
    # max second derivative <= 4*A^2 ln(2). Two ceilings add two ticks.
    rounding=F(4,S)+F(16**2,2*G*G)
    exponent=T*B-74-1024*T*rounding
    # pow2 at negative exponents smaller than 2^-160 needs a rescaled call.
    score=F(pow2(ceilq(S*(200-exponent))),ONE*(1<<200))
    delta=score+F(1,1<<210)+F(2048,1<<(4*72))+F(2048,1<<(4*82))
    L=1<<B
    fail=delta+F(L-1,1<<256)+F(1,1<<7184)
    check(fail<F(1,1<<200))
    widths=[4]*28+[8]*18
    E=[d-1-2*i for d in widths for i in range(d)]
    g=F(sum(x*x for x in E),256)
    check(g==14 and g<F(3604,257) and len(E)==256 and sorted(E)==sorted(-x for x in E))
    check(max(x*x for x in E)<=5*g and F(sum(x**4 for x in E),257)<=3*g*g)
    check(256**353<46**512<256**354)
    R=1<<24;period=1028*Q*R
    check(513*period<2**63 and 4*MAX*S*period<2**127 and G*period<2**63)
    check(190575*256*8*R**2*(4*257*Q**2)<2**127)
    check(2300*4*257*Q**2<2**63)
    h=2300*1028*Q*Q
    a,b=isqrt(h//257),isqrt(h//3604)
    # Post-norm partial products and the cross-term comparison.
    cross=512*256*(514*a+3604*b)
    check(cross<2**63 and 256**2*cross**2<2**127)
    check((Q*2048+427*2**26)<30000000000)
    check(512*(257+3604)*30000000000**2<2**127)
    # C++ fixed-precision matrix margins are evaluated after testing the
    # full row norm. Bound lower residual by exact truncation at 256R.
    check(h*R*256<2**94)
    den=1028*Q*Q;d=R*R*den
    check(190575*256<2700*257*72)
    check(256*h*R*R+2700*d<2**127)
    check(2700*d*257*12<2**127 and (2700*1000+1)*d<2**127)
    pr('log M cap 74, per-coordinate slack',rounding,'path exponent',float(exponent))
    pr('L',L,'-log2(DFR upper)',log2(fail.denominator)-log2(fail.numerator),'DFR < 2^-200 PASS')
    return delta
if __name__=='__main__':
    if '--propose' in sys.argv:(BASE.parent / 'src' / 'prices10.inc').write_text(render(*proposals()))
    verify()
