"""Rigorous bounds for G(e) and G(2e) for simple random walk on Z^3."""
from fractions import Fraction as Q
from math import factorial, isqrt
import sys
from decimal import Decimal, localcontext

def atan_interval(q):
    # An even number of consecutive terms gives a lower bound for arctan(1/q).
    t = sum(Q((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(40))
    return t, t + Q(1,81*q**81)

def pi_interval():
    l,u = atan_interval(5)
    L,U = atan_interval(239)
    return 16*l-4*U,16*u-4*L

def ceildiv(a,b): return -((-a)//b)

def cosine_bounds(i,N,S,pi0,err):
    u=Q(i*i,N*N);t=u*pi0
    term=Q(1);val=term
    for j in range(1,19):
        term *= -t*t / ((2*j-1)*(2*j))
        val += term
    # Taylor through degree 37 and |cos'| <= 1.
    error=t**38/factorial(38)+err*u
    lo,hi=val-error,val+error
    return max(-S,(S*lo).__floor__()), min(S,(S*hi).__ceil__())

def certify(N):
    S=1<<94
    lower,upper=pi_interval()
    pi0=Q(3141592653589793238,10**18)
    err=Q(1,10**18)
    assert pi0<=lower<upper<=pi0+err
    endpoints=[cosine_bounds(i,N,S,pi0,err) for i in range(N+1)]
    acc1=0
    # 3*h bounds the missing corner cell for G(2e), h=1/N^2.
    acc2=N*N*S
    S2=S*S; S3=S2*S; S4=S3*S
    for i,(li,ui) in enumerate(endpoints):
        wi=2*i-1;Vi=2*i+1
        for j in range(i+1):
            lj,uj=endpoints[j]
            multiplicity=1 if i==j else 2
            if j>0:
                a=3*S-li-lj
                b=isqrt(a*a-S2)+1  # upper bound, also for a perfect square
                acc1+=multiplicity*wi*(2*j-1)*(S3//((a+b)*b))
            if i<N and i>0:
                a=3*S-ui-uj
                b=isqrt(a*a-S2)
                assert b>0
                acc2+=multiplicity*Vi*(2*j+1)*ceildiv(S4,(a+b)**2*b)
    den=N**4*S
    return Q(3*acc1,den),Q(3*acc2,den)

if __name__=='__main__':
    N=int(sys.argv[1]) if len(sys.argv)>1 else 6000
    low,high=certify(N)
    print('N',N,'exact G(e) lower',low,'exact G(2e) upper',high,flush=True)
    with localcontext() as c:
        c.prec=30
        print('decimal displays', *[Decimal(x.numerator)/Decimal(x.denominator) for x in (low,high,low-2*high)])
    if N == 6000:
        assert low > Q(515993, 1000000)
        assert high < Q(257634, 1000000)
        assert low > 2 * high
