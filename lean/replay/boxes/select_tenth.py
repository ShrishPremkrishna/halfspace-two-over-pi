"""Fixed-point upper integrals for Select §8. Python 3, no external libraries.
Lengths (including T) are integers in units of 10^-6. Other quantities use
10^-10. Only the displays use floats."""
from math import isqrt
from functools import lru_cache

B=10**6
Z=10**10
def ceildiv(x,y):return -(-x//y)
def mul(x,y):return ceildiv(x*y,Z)
def up(x):return ceildiv(x,B)
def times(x,y):return up(x*y)
def toZ(x):return x*(Z//B)

# |sin(pi*j/10000) - sine(j)/D| < 10^-15. Reflect to [0,pi/2],
# use a 19-decimal lower bound for pi and 14 terms by Horner.
D=10**19
PI=31415926535897932384
def sine(j):
    if j>10000:return -sine(j-10000)
    x=min(j,10000-j)*PI//10000
    a=D
    for k in range(13,0,-1):
        a=D-a*x*x//(D*D*(2*k)*(2*k+1))
    return x*a//D
def w(j):
    # Evaluate 2(1-s+sin(2 pi s)/(2 pi))/sin^2(pi s).
    if j>=10000:return 0
    s=sine(j)-10000
    y=sine(2*j)+10000
    num=2*D*(10000-j)//10000+ceildiv(D*y,PI+(y<0))
    return ceildiv(Z*num*D,s*s)
K=[None]+[w(i) for i in range(1,10001)]
def weight(t,u):
    assert u>0
    return ceildiv(K[min(u*10000//t,10000)]*B*B,t*t)

# Gaussian exp(-pi^2*y/2) on a grid of 10^-5. Powers by upward rounding.
# 0.999950654 > 1 - pi²/200000 + (pi²/200000)^2/2.
G=[Z]
for i in range(550000):G.append(mul(G[-1],9999506540))
def gauss(y):
    if y>=0:return G[min(y//10000000,550000)]
    # Only for the cross term, y>=-.25: invert a lower exponential.
    assert y>=-250000*B
    return ceildiv(Z*Z,lower[ceildiv(-y,10000000)])
lower=[Z]
for i in range(25000):lower.append(lower[-1]*9999506519//Z)
def kernel(t,u,x):
    # Symmetric upper bound, by convexity, H=0.1.
    assert x%10==0
    return weight(t,u-x//10)+weight(t,u+x//10)
def norm(x,step):
    return ceildiv(x*step,797884)
def mass(t):return ceildiv(B*B*Z,3*t*t)

L=2500
T=2880000
limit=Z//12-8000000   # allow .0008 for central truncation and the discarded part.
def gap(p):
    # Lower bound for scaled projection in large alternative.
    d=(10*B+isqrt(100*B*B-4*p*p))//2
    return isqrt(B*B-ceildiv(3*p*p*B*B,d*d))
def small(p):
    return (10*B-isqrt(100*B*B-4*p*p)+1)//2
@lru_cache(None)
def cluster(r,h,u,t=T):
    # r <= residual <= h, u <= scaled center. Return upper integral.
    # For z to the left or right of the center use the same envelope.
    d=times(438000,times(h,h))
    cutoff=max(650000,5*(B-times(1414214,h)))
    out=0
    for x in range(0,2260000,L):
        a=x if x+L<=cutoff else max(0,x-d)
        out+=mul(gauss(r*r+a*a),kernel(t,u,x+L))
    return norm(out,L)

def show(label,rows):
    val,*args=max(rows)
    print(label,'margin',float(limit-val)/Z,'at',args)
    return limit-val

# Noncritical. If two representatives have low r but a large center
# second >2.57, the earlier one cannot be both below 1.12 and r<1.
def noncritical():
    # first center lower bound, residual lower and upper
    first=[(gap(y),x,y) for x,y in [(698000,760000),(760000,900000),(900000,B),(B,1400000)]]
    first+=[(1120000,698000,760000),(1120000,760000,900000),(1120000,900000,B)]
    first+=[(1600000,x,y) for x,y in [(560000,610000),(610000,750000),(750000,B),(B,1400000)]]
    first+=[(2570000,0,560000)]
    out=[]
    for u,r,s in first:
        for v,p,m in [(0,560000,610000),(0,610000,750000),(0,750000,B),(0,B,1400000),
                      (2570000,0,100000),(2570000,100000,300000),(2570000,300000,560000)]:
            v=max(v,u+gap(s+m))
            if p<560000 and u<1120000 and s<=B:
                v=max(v,2700000)
            a=cluster(r,s,u)
            b=cluster(p,m,v)
            c=max(cluster(l,h,v+gap(h+m)) for l,h in
                  [(0,200000),(200000,400000),(400000,700000),(700000,B),(B,1400000)])
            out.append((mass(T)+a+b+c,u,r,s,v,p,m,a,b,c))
    return show("noncritical",out)

def harmonic(r,j,q,t,u):
    # r upper, u lower; use t fixed or t a multiple of u.
    # q=2 includes zero contributions only for two odd entries.
    # q=4 covers zero or four; q=6 all larger.
    shift=ceildiv(small(2800000+j*r),2)
    out=0
    v=ceildiv(j*r,2)
    m=3 if q==2 else 5
    root=1732051 if m==3 else 2236068
    a=ceildiv(j*(13000+ceildiv(r*r,4*B)),2)
    for x in range(0,1400000+shift,L):
        y=x+L
        if q>=6:
            z=max(0,ceildiv(2374800-j*r,2)-1)
            height=gauss(z*z+max(0,x-shift)**2)
        else:
            e=(100-m)*x*x//100-ceildiv(root*v*y,5*B)
            assert e>=-250000*B
            g=gauss(e)
            l=(a if q==2 else ceildiv(v,2))+y//10
            s=toZ(times(3141593,l))
            h=mul(s,s)
            if q==4:h=mul(h,h)
            if j==3:
                flip=toZ(times(3141593,max(0,v+y//10-B//2)))
                if q==2:h=max(h,flip)
                # zero odd entries: possible sign change on an even position.
                if q==4:h=max(h,flip)
            height=min(gauss(max(0,x-shift)**2),mul(g,h))
        out+=mul(height,kernel(t,j*u//2,y))
    return norm(out,L)

def min_u(r,q):
    return (2121000 if q==2 else 2049000)-ceildiv(r,5)-ceildiv(r*r,100*B)
def cost4(t,r):
    # |x| in end window <=1.82. D>= (|x|-2r)_+
    d=2*r
    moment=127100+d//2+ceildiv(d*d,1595768)
    return ceildiv(Z*136000*moment*B,t**3)
def critical():
    short=[];middle=[];wide=[]
    for i in range(0,560000,2500):
        r=i+2500
        for q in (2,4,6):
            u=min_u(r,q)
            if r<=300000:
                # Endpoint t=2u for u<=2.39.
                t=2*u
                a=harmonic(r,1,q,t,u)
                b=cluster(i,r,u,t)
                c=harmonic(r,3,q,t,u)
                d=cost4(t,r)
                short.append((mass(t)+a+b+c+d,i,q,a,b,c,d))
                u=2390000
                wide.append((mass(u)+harmonic(r,1,q,u,u)+cluster(i,r,u,u),i,q))
            else:
                a=harmonic(r,1,q,T,u)
                b=cluster(i,r,u)
                c=max(cluster(l,h,u+gap(h+r)) for l,h in
                  [(0,200000),(200000,400000),(400000,700000),(700000,B),(B,1400000)])
                middle.append((mass(T)+a+b+c,i,q,a,b,c))
    return min(show("short",short),show("middle",middle),show("wide",wide))

if __name__=='__main__':
    assert noncritical()>Z//1000
    assert critical()>Z//1000
