"""Generate the input for select_middle.cpp, using Select §24.2 arithmetic."""
from math import isqrt
from functools import lru_cache
import sys
from select_cell_tables import E, Q, PI, D, up, exlo, exup, fixed, tangent, central, Gup, K, Z

T,L=2800,1060
A=10**6
@lru_cache(None)
def floor_price(H,b,B):
    # Scaled variable u in thousandths. Upper bounds throughout.
    a2=min(2*H,isqrt(isqrt(8*B*B*1000**2))+1)
    price=0
    for i in range(b*1000//a2,T):
        j=i+1
        # dist^2 in millionths.
        z=max(1000*A//a2,i*A//B)
        if 3*j<=2000:
            d=z*z*(16*A-27*j*j)//(16*A*A)
        elif 3*i>=2000 and j<=1000:
            d=(1000-j)**2*A//(B*B)
        else:
            d=0
        f=exup(E*PI**2*max(d,L*L)//(2*A*D**2))
        # d=2 and d>=4; tangent of the continuous mass minimization
        # at 4 is nonnegative for the latter.
        if 9*j*j<=8*b*1000:
            def dot(m):
                return isqrt(isqrt(j**4*m**3*A**4//(b*b*A)))+1
            q=dot(2)
            g=Gup(max(0,(2*A-q)*5000//A))
            e2=exup(E*PI**2*max(0,z*z//A+2*A-2*q)//(2*A*D**2))
            e4=exup(E*PI**2*max(0,z*z//A+4*A-2*dot(4))//(2*A*D**2))
            f=min(f,max(up(e2*g*g,Q**2),e4))
        price+=K[i*10000//T]*f
    return up(price*Q*1000**2*A,Z*E*T*T*b*797884)

def boxes():
    hs=[200,260,300,330,360,390,420,450,490,530]
    for b in range(160,280,30):
        for h,H in zip(hs,hs[1:]):
            if b>=H or h*h>(b+30)*1000:continue
            if (b==220 and 330<=h<390) or (b==250 and 330<=h<420):
                for l in range(b,b+30,10):
                    for a in (h,h+15):
                        yield a,a+15,l,l+10
            else:
                yield h,H,b,min(b+30,H)

@lru_cache(None)
def gain(h,b,B):
    return central(h,530,b,B,T,L)[0]

@lru_cache(None)
def pair(H,b,B):
    c=min(2*H,isqrt(isqrt(8*B*B*1000**2))+1)
    F=exlo(up(E*(PI+1)**2*L**2,2*D**2*A))
    price=0
    for i in range(A//c,c+L):
        d=max(0,i*i+2*A-2*(i+1)*c)
        if d>=L*L:continue
        g=Gup(max(0,(2*A-(i+1)*c)*5000//A))
        p=up(exup(E*PI**2*d//(2*A*D**2))*g*g,Q**2)
        price+=K[i*b*10//T]*max(0,p-F)
    return up(price*Q*1000*A,Z*E*T*T*797884)

def lower_boxes():
    for b in range(40,160,20):
        for h in range(200,400,40):
            if h*h>(b+20)*1000:continue
            if (h,b)==(200,60):
                for i in (200,220):
                    for j in (60,70):
                        yield i,i+20,j,j+10
            else:
                yield h,h+40,b,b+20

def upper_boxes():
    split={280:[360,380],290:[390],300:[360,380],310:[390,410,430],320:[420,440]}
    for b in range(280,330,10):
        for h in range(b,550,20):
            H=min(h+20,550)
            if h*h>(b+10)*1000:continue
            if h in split[b]:
                for i in (h,h+10):
                    for j in (b,b+5):
                        yield i,i+10,j,j+5
            else:
                yield h,H,b,b+10

def extra_boxes():
    for h in range(330,550,10):
        for b in (330,335):
            if b==335 and 390<=h<420:
                for i in (h,h+5):
                    for l,r in ((335,337),(337,340)):
                        yield i,i+5,l,r
            else:
                yield h,h+10,b,b+5

def main():
    print(T,L)
    fixed(T,L)
    print(Q*exlo(up(E*(PI+1)**2*L**2,2*D**2*1000**2))//E)
    ts=[1600,2400,2800,3000,3200,3400,3500,3600,3700,3800,3900,
        4000,4100,4200,4300,4400,4450,4500,4600,4700,4800,4900,4950,4980,4990]
    print(len(ts))
    for x in ts:print(*tangent(x))
    mode=sys.argv[1] if len(sys.argv)>1 else 'middle'
    domain={'middle':boxes,'lower':lower_boxes,'upper':upper_boxes,'extra':extra_boxes}
    for h,H,b,B in domain[mode]():
        credit=min(gain(h,i,min(B,i+4))-floor_price(H,i,min(B,i+4))
                   -(pair(H,i,min(B,i+4)) if B>280 else 0)
                   for i in range(b,B,4))
        print(h,H,b,B,credit,flush=True)

if __name__=='__main__':
    main()
