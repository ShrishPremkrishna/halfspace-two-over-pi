from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import isqrt, prod
from pathlib import Path
import json, re, sys

scale = 10**9
pi = 314159265358979
def read():
    src = Path("Half/SelContacts.lean").read_text()
    for b,chunk,body in re.findall(r"def contacts([345])_(\d+) : List ContactRow :=([^\]]+)\]",src):
        rows = [tuple(map(int, r.split(','))) for r in re.findall("⟨([^⟩]+)⟩",body)]
        assert rows
        for row in rows:
            assert len(row)==6 and max(i for i,v in enumerate(row[:-1],1) if v)==int(b)
            yield int(b), chunk, row[:-1], row[-1]

def stats(k):
    n = sum(k)
    m = {i:v for i,v in enumerate(k,1) if v}
    d = sum(i*i*v for i,v in m.items())
    total = sum(i*v for i,v in m.items())
    assert 0 < d <= 400 and total%2==0
    B = 1 << (n+2)
    center = total//2*(n+2)
    P = prod((B**i+1)**v for i,v in m.items())
    @cache
    def marks(s):
        if not s: return P
        x = B**s[-1]
        return marks(s[:-1])//(x+1)*(x-1)
    def digit(x): return (x>>center)&(B-1)
    def val(x): return digit(x)+2*((x & ((1<<center)-1))%(B-1))
    Z = digit(P)
    @cache
    def numerator(s):
        return 0 if 0 in s else digit(P+marks(s))-Z
    C = {a:val(P)-val(P+marks((a,))) for a in m}
    M = sum(a*m[a]*C[a] for a in m)
    E = sum(m[a]*(d*C[a]-a*M)**2 for a in m)
    numerator.corr=C
    return m,d,Z,M,E,numerator

def trial(k,r,law,target=None,custom=None):
    m,d,Z,M,E,num=law
    rad = r*(scale//1000)
    bound=2*10**14*(d*scale**2+rad**2)*(2**sum(k)*scale)**2
    root=isqrt(bound//pi)
    if not Z:
        u=isqrt(E*scale**2)//d+1
        assert M*scale-rad*u//scale > 0
        assert (M*scale**2-rad*u)>root and E*scale**2<=(u*d)**2
        return u
    u=isqrt(E*scale**2)//(d*Z)+1
    y=(root-M*scale**2)//(rad*Z)+1
    rhs=M*scale**2+rad*Z*y
    assert rhs>0 and bound < pi*rhs**2 and E*scale**2 <= (u*d*Z)**2
    fourth=sum(a**4*v for a,v in m.items())
    if target is not None:y,u=target,0
    T=scale**4
    if custom:
        height0,raw,prices0=custom
        cu,cv,cs=map(dict,raw)
        pw={(a-1 if b==0 else (a-1,b-1)):v for a,b,v in prices0}
    @cache
    def U(a,b,c):
        if custom:return cu.get(10000*(a+b+c)+100*(a*b+b*c+c*a)+a*b*c,0)*scale**3*Z if a*b*c else 0
        return (T*Z*3*a*b*c*(9*d**2+20*d*(a*a+b*b+c*c)-24*fourth))//(36*d**4)
    @cache
    def last(s):
        return 4*abs(sum(a*U(*(s[:i]+s[i+1:])) for i,a in enumerate(s))-T*num(s))
    types=[0,*m]
    pairs=[(i,j) for i,j in combinations_with_replacement(types,2) if i!=j or i==0 or m[i]>=2]
    def pair(i,j): return (i,j) if i<=j else (j,i)
    for height in [height0] if custom else [1733,1800,1900,2050,2400,1650,1550,1450,2200,2700]:
        h=height*(scale//1000)
        A=3*h*h*scale**2
        H=2*h**3*(y+u)
        if A<=3*T+H: continue
        @cache
        def V(a,b):
            if b==0: return 0
            if custom:return cv.get(10*a+b,0)*scale**3*Z
            return (A-6*T)*Z*b*(d*d+2*b*b*d-fourth)//(2*d**3)-6*a*U(a,b,b)//b
        @cache
        def raw(a,b):
            return (2*A-4*T)*num(pair(a,b))+2*a*V(a,b)
        S={a:(-sum((v-(a==b))*b*raw(a,b) for b,v in m.items()))//d for a in types}
        if custom:S={a:cs.get(a,0)*scale**3*Z for a in types}
        def triple(a,b): return abs(raw(a,b)+b*S[a])
        def edge(a,b,c):
            return abs((A-6*T)*num(pair(b,c))+12*a*U(a,b,c)+b*V(a,c)+c*V(a,b))
        diag={a:4*((A-T-H)*Z+a*S[a]) for a in types}
        diag.update({(a,b):4*((A-3*T-H)*Z+b*V(a,b)+a*V(b,a)) for a,b in pairs})
        if min(diag.values())<=0: continue
        costs={a:{} for a in diag}
        def add(i,j,x):
            if x: costs[i][j]=costs[i].get(j,0)+x
        for a in types:
            for b,v in m.items():
                add(a,pair(a,b),2*(v-(a==b))*triple(a,b))
        for ij in pairs:
            a,b=ij
            add(ij,a,triple(a,b))
            add(ij,b,triple(b,a))
            for c,v in m.items():
                vc=v-ij.count(c)
                if not vc: continue
                add(ij,pair(a,c),2*vc*edge(a,b,c))
                add(ij,pair(b,c),2*vc*edge(b,a,c))
                if not a: continue
                for e,z in m.items():
                    if e<c: continue
                    ve=z-ij.count(e)-(c==e)
                    if ve: add(ij,(c,e),vc*ve*(1+(e!=c))*last(tuple(sorted((a,b,c,e)))))
        w=pw if custom else dict.fromkeys(diag,1000)
        for _ in range(100):
            bad={i:s//diag[i]+1 for i,row in costs.items()
                 if (s:=sum(v*w[j] for j,v in row.items()))>=diag[i]*w[i]}
            if not bad:
                weights=[(i+1,0,t) if type(i)==int else (i[0]+1,i[1]+1,t)
                         for i,t in w.items() if t!=1000]
                return (scale,rad,h,y,u),weights
            if custom:raise AssertionError((k,bad))
            if max(bad.values())>10**10: break
            w.update(bad)

def pair_trial(k):
    m,d,P,M,E,num=stats(k)
    I,J=sorted([i for i in m if i%2 for _ in range(m[i])],reverse=True)
    s=-(-1)**(sum(i*m[i] for i in m)//2)
    x=I+s*J
    Z=I-s*J
    assert Z>=0
    new=Counter(m)
    new[I]-=1;new[J]-=1
    if Z:new[Z]+=1
    l=tuple(new[i] for i in range(1,max(new)+1))
    law=stats(l)
    assert 2*P*2**sum(l)==law[2]*2**sum(k)
    T=scale
    norm=2*d-x*x
    Q=isqrt(T*T*(d+abs(x))**2//(d*norm))+1
    if 100*T*T<=49*Q*Q: return None
    t=isqrt(49*T**4//(100*T*T-49*Q*Q))+1
    C={i:num.corr[i] for i in m}
    H=C[I]+s*C[J]
    A=T*(2*M-x*H)//norm
    B=T*(d*H-x*M)//norm
    v={i:T*C[i]-i*A for i in m}
    err=sum(m[i]*v[i]**2 for i in m)-2*B*(v[I]+s*v[J])+2*B*B
    V=isqrt(err)+1
    bound=2*10**14*(d*T**2+t**2)*(2**sum(k)*T)**2
    Y=(isqrt(bound//pi)-M*T*T+t*V)//(t*P)+1
    R=M*T*T+t*(P*Y-V)
    assert 0<R and bound<pi*R*R
    assert 49*(T**4+(Q*t)**2)<=100*(t*T)**2 and (T*(d+abs(x)))**2<=Q*Q*d*norm
    cert=trial(l,700,law,Y)
    if not cert:return None
    (_,_,h,_,_),weights=cert
    return [I,J,s,Z,list(law[0].items()),T,A,B,V,Q,t,h,Y,weights]

def pair_literal(c):
    def part(v):
        if type(v)==int:return str(v)
        return '['+','.join('('+','.join(map(str,x))+')' for x in v)+']'
    return '⟨'+','.join(map(part,c))+'⟩'

def classify(k,r):
    assert sum(i*i*m for i,m in enumerate(k,1))<=160
    q=sum(k[::2])
    law=stats(k)
    if not law[2]: return 'noTie',trial(k,r,law)
    if q==0:
        assert k[1]%2==0
        return 'halve',None
    cert=trial(k,r,law)
    if cert: return 'direct',cert
    return ('pair' if q==2 else 'left'),None

def scan():
    rows=[]
    for b,chunk,k,r in read():
        label,cert=classify(k,r)
        rows.append((b,chunk,k,r,label,cert))
    assert len({row[2] for row in rows})==len(rows)
    print(len(rows),Counter((b,l) for b,_,_,_,l,_ in rows))
    print(Counter((l,sum(k[::2]) if sum(k[::2])<4 else '4+') for b,c,k,r,l,_ in rows))
    print(Counter((b,l,r) for b,_,_,r,l,_ in rows if r!=700))
    Path('.out/list.json').write_text(json.dumps(rows))

def lean_int(i): return str(i) if i>=0 else f"({i})"
def lean_cert(label,c):
    if label=='direct':
        (t,r,h,y,u),weights=c
        assert (t,r)==(10**9,700000000)
        return '.direct '+' '.join(map(lean_int,(h,y,u)))+' ['+','.join('(%d,%d,%d)'%tuple(w) for w in weights)+']'
    if label=='noTie': return f'.drift {c}'
    return '.other'

from heapq import heappop, heappush
T=10**6
P=10**8
def ceil(a,b):return -(-a//b)
def ceilroot(a,b):
    t=isqrt(a//b)
    return t+(t*t*b!=a)
def metric(k):
    m,d,Z,M,E,num=stats(k)
    n=sum(k)
    def lower(x):return isqrt(314159265358979*d*(x*P)**2//(2*10**14*4**n))
    z=lower(Z);mu=lower(M)
    drift=isqrt(314159265359*E*P*P//(2*10**11*d*4**n))+1
    y=drift+ceil(isqrt(d*(100*d+49)*P*P)+1-10*mu,7)
    c11=num((1,1))
    def shift(i):return i*c11-2*num((1,i))
    L=2*Z;U=2*Z
    for i in m:
        err=sum((v-(i==j))*abs(2*num((i,j))+i*shift(j)+j*shift(i)) for j,v in m.items())
        L=min(L,2*Z+2*i*shift(i)-err);U=max(U,2*Z+2*i*shift(i)+err)
    D=P-z*L//(2*Z)
    A=ceil((z+1)*U,2*Z)-P
    def need(f,D,j):
        top=sorted(f,reverse=True)[0]
        q=[i for i in sorted(f,reverse=True) for _ in range(f[i])][:j]
        v=sum(max(top,3*i) for i in q)+(j-len(q))*top
        return ceilroot((2*T*v)**2,(3*j)**2*D)
    h=need(m,d,2);v=need(m,d,4);w=isqrt(k[0]*T*T//d)
    X=7*T;K=0;hm=0;wm=T;r=T;dm=d
    fourth=sum(i**4*m[i] for i in m)
    for i in [0,*m]:
        for j in [0,*m]:
            if i<j or i==j and i and m[i]<2:continue
            for l in (i-j,i+j):
                f=Counter(m)
                f[i]-=1;f[j]-=1;f[l]+=1
                f={a:c for a,c in f.items() if a and c>0}
                dd=d-i*i-j*j+l*l
                dm=min(dm,dd)
                K=max(K,ceil((fourth-i**4-j**4+l**4)*T,dd*dd))
                X=min(X,isqrt(1570000**2*dd)//max(max(m),l))
                hm=max(hm,need(f,dd,2))
                wm=min(wm,isqrt(f.get(1,0)*T*T//dd))
                r=max(r,ceilroot(dd*T*T,d))
    return k,d,z,y,D,A,h,v,w,X,K,hm,wm,r,dm
def tilt(row,H,W,J,F):
    k,d,z,y,D,A,h,v,w,X,K,hm,wm,r,dm=row
    length=isqrt((2*T*T-H*H)*P*P)//T
    Y=X*W//T
    p=((2000000-K)*1000*X*W*W-1596*(expup(X*X)*W*W+expup(Y*Y)*T*T))//(2000*X*W*W)
    C=10**9*P*(p-J)//(1450*r*F)
    def cmp(a,b):return (length*(2*a*P-(T+a)*D-(T-a)*A)+4*b*P*C-4*T*P*y)//(4*T*P)
    return min(cmp(788424,615132),cmp(900000,435889))
def inverse(row,J,I):
    k,d,z,y,*_=row
    return (11350*z-10000*J*100-1350*I*100-9412*y)//9412
def tables():
    return [[int(v) for v in line.split('⟨')[1].split('⟩')[0].split(',')[1:]] for line in open('Half/TestShiftTables.lean') if line.startswith('def shiftRow')]

F=6283186
def expup(d):
 a=131072*T**4//(131072*T*T+d)+1
 for _ in range(16):a=a*a//(T*T)+1
 return a
def rectangle(H,V,W,z,x,y,separated=False):
 q=y*y+z*z
 r=x*x+z*z
 d=r
 for j in range(2,25,2):
  a=H if j==2 else j*V//2
  u=isqrt(j*q*F*F)+1
  if q*a*a<=y*y*j*T*T:
   u=(F*y*a+isqrt(F*F*z*z*(j*T*T-a*a)))//T+1
   assert F*q*a<=T*y*u and F*y*a<=T*u and (j*T*T-a*a)*z*z*F*F<=(T*u-F*y*a)**2
  if z==3600000 and j==2:u=min(u,F*(y*a+z*(1040000 if separated else 1115000))//T+1)
  d=min(d,r+j*3141590**2-u)
 return max(d,max(0,x*W-T*z)**2//(T*T))

def priced(H,V,W,z,n,separated=False):
 def cell(x,y):
  D=rectangle(H,V,W,z,x,y,separated)
  if separated:
   S=(min(x,10*T-y)*W)**2//(T*T)
   return x,y,D,((y-x)*(expup(D)+expup(max(D,S)))+1)//2,S
  return x,y,D,(y-x)*expup(D)
 def prep(c):
  x,y,_,a=c[:4];u=(x+y)//2
  l,r=cell(x,u),cell(u,y)
  return (l[3]+r[3]-a,c,l,r)
 q=[];a=0
 for i in range(56):
  c=cell(i*125000,(i+1)*125000);a+=c[3];heappush(q,prep(c))
 t=7*W-z;p=t*W;cost=T**3*expup(t*t)
 assert t>0
 while len(q)<n:
  diff,c,l,r=heappop(q);a+=diff
  heappush(q,prep(l));heappush(q,prep(r))
 J=798*(a*p+cost)//(10**15*p)+1
 return J,sorted(u[1] for u in q)
@cache
def key(H,V,W,z,n):
 return (H,V,W,z,priced(H,V,W,z,n)[0],n)
def spec(o,i,m,row):
    k,d,z,y,D,A,h,v,w,X,K,hm,wm,r,dm=row
    return h<=min(o[0],i[0]) and v<=i[1] and w>=max(o[2],i[2]) and hm<=m[0] and wm>=m[2] and inverse(row,o[4],i[4])>=0 and tilt(row,o[0],m[2],m[4],m[3])>=0 and dm>=20
def narrow(row,tab):
    k,d,z,y,D,A,h,v,w,X,K,hm,wm,r,dm=row
    O=[t for t in tab if t[3]==1250000 and h<=t[0] and t[2]<=w and t[0]<=823000]
    I=[t for t in tab if t[3]==3600000 and h<=t[0] and v<=t[1] and t[2]<=w]
    M=[t for t in tab if t[3]!=3600000 and hm<=t[0] and t[2]<=wm]
    if not O or not M or dm<20:return None
    for o in sorted(O,key=lambda o:o[4]):
        ms=[t for t in M if tilt(row,o[0],t[2],t[4],t[3])>=0]
        if not ms:continue
        m=ms[0]
        ok=next((t for t in I if inverse(row,o[4],t[4])>=0),None)
        if ok:return o,ok,m
        return o,None,m

def tup(*xs):return '⟨'+','.join(map(str,xs))+'⟩'
def cert(r,o,i,m):
    k,d,z,y,D,A,h,v,w,X,K,hm,wm,ratio,dm=r
    _,_,Z,M,E,num=stats(k)
    assert spec(o,i,m,r) and d>=20 and D>=0 and A>=0 and D<=2*P
    assert 314159265359*d*(Z*P)**2<=2*10**11*((z+1)*2**sum(k))**2
    b,c,g,l=[a for a,n in reversed(list(enumerate(k,1))) for _ in range(min(4,n))][:4]
    J=o[4];I=i[4];W=m[2];j=m[4];F=m[3]
    L=isqrt((2*T*T-o[0]**2)*P**2)//T
    assert L*100>=115*P
    Y=X*W//T
    p=((2000000-K)*1000*X*W*W-1596*(expup(X*X)*W*W+expup(Y*Y)*T*T))//(2000*X*W*W)
    C=10**9*P*(p-j)//(1450*ratio*F)
    assert p>0 and C>=0 and all(2*a*P>=(T+a)*D+(T-a)*A for a in [788424,900000])
    def price(f,d,H,J,q):
        return max(f)<=q and (2*T*(q*J+sum(max(0,3*i-q)*n for i,n in f.items())))**2<=(3*J*H)**2*d
    f={a:t for a,t in enumerate(k,1) if t}
    assert price(f,d,min(o[0],i[0]),2,max(b,3*c))
    assert price(f,d,i[1],4,max(b,3*l))
    prices=sorted({0,3*b,3*c,3*g,3*l})
    for a in [0,*f]:
        for e in [0,*f]:
            if a<e or a==e and a and f[e]<2:continue
            for q in {a-e,a+e}:
                fm=Counter(f)
                fm[a]-=1;fm[e]-=1;fm[q]+=1
                fm={i:n for i,n in fm.items() if i and n>0}
                dd=d-a*a-e*e+q*q
                assert 20<=dd and dd*T*T<=ratio**2*d and dd*W*W<=T*T*fm[1]
                assert sum(n*i**4 for i,n in fm.items())*T<=K*dd*dd
                assert (X*max(b,q))**2<=1570000**2*dd
                assert any(price(fm,dd,m[0],2,t) for t in [3*q]+[max(t,b,q) for t in prices])
    mu=isqrt(314159265358979*d*(M*P)**2//(2*10**14*4**sum(k)))
    drift=isqrt(314159265359*E*P*P//(2*10**11*d*4**sum(k)))+1
    return tup(tup(P,z,mu,drift,y),tup(D,A,J*100,I*100,L,C),max(b,3*c),max(b,3*l),tup(tup(X,Y,K,p,ratio),b,prices))

light_specs=[
    (596300, 596300, 884000, 1430000, 377139, 0),
    (475000, 475000, 842000, 1250000, 460330, 0),
    (671000, 671000, 690000, 1250000, 488973, 0),
    (500000, 471405, 723553, 3600000, 651797, 0),
    (485072, 419372, 785281, 3600000, 358058, 0),
    (471405, 353554, 912870, 3600000, 189968, 0),
    (350000, 350000, 950000, 1250000, 458313, 1454),
    (480000, 480000, 870000, 1250000, 459740, 550),
    (540000, 540000, 740000, 1250000, 463290, 266),
    (610000, 610000, 740000, 1250000, 471596, 214),
    (675000, 675000, 730000, 1250000, 493554, 141),
    (560000, 560000, 900000, 1430000, 373562, 222),
    (650000, 650000, 791000, 1430000, 402257, 160),
    (790000, 790000, 677000, 1430000, 591303, 95),
    (611776, 506317, 748013, 3600000, 783220, 175),
    (611776, 490991, 779193, 3600000, 641030, 175),
    (557087, 479702, 818812, 3600000, 572967, 77),
    (526235, 450000, 858116, 3600000, 422507, 77),
    (514496, 433013, 897527, 3600000, 333791, 126),
    (476732, 407411, 909872, 3600000, 264714, 175),
    (472456, 377965, 920985, 3600000, 237683, 89),
    (431935, 302354, 950255, 3600000, 143594, 133),
    (500000, 500000, 850000, 1250000, 461418, 280),
    (525000, 525000, 850000, 1250000, 462329, 272),
    (550000, 550000, 750000, 1250000, 468386, 114),
    (575000, 575000, 750000, 1250000, 466352, 237),
    (600000, 600000, 850000, 1250000, 468192, 244),
    (625000, 625000, 750000, 1250000, 478937, 118),
    (650000, 650000, 850000, 1250000, 499563, 58),
    (675000, 675000, 850000, 1250000, 482139, 244),
    (700000, 700000, 850000, 1250000, 494049, 146),
    (725000, 725000, 750000, 1250000, 515997, 146),
    (725000, 725000, 850000, 1250000, 507926, 114),
    (750000, 750000, 750000, 1250000, 528092, 181),
    (775000, 775000, 750000, 1250000, 541883, 251),
    (725000, 725000, 840000, 1430000, 460774, 78),
    (775000, 775000, 700000, 1430000, 564439, 78),
    (800000, 800000, 775000, 1430000, 537175, 140),
    (825000, 825000, 775000, 1430000, 590716, 91),
    (850000, 850000, 775000, 1430000, 660109, 65),
    (324443, 243333, 969943, 3600000, 98525, 100),
    (566139, 509525, 759554, 3600000, 828063, 82),
    (552158, 496942, 803953, 3600000, 639752, 97),
    (515711, 464140, 856762, 3600000, 468858, 74),
    (612373, 510311, 829156, 3600000, 730687, 100),
    (600000, 500000, 860232, 3600000, 653392, 94),
    (582772, 485643, 868744, 3600000, 558250, 100),
    (552345, 414259, 901975, 3600000, 324842, 100),
    (646997, 491910, 856348, 3600000, 696138, 79),
    (342998, 257248, 966345, 3600000, 101304, 300),
    (335673, 251755, 967791, 3600000, 99779, 177),
    (545545, 490991, 838081, 3600000, 504496, 300),
    (521287, 469158, 853382, 3600000, 500584, 70),
    (500000, 450000, 888819, 3600000, 350045, 238),
    (712697, 534523, 845154, 3600000, 999047, 153),
    (348156, 261117, 965307, 3600000, 102178, 750)]
further_specs=[
    (600000, 450000, 883176, 3600000, 448046, 94),
    (510311, 459280, 883883, 3600000, 445996, 71),
    (515711, 360998, 928279, 3600000, 254527, 60),
    (639603, 479702, 866025, 3600000, 607277, 88),
    (552158, 441727, 890327, 3600000, 388566, 94),
    (670821, 447214, 880340, 3600000, 551500, 100),
    (566139, 509525, 792593, 3600000, 765383, 82),
    (566139, 396297, 912870, 3600000, 312647, 82),
    (573540, 401478, 910465, 3600000, 357780, 60),
    (618853, 515711, 850531, 3600000, 688483, 186),
    (625544, 625544, 820922, 1250000, 488668, 65),
    (625544, 521287, 820922, 3600000, 732965, 230),
    (632456, 632456, 843274, 1250000, 473131, 230),
    (632456, 527047, 843274, 3600000, 758863, 230),
    (533002, 479702, 872561, 3600000, 495259, 109),
    (654654, 490991, 859124, 3600000, 625251, 153),
    (662590, 496942, 855398, 3600000, 672809, 142),
    (552158, 496942, 862497, 3600000, 540669, 186),
    (670821, 503116, 851469, 3600000, 696461, 186),
    (566139, 509525, 824310, 3600000, 630607, 186),
    (573540, 516186, 819178, 3600000, 693271, 153),
    (581239, 523115, 779812, 3600000, 801157, 142),
    (697486, 464991, 869917, 3600000, 646964, 131),
    (589256, 530331, 772801, 3600000, 833233, 197),
    (707107, 707107, 866025, 1250000, 491994, 219),
    (707107, 471405, 866025, 3600000, 677261, 164),
    (589256, 471405, 874007, 3600000, 458972, 219),
    (597615, 478092, 870139, 3600000, 486473, 230),
    (639603, 639603, 839372, 1250000, 475005, 209),
    (639603, 533002, 839372, 3600000, 767918, 519),
    (559017, 503116, 858778, 3600000, 556852, 255),
    (679367, 509525, 847318, 3600000, 719623, 286),
    (566139, 566139, 854850, 1250000, 463136, 519),
    (566139, 509525, 854850, 3600000, 572907, 457),
    (688248, 688248, 842927, 1250000, 483048, 519),
    (688248, 516186, 842927, 3600000, 750096, 519),
    (581239, 523115, 813733, 3600000, 718386, 209),
    (589256, 589256, 807946, 1250000, 465552, 426),
    (589256, 530331, 807946, 3600000, 743111, 364),
    (717138, 717138, 861891, 1250000, 495688, 224),
    (717138, 478092, 861891, 3600000, 687771, 488),
    (606340, 485072, 866025, 3600000, 510727, 286),
    (615458, 615458, 861640, 1250000, 467859, 519),
    (615458, 492366, 861640, 3600000, 531372, 550)]

def sample_specs():
    return [tuple(t+[0]) for t in tables()]
separate_specs=[
    (771517, 540062, 830948, 1250000, 497767, 512),
    (771517, 540062, 830948, 3600000, 563881, 256),
    (753779, 527645, 839372, 1250000, 494810, 256),
    (753779, 527645, 839372, 3600000, 535038, 128),
    (737210, 516047, 846989, 1250000, 489956, 256),
    (737210, 516047, 846989, 3600000, 475071, 128),
    (707107, 494975, 860232, 1250000, 482517, 256),
    (707107, 494975, 860232, 3600000, 386581, 128),
    (656533, 459573, 880830, 1250000, 477785, 128),
    (656533, 459573, 880830, 3600000, 284347, 128),
    (721688, 577351, 803637, 1250000, 484525, 1024),
    (721688, 577351, 803637, 3600000, 677372, 512),
    (707107, 565686, 812403, 1250000, 482007, 512),
    (707107, 565686, 812403, 3600000, 632329, 256),
    (693376, 554701, 820412, 1250000, 478864, 512),
    (693376, 554701, 820412, 3600000, 571053, 256),
    (668154, 534523, 834522, 1250000, 474002, 512),
    (668154, 534523, 834522, 3600000, 472490, 256),
    (654654, 545545, 830948, 1250000, 478568, 128),
    (654654, 545545, 830948, 3600000, 552323, 128),
    (668154, 601338, 790569, 1250000, 474177, 1024),
    (668154, 601338, 790569, 3600000, 778077, 512),
    (656533, 590879, 798705, 1250000, 473059, 512),
    (656533, 590879, 798705, 3600000, 740275, 256),
    (645498, 580948, 806225, 1250000, 471189, 512),
    (645498, 580948, 806225, 3600000, 681013, 256),
    (635001, 571501, 813197, 1250000, 469619, 512),
    (635001, 571501, 813197, 3600000, 628498, 256),
    (615458, 553912, 825722, 1250000, 467156, 512),
    (615458, 553912, 825722, 3600000, 539681, 256),
    (625000, 562500, 780624, 1250000, 470382, 256),
    (625000, 562500, 780624, 3600000, 709222, 128)
]
def table_name(x):
    if x in separate_specs:return f'Separated.sepRow{separate_specs.index(x)}'
    if not x[-1]:return f'shiftRow{sample_specs().index(x)}'
    if x in further_specs:return f'listFurther{further_specs.index(x)}'
    return f'listShift{extra_specs().index(x)}'
def ref(x):
    n=table_name(x)
    return f'⟨{n},{n}_entry⟩'

def finite_route(k):
    if k[0]<=10:return None
    r=metric(k)
    pick=narrow(r,light_specs)
    if not pick or not pick[1]:return None
    c=cert(r,*pick)
    return '.light '+c+' '+' '.join(map(ref,pick))
def extra_specs():return [t for t in light_specs if t[-1]]

def table_body(t,separated=False):
    h,v,w,z,j,n=t
    value,data=priced(h,v,w,z,n,separated)
    assert j==value
    name=table_name(t).removeprefix("Separated.")
    a=sum(i[3] for i in data)
    cap='true' if z==3600000 else 'false'
    out=[f'def {name} : ShiftSpec := ⟨{cap},{h},{v},{w},{z},{j}⟩']
    ns=[]
    for i in range(0,len(data),64):
        c=data[i:i+64];u=c[0][0];w=c[-1][1];a0=sum(t[3] for t in c)
        text=',\n      '.join(','.join((f'({t[1]},{t[2]},{t[4]})' if separated else f'({t[1]},{t[2]})') for t in c[j:j+4]) for j in range(0,len(c),4))
        nm=f'{name}_{i//64}'
        out.append(f'private theorem {nm} : Covers {name} {u} {w} {a0} :=\n  covers_of_windows\n    [{text}] (by decide) (by decide +kernel)')
        ns.append(nm)
    while len(ns)>1:
        ns=[f'(Covers.add {ns[i]} {ns[i+1]})' if i+1<len(ns) else ns[i] for i in range(0,len(ns),2)]
    out.append(f'private theorem {name}_covers : Covers {name} 0 7000000 {a} :=\n  {ns[0]}')
    out.append(f'theorem {name}_entry : TableEntry {name} := ⟨_,{name}_covers,by decide +kernel⟩\n')
    return '\n'.join(out)
def shared_tables():
    body='''import Half.TestShiftTables

/-! # Shared shift bounds for the finite rows

Generated by ListLean.md. Partitions and costs are kernel checked.
-/
namespace Halfspace.Two.Test
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

'''
    body+='\n'.join(map(table_body,extra_specs()))
    Path('Half/ListTables.lean').write_text(body+'\nend Halfspace.Two.Test\n')

def auxcert(k,r=700):
    m,d,Z,M,E,num=stats(k)
    T=10**9
    n=sum(k)
    rad=r*(T//1000)
    root=isqrt(2*10**14*(d*T*T+rad*rad)*(2**n*T)**2//pi)
    A=T*M//d
    best=None
    for b in m:
        K={i:(Z if i==b else 0)+(m[b]-(i==b))*num((i,b)) for i in m}
        def test(l):
            V=isqrt(sum(m[i]*(T*num.corr[i]-i*A-l*K[i])**2 for i in m))+1
            Y=((root+1-M*T*T+rad*V)*T)//(rad*Z*(T-m[b]*abs(l)))+1
            return Y,b,l,A,V
        B=(T-1)//m[b]
        a,z=-B,B
        while z-a>5:
            x=(2*a+z)//3;y=(a+2*z)//3
            if test(x)<test(y):z=y
            else:a=x
        v=min(test(l) for l in range(a,z+1))
        if best is None or v<best:best=v
    Y,b,l,A,V=best
    if Y<0:Y=0;best=(Y,b,l,A,V)
    R=10*M*T*T+7*(Z*(T-abs(l)*m[b])*Y-V*T)
    assert R>0 and 2*10**14*(100*d+49)*(2**n*T*T)**2<pi*R**2
    if Y==0:return 'aux',best,None
    t=trial(k,r,(m,d,Z,M,E,num),Y)
    return 'aux' if t else 'pending',best,t

def mix_route(k):
    label,(Y,b,l,A,V),w=auxcert(k)
    if label!='aux':return None
    h,prices=(0,[]) if not w else (w[0][2],w[1])
    return '.mix '+tup(tup(b,scale,l,A,V,Y),h,prices)

def hybrid_tilts(k,r):
    _,d,z,y,D,A,h,v,w,*_=r
    m,*_=stats(k)
    out=[]
    for i in [0,*m]:
        for j in [0,*m]:
            if j>i or i==j and i and m[i]<2:continue
            for u in sorted({i+j,i-j}):
                f=Counter(m)
                f[i]-=1;f[j]-=1;f[u]+=1
                l=tuple(f[t] for t in range(1,max(f)+1))
                law=stats(l)
                H=2*(i*i+j*j)-u*u
                L=isqrt((2*d-H)*P*P//d)
                assert 11*P<=10*L
                def charge(a,b):
                    U=2*a*P-(T+a)*D-(T-a)*A
                    assert U>=0
                    return ceil(4*T*P*y-L*U,4*b*P)
                C=max(0,charge(788424,615132),charge(900000,435889))
                lower=isqrt(314159265358979*d*(law[2]*P)**2//(8*10**14*4**sum(l)))
                Y=ceil(C*scale,lower)
                assert 2*10**14*(2*C*scale*2**sum(l))**2<=314159265358979*d*(law[2]*Y*P)**2
                t=trial(l,700,law,Y)
                if not t:return None
                (_,_,hh,_,_),weights=t
                out.append(f'({i},{j},{u},'+tup(L,C,tup(list(law[0].items()),scale,hh,Y,weights))+')')
    return '['+','.join(out)+']'

def hybrid_specs(row,Y,tab):
    k,d,z,y,D,A,h,v,w,*_=row
    O=[t for t in tab if t[3]==1250000 and h<=t[0] and w>=t[2]]
    I=[t for t in tab if t[3]==3600000 and h<=t[0] and v<=t[1] and w>=t[2]]
    if not O or not I:return None
    o=min(O,key=lambda x:x[4]);i=min(I,key=lambda x:x[4])
    if 9412*(z+1)*Y*T<=(11350*z*T-(10000*o[4]+1350*i[4])*P)*scale:return o,i

def hybrid_code(k,best,tab):
    r=metric(k)
    _,d,z,y,D,A,h,v,w,*_=r
    Y,b,l,AA,V=best
    sel=hybrid_specs(r,Y,tab)
    if not sel:return None
    tt=hybrid_tilts(k,r)
    if tt is None:return None
    m,d,Z,M,E,num=stats(k)
    mu=isqrt(314159265358979*d*(M*P)**2//(2*10**14*4**sum(k)))
    drift=isqrt(314159265359*E*P*P//(2*10**11*d*4**sum(k)))+1
    H,B,G,L=[a for a,n in reversed(list(enumerate(k,1))) for _ in range(min(4,n))][:4]
    data=tup(tup(P,z,mu,drift,y),tup(b,scale,l,AA,V,Y),D,A,max(H,3*B),max(H,3*L),tt)
    return '.hybrid '+data+' '+' '.join(map(ref,sel))


custom_cubics={
    (3, 2, 1, 0, 0):(2050, ([(30301, -196213358), (40502, 16730696), (50703, -90522760), (50804, -10831172), (61106, 165426716), (71612, -29213350)], [(1, 220250000), (2, 881000000), (3, 660750000), (11, 516530149), (12, 87671356), (13, 858182668), (21, -441456865), (22, 2464361846), (23, -1324370595), (31, -1281701172), (32, -67454846), (33, -500000000000)], [(1, 415755594), (2, 6008827460), (3, 6566864537)]), [(1, 0, 100000), (2, 0, 100000), (3, 0, 100000), (4, 0, 100000), (1, 1, 100000), (1, 2, 100000), (1, 3, 100000), (1, 4, 100000), (2, 2, 100000), (2, 3, 100000), (2, 4, 100000), (3, 3, 100000), (3, 4, 100000)]),
    (19, 1, 1, 0, 0):(1733, ([(30301, 500820), (40502, 698112), (50703, 4537728), (61106, 8499643)], [(1, 41933132), (2, 124246316), (3, 256258026), (11, 38928214), (12, 90817226), (13, 210820037), (21, 33555787), (22, -500000000000), (23, 123394334), (31, -58028826), (32, -12878489), (33, -500000000000)], [(1, 312786314), (2, 690467088), (3, 2100361056)]), [(1, 0, 100000), (2, 0, 22942), (3, 0, 100000), (4, 0, 100000), (1, 1, 100000), (1, 2, 22942), (1, 3, 100000), (1, 4, 100000), (2, 2, 5408), (2, 3, 22942), (2, 4, 22942), (3, 4, 100000)]),
    (23, 0, 1, 0, 0):(1733, ([(30301, 423490), (50703, 5034820)], [(1, 41638476), (3, 267675919), (11, 39097539), (13, 214880888), (31, -48988288), (33, -500000000000)], [(1, 309702701), (3, 2122590686)]), [(1, 0, 100000), (2, 0, 20852), (4, 0, 100000), (1, 1, 100000), (1, 2, 20852), (1, 4, 100000), (2, 2, 4446), (2, 4, 20852)]),
    (21, 1, 1, 0, 0):(1733, ([(30301, 473745), (40502, 845610), (50703, 3866373), (61106, 7780819)], [(1, 40201476), (2, 114195496), (3, 232469402), (11, 37359004), (12, 86427917), (13, 194600340), (21, 30054156), (22, -500000000000), (23, 118384591), (31, -46741106), (32, -14780647), (33, -500000000000)], [(1, 299792889), (2, 677654416), (3, 1925037966)]), [(1, 0, 100000), (2, 0, 21822), (3, 0, 100000), (4, 0, 100000), (1, 1, 100000), (1, 2, 21822), (1, 3, 100000), (1, 4, 100000), (2, 2, 4880), (2, 3, 21822), (2, 4, 21822), (3, 4, 100000)]),
    (25, 0, 1, 0, 0):(1733, ([(30301, 434783), (50703, 4202899)], [(1, 40131560), (3, 240789360), (11, 37522864), (13, 198180664), (31, -35520614), (33, -500000000000)], [(1, 298813845), (3, 1895491763)]), [(1, 0, 100000), (2, 0, 20000), (4, 0, 100000), (1, 1, 100000), (1, 2, 20000), (1, 4, 100000), (2, 2, 4083), (2, 4, 20000)]),
    (23, 1, 1, 0, 0):(1733, ([(30301, 446694), (40502, 893389), (50703, 3325392), (61106, 7025652)], [(1, 38542073), (2, 105766619), (3, 212429565), (11, 35861906), (12, 82479740), (13, 180565360), (21, 27821406), (22, -500000000000), (23, 115341824), (31, -35198556), (32, -3596712), (33, -500000000000)], [(1, 287328339), (2, 656918979), (3, 1739250492)]), [(1, 0, 100000), (2, 0, 20852), (3, 0, 100000), (4, 0, 100000), (1, 1, 100000), (1, 2, 20852), (1, 3, 100000), (1, 4, 100000), (2, 2, 4446), (2, 3, 20852), (2, 4, 20852), (3, 4, 100000)]),
    (27, 0, 1, 0, 0):(1733, ([(30301, 427350), (50703, 3561254)], [(1, 38588038), (3, 218665551), (11, 36023936), (13, 183622816), (31, -25514526), (33, -500000000000)], [(1, 287432487), (3, 1710835376)]), [(1, 0, 100000), (2, 0, 19246), (4, 0, 100000), (1, 1, 100000), (1, 2, 19246), (1, 4, 100000), (2, 2, 3775), (2, 4, 19246)]),
    (25, 1, 1, 0, 0):(1733, ([(30301, 419527), (40502, 889906), (50703, 2885838), (61106, 6348761)], [(1, 36963279), (2, 98568744), (3, 195377332), (11, 34446116), (12, 78842949), (13, 168298766), (21, 22582526), (22, -500000000000), (23, 86149316), (31, -23620972), (32, -22899415), (33, -500000000000)], [(1, 275452111), (2, 647550634), (3, 1667439843)]), [(1, 0, 100000), (2, 0, 20000), (3, 0, 100000), (4, 0, 100000), (1, 1, 100000), (1, 2, 20000), (1, 3, 100000), (1, 4, 100000), (2, 2, 4083), (2, 3, 20000), (2, 4, 20000), (3, 4, 100000)]),
    (29, 0, 1, 0, 0):(1733, ([(30301, 410509), (50703, 3056012)], [(1, 37067328), (3, 200163569), (11, 34604273), (13, 170880591), (31, -17940883), (33, -500000000000)], [(1, 276105099), (3, 1557962606)]), [(1, 0, 100000), (2, 0, 18570), (4, 0, 100000), (1, 1, 100000), (1, 2, 18570), (1, 4, 100000), (2, 2, 3510), (2, 4, 18570)]),
    (27, 1, 1, 0, 0):(1733, ([(30301, 392817), (40502, 860456), (50703, 2525253), (61106, 5776804)], [(1, 35469813), (2, 92334117), (3, 180727143), (11, 33112911), (12, 75462186), (13, 157494820), (21, 25144336), (22, -500000000000), (23, 73060277), (31, -16158445), (32, -23634571), (33, -500000000000)], [(1, 264205620), (2, 677450725), (3, 1557845196)]), [(1, 0, 100000), (2, 0, 19246), (3, 0, 100000), (4, 0, 100000), (1, 1, 100000), (1, 2, 19246), (1, 3, 100000), (1, 4, 100000), (2, 2, 3775), (2, 3, 19246), (2, 4, 19246), (3, 4, 100000)]),
    (31, 0, 1, 0, 0):(1733, ([(30301, 389321), (50703, 2651094)], [(1, 35600577), (3, 184475719), (11, 33264649), (13, 159670380), (31, -12119111), (33, -500000000000)], [(1, 265120324), (3, 1429463118)]), [(1, 0, 100000), (2, 0, 17961), (4, 0, 100000), (1, 1, 100000), (1, 2, 17961), (1, 4, 100000), (2, 2, 3280), (2, 4, 17961)]),
    (25, 2, 1, 0, 0):(1733, ([(30301, 360890), (40502, 832204), (50703, 2151187), (50804, 1783868), (61106, 5566024), (71612, 11566675)], [(1, 33904249), (2, 77841388), (3, 177305384), (11, 31413849), (12, 72489783), (13, 151936646), (21, 21994521), (22, 58502039), (23, 67514306), (31, -14407131), (32, -26258687), (33, -500000000000)], [(1, 265917590), (2, 662101790), (3, 1448520189)]), [(1, 0, 100000), (2, 0, 20000), (3, 0, 70711), (4, 0, 100000), (1, 1, 100000), (1, 2, 20000), (1, 3, 70711), (1, 4, 100000), (2, 2, 4083), (2, 3, 14143), (2, 4, 20000), (3, 3, 70711), (3, 4, 70711)]),
    (27, 2, 1, 0, 0):(1733, ([(30301, 340207), (40502, 774819), (50703, 1971297), (50804, 1945133), (61106, 4827653), (71612, 10722015)], [(1, 32590519), (2, 74615136), (3, 164550935), (11, 30549280), (12, 69009948), (13, 137208142), (21, 21320527), (22, 50082102), (23, 72686309), (31, -2892835), (32, -21882997), (33, -500000000000)], [(1, 242509813), (2, 594939175), (3, 1353442399)]), [(1, 0, 100000), (2, 0, 19246), (3, 0, 70711), (4, 0, 100000), (1, 1, 100000), (1, 2, 19246), (1, 3, 70711), (1, 4, 100000), (2, 2, 3775), (2, 3, 13609), (2, 4, 19246), (3, 3, 70711), (3, 4, 70711)]),
    (29, 2, 1, 0, 0):(1733, ([(30301, 317326), (40502, 722798), (50703, 1781172), (50804, 1621888), (61106, 4248022), (71612, 9754519)], [(1, 31359414), (2, 71553587), (3, 153493984), (11, 29455458), (12, 66687921), (13, 129673571), (21, 22685837), (22, 49577457), (23, 69403954), (31, -701674), (32, -16237082), (33, -500000000000)], [(1, 233228665), (2, 567427532), (3, 1214204244)]), [(1, 0, 100000), (2, 0, 18570), (3, 0, 70711), (4, 0, 100000), (1, 1, 100000), (1, 2, 18570), (1, 3, 70711), (1, 4, 100000), (2, 2, 3510), (2, 3, 13131), (2, 4, 18570), (3, 3, 70711), (3, 4, 70711)]),
    (31, 3, 1, 0, 0):(1733, ([(30301, 256504), (40502, 581507), (50703, 1248393), (50804, 1324548), (61106, 3009609), (61208, 3029859), (71612, 7083330)], [(1, 28000635), (2, 63142318), (3, 126409423), (11, 26461612), (12, 59168675), (13, 114312233), (21, 21022548), (22, 44963163), (23, 70383231), (31, 5529564), (32, -607648), (33, -500000000000)], [(1, 217506010), (2, 498298003), (3, 924871520)]), [(1, 0, 100000), (2, 0, 17961), (3, 0, 57736), (4, 0, 100000), (1, 1, 100000), (1, 2, 17961), (1, 3, 57736), (1, 4, 100000), (2, 2, 3280), (2, 3, 10370), (2, 4, 17961), (3, 3, 40825), (3, 4, 57736)]),
    (33, 3, 1, 0, 0):(1733, ([(30301, 240295), (40502, 543216), (50703, 1142025), (50804, 1234830), (61106, 2727881), (61208, 2819385), (71612, 6378710)], [(1, 27057553), (2, 60784222), (3, 119821771), (11, 25615784), (12, 57079732), (13, 109011222), (21, 20538957), (22, 43867915), (23, 69811677), (31, 6501104), (32, 3375834), (33, -500000000000)], [(1, 209776858), (2, 478520836), (3, 878127997)]), [(1, 0, 100000), (2, 0, 17408), (3, 0, 57736), (4, 0, 100000), (1, 1, 100000), (1, 2, 17408), (1, 3, 57736), (1, 4, 100000), (2, 2, 3078), (2, 3, 10051), (2, 4, 17408), (3, 3, 40825), (3, 4, 57736)]),
    (37, 4, 1, 0, 0):(1733, ([(30301, 186292), (40502, 415644), (50703, 816216), (50804, 935288), (61106, 1906503), (61208, 2115242), (71612, 4385592)], [(1, 23738589), (2, 52574349), (3, 98502250), (11, 22537664), (12, 49768484), (13, 91272029), (21, 18750862), (22, 39882895), (23, 65336762), (31, 9046704), (32, 13104023), (33, -500000000000)], [(1, 182735416), (2, 410008938), (3, 725202157)]), [(1, 0, 100000), (2, 0, 16440), (3, 0, 50000), (4, 0, 100000), (1, 1, 100000), (1, 2, 16440), (1, 3, 50000), (1, 4, 100000), (2, 2, 2740), (2, 3, 8220), (2, 4, 16440), (3, 3, 28868), (3, 4, 50000)]),
    (52, 1, 2, 0, 0):(1733, ([(30301, 130882), (40502, 287000), (50703, 523662), (61106, 1190651), (71509, 2279760), (82118, 5192816)], [(1, 19905328), (2, 43190030), (3, 77189814), (11, 19120038), (12, 40661186), (13, 73839175), (21, 16461324), (22, -500000000000), (23, 57627432), (31, 10479420), (32, 19178422), (33, 22077395)], [(1, 147194970), (2, 320765655), (3, 603772942)]), [(1, 0, 100000), (2, 0, 13868), (3, 0, 100000), (4, 0, 70711), (1, 1, 100000), (1, 2, 13868), (1, 3, 100000), (1, 4, 70711), (2, 2, 1942), (2, 3, 13868), (2, 4, 9806), (3, 4, 70711), (4, 4, 70711)]),
    (56, 2, 2, 0, 0):(1733, ([(30301, 107656), (40502, 234024), (50703, 417552), (50804, 510854), (61106, 923596), (71509, 1719423), (71612, 2034463), (82118, 3828141)], [(1, 18032317), (2, 38825839), (3, 67971257), (11, 17348164), (12, 37385856), (13, 64589653), (21, 15184538), (22, 32260894), (23, 53405122), (31, 10516376), (32, 20608255), (33, 27676678)], [(1, 137031236), (2, 298036350), (3, 526051990)]), [(1, 0, 100000), (2, 0, 13364), (3, 0, 70711), (4, 0, 70711), (1, 1, 100000), (1, 2, 13364), (1, 3, 70711), (1, 4, 70711), (2, 2, 1802), (2, 3, 9450), (2, 4, 9450), (3, 3, 70711), (3, 4, 50000), (4, 4, 70711)])
}
def custom_route(k):
    data=custom_cubics[tuple(k)]
    Y,b,l,A,V=auxcert(k)[1]
    h,coeff,prices=data
    assert trial(k,700,stats(k),Y,data)
    return '.custom '+tup(tup(b,scale,l,A,V,Y),h*10**6,prices)+' '+tup(*coeff)

def sharp_tilts(k,r):
    _,d,z,y,D,E,h,v,w,*_=r
    m,_,Z,_,_,num=stats(k)
    n=sum(k)
    x0=735300 if k[1] else 788424
    u0=isqrt(T*T-x0*x0)
    out=[]
    for i in [0,*m]:
        for j in [0,*m]:
            if j>i or i==j and i and m[i]<2:continue
            for s in [1,-1]:
                f=Counter(m)
                f[i]-=1;f[j]-=1
                a=i+s*j
                mm=Z+s*num((i,j))
                L=2*d-a*a
                assert mm>=0 and d>=36 and 115**2*d<=100**2*L
                A=(-2*P*mm*a)//L
                B=(2*P*mm*d)//L
                rr=P*mm-B
                cst=(rr-A*i)**2+(s*rr-A*j)**2+sum(count*(P*(num((i,t))+s*num((j,t)))-A*t)**2 for t,count in f.items() if t)
                U=ceilroot(314159265359*d*cst,8*10**11*4**n)
                Y=isqrt(314159265358979*(d*mm*P)**2//(2*10**14*4**n*L))
                C=U+max(0,ceil(T*y-x0*Y,u0),ceil(T*y-900000*Y,435889))
                f[i-s*j]+=1
                l=tuple(f[t] for t in range(1,max(f)+1))
                law=stats(l)
                lower=isqrt(314159265358979*d*(law[2]*P)**2//(8*10**14*4**sum(l)))
                target=ceil(C*scale,lower)
                assert 2*10**14*(2*C*scale*2**sum(l))**2<=314159265358979*d*(law[2]*target*P)**2
                tx=trial(l,700,law,target)
                if not tx:return None
                (_,_,hh,_,_),weights=tx
                a=tup(tup(A,B,Y,U),C,tup(list(law[0].items()),scale,hh,target,weights))
                out.append(f'({i},{j},{s},'+a+')')
    return '['+','.join(out)+']'

def sharp_code(k):
    r=metric(k)
    _,d,z,y,D,A,h,v,w,*_=r
    assert d>=42
    Y,b,l,AA,V=auxcert(k)[1]
    tab=separate_specs if k[1] else light_specs+further_specs
    o,i=hybrid_specs(r,Y,[t for t in tab if v<=t[1]])
    tt=sharp_tilts(k,r)
    assert tt is not None
    m,d,Z,M,E,num=stats(k)
    mu=isqrt(314159265358979*d*(M*P)**2//(2*10**14*4**sum(k)))
    drift=isqrt(314159265359*E*P*P//(2*10**11*d*4**sum(k)))+1
    H,B,G,L=[a for a,n in reversed(list(enumerate(k,1))) for _ in range(min(4,n))][:4]
    data=tup(tup(P,z,mu,drift,y),tup(b,scale,l,AA,V,Y),max(H,3*B),max(H,3*L),tt)
    return ('.tight ' if k[1] else '.broad ')+data+' '+ref(o)+' '+ref(i)

def route(row,twos):
    k,r,l,c=row
    if l in ('direct','noTie'):return None
    if l=='halve':return '.half '+str(twos[k[1],k[3]])
    if l=='pair' and r==600:
        assert k==[0,0,2,0,0]
        return '.threes'
    if l=='pair':
        p=pair_trial(k)
        if p:return '.pair '+pair_literal(p)
    if l=='left':
        light=finite_route(k)
        if light:return light
    aux=mix_route(k)
    if aux:return aux
    if tuple(k) in custom_cubics:return custom_route(k)
    if k[0]>10:
        hy=hybrid_code(k,auxcert(k)[1],light_specs+further_specs)
        if hy:return hy
        return sharp_code(k)
    return '.pending'

def literal(k,r):
    return '⟨'+','.join(map(str,k+[r]))+'⟩'

def emit(mode):
    if mode=='sharp':
        body="import Half.ListRoutes\nimport Half.ListSeparateTables\nimport Half.ListFurther\n\nnamespace Halfspace.Two.Test\nset_option maxRecDepth 10000\nset_option maxHeartbeats 50000000\n"
        for name,k in [('broad',[33,0,1,0,0]),('tight',[31,2,1,0,0])]:
            body+=f"\nprivate def {name}Sample : ExtraCert :=\n  {sharp_code(k)}\n"
            body+=f"\ntheorem {name}SampleStable (ht : RowsStable contacts2) :\n    RowsStable [{literal(k,700)}] :=\n  extra_sound (cs := [{name}Sample]) ht (by decide +kernel) rows_nil\n"
        Path("Half/ListSharpSample.lean").write_text(body+'\nend Halfspace.Two.Test\n')
        return
    if mode=='separate':
        body="import Half.ListSeparateInt\n\n/-! # Tables for paired frequency windows -/\nnamespace Halfspace.Two.Test.Separated\nset_option maxRecDepth 4096\nset_option maxHeartbeats 8000000\n\n"
        body+='\n'.join(table_body(t,True) for t in separate_specs)
        Path("Half/ListSeparateTables.lean").write_text(body+'\nend Halfspace.Two.Test.Separated\n')
        return
    if mode=='tables':return shared_tables()
    if mode=='further':
        body="import Half.ListTables\n\n/-! # Additional shared entries for the mixed inverse test -/\nnamespace Halfspace.Two.Test\nset_option maxRecDepth 4096\nset_option maxHeartbeats 8000000\n\n"
        body+='\n'.join(map(table_body,further_specs))
        Path("Half/ListFurther.lean").write_text(body+'\nend Halfspace.Two.Test\n')
        return
    rows=json.loads(Path('.out/list.json').read_text())
    chunks={}
    for b,i,k,r,l,c in rows:
        chunks.setdefault(f'{b}_{i}',[]).append((k,r,l,c))
    assert [(b,i,list(k),r) for b,i,k,r in read()]==[tuple(row[:4]) for row in rows]
    src=Path('Half/SelContacts.lean').read_text().split('def contacts2_000')[1].split('def contacts3_000')[0]
    twos={tuple(map(int,r.split(',')[:2])):i for i,r in enumerate(re.findall('⟨([^⟩]+)⟩',src))}
    extras={x:[route(r,twos) for r in chunks[x]] for x in chunks}
    rest={x:[literal(k,r) for (k,r,l,c),e in zip(chunks[x],extras[x]) if e=='.pending'] for x in chunks}
    print(Counter((x[0],e.split()[0] if e else 'base') for x in chunks for e in extras[x]))
    pick=['3_045','4_025']
    todo=[chunk for chunk in chunks if chunk not in pick]
    groups={f'File{i//2:03d}':todo[i:i+2] for i in range(0,len(todo),2)}
    intro='namespace Halfspace.Two.Test\nset_option maxRecDepth 10000\nset_option maxHeartbeats 50000000\n'
    end='\nend Halfspace.Two.Test\n'
    header='\n/-! Generated from SelContacts by ListLean.md. -/\n'+intro
    if mode in ('plan','files'):
        plan='import Half.ListRoutes\nimport Half.ListTwo\n'+header
        for b in (3,4,5):
            keys=[x for x in chunks if x[0]==str(b)]
            for x in keys:
                values=',\n  '.join(rest[x])
                plan+=f'\ndef left{x} : List ContactRow := [\n  {values}]\n'
            names=', '.join('left'+x for x in keys)
            plan+=f'\ndef listPending{b} : List ContactRow :=\n  [{names}].flatten\n'
            plan+=f'\ntheorem fromFiles{b}\n'
            plan+=''.join(f'    (p{x} : Routed contacts{x} left{x})\n' for x in keys)
            plan+=f'    : Routed contacts{b} listPending{b} := by\n  unfold contacts{b} listPending{b}\n'
            plan+=''.join(f'  apply routed_cons p{x}\n' for x in keys)+'  exact routed_nil\n'
        pending=[r for key in chunks for r in rest[key]]
        assert len(pending)==29 and all(not rest[x] for x in chunks if x[0]!='3')
        plan+='\ndef listPending : List ContactRow := [\n  '+',\n  '.join(pending)+']\n'
        plan+='''
theorem fromFiles (h₃ : Routed contacts3 listPending3)
    (h₄ : Routed contacts4 listPending4) (h₅ : Routed contacts5 listPending5)
    (h₂ : TwoInput) (h : RowsStable listPending) :
    RowsStable (contacts3 ++ contacts4 ++ contacts5) := by
  have ht := twos_of_input h₂
  exact upper_lists (h₃ ht h) (h₄ ht rows_nil) (h₅ ht rows_nil)
'''
        Path('Half/ListPlan.lean').write_text(plan+end)
    if mode=='plan': return
    for name,keys in ({'Sample':pick} if mode=='sample' else groups).items():
        body=('import Half.ListBatch\n' if mode=='sample' else 'import Half.ListPlan\n')
        split=mode!='sample' and name!='File000'
        if split: body='import Half.ListParts\n'
        esall=' '.join(e for x in keys for e in extras[x] if e)
        if any(t in esall for t in ['.light ','.hybrid ','.broad ']): body+='import Half.ListFurther\n'
        if '.tight ' in esall: body+='import Half.ListSeparateTables\n'
        body+=header
        for key in keys:
            entries=chunks[key]
            if split:
                # Keep each kernel conversion small, including the merged laws
                # on the two signs of every signed pair in a sharp tilt.
                pieces=[]
                j=0
                while j<len(entries):
                    start=j
                    cost=0
                    while j<len(entries):
                        extra=extras[key][j]
                        kind=extra.split()[0] if extra else ''
                        price={'.broad':8,'.tight':12,'.hybrid':10,'.light':3,'.pair':3}.get(kind,1)
                        if cost+price>24:break
                        cost+=price
                        j+=1
                    part=f'{key}_{start}'
                    code=',\n  '.join(lean_cert(l,c) for k,r,l,c in entries[start:j])
                    ex=',\n  '.join(e for e in extras[key][start:j] if e)
                    left=','.join(literal(k,r) for (k,r,l,c),e in zip(entries[start:j],extras[key][start:j]) if e=='.pending')
                    rs=f'((contacts{key}.drop {start}).take {j-start})'
                    body+=f'\nprivate def cert{part} : List RowCert := [\n  {code}]\n'
                    body+=f'private theorem check{part} : batchCheck {rs} cert{part} = true := by decide +kernel\n'
                    body+=f'private def extra{part} : List ExtraCert := [\n  {ex}]\n'
                    body+=f'private theorem part{part} : Routed {rs} [{left}] :=\n  routed_complete (es := extra{part}) check{part} (by decide +kernel) (by rfl)\n'
                    pieces.append(f'part{part}')
                proof=pieces.pop()
                for term in reversed(pieces):proof=f'(routed_append {term} {proof})'
                body+=f'\ntheorem list{key} : Routed contacts{key} left{key} :=\n  {proof}\n'
                continue
            code=',\n  '.join(lean_cert(l,c) for k,r,l,c in entries)
            body+=f'\nprivate def cert{key} : List RowCert := [\n  {code}]\n'
            body+=f'private theorem check{key} : batchCheck contacts{key} cert{key} = true := by decide +kernel\n'
            if mode=='sample':
                assert not any(extras[key])
                body+=f'theorem list{key} : RowsStable contacts{key} :=\n  batch_sound check{key} rows_nil\n'
            else:
                ex=',\n  '.join(e for e in extras[key] if e)
                body+=f'private def extra{key} : List ExtraCert := [\n  {ex}]\n'
                body+=f'theorem list{key} : Routed contacts{key} left{key} :=\n  routed_complete (es := extra{key}) check{key} (by decide +kernel) (by rfl)\n'
        Path(f'Half/List{name}.lean').write_text(body+end)
    if mode=='sample':return
    body='import Half.ListSample\n'+''.join(f'import Half.List{name}\n' for name in groups)+header
    for b in (3,4,5):
        body+=f'\ntheorem joined{b} : Routed contacts{b} listPending{b} :=\n  fromFiles{b}\n'
        for x in chunks:
            if x[0]==str(b):
                body+=f'    (fun _ _ => list{x})\n' if x in pick else f'    list{x}\n'
    body+='''
theorem listComplete (h₂ : TwoInput) (h : RowsStable listPending) :
    RowsStable (contacts3 ++ contacts4 ++ contacts5) :=
  fromFiles joined3 joined4 joined5 h₂ h
'''
    Path('Half/ListJoin.lean').write_text(body+end)
    import hashlib
    lines=['| File | Bytes | SHA-256 | Chunks | Methods |','|---|---:|---|---|---|']
    for name,keys in {'Sample':pick,**groups}.items():
        path=Path(f'Half/List{name}.lean')
        data=path.read_bytes()
        counts=Counter(e.split()[0][1:] if e else row[2] for x in keys for row,e in zip(chunks[x],extras[x]))
        methods=', '.join(f'{v} {k}' for k,v in sorted(counts.items()))
        lines.append(f"| {path.name} | {len(data)} | {hashlib.sha256(data).hexdigest()} | {', '.join(keys)} | {methods} |")
    Path('.out/list-manifest.md').write_text('\n'.join(lines)+'\n')
if __name__=='__main__':
    if len(sys.argv)==1: scan()
    else:
        assert sys.argv[1:] in (['sharp'],['separate'],['sample'],['plan'],['tables'],['further'],['files'])
        emit(sys.argv[1])
