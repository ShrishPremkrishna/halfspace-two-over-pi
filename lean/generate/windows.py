"""Count candidate leaves by odd count (by mass for fixed odd counts).
Used only for sizing. Lean checks membership and the actual enumeration."""
from collections import Counter
from math import isqrt

def counts(zone):
    kind, *args = zone.split('-')
    x = int(args[0])
    a, low, qlo, qhi, top, den, num = 8, 0, 24, 10000, 1, 5, 16
    if kind == 'odd':
        lo, hi, num, den, qlo, qhi = 308, int(args[1]), 7, 1, x, x
    elif kind == 'middle':
        lo, hi, low, a, top = max(400,16*x*x), 10*(61*x*x-1)//11, 11, x, x-2
    elif kind == 'big':
        lo, hi, a, top = 400, 16*x*x-2, x, x-2
    else:
        lo = hi = x
        if kind == 'low': num, den, qlo = 7, 1, 1
    emax = 61*x*x-1 if kind == 'middle' else num*hi//den
    hist = Counter()
    def visit(b,d,e,q,good,sixth=0,pair=()):
        if b == 1:
            if not good: return
            start = max(0,lo-d,(e*den+num-1)//num-d,qlo-q)
            if kind == 'middle':
                S = 365*(isqrt(10000*sixth)+1)//100+5001
                P = 10000*sum((pair+(1,1))[:2])**2
                U = max(0,116*e-S-1)
                t = max(lo,(5*e+15)//16,U//87+1)
                if P<=1225*t: t=max(t,U//68+1)
                if P<=784*t: t=max(t,U//62+1)
                start=max(start,t-d)
            stop = min(hi-d,qhi-q,10*e//low-d if low else hi)
            for m in range(start+(start+d)%2,stop+1,2):
                hist[(d if kind=='odd' else q)+m] += 1
            return
        while d<=hi and e<=emax and q<=qhi:
            visit(b-1,d,e,q,good,sixth,pair)
            sixth += b*b*(b*b-1)**2
            if len(pair)<2: pair += (b,)
            good |= b>top+1
            d += b*b
            e += b*b*(b*b-1)
            q += b%2
    visit(a,0,0,0,False)
    return hist

def cuts(zone,size):
    hist = counts(zone)
    n, result = 0, []
    for x, count in sorted(hist.items()):
        if n and n+count > size:
            result.append(x-1)
            n = 0
        n += count
    return result

if __name__=='__main__':
    import sys
    for z in sys.argv[1:]:
        h=counts(z)
        print(z,sum(h.values()),max(h.values(),default=0),cuts(z,900)[:25])
