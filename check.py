"""Check paper examples and source inventories. Python 3.10 or later, standard library only.

    python3 check.py [LEAN]          the numbers, and the names in claims.md
    python3 check.py [LEAN] --lean   print a Lean file with `#check @name` for every name in claims.md

LEAN is the packaged Lean folder containing Half, replay and generate (default: lean next to this file).
Without it the names cannot be checked, and the program ends with an error.

This is a comparison of the text with exact or floating point values. It is not a part of the proof,
which is checked in Lean. Each check names the place in the paper."""
from ast import literal_eval
from csv import DictReader
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import permutations
from math import comb, cos, exp, isqrt, log, pi, sin, sqrt, tan
from pathlib import Path
import random, re, sys

K = 2/pi
kappa = sqrt(K)
P = lambda n: comb(n, n//2)/2**n
done = []


def ok(place, *tests):
    assert all(tests), (place, tests)
    done.append(place)


# Section 2: the numbers of blocks with d <= 160 and R <= 8, by maximum
def blocks(D):
    out = {}
    def go(j, d, f, odd, top):
        """counts of entries j, j-1, ..., 1 still to choose"""
        if j == 0:
            if d and f <= 8*d and odd % 2 == 0:
                out[top] = out.get(top, 0)+1
            return
        c = 0
        while d+c*j*j <= D:
            go(j-1, d+c*j*j, f+c*j**4, odd+c*j, top or (j if c else 0))
            c += 1
    # an entry j needs j^2(j^2-1) <= 7 D
    go(max(j for j in range(1, 20) if j*j*(j*j-1) <= 7*D), 0, 0, 0, 0)
    return out


ok('Section 2, numbers of blocks', blocks(160) == {1: 80, 2: 1600, 3: 8988, 4: 11969, 5: 2933})

# Section 3: flat blocks
ok('(3.3)', *[P(n)**2*(n+m*m) > K for n, m in
              [(4, .726), (6, .72041), (8, .71736), (10, .71544), (12, sqrt(.51)), (14, sqrt(.51)), (200, sqrt(.51))]])
ok('two bits', 2/sqrt(2+.714**2) >= 1.24, .62+.37*sqrt(1-1.24**2/2) >= sqrt(.63662) > kappa,
   sqrt(1-1.24**2/2) <= .573, sqrt(2)*.573 <= .82, 1.24-.82 > .30*.573)
ok('four bits', .75/sqrt(2)+sqrt(1-.75**2)/3 > .726, sqrt(1+(.726/.8)**2) < 1.4,
   all(sqrt(4-3*x*x)+x <= 2.4 for x in [.8+i/1000 for i in range(201)]),
   min(3*x+4*(1-x*x)/2.4 for x in [.8+i/1000 for i in range(201)]) > 3-1e-12,
   all(sqrt(1+x*x)+x <= 1+1.36*x+1e-12 for x in [i/1000 for i in range(801)]),
   min((3*x+4*(1-x*x)/(1+1.36*x))/sqrt(2) for x in [i/1000 for i in range(801)]) > 2.178,
   2*sqrt(.96)+.2*sqrt(2) > 2.178, 1+sqrt(1.5) > 2.178,
   4/sqrt(4+.714**2) >= 1.81, sqrt(1-1.81**2/4) <= .426, 1.81-2*.426 > .8*.426)
ok('six and more bits', all((1+2/n)/sqrt(2-4/n) <= (4/3)/1.15 for n in range(6, 200, 2)), .714*(4/3)/1.15 < .85,
   *[1-21.8*e > exp(-(2*pi*l)**2/2) for e, l in [(.032493, .2499), (.021709, .181), (.016225, .150)]])
m0 = lambda n: sqrt((1-1/(n-1)**2)/2)
for n in (6, 8, 10, 12, 50):
    rows = [(1/sqrt(2), m0(n)/2), (m0(n), n/(2*(n-1))*m0(n-2)), ((2-1/n)**-.5, m0(n)/2-1/(2*(n-1)))]
    ok('pairs at cosine .85', *[.85*A+sqrt(1-.85**2)*B > .74 for A, B in rows])

    if n >= 12:
        rows.append((n/(sqrt(2)*(n-1)), .20))
        ok('pairs at cosine .962', *[.962*A+sqrt(1-.962**2)*B >= .962*.69+.27*.20 >= sqrt(.51) for A, B in rows])
    else:
        w0 = {6: (.644174, .562916, .758489), 8: (.644174, .554401, .716421), 10: (.644174, .559723, .692104)}[n]
        mu = {6: .72041, 8: .71736, 10: .71544}[n]
        g1, g2 = {6: (.650, 1.027), 8: (.679, .981), 10: (.708, .954)}[n]
        norms = sqrt(2), sqrt(2-4/n), sqrt(2-1/n)
        ok('the nine pair tests', *[w*A+sqrt(1-w*w)*B >= mu and w*N <= k and w <= .759
                                    for w, (A, B), N, k in zip(w0, rows, norms, (.911, g1, g2))])

# Section 4: few ones and four ones
for h in range(1, 400):
    if h % 2:
        q = P(h+1)
        ok('no ones', (h+1)**2 > (h+.1225)*(h+1.5+1/(8*h+12)))
        ok('two ones, odd', (q/2*(4*(h+1)+.81*5/12))**2 > K*(4*h+2+.81**2))
        if h >= 5:
            ok('four ones, odd', (2*h+2.64)**2 > (4*h+4.49)*(h+1.5+1/(8*h+12)), 1/(2*sqrt(h*(h+1))) <= .1)
    else:
        ok('two ones, even', P(h)**2*(2*h+4/3)**2 > K*(4*h+3))
        g = sqrt((h+1)/h)
        A, B = g*h*h/(4*(h+1)*(h+2)), (1/4 if h == 2 else 3/16)
        low = min(A*w+B*sqrt(1-w*w) for w in (0, .85))
        ok('four ones, even', P(h)*low >= (.109 if h == 2 else 9/128 if h == 4 else .185*P(h)), .70*g*(h+2)/(2*(h+1)) <= .85,
           (P(h)*(2*h+1.5+.7*low))**2 > K*(4*h+4.49),
           h < 6 or (2*h+1.5+.7*.185)**2 > (4*h+4.49)*(h+.5+1/(8*h+4)))


def lone_low(m, th, g, A, F):
    """the lower bound for E(|V| | H = 0) from (4.5) with the printed moments, less the drift"""
    D = m*(m-1)
    m22, m31, m211, m1111 = (1/D, -1/D), (0, -1/D), (-1/D/(m-2), 2/D/(m-2)), (3/D/(m-2)/(m-3), -6/D/(m-2)/(m-3))
    lin = lambda *t: [sum(c*v[i] for c, v in t) for i in (0, 1)]
    L4 = lin((2, (0, 1/m)), (8, m31), (6, m22))
    LS = lin((2*(m-2), m22), (-2*(m-2), m1111))
    SS = lin((m-2, (0, 1/m)), (-4*(m-2), m31), (3*(m-2), m22), ((m-2)*(m-4), m22), (-2*(m-2)*(m-4), m211), ((m-2)*(m-4), m1111))
    c2, c4 = lin((th*th, L4), (2*th, LS), (1, SS))
    assert c4 < 0
    U, y = th*g*g+F, (m-2)*(m+2*th)/D*A
    second = U*U+2*U*y+4*th*th*g*g*2*(m-2)/D*A+(c2+c4/m)*A*A+16*(th*g*(m-th*(m-4))/D)**2*A/-c4
    return sqrt(((1-th)*g*g+(U+y)**3/second)/2)-2*g/(m+4)


for m, t, th, top, need in [(6, .6, 1, .61, .485), (8, .654, 1, 1, .553), (10, .7, 5/7, 1, .587)] + \
        [(m, sqrt(.5), 4/7, 1, None) for m in (12, 14, 20, 40, 100, 1000)]:
    if need is None:
        need = ((8*m+4)*(2*m+5)-8*(8*m+4)+2*m+9)*(m+2)/(sqrt(2)*(8*m+4)*(2*m+5)*m)
    p = P(m)*m/(m+2)
    s = (sqrt(K*(m+4+t*t))-(m+2)*P(m))/(t*p)
    low = min(lone_low(m, th, g, A*i/40, A*(1-i/40)) for g in [top*i/60 for i in range(61)] for A in [1-m*g*g/(m+4)] for i in range(41))
    ok('one two', s < need, low >= need, top*(1-2/(m+4)) >= need)


# (4.2), (4.3), Lemma 4.1 and (4.6): exact ties, deletion and the two moments of Z. The number of twos is h here
def ties(h, m):
    """number of sign choices of the ones for each sum of the twos, and p"""
    w = {i: comb(h, (h+i)//2)*comb(m, m//2-i) for i in range(-h, h+1, 2) if abs(i) <= m//2}
    return w, Fr(sum(w.values()), 2**(h+m))


def data(h, m):
    w, p = ties(h, m)
    s = sum(w.values())
    t1 = Fr(sum(i*i*c for i, c in w.items()), s)
    t2 = (Fr(sum(i**4*c for i, c in w.items()), s)+2*t1)/3
    xi = ties(h-1, m)[1]/p-1
    return p, xi, t1, t2


for h in range(1, 12):
    for m in range(4, 30, 2):
        p, xi, t1, t2 = data(h, m)
        d = 4*h+m
        ok('(4.2) and (4.3)', t1 == Fr(h*m, 2)*xi,
           3*t2 == Fr(h*m, 2)*(m//2-1)+(m//2+2-(m//2-1)*(m//2-1+2*h))*t1,
           h < 2 or (h+m//2)*p == m//2*ties(h-1, m)[1]+(h-1)*ties(h-2, m)[1],
           h < 2 or m < 6 or p >= Fr(comb(d, d//2), 2**d)*(1-Fr(3*h, (d-1)*(d-3))))
        M = sum(abs(2*(2*i-h)+2*j-m)*comb(h, i)*comb(m, j) for i in range(h+1) for j in range(m+1))
        ok('(4.1)', Fr(M, 2**(h+m)) == p*(d+2*h*xi))
        if h >= 2:
            smaller = ties(h-1, m-2)[0]
            pairs = ties(h-2, m)[0]
            # Compare after clearing the probabilities in the deletion identity.
            for i in range(-h, h+1, 2):
                left = (2*h*m*(m-2)+8*(h+m-1)*h*h)*ties(h, m)[0].get(i, 0)
                right = 8*h*m*(m-1)*(smaller.get(i-1, 0)+smaller.get(i+1, 0))
                right += 32*(h+m-1)*h*(h-1)*pairs.get(i, 0)
                ok('Lemma 4.1, deletion', left == right)


@lru_cache(None)
def law(h, m):
    """Independent walk weights for small examples of the substitution in Lemma 4.1."""
    if h == 0:
        return {0: Fr(1)}
    out = {}
    for j, c in law(h-1, m+2).items():
        for i, f in [(j+1, (m//2-j)*(m//2+1-j)), (j-1, j*(m+2-j))]:
            if f:
                out[i] = out.get(i, 0)+c*f
    s = sum(out.values())
    return {j: c/s for j, c in out.items()}


def matrix(h, m):
    """g and U as printed in (4.6) and after it"""
    _, _, t1, t2 = data(h, m)
    eta = Fr(4*h+m, h*m)
    D = [m*(m-1), h*(h-1)]
    g = [1+(m-4*t1)/D[0], 1+(h-t1)/D[1], eta*t1, Fr(1)]
    b = [Fr(-4, D[0]), Fr(-1, D[1]), eta, Fr(0)]
    U = [[g[i]*g[j]+(t2-t1*t1)*b[i]*b[j] for j in range(4)] for i in range(4)]
    for i, n, dl, ph, l, G in [(0, m, Fr(m, 2), Fr(m*m, 4)-2*m*t1+4*t2, 2*m*t1-4*t2, 4),
                               (1, h, (h-t1)/2, (h*h-2*h*t1+t2)/4, h*t1-t2, 2)]:
        if n <= 2:
            continue
        om = 12*(ph-dl)/(D[i]*(n-2)*(n-3)) if n > 3 else 0
        ga = 4*dl/D[i]+2*om
        ze = eta/(4*ga)*(4*G*l/(D[i]*(n-2)))**2
        U[i][i] += 4*dl/D[i]+om-4*ph/D[i]**2-ga/n
        U[i][2] += 2*eta*l/D[i]+ze/2
        U[2][i] = U[i][2]
    U[0][1] += 4*(t1*(m-2)/(h*D[0])+2*(t2-t1)/(D[0]*D[1]))
    U[1][0] = U[0][1]
    return g, U


rng = random.Random(1)
for h, m in [(2, 4), (2, 6), (3, 6), (4, 4)]:
    L = law(h, m)
    _, _, t1, t2 = data(h, m)
    ok('Lemma 4.1', sum(j*c for j, c in L.items()) == t1, sum(j*j*c for j, c in L.items()) == t2)
    g, U = matrix(h, m)
    for _ in range(4):
        a = [rng.randint(-6, 6) for _ in range(m)]
        c = [rng.randint(-6, 6) for _ in range(h)]
        a = [m*x-sum(a) for x in a]
        c = [h*x-sum(c) for x in c]
        mean = rng.randint(-20, 20)*m         # added to the twos; the ones get -2h/m of it
        free = rng.randint(0, 900)
        w = [sum(x*x for x in a), sum(x*x for x in c), Fr((4*h+m)*h*mean*mean, m), free]
        z1 = z2 = Fr(0)
        pa = list(permutations(range(m))) if m < 6 else [rng.sample(range(m), m) for _ in range(1500)]
        pc = list(permutations(range(h)))
        exact = m < 6
        for T, pr in L.items():
            s1 = s2 = Fr(0)
            for q in pa:
                x = [a[i]-2*h*mean//m for i in q]
                e1 = sum((x[i]-x[i+1])**2 for i in range(2*T, m, 2))
                for r in pc:
                    y = [c[i]+mean for i in r]
                    Z = free+e1+sum((y[i]-x[2*i]-x[2*i+1])**2 for i in range(T)) \
                        + sum((y[i]-y[i+1])**2 for i in range(T, h, 2))
                    s1 += Z
                    s2 += Z*Z
            z1 += pr*s1/(len(pa)*len(pc))
            z2 += pr*s2/(len(pa)*len(pc))
        G = sum(x*y for x, y in zip(g, w))
        Q = sum(U[i][j]*w[i]*w[j] for i in range(4) for j in range(4))
        if exact:
            ok('(4.6), all matchings', z1 == G, z2 <= Q)
        else:
            ok('(4.6), sampled matchings', abs(z1/G-1) < .1, z2 <= Q*Fr(11, 10))

# Section 5
grid = [i/500 for i in range(1, 15000)]
ok('minorants', max((1-cos(x))/x for x in grid) < .725,
   max((1-cos(.6*x)+.2*(1-cos(2.05*x)))/x for x in grid) < .519,
   max((1-cos(1.25*x)+.135*(1-cos(3.6*x)))/x for x in grid) < .9412)
ok('(3,3,2)', (4-.6/sqrt(44))**2 > 22.36*K, 22**2 == 4*11**2)
high = [(4.2, 4.4, 1.3, .4345, .006613, .23088), (4.4, 4.7, 1.3, .4345, .010468, .24746), (4.7, 5, 1.3, .4345, .010468, .26357),
        (5, 5.35, 1.1, .5535, .007607, .28241), (5.35, 5.75, 1.1, .5535, .020376, .30379), (5.75, 6.5, 1.1, .5535, .020376, .34454),
        (6.5, 7.5, 1.1, .5535, .0451, .39787), (7.5, 7.9, 1.1, .5535, .097217, .4164), (7.9, 8, 1.1, .5535, .12262, .42041)]
margins = []
for R, _, z, J, L, B in high:
    v = .7/(.725*z)
    margins.append(.0816*(R-1)+.9869*v-.0034-.054*L-(.496+v*(J+L)+.7*(B+.26*L)))
ok('Table 4 and (5.16)', .0006 < min(margins) < .0007, all(a[1] == b[0] for a, b in zip(high, high[1:])))

# Section 5.4, with integrals by the midpoint rule. T is the Gaussian tail of the normalized integral
T = lambda x: kappa*exp(-x*x/2)/x
dist = lambda u: abs(u-pi*round(u/pi))
cap = lambda R, d: (.5+sqrt((R-1)*d+.25))/d
second = lambda s, R: .4*sqrt(R)*s**1.5/(1-s)**2.5


def middle(y, R):
    """the least mean of dist(ky)^2/k^2 with weights of mean k^2 = R; larger k count 0 at 16"""
    pts = [(k*k, (dist(k*y)/k)**2) for k in (1, 2, 3)]+[(16, 0)]
    return min([v for x, v in pts if x <= R] +
               [((X-R)*v+(R-x)*V)/(X-x) for x, v in pts for X, V in pts if x <= R < X])


def outer(R, z, d, q=None, stop=0.):
    """the integral of the shifted Gaussian from .4 to the end, and the least root of G on both ranges"""
    n = 4000
    h = (pi/2-stop/sqrt(d)-.4)/n
    total, low, first = 0, 9, 9
    for i in range(n):
        y = .4+(i+.5)*h
        u = pi/2-y
        G = d*middle(y, R) if y <= 1.31 else 0
        if q is not None:
            G = max(G, ((16-R)*d-64*q)/12*min(y, u)**2)
        if u <= pi/12:
            odd = max(0, 6*pi*pi-pi*(24**3*R/d)**.25*sqrt(d)*u) if q is None and not stop else 0
            G = max(G, (25-R)/24*d*u*u+odd)
        low = min(low, sqrt(G))
        if y <= .94:
            first = min(first, sqrt(G))
        total += exp(-max(0, sqrt(G)-z)**2/2)
    return kappa*sqrt(d)*total*h, low, first


a, b = .959*308**.25, 1.082*308**.25*.88
ok('the cutoffs', .959*sqrt(cap(8, 308)*sqrt(308)) < 1.57, 1.082*sqrt(cap(8, 308)*sqrt(308)) < 1.77, a > 4.01,
   all(abs(cos(x)) <= exp(-x*x/2) for x in [i/1000 for i in range(1771)]),
   all(dist(x)**2 >= x*x-.172*x**4-1e-9 for x in [i/1000 for i in range(1, 9000)]), 1-.172*8*.16 > .88**2)
ok('(5.10)', (1-1.251/308-15*7/(24*308)-kappa*(a+1/a)*exp(-a*a/2))/12 > .0816, 1-8/616-T(a) > .9869,
   308*T(a)/a**2*(a/sqrt(308)/sin(a/sqrt(308)))**2 < .0013,
   308*T(b)/(b/.88)**2/.88*(1.082*308**-.25/sin(1.082*308**-.25))**2 < .0013, 2.56*sqrt(308)*T(b) < .0045)
a, b = .959*600**.25, 1.082*600**.25*.88
ok('(5.11)', (1-1.251/600-15*7/(24*600)-kappa*(a+1/a)*exp(-a*a/2))/12 > .0825, T(a) < 3e-6,
   600*T(a)/a**2*1.03+600*T(b)/(b/.88)**2/.88*1.03 < .00018)
ok('(5.12) and (5.14)', max(sin(x)*exp(x*x/2)/x for x in [i/1000 for i in range(1, 1571)]) < 2.56,
   *[exp(z*z/2-z*g) <= .054*sin(y)**2 and 2.56*g*exp(z*z/2-z*g)/sin(y)*cos(y) <= .26
     for z in (1.1, 1.3) for g, y in ((3.63, .94), (5.08, .4))])
for R0, R, z, J, L, B in high:
    v, low, first = outer(R, z, 308)
    s = cap(R, 308)
    ok('Table 4', v <= L, low > 3.63, first > 5.08, B-.0003 < sqrt((R-1)*(s-R0/308))/3+second(s, R)+.0045 <= B)
def shifted(z, h2, h4, o, cap=False):
    """the bound of Lemma 5.2 for the shifted integral, with the restriction to 1.115 if cap is set"""
    total, n = 0, 700
    for i in range(n):
        x = (i+.5)*7/n
        E = x*x+z*z
        for j in range(2, 26, 2):
            A = min(j*(h2 if j == 2 else h4)/2, sqrt(j))
            q = sqrt(j)/sqrt(x*x+z*z)
            lim = 1.115 if cap and j == 2 else 9
            if q*x <= A and q*z <= lim:
                th = q*(x*x+z*z)
            else:
                th = max(x*A+z*min(lim, sqrt(j-A*A)), x*min(A, sqrt(j-lim*lim))+z*lim if lim < 9 else 0)
            # (5.8), with Q0 at the midpoint in this numerical check.
            Q0 = x*x+z*z
            u = 3.14159**2*j
            v = 2*3.141593
            base = min(Q0, Q0+u-v*th)
            E = min(E, base+(max(0,u+base-Q0)/v)**4/(6*j**3))
        total += exp(-max(E, max(0, o*x-z)**2)/2)
    return kappa*total*7/n+T(7*o-z)/o


ok('Table 2', *[shifted(*q) <= v for q, v in [
    ((1.3, .575, .556, .73), .4345), ((1.1, .66, .556, .73), .5535), ((1, .66, .556, .73), .6095), ((1.3, .75, .75, .76), .481),
    ((.6, .5, .5, .77), .8365), ((2.05, .28, .5, .77), .131), ((2.05, .35, .5, .77), .145), ((2.05, .5, .5, .77), .194),
    ((1.25, .392, .392, .79), .4584), ((1.5, .62, .62, .76), .344),
    ((3.6, .223607, .192395, .983192, True), .058297), ((3.6, .391674, .331663, .795822, True), .213878)]])
# condition (5.9) for the tables with fixed R and d
fits = lambda R, d, h, j: (R-1)*d <= j*((h*h*d/4)**2-h*h*d/4)
ok('(5.9)', fits(5, 308, .575, 2), fits(8, 308, .556, 4), fits(8, 308, .66, 2), fits(2.1, 400, .392, 2),
   (16-8)/15 > .73**2, .6 > .77**2, 1-1.1/3 > .79**2)


def few(j, whole, Q, D, z, R0, R, J, L, t=.7, merged=None):
    """the difference of the two sides in (5.19) and in the test for two odd entries"""
    F = lambda j, S: (3*S/(3*j+S))**(j/2) if j else 1
    w = R-4+3*Q/D
    s = (2+sqrt(4+w*D))/D
    B = sqrt(s*w+9*Q/D**2)/3+second(s, R)+.0045
    a2 = min(l*w+j*max(1, 9-48*l, 25-528*l, 49-2208*l)/D for l in [(1/60 if whole else 1/21)+i/1000 for i in range(150)])
    a, c, n = sqrt(a2), sqrt(1-a2), 150
    xs = [(i+.5)*4.5/n for i in range(n)]
    A = 1.08*sum(F(j, a2*x*x)*exp(-(c*x)**2/2) for x in xs)*4.5/n
    C = 1.04/sqrt(D)*sum(x*(sqrt(j)*F(j-1, a2*x*x)+2.56*F(j, a2*x*x)*max(1, c*x))*exp(-(c*x)**2/2) for x in xs)*4.5/n
    v = t/(.725*z)
    if merged is None:
        S = J+L+.8*max(sum((F(j, (a*x+o)**2)+F(j, a2*x*x+o*o))/2*exp(-max(0, c*x-sqrt(z*z-o*o))**2/2) for x in xs)*4.5/n
                       for o in [z*i/20 for i in range(21)])
    else:
        S = merged
    g = .0825*(R0-1)+v*(1-R/1200-3e-6)-.00018 if D >= 600 else .0816*(R0-1)+.9869*v-.0034
    return g-.054*L-.8*A-(.251+t*t/2+v*S+t*(B+.26*L+.8*C))


for q, D, bounds in [(None, 308, [(5.5, .0118), (6.8, .0173), (7.5, .0343), (7.9, .0796), (8, .1031)]),
                     (6, 350, [(8, .027)]), (4, 600, [(5.5, .0036), (7, .0101), (8, .027)]), (2, 800, [(8, .027)]),
                     (0, 400, [(8, .027)])]:
    for R, L in bounds:
        v, low, first = outer(R, 1.1, D, q, 4.5)
        ok('between the center and the end', v <= L, low > 3.63, first > 5.08)
steps = lambda t: list(zip(t, t[1:]))
t8 = [3.78, 4.6, 5.5, 6.8, 7.5, 7.9, 8]
t6 = [3.94, 4.4, 4.8, 5.5, 6.25, 7, 8]
t4 = [3.98, 4.15, 4.23, 4.3, 4.36, 4.46, 4.5, 4.54, 4.61, 4.73, 4.8, 4.85, 4.95, 5.15, 5.36, 5.5, 5.67, 5.8, 5.92, 6.19,
      6.3, 6.4, 6.63, 7, 7.24, 7.5, 7.88, 8]
t2 = [3.99, 4.25, 4.39, 4.6, 4.7, 4.87, 4.95, 5.01, 5.12, 5.33, 5.54, 5.8, 6.19, 6.54, 7.32, 8]
ok('(5.19)', *[few(8, False, 22, 308, 1.1, x, y, .5535, .0118 if y <= 5.5 else .0173 if y <= 6.8 else .0343 if y <= 7.5
                   else .0796 if y <= 7.9 else .1031) > 0 for x, y in steps(t8)],
   *[few(6, True, 6, 350, 1.1, x, y, .5535, .027) > 0 for x, y in steps(t6)],
   *[few(4, True, 4, 600, 1, x, y, .6095, .0036 if y <= 5.5 else .0101 if y <= 7 else .027) > 0 for x, y in steps(t4)])
ok('two odd entries', *[few(2, True, 2, 800, 1.3, x, y, 0, .027, .85, 1.06*.481) > 0 for x, y in steps(t2)],
   4.0075/60+2*16.2/800 <= .108, sqrt(.216/800) < .017, 1.017/sqrt(2-.216) < .8, .49*(1+.64*.7225) < .7225,
   (8*800-128)/48*4/(1.108*800) > .76**2, 1/sqrt(.892) < 1.06)
s = (2+sqrt(4+(4+6/400)*400))/400
ok('no tie', .0816*2.985+1.027*.9869-.0034 > 1.253, sqrt(s*(4+6/400)+18/400**2)/3+second(s, 8)+.0045 <= .2745,
   1/cos(4.5/20)**2 < 1.054, 1.5*.052*(1.5+3+4.5) <= .703, .027*4.5 <= .122,
   .2745+.26*.027+.8*.703 <= .85, 1.253-.054*.027-.8*.122-.70*.85 > .496)
ok('(5.20), the tenth powers', *[Fr(k**10) <= k*k+Fr(d, 15)**2*k*k*(k*k-1)**2 for k in range(1, 40) for d in [max(162, 16*k*k)]])
ok('(5.20) and (5.21)', 1/3+.4/15/(15/16)**2.5 < .3334+.032, .4/(15/16)**2.5/162**1.5 < .0003,
   min(.6*162*u*u+18*(pi*pi/4-pi*u) for u in [i/1000 for i in range(786)]) > 36,
   min(20.8/24*x*x+6*pi*pi-pi*(24**3*4.2/1200)**.25*x for x in [i/100 for i in range(1000)]) >= 36,
   *[(1.2-.83651-.2*(J+.003))/.519 >= x for J, x in ((.131, .648), (.145, .642), (.194, .623))],
   (.0814 > .7*.116), (.2512+.245)/.7+.0007 < .710, 1.157*4.2 < 5,
   *[(.116-.129*.365-x)*549 > 5 for x in (.087*4/.35**2/61, .068*4/.28**2/61, .062*10/11)])
low = [(0, .1, .058297, 0.223607), (.1, .18, .057965, 0.255359), (.18, .2, .060021, 0.261616),
       (.2, .23, .059458, 0.270199), (.23, .27, .064364, 0.280455), (.27, .35, .071052, 0.298019),
       (.35, .44, .089723, 0.31455), (.44, .6, .110121, 0.338613), (.6, .8, .155163, 0.362754), (.8, 1.1, .213878, 0.391674)]
thresholds = [708825, 708752, 708427, 708462, 707698, 706618, 703805, 700638, 693876, 685002]
for (l, r, J, h2), micro in zip(low, thresholds, strict=True):
    s = min(r/8, (1+sqrt(1+1600*r))/800)
    Y = micro/10**6
    estimate = (.49602-.0814*l)/.7+min(l/9, l**.75/(3*400**.25))+.4/(1-s)**2.5*sqrt(400**-3+1.125*s**3*r)+.00002
    p = 1-(1+r)/800-.00002
    e, f = 1-p+7*s*(1+r)/400+.006, s+5.5*s*s+.006
    side = lambda w: sqrt(2-h2*h2)/2*(w-(1+w)/2*e-(1-w)/2*f)+.279*sqrt(1-w*w)
    ok('Section 5.5', estimate < Y, 1.135*p-.4584-.135*J > .9412*Y, side(1.115/sqrt(2)) > Y, side(.9) > Y)
ok('Section 5.5, constants', *[tan(x)**2 <= x*x+11/6*x**4 and (tan(x)-x)**2 <= 7/15*x**6 for x in [i/100 for i in range(1, 111)]],
   (.977-.344)/(2*1.038*.725*1.5) >= .279, .7*(1+.392/20)/sqrt(1.84) < 1.115/sqrt(2))

# Section 5.6
ok('Table 5', 22379+194+103+1134+24+27+29 == 23890 == 8988+11969+2933, 446902+8457+12092+15396+184+181 == 483212)
k, xi = (1, 3, 1), (1, 1, -1)            # one 1, three 2, one 3; the sums of the three groups
r, Y, D, t = Fr(1, 4), Fr(48683, 100000), Fr(1, 3), Fr(53, 50)
ell = sum(Fr(x*x, n) for x, n in zip(xi, k))
A0 = A1 = A2 = Fr(0)
for x in (-1, 1):
    for y in (-3, -1, 1, 3):
        for z in (-1, 1):
            pr = Fr(comb(3, (y+3)//2), 32)
            H, f = x+2*y+3*z, sum(Fr(a*b, n) for a, b, n in zip(xi, (x, y, z), k))
            if (x, y, z) in (xi, tuple(-a for a in xi)):
                A0, A2 = A0+pr*t*Y, A2+pr*t*D
            else:
                Qx = sum(Fr(a*a, n) for a, n in zip((x, y, z), k))-f*f/ell
                ok('(5.25)', H != 0, Fr(49, 100)*(Qx+(H/t)**2) <= H*H)
                A0, A1 = A0+pr*abs(H), A1+pr*t*(1 if H > 0 else -1)*f
C = ell*ell/2-r*ell
ok('the event test for (1,2,2,2,3)', A0 == Fr(15, 4)+Fr(3, 16)*t*Y, abs(A1) <= A2, float(A0) > sqrt(K*float(22+t*t)),
   Y*Y <= r, D*D <= C, (Y*D)**2 <= (r-Y*Y)*(C-D*D))

# Section 6 and 7
w = lambda s: 2*(1-s+sin(2*pi*s)/(2*pi))/sin(pi*s)**2
ok('Lemma 6.1', max(s*s*w(s) for s in [i/1000 for i in range(1, 1000)]) <= .25+1e-12, w(.25) > 2/(pi*.25)**2,
   w(.001)-2/(pi*.001)**2 < 2/3)
for y in (.3, 1, 1.7, 2.5, 4.2):
    n = 20000
    I = sum(w((i+.5)/n)*(1-cos(2*pi*y*(i+.5)/n)) for i in range(n))/n
    ok('(6.1)', I <= 2*y+1e-6)
c = pi*pi/2
ok('(7.2)', .25*exp(-(c-.7)*1.245**2)*(sqrt(pi/.7)*(pi**2/6+4*.04/.7*pi**4/90)+4*exp(-.7/.16)/(.7*.2)) <= .00169,
   kappa*(1/12-1/(3*2.75**2)-.037) >= .00169+1e-6, 7/480-119*.04/1152-46529*.04**2/92160 > 0)
sep = lambda p: isqrt(int(1e12*(.5*(1+sqrt(1-.16*p*p)))**3))
top, cost = [.692, .71, .815, .9, 1.05, 1.245], [.00345, .02445, .0226, .019, .012, .007]
start = [2513, 969, 959, 950, 931, 902]
ok('Table 6, first row', *[start[i] <= sep(top[i])/1000 for i in range(1, 6)], 2.8284-.4*.692-.692**2/12.7 > 2.513)


@lru_cache(None)
def chain(i, u, n):
    v = cost[0] if i == 0 else cost[i]/(u/1000)**2
    later = [(j, max(start[j], u+sep(top[i]+top[j])//1000)) for j in range(6)]
    return v+max([chain(j, x, n-1) for j, x in later if x < 3000 and n] or [0])




def cluster(r0, r1, p0, p1, u, step, first):
    """the calculation of the cost of a cluster in Section 7, divided by kappa"""
    H, L, W = .2, 1.245, 2.75
    M = max(m for m in range(0, 13, 2) if m-H*H*m*m <= (r1+L)**2)
    total, i = 0, 0
    while i*step < L+H*M:
        y0, y1 = i*step, (i+1)*step
        q = max(p0-H*y1, 0)
        p = exp(-c*(r0*r0+y0*y0+3.289*q**4+8.65*q**6))
        for m in range(2, M+1, 2):
            v = min(H*m, y1)
            s = min(p1+H*y1, r1/sqrt(m)+H*y1, .5+(2*v*y1-v*v)/(2*m))
            if s > .5:
                p = max(p, exp(-c*(r0*r0+y0*y0-m*s*s))*min(1, pi*(s-.5))**m)
        p = min(p, exp(-c*(r0*r0+max(y0-H*M, 0)**2)))
        x = [u-H*y1, u+H*y1]
        total += step*p*(sum(w(t/W)/W**2 for t in x if t < W) if first else u*u*sum(1/(4*t*t) for t in x))
        i += 1
    return total/kappa


rs = [.04*i for i in range(18)]+[.692]
grid7 = [[(a, b, 0, .5, 2.8284-.4*b-b*b/12.7, .01, True) for a, b in zip(rs, rs[1:])],
         [(.692, .71, a, b, .969, .004, False) for a, b in [(0, .375), (.375, .44), (.44, .5)]],
         [(.71, .77, a, b, .959, .006, False) for a, b in [(0, .36), (.36, .415), (.415, .45), (.45, .5)]]
         + [(.77, .815, 0, .5, .959, .01, False)],
         [(.815, .9, 0, .5, .95, .01, False)], [(.9, 1.05, 0, .5, .931, .01, False)], [(1.05, 1.245, 0, .5, .902, .01, False)]]
ok('Table 6, costs', *[max(cluster(*g) for g in col) <= v for col, v in zip(grid7, cost)])
ok('the sum in Section 7', max(chain(i, start[i], 7) for i in range(6)) < .037)

# Section 8
ok('the block with d = 2', 8*.33**2 <= .981**4, 2-.981**2 >= 1.037639, 1.06**2-1.037639 <= .294**2,
   1-1.275*.981/2 >= .37, exp(-c*1.037639)*(exp(c*.37**2)*cos(pi*.37))**2 <= exp(-c*1.06**2))
for n, N, s, w, p, q in [(1,4,2.7404,2,.42,.53), (1,6,3.0838,2.4495,.361,.457),
                       (1,8,3.3926,2.8285,.322,.407), (2,6,3.6755,3.4642,.32,.439),
                       (2,8,3.9382,4,.289,.405), (5,4,4.8487,4.4722,.267,.378),
                       (7,4,5.6133,5.2916,.233,.335)]:
    s, w, p, q = (Fr(str(t)) for t in (s, w, p, q))
    d = 4*n+N
    X = (2*n*s-w*Fr(7,10))/d
    bound = 4*(p**3*s+(q**3-2*p**3)*X)-3*(N*p**4+n*q**4)
    ok('seven profiles', s**2+Fr(49,100) <= d, w**2 >= n*N, q**3 >= 2*p**3,
       bound > (Fr(313,1000) if n == 7 else Fr(33,100))**2, n != 7 or X > n*Fr(334,1000))
rad = lambda r, d: r*sqrt(d/(d-r*r))
ok('the row 0.690', rad(.69, 32) < .70 < rad(.695, 32), rad(.68, 32) < .69 < rad(.69, 32))

# Section 9
ok('Section 9', kappa < .797885, sqrt(484)-20 == 2, 215387+10527+6949+2 == 232865)

# The names in claims.md: each must be declared in the Lean sources under its full name, in the file named, and not privately
root = Path(__file__).resolve().parent
args = [x for x in sys.argv[1:] if x != '--lean']
out = sys.stderr if '--lean' in sys.argv else sys.stdout
lean = Path(args[0]) if args else root/'lean'
for directory in ('Half', 'replay', 'generate'):
    if not (lean/directory).is_dir():
        sys.exit(f'ERROR: missing {lean/directory}. Supply the packaged Lean folder. Usage: python3 check.py LEAN')
# Table 1. Distinct valid profiles and the independently counted total above
# determine the complete finite inventory, including the two additional rows.
contact_source = (lean/'Half/SelContacts.lean').read_text()
contacts = [tuple(map(int, row.split(','))) for row in re.findall(r'⟨([0-9, ]+)⟩', contact_source)]
short = {(4,1):600, (6,1):600, (8,1):654, (6,2):600, (8,2):675, (4,5):660, (4,7):690}
extras = {(0,0,2,0,0), (0,1,2,0,0)}
profiles = {row[:5] for row in contacts}
ok('Table 1, coverage', len(contacts) == len(profiles) == sum(blocks(160).values()) + 2, extras <= profiles)
for *counts, radius in contacts:
    ones, twos, threes, fours, fives = counts
    d = sum(i*i*c for i,c in enumerate(counts, 1))
    fourth = sum(i**4*c for i,c in enumerate(counts, 1))
    special = tuple(counts) in extras
    expected = 600 if special else 700 if threes+fours+fives else short.get((ones, twos), 700 if twos else 714)
    if not (0 < d <= 160 and d % 2 == 0 and (fourth > 8*d) == special and expected == radius):
        sys.exit(f'Table 1: unexpected row {counts} at radius {radius}')
ok('Table 1, radii', len(contacts) == 25572)

# Table 5. Read the three constructors of RowProof directly from the
# generated modules. FullRows translates .pair to a merged test and .light
# to the pair test on the original block.
def large_rows():
    cert = {}
    for path in sorted((lean/'Half').glob('FullRow[0-9]*.lean')):
        text = path.read_text()
        rows = re.findall(r'^  \[([0-9,]+)\]', text, re.M)
        kinds = re.findall(r'^  \.(light|pair|direct) ', text, re.M)
        assert len(rows) == len(kinds) and rows, path
        for s,kind in zip(rows, kinds):
            row = tuple(map(int,s.split(',')))
            assert len(row) == 8 and row not in cert
            cert[row] = kind
    return cert

# Visit the integer ranges of FullZones and FullMiddle before the leaf
# tests. The last interval in each zone is for the number of ones.
def large_inventory():
    cert = large_rows()
    counts = dict.fromkeys(('direct','pair','light','drift','half','automatic'),0)
    for kind in cert.values():
        counts[kind] += 1
    def visit(i,d,e,q,six,top):
        if i > 1:
            for n in range(min((hi-d)//(i*i),(emax-e)//(i*i*(i*i-1)))+1):
                if q + (i%2)*n > qhi: break
                row[i-1] = n
                visit(i-1,d+i*i*n,e+i*i*(i*i-1)*n,q+(i%2)*n,
                      six+i*i*(i*i-1)**2*n,(top+(i,)*min(n,2))[:2])
            return
        if not top or top[0] < min_weight: return
        lower = max(0,lo-d,qlo-q,(den*e+num-1)//num-d)
        upper = min(hi-d,qhi-q)
        if middle:
            # FullLaw.rootGuess and rootBy with five Newton steps.
            x = 10000*six
            h = (x.bit_length()-1)//2
            scale = 1 << max(0,h-24)
            t = (1 << h)//scale
            for _ in range(5): t = (x//(scale**2)//t+t)//2
            t = (t+1)*scale
            S = 365*((x//t+t)//2+1)//100+5001
            p = 10000*sum((top+(1,))[:2])**2
            u = max(0,116*e-S-1)
            first = max(lo,(5*e+15)//16,u//87+1)
            if p <= 1225*first: first = max(first,u//68+1)
            if p <= 784*first: first = max(first,u//62+1)
            lower,upper = max(lower,first-d),min(upper,10*e//11-d)
        for ones in range(lower+(lower+d)%2,upper+1,2):
            row[0] = ones
            if q+ones == 0:
                odd = sum((j//2)*n for j,n in enumerate(row,1)) % 2
                counts['drift' if odd else 'half'] += 1
            elif cert.pop(tuple(row),None) is None:
                counts['automatic'] += 1
    zones = [(8,3,162,306,1,10000,7,1,False), (8,3,308,398,24,10000,16,5,False),
             (8,3,162,398,0,0,7,1,False)]
    zones += [(8,3,308,end,q,q,7,1,False) for q,end in [(2,798),(4,598),(6,348)]]
    zones += [(b,b,400,16*b*b-2,24,10000,16,5,False) for b in (6,7)]
    zones += [(b,b,max(400,16*b*b),10*(61*b*b-1)//11,24,10000,16,5,True) for b in range(3,8)]
    for b,min_weight,lo,hi,qlo,qhi,num,den,middle in zones:
        row = [0]*8
        emax = 61*b*b-1 if middle else num*hi//den
        visit(b,0,0,0,0,())
    assert not cert, len(cert)
    return counts

# Decode the literal packed subtrees as in TreeCheck.verifyWith, then
# follow the links of TreeLink. Index zero exposes one coordinate on
# the right child only (TreeBox.rightBox). Depth counts cuts, not leaves.
def tree_inventory():
    sources = lean/'Half'
    parts = {}
    for path in list(sources.glob('TreeData[0-9]*.lean'))+[sources/'TreeReplay.lean',sources/'TreeHighReplay.lean']:
        for key,box,term in re.findall(r'theorem treePart(\d+) : Safe (\[.*?\]) \d+ \w+ :=\n  ([^\n]+)', path.read_text()):
            assert key not in parts
            parts[key] = box.count('('),term
    def merge(left,right):
        n,d,k,j = left
        m,e,l,r = right
        return 1+n+m, 1+max(d,e), max(k,l), max(j,r)
    def unpack(c,n):
        if c%4 != 3:
            j = (24,30,40,50,60)[min((c>>2)%16,4)] if c%4==2 else 0
            return 1,0,n,j
        pos = (c>>2)%128
        assert pos <= n
        bits = (c>>26)%(1<<22)
        rest = c>>48
        return merge(unpack(rest% (1<<bits),n),unpack(rest>>bits,n+(pos==0)))
    def walk(key,n):
        size,term = parts.pop(key)
        assert size == n
        if term.startswith('link'):
            pos,_,left,right = map(int,re.findall(r'\d+',term))
            assert pos <= n
            return merge(walk(str(left),n),walk(str(right),n+(pos==0)))
        fuel,code = re.search(r'fuel := (\d+)\) \(c := (0x[0-9a-f]+)',term).groups()
        out = unpack(int(code,16),n)
        assert out[1]+1 == int(fuel)
        return out
    low = re.search(r'root_of_parts treePart(\d+) high_checked',(sources/'TreeReplay.lean').read_text())[1]
    high = re.search(r'high_checked : HighRoot := treePart(\d+)',(sources/'TreeHighReplay.lean').read_text())[1]
    size,term = parts.pop(high)
    assert size == 1
    mid,hi = re.fullmatch(r'link 1 60000 treePart(\d+) treePart(\d+) \(by decide \+kernel\)',term).groups()
    result = [walk(key,1) for key in (low,mid,hi)]
    assert not parts
    return result

def event_inventory():
    text = (lean/'Half/EventSmall.lean').read_text()
    extra = {name:Fr(values.split(',')[-1]) for name,values in
             re.findall(r'theorem check_([0-9_]+) : Plan.check ⟨([^⟩]+)⟩', text)}
    assert len(extra)==29
    return {name:value for name,value in extra.items() if value}

large = large_inventory()
ok('Table 5, large blocks', large == dict(direct=8457, pair=12092, light=15396,
   drift=184, half=181, automatic=446902), sum(large.values()) == 483212)
ok('Table 5, event certificates', event_inventory() == {'2_4_2':Fr(73,100)})
ok('Table 8, nodes, depths, coefficients and lengths',
   tree_inventory() == [(215387,70,16,60), (10527,38,10,50), (6949,39,8,50)])

# Read the same finite inventories as the paper.
bands = (lean/'Half/SelGrid.lean').read_text().split('def bands : List Band :=', 1)[1].split('theorem bands_valid', 1)[0]
boxes, lo = [], 40
for hi, cols in literal_eval(bands.strip()):
    h = 200 if lo < 280 else lo
    for H, cuts in cols:
        b = lo
        for B in cuts:
            boxes.append((h, H, b, B))
            b = B
        h = H
    lo = hi
for bottom, top, count, height, width in [(40,160,25,40,20), (160,280,58,60,30), (280,330,93,20,10)]:
    group = [(H-h, B-b) for h,H,b,B in boxes if bottom <= b < top]
    ok('Table 7', len(group) == count, all(x <= height and y <= width for x,y in group))
weights = (lean/'Half/TreeWeights.lean').read_text()
for i, (end, mesh) in enumerate(zip((24,30,40,50,60), (800,900,1050,1150,1250))):
    row = literal_eval(weights.split(f'def row{i} : Row := ', 1)[1].splitlines()[0])
    grid_file = (lean/f'Half/TreeMesh{i}.lean').read_text()
    ok('Proposition 9.1', max(j for j,c in row) == end, all(1 <= j <= end and c >= 0 for j,c in row),
       f'⟨{mesh},by decide' in grid_file)
# Table 9 and the two timing paragraphs. Sum the files of each named manifest.
def measurements(path):
    with path.open(newline='') as f:
        rows = list(DictReader(f, delimiter='\t'))
    result = {r['file']: r for r in rows}
    ok('Section 10.2, inventory', len(rows) == len(result) == 2930)
    return result


old = measurements(lean/'replay/resources.tsv')
fresh = measurements(lean/'replay/fresh.tsv')
ok('Section 10.2, times', old.keys() == fresh.keys(),
   round(sum(float(r['seconds']) for r in old.values())/3600) == 26,
   round(sum(float(r['seconds']) for r in fresh.values())/3600, 1) == 22.9,
   sum(int(r['peak_bytes']) > 1.4e9 for r in old.values()) == 547,
   round(sum(int(r['olean_bytes']) for r in fresh.values())/1e9, 1) == 2.1)
for run, field in [(old,'peak_bytes'), (fresh,'peak_footprint_bytes')]:
    largest = max(run, key=lambda name: int(run[name][field]))
    ok('Section 10.2, memory', largest == 'Half/FullRun127S1.lean', round(int(run[largest][field])/1e9, 1) == 5.2)
times = []
for manifest, n, mb in [('replay/boxes',1748,138.1), ('replay/tree',199,11.4),
                        ('replay/list',188,2.4), ('generate/blocks',239,8.5)]:
    paths = ['Half/'+line.split()[1] for line in (lean/(manifest+'.sha256')).read_text().splitlines()]
    ok('Table 9', len(paths) == len(set(paths)) == n, round(sum((lean/p).stat().st_size for p in paths)/1e6, 1) == mb)
    times.append(sum(float(fresh[p]['seconds']) for p in paths)/3600)
    if manifest == 'replay/boxes':
        ok('Section 10.2, first boxes', round(sum(float(old[p]['seconds']) for p in paths)/3600, 1) == 9.6,
           max(float(old[p]['seconds']) for p in paths) == 142.5, round(max(int(old[p]['peak_bytes']) for p in paths)/1e9, 1) == 1)
ok('Section 10.2, fresh groups', [round(t, 1) for t in (times[0], times[1], sum(times[2:]))] == [9.6,5.7,6.9])
print(len(done), 'checks of numbers passed:', len(set(done)), 'places', file=out)
declaration = re.compile(r'(?:@\[[^\]]*\]\s*)?((?:(?:private|protected|noncomputable|nonrec) )*)'
                         r'(?:theorem|lemma|def|structure|abbrev|inductive|class) +([^\s:({\[]+)')
known = {}
for f in (lean/'Half').glob('*.lean'):
    spaces = []
    for line in f.read_text().splitlines():
        if line.startswith('namespace '):
            spaces.append(line.split()[1])
        elif re.match(r'(?:noncomputable )?section\b', line):
            spaces.append('')
        elif re.match(r'end\b', line) and spaces:
            spaces.pop()
        elif m := declaration.match(line):
            known.setdefault('.'.join([x for x in spaces if x]+[m[2]]), {})[f.stem] = 'private' in m[1]
names, modules, errors = [], {'Final'}, []
for line in (root/'claims.md').read_text().splitlines():
    cells = [x.strip() for x in line.split('|')]
    if len(cells) == 5 and cells[3] and cells[3] != 'File' and '`' in cells[2]:
        listed = re.findall(r'`([^`]+)`', cells[2])
        files = cells[3].split(', ')
        if len(files) == 1:
            files *= len(listed)
        if len(files) != len(listed):
            errors.append(f'{cells[1]}: {len(listed)} names, {len(files)} files')
        for name, file in zip(listed, files):
            private = known.get('Halfspace.'+name, {}).get(file)
            if private is None:
                errors.append(f'{name} is not declared in {file}')
            elif private and 'private' not in cells[2]:
                errors.append(f'{name} is private in {file}')
            elif not private:
                names.append('Halfspace.'+name)
                modules.add(file)
if errors:
    sys.exit('ERROR in claims.md:\n'+'\n'.join(errors))
print(len(names), 'names in claims.md found in the Lean sources', file=out)
if '--lean' in sys.argv:
    print('\n'.join([f'import Half.{x}' for x in sorted(modules)]+[f'#check @{x}' for x in dict.fromkeys(names)]))
