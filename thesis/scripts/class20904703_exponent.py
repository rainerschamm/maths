#!/usr/bin/env python3
"""Leading exponents (per K) of the union bound for class 20904703 (24 31 42 53 54).
R=y2, Q=y4=Z(R), T=y5 with Z(Q)=R u T, V=y3 subset of NR(T), Z(V)=T, X=y1 subset of NR(V), Z(X)=V.
F(mu) = max over lattice of -chi(x)-chi(w)+(1+ln w - y) - D(s|y) + min(0, h(s) - cV(z)),
x,w,y,z in mu*2^Z; s = |NR(T)|/K >= 1; cV(z) = z + chi(z)[z<1] (V hit by all, |NR(V)| >= K)."""
import math
chi = lambda w: w - 1 - math.log(w)
def h(s): return s*math.log(s) - ((s-1)*math.log(s-1) if s > 1 else 0.0)
def D(s, y): return s*math.log(s/y) - s + y if s > y else 0.0
def lat(mu): return [mu*2.0**k for k in range(-4, 5)]
def F(mu, detail=False):
    best = (-1e9,)
    L = lat(mu)
    cv = min(z + (chi(z) if z < 1 else 0) for z in L)
    for x in L:
        for w in L:
            for y in L:
                for si in range(0, 400):
                    s = 1 + si/100
                    val = -chi(x) - chi(w) + 1 + math.log(w) - y - D(s, y) + min(0.0, h(s) - cv)
                    if val > best[0]: best = (val, x, w, y, s, cv)
    return best
for i in range(0, 21):
    mu = 1 + i/20
    b = F(mu)
    print("mu=%.2f F=%.4f  x=%.3f w=%.3f y=%.3f s=%.2f cV=%.3f" % ((mu,) + b))
