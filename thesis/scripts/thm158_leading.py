#!/usr/bin/env python3
"""Leading exponents (per L) of Theorem F1.1 with the best sigma = s/L at each position x = nu/L (not a proof)."""
import math
def H(s): return s*math.log(s)-((s-1)*math.log(s-1) if s>1 else 0)
def cores(x,e4,s): return 2*(1+math.log(2*x))-2*x + s*(1+math.log(e4/s)) - 2*e4
def Y(x,s): return H(s) + (1+math.log(x)-x) + (1+math.log(x/2)-x)
if __name__ == '__main__':
    worst = 9
    for i in range(0, 1001):
        x = 2**(-0.5+i/1000)
        best = (-9,)
        for f in (0.5, 1, 2):
            for j in range(0, 2001):
                s = 1+j/1000
                v = min(cores(x,f*x,s), Y(x,s))
                if v > best[0]: best = (v, f, s, cores(x,f*x,s), Y(x,s))
        worst = min(worst, best[0])
        if i % 100 == 0: print("x=%.4f best=%.4f eta4/x=%g sigma=%.3f cores=%.4f Y=%.4f" % ((x,)+best))
    print("worst over x in [1/sqrt2, sqrt2] of the best min(cores, Y):", round(worst, 4))
