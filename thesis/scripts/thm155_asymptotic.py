import math
def h(s): return s*math.log(s)-(s-1)*math.log(s-1)
best_worst=9
for i in range(200):
    b=2**(i/200)
    lat=[b*2**k for k in range(-4,4)]
    rq=max(1+math.log(r)-r for r in lat)+max(2+2*math.log(z)-z for z in lat)
    g2v=max(1-2*v+math.log(v) for v in lat)
    best=(-9,)
    for si in range(101,300):
        s=si/100
        g2=h(s)+g2v
        e1=rq+max(s*(1+math.log(t/s))-2*t for t in lat)
        val=min(e1,g2)
        if val>best[0]: best=(val,s,e1,g2)
    if i%20==0: print("b=%.3f rq=%.3f g2v=%.3f best min=%.4f s=%.2f e1=%.3f g2=%.3f"%((b,rq,g2v)+best))
    best_worst=min(best_worst,best[0])
print("worst",best_worst)
