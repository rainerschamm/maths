import math
from thm158_leading import cores, Y
def best(x):
    b=(-9,)
    for f in (0.25,0.5,1,2,4):
        for j in range(0,1001):
            s=1+j/500
            v=min(cores(x,f*x,s),Y(x,s))
            if v>b[0]: b=(v,f,s)
    return b
xs=[0.5*2**(i/200) for i in range(0,401)]
fb={x:best(x) for x in xs}
for i in range(0,401,25): x=xs[i]; print("%.3f %.4f f=%g s=%.3f"%(x,)+fb[x][:0] if False else "%.3f %.4f f=%g s=%.3f"%(x,fb[x][0],fb[x][1],fb[x][2]))
# window [x0,2x0]
for i0 in range(0,201,10):
    print("x0=%.3f min=%.4f"%(xs[i0],min(fb[xs[i]][0] for i in range(i0,i0+201))))
