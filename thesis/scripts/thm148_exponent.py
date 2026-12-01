"""Draft E4.2: the exponent Psi_j(gamma) of step 4 (per L), maximised over gamma in (0, 200] and j = 1..60.
Psi_j(g) = l(g b) + C_j(g) - g + G(g 4^-j), b = 1 - 2^-j, l(x) = 1 + ln x, G(r) = 1 + ln r - r for r < 1 and 0 otherwise,
C_j(g) = l(g b) if g b <= 2^j, else j ln 2 + g b 2^-j.
Also the exponents of the presence draft E4.1 at the ends of its windows. Standard library only."""
import math
def l(x): return 1 + math.log(x)
def G(r): return 1 + math.log(r) - r if r < 1 else 0.0
def psi(j, g):
    b = 1 - 2.0 ** -j
    C = l(g * b) if g * b <= 2 ** j else j * math.log(2) + g * b * 2.0 ** -j
    return l(g * b) + C - g + G(g * 4.0 ** -j)
best = {}
for j in range(1, 61):
    m = max((psi(j, i / 1000), i / 1000) for i in range(1, 200001))
    best[j] = m
for j in (1, 2, 3, 4, 5, 10, 20, 60):
    print(f"j={j:2d}: max Psi = {best[j][0]:8.4f} at gamma = {best[j][1]:.3f}")
print("overall max:", max(best.values()))
lam = math.log(7 / 8)
Phi1 = lambda g: 2 + 2 * math.log(g) - g
print("E4.1 exponents at the ends of the windows:")
for name, f, w in [("t=0 (both arrows, e = U)", lambda g: Phi1(g) + (2 + g) * lam, (math.sqrt(2), 2 * math.sqrt(2))),
                   ("t=1, z-/->y", lambda g: Phi1(g) + 2 * lam + G(g / 8), (2, 4)),
                   ("t=1, y-/->z", lambda g: Phi1(g) + 3 * lam + G(g / 8), (2, 4))]:
    vals = [f(w[0] + (w[1] - w[0]) * i / 1000) for i in range(1001)]
    print(f"  {name}: at ends {f(w[0]):.3f}, {f(w[1]):.3f}; min over window {min(vals):.3f}, max {max(vals):.3f}")
