"""Draw the sixteen 3-point central frames (thesis p.35) with pattern codes and classification."""
import math, sys

OUT = sys.argv[1]

# 2002 thesis labels (p.35), mapped to our pattern codes
GROWTH = {0: "No growth", 1: "No growth", 2: "No growth", 3: "Very slow growth",
          4: "No growth", 5: "Slow growth", 6: "No growth", 7: "Fast growth",
          8: "No growth", 9: "No growth", 10: "Slow growth", 11: "Medium growth",
          12: "Very slow growth", 13: "Medium growth", 14: "Fast growth", 15: "Very fast growth"}
NAMES = {0: "K₃", 2: "K₄", 6: "K₆", 8: "K₅", 9: "K₉"}

CLASSES = [  # key, colour, short label, legend text, patterns
    ("k0", "#0072B2", "absent · kernel, E → 0", "Absent: has a kernel, expectation → 0 (kernel-proof.md)", [0, 2, 4, 6]),
    ("kg", "#8E44AD", "absent · kernel, E grows", "Absent: has a kernel, expectation grows (kernel-proof.md)", [3, 7, 12, 14]),
    ("nk", "#D55E00", "absent · no kernel", "Absent: no kernel, bespoke proof (one-loop / pattern-9 proofs)", [1, 8, 9]),
    ("ex", "#009E73", "present", "Present: explicit partition exists a.s. (existence-proof.md)", [5, 10, 11, 13, 15]),
]
CLS = {p: c for c in CLASSES for p in c[4]}

CW, CH, COLS, PAD = 300, 330, 4, 16
TOP = 70
W = COLS * CW + 2 * PAD
LEG_Y = TOP + 4 * CH + 10
H = LEG_Y + 4 * 30 + 50
INK = "#222"

out = []
def a(s): out.append(s)

a(f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" '
  f'font-family="Helvetica, Arial, sans-serif">')
a(f'<rect width="{W}" height="{H}" fill="#fff"/>')
a('<defs><marker id="ah" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" '
  f'orient="auto-start-reverse"><path d="M0,1 L10,5 L0,9 z" fill="{INK}"/></marker></defs>')
a(f'<text x="{W/2}" y="34" text-anchor="middle" font-size="24" font-weight="bold" fill="{INK}">'
  'The sixteen 3-point central frames</text>')
a(f'<text x="{W/2}" y="58" text-anchor="middle" font-size="14" fill="#555">'
  'x is central (looped, arrows to and from every point). Pattern code: 1 = loop at y₁, 2 = y₁→y₂, '
  '4 = y₂→y₁, 8 = loop at y₂. Grey: label in the 2002 thesis (p. 35).</text>')

R = 5  # dot radius

def arc(p, q, bend, shorten=R + 2):
    """Quadratic arc p->q bending left of direction by `bend` pixels, with arrowhead at q."""
    (x1, y1), (x2, y2) = p, q
    dx, dy = x2 - x1, y2 - y1
    L = math.hypot(dx, dy)
    nx, ny = -dy / L, dx / L
    cx, cy = (x1 + x2) / 2 + nx * bend, (y1 + y2) / 2 + ny * bend
    def pull(px, py, s):
        vx, vy = cx - px, cy - py
        d = math.hypot(vx, vy)
        return px + vx / d * s, py + vy / d * s
    sx, sy = pull(x1, y1, shorten)
    ex, ey = pull(x2, y2, shorten)
    a(f'<path d="M{sx:.1f},{sy:.1f} Q{cx:.1f},{cy:.1f} {ex:.1f},{ey:.1f}" fill="none" stroke="{INK}" '
      f'stroke-width="1.8" marker-end="url(#ah)"/>')

def loop(p, ang):
    x, y = p
    r = 11
    cx, cy = x + math.cos(ang) * (r + R - 2), y + math.sin(ang) * (r + R - 2)
    a(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{r}" fill="none" stroke="{INK}" stroke-width="1.8"/>')

def label(p, txt, dx, dy, anchor="middle"):
    a(f'<text x="{p[0]+dx:.1f}" y="{p[1]+dy:.1f}" text-anchor="{anchor}" font-size="15" '
      f'font-style="italic" fill="{INK}">{txt}</text>')

for pat in range(16):
    r, c = divmod(pat, COLS)
    ox, oy = PAD + c * CW, TOP + r * CH
    key, col, short, _, _ = CLS[pat]
    a(f'<rect x="{ox+6}" y="{oy+6}" width="{CW-12}" height="{CH-12}" rx="12" fill="{col}" '
      f'fill-opacity="0.10" stroke="{col}" stroke-width="2.5"/>')
    X, Y1, Y2 = (ox + 150, oy + 60), (ox + 62, oy + 215), (ox + 238, oy + 215)
    for y in (Y1, Y2):
        arc(X, y, 16)
        arc(y, X, 16)
    if pat & 2: arc(Y1, Y2, 22)     # upper arc, left to right
    if pat & 4: arc(Y2, Y1, 22)     # lower arc, right to left
    loop(X, -math.pi / 2)
    if pat & 1: loop(Y1, math.radians(150))
    if pat & 8: loop(Y2, math.radians(30))
    for p in (X, Y1, Y2):
        a(f'<circle cx="{p[0]}" cy="{p[1]}" r="{R}" fill="{INK}"/>')
    label(X, "x", -22, 6)
    label(Y1, "y₁", 0, 30 if not pat & 1 else 34, "middle")
    label(Y2, "y₂", 0, 30 if not pat & 8 else 34, "middle")
    name = f" ({NAMES[pat]})" if pat in NAMES else ""
    a(f'<text x="{ox+20}" y="{oy+32}" font-size="18" font-weight="bold" fill="{INK}">{pat}{name}</text>')
    a(f'<text x="{ox+CW/2}" y="{oy+283}" text-anchor="middle" font-size="16" font-weight="bold" '
      f'fill="{col}">{short}</text>')
    a(f'<text x="{ox+CW/2}" y="{oy+306}" text-anchor="middle" font-size="13" font-style="italic" '
      f'fill="#777">2002: {GROWTH[pat]}</text>')

for i, (key, col, short, text, pats) in enumerate(CLASSES):
    y = LEG_Y + i * 30
    a(f'<rect x="{PAD+20}" y="{y}" width="22" height="18" rx="4" fill="{col}" fill-opacity="0.25" '
      f'stroke="{col}" stroke-width="2.5"/>')
    a(f'<text x="{PAD+54}" y="{y+14}" font-size="15" fill="{INK}">{text}: '
      f'<tspan font-weight="bold">{", ".join(map(str, pats))}</tspan></text>')
a(f'<text x="{PAD+20}" y="{LEG_Y+4*30+16}" font-size="13" fill="#555">"Absent" means that almost surely '
  'no partition exists, so χ_F is almost surely valid; "present" means one almost surely exists.</text>')
a('</svg>')
open(OUT, "w").write("\n".join(out))
