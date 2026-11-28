"""Draw all central frames with m points (m = 4 or 5), coloured by classification.

Usage:
    cd java && java -cp target/classes com.corbalab.thesis.CentralFrames 4 all > /tmp/classes4.txt
    python3 thesis/scripts/frames_overview_svg.py 4 /tmp/classes4.txt thesis/four-point-frames.svg

Each frame is drawn by its non-central points only (the central point has all arrows in every
frame). Frames are arranged in rows by the number of missing arrows among the non-central points
(loops included), and inside a row by classification.
"""
import math, sys

m = int(sys.argv[1]); src = sys.argv[2]; out = sys.argv[3]
y = m - 1

STATUS = [  # key, colour, legend text
    ("KERNEL",   "#0072B2", "absent: has a kernel (Theorem 3)"),
    ("TRANSFER", "#56B4E9", "absent: maps onto a smaller absent frame (Lemma 9)"),
    ("SPARSE",   "#7B3FA0", "absent: sparse-frame theorem (Theorems 17, 50)"),
    ("MERGED",   "#CC79A7", "absent: host merged into the centre (Theorem 25)"),
    ("CYCLE",    "#8C6D1F", "absent: critical cycle (Theorem 27)"),
    ("CUTOFF",   "#5D4037", "absent: first-moment theorems (Theorems 66 to 70, 75, 76)"),
    ("ANCHOR",   "#009E73", "present: anchor construction (Lemma 10)"),
    ("SEED",     "#8BC34A", "present: seed theorems (Theorems 39, 41, 42, 44)"),
    ("MOMENT",   "#00695C", "present: second-moment theorems (Theorems 45, 52, 55, 57, 62, 64, 77, 79)"),
    ("ANCHORED", "#4DB6AC", "present: anchor with an out-seed (Theorem 58)"),
    ("CHAIN",    "#C0CA33", "present: chain from a loopless seed (Theorem 59)"),
    ("OSCILLATING", "#F0B400", "oscillating: no limiting probability (Theorems 71, 73)"),
    ("ALMOST_ABSENT", "#B8860B", "almost absent: probability tends to 0 at almost all sizes (Theorem 71)"),
    ("OPEN",     "#D55E00", "open"),
]
ORDER = {k: i for i, (k, _, _) in enumerate(STATUS)}
COL = {k: c for k, c, _ in STATUS}

frames = []
for line in open(src).read().splitlines()[1:]:
    parts = line.split(None, 2)
    arrows = [] if len(parts) < 3 or parts[2] == "-" else [(int(a[0]), int(a[1])) for a in parts[2].split()]
    frames.append((int(parts[0]), parts[1], set(arrows)))
by_f = {}
for code, st, ar in frames:
    by_f.setdefault(y * y - len(ar), []).append((ORDER[st], code, st, ar))

big = m == 4
CELL = 112 if big else 46
PER_ROW = 13 if big else 72
GAP = 6 if big else 3
LEFT = 150 if big else 120
TOPH = 150
INK = "#1b1b1b"
W = LEFT + PER_ROW * (CELL + GAP) + 20

if big:
    pos = {1: (56, 26), 2: (24, 78), 3: (88, 78)}
    R, LOOP, SW, OFF = 4.2, 7.0, 1.5, 3.2
else:
    pos = {1: (12, 12), 2: (34, 12), 3: (34, 34), 4: (12, 34)}
    R, LOOP, SW, OFF = 2.3, 3.6, 0.9, 1.7
cx = sum(p[0] for p in pos.values()) / y
cy = sum(p[1] for p in pos.values()) / y

o = []
def a(s): o.append(s)

def cell(x0, y0, code, st, ar):
    col = COL[st]
    a(f'<g transform="translate({x0},{y0})"><title>frame {code}: {st.lower()}; arrows {" ".join(f"{i}{j}" for i, j in sorted(ar)) or "none"}</title>')
    a(f'<rect width="{CELL}" height="{CELL}" rx="{6 if big else 3}" fill="{col}" fill-opacity="{0.16 if big else 0.30}" stroke="{col}" stroke-width="{1.8 if big else 1}"/>')
    for (i, j) in sorted(ar):
        if i == j:
            px, py = pos[i]
            dx, dy = px - cx, py - cy
            d = math.hypot(dx, dy)
            lx, ly = px + dx / d * (LOOP + R - 1.2), py + dy / d * (LOOP + R - 1.2)
            a(f'<circle cx="{lx:.1f}" cy="{ly:.1f}" r="{LOOP}" fill="none" stroke="{INK}" stroke-width="{SW}"/>')
            continue
        (x1, y1), (x2, y2) = pos[i], pos[j]
        dx, dy = x2 - x1, y2 - y1
        d = math.hypot(dx, dy)
        ux, uy = dx / d, dy / d
        off = OFF if (j, i) in ar else 0.0
        nx, ny = -uy * off, ux * off          # mutual arrows: shift each to its left
        sx, sy = x1 + ux * (R + 0.5) + nx, y1 + uy * (R + 0.5) + ny
        ex, ey = x2 - ux * (R + 1.5) + nx, y2 - uy * (R + 1.5) + ny
        a(f'<path d="M{sx:.1f},{sy:.1f} L{ex:.1f},{ey:.1f}" stroke="{INK}" stroke-width="{SW}" marker-end="url(#ah)"/>')
    for k, (px, py) in pos.items():
        a(f'<circle cx="{px}" cy="{py}" r="{R}" fill="{INK}"/>')
    if big:
        a(f'<text x="{CELL/2}" y="{CELL-8}" text-anchor="middle" font-size="12" font-weight="bold" fill="{INK}">{code}</text>')
        a(f'<text x="{pos[1][0]+9}" y="{pos[1][1]-3}" font-size="9" fill="#555">1</text>')
        a(f'<text x="{pos[2][0]-13}" y="{pos[2][1]+10}" font-size="9" fill="#555">2</text>')
        a(f'<text x="{pos[3][0]+7}" y="{pos[3][1]+10}" font-size="9" fill="#555">3</text>')
    a('</g>')

# body
body_y = TOPH
rows = []
for f in sorted(by_f):
    items = sorted(by_f[f])
    nrows = (len(items) + PER_ROW - 1) // PER_ROW
    rows.append((f, items, body_y, nrows))
    body_y += nrows * (CELL + GAP) + (14 if big else 8)
H = body_y + 20

a(f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" font-family="Helvetica, Arial, sans-serif">')
a(f'<rect width="{W}" height="{H}" fill="#fff"/>')
ms = 6 if big else 4.5
a(f'<defs><marker id="ah" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="{ms}" markerHeight="{ms}" orient="auto"><path d="M0,1 L10,5 L0,9 z" fill="{INK}"/></marker></defs>')
a(f'<text x="20" y="34" font-size="24" font-weight="bold" fill="{INK}">The {len(frames)} frames with a central point and {y} other points</text>')
a(f'<text x="20" y="58" font-size="14" fill="#555">Only the {y} non-central points are drawn; the central point has all arrows. '
  f'Rows: number of missing arrows among the non-central points (loops included). '
  f'{"Numbers are the frame codes." if big else "Hover over a frame for its code."}</text>')
counts = {}
for _, st, _ in frames: counts[st] = counts.get(st, 0) + 1
lx, ly = 20, 82
for k, c, text in STATUS:
    if k not in counts: continue
    label = f"{text}: {counts[k]}"
    a(f'<rect x="{lx}" y="{ly}" width="18" height="14" rx="3" fill="{c}" fill-opacity="0.35" stroke="{c}" stroke-width="2"/>')
    a(f'<text x="{lx+25}" y="{ly+12}" font-size="13" fill="{INK}">{label}</text>')
    lx += 40 + 7.0 * len(label)
    if lx > W - 420: lx, ly = 20, ly + 24

for f, items, y0, nrows in rows:
    a(f'<text x="20" y="{y0 + (22 if big else 16)}" font-size="{15 if big else 13}" font-weight="bold" fill="{INK}">{f} missing</text>')
    a(f'<text x="20" y="{y0 + (40 if big else 31)}" font-size="12" fill="#666">{len(items)} frame{"s" if len(items) != 1 else ""}</text>')
    for idx, (_, code, st, ar) in enumerate(items):
        r, c = divmod(idx, PER_ROW)
        cell(LEFT + c * (CELL + GAP), y0 + r * (CELL + GAP), code, st, ar)
a('</svg>')
open(out, "w").write("\n".join(o))
print(out, len(frames), "frames", W, "x", H)
