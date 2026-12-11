"""Drawing library for the statement images (standard library only).

Each statement gets one SVG, thesis/statements/images/NNN.svg, made from a short spec (a dict) in one of the
modules specs_*.py next to this file. The layout is fixed so that the images read as one series:

    +------------------------------------------------------------------------------+
    | Theorem 17  Sparse frames are absent                                         |
    |  left panel (frame or object, 290x250)  |  right panel (the idea, 430x250)   |
    |  caption                                |  caption                           |
    | used by: ...                                                                 |
    +------------------------------------------------------------------------------+

Spec keys:
  kind, title             e.g. 'Theorem', 'Sparse frames are absent' (title is shortened to fit)
  left                    a frame: {'frame': {...}} (see frame()), or a list of elements (see elements())
  left_caption            one or two short lines under the left panel
  right                   a list of elements in panel coordinates (0..430 x 0..250)
  right_caption           one or two short lines under the right panel
  used_by                 short text after "used by:" (statements, rules, results)
  left_heading, right_heading   override the default headings ("the frame" / "why it works")

Frame spec (the convention of the repository: a central point x and non-central points y1..ym):
  m                       number of non-central points
  absent                  list of 'ij' strings, arrows y_i -> y_j that are absent ('ii' = no loop); all other arrows
                          among the non-central points are present. Drawn in red, dashed.
  present                 alternatively: list of 'ij' strings that are present (for sparse frames); drawn in black.
  labels                  optional names for y1..ym (e.g. ['s','c','b'])
  colour1                 optional list of indices (1-based) whose points have colour 1 (filled)
  highlight               optional list of indices drawn with a coloured ring
  pos                     optional list of (x, y) in 0..1 for y1..ym
  note                    optional text replacing "all other arrows present"
Elements (lists of tuples; coordinates in the panel):
  ('blob', id, x, y, w, h, label[, sub[, colour]])    a cluster or set, ellipse centred at (x, y)
  ('dot', id, x, y, label[, colour])                   a single point
  ('all', a, b[, label])     every point of a has an arrow into b (black)
  ('none', a, b[, label])    no arrow from a into b (red, dashed)
  ('some', a, b[, label])    an arrow that may or may not be there, or a typical one (grey, dotted)
  ('loop', a[, kind])        a loop at a; kind 'all' or 'none'
  ('text', x, y, s[, size[, anchor[, colour]]])
  ('math', x, y, s[, size])  a highlighted formula line (boxed)
  ('plot', x, y, w, h, pts, xlabel, ylabel[, marks[, zero]])  a curve through pts (a list of (u, v) in 0..1, or a list of
                             such lists); marks: list of (u, label) vertical ticks; zero: height of a reference line
  Text is plain Unicode: write s³ᐟ², 2⁻ˢ, log₂ n, not TeX.
  ('bars', x, y, w, h, values, labels)                small bar chart, values in 0..1
  ('rect', x, y, w, h[, colour[, label]])              a shaded region
  ('line', x1, y1, x2, y2[, colour[, dash]])
"""
import math
from xml.sax.saxutils import escape

W, H = 760, 460
INK, RED, GREY, BLUE, GREEN, ORANGE, PURPLE = '#222', '#C0392B', '#888', '#0072B2', '#009E73', '#D55E00', '#8E44AD'
COLOURS = {'blue': BLUE, 'green': GREEN, 'orange': ORANGE, 'purple': PURPLE, 'red': RED, 'grey': GREY, 'ink': INK}
LX, LY, LW, LH = 20, 58, 290, 270          # left panel
RX, RY, RW, RH = 320, 58, 420, 270         # right panel


def col(c):
    return COLOURS.get(c, c) if c else BLUE


class Canvas:
    def __init__(self):
        self.out = []
        self.nodes = {}

    def a(self, s):
        self.out.append(s)

    def text(self, x, y, s, size=13, anchor='start', colour=INK, weight='normal', style='normal'):
        self.a(f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" text-anchor="{anchor}" fill="{colour}" '
               f'font-weight="{weight}" font-style="{style}">{escape(str(s))}</text>')

    def arrow(self, x1, y1, x2, y2, kind='all', label=None, bend=0.0, shorten=(0, 0)):
        dx, dy = x2 - x1, y2 - y1
        d = math.hypot(dx, dy) or 1
        ux, uy = dx / d, dy / d
        x1, y1 = x1 + ux * shorten[0], y1 + uy * shorten[0]
        x2, y2 = x2 - ux * shorten[1], y2 - uy * shorten[1]
        mx, my = (x1 + x2) / 2 - uy * bend * d, (y1 + y2) / 2 + ux * bend * d
        style = {'all': f'stroke="{INK}" stroke-width="1.8"',
                 'none': f'stroke="{RED}" stroke-width="1.8" stroke-dasharray="6,4"',
                 'some': f'stroke="{GREY}" stroke-width="1.5" stroke-dasharray="2,3"'}[kind]
        marker = {'all': 'ah', 'none': 'ahr', 'some': 'ahg'}[kind]
        self.a(f'<path d="M{x1:.1f},{y1:.1f} Q{mx:.1f},{my:.1f} {x2:.1f},{y2:.1f}" fill="none" {style} '
               f'marker-end="url(#{marker})"/>')
        if kind == 'none':
            cx, cy = (x1 + 2 * mx + x2) / 4, (y1 + 2 * my + y2) / 4
            self.a(f'<path d="M{cx-4:.1f},{cy-4:.1f} L{cx+4:.1f},{cy+4:.1f} M{cx-4:.1f},{cy+4:.1f} L{cx+4:.1f},{cy-4:.1f}" '
                   f'stroke="{RED}" stroke-width="2"/>')
        if label:
            lx, ly = (x1 + 2 * mx + x2) / 4 - uy * 10, (y1 + 2 * my + y2) / 4 + ux * 10 + 4
            self.text(lx, ly, label, 11, 'middle', {'all': INK, 'none': RED, 'some': GREY}[kind])

    def loop(self, x, y, r, kind='all', up=True):
        """A loop at the point (x, y): a small self-arc with an arrowhead above the point (below if not up)."""
        sg = -1 if up else 1
        y0 = y + sg * 6
        top = y + sg * (2 * r + 10)
        if kind == 'none':
            style, marker = f'stroke="{RED}" stroke-width="1.6" stroke-dasharray="4,3"', 'ahr'
        elif kind == 'some':
            style, marker = f'stroke="{GREY}" stroke-width="1.4" stroke-dasharray="2,3"', 'ahg'
        else:
            style, marker = f'stroke="{INK}" stroke-width="1.6"', 'ah'
        self.a(f'<path d="M{x-4:.1f},{y0:.1f} C{x-r-8:.1f},{top:.1f} {x+r+8:.1f},{top:.1f} {x+4:.1f},{y0:.1f}" '
               f'fill="none" {style} marker-end="url(#{marker})"/>')


DEFS = ('<defs>'
        f'<marker id="ah" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto"><path d="M0,1 L10,5 L0,9 z" fill="{INK}"/></marker>'
        f'<marker id="ahr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto"><path d="M0,1 L10,5 L0,9 z" fill="{RED}"/></marker>'
        f'<marker id="ahg" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto"><path d="M0,1 L10,5 L0,9 z" fill="{GREY}"/></marker>'
        '</defs>')


def frame(c, ox, oy, w, h, f):
    """Draw a frame with central point x on top and y1..ym below."""
    m = f['m']
    labels = f.get('labels') or [f'y{sub(i)}' for i in range(1, m + 1)]
    cx, cy = ox + w / 2, oy + 26
    # positions of y1..ym
    if f.get('pos'):
        P = [(ox + 30 + u * (w - 60), oy + 70 + v * (h - 120)) for u, v in f['pos']]
    elif m == 1:
        P = [(cx, oy + h * 0.62)]
    else:
        rr = min(w * 0.36, (h - 110) * 0.55)
        ccx, ccy = cx, oy + 70 + (h - 110) / 2 - 2
        rr *= 0.92
        P = [(ccx + rr * math.cos(math.pi / 2 + 2 * math.pi * k / m + (math.pi / m if m % 2 == 0 else 0)),
              ccy + rr * math.sin(math.pi / 2 + 2 * math.pi * k / m + (math.pi / m if m % 2 == 0 else 0)))
             for k in range(m)] if m > 2 else [(cx - w * 0.28, oy + h * 0.6), (cx + w * 0.28, oy + h * 0.6)]
    # the central point
    c.a(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="9" fill="#fff" stroke="{INK}" stroke-width="2"/>')
    c.a(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="4" fill="{INK}"/>')
    c.text(cx + 14, cy + 5, 'x  (central)', 12, 'start', GREY, style='italic')
    for (px, py) in P:
        c.a(f'<line x1="{cx:.1f}" y1="{cy+9:.1f}" x2="{px:.1f}" y2="{py-8:.1f}" stroke="#ddd" stroke-width="1.2"/>')
    mode = 'present' if 'present' in f else 'absent'
    edges = f.get(mode, [])
    pairs = {(int(e[0]), int(e[1])) for e in edges}
    for (i, j) in sorted(pairs):
        if i == j:
            px, py = P[i - 1]
            c.loop(px, py, 9, 'none' if mode == 'absent' else 'all', up=(py < oy + h * 0.55 + 1) or True)
        else:
            (x1, y1), (x2, y2) = P[i - 1], P[j - 1]
            bend = 0.12 if (j, i) in pairs else 0.0
            c.arrow(x1, y1, x2, y2, 'none' if mode == 'absent' else 'all', bend=bend, shorten=(9, 10))
    c1 = set(f.get('colour1', []))
    hl = set(f.get('highlight', []))
    for k, (px, py) in enumerate(P, 1):
        if k in hl:
            c.a(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="11" fill="none" stroke="{ORANGE}" stroke-width="2.5"/>')
        c.a(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="6" fill="{INK if k in c1 else "#fff"}" stroke="{INK}" stroke-width="1.8"/>')
        lx, anchor = (px + 14, 'start') if px <= ox + w * 0.62 else (px - 14, 'end')
        c.text(lx, py + 18, labels[k - 1], 13, anchor, INK, style='italic')
    note = f.get('note', 'all other arrows present' if mode == 'absent' else 'only these arrows (and those of x)')
    c.text(ox + w / 2, oy + h - 6, note, 11, 'middle', RED if mode == 'absent' else GREY)


def sub(i):
    return ''.join('₀₁₂₃₄₅₆₇₈₉'[int(d)] for d in str(i))


def elements(c, ox, oy, els):
    nodes = {}
    for e in els:
        t = e[0]
        if t == 'blob':
            _, i, x, y, w, h, label = e[:7]
            s = e[7] if len(e) > 7 else None
            colour = col(e[8]) if len(e) > 8 else BLUE
            c.a(f'<ellipse cx="{ox+x:.1f}" cy="{oy+y:.1f}" rx="{w/2:.1f}" ry="{h/2:.1f}" fill="{colour}" fill-opacity="0.12" '
                f'stroke="{colour}" stroke-width="1.8"/>')
            c.text(ox + x, oy + y + (0 if s else 5), label, 13, 'middle', INK, 'bold')
            if s:
                c.text(ox + x, oy + y + 16, s, 11, 'middle', '#444')
            nodes[i] = ('blob', ox + x, oy + y, w / 2, h / 2)
        elif t == 'dot':
            _, i, x, y, label = e[:5]
            colour = col(e[5]) if len(e) > 5 else INK
            c.a(f'<circle cx="{ox+x:.1f}" cy="{oy+y:.1f}" r="6" fill="{colour}" stroke="{INK}" stroke-width="1.2"/>')
            c.text(ox + x, oy + y - 11, label, 12, 'middle', INK, style='italic')
            nodes[i] = ('dot', ox + x, oy + y, 7, 7)
        elif t in ('all', 'none', 'some'):
            a, b = nodes[e[1]], nodes[e[2]]
            label = e[3] if len(e) > 3 else None
            x1, y1, x2, y2 = a[1], a[2], b[1], b[2]
            ang = math.atan2(y2 - y1, x2 - x1)
            s1 = edge_dist(a, ang)
            s2 = edge_dist(b, ang + math.pi)
            c.arrow(x1, y1, x2, y2, t, label, bend=0.08 if any(
                ee[0] in ('all', 'none', 'some') and ee[1] == e[2] and ee[2] == e[1] for ee in els) else 0.0,
                shorten=(s1, s2 + 2))
        elif t == 'loop':
            nd = nodes[e[1]]
            c.loop(nd[1], nd[2] - nd[4] + 4, 8, e[2] if len(e) > 2 else 'all')
        elif t == 'text':
            _, x, y, s = e[:4]
            size = e[4] if len(e) > 4 else 12
            anchor = e[5] if len(e) > 5 else 'start'
            colour = col(e[6]) if len(e) > 6 else INK
            c.text(ox + x, oy + y, s, size, anchor, colour)
        elif t == 'math':
            _, x, y, s = e[:4]
            size = e[4] if len(e) > 4 else 13
            wbox = 0.58 * size * len(s) + 16
            c.a(f'<rect x="{ox+x-8:.1f}" y="{oy+y-size-3:.1f}" width="{wbox:.1f}" height="{size+10:.1f}" rx="5" '
                f'fill="#FFF7E0" stroke="#E0C060" stroke-width="1"/>')
            c.text(ox + x, oy + y, s, size, 'start', INK)
        elif t == 'plot':
            _, x, y, w, h, pts, xl, yl = e[:8]
            marks = e[8] if len(e) > 8 else []
            zero = e[9] if len(e) > 9 else None
            X, Y = ox + x, oy + y
            if zero is not None:
                c.a(f'<line x1="{X}" y1="{Y+h-zero*h:.1f}" x2="{X+w}" y2="{Y+h-zero*h:.1f}" stroke="{GREY}" stroke-width="1"/>')
                c.text(X - 4, Y + h - zero * h + 4, '0', 10, 'end', GREY)
            c.a(f'<line x1="{X}" y1="{Y+h}" x2="{X+w}" y2="{Y+h}" stroke="{INK}" stroke-width="1.2"/>')
            c.a(f'<line x1="{X}" y1="{Y}" x2="{X}" y2="{Y+h}" stroke="{INK}" stroke-width="1.2"/>')
            series = pts if pts and isinstance(pts[0], list) else [pts]
            for k, s in enumerate(series):
                d = ' '.join(f'{"M" if i == 0 else "L"}{X+u*w:.1f},{Y+h-v*h:.1f}' for i, (u, v) in enumerate(s))
                c.a(f'<path d="{d}" fill="none" stroke="{[BLUE, ORANGE, GREEN, PURPLE][k % 4]}" stroke-width="2"/>')
            for u, lab in marks:
                c.a(f'<line x1="{X+u*w:.1f}" y1="{Y}" x2="{X+u*w:.1f}" y2="{Y+h}" stroke="{GREY}" stroke-dasharray="3,3"/>')
                c.text(X + u * w, Y - 4, lab, 10, 'middle', GREY)
            c.text(X + w, Y + h + 14, xl, 11, 'end', '#444')
            c.text(X - 4, Y - 18, yl, 11, 'start', '#444')
        elif t == 'bars':
            _, x, y, w, h, vals, labs = e[:7]
            X, Y = ox + x, oy + y
            bw = w / max(1, len(vals))
            for k, v in enumerate(vals):
                c.a(f'<rect x="{X+k*bw+3:.1f}" y="{Y+h-v*h:.1f}" width="{bw-6:.1f}" height="{v*h:.1f}" fill="{BLUE}" fill-opacity="0.6"/>')
                c.text(X + k * bw + bw / 2, Y + h + 13, labs[k], 10, 'middle', '#444')
        elif t == 'rect':
            _, x, y, w, h = e[:5]
            colour = col(e[5]) if len(e) > 5 else GREY
            c.a(f'<rect x="{ox+x:.1f}" y="{oy+y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="6" fill="{colour}" fill-opacity="0.10" '
                f'stroke="{colour}" stroke-width="1.2"/>')
            if len(e) > 6:
                c.text(ox + x + 6, oy + y + 14, e[6], 11, 'start', colour)
        elif t == 'line':
            _, x1, y1, x2, y2 = e[:5]
            colour = col(e[5]) if len(e) > 5 else GREY
            dash = ' stroke-dasharray="4,3"' if len(e) > 6 and e[6] else ''
            c.a(f'<line x1="{ox+x1:.1f}" y1="{oy+y1:.1f}" x2="{ox+x2:.1f}" y2="{oy+y2:.1f}" stroke="{colour}" stroke-width="1.5"{dash}/>')
        else:
            raise ValueError('unknown element ' + str(t))


def edge_dist(nd, ang):
    if nd[0] == 'dot':
        return 8
    rx, ry = nd[3], nd[4]
    return 1 / math.sqrt((math.cos(ang) / rx) ** 2 + (math.sin(ang) / ry) ** 2)


def wrap(s, n):
    words, lines, cur = str(s).split(), [], ''
    for w in words:
        if len(cur) + len(w) + 1 > n and cur:
            lines.append(cur)
            cur = w
        else:
            cur = (cur + ' ' + w).strip()
    if cur:
        lines.append(cur)
    return lines


def render(n, spec):
    c = Canvas()
    c.a(f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" '
        f'font-family="Helvetica, Arial, sans-serif">')
    c.a(DEFS)
    c.a(f'<rect width="{W}" height="{H}" fill="#fff"/>')
    kind = spec.get('kind', 'Theorem')
    c.text(20, 32, f'{kind} {n}', 20, 'start', INK, 'bold')
    title = spec.get('title', '')
    tl = wrap(title, 72)
    c.text(20 + 12 * (len(kind) + len(str(n)) + 1) + 6, 32, tl[0] + (' …' if len(tl) > 1 else ''), 15, 'start', '#333')
    for (x, y, w, h, key, head) in ((LX, LY, LW, LH, 'left', spec.get('left_heading', 'the frame' if isinstance(spec.get('left'), dict) else 'the object')),
                                    (RX, RY, RW, RH, 'right', spec.get('right_heading', 'why it works'))):
        c.a(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="10" fill="#FAFAFA" stroke="#DDD"/>')
        c.text(x + 10, y + 17, head, 12, 'start', GREY, 'bold')
        content = spec.get(key)
        if isinstance(content, dict) and 'frame' in content:
            frame(c, x, y + 8, w, h - 8, content['frame'])
        elif content:
            elements(c, x, y, content)
        cap = spec.get(key + '_caption')
        if cap:
            for k, line in enumerate(wrap(cap, 46 if key == 'left' else 70)[:3]):
                c.text(x + w / 2, y + h + 16 + 15 * k, line, 12, 'middle', '#333')
    ub = spec.get('used_by')
    if ub:
        lines = wrap('used by: ' + ub, 112)[:2]
        for k, line in enumerate(lines):
            c.text(20, H - 30 + 15 * k, line, 12, 'start', PURPLE)
    c.a('</svg>')
    return '\n'.join(c.out)


def from_code(m, code):
    """The absent arrows of the frame with m non-central points and integer code (bit (i-1)m+(j-1) is the arrow
    y_i -> y_j present; the convention of CentralFrames and of the pattern codes), as a list of 'ij' strings."""
    return [f'{i}{j}' for i in range(1, m + 1) for j in range(1, m + 1) if not (code >> ((i - 1) * m + (j - 1))) & 1]
