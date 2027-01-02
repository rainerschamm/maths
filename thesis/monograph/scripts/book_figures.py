"""Draw the two figures of the monograph that are not statement images (standard library only).

  figures/src/results-map.svg       chapter 1: the logics and the theorem at each step
  figures/src/depth-three-table.svg chapter 14: the 65,761 normal forms as bars (the numbers of tab:depth-three)

Both are converted to figures/<name>.pdf by scripts/figures.py (\\overviewfigure{<name>}). Statement numbers are the
repository numbers S..., which the book prints in brackets with each result. Rerun when a number changes.

Usage: python3 thesis/monograph/scripts/book_figures.py
"""
import os
from xml.sax.saxutils import escape

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), 'figures', 'src')
INK, INK2, MUTED, RULE = '#222', '#555', '#888', '#ccc'
FONT = 'Helvetica, Arial, sans-serif'


class Svg:
    def __init__(self, w, h):
        self.w, self.h, self.parts = w, h, []

    def text(self, x, y, s, size=13, anchor='start', fill=INK, weight='normal', style='normal'):
        """s may contain ^{...} and _{...} for one level of super- and subscript."""
        out, i, shift = [], 0, 0
        while i < len(s):
            if s[i] in '^_' and i + 1 < len(s) and s[i + 1] == '{':
                j = s.index('}', i)
                dy = -5 if s[i] == '^' else 4
                out.append(f'<tspan dy="{dy}" font-size="{size * 0.72:.1f}">{escape(s[i + 2:j])}</tspan>')
                shift = -dy
                i = j + 1
            else:
                j = i
                while j < len(s) and not (s[j] in '^_' and j + 1 < len(s) and s[j + 1] == '{'):
                    j += 1
                chunk = escape(s[i:j])
                out.append(f'<tspan dy="{shift}">{chunk}</tspan>' if shift else chunk)
                shift = 0
                i = j
        self.parts.append(f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" text-anchor="{anchor}" fill="{fill}" '
                          f'font-weight="{weight}" font-style="{style}">{"".join(out)}</text>')

    def rect(self, x, y, w, h, fill, stroke='none', rx=4, sw=1):
        self.parts.append(f'<rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="{rx}" '
                          f'fill="{fill}" stroke="{stroke}" stroke-width="{sw}"/>')

    def symbol(self, x, y, ch, size=24, fill=INK):
        self.parts.append(f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" text-anchor="middle" fill="{fill}" '
                          f'font-family="STIX Two Math, Cambria Math, Times New Roman, serif">{escape(ch)}</text>')

    def line(self, x1, y1, x2, y2, stroke=MUTED, sw=1.2, dash=None):
        d = f' stroke-dasharray="{dash}"' if dash else ''
        self.parts.append(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{stroke}" '
                          f'stroke-width="{sw}"{d}/>')

    def save(self, name, top=0):
        """top: the height cut off at the top (the book's captions replace a title)."""
        os.makedirs(OUT, exist_ok=True)
        with open(os.path.join(OUT, name), 'w') as f:
            f.write(f'<svg xmlns="http://www.w3.org/2000/svg" width="{self.w}" height="{self.h}" '
                    f'viewBox="0 {top} {self.w} {self.h}" font-family="{FONT}">\n<rect y="{top}" width="{self.w}" height="{self.h}" '
                    f'fill="#fff"/>\n' + '\n'.join(self.parts) + '\n</svg>\n')


def results_map():
    s = Svg(760, 290)
    y, h, w = 150, 54, 120
    xs = [20, 225, 430, 635]
    names = ['ML^{r}', 'L', 'ML^{as}', 'Λ']
    subs = ['the random frame', 'ML^{r} ⊕ χ_{F}, F absent', 'almost sure validity', 'frames not absent']
    for x, n, sub in zip(xs, names, subs):
        s.rect(x, y, w - 15, h, '#f4f6fa', '#9aa7bd', rx=8, sw=1.2)
        s.text(x + (w - 15) / 2, y + 26, n, 20, 'middle', weight='bold')
        s.text(x + (w - 15) / 2, y + 44, sub, 10.5, 'middle', fill=INK2)
    rel = ['⊊', '⊊', '⊆']
    notes = [['κ ∈ L \\ ML^{r} at depth 3,', 'one variable [S205];', 'equal at depth ≤ 2 [S205]'],
             ['Conjecture 4.5 fails:', '[S216], [S217] at p = ½,', '[S237] for every p'],
             ['= Λ is the finite frame', 'property: open; equal at', 'depth ≤ 2 [S205]']]
    for k in range(3):
        x0, x1 = xs[k] + w - 15, xs[k + 1]
        mx = (x0 + x1) / 2
        s.symbol(mx, y + 35, rel[k], 26, '#C0392B' if rel[k] == '⊊' else INK)
        for i, t in enumerate(notes[k]):
            s.text(mx, y + h + 26 + 15 * i, t, 11, 'middle', fill=INK2)
    # ML^d above ML^as
    dx, dy = xs[2], 70
    s.rect(dx, dy, w - 15, 44, '#fbf4ec', '#c9a27a', rx=8, sw=1.2)
    s.text(dx + (w - 15) / 2, dy + 22, 'ML^{d}', 18, 'middle', weight='bold')
    s.text(dx + (w - 15) / 2, dy + 37, 'density 1', 10.5, 'middle', fill=INK2)
    s.line(dx + (w - 15) / 2, dy + 44, dx + (w - 15) / 2, y, '#c9a27a')
    s.text(dx + w + 5, dy + 16, 'ML^{as} ⊊ ML^{d}: ¬T̂_{2} [S213];', 11, fill=INK2)
    s.text(dx + w + 5, dy + 31, 'ML^{d} ⊄ Λ: ¬T̂_{2} [S214]', 11, fill=INK2)
    # bottom band
    yb = 300
    s.line(20, yb - 14, 740, yb - 14, RULE)
    s.text(20, yb + 4, 'Over ML^{r}:', 12, weight='bold')
    s.text(110, yb + 4, 'ML^{as} is not finitely axiomatisable, for every p (Conjecture 4.8) [S171].', 12)
    s.text(20, yb + 24, 'Depth 3, one variable:', 12, weight='bold')
    s.text(170, yb + 24, 'L = ML^{r} ⊕ κ for every p [S225]; 22,498 types are never realised at p = ½,', 12)
    s.text(170, yb + 41, 'each an axiom of ML^{as}; all but the two kernel types lie outside L.', 12)
    s.save('results-map.svg', top=60)


def depth_three_table():
    rows = [  # (category, total, [(label, count)], ramp light -> dark)
        ('never realised', 22498, [('S220', 3840), ('S221', 1984), ('S236', 5248), ('S239', 11086), ('S246', 336), ('4 single types', 4)],
         ['#f6b9a8', '#ec8a70', '#d9573b', '#b8402a', '#8a2615', '#5e170b']),
        ('realised by a frame that is not absent', 42919,
         [('small frames', 758), ('S223, S224', 12083), ('S226', 20918), ('S227', 1156), ('S240', 984), ('S241', 1958),
          ('S242', 846), ('S243', 652), ('S244', 903), ('S245', 507), ('S247, in windows', 652),
          ('witness search', 765), ('S223, S226, every scheme', 17), ('S248', 148), ('S249, in windows', 104),
          ('S250, in windows', 156), ('S251, in windows', 40), ('S252, in windows', 124), ('S253, in windows', 64), ('S254, in windows', 64), ('S255, just above 2k2^{k}', 9), ('11 single types', 11)],
         ['#e4eefa', '#d6e6f8', '#bcd6f3', '#a3c7ef', '#8cb8ea', '#6fa6e3', '#5594da', '#4483d0', '#3571c2', '#285eab', '#1f5299',
          '#1a4789', '#163e78', '#133a70', '#113468', '#0f3060', '#0e2e5c', '#0d2b55', '#0c2a52', '#0b284f', '#0a264b', '#0e2c58']),
        ('not classified (all contain g_{1})', 344,
         [('open (B)', 316), ('open (A)', 28)],
         ['#ededed', '#d6d6d6']),
    ]
    s = Svg(760, 370)
    x0, bw = 20, 700
    scale = bw / max(r[1] for r in rows)
    y = 80
    for name, total, parts, ramp in rows:
        assert sum(c for _, c in parts) == total, name
        s.text(x0, y + 14, name, 13, weight='bold')
        s.text(max(x0 + total * scale, x0 + 7.6 * len(name) + 60), y + 14, f'{total:,}', 13, 'end', weight='bold')
        yb = y + 22
        x = x0
        legend = []
        for (lab, c), col in zip(parts, ramp):
            wpx = c * scale
            if wpx >= 1:
                s.rect(x, yb, max(wpx - 2, 0.8), 26, col, rx=4 if wpx > 8 else 0)
            text_col = '#fff' if ramp.index(col) >= len(ramp) // 2 else INK
            label = f'{c:,}'
            if wpx > 8 * len(label) + 10:
                s.text(x + 6, yb + 18, label, 12, fill=text_col)
            else:
                legend.append((lab, c, col))
            x += wpx
        # legend line: every part, with its count when the bar could not print it
        lx, ly = x0, yb + 36
        for lab, c in parts:
            col = ramp[[p[0] for p in parts].index(lab)]
            txt = lab if wpx_ok(c, scale) else f'{lab}: {c:,}'
            if lx + 14 + 6.3 * len(txt) > x0 + bw + 20:   # wrap the legend to a second line
                lx, ly = x0, ly + 18
            s.rect(lx, ly, 10, 10, col, rx=2)
            s.text(lx + 14, ly + 9, txt, 11, fill=INK2)
            lx += 14 + 6.3 * len(txt) + 16
        y = ly + 42
    top = 65
    assert ly + 14 <= top + s.h, ('the legend leaves the viewBox', ly, top + s.h)
    print('depth-three-table: last legend row at y =', ly, 'viewBox to', top + s.h)
    s.save('depth-three-table.svg', top=top)


def wpx_ok(c, scale):
    return c * scale > 8 * len(f'{c:,}') + 10


if __name__ == '__main__':
    results_map()
    depth_three_table()
    print('wrote', ', '.join(sorted(os.listdir(OUT))))
