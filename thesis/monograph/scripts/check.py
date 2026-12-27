"""Checks for the monograph that need no TeX (standard library only).

1. Labels: every \\cref, \\Cref, \\ref, \\Sref, \\Snum target is defined by a \\label or \\stno somewhere
   (targets st:NNN of statements not yet written are listed separately, as pending).
2. Homes: every statement of thesis/outline.md has exactly one home; \\stno{NNN} appears at most once, and only in the
   chapter or appendix that is its home; progress per chapter (statements written / statements homed there).
3. Figures: every \\statementfigure has its PDF in figures/ (run scripts/figures.py) and its SVG.

Usage: python3 thesis/monograph/scripts/check.py
"""
import glob, os, re, sys
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
MONO = os.path.dirname(HERE)
OUTLINE = os.path.join(MONO, '..', 'outline.md')
STATEMENTS = os.path.join(MONO, '..', 'statements')


def last_statement():
    """The highest statement number, from the file names NNN-*.md in thesis/statements/."""
    return max(int(m.group(1)) for f in os.listdir(STATEMENTS) if (m := re.match(r'(\d{3})-.*\.md$', f)))


def tex_files():
    return sorted(glob.glob(os.path.join(MONO, 'chapters', '*.tex'))) + \
        sorted(glob.glob(os.path.join(MONO, 'appendices', '*.tex'))) + \
        [os.path.join(MONO, f) for f in ('frontmatter.tex', 'bibliography.tex') if os.path.exists(os.path.join(MONO, f))]


def strip_comments(text):
    return '\n'.join(re.sub(r'(?<!\\)%.*', '', l) for l in text.split('\n'))


def homes():
    """outline chapter key ('1'..'15', 'A1', 'X') -> statement numbers."""
    h = {}
    key = None
    for line in open(OUTLINE):
        m = re.match(r'### Chapter (\d+)\.', line)
        if m:
            key = m.group(1)
        if '**A1.' in line:
            key = 'A1'
        for tag, k in (('**Homes', None), ('**Not in Part 1', 'X')):
            if tag in line:
                body = line.split(':**', 1)[1]
                body = re.split(r'\. ', body)[0]
                h.setdefault(k or key, []).extend(int(x) for x in re.findall(r'\b(\d{1,3})\b', body))
    return h


def figure_labels(t):
    """The third argument of each \\statementfigure / \\overviewfigure, with brace matching."""
    out = []
    for m in re.finditer(r'\\(statementfigure|overviewfigure)\{', t):
        i, args = m.end() - 1, []
        while len(args) < 3 and i < len(t) and t[i] == '{':
            depth, j = 0, i
            while j < len(t):
                depth += (t[j] == '{') - (t[j] == '}')
                if depth == 0:
                    break
                j += 1
            args.append(t[i + 1:j])
            i = j + 1
            while i < len(t) and t[i] in ' \n':
                i += 1
        if len(args) == 3:
            out.append(args[2])
    return out


def file_key(path):
    b = os.path.basename(path)
    if b[:2].isdigit():
        return str(int(b[:2]))
    if b.startswith('a1-'):
        return 'A1'
    return b


def main():
    files = tex_files()
    texts = {f: strip_comments(open(f).read()) for f in files}
    defined = set()
    stno_at = defaultdict(list)
    for f, t in texts.items():
        defined.update(re.findall(r'\\label\{([^}]+)\}', t))
        defined.update(figure_labels(t))
        for n in re.findall(r'\\stno\{(\d+)\}', t):
            defined.add('st:' + n)
            stno_at[int(n)].append(f)
    refs = Counter()
    for t in texts.values():
        for grp in re.findall(r'\\[cC]?ref\{([^}]+)\}', t):
            refs.update(x.strip() for x in grp.split(','))
        refs.update('st:' + n for n in re.findall(r'\\S(?:ref|num)\{(\d+)\}', t))
    missing = sorted(r for r in refs if r not in defined)
    pending = [r for r in missing if r.startswith('st:')]
    broken = [r for r in missing if not r.startswith('st:')]
    print(f'labels: {len(defined)} defined, {len(refs)} distinct targets referenced')
    print(f'  pending (statements not yet written): {len(pending)}: ' + ' '.join(r[3:] for r in pending))
    if broken:
        print(f'  UNDEFINED: {broken}')

    h = homes()
    allnums = Counter(n for v in h.values() for n in v)
    bad = [n for n in range(1, last_statement() + 1) if allnums[n] != 1]
    print(f'homes in the outline: {sum(allnums.values())} entries; ' + ('every statement exactly once' if not bad else f'NOT exactly once: {bad}'))
    home_of = {n: k for k, v in h.items() for n in v}
    errors = []
    for n, fs in stno_at.items():
        if len(fs) > 1:
            errors.append(f'S{n} written twice: {fs}')
        for f in fs:
            k = file_key(f)
            if home_of.get(n) != k:
                errors.append(f'S{n} written in {os.path.basename(f)}, but its home is {home_of.get(n)}')
    for r in refs:
        if r.startswith('st:') and home_of.get(int(r[3:])) == 'X':
            errors.append(f'{r} is referenced but its statement is not in Part 1 (home X in the outline)')
    for e in errors:
        print('  ERROR', e)
    print('progress (statements written / homed):')
    for k in [str(i) for i in range(1, 16)] + ['A1']:
        hs = h.get(k, [])
        done = [n for n in hs if n in stno_at]
        if hs:
            print(f'  {k:>3}: {len(done):3d} / {len(hs):3d}')

    figs = set()
    for t in texts.values():
        figs.update(int(n) for n in re.findall(r'\\statementfigure\{(\d+)\}', t))
    ov = set()
    for t in texts.values():
        ov.update(re.findall(r'\\overviewfigure\{([a-z0-9-]+)\}', t))
    for name in sorted(ov):
        if not os.path.exists(os.path.join(MONO, 'figures', f'{name}.pdf')):
            print(f'  overview figure without PDF (run figures.py): {name}')
    nopdf = [n for n in sorted(figs) if not os.path.exists(os.path.join(MONO, 'figures', f'{n}.pdf'))]
    nosvg = [n for n in sorted(figs) if not os.path.exists(os.path.join(MONO, '..', 'statements', 'images', f'{n:03d}.svg'))]
    print(f'figures: {len(figs)} used' + (f'; without PDF (run figures.py): {nopdf}' if nopdf else '') +
          (f'; WITHOUT SVG: {nosvg}' if nosvg else ''))
    sys.exit(1 if broken or bad or errors or nosvg else 0)


if __name__ == '__main__':
    main()
