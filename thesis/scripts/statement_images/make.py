"""Write thesis/statements/images/NNN.svg for every statement from the specs in specs_*.py (standard library only).

Usage: python3 thesis/scripts/statement_images/make.py [N ...]   (all statements, or only the given numbers)
       python3 thesis/scripts/statement_images/make.py --check     (report statements without a spec)
"""
import glob, importlib, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from draw import render

STATEMENTS = os.path.join(HERE, '..', '..', 'statements')
OUT = os.path.join(STATEMENTS, 'images')


def specs():
    out = {}
    for f in sorted(glob.glob(os.path.join(HERE, 'specs_*.py'))):
        mod = importlib.import_module(os.path.basename(f)[:-3])
        for n, s in mod.SPECS.items():
            if n in out:
                raise SystemExit(f'statement {n} has two specs')
            out[n] = s
    return out


def numbers():
    return sorted(int(os.path.basename(f)[:3]) for f in glob.glob(os.path.join(STATEMENTS, '[0-9][0-9][0-9]-*.md')))


def main():
    S = specs()
    if '--check' in sys.argv:
        missing = [n for n in numbers() if n not in S]
        print(f'{len(S)} specs, {len(missing)} statements without one: {missing}')
        return
    os.makedirs(OUT, exist_ok=True)
    want = [int(a) for a in sys.argv[1:]] or sorted(S)
    for n in want:
        with open(os.path.join(OUT, f'{n:03d}.svg'), 'w') as fh:
            fh.write(render(n, S[n]))
    print(f'wrote {len(want)} images to {os.path.relpath(OUT)}')


if __name__ == '__main__':
    main()
