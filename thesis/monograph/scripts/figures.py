"""Convert the statement images used by the monograph to PDF (standard library and headless Chrome).

Every \\statementfigure{NNN}{...}{...} in chapters/*.tex and appendices/*.tex needs figures/NNN.pdf, made from
thesis/statements/images/NNN.svg. A PDF is (re)made when it is missing or older than its SVG.

Usage: python3 thesis/monograph/scripts/figures.py [--all]   (--all: every statement image, not only the used ones)
"""
import glob, os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
MONO = os.path.dirname(HERE)
IMAGES = os.path.join(MONO, '..', 'statements', 'images')
OUT = os.path.join(MONO, 'figures')
CHROME = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
W, H = 760, 460   # the size of every statement image (draw.py)


def used():
    nums = set()
    for f in glob.glob(os.path.join(MONO, 'chapters', '*.tex')) + glob.glob(os.path.join(MONO, 'appendices', '*.tex')):
        for line in open(f):
            if line.lstrip().startswith('%'):
                continue
            nums.update(int(n) for n in re.findall(r'\\statementfigure\{(\d+)\}', line))
    return sorted(nums)


def convert(n):
    svg = os.path.abspath(os.path.join(IMAGES, f'{n:03d}.svg'))
    pdf = os.path.join(OUT, f'{n}.pdf')
    if os.path.exists(pdf) and os.path.getmtime(pdf) >= os.path.getmtime(svg):
        return False
    with tempfile.TemporaryDirectory() as tmp:
        html = os.path.join(tmp, 'page.html')
        with open(html, 'w') as fh:
            fh.write(f'<!doctype html><html><head><style>@page{{size:{W}px {H}px;margin:0}}'
                     f'html,body{{margin:0;padding:0}}img{{display:block;width:{W}px;height:{H}px}}</style></head>'
                     f'<body><img src="file://{svg}"></body></html>')
        subprocess.run([CHROME, '--headless=new', '--disable-gpu', '--no-pdf-header-footer',
                        '--allow-file-access-from-files', f'--user-data-dir={tmp}/profile',
                        f'--print-to-pdf={pdf}', f'file://{html}'],
                       check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    return True


def main():
    os.makedirs(OUT, exist_ok=True)
    nums = sorted(int(os.path.basename(f)[:3]) for f in glob.glob(os.path.join(IMAGES, '*.svg'))) \
        if '--all' in sys.argv else used()
    made = [n for n in nums if convert(n)]
    print(f'{len(nums)} figures used; {len(made)} converted: {made}')


if __name__ == '__main__':
    main()
