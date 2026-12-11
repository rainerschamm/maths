"""Add (or refresh) the column "Image" with a small copy of thesis/statements/images/NNN.svg in every table of the
statement index thesis/statements/README.md. Idempotent. Standard library only.

Usage: python3 thesis/scripts/statement_images/index_column.py
"""
import os, re

HERE = os.path.dirname(os.path.abspath(__file__))
INDEX = os.path.join(HERE, '..', '..', 'statements', 'README.md')
IMAGES = os.path.join(HERE, '..', '..', 'statements', 'images')
WIDTH = 190


def cell(n):
    return f'<a href="images/{n:03d}.svg"><img src="images/{n:03d}.svg" width="{WIDTH}" alt="image for statement {n}"></a>'


def main():
    lines = open(INDEX).read().split('\n')
    out, missing = [], []
    for l in lines:
        if l.startswith('| No. |'):
            if not l.rstrip().endswith('| Image |'):
                l = l.rstrip() + ' Image |'
        elif re.match(r'^\|(---\|)+$', l.replace(' ', '')) and out and out[-1].startswith('| No. |'):
            if l.count('|') < out[-1].count('|'):
                l = l.rstrip() + '---|'
        else:
            m = re.match(r'^\| (\d+) \|', l)
            if m:
                n = int(m.group(1))
                l = re.sub(r' <a href="images/\d{3}\.svg">.*?</a> \|$', '', l.rstrip())
                if not l.endswith('|'):
                    l += ' |'
                l = l + ' ' + cell(n) + ' |'
                if not os.path.exists(os.path.join(IMAGES, f'{n:03d}.svg')):
                    missing.append(n)
        out.append(l)
    open(INDEX, 'w').write('\n'.join(out))
    print('index updated;', 'missing images: %s' % missing if missing else 'every row has an image')


if __name__ == '__main__':
    main()
