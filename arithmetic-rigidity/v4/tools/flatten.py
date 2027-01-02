"""Flatten version 4 for Hexagon: inline the \\input files and the bibliography, and replace the
cross-paper references (\\Pone, \\Ptwo, \\ref*{P1:...}, \\ref*{P2:...}) by the numbers of the posted
companion papers, read from paper/companions/*.aux. Writes hexagon/arithmetic-rigidity.tex.

Two changes that do not alter the PDF: the date loses its "draft of", and in the bibliography,
which Hexagon's References tab shows as written, \\Z becomes \\mathbb{Z}, -- becomes an en dash and
``...'' become curly quotes. The script stops if a bibliography entry contains a macro that the
References tab cannot show (\\cite, \\ref, \\gfile, \\gdir, \\href, \\texttt): write such an entry
with plain text and a plain \\url in paper/extra-bib.tex."""
import re, os
v3 = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
pp = os.path.join(v3, 'paper')
def labels(f):
    out = {}
    for line in open(os.path.join(pp, 'companions', f)):
        m = re.match(r'\\newlabel\{([^}]*)\}\{\{([^}]*)\}', line)
        if m: out[m.group(1)] = m.group(2)
    return out
L = {'P1': labels('norms-in-number-fields-v1.aux'), 'P2': labels('lattice-circles-v1.aux')}
def inline(name):
    s = open(os.path.join(pp, name + '.tex')).read()
    return re.sub(r'(?m)^\\input\{([^}]*)\}', lambda m: inline(m.group(1)).rstrip('\n'), s)
s = inline('arithmetic-rigidity')
s = re.sub(r'(?m)^\\usepackage\{xr-hyper\}\n', '', s)
s = re.sub(r'(?m)^\\externaldocument\[P[12]:\]\{[^}]*\}\n', '', s)
s = re.sub(r'(?m)^\\newcommand\{\\P(one|two)\}.*\n', '', s)
s = re.sub(r'(?m)^%.*\\P(one|two).*\n', '', s)
def num(p, lab):
    if lab not in L[p]: raise SystemExit('unknown label %s:%s' % (p, lab))
    return L[p][lab]
s = re.sub(r'\\Pone(?:\[([^\]]*)\])?\{([^}]*)\}',
           lambda m: '\\cite[%s~%s]{norms}' % (m.group(1) or 'Theorem', num('P1', m.group(2))), s)
s = re.sub(r'\\Ptwo(?:\[([^\]]*)\])?\{([^}]*)\}',
           lambda m: '\\cite[%s~%s]{circles}' % (m.group(1) or 'Theorem', num('P2', m.group(2))), s)
s = re.sub(r'\\ref\*\{(P[12]):([^}]*)\}', lambda m: num(m.group(1), m.group(2)), s)
assert 'P1:' not in s and 'P2:' not in s, 'unresolved cross-paper reference'
s, n = re.subn(r'(?m)^(\\date\{Version \d+, )draft of ', r'\1', s)
assert n == 1, 'date line not found'
i, j = s.index('\\begin{thebibliography}'), s.index('\\end{thebibliography}')
bib = s[i:j]
bad = sorted(set(re.findall(r'\\(?:cite|ref|eqref|gfile|gdir|href|texttt)\b', bib)))
if bad: raise SystemExit('bibliography uses %s; write those entries in plain text' % ', '.join(bad))
bib = re.sub(r'\\Z\b', r'\\mathbb{Z}', bib)
bib = bib.replace('--', '\u2013')
bib = re.sub(r"``(.*?)''", '\u201c\\1\u201d', bib, flags=re.S)
s = s[:i] + bib + s[j:]
os.makedirs(os.path.join(v3, 'hexagon'), exist_ok=True)
open(os.path.join(v3, 'hexagon', 'arithmetic-rigidity.tex'), 'w').write(s)
print('wrote hexagon/arithmetic-rigidity.tex', len(s.splitlines()), 'lines')
