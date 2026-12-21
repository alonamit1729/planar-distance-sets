"""Flatten Paper 3 for Hexagon: inline the \\input files and the bibliography, and replace the
cross-paper references (\\Pone, \\Ptwo, \\ref*{P1:...}, \\ref*{P2:...}) by the numbers of the posted
companion papers, read from paper/companions/*.aux. Writes hexagon/arithmetic-rigidity.tex."""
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
os.makedirs(os.path.join(v3, 'hexagon'), exist_ok=True)
open(os.path.join(v3, 'hexagon', 'arithmetic-rigidity.tex'), 'w').write(s)
print('wrote hexagon/arithmetic-rigidity.tex', len(s.splitlines()), 'lines')
