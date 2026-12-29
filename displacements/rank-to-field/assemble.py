#!/usr/bin/env python3
"""Assemble rank-to-field.tex from the three notes in sources/ (text by ChatGPT "Astra").

The text of the notes is copied unchanged, except that
  * section numbers get the prefix of their part (A, B, C) and become link targets,
  * equation tags get the same prefix,
  * citations of one note by another ([7, Section 3], [10, (7)], [S]) become references inside this paper,
  * the passages listed in README.md are left out or replaced.
Run:  python3 assemble.py   (writes body-A.tex, body-B.tex, body-C.tex; rank-to-field.tex inputs them)
"""
import re, pathlib
here = pathlib.Path(__file__).parent
SEC = r'(Sections?|Secs?\.)([~\s]+)(\d+(?:(?:--|,\s*|,?\s+and\s+)\d+)*)'

def cut(name, a, b):
    s = (here / 'sources' / name).read_text()
    return s[s.index(a):s.index(b)]

def secnums(P, kind, nums):
    word = {'Secs.': 'Sections', 'Sec.': 'Section'}.get(kind, kind)
    nums = re.sub(r'\d+', lambda m: r'\hyperlink{sec%s%s}{%s.%s}' % (P, m.group(0), P, m.group(0)), nums)
    return word + '~' + nums

def eqs(P, text):
    return re.sub(r'\((\d+)\)', lambda m: r'\eqref{eq:%s%s}' % (P, m.group(1)), text)

def crossref(P, inner):
    """inner: what follows '[7' or '[10' inside the brackets (may be empty)."""
    inner = inner.strip().lstrip(',').strip()
    if not inner:
        return 'Part~' + P
    if inner == 'main theorem':
        return r'\hyperlink{thm%s}{Theorem~%s}' % (P, P)
    inner = re.sub(SEC, lambda m: secnums(P, m.group(1), m.group(3)), inner)
    return eqs(P, inner)

def convert(P, s, ntags, cross):
    hold = []
    def keep(x):
        hold.append(x); return '\x00%d\x00' % (len(hold) - 1)
    # citations of other notes of the series
    for key, Q in cross.items():
        s = re.sub(r'\[' + re.escape(key) + r'((?:,[^\]]*)?)\]', lambda m: keep(crossref(Q, m.group(1))), s)
    # outside references
    s = re.sub(r'\[(Y|I|Z|A)((?:,[^\]]*)?)\]',
               lambda m: keep(r'\cite%s{%s}' % ('[' + m.group(2).lstrip(', ') + ']' if m.group(2) else '', m.group(1))), s)
    # own sections, tags, equation references
    s = re.sub(r'\\head\{(\d+)\\quad ([^\n]*)\}\n', lambda m: '\\phead{%s}{%s}{%s}\n' % (P, m.group(1), m.group(2)), s)
    s = re.sub(SEC, lambda m: secnums(P, m.group(1), m.group(3)), s)
    s = re.sub(r'\\tag\{(\d+)\}', lambda m: r'\tag{%s.%s}\label{eq:%s%s}' % (P, m.group(1), P, m.group(1)), s)
    s = re.sub(r"(?<![A-Za-z0-9_^}'\\])\((\d+)\)", lambda m: (r'\eqref{eq:%s%s}' % (P, m.group(1))) if int(m.group(1)) <= ntags else m.group(0), s)
    s = s.replace('\\clearpage\n', '').replace('\\par\\bigskip\n', '')
    s = re.sub('\x00(\\d+)\x00', lambda m: hold[int(m.group(1))], s)
    return s

def swap(s, old, new):
    assert s.count(old) == 1, (s.count(old), old[:60])
    return s.replace(old, new)

# ---------- Part A: Fields from progressions of arbitrary rank, Sections 1-11 and the first paragraph of 12
A = cut('Arbitrary-rank.tex', '\\head{1\\quad', '\\lab{Energy}')
A = swap(A, '\\head{12\\quad Displacements and motions}\n', '\\head{12\\quad The original box}\n')
A = convert('A', A, 11, {})

# ---------- Part B: Independent generators in every rank, Sections 1-21
B = cut('Independent-generators.tex', '\\head{1\\quad', '\\head{22\\quad')
i = B.index('\\lab{Audit} Lemmas 1--2 of the question'); j = B.index('\\head{4\\quad')
B = B[:i] + B[j:]
i = B.index('\\lab{Sharp consequence, conditional}')
B = B[:i]
B = swap(B, 'Problem 7 and the balanced count', 'The balanced count')
B = swap(B, 'This proves Problem 7 since', 'This answers the question stated in the introduction, since')
B = swap(B, 'Completing the count and checking the note', 'Completing the count')
B = swap(B, ' The argument below generalizes the quartic sieve [Q] to every fixed degree.', '')
B = convert('B', B, 9, {'S': 'A'})

# ---------- Part C: Long relations and repeated rotations (expanded), Sections 1-22
C = cut('Long-relations-expanded.tex', '\\head{1\\quad', '\\head{23\\quad')
C = swap(C, '(Secs. 5, 8--9)', '([7, Secs. 5, 8--9])')
C = swap(C, '(Secs. 7, 10)', '([7, Secs. 7, 10])')
C = convert('C', C, 5, {'7': 'A', '10': 'B'})

# ---------- the author's own lists of points to check
src = (here / 'sources' / 'Arbitrary-rank.tex').read_text()
i = src.index('\\head{15\\quad'); i = src.index('\\begin{enumerate}', i); j = src.index('\\end{enumerate}', i) + len('\\end{enumerate}')
KA = convert('A', src[i:j], 11, {})
src = (here / 'sources' / 'Independent-generators.tex').read_text()
i = src.index('\\lab{Checks for review}') + len('\\lab{Checks for review}'); j = src.index('The finite examples accompanying', i)
KB = convert('B', src[i:j].strip(), 9, {'S': 'A'})
src = (here / 'sources' / 'Long-relations-expanded.tex').read_text()
i = src.index('\\head{26\\quad'); i = src.index('\n', i) + 1; j = src.index('\\lab{References}', i)
KC = convert('C', src[i:j].replace('\\lab{Priority checks}\n', ''), 5, {'7': 'A', '10': 'B'})
(here / 'checks.tex').write_text('\\paragraph{Part A.}\n' + KA + '\n\n\\paragraph{Part B.}\n' + KB + '\n\n\\paragraph{Part C.}\n' + KC + '\n')

for P, s in (('A', A), ('B', B), ('C', C)):
    assert '\x00' not in s
    (here / ('body-%s.tex' % P)).write_text(s)
    left = sorted(set(re.findall(r'\[[A-Za-z0-9]{1,3}[\],]', s)))
    print(P, len(s), 'bracket cites left:', left)
