#!/usr/bin/env python3
"""Expand the \\input lines of hexagon/master.tex into hexagon/arithmetic-rigidity.tex.

Handles \\input{file} (recursively) and the two conditional forms used in master.tex,
\\IfFileExists{f}{yes}{no}, by testing for the file now. Lines that are comments are
left alone. Usage: python3 tools/flatten.py [master.tex [output.tex]]
"""
import re, os, sys
HEX = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
src = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HEX, 'master.tex')
dst = sys.argv[2] if len(sys.argv) > 2 else os.path.join(HEX, 'arithmetic-rigidity.tex')
base = os.path.dirname(os.path.abspath(src))

def path(name):
    name = name.strip()
    return os.path.join(base, name if name.endswith('.tex') else name + '.tex')

def group(s, i):
    assert s[i] == '{'
    d = 0; j = i
    while True:
        if s[j] == '\\': j += 2; continue
        if s[j] == '{': d += 1
        elif s[j] == '}':
            d -= 1
            if d == 0: return s[i+1:j], j+1
        j += 1

def expand(text, depth=0):
    assert depth < 10
    out = []
    for line in text.split('\n'):
        if line.lstrip().startswith('%'):
            out.append(line); continue
        while True:
            m = re.search(r'\\IfFileExists\s*\{', line)
            if not m: break
            f, i = group(line, m.end() - 1); yes, i = group(line, i); no, i = group(line, i)
            line = line[:m.start()] + (yes if os.path.exists(path(f)) else no) + line[i:]
        def inp(m):
            p = path(m.group(1))
            body = open(p).read().rstrip('\n')
            return '%% ---- begin %s ----\n%s\n%% ---- end %s ----' % (os.path.basename(p), expand(body, depth + 1), os.path.basename(p))
        line = re.sub(r'\\input\s*\{([^{}]*)\}', inp, line)
        out.append(line)
    return '\n'.join(out)

res = expand(open(src).read())
assert not re.search(r'^[^%\n]*\\input\s*\{', res, re.M), 'an \\input survived'
open(dst, 'w').write(res)
print('wrote', dst, len(res), 'chars')
