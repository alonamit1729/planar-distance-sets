"""Parse the .aux files of the scratch-compiled source papers into number -> label maps."""
import re, os
SCRATCH = '/tmp/merge'
PAPERS = {'QR': 'quadratic-rigidity', 'DS': 'dense-subsets', 'DSCM': 'dense-subsets-cm', 'DSNC': 'dense-subsets-nc'}
PREFIX = {'QR': 'qr:', 'DS': 'ds:', 'DSCM': 'cm:', 'DSNC': 'nc:'}
PART = {'QR': 'part:I', 'DS': 'part:II', 'DSCM': 'part:III', 'DSNC': 'part:IV'}

def brace_args(s, i, n):
    out = []
    for _ in range(n):
        assert s[i] == '{', s[i:i+30]
        d = 0; j = i
        while True:
            if s[j] == '{': d += 1
            elif s[j] == '}':
                d -= 1
                if d == 0: break
            j += 1
        out.append(s[i+1:j]); i = j+1
    return out

def load(key):
    """returns dict kind -> {number: [labels]} ; kind in thm, eq, sec, item, other"""
    path = os.path.join(SCRATCH, PAPERS[key], PAPERS[key] + '.aux')
    m = {}
    for line in open(path, encoding='latin-1'):
        if not line.startswith('\\newlabel{'): continue
        lab, rest = brace_args(line, len('\\newlabel'), 2)
        if lab.endswith('@cref'): continue
        f = brace_args(rest, 0, 5)
        num, anchor = f[0], f[3]
        a = anchor.split('.')[0]
        kind = {'theorem': 'thm', 'equation': 'eq', 'section': 'sec', 'subsection': 'sec',
                'subsubsection': 'sec', 'appendix': 'sec', 'Item': 'item', 'table': 'table'}.get(a, a)
        m.setdefault(kind, {}).setdefault(num, []).append(lab)
    return m

if __name__ == '__main__':
    import sys, json
    for k in PAPERS:
        m = load(k)
        print(k, {kk: len(v) for kk, v in m.items()})
        if len(sys.argv) > 1 and sys.argv[1] == k:
            print(json.dumps(m, indent=1))
