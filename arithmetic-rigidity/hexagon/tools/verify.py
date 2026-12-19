#!/usr/bin/env python3
"""Check that part2/3/4.tex differ from the sources only by the mechanical rules of
merge.py and by the hand edits of tools/edits-<p>.txt.

Test 1 (lines): the source body is transformed with the mechanical rules only (no hand
edits) and compared with the generated part by difflib. Every differing hunk must
touch the text of a hand edit (its old text or its new text).
Test 2 (mathematics): every piece of mathematics in the generated part ($...$, \\[...\\],
equation/align/gather environments), after removing the label prefix and undoing the macro
renames, must occur verbatim in the source paper; the exceptions (mathematics inside the
new text of a hand edit that is not verbatim in the source) are listed.
Writes tools/verify-report.txt and exits with status 1 if a hunk is not explained.
"""
import re, os, sys, difflib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import merge

MATH = re.compile(r'\\begin\{(equation\*?|align\*?|gather\*?|multline\*?)\}.*?\\end\{\1\}|\\\[.*?\\\]|(?<!\\)\$(?:\\.|[^$\\])*\$', re.S)

def mech(p, body):
    """the mechanical part of merge.build, without hand edits"""
    body, _ = merge.strip_macro_with_arg(body, 'status')
    for mk in ('tbc', 'mem'):
        body = re.sub(r'[ ~]?\\' + mk + r'(?:\{\})?(?![A-Za-z])', '', body)
    body = re.sub(r'^\\appendix[ \t]*\n', '', body, flags=re.M)
    body = re.sub(r'Appendix~\\ref', r'Section~\\ref', body)
    for a, b in merge.RENAMES[p].items():
        body = re.sub(re.escape(a) + r'(?![A-Za-z])', lambda m: b, body)
    body, _ = merge.prefix_labels(body, p + ':')
    body, _ = merge.resolve_cites(body, p)
    body = merge.resolve_xrefs(body, p)
    return body

def norm_math(p, s):
    s = re.sub(r'\\(' + merge.REFCMDS + r')\{([^{}]*)\}',
               lambda m: '\\%s{%s}' % (m.group(1), ','.join(k[len(p)+1:] if k.startswith(p + ':') else k for k in m.group(2).split(','))), s)
    for a, b in merge.RENAMES[p].items():
        s = s.replace(b, a)
    return re.sub(r'\s+', ' ', s).strip()

out = []; bad = 0
for p, cfg in merge.PARTS.items():
    body, full = merge.body_of(cfg['src'])
    merge.unresolved.clear()
    edits = merge.load_edits(p)
    base = mech(p, body)
    part = open(os.path.join(merge.HEX, cfg['out'])).read()
    gen = part[part.index('\\section'):] if True else part
    # the generated part starts with header + opening paragraph; the body starts at the
    # first \section of the source
    base_b = base[base.index('\\section'):]
    A = base_b.split('\n'); B = gen.split('\n')
    sm = difflib.SequenceMatcher(None, A, B, autojunk=False)
    hunks = [op for op in sm.get_opcodes() if op[0] != 'equal']
    ed_new = []; spans = []
    off = base.index('\\section')
    for note, old, new in edits:
        m = merge.edit_regex(old).search(body)
        o = mech(p, m.group(0))
        k = base.find(o)
        assert k >= 0 and base.find(o, k + 1) < 0, 'edit text not located uniquely: ' + note
        l1 = base.count('\n', off, k); l2 = base.count('\n', off, k + len(o))
        spans.append((l1, l2)); ed_new.append(mech(p, new))
    def ws(s): return re.sub(r'\s+', ' ', s).strip()
    used = set(); unexplained = []
    for tag, i1, i2, j1, j2 in hunks:
        hits = [k for k, (l1, l2) in enumerate(spans) if i1 <= l2 + 1 and i2 >= l1]
        if hits: used.update(hits)
        else: unexplained.append((i1, i2, j1, j2, A[i1:i2][:3], B[j1:j2][:3]))
    out.append('== %s: %d source lines, %d generated lines, %d differing hunks, %d hand edits, %d edits seen in the diff, %d hunks not explained'
               % (cfg['out'], len(A), len(B), len(hunks), len(edits), len(used), len(unexplained)))
    for u in unexplained:
        bad += 1; out.append('   NOT EXPLAINED: source lines %d-%d, generated lines %d-%d: %r -> %r' % u)
    missing = [k + 1 for k in range(len(edits)) if k not in used]
    if missing: out.append('   edits not seen as a hunk of their own (no line-level difference): %s' % missing)
    # mathematics
    abstract = full[full.index('\\begin{abstract}'):full.index('\\end{abstract}')]
    src_math = {norm_math(p, m.group(0)) for m in MATH.finditer(body)}
    abs_math = {norm_math(p, m.group(0)) for m in MATH.finditer(abstract)}
    # the source may break a formula differently only inside edits; collect exceptions
    exc = []
    opening = part[:part.index('\\section')]
    for m in MATH.finditer(gen):
        t = norm_math(p, m.group(0))
        if t not in src_math:
            exc.append(t)
    out.append('   mathematics: %d pieces in the generated body, %d not verbatim in the source' % (len(MATH.findall(gen)), len(exc)))
    newtxt = ws(' '.join(norm_math(p, x) for x in ed_new))
    for t in exc:
        inedit = ws(t) in newtxt
        if not inedit: bad += 1
        out.append('     %s %s' % ('(in the new text of a hand edit)' if inedit else 'NOT EXPLAINED', t[:160]))
    exo = [norm_math(p, m.group(0)) for m in MATH.finditer(opening) if norm_math(p, m.group(0)) not in abs_math]
    out.append('   opening paragraph: %d pieces of mathematics, %d not verbatim in the source (abstract)%s'
               % (len(MATH.findall(opening)), len(exo), ''.join('\n     ' + t[:160] for t in exo)))
open(os.path.join(merge.HERE, 'verify-report.txt'), 'w').write('\n'.join(out) + '\n')
print('\n'.join(out))
sys.exit(1 if bad else 0)
