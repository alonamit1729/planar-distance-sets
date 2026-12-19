#!/usr/bin/env python3
"""Build hexagon/part2.tex, part3.tex, part4.tex from paper/dense-subsets*.tex.

Run from anywhere:  python3 hexagon/tools/merge.py
Needs the scratch compilation of the four source papers in /tmp/merge/<name>/ (see
tools/compile_sources.sh) for the number -> label maps.

Order of the transformations, for each part:
  1. take the body (after \\tableofcontents, before the bibliography);
  2. apply the hand edits of tools/edits-<p>.txt (each must match exactly once);
  3. delete \\status{...} (balanced braces), the markers \\tbc and \\mem, \\appendix;
  4. rename macros that conflict between the papers;
  5. prefix every label and reference key;
  6. turn citations of the companion papers into internal references;
  7. resolve \\XREF{..}, \\XEQREF{..} (references to other parts written in hand edits);
  8. unify bibliography keys; write the part with \\part and its opening paragraph.
It writes a report to tools/merge-report.txt and the edit log to tools/edit-log-<p>.md.
"""
import re, os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import auxmap

HERE = os.path.dirname(os.path.abspath(__file__))
HEX = os.path.dirname(HERE)
PAPER = os.path.join(os.path.dirname(HEX), 'paper')

PARTS = {
    'ds': dict(src='dense-subsets.tex', out='part2.tex', key='DS', part='part:II',
               title=r'Dense subsets of the square and triangular lattices'),
    'cm': dict(src='dense-subsets-cm.tex', out='part3.tex', key='DSCM', part='part:III',
               title=r'Dense subsets of model sets in CM fields'),
    'nc': dict(src='dense-subsets-nc.tex', out='part4.tex', key='DSNC', part='part:IV',
               title=r'Dense subsets of model sets in number fields that are not CM'),
}
# macro renames per part (conflicting definitions between the source preambles)
RENAMES = {'ds': {}, 'cm': {}, 'nc': {r'\E': r'\ncE'}}
# bibliography keys: source key -> unified key (keys of paper/quadratic-rigidity.tex win)
BIBKEYS = {'odoni-module': 'odoni2', 'odoni-relative': 'odoni3'}
COMPANION = {'QR': 'QR', 'doc2': 'QR', 'DS': 'DS', 'DSCM': 'DSCM', 'DSNC': 'DSNC'}
REFCMDS = r'(?:label|ref|eqref|pageref|autoref|nameref|cref|Cref|crefrange|Crefrange)'

report = []
def rep(*a):
    report.append(' '.join(str(x) for x in a))

# ---------------------------------------------------------------- helpers
def match_brace(s, i):
    """s[i] == '{'; return index of the matching '}'."""
    d = 0
    while True:
        c = s[i]
        if c == '\\': i += 2; continue
        if c == '{': d += 1
        elif c == '}':
            d -= 1
            if d == 0: return i
        i += 1

def strip_macro_with_arg(s, name):
    """delete \\name{...} with balanced braces, and one preceding space or '~'."""
    out = []; i = 0; n = 0
    pat = re.compile(r'[ ~]?\\' + name + r'\s*\{')
    while True:
        m = pat.search(s, i)
        if not m: out.append(s[i:]); break
        out.append(s[i:m.start()])
        j = match_brace(s, m.end() - 1)
        i = j + 1; n += 1
    return ''.join(out), n

def body_of(src):
    s = open(os.path.join(PAPER, src)).read()
    a = s.index('\\tableofcontents') + len('\\tableofcontents')
    b = s.index('\\begin{thebibliography}')
    return s[a:b].strip('\n') + '\n', s

# ---------------------------------------------------------------- hand edits
def load_edits(p):
    path = os.path.join(HERE, 'edits-%s.txt' % p)
    if not os.path.exists(path): return []
    txt = open(path).read()
    eds = []
    for m in re.finditer(r'^### (.*?)\n<<<<<<<\n(.*?)\n=======\n(.*?)\n?>>>>>>>$', txt, re.S | re.M):
        eds.append((m.group(1).strip(), m.group(2), m.group(3)))
    nblocks = len(re.findall(r'^<<<<<<<$', txt, re.M))
    assert nblocks == len(eds), '%s: %d blocks, %d parsed' % (path, nblocks, len(eds))
    return eds

def edit_regex(old):
    parts = re.split(r'\n?\[\.\.\.\]\n?', old)
    return re.compile('.*?'.join(re.escape(x) for x in parts), re.S)

def apply_edits(p, s):
    log = []
    spans = []
    for k, (note, old, new) in enumerate(load_edits(p), 1):
        rx = edit_regex(old)
        ms = list(rx.finditer(s))
        if len(ms) != 1:
            raise SystemExit('edit %s #%d (%s): %d matches for\n%s' % (p, k, note, len(ms), old[:300]))
        m = ms[0]
        log.append((k, note, m.group(0), new))
        s = s[:m.start()] + '\x01' + new + '\x02' + s[m.end():]
    return s, log

# ---------------------------------------------------------------- labels
def prefix_labels(s, pfx):
    def f(m):
        keys = ','.join(pfx + k.strip() for k in m.group(2).split(','))
        return '\\' + m.group(1) + '{' + keys + '}'
    s, n = re.subn(r'\\(' + REFCMDS + r')\s*\{([^{}]*)\}', f, s)
    s, n2 = re.subn(r'\\hyperref\[([^\]]*)\]', lambda m: '\\hyperref[' + pfx + m.group(1) + ']', s)
    return s, n + n2

# ---------------------------------------------------------------- companion citations
MAPS = {k: auxmap.load(k) for k in auxmap.PAPERS}
KINDS = r'(?:Theorems?|Lemmas?|Propositions?|Corollar(?:y|ies)|Definitions?|Remarks?|Inputs?|Statements?|Examples?|Conjectures?)'
PAREN_AFTER = {'field', '$R$', '$c_K$', 'theorem', 'Lemma~G', 'sieve', 'lemmas', 'facts', 'inequality',
               'lattices}', 'dichotomy}', 'norms'}
unresolved = []
# labels added by hand edits (the source has no label there)
EXTRA = {('DSCM', 'sec', '7.2'): ['sub:compact']}
needed = {}   # label -> list of descriptions (for qr:)

def lookup(key, kind, num, where):
    m = MAPS[key].get(kind, {})
    labs = m.get(num) or EXTRA.get((key, kind, num))
    if not labs:
        unresolved.append('%s: no label for %s %s of [%s]' % (where, kind, num, key))
        return None
    lab = auxmap.PREFIX[key] + labs[0]
    if key == 'QR':
        needed.setdefault(lab, set()).add('%s %s (%s)' % (kind, num, where))
    return lab

def resolve_locator(loc, key, where):
    """'Theorems~7.1 and 7.2' -> 'Theorems~\\ref{qr:thm:A} and \\ref{qr:thm:B}' etc."""
    out = []; pos = 0; mode = None
    tok = re.compile(r'(?P<kind>' + KINDS + r')|(?P<sec>Sections?)|(?P<eq>\((\d+\.\d+)\))|(?P<num>\d+(?:\.\d+)*)'
                     r'|(?P<other>Steps?|cases?|items?|Ch\.|Chapters?|parts?)')
    for m in tok.finditer(loc):
        out.append(loc[pos:m.start()]); pos = m.end()
        if m.group('kind'): mode = 'thm'; out.append(m.group(0))
        elif m.group('sec'): mode = 'sec'; out.append(m.group(0))
        elif m.group('other'): mode = None; out.append(m.group(0))
        elif m.group('eq'):
            lab = lookup(key, 'eq', m.group(4), where)
            out.append('\\eqref{%s}' % lab if lab else m.group(0))
        else:
            num = m.group('num')
            if mode in ('thm', 'sec') and (mode == 'sec' or '.' in num):
                lab = lookup(key, mode, num, where)
                out.append('\\ref{%s}' % lab if lab else num)
            else:
                out.append(num)
    out.append(loc[pos:])
    return ''.join(out)

def resolve_cites(s, p):
    own = PARTS[p]['key']
    n = [0, 0, 0]
    def f(m):
        loc, keys = m.group(1), [k.strip() for k in m.group(2).split(',')]
        comp = [k for k in keys if k in COMPANION]
        if not comp:
            keys2 = [BIBKEYS.get(k, k) for k in keys]
            return '\\cite' + ('[' + loc + ']' if loc is not None else '') + '{' + ','.join(keys2) + '}'
        line = s.count('\n', 0, m.start()) + 1
        where = '%s line~%d' % (PARTS[p]['out'], line)
        if len(keys) != len(comp):
            unresolved.append('%s: mixed citation %s' % (where, m.group(0)))
            return m.group(0)
        if loc is None:
            n[0] += 1
            names = ['Part~\\ref{%s}' % auxmap.PART[COMPANION[k]] for k in keys]
            if COMPANION[keys[0]] == 'QR' and len(keys) == 1:
                needed.setdefault('part:I', set()).add('whole part (%s)' % where)
            return ' and '.join(names) if len(names) <= 2 else ', '.join(names)
        if len(keys) != 1:
            unresolved.append('%s: locator with several keys %s' % (where, m.group(0)))
            return m.group(0)
        n[1] += 1
        r = resolve_locator(loc.replace('\n', ' '), COMPANION[keys[0]], where)
        # a citation used as a parenthesis after a noun ("the block sieve [DSCM, Lemmas ...]")
        # becomes a parenthesis; after a preposition or verb it is read in line
        w = re.search(r'(\S+)\s*$', s[max(0, m.start() - 40):m.start()].replace('\x01', '').replace('\x02', ''))
        if w and w.group(1) in PAREN_AFTER:
            n[2] += 1
            return '(' + r + ')'
        return r
    s = re.sub(r'\\cite\s*(?:\[([^\]]*)\])?\s*\{([^{}]*)\}', f, s)
    return s, n

def resolve_xrefs(s, p):
    def f(m):
        cmd = {'XREF': 'ref', 'XEQREF': 'eqref'}[m.group(1)]
        lab = m.group(2)
        if lab.startswith('qr:') or lab == 'part:I':
            needed.setdefault(lab, set()).add('hand edit in %s' % PARTS[p]['out'])
        return '\\%s{%s}' % (cmd, lab)
    return re.sub(r'\\(XREF|XEQREF)\{([^{}]*)\}', f, s)

# ---------------------------------------------------------------- main
def build(p):
    cfg = PARTS[p]; pfx = p + ':'
    body, full = body_of(cfg['src'])
    rep('==', p, cfg['src'], 'body chars', len(body))
    body, log = apply_edits(p, body)
    rep('hand edits:', len(log))
    body, n = strip_macro_with_arg(body, 'status'); rep('\\status blocks removed:', n)
    for mk in ('tbc', 'mem'):
        body, n = re.subn(r'[ ~]?\\' + mk + r'(?:\{\})?(?![A-Za-z])', '', body); rep('\\%s removed:' % mk, n)
    body, n = re.subn(r'^\\appendix[ \t]*\n', '', body, flags=re.M); rep('\\appendix removed:', n)
    body, n = re.subn(r'Appendix~\\ref', r'Section~\\ref', body); rep('Appendix~\\ref -> Section~\\ref:', n)
    for a, b in RENAMES[p].items():
        body, n = re.subn(re.escape(a) + r'(?![A-Za-z])', lambda m: b, body); rep('rename', a, '->', b, n)
    body, n = prefix_labels(body, pfx); rep('label/ref keys prefixed:', n)
    body, n = resolve_cites(body, p); rep('companion citations: whole paper %d, with locator %d (of these %d put in parentheses)' % tuple(n))
    body = resolve_xrefs(body, p)
    body = body.replace('\x01', '').replace('\x02', '')
    opening = open(os.path.join(HERE, 'opening-%s.tex' % p)).read().strip() if os.path.exists(os.path.join(HERE, 'opening-%s.tex' % p)) else ''
    opening = resolve_xrefs(opening, p)
    head = ('%% Generated by tools/merge.py from paper/%s. Do not edit by hand:\n'
            '%% change tools/edits-%s.txt or tools/opening-%s.tex and rerun.\n'
            '\\part{%s}\\label{%s}\n\n%s\n\n' % (cfg['src'], p, p, cfg['title'], cfg['part'], opening))
    out = head + body
    # leftovers
    for rx, what in [(r'\\cite\s*(?:\[[^\]]*\])?\s*\{[^{}]*\b(?:QR|DS|DSCM|DSNC|doc2)\b[^{}]*\}', 'companion cite left'),
                     (r'\\(?:status|tbc|mem|gapbox|placeholder|Srev|Snrev|Scond|Scomp|Sheur|Sconj|Squoted|src)\b', 'bookkeeping macro left'),
                     (KINDS + r'[~ ]\d+\.\d+', 'literal statement number'),
                     (r'Sections?[~ ]\d+', 'literal section number'),
                     (r'\(\d+\.\d+\)', 'literal equation number?'),
                     (r'(?i)\b(?:audit\w*|referee\w*|phase[~ ]?\d+|journal/|campaign|working notes|sitting|AI agent\w*|companion|this paper|present paper|the notes|draft\w*|reviewer|from memory|not read)\b', 'process word')]:
        for m in re.finditer(rx, out):
            line = out.count('\n', 0, m.start()) + 1
            ctx = out[max(0, m.start() - 40):m.end() + 40].replace('\n', ' ')
            rep('LEFT [%s] %s:%d: ...%s...' % (what, cfg['out'], line, ctx))
    open(os.path.join(HEX, cfg['out']), 'w').write(out)
    with open(os.path.join(HERE, 'edit-log-%s.md' % p), 'w') as f:
        f.write('# Hand edits applied to paper/%s (source text before label prefixing)\n\n' % cfg['src'])
        for k, note, old, new in log:
            f.write('## %s-%d. %s\n\nBefore:\n\n```latex\n%s\n```\n\nAfter:\n\n```latex\n%s\n```\n\n' % (p, k, note, old, new if new else '(deleted)'))
    return out

def main():
    which = sys.argv[1:] or list(PARTS)
    for p in which:
        build(p)
    rep('== unresolved'); [rep(u) for u in unresolved]
    rep('== qr labels needed')
    for k in sorted(needed): rep(k, '<-', '; '.join(sorted(needed[k]))[:300])
    json.dump({k: sorted(v) for k, v in needed.items()}, open(os.path.join(HERE, 'qr-needed.json'), 'w'), indent=1)
    open(os.path.join(HERE, 'merge-report.txt'), 'w').write('\n'.join(report) + '\n')
    print('\n'.join(l for l in report if not l.startswith('LEFT')))
    print('LEFT lines:', sum(1 for l in report if l.startswith('LEFT')))

if __name__ == '__main__':
    main()
