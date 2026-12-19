#!/usr/bin/env python3
"""Assemble journal/W-phase21-merge.md from the reports of merge.py and verify.py."""
import os, json, re
HERE = os.path.dirname(os.path.abspath(__file__)); HEX = os.path.dirname(HERE)
JOURNAL = os.path.join(os.path.dirname(HEX), 'journal', 'W-phase21-merge.md')
rd = lambda f: open(os.path.join(HERE, f)).read()
need = json.load(open(os.path.join(HERE, 'qr-needed.json')))
rep = rd('merge-report.txt')
head = rd('journal-head.md')
out = [head.rstrip('\n'), '']
out.append('## 6. Labels of Part I that Parts II to IV reference\n')
out.append('Part I must define each of these (the label of `paper/quadratic-rigidity.tex` with the prefix `qr:`,')
out.append('and `\\label{part:I}` on its `\\part`). Locations are lines of the generated files.\n')
for k in sorted(need):
    out.append('- `%s`: %s' % (k, '; '.join(need[k])))
out.append('')
out.append('## 7. Report of tools/merge.py (without the list of leftover candidates)\n\n```')
out.append('\n'.join(l for l in rep.split('\n') if not l.startswith('LEFT') and not l.startswith('qr:') and not l.startswith('part:I')))
out.append('```\n')
out.append('Leftover candidates that the script prints for a human look (literal numbers, process words). All were')
out.append('read; those that remain are citations of outside works by number, numerical constants in parentheses,')
out.append('names of code folders such as `R/phase9/`, and the neutral remarks on sources:\n\n```')
out.append('\n'.join(l for l in rep.split('\n') if l.startswith('LEFT') and 'equation number' not in l))
out.append('```\n')
out.append('## 8. Report of tools/verify.py\n\n```\n' + rd('verify-report.txt').rstrip('\n') + '\n```\n')
out.append('## 9. Every hand edit, with before and after\n')
out.append('The texts are those of the source files (before label prefixing and citation resolution). `\\XREF{..}` in a')
out.append('new text is a reference to a label of another part and becomes `\\ref{..}`; `\\cite[..]{QR}` and the like in a')
out.append('new text are resolved by the script like the citations of the source.\n')
for p in ('ds', 'cm', 'nc'):
    out.append(rd('edit-log-%s.md' % p).replace('\n# ', '\n### ').replace('# Hand edits', '### Hand edits', 1).replace('\n## ', '\n#### '))
    out.append('#### Opening paragraph of the part (tools/opening-%s.tex), written from the abstract\n\n```latex\n%s\n```\n' % (p, rd('opening-%s.tex' % p).rstrip('\n')))
if os.path.exists(os.path.join(HERE, 'journal-revision.md')):
    out.append(rd('journal-revision.md').rstrip('\n'))
open(JOURNAL, 'w').write('\n'.join(out) + '\n')
print('wrote', JOURNAL, sum(len(x) for x in out))
