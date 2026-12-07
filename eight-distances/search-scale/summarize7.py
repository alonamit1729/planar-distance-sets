"""Seven-point estimates from the per-parent lines printed by sample7b.py (or its JSON output),
with a bootstrap over parents.  usage: python3 summarize7.py KEPT6 FILE [FILE ...]
Each line: index (ext, tested, pass6, real7, t_enum, t_test).
Estimates: candidates7 = KEPT6 * mean(ext * pass6/tested) / 7, real7 = KEPT6 * mean(ext * real7/tested) / 7."""
import sys, ast, random, statistics as st
k6 = float(sys.argv[1]); rows = []
for fn in sys.argv[2:]:
    for line in open(fn):
        line = line.strip()
        if line[:1].isdigit() and '(' in line:
            rows.append(ast.literal_eval(line.split(' ', 1)[1]))
c = [e * p / t for e, t, p, r, *_ in rows]; r = [e * q / t for e, t, p, q, *_ in rows]
def boot(x, B=2000):
    rnd = random.Random(1); m = [st.mean(rnd.choices(x, k=len(x))) for _ in range(B)]; m.sort()
    return m[int(0.05 * B)], m[int(0.95 * B)]
lo, hi = boot(c)
print(f'parents {len(rows)}; extensions per parent (4/5-point tables) mean {st.mean(e for e,*_ in rows):.0f}')
print(f'fraction whose six 6-point sub-patterns are kept {sum(p for _,_,p,*_ in rows)/sum(t for _,t,*_ in rows):.4f}')
print(f'candidates on 7 points ~ {k6*st.mean(c)/7:.3g}  (90% bootstrap {k6*lo/7:.3g} .. {k6*hi/7:.3g})')
print(f'numerically real among the tested: {sum(q for *_,q,_,_ in [(0,0,0,x[3],0,0) for x in rows])} -> real kept on 7 points ~ {k6*st.mean(r)/7:.3g}')
print(f'time per parent: enumeration {st.mean(x[4] for x in rows):.1f} s (Python), tests {st.mean(x[5] for x in rows):.0f} s for {st.mean(x[1] for x in rows):.0f}')
