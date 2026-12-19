# Aggregates fields_*.log written by scan.gp (one line per field: F, d, data vector of chev.gp)
import glob, re, collections
rows=[]
for fn in sorted(glob.glob('fields_*.log')):
    for line in open(fn):
        m=re.match(r'(.*) \[(.*)\]\s*$', line)
        if not m: continue
        v=[float(t) if ('.' in t or 'E' in t) else int(t) for t in m.group(2).split(', ')]
        rows.append((m.group(1), v, fn))
print('fields:', len(rows))
bad=[r for r in rows if not (r[1][11]==1 and r[1][13]==1 and r[1][17]>=1 and abs(r[1][18]-1)<1e-8 and r[1][19]>=1-1e-8 and r[1][20]>=1 and r[1][21]==1 and r[1][23]>=1)]
print('failures of any tested statement:', len(bad))
for b in bad[:10]: print('  BAD', b)
print('\nmin over all fields: m2/(cnf1) deviation max', max(abs(r[1][18]-1) for r in rows),
      '; min m2/rhs(23)', min(r[1][19] for r in rows), '; min PsiF/residue bound', min(r[1][20] for r in rows),
      '; min covol or Reg1 / packing-Minkowski bound', min(r[1][23] for r in rows))
by=collections.defaultdict(list)
for r in rows: by[tuple(r[1][:3])].append(r)
print('\nsig (e,l,s) | fields | min kappa^2 | proved bound there | ratio | min ratio in class | field of min kappa^2 (F ; d ; disc K ; hF ; hK ; r)')
for sig in sorted(by):
    L=by[sig]; a=min(L,key=lambda r:r[1][15]); mr=min(r[1][17] for r in L)
    print(sig,'|',len(L),'| %.4f | %.4f | %.2f | %.2f |'%(a[1][15],a[1][16],a[1][17],mr), a[0],';',a[1][3],';',a[1][4],';',a[1][5],';',a[1][6])
print('\nChevalley (Ch) verified by direct count of tau-fixed classes; table (t = r+e, unit norm index, h_F>1): count')
c=collections.Counter((r[1][7],r[1][8],r[1][4]>1) for r in rows)
for k in sorted(c): print(' ',k,':',c[k])
print('r (finite ramified) distribution:', sorted(collections.Counter(r[1][6] for r in rows).items()))
print('e distribution:', sorted(collections.Counter(r[1][0] for r in rows).items()))
print('h_F values:', sorted(collections.Counter(r[1][4] for r in rows).items()))
print('amb classes values (max):', max(r[1][9] for r in rows), ' h_K max:', max(r[1][5] for r in rows))
print('Lemma chev slack (h_K/h_F)/(iota 2^(r-1-k)) distribution:', sorted(collections.Counter(r[1][22] for r in rows).items())[:12])
print('iota distribution:', sorted(collections.Counter(r[1][12] for r in rows).items()))
print('index vs 2^(e+k)/iota equal in', sum(1 for r in rows if r[1][8]*r[1][12]==2**(r[1][0]+r[1][1]+r[1][2])), 'of', len(rows))
