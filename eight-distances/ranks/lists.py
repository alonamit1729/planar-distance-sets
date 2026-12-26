"""All N-point sets with exactly eight distances, N = 15, 16 or 17 (for N = 14: all that are known), up to similarity: the sets of ../extensions/extend-11-N.json and the N-point pieces
of the regular 16-gon and 17-gon.  Writes sets-N.json: [ratios of squared distances (6 decimals), matrix of ranks, name].   python3 lists.py N"""
import json, os, sys
from collections import Counter
from itertools import combinations
from leaves import HERE
import extend as E

N = int(sys.argv[1]); sets = {}
name = {(12, 13, 16): 'triangular lattice 1,3,4,7,9,12,13,16', (12, 13, 19): 'triangular lattice 1,3,4,7,9,12,13,19', (12, 13, 21): 'triangular lattice 1,3,4,7,9,12,13,21',
        (12, 13, 25): 'triangular lattice 1,3,4,7,9,12,13,25', (9, 10, 13): 'square lattice 1,2,4,5,8,9,10,13'}
for ratios, pattern, _ in json.load(open(os.path.join(HERE, '..', 'extensions', f'extend-11-{N}.json')))['shapes']:
    if len(ratios) == 8:
        sets[tuple(ratios), tuple(pattern)] = name.get(tuple(ratios[5:]), 'polygon with centre')
for M, centre in ((14, 1), (15, 1), (16, 0), (17, 0)):
    P = E.polygon(M, (), bool(centre))[0]
    for S in combinations(range(M + centre), N) if M + centre >= N else ():
        if 0 in S or M + centre == N:
            c = E.sub(P, S)
            if len(c.distances()) == 8:
                s = E.shape(c)
                sets[s] = f'regular {M}-gon' + (' with its centre' if centre and M in S else '') + (f' minus {M + centre - N}' if M + centre > N else '')
print(N, 'points, exactly eight distances:', len(sets), dict(Counter(sets.values())))
json.dump(sorted([list(r), list(p), n] for (r, p), n in sets.items()), open(os.path.join(HERE, f'sets-{N}.json'), 'w'))
