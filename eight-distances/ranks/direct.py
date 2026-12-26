"""The lattice sets of ../extensions/extend-11-N.json compared with a search by distances alone: all N-point sets whose squared distances are
among the eight numbers of one of the three lists that occur.      python3 direct.py N      (20 s, 80 s, 5 min for N = 17, 16, 15)"""
import json, os, sys
from leaves import HERE
import extend as E

N = int(sys.argv[1])
listed = {(tuple(r), tuple(p)) for r, p, _ in json.load(open(os.path.join(HERE, '..', 'extensions', f'extend-11-{N}.json')))['shapes']}
lattice = {s for s in listed if s[0][:5] == (1, 3, 4, 7, 9)}; found = set()
for last in ((12, 13, 16), (12, 13, 19), (12, 13, 21)):
    new = {E.shape(c) for c in E.fd.sets_with_distances([1, 3, 4, 7, 9, *last], N).values()}; found |= new
    print(N, 'points, squared distances 1, 3, 4, 7, 9,', *last, ':', len(new), flush=True)
print(N, 'points: listed', len(lattice), 'found', len(found), 'the same:', lattice == found)
