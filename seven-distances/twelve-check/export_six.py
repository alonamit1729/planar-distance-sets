"""Run last: the published 12-point sets with at most six distances (../six/six_distances.py) as JSON for compare.py.  python3 export_six.py OUT.json"""
import sys, os, json
R = os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."); sys.path[:0] = [R, R+"/fifteen"]
import fewdist as fd
from fifteen import shape_key
P = fd.load_patterns(R+"/data/L10.json"); shapes = set()
for sols in fd.load_solutions(R+"/data/solutions.json", P):
    for sol in sols:
        K = fd.place(sol.pattern, sol.lengths); cands, subsets = fd.grow(K, 6-len(K.distances()))
        for s in subsets:
            if len(s) == 2:
                X = K.with_points(cands[j] for j in s)
                for root in sol.embeddings: X.root = root; shapes.add(shape_key(X, root, sol.field))
json.dump([[[str(v[1]) if v[0] == "Q" else [[str(c) for c in v[0]], v[1]] for v in k[0]], list(k[1])] for k in shapes], open(sys.argv[1], "w"))
print(len(shapes), "sets")
