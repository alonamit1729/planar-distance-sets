"""[COMPUTED] Aut(~)/Sym for every catalogued extremizer (cells (g(k),k), k=2..7) of the
Fixed Distances table (read-only: affinemess-website/tools/fixed-distances/data/applet_data.json)."""
import json, sys
sys.path.insert(0, '.')
from pattern_aut import aut, tri_connected
d = json.load(open('/home/user/affinemess-website/tools/fixed-distances/data/applet_data.json'))
for key in ['5,2', '7,3', '9,4', '12,5', '13,6', '16,7']:
    for it in d['cats'][key]['items']:
        c = it['coords']; c = eval(c) if isinstance(c, str) else c
        pts = [complex(float(x), float(y)) for x, y in c]
        D, A, S = aut(pts)
        print(f"({key}) {it['label'][:60]:60s} D={D} |Aut|={A:3d} |Sym|={S:3d} index={A//S} tri-conn={tri_connected(pts)}", flush=True)
