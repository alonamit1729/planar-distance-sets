"""Investigator C phase 2: extrapolate y = D2*sqrt(ln n)/n linearly in 1/ln n from the two/three largest n in
enum_logs/*.log, and print next to the formula value (from cK_formula.log; non-CM formula value is for the
square window, the diamond value is half of it).  Run: python3 fit_enum.py > fit_enum.log"""
import re, glob, numpy as np
form = {}
for line in open('cK_formula.log'):
    m = re.search(r'dK (-?\d+)\s.*c_K=([\d.]+)', line)
    if m: form[int(m.group(1))] = float(m.group(2))
dK = {'eis': -3, 'gauss': -4, 'qm7': -7, 'qm15': -15, 'qm23': -23, 'z12': 144, 'z8': 256, 'z5': 125, 'q225': 225,
      'q400': 400, 'q441': 441, 'q1521': 1521, 'nc2048': -2048, 'nc1024': -1024, 'z7': -16807, 'z9': -19683}
print(f"{'field':18s} {'n_max':>8s} {'y(n_max)':>9s} {'extrap(2pt)':>11s} {'extrap(3pt lsq)':>15s} {'formula':>8s}")
for f in ['eis', 'gauss', 'qm7', 'qm15', 'qm23', 'z12', 'z5', 'z8', 'q225', 'q441', 'q1521', 'q400', 'z9', 'z7', 'nc1024', 'nc2048']:
    rows = [(int(m.group(1)), float(m.group(2))) for m in re.finditer(r'n=\s*(\d+) .*?n\)/n=\s*([\d.]+)', open(f'enum_logs/{f}.log').read())]
    name = open(f'enum_logs/{f}.log').read().split()[0]
    n = np.array([r[0] for r in rows], float); y = np.array([r[1] for r in rows]); t = 1 / np.log(n)
    e2 = y[-1] - t[-1] * (y[-1] - y[-2]) / (t[-1] - t[-2])
    e3 = np.polyfit(t[-3:], y[-3:], 1)[1]
    print(f"{name:18s} {int(n[-1]):8d} {y[-1]:9.4f} {e2:11.3f} {e3:15.3f} {form.get(dK[f], float('nan')):8.4f}")
