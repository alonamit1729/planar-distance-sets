"""The seven-point families, four points to add (../thirteen/families.py with four points instead of six).
python3 families.py sym JOBS  (writes facs.json)   python3 families.py ext JOBS  (writes mem.jsonl; resumes)"""
import sys, os, json, time, multiprocessing as mp
HERE = os.path.dirname(os.path.abspath(__file__)); T13 = os.path.join(os.path.dirname(HERE), 'thirteen'); sys.path.append(T13)
import importlib.util
_s = importlib.util.spec_from_file_location('families13', T13 + '/families.py'); f13 = importlib.util.module_from_spec(_s); sys.modules['families13'] = f13; _s.loader.exec_module(f13)
from params import *
NEED = 4; f13.special_values = lambda K, need, be: special_values(K, NEED, be)      # f13.symb asks for six
f13.extend = lambda s: extend(s, NEED)
symb, ext = f13.symb, f13.ext

if __name__ == '__main__':
    jobs = int(sys.argv[2]); t0 = time.time()
    if sys.argv[1] == 'sym':
        out = []; todo = [(i, j) for i in f13.D for j in range(len(f13.D[i])) if i not in ('417', '715')]
        with mp.get_context('fork').Pool(jobs) as P:
            for r in P.imap_unordered(symb, todo):
                out.append(r); print(r['i'], r['j'], {k: r[k] for k in ('generic', 'igeneric', 'ys', 'irr', 'flexible')}, len(r['factors']), r['inf'], round(r['t'], 1), flush=True)
        json.dump(out, open('facs.json', 'w')); print('curves', len(out), 'flexible', sum(r['flexible'] for r in out), 'done', round(time.time() - t0))
    else:
        A = json.load(open('facs.json')); done = set()
        if os.path.exists('mem.jsonl'): done = {(r['i'], r['j'], str(r['f'])) for r in map(json.loads, open('mem.jsonl'))}
        W = [(r['i'], r['j'], f, r['val']) for r in A for f in r['factors']] + [(r['i'], r['j'], 'inf', r['inf']) for r in A if r['inf']]
        W = [w for w in W if (w[0], w[1], str(w[2])) not in done]; print('todo', len(W), flush=True)
        with mp.get_context('fork').Pool(jobs) as P, open('mem.jsonl', 'a') as fh:
            for k, r in enumerate(P.imap_unordered(ext, W)):
                fh.write(json.dumps(r) + '\n'); fh.flush()
                if k % 500 == 0: print(k, round(time.time() - t0), flush=True)
        print('done', round(time.time() - t0))
