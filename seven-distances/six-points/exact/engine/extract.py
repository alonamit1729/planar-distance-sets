import sys,gzip,hashlib
from pathlib import Path
from collections import Counter
def extract(path,keys,fp):
    with open(path,'rb')as f:
        if hashlib.file_digest(f,'sha256').hexdigest()!='cbd7d48b042f8a8d0e2525c4c758ee8661bfd5b79d68775c8d732a56db6d598c':
            raise ValueError("not the pinned corrected release")
    removed=set(Path('removed.txt').read_text().splitlines())
    C=set(Path('cohort.txt').read_text().splitlines())
    tally=Counter()
    with gzip.open(path,'rt')as src:
        for line in src:
            p=line[:15]
            if line.strip() in removed:raise ValueError('old assignment')
            tally[p in C]+=1
            if p in keys:fp.write(line)
    if tally!={True:2668,False:1651096}:raise ValueError(tally)
    print(dict(tally),file=sys.stderr)
if __name__=='__main__':
    extract(sys.argv[1],{l.split()[1] for l in open(sys.argv[2])},sys.stdout)
