"""Assemble the ZIP of one round of requests from this repository.

Usage: python3 make_zip.py <round> [<output directory>]        (for example: python3 make_zip.py 2026-12-30)

The folder <round>/ holds our own files of the ZIP and two lists:

  COPIES.tsv   files of the ZIP that are copies of files of this repository: a line "commit<TAB><id>",
               then lines "<path in the ZIP><TAB><path in this repository>". The copies are read from
               that commit with `git show`, so a later change of a paper does not change the ZIP.
  SHA256SUMS   the digest of every other file of the ZIP, as it was passed on.

The script builds the tree in memory, checks it against SHA256SUMS (every listed file is there with the
listed digest, and there is no other file), and writes Requests-for-Astra-<round>.zip with fixed
timestamps, so that the same commit gives the same ZIP.
"""
import hashlib, os, subprocess, sys, zipfile, zlib

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)


def own_files(round_dir):
    out = {}
    for d, _, fs in os.walk(round_dir):
        for f in fs:
            p = os.path.join(d, f)
            rel = os.path.relpath(p, round_dir).replace(os.sep, '/')
            if rel != 'COPIES.tsv':
                with open(p, 'rb') as h:
                    out[rel] = h.read()
    return out


def copied_files(round_dir):
    out, commit = {}, None
    with open(os.path.join(round_dir, 'COPIES.tsv'), encoding='utf-8') as h:
        for line in h:
            line = line.rstrip('\n')
            if not line or line.startswith('#'):
                continue
            a, b = line.split('\t')
            if a == 'commit':
                commit = b
                continue
            if commit is None:
                sys.exit('COPIES.tsv: the commit line must come first')
            r = subprocess.run(['git', '-C', REPO, 'show', f'{commit}:{b}'], capture_output=True)
            if r.returncode != 0:
                sys.exit(f'cannot read {b} at commit {commit}: {r.stderr.decode().strip()}')
            out[a] = r.stdout
    return out


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    rnd = sys.argv[1].strip('/')
    outdir = sys.argv[2] if len(sys.argv) > 2 else os.getcwd()
    round_dir = os.path.join(HERE, rnd)
    tree = own_files(round_dir)
    for rel, data in copied_files(round_dir).items():
        if rel in tree:
            sys.exit(f'{rel} is both in the folder and in COPIES.tsv')
        tree[rel] = data

    listed = {}
    for line in tree['SHA256SUMS'].decode().splitlines():
        digest, rel = line.split(None, 1)
        listed[rel.lstrip('*')] = digest
    bad = [rel for rel in sorted(listed) if rel not in tree or hashlib.sha256(tree[rel]).hexdigest() != listed[rel]]
    extra = sorted(set(tree) - set(listed) - {'SHA256SUMS'})
    if bad or extra:
        for rel in bad:
            print('differs from SHA256SUMS or is missing:', rel)
        for rel in extra:
            print('not in SHA256SUMS:', rel)
        sys.exit(1)

    y, m, d = (int(x) for x in rnd.split('-'))
    top = f'Requests-for-Astra-{rnd}'
    path = os.path.join(outdir, top + '.zip')
    with zipfile.ZipFile(path, 'w') as z:
        for rel in sorted(tree):
            info = zipfile.ZipInfo(f'{top}/{rel}', date_time=(y, m, d, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            z.writestr(info, tree[rel], compresslevel=9)
    with open(path, 'rb') as h:
        blob = h.read()
    print(f'{len(tree)} files, all as listed in SHA256SUMS')
    print(f'{path}: {len(blob):,} bytes, zlib {zlib.ZLIB_RUNTIME_VERSION}')
    print(f'sha256 {hashlib.sha256(blob).hexdigest()}')


main()
