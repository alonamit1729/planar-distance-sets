#!/usr/bin/env python3
"""Make `extended-renamed/` from `extended/`, or check that it is what this script makes.

`extended/` is ChatGPT (GPT-6.3 Astra)'s Lean package as it was sent, byte for byte. One lemma in it,
`MvPolynomial.totalDegree_pderiv_le`, has the same name and the same statement as a lemma of the library
Tau Ceti, which D. Goel's Lean package requires. Lean cannot load two declarations with one name, so a
project that uses Goel's package cannot use `extended/` as it is. `extended-renamed/` is `extended/` with
that one lemma renamed to `MvPolynomial.totalDegree_pderiv_le'`: 4 lines in 3 files. Nothing else differs,
except that Astra's checksum list `SHA256SUMS` is left out, because it describes the files as sent.

    python3 make_renamed.py           write extended-renamed/ (it must not exist yet)
    python3 make_renamed.py --check   compare the existing extended-renamed/ with what would be written

Needs Python 3 and nothing else. Build folders (`.lake`) are ignored on both sides.
"""
import hashlib
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "extended")
DST = os.path.join(HERE, "extended-renamed")

OLD = "totalDegree_pderiv_le"
NEW = "totalDegree_pderiv_le'"
# The name as a whole word: not inside a longer identifier, and not already followed by a prime.
PATTERN = re.compile(r"(?<![A-Za-z0-9_'])" + re.escape(OLD) + r"(?![A-Za-z0-9_'])")
# The files that change, with the number of occurrences in each.
EXPECTED = {
    "Reusable/Algebra/ChainDerivative.lean": 2,
    "Reusable/Algebra/JetDegree.lean": 1,
    "Application/ChainWall.lean": 1,
}
LEFT_OUT = {"SHA256SUMS"}


def files(root):
    out = []
    for d, dirs, names in os.walk(root):
        dirs[:] = sorted(x for x in dirs if x != ".lake")
        for n in sorted(names):
            out.append(os.path.relpath(os.path.join(d, n), root).replace(os.sep, "/"))
    return sorted(out)


def renamed():
    """The files of extended-renamed/ as a dictionary from relative path to bytes."""
    out, found = {}, {}
    for rel in files(SRC):
        if rel in LEFT_OUT:
            continue
        data = open(os.path.join(SRC, rel), "rb").read()
        if rel.endswith(".lean"):
            text = data.decode("utf-8")
            new, n = PATTERN.subn(NEW, text)
            if n:
                found[rel] = n
                data = new.encode("utf-8")
            # Any other occurrence of the letters would be a use that the pattern missed.
            assert new.count(OLD) == new.count(NEW), rel
        out[rel] = data
    assert found == EXPECTED, found
    return out


def main():
    want = renamed()
    if sys.argv[1:] == ["--check"]:
        have = [f for f in files(DST)]
        problems = []
        for rel in sorted(set(have) | set(want)):
            if rel not in want:
                problems.append("not expected: " + rel)
            elif rel not in have:
                problems.append("missing: " + rel)
            elif open(os.path.join(DST, rel), "rb").read() != want[rel]:
                problems.append("differs: " + rel)
        for p in problems:
            print(p)
        digest = hashlib.sha256()
        for rel in sorted(want):
            digest.update(rel.encode() + b"\0" + hashlib.sha256(want[rel]).digest())
        print("%d files, %d of them changed, digest of the whole %s" % (len(want), len(EXPECTED), digest.hexdigest()))
        print("OK" if not problems else "FAILED")
        sys.exit(1 if problems else 0)
    if sys.argv[1:]:
        sys.exit(__doc__)
    if os.path.exists(DST):
        sys.exit("extended-renamed/ exists already; remove it first, or run with --check")
    for rel, data in want.items():
        path = os.path.join(DST, rel)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "wb") as f:
            f.write(data)
    print("wrote %d files to extended-renamed/, %d of them changed" % (len(want), len(EXPECTED)))


if __name__ == "__main__":
    main()
