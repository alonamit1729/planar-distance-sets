#!/usr/bin/env python3
"""Materialize a local, pinned Goel package for Lean 4.37.1. Never edits a checkout."""
from pathlib import Path
import hashlib
import io
import os
import sys
import tarfile
import tempfile
import urllib.request

REV = "d4bb694989d8a100461645af646d59c487d7f703"
REPO = "david44hello/paper_few-distinct-distances-rich-lines"
SOURCE = "d014f315e0d3143e298dd3b982aae73c7e8534d271498e925afc14a89e2e0e63"
PORT = "c2c7ca967d09ec76069be6f68b20a3c4e8a808590e707885c9e769de1f1f2d31"
TARGET = Path(__file__).resolve().parent / ".lake" / f"goel-{REV}-{PORT[:12]}"

def digest(root):
    h = hashlib.sha256()
    for p in sorted(root.rglob("*")):
        name = p.relative_to(root)
        if ".lake" in name.parts or not p.is_file():
            continue
        h.update(name.as_posix().encode() + b"\0" + hashlib.sha256(p.read_bytes()).digest())
    return h.hexdigest()

def port(root):
    proof = root / "PlanarDistinctDistances" / "Proofs"
    # Only adjust 4.37 API names, argument order, case labels and rewrite orientation.
    edits = {
        "Thm56Main": [
            ('        | h N ih =>',
             '        | ind N ih =>'),
            ('    rw [map_sum, Finsupp.finset_sum_apply] at h0',
             '    rw [map_sum, Finsupp.finsetSum_apply] at h0'),
            ('        rw [if_neg hne, if_neg hi, mul_zero]',
             '        rw [if_neg hne.symm, if_neg hi, mul_zero]'),
            ('    | h n ih =>',
             '    | ind n ih =>'),
            ('        simp [q, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]',
             '        simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]'),
        ],
        "Thm56Setup": [
            ('  isPrime := Ideal.comap_isPrime (conjInt K hconj).toRingHom P.asIdeal',
             '  isPrime := Ideal.comap_isPrime P.asIdeal (conjInt K hconj).toRingHom'),
        ],
        "Thm56Step4": [
            ('  simp only [Finsupp.finset_sum_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,',
             '  simp only [Finsupp.finsetSum_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,'),
            ('  isPrime := Ideal.comap_isPrime (algebraMap (𝓞 (realSubfield K)) (𝓞 K)) P.asIdeal',
             '  isPrime := Ideal.comap_isPrime P.asIdeal (algebraMap (𝓞 (realSubfield K)) (𝓞 K))'),
        ],
    }
    for module, pairs in edits.items():
        path = proof / (module + ".lean")
        text = path.read_text(encoding="utf-8")
        for old, new in pairs:
            if text.count(old) != 1:
                raise SystemExit(f"Unexpected source in {module}")
            text = text.replace(old, new)
        path.write_bytes(text.encode())

def main():
    if TARGET.exists():
        if digest(TARGET) != PORT:
            raise SystemExit(f"Refusing to overwrite a different tree at {TARGET}")
        print(f"Verified {TARGET}")
        return
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python3 prepare_goel.py [pinned-source.tar.gz]")
    if len(sys.argv) == 2:
        data = Path(sys.argv[1]).read_bytes()
    else:
        with urllib.request.urlopen(f"https://codeload.github.com/{REPO}/tar.gz/{REV}",
                                    timeout=180) as r:
            data = r.read()
    TARGET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=TARGET.parent) as d:
        root = Path(d) / "lean"
        root.mkdir()
        with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as tf:
            for entry in tf:
                parts = Path(entry.name).parts
                if not entry.isfile() or len(parts) < 3 or parts[1] != "lean":
                    continue
                if ".." in parts or ".lake" in parts or Path(entry.name).is_absolute():
                    raise SystemExit("Unexpected archive path")
                dest = root.joinpath(*parts[2:])
                dest.parent.mkdir(parents=True, exist_ok=True)
                with dest.open("xb") as f:
                    f.write(tf.extractfile(entry).read())
        if digest(root) != SOURCE:
            raise SystemExit("Unexpected upstream source digest")
        port(root)
        if digest(root) != PORT:
            raise SystemExit("Unexpected port digest")
        os.rename(root, TARGET)
    print(f"Prepared {TARGET}")

if __name__ == "__main__":
    main()
