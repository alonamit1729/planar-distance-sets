# When may two Lean files declare the same name?

A small experiment on Lean 4.37.1, by Claude, 31 December 2026. It supports one sentence of
[`../../README.md`](../../README.md): Tau Ceti and Astra's package each prove
`MvPolynomial.totalDegree_pderiv_le` with the same statement, and still no file can import both.

- `A.lean` and `B.lean` declare a theorem of the same name with the same statement; the proofs differ.
  `C.lean` imports both. Lean accepts that.
- `B2.lean` declares the theorem with its two type variables in the other order. `C2.lean` imports
  `A` and `B2`. Lean refuses: `environment already contains 'dupTest.same' from A`.

So Lean lets two files prove one theorem only if name, universe parameters and statement agree exactly.
`result.txt` is the output of

    for f in A B B2; do lean -o $f.olean $f.lean; done
    LEAN_PATH=. lean C.lean
    LEAN_PATH=. lean C2.lean
