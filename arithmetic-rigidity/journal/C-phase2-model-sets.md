# Investigator C, phase 2: distance counts of model sets, their dense subsets, and two local criteria

Written 18-19 Dec 2026 (phase 2, one sitting). Scripts and logs: `../code/C/` (list in §9).
Tags: [PROVED] = full proof below, not yet seen by the reviewer; [PROOF-DRAFT] = argument written, one named
standard step not re-derived; [COMPUTED]; [HEURISTIC]; [CONJECTURE]; [FAILED]; [SOURCE-CLAIM].
Notation: K a conjugation-stable number field of degree 2g in C, c = complex conjugation, F = K ∩ R,
N = N_{K/F} (so N(z) = z·c(z) = |z|^2 at the identity place), d_K, d_F discriminants, 𝔡 = relative
discriminant of K/F, χ the quadratic Hecke character of K/F, ρ_K, ρ_F residues of ζ_K, ζ_F at s = 1,
w = number of roots of unity of K, Q = Hasse unit index (1 or 2), h^- = h_K/h_F, r = number of finite primes
of F that ramify in K. c_0 := 0.70451 (triangular lattice). "Model set": M = 𝔞 ∩ W, 𝔞 a fractional ideal,
W a bounded window in K ⊗ R.

## 0. Summary

1. **Formula** (§2). For a CM field and any convex window invariant under rotation of each coordinate
   (polydisc, ball, ...), D(M)·sqrt(log n)/n -> c_K with

       c_K = 2^(1-r) · (2/π)^g · sqrt(d_F · N𝔡) · sqrt( L(1,χ) · E / (π ρ_F) ),
       E = Π_{𝔭 ramified} (1 - 1/N𝔭)^(-1) · Π_{𝔭 inert} (1 - 1/N𝔭^2)^(-1)        (primes 𝔭 of F)

   equivalently  c_K^2 = 4^(1-r) · 2 (4/π)^g · d_F · sqrt(N𝔡) · h^- · E / (π · Q · w · h_F · R_F).
   Status: exact reduction of D(M) to a count of relative norms in a box [PROVED]; the count itself
   [PROOF-DRAFT: Euler product + Delange + Hasse norm theorem are written; equidistribution in boxes is the
   standard Hecke-character step, not written]; for g = 1 it is Bernays' theorem. It reproduces 0.7045 and
   0.9730 and agrees with direct enumeration at n = 10^6 to 1-3% for all nine CM fields tested [COMPUTED].
   c_K does not depend on the ideal class of 𝔞, nor on the radii (units of F rescale them: shrinking some
   R_σ to O(1) gives a *similar* set), nor on the choice among convex rotation-invariant windows; every
   other fixed convex window is worse or equal (Brunn-Minkowski, §3). For non-CM K each Lorentzian place
   replaces a factor 2/π by 1 (optimal window there: a diamond) and each complex place of F replaces
   (2/π)^2 by 8/π.
2. **Table** (§4). Smallest values: Q(√-3) 0.7045, Q(i) 0.9730, Q(√-7) 1.22, Q(√-15) 1.24, ..., then
   **Q(ζ12) 1.551 = 2.20·c_0 is the smallest among 4496 quartic CM fields scanned**; Q(ζ5) 1.81, Q(ζ8) 2.22;
   sextic ≥ 4.3 (Q(ζ9)); non-CM quartic ≥ 5; octic cyclotomic ≥ 10.
3. **Question (c): no.** [PROVED for the formula constant] every quartic CM field has c_K ≥ 1.045 > 1 > c_0
   (§5.2: explicit inequality + scan of the 153 real quadratic fields with d_F ≤ 500 + Hua's bound beyond);
   every imaginary quadratic field other than Q(√-3), Q(i) has c_K ≥ 1.02 (§5.1); for each g only finitely
   many CM fields have c_K ≤ 1, and none for g ≥ g_0 (§5.3; g_0 not made explicit, the range 3 ≤ g < g_0
   rests on the computed examples). So, conditionally on the formula, **the only model sets that satisfy
   Price's hypothesis D ≤ n/sqrt(L) are those of the triangular and square lattices**, and the only ones
   within a factor 1.38 of extremal are triangular.
4. **Dense subsets** (§6). [PROVED] S ⊂ M with |S| ≥ (1-η)|M| has D(S) ≥ #N(𝔞 ∩ 2(1-τ)W \ 0),
   τ = (2η)^(2/(3g)), hence D(S) ≥ (1 - 2g(2η)^(2/(3g)) - o(1)) D(M). For fixed density δ < 1 the elementary
   tools stop at n/(log n)^(log 2 + o(1)) [PROOF-DRAFT] (Cauchy-Schwarz: n/log n); the sharp statement is a
   Sárközy-type problem. Conjecture MS(θ) (§6.3) + the box theorem on c'n points + §5 give Targets 4-6
   whenever θ·c'·c_K > c_0: for quartic fields θ > 0.51 suffices if c' = 0.9.
5. **Task 2** (§7). [PROVED] (i) R^{1,1} contains no equilateral triangle; a real place ρ of F is of CM type
   iff ρ(h(T)) > 0 for one (every) triangle T of P; if P contains a triangle with rational ratios of squared
   sides (equilateral, right isosceles, any lattice triangle) then K = F(√-m), m a positive integer, and K
   has **no real place** (no Lorentzian conjugate); complex places of F are not excluded by any such
   feature. (ii) If P contains a set S with |S| > 2D(P) - D(S) + 1 that is covered by an edge-connected
   family of equilateral triangles, then **P is similar to a subset of the triangular lattice**; more
   generally F(S) = Q gives F(P) = Q. For extremizers 2D(P) ≤ 1.41 n/sqrt(log n) = o(n).

---

## 1. Exact structure of the distance set of a model set

Let K be CM of degree 2g, σ_1 = id, σ_2, ..., σ_g representatives of the complex places, 𝔞 a fractional
ideal, R = (R_1, ..., R_g), W_R = {w in C^g : |w_j| ≤ R_j}, M = M(𝔞, R) = {z in 𝔞 : |σ_j z| ≤ R_j for all j},
viewed as a planar set through σ_1.

**Proposition 1.1 [PROVED].** (a) Two points z, z' of M are at distance sqrt(N(z-z')) (identity place), and
distinct values of N(z - z') in F give distinct distances. So D(M) = #N((M - M) \ 0).
(b) (M - M) ⊂ 𝔞 ∩ W_{2R}. Conversely let 0 < τ < 1 be such that every translate of W_{τR} contains a point of
𝔞. Then 𝔞 ∩ W_{2(1-τ)R} ⊂ M - M. Hence

    #N(𝔞 ∩ W_{2(1-τ)R} \ 0)  ≤  D(M)  ≤  #N(𝔞 ∩ W_{2R} \ 0).

(c) There is a constant C(𝔞) such that the hypothesis of (b) holds whenever τ (Π R_j)^(1/g) ≥ C(𝔞); in
particular for τ -> 0 slowly as Π R_j -> ∞, **whatever the individual R_j**.
(d) For a unit ε of K, ε·M(𝔞, R) = M(𝔞, (|σ_j ε| R_j)_j), and z -> εz is a similarity of the plane. So model
sets whose radius vectors differ by the absolute values of a unit are similar; up to similarity only Π R_j
and a point of the compact torus R^(g-1)/log|O_F^×| matter.

Proof. (a) N(z-z') = |z-z'|^2 at σ_1, and σ_1 is injective on F. (b) First inclusion: triangle inequality at
each place. If z in 𝔞, |σ_j z| ≤ 2(1-τ)R_j, the polydisc -σ(z)/2 + W_{τR} lies in W_R ∩ (W_R - σ(z)); a point u
of 𝔞 in it gives u, u + z in M. (d) is clear since ε𝔞 = 𝔞. (c) By Dirichlet's unit theorem there is a
constant c_F and a unit ε of F with |σ_j ε| τ R_j ≥ c_F τ (Π R_j)^(1/g) for all j; "every translate of W_{τR}
meets 𝔞" is invariant under multiplication by ε; and a polydisc with all radii at least the covering
radius of 𝔞 in C^g meets 𝔞 in every translate. ∎

[COMPUTED, `enum_logs/extra*.log`] Brute force over all pairs confirms the sandwich with τ = 0.05:
Q(ζ12), n = 3037: 1392 ≤ D(M) = 1616 ≤ 1684; Q(ζ5), n = 3031: 1611 ≤ 1847 ≤ 1953; Q(ζ7), n = 3137:
3915 ≤ 4378 ≤ 5247; Z[ω], n = 3001: 748 ≤ 818 ≤ 823. And radii 1 : 0.5 against 1 : 1 in Q(ζ12) at n = 10^6:
D√(log n)/n = 1.5620 against 1.5617 (shape independence, (d) is the exact statement for unit ratios).

So D(M) is, up to a boundary layer of relative size O(τ), the number of **totally positive δ in N(𝔞) ⊂ F,
σ_j(δ) ≤ 4R_j^2, that are relative norms of elements of 𝔞**. Likewise n = #(𝔞 ∩ W_R) =
(2π)^g Π R_j^2 / (sqrt|d_K| N𝔞) · (1 + o(1)) [PROVED: lattice points in a balanced polydisc after (d);
covolume of O_K in C^g is 2^(-g) sqrt|d_K|].

## 2. Counting relative norms: the constant c_K

Take 𝔞 = O_K (the general case is at the end). x := Π_j 4R_j^2, so log x = log n + O(1).

**Step 1: ideals [PROVED].** An ideal 𝔫 of O_F is the relative norm of an ideal of O_K iff v_𝔭(𝔫) is even at
every prime 𝔭 of F inert in K (split: N𝔓 = 𝔭; ramified: N𝔓 = 𝔭; inert: N(𝔭O_K) = 𝔭^2). So
B(s) := Σ_{𝔫 norm ideal} N𝔫^(-s) = Π_{split, ram} (1 - N𝔭^(-s))^(-1) Π_{inert} (1 - N𝔭^(-2s))^(-1), and comparing
with ζ_K(s) = ζ_F(s) L(s,χ) = Π_split (1-N𝔭^-s)^-2 Π_ram (1-N𝔭^-s)^-1 Π_inert (1-N𝔭^-2s)^-1:

    B(s)^2 = ζ_K(s) · Π_ram (1 - N𝔭^(-s))^(-1) · Π_inert (1 - N𝔭^(-2s))^(-1).

By Delange's Tauberian theorem (ζ_K has a simple pole and no zero on Re s = 1) [standard],
#{norm ideals 𝔫 : N𝔫 ≤ x} ~ b x / sqrt(log x), b = sqrt(ρ_K E / π). The proportion of norm ideals among all
ideals of norm about x is b/(ρ_F sqrt(log x)).
Check: K = Q(i): ρ_K = π/4, E = 2 Π_{p≡3(4)} (1-p^-2)^-1, b = 0.7642 (Landau-Ramanujan). K = Q(ω): b = 0.6389.

**Step 2: from K^× to local conditions [PROVED].** For δ in F^× totally positive: by Hasse's norm theorem
(K/F cyclic) δ in N(K^×) iff δ is a local norm at every place; at infinite places and split primes always;
at an inert prime iff v_𝔭(δ) is even; at a ramified prime iff the norm residue symbol (δ, K/F)_𝔭 is +1. By
the product formula the number of places where δ fails is even. Hence: *if (δ) is a norm ideal, the r
ramified symbols of δ have product 1*, and δ in N(K^×) iff all r of them are +1: 2^(r-1) cosets when r ≥ 1.
If r = 0 every totally positive δ with (δ) a norm ideal is in N(K^×), but then χ is a character of the
narrow class group and norm ideals lie in its kernel, which contains the narrowly principal class: twice
the density there. Both cases: a factor **κ = 2^(1-r)** relative to "norm ideals equidistributed over
narrow classes". (Example r = 0: Q(ζ12)/Q(√3), the narrow Hilbert class field.)

**Step 3: integrality [PROOF-DRAFT].** If δ in O_F ∩ N(K^×), δ = N(w), then (w) = 𝔄·ℭ/c(ℭ) with 𝔄 integral
of norm (δ) (ideals of norm 1 are of the form ℭ/c(ℭ), supported on split primes). δ = N(z) with z in O_K iff
some integral 𝔄' of norm (δ) lies in (w)·{(s/c(s))}. The integral ideals of norm (δ) are obtained from 𝔄
by exchanging 𝔓 and c(𝔓) at split primes dividing δ, which moves the class in the finite group
I^(1-c)/P^(1-c) by the class of c(𝔓)/𝔓; every class of this group contains such primes with positive
density (Chebotarev), and a typical δ has about (1/2) log log x split prime factors. So all but
o(x/sqrt(log x)) of the δ of Step 2 are norms of integers. [The normal-order argument is not written out.
SOURCE-CLAIM: this is the mechanism of R. W. K. Odoni, "On the norms of algebraic integers", Mathematika 22
(1975) 71-80, and "Representations of algebraic integers by binary quadratic forms and norm forms from full
modules of extension fields", J. Number Theory 10 (1978); I saw only titles/abstracts (paywalled), so the
precise statements are not quoted. For g = 1 it is Bernays 1912: almost all integers represented by a genus
are represented by each of its classes.]
Convergence warning: when I^(1-c)/P^(1-c) is nontrivial the approach to the limit is slow, a power of
1/log log x. Visible in Q(√-23) (h = 3): y = 1.948, 1.952, 1.969, 1.984 at n = 10^3..10^6, limit 2.569.

**Step 4: boxes instead of norms [HEURISTIC, standard].** The count needed is over elements δ in the box
0 < σ_j(δ) ≤ 4R_j^2 (x/sqrt(d_F) totally positive integers), not over ideals by norm. Equidistribution of norm
ideals over narrow ideal classes, ramified residue symbols and "angles" (position of δ modulo units)
follows from the same Tauberian argument applied to B twisted by Hecke characters ψ: the twisted series is
sqrt(L(s,ψ)L(s,ψχ))·(holomorphic), singular at s = 1 only for ψ in {1, χ}, which is exactly the constraint
of Step 2. I did not write this out; it is the one step between [PROOF-DRAFT] and a theorem.

**Result.** D(M) ~ (x/sqrt(d_F)) · 2^(1-r) · b/(ρ_F sqrt(log x)), n ~ (π/2)^g x/sqrt|d_K|, |d_K| = d_F^2 N𝔡, so

    c_K = 2^(1-r) (2/π)^g sqrt(d_F N𝔡) · b/ρ_F,     b/ρ_F = sqrt( L(1,χ) E / (π ρ_F) ).            (2.1)

With L(1,χ) = ρ_K/ρ_F = (2π)^g h^- / (Q w sqrt(d_F N𝔡)) and ρ_F = 2^(g-1) h_F R_F / sqrt(d_F):

    c_K^2 = 4^(1-r) · 2 (4/π)^g · d_F · sqrt(N𝔡) · h^- · E / (π · Q · w · h_F · R_F).                (2.2)

g = 1: c_K^2 = 4^(1-r) (8/π^2) sqrt|d| h E / w. The 1/w is why Q(√-3) (w = 6) and Q(i) (w = 4) win.

**Other ideals [PROOF-DRAFT].** For z in 𝔞 the values N(z) lie in 𝔫 = N𝔞, covol(𝔞) = N_F(𝔫)·covol(O_K),
covol(𝔫) = N_F(𝔫) sqrt(d_F), and δ𝔫^(-1) must be an integral norm ideal with prescribed symbols: same density.
So c_K does not depend on 𝔞. (g = 1, Q(√-15): both form classes x^2+xy+4y^2 and 2x^2+xy+2y^2 have the same
Bernays constant.) Lattices that are not O_K-ideals (modules over non-maximal orders) are not treated;
for g = 1 Moree-Osburn show they are worse.

**Non-CM fields [HEURISTIC].** Let F have 1 + a real places of CM type (K complex above; the identity
place is one), l Lorentzian real places (K has two real places above; N(z) = σ'(z)σ''(z) of any sign), s
complex places. Step 2 gives sign conditions at the 1 + a CM-type places only, and (1+a) + r binary
conditions with one relation, so the density of N(K^×) among **all** δ in the symmetric box is
2^(1-(1+a)-r) b/(ρ_F sqrt(log x)), b as above. Per place the ratio (length or area of the δ-range)/(window
volume × covolume factor) is 4/π (CM type; 2/π after the sign), 8AB/4AB = 2 for a square window
|σ'z| ≤ A, |σ''z| ≤ B at a Lorentzian place, and 8/π at a complex place of F (window = two discs). So

    c_K = 2^(1-r) (2/π)^(1+a) · λ^l · (8/π)^s · sqrt(|d_K|/|d_F|) · b/ρ_F,   λ = 2 (square), λ = 1 (diamond, §3).   (2.3)

Here a norm δ in the range is realized only if one of its representatives z·ε (ε a unit of relative norm
1; these have rank l + s, infinite order) falls in the doubled window; for a typical δ the number of
essentially different representatives grows like (log x)^(0.35), so the proportion realized tends to 1,
but very slowly. Numerically the non-CM values approach (2.3) from below (§4).

## 3. Windows

**Proposition 3.1 [PROVED] (Brunn-Minkowski for the norm map).** Let Sq: C^g -> R^g_{≥0},
Sq(w) = (|w_j|^2)_j. For every bounded measurable W ⊂ C^g,

    vol_g( Sq(W - W) )  ≥  (4/π)^g · vol_{2g}(W),

with equality when W is convex, symmetric and invariant under the torus (w_j) -> (e^{iθ_j} w_j)
("Reinhardt": polydiscs, balls, {Σ|w_j| ≤ R}, ...).
Proof. Let S = Sq(W - W) and S~ = Sq^(-1)(S) ⊃ W - W. In polar coordinates vol(S~) = π^g vol(S). By
Brunn-Minkowski vol(W - W) ≥ 2^(2g) vol(W). For convex symmetric Reinhardt W: W - W = 2W = Sq^(-1)(4 Sq(W)). ∎

Consequence [HEURISTIC for the first sentence, by the mechanism of Step 3]: for a fixed bounded window W
with nonempty interior and null boundary, dilated, almost every norm δ with Sq-image in Sq(W - W) is
realized (the representatives z·ζ of δ are finitely many but their number tends to infinity for typical δ,
and they equidistribute on the torus fibre), so D ~ β·vol(Sq(tW - tW))/sqrt(d_F)/sqrt(log) and
D sqrt(log n)/n -> c_K · vol(Sq(W-W)) / ((4/π)^g vol(W)) ≥ c_K. So:
- **all convex Reinhardt windows give the same constant c_K, and no fixed window does better**;
- for g = 1 this is the isodiametric inequality: area(W) ≤ π (diam W / 2)^2, the disc is optimal;
- shrinking some R_σ to O(1) is not a new option: by Prop. 1.1(d) it is a similar set to a balanced one
  with the same Π R_j (and if Π_{j≥2} R_j stays bounded while R_1 -> ∞ the same holds; the constant is
  the same, only the error terms change);
- what is NOT covered: windows whose shape varies with n, and non-windowed subsets (§6).

**Lorentzian places [PROVED, elementary].** In null coordinates (u, v), N = uv. The convex symmetric sets
inside {|uv| ≤ m} of largest area are the diamonds |u|/t + |v|t ≤ 2 sqrt(m) (area 8m): a convex set
disjoint from {uv > m, u > 0} is separated from it by a tangent line of the hyperbola, tangent lines at
parameters t (first quadrant) and t' (second) cut out a parallelogram of area 16m/(t/t' + t'/t) ≤ 8m.
The square has area 4m. So the diamond halves the constant: λ = 1 in (2.3). [COMPUTED] x^4 - 2 at n = 10^6:
square 9.71, diamond 7.91 (limits by (2.3): 20.5 and 10.3; both are still far below their limits, the
square more so, because of the slow filling described after (2.3)).

## 4. Numerical table  [COMPUTED]

"enum": y = D_2·sqrt(log n)/n at the largest n, D_2 = #N(O_K ∩ 2W \ 0) (upper bound of Prop. 1.1, exact
integer arithmetic through rounding + 64-bit hashing; `model_enum.py`, `model_enum.log`); "extrap": linear
extrapolation in 1/log n from the two largest n (`fit_enum.log`); "formula": (2.1)/(2.3), Euler product over
primes of F above p ≤ 5000, class numbers and regulators from PARI `bnfinit` (`cK_formula.log`,
`cK_scan.log`). Balanced polydisc windows; non-CM rows: diamond window, formula with λ = 1.

| field | deg | d_K | d_F | r | w | enum (n) | extrap | **formula c_K** | c_K/c_0 |
|---|---|---|---|---|---|---|---|---|---|
| Q(√-3) | 2 | -3 | 1 | 1 | 6 | 0.7383 (10^6) | 0.690 | **0.7045** | 1.000 |
| Q(i) | 2 | -4 | 1 | 1 | 4 | 1.0140 (10^6) | 0.959 | **0.9730** | 1.381 |
| Q(√-7) | 2 | -7 | 1 | 1 | 2 | 1.2560 (10^6) | 1.207 | 1.2207 | 1.733 |
| Q(√-15), h = 2 | 2 | -15 | 1 | 2 | 2 | 1.2696 (10^6) | 1.221 | 1.2375 | 1.757 |
| Q(√-11) | 2 | -11 | 1 | 1 | 2 | - | - | 1.4302 | 2.030 |
| Q(√-5), h = 2 | 2 | -20 | 1 | 2 | 2 | - | - | 1.5237 | 2.163 |
| Q(√-2) | 2 | -8 | 1 | 1 | 2 | - | - | 1.5717 | 2.231 |
| Q(√-23), h = 3 | 2 | -23 | 1 | 1 | 2 | 1.9844 (10^6, rising) | 2.06 | 2.5692 | 3.647 |
| **Q(ζ12)** | 4 | 144 | 12 | 0 | 12 | 1.5617 (10^6) | 1.536 | **1.5513** | **2.202** |
| Q(ζ5) | 4 | 125 | 5 | 1 | 10 | 1.8183 (10^6) | 1.788 | 1.8085 | 2.567 |
| Q(ζ8) | 4 | 256 | 8 | 1 | 8 | 2.2218 (10^6) | 2.200 | 2.2186 | 3.149 |
| Q(√-3,√2) = Q(√-3,√-2) | 4 | 576 | 24 | 0 | 6 | - | - | 2.2931 | 3.255 |
| Q(√-3,√-11) | 4 | 1089 | 33 | 0 | 6 | - | - | 2.319 | 3.29 |
| Q(√-3,√-7) | 4 | 441 | 21 | 0 | 6 | 2.3586 (10^6) | 2.344 | 2.3855 | 3.386 |
| Q(√-3,√13), h = 2 | 4 | 1521 | 13 | 2 | 6 | 2.4962 (10^6) | 2.52 | 2.5322 | 3.594 |
| Q(√-3,√5) | 4 | 225 | 5 | 1 | 6 | 2.5221 (10^6) | 2.516 | 2.5347 | 3.598 |
| Q(i,√-7) | 4 | 784 | 28 | 0 | 4 | - | - | 2.6101 | 3.705 |
| Q(i,√5) | 4 | 400 | 5 | 1 | 4 | 3.7902 (10^6) | 3.80 | 3.8315 | 5.438 |
| x^4+x^2-1 (non-CM, F = Q(√5)) | 4 | -400 | 5 | 1 | 2 | 4.711 (10^6, rising) | - | 5.05 | 7.2 |
| x^4+2x^2-1 (non-CM, F = Q(√2)) | 4 | -1024 | 8 | 1 | 2 | 6.022 (10^6, rising) | - | 6.86 | 9.7 |
| x^4-2 (non-CM, F = Q(√2)) | 4 | -2048 | 8 | 1 | 2 | 7.914 (10^6, rising) | - | 10.27 | 14.6 |
| Q(ζ9) | 6 | -19683 | 81 | 1 | 18 | 4.146 (10^5) | 3.8-4.4 | 4.3154 | 6.125 |
| Q(ζ7) | 6 | -16807 | 49 | 1 | 14 | 5.016 (10^5) | 5.1-5.8 | 5.2566 | 7.461 |
| Q(ζ7)^+(√-3) | 6 | -64827 | 49 | 1 | 6 | - | - | 10.62 | 15.1 |
| cubic d_F=148 with √-3 | 6 | -591408 | 148 | 1 | 6 | - | - | 12.14 | 17.2 |
| splitting field of x^3-2 (F complex cubic, s = 1) | 6 | -34992 | -108 | 1 | 6 | - | - | 18.64 | 26.5 |
| Hilbert class field of Q(√-23) (s = 1) | 6 | -12167 | -23 | 1 | 2 | - | - | 31.4 | 44.5 |
| Q(ζ15), Q(ζ24), Q(ζ20), Q(ζ16) | 8 | | | | | - | - | 10.69, 12.76, 13.97, 18.80 | ≥ 15.2 |

Remarks. (1) The two methods agree to 0.2-1.5% at n = 10^6 for the six quartic CM fields with trivial genus
obstruction, including the r = 0 and r = 2 cases that test the factor 2^(1-r); the quadratic rows show the
known slow 1/log n drift (0.7383 at 10^6 for the triangular lattice, limit 0.7045). (2) The quartic scan
(`cK_scan.log`): all 4496 distinct fields Q(sqrt(-(a ± sqrt(a^2-4b))/2)), 1 ≤ a ≤ 40 (biquadratic, cyclic and
D_4), formula with the Euler product truncated at 400 (lower bound): the ten smallest are, in order,
d_K = 144, 125, 256, 576 (F = Q(√6)), 1089, 441, 1521, 225, 784, 3249; the smallest with w = 2 has c_K = 4.37.
(3) Phase 1's "3.01 for Q(ζ8) at n = 3017" was an unbalanced window with large boundary effect; the limit
is 2.219.

## 5. Question (c): lower bounds for c_K

All statements in this section are about the explicit number c_K defined by (2.2) ("formula constant");
they are theorems about that number, and become statements about model sets through §2.

### 5.1 Imaginary quadratic fields  [PROVED]

c_K^2 = 4^(1-r) (8/π^2) sqrt|d| h E / w. Genus theory gives h ≥ 2^(r-1), and E ≥ Π_{p | d} (1-1/p)^(-1), so for
|d| > 4 (w = 2): c_K^2 ≥ (8/π^2) Π_{p | d} t_p, t_p = sqrt(p^{v_p(d)}) / (2(1 - 1/p)): t_3 = 1.299, t_5 = 1.398,
t_7 = 1.543, t_p ≥ 1.8 for p ≥ 11, t_2 ≥ 2. Hence c_K^2 ≥ 0.8106·1.299 = 1.053, c_K ≥ 1.026 for every imaginary
quadratic K other than Q(√-3) (0.7045) and Q(i) (0.9730). (Agrees with Moree-Osburn's theorem that the
hexagonal lattice has the fewest distances among planar lattices.)

### 5.2 Quartic CM fields: c_K ≥ 1.045  [PROVED; COMPUTED part: `quartic_bound.gp`]

**Theorem 5.1.** For every quartic CM field K, c_K ≥ 1.045. (Computed minimum: Q(ζ12), 1.5513.)

Proof. g = 2 in (2.2): c_K^2 = X_F · T(K) · h^- E_inert / (Q w), with X_F = 32 d_F/(π^3 h_F R_F),
T(K) = 4 Π_{𝔭 ram} t(𝔭), t(𝔭) = sqrt(N𝔡_𝔭)/(4(1 - 1/N𝔭)), and h^- ≥ 1, E_inert ≥ 1, Q ≤ 2.
For 𝔭 | 2 the exponent of 𝔡 is ≥ 2, so t(𝔭) ≥ N𝔭/(4(1-1/N𝔭)) ≥ 1. For odd 𝔭 the exponent is 1 and
t(𝔭) = sqrt(N𝔭)/(4(1-1/N𝔭)) ≥ 1 iff N𝔭 ≥ 16; the values below 1 are t = 0.650, 0.699, 0.772, 0.844, 0.912,
0.976 for N𝔭 = 3, 5, 7, 9, 11, 13. Let T_min(F) = 4 Π min(1, t(𝔭)) over all odd primes of F of norm ≤ 13, and
T_3(F) the same product over the primes above 3. Cases by w in {2, 4, 6, 8, 10, 12}:
- w = 2: c_K^2 ≥ X_F T_min(F)/4.
- w = 4: K = F(i), ramified only above 2, T ≥ 4: c_K^2 ≥ X_F/2.
- w = 6: K = F(ω), ramified only above 3: c_K^2 ≥ X_F T_3(F)/12.
- w = 8, 10, 12: K = Q(ζ8), Q(ζ5), Q(ζ12): c_K = 2.219, 1.809, 1.551 (§4).
So c_K^2 ≥ L(F) := X_F · min(T_min(F)/4, 1/2, T_3(F)/12) in the first three cases.
(i) d_F ≤ 500: for each of the 153 fundamental discriminants 5 ≤ d ≤ 500, L(F) was computed with
`qfbclassno`, `quadregulator` (unconditional) and the splitting of 3, 5, 7, 11, 13: the minimum is
L = 1.382 at d_F = 73 (`quartic_bound.log`).
(ii) d_F > 500: h_F R_F = sqrt(d_F) L(1,χ_d)/2 ≤ sqrt(d_F)(log d_F + 2)/4 (Hua's bound L(1,χ) ≤ (1/2) log d + 1
[SOURCE-CLAIM, classical; Louboutin has sharper forms]), and min(T_min/4, 1/2, T_3/12) ≥
(t(3)t(5)t(7)t(11)t(13))^2 = 0.0973 (worst case: 3, 5, 7, 11, 13 all split in F and all ten primes ramify
in K). So L(F) ≥ 0.0973 · 128 sqrt(d)/(π^3 (log d + 2)), which is 1.093 at d = 500 and increasing.
Hence c_K^2 ≥ 1.093 in all cases. ∎

Remarks. The proof also shows c_K -> ∞ along any sequence of distinct quartic CM fields. To prove that
Q(ζ12) is the minimum one would enumerate, for the finitely many F with L(F) < 2.41, the finitely many K
with X_F T(K)/(Qw) < 2.41 (ray class fields with prescribed small ramification); not done, the scan of §4
is the evidence [COMPUTED]. Non-CM quartic fields: by (2.3) with λ = 1 the analogue of (2.2) is
c_K^2 = 4^(1-r) (4/π^2) sqrt|d_K| h_K R_K E/(h_F R_F)^2 [HEURISTIC formula]; compared with a CM field over the
same F with the same ramification and class number ratio, c_K^2 is larger by the factor (π/8)·Q·w·R_K/R_F,
where R_K/R_F is essentially the logarithm of a relative unit (bounded below by an absolute constant;
about 6.8 for x^4 - 2 against Q(ζ8)); the three computed examples are ≥ 4.6 at every n tried. I did not prove a uniform bound in the non-CM case.

### 5.3 General degree  [PROVED for the formula constant, given two cited bounds]

From (2.2), with t(𝔭) as above (still ≥ 1 unless 𝔭 is odd of norm ≤ 13; at most g primes above each rational
prime), h^- ≥ 1, E_inert ≥ 1, Q ≤ 2:
T(K) := 4^(1-r) sqrt(N𝔡) E_ram = 4 Π t(𝔭) ≥ 4 (t(3)t(5)t(7)t(11)t(13))^g = 4 (0.3118)^g, so
c_K^2 ≥ (4/(π w)) (0.397)^g d_F/(h_F R_F), and explicitly

    c_K^2  ≥  (4/(π w)) · (0.397)^g · sqrt(d_F) / ( e·log d_F / (4(g-1)) )^(g-1),

using h_F R_F = ρ_F sqrt(d_F)/2^(g-1) and Louboutin's bound ρ_F ≤ (e log d_F/(2(g-1)))^(g-1) [SOURCE-CLAIM:
S. Louboutin, J. Number Theory 85 (2000), from memory]. With rd = d_F^(1/g) the right side is at least
(4/(π e w)) (0.584 sqrt(rd)/log rd)^g · 0.68 log rd. Consequences:
(a) for fixed g, c_K -> ∞ as d_F -> ∞, and for fixed F as N𝔡 -> ∞ (T(K) ≥ 4 (0.3118)^g Π_{N𝔭 ≥ 16} sqrt(N𝔭)/4):
**for each g only finitely many CM fields of degree 2g have c_K below any given bound**, effectively.
(b) 0.584 sqrt(rd)/log rd > 1 as soon as rd ≥ 41; Odlyzko's unconditional bound gives rd ≥ 60.8 - o(1) for
totally real fields as g -> ∞ [SOURCE-CLAIM], and w ≤ 4g^2 (φ(w) | 2g). So c_K -> ∞ exponentially in g and
**c_K > 1 for all g ≥ g_0**. I did not compute g_0 (it needs Odlyzko's tables for finite g); for
3 ≤ g < g_0 this crude bound does not decide (it is weak when 3, 5, 7, 11, 13 split completely in F and
ramify in K, which itself forces a large d_F; not exploited). [The bound is far from the truth: the
smallest sextic and octic values found are 4.3 and 10.7.]

### 5.4 Answer to (c)

No field of degree ≥ 4 was found with c_K < 1.55 = 2.2 c_0; for quartic CM fields c_K > 1.045 is proved (for
the formula constant), for imaginary quadratic fields only Q(√-3) and Q(i) are below 1; in degree 2g ≥ 6
it is proved for g ≥ g_0 and supported by examples in between; for non-CM fields the geometric prefactor in (2.3) is larger by π/2 per
Lorentzian place (diamond window) and by 2π per complex place of F, and every example is ≥ 4.6 (finite n)
resp. ≥ 5.0 (formula). **Higher-degree arithmetic structure of model-set type costs at least a factor 2.2
in distances; it cannot produce an extremizer, nor even a set satisfying Price's hypothesis.**
What this does not cover: (1) the formula's Step 4 is not written as a proof; (2) lattices that are not
ideals of the maximal order; (3) subsets of model sets of density bounded away from 0 and 1 (§6): that is
where the open problem sits.

## 6. Dense subsets

### 6.1 Density close to 1  [PROVED]

**Lemma 6.1.** Let M be a finite subset of an abelian group, S ⊂ M, |M \ S| ≤ ηn, n = |M|. If
ν(z) := #{u in M : u + z in M} > 2ηn then z in S - S.
Proof. The ν(z) pairs (u, u+z) are distinct and each removed point lies in at most two of them. ∎

**Proposition 6.2.** Let M = M(𝔞, R) as in §1, S ⊂ M with |S| ≥ (1-η)|M|, and τ in (0,1) such that
ν(z) > 2η|M| for all z in 𝔞 ∩ W_{2(1-τ)R}. Then D(S) ≥ #N(𝔞 ∩ W_{2(1-τ)R} \ 0). As Π R_j -> ∞ one may take any
τ > (2η)^(2/(3g)) (fixed η), and then, given the asymptotics of §2,

    D(S) ≥ (1-τ)^(2g) (1 - o(1)) D(M) ≥ (1 - 2g (2η)^(2/(3g)) - o(1)) D(M).

Proof. First statement: Lemma 6.1 and Prop. 1.1(a). For the second, ν(z) = #(𝔞 ∩ W_R ∩ (W_R - z)) =
(1+o(1)) |M| Π_j λ(|σ_j z|/2R_j), where λ(t) = (2/π)(arccos t - t sqrt(1-t^2)) is the normalized area of the
intersection of two unit discs at distance 2t (lattice points in a product of lenses, balanced by a unit
as in Prop. 1.1(c)). λ is decreasing and λ(1-τ) ≥ τ^(3/2) on [0,1] (checked numerically on a grid; the ratio
is 1.20 at τ -> 0 and 1 at τ = 1). So ν(z) ≥ (1+o(1)) τ^(3g/2) |M| > 2η|M|. ∎

For g = 1 the loss is O(η^(2/3)); the truth is presumably η (shrink the disc). The exponent degrades with g
because a difference vector near the corner of the polydisc has few representations.

### 6.2 Fixed density δ < 1: what elementary arguments give

Let S ⊂ M, |S| ≥ δ|M|. Then S - S ⊂ 𝔞 ∩ W_{2R} and |S - S| ≥ |S| ≥ δ 4^(-g) #(𝔞 ∩ W_{2R}), and
D(S) = #N(S - S \ 0) ≥ |S - S| / max{ r(N(z)) : z in S - S outside an exceptional set of size ≤ |S|/2 },
where r(δ') = #{z in 𝔞 ∩ W_{2R} : N(z) = δ'} ≤ w · #{integral ideals of K of norm (δ')}.
- Cauchy-Schwarz: Σ_δ' r(δ')^2 ≍ n log n, so D(S) ≫ δ^2 n/log n. [standard]
- Normal order [PROOF-DRAFT; the Turán-Kubilius step for N(z), z in a box, is not written]: for all but
  o(n) of the z in the box, N(z) has (1+o(1)) log log x split prime factors and r(N(z)) =
  (log x)^(log 2 + o(1)). Hence **D(S) ≥ δ n (log n)^(-log 2 - o(1))**, exponent 0.693 instead of 1.
- The truth for M itself has exponent 1/2 because the norms δ' that make up D(M) are those with about
  (1/2) log log x split prime factors, and the lattice points z above them are a proportion
  (log x)^(-0.153...) of the box (exponent (1/2) log(1/2) - 1/2 + 1). To get the exponent 1/2 for S, let alone
  the constant, one must show that S - S meets this sparse set of "arithmetically atypical" differences in
  proportion. That is a Sárközy-type statement about difference sets of dense sets hitting a
  multiplicatively defined sparse set, with a sharp constant.
- It **contains the sharp-constant Erdős problem in Z[ω]**: for K = Q(ω) the statement
  "D(S) ≥ (c_0 - o(1)) |S|/sqrt(log |S|) for S ⊂ disc ∩ Z[ω] of density δ" is the assertion that discs are
  asymptotically optimal among subsets of the triangular lattice, which is open (it is not implied by
  Moree-Osburn, who compare full lattices only, nor by the n/sqrt(L) lower bound of the manuscript, which
  has no constant).
- Subsets of the form M ∩ (sublattice) or M ∩ (smaller window) are again model sets: ideals give the same
  c_K, sub-windows too; non-ideal sublattices are expected to be worse (Z[√-3] ⊂ Z[ω]: same distances,
  half the points).

### 6.3 The conjecture and what it gives

**Conjecture MS(θ) [CONJECTURE] (sharp Erdős problem in a model set, with loss θ ≤ 1).** For every
conjugation-stable number field K ≠ Q, every fractional ideal 𝔞 (or full-rank lattice in K), every δ > 0
and every sequence of balanced radii with Π R_j -> ∞: every S ⊂ M(𝔞, R) with |S| ≥ δ|M(𝔞,R)| satisfies

    D(S) ≥ (θ c_K - o(1)) · |S| / sqrt(log |S|),

the o(1) depending on K, 𝔞, δ only. MS(1) says that windowing is the optimal way to choose a subset of a
model set. (For non-ideal lattices read c_K as the constant of that lattice, ≥ that of its field.)

**Proposition 6.3 [PROVED from the stated inputs].** Assume:
(B) [box theorem, in the form Investigator B extracts from the manuscript; CONDITIONAL] there are c' > 0 and
T* such that every sufficiently large P with D(P) ≤ n/sqrt(log 2n) has a subset S, |S| ≥ c'n, inside a box of
parameter ≤ T* (so K(S) ⊂ K_box with degree and discriminant bounded, and S ⊂ M' := (1/m)𝔞 ∩ W with
|M'| ≤ C(T*) n, m = lcm(1..e^{T*}));
(MS) Conjecture MS(θ) for the (finitely many) fields K_box that can occur;
(C) θ · c' · c_K > c_0 for every K of degree ≥ 4 that can occur (by §5: c_K ≥ 1.045 for quartic CM, so
θ c' > 0.675 suffices there; with the computed minimum 1.551, θ c' > 0.455).
Then for all large k every k-extremizer P has F(P) = Q (Target 4). If moreover θ c' c_K > c_0 for
K = Q(i) and the other imaginary quadratic fields, i.e. θ c' > 0.725, then K(P) = Q(√-3): **P is similar
to a subset of the triangular lattice** (Targets 5-6, the Erdős-Fishburn conjecture for large k).
Proof. P extremal gives D(P) ≤ (c_0 + o(1)) n/sqrt(log n) (phase 1, Prop. 1.5), so (B) applies. S has density
≥ c'/C(T*) in M' (|M'| ≤ (2π)^g e^{T*} m^{2g} n(1+o(1)) from the volume condition of the box), and K(S) = K_box
for large n, because a proper affine subfield line a + bK_1 meets the balanced model set M' in o(|M'|)
points. So D(P) ≥ D(S) ≥ (θ c_K - o(1)) c' n/sqrt(log n) with K = K_box. Hence θ c' c_K ≤ c_0, which by (C) excludes every
field except Q(√-3) (resp. except imaginary quadratic fields). Finally |S| ≥ c'n > 2D(P), so by field
robustness (phase 1, Prop. 1.7) K(P) = K(S). ∎
With B's reading c' = 0.9: θ > 0.51 for quartic fields (0.75 with the proved bound 1.045), θ > 0.805 to
exclude Q(i). So Target 4 needs MS only "up to a factor two"; Target 5 needs it to within 20%.

## 7. Task 2: local features that force CM type or a quadratic field

### 7.1 Lorentzian places  [PROVED]

Recall (phase 1, Prop. 1.2): F = F(P) is generated by ratios of squared distances; for a nondegenerate
triangle T ⊂ P with normalized squared sides a, b, c in F, h(T) = 2ab + 2bc + 2ca - a^2 - b^2 - c^2 = 16 Area^2 lies
in q·(F^×)^2 and K = F(sqrt(-h(T))).

**Proposition 7.1.** (a) A real place ρ of F is of CM type (K complex above ρ; Euclidean conjugate) iff
ρ(h(T)) > 0 for one, equivalently every, nondegenerate triangle T of P; it is Lorentzian iff ρ(h(T)) < 0.
(b) There is no equilateral triangle in the Lorentzian plane: three points of R^{1,1} cannot have three
equal nonzero intervals.
(c) If P contains a nondegenerate triangle T whose squared sides have rational ratios, then
K(P) = F(P)(√-m) with m the squarefree part of the positive rational h(T)/a^2; K has no real place, i.e.
**P has no Lorentzian conjugate**, and K is CM iff F is totally real. For an equilateral triangle m = 3
(K contains ω); for a right isosceles triangle m = 1 (K contains i); for a triangle similar to a triangle
of Z[√-m'] it is m'.
Proof. (a) K = F(sqrt(-q)), q in h(T)(F^×)^2, so ρ(q) and ρ(h(T)) have the same sign. (b) In null coordinates
let a = u_1-u_2, b = u_2-u_3, c = v_1-v_2, d = v_2-v_3; ac = bd = (a+b)(c+d) = δ ≠ 0 gives ad + bc = -δ, and with
c = δ/a, d = δ/b: a/b + b/a = -1, i.e. t^2 + t + 1 = 0 for t = a/b, no real solution. (Equivalently h = 3a^2 > 0
and (a).) (c) h(T)/a^2 is a polynomial in the ratios, a positive rational, so q in m(F^×)^2 and
ρ(q) = m ρ(·)^2 > 0 at every real place. ∎

Consequences and limits. (1) An extremizer that contains one equilateral triangle (all lattice
extremizers do; heuristically all large ones) has only Euclidean and complex conjugates; the "Lorentzian"
half of hypothesis (CM) of Theorem R is then free. (2) What remains of (CM) is "F totally real", and **no
local feature of this kind can give it**: the model sets of K = splitting field of x^3 - 2 (F = Q(2^(1/3)),
one complex place) are O_K-modules containing ω, hence full of equilateral triangles and hexagons, and
have D ≍ n/sqrt(log n) [HEURISTIC, (2.3)]; only the constant (18.6 against 0.70) separates them.
[COMPUTED constant, §4]
(3) I could not prove that a near-extremal set must contain an equilateral triangle, or any triangle with
rational side ratios (the square-lattice disc, 0.973 < 1, has no equilateral triangle). Counting gives
many isosceles triangles (≥ n^3/(2D)) but no rational ratio. [no result]
(4) If P contains both an equilateral and a right isosceles triangle then √3 in F, so F ≠ Q.

### 7.2 A lattice piece of size > 2D forces the lattice  [PROVED]

Definitions. An **equilateral family** on S ⊂ C is a set 𝒯 of equilateral triangles with vertices in S
(any side lengths) such that every point of S is a vertex of some triangle of 𝒯; it is **edge-connected**
if the graph on 𝒯 joining two triangles that share two vertices is connected. Call S a **triangular
piece** if it has an edge-connected equilateral family. More generally S is a **rational piece** if all
ratios of squared distances within S are rational (F(S) = Q) and S is not collinear.

**Lemma 7.2.** A triangular piece S is contained in a + (b-a)·Q(ω) for any two of its points a, b; so
K(S) = Q(√-3), and S is similar to a subset of the triangular lattice.
Proof. If {a,b,c} in 𝒯 then c = a + (b-a)(-ω) or its mirror, in a + (b-a)Z[ω]. A triangle sharing two
vertices p, p' in a + (b-a)Q(ω) has its third vertex in p + (p'-p)Z[ω] ⊂ a + (b-a)Q(ω). Induct along the
connected graph; every point of S is reached. (Side lengths may differ from triangle to triangle, hence
Q(ω) and not Z[ω]; a finite set in Q(ω) is similar to a subset of Z[ω].) ∎

**Theorem 7.3.** Let P be a finite planar set and S ⊂ P with |S| > 2D(P) - D(S) + 1 (in particular if
|S| > 2D(P)).
(a) If S is a triangular piece, then P is similar to a subset of the triangular lattice.
(b) If S is a rational piece, then F(P) = Q: P is similar to a subset of Z[√-m], with m the squarefree
part of h(T)/a^2 for any nondegenerate triangle T of S.
(c) In general K(P) = K(S).
Proof. (c) is phase 1, Prop. 1.7 with its Corollary (3) (reviewed by R: CORRECT-AFTER-FIX; the bound
|S| ≤ 2D(P) - D(S) + 1 when K(S) ≠ K(P) stands). (a), (b): K(P) = K(S) is Q(√-3), resp. Q(√-m), and
phase 1, Prop. 1.4 converts the field into the lattice. ∎

**Corollary 7.4 (a local form of Erdős-Fishburn).** For k ≥ k_0: if a k-extremizer P contains a triangular
piece with more than 2k points, then P lies in the triangular lattice up to similarity; 2k ≤
(1.41 + o(1)) n/sqrt(log n), a vanishing proportion of P. So **Targets 4-6 for large k follow from:
(L) every large extremizer contains a triangular piece of more than 2k points** (resp. a rational piece,
for Target 4).

Relation to Theorem R. Theorem R needs (A) + (CM) + (U) + (E), global statements about P, its twins and its
pattern automorphisms. Theorem 7.3 needs none of them, not even that K(P) is a number field: (L) is a local
structural statement, and the passage from the piece to all of P is the circumcentre argument. With the
box theorem: the box set S (≥ c'n > 2D points) is a piece in K_box, so K(P) ⊂ K_box (B's use); Theorem 7.3
adds that it suffices to find, inside P, 1.41 n/sqrt(log n) points forming a triangular piece. (L) is
consistent with all lattice extremizers for k ≤ 8 (they are triangular pieces with the minimum distance:
phase 1, Lemma 2.5) and false for the polygonal extremizers with k ≤ 6, as it must be.

## 8. For the reviewer / open points

1. §2 Step 4 (Hecke characters, boxes) and the normal-order steps (Step 3, §6.2) are standard but not
   written; everything called c_K "for model sets" inherits [PROOF-DRAFT]. The numerical agreement (nine CM
   fields, r = 0, 1, 2, h = 1, 2) is the check on the factor 2^(1-r) and on (2.2).
2. `bnfinit` was used without `bnfcertify` in `cK_formula.gp`/`cK_scan.gp` (class numbers and regulators
   are GRH-conditional there in principle; all fields are tiny). The proof of Theorem 5.1 uses only
   `qfbclassno` and `quadregulator`, plus the three exact cyclotomic values, which do depend on `bnfinit`
   for Q(ζ5), Q(ζ8), Q(ζ12) (class number 1, classical).
3. Hua's and Louboutin's bounds and Odlyzko's 60.8 are quoted from memory [SOURCE-CLAIM]; Theorem 5.1 needs
   only Hua's, with a 9% margin at d = 500 (any bound L(1,χ_d) ≤ 0.55 log d + 1 would do).
4. Non-CM formula (2.3): [HEURISTIC]; numerics approach it from below as predicted, with the diamond
   window. A proof that non-CM fields are never better than CM ones is missing (needs a lower bound for
   relative regulators); not needed if Prop. 7.1(c) applies.
5. Odoni's theorems should be read in the originals (paywalled here) to turn Step 3 into a citation.
6. Not done: g_0 in §5.3; enumeration of quartic fields near the minimum to certify Q(ζ12) as the minimizer;
   lattices over non-maximal orders; windows varying with n.

## 9. Files (`../code/C/`)

- `cK_core.gp`, `cK_formula.gp` -> `cK_formula.log`: formula constants of §4 (`gp -q -s 400000000 cK_formula.gp`).
- `cK_scan.gp` -> `cK_scan.log`: extra sextic/mixed-signature fields; scan of 4496 quartic CM fields.
- `quartic_bound.gp` -> `quartic_bound.log`: the finite check in Theorem 5.1 (`gp -q quartic_bound.gp`).
- `model_enum.py`, `run_enum.sh` -> `enum_logs/*.log`, `model_enum.log`: all enumerations (about 15 min on 3 cores).
- `fit_enum.py` -> `fit_enum.log`: extrapolations of §4.
- Phase 1: `model_sets.py`, `pattern_aut*.py`.

References (status): Bernays 1912 (classical); Odoni, Mathematika 22 (1975) 71-80 and J. Number Theory 10
(1978) [refereed; abstracts only seen]; Moree-Osburn, L'Enseignement Math. 52 (2006) [refereed]; Hua 1942 /
Louboutin 2000 [refereed, from memory]; Odlyzko's discriminant bounds [refereed, from memory]; Price,
Hexagon 2612.03581v1 [unrefereed].
