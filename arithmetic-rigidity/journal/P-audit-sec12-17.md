# P-audit: Price / GPT-6.3 Astra manuscript, §§12–17 (Part II, second half)

Referee audit of `/tmp/price/src/89-proof.tex` (Hexagon 2612.03581v1), lines 4081–5469.
Sections: §12 `sec:residues`, §13 `sec:normalization`, §14 `sec:symmetries`, §15 `sec:large-classes`,
§16 `sec:large-orders`, §17 `sec:small-classes`. Inputs taken as given: §2 (incidence bounds
`eq:incidences-1..9`), §5.1–5.2 (`eq:addition-1..5`), §11 (`sub:local-1` hypotheses, Prop. `thm:local`,
`eq:local-1..7`). Written progressively; verdict scale VERIFIED / PLAUSIBLE / GAP / ERROR.

Status: COMPLETE (see §9 for the overall assessment).

## 0. Standing hypotheses (from §11.1, lines 3786–3840) that the whole segment runs on

- `P ⊂ K`, K conjugation-stable number field; `L = log 2n`; a loss parameter `S → ∞`, `S ≤ L`, `w = log S`;
  `H ≤ L^{0.005}` with `w^C = o(H)` for all fixed C; `K_0 = exp(L^{0.15})`.
- **Rectangle bound (RB).** If the nonzero segments of a union of ≤ exp(H^20) disjoint rectangles
  `A×B ⊂ P²` have area ≥ S^{-0.02}, then the number of comparisons (ordered pairs of equal-length segments)
  among them is > n³ L S^{-0.60}.
- **This is the only form in which the distance hypothesis enters §§11–17.** First use: `S = L`,
  `H = L^{0.005}`; RB follows from Cauchy–Schwarz and `D(P) ≤ n/√L` (line 3800): a set of segments of area
  α has ≥ α² n⁴/D ≥ α² n³ √L comparisons, and `S^{-0.04} √L > L S^{-0.60}` for S = L (L^{0.46} > L^{0.40}).
  Second use: `S = T^G`, `H = T^{10}`, RB from Prop. `thm:rectangles` (§24).
- Constant-tracking remark for the campaign's B'[c1,c0]: with `D ≤ c1 n/√L` Cauchy–Schwarz gives
  ≥ α² n³ √L / c1 comparisons, so RB holds for any fixed c1 (even c1 = L^{0.05}); **nothing in §§12–17 needs
  ε = D√L/n → 0 or c1 < 1** (checked section by section below; every use is through RB with polynomial
  slack in S).

## 1. §12 Tests at the first residues (lines 4081–4242)

### Statement (Prop. `thm:residues`)
Under §11.1 with ≤ S^C disjoint rectangles ρ = A_ρ×B_ρ of total area ≥ S^{-0.002}, each with affine
normalisations making both sides integral and all cross-differences units in the listed local coordinates:

1. *Large characteristics* (setting 2: one scalar coordinate, arbitrary residue field, A_ρ of constant
   first residue): then p ≤ S^{A(C)}. (I.e. such a rectangle system cannot exist at a place over p > S^{A(C)}.)
2. *Joint test* (setting 1: f log p ≤ √H; fixed list of distinct rational primes p_i ≤ S^B, one place
   each, both coordinates z, z̄ there): some rectangle of area ≥ S^{-C-3} has ≥ half its first side on which
   every joint class (one first residue per prime, any sublist) has size ≤ n S^{C_0(C)}/∏p_i.

Used by: §13.1 (large-characteristic test, twice, C = 100 and C = D_*), §17.1–17.2 (joint test, via
`eq:residues-1`), §23 (`sec:box-differences`).

### Line-by-line

- 4107–4118 progression from `eq:addition-3` (Sanders), rank k + log 2|A| ≪_C (1+w)^7; long generator
  M_j ≥ M (M = ⌈e^{√H}⌉ in setting 2; M = ∏ p_i ≤ S^{Bb} in joint test). Each coordinate sees a nonzero long
  generator or H_0 element, else projection has log-size ≤ log|A| + k log(5M) = O(w^7 √H) = o(H) < 3H.
  **VERIFIED** (uses w^{14} = o(H), and "each single-coordinate projection ≥ 3H" from Prop. 11).
- 4120–4133 parent/child depths and `eq:residues-2`: N children at zero parent in π_+𝔅 ⇒
  |π_+X|/|π_-X| ≥ N S^{-O(1)}. Re-derived: one representative per parent plus the N children gives
  N|π_-X| distinct elements of π_+(X + 2X − 2X), bounded by the projected sum estimate of §11.5.
  Version with 𝔅 + s𝔅 needs |X − sX| ≤ S^{O(1)}|X| and s diagonal (commutes with π_±). **VERIFIED**.
- 4135–4148 omission of light parents (mass < S^{-E}/|π_-X|), child fraction ≤ S^{O(1)}/N from
  `eq:local-6` + `eq:residues-2`; `eq:residues-3` from `eq:local-3` on both source sides and Cauchy–Schwarz.
  **VERIFIED** (given `eq:local-3`; I re-checked that the partition "target digit − G_0·source digit" is
  fixed before the motion and that parent count e^{O_b(H)} ≤ K_0^{0.1}).
- 4150–4158 setting 2: ≥ min(M,p) children (multiples a·δ, δ ≠ 0 in char p, |a| ≤ M); second sides carry
  ≤ S^{O(1)} first labels, hence ≤ S^{O(1)} first-residue multipliers per rectangle pair; RB on surviving
  rectangles gives min(M,p) ≤ S^{O_C(1)}. **VERIFIED**. Distance hypothesis enters here through RB
  (≤ S^C rectangles, area ≥ (1−o(1))S^{-0.002}).
- 4162–4168 product of the V_i attained by 𝔅 at zero parent (CRT on long coefficients, H_0-image is a
  product because the p_i are distinct). **VERIFIED**; needs *distinct rational* primes, which is assumed.
- 4170–4182 s = G_{g_0}^{-1}G_g has first residues (v_i, v_i^{-1}) (affine scale factors cancel; u, ū = u^{-1});
  atom probabilities ≤ S^{O(1)} q_I^{-1/2}. **VERIFIED**.
- 4184–4190 one-dimensional V_i preserved only if v_i = ±1; union bound over sublists (4^b ≤ S) gives an s
  whose preserved one-dimensional set has prime product ≤ S^{O(1)}. **VERIFIED**.
- 4192–4201 with 𝔅 + s𝔅: N ≥ S^{-O(1)} q_I², hence `eq:residues-4` max atom ≤ S^{O(1)}/q_I. **VERIFIED**.
- 4205–4215 support of s_I ≤ S^{O(1)} r_I² ⇒ `eq:residues-5` q_I ≤ S^{O(1)} r_I². **VERIFIED**.
- 4217–4241 collision argument. Lower bound by collision probability of a − s z (support ≤ S^{O(1)} r_{J_0});
  upper bound by exact zero set I. Algebra re-derived: r_I ≤ S^{O(1)}, q_I ≤ S^{O(1)}, q_{J_0}/r_{J_0} ≤ S^{O(1)},
  so r_I ≥ q_I S^{-O(1)} for every I ⊆ J; `eq:local-6` gives `eq:residues-1`. **VERIFIED**.

Sanity: Z[i]-disc, split primes: joint classes have mass 1/q — consistent, sharp. The two-cluster set
pΛ ∪ (1+pΛ) violates conclusion 1 for huge p, and indeed has ≫ n distances (cross differences ≡ −1 mod p
have essentially distinct norms), so RB fails for it. Consistent.

Section verdict: **VERIFIED conditional on §11** (Prop. `thm:local`, `eq:local-3`, `-6`, `-7`). Exponent
C_0(C) is honestly independent of B and list length (only 2^b, 4^b ≤ S absorbed).

## 2. §13 Common integral coordinates with small first classes (lines 4244–4426)

### Statement (Prop. `thm:normalization`)
Under §11.1; B ≥ 100 fixed; any finite list of places over p > S^A (A = A(B)); and either (i) RB holds for
arbitrary segment sets (true when S = L, D ≤ n/√L, by Cauchy–Schwarz) or (ii) #places and residue field
sizes ≤ exp(H^12). Then there are affine changes of z and z̄ at each place and ONE set P_0 ⊂ P,
|P∖P_0| = O(n S^{-0.0003}), on which all new coordinates are integral and every single first-residue class at
every listed place has mass ≤ S^{-B}.

Used by: §15 (Prop. `thm:large-classes` starts from P_0), §16, §23.

### Line-by-line
- 4273–4281 `eq:normalization-1` from `eq:incidences-8` + Cauchy–Schwarz against k_g. **VERIFIED**.
- 4285–4309 (§13.1) smallest ball with ≥ n/10 points; exterior < n S^{-0.001}; heavy children
  (mass > S^{-D_*}) total < n S^{-0.001}. Re-derived: light shells (mass ≤ S^{-100}) × inside is ONE rectangle;
  shell-order difference is fixed by the multiplier, parts of area ≤ S^{-100}, so RB gives light-shell area
  < S^{-0.02}; then inside × (each of ≤ S^{100} heavy shells), rescaled to the shell depth, is a setting-2
  system of area ≥ S^{-0.002}, contradiction with the large-characteristic test (C = 100). Children:
  child × rest of ball, ≤ S^{D_*} rectangles, C = D_*. **VERIFIED** (A must exceed A(100), A(D_*); stated).
- 4311–4319 `eq:normalization-2`. **VERIFIED**.
- 4323–4335 (§13.2) ordered removal; length sets of different groups are disjoint because
  ord_v(a_Z a_Y |x−y|²) < 0 on group i and ≥ 0 on all later groups. Re-derived, including the point that later
  first points and the final remainder all lie in N_i. **VERIFIED**. (Nice use of the squared length as a
  product of the two local coordinates.)
- 4337–4341 rectangle budget ≤ exp(H^12)(1+2exp(H^12)) ≤ exp(H^20). **VERIFIED**.
- 4343–4346 small groups (α_i ≤ S^{-100}): first match in ∪ C_i×C_i, area ≤ S^{-100}. **VERIFIED**.
- 4350–4370 three alternatives at a big group: (1) non-unit multiplier forces a source residue on
  integral matches; (2) unit multipliers, light coset of x (or x') prescribed by the swapped motion;
  (3) heavy coset pair fixes the first-residue multiplier u_0, partition by residue of Z(y') − u_0 Z(y).
  Case analysis is exhaustive; partitions are fixed before the motion. **VERIFIED**.
- 4378–4388 total S^{100}·[S^{-250} + S^{2000}(S^{-D_*/4}+K_0^{-1/8})] ≪ S^{-2}, contradiction with RB at area
  ≫ S^{-0.0003}. **VERIFIED**.
- 4392–4425 (§13.3) heavy residues. A class of mass > S^{-B} among current points is a heavy child, so each
  removal ≤ 4n S^{-0.001}; ≤ S^B groups. Target differences are units at the source place because the product
  (= scaled squared length) is a unit and both factors are integral on P_1. Light target class
  (≤ S^{-D'}): residue of x' fixed by motion and source class; heavy target class: swapped match y ↦ x' has
  mass ratio > S^{D_*−D'}, `eq:addition-5` + singleton estimate. Exponents: D'/4 = 25(B+10) > B+10,
  (D_*−D')/4 > B+10. **VERIFIED**.

Where D(P) enters: only via RB (single rectangle, ≤ S^{100}, ≤ S^{D_*} rectangles in §13.1; arbitrary unions in
§13.2–13.3 under condition (i), which is the Cauchy–Schwarz form needing D ≤ n/√L — any D ≤ L^{0.05} n/√L
would do).

Section verdict: **VERIFIED conditional on §§11–12**.

## 3. §14 Partial affine symmetries (lines 4428–4763) — self-contained finite-field lemma

### Statement (Lemma `thm:symmetries`)
F_1..F_m finite fields of distinct characteristics p_i ∈ [P, P^{1.1}] (arbitrary degrees), R = ∏F_i,
G = ∏Aff(F_i), m fixed, P → ∞. P^{0.8} ≤ r ≤ P^{2m}. a, b ≥ 0 on R with ‖a‖_1 ≤ rP^{o(1)}, ‖a‖_∞ ≤ P^{o(1)},
every single-coordinate marginal ≤ rP^{-1+o(1)}, every fibre sum along coordinate i ≤ p_i P^{o(1)} (same
for b). M_J(g) = ⟨g_J a_J, b_J⟩ (marginal sums on J). Then
#{g ∈ G : M(g) ≥ ηr and M_J(g) ≤ 10^{-2m} q_{J^c} M(g) for all J ⊊ [m]} ≤ r P^{o(1)}, for η = P^{-o(1)}.

No distance hypothesis, no number field: pure additive combinatorics. Used once, in §15.2 (line ~4960).

### Sanity examples (mine)
- a = b = 1_A, A = ∏F_{p_i} (prime subfields), r = q: q² maps have M = r but M_J = q_{J^c} M: excluded by the
  projection condition. A = F_{p_1} × box: same. A = box ∏[0,N_i] with N_i ≤ 10^{-2m}p_i: qualifies, and the
  qualifying maps are ≈ r·P^{o(1)} (small translations × few slopes). Bound is sharp and the "proper projection"
  hypothesis is exactly what is needed.

### Line-by-line
- 4482–4498 selected directions: |𝒱_i| ≤ 2P^{ε+o(ε)}; diagonal ≤ rP^{-1+o(1)}, off-diagonal sum over all
  directions ≤ ‖a‖_1 · max fibre / p_i. **VERIFIED**.
- 4500–4517 `eq:symmetries-3`. Spectral argument re-derived: on characters trivial on ≤ 1 selected direction per
  coordinate the product operator is the 0/1 projection; exceptional part ≤ rP^{-1+o(1)} via
  ‖E_{V+W}a‖² ≤ p_i^{-2}‖a‖_1·max fibre. **VERIFIED**.
- 4519–4534 `eq:symmetries-4` ⟨gf,b⟩ ≥ M(g)/2. Re-derived the expansion; their D is the set of coordinates of
  I where inequality is allowed; every term other than D = I carries q_{I∖D}^{-1} ≤ P^{-1}; total over I is
  ≤ (2^m 10^{-2m} + o(1)) M(g). **VERIFIED** (this is where the projection hypothesis, including J = ∅, is used).
- 4538–4574 iteration S_j, proportion P^{-o(ε)}, sizes ≤ r²P^{o(1)} (two matches differing in every coordinate
  determine g), diagonal choice of slowly growing h, a step with |S_{j+1}| ≤ |S_j|P^{o(1)}. **VERIFIED**
  (standard; thresholds degrade like η^{2^h}, fine for h → ∞ slowly).
- 4576–4589 Tao's non-commutative BSG ⇒ approximate group H, 𝔅 ⊂ x_0H ∩ S_j. **PLAUSIBLE→VERIFIED given the
  citation** (see §8 below for the citation check). Symmetry S_j = S_j^{-1} holds for j ≥ 1.
- 4593–4609 translations T = H⁴ ∩ N, coverings, the commutator trick at i ∉ I (commutator
  (u−1)d − (v−1)c checked by hand). **VERIFIED**.
- 4611–4646 slopes act on T; `eq:symmetries-6`; sum–product growth in E_i (Bourgain–Katz–Tao-style pivot
  argument, both cases re-derived, (|A|^{-2}+|E|^{-1})^{-1}); every element of E_i has a bounded expression.
  **VERIFIED**.
- 4648–4661 separating coordinates: no unital ring homomorphism between fields of different characteristic.
  **VERIFIED**; this is where *distinct* characteristics is essential.
- 4663–4683 pure translations D_i at i; |D_i| ≤ p_iP^{o(1)} from the fibre bound; hence E_i = F_{p_i}.
  **VERIFIED**.
- 4687–4762 Fourier count on V-cosets: cost of replacing f by f_* is ≤ m r P^{-ε/3+o(ε)} (below the
  threshold rP^{-o(ε)}: the reason for two accuracies); Parseval identity `eq:symmetries-8` re-derived;
  discarding small cosets with the three bounds R ≤ b_Xb_Y, a_Xb_Y, b_Xa_Y; freeness on full-support
  frequencies; triple count D ≤ (r/v)P^{o(1)}. **VERIFIED**.

Remarks: the hypothesis r ≥ P^{0.8} is not visibly used (harmless). The lemma is qualitative (P^{o(1)}), so
any application needs P → ∞ with m fixed; §15 applies it with P ≥ S^A, S → ∞, m ≤ b. OK.

Section verdict: **VERIFIED** (conditional only on Tao 2008 Thm 5.4). I regard this lemma as correct.

## 4. §15 Bounds for classes in large characteristics (lines 4765–5095)

### Statement (Prop. `thm:large-classes`)
Constants b ≥ 2 fixed, C = 10^7, B = 10^8; any finite set of places over p > S^A (A = A(b)). P_0 = output of
Prop. 13 (∩ spread set of Prop. `thm:spread` in the unrestricted range). X, Y = the two first residues
(of normalised z, z̄) at a place. Intervals [R, R^{1.1}), R = S^A, S^{1.1A}, …

- *Box range* (p ≤ exp(H^10), #places and residue fields ≤ exp(H^12), H^10 ≤ S, K_* = K_0): ∃ U ⊆ P_0,
  |P_0∖U| < nS^{-0.005}, with (1) every single-coordinate class of mass ≤ S^C/min(p,√n); (2) for ≤ b places
  with distinct rational primes in one interval, joint classes (one coordinate per place) of mass
  ≤ S^C/min(q,√n); joint class of both coordinates at one place ≤ 1/(pS^{100}).
- *Unrestricted range* (S = L, H = L^{0.005}, D ≤ n/√L, K_* = √n F^{50}, eligible p ≤ √n F^{-20}):
  ∃ U ⊆ P_0, |P_0∖U| < nL^{-0.02}, with (1); a decomposition U = U_1 ⊔ … ⊔ U_N ⊔ U_{N+1} (one group per
  interval) such that (2) holds on U_{≥j} for intervals before j, and
  Σ_{K_* ≤ k_g ≤ n/R^{0.5}} k_g(U_j)² ≪_b n³ L S^{-30} (`eq:large-classes-1a`), either orientation.

Used by: §16 (immediately), §23 (`sec:box-differences`, box range).

### Line-by-line
- 4797–4802 reciprocal multipliers for direct and reversing motions in normalised coordinates (I checked the
  reversing case: multipliers (a_Z u/a_Y, a_Y ū/a_Z), product 1); nonunit ⇒ one input and one output residue
  constant on matches. **VERIFIED**.
- 4838–4845 `eq:large-classes-2`. **VERIFIED** (given §2, §9 for reversing motions).
- 4862–4864 ranges; in box range n/K_0 ≤ n/R^{0.5} since R ≤ exp(H^10) ≤ exp(L^{0.05}). **VERIFIED**.
- 4875–4899 reduction to a pair of dyadic mass ranges and `eq:large-classes-4`. Re-derived every exponent
  (S^{-1004}, S^{-4000}, S^{-8000}); J_*/K_* negligible in both ranges; O_b(S) dyadic ranges uses H^10 ≤ S in
  the box range. **VERIFIED**.
- 4901–4920 `eq:large-classes-5` from the Guth–Katz point–line bound with plane bound n, Hölder with
  ΣN_ρ ≪ n³/k². All four terms re-derived. **VERIFIED**.
- 4924–4930 Test 1 via Stevens–de Zeeuw Thm 4 on D×E ⊂ F_v² (hypotheses |A||L| ≪ p², |A||B|² ≤ |L|³ checked:
  rN ≤ 4p² S^{42000−2C}). Works over arbitrary residue degree since S–dZ is in terms of the characteristic.
  **VERIFIED given citation**.
- 4932–4950 Test 3: reciprocal slopes preserve the form XY; O(r^{10/3}) equal-nonzero-distance pairs via MPPRS
  isosceles bound + Cauchy–Schwarz over apexes; each map uses ≥ ½ r² S^{-16000} ordered pairs of nonzero
  distance (uses individual diffuseness S^{-B}); ⇒ ≪ r^{4/3} S^{16000} maps. Algebra **VERIFIED**; the cited
  "last assertion" of MPPRS Thm 4 for a possibly isotropic form over F_{p^f} with only nonisotropic bases
  counted: **PLAUSIBLE** (see citation check).
- 4952–4992 Test 2 via Lemma 14. Checked: the quantifier juggling (A → ∞, S → ∞ along a counterexample
  sequence, so S^{O_b(1)} = R^{o(1)}); `eq:large-classes-6`; inclusion-minimal I; the M_∅ exclusion
  (r² < rS^{-8000}q 10^{-2m²} because r ≤ 2qS^{1000−C}); all four hypotheses of `eq:symmetries-1` both for
  I = [m] and for the rescaled arrays a_I/q_{I^c}; line count n²S^C/q_I per projected map. **VERIFIED**.
- 4994–4999 final exponents for `eq:large-classes-3` (test 1: S^{1004}·S^{20000−B/4}; test 3 needs
  R^{1/12} ≫ S^{C/12+10^4}; tests 2,3: R^{-0.133}S^{O(1)}). **VERIFIED**.
- 5003–5016 removal rules; ≤ S^{100} first-rule groups, ≤ J_* second-rule groups. **VERIFIED**.
- 5018–5070 `eq:large-classes-7`. Re-derived: (Σe_j)² ≤ 2Σe_jf_j; first-rule: nonunits S^{-B}, units to heavy
  targets by `-3`, to light targets by `eq:addition-5` with ratio S^{800}; second-rule: Σβ^{3/2} ≤ 2√α S^{-100};
  test-3 nonunits α(M³/α)^{1/4} with M = S^C/p. **VERIFIED**.
- 5074–5078 box-range stop: RB on the single rectangle U_0×U_0. **VERIFIED**. (Distance hypothesis via RB.)
- 5080–5088 unrestricted-range stop for test 1: Cauchy–Schwarz ≫ n³L^{0.42} on n²L^{-0.04} segments versus
  n³L^{-29} + n³W + n³L^{0.1}. **VERIFIED given §10.9**. **Direct use of D(P) ≤ n/√L** (and of the spread
  proposition, which itself assumes D ≤ n/√L). With D ≤ c1·n/√L the margin is L^{0.32}; no smallness of c1.
- 5090–5094 no stopping rule for intervals in the unrestricted range; groups U_j may be large; that is why
  §16 works group by group. **VERIFIED**.

Sanity: Z[i]-disc and Q(ζ_12) model sets satisfy (1) and (2) with U = P_0 (model set: differences inside a
class of 𝔭 have |z||σz| ≥ √p with |σz| ≤ 2, giving ≤ O(n/p + 1) points per class). A union of J = S^{10^8}
cosets of 𝔭 with p huge (heavy classes) has comparison count ≈ n³L/p, consistent with `eq:large-classes-3`.

Section verdict: **VERIFIED conditional on §§9–14 and two finite-field incidence citations**.

## 5. §16 Orders in large characteristics (lines 5097–5199)

### Statement (Prop. `thm:large-orders`)
Unrestricted range. 0 < θ < 1/2, at most d ≤ L^{θ/10} places per rational prime. For A = A(θ) and the list of
all (any finite set of) places over p > L^A: apart from O_θ(n² L^{-c_θ}) nonzero segments of U, the vector
(a_ν, b_ν)_ν of orders of the two normalised differences at all listed places takes ≤ exp(L^θ) values per
squared length. Also records `eq:large-orders-1` (binomial moment of the number J of rational primes hit in
an interval) for later use in the box range.

Used by: §18 (`sec:first-doubling`), §23.

### Line-by-line
- 5118–5131 double agreements ≤ n²S^{-100} dΣ1/p; `eq:large-orders-1`. **VERIFIED**.
- 5146–5159 choice ζ = θ/10, b even with ζb/2 > C+50 (b ≈ 2·10^8/θ, fixed); exclusions: double agreements
  n²L^{-98}; > L^{C+10} hits (Markov); J > L^{2ζ} with s = b/2 (product ≤ n^{0.275} ≤ √n):
  count ≤ n²L^{C−ζb/2}(cb)^{b/2}. **VERIFIED**.
- 5161–5174 selected motions: k_g > K_*, l_g > k_g/F^5, and for j ≤ N: k_g > n/R^{0.5} (cost by
  `eq:large-classes-1a` + Cauchy–Schwarz = n³LS^{-15}), l_g > k_g/R^{0.1}. **VERIFIED**.
- 5176–5184 selected motion is unit at all inactive places (ineligible: l_g ≤ √n F^{20}L^C < √n F^{45};
  eligible in intervals ≥ j: l_g ≤ nL^C/R < n/R^{0.6}); < b nonunit primes per interval above n^{1/(2b)}.
  **VERIFIED**.
- 5186–5198 reference segment per length (from §10.9): Σ_ℓ √N_ℓ ≤ √(D(P)·N) — **second direct use of
  D(P) ≤ n/√L** (number of lengths), giving n²L^{-0.2}; log-count O_b(W²L^{3ζ}) < L^θ. **VERIFIED**.

Sanity: Z[i]-disc: number of allocations per norm is ∏(h_p+1) ≈ 2^{ω(N)} = L^{O(1)} ≪ exp(L^θ). Consistent
(the proposition is far from sharp there).

Section verdict: **VERIFIED conditional on §10.9 and §15**.

## 6. §17 Small characteristics and exceptional coordinates (lines 5201–5466)

### Statement (Prop. `thm:small-classes`, and `eq:small-classes-6`)
Under §11.1 (setting 1), A > 1, 0 < ε < 1 fixed, a list of places, ONE over each of some distinct primes
S^ε ≤ p ≤ S^A, f log p ≤ √H, both coordinates z, z̄ at each. There are η < ε/4, β > 0, constants b_0, D
(independent of b): all but ≤ S^{3η} primes are "good"; at a good prime each coordinate has a ball of mass
> 1 − S^{-η} all of whose children have mass < S^{-η}, normalised to the valuation ring; outside O(nS^{-β})
points every point is an outlier (non-integral in a coordinate) at ≤ b_0 good primes; on the retained set
every joint class on ≤ b good primes (one residue per prime, outlier symbol allowed) has mass ≤ S^D/∏p.
Corollary `eq:small-classes-6`: Σ_{x≠y} C(N(x,y), b) ≪_b n² S^D (2Σ1/p)^b, hence apart from O(n²S^{-3}) pairs
both normalised difference orders vanish at all good primes except ≤ S^{γ/3} + 2b_0 positions.

Used by: §18.2 (first doubling; applied ≤ d times, one place per prime each time, S = L) and §23.1.

### Line-by-line
- 5231–5253 no rectangle of area ≥ S^{-1/2000} that is "inside/outside" at b_2 primes: light order-vectors
  (mass ≤ S^{-20}) removed by `eq:normalization-1` + RB (one rectangle); ≤ S^{40} refined rectangles of area
  ≥ S^{-0.002} with unit cross-differences after rescaling to the common ball; `eq:residues-1` with C = 40 and a
  first side lying in one joint class gives ½S^{-43} ≤ S^{C_0(40) − εb_2}. **VERIFIED**. This is where the
  B-independence of C_0(C) in Prop. 12 is needed (B = A here).
- 5255–5276 quarter-of-each-side case analysis (three cases, all checked), α = S^{-η}; convexity of the
  binomial gives b_2 rectangles with common area ≥ (α²/16)^{b_2} > S^{-1/2000}; so ≤ S^{3η} bad primes; good
  primes have a ball of mass > 1−α with children < α. **VERIFIED**.
- 5278–5297 heavy joint classes on P_J (mass > S^{C_*}/q_J) hold ≤ nS^{-1/2000} points: random two-colouring
  of residues produces a single rectangle of area ≥ S^{-1/1000} with unit cross-differences whose first side
  meets < q_J S^{-C_*} patterns; `eq:residues-1` (C = 1). `eq:small-classes-2`. **VERIFIED**.
- 5301–5331 (§17.2) comparison bound at a prescribed list of a outliers: ≥ a/2 nonunit places ⇒ forced source
  class of mass ≤ S^{C_*−εa/2}; else unit subset I, coset of x prescribed by the swapped motion (light cosets),
  heavy coset pairs fix the first-residue multipliers, partition by translation residues. Same scheme as
  §13.2, re-derived. **VERIFIED**.
- 5335–5377 (§17.3) sampling of primes (Chebyshev: variance ≤ 200a, deviation 50a), records of 2a-sets,
  rectangle count S^{O_a(A+1)}exp(O_a(√H)) ≤ exp(H^20), area ≥ S^{-4β}/2 ≥ S^{-0.02};
  disjointness O_1(x') ∩ O_1(y') = ∅ and `eq:small-classes-4` (product of normalised differences = scaled
  squared length has negative order); both terminal cases. **VERIFIED**. b_0 = 400a.
- 5381–5447 (§17.4) greedy removal of classes maximising mass·q; each removed list has > 3b_0 primes
  (D/A > 6(b_0+1)); `eq:small-classes-5`; retained sublist J with q/q_J ≤ S^{C_1}; light-target case:
  α_i^{3/2}(S^{F_1}/q_J)^{1/2} ≤ S^{-50}α_i² because α_i > S^{F_1+C_1+100}/q; heavy-target case:
  S^{C_1/4 + (C_*−F_1)/4} = S^{-(3C_1+100)/4}; singletons S^{Ab}/K_0. **VERIFIED**.
- 5452–5466 `eq:small-classes-6` and the choice bγ/3 > D+4 (D independent of b is essential and holds).
  **VERIFIED**.

Where D(P) enters: only through RB (single rectangles; ≤ S^{40}; ≤ S^{O_a(A+1)}exp(O_a(√H));
≤ S^{Ab}exp(O_b(√H)) rectangles).

Section verdict: **VERIFIED conditional on §§11–13**.

## 7. Every place the distance hypothesis enters in §§12–17

| where | form | what is really needed |
|---|---|---|
| §11.1 RB (l. 3795–3806), used in every section | "union of ≤ exp(H^20) rectangles of area ≥ S^{-0.02} has > n³LS^{-0.60} comparisons" | S = L: Cauchy–Schwarz, D ≤ n/√L; any D ≤ L^{0.05}n/√L would do. Box: Prop. `thm:rectangles`. |
| §13 condition (i) (l. 4251) | RB for arbitrary segment sets | Cauchy–Schwarz with D ≤ n/√L (S = L only) |
| §15 unrestricted range (l. 4781–4794) | spread Prop. `thm:spread` and §10.9 | their hypothesis D ≤ n/√L (other referee) |
| §15.4 stop for test 1 (l. 5087) | Cauchy–Schwarz ≫ n³L^{0.42} on n²L^{-0.04} segments | D ≤ n/√L; margin L^{0.32} |
| §16 reference segments (l. 5186–5189, via l. 3773–3777) | Σ_ℓ √N_ℓ ≤ √(D·N) | number of lengths D ≤ n/√L; margin L^{0.05}-ish |
| §14 | none | — |

No step uses ε = D√L/n → 0, and no step needs a constant c1 < 1 smaller than 1: for B'[c1, c0] the whole
segment goes through verbatim with D ≤ c1 n/√L (indeed with c1 = 1), losing only o(n) points
(n S^{-0.0003}, n L^{-0.02}, n W^{-4} from spread, n L^{-β}). For C_θ the segment asks only for RB with
S = T^G, H = T^10, which is the business of §24.

Uniformity in the degree d: §§12, 13, 15 (unrestricted), 17 have no dependence on d or on the number of
places beyond f log p ≤ √H in setting 1 (the ordered-removal arguments of §13.2–13.3 and §15.3 are what
make the unbounded list of places harmless). §16 needs d ≤ L^{θ/10}. Box range needs #places, residue field
sizes ≤ exp(H^12).

## 8. Citations in the segment (checked against the arXiv PDFs via alphaXiv, 2026-12-19)

- Stevens–de Zeeuw, Bull. LMS 49 (2017), arXiv:1609.06284, **Theorem 4**: |A| = a ≤ b = |B|, ab² ≤ n³,
  an ≪ p² (p = characteristic, arbitrary field) ⇒ I(A×B, L) ≪ a^{3/4}b^{1/2}n^{3/4} + n. Exactly as used
  (l. 4928). **EXISTS, says what is claimed.**
- Murphy–Petridis–Pham–Rudnev–Stevens, JLMS 105 (2022), arXiv:2003.00510, **Theorem 4, last sentence**:
  "the bound T*(A) ≪ |A|^{7/3} holds for A ⊆ F² whenever |A| < char(F)^{4/3}", T* = isosceles triangles with
  non-isotropic base; their eq. (12) gives Σ_a Σ_{r≠0}|A ∩ (a + C_r)|² ≤ T* + |A|². The manuscript's
  O(r^{7/3} + r²) and its remark about nonisotropic bases match (l. 4937–4944). Standard form x²+y²; the
  manuscript passes from XY to it over the algebraic closure (p odd). **EXISTS, says what is claimed.**
- Tao, Combinatorica 28 (2008), arXiv:math/0601431, **Theorem 5.4**: equivalence of large energy, small
  partial product set on a dense E ⊂ A×B, and concentration of A, B on translates xH, Hy of a
  K^{O(1)}-approximate group (H·H ⊂ X·H, |X| ≤ K). As used (l. 4576–4589). **EXISTS, says what is claimed.**
- Sanders, Anal. PDE 5 (2012) Thm 1.1 enters only through `eq:addition-3` (§5, other referee).

## 9. Overall assessment

No ERROR and no unrepairable GAP found in lines 4081–5469. Every numbered display of the segment was
re-derived; exponent bookkeeping is consistent (large slack everywhere: C = 10^7, B = 10^8, D_* etc.).

Minor remarks (not affecting correctness):
1. Lemma 14: hypothesis r ≥ P^{0.8} is never used; l. 4507 "norm at most one except…" should say the scalar
   is 1 − c with c the number of selected directions on which the character is trivial (|1−c| ≤ 1 for c ≤ 2).
2. l. 5038, 5441: "O(n³/K_*) by the first moment" is what is proved; fine.
3. l. 4889: "O_b(S) ranges" silently uses H^10 ≤ S in the box range (stated in the range definition).
4. §16 does not say explicitly that the reference-segment step uses D(P) ≤ n/√L (it does, through §10.9).
5. §17 handles one place per rational prime; §18 applies it ≤ d times (fine, costs factor d ≤ 100W²).
6. Prop. 15 Test 2 is proved by a compactness/sequence argument (A → ∞, S → ∞), so A(b) is ineffective.
   Irrelevant for the asymptotic theorem; relevant if the campaign ever wants explicit constants.

Three riskiest steps (where an undetected flaw would most plausibly hide):
1. §15.2 Test 2 → Lemma 14 (l. 4952–4992 with l. 4443–4763): matching `eq:large-classes-6` to
   `eq:symmetries-1` for the rescaled arrays, and the 330-line approximate-group/sum–product proof with two
   accuracies P^{o(ε)} vs P^{o(1)}. I re-derived each step and tested the lemma on product-of-subfield and box
   examples; I believe it, but it is the longest unrefereed chain in the segment.
2. §15.3–15.4 and §16 (l. 5001–5095, 5145–5198): ordered removal with (Σe_j)² ≤ 2Σe_jf_j, unit/nonunit ×
   rule × test case analysis, groups U_j of unbounded size in the unrestricted range, and the hand-off to
   §10.9/`eq:two-motions-7` for comparisons with both multiplicities ≤ √n F^{50} (input not audited here).
3. §12.2–12.3 (l. 4160–4241): joint residue test. Depends on `eq:local-7` and the projection estimates of
   §11.5 exactly as stated (in particular for diagonal units s and for first-residue projections of two
   different rectangles); a weakening of §11.5 would break `eq:residues-4`/`-5`.

Probabilities (my segment only, taking §§2, 5, 9–11 as given):
- correct as written (no mathematical error; only cosmetic remarks): **0.80**
- correct up to repairable gaps: **0.92**
- contains an error that invalidates one of Props 12, 13, 15, 16, 17 as stated: **0.08**

Status: COMPLETE.
