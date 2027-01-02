import ArithmeticRigidity.PartII.FibreSums
import ArithmeticRigidity.PartII.LocalGlobalAnalytic

/-!
# Part II, Section 5 (fibre sums on minor arcs): proofs for `FibreSums.lean`

`FibreSums.lean` states the results of `\section{Fibre sums on minor arcs}` (`ds:sec:E`) of
`hexagon/part2.tex` as `Prop`s. This file proves them, except Lemma `ds:lem:R`. No `sorry`, no
`axiom`; `FibreSums.lean` is not changed (its `sorry`d theorems are not used here).

| statement of `FibreSums.lean` | here | hypotheses |
|---|---|---|
| `LemmaWindow` (`ds:lem:window`) | `lem_window_proof` | none |
| `InequalityCS` (`ds:eq:CS`) | `eq_CS_proof` | none |
| `Majorant` (`ds:eq:majorant`) | `eq_majorant_proof` | none |
| `InequalityEV` (`ds:eq:EV`) | `eq_EV_of_mertens`, `eq_EV_of_classical` | `MertensSplit`, or `Classical.HeckeMertensRayClasses` |
| `LemmaX` (`ds:lem:X`) | `lem_X_of`, `lem_X_of_classical` | `HalberstamRichertLemma` and `NormCountBounds`, or `Classical.LandauTheorem` |
| `thmE_of_lemR` (proof of Theorem E given its lemmas) | `thmE_of_lemR_proof`, `thmE_of_lemRWeak` | exactly the seven hypotheses of `thmE_of_lemR` (or `LemmaRWeak` for `LemmaR`) |
| `TheoremE` (`ds:thm:E`) | `thmE_of_lemR_classical` | `LemmaR`, `HalberstamRichertLemma`, `Classical.LandauTheorem`, `Classical.HeckeMertensRayClasses` |
| `LemmaR` (`ds:lem:R`) | not proved | (fundamental lemma of the sieve, sums of type I) |

## How the proofs go

* `lem_window_proof`: unique factorisation is used through Mathlib's Euclidean structure on
  `GaussianInt`. `gi_factor`: a Gaussian integer of norm `n₁n₂`, `gcd(n₁, n₂) = 1`, is `xy` with
  `N(x) = n₁`, `N(y) = n₂` (take `x = gcd(z, n₁)`); `gi_dvd_of`, `fibre_assoc`: uniqueness up to
  the four units; `fibre_card`, `sum_Phi_mul`: the map `Φ_{n₁} × Φ_{n₂} → Φ_{n₁n₂}` is exactly
  four-to-one. The lemma holds for every finite set `W` of primes, split or not.
* `r_lower_gen` (the lower bound in `ds:eq:rn`): `r(n) ≥ 4 · 2^{#D}` for a set `D` of split
  primes dividing the norm `n`, from the multiplicativity of `r/4` and `r(p^v) ≥ 8`
  (`exists_primitive_rep`: `p^v = c² + d²` with `p ∤ c`).
* `eq_majorant_proof`: `majorant_gen`, for every finite `W` and every `z`.
* `eq_CS_proof`: `sum_good_eq` is the bijection `n ↦ (n₁, n₂)`, `sum_ball_w` groups the points of
  a disc by their norm; then Cauchy–Schwarz.
* `EV_first` (elementary) and `EV_second` (from `MertensSplit`).
* `lem_X_of`: the paper's proof, from Lemma `ds:lem:HR` with `y = 1/2` and `y = 2` and
  `card_sq_dvd_le` (`n/p²` is a norm).
* `thmE_of_lemR_proof`: the paper's choice of parameters, with explicit values:
  `γ = min(1/560, 1/(200 c₃), (ε²/(640 c₀ c₃))²)` (from `e^{-t} ≤ 1/t`), `Q₁ = K₁ = η⁻²` with
  `η = ε² √γ / (64 c₀ c₃)`, `P₁ = max(5, 4c₂/ε)`, `κ ≥ 4 max(4c₂/ε, 32 c₀/(ε² √γ))`,
  `Q = 4 N₀ Q₁`, `K = √N₀ K₁`, `X₀ = max(N₀ Y₀, N₀², P₂^{2/γ}, P₂⁴, X₁, 3)`, where
  `c_i = |C_i| + 1`. `core_bound` is the expansion `ds:eq:Gsquare` with Lemma R (i) on the
  diagonal and (ii) off it; `not_major_of` is the claim `θ b̄ ∉ 𝔐(Q₁, K₁; Y)`.
  Two facts that the paper takes from elsewhere are obtained from the hypotheses themselves:
  `r(m) ≥ r₀` from `LemmaWindow` (`r0_le_r`), and the divergence of `∑_{p ≡ 1 (4)} 1/p` from the
  second inequality of `InequalityEV` (`kappa_unbounded`).

## New hypotheses (`def … : Prop`, nothing asserted)

* `MertensSplit`: `∑_{p ≤ x, p ≡ 1 (4)} 1/p ≥ ½ log log x - C` for `x ≥ 3`. Proved from
  `Classical.HeckeMertensRayClasses` at `m = 1` (`mertensSplit_of_hecke`).
* `NormCountBounds`: `ds:eq:Nbounds`. Proved from `Classical.LandauTheorem`
  (`normCountBounds_of_landau`; uses `b = (π/4) c_□ ≥ 3/4 > 1/4`).

## ISSUES

1. `FibreSums.lean`, ISSUE 1 (does `Y₀` in Lemma R depend on `γ` only?): yes. In the paper's proof
   the three cases `N(q) > (log Y)³`, `Q₁ < N(q) ≤ (log Y)³`, `N(q) ≤ Q₁` cover every `Q₁`, the
   error terms do not depend on `Q₁, K₁`, and `Y₀` is needed only for `1/log Y₀ ≤ e^{-1/(20γ)}` and
   "`Y` larger than an absolute constant". `LemmaR` is stated correctly. The proof of Theorem E
   is given here from the weaker form `LemmaRWeak` (`thmE_of_lemRWeak`), so either form will do.
2. No statement of `FibreSums.lean` was found false or unfaithful. Six of the eight are now
   theorems (three without hypotheses), which confirms them as stated, including the boundary
   cases (empty window, `X < 1`).
3. The paper, proof of Theorem E: "`r(m) = 4 · 2^{ω(m)} ≥ r₀`" (`ds:eq:r0N0`) is used for the terms
   with `b = 0`; it rests on `ds:eq:rn`, which the paper states without proof (classical). Only
   the inequality `≥` is needed and it is proved here.
4. The paper, step (3) of the choice of parameters: "possible because `∑_{p ≡ 1 (4)} 1/p`
   diverges". This follows from `ds:eq:EV`, so it is not a separate input.
5. `X₀`: the paper's `max(N₀Y₀, N₀², P₂^{2/γ}, P₂⁴, X₁)` suffices (`P₂⁴ ≥ 625` gives `log X > 0`);
   the extra `3` here is only for convenience.
6. Lemma `ds:lem:X` is stated for all `X ≥ P₂⁴`, but `ds:eq:Nbounds` (lower bound) holds only for
   `X ≥ X₁`. For `X < X₁` the lemma is still true with `C₂ ≥ X₁`, because then `P₁ < X₁` and
   `C₂/P₁ ≥ 1`. The paper's proof does not mention this case.
-/

open Finset

namespace ArithmeticRigidity.PartII.FibreSums

open _root_.Classical

noncomputable section

/-! ## Elementary facts on Gaussian integers, `Φ_n`, `S_n` -/

theorem Phi_fin (n : ℕ) : (Phi gaussLattice n).Finite := by
  refine (latticeDisc_gauss_finite (Real.sqrt n)).subset ?_
  rintro d ⟨hd, hN⟩
  refine ⟨hd, ?_⟩
  rw [N_eq] at hN
  rw [← hN, Real.sqrt_sq (norm_nonneg _)]

theorem gaussBall_fin (Y : ℝ) : (gaussBall Y).Finite := by
  refine (latticeDisc_gauss_finite (Real.sqrt Y)).subset ?_
  rintro d ⟨hd, -, hN⟩
  refine ⟨hd, ?_⟩
  rw [N_eq] at hN
  rw [← Real.sqrt_sq (norm_nonneg d)]
  exact Real.sqrt_le_sqrt hN

theorem gauss_mul {x y : ℂ} (hx : x ∈ gaussLattice) (hy : y ∈ gaussLattice) :
    x * y ∈ gaussLattice := by
  obtain ⟨a, b, rfl⟩ := hx
  obtain ⟨c, d, rfl⟩ := hy
  exact ⟨a * c - b * d, a * d + b * c, by
    push_cast; linear_combination (b : ℂ) * d * Complex.I_sq⟩

theorem gauss_conj {x : ℂ} (hx : x ∈ gaussLattice) : (starRingEnd ℂ) x ∈ gaussLattice := by
  obtain ⟨a, b, rfl⟩ := hx
  exact ⟨a, -b, by simp⟩

theorem gauss_one_le_N {x : ℂ} (hx : x ∈ gaussLattice) (h0 : x ≠ 0) : 1 ≤ N x := by
  obtain ⟨a, b, rfl⟩ := hx
  rw [N_gauss]
  have h1 : 1 ≤ a ^ 2 + b ^ 2 := by
    by_contra hc
    have h2 := sq_nonneg a
    have h3 := sq_nonneg b
    have ha : a ^ 2 = 0 := by omega
    have hb : b ^ 2 = 0 := by omega
    have ha' : a = 0 := by simpa using ha
    have hb' : b = 0 := by simpa using hb
    exact h0 (by simp [ha', hb'])
  exact_mod_cast h1

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have : (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem e_zero : e 0 = 1 := by simp [e]

theorem Sn_eq_sum (n : ℕ) (θ : ℂ) :
    Sn gaussLattice n θ = ∑ d ∈ (Phi_fin n).toFinset, e (ip θ d) := by
  unfold Sn; exact finsum_mem_eq_finite_toFinset_sum _ _

theorem r_eq_card (n : ℕ) : r gaussLattice n = (Phi_fin n).toFinset.card :=
  Set.ncard_eq_toFinset_card _ _

theorem norm_Sn_le (n : ℕ) (θ : ℂ) : ‖Sn gaussLattice n θ‖ ≤ r gaussLattice n := by
  rw [Sn_eq_sum, r_eq_card]
  calc ‖∑ d ∈ (Phi_fin n).toFinset, e (ip θ d)‖
      ≤ ∑ d ∈ (Phi_fin n).toFinset, ‖e (ip θ d)‖ := norm_sum_le _ _
    _ = ((Phi_fin n).toFinset.card : ℝ) := by simp [norm_e]

theorem term_le_one (n : ℕ) (θ : ℂ) : ‖Sn gaussLattice n θ‖ / r gaussLattice n ≤ 1 := by
  rcases Nat.eq_zero_or_pos (r gaussLattice n) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]; exact norm_Sn_le n θ

theorem r_pos' {n : ℕ} (hn : n ∈ normSet gaussLattice) : 0 < r gaussLattice n := by
  obtain ⟨z, hz, -, hN⟩ := hn
  exact (Set.ncard_pos (Phi_fin n)).mpr ⟨z, hz, hN⟩

/-- A finite set of integer solutions of `x² + y² = n` gives as many points of `Φ_n`. -/
theorem card_le_r {n : ℕ} (T : Finset (ℤ × ℤ)) (hT : ∀ z ∈ T, z.1 ^ 2 + z.2 ^ 2 = (n : ℤ)) :
    T.card ≤ r gaussLattice n := by
  let g : ℤ × ℤ → ℂ := fun z => z.1 + z.2 * Complex.I
  have ginj : Function.Injective g := by
    intro z w h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [g] at h1 h2
    exact Prod.ext h1 h2
  have hsub : ((T.image g : Finset ℂ) : Set ℂ) ⊆ Phi gaussLattice n := by
    intro w hw
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    refine ⟨⟨z.1, z.2, rfl⟩, ?_⟩
    rw [N_gauss]
    exact_mod_cast hT z hz
  calc T.card = (T.image g).card := (Finset.card_image_of_injective _ ginj).symm
    _ = ((T.image g : Finset ℂ) : Set ℂ).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ _ := Set.ncard_le_ncard hsub (Phi_fin n)

theorem four_le_r_one : 4 ≤ r gaussLattice 1 := by
  have := card_le_r (n := 1) {(1, 0), (-1, 0), (0, 1), (0, -1)} (by decide)
  simpa using this

/-- `r(p) ≥ 8` for a split prime (in fact `r(p) = 8`). -/
theorem eight_le_r_split {p : ℕ} (hp : IsSplit p) : 8 ≤ r gaussLattice p := by
  have : Fact p.Prime := ⟨hp.1⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by have := hp.2; omega)
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h
      simp at hab
      exact absurd (hab ▸ hp.1) (Nat.Prime.not_prime_pow (le_refl 2))
    · exact h
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h
      simp at hab
      exact absurd (hab ▸ hp.1) (Nat.Prime.not_prime_pow (le_refl 2))
    · exact h
  have hne : a ≠ b := by
    rintro rfl
    have h2 := hp.2
    have : p = 2 * a ^ 2 := by rw [← hab]; ring
    generalize a ^ 2 = t at this
    omega
  have hab' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p := by exact_mod_cast hab
  let T : Finset (ℤ × ℤ) := {((a : ℤ), (b : ℤ)), ((a : ℤ), -(b : ℤ)), (-(a : ℤ), (b : ℤ)),
    (-(a : ℤ), -(b : ℤ)), ((b : ℤ), (a : ℤ)), ((b : ℤ), -(a : ℤ)), (-(b : ℤ), (a : ℤ)),
    (-(b : ℤ), -(a : ℤ))}
  have hT : T.card = 8 := by
    simp only [T]
    repeat rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
    simp
  have := card_le_r (n := p) T (by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linear_combination hab')
  omega

/-! ## The window: membership, `m ≤ N₀`, `𝒢` finite, `𝒢 ⊆ 𝒩`, `r(m) ≥ r₀` -/

theorem mem_window {P₁ P₂ : ℝ} {p : ℕ} :
    p ∈ window P₁ P₂ ↔ p < ⌊P₂⌋₊ + 1 ∧ IsSplit p ∧ P₁ ≤ p := by
  simp [window]

theorem window_split (P₁ P₂ : ℝ) : ∀ p ∈ window P₁ P₂, IsSplit p :=
  fun _ hp => (mem_window.mp hp).2.1

theorem le_of_mem_window {P₁ P₂ : ℝ} (hP : 0 ≤ P₂) {p : ℕ} (hp : p ∈ window P₁ P₂) :
    (p : ℝ) ≤ P₂ := by
  have h := (mem_window.mp hp).1
  exact le_trans (by exact_mod_cast Nat.lt_succ_iff.mp h) (Nat.floor_le hP)

theorem calG_le_N0 {P₁ P₂ : ℝ} (hP : 1 ≤ P₂) {m : ℕ} (hm : m ∈ calG (window P₁ P₂)) :
    (m : ℝ) ≤ N0 P₂ (window P₁ P₂) := by
  obtain ⟨hsq, hp, -, hup⟩ := hm
  have h1 : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  have h2 : ∏ p ∈ m.primeFactors, (p : ℝ) ≤ ∏ _p ∈ m.primeFactors, P₂ := by
    gcongr with p hp'
    exact le_of_mem_window (by linarith)
      (hp p (Nat.prime_of_mem_primeFactors hp') (Nat.dvd_of_mem_primeFactors hp'))
  rw [h1]
  refine h2.trans ?_
  rw [Finset.prod_const, N0, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hP hup

theorem calG_fin {P₁ P₂ : ℝ} (hP : 1 ≤ P₂) : (calG (window P₁ P₂)).Finite := by
  refine (Finset.range (⌊N0 P₂ (window P₁ P₂)⌋₊ + 1)).finite_toSet.subset fun m hm => ?_
  have := calG_le_N0 hP hm
  simp only [Finset.coe_range, Set.mem_Iio]
  exact Nat.lt_succ_of_le (Nat.le_floor this)

/-- A squarefree product of split primes is a norm. -/
theorem split_mem_normSet {m : ℕ} (hsq : Squarefree m)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → IsSplit p) : m ∈ normSet gaussLattice := by
  rw [mem_normSet_gauss]
  refine ⟨Nat.pos_of_ne_zero hsq.ne_zero, ?_⟩
  obtain ⟨x, y, hxy⟩ := (Nat.eq_sq_add_sq_iff (n := m)).mpr (by
    intro q hq h3
    have := (hp q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)).2
    omega)
  exact ⟨x, y, by exact_mod_cast hxy⟩

/-- `r(m) ≥ 4 · 2^{ω(m)}` for a squarefree product of split primes, from the multiplicativity
`r(n) = r(n₁) r(n₂) / 4` of Lemma `ds:lem:window` and `r(p) ≥ 8` (`ds:eq:r0N0`). -/
theorem r_lower (hW : LemmaWindow) : ∀ k : ℕ, ∀ m : ℕ, m.primeFactors.card = k → Squarefree m →
    (∀ p : ℕ, p.Prime → p ∣ m → IsSplit p) → 4 * 2 ^ k ≤ r gaussLattice m := by
  intro k
  induction k with
  | zero =>
    intro m hk hsq _
    have h := Finset.card_eq_zero.mp hk
    rw [Nat.primeFactors_eq_empty] at h
    rcases h with h | h
    · exact absurd h hsq.ne_zero
    · subst h; simpa using four_le_r_one
  | succ k ih =>
    intro m hk hsq hp
    have hne : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hpm⟩ := hne
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hpd := Nat.dvd_of_mem_primeFactors hpm
    have hsplit := hp p hpp hpd
    have hmN := split_mem_normSet hsq hp
    obtain ⟨-, -, hcop, hmul, -, hr, -⟩ :=
      (hW {p} (by intro q hq; rw [Finset.mem_singleton] at hq; subst hq; exact hsplit)).1 m hmN 0
    have hf : m.factorization p = 1 := by
      have h1 := Squarefree.natFactorization_le_one p hsq
      have h2 := Nat.Prime.factorization_pos_of_dvd hpp hsq.ne_zero hpd
      omega
    have hn1 : n1 {p} m = p := by simp [n1, hf]
    rw [hn1] at hcop hmul hr
    set m' := n2 {p} m with hm'
    have hm'd : m' ∣ m := ⟨p, by rw [hmul]; ring⟩
    have hk' : m'.primeFactors.card = k := by
      have h1 : m.primeFactors = p.primeFactors ∪ m'.primeFactors := by
        conv_lhs => rw [hmul]
        exact Nat.Coprime.primeFactors_mul hcop
      rw [h1, Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hcop),
        Nat.Prime.primeFactors hpp, Finset.card_singleton] at hk
      omega
    have ih' := ih m' hk' (hsq.squarefree_of_dvd hm'd)
      (fun q hq hqd => hp q hq (hqd.trans hm'd))
    have h8 := eight_le_r_split hsplit
    have ih'' : (4 * 2 ^ k : ℝ) ≤ r gaussLattice m' := by exact_mod_cast ih'
    have h8' : (8 : ℝ) ≤ r gaussLattice p := by exact_mod_cast h8
    have : (4 * 2 ^ (k + 1) : ℝ) ≤ r gaussLattice m := by
      rw [hr, pow_succ]
      have h0 : (0 : ℝ) ≤ 4 * 2 ^ k := by positivity
      nlinarith
    exact_mod_cast this

theorem calG_mem_normSet {W : Finset ℕ} (hWs : ∀ p ∈ W, IsSplit p) {m : ℕ} (hm : m ∈ calG W) :
    m ∈ normSet gaussLattice :=
  split_mem_normSet hm.1 fun p hp hd => hWs p (hm.2.1 p hp hd)

/-- `r(m) ≥ r₀` for `m ∈ 𝒢` (`ds:eq:r0N0`). -/
theorem r0_le_r (hW : LemmaWindow) {W : Finset ℕ} (hWs : ∀ p ∈ W, IsSplit p) {m : ℕ}
    (hm : m ∈ calG W) : r0 W ≤ r gaussLattice m := by
  have h := r_lower hW _ m rfl hm.1 fun p hp hd => hWs p (hm.2.1 p hp hd)
  have h' : (4 * 2 ^ m.primeFactors.card : ℝ) ≤ r gaussLattice m := by exact_mod_cast h
  refine le_trans ?_ h'
  unfold r0
  rw [← Real.rpow_natCast]
  have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hm.2.2.1
  linarith

/-! ## `κ` is unbounded: a consequence of the Mertens bound in `ds:eq:EV` -/

theorem exp_neg_two_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-(2 * x)) ≤ 1 - x := by
  have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  rw [Real.exp_neg]
  have hpos : 0 < 1 + 2 * x := by linarith
  calc (Real.exp (2 * x))⁻¹ ≤ (1 + 2 * x)⁻¹ := inv_anti₀ hpos h2
    _ ≤ 1 - x := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]

theorem mem_splitBelow {z : ℝ} {p : ℕ} : p ∈ splitBelow z ↔ IsSplit p ∧ (p : ℝ) < z := by
  simp only [splitBelow, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨-, h⟩
  have h1 := Nat.le_ceil z
  have h2 : (p : ℝ) < (⌈z⌉₊ : ℝ) + 1 := by linarith
  exact_mod_cast h2

theorem two_le_split {p : ℕ} (hp : IsSplit p) : 5 ≤ p := by
  have h1 := hp.1.two_le
  have h2 := hp.2
  by_contra h
  have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
  rcases this with rfl | rfl | rfl <;> omega

theorem sum_splitBelow_le (P₁ z : ℝ) (_hz : 0 ≤ z) :
    ∑ p ∈ splitBelow z, 1 / (p : ℝ) ≤ kappa (window P₁ z) + ⌈P₁⌉₊ := by
  rw [← Finset.sum_filter_add_sum_filter_not (splitBelow z) (fun p : ℕ => P₁ ≤ p)]
  apply add_le_add
  · unfold kappa
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Finset.mem_filter, mem_splitBelow] at hp
      rw [mem_window]
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor hp.1.2.le), hp.1.1, hp.2⟩
    · intros; positivity
  · calc ∑ p ∈ (splitBelow z).filter (fun p : ℕ => ¬ P₁ ≤ p), 1 / (p : ℝ)
        ≤ ∑ p ∈ Finset.range ⌈P₁⌉₊, 1 / (p : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            rw [Finset.mem_filter, mem_splitBelow] at hp
            rw [Finset.mem_range]
            have := hp.2
            push Not at this
            exact Nat.lt_ceil.mpr this
          · intros; positivity
      _ ≤ ∑ _p ∈ Finset.range ⌈P₁⌉₊, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro p _
          rcases Nat.eq_zero_or_pos p with h | h
          · simp [h]
          · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast h
      _ = ⌈P₁⌉₊ := by simp

/-- The second inequality of `ds:eq:EV` (Mertens) implies that `∑_{p ≡ 1 (4)} 1/p` diverges:
for every `P₁` the window `[P₁, P₂]` has `κ` as large as we like. -/
theorem kappa_unbounded (hEV : InequalityEV) (P₁ B : ℝ) :
    ∃ P₂ : ℝ, P₁ < P₂ ∧ 6 < P₂ ∧ B ≤ kappa (window P₁ P₂) := by
  obtain ⟨C₀, hC⟩ := hEV
  set c := |C₀| + 1 with hc
  have hcpos : 0 < c := by positivity
  have hCc : C₀ ≤ c := by have := le_abs_self C₀; linarith
  set B' := B + ⌈P₁⌉₊ with hB'
  set t := c * Real.exp (2 * B') with ht
  have ht0 : 0 ≤ t := by positivity
  set z := max (Real.exp (t ^ 2 + 1)) (max (P₁ + 1) 7) with hz
  have hz0 : Real.exp (t ^ 2 + 1) ≤ z := le_max_left _ _
  have hz1 : P₁ < z := by
    have h1 := le_max_right (Real.exp (t ^ 2 + 1)) (max (P₁ + 1) 7)
    have h2 := le_max_left (P₁ + 1) 7
    linarith
  have hz7 : 7 ≤ z := by
    have h1 := le_max_right (Real.exp (t ^ 2 + 1)) (max (P₁ + 1) 7)
    have h2 := le_max_right (P₁ + 1) 7
    linarith
  refine ⟨z, hz1, by linarith, ?_⟩
  by_contra hcon
  push Not at hcon
  set S := ∑ p ∈ splitBelow z, 1 / (p : ℝ) with hS
  have hSB : S < B' := by
    have := sum_splitBelow_le P₁ z (by linarith)
    linarith
  obtain ⟨-, h2⟩ := hC 5 6 z le_rfl (by norm_num) (by linarith)
  have hprod : Real.exp (-(2 * S))
      ≤ ∏ p ∈ splitBelow z, (1 - 1 / (p : ℝ) + 1 / (2 * (p : ℝ) ^ 2)) := by
    rw [hS, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    gcongr with p hp
    have h5 := two_le_split (mem_splitBelow.mp hp).1
    have h5' : (5 : ℝ) ≤ p := by exact_mod_cast h5
    have hx0 : 0 ≤ 1 / (p : ℝ) := by positivity
    have hx1 : 1 / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have := exp_neg_two_le hx0 hx1
    have h3 : 0 ≤ 1 / (2 * (p : ℝ) ^ 2) := by positivity
    linarith
  have hL : t ^ 2 + 1 ≤ Real.log z := (Real.le_log_iff_exp_le (by linarith)).mpr hz0
  have hsq : t < Real.sqrt (Real.log z) := by
    rw [Real.lt_sqrt ht0]; linarith
  have hsqpos : 0 < Real.sqrt (Real.log z) := by linarith
  have h3 : Real.exp (-(2 * B')) < c / Real.sqrt (Real.log z) := by
    calc Real.exp (-(2 * B')) < Real.exp (-(2 * S)) := by
          apply Real.exp_lt_exp.mpr; linarith
      _ ≤ C₀ / Real.sqrt (Real.log z) := hprod.trans h2
      _ ≤ c / Real.sqrt (Real.log z) := by gcongr
  rw [lt_div_iff₀ hsqpos] at h3
  have e1 : Real.exp (2 * B') * Real.exp (-(2 * B')) = 1 := by
    rw [← Real.exp_add]; simp
  have : Real.sqrt (Real.log z) < t := by
    calc Real.sqrt (Real.log z)
        = Real.exp (2 * B') * (Real.exp (-(2 * B')) * Real.sqrt (Real.log z)) := by
          rw [← mul_assoc, e1, one_mul]
      _ < Real.exp (2 * B') * c := mul_lt_mul_of_pos_left h3 (Real.exp_pos _)
      _ = t := by rw [ht]; ring
  linarith

/-! ## The expectation `𝔼` -/

theorem E_mono {W : Finset ℕ} {z : ℝ} {f g : Finset ℕ → ℝ}
    (h : ∀ A ∈ (splitBelow z \ W).powerset, f (W ∪ A) ≤ g (W ∪ A)) : E W z f ≤ E W z g := by
  unfold E
  gcongr with A hA
  exact h A hA

theorem E_const_mul (W : Finset ℕ) (z c : ℝ) (f : Finset ℕ → ℝ) :
    E W z (fun Q => c * f Q) = c * E W z f := by
  unfold E
  rw [← Finset.mul_sum, mul_div_assoc]

theorem E_sum {α : Type*} (W : Finset ℕ) (z : ℝ) (s : Finset α) (f : α → Finset ℕ → ℝ) :
    E W z (fun Q => ∑ y ∈ s, f y Q) = ∑ y ∈ s, E W z (f y) := by
  unfold E
  rw [Finset.sum_comm, Finset.sum_div]

theorem rho_nonneg (Q : Finset ℕ) (y : ℂ) : 0 ≤ rho Q y := by
  unfold rho; split_ifs <;> norm_num

/-! ## The second moment for one `m` and one realisation `𝒬` -/

theorem ip_swap (θ y b : ℂ) : ip (θ * (starRingEnd ℂ) y) b = ip (θ * (starRingEnd ℂ) b) y := by
  unfold ip; congr 1; ring

theorem ip_zero (y : ℂ) : ip 0 y = 0 := by simp [ip]

/-- The expansion `ds:eq:Gsquare` applied to `∑_y ρ_𝒬(y) |G_m(θ ȳ)|²`: the `r(m)` diagonal terms
are bounded by Lemma R (i) and the others by Lemma R (ii). -/
theorem core_bound (hW : LemmaWindow) {Q₁ K₁ Y cI cII : ℝ} {Qs : Finset ℕ} {m : ℕ} {θ : ℂ}
    (hm : m ∈ normSet gaussLattice) (hcII : 0 ≤ cII)
    (hI : ∑ᶠ y ∈ gaussBall Y, rho Qs y ≤ cI)
    (hII : ∀ φ : ℂ, φ ∉ majorArcs Q₁ K₁ Y →
      ‖∑ᶠ y ∈ gaussBall Y, (rho Qs y : ℂ) * e (ip φ y)‖ ≤ cII)
    (harc : ∀ b ∈ gaussLattice, b ≠ 0 → ‖b‖ ≤ 2 * Real.sqrt m →
      θ * (starRingEnd ℂ) b ∉ majorArcs Q₁ K₁ Y) :
    ∑ y ∈ (gaussBall_fin Y).toFinset, rho Qs y * ‖Gm m (θ * (starRingEnd ℂ) y)‖ ^ 2
      ≤ cI / r gaussLattice m + cII := by
  set Φ := (Phi_fin m).toFinset with hΦ
  set B := (gaussBall_fin Y).toFinset with hB
  have hrpos : (0 : ℝ) < r gaussLattice m := by exact_mod_cast r_pos' hm
  have hcard : (Φ.card : ℝ) = r gaussLattice m := by rw [r_eq_card]
  have hG := (hW ∅ (by simp)).2 m hm
  rw [finsum_mem_eq_finite_toFinset_sum _ (gaussBall_fin Y)] at hI
  have hII' : ∀ φ : ℂ, φ ∉ majorArcs Q₁ K₁ Y →
      ‖∑ y ∈ B, (rho Qs y : ℂ) * e (ip φ y)‖ ≤ cII := by
    intro φ hφ
    have := hII φ hφ
    rwa [finsum_mem_eq_finite_toFinset_sum _ (gaussBall_fin Y)] at this
  have conv : ∀ f : ℂ → ℂ, ∑ᶠ x ∈ Phi gaussLattice m, f x = ∑ x ∈ Φ, f x :=
    fun f => finsum_mem_eq_finite_toFinset_sum f _
  have key : ((∑ y ∈ B, rho Qs y * ‖Gm m (θ * (starRingEnd ℂ) y)‖ ^ 2 : ℝ) : ℂ)
      = 1 / (r gaussLattice m : ℂ) ^ 2 * ∑ x ∈ Φ, ∑ x' ∈ Φ,
          ∑ y ∈ B, (rho Qs y : ℂ) * e (ip (θ * (starRingEnd ℂ) (x - x')) y) := by
    rw [Complex.ofReal_sum]
    have h1 : ∀ y ∈ B, ((rho Qs y * ‖Gm m (θ * (starRingEnd ℂ) y)‖ ^ 2 : ℝ) : ℂ) =
        1 / (r gaussLattice m : ℂ) ^ 2 * ∑ x ∈ Φ, ∑ x' ∈ Φ,
          (rho Qs y : ℂ) * e (ip (θ * (starRingEnd ℂ) (x - x')) y) := by
      intro y _
      rw [Complex.ofReal_mul, (hG (θ * (starRingEnd ℂ) y)).1]
      simp only [conv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
      rw [ip_swap]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    refine congrArg _ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  have hnn : 0 ≤ ∑ y ∈ B, rho Qs y * ‖Gm m (θ * (starRingEnd ℂ) y)‖ ^ 2 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (rho_nonneg _ _) (by positivity)
  have hnorm : ∑ y ∈ B, rho Qs y * ‖Gm m (θ * (starRingEnd ℂ) y)‖ ^ 2
      = ‖((∑ y ∈ B, rho Qs y * ‖Gm m (θ * (starRingEnd ℂ) y)‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
  have hc : ‖1 / (r gaussLattice m : ℂ) ^ 2‖ = 1 / (r gaussLattice m : ℝ) ^ 2 := by simp
  have hterm : ∀ x ∈ Φ, ∀ x' ∈ Φ,
      ‖∑ y ∈ B, (rho Qs y : ℂ) * e (ip (θ * (starRingEnd ℂ) (x - x')) y)‖
        ≤ (if x = x' then cI else 0) + cII := by
    intro x hx x' hx'
    have hxP : x ∈ Phi gaussLattice m := (Phi_fin m).mem_toFinset.mp hx
    have hx'P : x' ∈ Phi gaussLattice m := (Phi_fin m).mem_toFinset.mp hx'
    by_cases h : x = x'
    · subst h
      rw [if_pos rfl]
      have h0 : ∑ y ∈ B, (rho Qs y : ℂ) * e (ip (θ * (starRingEnd ℂ) (x - x)) y)
          = ((∑ y ∈ B, rho Qs y : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp [ip_zero, e_zero]
      rw [h0, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun y _ => rho_nonneg _ _)]
      linarith
    · rw [if_neg h, zero_add]
      exact hII' _ (harc (x - x') (sub_mem_gaussLattice x hxP.1 x' hx'P.1) (sub_ne_zero.mpr h)
        ((hG 0).2 x hxP x' hx'P))
  have hrow : ∀ x ∈ Φ, ∑ x' ∈ Φ, ((if x = x' then cI else 0) + cII)
      = cI + r gaussLattice m * cII := by
    intro x hx
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hx, Finset.sum_const, nsmul_eq_mul,
      hcard]
  rw [hnorm, key, norm_mul, hc]
  calc 1 / (r gaussLattice m : ℝ) ^ 2 * ‖∑ x ∈ Φ, ∑ x' ∈ Φ,
          ∑ y ∈ B, (rho Qs y : ℂ) * e (ip (θ * (starRingEnd ℂ) (x - x')) y)‖
      ≤ 1 / (r gaussLattice m : ℝ) ^ 2 * ∑ x ∈ Φ, ∑ x' ∈ Φ,
          ((if x = x' then cI else 0) + cII) := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun x' hx' => hterm x hx x' hx'))
    _ = 1 / (r gaussLattice m : ℝ) ^ 2
          * (r gaussLattice m * (cI + r gaussLattice m * cII)) := by
        rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, hcard]
    _ = cI / r gaussLattice m + cII := by
        field_simp

/-- If `θ` is not on the major arcs `𝔐(4 N₀ Q₁, √N₀ K₁; X)` then `θ b̄` is not on
`𝔐(Q₁, K₁; X/m)`, for `m ≤ N₀` and a Gaussian integer `b ≠ 0` with `|b| ≤ 2√m`. -/
theorem not_major_of {Q₁ K₁ X N₀ : ℝ} {m : ℕ} {θ b : ℂ} (hK₁ : 0 ≤ K₁) (hQ₁ : 0 ≤ Q₁)
    (hX : 0 < X) (hm0 : 0 < m) (hmN : (m : ℝ) ≤ N₀)
    (hθ : θ ∉ majorArcs (4 * N₀ * Q₁) (Real.sqrt N₀ * K₁) X)
    (hb : b ∈ gaussLattice) (hb0 : b ≠ 0) (hbn : ‖b‖ ≤ 2 * Real.sqrt m) :
    θ * (starRingEnd ℂ) b ∉ majorArcs Q₁ K₁ (X / m) := by
  rintro ⟨a, ha, q, hq, hq0, hqQ, hdist⟩
  apply hθ
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hcb : (starRingEnd ℂ) b ≠ 0 := by simpa using hb0
  have hq0' : q ≠ 0 := by
    rintro rfl
    simp [N] at hq0
  have hNb1 : 1 ≤ N b := gauss_one_le_N hb hb0
  have hnb1 : 1 ≤ ‖b‖ := by
    rw [N_eq] at hNb1
    by_contra hcon
    push Not at hcon
    nlinarith [norm_nonneg b]
  have hNb4 : N b ≤ 4 * m := by
    rw [N_eq]
    have := Real.sq_sqrt hm0'.le
    nlinarith [norm_nonneg b, Real.sqrt_nonneg (m : ℝ)]
  have hNc : N ((starRingEnd ℂ) b) = N b := by simp [N]
  refine ⟨a, ha, q * (starRingEnd ℂ) b, gauss_mul hq (gauss_conj hb), ?_, ?_, ?_⟩
  · rw [N_mul, hNc]
    exact mul_pos hq0 (by linarith)
  · rw [N_mul, hNc]
    calc N q * N b ≤ Q₁ * (4 * m) := mul_le_mul hqQ hNb4 (by linarith) hQ₁
      _ ≤ 4 * N₀ * Q₁ := by nlinarith
  · have e1 : θ - a / (q * (starRingEnd ℂ) b)
        = (θ * (starRingEnd ℂ) b - a / q) / (starRingEnd ℂ) b := by
      field_simp
    have e2 : ‖(starRingEnd ℂ) b‖ = ‖b‖ := by simp
    rw [e1, norm_div, e2]
    calc ‖θ * (starRingEnd ℂ) b - a / q‖ / ‖b‖ ≤ ‖θ * (starRingEnd ℂ) b - a / q‖ :=
          div_le_self (norm_nonneg _) hnb1
      _ ≤ K₁ / Real.sqrt (X / m) := hdist
      _ = K₁ * Real.sqrt m / Real.sqrt X := by
          rw [Real.sqrt_div hX.le]
          have h1 : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
          have h2 : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0'
          field_simp
      _ ≤ Real.sqrt N₀ * K₁ / Real.sqrt X := by
          have := Real.sqrt_le_sqrt hmN
          rw [mul_comm (Real.sqrt N₀)]
          gcongr

theorem E_mul_const (W : Finset ℕ) (z c : ℝ) (f : Finset ℕ → ℝ) :
    E W z (fun Q => f Q * c) = E W z f * c := by
  unfold E
  rw [← Finset.sum_mul]; ring

theorem VQ_nonneg (Q : Finset ℕ) : 0 ≤ VQ Q := Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem kappa_nonneg (W : Finset ℕ) : 0 ≤ kappa W :=
  Finset.sum_nonneg fun _ _ => by positivity

/-! ## Theorem E from the lemmas of the section -/

/-- Lemma `ds:lem:R` in the weaker form in which `Y₀` may depend on `Q₁, K₁` as well as on `γ`
(`FibreSums.lean`, ISSUE 1). The proof of Theorem E needs only this form. -/
def LemmaRWeak : Prop :=
  ∃ C₃ : ℝ, ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 560 → ∀ Q₁ K₁ : ℝ, 1 ≤ Q₁ → 1 ≤ K₁ → ∃ Y₀ : ℝ,
    ∀ Y : ℝ, Y₀ ≤ Y → ∀ z : ℝ, 2 ≤ z → z ≤ Y ^ (2 * γ) →
    ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p ∧ (p : ℝ) < z) → ∀ φ : ℂ,
      (∑ᶠ y ∈ gaussBall Y, rho Q y
        ≤ Real.pi * (1 + C₃ * Real.exp (-1 / (20 * γ))) * VQ Q * Y) ∧
      (φ ∉ majorArcs Q₁ K₁ Y →
        ‖∑ᶠ y ∈ gaussBall Y, (rho Q y : ℂ) * e (ip φ y)‖
          ≤ C₃ * (Real.exp (-1 / (20 * γ)) + Q₁ ^ (-(1 / 2 : ℝ)) + K₁ ^ (-(3 / 2 : ℝ)))
            * VQ Q * Y)

theorem lemRWeak_of_lemR (hR : LemmaR) : LemmaRWeak := by
  obtain ⟨C₃, hR⟩ := hR
  refine ⟨C₃, fun γ h1 h2 Q₁ K₁ hQ hK => ?_⟩
  obtain ⟨Y₀, hY⟩ := hR γ h1 h2
  exact ⟨Y₀, hY Q₁ K₁ hQ hK⟩

set_option maxHeartbeats 1000000 in
/-- **Proof of Theorem `ds:thm:E`, given Lemma `ds:lem:R`** (the paper's subsection of that name):
Theorem E follows from Lemma R (in the weak form `LemmaRWeak`), Lemma `ds:lem:X`,
Lemma `ds:lem:window`, `ds:eq:CS`, `ds:eq:majorant`, `ds:eq:EV` and the lower bound
`ds:eq:Nbounds`. No other input: the divergence of `∑_{p ≡ 1 (4)} 1/p` is taken from `ds:eq:EV`,
and `r(m) ≥ r₀` from Lemma `ds:lem:window`. -/
theorem thmE_of_lemRWeak (hR : LemmaRWeak) (hX : LemmaX) (hW : LemmaWindow) (hCS : InequalityCS)
    (hMaj : Majorant) (hEV : InequalityEV) (hN : NormCountLower) : TheoremE := by
  intro ε₀ hε₀
  obtain ⟨C₃, hR⟩ := hR
  obtain ⟨C₂, hX⟩ := hX
  obtain ⟨X₁, hN⟩ := hN
  have hEV' := hEV
  obtain ⟨C₀, hEV⟩ := hEV
  set ε := min ε₀ 1 with hε
  have hεpos : 0 < ε := lt_min hε₀ one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεε₀ : ε ≤ ε₀ := min_le_left _ _
  set c0 := |C₀| + 1 with hc0
  set c2 := |C₂| + 1 with hc2
  set c3 := |C₃| + 1 with hc3
  have hc0' : 1 ≤ c0 := by have := abs_nonneg C₀; linarith
  have hc2' : 1 ≤ c2 := by have := abs_nonneg C₂; linarith
  have hc3' : 1 ≤ c3 := by have := abs_nonneg C₃; linarith
  have hC0 : C₀ ≤ c0 := by have := le_abs_self C₀; linarith
  have hC2 : C₂ ≤ c2 := by have := le_abs_self C₂; linarith
  have hC3 : C₃ ≤ c3 := by have := le_abs_self C₃; linarith
  -- (1) the choice of γ
  set γ := min (1 / 560) (min (1 / (200 * c3)) ((ε ^ 2 / (640 * c0 * c3)) ^ 2)) with hγ
  have hγpos : 0 < γ := by
    refine lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hγ560 : γ ≤ 1 / 560 := min_le_left _ _
  have hγa : γ ≤ 1 / (200 * c3) := (min_le_right _ _).trans (min_le_left _ _)
  have hγb : γ ≤ (ε ^ 2 / (640 * c0 * c3)) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  set δ := Real.exp (-1 / (20 * γ)) with hδ
  have hδpos : 0 < δ := Real.exp_pos _
  have hδle : δ ≤ 20 * γ := by
    have e1 : -1 / (20 * γ) = -(1 / (20 * γ)) := by ring
    have ht : 0 < 1 / (20 * γ) := by positivity
    rw [hδ, e1, Real.exp_neg]
    have h1 : 1 / (20 * γ) ≤ Real.exp (1 / (20 * γ)) := by
      linarith [Real.add_one_le_exp (1 / (20 * γ))]
    calc (Real.exp (1 / (20 * γ)))⁻¹ ≤ (1 / (20 * γ))⁻¹ := inv_anti₀ ht h1
      _ = 20 * γ := by rw [one_div, inv_inv]
  have hsγpos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγpos
  have hsγ : Real.sqrt γ ≤ ε ^ 2 / (640 * c0 * c3) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ε ^ 2 / (640 * c0 * c3))]
    exact Real.sqrt_le_sqrt hγb
  have hsγ1 : Real.sqrt γ ≤ 1 := by
    have := Real.sqrt_le_sqrt (show γ ≤ 1 by linarith)
    rwa [Real.sqrt_one] at this
  have hss : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγpos.le
  have h1a : c3 * δ ≤ 1 / 10 := by
    have h1 : c3 * γ ≤ 1 / 200 := by
      have := mul_le_mul_of_nonneg_left hγa (by linarith : (0 : ℝ) ≤ c3)
      have e : c3 * (1 / (200 * c3)) = 1 / 200 := by field_simp
      linarith
    have := mul_le_mul_of_nonneg_left hδle (by linarith : (0 : ℝ) ≤ c3)
    linarith
  have h1b : c0 * c3 * δ / Real.sqrt γ ≤ ε ^ 2 / 32 := by
    rw [div_le_iff₀ hsγpos]
    have h1 : 640 * c0 * c3 * Real.sqrt γ ≤ ε ^ 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 640 * c0 * c3)).mp hsγ
      linarith
    have h2 : c0 * c3 * δ ≤ c0 * c3 * (20 * γ) :=
      mul_le_mul_of_nonneg_left hδle (by positivity)
    have h3 : c0 * c3 * (20 * γ) = (640 * c0 * c3 * Real.sqrt γ) * Real.sqrt γ / 32 := by
      linear_combination (-20 * c0 * c3 / 1) * hss
    have h4 := mul_le_mul_of_nonneg_right h1 hsγpos.le
    linarith
  -- (2) the choice of Q₁ = K₁ = T
  set η := ε ^ 2 * Real.sqrt γ / (64 * c0 * c3) with hη
  have hηpos : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    have h1 : ε ^ 2 ≤ 1 := pow_le_one₀ hεpos.le hε1
    have h2 : ε ^ 2 * Real.sqrt γ ≤ 1 := mul_le_one₀ h1 (Real.sqrt_nonneg _) hsγ1
    have h3 : 1 ≤ c0 * c3 := one_le_mul_of_one_le_of_one_le hc0' hc3'
    linarith
  set T := (1 / η) ^ 2 with hT
  have h1η : 1 ≤ 1 / η := by rw [le_div_iff₀ hηpos]; linarith
  have hT1 : 1 ≤ T := one_le_pow₀ h1η
  have hT0 : 0 ≤ T := by linarith
  have hTa : T ^ (-(1 / 2 : ℝ)) = η := by
    rw [Real.rpow_neg hT0, ← Real.sqrt_eq_rpow, hT, Real.sqrt_sq (by linarith), one_div, inv_inv]
  have hTb : T ^ (-(3 / 2 : ℝ)) ≤ η := by
    rw [← hTa]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have hTb0 : 0 ≤ T ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hT0 _
  set εR := c3 * (δ + T ^ (-(1 / 2 : ℝ)) + T ^ (-(3 / 2 : ℝ))) with hεR
  have hεR0 : 0 ≤ εR := by rw [hεR, hTa]; positivity
  have h2 : c0 * εR / Real.sqrt γ ≤ ε ^ 2 / 16 := by
    have h21 : c0 * εR ≤ c0 * c3 * δ + c0 * c3 * (2 * η) := by
      rw [hεR, hTa]
      have : c0 * (c3 * (δ + η + T ^ (-(3 / 2 : ℝ)))) ≤ c0 * (c3 * (δ + η + η)) := by
        gcongr
      linarith
    have h22 : c0 * c3 * (2 * η) / Real.sqrt γ = ε ^ 2 / 32 := by
      rw [hη]; field_simp; ring
    calc c0 * εR / Real.sqrt γ ≤ (c0 * c3 * δ + c0 * c3 * (2 * η)) / Real.sqrt γ := by gcongr
      _ = c0 * c3 * δ / Real.sqrt γ + c0 * c3 * (2 * η) / Real.sqrt γ := by ring
      _ ≤ ε ^ 2 / 16 := by rw [h22]; linarith
  obtain ⟨Y₀, hR⟩ := hR γ hγpos hγ560 T T hT1 hT1
  -- (3) the window
  set P₁ := max 5 (4 * c2 / ε) with hP₁
  have hP15 : 5 ≤ P₁ := le_max_left _ _
  have h3c : c2 / P₁ ≤ ε / 4 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : 4 * c2 / ε ≤ P₁ := le_max_right _ _
    rw [div_le_iff₀ hεpos] at h1
    linarith
  obtain ⟨P₂, hP12, hP26, hκ⟩ := kappa_unbounded hEV' P₁
    (4 * max (4 * c2 / ε) (32 * c0 / (ε ^ 2 * Real.sqrt γ)))
  set W := window P₁ P₂ with hWdef
  have hWs : ∀ p ∈ W, IsSplit p := window_split P₁ P₂
  set κ := kappa W with hκdef
  have hκ0 : 0 ≤ κ := kappa_nonneg W
  have hκa : 4 * c2 / ε ≤ κ / 4 := by
    have := le_max_left (4 * c2 / ε) (32 * c0 / (ε ^ 2 * Real.sqrt γ)); linarith
  have hκb : 32 * c0 / (ε ^ 2 * Real.sqrt γ) ≤ κ / 4 := by
    have := le_max_right (4 * c2 / ε) (32 * c0 / (ε ^ 2 * Real.sqrt γ)); linarith
  have h3a : c2 * Real.exp (-κ / 4) ≤ ε / 4 := by
    have e1 : -κ / 4 = -(κ / 4) := by ring
    rw [e1, Real.exp_neg]
    have h1 : 4 * c2 / ε ≤ Real.exp (κ / 4) := by linarith [Real.add_one_le_exp (κ / 4)]
    rw [div_le_iff₀ hεpos] at h1
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hr0pos : 0 < r0 W := by unfold r0; positivity
  have hr0 : 64 * c0 / (ε ^ 2 * Real.sqrt γ) ≤ r0 W := by
    have h1 : κ / 8 ≤ (2 : ℝ) ^ (κ / 4) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have h2 := Real.add_one_le_exp (Real.log 2 * (κ / 4))
      have h3 := Real.log_two_gt_d9
      have h4 : (1 / 2) * (κ / 4) ≤ Real.log 2 * (κ / 4) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have e : 64 * c0 / (ε ^ 2 * Real.sqrt γ) = 2 * (32 * c0 / (ε ^ 2 * Real.sqrt γ)) := by ring
    unfold r0
    rw [e]
    linarith
  have h3b : 4 * c0 / (r0 W * Real.sqrt γ) ≤ ε ^ 2 / 16 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hr0 hsγpos.le
    have e : 64 * c0 / (ε ^ 2 * Real.sqrt γ) * Real.sqrt γ = 64 * c0 / ε ^ 2 := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)] at h1
    linarith
  -- (4) Q and K
  have hP21 : 1 ≤ P₂ := by linarith
  set N₀ := N0 P₂ W with hN₀
  have hN₀1 : 1 ≤ N₀ := by
    rw [hN₀]; unfold N0
    exact Real.one_le_rpow hP21 (by positivity)
  have hsN₀ : 1 ≤ Real.sqrt N₀ := by
    rw [Real.one_le_sqrt]; exact hN₀1
  refine ⟨4 * N₀ * T, Real.sqrt N₀ * T,
    max (N₀ * Y₀) (max (N₀ ^ 2) (max (P₂ ^ (2 / γ)) (max (P₂ ^ 4) (max X₁ 3)))),
    by have := one_le_mul_of_one_le_of_one_le hN₀1 hT1; linarith,
    one_le_mul_of_one_le_of_one_le hsN₀ hT1, ?_⟩
  intro X hXX θ hθ
  simp only [max_le_iff] at hXX
  obtain ⟨hXa, hXb, hXc, hXd, hXe, hX3⟩ := hXX
  have hXpos : 0 < X := by linarith
  set M := (normCount gaussLattice X : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hNX := hN X hXe
  set z := X ^ γ with hz
  have hzP : P₂ < z := by
    have h1 : (P₂ ^ (2 / γ)) ^ γ ≤ X ^ γ :=
      Real.rpow_le_rpow (by positivity) hXc hγpos.le
    rw [← Real.rpow_mul (by linarith), div_mul_cancel₀ _ hγpos.ne', Real.rpow_two] at h1
    have : P₂ < P₂ ^ 2 := by
      have := mul_lt_mul_of_pos_left (show (1 : ℝ) < P₂ by linarith)
        (show (0 : ℝ) < P₂ by linarith)
      rw [sq]; linarith
    linarith
  have hz2 : 2 ≤ z := by linarith
  have hlogz : Real.log z = γ * Real.log X := Real.log_rpow hXpos γ
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hsN₀X : N₀ ≤ Real.sqrt X := Real.le_sqrt_of_sq_le hXb
  obtain ⟨hEV1, hEV2⟩ := hEV P₁ P₂ z hP15 hP12 hzP
  -- the bound for one `m`
  have hm_bound : ∀ m ∈ calG W,
      ∑ᶠ y ∈ gaussBall (X / m), wW W y * ‖Gm m (θ * (starRingEnd ℂ) y)‖ ^ 2
        ≤ 1 / 4 * (4 / r0 W + εR) * X * E W z VQ * (1 / (m : ℝ)) := by
    intro m hm
    have hmN := calG_mem_normSet hWs hm
    have hm0 : 0 < m := (mem_normSet_gauss.mp hmN).1
    have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
    have hmN0 : (m : ℝ) ≤ N₀ := calG_le_N0 hP21 hm
    have hYlow : X / N₀ ≤ X / m := div_le_div_of_nonneg_left hXpos.le hm0' hmN0
    have hY : Y₀ ≤ X / m := by
      refine le_trans ?_ hYlow
      rw [le_div_iff₀ (by linarith)]; linarith
    have hYsqrt : Real.sqrt X ≤ X / m := by
      refine le_trans ?_ hYlow
      rw [le_div_iff₀ (by linarith)]
      calc Real.sqrt X * N₀ ≤ Real.sqrt X * Real.sqrt X :=
            mul_le_mul_of_nonneg_left hsN₀X (Real.sqrt_nonneg _)
        _ = X := Real.mul_self_sqrt hXpos.le
    have hzY : z ≤ (X / m) ^ (2 * γ) := by
      calc z = (Real.sqrt X) ^ (2 * γ) := by
            rw [hz, Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]; congr 1; ring
        _ ≤ (X / m) ^ (2 * γ) :=
            Real.rpow_le_rpow (Real.sqrt_nonneg _) hYsqrt (by positivity)
    have hYpos : 0 < X / m := by positivity
    rw [finsum_mem_eq_finite_toFinset_sum _ (gaussBall_fin (X / m))]
    calc ∑ y ∈ (gaussBall_fin (X / m)).toFinset,
          wW W y * ‖Gm m (θ * (starRingEnd ℂ) y)‖ ^ 2
        ≤ ∑ y ∈ (gaussBall_fin (X / m)).toFinset,
          (1 / 4 * E W z (fun Q => rho Q y)) * ‖Gm m (θ * (starRingEnd ℂ) y)‖ ^ 2 := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hy' := (gaussBall_fin (X / m)).mem_toFinset.mp hy
          have hy0 : y ≠ 0 := by
            rintro rfl
            have := hy'.2.1
            simp [N] at this
          exact mul_le_mul_of_nonneg_right (hMaj P₁ P₂ z hP15 hP12 hzP y hy'.1 hy0)
            (by positivity)
      _ = 1 / 4 * E W z (fun Q => ∑ y ∈ (gaussBall_fin (X / m)).toFinset,
            rho Q y * ‖Gm m (θ * (starRingEnd ℂ) y)‖ ^ 2) := by
          rw [E_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [E_mul_const]; ring
      _ ≤ 1 / 4 * E W z (fun Q => (4 / r0 W + εR) * (X / m) * VQ Q) := by
          refine mul_le_mul_of_nonneg_left (E_mono ?_) (by norm_num)
          intro A hA
          have hQs : ∀ p ∈ W ∪ A, IsSplit p ∧ (p : ℝ) < z := by
            intro p hp
            rcases Finset.mem_union.mp hp with h | h
            · exact ⟨hWs p h, lt_of_le_of_lt (le_of_mem_window (by linarith) h) hzP⟩
            · have := Finset.mem_powerset.mp hA h
              exact mem_splitBelow.mp (Finset.mem_sdiff.mp this).1
          have hRQ := fun φ : ℂ => hR (X / m) hY z hz2 hzY (W ∪ A) hQs φ
          have hV := VQ_nonneg (W ∪ A)
          have hVY : 0 ≤ VQ (W ∪ A) * (X / m) := mul_nonneg hV hYpos.le
          have hcore := core_bound hW (Q₁ := T) (K₁ := T) (Y := X / m)
            (cI := 4 * (VQ (W ∪ A) * (X / m))) (cII := εR * (VQ (W ∪ A) * (X / m)))
            (Qs := W ∪ A) (θ := θ) hmN (mul_nonneg hεR0 hVY)
            (by
              refine (hRQ 0).1.trans ?_
              have h1 : Real.pi * (1 + C₃ * δ) ≤ 4 := by
                have hpi := Real.pi_lt_d2
                have hpi0 := Real.pi_pos
                have : C₃ * δ ≤ 1 / 10 := le_trans (by gcongr) h1a
                have := mul_le_mul_of_nonneg_left
                  (show 1 + C₃ * δ ≤ 11 / 10 by linarith) hpi0.le
                linarith
              calc Real.pi * (1 + C₃ * δ) * VQ (W ∪ A) * (X / m)
                  = Real.pi * (1 + C₃ * δ) * (VQ (W ∪ A) * (X / m)) := by ring
                _ ≤ 4 * (VQ (W ∪ A) * (X / m)) := by gcongr)
            (by
              intro φ hφ
              refine ((hRQ φ).2 hφ).trans ?_
              have h1 : C₃ * (δ + T ^ (-(1 / 2 : ℝ)) + T ^ (-(3 / 2 : ℝ))) ≤ εR := by
                rw [hεR]
                have : 0 ≤ δ + T ^ (-(1 / 2 : ℝ)) + T ^ (-(3 / 2 : ℝ)) := by
                  rw [hTa]; positivity
                gcongr
              calc C₃ * (δ + T ^ (-(1 / 2 : ℝ)) + T ^ (-(3 / 2 : ℝ))) * VQ (W ∪ A) * (X / m)
                  = C₃ * (δ + T ^ (-(1 / 2 : ℝ)) + T ^ (-(3 / 2 : ℝ)))
                      * (VQ (W ∪ A) * (X / m)) := by ring
                _ ≤ εR * (VQ (W ∪ A) * (X / m)) := by gcongr)
            (fun b hb hb0 hbn => not_major_of hT0 hT0 hXpos hm0 hmN0 hθ hb hb0 hbn)
          refine hcore.trans ?_
          have hrm : r0 W ≤ r gaussLattice m := r0_le_r hW hWs hm
          have h1 : 4 * (VQ (W ∪ A) * (X / m)) / r gaussLattice m
              ≤ 4 * (VQ (W ∪ A) * (X / m)) / r0 W :=
            div_le_div_of_nonneg_left (by positivity) hr0pos hrm
          have e : 4 * (VQ (W ∪ A) * (X / m)) / r0 W + εR * (VQ (W ∪ A) * (X / m))
              = (4 / r0 W + εR) * (X / m) * VQ (W ∪ A) := by ring
          linarith
      _ = 1 / 4 * (4 / r0 W + εR) * X * E W z VQ * (1 / (m : ℝ)) := by
          rw [E_const_mul]; ring
  -- the sum over `m`
  have hA0 : 0 ≤ 4 / r0 W + εR := by positivity
  have hS2 : ∑ᶠ m ∈ calG W, ∑ᶠ y ∈ gaussBall (X / m),
      wW W y * ‖Gm m (θ * (starRingEnd ℂ) y)‖ ^ 2 ≤ ε ^ 2 / 8 * M := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (calG_fin hP21)] at hEV1 ⊢
    have hEV3 : (∑ m ∈ (calG_fin (P₁ := P₁) hP21).toFinset, 1 / (m : ℝ)) * E W z VQ
        ≤ c0 / Real.sqrt (Real.log z) :=
      hEV1.trans (hEV2.trans (by gcongr))
    have hsl : 0 < Real.sqrt (Real.log X) := Real.sqrt_pos.mpr hlogX
    calc ∑ m ∈ (calG_fin (P₁ := P₁) hP21).toFinset, ∑ᶠ y ∈ gaussBall (X / m),
          wW W y * ‖Gm m (θ * (starRingEnd ℂ) y)‖ ^ 2
        ≤ ∑ m ∈ (calG_fin (P₁ := P₁) hP21).toFinset,
            1 / 4 * (4 / r0 W + εR) * X * E W z VQ * (1 / (m : ℝ)) :=
          Finset.sum_le_sum fun m hm => hm_bound m ((calG_fin hP21).mem_toFinset.mp hm)
      _ = 1 / 4 * (4 / r0 W + εR) * X
            * ((∑ m ∈ (calG_fin (P₁ := P₁) hP21).toFinset, 1 / (m : ℝ)) * E W z VQ) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 1 / 4 * (4 / r0 W + εR) * X * (c0 / Real.sqrt (Real.log z)) :=
          mul_le_mul_of_nonneg_left hEV3 (by positivity)
      _ = (4 / r0 W + εR) * c0 / Real.sqrt γ * (1 / 4 * (X / Real.sqrt (Real.log X))) := by
          rw [hlogz, Real.sqrt_mul hγpos.le]
          field_simp
      _ ≤ (4 / r0 W + εR) * c0 / Real.sqrt γ * M :=
          mul_le_mul_of_nonneg_left hNX (by positivity)
      _ ≤ ε ^ 2 / 8 * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM0
          have e : (4 / r0 W + εR) * c0 / Real.sqrt γ
              = 4 * c0 / (r0 W * Real.sqrt γ) + c0 * εR / Real.sqrt γ := by
            field_simp
          rw [e]; linarith
  -- the norms with `n₁ ∈ 𝒢`
  obtain ⟨hcs1, hcs2⟩ := hCS W hWs X θ hXpos.le
  have hgood : ∑ n ∈ (normsUpTo gaussLattice X).filter (fun n => n1 W n ∈ calG W),
      ‖Sn gaussLattice n θ‖ / r gaussLattice n ≤ ε / 2 * M := by
    refine hcs1.trans (hcs2.trans ?_)
    calc Real.sqrt M * Real.sqrt (∑ᶠ m ∈ calG W, ∑ᶠ y ∈ gaussBall (X / m),
            wW W y * ‖Gm m (θ * (starRingEnd ℂ) y)‖ ^ 2)
        ≤ Real.sqrt M * Real.sqrt (ε ^ 2 / 8 * M) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hS2) (Real.sqrt_nonneg _)
      _ = Real.sqrt (M * (ε ^ 2 / 8 * M)) := (Real.sqrt_mul hM0 _).symm
      _ ≤ Real.sqrt ((ε / 2 * M) ^ 2) := Real.sqrt_le_sqrt (by
            have h := sq_nonneg (ε * M)
            have e : (ε / 2 * M) ^ 2 - M * (ε ^ 2 / 8 * M) = (ε * M) ^ 2 / 8 := by ring
            linarith)
      _ = ε / 2 * M := Real.sqrt_sq (by positivity)
  -- the exceptional norms
  have hbad : ∑ n ∈ (normsUpTo gaussLattice X).filter (fun n => ¬ n1 W n ∈ calG W),
      ‖Sn gaussLattice n θ‖ / r gaussLattice n ≤ ε / 2 * M := by
    calc ∑ n ∈ (normsUpTo gaussLattice X).filter (fun n => ¬ n1 W n ∈ calG W),
          ‖Sn gaussLattice n θ‖ / r gaussLattice n
        ≤ ∑ _n ∈ (normsUpTo gaussLattice X).filter (fun n => ¬ n1 W n ∈ calG W), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => term_le_one n θ
      _ = (((normsUpTo gaussLattice X).filter (fun n => n1 W n ∉ calG W)).card : ℝ) := by
          simp
      _ ≤ C₂ * (Real.exp (-κ / 4) + P₁⁻¹) * M := hX P₁ P₂ X hP15 hP12 hXd
      _ ≤ c2 * (Real.exp (-κ / 4) + P₁⁻¹) * M := by gcongr
      _ ≤ ε / 2 * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM0
          have e : c2 * (Real.exp (-κ / 4) + P₁⁻¹) = c2 * Real.exp (-κ / 4) + c2 / P₁ := by
            ring
          rw [e]; linarith
  rw [← Finset.sum_filter_add_sum_filter_not (normsUpTo gaussLattice X)
    (fun n => n1 W n ∈ calG W)]
  calc _ ≤ ε / 2 * M + ε / 2 * M := add_le_add hgood hbad
    _ = ε * M := by ring
    _ ≤ ε₀ * M := mul_le_mul_of_nonneg_right hεε₀ hM0

/-- The statement `thmE_of_lemR` of `FibreSums.lean`, proved. -/
theorem thmE_of_lemR_proof (hR : LemmaR) (hX : LemmaX) (hW : LemmaWindow) (hCS : InequalityCS)
    (hMaj : Majorant) (hEV : InequalityEV) (hN : NormCountLower) : TheoremE :=
  thmE_of_lemRWeak (lemRWeak_of_lemR hR) hX hW hCS hMaj hEV hN

/-! ## Lemma `ds:lem:window`: unique factorisation in `ℤ[i]` -/

/-- Every Gaussian integer of norm `n₁ n₂`, `gcd(n₁, n₂) = 1`, is a product `x y` with
`N(x) = n₁`, `N(y) = n₂`. -/
theorem gi_factor {z : GaussianInt} {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hcop : n₁.Coprime n₂)
    (hz : z.norm = (n₁ : ℤ) * n₂) :
    ∃ x y : GaussianInt, z = x * y ∧ x.norm = n₁ ∧ y.norm = n₂ := by
  classical
  obtain ⟨z', hz'⟩ := EuclideanDomain.gcd_dvd_left z (n₁ : GaussianInt)
  obtain ⟨w, hw⟩ := EuclideanDomain.gcd_dvd_right z (n₁ : GaussianInt)
  have hbez := EuclideanDomain.gcd_eq_gcd_ab z (n₁ : GaussianInt)
  have hdg : ∀ c : GaussianInt, c ∣ z → c ∣ (n₁ : GaussianInt) →
      c ∣ EuclideanDomain.gcd z (n₁ : GaussianInt) := fun c h1 h2 => EuclideanDomain.dvd_gcd h1 h2
  generalize EuclideanDomain.gcd z (n₁ : GaussianInt) = x at hz' hw hbez hdg
  generalize EuclideanDomain.gcdA z (n₁ : GaussianInt) = a at hbez
  generalize EuclideanDomain.gcdB z (n₁ : GaussianInt) = b at hbez
  have hn₁' : (n₁ : GaussianInt) ≠ 0 := by exact_mod_cast hn₁.ne'
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hw
    exact hn₁' hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hw
    exact hn₁' hw
  have hcopr : IsCoprime z' w := by
    refine ⟨a, b, ?_⟩
    apply mul_left_cancel₀ hx0
    linear_combination (-a) * hz' - b * hw - hbez
  have hzn : z * star z = (n₁ : GaussianInt) * n₂ := by
    rw [← Zsqrtd.norm_eq_mul_conj, hz]; push_cast; rfl
  have h1 : z' * star z = w * n₂ := by
    apply mul_left_cancel₀ hx0
    linear_combination (-(star z)) * hz' + hzn + (n₂ : GaussianInt) * hw
  have h2 : w ∣ star z := hcopr.symm.dvd_of_dvd_mul_left ⟨n₂, h1⟩
  have h3 : star w ∣ z := by
    obtain ⟨t, ht⟩ := h2
    exact ⟨star t, by rw [← star_mul', ← ht, star_star]⟩
  have h4 : star w ∣ (n₁ : GaussianInt) := by
    refine ⟨star x, ?_⟩
    have := congrArg star hw
    rw [star_mul', star_natCast] at this
    rw [this]; ring
  have h5 : star w ∣ x := hdg _ h3 h4
  have hab : x.norm * w.norm = (n₁ : ℤ) * n₁ := by
    rw [← Zsqrtd.norm_mul, ← hw, Zsqrtd.norm_natCast]
  have hb_dvd : w.norm ∣ x.norm := by
    obtain ⟨t, ht⟩ := h5
    rw [ht, Zsqrtd.norm_mul, Zsqrtd.norm_conj]
    exact dvd_mul_right _ _
  have hzx : z.norm = x.norm * z'.norm := by rw [← Zsqrtd.norm_mul, ← hz']
  have ha_dvd : x.norm ∣ (n₁ : ℤ) := by
    obtain ⟨u, v, huv⟩ := Nat.Coprime.isCoprime hcop
    have e : (n₁ : ℤ) = u * ((n₁ : ℤ) * n₁) + v * ((n₁ : ℤ) * n₂) := by
      linear_combination (-(n₁ : ℤ)) * huv
    rw [e]
    exact dvd_add (Dvd.dvd.mul_left ⟨w.norm, hab.symm⟩ _)
      (Dvd.dvd.mul_left ⟨z'.norm, by rw [← hz, hzx]⟩ _)
  have hxpos : 0 < x.norm := GaussianInt.norm_pos.mpr hx0
  have hwpos : 0 < w.norm := GaussianInt.norm_pos.mpr hw0
  have hn₁pos : (0 : ℤ) < n₁ := by exact_mod_cast hn₁
  have hxle : x.norm ≤ n₁ := Int.le_of_dvd hn₁pos ha_dvd
  have hwle : w.norm ≤ x.norm := Int.le_of_dvd hxpos hb_dvd
  have hxn : x.norm = n₁ := by
    have h6 : (n₁ : ℤ) * n₁ ≤ n₁ * w.norm := by
      rw [← hab]; exact mul_le_mul_of_nonneg_right hxle hwpos.le
    have h7 : (n₁ : ℤ) ≤ w.norm := le_of_mul_le_mul_left h6 hn₁pos
    linarith
  refine ⟨x, z', hz', hxn, ?_⟩
  have h8 : (n₁ : ℤ) * z'.norm = n₁ * n₂ := by rw [← hxn, ← hzx, hz, hxn]
  exact mul_left_cancel₀ hn₁pos.ne' h8

/-- If `x y = x' y'` with `N(x) = n₁`, `N(y') = n₂` coprime, then `x ∣ x'`. -/
theorem gi_dvd_of {x x' y y' : GaussianInt} {n₁ n₂ : ℕ} (hcop : n₁.Coprime n₂)
    (hx : x.norm = n₁) (hy' : y'.norm = n₂) (h : x * y = x' * y') : x ∣ x' := by
  have hc : IsCoprime x y' := by
    obtain ⟨a, b, hab⟩ := Nat.Coprime.isCoprime hcop
    refine ⟨a * star x, b * star y', ?_⟩
    have h1 : (n₁ : GaussianInt) = x * star x := by
      rw [← Zsqrtd.norm_eq_mul_conj, hx]; simp
    have h2 : (n₂ : GaussianInt) = y' * star y' := by
      rw [← Zsqrtd.norm_eq_mul_conj, hy']; simp
    have h3 : (a : GaussianInt) * n₁ + b * n₂ = 1 := by
      have := congrArg (Int.cast : ℤ → GaussianInt) hab
      push_cast at this
      exact this
    rw [h1, h2] at h3
    linear_combination h3
  exact hc.dvd_of_dvd_mul_right ⟨y, by rw [← h]⟩

theorem mem_gauss_iff {z : ℂ} : z ∈ gaussLattice ↔ ∃ g : GaussianInt, GaussianInt.toComplex g = z := by
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨a, b⟩, by simp [GaussianInt.toComplex_def]⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g.re, g.im, GaussianInt.toComplex_def g⟩

theorem N_toComplex (g : GaussianInt) : N (GaussianInt.toComplex g) = (g.norm : ℝ) :=
  (GaussianInt.intCast_real_norm g).symm

/-- The units of `ℤ[i]`, as complex numbers. -/
def unitsC : Finset ℂ := {1, -1, Complex.I, -Complex.I}

theorem unitsC_card : unitsC.card = 4 := by
  unfold unitsC
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp [Complex.ext_iff] <;> norm_num

theorem mem_unitsC_of {u : ℂ} (hu : u ∈ gaussLattice) (hN : N u = 1) : u ∈ unitsC := by
  obtain ⟨a, b, rfl⟩ := hu
  rw [N_gauss] at hN
  have h : a ^ 2 + b ^ 2 = 1 := by exact_mod_cast hN
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have ha2 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg a]
  have hb2 : -1 ≤ b := by nlinarith [sq_nonneg a]
  unfold unitsC
  interval_cases a <;> interval_cases b <;> simp_all

theorem unitsC_props {u : ℂ} (hu : u ∈ unitsC) :
    u ∈ gaussLattice ∧ u⁻¹ ∈ gaussLattice ∧ N u = 1 ∧ u ≠ 0 := by
  unfold unitsC at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact ⟨⟨1, 0, by simp⟩, ⟨1, 0, by simp⟩, by simp [N], by simp⟩
  · exact ⟨⟨-1, 0, by simp⟩, ⟨-1, 0, by simp [inv_neg]⟩, by simp [N], by simp⟩
  · exact ⟨⟨0, 1, by simp⟩, ⟨0, -1, by simp⟩, by simp [N], by simp⟩
  · exact ⟨⟨0, -1, by simp⟩, ⟨0, 1, by simp [inv_neg]⟩, by simp [N], by simp⟩

theorem mul_mem_Phi {n₁ n₂ : ℕ} {x y : ℂ} (hx : x ∈ Phi gaussLattice n₁)
    (hy : y ∈ Phi gaussLattice n₂) : x * y ∈ Phi gaussLattice (n₁ * n₂) :=
  ⟨gauss_mul hx.1 hy.1, by rw [N_mul, hx.2, hy.2]; push_cast; ring⟩

theorem unit_mul_mem_Phi {n : ℕ} {u x : ℂ} (hu : u ∈ gaussLattice) (hN : N u = 1)
    (hx : x ∈ Phi gaussLattice n) : u * x ∈ Phi gaussLattice n :=
  ⟨gauss_mul hu hx.1, by rw [N_mul, hN, hx.2, one_mul]⟩

theorem ne_zero_of_mem_Phi {n : ℕ} (hn : 0 < n) {x : ℂ} (hx : x ∈ Phi gaussLattice n) :
    x ≠ 0 := by
  rintro rfl
  have h1 := hx.2
  rw [N, map_zero] at h1
  have h2 : n = 0 := by exact_mod_cast h1.symm
  omega

/-- Existence of the factorisation, for complex numbers. -/
theorem exists_factor {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hcop : n₁.Coprime n₂) {z : ℂ}
    (hz : z ∈ Phi gaussLattice (n₁ * n₂)) :
    ∃ x ∈ Phi gaussLattice n₁, ∃ y ∈ Phi gaussLattice n₂, x * y = z := by
  obtain ⟨g, rfl⟩ := mem_gauss_iff.mp hz.1
  have hg : g.norm = (n₁ : ℤ) * n₂ := by
    have := hz.2
    rw [N_toComplex] at this
    exact_mod_cast this
  obtain ⟨x, y, rfl, hx, hy⟩ := gi_factor hn₁ hcop hg
  refine ⟨GaussianInt.toComplex x, ⟨mem_gauss_iff.mpr ⟨x, rfl⟩, ?_⟩,
    GaussianInt.toComplex y, ⟨mem_gauss_iff.mpr ⟨y, rfl⟩, ?_⟩, (map_mul _ _ _).symm⟩
  · rw [N_toComplex, hx]; simp
  · rw [N_toComplex, hy]; simp

/-- Uniqueness of the factorisation up to units. -/
theorem fibre_assoc {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hcop : n₁.Coprime n₂) {x x' y y' : ℂ}
    (hx : x ∈ Phi gaussLattice n₁) (hx' : x' ∈ Phi gaussLattice n₁)
    (hy : y ∈ Phi gaussLattice n₂) (hy' : y' ∈ Phi gaussLattice n₂)
    (h : x * y = x' * y') : ∃ u ∈ unitsC, x' = u * x := by
  obtain ⟨gx, rfl⟩ := mem_gauss_iff.mp hx.1
  obtain ⟨gx', rfl⟩ := mem_gauss_iff.mp hx'.1
  obtain ⟨gy, rfl⟩ := mem_gauss_iff.mp hy.1
  obtain ⟨gy', rfl⟩ := mem_gauss_iff.mp hy'.1
  have nx : gx.norm = n₁ := by
    have := hx.2; rw [N_toComplex] at this; exact_mod_cast this
  have ny' : gy'.norm = n₂ := by
    have := hy'.2; rw [N_toComplex] at this; exact_mod_cast this
  have hG : gx * gy = gx' * gy' := by
    apply GaussianInt.toComplex_injective
    rw [map_mul, map_mul]; exact h
  obtain ⟨t, rfl⟩ := gi_dvd_of hcop nx ny' hG
  refine ⟨GaussianInt.toComplex t, mem_unitsC_of (mem_gauss_iff.mpr ⟨t, rfl⟩) ?_, ?_⟩
  · have h1 := hx'.2
    rw [map_mul, N_mul, hx.2] at h1
    have hn : (0 : ℝ) < n₁ := by exact_mod_cast hn₁
    exact mul_left_cancel₀ hn.ne' (by rw [h1, mul_one])
  · rw [map_mul, mul_comm]

/-- The map `(x, y) ↦ xy` from `Φ_{n₁} × Φ_{n₂}` to `Φ_{n₁n₂}` is exactly four-to-one. -/
theorem fibre_card {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hcop : n₁.Coprime n₂) {z : ℂ}
    (hz : z ∈ Phi gaussLattice (n₁ * n₂)) :
    (((Phi_fin n₁).toFinset ×ˢ (Phi_fin n₂).toFinset).filter
      (fun p : ℂ × ℂ => p.1 * p.2 = z)).card = 4 := by
  obtain ⟨x₀, hx₀, y₀, hy₀, rfl⟩ := exists_factor hn₁ hcop hz
  have hx₀0 : x₀ ≠ 0 := ne_zero_of_mem_Phi hn₁ hx₀
  have hfib : ((Phi_fin n₁).toFinset ×ˢ (Phi_fin n₂).toFinset).filter
      (fun p : ℂ × ℂ => p.1 * p.2 = x₀ * y₀)
      = unitsC.image (fun u : ℂ => (u * x₀, u⁻¹ * y₀)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      obtain ⟨u, hu, rfl⟩ := fibre_assoc hn₁ hcop hx₀ hx hy₀ hy hxy.symm
      obtain ⟨-, -, -, hu0⟩ := unitsC_props hu
      refine ⟨u, hu, rfl, ?_⟩
      have h1 : u * x₀ * y = x₀ * y₀ := hxy
      have h2 : x₀ * (u * y) = x₀ * y₀ := by rw [← h1]; ring
      have h3 := mul_left_cancel₀ hx₀0 h2
      rw [← h3]; field_simp
    · rintro ⟨u, hu, rfl, rfl⟩
      obtain ⟨hu1, hu2, hu3, hu0⟩ := unitsC_props hu
      have hu4 : N u⁻¹ = 1 := by
        have : N (u * u⁻¹) = 1 := by rw [mul_inv_cancel₀ hu0]; simp [N]
        rw [N_mul, hu3, one_mul] at this
        exact this
      refine ⟨⟨unit_mul_mem_Phi hu1 hu3 hx₀, unit_mul_mem_Phi hu2 hu4 hy₀⟩, ?_⟩
      field_simp
  rw [hfib, Finset.card_image_of_injective, unitsC_card]
  intro u v huv
  simp only [Prod.mk.injEq] at huv
  exact mul_right_cancel₀ hx₀0 huv.1

/-- Summation over `Φ_{n₁n₂}` through the product map. -/
theorem sum_Phi_mul {M : Type*} [AddCommMonoid M] {n₁ n₂ : ℕ} (hn₁ : 0 < n₁)
    (hcop : n₁.Coprime n₂) (f : ℂ → M) :
    ∑ p ∈ (Phi_fin n₁).toFinset ×ˢ (Phi_fin n₂).toFinset, f (p.1 * p.2)
      = 4 • ∑ z ∈ (Phi_fin (n₁ * n₂)).toFinset, f z := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℂ × ℂ => p.1 * p.2)
    (t := (Phi_fin (n₁ * n₂)).toFinset) (fun p hp => by
      rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hp
      rw [Set.Finite.mem_toFinset]
      exact mul_mem_Phi hp.1 hp.2), Finset.smul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Set.Finite.mem_toFinset] at hz
  rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2] :
    ∀ p ∈ ((Phi_fin n₁).toFinset ×ˢ (Phi_fin n₂).toFinset).filter
      (fun p : ℂ × ℂ => p.1 * p.2 = z), f (p.1 * p.2) = f z),
    Finset.sum_const, fibre_card hn₁ hcop hz]

/-! ### The arithmetic of `n = n₁ n₂` -/

theorem n1_factorization {W : Finset ℕ} (hW : ∀ p ∈ W, p.Prime) (n q : ℕ) :
    (n1 W n).factorization q = if q ∈ W then n.factorization q else 0 := by
  unfold n1
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hW p hp).ne_zero),
    Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by rw [(hW p hp).factorization_pow] :
    ∀ p ∈ W, ((p ^ n.factorization p).factorization) q
      = (Finsupp.single p (n.factorization p)) q)]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq]

theorem n1_ne_zero {W : Finset ℕ} (hW : ∀ p ∈ W, p.Prime) (n : ℕ) : n1 W n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hW p hp).ne_zero

theorem n1_dvd {W : Finset ℕ} (hW : ∀ p ∈ W, p.Prime) {n : ℕ} (hn : n ≠ 0) : n1 W n ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (n1_ne_zero hW n) hn]
  intro q
  rw [n1_factorization hW]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem n1_mul_n2 {W : Finset ℕ} (hW : ∀ p ∈ W, p.Prime) {n : ℕ} (hn : n ≠ 0) :
    n = n1 W n * n2 W n := (Nat.mul_div_cancel' (n1_dvd hW hn)).symm

theorem n1_coprime_n2 {W : Finset ℕ} (hW : ∀ p ∈ W, p.Prime) {n : ℕ} (hn : n ≠ 0) :
    (n1 W n).Coprime (n2 W n) := by
  apply Nat.coprime_of_dvd
  intro q hq hq1 hq2
  have h1 := hq.factorization_pos_of_dvd (n1_ne_zero hW n) hq1
  rw [n1_factorization hW] at h1
  have hqW : q ∈ W := by
    by_contra h
    rw [if_neg h] at h1
    exact lt_irrefl _ h1
  have hn2 : n2 W n ≠ 0 := by
    intro h
    have := n1_mul_n2 hW hn
    rw [h, mul_zero] at this
    exact hn this
  have h2 := hq.factorization_pos_of_dvd hn2 hq2
  unfold n2 at h2
  rw [Nat.factorization_div (n1_dvd hW hn), Finsupp.tsub_apply, n1_factorization hW,
    if_pos hqW] at h2
  omega

/-! ### The proof of Lemma `ds:lem:window` -/

theorem conj_e (t : ℝ) : (starRingEnd ℂ) (e t) = e (-t) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  have : (2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem e_add (a b : ℝ) : e (a + b) = e a * e b := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

theorem ip_sub (φ x x' : ℂ) : ip φ (x - x') = ip φ x + -ip φ x' := by
  unfold ip
  rw [map_sub, mul_sub, Complex.sub_re]; ring

theorem norm_of_mem_Phi {m : ℕ} {x : ℂ} (hx : x ∈ Phi gaussLattice m) :
    ‖x‖ = Real.sqrt m := by
  have := hx.2
  rw [N_eq] at this
  rw [← this, Real.sqrt_sq (norm_nonneg _)]

/-- **Lemma `ds:lem:window`**, proved (unique factorisation in `ℤ[i]` from Mathlib's Euclidean
structure on `GaussianInt`). -/
theorem lem_window_proof : LemmaWindow := by
  intro W hW
  have hWp : ∀ p ∈ W, p.Prime := fun p hp => (hW p hp).1
  refine ⟨?_, ?_⟩
  · intro n hn θ
    have hn0 : n ≠ 0 := by
      have := (mem_normSet_gauss.mp hn).1; omega
    have hmul := n1_mul_n2 hWp hn0
    have hcop := n1_coprime_n2 hWp hn0
    set a := n1 W n with ha
    set b := n2 W n with hb
    have ha0 : 0 < a := Nat.pos_of_ne_zero (n1_ne_zero hWp n)
    have hb0 : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · rw [h, mul_zero] at hmul; exact absurd hmul hn0
      · exact h
    obtain ⟨z, hzL, hz0, hzN⟩ := hn
    have hzP : z ∈ Phi gaussLattice (a * b) := ⟨hzL, by rw [hzN, hmul]⟩
    obtain ⟨x, hx, y, hy, -⟩ := exists_factor ha0 hcop hzP
    have haN : a ∈ normSet gaussLattice := ⟨x, hx.1, ne_zero_of_mem_Phi ha0 hx, hx.2⟩
    have hbN : b ∈ normSet gaussLattice := ⟨y, hy.1, ne_zero_of_mem_Phi hb0 hy, hy.2⟩
    have hra : (0 : ℝ) < r gaussLattice a := by exact_mod_cast r_pos' haN
    have hrb : (0 : ℝ) < r gaussLattice b := by exact_mod_cast r_pos' hbN
    -- the sum identity
    have hS : ∑ y ∈ (Phi_fin b).toFinset, Sn gaussLattice a (θ * (starRingEnd ℂ) y)
        = 4 * Sn gaussLattice n θ := by
      have h1 := sum_Phi_mul ha0 hcop (fun z => e (ip θ z))
      rw [Finset.sum_product_right, ← hmul, ← Sn_eq_sum, nsmul_eq_mul] at h1
      rw [← Nat.cast_ofNat (R := ℂ), ← h1]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Sn_eq_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      unfold ip
      rw [map_mul]; congr 1; ring
    have hr : (r gaussLattice a : ℝ) * r gaussLattice b = 4 * r gaussLattice n := by
      have h1 := sum_Phi_mul ha0 hcop (fun _ => (1 : ℕ))
      rw [Finset.sum_const, Finset.sum_const, Finset.card_product, ← r_eq_card, ← r_eq_card,
        ← hmul, ← r_eq_card] at h1
      simp only [smul_eq_mul, mul_one] at h1
      exact_mod_cast h1
    have hrn : (r gaussLattice n : ℝ) = r gaussLattice a * r gaussLattice b / 4 := by
      rw [hr]; ring
    have hSn : Sn gaussLattice n θ = 1 / 4 * ∑ᶠ y ∈ Phi gaussLattice b,
        Sn gaussLattice a (θ * (starRingEnd ℂ) y) := by
      rw [finsum_mem_eq_finite_toFinset_sum _ (Phi_fin b), hS]; ring
    refine ⟨haN, hbN, hcop, hmul, hSn, hrn, ?_⟩
    rw [finsum_mem_eq_finite_toFinset_sum _ (Phi_fin b)]
    have h4 : ‖Sn gaussLattice n θ‖ ≤ 1 / 4 * ∑ y ∈ (Phi_fin b).toFinset,
        ‖Sn gaussLattice a (θ * (starRingEnd ℂ) y)‖ := by
      rw [hSn, finsum_mem_eq_finite_toFinset_sum _ (Phi_fin b), norm_mul]
      have : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      rw [this]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    have h5 : ∀ y ∈ (Phi_fin b).toFinset, ‖Gm a (θ * (starRingEnd ℂ) y)‖
        = ‖Sn gaussLattice a (θ * (starRingEnd ℂ) y)‖ / r gaussLattice a := by
      intro y _
      unfold Gm
      rw [norm_div, Complex.norm_natCast]
    rw [Finset.sum_congr rfl h5, ← Finset.sum_div, hrn, div_le_iff₀ (by positivity)]
    calc ‖Sn gaussLattice n θ‖ ≤ 1 / 4 * ∑ y ∈ (Phi_fin b).toFinset,
          ‖Sn gaussLattice a (θ * (starRingEnd ℂ) y)‖ := h4
      _ = _ := by field_simp
  · intro m _ φ
    refine ⟨?_, ?_⟩
    · have h1 : ((‖Gm m φ‖ ^ 2 : ℝ) : ℂ) = Gm m φ * (starRingEnd ℂ) (Gm m φ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hSS : Sn gaussLattice m φ * (starRingEnd ℂ) (Sn gaussLattice m φ)
          = ∑ x ∈ (Phi_fin m).toFinset, ∑ x' ∈ (Phi_fin m).toFinset, e (ip φ (x - x')) := by
        rw [Sn_eq_sum, map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
        rw [conj_e, ← e_add, ip_sub]
      have conv : ∀ f : ℂ → ℂ, ∑ᶠ x ∈ Phi gaussLattice m, f x
          = ∑ x ∈ (Phi_fin m).toFinset, f x :=
        fun f => finsum_mem_eq_finite_toFinset_sum f _
      rw [h1]
      simp only [conv]
      rw [← hSS]
      unfold Gm
      rw [map_div₀, Complex.conj_natCast]
      ring
    · intro x hx x' hx'
      calc ‖x - x'‖ ≤ ‖x‖ + ‖x'‖ := norm_sub_le _ _
        _ = 2 * Real.sqrt m := by rw [norm_of_mem_Phi hx, norm_of_mem_Phi hx']; ring

/-- **Theorem E from the other lemmas**, with Lemma `ds:lem:window` discharged. -/
theorem thmE_of_lemR_proof' (hR : LemmaR) (hX : LemmaX) (hCS : InequalityCS)
    (hMaj : Majorant) (hEV : InequalityEV) (hN : NormCountLower) : TheoremE :=
  thmE_of_lemR_proof hR hX lem_window_proof hCS hMaj hEV hN

/-! ## `ds:eq:rn` (lower bound) and the sieve majorant `ds:eq:majorant` -/

/-- A power of a split prime has a representation `c² + d²` with `p ∤ c`. -/
theorem exists_primitive_rep {p : ℕ} (hp : IsSplit p) (v : ℕ) (hv : 1 ≤ v) :
    ∃ c d : ℤ, c ^ 2 + d ^ 2 = (p : ℤ) ^ v ∧ ¬ (p : ℤ) ∣ c := by
  have : Fact p.Prime := ⟨hp.1⟩
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.1
  have h5 := two_le_split hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by have := hp.2; omega)
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h
      simp at hab
      exact absurd (hab ▸ hp.1) (Nat.Prime.not_prime_pow (le_refl 2))
    · exact h
  have hab' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p := by exact_mod_cast hab
  have hpa : ¬ (p : ℤ) ∣ a := by
    intro h
    have h1 : p ∣ a := by exact_mod_cast h
    have ha0 : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0
        simp at hab
        exact absurd (hab ▸ hp.1) (Nat.Prime.not_prime_pow (le_refl 2))
      · exact h0
    have h2 := Nat.le_of_dvd ha0 h1
    nlinarith
  have hp2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    omega
  induction v with
  | zero => omega
  | succ v ih =>
    rcases Nat.eq_zero_or_pos v with h0 | h0
    · subst h0
      exact ⟨a, b, by simpa using hab', hpa⟩
    · obtain ⟨c, d, hcd, hpc⟩ := ih h0
      by_cases h : (p : ℤ) ∣ a * c - b * d
      · refine ⟨a * c + b * d, a * d - b * c, ?_, ?_⟩
        · linear_combination (c ^ 2 + d ^ 2) * hab' + (p : ℤ) * hcd
        · intro h'
          have h2 : (p : ℤ) ∣ 2 * (a * c) := by
            have := dvd_add h h'
            have e : (a : ℤ) * c - b * d + (a * c + b * d) = 2 * (a * c) := by ring
            rwa [e] at this
          rcases hpi.dvd_or_dvd h2 with h3 | h3
          · exact hp2 h3
          · rcases hpi.dvd_or_dvd h3 with h4 | h4
            · exact hpa h4
            · exact hpc h4
      · refine ⟨a * c - b * d, a * d + b * c, ?_, h⟩
        linear_combination (c ^ 2 + d ^ 2) * hab' + (p : ℤ) * hcd

theorem eight_le_r_of {n : ℕ} {c d : ℤ} (h : c ^ 2 + d ^ 2 = n) (hc : c ≠ 0) (hd : d ≠ 0)
    (hne : c ^ 2 ≠ d ^ 2) : 8 ≤ r gaussLattice n := by
  have h1 : c ≠ d := by rintro rfl; exact hne rfl
  have h2 : c ≠ -d := by rintro rfl; exact hne (by ring)
  let T : Finset (ℤ × ℤ) := {(c, d), (c, -d), (-c, d), (-c, -d), (d, c), (d, -c), (-d, c),
    (-d, -c)}
  have hT : T.card = 8 := by
    simp only [T]
    repeat rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
    simp
  have := card_le_r (n := n) T (by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linear_combination h)
  omega

theorem eight_le_r_split_pow {p : ℕ} (hp : IsSplit p) {v : ℕ} (hv : 1 ≤ v) :
    8 ≤ r gaussLattice (p ^ v) := by
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.1
  have h5 := two_le_split hp
  obtain ⟨c, d, hcd, hpc⟩ := exists_primitive_rep hp v hv
  have hpv : (p : ℤ) ∣ (p : ℤ) ^ v := dvd_pow_self _ (by omega)
  refine eight_le_r_of (c := c) (d := d) (by push_cast; exact hcd) ?_ ?_ ?_
  · rintro rfl; exact hpc (dvd_zero _)
  · rintro rfl
    have h1 : (p : ℤ) ∣ c ^ 2 := by
      have : c ^ 2 = (p : ℤ) ^ v := by linarith
      rw [this]; exact hpv
    exact hpc (hpi.dvd_of_dvd_pow h1)
  · intro hne
    have h1 : (p : ℤ) ∣ 2 * c ^ 2 := by
      have : 2 * c ^ 2 = (p : ℤ) ^ v := by linarith
      rw [this]; exact hpv
    rcases hpi.dvd_or_dvd h1 with h2 | h2
    · have := Int.le_of_dvd (by norm_num) h2
      omega
    · exact hpc (hpi.dvd_of_dvd_pow h2)

theorem four_le_r {n : ℕ} (hn : n ∈ normSet gaussLattice) : 4 ≤ r gaussLattice n := by
  obtain ⟨hn1, a, b, hab⟩ := mem_normSet_gauss.mp hn
  have h0 : ¬ (a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    simp at hab
    omega
  let T : Finset (ℤ × ℤ) := {(a, b), (-a, -b), (-b, a), (b, -a)}
  have hT : T.card = 4 := by
    simp only [T]
    repeat rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
    simp
  have := card_le_r (n := n) T (by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> linear_combination -hab)
  omega

/-- `r(n) ≥ 4 · 2^{#D}` for a norm `n` and a set `D` of split primes dividing `n`
(the lower bound in `ds:eq:rn`). -/
theorem r_lower_gen : ∀ D : Finset ℕ, (∀ p ∈ D, IsSplit p) → ∀ n ∈ normSet gaussLattice,
    (∀ p ∈ D, p ∣ n) → 4 * 2 ^ D.card ≤ r gaussLattice n := by
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _ n hn _
    simpa using four_le_r hn
  | insert p D hpD ih =>
    intro hs n hn hdiv
    have hps : IsSplit p := hs p (Finset.mem_insert_self _ _)
    have hpn : p ∣ n := hdiv p (Finset.mem_insert_self _ _)
    have hn0 : n ≠ 0 := by have := (mem_normSet_gauss.mp hn).1; omega
    obtain ⟨-, hn2N, -, hmul, -, hr, -⟩ :=
      (lem_window_proof {p} (by
        intro q hq; rw [Finset.mem_singleton] at hq; subst hq; exact hps)).1 n hn 0
    have hn1 : n1 {p} n = p ^ n.factorization p := by simp [n1]
    rw [hn1] at hmul hr
    have hv : 1 ≤ n.factorization p := hps.1.factorization_pos_of_dvd hn0 hpn
    have h8 := eight_le_r_split_pow hps hv
    have ih' := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)) (n2 {p} n) hn2N (by
      intro q hq
      have hqs := hs q (Finset.mem_insert_of_mem hq)
      have hqn : q ∣ p ^ n.factorization p * n2 {p} n := by
        rw [← hmul]; exact hdiv q (Finset.mem_insert_of_mem hq)
      have hne : q ≠ p := by rintro rfl; exact hpD hq
      exact (Nat.Coprime.pow_right _ ((Nat.coprime_primes hqs.1 hps.1).mpr hne)).dvd_of_dvd_mul_left
        hqn)
    have h8' : (8 : ℝ) ≤ r gaussLattice (p ^ n.factorization p) := by exact_mod_cast h8
    have ih'' : (4 * 2 ^ D.card : ℝ) ≤ r gaussLattice (n2 {p} n) := by exact_mod_cast ih'
    have : (4 * 2 ^ (insert p D).card : ℝ) ≤ r gaussLattice n := by
      rw [hr, Finset.card_insert_of_notMem hpD, pow_succ]
      have h0 : (0 : ℝ) ≤ 4 * 2 ^ D.card := by positivity
      nlinarith
    exact_mod_cast this

theorem natNorm_eq {y : ℂ} (hy : y ∈ gaussLattice) : (natNorm y : ℝ) = N y := by
  obtain ⟨a, b, rfl⟩ := hy
  have h0 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have h1 : N ((a : ℂ) + b * Complex.I) = ((a ^ 2 + b ^ 2).toNat : ℝ) := by
    rw [N_gauss]
    have : (((a ^ 2 + b ^ 2).toNat : ℤ) : ℝ) = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg h0]
    push_cast at this
    rw [← this]
  unfold natNorm
  rw [h1, Nat.floor_natCast]

theorem natNorm_mem_normSet {y : ℂ} (hy : y ∈ gaussLattice) (hy0 : y ≠ 0) :
    natNorm y ∈ normSet gaussLattice := ⟨y, hy, hy0, (natNorm_eq hy).symm⟩

theorem E_nonneg {W : Finset ℕ} {z : ℝ} {f : Finset ℕ → ℝ} (hf : ∀ Q, 0 ≤ f Q) :
    0 ≤ E W z f := by
  unfold E
  exact div_nonneg (Finset.sum_nonneg fun _ _ => hf _) (by positivity)

/-- **Inequality `ds:eq:majorant`**, proved: `w_𝒲(y) ≤ ¼ 𝔼 ρ_𝐐(y)`. (Holds for any finite set
`W` of split primes and any `z`.) -/
theorem majorant_gen (W : Finset ℕ) (z : ℝ) {y : ℂ} (hy : y ∈ gaussLattice) (hy0 : y ≠ 0) :
    wW W y ≤ 1 / 4 * E W z (fun Q => rho Q y) := by
  have hE0 : 0 ≤ E W z (fun Q => rho Q y) := E_nonneg fun Q => rho_nonneg Q y
  unfold wW
  split_ifs with hWd
  · set n := natNorm y with hn
    set S := splitBelow z \ W with hS
    set D := S.filter (fun p => p ∣ n) with hD
    have hDS : D ⊆ S := Finset.filter_subset _ _
    have hr : (4 * 2 ^ D.card : ℝ) ≤ r gaussLattice n := by
      have := r_lower_gen D (fun p hp => by
          have h1 := hDS hp
          rw [hS, Finset.mem_sdiff] at h1
          exact (mem_splitBelow.mp h1.1).1)
        n (natNorm_mem_normSet hy hy0) (fun p hp => (Finset.mem_filter.mp hp).2)
      exact_mod_cast this
    have hsum : (2 : ℝ) ^ (S \ D).card ≤ ∑ A ∈ S.powerset, rho (W ∪ A) y := by
      calc (2 : ℝ) ^ (S \ D).card = ∑ A ∈ (S \ D).powerset, (1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_powerset]; simp
        _ = ∑ A ∈ (S \ D).powerset, rho (W ∪ A) y := by
            refine Finset.sum_congr rfl fun A hA => ?_
            rw [Finset.mem_powerset] at hA
            unfold rho
            rw [if_pos]
            intro p hp
            rcases Finset.mem_union.mp hp with h | h
            · exact hWd p h
            · have h1 := hA h
              rw [Finset.mem_sdiff] at h1
              intro hdvd
              exact h1.2 (Finset.mem_filter.mpr ⟨h1.1, hdvd⟩)
        _ ≤ ∑ A ∈ S.powerset, rho (W ∪ A) y :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.powerset_mono.mpr Finset.sdiff_subset) fun _ _ _ => rho_nonneg _ _
    have hcard : (2 : ℝ) ^ (S \ D).card * 2 ^ D.card = 2 ^ S.card := by
      rw [← pow_add, Finset.card_sdiff_add_card_eq_card hDS]
    have hrpos : (0 : ℝ) < r gaussLattice n := lt_of_lt_of_le (by positivity) hr
    unfold E
    rw [← hS]
    calc 1 / (r gaussLattice n : ℝ) ≤ 1 / (4 * 2 ^ D.card) :=
          one_div_le_one_div_of_le (by positivity) hr
      _ = 1 / 4 * ((2 : ℝ) ^ (S \ D).card / 2 ^ S.card) := by
          rw [← hcard]; field_simp
      _ ≤ 1 / 4 * ((∑ A ∈ S.powerset, rho (W ∪ A) y) / 2 ^ S.card) := by
          gcongr
  · positivity

theorem eq_majorant_proof : Majorant := fun P₁ P₂ z _ _ _ _ hy hy0 =>
  majorant_gen (window P₁ P₂) z hy hy0

/-! ## Inequality `ds:eq:CS` -/

theorem calG_fin' (W : Finset ℕ) : (calG W).Finite := by
  refine ((W.powerset.image fun s => ∏ p ∈ s, p).finite_toSet).subset fun m hm => ?_
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_powerset]
  exact ⟨m.primeFactors, fun p hp => hm.2.1 p (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp), Nat.prod_primeFactors_of_squarefree hm.1⟩

theorem not_dvd_n2 {W : Finset ℕ} (hW : ∀ p ∈ W, p.Prime) {n : ℕ} (hn : n ≠ 0) {p : ℕ}
    (hp : p ∈ W) : ¬ p ∣ n2 W n := by
  intro hd
  have hn2 : n2 W n ≠ 0 := by
    intro h
    have := n1_mul_n2 hW hn
    rw [h, mul_zero] at this
    exact hn this
  have h2 := (hW p hp).factorization_pos_of_dvd hn2 hd
  unfold n2 at h2
  rw [Nat.factorization_div (n1_dvd hW hn), Finsupp.tsub_apply, n1_factorization hW,
    if_pos hp] at h2
  omega

theorem n1_mul_eq {W : Finset ℕ} (hW : ∀ p ∈ W, p.Prime) {m k : ℕ} (hm : m ∈ calG W)
    (hk0 : k ≠ 0) (hk : ∀ p ∈ W, ¬ p ∣ k) : n1 W (m * k) = m := by
  have hm0 : m ≠ 0 := hm.1.ne_zero
  apply Nat.eq_of_factorization_eq (n1_ne_zero hW _) hm0
  intro q
  rw [n1_factorization hW, Nat.factorization_mul hm0 hk0, Finsupp.add_apply]
  split_ifs with hq
  · rw [Nat.factorization_eq_zero_of_not_dvd (hk q hq), add_zero]
  · by_cases hqp : q.Prime
    · exact (Nat.factorization_eq_zero_of_not_dvd fun hd => hq (hm.2.1 q hqp hd)).symm
    · exact (Nat.factorization_eq_zero_of_not_prime m hqp).symm

theorem n2_mul_eq {W : Finset ℕ} (hW : ∀ p ∈ W, p.Prime) {m k : ℕ} (hm : m ∈ calG W)
    (hk0 : k ≠ 0) (hk : ∀ p ∈ W, ¬ p ∣ k) : n2 W (m * k) = k := by
  unfold n2
  rw [n1_mul_eq hW hm hk0 hk]
  exact Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hm.1.ne_zero)

theorem mem_normsUpTo' {X : ℝ} (hX : 0 ≤ X) {n : ℕ} :
    n ∈ normsUpTo gaussLattice X ↔ n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ X := by
  simp only [normsUpTo, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, (Nat.le_floor_iff hX).mp (by omega)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by have := (Nat.le_floor_iff hX).mpr h2; omega, h1⟩

theorem normSet_mul {m k : ℕ} (hm : m ∈ normSet gaussLattice) (hk : k ∈ normSet gaussLattice) :
    m * k ∈ normSet gaussLattice := by
  obtain ⟨x, hx, hx0, hxN⟩ := hm
  obtain ⟨y, hy, hy0, hyN⟩ := hk
  exact ⟨x * y, gauss_mul hx hy, mul_ne_zero hx0 hy0, by rw [N_mul, hxN, hyN]; push_cast; ring⟩

theorem wW_nonneg (W : Finset ℕ) (y : ℂ) : 0 ≤ wW W y := by
  unfold wW; split_ifs <;> positivity

/-- Summation of `w_𝒲` over a disc, grouped by the norm. -/
theorem sum_ball_w (W : Finset ℕ) {Y : ℝ} (hY : 0 ≤ Y) (h : ℂ → ℝ) :
    ∑ y ∈ (gaussBall_fin Y).toFinset, wW W y * h y
      = ∑ k ∈ (normsUpTo gaussLattice Y).filter (fun k => ∀ p ∈ W, ¬ p ∣ k),
          1 / (r gaussLattice k : ℝ) * ∑ y ∈ (Phi_fin k).toFinset, h y := by
  have hB : (gaussBall_fin Y).toFinset
      = (normsUpTo gaussLattice Y).biUnion (fun k => (Phi_fin k).toFinset) := by
    ext y
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion]
    constructor
    · rintro ⟨hy, h0, hN⟩
      have hy0 : y ≠ 0 := by
        rintro rfl
        simp [N] at h0
      exact ⟨natNorm y, (mem_normsUpTo' hY).mpr ⟨natNorm_mem_normSet hy hy0, by
        rw [natNorm_eq hy]; exact hN⟩, hy, (natNorm_eq hy).symm⟩
    · rintro ⟨k, hk, hy, hN⟩
      obtain ⟨hk1, hk2⟩ := (mem_normsUpTo' hY).mp hk
      have hkpos : 0 < k := (mem_normSet_gauss.mp hk1).1
      exact ⟨hy, by rw [hN]; exact_mod_cast hkpos, by rw [hN]; exact hk2⟩
  rw [hB, Finset.sum_biUnion, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hkey : ∀ y ∈ (Phi_fin k).toFinset, wW W y * h y
        = (if ∀ p ∈ W, ¬ p ∣ k then 1 / (r gaussLattice k : ℝ) else 0) * h y := by
      intro y hy
      rw [Set.Finite.mem_toFinset] at hy
      have hk : natNorm y = k := by
        have := natNorm_eq hy.1
        rw [hy.2] at this
        exact_mod_cast this
      unfold wW
      rw [hk]
    rw [Finset.sum_congr rfl hkey, ← Finset.mul_sum]
    split_ifs <;> simp
  · intro k _ k' _ hkk'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy hy'
    rw [Set.Finite.mem_toFinset] at hy hy'
    apply hkk'
    have : (k : ℝ) = k' := by rw [← hy.2, ← hy'.2]
    exact_mod_cast this

/-- The bijection `n ↦ (n₁, n₂)` from the norms `n ≤ X` with `n₁(n) ∈ 𝒢` onto the pairs `(m, k)`,
`m ∈ 𝒢`, `k ∈ 𝒩` free of prime factors in `𝒲`, `mk ≤ X`. -/
theorem sum_good_eq {W : Finset ℕ} (hW : ∀ p ∈ W, IsSplit p) {X : ℝ} (hX : 0 ≤ X) (g : ℕ → ℝ) :
    ∑ n ∈ (normsUpTo gaussLattice X).filter (fun n => n1 W n ∈ calG W), g n
      = ∑ m ∈ (calG_fin' W).toFinset,
          ∑ k ∈ (normsUpTo gaussLattice (X / m)).filter (fun k => ∀ p ∈ W, ¬ p ∣ k),
            g (m * k) := by
  have hWp : ∀ p ∈ W, p.Prime := fun p hp => (hW p hp).1
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun n => ⟨n1 W n, n2 W n⟩) (fun x => x.1 * x.2) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, mem_normsUpTo' hX] at hn
    obtain ⟨⟨hnN, hnX⟩, hG⟩ := hn
    have hn0 : n ≠ 0 := by have := (mem_normSet_gauss.mp hnN).1; omega
    have hmul := n1_mul_n2 hWp hn0
    obtain ⟨-, hn2N, -⟩ := (lem_window_proof W hW).1 n hnN 0
    have h1pos : (0 : ℝ) < n1 W n := by
      exact_mod_cast Nat.pos_of_ne_zero (n1_ne_zero hWp n)
    rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Finset.mem_filter,
      mem_normsUpTo' (by positivity)]
    refine ⟨hG, ⟨hn2N, ?_⟩, fun p hp => not_dvd_n2 hWp hn0 hp⟩
    rw [le_div_iff₀ h1pos]
    have : ((n1 W n * n2 W n : ℕ) : ℝ) ≤ X := by rw [← hmul]; exact hnX
    push_cast at this
    linarith
  · rintro ⟨m, k⟩ hx
    rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Finset.mem_filter] at hx
    obtain ⟨hm, hk, hkW⟩ := hx
    have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm.1.ne_zero
    rw [mem_normsUpTo' (by positivity)] at hk
    have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp (mem_normSet_gauss.mp hk.1).1
    rw [Finset.mem_filter, mem_normsUpTo' hX]
    refine ⟨⟨normSet_mul (calG_mem_normSet hW hm) hk.1, ?_⟩, ?_⟩
    · push_cast
      have := hk.2
      rw [le_div_iff₀ hmpos] at this
      linarith
    · show n1 W (m * k) ∈ calG W
      rw [n1_mul_eq hWp hm hk0 hkW]; exact hm
  · intro n hn
    rw [Finset.mem_filter, mem_normsUpTo' hX] at hn
    have hn0 : n ≠ 0 := by have := (mem_normSet_gauss.mp hn.1.1).1; omega
    exact (n1_mul_n2 hWp hn0).symm
  · rintro ⟨m, k⟩ hx
    rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Finset.mem_filter] at hx
    obtain ⟨hm, hk, hkW⟩ := hx
    have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm.1.ne_zero
    rw [mem_normsUpTo' (by positivity)] at hk
    have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp (mem_normSet_gauss.mp hk.1).1
    simp only
    rw [n1_mul_eq hWp hm hk0 hkW, n2_mul_eq hWp hm hk0 hkW]
  · intro n hn
    rw [Finset.mem_filter, mem_normsUpTo' hX] at hn
    have hn0 : n ≠ 0 := by have := (mem_normSet_gauss.mp hn.1.1).1; omega
    show g n = g (n1 W n * n2 W n)
    rw [← n1_mul_n2 hWp hn0]

/-- **Inequality `ds:eq:CS`**, proved. -/
theorem eq_CS_proof : InequalityCS := by
  intro W hW X θ hX
  have hWp : ∀ p ∈ W, p.Prime := fun p hp => (hW p hp).1
  have hconv : ∀ f : ℕ → ℂ → ℝ, ∑ᶠ m ∈ calG W, ∑ᶠ y ∈ gaussBall (X / m), f m y
      = ∑ m ∈ (calG_fin' W).toFinset, ∑ y ∈ (gaussBall_fin (X / m)).toFinset, f m y := by
    intro f
    rw [finsum_mem_eq_finite_toFinset_sum _ (calG_fin' W)]
    exact Finset.sum_congr rfl fun m _ => finsum_mem_eq_finite_toFinset_sum _ _
  have hXm : ∀ m : ℕ, 0 ≤ X / m := fun m => by positivity
  have hα : ∀ h : ℕ → ℂ → ℝ,
      ∑ m ∈ (calG_fin' W).toFinset, ∑ y ∈ (gaussBall_fin (X / m)).toFinset, wW W y * h m y
        = ∑ m ∈ (calG_fin' W).toFinset,
            ∑ k ∈ (normsUpTo gaussLattice (X / m)).filter (fun k => ∀ p ∈ W, ¬ p ∣ k),
              1 / (r gaussLattice k : ℝ) * ∑ y ∈ (Phi_fin k).toFinset, h m y :=
    fun h => Finset.sum_congr rfl fun m _ => sum_ball_w W (hXm m) (h m)
  have hcount : ∑ m ∈ (calG_fin' W).toFinset, ∑ y ∈ (gaussBall_fin (X / m)).toFinset, wW W y
      ≤ normCount gaussLattice X := by
    have h1 := hα (fun _ _ => 1)
    simp only [mul_one] at h1
    rw [h1]
    have h2 : ∀ m ∈ (calG_fin' W).toFinset,
        ∀ k ∈ (normsUpTo gaussLattice (X / m)).filter (fun k => ∀ p ∈ W, ¬ p ∣ k),
          1 / (r gaussLattice k : ℝ) * ∑ _y ∈ (Phi_fin k).toFinset, (1 : ℝ) = 1 := by
      intro m _ k hk
      have hkN := ((mem_normsUpTo' (hXm m)).mp (Finset.mem_filter.mp hk).1).1
      have hr : (0 : ℝ) < r gaussLattice k := by exact_mod_cast r_pos' hkN
      rw [Finset.sum_const, ← r_eq_card, nsmul_eq_mul, mul_one]
      field_simp
    rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl (h2 m hm),
      ← sum_good_eq hW hX (fun _ => 1), Finset.sum_const, nsmul_eq_mul, mul_one,
      ← card_normsUpTo gaussLattice hX]
    exact_mod_cast Finset.card_filter_le _ _
  constructor
  · rw [hconv, hα (fun m y => ‖Gm m (θ * (starRingEnd ℂ) y)‖), sum_good_eq hW hX]
    refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun k hk => ?_
    have hm' := (calG_fin' W).mem_toFinset.mp hm
    obtain ⟨hkN', hkW⟩ := Finset.mem_filter.mp hk
    have hkN := ((mem_normsUpTo' (hXm m)).mp hkN').1
    have hk0 : k ≠ 0 := by have := (mem_normSet_gauss.mp hkN).1; omega
    have hw := ((lem_window_proof W hW).1 (m * k)
      (normSet_mul (calG_mem_normSet hW hm') hkN) θ).2.2.2.2.2.2
    rw [n1_mul_eq hWp hm' hk0 hkW, n2_mul_eq hWp hm' hk0 hkW,
      finsum_mem_eq_finite_toFinset_sum _ (Phi_fin k)] at hw
    exact hw
  · rw [hconv, hconv]
    have hcount' := hcount
    rw [Finset.sum_sigma'] at hcount' ⊢
    rw [Finset.sum_sigma']
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt
      ((calG_fin' W).toFinset.sigma fun m => (gaussBall_fin (X / m)).toFinset)
      (fun x => Real.sqrt (wW W x.2))
      (fun x => Real.sqrt (wW W x.2) * ‖Gm x.1 (θ * (starRingEnd ℂ) x.2)‖)
    have e1 : ∀ x : (_ : ℕ) × ℂ, Real.sqrt (wW W x.2)
        * (Real.sqrt (wW W x.2) * ‖Gm x.1 (θ * (starRingEnd ℂ) x.2)‖)
        = wW W x.2 * ‖Gm x.1 (θ * (starRingEnd ℂ) x.2)‖ := by
      intro x
      rw [← mul_assoc, Real.mul_self_sqrt (wW_nonneg W x.2)]
    have e2 : ∀ x : (_ : ℕ) × ℂ, Real.sqrt (wW W x.2) ^ 2 = wW W x.2 :=
      fun x => Real.sq_sqrt (wW_nonneg W x.2)
    have e3 : ∀ x : (_ : ℕ) × ℂ,
        (Real.sqrt (wW W x.2) * ‖Gm x.1 (θ * (starRingEnd ℂ) x.2)‖) ^ 2
        = wW W x.2 * ‖Gm x.1 (θ * (starRingEnd ℂ) x.2)‖ ^ 2 := by
      intro x
      rw [mul_pow, Real.sq_sqrt (wW_nonneg W x.2)]
    simp only [e1, e2, e3] at hcs
    refine hcs.trans ?_
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcount') (Real.sqrt_nonneg _)

/-! ## Inequality `ds:eq:EV` -/

/-- **Mertens' theorem for the primes `≡ 1 (mod 4)`**, lower bound (Mertens 1874; Davenport,
*Multiplicative Number Theory*, Ch. 7; the paper quotes it after `ds:eq:Nbounds`):
`∑_{p ≤ x, p ≡ 1 (4)} 1/p ≥ ½ log log x - C` for `x ≥ 3`. Hypothesis, not proved here; it is
the case `m = 1` of `Classical.HeckeMertensRayClasses`. -/
def MertensSplit : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
    1 / 2 * Real.log (Real.log x) - C
      ≤ ∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun q => IsSplit q), 1 / (q : ℝ)

/-- The factor `1 - 1/p + 1/(2p²)`. -/
def cP (p : ℕ) : ℝ := 1 - 1 / (p : ℝ) + 1 / (2 * (p : ℝ) ^ 2)

theorem cP_pos (p : ℕ) : 0 < cP p := by
  unfold cP
  have e : 1 - 1 / (p : ℝ) + 1 / (2 * (p : ℝ) ^ 2) = 1 / 2 + (1 - 1 / (p : ℝ)) ^ 2 / 2 := by ring
  rw [e]; positivity

theorem inv_mem_unit (p : ℕ) : 0 ≤ 1 / (p : ℝ) ∧ 1 / (p : ℝ) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos p with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast h

theorem cP_le_one (p : ℕ) : cP p ≤ 1 := by
  unfold cP
  obtain ⟨h0, h1⟩ := inv_mem_unit p
  have e : 1 - 1 / (p : ℝ) + 1 / (2 * (p : ℝ) ^ 2)
      = 1 - (1 / (p : ℝ)) * (1 - 1 / (p : ℝ) / 2) := by ring
  rw [e]
  nlinarith

theorem E_VQ (W : Finset ℕ) (z : ℝ) :
    E W z VQ = VQ W * ∏ p ∈ splitBelow z \ W, cP p := by
  unfold E
  have h1 : ∀ A ∈ (splitBelow z \ W).powerset,
      VQ (W ∪ A) = VQ W * ∏ p ∈ A, (1 - 1 / (p : ℝ)) ^ 2 := by
    intro A hA
    unfold VQ
    rw [Finset.prod_union]
    rw [Finset.disjoint_left]
    intro p hpW hpA
    exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hA hpA)).2 hpW
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← Finset.prod_one_add, mul_div_assoc,
    ← Finset.prod_const, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  unfold cP; ring

theorem sum_calG_le (W : Finset ℕ) :
    ∑ m ∈ (calG_fin' W).toFinset, 1 / (m : ℝ) ≤ ∏ p ∈ W, (1 + 1 / (p : ℝ)) := by
  rw [Finset.prod_one_add]
  have h1 : ∀ m ∈ (calG_fin' W).toFinset,
      1 / (m : ℝ) = ∏ p ∈ m.primeFactors, 1 / (p : ℝ) := by
    intro m hm
    have hm' := (calG_fin' W).mem_toFinset.mp hm
    rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree hm'.1]
  rw [Finset.sum_congr rfl h1,
    ← Finset.sum_image (f := fun s : Finset ℕ => ∏ p ∈ s, 1 / (p : ℝ)) (g := Nat.primeFactors)]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro s hs
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hs
      have hm' := (calG_fin' W).mem_toFinset.mp hm
      rw [Finset.mem_powerset]
      exact fun p hp => hm'.2.1 p (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)
    · intro s _ _
      exact Finset.prod_nonneg fun p _ => by positivity
  · intro m hm m' hm' h
    have h2 := (calG_fin' W).mem_toFinset.mp hm
    have h3 := (calG_fin' W).mem_toFinset.mp hm'
    rw [← Nat.prod_primeFactors_of_squarefree h2.1, ← Nat.prod_primeFactors_of_squarefree h3.1, h]

/-- The first inequality of `ds:eq:EV`, proved (for any finite set `W` of numbers contained in
the split primes below `z`). -/
theorem EV_first (W : Finset ℕ) {z : ℝ} (hWz : W ⊆ splitBelow z) :
    (∑ᶠ m ∈ calG W, 1 / (m : ℝ)) * E W z VQ ≤ ∏ p ∈ splitBelow z, cP p := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (calG_fin' W), E_VQ]
  have hT0 : 0 ≤ ∏ p ∈ splitBelow z \ W, cP p := Finset.prod_nonneg fun p _ => (cP_pos p).le
  calc (∑ m ∈ (calG_fin' W).toFinset, 1 / (m : ℝ)) * (VQ W * ∏ p ∈ splitBelow z \ W, cP p)
      ≤ (∏ p ∈ W, (1 + 1 / (p : ℝ))) * (VQ W * ∏ p ∈ splitBelow z \ W, cP p) :=
        mul_le_mul_of_nonneg_right (sum_calG_le W) (mul_nonneg (VQ_nonneg W) hT0)
    _ = (∏ p ∈ W, (1 + 1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ 2)
          * ∏ p ∈ splitBelow z \ W, cP p := by
        rw [Finset.prod_mul_distrib]; unfold VQ; ring
    _ ≤ (∏ p ∈ W, cP p) * ∏ p ∈ splitBelow z \ W, cP p := by
        refine mul_le_mul_of_nonneg_right ?_ hT0
        refine Finset.prod_le_prod₀ (fun p _ => ?_) (fun p _ => ?_)
        · obtain ⟨h0, h1⟩ := inv_mem_unit p
          positivity
        · obtain ⟨h0, h1⟩ := inv_mem_unit p
          unfold cP
          have e : 1 - 1 / (p : ℝ) + 1 / (2 * (p : ℝ) ^ 2)
              - (1 + 1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ 2
              = (1 / (p : ℝ)) ^ 2 * (3 / 2 - 1 / (p : ℝ)) := by ring
          have : 0 ≤ (1 / (p : ℝ)) ^ 2 * (3 / 2 - 1 / (p : ℝ)) :=
            mul_nonneg (sq_nonneg _) (by linarith)
          linarith
    _ = ∏ p ∈ splitBelow z, cP p := by
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hWz]

/-- The second inequality of `ds:eq:EV`, from Mertens' theorem for the primes `≡ 1 (mod 4)`. -/
theorem EV_second (hM : MertensSplit) : ∃ C₀ : ℝ, ∀ z : ℝ, 5 < z →
    ∏ p ∈ splitBelow z, cP p ≤ C₀ / Real.sqrt (Real.log z) := by
  obtain ⟨C, hC⟩ := hM
  refine ⟨max 3 (Real.exp (2 + |C|)), fun z hz => ?_⟩
  have hprod1 : ∏ p ∈ splitBelow z, cP p ≤ 1 :=
    Finset.prod_le_one₀ (fun p _ => (cP_pos p).le) (fun p _ => cP_le_one p)
  have hprod0 : 0 ≤ ∏ p ∈ splitBelow z, cP p := Finset.prod_nonneg fun p _ => (cP_pos p).le
  have hlogpos : 0 < Real.log z := Real.log_pos (by linarith)
  have hsqpos : 0 < Real.sqrt (Real.log z) := Real.sqrt_pos.mpr hlogpos
  rw [le_div_iff₀ hsqpos]
  by_cases h6 : z < 6
  · have h3 : Real.sqrt (Real.log z) ≤ 3 := by
      have h1 : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos (by linarith)
      have h9 : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h9]
      exact Real.sqrt_le_sqrt (by linarith)
    calc (∏ p ∈ splitBelow z, cP p) * Real.sqrt (Real.log z) ≤ 1 * 3 :=
          mul_le_mul hprod1 h3 hsqpos.le (by norm_num)
      _ ≤ max 3 (Real.exp (2 + |C|)) := by rw [one_mul]; exact le_max_left _ _
  · push Not at h6
    have hx3 : 3 ≤ z / 2 := by linarith
    have hMx := hC (z / 2) hx3
    have hsub : ∑ q ∈ (Finset.range (⌊z / 2⌋₊ + 1)).filter (fun q => IsSplit q), 1 / (q : ℝ)
        ≤ ∑ p ∈ splitBelow z, 1 / (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_range] at hq
        rw [mem_splitBelow]
        refine ⟨hq.2, ?_⟩
        have h1 : (q : ℝ) ≤ z / 2 :=
          le_trans (by exact_mod_cast Nat.lt_succ_iff.mp hq.1) (Nat.floor_le (by linarith))
        linarith
      · intros; positivity
    have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogz4 : 2 * Real.log 2 ≤ Real.log z := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [← h4]
      exact Real.log_le_log (by norm_num) (by linarith)
    have hlogx : Real.log (z / 2) = Real.log z - Real.log 2 :=
      Real.log_div (by linarith) (by norm_num)
    have hloglog : Real.log (Real.log z) - Real.log 2 ≤ Real.log (Real.log (z / 2)) := by
      rw [← Real.log_div hlogpos.ne' (by norm_num)]
      apply Real.log_le_log (by positivity)
      rw [hlogx]; linarith
    have h1 : ∏ p ∈ splitBelow z, cP p
        ≤ Real.exp (∑ p ∈ splitBelow z, (-(1 / (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2))) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun p _ => (cP_pos p).le) (fun p _ => ?_)
      unfold cP
      linarith [Real.add_one_le_exp (-(1 / (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2))]
    have h2 : ∑ p ∈ splitBelow z, 1 / (2 * (p : ℝ) ^ 2) ≤ 1 := by
      calc ∑ p ∈ splitBelow z, 1 / (2 * (p : ℝ) ^ 2)
          ≤ ∑ p ∈ Finset.Ioo 0 (⌈z⌉₊ + 1), 1 / (2 * (p : ℝ) ^ 2) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro p hp
              have h5 := two_le_split (mem_splitBelow.mp hp).1
              unfold splitBelow at hp
              rw [Finset.mem_filter, Finset.mem_range] at hp
              rw [Finset.mem_Ioo]
              exact ⟨by omega, hp.1⟩
            · intros; positivity
        _ = 1 / 2 * ∑ p ∈ Finset.Ioo 0 (⌈z⌉₊ + 1), ((p : ℝ) ^ 2)⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ ≤ 1 / 2 * (2 / ((0 : ℕ) + 1)) :=
            mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le 0 _) (by norm_num)
        _ = 1 := by norm_num
    have h3 : ∑ p ∈ splitBelow z, (-(1 / (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2))
        ≤ -(1 / 2 * Real.log (Real.log z)) + (2 + |C|) := by
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have := le_abs_self C
      linarith
    have hsq : Real.sqrt (Real.log z) = Real.exp (1 / 2 * Real.log (Real.log z)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlogpos]; congr 1; ring
    calc (∏ p ∈ splitBelow z, cP p) * Real.sqrt (Real.log z)
        ≤ Real.exp (-(1 / 2 * Real.log (Real.log z)) + (2 + |C|))
            * Real.exp (1 / 2 * Real.log (Real.log z)) := by
          rw [hsq]
          exact mul_le_mul_of_nonneg_right (h1.trans (Real.exp_le_exp.mpr h3)) (Real.exp_pos _).le
      _ = Real.exp (2 + |C|) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ max 3 (Real.exp (2 + |C|)) := le_max_right _ _

/-- **Inequality `ds:eq:EV`**, from Mertens' theorem for the primes `≡ 1 (mod 4)`. -/
theorem eq_EV_of_mertens (hM : MertensSplit) : InequalityEV := by
  obtain ⟨C₀, hC₀⟩ := EV_second hM
  refine ⟨C₀, fun P₁ P₂ z h5 h12 h2z => ⟨?_, ?_⟩⟩
  · have h := EV_first (window P₁ P₂) (z := z) (fun p hp => mem_splitBelow.mpr
      ⟨window_split P₁ P₂ p hp, lt_of_le_of_lt (le_of_mem_window (by linarith) hp) h2z⟩)
    exact h
  · exact hC₀ z (by linarith)

/-! ## Lemma `ds:lem:X`: the exceptional norms -/

/-- The bounds `ds:eq:Nbounds` for `𝒩(X)`: the lower bound for `X ≥ X₁` and the upper bound for all
`X ≥ 2`. A consequence of Landau's theorem (`normCountBounds_of_landau`). -/
def NormCountBounds : Prop :=
  ∃ C X₁ : ℝ,
    (∀ X : ℝ, X₁ ≤ X → 1 / 4 * (X / Real.sqrt (Real.log X)) ≤ normCount gaussLattice X) ∧
    (∀ X : ℝ, 2 ≤ X → (normCount gaussLattice X : ℝ) ≤ C * (X / Real.sqrt (Real.log X)))

theorem one_mem_normSet : 1 ∈ normSet gaussLattice :=
  ⟨1, ⟨1, 0, by simp⟩, one_ne_zero, by simp [N]⟩

theorem normSet_pow {m : ℕ} (hm : m ∈ normSet gaussLattice) (k : ℕ) :
    m ^ k ∈ normSet gaussLattice := by
  induction k with
  | zero => simpa using one_mem_normSet
  | succ k ih => rw [pow_succ]; exact normSet_mul ih hm

theorem split_prime_mem_normSet {p : ℕ} (hp : IsSplit p) : p ∈ normSet gaussLattice :=
  split_mem_normSet hp.1.squarefree fun q hq hqd => by
    rw [(Nat.prime_dvd_prime_iff_eq hq hp.1).mp hqd]; exact hp

/-- The norms `n ≤ X` divisible by `p²`, `p` split, are at most `𝒩(X/p²)`: `n/p²` is a norm. -/
theorem card_sq_dvd_le {p : ℕ} (hp : IsSplit p) {X : ℝ} (hX : 0 ≤ X) :
    ((normsUpTo gaussLattice X).filter (fun n => p ^ 2 ∣ n)).card
      ≤ normCount gaussLattice (X / (p : ℝ) ^ 2) := by
  have hppos : 0 < p := hp.1.pos
  rw [← card_normsUpTo gaussLattice (by positivity)]
  apply Finset.card_le_card_of_injOn (fun n => n / p ^ 2)
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_filter, mem_normsUpTo' hX] at hn
    obtain ⟨⟨hnN, hnX⟩, hd⟩ := hn
    have hn0 : n ≠ 0 := by have := (mem_normSet_gauss.mp hnN).1; omega
    rw [Finset.mem_coe, mem_normsUpTo' (by positivity)]
    constructor
    · obtain ⟨-, hn2N, -, hmul, -⟩ :=
        (lem_window_proof {p} (by
          intro q hq; rw [Finset.mem_singleton] at hq; subst hq; exact hp)).1 n hnN 0
      have hn1 : n1 {p} n = p ^ n.factorization p := by simp [n1]
      rw [hn1] at hmul
      have hv : 2 ≤ n.factorization p := (hp.1.pow_dvd_iff_le_factorization hn0).mp hd
      have e : n / p ^ 2 = p ^ (n.factorization p - 2) * n2 {p} n := by
        have h1 : n = p ^ 2 * (p ^ (n.factorization p - 2) * n2 {p} n) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hv]; exact hmul
        conv_lhs => rw [h1]
        exact Nat.mul_div_cancel_left _ (by positivity)
      show n / p ^ 2 ∈ normSet gaussLattice
      rw [e]
      exact normSet_mul (normSet_pow (split_prime_mem_normSet hp) _) hn2N
    · calc ((n / p ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
        _ = (n : ℝ) / (p : ℝ) ^ 2 := by push_cast; rfl
        _ ≤ X / (p : ℝ) ^ 2 := div_le_div_of_nonneg_right hnX (by positivity)
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    simp only at hab
    calc a = a / p ^ 2 * p ^ 2 := (Nat.div_mul_cancel ha.2).symm
      _ = b / p ^ 2 * p ^ 2 := by rw [hab]
      _ = b := Nat.div_mul_cancel hb.2

theorem primeFactors_n1 {W : Finset ℕ} (hW : ∀ p ∈ W, p.Prime) (n : ℕ) :
    (n1 W n).primeFactors = n.primeFactors.filter (fun p => p ∈ W) := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, n1_factorization hW,
    Finset.mem_filter, ← Nat.support_factorization, Finsupp.mem_support_iff]
  split_ifs with h <;> simp [h]

theorem omegaP_eq {W : Finset ℕ} (hW : ∀ p ∈ W, p.Prime) (n : ℕ) :
    omegaP (↑W : Set ℕ) n = (n1 W n).primeFactors.card := by
  rw [primeFactors_n1 hW]
  unfold omegaP
  congr 1
  ext q
  simp

theorem n1_mem_calG_of {W : Finset ℕ} (hW : ∀ p ∈ W, p.Prime) {n : ℕ} (hn : n ≠ 0)
    (hsq : ∀ p ∈ W, ¬ p ^ 2 ∣ n) (h1 : kappa W / 4 ≤ omegaP (↑W : Set ℕ) n)
    (h2 : (omegaP (↑W : Set ℕ) n : ℝ) ≤ 4 * kappa W) : n1 W n ∈ calG W := by
  rw [omegaP_eq hW] at h1 h2
  refine ⟨?_, ?_, h1, h2⟩
  · rw [Nat.squarefree_iff_factorization_le_one (n1_ne_zero hW n)]
    intro q
    rw [n1_factorization hW]
    split_ifs with h
    · by_contra hcon
      push Not at hcon
      exact hsq q h (((hW q h).pow_dvd_iff_le_factorization hn).mpr hcon)
    · exact Nat.zero_le _
  · intro q hq hqd
    have h3 := hq.factorization_pos_of_dvd (n1_ne_zero hW n) hqd
    rw [n1_factorization hW] at h3
    by_contra h
    rw [if_neg h] at h3
    exact lt_irrefl _ h3

theorem sum_inv_sq_window_le {P₁ P₂ : ℝ} (hP : 5 ≤ P₁) :
    ∑ p ∈ window P₁ P₂, 1 / (p : ℝ) ^ 2 ≤ 2 / P₁ := by
  have hc1 : 1 ≤ ⌈P₁⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    rw [Ne, Nat.ceil_eq_zero]; linarith)
  calc ∑ p ∈ window P₁ P₂, 1 / (p : ℝ) ^ 2
      ≤ ∑ p ∈ Finset.Ioo (⌈P₁⌉₊ - 1) (⌊P₂⌋₊ + 1), 1 / (p : ℝ) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rw [mem_window] at hp
          rw [Finset.mem_Ioo]
          have : ⌈P₁⌉₊ ≤ p := Nat.ceil_le.mpr hp.2.2
          exact ⟨by omega, hp.1⟩
        · intros; positivity
    _ = ∑ p ∈ Finset.Ioo (⌈P₁⌉₊ - 1) (⌊P₂⌋₊ + 1), ((p : ℝ) ^ 2)⁻¹ :=
        Finset.sum_congr rfl fun p _ => by rw [one_div]
    _ ≤ 2 / (((⌈P₁⌉₊ - 1 : ℕ) : ℝ) + 1) := sum_Ioo_inv_sq_le _ _
    _ ≤ 2 / P₁ := by
        have e : (((⌈P₁⌉₊ - 1 : ℕ) : ℝ) + 1) = (⌈P₁⌉₊ : ℝ) := by
          have : ⌈P₁⌉₊ - 1 + 1 = ⌈P₁⌉₊ := Nat.sub_add_cancel hc1
          exact_mod_cast this
        rw [e]
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (Nat.le_ceil P₁)

set_option maxHeartbeats 1000000 in
/-- **Lemma `ds:lem:X`**, from Lemma `ds:lem:HR` and the bounds `ds:eq:Nbounds`. -/
theorem lem_X_of (hHR : HalberstamRichertLemma) (hNB : NormCountBounds) : LemmaX := by
  obtain ⟨C₁, hHR⟩ := hHR
  obtain ⟨C, X₁, hlow, hup⟩ := hNB
  set c1 := |C₁| + 1 with hc1
  set c := |C| + 1 with hc
  have hC1 : C₁ ≤ c1 := by have := le_abs_self C₁; linarith
  have hC : C ≤ c := by have := le_abs_self C; linarith
  have hc10 : 0 < c1 := by positivity
  have hc0 : 0 < c := by positivity
  refine ⟨2 * c1 + 16 * c + |X₁| + 1, ?_⟩
  intro P₁ P₂ X hP1 hP12 hPX
  have hWs : ∀ p ∈ window P₁ P₂, IsSplit p := window_split P₁ P₂
  have hWp : ∀ p ∈ window P₁ P₂, p.Prime := fun p hp => (hWs p hp).1
  have hκ0 : 0 ≤ kappa (window P₁ P₂) := kappa_nonneg _
  have hP2X : P₂ ≤ X := le_trans (le_self_pow₀ (by linarith) (by norm_num)) hPX
  have hX0 : 0 ≤ X := by linarith
  have hBadU : (((normsUpTo gaussLattice X).filter
      (fun n => n1 (window P₁ P₂) n ∉ calG (window P₁ P₂))).card : ℝ)
      ≤ normCount gaussLattice X := by
    rw [← card_normsUpTo gaussLattice hX0]
    exact_mod_cast Finset.card_filter_le _ _
  have hM0 : (0 : ℝ) ≤ normCount gaussLattice X := Nat.cast_nonneg _
  have hP1inv : 0 < P₁⁻¹ := by positivity
  have hexp : 0 < Real.exp (-kappa (window P₁ P₂) / 4) := Real.exp_pos _
  by_cases hXX : X < X₁
  · have h1 : 1 ≤ |X₁| * P₁⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]
      have := le_abs_self X₁
      linarith
    refine hBadU.trans ?_
    have h2 : 1 ≤ (2 * c1 + 16 * c + |X₁| + 1)
        * (Real.exp (-kappa (window P₁ P₂) / 4) + P₁⁻¹) := by
      have h3 : |X₁| * P₁⁻¹ ≤ (2 * c1 + 16 * c + |X₁| + 1) * P₁⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) hP1inv.le
      have h4 : 0 ≤ (2 * c1 + 16 * c + |X₁| + 1) * Real.exp (-kappa (window P₁ P₂) / 4) :=
        mul_nonneg (by positivity) hexp.le
      rw [mul_add]; linarith
    calc (normCount gaussLattice X : ℝ) = 1 * normCount gaussLattice X := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hM0
  · push Not at hXX
    have hX625 : (625 : ℝ) ≤ X := by
      have : (5 : ℝ) ^ 4 ≤ P₂ ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      norm_num at this
      linarith
    have hX2 : (2 : ℝ) ≤ X := by linarith
    have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
    have hsl : 0 < Real.sqrt (Real.log X) := Real.sqrt_pos.mpr hlogX
    have hlowX := hlow X hXX
    have hI : ∀ inst : DecidablePred (fun p : ℕ => p ∈ (↑(window P₁ P₂) : Set ℕ)),
        @Finset.filter ℕ (fun p => p ∈ (↑(window P₁ P₂) : Set ℕ)) inst
          (Finset.range (⌊X⌋₊ + 1)) = window P₁ P₂ := by
      intro inst
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨Nat.lt_succ_of_le (Nat.le_floor ((le_of_mem_window (by linarith) h).trans hP2X)),
          h⟩
    have hsplit' : ∀ p ∈ (↑(window P₁ P₂) : Set ℕ), p.Prime ∧ p % 4 = 1 := fun p hp => hWs p hp
    obtain ⟨h1, -⟩ := hHR (↑(window P₁ P₂)) (1 / 2) X hsplit' (by norm_num) (by norm_num) hX2
    obtain ⟨h2, -⟩ := hHR (↑(window P₁ P₂)) 2 X hsplit' (by norm_num) le_rfl hX2
    rw [hI _] at h1 h2
    have hp5 : ∀ p ∈ window P₁ P₂, (5 : ℝ) ≤ p := fun p hp => by
      exact_mod_cast two_le_split (hWs p hp)
    -- the two products
    have hπ1 : 0 ≤ ∏ p ∈ window P₁ P₂, (1 - (1 - 1 / 2) / (p : ℝ)) ∧
        ∏ p ∈ window P₁ P₂, (1 - (1 - 1 / 2) / (p : ℝ))
          ≤ Real.exp (-(kappa (window P₁ P₂) / 2)) := by
      have hf0 : ∀ p ∈ window P₁ P₂, 0 ≤ 1 - (1 - 1 / 2) / (p : ℝ) := by
        intro p hp
        have h5 := hp5 p hp
        have : (1 - 1 / 2) / (p : ℝ) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        linarith
      refine ⟨Finset.prod_nonneg hf0, ?_⟩
      have e : -(kappa (window P₁ P₂) / 2)
          = ∑ p ∈ window P₁ P₂, (-((1 - 1 / 2) / (p : ℝ))) := by
        unfold kappa
        rw [Finset.sum_neg_distrib, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
      rw [e, Real.exp_sum]
      refine Finset.prod_le_prod₀ hf0 fun p _ => ?_
      linarith [Real.add_one_le_exp (-((1 - 1 / 2) / (p : ℝ)))]
    have hπ2 : 0 ≤ ∏ p ∈ window P₁ P₂, (1 - (1 - 2) / (p : ℝ)) ∧
        ∏ p ∈ window P₁ P₂, (1 - (1 - 2) / (p : ℝ)) ≤ Real.exp (kappa (window P₁ P₂)) := by
      have hf0 : ∀ p ∈ window P₁ P₂, 0 ≤ 1 - (1 - 2) / (p : ℝ) := by
        intro p hp
        have h5 := hp5 p hp
        have e : 1 - (1 - 2) / (p : ℝ) = 1 + 1 / (p : ℝ) := by ring
        rw [e]; positivity
      refine ⟨Finset.prod_nonneg hf0, ?_⟩
      unfold kappa
      rw [Real.exp_sum]
      refine Finset.prod_le_prod₀ hf0 fun p _ => ?_
      have e : 1 - (1 - 2) / (p : ℝ) = 1 / (p : ℝ) + 1 := by ring
      rw [e]
      exact Real.add_one_le_exp _
    set W := window P₁ P₂ with hW
    set κ := kappa W with hκ
    set M := (normCount gaussLattice X : ℝ) with hM
    set U := normsUpTo gaussLattice X with hU
    have hlog2a := Real.log_two_gt_d9
    have hlog2b := Real.log_two_lt_d9
    -- few prime factors in the window
    have hB1 : ((U.filter (fun n => (omegaP (↑W : Set ℕ) n : ℝ) ≤ κ / 4)).card : ℝ)
        ≤ c1 * Real.exp (-κ / 4) * M := by
      set B := U.filter (fun n => (omegaP (↑W : Set ℕ) n : ℝ) ≤ κ / 4) with hB
      have h3 : B.card • (2 : ℝ) ^ (-(κ / 4)) ≤ ∑ n ∈ B, (1 / 2 : ℝ) ^ omegaP (↑W : Set ℕ) n := by
        apply Finset.card_nsmul_le_sum
        intro n hn
        have hn' := (Finset.mem_filter.mp hn).2
        have e : (1 / 2 : ℝ) ^ omegaP (↑W : Set ℕ) n
            = (2 : ℝ) ^ (-(omegaP (↑W : Set ℕ) n : ℝ)) := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
        rw [e]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h4 : ∑ n ∈ B, (1 / 2 : ℝ) ^ omegaP (↑W : Set ℕ) n
          ≤ ∑ n ∈ U, (1 / 2 : ℝ) ^ omegaP (↑W : Set ℕ) n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
      have h5 : C₁ * M * ∏ p ∈ W, (1 - (1 - 1 / 2) / (p : ℝ))
          ≤ c1 * M * Real.exp (-(κ / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hC1 hM0) hπ1.2 hπ1.1 (by positivity)
      rw [nsmul_eq_mul] at h3
      have h6 : (B.card : ℝ) * (2 : ℝ) ^ (-(κ / 4)) ≤ c1 * M * Real.exp (-(κ / 2)) :=
        h3.trans (h4.trans (h1.trans h5))
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (κ / 4) := Real.rpow_pos_of_pos (by norm_num) _
      have h7 : (2 : ℝ) ^ (κ / 4) ≤ Real.exp (κ / 4) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        apply Real.exp_le_exp.mpr
        have : Real.log 2 * (κ / 4) ≤ 1 * (κ / 4) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        linarith
      have h8 : (B.card : ℝ) = (B.card : ℝ) * (2 : ℝ) ^ (-(κ / 4)) * (2 : ℝ) ^ (κ / 4) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num)]; simp
      rw [h8]
      calc (B.card : ℝ) * (2 : ℝ) ^ (-(κ / 4)) * (2 : ℝ) ^ (κ / 4)
          ≤ c1 * M * Real.exp (-(κ / 2)) * Real.exp (κ / 4) :=
            mul_le_mul h6 h7 h2pos.le (by positivity)
        _ = c1 * Real.exp (-κ / 4) * M := by
            rw [mul_assoc, ← Real.exp_add]
            have e : -(κ / 2) + κ / 4 = -κ / 4 := by ring
            rw [e]; ring
    -- many prime factors in the window
    have hB2 : ((U.filter (fun n => 4 * κ ≤ (omegaP (↑W : Set ℕ) n : ℝ))).card : ℝ)
        ≤ c1 * Real.exp (-κ / 4) * M := by
      set B := U.filter (fun n => 4 * κ ≤ (omegaP (↑W : Set ℕ) n : ℝ)) with hB
      have h3 : B.card • (2 : ℝ) ^ (4 * κ) ≤ ∑ n ∈ B, (2 : ℝ) ^ omegaP (↑W : Set ℕ) n := by
        apply Finset.card_nsmul_le_sum
        intro n hn
        have hn' := (Finset.mem_filter.mp hn).2
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hn'
      have h4 : ∑ n ∈ B, (2 : ℝ) ^ omegaP (↑W : Set ℕ) n
          ≤ ∑ n ∈ U, (2 : ℝ) ^ omegaP (↑W : Set ℕ) n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
      have h5 : C₁ * M * ∏ p ∈ W, (1 - (1 - 2) / (p : ℝ)) ≤ c1 * M * Real.exp κ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hC1 hM0) hπ2.2 hπ2.1 (by positivity)
      rw [nsmul_eq_mul] at h3
      have h6 : (B.card : ℝ) * (2 : ℝ) ^ (4 * κ) ≤ c1 * M * Real.exp κ :=
        h3.trans (h4.trans (h2.trans h5))
      have h7 : (2 : ℝ) ^ (-(4 * κ)) ≤ Real.exp (-(5 / 4 * κ)) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        apply Real.exp_le_exp.mpr
        have : (5 / 16) * (4 * κ) ≤ Real.log 2 * (4 * κ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        linarith
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(4 * κ)) := Real.rpow_pos_of_pos (by norm_num) _
      have h8 : (B.card : ℝ) = (B.card : ℝ) * (2 : ℝ) ^ (4 * κ) * (2 : ℝ) ^ (-(4 * κ)) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num)]; simp
      rw [h8]
      calc (B.card : ℝ) * (2 : ℝ) ^ (4 * κ) * (2 : ℝ) ^ (-(4 * κ))
          ≤ c1 * M * Real.exp κ * Real.exp (-(5 / 4 * κ)) :=
            mul_le_mul h6 h7 h2pos.le (by positivity)
        _ = c1 * Real.exp (-κ / 4) * M := by
            rw [mul_assoc, ← Real.exp_add]
            have e : κ + -(5 / 4 * κ) = -κ / 4 := by ring
            rw [e]; ring
    -- a square of a prime of the window divides `n`
    have hB3 : ((U.filter (fun n => ∃ p ∈ W, p ^ 2 ∣ n)).card : ℝ) ≤ 16 * c * P₁⁻¹ * M := by
      have hsub : U.filter (fun n => ∃ p ∈ W, p ^ 2 ∣ n)
          ⊆ W.biUnion (fun p => U.filter (fun n => p ^ 2 ∣ n)) := by
        intro n hn
        rw [Finset.mem_filter] at hn
        obtain ⟨hnU, p, hp, hd⟩ := hn
        exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hnU, hd⟩⟩
      have h3 : ((U.filter (fun n => ∃ p ∈ W, p ^ 2 ∣ n)).card : ℝ)
          ≤ ∑ p ∈ W, (normCount gaussLattice (X / (p : ℝ) ^ 2) : ℝ) := by
        have h4 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have h5 : ∑ p ∈ W, (U.filter (fun n => p ^ 2 ∣ n)).card
            ≤ ∑ p ∈ W, normCount gaussLattice (X / (p : ℝ) ^ 2) :=
          Finset.sum_le_sum fun p hp => card_sq_dvd_le (hWs p hp) hX0
        exact_mod_cast h4.trans h5
      have hP2sq : P₂ ^ 2 ≤ Real.sqrt X := by
        apply Real.le_sqrt_of_sq_le
        calc (P₂ ^ 2) ^ 2 = P₂ ^ 4 := by ring
          _ ≤ X := hPX
      have hsX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0
      have hsX25 : (25 : ℝ) ≤ Real.sqrt X := by
        have : (5 : ℝ) ^ 2 ≤ P₂ ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
        norm_num at this
        linarith
      have h6 : ∀ p ∈ W, (normCount gaussLattice (X / (p : ℝ) ^ 2) : ℝ)
          ≤ 2 * c * (X / Real.sqrt (Real.log X)) * (1 / (p : ℝ) ^ 2) := by
        intro p hp
        have h5 := hp5 p hp
        have hpP : (p : ℝ) ≤ P₂ := le_of_mem_window (by linarith) hp
        have hp2 : (p : ℝ) ^ 2 ≤ Real.sqrt X :=
          le_trans (pow_le_pow_left₀ (by linarith) hpP 2) hP2sq
        have hp2pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
        have hY : Real.sqrt X ≤ X / (p : ℝ) ^ 2 := by
          rw [le_div_iff₀ hp2pos]
          calc Real.sqrt X * (p : ℝ) ^ 2 ≤ Real.sqrt X * Real.sqrt X :=
                mul_le_mul_of_nonneg_left hp2 (Real.sqrt_nonneg _)
            _ = X := hsX
        have hlogY : Real.log X / 2 ≤ Real.log (X / (p : ℝ) ^ 2) := by
          rw [← Real.log_sqrt hX0]
          exact Real.log_le_log (by linarith) hY
        have hsqY : Real.sqrt (Real.log X) / 2 ≤ Real.sqrt (Real.log (X / (p : ℝ) ^ 2)) := by
          have e : Real.sqrt (Real.log X) / 2 = Real.sqrt (Real.log X / 4) := by
            rw [Real.sqrt_div hlogX.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
          rw [e]
          exact Real.sqrt_le_sqrt (by linarith)
        have hup' := hup (X / (p : ℝ) ^ 2) (by linarith)
        have hXp0 : 0 ≤ X / (p : ℝ) ^ 2 := by positivity
        calc (normCount gaussLattice (X / (p : ℝ) ^ 2) : ℝ)
            ≤ C * (X / (p : ℝ) ^ 2 / Real.sqrt (Real.log (X / (p : ℝ) ^ 2))) := hup'
          _ ≤ c * (X / (p : ℝ) ^ 2 / Real.sqrt (Real.log (X / (p : ℝ) ^ 2))) :=
              mul_le_mul_of_nonneg_right hC (div_nonneg hXp0 (Real.sqrt_nonneg _))
          _ ≤ c * (X / (p : ℝ) ^ 2 / (Real.sqrt (Real.log X) / 2)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left hXp0 (by positivity) hsqY) hc0.le
          _ = 2 * c * (X / Real.sqrt (Real.log X)) * (1 / (p : ℝ) ^ 2) := by
              field_simp
      have h7 := sum_inv_sq_window_le (P₂ := P₂) hP1
      calc ((U.filter (fun n => ∃ p ∈ W, p ^ 2 ∣ n)).card : ℝ)
          ≤ ∑ p ∈ W, (normCount gaussLattice (X / (p : ℝ) ^ 2) : ℝ) := h3
        _ ≤ ∑ p ∈ W, 2 * c * (X / Real.sqrt (Real.log X)) * (1 / (p : ℝ) ^ 2) :=
            Finset.sum_le_sum h6
        _ = 2 * c * (X / Real.sqrt (Real.log X)) * ∑ p ∈ W, 1 / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ 2 * c * (X / Real.sqrt (Real.log X)) * (2 / P₁) :=
            mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = 16 * c * P₁⁻¹ * (1 / 4 * (X / Real.sqrt (Real.log X))) := by
            field_simp; ring
        _ ≤ 16 * c * P₁⁻¹ * M := mul_le_mul_of_nonneg_left hlowX (by positivity)
    -- the union
    have hcover : U.filter (fun n => n1 W n ∉ calG W)
        ⊆ U.filter (fun n => (omegaP (↑W : Set ℕ) n : ℝ) ≤ κ / 4)
          ∪ (U.filter (fun n => 4 * κ ≤ (omegaP (↑W : Set ℕ) n : ℝ))
            ∪ U.filter (fun n => ∃ p ∈ W, p ^ 2 ∣ n)) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      obtain ⟨hnU, hbad⟩ := hn
      have hn0 : n ≠ 0 := by
        have := (mem_normSet_gauss.mp ((mem_normsUpTo' hX0).mp hnU).1).1; omega
      by_contra hcon
      simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and] at hcon
      obtain ⟨hc1', hc2', hc3'⟩ := hcon
      have a1 := hc1' hnU
      have a2 := hc2' hnU
      have a3 := hc3' hnU
      push Not at a1 a2 a3
      exact hbad (n1_mem_calG_of hWp hn0 a3 a1.le a2.le)
    have hcard : ((U.filter (fun n => n1 W n ∉ calG W)).card : ℝ)
        ≤ c1 * Real.exp (-κ / 4) * M + (c1 * Real.exp (-κ / 4) * M + 16 * c * P₁⁻¹ * M) := by
      have h3 := (Finset.card_le_card hcover).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      have h4 : ((U.filter (fun n => n1 W n ∉ calG W)).card : ℝ)
          ≤ ((U.filter (fun n => (omegaP (↑W : Set ℕ) n : ℝ) ≤ κ / 4)).card : ℝ)
            + (((U.filter (fun n => 4 * κ ≤ (omegaP (↑W : Set ℕ) n : ℝ))).card : ℝ)
              + ((U.filter (fun n => ∃ p ∈ W, p ^ 2 ∣ n)).card : ℝ)) := by
        exact_mod_cast h3
      linarith
    refine hcard.trans ?_
    have e : (2 * c1 + 16 * c + |X₁| + 1) * (Real.exp (-κ / 4) + P₁⁻¹) * M
        - (c1 * Real.exp (-κ / 4) * M + (c1 * Real.exp (-κ / 4) * M + 16 * c * P₁⁻¹ * M))
        = ((16 * c + |X₁| + 1) * Real.exp (-κ / 4) + (2 * c1 + |X₁| + 1) * P₁⁻¹) * M := by ring
    have h9 : 0 ≤ ((16 * c + |X₁| + 1) * Real.exp (-κ / 4) + (2 * c1 + |X₁| + 1) * P₁⁻¹) * M := by
      have := abs_nonneg X₁
      positivity
    linarith

/-! ## The classical inputs in their standard forms -/

theorem landau_const_ge : 3 / 4 ≤ Real.pi / 4 * cSq := by
  have h := Constants.le_eulerProd_four
  have hpi := Real.pi_pos
  have h1 : 3 / Real.pi ≤ cSq := by
    unfold cSq
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    calc (3 : ℝ) ^ 2 / Real.pi ^ 2 = 8 / Real.pi ^ 2 * (9 / 8) := by ring
      _ ≤ 8 / Real.pi ^ 2 * eulerProd 4 3 := by gcongr
  calc (3 : ℝ) / 4 = Real.pi / 4 * (3 / Real.pi) := by field_simp
    _ ≤ Real.pi / 4 * cSq := by gcongr

theorem normCount_le_self {X : ℝ} (hX : 0 ≤ X) : (normCount gaussLattice X : ℝ) ≤ X := by
  rw [← card_normsUpTo gaussLattice hX]
  have h1 : normsUpTo gaussLattice X ⊆ Finset.Icc 1 ⌊X⌋₊ := by
    intro n hn
    unfold normsUpTo at hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    rw [Finset.mem_Icc]
    exact ⟨(mem_normSet_gauss.mp hn.2).1, by omega⟩
  have h2 := Finset.card_le_card h1
  rw [Nat.card_Icc] at h2
  calc ((normsUpTo gaussLattice X).card : ℝ) ≤ (⌊X⌋₊ : ℝ) := by
        exact_mod_cast (by omega : (normsUpTo gaussLattice X).card ≤ ⌊X⌋₊)
    _ ≤ X := Nat.floor_le hX

/-- The bounds `ds:eq:Nbounds` follow from Landau's theorem (and `b > 1/4`). -/
theorem normCountBounds_of_landau (hL : Classical.LandauTheorem) : NormCountBounds := by
  have hc := landau_const_ge
  obtain ⟨a₁, ha₁⟩ := (hL.eventually (lt_mem_nhds (show (1 / 4 : ℝ) < Real.pi / 4 * cSq by
    linarith))).exists_forall_of_atTop
  obtain ⟨a₂, ha₂⟩ := (hL.eventually (gt_mem_nhds (show Real.pi / 4 * cSq
    < Real.pi / 4 * cSq + 1 by linarith))).exists_forall_of_atTop
  have key : ∀ X : ℝ, 2 ≤ X → 0 < Real.sqrt (Real.log X) := fun X hX =>
    Real.sqrt_pos.mpr (Real.log_pos (by linarith))
  refine ⟨max (Real.pi / 4 * cSq + 1) (Real.sqrt (Real.log (max a₂ 2))), max a₁ 2, ?_, ?_⟩
  · intro X hX
    have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX
    have hs := key X hX2
    have h1 := ha₁ X (le_trans (le_max_left _ _) hX)
    rw [lt_div_iff₀ (by linarith)] at h1
    rw [← mul_div_assoc, div_le_iff₀ hs]
    linarith
  · intro X hX2
    have hs := key X hX2
    have hXs : 0 ≤ X / Real.sqrt (Real.log X) := div_nonneg (by linarith) hs.le
    by_cases h : a₂ ≤ X
    · have h1 := ha₂ X h
      rw [div_lt_iff₀ (by linarith)] at h1
      have h2 : (normCount gaussLattice X : ℝ)
          ≤ (Real.pi / 4 * cSq + 1) * (X / Real.sqrt (Real.log X)) := by
        rw [← mul_div_assoc, le_div_iff₀ hs]; linarith
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hXs)
    · push Not at h
      have h1 : Real.sqrt (Real.log X) ≤ Real.sqrt (Real.log (max a₂ 2)) :=
        Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (le_trans h.le (le_max_left _ _)))
      calc (normCount gaussLattice X : ℝ) ≤ X := normCount_le_self (by linarith)
        _ = Real.sqrt (Real.log X) * (X / Real.sqrt (Real.log X)) := by field_simp
        _ ≤ max (Real.pi / 4 * cSq + 1) (Real.sqrt (Real.log (max a₂ 2)))
              * (X / Real.sqrt (Real.log X)) :=
            mul_le_mul_of_nonneg_right (h1.trans (le_max_right _ _)) hXs

theorem normCountLower_of_bounds (h : NormCountBounds) : NormCountLower := by
  obtain ⟨_, X₁, hlow, -⟩ := h
  exact ⟨X₁, hlow⟩

/-- Mertens' theorem for the primes `≡ 1 (mod 4)` is the case `m = 1` of
`Classical.HeckeMertensRayClasses`. -/
theorem mertensSplit_of_hecke (hH : Classical.HeckeMertensRayClasses) : MertensSplit := by
  have hsub : Subsingleton (ZMod 1 × ZMod 1) := by
    have : Subsingleton (ZMod 1) := (inferInstance : Subsingleton (Fin 1))
    infer_instance
  have hu : ((0, 0) : ZMod 1 × ZMod 1) ∈ LocalGlobal.Um 1 := by
    unfold LocalGlobal.Um
    rw [Finset.mem_image]
    exact ⟨(0, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subsingleton.elim _ _⟩,
      Subsingleton.elim _ _⟩
  have hub : LocalGlobal.uBar 1 = 1 := by
    have h1 := LocalGlobal.uBar_pos 1
    have h2 : LocalGlobal.uBar 1 ≤ 1 := by
      unfold LocalGlobal.uBar LocalGlobal.Ubar
      exact Finset.card_image_le.trans (Finset.card_le_one_of_subsingleton _)
    omega
  obtain ⟨C, hC⟩ := LocalGlobal.splitMertens_of_hecke (m := 1) hH hu (fun q => IsSplit q)
    (fun q h1 h2 _ _ => ⟨h1, h2⟩)
  refine ⟨C, fun x hx => ?_⟩
  have := hC x hx
  rw [hub] at this
  simpa using this

/-! ## Theorem E from Lemma R and the classical theorems -/

/-- **Theorem `ds:thm:E`** from Lemma `ds:lem:R` (the one statement of Section 5 that is not
proved here), Lemma `ds:lem:HR`, the bounds `ds:eq:Nbounds` and Mertens' theorem for the primes
`≡ 1 (mod 4)`. -/
theorem thmE_of_lemR_HR_mertens (hR : LemmaR) (hHR : HalberstamRichertLemma)
    (hNB : NormCountBounds) (hM : MertensSplit) : TheoremE :=
  thmE_of_lemR_proof hR (lem_X_of hHR hNB) lem_window_proof eq_CS_proof eq_majorant_proof
    (eq_EV_of_mertens hM) (normCountLower_of_bounds hNB)

/-- The same with Lemma R in the weak form `LemmaRWeak`. -/
theorem thmE_of_lemRWeak_classical (hR : LemmaRWeak) (hHR : HalberstamRichertLemma)
    (hL : Classical.LandauTheorem) (hH : Classical.HeckeMertensRayClasses) : TheoremE :=
  thmE_of_lemRWeak hR (lem_X_of hHR (normCountBounds_of_landau hL)) lem_window_proof eq_CS_proof
    eq_majorant_proof (eq_EV_of_mertens (mertensSplit_of_hecke hH))
    (normCountLower_of_bounds (normCountBounds_of_landau hL))

/-- **Theorem `ds:thm:E`** from Lemma `ds:lem:R` and the hypotheses already used in Part II:
Lemma `ds:lem:HR` (`HalberstamRichertLemma`, `Reduction.lean`), Landau's theorem and Hecke's
theorem in Mertens' form (`Classical.lean`). -/
theorem thmE_of_lemR_classical (hR : LemmaR) (hHR : HalberstamRichertLemma)
    (hL : Classical.LandauTheorem) (hH : Classical.HeckeMertensRayClasses) : TheoremE :=
  thmE_of_lemR_HR_mertens hR hHR (normCountBounds_of_landau hL) (mertensSplit_of_hecke hH)

/-- Lemma `ds:lem:X` from the hypotheses of `Classical.lean`. -/
theorem lem_X_of_classical (hHR : HalberstamRichertLemma) (hL : Classical.LandauTheorem) :
    LemmaX := lem_X_of hHR (normCountBounds_of_landau hL)

/-- Inequality `ds:eq:EV` from the hypotheses of `Classical.lean`. -/
theorem eq_EV_of_classical (hH : Classical.HeckeMertensRayClasses) : InequalityEV :=
  eq_EV_of_mertens (mertensSplit_of_hecke hH)

end

end ArithmeticRigidity.PartII.FibreSums
