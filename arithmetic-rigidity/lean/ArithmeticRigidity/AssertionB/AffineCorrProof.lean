/-
Lemma 14.1 of Price's manuscript (Hexagon 2612.03581v1), proved from Tao's theorem.

Lemma 14.1: "Let `P^{0.8} ≤ r ≤ P^{2m}`. Let `a, b ≥ 0` satisfy the following bounds, displayed
for `a` and required for both. ... (14.1) ... For `η = P^{−o(1)}`, `0 < η ≤ 1`, the number of maps
satisfying `M(g) ≥ ηr`, `M_J(g) ≤ 10^{−2m} q_{[m]∖J} M(g)` (`J ⊊ [m]`) (14.2) is at most
`rP^{o(1)}`. ... The asymptotic upper bound means that for every fixed `δ > 0`, along any sequence
satisfying the hypotheses, fewer than `rP^δ` maps qualify for all sufficiently large `P`."

THIS FILE (Claude):
* `growCost_le_pureCost`, `one_le_pureCost`: sizes of the costs of Section 14.3.
* `affCorr_exponents`: one choice of the natural exponents of `card_lt_of_exponents`, for given
  `m ≥ 1`, `N ≥ 1` (later `1/N ≤ δ`) and `C₀ ≥ 1` (later `C₀ ≥ C`): `J = 64m²N`,
  `A = 16cm² + 16` with `c = pureCost J m`, `n = 4mNC₀A + 1`, `e = 14·2^n + 1`, `E = m(3 + e)`,
  `w = 7·2^n`, `S₀ = 8E + 8·2^n(n + 4) + 8`, `u = A + m + S₀ + 1`, `z = 2mu`, `y = zC₀ + 1`,
  `V = uC₀A`, `B = 4mV`, `D = NB`, `t = V + 1`. All eleven inequalities hold.
* `affineCorrelations_of_taoBSG`: **Lemma 14.1** in the uniform form `AffineCorrelations` (the
  form Section 15.2 uses) from Tao's theorem `TaoBSG`: `κ = 1/D` and `P₀ = Q₀^D` with
  `Q₀ = 36·32^m m² + C₀ + 32`; for `P ≥ P₀` put `Q = P^{1/D}`, so `P = Q^D`, `P^κ = Q`,
  `P^{−κ} = 1/Q` and `Q^B = P^{1/N} ≤ P^δ`. For `m = 0` no `r` qualifies
  (`P^{4/5} ≤ r ≤ 1` fails for `P ≥ 2`).
* `smallDifferenceSets_of_tao`: Proposition 18.1 from `NormalizedSet`, `StevensDeZeeuw`,
  `MurphyEtAl`, `TaoBSG` and `JointTest`.
-/
import ArithmeticRigidity.AssertionB.AffineCorrCount
import ArithmeticRigidity.AssertionB.TestTwoCount

open Finset

namespace ArithmeticRigidity.AssertionB

/-- The cost of `J` growth steps is at most the cost `pureCost J m` of Section 14.3. -/
theorem growCost_le_pureCost (J m : ℕ) : growCost J ≤ pureCost J m := by
  have h1 : growCost J ≤ growCost (J + 1) := growCost_mono (Nat.le_succ J)
  have h2 : 1 ≤ (2 * growCost (J + 1) + 1) ^ m := Nat.one_le_pow _ _ (by omega)
  calc growCost J ≤ growCost (J + 1) * 1 := by rw [mul_one]; exact h1
    _ ≤ pureCost J m := Nat.mul_le_mul_left _ h2

theorem one_le_pureCost (J m : ℕ) : 1 ≤ pureCost J m :=
  (one_le_growCost J).trans (growCost_le_pureCost J m)

/-- **The exponents of Lemma 14.1**: with `J = 64m²N`, `A = 16cm² + 16`, `n = 4mNC₀A + 1`,
`e = 14·2^n + 1`, `E = m(3 + e)`, `w = 7·2^n`, `S₀ = 8E + 8·2^n(n + 4) + 8`,
`u = A + m + S₀ + 1`, `z = 2mu`, `y = zC₀ + 1`, `V = uC₀A`, `B = 4mV`, `D = NB` and `t = V + 1`,
the inequalities of `card_lt_of_exponents` hold whenever `m, N, C₀, c ≥ 1` and `g ≤ c`. -/
theorem affCorr_exponents {m N C₀ c g J A n e E w S₀ u z y V B D t : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hC₀ : 1 ≤ C₀) (hc : 1 ≤ c) (hg : g ≤ c)
    (hJ : J = 64 * m ^ 2 * N) (hA : A = 16 * c * m ^ 2 + 16) (hn : n = 4 * m * N * C₀ * A + 1)
    (he : e = 14 * 2 ^ n + 1) (hE : E = m * (3 + e)) (hw : w = 7 * 2 ^ n)
    (hS₀ : S₀ = 8 * E + 8 * 2 ^ n * (n + 4) + 8) (hu : u = A + m + S₀ + 1) (hz : z = 2 * m * u)
    (hy : y = z * C₀ + 1) (hV : V = u * C₀ * A) (hB : B = 4 * m * V) (hD : D = N * B)
    (ht : t = V + 1) :
    3 + e ≤ D ∧ 4 * E + 3 + e ≤ D ∧ w ≤ z ∧ 2 * E + w + 1 ≤ D ∧
      2 * m * D + 4 * E + 3 * w ≤ z * n + B ∧
      y * (2 * g + 1) + 4 * m * D + 4 * E + 2 * w ≤ (t - 1) * 2 ^ J ∧
      y * (4 * c + 2 + 2 * c * m) + 2 * E + w ≤ D ∧ 2 * w + 1 ≤ e + 2 ∧
      4 * E + y * (4 * c * m + 2 + 2 * c * m ^ 2) + 2 * w + 1 ≤ 2 * D ∧
      1 + y * (4 * c * m ^ 2 + 8 * c * m + 5 + 3 * m) + t * m + 2 * E + w * (n + 4) < B := by
  -- sizes
  have hq : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hqn : 0 ≤ 2 ^ n * n := Nat.zero_le _
  have hEe : 3 + e ≤ E := by
    rw [hE]
    calc 3 + e = 1 * (3 + e) := (one_mul _).symm
      _ ≤ m * (3 + e) := Nat.mul_le_mul_right _ hm
  have hA1 : 1 ≤ A := by omega
  have huV : u ≤ V := by
    rw [hV]
    calc u = u * 1 * 1 := by ring
      _ ≤ u * C₀ * A := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hC₀) hA1
  have hVm : V ≤ m * V := by
    calc V = 1 * V := (one_mul _).symm
      _ ≤ m * V := Nat.mul_le_mul_right _ hm
  have hBD : B ≤ D := by
    rw [hD]
    calc B = 1 * B := (one_mul _).symm
      _ ≤ N * B := Nat.mul_le_mul_right _ hN
  have huz : u ≤ z := by
    rw [hz]
    calc u = 1 * u := (one_mul _).symm
      _ ≤ 2 * m * u := Nat.mul_le_mul_right _ (by omega)
  have hwn : w * (n + 4) = 7 * 2 ^ n * (n + 4) := by rw [hw]
  -- identities
  have hzn : z * n = 2 * m * D + z := by subst hz hn hD hB hV; ring
  have hyA : y * A = 2 * m * V + A := by subst hy hz hV; ring
  have hmD : 4 * m * D = 16 * (m ^ 2 * N * V) := by subst hD hB; ring
  have htm : t * m = m * V + m := by subst ht; ring
  have hJV : V * (J + 1) = 64 * (m ^ 2 * N * V) + V := by subst hJ; ring
  have hmV : m * V ≤ m ^ 2 * N * V := by
    calc m * V = m * 1 * 1 * V := by ring
      _ ≤ m * m * N * V := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hm) hN)
      _ = m ^ 2 * N * V := by ring
  have h2J : V * (J + 1) ≤ V * 2 ^ J := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
  have ht1 : t - 1 = V := by omega
  -- the multipliers of `y` are at most `A`
  have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hcm2 : c ≤ c * m ^ 2 := by
    calc c = c * 1 := (mul_one _).symm
      _ ≤ c * m ^ 2 := Nat.mul_le_mul_left _ hm2
  have hcm : c * m ≤ c * m ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) m)
  have hmc : m ≤ c * m ^ 2 := by
    calc m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
      _ = 1 * m ^ 2 := (one_mul _).symm
      _ ≤ c * m ^ 2 := Nat.mul_le_mul_right _ hc
  have hy1 : y * (2 * g + 1) ≤ y * A := Nat.mul_le_mul_left _ (by linarith)
  have hy2 : y * (4 * c + 2 + 2 * c * m) ≤ y * A := Nat.mul_le_mul_left _ (by linarith)
  have hy3 : y * (4 * c * m + 2 + 2 * c * m ^ 2) ≤ y * A := Nat.mul_le_mul_left _ (by linarith)
  have hy4 : y * (4 * c * m ^ 2 + 8 * c * m + 5 + 3 * m) ≤ y * A :=
    Nat.mul_le_mul_left _ (by linarith)
  rw [ht1]
  clear ht1
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

/-- **Lemma 14.1 of the manuscript** (affine correlations on products of finite fields), in the
uniform form `AffineCorrelations`, from Tao's theorem (`TaoBSG`). For `m ≥ 1` and `δ > 0`:
`κ = 1/D` and `P₀ = Q₀^D`, with the exponents of `affCorr_exponents` (`1/N ≤ δ`, `C₀ ≥ C`) and
`Q₀ = 36·32^m m² + C₀ + 32`; for `P ≥ P₀` the number `Q = P^{1/D} ≥ Q₀` satisfies `P = Q^D`,
`P^κ = Q`, and `card_lt_of_exponents` gives fewer than `rQ^B = rP^{1/N} ≤ rP^δ` maps. -/
theorem affineCorrelations_of_taoBSG (hT : TaoBSG) : AffineCorrelations := by
  obtain ⟨C, hC⟩ := hT
  intro m δ hδ
  rcases Nat.eq_zero_or_pos m with hm0 | hm1
  · -- `m = 0`: no `r` with `P^{4/5} ≤ r ≤ 1`
    refine ⟨1, one_pos, 2, ?_⟩
    intro P hP ι _ _ hm F _ _ _ hp hinj r hr1 hr2 a b ha hb η hη1 hη2 S hS
    have h1 : 1 < P ^ (4 / 5 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
    have h2 : P ^ (2 * m : ℝ) = 1 := by rw [hm0]; simp
    linarith
  -- the exponents
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℕ, C₀ = ⌈C⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈1 / δ⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = 64 * m ^ 2 * N := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = pureCost J m := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 16 * c * m ^ 2 + 16 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 4 * m * N * C₀ * A + 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = 14 * 2 ^ n + 1 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = m * (3 + e) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = 7 * 2 ^ n := ⟨_, rfl⟩
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ℕ, S₀ = 8 * E + 8 * 2 ^ n * (n + 4) + 8 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = A + m + S₀ + 1 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℕ, z = 2 * m * u := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ, y = z * C₀ + 1 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = u * C₀ * A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = 4 * m * V := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = N * B := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = V + 1 := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by rw [hc]; exact one_le_pureCost J m
  have hgc : growCost J ≤ c := by rw [hc]; exact growCost_le_pureCost J m
  obtain ⟨e2, e4, e5, e6, e7, e9, e10, e11, e12, e13⟩ :=
    affCorr_exponents (g := growCost J) (by omega) (by omega) (by omega) hc1 hgc hJ hA hn he hE hw
      hS₀ hu hz hy hV hB hD ht
  have hD0 : D ≠ 0 := by omega
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hCC₀ : C ≤ (C₀ : ℝ) := by
    have := Nat.le_ceil C
    rw [hC₀]; push_cast; linarith
  have hNδ : (N : ℝ)⁻¹ ≤ δ := by
    have h1 : 1 / δ ≤ (N : ℝ) := by
      have := Nat.le_ceil (1 / δ)
      rw [hN]; push_cast; linarith
    calc (N : ℝ)⁻¹ ≤ (1 / δ)⁻¹ := inv_anti₀ (by positivity) h1
      _ = δ := by rw [one_div, inv_inv]
  -- the constant `Q₀` and the threshold `P₀ = Q₀^D`
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀ : ℝ, Q₀ = 36 * 32 ^ m * (m : ℝ) ^ 2 + C₀ + 32 := ⟨_, rfl⟩
  have hQ₀' : (0 : ℝ) ≤ 36 * 32 ^ m * (m : ℝ) ^ 2 := by positivity
  have hC₀' : (0 : ℝ) ≤ C₀ := by positivity
  have hQ₀32 : 32 ≤ Q₀ := by rw [hQ₀]; linarith
  refine ⟨(D : ℝ)⁻¹, by positivity, Q₀ ^ D, ?_⟩
  intro P hP ι _ _ hm F _ _ _ hp hinj r hr1 hr2 a b ha hb η hη1 hη2 S hS
  have hP1 : 1 ≤ P := (one_le_pow₀ (by linarith)).trans hP
  have hP0 : 0 < P := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = P ^ ((D : ℝ)⁻¹) := ⟨_, rfl⟩
  have hQD : Q ^ D = P := by rw [hQ]; exact Real.rpow_inv_natCast_pow hP0.le hD0
  have hQQ₀ : Q₀ ≤ Q := by
    calc Q₀ = (Q₀ ^ D) ^ ((D : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by linarith) hD0).symm
      _ ≤ P ^ ((D : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hP (by positivity)
      _ = Q := hQ.symm
  have hQ32 : 32 ≤ Q := hQ₀32.trans hQQ₀
  have hQC : (C₀ : ℝ) + 1 ≤ Q := by linarith
  have hQm : 36 * ((2 : ℝ) ^ m) ^ 5 * (m : ℝ) ^ 2 ≤ Q := by
    have h32 : ((2 : ℝ) ^ m) ^ 5 = 32 ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h32]; linarith
  -- the hypotheses with `P = Q^D`
  have hp' : ∀ i, Q ^ D ≤ ringChar (F i) := fun i => by rw [hQD]; exact (hp i).1
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hP0 _) hr1
  have hr' : r ≤ Q ^ (2 * m * D) := by
    have h : P ^ (2 * m : ℝ) = Q ^ (2 * m * D) := by
      have h2m : (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
      rw [h2m, Real.rpow_natCast, ← hQD, ← pow_mul, mul_comm D]
    rw [← h]; exact hr2
  have hPκ : P ^ ((D : ℝ)⁻¹) = Q := hQ.symm
  have ha' : CorrBounds a r (Q ^ D) Q := by rw [hQD, ← hPκ]; exact ha
  have hb' : CorrBounds b r (Q ^ D) Q := by rw [hQD, ← hPκ]; exact hb
  have hη' : Q⁻¹ ≤ η := by rw [hQ, ← Real.rpow_neg hP0.le]; exact hη1
  have hfin := card_lt_of_exponents hC hCC₀ hm hinj (D := D) (e := e) (z := z) (n := n) (t := t)
    (J := J) (B := B) (c := c) (E := E) (w := w) (y := y) hc hE hw hy hp' hr0 hr' ha' hb' hη' S hS
    hQ32 hQC hQm (by omega) (by omega) (by omega) e2 e4 e5 e6 e7 e9 e10 e11 e12 e13
  -- `Q^B = P^{1/N} ≤ P^δ`
  have hQB : Q ^ B ≤ P ^ δ := by
    have h1 : Q ^ B = P ^ ((N : ℝ)⁻¹) := by
      rw [hQ, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le]
      congr 1
      rw [hD]; push_cast
      field_simp
    rw [h1]; exact Real.rpow_le_rpow_of_exponent_le hP1 hNδ
  calc (#S : ℝ) < r * Q ^ B := hfin
    _ ≤ r * P ^ δ := mul_le_mul_of_nonneg_left hQB hr0.le

/-- **Proposition 18.1** (`SmallDifferenceSets`) from `NormalizedSet` (Propositions 10.1 and 13.1
as Section 15 uses them), the theorems of Stevens and de Zeeuw and of Murphy, Petridis, Pham,
Rudnev and Stevens, Tao's theorem (`TaoBSG`, through Lemma 14.1) and `JointTest` ((12.1)). -/
theorem smallDifferenceSets_of_tao (hN : NormalizedSet) (hS : StevensDeZeeuw) (hM : MurphyEtAl)
    (hT : TaoBSG) (hJT : JointTest) : SmallDifferenceSets :=
  smallDifferenceSets_of_affine hN hS hM (affineCorrelations_of_taoBSG hT) hJT

end ArithmeticRigidity.AssertionB
