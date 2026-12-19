import ArithmeticRigidity.PartII.PropFFourier

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ArithmeticRigidity.PartII.PropFHaar

open Fibres FibreSums PropFProof LocalGlobal PropFFourier MainProof

noncomputable section

open _root_.Classical

/-! ## Step 6 on residue classes implies Step 6 -/

/-- The residue class `c + MÔ` of the Gaussian integer `c`. -/
def Cs (M : ℕ) (c : GaussianInt) : Set Ohat := {y | y - dg c.re c.im ∈ MO M}

/-- The number of `(v, z) ∈ U_M⁺ × Φ_n` with `v z ≡ c (mod M)`. -/
def hits (M n : ℕ) (c : GaussianInt) : ℕ :=
  ((Vrep M ×ˢ Zn n).filter (fun vz => (M : GaussianInt) ∣ vz.1 * vz.2 - c)).card

/-- **Step 6 of the proof of `ds:prop:F` on residue classes**: for `n ∈ 𝒩` and `c ∈ ℤ[i]`,
`(∏_p σ_{p,n})(c + MÔ)` is the probability that `v d ≡ c (mod M)` for `d` uniform in `Φ_n` and
`v` uniform in `U_M⁺`. -/
def FibreHaarCoset : Prop :=
  ∀ (M : ℕ), 1 ≤ M → ∀ n ∈ normSet gaussLattice, ∀ c : GaussianInt,
    (sigmaFin (diagZ n) (Cs M c)).toReal
      = (hits M n c : ℝ) / ((Vrep M).card * r gaussLattice n)

theorem diag_toComplex (z : GaussianInt) : diag (GaussianInt.toComplex z) = dg z.re z.im := by
  rw [GaussianInt.toComplex_def, diag_gauss]

theorem measurableSet_Cs {M : ℕ} (hM : 1 ≤ M) (c : GaussianInt) : MeasurableSet (Cs M c) := by
  have : Cs M c = (fun y : Ohat => y - dg c.re c.im) ⁻¹' MO M := rfl
  rw [this]
  exact ((MO_isOpen hM).preimage (by fun_prop)).measurableSet

/-- The representatives `a + bi`, `0 ≤ a, b < M`. -/
def reps (M : ℕ) : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.range M

/-- The Gaussian integer `a + bi`. -/
def gi (ab : ℕ × ℕ) : GaussianInt := ⟨(ab.1 : ℤ), (ab.2 : ℤ)⟩

theorem exists_rep {M : ℕ} (hM : 1 ≤ M) (y : Ohat) : ∃ ab ∈ reps M, y ∈ Cs M (gi ab) := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_dg_sub_mem hM y
  exact ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩, h⟩

theorem rep_unique {M : ℕ} {y : Ohat} {ab ab' : ℕ × ℕ} (h : ab ∈ reps M) (h' : ab' ∈ reps M)
    (hy : y ∈ Cs M (gi ab)) (hy' : y ∈ Cs M (gi ab')) : ab = ab' := by
  obtain ⟨h1, h2⟩ := dvd_of_dg_sub_mem hy hy'
  rw [reps, Finset.mem_product, Finset.mem_range, Finset.mem_range] at h h'
  simp only [gi] at h1 h2
  have e1 : (ab.1 : ℤ) = ab'.1 := by
    obtain ⟨t, ht⟩ := h1
    have : t = 0 := by
      by_contra h0
      rcases lt_or_gt_of_ne h0 with h3 | h3
      · have : t ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ t := by omega
        nlinarith
    rw [this, mul_zero] at ht
    omega
  have e2 : (ab.2 : ℤ) = ab'.2 := by
    obtain ⟨t, ht⟩ := h2
    have : t = 0 := by
      by_contra h0
      rcases lt_or_gt_of_ne h0 with h3 | h3
      · have : t ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ t := by omega
        nlinarith
    rw [this, mul_zero] at ht
    omega
  exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)

theorem level_const {M : ℕ} {g : Ohat → ℝ} (hg : ∀ y z : Ohat, g (y + M • z) = g y)
    {c : GaussianInt} {y : Ohat} (hy : y ∈ Cs M c) : g y = g (dg c.re c.im) := by
  obtain ⟨z, hz⟩ := hy
  have : y = dg c.re c.im + M • z := by
    simp only at hz
    rw [hz]; abel
  rw [this, hg]

/-- A function of level `M` is a combination of indicators of residue classes. -/
theorem level_decomp {M : ℕ} (hM : 1 ≤ M) {g : Ohat → ℝ}
    (hg : ∀ y z : Ohat, g (y + M • z) = g y) (y : Ohat) :
    g y = ∑ ab ∈ reps M, (Cs M (gi ab)).indicator (fun _ => g (dg (gi ab).re (gi ab).im)) y := by
  obtain ⟨ab, hab, hy⟩ := exists_rep hM y
  rw [Finset.sum_eq_single ab]
  · rw [Set.indicator_of_mem hy, level_const hg hy]
  · intro ab' hab' hne
    rw [Set.indicator_of_notMem]
    intro hy'
    exact hne (rep_unique hab' hab hy' hy)
  · intro h; exact absurd hab h

theorem mem_Cs_diag {M : ℕ} (w c : GaussianInt) :
    diag (GaussianInt.toComplex w) ∈ Cs M c ↔ (M : GaussianInt) ∣ w - c := by
  rw [diag_toComplex]
  constructor
  · intro h
    have h0 : dg w.re w.im - dg w.re w.im ∈ MO M := ⟨0, by simp⟩
    obtain ⟨h1, h2⟩ := dvd_of_dg_sub_mem h0 h
    obtain ⟨s, hs⟩ := h1
    obtain ⟨t, ht⟩ := h2
    refine ⟨⟨s, t⟩, ?_⟩
    ext
    · simp [hs]
    · simp [ht]
  · rintro ⟨t, ht⟩
    refine ⟨dg t.re t.im, ?_⟩
    simp only
    rw [nsmul_dg]
    have hre := congrArg Zsqrtd.re ht
    have him := congrArg Zsqrtd.im ht
    simp at hre him
    have : dg w.re w.im = dg c.re c.im + dg ((M : ℤ) * t.re) ((M : ℤ) * t.im) := by
      rw [dg_add]; congr 1 <;> linarith
    rw [this]; abel

theorem fibreHaarIdentity_of_coset (h : FibreHaarCoset) : FibreHaarIdentity := by
  intro M hM n hn g hgc hgl
  have hint : ∀ ab ∈ reps M, Integrable
      ((Cs M (gi ab)).indicator (fun _ => g (dg (gi ab).re (gi ab).im)))
      (sigmaFin (diagZ n)) :=
    fun ab _ => (integrable_const _).indicator (measurableSet_Cs hM _)
  have hL : ∫ y, g y ∂(sigmaFin (diagZ n))
      = ∑ ab ∈ reps M, g (dg (gi ab).re (gi ab).im) * (hits M n (gi ab) : ℝ)
          / ((Vrep M).card * r gaussLattice n) := by
    rw [integral_congr_ae (ae_of_all _ (level_decomp hM hgl)), integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [integral_indicator_const _ (measurableSet_Cs hM _), Measure.real, h M hM n hn]
    simp only [smul_eq_mul]
    ring
  rw [hL, ← Finset.sum_div]
  congr 1
  have hR : ∀ v : GaussianInt, ∑ᶠ d ∈ Phi gaussLattice n, g (diag (GaussianInt.toComplex v * d))
      = ∑ z ∈ Zn n, ∑ ab ∈ reps M, g (dg (gi ab).re (gi ab).im) *
          (if (M : GaussianInt) ∣ v * z - gi ab then 1 else 0) := by
    intro v
    rw [finsum_Phi]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← map_mul, level_decomp hM hgl]
    refine Finset.sum_congr rfl fun ab _ => ?_
    by_cases hd : (M : GaussianInt) ∣ v * z - gi ab
    · rw [Set.indicator_of_mem ((mem_Cs_diag _ _).mpr hd), if_pos hd, mul_one]
    · rw [Set.indicator_of_notMem (fun hmem => hd ((mem_Cs_diag _ _).mp hmem)), if_neg hd,
        mul_zero]
  rw [Finset.sum_congr rfl (fun v _ => hR v)]
  rw [Finset.sum_congr rfl (fun v _ => Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl fun ab _ => ?_
  unfold hits
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]

/-! ## Reduction to the orbit measures of the points of `Φ_n` -/

/-- The image of `z ∈ ℤ[i]` in `𝒪_p`. -/
def loc (p : ℕ) [Fact p.Prime] (z : GaussianInt) : Op p := ((z.re : ℤ_[p]), (z.im : ℤ_[p]))

instance (p : ℕ) [Fact p.Prime] (x : Op p) : IsProbabilityMeasure (orbitHaar x) :=
  (isInvProb_orbitHaar x).1

/-- The product over all `p` of the invariant probability measures of the orbits `𝒪_p¹ z`. -/
def nuZ (z : GaussianInt) : Measure Ohat :=
  Measure.infinitePi fun p : Nat.Primes => orbitHaar (loc p z)

instance (z : GaussianInt) : IsProbabilityMeasure (nuZ z) := by
  unfold nuZ; infer_instance

/-- The residue class `c + M𝒪_p`. -/
def Cp (p : ℕ) [Fact p.Prime] (M : ℕ) (c : GaussianInt) : Set (Op p) :=
  {x | ∃ t : Op p, x - loc p c = M • t}

theorem isClosed_Cp (p : ℕ) [Fact p.Prime] (M : ℕ) (c : GaussianInt) : IsClosed (Cp p M c) := by
  have : Cp p M c = (fun x : Op p => x - loc p c) ⁻¹' Set.range (fun t : Op p => M • t) := by
    ext x; simp [Cp, eq_comm]
  rw [this]
  exact (isCompact_range (continuous_nsmul _)).isClosed.preimage (by fun_prop)

theorem Cp_univ (p : ℕ) [Fact p.Prime] {M : ℕ} (hpM : ¬ p ∣ M) (c : GaussianInt) :
    Cp p M c = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  have hu : IsUnit ((M : ℕ) : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out)).2 hpM
  obtain ⟨u, hu⟩ := hu
  refine ⟨((↑u⁻¹ : ℤ_[p]) * (x - loc p c).1, (↑u⁻¹ : ℤ_[p]) * (x - loc p c).2), ?_⟩
  have aux : ∀ a : ℤ_[p], a = (M : ℤ_[p]) * ((↑u⁻¹ : ℤ_[p]) * a) := by
    intro a
    rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
  refine Prod.ext ?_ ?_
  · simpa using aux _
  · simpa using aux _

theorem Cs_eq_pi {M : ℕ} (hM : 1 ≤ M) (c : GaussianInt) :
    Cs M c = Set.pi (primesDvd M hM) (fun p : Nat.Primes => Cp p M c) := by
  ext y
  have h1 : y ∈ Cs M c ↔ ∀ p : Nat.Primes, y p ∈ Cp p M c := by
    constructor
    · rintro ⟨t, ht⟩ p
      exact ⟨t p, (congrFun ht p).symm⟩
    · intro h
      choose t ht using h
      exact ⟨t, funext fun p => (ht p).symm⟩
  rw [h1]
  simp only [Set.mem_pi, Finset.mem_coe]
  constructor
  · exact fun h p _ => h p
  · intro h p
    by_cases hp : (p : ℕ) ∣ M
    · exact h p ((mem_primesDvd hM p).mpr hp)
    · rw [Cp_univ p hp]; exact Set.mem_univ _

theorem infinitePi_Cs {M : ℕ} (hM : 1 ≤ M) (c : GaussianInt)
    (μ : ∀ p : Nat.Primes, Measure (Op p)) [∀ p, IsProbabilityMeasure (μ p)] :
    Measure.infinitePi μ (Cs M c) = ∏ p ∈ primesDvd M hM, μ p (Cp p M c) := by
  rw [Cs_eq_pi hM]
  exact Measure.infinitePi_pi (μ := μ) (fun p _ => (isClosed_Cp p M c).measurableSet)

/-- **Step 6, first half**: `∏_p σ_{p,n}` is, on residue classes, the average over `z ∈ Φ_n` of
the products of the invariant measures of the orbits `𝒪_p¹ z`. -/
def OrbitAverage : Prop :=
  ∀ (M : ℕ), 1 ≤ M → ∀ n ∈ normSet gaussLattice, ∀ c : GaussianInt,
    (sigmaFin (diagZ n) (Cs M c)).toReal
      = (∑ z ∈ Zn n, (nuZ z (Cs M c)).toReal) / (Zn n).card

/-- **Step 6, second half**: the image in `𝒪/M` of the invariant measure of `∏_p 𝒪_p¹ z` is the
uniform measure on `z U_M⁺` (Lemma `ds:lem:units`). -/
def OrbitCoset : Prop :=
  ∀ (M : ℕ), 1 ≤ M → ∀ z c : GaussianInt,
    (nuZ z (Cs M c)).toReal
      = (((Vrep M).filter (fun v => (M : GaussianInt) ∣ v * z - c)).card : ℝ) / (Vrep M).card

theorem fibreHaarCoset_of (h1 : OrbitAverage) (h2 : OrbitCoset) : FibreHaarCoset := by
  intro M hM n hn c
  rw [h1 M hM n hn c, r_eq_Zn]
  have hV : (0 : ℝ) < (Vrep M).card := by exact_mod_cast Finset.card_pos.mpr (Vrep_nonempty hM)
  have hZ : (0 : ℝ) < (Zn n).card := by
    have := r_pos' hn
    rw [r_eq_Zn] at this
    exact_mod_cast this
  rw [Finset.sum_congr rfl (fun z _ => h2 M hM z c), ← Finset.sum_div, div_div]
  congr 1
  unfold hits
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.card_filter]
  push_cast
  rfl

/-! ## The orbits of `𝒪_p¹` in `N⁻¹(n)` and the points of `Φ_n` -/

section LocalOrbits

variable {p : ℕ} [hp : Fact p.Prime]

theorem loc_mul (z w : GaussianInt) : loc p (z * w) = gm (loc p z) (loc p w) := by
  refine Prod.ext ?_ ?_
  · simp [loc, gm]; ring
  · simp [loc, gm]

theorem loc_star (z : GaussianInt) : loc p (star z) = conjP (loc p z) := by
  refine Prod.ext ?_ ?_ <;> simp [loc, conjP]

theorem Np_loc (z : GaussianInt) : Np (loc p z) = ((z.norm : ℤ) : ℤ_[p]) := by
  rw [gint_norm]; simp [Np, loc]

theorem padic_pow_dvd_int (k : ℕ) (m : ℤ) :
    ((p : ℤ_[p]) ^ k ∣ ((m : ℤ) : ℤ_[p])) ↔ ((p : ℤ) ^ k ∣ m) := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow,
    PadicInt.norm_int_le_pow_iff_dvd]

/-- Two points of `N⁻¹(t)` are in the same orbit if and only if `t ∣ y x̄`. -/
theorem mem_orbitP_iff {x y : Op p} {t : ℤ_[p]} (ht : t ≠ 0) (hx : Np x = t) (hy : Np y = t) :
    y ∈ orbitP x ↔ ∃ u : Op p, gm y (conjP x) = (t * u.1, t * u.2) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, ?_⟩
    rw [← hx]
    refine Prod.ext ?_ ?_ <;> simp only [gm, conjP, Np] <;> ring
  · rintro ⟨u, hu⟩
    have e2 : gm (gm y (conjP x)) x = (Np x * y.1, Np x * y.2) := by
      refine Prod.ext ?_ ?_ <;> simp only [gm, conjP, Np] <;> ring
    have e3 : gm (t * u.1, t * u.2) x = (t * (gm u x).1, t * (gm u x).2) := by
      refine Prod.ext ?_ ?_ <;> simp only [gm] <;> ring
    have h1 : (t * (gm u x).1, t * (gm u x).2) = (t * y.1, t * y.2) := by
      rw [← e3, ← hu, e2, hx]
    have h2 : gm u x = y :=
      Prod.ext (mul_left_cancel₀ ht (congrArg Prod.fst h1))
        (mul_left_cancel₀ ht (congrArg Prod.snd h1))
    refine ⟨u, ?_, h2.symm⟩
    have h3 : Np u * t = 1 * t := by
      have := Np_gm u x
      rw [h2, hy, hx] at this
      rw [one_mul, ← this]
    exact mul_right_cancel₀ ht h3

theorem isCoprime_of_norm {x y : GaussianInt} {n₁ n₂ : ℕ} (hcop : n₁.Coprime n₂)
    (hx : x.norm = n₁) (hy : y.norm = n₂) : IsCoprime x y := by
  obtain ⟨a, b, hab⟩ := Nat.Coprime.isCoprime hcop
  refine ⟨a * star x, b * star y, ?_⟩
  have h1 : (n₁ : GaussianInt) = x * star x := by
    rw [← Zsqrtd.norm_eq_mul_conj, hx]; simp
  have h2 : (n₂ : GaussianInt) = y * star y := by
    rw [← Zsqrtd.norm_eq_mul_conj, hy]; simp
  have h3 : (a : GaussianInt) * n₁ + b * n₂ = 1 := by
    have := congrArg (Int.cast : ℤ → GaussianInt) hab
    push_cast at this
    exact this
  rw [h1, h2] at h3
  linear_combination h3

/-- The orbit of `x ∈ N⁻¹(n)` contains exactly the `z ∈ Φ_n` divisible by a certain `γ` of norm
`p^{v_p(n)}` (the part of `x` above `p`). -/
theorem exists_gamma {n : ℕ} (hn : 0 < n) {x : Op p} (hx : Np x = (n : ℤ_[p])) :
    ∃ γ : GaussianInt, γ.norm = ((p ^ n.factorization p : ℕ) : ℤ) ∧
      ∀ z : GaussianInt, z.norm = (n : ℤ) → (loc p z ∈ orbitP x ↔ γ ∣ z) := by
  have hpp : p.Prime := hp.out
  set a := n.factorization p with ha
  obtain ⟨e₁, he₁⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec (a + 1) x.1)
  obtain ⟨e₂, he₂⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec (a + 1) x.2)
  set ξ : GaussianInt := ⟨(x.1.appr (a + 1) : ℤ), (x.2.appr (a + 1) : ℤ)⟩ with hξdef
  have hx1 : x.1 = ((ξ.re : ℤ) : ℤ_[p]) + (p : ℤ_[p]) ^ (a + 1) * e₁ := by
    simp only [hξdef, Int.cast_natCast]; linear_combination he₁
  have hx2 : x.2 = ((ξ.im : ℤ) : ℤ_[p]) + (p : ℤ_[p]) ^ (a + 1) * e₂ := by
    simp only [hξdef, Int.cast_natCast]; linear_combination he₂
  have hN : (p : ℤ_[p]) ^ (a + 1) ∣ ((ξ.norm - n : ℤ) : ℤ_[p]) := by
    refine ⟨-(2 * ξ.re * e₁ + 2 * ξ.im * e₂ + (p : ℤ_[p]) ^ (a + 1) * (e₁ ^ 2 + e₂ ^ 2)), ?_⟩
    have h := hx
    unfold Np at h
    rw [hx1, hx2] at h
    rw [gint_norm]
    push_cast
    linear_combination h
  rw [padic_pow_dvd_int] at hN
  obtain ⟨s, hs⟩ := hN
  set n' := n / p ^ a with hn'def
  have hn' : p ^ a * n' = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hpn' : ¬ p ∣ n' := Nat.not_dvd_ordCompl hpp hn.ne'
  have hpa : (0 : ℤ) < (p : ℤ) ^ a := pow_pos (by exact_mod_cast hpp.pos) a
  have hξn : ξ.norm = (p : ℤ) ^ a * (n' + p * s) := by
    have : (n : ℤ) = (p : ℤ) ^ a * n' := by exact_mod_cast hn'.symm
    linear_combination hs + this
  have hm0 : (0 : ℤ) ≤ n' + p * s := by
    have h0 := Zsqrtd.norm_nonneg (d := -1) (by norm_num) ξ
    rw [hξn] at h0
    exact nonneg_of_mul_nonneg_right h0 hpa
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hm0
  have hpm : ¬ p ∣ m := by
    intro h
    have h1 : (p : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr h
    rw [← hm] at h1
    have h2 : (p : ℤ) ∣ (n' : ℤ) := (dvd_add_left (dvd_mul_right _ _)).mp h1
    exact hpn' (Int.natCast_dvd_natCast.mp h2)
  have hcop : (p ^ a).Coprime m :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpm)
  have hξn' : ξ.norm = ((p ^ a : ℕ) : ℤ) * (m : ℤ) := by
    rw [hξn, hm]; push_cast; ring
  obtain ⟨γ, w, hξ, hγ, hw⟩ := gi_factor (pow_pos hpp.pos a) hcop hξn'
  refine ⟨γ, hγ, fun z hz => ?_⟩
  have ht : ((n : ℕ) : ℤ_[p]) ≠ 0 := by exact_mod_cast hn.ne'
  have hNz : Np (loc p z) = (n : ℤ_[p]) := by rw [Np_loc, hz]; simp
  rw [mem_orbitP_iff ht hx hNz]
  have hunit : IsUnit ((n' : ℕ) : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hpp).2 hpn'
  have htn : ((n : ℕ) : ℤ_[p]) = (p : ℤ_[p]) ^ a * (n' : ℤ_[p]) := by
    exact_mod_cast congrArg (Nat.cast (R := ℤ_[p])) hn'.symm
  set A := z * star ξ with hA
  have hAre : A.re = z.re * ξ.re + z.im * ξ.im := by simp [hA]
  have hAim : A.im = z.im * ξ.re - z.re * ξ.im := by simp [hA]; ring
  have c1 : (gm (loc p z) (conjP x)).1
      = ((A.re : ℤ) : ℤ_[p]) + (p : ℤ_[p]) ^ a * ((p : ℤ_[p]) * (z.re * e₁ + z.im * e₂)) := by
    simp only [gm, conjP, loc]
    rw [hx1, hx2, hAre]; push_cast; ring
  have c2 : (gm (loc p z) (conjP x)).2
      = ((A.im : ℤ) : ℤ_[p]) + (p : ℤ_[p]) ^ a * ((p : ℤ_[p]) * (z.im * e₁ - z.re * e₂)) := by
    simp only [gm, conjP, loc]
    rw [hx1, hx2, hAim]; push_cast; ring
  have C1 : (∃ u : Op p, gm (loc p z) (conjP x) = ((n : ℤ_[p]) * u.1, (n : ℤ_[p]) * u.2))
      ↔ ((p : ℤ) ^ a ∣ A.re ∧ (p : ℤ) ^ a ∣ A.im) := by
    have hd : ∀ (b : ℤ) (r : ℤ_[p]) (v : ℤ_[p]), v = ((b : ℤ) : ℤ_[p]) + (p : ℤ_[p]) ^ a * r →
        (((n : ℕ) : ℤ_[p]) ∣ v ↔ (p : ℤ) ^ a ∣ b) := by
      intro b r v hv
      rw [htn, hunit.mul_right_dvd, hv, dvd_add_left (dvd_mul_right _ _), padic_pow_dvd_int]
    rw [← hd _ _ _ c1, ← hd _ _ _ c2]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨⟨u.1, congrArg Prod.fst hu⟩, ⟨u.2, congrArg Prod.snd hu⟩⟩
    · rintro ⟨⟨u1, h1⟩, ⟨u2, h2⟩⟩
      exact ⟨(u1, u2), Prod.ext h1 h2⟩
  rw [C1]
  have C2 : ((p : ℤ) ^ a ∣ A.re ∧ (p : ℤ) ^ a ∣ A.im) ↔ ((((p : ℤ) ^ a : ℤ)) : GaussianInt) ∣ A :=
    (Zsqrtd.intCast_dvd _ _).symm
  rw [C2]
  have hγγ : γ * star γ = ((((p : ℤ) ^ a : ℤ)) : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, hγ]; push_cast; rfl
  have hww : w * star w = ((m : ℤ) : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, hw]
  have hsγ : star γ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hγγ
    have : ((p : ℤ) ^ a : ℤ) = 0 := by exact_mod_cast hγγ.symm
    omega
  constructor
  · rintro ⟨t', ht'⟩
    obtain ⟨α, β, hαβ⟩ := Nat.Coprime.isCoprime hcop
    have hαβ' : (α : GaussianInt) * ((((p : ℤ) ^ a : ℤ)) : GaussianInt)
        + (β : GaussianInt) * ((m : ℤ) : GaussianInt) = 1 := by
      have := congrArg (Int.cast : ℤ → GaussianInt) hαβ
      push_cast at this ⊢
      exact this
    have ht'' : z * (star γ * star w) = ((((p : ℤ) ^ a : ℤ)) : GaussianInt) * t' := by
      rw [← ht', hA, hξ, star_mul']
    have key : z * star γ = γ * star γ * (α * z * star γ + β * t' * w) := by
      rw [hγγ]
      linear_combination (-(z * star γ)) * hαβ' - (β * z * star γ) * hww + (β * w) * ht''
    exact ⟨α * z * star γ + β * t' * w, mul_right_cancel₀ hsγ (by rw [key]; ring)⟩
  · rintro ⟨q, rfl⟩
    refine ⟨q * star w, ?_⟩
    rw [hA, hξ, star_mul']
    linear_combination (q * star w) * hγγ

end LocalOrbits

/-! ## Counting the points of `Φ_n` in a family of local orbits -/

theorem card_dvd (I : Finset Nat.Primes) : ∀ (n : ℕ) (γ : Nat.Primes → GaussianInt), 0 < n →
    (∀ p ∈ I, (γ p).norm = (((p : ℕ) ^ n.factorization p : ℕ) : ℤ)) →
    ((Zn n).filter (fun z => ∀ p ∈ I, γ p ∣ z)).card
      = (Zn (n / ∏ p ∈ I, (p : ℕ) ^ n.factorization p)).card := by
  induction I using Finset.induction_on with
  | empty => intro n γ hn _; simp
  | insert q I hq ih =>
    intro n γ hn hγ
    set a := n.factorization q with ha
    set m := n / (q : ℕ) ^ a with hmdef
    have hqm : (q : ℕ) ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n q
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro h; rw [h, mul_zero] at hqm; omega)
    have hfac : ∀ p ∈ I, m.factorization p = n.factorization p := by
      intro p hp
      have hne : (p : ℕ) ≠ q := fun h => hq (by
        have : p = q := Nat.Primes.coe_nat_injective h
        rwa [← this])
      rw [hmdef, ha, Nat.factorization_ordCompl, Finsupp.erase_ne hne]
    have ih' := ih m γ hm (fun p hp => by
      rw [hfac p hp]; exact hγ p (Finset.mem_insert_of_mem hp))
    have hprod : n / ∏ p ∈ insert q I, (p : ℕ) ^ n.factorization p
        = m / ∏ p ∈ I, (p : ℕ) ^ m.factorization p := by
      have e : ∏ p ∈ I, (p : ℕ) ^ m.factorization p = ∏ p ∈ I, (p : ℕ) ^ n.factorization p :=
        Finset.prod_congr rfl (fun p hp => by rw [hfac p hp])
      rw [Finset.prod_insert hq, e, ← Nat.div_div_eq_div_mul]
    have hγq := hγ q (Finset.mem_insert_self q I)
    have hγq0 : γ q ≠ 0 := by
      intro h0
      rw [h0] at hγq
      simp at hγq
      have := q.2.pos
      have h1 : 0 < (q : ℕ) ^ a := pow_pos this a
      have h2 : ((q : ℕ) : ℤ) ^ a = 0 := by exact_mod_cast hγq.symm
      have h3 : (0 : ℤ) < ((q : ℕ) : ℤ) ^ a := by exact_mod_cast h1
      omega
    rw [hprod, ← ih']
    symm
    refine Finset.card_bij (fun z' _ => γ q * z') ?_ ?_ ?_
    · intro z' hz'
      rw [Finset.mem_filter, mem_Zn] at hz' ⊢
      refine ⟨?_, ?_⟩
      · rw [Zsqrtd.norm_mul, hγq, hz'.1]
        exact_mod_cast hqm
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact dvd_mul_right _ _
        · exact (hz'.2 p hp').mul_left _
    · intro z₁ _ z₂ _ h
      exact mul_left_cancel₀ hγq0 h
    · intro z hz
      rw [Finset.mem_filter, mem_Zn] at hz
      obtain ⟨z', rfl⟩ := hz.2 q (Finset.mem_insert_self q I)
      refine ⟨z', ?_, rfl⟩
      rw [Finset.mem_filter, mem_Zn]
      refine ⟨?_, ?_⟩
      · have h1 := hz.1
        rw [Zsqrtd.norm_mul, hγq] at h1
        have h3 : (((q : ℕ) ^ a : ℕ) : ℤ) * z'.norm = (((q : ℕ) ^ a : ℕ) : ℤ) * (m : ℤ) := by
          rw [h1]; exact_mod_cast hqm.symm
        have h2 : (((q : ℕ) ^ a : ℕ) : ℤ) ≠ 0 := by
          exact_mod_cast pow_ne_zero a q.2.ne_zero
        exact mul_left_cancel₀ h2 h3
      · intro p hp
        have hne : p ≠ q := fun h => hq (h ▸ hp)
        have hcop : ((p : ℕ) ^ n.factorization p).Coprime ((q : ℕ) ^ a) :=
          Nat.Coprime.pow _ _ ((Nat.coprime_primes p.2 q.2).mpr
            (fun h => hne (Nat.Primes.coe_nat_injective h)))
        have hc := isCoprime_of_norm hcop (hγ p (Finset.mem_insert_of_mem hp)) hγq
        exact hc.dvd_of_dvd_mul_left (hz.2 p (Finset.mem_insert_of_mem hp))

/-- If every fibre of `z ↦ (π_i z)_{i ∈ I}` over `∏_{i ∈ I} O_i` has `N₀` elements, the `π_i z`
are independent and uniform. -/
theorem sum_prod_of_fibres {ι β : Type*} [DecidableEq ι] {α : ι → Type*} (I : Finset ι)
    (O : ∀ i, Finset (α i)) (Z : Finset β) (π : ∀ i, β → α i)
    (hπ : ∀ z ∈ Z, ∀ i ∈ I, π i z ∈ O i) (N₀ : ℕ)
    (hN : ∀ o ∈ I.pi O, (Z.filter (fun z => ∀ i (hi : i ∈ I), π i z = o i hi)).card = N₀)
    (w : ∀ i, α i → ℝ) :
    ∑ z ∈ Z, ∏ i ∈ I, w i (π i z) = N₀ * ∏ i ∈ I, ∑ o ∈ O i, w i o := by
  rw [Finset.prod_sum, Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun z => (fun i (_ : i ∈ I) => π i z))
    (t := I.pi O) (fun z hz => Finset.mem_pi.mpr (fun i hi => hπ z hz i hi))]
  refine Finset.sum_congr rfl fun o ho => ?_
  rw [← hN o ho, ← nsmul_eq_mul, ← Finset.sum_const]
  have hfil : Z.filter (fun z => (fun i (_ : i ∈ I) => π i z) = o)
      = Z.filter (fun z => ∀ i (hi : i ∈ I), π i z = o i hi) := by
    refine Finset.filter_congr fun z _ => ?_
    constructor
    · intro h i hi; rw [← h]
    · intro h; funext i hi; exact h i hi
  rw [hfil]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [← Finset.prod_attach]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [(Finset.mem_filter.mp hz).2 x.1 x.2]

instance (p : ℕ) [Fact p.Prime] (o : Set (Op p)) : IsFiniteMeasure (orbitMeasure o) := by
  unfold orbitMeasure
  split_ifs with h
  · have := h.choose_spec.1
    infer_instance
  · infer_instance

theorem pos_of_mem_normSet {n : ℕ} (hn : n ∈ normSet gaussLattice) : 0 < n := by
  obtain ⟨z, -, hz0, hN⟩ := hn
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h] at hN
    exact absurd (N_eq_zero.mp (by simpa using hN)) hz0
  · exact h

/-- **Step 6, first half.** -/
theorem orbitAverage : OrbitAverage := by
  intro M hM n hn c
  have hn0 : 0 < n := pos_of_mem_normSet hn
  have hZpos : 0 < (Zn n).card := by
    have := r_pos' hn
    rwa [r_eq_Zn] at this
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hZpos
  rw [mem_Zn] at hz₀
  set I := primesDvd M hM with hI
  have ht : ∀ p : Nat.Primes, ((n : ℕ) : ℤ_[(p : ℕ)]) ≠ 0 := fun p => by exact_mod_cast hn0.ne'
  have hr : ∀ p : Nat.Primes, ((n : ℕ) : ℤ_[(p : ℕ)]) ∈ Set.range (Np (p := (p : ℕ))) :=
    fun p => ⟨loc p z₀, by rw [Np_loc, hz₀]; simp⟩
  let O : ∀ p : Nat.Primes, Finset (Set (Op (p : ℕ))) := fun p => (orbitsP_finite (ht p)).toFinset
  let π : ∀ p : Nat.Primes, GaussianInt → Set (Op (p : ℕ)) := fun p z => orbitP (loc p z)
  let w : ∀ p : Nat.Primes, Set (Op (p : ℕ)) → ℝ :=
    fun p o => (orbitMeasure o (Cp p M c)).toReal
  have hπ : ∀ z ∈ Zn n, ∀ p ∈ I, π p z ∈ O p := by
    intro z hz p _
    rw [mem_Zn] at hz
    exact (Set.Finite.mem_toFinset _).mpr ⟨loc p z, by rw [Np_loc, hz]; simp, rfl⟩
  set N₀ := (Zn (n / ∏ p ∈ I, (p : ℕ) ^ n.factorization p)).card with hN₀
  have hN : ∀ o ∈ I.pi O,
      ((Zn n).filter (fun z => ∀ p (hp : p ∈ I), π p z = o p hp)).card = N₀ := by
    intro o ho
    have hex : ∀ p : Nat.Primes, ∃ γ : GaussianInt, ∀ hp : p ∈ I,
        γ.norm = (((p : ℕ) ^ n.factorization p : ℕ) : ℤ) ∧
        ∀ z : GaussianInt, z.norm = (n : ℤ) → (π p z = o p hp ↔ γ ∣ z) := by
      intro p
      by_cases hp : p ∈ I
      · have hmem := Finset.mem_pi.mp ho p hp
        obtain ⟨x, hx, hox⟩ := (Set.Finite.mem_toFinset _).mp hmem
        obtain ⟨γ, hγ, hγz⟩ := exists_gamma hn0 hx
        refine ⟨γ, fun _ => ⟨hγ, fun z hz => ?_⟩⟩
        rw [← hγz z hz, hox]
        constructor
        · intro h
          rw [← h]; exact mem_orbitP_self _
        · exact orbitP_eq_of_mem
      · exact ⟨0, fun hp' => absurd hp' hp⟩
    choose γ hγ using hex
    rw [hN₀, ← card_dvd I n γ hn0 (fun p hp => (hγ p hp).1)]
    congr 1
    refine Finset.filter_congr fun z hz => ?_
    rw [mem_Zn] at hz
    constructor
    · intro h p hp
      exact ((hγ p hp).2 z hz).mp (h p hp)
    · intro h p hp
      exact ((hγ p hp).2 z hz).mpr (h p hp)
  have h1 := sum_prod_of_fibres I O (Zn n) π hπ N₀ hN w
  have h2 := sum_prod_of_fibres I O (Zn n) π hπ N₀ hN (fun _ _ => 1)
  simp only [Finset.prod_const_one, Finset.sum_const, mul_one, nsmul_eq_mul] at h2
  have hL : (sigmaFin (diagZ n) (Cs M c)).toReal
      = ∏ p ∈ I, (((O p).card : ℝ)⁻¹ * ∑ o ∈ O p, w p o) := by
    unfold sigmaFin
    rw [infinitePi_Cs hM c, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hd : diagZ n p = ((n : ℕ) : ℤ_[(p : ℕ)]) := rfl
    rw [hd, sigmaP_apply (ht p) (hr p), ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_sum (fun o _ => measure_ne_top _ _)]
  have hR : ∀ z ∈ Zn n, (nuZ z (Cs M c)).toReal = ∏ p ∈ I, w p (π p z) := by
    intro z _
    unfold nuZ
    rw [infinitePi_Cs hM c, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    show _ = (orbitMeasure (orbitP (loc p z)) (Cp p M c)).toReal
    rw [orbitMeasure_orbitP]
  rw [hL, Finset.sum_congr rfl hR, h1, Finset.prod_mul_distrib, Finset.prod_inv_distrib, h2]
  have hZ' : ((Zn n).card : ℝ) ≠ 0 := by exact_mod_cast hZpos.ne'
  rw [h2] at hZ'
  have hN0 : (N₀ : ℝ) ≠ 0 := left_ne_zero_of_mul hZ'
  have hQ : (∏ p ∈ I, ((O p).card : ℝ)) ≠ 0 := right_ne_zero_of_mul hZ'
  field_simp

/-! ## `U_M⁺` as a subgroup of `(ℤ[i]/M)^×` -/

section Uplus

variable {M : ℕ}

theorem inUplus_of_rel {v w ε : GaussianInt} (hw : IsUnit (gπ M w)) (hε : IsUnit ε)
    (h : gπ M v * gπ M w = gπ M ε * gπ M (star w)) : InUplus M v := by
  refine ⟨w, ε, (isUnit_gπ_iff M w).mp hw, hε, ?_⟩
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  simpa using h

theorem inUplus_congr {v v' : GaussianInt} (h : gπ M v = gπ M v') (hv : InUplus M v) :
    InUplus M v' := by
  obtain ⟨w, ε, hw, hε, hrel⟩ := inUplus_rel hv
  exact inUplus_of_rel hw hε (by rw [← h, hrel])

/-- `U_M⁺ ⊂ (ℤ[i]/M)^×`. -/
def UH (M : ℕ) : Subgroup (RM M)ˣ where
  carrier := {h | ∃ v : GaussianInt, InUplus M v ∧ gπ M v = (h : RM M)}
  mul_mem' := by
    rintro a b ⟨v₁, hv₁, h₁⟩ ⟨v₂, hv₂, h₂⟩
    obtain ⟨w₁, ε₁, hw₁, hε₁, r₁⟩ := inUplus_rel hv₁
    obtain ⟨w₂, ε₂, hw₂, hε₂, r₂⟩ := inUplus_rel hv₂
    refine ⟨v₁ * v₂, inUplus_of_rel (w := w₁ * w₂) (ε := ε₁ * ε₂) ?_ (hε₁.mul hε₂) ?_, ?_⟩
    · rw [map_mul]; exact hw₁.mul hw₂
    · simp only [map_mul, star_mul']
      linear_combination (gπ M v₂ * gπ M w₂) * r₁ + (gπ M ε₁ * gπ M (star w₁)) * r₂
    · rw [map_mul, h₁, h₂, Units.val_mul]
  one_mem' := by
    refine ⟨1, inUplus_of_rel (w := 1) (ε := 1) (by simp) isUnit_one (by simp), by simp⟩
  inv_mem' := by
    rintro a ⟨v, hv, h⟩
    obtain ⟨w, ε, hw, hε, r⟩ := inUplus_rel hv
    obtain ⟨v', hv'⟩ := Ideal.Quotient.mk_surjective ((a⁻¹ : (RM M)ˣ) : RM M)
    have h2 : gπ M v' * gπ M v = 1 := by
      have : gπ M v' = ((a⁻¹ : (RM M)ˣ) : RM M) := hv'
      rw [this, h, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h3 : gπ M (star ε) * gπ M ε = 1 := by
      rw [← map_mul, mul_comm, ← Zsqrtd.norm_eq_mul_conj, norm_of_isUnit hε]; simp
    refine ⟨v', inUplus_of_rel (w := star w) (ε := star ε) (isUnit_gπ_star hw) hε.star ?_, hv'⟩
    rw [star_star]
    linear_combination (-(gπ M v' * gπ M (star w))) * h3 - (gπ M v' * gπ M (star ε)) * r
      + (gπ M (star ε) * gπ M w) * h2

theorem mem_UH {h : (RM M)ˣ} : h ∈ UH M ↔ ∃ v : GaussianInt, InUplus M v ∧ gπ M v = (h : RM M) :=
  Iff.rfl

/-- Two invariant probability vectors carried by the same orbit are equal. -/
theorem eq_of_invariant {G X : Type*} [Group G] [MulAction G X] [Fintype X] (x₀ : X)
    (f f' : X → ℝ) (hf : ∀ (g : G) (x : X), f (g • x) = f x)
    (hf' : ∀ (g : G) (x : X), f' (g • x) = f' x)
    (hs : ∀ x, x ∉ MulAction.orbit G x₀ → f x = 0)
    (hs' : ∀ x, x ∉ MulAction.orbit G x₀ → f' x = 0)
    (h1 : ∑ x, f x = 1) (h1' : ∑ x, f' x = 1) : f = f' := by
  have key : ∀ φ : X → ℝ, (∀ (g : G) (x : X), φ (g • x) = φ x) →
      (∀ x, x ∉ MulAction.orbit G x₀ → φ x = 0) →
      ∀ x, φ x = if x ∈ MulAction.orbit G x₀ then φ x₀ else 0 := by
    intro φ hφ hφs x
    by_cases hx : x ∈ MulAction.orbit G x₀
    · rw [if_pos hx]
      obtain ⟨g, rfl⟩ := hx
      exact hφ g x₀
    · rw [if_neg hx, hφs x hx]
  have hsum : ∀ φ : X → ℝ, (∀ (g : G) (x : X), φ (g • x) = φ x) →
      (∀ x, x ∉ MulAction.orbit G x₀ → φ x = 0) →
      ∑ x, φ x = ((Finset.univ.filter (fun x => x ∈ MulAction.orbit G x₀)).card : ℝ) * φ x₀ := by
    intro φ hφ hφs
    rw [Finset.sum_congr rfl (fun x _ => key φ hφ hφs x), Finset.sum_ite, Finset.sum_const,
      Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have e1 := hsum f hf hs
  have e2 := hsum f' hf' hs'
  rw [h1] at e1
  rw [h1'] at e2
  have hN : ((Finset.univ.filter (fun x => x ∈ MulAction.orbit G x₀)).card : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at e1; exact one_ne_zero e1
  have h0 : f x₀ = f' x₀ := mul_left_cancel₀ hN (e1.symm.trans e2)
  funext x
  rw [key f hf hs x, key f' hf' hs' x, h0]

theorem Cs_subset_of_gπ {c c' : GaussianInt} (h : gπ M c = gπ M c') : Cs M c ⊆ Cs M c' := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  obtain ⟨t, ht⟩ := h
  rintro y ⟨s, hs⟩
  refine ⟨s + dg t.re t.im, ?_⟩
  simp only at hs ⊢
  have hre := congrArg Zsqrtd.re ht
  have him := congrArg Zsqrtd.im ht
  simp at hre him
  have : dg c.re c.im = dg c'.re c'.im + M • dg t.re t.im := by
    rw [nsmul_dg, dg_add]; congr 1 <;> linarith
  rw [smul_add, hs, this]; abel

theorem Cs_congr {c c' : GaussianInt} (h : gπ M c = gπ M c') : Cs M c = Cs M c' :=
  Set.Subset.antisymm (Cs_subset_of_gπ h) (Cs_subset_of_gπ h.symm)

theorem gπ_eq_of_mem_Cs {c c' : GaussianInt} {y : Ohat} (h : y ∈ Cs M c) (h' : y ∈ Cs M c') :
    gπ M c = gπ M c' := by
  obtain ⟨h1, h2⟩ := dvd_of_dg_sub_mem h h'
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Zsqrtd.intCast_dvd]
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- The class of `v ∈ U_M⁺` as an element of the subgroup. -/
def toUH (v : GaussianInt) (hv : InUplus M v) : UH M :=
  ⟨(inUplus_unit hv).unit, ⟨v, hv, ((inUplus_unit hv).unit_spec).symm⟩⟩

theorem toUH_coe (v : GaussianInt) (hv : InUplus M v) :
    (((toUH v hv : UH M) : (RM M)ˣ) : RM M) = gπ M v := (inUplus_unit hv).unit_spec

theorem mem_Vrep {v : GaussianInt} : v ∈ Vrep M ↔
    (∃ a b : ℕ, a < M ∧ b < M ∧ (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt) = v) ∧ InUplus M v := by
  unfold Vrep
  rw [Finset.mem_filter, Finset.mem_image]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
    exact ⟨a, b, hab.1, hab.2, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩, rfl⟩

theorem card_Vrep_filter [NeZero M] (P : RM M → Prop) :
    ((Vrep M).filter (fun v => P (gπ M v))).card
      = (Finset.univ.filter (fun h : UH M => P (((h : (RM M)ˣ) : RM M)))).card := by
  refine Finset.card_bij
    (fun v hv => toUH v (mem_Vrep.mp (Finset.mem_filter.mp hv).1).2) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [toUH_coe]
    exact (Finset.mem_filter.mp hv).2
  · intro v hv v' hv' h
    have h1 : gπ M v = gπ M v' := by
      rw [← toUH_coe v (mem_Vrep.mp (Finset.mem_filter.mp hv).1).2,
        ← toUH_coe v' (mem_Vrep.mp (Finset.mem_filter.mp hv').1).2, h]
    obtain ⟨⟨a, b, ha, hb, rfl⟩, -⟩ := mem_Vrep.mp (Finset.mem_filter.mp hv).1
    obtain ⟨⟨a', b', ha', hb', rfl⟩, -⟩ := mem_Vrep.mp (Finset.mem_filter.mp hv').1
    rw [gπ_eq_iff] at h1
    have e1 := congrArg Prod.fst h1
    have e2 := congrArg Prod.snd h1
    simp only [gred, Int.cast_natCast] at e1 e2
    have e1' := (ZMod.natCast_eq_natCast_iff' a a' M).mp e1
    have e2' := (ZMod.natCast_eq_natCast_iff' b b' M).mp e2
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at e1'
    rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at e2'
    rw [e1', e2']
  · intro h hh
    obtain ⟨v₀, hv₀, e⟩ := h.2
    have hg : gπ M (glift M (gred M v₀)) = gπ M v₀ := gπ_glift_gred M v₀
    have hv : InUplus M (glift M (gred M v₀)) := inUplus_congr hg.symm hv₀
    have hmem : glift M (gred M v₀) ∈ Vrep M :=
      mem_Vrep.mpr ⟨⟨(gred M v₀).1.val, (gred M v₀).2.val, ZMod.val_lt _, ZMod.val_lt _, rfl⟩, hv⟩
    refine ⟨glift M (gred M v₀), Finset.mem_filter.mpr ⟨hmem, ?_⟩, ?_⟩
    · rw [hg, e]; exact (Finset.mem_filter.mp hh).2
    · apply Subtype.ext
      apply Units.ext
      rw [toUH_coe, hg, e]

/-- Multiplication by an element of `U_M⁺` is, at every `p ∣ M`, multiplication by an element of
`𝒪_p¹` modulo `M`. -/
def OrbitInvariant : Prop :=
  ∀ (M : ℕ) (hM : 1 ≤ M) (v : GaussianInt), InUplus M v → ∀ p ∈ primesDvd M hM,
    ∃ u : Op (p : ℕ), Np u = 1 ∧ ∀ (c : GaussianInt), ∀ x ∈ Cp p M c, gm u x ∈ Cp p M (v * c)

/-- Lemma `ds:lem:units`, the inclusion `∏_{p ∣ M} 𝒪_p¹ ⊂ U_M⁺` modulo `M`, in the form used
here. -/
def OrbitTransitive : Prop :=
  ∀ (M : ℕ) (hM : 1 ≤ M) (z c : GaussianInt),
    (∀ p ∈ primesDvd M hM, ∃ u : Op (p : ℕ), Np u = 1 ∧ gm u (loc p z) ∈ Cp p M c) →
    ∃ v : GaussianInt, InUplus M v ∧ (M : GaussianInt) ∣ v * z - c

theorem orbitCoset_of (hI : OrbitInvariant) (hT : OrbitTransitive) : OrbitCoset := by
  intro M hM z c
  have : NeZero M := ⟨by omega⟩
  set lift : RM M → GaussianInt := Function.surjInv Ideal.Quotient.mk_surjective with hliftdef
  have hlift : ∀ x, gπ M (lift x) = x := Function.surjInv_eq _
  let f : RM M → ℝ := fun x => (nuZ z (Cs M (lift x))).toReal
  let f' : RM M → ℝ := fun x =>
    ((Finset.univ.filter (fun h : UH M => h • gπ M z = x)).card : ℝ) / Fintype.card (UH M)
  have hsmul : ∀ (h : UH M) (x : RM M), h • x = (((h : (RM M)ˣ) : RM M)) * x := fun _ _ => rfl
  -- invariance of `f`
  have hle0 : ∀ (v : GaussianInt), InUplus M v → ∀ c₀ : GaussianInt,
      nuZ z (Cs M c₀) ≤ nuZ z (Cs M (v * c₀)) := by
    intro v hv c₀
    unfold nuZ
    rw [infinitePi_Cs hM, infinitePi_Cs hM]
    refine Finset.prod_le_prod fun p hp => ?_
    obtain ⟨u, hu, huc⟩ := hI M hM v hv p hp
    have hinv := (isInvProb_orbitHaar (loc p z)).2.2 u hu
    calc orbitHaar (loc p z) (Cp p M c₀)
        ≤ orbitHaar (loc p z) (gm u ⁻¹' Cp p M (v * c₀)) := measure_mono (fun x hx => huc c₀ x hx)
      _ = (orbitHaar (loc p z)).map (gm u) (Cp p M (v * c₀)) :=
          (Measure.map_apply (continuous_gm u).measurable (isClosed_Cp p M _).measurableSet).symm
      _ = orbitHaar (loc p z) (Cp p M (v * c₀)) := by rw [hinv]
  have hle : ∀ (g : UH M) (x : RM M), f x ≤ f (g • x) := by
    intro g x
    obtain ⟨v, hv, hgv⟩ := g.2
    have hC : Cs M (lift (g • x)) = Cs M (v * lift x) := by
      apply Cs_congr
      rw [hlift, map_mul, hlift, hgv, hsmul]
    show (nuZ z (Cs M (lift x))).toReal ≤ (nuZ z (Cs M (lift (g • x)))).toReal
    rw [hC]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hle0 v hv (lift x))
  have hf : ∀ (g : UH M) (x : RM M), f (g • x) = f x := by
    intro g x
    refine le_antisymm ?_ (hle g x)
    have := hle g⁻¹ (g • x)
    rwa [inv_smul_smul] at this
  -- support of `f`
  have hs : ∀ x, x ∉ MulAction.orbit (UH M) (gπ M z) → f x = 0 := by
    intro x hx
    by_contra hne
    apply hx
    have h0 : nuZ z (Cs M (lift x)) ≠ 0 := by
      intro h0
      apply hne
      show (nuZ z (Cs M (lift x))).toReal = 0
      rw [h0]; rfl
    unfold nuZ at h0
    rw [infinitePi_Cs hM, Finset.prod_ne_zero_iff] at h0
    obtain ⟨v, hv, hd⟩ := hT M hM z (lift x) (fun p hp => by
      by_contra hcon
      push Not at hcon
      apply h0 p hp
      refine measure_mono_null ?_ (isInvProb_orbitHaar (loc p z)).2.1
      rintro y hy ⟨u, hu, rfl⟩
      exact hcon u hu hy)
    refine ⟨toUH v hv, ?_⟩
    show toUH v hv • gπ M z = x
    rw [hsmul, toUH_coe, ← map_mul, ← hlift x, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    simpa using hd
  -- total mass of `f`
  have h1 : ∑ x, f x = 1 := by
    have hU : (⋃ x ∈ (Finset.univ : Finset (RM M)), Cs M (lift x)) = Set.univ := by
      ext y
      simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨ab, -, hy⟩ := exists_rep hM y
      exact ⟨gπ M (gi ab), by rwa [Cs_congr (hlift (gπ M (gi ab)))]⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (RM M)))
        (fun x => Cs M (lift x)) := by
      intro x _ x' _ hxx'
      refine Set.disjoint_left.mpr fun y hy hy' => hxx' ?_
      have := gπ_eq_of_mem_Cs hy hy'
      rwa [hlift, hlift] at this
    have hm := measure_biUnion_finset (μ := nuZ z) hdisj
      (fun x _ => measurableSet_Cs hM (lift x))
    rw [hU] at hm
    have hprob : nuZ z Set.univ = 1 := by
      unfold nuZ; exact measure_univ
    show ∑ x, (nuZ z (Cs M (lift x))).toReal = 1
    rw [← ENNReal.toReal_sum (fun x _ => measure_ne_top _ _), ← hm, hprob]; rfl
  -- the counting side
  have hHpos : (0 : ℝ) < Fintype.card (UH M) := by exact_mod_cast Fintype.card_pos
  have hf' : ∀ (g : UH M) (x : RM M), f' (g • x) = f' x := by
    intro g x
    show ((Finset.univ.filter (fun h : UH M => h • gπ M z = g • x)).card : ℝ) / _
      = ((Finset.univ.filter (fun h : UH M => h • gπ M z = x)).card : ℝ) / _
    congr 2
    refine Finset.card_bij (fun h _ => g⁻¹ * h) ?_ ?_ ?_
    · intro h hh
      rw [Finset.mem_filter] at hh ⊢
      exact ⟨Finset.mem_univ _, by rw [mul_smul, hh.2, inv_smul_smul]⟩
    · intro h _ h' _ e
      exact mul_left_cancel e
    · intro h hh
      rw [Finset.mem_filter] at hh
      exact ⟨g * h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [mul_smul, hh.2]⟩,
        inv_mul_cancel_left g h⟩
  have hs' : ∀ x, x ∉ MulAction.orbit (UH M) (gπ M z) → f' x = 0 := by
    intro x hx
    have : Finset.univ.filter (fun h : UH M => h • gπ M z = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro h _ hh
      exact hx ⟨h, hh⟩
    show ((Finset.univ.filter (fun h : UH M => h • gπ M z = x)).card : ℝ) / _ = 0
    rw [this]; simp
  have h1' : ∑ x, f' x = 1 := by
    show ∑ x, ((Finset.univ.filter (fun h : UH M => h • gπ M z = x)).card : ℝ)
      / Fintype.card (UH M) = 1
    rw [← Finset.sum_div, ← Nat.cast_sum,
      ← Finset.card_eq_sum_card_fiberwise (f := fun h : UH M => h • gπ M z)
        (fun h _ => Finset.mem_univ _), Finset.card_univ]
    exact div_self hHpos.ne'
  have key := congrFun (eq_of_invariant (G := UH M) (gπ M z) f f' hf hf' hs hs' h1 h1') (gπ M c)
  have e1 : f (gπ M c) = (nuZ z (Cs M c)).toReal := by
    show (nuZ z (Cs M (lift (gπ M c)))).toReal = _
    rw [Cs_congr (hlift (gπ M c))]
  have e2 : (Finset.univ.filter (fun h : UH M => h • gπ M z = gπ M c)).card
      = ((Vrep M).filter (fun v => (M : GaussianInt) ∣ v * z - c)).card := by
    show (Finset.univ.filter (fun h : UH M =>
      (((h : (RM M)ˣ) : RM M)) * gπ M z = gπ M c)).card = _
    rw [← card_Vrep_filter (fun y => y * gπ M z = gπ M c)]
    congr 1
    refine Finset.filter_congr fun v _ => ?_
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    simp
  have e3 : Fintype.card (UH M) = (Vrep M).card := by
    have := card_Vrep_filter (M := M) (fun _ => True)
    simp only [Finset.filter_true_of_mem, implies_true] at this
    rw [this, Finset.card_univ]
  rw [← e1, key]
  show ((Finset.univ.filter (fun h : UH M => h • gπ M z = gπ M c)).card : ℝ)
    / Fintype.card (UH M) = _
  rw [e2, e3]

end Uplus

/-! ## Congruences modulo `M` in `𝒪_p` -/

section Congruence

variable {p : ℕ} [hp : Fact p.Prime] {M : ℕ}

/-- `x ≡ y (mod M𝒪_p)`. -/
def cg (p : ℕ) [Fact p.Prime] (M : ℕ) (x y : Op p) : Prop := ∃ t : Op p, x - y = M • t

theorem mem_Cp_iff {x : Op p} {c : GaussianInt} : x ∈ Cp p M c ↔ cg p M x (loc p c) := Iff.rfl

theorem cg_iff {x y : Op p} : cg p M x y ↔
    ((M : ℤ_[p]) ∣ x.1 - y.1 ∧ (M : ℤ_[p]) ∣ x.2 - y.2) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨⟨t.1, ?_⟩, ⟨t.2, ?_⟩⟩
    · have := congrArg Prod.fst ht
      simpa using this
    · have := congrArg Prod.snd ht
      simpa using this
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨(a, b), Prod.ext ?_ ?_⟩
    · simpa using ha
    · simpa using hb

theorem cg_refl (x : Op p) : cg p M x x := ⟨0, by simp⟩

theorem cg_symm {x y : Op p} (h : cg p M x y) : cg p M y x := by
  obtain ⟨t, ht⟩ := h
  exact ⟨-t, by rw [smul_neg, ← ht]; abel⟩

theorem cg_trans {x y z : Op p} (h : cg p M x y) (h' : cg p M y z) : cg p M x z := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', ht'⟩ := h'
  exact ⟨t + t', by rw [smul_add, ← ht, ← ht']; abel⟩

theorem cg_gm {x x' y y' : Op p} (h : cg p M x x') (h' : cg p M y y') :
    cg p M (gm x y) (gm x' y') := by
  rw [cg_iff] at h h' ⊢
  obtain ⟨⟨s1, hs1⟩, ⟨s2, hs2⟩⟩ := h
  obtain ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩ := h'
  refine ⟨⟨y.1 * s1 + x'.1 * r1 - y.2 * s2 - x'.2 * r2, ?_⟩,
    ⟨y.2 * s1 + x'.1 * r2 + y.1 * s2 + x'.2 * r1, ?_⟩⟩
  · simp only [gm]
    linear_combination y.1 * hs1 + x'.1 * hr1 - y.2 * hs2 - x'.2 * hr2
  · simp only [gm]
    linear_combination y.2 * hs1 + x'.1 * hr2 + y.1 * hs2 + x'.2 * hr1

theorem cg_conj {x y : Op p} (h : cg p M x y) : cg p M (conjP x) (conjP y) := by
  rw [cg_iff] at h ⊢
  obtain ⟨h1, ⟨s2, hs2⟩⟩ := h
  refine ⟨h1, ⟨-s2, ?_⟩⟩
  simp only [conjP]
  linear_combination -hs2

theorem cg_Np {x y : Op p} (h : cg p M x y) : (M : ℤ_[p]) ∣ Np x - Np y := by
  rw [cg_iff] at h
  obtain ⟨⟨s1, hs1⟩, ⟨s2, hs2⟩⟩ := h
  refine ⟨s1 * (x.1 + y.1) + s2 * (x.2 + y.2), ?_⟩
  simp only [Np]
  linear_combination (x.1 + y.1) * hs1 + (x.2 + y.2) * hs2

theorem loc_one : loc p 1 = (1, 0) := by
  refine Prod.ext ?_ ?_ <;> simp [loc]

/-- Local congruences at the primes dividing `M` give a congruence in `ℤ[i]`. -/
theorem dvd_of_local (hM : 1 ≤ M) {x y : GaussianInt}
    (h : ∀ q ∈ primesDvd M hM, cg q M (loc q x) (loc q y)) : (M : GaussianInt) ∣ x - y := by
  have key : ∀ (a b : ℤ), (∀ q ∈ primesDvd M hM,
      ((M : ℕ) : ℤ_[(q : ℕ)]) ∣ ((a : ℤ) : ℤ_[(q : ℕ)]) - ((b : ℤ) : ℤ_[(q : ℕ)])) →
      (M : ℤ) ∣ a - b := by
    intro a b hab
    refine int_dvd_of_padic_dvd fun q => ?_
    by_cases hq : (q : ℕ) ∣ M
    · have := hab q ((mem_primesDvd hM q).mpr hq)
      push_cast
      exact this
    · have hu : IsUnit ((M : ℕ) : ℤ_[(q : ℕ)]) := by
        rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
        exact (Nat.Prime.coprime_iff_not_dvd q.2).2 hq
      exact hu.dvd
  have h1 := key x.re y.re (fun q hq => (cg_iff.mp (h q hq)).1)
  have h2 := key x.im y.im (fun q hq => (cg_iff.mp (h q hq)).2)
  have : (((M : ℤ) : ℤ) : GaussianInt) ∣ x - y := by
    rw [Zsqrtd.intCast_dvd]
    exact ⟨by simpa using h1, by simpa using h2⟩
  simpa using this

theorem isUnit_iff_not_dvd (x : ℤ_[p]) : IsUnit x ↔ ¬ (p : ℤ_[p]) ∣ x := by
  rw [PadicInt.isUnit_iff, ← PadicInt.norm_lt_one_iff_dvd, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm (PadicInt.norm_le_one x) h⟩

theorem isUnit_norm_of_isCoprime {w : GaussianInt} (hw : IsCoprime w (M : GaussianInt))
    (hpM : p ∣ M) : IsUnit (((w.norm : ℤ)) : ℤ_[p]) := by
  obtain ⟨a, b, hab⟩ := hw
  have h1 : a.norm * w.norm = (1 - b * (M : GaussianInt)).norm := by
    rw [← Zsqrtd.norm_mul]; congr 1; linear_combination hab
  have h2 : (1 - b * (M : GaussianInt)).norm
      = 1 + (M : ℤ) * (-2 * b.re + M * (b.re ^ 2 + b.im ^ 2)) := by
    rw [gint_norm]; simp; ring
  rw [isUnit_iff_not_dvd]
  intro hd
  have hd' : (p : ℤ) ∣ w.norm := by
    have := (padic_pow_dvd_int (p := p) 1 w.norm).mp (by simpa using hd)
    simpa using this
  have h4 : (p : ℤ) ∣ a.norm * w.norm := Dvd.dvd.mul_left hd' _
  rw [h1, h2] at h4
  have h5 : (p : ℤ) ∣ (M : ℤ) * (-2 * b.re + M * (b.re ^ 2 + b.im ^ 2)) :=
    Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hpM) _
  have h3 : (p : ℤ) ∣ 1 := (dvd_add_left h5).mp h4
  have h6 := Int.eq_one_of_dvd_one (by positivity) h3
  have := hp.out.one_lt
  omega

end Congruence

/-- Multiplication by `v ∈ U_M⁺` is multiplication by an element of `𝒪_p¹` modulo `M`. -/
theorem orbitInvariant : OrbitInvariant := by
  intro M hM v hv p hp
  have hpM : (p : ℕ) ∣ M := (mem_primesDvd hM p).mp hp
  obtain ⟨w, ε, hw, hε, s, hs⟩ := hv
  have hν := isUnit_norm_of_isCoprime (p := (p : ℕ)) hw hpM
  obtain ⟨r, hr⟩ := hν.exists_left_inv
  set E : GaussianInt := ε * star w * star w with hEdef
  set S : GaussianInt := s * star w with hSdef
  have hE : v * (w.norm : GaussianInt) - E = (M : GaussianInt) * S := by
    rw [Zsqrtd.norm_eq_mul_conj]; linear_combination (star w) * hs
  have hre := congrArg Zsqrtd.re hE
  have him := congrArg Zsqrtd.im hE
  simp at hre him
  have hre' : ((v.re : ℤ) : ℤ_[(p : ℕ)]) * ((w.norm : ℤ) : ℤ_[(p : ℕ)]) - ((E.re : ℤ) : ℤ_[(p : ℕ)])
      = (M : ℤ_[(p : ℕ)]) * ((S.re : ℤ) : ℤ_[(p : ℕ)]) := by
    exact_mod_cast congrArg (Int.cast (R := ℤ_[(p : ℕ)])) hre
  have him' : ((v.im : ℤ) : ℤ_[(p : ℕ)]) * ((w.norm : ℤ) : ℤ_[(p : ℕ)]) - ((E.im : ℤ) : ℤ_[(p : ℕ)])
      = (M : ℤ_[(p : ℕ)]) * ((S.im : ℤ) : ℤ_[(p : ℕ)]) := by
    exact_mod_cast congrArg (Int.cast (R := ℤ_[(p : ℕ)])) him
  have hEn : E.norm = w.norm * w.norm := by
    rw [hEdef, Zsqrtd.norm_mul, Zsqrtd.norm_mul, Zsqrtd.norm_conj, norm_of_isUnit hε, one_mul]
  have hEn' : ((E.re : ℤ) : ℤ_[(p : ℕ)]) ^ 2 + ((E.im : ℤ) : ℤ_[(p : ℕ)]) ^ 2
      = ((w.norm : ℤ) : ℤ_[(p : ℕ)]) * ((w.norm : ℤ) : ℤ_[(p : ℕ)]) := by
    have := gint_norm E
    rw [hEn] at this
    exact_mod_cast congrArg (Int.cast (R := ℤ_[(p : ℕ)])) this.symm
  refine ⟨(r * ((E.re : ℤ) : ℤ_[(p : ℕ)]), r * ((E.im : ℤ) : ℤ_[(p : ℕ)])), ?_, ?_⟩
  · simp only [Np]
    linear_combination r ^ 2 * hEn' + (r * ((w.norm : ℤ) : ℤ_[(p : ℕ)]) + 1) * hr
  · intro c x hx
    have hcg : cg p M ((r * ((E.re : ℤ) : ℤ_[(p : ℕ)]), r * ((E.im : ℤ) : ℤ_[(p : ℕ)])) : Op p)
        (loc p v) := by
      rw [cg_iff]
      refine ⟨⟨-(r * S.re), ?_⟩, ⟨-(r * S.im), ?_⟩⟩
      · simp only [loc]
        linear_combination (-r) * hre' + ((v.re : ℤ) : ℤ_[(p : ℕ)]) * hr
      · simp only [loc]
        linear_combination (-r) * him' + ((v.im : ℤ) : ℤ_[(p : ℕ)]) * hr
    have := cg_gm hcg (mem_Cp_iff.mp hx)
    rw [mem_Cp_iff, loc_mul]
    exact this

/-! ## Hilbert's Theorem 90 in `𝒪_p` (Lemma `ds:lem:units`) -/

section Hilbert90

variable {p : ℕ} [hp : Fact p.Prime]

/-- `p` odd: a norm one element is `ω̄/ω` for a unit `ω`. -/
theorem h90_odd (hp2 : p ≠ 2) {u : Op p} (hu : Np u = 1) :
    ∃ ω : Op p, IsUnit (Np ω) ∧ gm u ω = conjP ω := by
  have hu' : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
  have h4 : IsUnit ((2 + 2 * u.1) + (2 - 2 * u.1) : ℤ_[p]) := by
    have : ((2 + 2 * u.1) + (2 - 2 * u.1) : ℤ_[p]) = ((4 : ℕ) : ℤ_[p]) := by push_cast; ring
    rw [this, PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    refine (Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h => ?_
    have h' : p ∣ 2 ^ 2 := by norm_num; exact h
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (hp.out.dvd_of_dvd_pow h')
    exact hp2 this
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h4 with h | h
  · refine ⟨(1 + u.1, -u.2), ?_, ?_⟩
    · have : Np ((1 + u.1, -u.2) : Op p) = 2 + 2 * u.1 := by
        simp only [Np]; linear_combination hu'
      rw [this]; exact h
    · refine Prod.ext ?_ ?_
      · simp only [gm, conjP]; linear_combination hu'
      · simp only [gm, conjP]; ring
  · refine ⟨(-u.2, 1 - u.1), ?_, ?_⟩
    · have : Np ((-u.2, 1 - u.1) : Op p) = 2 - 2 * u.1 := by
        simp only [Np]; linear_combination hu'
      rw [this]; exact h
    · refine Prod.ext ?_ ?_
      · simp only [gm, conjP]; ring
      · simp only [gm, conjP]; linear_combination -hu'

/-- Twisting by a unit `ε` of `ℤ[i]`. -/
theorem h90_twist {ε : GaussianInt} (hε : IsUnit ε) {u : Op p}
    (h : ∃ ω : Op p, IsUnit (Np ω) ∧ gm (gm (loc p (star ε)) u) ω = conjP ω) :
    ∃ ω : Op p, IsUnit (Np ω) ∧ gm u ω = gm (loc p ε) (conjP ω) := by
  obtain ⟨ω, hω, e⟩ := h
  refine ⟨ω, hω, ?_⟩
  have hεε : ε * star ε = 1 := by
    rw [← Zsqrtd.norm_eq_mul_conj, norm_of_isUnit hε]; simp
  rw [← e, gm_assoc, ← gm_assoc (loc p ε), ← loc_mul, hεε, loc_one, one_gm]

theorem h90_gen (hp2 : p ≠ 2) {ε : GaussianInt} (hε : IsUnit ε) {u : Op p} (hu : Np u = 1) :
    ∃ ω : Op p, IsUnit (Np ω) ∧ gm u ω = gm (loc p ε) (conjP ω) := by
  refine h90_twist hε (h90_odd hp2 ?_)
  rw [Np_gm, hu, Np_loc, Zsqrtd.norm_conj, norm_of_isUnit hε]; simp

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem isUnit_one_add_two (k : ℤ_[2]) : IsUnit (1 + 2 * k) := by
  rw [isUnit_iff_not_dvd]
  rintro ⟨d, hd⟩
  have h2 : ((2 : ℕ) : ℤ_[2]) ∣ 1 := ⟨d - k, by push_cast at hd ⊢; linear_combination hd⟩
  exact PadicInt.p_nonunit (isUnit_of_dvd_one h2)

/-- `p = 2`, `t ≡ 1 (mod 4)`. -/
theorem h90_two_aux {t : Op 2} (ht : Np t = 1) {α β : ℤ_[2]} (h1 : t.1 = 1 + 4 * α)
    (h2 : t.2 = 4 * β) : ∃ ω : Op 2, IsUnit (Np ω) ∧ gm t ω = conjP ω := by
  have hrel : α + 2 * α ^ 2 + 2 * β ^ 2 = 0 := by
    have h := ht
    unfold Np at h
    rw [h1, h2] at h
    have h8 : (8 : ℤ_[2]) * (α + 2 * α ^ 2 + 2 * β ^ 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h8 with h0 | h0
    · exfalso
      have : ((8 : ℕ) : ℤ_[2]) = 0 := by exact_mod_cast h0
      have := Nat.cast_eq_zero.mp this
      omega
    · exact h0
  refine ⟨(1 + 2 * α, -(2 * β)), ?_, ?_⟩
  · have : Np ((1 + 2 * α, -(2 * β)) : Op 2) = 1 + 2 * (2 * α + 2 * α ^ 2 + 2 * β ^ 2) := by
      simp only [Np]; ring
    rw [this]; exact isUnit_one_add_two _
  · refine Prod.ext ?_ ?_
    · simp only [gm, conjP]; rw [h1, h2]; linear_combination 4 * hrel
    · simp only [gm, conjP]; rw [h1, h2]; ring

theorem mod8 : ∀ A B : ZMod (2 ^ 3), A ^ 2 + B ^ 2 = 1 →
    ((A = 1 ∨ A = 5) ∧ (B = 0 ∨ B = 4)) ∨ ((-A = 1 ∨ -A = 5) ∧ (-B = 0 ∨ -B = 4)) ∨
    ((B = 1 ∨ B = 5) ∧ (-A = 0 ∨ -A = 4)) ∨ ((-B = 1 ∨ -B = 5) ∧ (A = 0 ∨ A = 4)) := by
  decide

theorem lift_sub (x : ℤ_[2]) (k : ℕ) (h : PadicInt.toZModPow 3 x = (k : ZMod (2 ^ 3))) :
    ∃ d : ℤ_[2], x = k + 8 * d := by
  have h0 : x - (k : ℤ_[2]) ∈ RingHom.ker (PadicInt.toZModPow (p := 2) 3) := by
    rw [RingHom.mem_ker, map_sub, h, map_natCast, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h0
  obtain ⟨d, hd⟩ := h0
  refine ⟨d, ?_⟩
  push_cast at hd
  linear_combination hd

theorem lift15 (x : ℤ_[2]) (h : PadicInt.toZModPow 3 x = 1 ∨ PadicInt.toZModPow 3 x = 5) :
    ∃ α : ℤ_[2], x = 1 + 4 * α := by
  rcases h with h | h
  · obtain ⟨d, hd⟩ := lift_sub x 1 (by rw [h]; rfl)
    exact ⟨2 * d, by rw [hd]; push_cast; ring⟩
  · obtain ⟨d, hd⟩ := lift_sub x 5 (by rw [h]; rfl)
    exact ⟨1 + 2 * d, by rw [hd]; push_cast; ring⟩

theorem lift04 (x : ℤ_[2]) (h : PadicInt.toZModPow 3 x = 0 ∨ PadicInt.toZModPow 3 x = 4) :
    ∃ β : ℤ_[2], x = 4 * β := by
  rcases h with h | h
  · obtain ⟨d, hd⟩ := lift_sub x 0 (by rw [h]; rfl)
    exact ⟨2 * d, by rw [hd]; push_cast; ring⟩
  · obtain ⟨d, hd⟩ := lift_sub x 4 (by rw [h]; rfl)
    exact ⟨1 + 2 * d, by rw [hd]; push_cast; ring⟩

/-- `p = 2`: a norm one element is `ε ω̄/ω` for a unit `ω` and a unit `ε` of `ℤ[i]`. -/
theorem h90_two {u : Op 2} (hu : Np u = 1) :
    ∃ ε : GaussianInt, IsUnit ε ∧ ∃ ω : Op 2, IsUnit (Np ω) ∧ gm u ω = gm (loc 2 ε) (conjP ω) := by
  have hu' : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
  have hAB : (PadicInt.toZModPow 3 u.1) ^ 2 + (PadicInt.toZModPow 3 u.2) ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, hu', map_one]
  have key : ∀ (ε : GaussianInt), IsUnit ε → ∀ t : Op 2, t = gm (loc 2 (star ε)) u →
      (PadicInt.toZModPow 3 t.1 = 1 ∨ PadicInt.toZModPow 3 t.1 = 5) →
      (PadicInt.toZModPow 3 t.2 = 0 ∨ PadicInt.toZModPow 3 t.2 = 4) →
      ∃ ε : GaussianInt, IsUnit ε ∧ ∃ ω : Op 2, IsUnit (Np ω) ∧
        gm u ω = gm (loc 2 ε) (conjP ω) := by
    intro ε hε t ht h1 h2
    obtain ⟨α, hα⟩ := lift15 _ h1
    obtain ⟨β, hβ⟩ := lift04 _ h2
    have hNt : Np t = 1 := by
      rw [ht, Np_gm, hu, Np_loc, Zsqrtd.norm_conj, norm_of_isUnit hε]; simp
    refine ⟨ε, hε, h90_twist hε ?_⟩
    rw [← ht]
    exact h90_two_aux hNt hα hβ
  rcases mod8 _ _ hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine key 1 isUnit_one u ?_ h1 h2
    rw [star_one, loc_one, one_gm]
  · refine key (-1) isUnit_one.neg (-u.1, -u.2) ?_ ?_ ?_
    · refine Prod.ext ?_ ?_ <;> simp [gm, loc]
    · simpa using h1
    · simpa using h2
  · have hi : IsUnit (⟨0, 1⟩ : GaussianInt) :=
      IsUnit.of_mul_eq_one ⟨0, -1⟩ (by ext <;> simp)
    refine key ⟨0, 1⟩ hi (u.2, -u.1) ?_ h1 ?_
    · refine Prod.ext ?_ ?_ <;> simp [gm, loc]
    · simpa using h2
  · have hi : IsUnit (⟨0, -1⟩ : GaussianInt) :=
      IsUnit.of_mul_eq_one ⟨0, 1⟩ (by ext <;> simp)
    refine key ⟨0, -1⟩ hi (-u.2, u.1) ?_ ?_ h2
    · refine Prod.ext ?_ ?_ <;> simp [gm, loc]
    · simpa using h1

theorem h90_two' (hp2 : p = 2) {u : Op p} (hu : Np u = 1) :
    ∃ ε : GaussianInt, IsUnit ε ∧ ∃ ω : Op p, IsUnit (Np ω) ∧ gm u ω = gm (loc p ε) (conjP ω) := by
  subst hp2
  exact h90_two hu

end Hilbert90

/-! ## Lemma `ds:lem:units`: transitivity -/

theorem orbitTransitive : OrbitTransitive := by
  intro M hM z c h
  set I := primesDvd M hM with hI
  choose! U hU using h
  -- a common unit `ε` and local Hilbert 90 solutions
  obtain ⟨ε, hε, hloc⟩ : ∃ ε : GaussianInt, IsUnit ε ∧ ∀ q ∈ I, ∃ ω : Op (q : ℕ),
      IsUnit (Np ω) ∧ gm (U q) ω = gm (loc q ε) (conjP ω) := by
    by_cases h2 : ∃ q ∈ I, (q : ℕ) = 2
    · obtain ⟨q₂, hq₂, e2⟩ := h2
      obtain ⟨ε, hε, ω₂, hω₂⟩ := h90_two' e2 (hU q₂ hq₂).1
      refine ⟨ε, hε, fun q hq => ?_⟩
      by_cases hq2 : (q : ℕ) = 2
      · have : q = q₂ := Nat.Primes.coe_nat_injective (hq2.trans e2.symm)
        subst this
        exact ⟨ω₂, hω₂⟩
      · exact h90_gen hq2 hε (hU q hq).1
    · exact ⟨1, isUnit_one, fun q hq => h90_gen (fun e => h2 ⟨q, hq, e⟩) isUnit_one (hU q hq).1⟩
  choose! Ω hΩ using hloc
  obtain ⟨a, b, -, -, hab⟩ := exists_dg_sub_mem hM Ω
  obtain ⟨a', b', -, -, hab'⟩ := exists_dg_sub_mem hM U
  set w : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩ with hw
  set v : GaussianInt := ⟨(a' : ℤ), (b' : ℤ)⟩ with hv
  have hΩw : ∀ q : Nat.Primes, cg q M (Ω q) (loc q w) := by
    obtain ⟨t, ht⟩ := hab
    exact fun q => ⟨t q, (congrFun ht q).symm⟩
  have hUv : ∀ q : Nat.Primes, cg q M (U q) (loc q v) := by
    obtain ⟨t, ht⟩ := hab'
    exact fun q => ⟨t q, (congrFun ht q).symm⟩
  -- `w` is prime to `M`
  have hgcd : Int.gcd w.norm (M : ℤ) = 1 := by
    by_contra hne
    obtain ⟨k, hk, hkd⟩ := Nat.exists_prime_and_dvd hne
    have hkd' : (k : ℤ) ∣ (Int.gcd w.norm (M : ℤ) : ℤ) := Int.natCast_dvd_natCast.mpr hkd
    have hkN : (k : ℤ) ∣ w.norm := hkd'.trans (Int.gcd_dvd_left ..)
    have hkM : (k : ℤ) ∣ (M : ℤ) := hkd'.trans (Int.gcd_dvd_right ..)
    have hkM' : k ∣ M := Int.natCast_dvd_natCast.mp hkM
    obtain ⟨q, rfl⟩ : ∃ q : Nat.Primes, (q : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
    have hq : q ∈ I := (mem_primesDvd hM q).mpr hkM'
    have h1 : (((q : ℕ) : ℕ) : ℤ_[(q : ℕ)]) ∣ ((w.norm : ℤ) : ℤ_[(q : ℕ)]) := by
      obtain ⟨d, hd⟩ := hkN
      exact ⟨(d : ℤ_[(q : ℕ)]), by rw [hd]; push_cast; rfl⟩
    have h2 : (((q : ℕ) : ℕ) : ℤ_[(q : ℕ)]) ∣ ((M : ℕ) : ℤ_[(q : ℕ)]) := by
      obtain ⟨d, hd⟩ := hkM'
      exact ⟨(d : ℤ_[(q : ℕ)]), by rw [hd]; push_cast; rfl⟩
    have h3 := cg_Np (hΩw q)
    rw [Np_loc] at h3
    have h4 : (((q : ℕ) : ℕ) : ℤ_[(q : ℕ)]) ∣ Np (Ω q) := by
      have := dvd_add (h2.trans h3) h1
      simpa using this
    exact (isUnit_iff_not_dvd _).mp (hΩ q hq).1 h4
  have hwM : IsCoprime w (M : GaussianInt) := by
    obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
    refine ⟨(x : GaussianInt) * star w, (y : GaussianInt), ?_⟩
    have hn : (w.norm : GaussianInt) = w * star w := Zsqrtd.norm_eq_mul_conj w
    have hc : ((x * w.norm + y * (M : ℤ) : ℤ) : GaussianInt) = 1 := by rw [hxy]; simp
    push_cast at hc
    rw [hn] at hc
    linear_combination hc
  have hvw : (M : GaussianInt) ∣ v * w - ε * star w := by
    refine dvd_of_local hM fun q hq => ?_
    rw [loc_mul, loc_mul, loc_star]
    refine cg_trans (cg_gm (cg_symm (hUv q)) (cg_symm (hΩw q))) ?_
    rw [(hΩ q hq).2]
    exact cg_gm (cg_refl _) (cg_conj (hΩw q))
  have hvz : (M : GaussianInt) ∣ v * z - c := by
    refine dvd_of_local hM fun q hq => ?_
    rw [loc_mul]
    exact cg_trans (cg_gm (cg_symm (hUv q)) (cg_refl _)) (hU q hq).2
  exact ⟨v, ⟨w, ε, hwM, hε, hvw⟩, hvz⟩

/-! ## Assembly -/

theorem orbitCoset : OrbitCoset := orbitCoset_of orbitInvariant orbitTransitive

theorem fibreHaarCoset : FibreHaarCoset := fibreHaarCoset_of orbitAverage orbitCoset

/-- **Step 6** (`ds:lem:units`, `ds:eq:haar`): the hypothesis `FibreHaarIdentity` of
`PropFProof.lean` holds. -/
theorem fibreHaarIdentity : FibreHaarIdentity := fibreHaarIdentity_of_coset fibreHaarCoset

/-- **Steps 1, 2, 5, 6**: the hypothesis `FibreFourier` of `PropFProof.lean` holds. -/
theorem fibreFourier : FibreFourier := fibreFourier_of fibreFiniteLevel fibreHaarIdentity

/-- Proposition `ds:prop:F` from the three classical inputs alone. -/
theorem propositionF_of_classical_inputs (hHecke : HeckeEquidistribution)
    (hPIT : GaussPrimeIdealTheorem) (hHR : HalberstamRichertLemma) : PropositionF :=
  propositionF_of hHecke hPIT hHR fibreFourier

end

end ArithmeticRigidity.PartII.PropFHaar

#print axioms ArithmeticRigidity.PartII.PropFHaar.fibreHaarIdentity
#print axioms ArithmeticRigidity.PartII.PropFHaar.fibreFourier
#print axioms ArithmeticRigidity.PartII.PropFHaar.propositionF_of_classical_inputs
