import Mathlib
import ArithmeticRigidity.PartIII.UnitIndexCM

/-!
# The three quartic cyclotomic fields: `ℚ(ζ₈)`, `ℚ(ζ₅)`, `ℚ(ζ₁₂)`

The hypothesis `QuarticCyclotomicResidue` of `GapCM.lean` (`√d_F / ρ_F ≥ 3.5` for the real
quadratic subfield `F` of a quartic CM field with `w ≥ 8`).
-/

open NumberField NumberField.Units NumberField.InfinitePlace

namespace ArithmeticRigidity
namespace PartIII

attribute [local instance] numberField_K numberField_F

/-! ## The regulator of a field of unit rank one is at most `|log |u||` -/

open scoped Classical in
theorem regulator_le_abs_log (L : Type*) [Field L] [NumberField L] (hr : rank L = 1)
    (w w' : InfinitePlace L) (hw : w ≠ w') (hreal : IsReal w) (u : (𝓞 L)ˣ)
    (hu : w ((u : 𝓞 L) : L) ≠ 1) :
    regulator L ≤ |Real.log (w ((u : 𝓞 L) : L))| := by
  have hcard : Fintype.card {v : InfinitePlace L // v ≠ w'} = 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    unfold rank at hr
    have : 0 < Fintype.card (InfinitePlace L) := Fintype.card_pos
    omega
  have e : {v : InfinitePlace L // v ≠ w'} ≃ Fin (rank L) :=
    Fintype.equivOfCardEq (by rw [hcard, Fintype.card_fin, hr])
  obtain ⟨x0, hx0⟩ := Fintype.card_eq_one_iff.1 hcard
  have : Unique {v : InfinitePlace L // v ≠ w'} := ⟨⟨x0⟩, hx0⟩
  have hdef : (default : {v : InfinitePlace L // v ≠ w'}) = ⟨w, hw⟩ := Subsingleton.elim _ _
  have h1 := regOfFamily_eq_det (fun _ : Fin (rank L) => u) w' e
  rw [Matrix.det_unique, Matrix.of_apply, hdef] at h1
  simp only [mult, hreal, ite_true, Nat.cast_one, one_mul] at h1
  have hlog : Real.log (w ((u : 𝓞 L) : L)) ≠ 0 := by
    have hpos : 0 < w ((u : 𝓞 L) : L) := by
      rw [InfinitePlace.pos_iff]
      exact RingOfIntegers.coe_ne_zero_iff.2 (Units.ne_zero _)
    intro h0
    exact hu (Real.eq_one_of_pos_of_log_eq_zero hpos h0)
  have hpos1 : 0 < regOfFamily (fun _ : Fin (rank L) => u) := by
    rw [h1]; exact abs_pos.2 hlog
  have h2 := regOfFamily_div_regulator (fun _ : Fin (rank L) => u)
  have hR := regulator_pos L
  have hidx : (1 : ℝ) ≤ regOfFamily (fun _ : Fin (rank L) => u) / regulator L := by
    rw [h2]
    have : (Subgroup.closure (Set.range fun _ : Fin (rank L) => u) ⊔ torsion L).index ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero] at h2
      have := div_pos hpos1 hR
      linarith
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  rw [le_div_iff₀ hR, one_mul] at hidx
  rw [← h1]; exact hidx

/-! ## Integers of `F` from complex numbers -/

/-- A real algebraic integer in `K`, as an integer of `F = K ∩ ℝ`. -/
noncomputable def intF (K : CField) (z : ℂ) (hz : z ∈ K.K) (hc : (starRingEnd ℂ) z = z)
    (hi : IsIntegral ℤ z) : 𝓞 K.F :=
  ⟨⟨z, ⟨hz, hc⟩⟩, (isIntegral_algebraMap_iff (R := ℤ) (A := K.F) (B := ℂ)
      (x := (⟨z, ⟨hz, hc⟩⟩ : K.F))).1 hi⟩

theorem intF_coe (K : CField) (z : ℂ) (hz : z ∈ K.K) (hc : (starRingEnd ℂ) z = z)
    (hi : IsIntegral ℤ z) : (((intF K z hz hc hi : 𝓞 K.F) : K.F) : ℂ) = z := rfl

/-- The regulator of the real quadratic field `F` is at most `log C` if there is a unit `a` of
`F` with `|a| ≠ 1`, `|a| ≤ C`, `|a⁻¹| ≤ C`. -/
theorem regulatorF_le (K : CField) (hK : IsCM K) (hdeg : degF K = 2) (a b : ℂ)
    (ha : a ∈ K.K) (hb : b ∈ K.K) (hac : (starRingEnd ℂ) a = a) (hbc : (starRingEnd ℂ) b = b)
    (hai : IsIntegral ℤ a) (hbi : IsIntegral ℤ b) (hab : a * b = 1) (C : ℝ)
    (haC : ‖a‖ ≤ C) (hbC : ‖b‖ ≤ C) (hne : ‖a‖ ≠ 1) :
    regulator K.F ≤ Real.log C := by
  have hreal := isTotallyReal_F K hK
  have hrk : rank K.F = 1 := by
    have h3 := card_eq_nrRealPlaces_add_nrComplexPlaces K.F
    have h4 : nrComplexPlaces K.F = 0 := hK.2
    rw [nrRealPlaces_F K hK, h4, add_zero, hdeg] at h3
    unfold rank
    omega
  have hcard : 1 < Fintype.card (InfinitePlace K.F) := by
    have h3 := card_eq_nrRealPlaces_add_nrComplexPlaces K.F
    have h4 : nrComplexPlaces K.F = 0 := hK.2
    rw [nrRealPlaces_F K hK, h4, add_zero, hdeg] at h3
    omega
  set w : InfinitePlace K.F := InfinitePlace.mk (algebraMap K.F ℂ) with hw
  obtain ⟨w', hw'⟩ := Fintype.exists_ne_of_one_lt_card hcard w
  let u : (𝓞 K.F)ˣ := ⟨intF K a ha hac hai, intF K b hb hbc hbi, by
    apply RingOfIntegers.ext; apply Subtype.ext; exact hab, by
    apply RingOfIntegers.ext; apply Subtype.ext
    show b * a = 1
    rw [mul_comm]; exact hab⟩
  have hwu : w (((u : 𝓞 K.F) : K.F)) = ‖a‖ := rfl
  have h1 := regulator_le_abs_log K.F hrk w w' hw'.symm (IsTotallyReal.isReal w) u
    (by rw [hwu]; exact hne)
  rw [hwu] at h1
  refine h1.trans ?_
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 (left_ne_zero_of_mul_eq_one hab)
  have hbpos : 0 < ‖b‖ := norm_pos_iff.2 (right_ne_zero_of_mul_eq_one hab)
  have hnab : ‖a‖ * ‖b‖ = 1 := by rw [← norm_mul, hab, norm_one]
  have hCpos : 0 < C := hapos.trans_le haC
  rw [abs_le]
  constructor
  · have : Real.log ‖a‖ = - Real.log ‖b‖ := by
      have := Real.log_mul hapos.ne' hbpos.ne'
      rw [hnab, Real.log_one] at this
      linarith
    rw [this]
    have := Real.log_le_log hbpos hbC
    linarith
  · exact Real.log_le_log hapos haC

/-! ## From the discriminant and a unit to `√d_F / ρ_F` -/

/-- A real quadratic field of discriminant `< 16` has class number one (Minkowski). -/
theorem classNumberF_eq_one (K : CField) (hK : IsCM K) (hdeg : degF K = 2)
    (hD : absDiscrF K < 16) : classNumber K.F = 1 := by
  rw [classNumber_eq_one_iff]
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  have h4 : nrComplexPlaces K.F = 0 := hK.2
  have h2 : Module.finrank ℚ K.F = 2 := hdeg
  rw [h4, h2]
  have : ((|discr K.F| : ℤ) : ℝ) = absDiscrF K := by
    unfold absDiscrF; push_cast; rfl
  rw [this]
  norm_num [Nat.factorial]
  linarith

theorem psi_ge_of (K : CField) (hK : IsCM K) (hdeg : degF K = 2) (hD : absDiscrF K < 16)
    (L : ℝ) (hR : regulator K.F ≤ L) (h7 : 7 * L ≤ absDiscrF K) :
    3.5 ≤ Real.sqrt (absDiscrF K) / residueF K := by
  have hd := absDiscrF_pos K
  have hRpos := regulator_pos K.F
  have hsq : Real.sqrt (absDiscrF K) * Real.sqrt (absDiscrF K) = absDiscrF K :=
    Real.mul_self_sqrt hd.le
  have hs : 0 < Real.sqrt (absDiscrF K) := Real.sqrt_pos.2 hd
  rw [residueF_eq K hK, classNumberF_eq_one K hK hdeg hD, hdeg]
  have : Real.sqrt (absDiscrF K) / (2 ^ 2 * regulator K.F * ((1 : ℕ) : ℝ) /
      (2 * Real.sqrt (absDiscrF K))) = absDiscrF K / (2 * regulator K.F) := by
    generalize Real.sqrt (absDiscrF K) = s at *
    rw [← hsq]
    field_simp
    ring
  rw [this, le_div_iff₀ (by positivity)]
  nlinarith

/-! ## The discriminant of `ℚ(√2)`, `ℚ(√3)`, `ℚ(√5)` -/

/-- A positive fundamental discriminant of the form `b² d`, `b ∈ ℚ`, `d ∈ {2, 3, 5}`. -/
theorem fund_of_sq_mul (D : ℤ) (hf : Int.IsFundamentalDiscr D) (hpos : 0 < D) (b : ℚ) (d : ℕ)
    (hd : d = 2 ∨ d = 3 ∨ d = 5) (h : (D : ℚ) = b ^ 2 * d) :
    (d = 2 → D = 8) ∧ (d = 3 → D = 12) ∧ (d = 5 → D = 5) := by
  obtain ⟨hmod, h4, hodd⟩ := hf
  -- clear denominators
  have hden : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_ne_zero
  have hb : b = (b.num : ℚ) / b.den := (Rat.num_div_den b).symm
  have hZ : D * (b.den : ℤ) ^ 2 = b.num ^ 2 * d := by
    have : (D : ℚ) * (b.den : ℚ) ^ 2 = (b.num : ℚ) ^ 2 * d := by
      rw [h]; nth_rewrite 1 [hb]; field_simp
    exact_mod_cast this
  have hcop : IsCoprime ((b.den : ℤ) ^ 2) (b.num ^ 2) := by
    apply IsCoprime.pow
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact b.reduced
  have hdvd : ((b.den : ℤ) ^ 2) ∣ (d : ℤ) := by
    have : ((b.den : ℤ) ^ 2) ∣ b.num ^ 2 * d := ⟨D, by rw [← hZ]; ring⟩
    exact hcop.dvd_of_dvd_mul_left this
  have hden1 : b.den = 1 := by
    have hdpos : (0 : ℤ) < d := by rcases hd with h | h | h <;> rw [h] <;> norm_num
    have hle := Int.le_of_dvd hdpos hdvd
    have hd5 : (d : ℤ) ≤ 5 := by rcases hd with h | h | h <;> rw [h] <;> norm_num
    have hpos' := b.den_pos
    have h3 : b.den < 3 := by
      by_contra hc
      have : (3 : ℤ) ≤ b.den := by exact_mod_cast not_lt.1 hc
      nlinarith
    interval_cases hbd : b.den
    · rfl
    · exfalso
      rcases hd with h | h | h <;> rw [h] at hdvd <;> norm_num at hdvd
  rw [hden1] at hZ
  simp only [Nat.cast_one, one_pow, mul_one] at hZ
  -- D = n^2 d
  set N := b.num.natAbs with hN
  have hn2 : b.num ^ 2 = (N : ℤ) ^ 2 := by rw [hN, Int.natCast_natAbs, sq_abs]
  rw [hn2] at hZ
  have hN0 : N ≠ 0 := by
    intro h0; rw [h0] at hZ; simp at hZ; omega
  have hN12 : N = 1 ∨ N = 2 := by
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd N with ⟨k, hk⟩ | ⟨p, hp, hpd, hpo⟩
    · rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · interval_cases k
        · left; simpa using hk
        · right; simpa using hk
      · exfalso
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk2
        have : D = 4 * (4 * ((2 : ℤ) ^ j) ^ 2 * d) := by
          rw [hZ, hk]; push_cast; ring
        exact (h4 _ this).1 ⟨((2 : ℤ) ^ j) ^ 2 * d, by ring⟩
    · exfalso
      apply hodd p hp hpo
      obtain ⟨c, hc⟩ := hpd
      exact ⟨(c : ℤ) ^ 2 * d, by rw [hZ, hc]; push_cast; ring⟩
  rcases hN12 with h1 | h1 <;> rw [h1] at hZ <;> refine ⟨?_, ?_, ?_⟩ <;> intro hd' <;>
    rw [hd'] at hZ <;> norm_num at hZ
  · rw [hZ] at hmod; omega
  · rw [hZ] at hmod; omega
  · exact hZ
  · exact hZ
  · exact hZ
  · exfalso
    exact (h4 5 (by rw [hZ]; norm_num)).2 (by norm_num)

/-- The discriminant of the real quadratic field `F ∋ √d`, `d ∈ {2, 3, 5}`, is `8`, `12`, `5`. -/
theorem discrF_of_sqrt (K : CField) (hK : IsCM K) (hdeg : degF K = 2) (x : ℂ) (hx : x ∈ K.K)
    (hxc : (starRingEnd ℂ) x = x) (d : ℕ) (hd : d = 2 ∨ d = 3 ∨ d = 5) (hx2 : x ^ 2 = d) :
    (d = 2 → discr K.F = 8) ∧ (d = 3 → discr K.F = 12) ∧ (d = 5 → discr K.F = 5) := by
  have h2 : Module.finrank ℚ K.F = 2 := hdeg
  have : Algebra.IsQuadraticExtension ℚ K.F :=
    { toFree := Module.Free.of_divisionRing _ _
      finrank_eq_two' := h2 }
  have hfund := QuadraticField.isFundamentalDiscr_discr K.F
  have hnsq := QuadraticField.not_isSquare_discr K.F
  obtain ⟨y, hy⟩ := QuadraticField.exists_sq_eq_discr K.F
  have hyc : ((y : K.F) : ℂ) ^ 2 = ((discr K.F : ℤ) : ℂ) := by
    have := congrArg (fun t : K.F => (t : ℂ)) hy
    simpa using this
  have hpos : 0 < discr K.F := by
    have hsign := sign_discr K.F
    rw [show nrComplexPlaces K.F = 0 from hK.2, pow_zero] at hsign
    exact Int.sign_eq_one_iff_pos.1 hsign
  have hxrat : ∀ t : ℚ, x ≠ (t : ℂ) := by
    intro t ht
    rw [ht] at hx2
    have h3 : t ^ 2 = (d : ℚ) := by exact_mod_cast hx2
    have h4 : IsSquare ((d : ℕ) : ℚ) := ⟨t, by rw [← h3, sq]⟩
    rw [Rat.isSquare_natCast_iff] at h4
    obtain ⟨r, hr⟩ := h4
    have hr3 : r < 3 := by
      by_contra hc
      have : 3 ≤ r := not_lt.1 hc
      have : 9 ≤ r * r := Nat.mul_le_mul this this
      omega
    interval_cases r <;> omega
  set X : K.F := ⟨x, ⟨hx, hxc⟩⟩ with hX
  have hli : ¬ LinearIndependent ℚ ![(1 : K.F), X, y] := fun h => by
    have := h.fintype_card_le_finrank
    rw [h2] at this
    simp at this
  rw [Fintype.not_linearIndependent_iff] at hli
  obtain ⟨g, hg, hne⟩ := hli
  rw [Fin.sum_univ_three] at hg
  have hgc : (g 0 : ℂ) + (g 1 : ℂ) * x + (g 2 : ℂ) * ((y : K.F) : ℂ) = 0 := by
    have := congrArg (fun t : K.F => (t : ℂ)) hg
    simpa [Algebra.smul_def] using this
  have hg2 : g 2 ≠ 0 := by
    intro h0
    rw [h0] at hgc
    simp only [Rat.cast_zero, zero_mul, add_zero] at hgc
    by_cases h1 : g 1 = 0
    · rw [h1] at hgc
      simp only [Rat.cast_zero, zero_mul, add_zero] at hgc
      have h00 : g 0 = 0 := by exact_mod_cast hgc
      obtain ⟨i, hi⟩ := hne
      fin_cases i <;> simp_all
    · apply hxrat (-(g 0) / g 1)
      have h1c : (g 1 : ℂ) ≠ 0 := by exact_mod_cast h1
      push_cast
      field_simp
      linear_combination hgc
  have hg2c : (g 2 : ℂ) ≠ 0 := by exact_mod_cast hg2
  set a : ℚ := -(g 0) / g 2 with ha
  set b : ℚ := -(g 1) / g 2 with hb
  have hyab : ((y : K.F) : ℂ) = (a : ℂ) + (b : ℂ) * x := by
    rw [ha, hb]
    push_cast
    field_simp
    linear_combination hgc
  have hexp : ((discr K.F : ℤ) : ℂ) = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 * d + 2 * a * b * x := by
    rw [← hyc, hyab]
    linear_combination (b : ℂ) ^ 2 * hx2
  have hab : a = 0 ∨ b = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ha0, hb0⟩ := hcon
    apply hxrat (((discr K.F : ℤ) - a ^ 2 - b ^ 2 * d) / (2 * a * b))
    have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
    have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb0
    push_cast
    field_simp
    linear_combination -hexp
  rcases hab with ha0 | hb0
  · apply fund_of_sq_mul (discr K.F) hfund hpos b d hd
    rw [ha0] at hexp
    simp only [Rat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      mul_zero, zero_mul, add_zero] at hexp
    exact_mod_cast hexp
  · exfalso
    apply hnsq
    rw [hb0] at hexp
    simp only [Rat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      add_zero, mul_zero] at hexp
    have h3 : ((discr K.F : ℤ) : ℚ) = a ^ 2 := by exact_mod_cast hexp
    rw [← Rat.isSquare_intCast_iff]
    exact ⟨a, by rw [h3, sq]⟩

/-! ## The three fields -/

theorem psi_of_unit (K : CField) (hK : IsCM K) (hdeg : degF K = 2) (a b : ℝ)
    (ha : (a : ℂ) ∈ K.K) (hb : (b : ℂ) ∈ K.K) (hai : IsIntegral ℤ (a : ℂ))
    (hbi : IsIntegral ℤ (b : ℂ)) (hab : a * b = 1) (C : ℝ) (haC : |a| ≤ C) (hbC : |b| ≤ C)
    (hne : |a| ≠ 1) (hD16 : absDiscrF K < 16) (h7 : 7 * Real.log C ≤ absDiscrF K) :
    3.5 ≤ Real.sqrt (absDiscrF K) / residueF K := by
  refine psi_ge_of K hK hdeg hD16 (Real.log C) ?_ h7
  refine regulatorF_le K hK hdeg (a : ℂ) (b : ℂ) ha hb (Complex.conj_ofReal a)
    (Complex.conj_ofReal b) hai hbi (by exact_mod_cast hab) C ?_ ?_ ?_
  · rw [Complex.norm_real]; exact haC
  · rw [Complex.norm_real]; exact hbC
  · rw [Complex.norm_real]; exact hne

theorem absDiscrF_eq (K : CField) (n : ℤ) (hn : 0 ≤ n) (h : discr K.F = n) :
    absDiscrF K = n := by
  unfold absDiscrF
  rw [h]
  have : (0 : ℝ) ≤ n := by exact_mod_cast hn
  simpa using abs_of_nonneg this

theorem log_five_halves_lt : Real.log (5 / 2) < 0.95 := by
  have h1 : Real.log (5 / 2) = Real.log 2 + Real.log (5 / 4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
  rw [h1]; linarith

theorem log_four_lt : Real.log 4 < 1.4 := by
  have h1 : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 := Real.log_two_lt_d9
  rw [h1]; linarith

/-- `F ∋ √2`: `d_F = 8`, `h_F = 1`, `R_F ≤ log(5/2)` (the unit `1 + √2`). -/
theorem psi_sqrt_two (K : CField) (hK : IsCM K) (hdeg : degF K = 2) (r : ℝ)
    (hr : (r : ℂ) ∈ K.K) (hri : IsIntegral ℤ (r : ℂ)) (h : r ^ 2 = 2) :
    3.5 ≤ Real.sqrt (absDiscrF K) / residueF K := by
  have hD : absDiscrF K = 8 := by
    have := (discrF_of_sqrt K hK hdeg (r : ℂ) hr (Complex.conj_ofReal r) 2 (Or.inl rfl)
      (by exact_mod_cast h)).1 rfl
    simpa using absDiscrF_eq K 8 (by norm_num) this
  have h1 : (1 : ℂ) ∈ K.K := one_mem _
  have hr1 : -(3 / 2) ≤ r := by nlinarith
  have hr2 : r ≤ 3 / 2 := by nlinarith
  refine psi_of_unit K hK hdeg (1 + r) (r - 1) (by push_cast; exact add_mem h1 hr)
    (by push_cast; exact sub_mem hr h1) (by push_cast; exact isIntegral_one.add hri)
    (by push_cast; exact hri.sub isIntegral_one) (by linear_combination h) (5 / 2) ?_ ?_ ?_
    (by rw [hD]; norm_num) ?_
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · intro h1
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 h1 with h2 | h2
    · have : r = 0 := by linarith
      rw [this] at h; norm_num at h
    · have : r = -2 := by linarith
      rw [this] at h; norm_num at h
  · rw [hD]; have := log_five_halves_lt; linarith

/-- `F ∋ √3`: `d_F = 12`, `h_F = 1`, `R_F ≤ log 4` (the unit `2 + √3`). -/
theorem psi_sqrt_three (K : CField) (hK : IsCM K) (hdeg : degF K = 2) (r : ℝ)
    (hr : (r : ℂ) ∈ K.K) (hri : IsIntegral ℤ (r : ℂ)) (h : r ^ 2 = 3) :
    3.5 ≤ Real.sqrt (absDiscrF K) / residueF K := by
  have hD : absDiscrF K = 12 := by
    have := (discrF_of_sqrt K hK hdeg (r : ℂ) hr (Complex.conj_ofReal r) 3 (Or.inr (Or.inl rfl))
      (by exact_mod_cast h)).2.1 rfl
    simpa using absDiscrF_eq K 12 (by norm_num) this
  have h1 : (1 : ℂ) ∈ K.K := one_mem _
  have h2 : (2 : ℂ) ∈ K.K := by
    have := add_mem h1 h1
    rwa [one_add_one_eq_two] at this
  have h2i : IsIntegral ℤ (2 : ℂ) := by
    have := (isIntegral_one (R := ℤ) (B := ℂ)).add isIntegral_one
    rwa [one_add_one_eq_two] at this
  have hr1 : -2 ≤ r := by nlinarith
  have hr2 : r ≤ 2 := by nlinarith
  refine psi_of_unit K hK hdeg (2 + r) (2 - r) (by push_cast; exact add_mem h2 hr)
    (by push_cast; exact sub_mem h2 hr) (by push_cast; exact h2i.add hri)
    (by push_cast; exact h2i.sub hri) (by linear_combination -h) 4 ?_ ?_ ?_
    (by rw [hD]; norm_num) ?_
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · intro h1
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 h1 with h2 | h2
    · have : r = -1 := by linarith
      rw [this] at h; norm_num at h
    · have : r = -3 := by linarith
      rw [this] at h; norm_num at h
  · rw [hD]; have := log_four_lt; linarith

/-- `F ∋ (1 + √5)/2`: `d_F = 5`, `h_F = 1`, `R_F ≤ log 2` (the unit `(1 + √5)/2`). -/
theorem psi_golden (K : CField) (hK : IsCM K) (hdeg : degF K = 2) (r : ℝ)
    (hr : (r : ℂ) ∈ K.K) (hri : IsIntegral ℤ (r : ℂ)) (h : r ^ 2 = r + 1) :
    3.5 ≤ Real.sqrt (absDiscrF K) / residueF K := by
  have h1 : (1 : ℂ) ∈ K.K := one_mem _
  have h2 : (2 : ℂ) ∈ K.K := by
    have := add_mem h1 h1
    rwa [one_add_one_eq_two] at this
  have hD : absDiscrF K = 5 := by
    have := (discrF_of_sqrt K hK hdeg ((2 * r - 1 : ℝ) : ℂ)
      (by push_cast; exact sub_mem (mul_mem h2 hr) h1) (Complex.conj_ofReal _) 5
      (Or.inr (Or.inr rfl)) (by
        have : (2 * r - 1) ^ 2 = 5 := by linear_combination 4 * h
        exact_mod_cast this)).2.2 rfl
    simpa using absDiscrF_eq K 5 (by norm_num) this
  have hr1 : -1 ≤ r := by nlinarith
  have hr2 : r ≤ 2 := by nlinarith
  refine psi_of_unit K hK hdeg r (r - 1) hr (by push_cast; exact sub_mem hr h1) hri
    (by push_cast; exact hri.sub isIntegral_one) (by linear_combination h) 2 ?_ ?_ ?_
    (by rw [hD]; norm_num) ?_
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · intro h1
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 h1 with h2 | h2
    · rw [h2] at h; norm_num at h
    · rw [h2] at h; norm_num at h
  · rw [hD]; have := Real.log_two_lt_d9; linarith

/-- **The three quartic cyclotomic fields** (`ℚ(ζ₈)`, `ℚ(ζ₅)`, `ℚ(ζ₁₂)`): the hypothesis
`QuarticCyclotomicResidue` of `GapCM.lean` holds. -/
theorem quarticCyclotomicResidue : QuarticCyclotomicResidue := by
  intro K hK hdeg hw8
  obtain ⟨μ, hμ⟩ := exists_isPrimitiveRoot_torsionOrder K.K
  have hφ := totient_torsionOrder_le_two_mul_degF K
  rw [hdeg] at hφ
  have heven := even_torsionOrder K.K
  have hw0 := torsionOrder_ne_zero K.K
  have hz : IsPrimitiveRoot ((μ : K.K) : ℂ) (torsionOrder K.K) :=
    hμ.map_of_injective (f := K.K.val) Subtype.val_injective
  generalize torsionOrder K.K = w at *
  have hw12 : w ≤ 12 := totient_le_four w hw0 (by omega)
  set z : ℂ := ((μ : K.K) : ℂ) with hzdef
  have hzmem : z ∈ K.K := μ.2
  have hzi : IsIntegral ℤ z := hz.isIntegral (Nat.pos_of_ne_zero hw0)
  set z' : ℂ := (starRingEnd ℂ) z with hz'def
  have hz'mem : z' ∈ K.K := K.conj_mem z hzmem
  have hzz : z * z' = 1 := by
    rw [hz'def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hz.norm'_eq_one hw0]
    norm_num
  have hz'i : IsIntegral ℤ z' := by
    have : z' = z ^ (w - 1) := by
      have hzw : z ^ w = 1 := hz.pow_eq_one
      have hz0 : z ≠ 0 := left_ne_zero_of_mul_eq_one hzz
      apply mul_left_cancel₀ hz0
      rw [hzz, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hw0), hzw]
    rw [this]; exact hzi.pow _
  have hθc : (starRingEnd ℂ) (z + z') = z + z' := by
    rw [map_add, hz'def, Complex.conj_conj, add_comm]
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 hθc
  have hrmem : (r : ℂ) ∈ K.K := hr ▸ add_mem hzmem hz'mem
  have hri : IsIntegral ℤ (r : ℂ) := hr ▸ hzi.add hz'i
  obtain ⟨k, hk⟩ := heven
  have hcases : w = 8 ∨ w = 10 ∨ w = 12 := by omega
  rcases hcases with rfl | rfl | rfl
  · -- `ℚ(ζ₈)`
    have h8 : z ^ 8 = 1 := hz.pow_eq_one
    have h4 : z ^ 4 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have h4' : z ^ 4 + 1 = 0 := by
      have : (z ^ 4 - 1) * (z ^ 4 + 1) = 0 := by linear_combination h8
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h4)
    have hθ : (z + z') ^ 2 = 2 := by
      linear_combination z' ^ 2 * h4' + (2 - z ^ 2 * (1 + z * z')) * hzz
    rw [hr] at hθ
    exact psi_sqrt_two K hK hdeg r hrmem hri (by exact_mod_cast hθ)
  · -- `ℚ(ζ₁₀) = ℚ(ζ₅)`
    have h10 : z ^ 10 = 1 := hz.pow_eq_one
    have h5 : z ^ 5 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have h2 : z ^ 2 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have h5' : z ^ 5 + 1 = 0 := by
      have : (z ^ 5 - 1) * (z ^ 5 + 1) = 0 := by linear_combination h10
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h5)
    have hz1 : z + 1 ≠ 0 := by
      intro h0
      apply h2
      linear_combination (z - 1) * h0
    have hP : z ^ 4 - z ^ 3 + z ^ 2 - z + 1 = 0 := by
      have : (z + 1) * (z ^ 4 - z ^ 3 + z ^ 2 - z + 1) = 0 := by linear_combination h5'
      exact (mul_eq_zero.1 this).resolve_left hz1
    have hθ : (z + z') ^ 2 = (z + z') + 1 := by
      linear_combination z' ^ 2 * hP +
        (-(z ^ 2 - z) * (1 + z * z') - (z * z' - 1) + z') * hzz
    rw [hr] at hθ
    exact psi_golden K hK hdeg r hrmem hri (by exact_mod_cast hθ)
  · -- `ℚ(ζ₁₂)`
    have h12 : z ^ 12 = 1 := hz.pow_eq_one
    have h6 : z ^ 6 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have h4 : z ^ 4 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have h6' : z ^ 6 + 1 = 0 := by
      have : (z ^ 6 - 1) * (z ^ 6 + 1) = 0 := by linear_combination h12
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h6)
    have hz2 : z ^ 2 + 1 ≠ 0 := by
      intro h0
      apply h4
      linear_combination (z ^ 2 - 1) * h0
    have hP : z ^ 4 - z ^ 2 + 1 = 0 := by
      have : (z ^ 2 + 1) * (z ^ 4 - z ^ 2 + 1) = 0 := by linear_combination h6'
      exact (mul_eq_zero.1 this).resolve_left hz2
    have hθ : (z + z') ^ 2 = 3 := by
      linear_combination z' ^ 2 * hP + (-(z ^ 2) * (1 + z * z') + (z * z' + 1) + 2) * hzz
    rw [hr] at hθ
    exact psi_sqrt_three K hK hdeg r hrmem hri (by exact_mod_cast hθ)

/-- **The CM gap** (`κ_K ≥ 1.066` for every CM field other than `ℚ(i)`, `ℚ(√-3)`) from four
statements of the literature: Chevalley's ambiguous class number formula, the monotonicity (Ξ),
`ζ_F(2) ≤ ζ(2)^g`, and Dedekind's discriminant theorem. -/
theorem cmGap_of_four (hCh : NonCM.ChevalleyAmbiguous) (hΞ : NonCM.XiMonotone)
    (hζ : NonCM.DedekindZetaTwoLe) (hD : DedekindRamified) : CMGap :=
  cmGap_of_classical hCh hΞ hζ hD quarticCyclotomicResidue

end PartIII
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity PartIII
#print axioms quarticCyclotomicResidue
#print axioms cmGap_of_four
end AxiomCheck
