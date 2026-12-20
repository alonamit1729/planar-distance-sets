import ArithmeticRigidity.PartIV.HeckeKappa
import ArithmeticRigidity.PartIV.HeckeInf
import ArithmeticRigidity.PartIV.HeckeWindow

/-!
# `PFW.HeckeThick K 𝔞` from `HeckeMertensWeak K.K`

`ψ'(𝔠) = ψ(τ𝔠/𝔠)` is a Grössencharacter mod `(M^{J+1})` with `ω_f = ξ_f ∘ κ_f(τα/α)`
(`exists_mulChar`, `kf_congr`) and `ω_∞ = omegaInf ξ_∞`; `thick_of_weights` is the density
argument (`Re ≤ 1/2` on a set of mass `≥ (1/7) log log y - C`); `heckeThick`.
No hypotheses left. ISSUE: the modulus is a power of `M` depending on `ξ` (cf. ISSUE 1 of
`PFWGroup.lean`).
-/

open NumberField NumberField.mixedEmbedding IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace Hecke

open PartIII FibM HaarOne PFW Loc FibP PF PFC HeightOneSpectrum FractionalIdeal Sieve

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## A character modulo `𝔪` from a function on the integers prime to `𝔪` -/

section Generic

variable {k : Type} [Field k] [NumberField k]

theorem exists_rep {𝔪 : Ideal (𝓞 k)} (h𝔪 : 𝔪 ≠ ⊥) (u : 𝓞 k ⧸ 𝔪) :
    ∃ α : 𝓞 k, α ≠ 0 ∧ Ideal.Quotient.mk 𝔪 α = u := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
  by_cases ha : a = 0
  · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔪
    refine ⟨x, hx0, ?_⟩
    rw [ha, map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  · exact ⟨a, ha, rfl⟩

theorem coprime_of_isUnit {𝔪 : Ideal (𝓞 k)} {α : 𝓞 k} (h : IsUnit (Ideal.Quotient.mk 𝔪 α)) :
    IsCoprime (Ideal.span {α}) 𝔪 := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Ideal.isCoprime_iff_exists]
  refine ⟨α * c, Ideal.mul_mem_right _ _ (Ideal.subset_span rfl), 1 - α * c, ?_, by ring⟩
  rw [← map_mul, ← map_one (Ideal.Quotient.mk 𝔪), Ideal.Quotient.eq] at hb
  have : 1 - α * c = -(α * c - 1) := by ring
  rw [this]
  exact neg_mem hb

theorem isUnit_of_coprime {𝔪 : Ideal (𝓞 k)} {α : 𝓞 k} (h : IsCoprime (Ideal.span {α}) 𝔪) :
    IsUnit (Ideal.Quotient.mk 𝔪 α) := by
  obtain ⟨i, hi, j, hj, hij⟩ := Ideal.isCoprime_iff_exists.1 h
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hi
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk 𝔪 c) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk 𝔪), Ideal.Quotient.eq]
  have : α * c - 1 = -j := by rw [← hij]; ring
  rw [this]
  exact neg_mem hj

theorem coprime_mul {𝔪 : Ideal (𝓞 k)} {α β : 𝓞 k} (hα : IsCoprime (Ideal.span {α}) 𝔪)
    (hβ : IsCoprime (Ideal.span {β}) 𝔪) : IsCoprime (Ideal.span {α * β}) 𝔪 := by
  rw [← Ideal.span_singleton_mul_span_singleton]
  exact hα.mul_left hβ

/-- A function on the integers prime to `𝔪` that is multiplicative and depends only on the
class modulo `𝔪` is a character of `(𝒪/𝔪)^×`. -/
theorem exists_mulChar {𝔪 : Ideal (𝓞 k)} (h𝔪 : 𝔪 ≠ ⊥) (f : 𝓞 k → Circle)
    (hmul : ∀ α β : 𝓞 k, α ≠ 0 → β ≠ 0 → IsCoprime (Ideal.span {α}) 𝔪 →
      IsCoprime (Ideal.span {β}) 𝔪 → f (α * β) = f α * f β)
    (hcongr : ∀ α β : 𝓞 k, α ≠ 0 → β ≠ 0 → IsCoprime (Ideal.span {α}) 𝔪 →
      IsCoprime (Ideal.span {β}) 𝔪 → α - β ∈ 𝔪 → f α = f β) :
    ∃ ω : MulChar (𝓞 k ⧸ 𝔪) ℂ, ∀ α : 𝓞 k, α ≠ 0 → IsCoprime (Ideal.span {α}) 𝔪 →
      ω (Ideal.Quotient.mk 𝔪 α) = ((f α : Circle) : ℂ) := by
  have hrep : ∀ u : (𝓞 k ⧸ 𝔪)ˣ, ∃ α : 𝓞 k, α ≠ 0 ∧ Ideal.Quotient.mk 𝔪 α = (u : 𝓞 k ⧸ 𝔪) :=
    fun u => exists_rep h𝔪 u
  choose rep hrep0 hrepmk using hrep
  have hrepc : ∀ u, IsCoprime (Ideal.span {rep u}) 𝔪 := fun u =>
    coprime_of_isUnit (by rw [hrepmk]; exact u.isUnit)
  have hone : ∀ α : 𝓞 k, α ≠ 0 → IsCoprime (Ideal.span {α}) 𝔪 →
      Ideal.Quotient.mk 𝔪 α = 1 → f α = 1 := by
    intro α hα hc h1
    have h2 := hmul α α hα hα hc hc
    have h3 := hcongr (α * α) α (mul_ne_zero hα hα) hα (coprime_mul hc hc) hc
      (by rw [← Ideal.Quotient.eq, map_mul, h1, mul_one])
    rw [h3] at h2
    have h4 : f α * 1 = f α * f α := by rw [mul_one]; exact h2
    exact (mul_left_cancel h4).symm
  let h : (𝓞 k ⧸ 𝔪)ˣ →* ℂˣ :=
    { toFun := fun u => Circle.toUnits (f (rep u))
      map_one' := by
        rw [hone (rep 1) (hrep0 1) (hrepc 1) (by rw [hrepmk]; rfl), map_one]
      map_mul' := fun u v => by
        rw [← map_mul, ← hmul _ _ (hrep0 u) (hrep0 v) (hrepc u) (hrepc v)]
        congr 1
        refine hcongr _ _ (hrep0 _) (mul_ne_zero (hrep0 u) (hrep0 v)) (hrepc _)
          (coprime_mul (hrepc u) (hrepc v)) ?_
        rw [← Ideal.Quotient.eq, map_mul, hrepmk, hrepmk, hrepmk, Units.val_mul] }
  refine ⟨MulChar.ofUnitHom h, fun α hα hc => ?_⟩
  have hu : IsUnit (Ideal.Quotient.mk 𝔪 α) := isUnit_of_coprime hc
  have e : Ideal.Quotient.mk 𝔪 α = ((hu.unit : (𝓞 k ⧸ 𝔪)ˣ) : 𝓞 k ⧸ 𝔪) := hu.unit_spec.symm
  rw [e, MulChar.ofUnitHom_coe]
  show ((Circle.toUnits (f (rep hu.unit)) : ℂˣ) : ℂ) = _
  rw [hcongr (rep hu.unit) α (hrep0 _) hα (hrepc _) hc
    (by rw [← Ideal.Quotient.eq, hrepmk]; exact hu.unit_spec)]
  rfl

end Generic

/-! ## Thickness from a Grössencharacter given by weights on the primes of `K` -/

section Field

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K} {M : ℕ}

theorem re_inv_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : (z⁻¹).re = z.re := by
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq, hz, one_pow, _root_.div_one]

/-- Let `w` be weights of absolute value one on the primes of `K` with `w(τ𝔓) = w(𝔓)⁻¹`, such
that `𝔠 ↦ ∏ w(𝔓)^{v_𝔓(𝔠)}` is a Grössencharacter modulo `𝔪`, not of the form `N^{it}`. Then a
set `P` of split primes of `F` that contains every split `𝔭` with `Re w(𝔓) ≤ 1/2` for the primes
`𝔓` over `𝔭` is thick. -/
theorem thick_of_weights (hHM : HeckeMertensWeak K.K) (w : PrimeK K → ℂˣ)
    (hw : ∀ 𝔓, ‖((w 𝔓 : ℂˣ) : ℂ)‖ = 1) (hwτ : ∀ 𝔓, w (tauPrime K 𝔓) = (w 𝔓)⁻¹)
    {𝔪 : Ideal (𝓞 K.K)} (h𝔪 : 𝔪 ≠ ⊥) (hG : EQ.IsGrossen K.K 𝔪 (wChar w))
    (hN : ¬ EQ.IsNormPower K.K 𝔪 (wChar w)) (P : Set (PrimeF K))
    (hPs : ∀ 𝔭 ∈ P, IsSplitPrime K 𝔭)
    (hP : ∀ 𝔭, IsSplitPrime K 𝔭 → 𝔭 ∉ P →
      ∃ 𝔓, LiesOver K 𝔓 𝔭 ∧ 1 / 2 < ((w 𝔓 : ℂˣ) : ℂ).re) :
    FibF.IsThick K P := by
  obtain ⟨C, hC⟩ := hHM.2 𝔪 (wChar w) h𝔪 hG hN (1 / 28) (by norm_num)
  obtain ⟨C₀, hC₀⟩ := splitMertens K hHM
  obtain ⟨π₁, π₂, hπ⟩ := Asm2.splitPair K
  obtain ⟨C₁, hC₁0, hC₁⟩ := pair_sum hπ
  have hBfin : {𝔓 : PrimeK K | 𝔓.asIdeal ∣ 𝔪}.Finite := Ideal.finite_factors h𝔪
  set B := hBfin.toFinset with hB
  set g : PrimeK K → ℂ := fun 𝔓 =>
    ((1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) : ℝ) : ℂ) * ((w 𝔓 : ℂˣ) : ℂ) with hg
  have hgn : ∀ 𝔓, ‖g 𝔓‖ ≤ 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) := by
    intro 𝔓
    rw [hg]; simp only
    rw [norm_mul, Complex.norm_real, hw, mul_one, Real.norm_of_nonneg (by positivity)]
  have hreτ : ∀ 𝔓, ((w (tauPrime K 𝔓) : ℂˣ) : ℂ).re = ((w 𝔓 : ℂˣ) : ℂ).re := fun 𝔓 => by
    rw [hwτ, Units.val_inv_eq_inv_val, re_inv_of_norm_one (hw 𝔓)]
  set r : PrimeF K → ℝ := fun 𝔭 => ((w (π₁ 𝔭) : ℂˣ) : ℂ).re with hr
  have hrle : ∀ 𝔭, -1 ≤ r 𝔭 := fun 𝔭 => by
    have h1 := Complex.abs_re_le_norm ((w (π₁ 𝔭) : ℂˣ) : ℂ)
    rw [hw] at h1
    exact (abs_le.1 h1).1
  have hrover : ∀ 𝔭, IsSplitPrime K 𝔭 → ∀ 𝔓, LiesOver K 𝔓 𝔭 →
      ((w 𝔓 : ℂˣ) : ℂ).re = r 𝔭 := by
    intro 𝔭 hs
    obtain ⟨hne, hov, -, -⟩ := hπ 𝔭 hs
    obtain ⟨hov0, hst0⟩ := hs.choose_spec
    have hneτ : tauPrime K hs.choose ≠ hs.choose := fun e =>
      hst0 ((tauPrime_eq_iff K _).1 e)
    have key : ∀ 𝔓 : PrimeK K, LiesOver K 𝔓 𝔭 →
        ((w 𝔓 : ℂˣ) : ℂ).re = ((w hs.choose : ℂˣ) : ℂ).re := by
      intro 𝔓 h𝔓
      by_cases e : 𝔓 = hs.choose
      · rw [e]
      · have : 𝔓 = tauPrime K hs.choose := by
          rcases (hov 𝔓).1 h𝔓 with a | a <;> rcases (hov _).1 hov0 with b | b <;>
            rcases (hov _).1 (liesOver_tau hov0) with c | c <;>
            first
              | exact absurd (a.trans b.symm) e
              | exact a.trans c.symm
              | exact absurd (c.trans b.symm) hneτ
        rw [this, hreτ]
    intro 𝔓 h𝔓
    rw [hr]; simp only
    rw [key 𝔓 h𝔓, key _ ((hov _).2 (Or.inl rfl))]
  have hbound : ∀ y : ℝ, 3 ≤ y → |∑ 𝔭 ∈ splitUpTo K y, r 𝔭 / (qv K 𝔭 : ℝ)|
      ≤ (1 / 28 * Real.log (Real.log y) + C + B.card + C₁) / 2 := by
    intro y hy
    set T := Mert.primesKUpTo K y with hT
    have hT1 : ‖∑ 𝔓 ∈ T, g 𝔓‖ ≤ 1 / 28 * Real.log (Real.log y) + C + B.card := by
      rw [← Finset.sum_filter_add_sum_filter_not T (fun 𝔓 => ¬ 𝔪 ≤ 𝔓.asIdeal)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · have := hC y hy
        rw [primesUpTo_eq] at this
        convert this using 2
        refine Finset.sum_congr rfl fun 𝔓 _ => ?_
        rw [wChar_prime, hg]; simp only
        push_cast
        rw [div_eq_mul_inv, mul_comm, one_mul, div_eq_mul_inv]
      · refine (norm_sum_le _ _).trans ?_
        have h1 : ∀ 𝔓 ∈ T.filter (fun 𝔓 => ¬ ¬ 𝔪 ≤ 𝔓.asIdeal), ‖g 𝔓‖ ≤ 1 := by
          intro 𝔓 _
          refine (hgn 𝔓).trans ?_
          have : (1 : ℝ) ≤ (Ideal.absNorm 𝔓.asIdeal : ℝ) := by
            exact_mod_cast Mert.nrm_pos K.K 𝔓
          rw [div_le_one (by linarith)]; exact this
        refine (Finset.sum_le_sum h1).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsub : T.filter (fun 𝔓 => ¬ ¬ 𝔪 ≤ 𝔓.asIdeal) ⊆ B := by
          intro 𝔓 h𝔓
          rw [hB, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Ideal.dvd_iff_le]
          exact not_not.1 (Finset.mem_filter.1 h𝔓).2
        exact_mod_cast Finset.card_le_card hsub
    have hpair := hC₁ g hgn y
    set Z := ∑ 𝔭 ∈ splitUpTo K y, (g (π₁ 𝔭) + g (π₂ 𝔭)) with hZ
    have hZn : ‖Z‖ ≤ 1 / 28 * Real.log (Real.log y) + C + B.card + C₁ := by
      have e : Z = ∑ 𝔓 ∈ T, g 𝔓 - (∑ 𝔓 ∈ T, g 𝔓 - Z) := by ring
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add hT1 hpair)
    have hre : ∑ 𝔭 ∈ splitUpTo K y, r 𝔭 / (qv K 𝔭 : ℝ) = Z.re / 2 := by
      rw [hZ, Complex.re_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun 𝔭 h𝔭 => ?_
      have hs := (mem_splitUpTo.1 h𝔭).1
      obtain ⟨hne, hov, hn1, hn2⟩ := hπ 𝔭 hs
      rw [Complex.add_re, hg]; simp only
      rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, hn1, hn2,
        hrover 𝔭 hs _ ((hov _).2 (Or.inl rfl)), hrover 𝔭 hs _ ((hov _).2 (Or.inr rfl))]
      ring
    rw [hre, abs_div, abs_two]
    have h1 : |Z.re| ≤ ‖Z‖ := Complex.abs_re_le_norm Z
    linarith
  refine ⟨hPs, (C₀ + (C + B.card + C₁)) / 3, fun y hy => ?_⟩
  set C₂ := (C + B.card + C₁) / 2 with hC₂
  set L := Real.log (Real.log y) with hL
  have hL0 : 0 ≤ L := zero_le_loglog hy
  set U := splitUpTo K y with hU
  set A := U.filter fun 𝔭 => 𝔭 ∈ P with hA
  set Bc := U.filter fun 𝔭 => 𝔭 ∉ P with hBc
  set SA : ℝ := ∑ 𝔭 ∈ A, 1 / (qv K 𝔭 : ℝ) with hSA
  set SB : ℝ := ∑ 𝔭 ∈ Bc, 1 / (qv K 𝔭 : ℝ) with hSB
  have hsplit : ∀ f : PrimeF K → ℝ, ∑ 𝔭 ∈ U, f 𝔭 = ∑ 𝔭 ∈ A, f 𝔭 + ∑ 𝔭 ∈ Bc, f 𝔭 := fun f =>
    (Finset.sum_filter_add_sum_filter_not U (fun 𝔭 => 𝔭 ∈ P) f).symm
  have h1 : 1 / 2 * L - C₀ ≤ SA + SB := by
    have := (abs_le.1 (hC₀ y hy)).1
    rw [hsplit] at this
    linarith
  have hq : ∀ 𝔭 : PrimeF K, (0 : ℝ) ≤ 1 / (qv K 𝔭 : ℝ) := fun 𝔭 => by positivity
  have h2 : -SA + 1 / 2 * SB ≤ 1 / 56 * L + C₂ := by
    have h := (abs_le.1 (hbound y hy)).2
    rw [hsplit] at h
    have hA' : -SA ≤ ∑ 𝔭 ∈ A, r 𝔭 / (qv K 𝔭 : ℝ) := by
      rw [hSA, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun 𝔭 _ => ?_
      have := mul_le_mul_of_nonneg_right (hrle 𝔭) (hq 𝔭)
      rw [div_eq_mul_one_div (r 𝔭)]
      linarith
    have hB' : 1 / 2 * SB ≤ ∑ 𝔭 ∈ Bc, r 𝔭 / (qv K 𝔭 : ℝ) := by
      rw [hSB, Finset.mul_sum]
      refine Finset.sum_le_sum fun 𝔭 h𝔭 => ?_
      obtain ⟨h𝔭U, h𝔭P⟩ := Finset.mem_filter.1 h𝔭
      have hs := (mem_splitUpTo.1 h𝔭U).1
      obtain ⟨𝔓, hov, hgt⟩ := hP 𝔭 hs h𝔭P
      rw [hrover 𝔭 hs 𝔓 hov] at hgt
      have := mul_le_mul_of_nonneg_right hgt.le (hq 𝔭)
      rw [div_eq_mul_one_div (r 𝔭)]
      exact this
    linarith
  have h3 : 1 / 7 * L - (C₀ + (C + B.card + C₁)) / 3 ≤ SA := by
    rw [hC₂] at h2
    linarith
  refine h3.trans ?_
  have hfin := FibF.finite_qv_le (K := K) P y
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, hSA]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun 𝔭 _ _ => hq 𝔭
  intro 𝔭 h𝔭
  obtain ⟨h𝔭U, h𝔭P⟩ := Finset.mem_filter.1 h𝔭
  exact hfin.mem_toFinset.2 ⟨h𝔭P, (mem_splitUpTo.1 h𝔭U).2⟩

/-! ## The character `𝔠 ↦ ψ(τ𝔠/𝔠)` -/

/-- The weights: `w(𝔓) = ψ(τ𝔓/𝔓)` for `𝔓 ∤ M`, and `1` for `𝔓 ∣ M`. -/
def wPsi (M : ℕ) (ψ : (FI K)ˣ →* Circle) (𝔓 : PrimeK K) : ℂˣ :=
  if aboveM K M 𝔓 then 1 else Circle.toUnits (ψ (tp K 𝔓))

theorem spanSingleton_sOf (α : 𝓞 K.K) :
    tauI K (spanSingleton (𝓞 K.K)⁰ (α : K.K)) * (spanSingleton (𝓞 K.K)⁰ (α : K.K))⁻¹
      = spanSingleton (𝓞 K.K)⁰ (sOf α) := by
  rw [tauI_spanSingleton, spanSingleton_inv, spanSingleton_mul_spanSingleton]
  rfl

theorem tauDiv_span {α : 𝓞 K.K} (hα : α ≠ 0) :
    tauDiv K (toPrincipalIdeal (𝓞 K.K) K.K (Units.mk0 (α : K.K) (coe_ne_zero hα)))
      = principalU K (sOf α) := by
  apply Units.ext
  have h1 : ((principalU K (sOf α) : (FI K)ˣ) : FI K) = spanSingleton (𝓞 K.K)⁰ (sOf α) := by
    unfold principalU
    rw [dif_neg (sOf_ne_zero hα)]
    rfl
  rw [h1, ← spanSingleton_sOf α]
  show ((tauU K _ / _ : (FI K)ˣ) : FI K) = _
  rw [Units.val_div_eq_div_val, coe_tauU, div_eq_mul_inv, coe_toPrincipalIdeal]
  rfl

/-- `∏ w(𝔓)^{v_𝔓(α)} = ψ((τα/α))` for `α` prime to `M`. -/
theorem wChar_wPsi_span (ψ : (FI K)ˣ →* Circle) {α : 𝓞 K.K} (hα : α ≠ 0)
    (hc : IsCoprime (Ideal.span {α}) (modM K M)) :
    wChar (wPsi M ψ) (Ideal.span {α}) = ((ψ (principalU K (sOf α)) : Circle) : ℂ) := by
  have h𝔠 : Ideal.span {α} ≠ (⊥ : Ideal (𝓞 K.K)) := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  set x : K.Kˣ := Units.mk0 (α : K.K) (coe_ne_zero hα) with hx
  set I : (FI K)ˣ := toPrincipalIdeal (𝓞 K.K) K.K x with hI
  have hIc : (I : FI K) = ((Ideal.span {α} : Ideal (𝓞 K.K)) : FI K) := by
    rw [hI, coe_toPrincipalIdeal, coeIdeal_span_singleton]; rfl
  have hfin := finite_factors (K := K.K) ((Ideal.span {α} : Ideal (𝓞 K.K)) : FI K)
  rw [Filter.eventually_cofinite] at hfin
  set S := hfin.toFinset with hSdef
  have hsupp : ∀ 𝔓, count K.K 𝔓 ((Ideal.span {α} : Ideal (𝓞 K.K)) : FI K) ≠ 0 → 𝔓 ∈ S :=
    fun 𝔓 h => hfin.mem_toFinset.2 h
  have hS : ∀ 𝔓 ∈ S, ¬ aboveM K M 𝔓 := fun 𝔓 h𝔓 hab =>
    hfin.mem_toFinset.1 h𝔓 (count_eq_zero_of_coprime hα hc hab)
  rw [wChar_eq_prod _ _ S hsupp]
  have e : (∏ 𝔓 ∈ S, wPsi M ψ 𝔓 ^ count K.K 𝔓 ((Ideal.span {α} : Ideal (𝓞 K.K)) : FI K))
      = Circle.toUnits (ψ (∏ i : S, tp K i.1 ^ count K.K i.1 (I : FI K))) := by
    rw [map_prod, map_prod, ← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow, map_zpow, hIc, wPsi, if_neg (hS i.1 i.2)]
  rw [e, ← coe_JkM S hS, JkM_eq_tauDiv I S hS (fun 𝔓 h => hsupp 𝔓 (hIc ▸ h)), hI, hx,
    tauDiv_span hα]
  rfl

theorem wPsi_norm (ψ : (FI K)ˣ →* Circle) (𝔓 : PrimeK K) :
    ‖((wPsi M ψ 𝔓 : ℂˣ) : ℂ)‖ = 1 := by
  unfold wPsi
  split_ifs
  · simp
  · exact Circle.norm_coe _

theorem wPsi_tau (ψ : (FI K)ˣ →* Circle) (𝔓 : PrimeK K) :
    wPsi M ψ (tauPrime K 𝔓) = (wPsi M ψ 𝔓)⁻¹ := by
  unfold wPsi
  by_cases h : aboveM K M 𝔓
  · rw [if_pos h, if_pos (aboveM_tau.2 h), inv_one]
  · rw [if_neg h, if_neg (fun h' => h (aboveM_tau.1 h')), tp_tau, map_inv, map_inv]

/-! ## `κ_f(τα/α)` modulo `M^j` -/

theorem mat_mul_inv_sub_one {p : ℕ} [Fact p.Prime] (g h : GU K 𝔞 p) :
    mat (g * h⁻¹) - 1 = (mat g - mat h) * mat h⁻¹ := by
  have h2 : mat h * mat h⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel]; rfl
  rw [mat_mul, sub_mul, h2]

variable (𝔞) in
/-- `κ_f(τα/α)`. -/
def kf {M : ℕ} (hM : 1 ≤ M) (α : 𝓞 K.K) : GamF K 𝔞 M hM :=
  fun q => kapP K 𝔞 (q : Nat.Primes) (sOf α)

variable (𝔞) in
theorem kf_congr {M : ℕ} (hM : 1 ≤ M) {α β : 𝓞 K.K} (hα : α ≠ 0)
    (hβ : β ≠ 0) (hαc : IsCoprime (Ideal.span {α}) (modM K M))
    (hβc : IsCoprime (Ideal.span {β}) (modM K M)) {j : ℕ}
    (hαβ : α - β ∈ Ideal.span {(((M ^ j : ℕ) : ℕ) : 𝓞 K.K)}) :
    kf 𝔞 hM α * (kf 𝔞 hM β)⁻¹ ∈ Hlev M hM j := by
  intro q i k
  have hq : ((q : Nat.Primes) : ℕ) ∣ M := (mem_primesDvd hM q).1 q.2
  have e : mat ((kf 𝔞 hM α * (kf 𝔞 hM β)⁻¹) q) - 1
      = (mat (kapP K 𝔞 (q : Nat.Primes) (sOf α)) - mat (kapP K 𝔞 (q : Nat.Primes) (sOf β)))
        * mat (kapP K 𝔞 (q : Nat.Primes) (sOf β))⁻¹ := mat_mul_inv_sub_one _ _
  rw [e]
  exact entry_mul_right_le (by positivity)
    (kapP_congr 𝔞 (q : Nat.Primes) hq hα hβ hαc hβc hαβ) _ i k

/-! ## The main theorem -/

theorem modM_pow_le (J : ℕ) (hJ : J ≠ 0) : modM K (M ^ J) ≤ modM K M := by
  unfold modM
  rw [Ideal.span_singleton_le_span_singleton]
  push_cast
  exact dvd_pow_self _ hJ

theorem coprime_mono {I 𝔪 𝔪' : Ideal (𝓞 K.K)} (h : 𝔪 ≤ 𝔪') (hc : IsCoprime I 𝔪) :
    IsCoprime I 𝔪' := by
  rw [Ideal.isCoprime_iff_sup_eq] at hc ⊢
  exact top_le_iff.1 (hc ▸ sup_le_sup_left h I)

theorem principalU_one : principalU K (1 : K.K) = 1 := by
  apply Units.ext
  unfold principalU
  rw [dif_neg one_ne_zero]
  show spanSingleton (𝓞 K.K)⁰ (1 : K.K) = 1
  exact spanSingleton_one

theorem sOf_natCast {a : ℕ} (ha : a ≠ 0) : sOf (((a : ℕ) : 𝓞 K.K)) = 1 := by
  unfold sOf
  have : ((((a : ℕ) : 𝓞 K.K)) : K.K) = (a : K.K) := by simp
  rw [this, map_natCast, div_self (Nat.cast_ne_zero.2 ha)]

theorem tp_eq (𝔓 : PrimeK K) :
    tp K 𝔓 = PFW.primeU K (tauPrime K 𝔓) / PFW.primeU K 𝔓 := by
  apply Units.ext
  show ((tauU K (PFC.primeU K 𝔓) / PFC.primeU K 𝔓 : (FI K)ˣ) : FI K) = _
  rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, coe_tauU]
  show tauI K (𝔓.asIdeal : FI K) / (𝔓.asIdeal : FI K)
    = ((tauPrime K 𝔓).asIdeal : FI K) / (𝔓.asIdeal : FI K)
  rw [coe_tauPrime]

theorem aboveM_iff_of_liesOver {𝔓 : PrimeK K} {𝔭 : PrimeF K} (h : LiesOver K 𝔓 𝔭) :
    aboveM K M 𝔓 ↔ ((M : ℕ) : 𝓞 K.F) ∈ 𝔭.asIdeal := by
  unfold LiesOver at h
  rw [← h, Ideal.mem_comap, map_natCast]
  rfl

variable (K 𝔞)

/-- **`PFW.HeckeThick` from `HeckeMertens`**: for a character `ψ` of the ideal group of `K` with
`ψ((s)) = ξ(κ(s))` on `K^{1,(M)}` (`ξ` a continuous character of `Γ⁺`), not trivial on
`𝒥^{(M)}`, the character `𝔠 ↦ ψ(τ𝔠/𝔠)` is a Grössencharacter modulo `M^J` for some `J` (finite
part: `α ↦ ξ_f(κ_f(τα/α))`; part at infinity: `x ↦ ξ_∞(τx/x)`), not of the form `N^{it}`. -/
theorem heckeThick (hHM : HeckeMertensWeak K.K) : PFW.HeckeThick K 𝔞 := by
  intro M hM ψ ξ hψ hne
  set ξI : G1 K →* Circle :=
    (ξ : GamP K 𝔞 M hM →* Circle).comp (MonoidHom.inl (G1 K) (GamF K 𝔞 M hM)) with hξI
  set ξF : GamF K 𝔞 M hM →* Circle :=
    (ξ : GamP K 𝔞 M hM →* Circle).comp (MonoidHom.inr (G1 K) (GamF K 𝔞 M hM)) with hξF
  have hξIc : Continuous ξI := (map_continuous ξ).comp (continuous_id.prodMk continuous_const)
  have hξFc : Continuous ξF := (map_continuous ξ).comp (continuous_const.prodMk continuous_id)
  have hsplit : ∀ (a : G1 K) (b : GamF K 𝔞 M hM), ξ (a, b) = ξI a * ξF b := fun a b => by
    have : ((a, b) : GamP K 𝔞 M hM) = (a, 1) * (1, b) := by
      rw [Prod.mk_mul_mk, mul_one, one_mul]
    rw [this, map_mul]
    rfl
  obtain ⟨j, hj⟩ := exists_level hM ξF hξFc
  set J := j + 1 with hJ
  set 𝔪 := modM K (M ^ J) with h𝔪def
  have h𝔪 : 𝔪 ≠ ⊥ := modM_ne_bot (Nat.one_le_pow _ _ hM)
  have hcop : ∀ {I : Ideal (𝓞 K.K)}, IsCoprime I 𝔪 → IsCoprime I (modM K M) := fun h =>
    coprime_mono (modM_pow_le J (Nat.succ_ne_zero j)) h
  set w := wPsi M ψ with hw
  set f : 𝓞 K.K → Circle := fun α => ξF (kf 𝔞 hM α) with hf
  -- the identity `υ((α)) = f(α) ω_∞(α)`
  have hGid : ∀ α : 𝓞 K.K, α ≠ 0 → IsCoprime (Ideal.span {α}) 𝔪 →
      wChar w (Ideal.span {α})
        = ((f α : Circle) : ℂ) * omegaInf ξI (mixedEmbedding K.K (α : K.K)) := by
    intro α hα hc
    rw [hw, wChar_wPsi_span ψ hα (hcop hc), hψ _ (sOf_mem_K1M hα (hcop hc)),
      omegaInf_mixedEmbedding ξI (coe_ne_zero hα)]
    have : kap K 𝔞 M hM (sOf α) = (kapInf K (sOf α), kf 𝔞 hM α) := rfl
    rw [this, hsplit, Circle.coe_mul, mul_comm]
    rfl
  have hω := isInfChar_omegaInf hξIc
  have hnorm : ∀ α : 𝓞 K.K, α ≠ 0 → mixedEmbedding.norm (mixedEmbedding K.K (α : K.K)) ≠ 0 := by
    intro α hα
    rw [norm_eq_norm]
    exact_mod_cast abs_ne_zero.2 ((Algebra.norm_ne_zero_iff (R := ℚ)).2 (coe_ne_zero hα))
  have hfcongr : ∀ α β : 𝓞 K.K, α ≠ 0 → β ≠ 0 → IsCoprime (Ideal.span {α}) 𝔪 →
      IsCoprime (Ideal.span {β}) 𝔪 → α - β ∈ 𝔪 → f α = f β := by
    intro α β hα hβ hαc hβc hαβ
    have h1 := kf_congr 𝔞 hM hα hβ (hcop hαc) (hcop hβc) (j := J) hαβ
    have h2 := hj _ (Hlev_anti M hM j h1)
    rw [map_mul, map_inv, mul_inv_eq_one] at h2
    exact h2
  have hfmul : ∀ α β : 𝓞 K.K, α ≠ 0 → β ≠ 0 → IsCoprime (Ideal.span {α}) 𝔪 →
      IsCoprime (Ideal.span {β}) 𝔪 → f (α * β) = f α * f β := by
    intro α β hα hβ hαc hβc
    have h1 := hGid (α * β) (mul_ne_zero hα hβ) (coprime_mul hαc hβc)
    have hsα : Ideal.span {α} ≠ (⊥ : Ideal (𝓞 K.K)) := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    have hsβ : Ideal.span {β} ≠ (⊥ : Ideal (𝓞 K.K)) := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    have e1 : (((α * β : 𝓞 K.K)) : K.K) = (α : K.K) * (β : K.K) := rfl
    rw [← Ideal.span_singleton_mul_span_singleton, wChar_mul w hsα hsβ, hGid α hα hαc,
      hGid β hβ hβc, e1, map_mul, hω.2.1 _ _ (hnorm α hα) (hnorm β hβ)] at h1
    have h0α : omegaInf ξI (mixedEmbedding K.K (α : K.K)) ≠ 0 := fun h => by
      have := hω.2.2 _ (hnorm α hα)
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have h0β : omegaInf ξI (mixedEmbedding K.K (β : K.K)) ≠ 0 := fun h => by
      have := hω.2.2 _ (hnorm β hβ)
      rw [h, norm_zero] at this
      exact zero_ne_one this
    apply Circle.ext
    rw [Circle.coe_mul]
    have h2 : ((f α : Circle) : ℂ) * ((f β : Circle) : ℂ) *
          (omegaInf ξI (mixedEmbedding K.K (α : K.K)) * omegaInf ξI (mixedEmbedding K.K (β : K.K)))
        = ((f (α * β) : Circle) : ℂ) *
          (omegaInf ξI (mixedEmbedding K.K (α : K.K)) * omegaInf ξI (mixedEmbedding K.K (β : K.K))) := by
      rw [← h1]; ring
    exact (mul_right_cancel₀ (mul_ne_zero h0α h0β) h2).symm
  obtain ⟨ωf, hωf⟩ := exists_mulChar h𝔪 f hfmul hfcongr
  have hG : EQ.IsGrossen K.K 𝔪 (wChar w) :=
    ⟨isIdealChar_wChar (wPsi_norm ψ), ωf, omegaInf ξI, hω, fun α hα hc => by
      rw [hGid α hα hc, hωf α hα hc]⟩
  have hN : ¬ EQ.IsNormPower K.K 𝔪 (wChar w) := by
    intro hNP
    have h1 := eq_one_of_normPower_of_nat h𝔪 (n := 1) one_pos (fun a ha hc => by
      have ha0 : a ≠ 0 := by omega
      have hne : (((a : ℕ) : 𝓞 K.K)) ≠ 0 := Nat.cast_ne_zero.2 ha0
      rw [pow_one, hw, wChar_wPsi_span ψ hne (hcop (coprime_span_nat hc)), sOf_natCast ha0,
        principalU_one, map_one, Circle.coe_one]) hNP
    have hψtp : ∀ 𝔓 : PrimeK K, ¬ aboveM K M 𝔓 → ψ (tp K 𝔓) = 1 := by
      intro 𝔓 hab
      have hnle : ¬ 𝔪 ≤ 𝔓.asIdeal := by
        intro hle
        apply hab
        have : (((M ^ J : ℕ) : ℕ) : 𝓞 K.K) ∈ 𝔓.asIdeal := modM_le_iff.1 hle
        rw [Nat.cast_pow] at this
        exact 𝔓.isPrime.mem_of_pow_mem _ this
      have h2 := h1 𝔓.asIdeal 𝔓.ne_bot (coprime_prime hnle)
      rw [wChar_prime, hw, wPsi, if_neg hab] at h2
      exact Circle.ext h2
    obtain ⟨I, hIJ, hI1⟩ := hne
    obtain ⟨S, hS, kk, hJeq⟩ :=
      exists_JkM (⟨I, ⟨hIJ.1, fun v hv => hIJ.2 v hv⟩⟩ : JM K M)
    have hI : I = ∏ i : S, tp K i.1 ^ kk i := by
      have := congrArg (fun u : JM K M => (u : (FI K)ˣ)) hJeq
      simp only at this
      rw [coe_JkM] at this
      exact this
    apply hI1
    rw [hI, map_prod]
    exact Finset.prod_eq_one fun i _ => by rw [map_zpow, hψtp i.1 (hS i.1 i.2), one_zpow]
  refine thick_of_weights hHM w (wPsi_norm ψ) (wPsi_tau ψ) h𝔪 hG hN (heckeSet K M ψ)
    (fun 𝔭 h => h.1) ?_
  intro 𝔭 hs hnot
  by_cases hMp : ((M : ℕ) : 𝓞 K.F) ∈ 𝔭.asIdeal
  · obtain ⟨hov, -⟩ := hs.choose_spec
    refine ⟨hs.choose, hov, ?_⟩
    rw [hw, wPsi, if_pos ((aboveM_iff_of_liesOver hov).2 hMp)]
    norm_num
  · have h1 : ¬ ∀ 𝔓 : PrimeK K, LiesOver K 𝔓 𝔭 →
        ((ψ (PFW.primeU K (tauPrime K 𝔓) / PFW.primeU K 𝔓) : Circle) : ℂ).re ≤ 1 / 2 :=
      fun h => hnot ⟨hs, hMp, h⟩
    push Not at h1
    obtain ⟨𝔓, hov, hgt⟩ := h1
    refine ⟨𝔓, hov, ?_⟩
    rw [hw, wPsi, if_neg (fun h => hMp ((aboveM_iff_of_liesOver hov).1 h)), tp_eq]
    exact hgt

end Field

end

end Hecke
end PartIV
end ArithmeticRigidity
