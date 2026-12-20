import ArithmeticRigidity.PartIV.HeckeChar
import ArithmeticRigidity.PartIV.SieveWindow

/-!
# `Sieve.WindowsExist K` from `HeckeMertensWeak K.K`

Class group characters are Grössencharacters mod `(1)` (`isGrossen_clChar`,
`not_normPower_clChar`); `principal_mertens`: principal primes have mass
`≥ (1/2h) log log y - C`; `windowsExist`. No hypotheses left; no issues.
-/

open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace Hecke

open PartIII Sieve PF PFC HeightOneSpectrum

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## Class group characters, and the principal primes -/

section Generic

variable {k : Type} [Field k] [NumberField k]

/-- The class of a prime. -/
def cl (𝔓 : HeightOneSpectrum (𝓞 k)) : ClassGroup (𝓞 k) :=
  ClassGroup.mk0 ⟨𝔓.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔓.ne_bot⟩

theorem cl_eq_one_iff (𝔓 : HeightOneSpectrum (𝓞 k)) :
    cl 𝔓 = 1 ↔ Submodule.IsPrincipal 𝔓.asIdeal := ClassGroup.mk0_eq_one_iff _

/-- A character of the class group as a function on ideals. -/
def clChar (χ : ClassGroup (𝓞 k) →* ℂˣ) (𝔠 : Ideal (𝓞 k)) : ℂ :=
  if h : 𝔠 ≠ 0 then ((χ (ClassGroup.mk0 ⟨𝔠, mem_nonZeroDivisors_of_ne_zero h⟩) : ℂˣ) : ℂ) else 1

theorem clChar_of_ne (χ : ClassGroup (𝓞 k) →* ℂˣ) {𝔠 : Ideal (𝓞 k)} (h : 𝔠 ≠ 0) :
    clChar χ 𝔠 = ((χ (ClassGroup.mk0 ⟨𝔠, mem_nonZeroDivisors_of_ne_zero h⟩) : ℂˣ) : ℂ) := by
  unfold clChar; rw [dif_pos h]

theorem clChar_prime (χ : ClassGroup (𝓞 k) →* ℂˣ) (𝔓 : HeightOneSpectrum (𝓞 k)) :
    clChar χ 𝔓.asIdeal = ((χ (cl 𝔓) : ℂˣ) : ℂ) := clChar_of_ne χ 𝔓.ne_bot

theorem isGrossen_clChar (χ : ClassGroup (𝓞 k) →* ℂˣ) : EQ.IsGrossen k ⊤ (clChar χ) := by
  refine ⟨⟨fun 𝔠 𝔡 h𝔠 h𝔡 => ?_, fun 𝔠 h𝔠 => ?_⟩, 1, fun _ => 1, isInfChar_one, fun α hα hc => ?_⟩
  · rw [clChar_of_ne χ (mul_ne_zero h𝔠 h𝔡), clChar_of_ne χ h𝔠, clChar_of_ne χ h𝔡, ← Units.val_mul,
      ← map_mul, ← map_mul]
    rfl
  · rw [clChar_of_ne χ h𝔠]; exact norm_char χ _
  · have hne : Ideal.span {α} ≠ (0 : Ideal (𝓞 k)) := by
      rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    rw [clChar_of_ne χ hne, one_apply_of_coprime hc, one_mul,
      (ClassGroup.mk0_eq_one_iff _).2 ⟨⟨α, rfl⟩⟩, map_one, Units.val_one]

theorem not_normPower_clChar {χ : ClassGroup (𝓞 k) →* ℂˣ} (hχ : χ ≠ 1) :
    ¬ EQ.IsNormPower k ⊤ (clChar χ) := by
  intro hN
  have hpow : ∀ 𝔠 : Ideal (𝓞 k), 𝔠 ≠ ⊥ → IsCoprime 𝔠 ⊤ →
      clChar χ 𝔠 ^ Nat.card (ClassGroup (𝓞 k)) = 1 := fun 𝔠 h𝔠 _ => by
    rw [clChar_of_ne χ h𝔠, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one,
      Units.val_one]
  have h1 := eq_one_of_normPower_of_pow (by simp) Nat.card_pos hpow hN
  apply hχ
  refine MonoidHom.ext fun g => ?_
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective g
  have hI : (I : Ideal (𝓞 k)) ≠ 0 := nonZeroDivisors.coe_ne_zero I
  have := h1 I hI (Ideal.isCoprime_iff_sup_eq.2 (by simp))
  rw [clChar_of_ne χ hI] at this
  exact Units.ext this

variable (k)

/-- **Mertens' theorem for the principal primes** (lower bound): with `h` the class number,
`h ∑_{N𝔓 ≤ y, 𝔓 principal} 1/N𝔓 ≥ ½ log log y - C`. (The true constant is `1`; `½` comes from
using only `o(log log y)` for the characters `χ ≠ 1`.) -/
theorem principal_mertens (h : HeckeMertensWeak k) : ∃ C' : ℝ, ∀ y : ℝ, 3 ≤ y →
    1 / 2 * Real.log (Real.log y) - C' ≤ (Nat.card (ClassGroup (𝓞 k)) : ℝ) *
      ∑ 𝔓 ∈ (primesUpTo k y).filter (fun 𝔓 => cl 𝔓 = 1), 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) := by
  obtain ⟨C, hC⟩ := h.1
  set E := (Finset.univ : Finset (ClassGroup (𝓞 k) →* ℂˣ)).erase 1 with hE
  set ε : ℝ := 1 / (2 * (E.card + 1)) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hex : ∀ χ : ClassGroup (𝓞 k) →* ℂˣ, ∃ c : ℝ, χ ≠ 1 → ∀ y : ℝ, 3 ≤ y →
      ‖∑ 𝔓 ∈ primesUpTo k y, ((χ (cl 𝔓) : ℂˣ) : ℂ) / ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℂ)‖
        ≤ ε * Real.log (Real.log y) + c := by
    intro χ
    by_cases hχ : χ = 1
    · exact ⟨0, fun h => absurd hχ h⟩
    · obtain ⟨c, hc⟩ := h.2 ⊤ (clChar χ) (by simp) (isGrossen_clChar χ) (not_normPower_clChar hχ)
        ε hε0
      refine ⟨c, fun _ y hy => ?_⟩
      have := hc y hy
      rw [Finset.filter_true_of_mem (fun 𝔓 _ h => 𝔓.isPrime.ne_top (top_le_iff.1 h))] at this
      simp_rw [clChar_prime] at this
      exact this
  choose c hc using hex
  refine ⟨C + ∑ χ ∈ E, c χ, fun y hy => ?_⟩
  have hL0 := zero_le_loglog hy
  set T := primesUpTo k y with hT
  set S : (ClassGroup (𝓞 k) →* ℂˣ) → ℂ := fun χ =>
    ∑ 𝔓 ∈ T, ((χ (cl 𝔓) : ℂˣ) : ℂ) / ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℂ) with hS
  have h1 : ∑ χ : ClassGroup (𝓞 k) →* ℂˣ, S χ
      = (((Nat.card (ClassGroup (𝓞 k)) : ℝ) *
        ∑ 𝔓 ∈ T.filter (fun 𝔓 => cl 𝔓 = 1), 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) : ℝ) : ℂ) := by
    rw [hS, Finset.sum_comm]
    simp_rw [← Finset.sum_div, sum_char]
    rw [Finset.mul_sum, Finset.sum_filter]
    push_cast
    refine Finset.sum_congr rfl fun 𝔓 _ => ?_
    split_ifs
    · rw [mul_one_div]; push_cast; rfl
    · simp
  have h2 : ∑ χ : ClassGroup (𝓞 k) →* ℂˣ, S χ = S 1 + ∑ χ ∈ E, S χ :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have h3 : S 1 = ((∑ 𝔓 ∈ T, 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) : ℝ) : ℂ) := by
    rw [hS]; simp only [MonoidHom.one_apply, Units.val_one]
    push_cast; rfl
  have h4 : ‖∑ χ ∈ E, S χ‖ ≤ 1 / 2 * Real.log (Real.log y) + ∑ χ ∈ E, c χ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun χ hχ =>
      hc χ (Finset.ne_of_mem_erase hχ) y hy).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have : (E.card : ℝ) * (ε * Real.log (Real.log y)) ≤ 1 / 2 * Real.log (Real.log y) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hL0
      rw [hε, mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have h5 := congrArg Complex.re (h1.symm.trans h2)
  rw [Complex.ofReal_re, Complex.add_re, h3, Complex.ofReal_re] at h5
  rw [h5]
  have h6 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h4)).1
  have h7 := (abs_le.1 (hC y hy)).1
  linarith

end Generic

/-! ## Windows -/

section Field

attribute [local instance] numberField_K numberField_F

variable (K : CField)

theorem exists_large (A : ℝ) : ∃ y : ℝ, 3 ≤ y ∧ A ≤ Real.log (Real.log y) := by
  refine ⟨Real.exp (Real.exp (max A 2)), ?_, ?_⟩
  · have h1 := Real.add_one_le_exp (max A 2)
    have h2 := Real.add_one_le_exp (Real.exp (max A 2))
    have := le_max_right A 2
    linarith
  · rw [Real.log_exp, Real.log_exp]; exact le_max_left _ _

theorem sum_union_le' {ι : Type*} (X Y : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ X ∪ Y, f i ≤ ∑ i ∈ X, f i + ∑ i ∈ Y, f i := by
  rw [← Finset.sum_union_inter]
  linarith [Finset.sum_nonneg (fun i (_ : i ∈ X ∩ Y) => hf i)]

variable {K}

/-- A prime of `K` that is not `τ`-stable has the norm of the prime of `F` below it. -/
theorem absNorm_eq_qv_below {𝔓 : PrimeK K} (hns : ¬ IsConjStablePrime K 𝔓) :
    Ideal.absNorm 𝔓.asIdeal = qv K (Mert.below 𝔓) := by
  obtain ⟨π₁, π₂, hπ⟩ := Asm2.splitPair K
  have hs : IsSplitPrime K (Mert.below 𝔓) := ⟨𝔓, Mert.below_liesOver 𝔓, hns⟩
  obtain ⟨-, hov, hn1, hn2⟩ := hπ _ hs
  rcases (hov 𝔓).1 (Mert.below_liesOver 𝔓) with e | e
  · rw [← hn1]; exact congrArg (fun 𝔔 : PrimeK K => Ideal.absNorm 𝔔.asIdeal) e
  · rw [← hn2]; exact congrArg (fun 𝔔 : PrimeK K => Ideal.absNorm 𝔔.asIdeal) e

/-- A finite set of principal, not `τ`-stable primes of `K` with norms in `[P₁, y]` gives a
window of at least half its mass. -/
theorem exists_window {P₁ y : ℝ} (hP₁ : 5 ≤ P₁) (Q : Finset (PrimeK K))
    (hQ : ∀ 𝔓 ∈ Q, cl 𝔓 = 1 ∧ ¬ IsConjStablePrime K 𝔓 ∧
      P₁ ≤ (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ y) :
    ∃ W : Window K, W.P1 = P₁ ∧
      ∑ 𝔓 ∈ Q, 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ 2 * W.mass := by
  obtain ⟨π₁, π₂, hπ⟩ := Asm2.splitPair K
  have hspan : ∀ 𝔓 : PrimeK K, cl 𝔓 = 1 → ∃ ϖ : 𝓞 K.K, 𝔓.asIdeal = Ideal.span {ϖ} :=
    fun 𝔓 h => ((cl_eq_one_iff 𝔓).1 h).principal
  set gen : PrimeF K → 𝓞 K.K := fun 𝔭 =>
    if hh : ∃ 𝔓 ∈ Q, Mert.below 𝔓 = 𝔭 then
      (hspan hh.choose (hQ _ hh.choose_spec.1).1).choose else 0 with hgen
  have key : ∀ 𝔭 ∈ Q.image Mert.below, ∃ 𝔓 ∈ Q, Mert.below 𝔓 = 𝔭 ∧
      𝔓.asIdeal = Ideal.span {gen 𝔭} := by
    intro 𝔭 h𝔭
    have hh : ∃ 𝔓 ∈ Q, Mert.below 𝔓 = 𝔭 := Finset.mem_image.1 h𝔭
    refine ⟨hh.choose, hh.choose_spec.1, hh.choose_spec.2, ?_⟩
    have : gen 𝔭 = (hspan hh.choose (hQ _ hh.choose_spec.1).1).choose := by
      rw [hgen]; simp only; rw [dif_pos hh]
    rw [this]
    exact (hspan hh.choose (hQ _ hh.choose_spec.1).1).choose_spec
  have hqv : ∀ 𝔓 ∈ Q, Ideal.absNorm 𝔓.asIdeal = qv K (Mert.below 𝔓) := fun 𝔓 h =>
    absNorm_eq_qv_below (hQ 𝔓 h).2.1
  refine ⟨{ primes := Q.image Mert.below, gen := gen, P1 := P₁, P2 := y, hP1 := hP₁,
            split := ?_, principal := ?_, norm_gen := ?_, le_norm := ?_, norm_le := ?_ }, rfl, ?_⟩
  · intro 𝔭 h𝔭
    obtain ⟨𝔓, hm, he, -⟩ := key 𝔭 h𝔭
    exact ⟨𝔓, he ▸ Mert.below_liesOver 𝔓, (hQ 𝔓 hm).2.1⟩
  · intro 𝔭 h𝔭
    obtain ⟨𝔓, hm, he, hsp⟩ := key 𝔭 h𝔭
    exact ⟨𝔓, he ▸ Mert.below_liesOver 𝔓, hsp⟩
  · intro 𝔭 h𝔭
    obtain ⟨𝔓, hm, he, hsp⟩ := key 𝔭 h𝔭
    rw [prod_norm_embeddings', ← Algebra.coe_norm_int]
    have h1 : ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℤ) = |Algebra.norm ℤ (gen 𝔭)| := by
      rw [hsp, Ideal.absNorm_span_singleton, Int.natCast_natAbs]
    have h2 : ((qv K 𝔭 : ℕ) : ℤ) = |Algebra.norm ℤ (gen 𝔭)| := by
      rw [← h1, hqv 𝔓 hm, he]
    have h3 := congrArg (Int.cast : ℤ → ℝ) h2
    push_cast at h3 ⊢
    exact h3.symm
  · intro 𝔭 h𝔭
    obtain ⟨𝔓, hm, he, -⟩ := key 𝔭 h𝔭
    rw [← he, ← hqv 𝔓 hm]; exact (hQ 𝔓 hm).2.2.1
  · intro 𝔭 h𝔭
    obtain ⟨𝔓, hm, he, -⟩ := key 𝔭 h𝔭
    rw [← he, ← hqv 𝔓 hm]; exact (hQ 𝔓 hm).2.2.2
  · unfold Window.mass
    simp only
    rw [← Finset.sum_fiberwise_of_maps_to (g := Mert.below)
      (fun 𝔓 h => Finset.mem_image_of_mem _ h), Finset.mul_sum]
    refine Finset.sum_le_sum fun 𝔭 h𝔭 => ?_
    obtain ⟨𝔓₀, hm₀, he₀, -⟩ := key 𝔭 h𝔭
    have hs : IsSplitPrime K 𝔭 := ⟨𝔓₀, he₀ ▸ Mert.below_liesOver 𝔓₀, (hQ 𝔓₀ hm₀).2.1⟩
    obtain ⟨-, hov, -, -⟩ := hπ 𝔭 hs
    have hterm : ∀ 𝔓 ∈ Q.filter (fun 𝔓 => Mert.below 𝔓 = 𝔭),
        1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) = 1 / (qv K 𝔭 : ℝ) := by
      intro 𝔓 h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      rw [hqv 𝔓 h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hsub : Q.filter (fun 𝔓 => Mert.below 𝔓 = 𝔭) ⊆ {π₁ 𝔭, π₂ 𝔭} := by
      intro 𝔓 h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact (hov 𝔓).1 (h2 ▸ Mert.below_liesOver 𝔓)
    have hcard : ((Q.filter (fun 𝔓 => Mert.below 𝔓 = 𝔭)).card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two
    exact mul_le_mul_of_nonneg_right hcard (by positivity)

variable (K)

/-- **`Sieve.WindowsExist` from `HeckeMertens`.** -/
theorem windowsExist (h : HeckeMertensWeak K.K) : WindowsExist K := by
  intro P₁ hP₁ ϰ₀
  obtain ⟨C', hC'⟩ := principal_mertens K.K h
  obtain ⟨Cs, hCs0, hCs⟩ := Mert.sum_stable_le K
  set f : PrimeK K → ℝ := fun 𝔓 => 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) with hf
  have hf0 : ∀ 𝔓, 0 ≤ f 𝔓 := fun 𝔓 => by rw [hf]; positivity
  set hcl : ℝ := (Nat.card (ClassGroup (𝓞 K.K)) : ℝ) with hhcl
  have hcl0 : 0 < hcl := by rw [hhcl]; exact_mod_cast Nat.card_pos
  set T₀ := primesUpTo K.K P₁ with hT₀
  set m₀ := ∑ 𝔓 ∈ T₀, f 𝔓 with hm₀
  obtain ⟨y, hy3, hy⟩ := exists_large (2 * (hcl * (2 * ϰ₀ + Cs + m₀) + C'))
  set T := primesUpTo K.K y with hT
  set A := T.filter (fun 𝔓 => cl 𝔓 = 1) with hA
  have hAs : 2 * ϰ₀ + Cs + m₀ ≤ ∑ 𝔓 ∈ A, f 𝔓 := by
    have h1 := hC' y hy3
    have h2 : hcl * (2 * ϰ₀ + Cs + m₀) ≤ hcl * ∑ 𝔓 ∈ A, f 𝔓 := by linarith
    exact le_of_mul_le_mul_left h2 hcl0
  set Q := A.filter (fun 𝔓 => ¬ IsConjStablePrime K 𝔓 ∧ P₁ ≤ (Ideal.absNorm 𝔓.asIdeal : ℝ))
    with hQdef
  have hQs : 2 * ϰ₀ ≤ ∑ 𝔓 ∈ Q, f 𝔓 := by
    have hsub : A ⊆ (Q ∪ A.filter (fun 𝔓 => IsConjStablePrime K 𝔓)) ∪ T₀ := by
      intro 𝔓 h𝔓
      by_cases h1 : IsConjStablePrime K 𝔓
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h𝔓, h1⟩))
      · by_cases h2 : P₁ ≤ (Ideal.absNorm 𝔓.asIdeal : ℝ)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.2 ⟨h𝔓, h1, h2⟩))
        · exact Finset.mem_union_right _ ((mem_primesUpTo K.K).2 (le_of_not_ge h2))
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun 𝔓 _ _ => hf0 𝔓)
    have h2 := sum_union_le' (Q ∪ A.filter (fun 𝔓 => IsConjStablePrime K 𝔓)) T₀ f hf0
    have h3 := sum_union_le' Q (A.filter (fun 𝔓 => IsConjStablePrime K 𝔓)) f hf0
    have h4 := hCs (A.filter (fun 𝔓 => IsConjStablePrime K 𝔓))
      (fun 𝔓 h => (Finset.mem_filter.1 h).2)
    linarith
  have hQ : ∀ 𝔓 ∈ Q, cl 𝔓 = 1 ∧ ¬ IsConjStablePrime K 𝔓 ∧
      P₁ ≤ (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ y := by
    intro 𝔓 h𝔓
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 h𝔓
    obtain ⟨h4, h5⟩ := Finset.mem_filter.1 h1
    exact ⟨h5, h2, h3, (mem_primesUpTo K.K).1 h4⟩
  obtain ⟨W, hW1, hW2⟩ := exists_window hP₁ Q hQ
  exact ⟨W, hW1, by linarith⟩

end Field

end

end Hecke
end PartIV
end ArithmeticRigidity
