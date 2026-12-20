/-
# Part IV, Section `nc:sec:EQ`: the characters of `𝒢` as Grössencharacters of `K` modulo `(1)`

See the header of `EQEFinal.lean`. Here, for `K : CField`:

* `clsI A`: the class `φ(A) ∈ 𝒢` of a nonzero integral ideal `A` of `K`; multiplicative, trivial
  on principal ideals, `clsI 𝔓 = γ_𝔓`, and every `g ∈ 𝒢` is `clsI A / clsI B`;
* `ups e ψ A = ψ(e(clsI A))` for a character `ψ` of `𝒢` (`ψ : AddChar α ℂ`, `e : 𝒢 → α` an
  additive copy of `𝒢`; in the end `α = Additive 𝒢`);
  **`isGrossen_ups`**: it is a Grössencharacter modulo `(1)` (`ω_f = 1`, `ω_∞ = 1`);
  **`not_isNormPower_ups`**: it is not of the form `N^{it}` unless `ψ` is trivial (if
  `υ = N^{it}`, then `n^{itd} = 1` for all `n ≥ 1`, `d = [K : ℚ]`, hence
  `t d (log(n+1) - log n) ∈ 2πℤ` is `0` for `n > |t| d`, so `t = 0`);
* `heckeRem`, `heckeLog_eq`: `log L(s, υ) = ∑_𝔓 υ(𝔓) N𝔓^{-s} - R(s)`, `R` holomorphic on
  `Re s > 3/4`;
* **`charSum`**: from `HeckeL K.K` and `HeckeZeta K.K`,
  `∑_𝔓 ψ(γ_𝔓) N𝔓^{-s} = [ψ = 1] log(1/(s-1)) + E_ψ(s)` with `E_ψ` analytic at every point of
  `Re s ≥ 1`.
-/
import ArithmeticRigidity.PartIV.EQED1

open Filter Topology NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQE

open PartIII EQ EQS EQI

noncomputable section

attribute [local instance] numberField_K numberField_F

/-! ## The remainder `log(1 - w) + w` -/

section General

variable {k : Type} [Field k] [NumberField k]

theorem norm_log_one_add_sub_le {w : ℂ} (h : ‖w‖ ≤ 3 / 4) :
    ‖Complex.log (1 + w) - w‖ ≤ 2 * ‖w‖ ^ 2 := by
  have h1 := Complex.norm_log_one_add_sub_self_le (z := w) (by linarith)
  have h3 : (1 - ‖w‖)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ ≤ ‖w‖ ^ 2 * 4 := mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

variable (k) in
/-- `R(s) = ∑_𝔭 (log(1 - υ(𝔭) N𝔭^{-s}) + υ(𝔭) N𝔭^{-s})`. -/
def heckeRem (υ : Ideal (𝓞 k) → ℂ) (s : ℂ) : ℂ :=
  ∑' 𝔭 : HeightOneSpectrum (𝓞 k),
    (Complex.log (1 + -(υ 𝔭.asIdeal * nP k 𝔭 s)) - -(υ 𝔭.asIdeal * nP k 𝔭 s))

theorem norm_remTerm_le {υ : Ideal (𝓞 k) → ℂ} (hle : ∀ I, I ≠ ⊥ → ‖υ I‖ ≤ 1)
    (𝔭 : HeightOneSpectrum (𝓞 k)) {s : ℂ} (hs : 3 / 4 < s.re) :
    ‖-(υ 𝔭.asIdeal * nP k 𝔭 s)‖ ≤ 3 / 4 ∧
    ‖Complex.log (1 + -(υ 𝔭.asIdeal * nP k 𝔭 s)) - -(υ 𝔭.asIdeal * nP k 𝔭 s)‖ ≤
      2 * ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hN2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℕ) := by exact_mod_cast two_le_absNorm k 𝔭
  have h1 : ‖-(υ 𝔭.asIdeal * nP k 𝔭 s)‖ ≤ ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-s.re) := by
    rw [norm_neg, norm_mul, norm_nP]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hle _ 𝔭.ne_bot)
  have h2 := h1.trans (rpow_le_three_quarters k 𝔭 hs.le)
  refine ⟨h2, (norm_log_one_add_sub_le h2).trans ?_⟩
  have h3 : ‖-(υ 𝔭.asIdeal * nP k 𝔭 s)‖ ^ 2 ≤
      ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    calc ‖-(υ 𝔭.asIdeal * nP k 𝔭 s)‖ ^ 2
        ≤ (((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-s.re)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-s.re * 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  linarith

theorem differentiableOn_heckeRem {υ : Ideal (𝓞 k) → ℂ} (hle : ∀ I, I ≠ ⊥ → ‖υ I‖ ≤ 1) :
    DifferentiableOn ℂ (heckeRem k υ) {s : ℂ | 3 / 4 < s.re} := by
  refine Complex.differentiableOn_tsum_of_summable_norm
    ((summable_prime_rpow k (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2) (fun 𝔭 s hs => ?_)
    (isOpen_re_gt _) (fun 𝔭 s hs => (norm_remTerm_le hle 𝔭 hs).2)
  have hs' : 3 / 4 < s.re := hs
  have hw : DifferentiableAt ℂ (fun s => -(υ 𝔭.asIdeal * nP k 𝔭 s)) s :=
    ((differentiable_nP k 𝔭 s).const_mul _).neg
  have hmem : 1 + -(υ 𝔭.asIdeal * nP k 𝔭 s) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one
      (lt_of_le_of_lt (norm_remTerm_le hle 𝔭 hs').1 (by norm_num))
  exact ((((differentiableAt_const _).add hw).clog hmem).sub hw).differentiableWithinAt

theorem summable_prime_term {υ : Ideal (𝓞 k) → ℂ} (hle : ∀ I, I ≠ ⊥ → ‖υ I‖ ≤ 1) {s : ℂ}
    (hs : 1 < s.re) : Summable (fun 𝔭 : HeightOneSpectrum (𝓞 k) => υ 𝔭.asIdeal * nP k 𝔭 s) := by
  refine Summable.of_norm_bounded (summable_prime_rpow k hs) (fun 𝔭 => ?_)
  rw [norm_mul, norm_nP]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hle _ 𝔭.ne_bot)

/-- `log L(s, υ) = ∑_𝔭 υ(𝔭) N𝔭^{-s} - R(s)` for `Re s > 1`. -/
theorem heckeLog_eq {υ : Ideal (𝓞 k) → ℂ} (hle : ∀ I, I ≠ ⊥ → ‖υ I‖ ≤ 1) {s : ℂ}
    (hs : 1 < s.re) :
    heckeLog k υ s = ∑' 𝔭 : HeightOneSpectrum (𝓞 k), υ 𝔭.asIdeal * nP k 𝔭 s - heckeRem k υ s := by
  have h1 := summable_prime_term hle hs
  have h2 : Summable (fun 𝔭 : HeightOneSpectrum (𝓞 k) =>
      (Complex.log (1 + -(υ 𝔭.asIdeal * nP k 𝔭 s)) - -(υ 𝔭.asIdeal * nP k 𝔭 s))) :=
    Summable.of_norm_bounded
      ((summable_prime_rpow k (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2)
      (fun 𝔭 => (norm_remTerm_le hle 𝔭 (by linarith)).2)
  unfold heckeLog heckeRem
  rw [← h1.tsum_sub h2, ← tsum_neg]
  exact tsum_congr fun 𝔭 => by ring

end General

variable (K : CField)

/-! ## The class of an integral ideal in `𝒢` -/

/-- The class `φ(A) ∈ 𝒢` of a nonzero integral ideal of `K` (`1` for the zero ideal). -/
def clsI (A : Ideal (𝓞 K.K)) : Ggrp K := if h : A ≠ ⊥ then phi K (uI K A h) else 1

theorem clsI_of_ne {A : Ideal (𝓞 K.K)} (h : A ≠ ⊥) : clsI K A = phi K (uI K A h) := by
  unfold clsI; rw [dif_pos h]

theorem clsI_mul {A B : Ideal (𝓞 K.K)} (hA : A ≠ ⊥) (hB : B ≠ ⊥) :
    clsI K (A * B) = clsI K A * clsI K B := by
  rw [clsI_of_ne K hA, clsI_of_ne K hB, clsI_of_ne K (mul_ne_zero hA hB), ← map_mul]
  congr 1
  exact Units.ext (FractionalIdeal.coeIdeal_mul A B)

theorem clsI_top : clsI K ⊤ = 1 := by
  rw [clsI_of_ne K top_ne_bot]
  have : uI K ⊤ top_ne_bot = 1 := Units.ext (FractionalIdeal.coeIdeal_top _)
  rw [this, map_one]

theorem clsI_prime (𝔓 : PrimeK K) : clsI K 𝔓.asIdeal = gammaP K 𝔓 := clsI_of_ne K 𝔓.ne_bot

theorem clsI_span {α : 𝓞 K.K} (hα : α ≠ 0) : clsI K (Ideal.span {α}) = 1 := by
  have h0 : Ideal.span {α} ≠ (⊥ : Ideal (𝓞 K.K)) := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hα
  have hα' : (α : K.K) ≠ 0 := by exact_mod_cast hα
  rw [clsI_of_ne K h0]
  have : uI K (Ideal.span {α}) h0 = toPrincipalIdeal (𝓞 K.K) K.K (Units.mk0 (α : K.K) hα') := by
    apply Units.ext
    rw [coe_uI, coe_toPrincipalIdeal, FractionalIdeal.coeIdeal_span_singleton]
    rfl
  rw [this, phi_principal]

/-- Every element of `𝒢` is `clsI A / clsI B`. -/
theorem exists_clsI (g : Ggrp K) :
    ∃ A B : Ideal (𝓞 K.K), A ≠ ⊥ ∧ B ≠ ⊥ ∧ g * clsI K B = clsI K A := by
  obtain ⟨j, rfl⟩ := QuotientGroup.mk'_surjective _ g
  obtain ⟨I, rfl⟩ := phiJ_surjective K j
  obtain ⟨A, B, hA, hB, -, hIB⟩ := exists_coprime_rep K (I : FI K) I.ne_zero
  refine ⟨A, B, hA, hB, ?_⟩
  rw [clsI_of_ne K hA, clsI_of_ne K hB]
  show phi K I * phi K (uI K B hB) = phi K (uI K A hA)
  rw [← map_mul]
  congr 1
  exact Units.ext hIB

/-! ## Characters of `𝒢` -/

variable {α : Type} [AddCommGroup α] [Finite α] (e : Ggrp K → α)

theorem e_one (he : ∀ g h : Ggrp K, e (g * h) = e g + e h) : e 1 = 0 := by
  have h1 : (1 : Ggrp K) * 1 = 1 := mul_one (1 : Ggrp K)
  have h := he 1 1
  rw [h1] at h
  simpa using h

/-- `υ_ψ(A) = ψ(φ(A))`, for a character `ψ` of `𝒢`; the characters are those of an additive copy
`α` of `𝒢` (`e : 𝒢 → α` bijective, `e(gh) = e(g) + e(h)`; in the end `α = Additive 𝒢`). -/
def ups (ψ : AddChar α ℂ) (A : Ideal (𝓞 K.K)) : ℂ :=
  ψ (e (clsI K A))

theorem ups_mul (he : ∀ g h : Ggrp K, e (g * h) = e g + e h) (ψ : AddChar α ℂ) {A B : Ideal (𝓞 K.K)} (hA : A ≠ ⊥)
    (hB : B ≠ ⊥) : ups K e ψ (A * B) = ups K e ψ A * ups K e ψ B := by
  unfold ups
  rw [clsI_mul K hA hB, he, AddChar.map_add_eq_mul]

theorem ups_top (he : ∀ g h : Ggrp K, e (g * h) = e g + e h) (ψ : AddChar α ℂ) : ups K e ψ ⊤ = 1 := by
  unfold ups; rw [clsI_top, e_one K e he, AddChar.map_zero_eq_one]

theorem norm_ups (ψ : AddChar α ℂ) (A : Ideal (𝓞 K.K)) : ‖ups K e ψ A‖ = 1 := by
  unfold ups
  exact AddChar.norm_apply ψ _

theorem ups_span (he : ∀ g h : Ggrp K, e (g * h) = e g + e h) (ψ : AddChar α ℂ) {α : 𝓞 K.K} (hα : α ≠ 0) :
    ups K e ψ (Ideal.span {α}) = 1 := by
  unfold ups; rw [clsI_span K hα, e_one K e he, AddChar.map_zero_eq_one]

theorem ups_prime (ψ : AddChar α ℂ) (𝔓 : PrimeK K) :
    ups K e ψ 𝔓.asIdeal = ψ (e (gammaP K 𝔓)) := by
  unfold ups; rw [clsI_prime]

/-- `υ_ψ` is a Grössencharacter of `K` modulo `(1)`. -/
theorem isGrossen_ups (he : ∀ g h : Ggrp K, e (g * h) = e g + e h) (ψ : AddChar α ℂ) : IsGrossen K.K ⊤ (ups K e ψ) := by
  refine ⟨⟨fun A B hA hB => ups_mul K e he ψ hA hB, fun A _ => norm_ups K e ψ A⟩, 1, fun _ => 1,
    ⟨continuousOn_const, fun _ _ _ _ => by simp, fun _ _ => by simp⟩, fun α hα _ => ?_⟩
  rw [ups_span K e he ψ hα, mul_one]
  have hu : IsUnit (Ideal.Quotient.mk (⊤ : Ideal (𝓞 K.K)) α) := by
    have : Subsingleton (𝓞 K.K ⧸ (⊤ : Ideal (𝓞 K.K))) := Ideal.Quotient.subsingleton_iff.2 rfl
    exact isUnit_of_subsingleton _
  exact (MulChar.one_apply hu).symm

/-! ## `υ_ψ` is not of the form `N^{it}` -/

theorem log_eq_of_cpow_eq_one {N : ℕ} (hN : 0 < N) {t : ℝ}
    (h : ((N : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) = 1) :
    ∃ m : ℤ, Real.log N * t = m * (2 * Real.pi) := by
  have hN0 : ((N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Complex.cpow_def_of_ne_zero hN0, Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  have := congrArg Complex.im hm
  simpa [Complex.log_re] using this

theorem isCoprime_top (I : Ideal (𝓞 K.K)) : IsCoprime I (⊤ : Ideal (𝓞 K.K)) := by
  rw [← Ideal.one_eq_top]; exact isCoprime_one_right

/-- For a nontrivial character `ψ` of `𝒢`, `υ_ψ` is not of the form `N^{it}`. -/
theorem not_isNormPower_ups (he : ∀ g h : Ggrp K, e (g * h) = e g + e h)
    (hsurj : Function.Surjective e) {ψ : AddChar α ℂ} (hψ : ψ ≠ 0) :
    ¬ IsNormPower K.K ⊤ (ups K e ψ) := by
  rintro ⟨t, ht⟩
  set d := Module.finrank ℤ (𝓞 K.K) with hd'
  have hd : 0 < d := by rw [hd', RingOfIntegers.rank]; exact Module.finrank_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have key : ∀ n : ℕ, 0 < n → ∃ m : ℤ, (d : ℝ) * Real.log n * t = m * (2 * Real.pi) := by
    intro n hn
    have hn0 : ((n : ℕ) : 𝓞 K.K) ≠ 0 := by exact_mod_cast hn.ne'
    have h0 : Ideal.span {((n : ℕ) : 𝓞 K.K)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hn0
    have h1 := ht _ h0 (isCoprime_top K _)
    rw [ups_span K e he ψ hn0, Ideal.absNorm_span_natCast] at h1
    obtain ⟨m, hm⟩ := log_eq_of_cpow_eq_one (pow_pos hn d) h1.symm
    refine ⟨m, ?_⟩
    rw [← hm]; push_cast; rw [Real.log_pow]
  have ht0 : t = 0 := by
    by_contra ht0
    obtain ⟨n, hn⟩ := exists_nat_gt (|t| * d)
    have hnR : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    have hnpos : 0 < n := by exact_mod_cast hnR
    obtain ⟨m1, h1⟩ := key n hnpos
    obtain ⟨m2, h2⟩ := key (n + 1) (Nat.succ_pos n)
    push_cast at h2
    have hlog1 : 0 < Real.log ((n : ℝ) + 1) - Real.log n :=
      sub_pos.2 (Real.log_lt_log hnR (by linarith))
    have hlog2 : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
      rw [← Real.log_div (by positivity) hnR.ne']
      have := Real.log_le_sub_one_of_pos (x := ((n : ℝ) + 1) / n) (by positivity)
      have e : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
      linarith
    have hdiff : (d : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log n) * t =
        ((m2 - m1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
    have habs : |(d : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log n) * t| < 2 * Real.pi := by
      rw [abs_mul, abs_mul, abs_of_pos hdR, abs_of_pos hlog1]
      calc (d : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log n) * |t|
          ≤ (d : ℝ) * (1 / n) * |t| := by gcongr
        _ = |t| * d / n := by ring
        _ < 1 := by rw [div_lt_one hnR]; exact hn
        _ < 2 * Real.pi := by linarith [Real.pi_gt_three]
    rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at habs
    have hlt : |((m2 - m1 : ℤ) : ℝ)| < 1 := by
      by_contra hge
      push Not at hge
      nlinarith [Real.pi_gt_three]
    have hz : m2 - m1 = 0 := by
      have : |m2 - m1| < 1 := by exact_mod_cast hlt
      exact Int.abs_lt_one_iff.1 this
    rw [hz] at hdiff
    simp only [Int.cast_zero, zero_mul, mul_eq_zero] at hdiff
    rcases hdiff with (h | h) | h
    · exact hdR.ne' h
    · exact hlog1.ne' h
    · exact ht0 h
  have hone : ∀ A : Ideal (𝓞 K.K), A ≠ ⊥ → ups K e ψ A = 1 := by
    intro A hA
    rw [ht A hA (isCoprime_top K A), ht0]; simp
  apply hψ
  ext a
  obtain ⟨g, rfl⟩ := hsurj a
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_clsI K g
  have h1 := hone A hA
  have h2 := hone B hB
  unfold ups at h1 h2
  rw [← hAB, he, AddChar.map_add_eq_mul, h2, mul_one] at h1
  rw [AddChar.zero_apply]
  exact h1

/-! ## The sums `∑_𝔓 ψ(γ_𝔓) N𝔓^{-s}` -/

theorem heckeSeries_top (υ : Ideal (𝓞 K.K) → ℂ) (s : ℂ) :
    heckeSeries K.K ⊤ υ s = ∑' I, heckeTerm K.K υ s I := by
  unfold heckeSeries heckeTerm
  refine tsum_congr fun I => ?_
  simp [isCoprime_top K I]

/-- **The character sums over the primes of `K`**, from (H): for a character `ψ` of `𝒢`,
`∑_𝔓 ψ(γ_𝔓) N𝔓^{-s} = [ψ = 1] log(1/(s-1)) + E_ψ(s)`, `E_ψ` analytic at every point of
`Re s ≥ 1`. -/
theorem charSum (he : ∀ g h : Ggrp K, e (g * h) = e g + e h) (hsurj : Function.Surjective e)
    (hL : HeckeL K.K) (hZ : HeckeZeta K.K) (ψ : AddChar α ℂ) :
    ∃ E : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ E s) ∧ ∀ s : ℂ, 1 < s.re →
      ∑' 𝔓 : PrimeK K, ψ (e (gammaP K 𝔓)) * nP K.K 𝔓 s =
        (if ψ = 0 then -Complex.log (s - 1) else 0) + E s := by
  have hle : ∀ I : Ideal (𝓞 K.K), I ≠ ⊥ → ‖ups K e ψ I‖ ≤ 1 := fun I _ => (norm_ups K e ψ I).le
  have hmul : ∀ A B : Ideal (𝓞 K.K), A ≠ ⊥ → B ≠ ⊥ → ups K e ψ (A * B) = ups K e ψ A * ups K e ψ B :=
    fun A B hA hB => ups_mul K e he ψ hA hB
  have hsub : ∀ s : ℂ, 1 < s.re → s - 1 ≠ 0 := by
    intro s hs h0
    have : s.re = 1 := by rw [sub_eq_zero.1 h0]; simp
    linarith
  have hE0 : ∃ E0 : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ E0 s) ∧ ∀ s : ℂ, 1 < s.re →
      heckeLog K.K (ups K e ψ) s = (if ψ = 0 then -Complex.log (s - 1) else 0) + E0 s := by
    by_cases hψ : ψ = 0
    · have hups : heckeLog K.K (ups K e ψ) = heckeLog K.K (fun _ => 1) := by
        funext s; unfold heckeLog; simp [ups, hψ]
      obtain ⟨g0, hg0, hzeta, hne⟩ := hZ
      set ρ : ℂ := (dedekindZeta_residue K.K : ℂ) with hρ
      have hρ0 : ρ ≠ 0 := by rw [hρ]; exact_mod_cast dedekindZeta_residue_ne_zero K.K
      obtain ⟨L, hLa, hLΛ⟩ := log_extend (fun s => ρ + (s - 1) * g0 s)
        (fun s => Complex.log (s - 1) + heckeLog K.K (fun _ => 1) s)
        (fun s hs => analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul
          (hg0.analyticAt s)))
        (fun s hs => by
          by_cases h1 : s = 1
          · rw [h1]; simpa using hρ0
          · have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
            have := hne s hs h1
            intro h0
            apply this
            have e : ρ / (s - 1) + g0 s = (ρ + (s - 1) * g0 s) / (s - 1) := by field_simp
            rw [e, h0, zero_div])
        (fun s hs => by
          have hs' : 1 < s.re := hs
          refine DifferentiableWithinAt.add ?_
            (differentiableOn_heckeLog (k := K.K) (υ := fun _ => 1) (fun _ _ => by simp) s hs)
          refine (DifferentiableAt.clog ((differentiableAt_id).sub (differentiableAt_const _)) ?_
            ).differentiableWithinAt
          rw [Complex.mem_slitPlane_iff]; left; simp; linarith)
        (fun s hs => by
          rw [Complex.exp_add, Complex.exp_log (hsub s hs), ← dedekindZeta_eq_exp hs, hzeta s hs]
          have := hsub s hs
          field_simp)
      refine ⟨L, hLa, fun s hs => ?_⟩
      rw [if_pos hψ, hups, hLΛ s hs]; ring
    · obtain ⟨L, hLd, hLeq, hLne⟩ := hL ⊤ (ups K e ψ) top_ne_bot (isGrossen_ups K e he ψ)
        (not_isNormPower_ups K e he hsurj hψ)
      obtain ⟨E0, hEa, hEΛ⟩ := log_extend L (heckeLog K.K (ups K e ψ))
        (fun s _ => hLd.analyticAt s) (fun s hs => hLne s hs) (differentiableOn_heckeLog hle)
        (fun s hs => by
          rw [hLeq s hs, heckeSeries_top, (hecke_euler hmul (ups_top K e he ψ) hle hs).2]; rfl)
      exact ⟨E0, hEa, fun s hs => by rw [if_neg hψ, zero_add, hEΛ s hs]⟩
  obtain ⟨E0, hE0a, hE0⟩ := hE0
  refine ⟨fun s => E0 s + heckeRem K.K (ups K e ψ) s, fun s hs => (hE0a s hs).add
    ((differentiableOn_heckeRem hle).analyticAt
      ((isOpen_re_gt _).mem_nhds (by show 3 / 4 < s.re; linarith))), fun s hs => ?_⟩
  have h := heckeLog_eq hle hs
  have e : ∑' 𝔓 : PrimeK K, ψ (e (gammaP K 𝔓)) * nP K.K 𝔓 s =
      ∑' 𝔓 : PrimeK K, ups K e ψ 𝔓.asIdeal * nP K.K 𝔓 s :=
    tsum_congr fun 𝔓 => by rw [ups_prime]
  rw [e]
  rw [hE0 s hs] at h
  linear_combination -h

end
end EQE
end PartIV
end ArithmeticRigidity
