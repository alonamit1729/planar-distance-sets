/-
# Part IV, Section `nc:sec:EQ`: Lemma `nc:lem:dirichlet`(b) (package `EQE`)

See the header of `EQEFinal.lean`. Here, from (D), (H):

* `cop`: the restriction of a character to the ideals prime to `𝔣`, extended by `0`;
* `log_inert`: `log(1 - w) + log(1 + w) = log(1 - w²)` for `‖w‖ < 1`;
* `twist_analytic`: if `υ` and `ξ` are Grössencharacters modulo `𝔣₁`, `𝔣₂`, not of the form
  `N^{it}`, with `ξ(𝔭) = υ(𝔭) χ(𝔭)` at the primes (`χ(𝔭) = -1` at inert primes, `1` otherwise), then
  `∑_{𝔫 ∈ S prime to V} υ(𝔫) N𝔫^{-s}` continues analytically to `Re s ≥ 1`
  (its square is `L(s, υ) L(s, ξ) e^{R(s)}`, `R` holomorphic on `Re s > 3/4`);
* `chiF_prime`: the values of `EQO.chiF` at the primes;
* **`dirichletB`**: Lemma `nc:lem:dirichlet`(b).
-/
import ArithmeticRigidity.PartIV.EQEDirA
import ArithmeticRigidity.PartIV.EQEDirC
import ArithmeticRigidity.PartIV.EQELog
import ArithmeticRigidity.PartIV.EQOHasseC

open Filter Topology NumberField IsDedekindDomain
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace EQE

open PartIII EQ EQS EQI

noncomputable section

attribute [local instance] numberField_K numberField_F

/-! ## General lemmas -/

section General

variable {k : Type} [Field k] [NumberField k]

/-- The restriction of `υ` to the ideals prime to `𝔣`, extended by `0`. -/
def cop (𝔣 : Ideal (𝓞 k)) (υ : Ideal (𝓞 k) → ℂ) (I : Ideal (𝓞 k)) : ℂ :=
  if IsCoprime I 𝔣 then υ I else 0

theorem cop_mul {𝔣 : Ideal (𝓞 k)} {υ : Ideal (𝓞 k) → ℂ}
    (hmul : ∀ I J : Ideal (𝓞 k), I ≠ ⊥ → J ≠ ⊥ → υ (I * J) = υ I * υ J) (I J : Ideal (𝓞 k))
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : cop 𝔣 υ (I * J) = cop 𝔣 υ I * cop 𝔣 υ J := by
  unfold cop
  by_cases h1 : IsCoprime I 𝔣
  · by_cases h2 : IsCoprime J 𝔣
    · rw [if_pos h1, if_pos h2, if_pos (h1.mul_left h2), hmul I J hI hJ]
    · rw [if_neg h2, if_neg (fun h => h2 (IsCoprime.of_mul_left_right h)), mul_zero]
  · rw [if_neg h1, if_neg (fun h => h1 (IsCoprime.of_mul_left_left h)), zero_mul]

theorem cop_top {𝔣 : Ideal (𝓞 k)} {υ : Ideal (𝓞 k) → ℂ} (h1 : υ ⊤ = 1) : cop 𝔣 υ ⊤ = 1 := by
  unfold cop
  rw [if_pos (by rw [← Ideal.one_eq_top]; exact isCoprime_one_left), h1]

theorem norm_cop_le {𝔣 : Ideal (𝓞 k)} {υ : Ideal (𝓞 k) → ℂ} (hle : ∀ I, I ≠ ⊥ → ‖υ I‖ ≤ 1)
    (I : Ideal (𝓞 k)) (hI : I ≠ ⊥) : ‖cop 𝔣 υ I‖ ≤ 1 := by
  unfold cop
  split_ifs
  · exact hle I hI
  · rw [norm_zero]; exact zero_le_one

theorem heckeSeries_eq_cop (𝔣 : Ideal (𝓞 k)) (υ : Ideal (𝓞 k) → ℂ) (s : ℂ) :
    heckeSeries k 𝔣 υ s = ∑' I, heckeTerm k (cop 𝔣 υ) s I := by
  unfold heckeSeries heckeTerm cop
  refine tsum_congr fun I => ?_
  by_cases h0 : I = ⊥
  · simp [h0]
  · by_cases h1 : IsCoprime I 𝔣 <;> simp [h0, h1]

theorem cop_prime {𝔣 : Ideal (𝓞 k)} (υ : Ideal (𝓞 k) → ℂ) (𝔭 : HeightOneSpectrum (𝓞 k))
    (h : ¬ 𝔣 ≤ 𝔭.asIdeal) : cop 𝔣 υ 𝔭.asIdeal = υ 𝔭.asIdeal := by
  unfold cop
  rw [if_pos]
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  exact h (le_sup_right.trans (le_of_eq (𝔭.isMaximal.eq_of_le hne le_sup_left).symm))

theorem idealChar_top {υ : Ideal (𝓞 k) → ℂ} (h : IsIdealChar k υ) : υ ⊤ = 1 := by
  have h1 := h.1 ⊤ ⊤ (by simp) (by simp)
  have h2 : υ (⊤ : Ideal (𝓞 k)) ≠ 0 := by
    intro h0
    have := h.2 ⊤ (by simp)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  rw [Ideal.top_mul] at h1
  exact (mul_eq_left₀ h2).1 h1.symm

theorem log_inert {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.log (1 + -w) + Complex.log (1 + - -w) = Complex.log (1 + -w ^ 2) := by
  have hre : |w.re| < 1 := (Complex.abs_re_le_norm w).trans_lt hw
  have hx : 0 < ((1 : ℂ) + -w).re := by simp; linarith [(abs_lt.1 hre).2]
  have hy : 0 < ((1 : ℂ) + - -w).re := by simp; linarith [(abs_lt.1 hre).1]
  have hx0 : (1 : ℂ) + -w ≠ 0 := fun h => by rw [h] at hx; simp at hx
  have hy0 : (1 : ℂ) + - -w ≠ 0 := fun h => by rw [h] at hy; simp at hy
  have ax := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
  have ay := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hy))
  rw [← (Complex.log_mul_eq_add_log_iff hx0 hy0).2 ⟨by linarith [ax.1, ay.1], by linarith [ax.2, ay.2]⟩]
  congr 1
  ring

end General

variable (K : CField) (V : Finset (PrimeF K)) (a : PrimeF K → ℕ)

/-! ## The comparison of the Euler factors -/

/-- `log(1 - (c N𝔭^{-s})^m)`. -/
def lg (c : ℂ) (𝔭 : PrimeF K) (m : ℕ) (s : ℂ) : ℂ := Complex.log (1 + -(c * nP K.F 𝔭 s) ^ m)

theorem norm_cnP_le {c : ℂ} (hc : ‖c‖ ≤ 1) (𝔭 : PrimeF K) {m : ℕ} (hm : m ≠ 0) {s : ℂ}
    (hs : 0 ≤ s.re) :
    ‖-(c * nP K.F 𝔭 s) ^ m‖ ≤ (((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-s.re)) ^ m ∧
    ‖-(c * nP K.F 𝔭 s) ^ m‖ ≤ ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-s.re) := by
  have h := norm_neg_nP_pow_le K.F 𝔭 hm s hs
  have h1 : ‖-(c * nP K.F 𝔭 s) ^ m‖ ≤ ‖-(nP K.F 𝔭 s) ^ m‖ := by
    rw [norm_neg, norm_neg, mul_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hc)
  exact ⟨h1.trans h.1, h1.trans h.2⟩

theorem norm_lg_le {c : ℂ} (hc : ‖c‖ ≤ 1) (𝔭 : PrimeF K) {m : ℕ} (hm : m ≠ 0) {s : ℂ}
    (hs : 3 / 4 < s.re) :
    ‖lg K c 𝔭 m s‖ ≤ 3 * (((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-s.re)) ^ m ∧
    ‖lg K c 𝔭 m s‖ ≤ 9 / 4 := by
  have h := norm_cnP_le K hc 𝔭 hm (s := s) (by linarith)
  have h34 := h.2.trans (rpow_le_three_quarters K.F 𝔭 hs.le)
  have := norm_log_one_add_le h34
  exact ⟨this.trans (by linarith [h.1]), this.trans (by linarith)⟩

theorem differentiableOn_lg {c : ℂ} (hc : ‖c‖ ≤ 1) (𝔭 : PrimeF K) {m : ℕ} (hm : m ≠ 0) :
    DifferentiableOn ℂ (lg K c 𝔭 m) {s : ℂ | 3 / 4 < s.re} := by
  intro s hs
  have hs' : 3 / 4 < s.re := hs
  have hmem : 1 + -(c * nP K.F 𝔭 s) ^ m ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one (lt_of_le_of_lt
      ((norm_cnP_le K hc 𝔭 hm (by linarith)).2.trans
        (rpow_le_three_quarters K.F 𝔭 hs'.le)) (by norm_num))
  exact (((differentiableAt_const _).add
    ((((differentiable_nP K.F 𝔭 s).const_mul c).pow m).neg)).clog hmem).differentiableWithinAt

variable (υ ξ : Ideal (𝓞 K.F) → ℂ) (𝔣1 𝔣2 : Ideal (𝓞 K.F))

/-- `υ(𝔭)` for `𝔭 ∉ V`, `0` for `𝔭 ∈ V`. -/
def cV (𝔭 : PrimeF K) : ℂ := if 𝔭 ∈ V then 0 else υ 𝔭.asIdeal

theorem saA_eq (s : ℂ) (𝔭 : PrimeF K) :
    saA K V υ s 𝔭 = (cV K V υ 𝔭 * nP K.F 𝔭 s) ^ mD K 𝔭 := by
  unfold saA cV
  split_ifs
  · rw [zero_mul, zero_pow (mD_ne_zero K 𝔭)]
  · rfl

/-- The term at `𝔭` of `2 log ∑_{𝔫} υ(𝔫) N𝔫^{-s} - log L(s, υ) - log L(s, ξ)`. -/
def rT (𝔭 : PrimeF K) (s : ℂ) : ℂ :=
  -2 * lg K (cV K V υ 𝔭) 𝔭 (mD K 𝔭) s + lg K (cop 𝔣1 υ 𝔭.asIdeal) 𝔭 1 s +
    lg K (cop 𝔣2 ξ 𝔭.asIdeal) 𝔭 1 s

/-- The majorant of `rT` on `Re s > 3/4`. -/
def uT (𝔭 : PrimeF K) : ℝ :=
  3 * ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) +
    if 𝔭 ∈ V ∨ 𝔣1 ≤ 𝔭.asIdeal ∨ 𝔣2 ≤ 𝔭.asIdeal then 9 else 0

theorem summable_uT (h1 : 𝔣1 ≠ ⊥) (h2 : 𝔣2 ≠ ⊥) : Summable (uT K V 𝔣1 𝔣2) := by
  refine ((summable_prime_rpow K.F (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 3).add ?_
  have hfin : {𝔭 : PrimeF K | 𝔭 ∈ V ∨ 𝔣1 ≤ 𝔭.asIdeal ∨ 𝔣2 ≤ 𝔭.asIdeal}.Finite := by
    refine (V.finite_toSet.union ((Ideal.finite_factors h1).union
      (Ideal.finite_factors h2))).subset fun 𝔭 h => ?_
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Ideal.dvd_iff_le.2 h))
    · exact Or.inr (Or.inr (Ideal.dvd_iff_le.2 h))
  refine summable_of_hasFiniteSupport (hfin.subset fun 𝔭 h𝔭 => ?_)
  by_contra h
  exact h𝔭 (if_neg h)

variable {υ ξ}

theorem norm_cV_le (hυ : ∀ I, I ≠ ⊥ → ‖υ I‖ ≤ 1) (𝔭 : PrimeF K) : ‖cV K V υ 𝔭‖ ≤ 1 := by
  unfold cV
  split_ifs
  · rw [norm_zero]; exact zero_le_one
  · exact hυ _ 𝔭.ne_bot

theorem norm_rT_le (hυ : ∀ I, I ≠ ⊥ → ‖υ I‖ ≤ 1) (hξn : ∀ I, I ≠ ⊥ → ‖ξ I‖ ≤ 1)
    (hξ : ∀ 𝔭 : PrimeF K, ξ 𝔭.asIdeal = υ 𝔭.asIdeal * (if IsInert K 𝔭 then -1 else 1))
    (𝔭 : PrimeF K) {s : ℂ} (hs : 3 / 4 < s.re) : ‖rT K V υ ξ 𝔣1 𝔣2 𝔭 s‖ ≤ uT K V 𝔣1 𝔣2 𝔭 := by
  have hN2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℕ) := by exact_mod_cast two_le_absNorm K.F 𝔭
  have h32 : 0 ≤ ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_nonneg (by linarith) _
  have hA := norm_lg_le K (norm_cV_le K V hυ 𝔭) 𝔭 (mD_ne_zero K 𝔭) hs
  have hB := norm_lg_le K (norm_cop_le (𝔣 := 𝔣1) hυ _ 𝔭.ne_bot) 𝔭 one_ne_zero hs
  have hC := norm_lg_le K (norm_cop_le (𝔣 := 𝔣2) hξn _ 𝔭.ne_bot) 𝔭 one_ne_zero hs
  unfold uT
  by_cases hT : 𝔭 ∈ V ∨ 𝔣1 ≤ 𝔭.asIdeal ∨ 𝔣2 ≤ 𝔭.asIdeal
  · rw [if_pos hT]
    unfold rT
    calc _ ≤ ‖-2 * lg K (cV K V υ 𝔭) 𝔭 (mD K 𝔭) s‖ + ‖lg K (cop 𝔣1 υ 𝔭.asIdeal) 𝔭 1 s‖ +
          ‖lg K (cop 𝔣2 ξ 𝔭.asIdeal) 𝔭 1 s‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 9 := by
          rw [norm_mul]
          have : ‖(-2 : ℂ)‖ = 2 := by simp
          rw [this]
          linarith [hA.2, hB.2, hC.2]
      _ ≤ _ := by linarith
  · rw [if_neg hT, add_zero]
    push Not at hT
    obtain ⟨hV, h1, h2⟩ := hT
    have e1 : cV K V υ 𝔭 = υ 𝔭.asIdeal := by unfold cV; rw [if_neg hV]
    have e2 : cop 𝔣1 υ 𝔭.asIdeal = υ 𝔭.asIdeal := cop_prime υ 𝔭 h1
    have e3 : cop 𝔣2 ξ 𝔭.asIdeal = υ 𝔭.asIdeal * (if IsInert K 𝔭 then -1 else 1) := by
      rw [cop_prime ξ 𝔭 h2, hξ]
    unfold rT
    rw [e2, e3]
    by_cases hin : IsInert K 𝔭
    · have hm : mD K 𝔭 = 2 := by unfold mD; rw [if_pos hin]
      have hw : ‖υ 𝔭.asIdeal * nP K.F 𝔭 s‖ < 1 := by
        have := (norm_cnP_le K (hυ _ 𝔭.ne_bot) 𝔭 one_ne_zero (s := s) (by linarith)).2
        rw [norm_neg, pow_one] at this
        exact lt_of_le_of_lt (this.trans (rpow_le_three_quarters K.F 𝔭 hs.le)) (by norm_num)
      have key : lg K (υ 𝔭.asIdeal) 𝔭 1 s + lg K (υ 𝔭.asIdeal * -1) 𝔭 1 s =
          lg K (υ 𝔭.asIdeal) 𝔭 2 s := by
        unfold lg
        rw [pow_one, pow_one, ← log_inert hw]
        congr 3
        ring
      rw [if_pos hin, add_assoc, key, ← e1, hm]
      have e : -2 * lg K (cV K V υ 𝔭) 𝔭 2 s + lg K (cV K V υ 𝔭) 𝔭 2 s =
          -lg K (cV K V υ 𝔭) 𝔭 2 s := by ring
      rw [e, norm_neg]
      have h5 := hA.1
      rw [hm] at h5
      have e5 : (((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-s.re)) ^ 2 ≤
          ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
      linarith
    · have hm : mD K 𝔭 = 1 := by unfold mD; rw [if_neg hin]
      rw [if_neg hin, mul_one, ← e1, hm]
      have e : -2 * lg K (cV K V υ 𝔭) 𝔭 1 s + lg K (cV K V υ 𝔭) 𝔭 1 s +
          lg K (cV K V υ 𝔭) 𝔭 1 s = 0 := by ring
      rw [e, norm_zero]
      positivity

theorem differentiableOn_rT (hυ : ∀ I, I ≠ ⊥ → ‖υ I‖ ≤ 1) (hξn : ∀ I, I ≠ ⊥ → ‖ξ I‖ ≤ 1)
    (𝔭 : PrimeF K) : DifferentiableOn ℂ (rT K V υ ξ 𝔣1 𝔣2 𝔭) {s : ℂ | 3 / 4 < s.re} :=
  (((differentiableOn_lg K (norm_cV_le K V hυ 𝔭) 𝔭 (mD_ne_zero K 𝔭)).const_mul _).add
    (differentiableOn_lg K (norm_cop_le (𝔣 := 𝔣1) hυ _ 𝔭.ne_bot) 𝔭 one_ne_zero)).add
    (differentiableOn_lg K (norm_cop_le (𝔣 := 𝔣2) hξn _ 𝔭.ne_bot) 𝔭 one_ne_zero)

/-- **Analytic continuation of the twisted series** over the ideals of `S` prime to `V`. -/
theorem twist_analytic (hL : HeckeL K.F) (h1 : 𝔣1 ≠ ⊥) (h2 : 𝔣2 ≠ ⊥)
    (hG1 : IsGrossen K.F 𝔣1 υ) (hG2 : IsGrossen K.F 𝔣2 ξ) (hN1 : ¬ IsNormPower K.F 𝔣1 υ)
    (hN2 : ¬ IsNormPower K.F 𝔣2 ξ)
    (hξ : ∀ 𝔭 : PrimeF K, ξ 𝔭.asIdeal = υ 𝔭.asIdeal * (if IsInert K 𝔭 then -1 else 1)) :
    ∃ H : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ H s) ∧
      ∀ s : ℂ, 1 < s.re → ∑' I, saTerm K V υ s I = H s := by
  have hmul := hG1.1.1
  have hυ : ∀ I, I ≠ ⊥ → ‖υ I‖ ≤ 1 := fun I hI => (hG1.1.2 I hI).le
  have hξn : ∀ I, I ≠ ⊥ → ‖ξ I‖ ≤ 1 := fun I hI => (hG2.1.2 I hI).le
  have hυ1 := idealChar_top hG1.1
  have hξ1 := idealChar_top hG2.1
  obtain ⟨L1, hL1d, hL1s, hL1n⟩ := hL 𝔣1 υ h1 hG1 hN1
  obtain ⟨L2, hL2d, hL2s, hL2n⟩ := hL 𝔣2 ξ h2 hG2 hN2
  set R : ℂ → ℂ := fun s => ∑' 𝔭 : PrimeF K, rT K V υ ξ 𝔣1 𝔣2 𝔭 s with hR
  have hRd : DifferentiableOn ℂ R {s : ℂ | 3 / 4 < s.re} :=
    Complex.differentiableOn_tsum_of_summable_norm (summable_uT K V 𝔣1 𝔣2 h1 h2)
      (differentiableOn_rT K V 𝔣1 𝔣2 hυ hξn) (isOpen_re_gt _)
      (fun 𝔭 _ hs => norm_rT_le K V 𝔣1 𝔣2 hυ hξn hξ 𝔭 hs)
  have hRa : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ R s := fun s hs =>
    hRd.analyticAt ((isOpen_re_gt _).mem_nhds (by show 3 / 4 < s.re; linarith))
  set Λ : ℂ → ℂ := fun s => heckeLog K.F (cop 𝔣1 υ) s + heckeLog K.F (cop 𝔣2 ξ) s + R s with hΛ
  set Φ : ℂ → ℂ := fun s => L1 s * L2 s * Complex.exp (R s) with hΦ
  have hc1 := norm_cop_le (𝔣 := 𝔣1) hυ
  have hc2 := norm_cop_le (𝔣 := 𝔣2) hξn
  -- the identity on `Re s > 1`
  have hkey : ∀ s : ℂ, 1 < s.re →
      Λ s = 2 * -∑' 𝔭 : PrimeF K, Complex.log (1 + -saA K V υ s 𝔭) := by
    intro s hs
    have hsa := (sa_euler K V hmul hυ1 hυ hs).1
    have hs1 := (hecke_euler (υ := cop 𝔣1 υ) (cop_mul hmul) (cop_top hυ1) hc1 hs).1
    have hs2 := (hecke_euler (υ := cop 𝔣2 ξ) (cop_mul hG2.1.1) (cop_top hξ1) hc2 hs).1
    have hRs : R s = -2 * ∑' 𝔭 : PrimeF K, Complex.log (1 + -saA K V υ s 𝔭) +
        ∑' 𝔭 : PrimeF K, Complex.log (1 + -(cop 𝔣1 υ 𝔭.asIdeal * nP K.F 𝔭 s)) +
        ∑' 𝔭 : PrimeF K, Complex.log (1 + -(cop 𝔣2 ξ 𝔭.asIdeal * nP K.F 𝔭 s)) := by
      rw [← tsum_mul_left, ← (hsa.mul_left (-2)).tsum_add hs1,
        ← ((hsa.mul_left (-2)).add hs1).tsum_add hs2]
      refine tsum_congr fun 𝔭 => ?_
      unfold rT lg
      rw [saA_eq, pow_one, pow_one]
    simp only [hΛ]
    rw [hRs]
    unfold heckeLog
    ring
  obtain ⟨Lx, hLa, hLΛ⟩ := log_extend Φ Λ
    (fun s hs => ((hL1d.analyticAt s).mul (hL2d.analyticAt s)).mul (hRa s hs).cexp)
    (fun s hs => mul_ne_zero (mul_ne_zero (hL1n s hs) (hL2n s hs)) (Complex.exp_ne_zero _))
    (fun s hs => by
      have hs' : 1 < s.re := hs
      refine DifferentiableWithinAt.add (DifferentiableWithinAt.add
        (differentiableOn_heckeLog hc1 s hs) (differentiableOn_heckeLog hc2 s hs)) ?_
      exact (hRd.mono (fun z hz => by
        have hz' : 1 < z.re := hz
        show 3 / 4 < z.re
        linarith)) s hs)
    (fun s hs => by
      simp only [hΛ, hΦ]
      rw [Complex.exp_add, Complex.exp_add, hL1s s hs, hL2s s hs, heckeSeries_eq_cop,
        heckeSeries_eq_cop,
        (hecke_euler (υ := cop 𝔣1 υ) (cop_mul hmul) (cop_top hυ1) hc1 hs).2,
        (hecke_euler (υ := cop 𝔣2 ξ) (cop_mul hG2.1.1) (cop_top hξ1) hc2 hs).2]
      rfl)
  refine ⟨fun s => Complex.exp (Lx s / 2), fun s hs => ((hLa s hs).div_const).cexp,
    fun s hs => ?_⟩
  show _ = Complex.exp (Lx s / 2)
  rw [(sa_euler K V hmul hυ1 hυ hs).2, hLΛ s hs, hkey s hs]
  congr 1
  ring

/-! ## The character `χ` at the primes -/

theorem vcount_prime (v 𝔭 : PrimeF K) : EQO.vcount K v 𝔭.asIdeal = if v = 𝔭 then 1 else 0 := by
  by_cases h : v = 𝔭
  · subst h
    rw [if_pos rfl]
    unfold EQO.vcount
    exact Associates.count_self v.associates_irreducible
  · rw [if_neg h]
    exact EQO.vcount_eq_zero_of_not_le K v 𝔭.ne_bot (fun hle => h
      (HeightOneSpectrum.ext (𝔭.isMaximal.eq_of_le v.isPrime.ne_top hle)).symm)

theorem chiF_prime (𝔭 : PrimeF K) :
    EQO.chiF K 𝔭.asIdeal = if IsInert K 𝔭 then -1 else 1 := by
  have hiff : EQO.IsInertP K 𝔭 ↔ IsInert K 𝔭 := by
    rw [inert_iff, not_or]; rfl
  rw [EQO.chiF_eq, finprod_eq_single _ 𝔭 (fun v hv => by
    rw [vcount_prime, if_neg hv, pow_zero]; simp), vcount_prime, if_pos rfl, pow_one]
  simp only [hiff]

/-! ## Ideals prime to `Σ` -/

theorem isCoprime_of_prodP {S : Finset (PrimeF K)} {𝔣 : Ideal (𝓞 K.F)} (h𝔣 : EQO.SuppOn K S 𝔣)
    {𝔠 : Ideal (𝓞 K.F)} (hc : IsCoprime 𝔠 (EQO.prodP K S)) : IsCoprime 𝔠 𝔣 := by
  rw [Ideal.isCoprime_iff_sup_eq] at hc ⊢
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have hM0 : M ≠ ⊥ := fun h => h𝔣.1 (le_bot_iff.1 (h ▸ le_sup_right.trans hle))
  have hv : (⟨M, hM.isPrime, hM0⟩ : PrimeF K) ∈ S := h𝔣.2 _ (le_sup_right.trans hle)
  have hP : EQO.prodP K S ≤ M :=
    Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun v : PrimeF K => v.asIdeal) hv)
  exact hM.ne_top (top_le_iff.1 (hc ▸ sup_le (le_sup_left.trans hle) hP))

theorem not_isNormPower_of_prodP {S : Finset (PrimeF K)} {𝔣 : Ideal (𝓞 K.F)}
    (h𝔣 : EQO.SuppOn K S 𝔣) {υ : Ideal (𝓞 K.F) → ℂ}
    (hN : ¬ IsNormPower K.F (EQO.prodP K S) υ) : ¬ IsNormPower K.F 𝔣 υ :=
  fun ⟨t, ht⟩ => hN ⟨t, fun 𝔠 h0 hc => ht 𝔠 h0 (isCoprime_of_prodP K h𝔣 hc)⟩

/-! ## Lemma `nc:lem:dirichlet`(b) -/

theorem sa_w_series (hP : Pa K V a ∈ SNorm K) {g : ℂ → ℂ}
    (hD1 : ∀ s : ℂ, 1 < s.re → D1 K s = (s - 1) ^ (-(1 / 2 : ℂ)) * g s) (s : ℂ) (hs : 1 < s.re) :
    ∑' I : Ideal (𝓞 K.F), ((Set.indicator (EQO.Sa K V a) (fun _ => (1 : ℝ)) I : ℝ) : ℂ) *
        ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) =
      (s - 1) ^ (-((1 / 2 : ℝ) : ℂ)) * (cFac K V a s * g s) + 0 := by
  have e : ∀ I : Ideal (𝓞 K.F), ((Set.indicator (EQO.Sa K V a) (fun _ => (1 : ℝ)) I : ℝ) : ℂ) *
      ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) =
      if I ∈ EQO.Sa K V a then (fun _ : Ideal (𝓞 K.F) => (1 : ℂ)) I *
        ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) else 0 := by
    intro I
    by_cases h : I ∈ EQO.Sa K V a <;> simp [h]
  rw [tsum_congr e, sa_series K V a (υ := fun _ => (1 : ℂ)) (fun _ _ _ _ => by simp) s,
    sa_one K V hs, hD1 s hs]
  unfold cFac
  rw [if_pos hP, if_pos hP]
  push_cast
  ring

theorem cFac_one_ne_zero (hP : Pa K V a ∈ SNorm K) : cFac K V a 1 ≠ 0 := by
  unfold cFac
  rw [if_pos hP]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun v _ =>
    one_sub_nP_pow_ne_zero K v (by norm_num))
  rw [Complex.cpow_neg_one]
  refine inv_ne_zero ?_
  exact_mod_cast fun h => Pa_ne_bot K V a (Ideal.absNorm_eq_zero_iff.1 h)

theorem analyticAt_const_cpow (c : ℂ) (N : ℕ) (hN : N ≠ 0) (s : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => c * (N : ℂ) ^ (-s)) s := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have : Differentiable ℂ (fun s : ℂ => c * (N : ℂ) ^ (-s)) := fun s =>
    ((differentiableAt_id.neg).const_cpow (Or.inl hN')).const_mul c
  exact this.analyticAt s

/-- **Lemma `nc:lem:dirichlet`(b)**: `∑_{𝔪 ∈ S_a, N𝔪 ≤ y} υ(𝔪) = o(y/√(log y))` if the
restrictions of `υ` to `I^{Σ₁}` and of `υχ` to `I^{Σ₂}` are Grössencharacters modulo ideals
supported on `Σ₁`, `Σ₂`, neither of the form `N^{it}`. -/
theorem dirichletB (hD : Delange) (hL : HeckeL K.F) (hZ : HeckeZeta K.K)
    (S1 S2 : Finset (PrimeF K)) (υ : Ideal (𝓞 K.F) → ℂ)
    (hG1 : EQO.IsGrossenOn K S1 υ) (hG2 : EQO.IsGrossenOn K S2 (fun 𝔪 => υ 𝔪 * EQO.chiF K 𝔪))
    (hN1 : ¬ IsNormPower K.F (EQO.prodP K S1) υ)
    (hN2 : ¬ IsNormPower K.F (EQO.prodP K S2) (fun 𝔪 => υ 𝔪 * EQO.chiF K 𝔪)) :
    EQO.IsNegl (EQO.idealSum K (EQO.Sa K V a) υ) := by
  obtain ⟨𝔣1, hS1, hGr1⟩ := hG1
  obtain ⟨𝔣2, hS2, hGr2⟩ := hG2
  have hmul := hGr1.1.1
  have hle : ∀ I, I ≠ ⊥ → ‖υ I‖ ≤ 1 := fun I hI => (hGr1.1.2 I hI).le
  unfold EQO.IsNegl EQO.idealSum
  by_cases hP : Pa K V a ∈ SNorm K
  swap
  · have hempty : ∀ I : Ideal (𝓞 K.F), I ∉ EQO.Sa K V a := fun I hI => by
      obtain ⟨J, rfl⟩ := Pa_dvd_of_mem K V a hI
      exact hP ((mem_Sa_mul K V a J).1 hI).1
    refine tendsto_const_nhds.congr fun y => ?_
    have : {𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ EQO.Sa K V a ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun I h => hempty I h.1
    rw [this]; simp
  obtain ⟨H, hHa, hH⟩ := twist_analytic K V 𝔣1 𝔣2 hL hS1.1 hS2.1 hGr1 hGr2
    (not_isNormPower_of_prodP K hS1 hN1) (not_isNormPower_of_prodP K hS2 hN2)
    (fun 𝔭 => by rw [chiF_prime])
  obtain ⟨H', hHa', hH'⟩ := twist_analytic K V 𝔣1 𝔣2 hL hS1.1 hS2.1 (isGrossen_conj hGr1)
    (isGrossen_conj hGr2)
    (fun h => not_isNormPower_of_prodP K hS1 hN1 (isNormPower_of_conj h))
    (fun h => not_isNormPower_of_prodP K hS2 hN2 (isNormPower_of_conj h))
    (fun 𝔭 => by
      show (starRingEnd ℂ) (υ 𝔭.asIdeal * EQO.chiF K 𝔭.asIdeal) = _
      rw [chiF_prime, map_mul]
      split_ifs <;> simp)
  obtain ⟨g, hg, hg1, hD1⟩ := d1Value K hZ
  have hbot : (⊥ : Ideal (𝓞 K.F)) ∉ EQO.Sa K V a := fun h => h.1.1 rfl
  set υ' : Ideal (𝓞 K.F) → ℂ := fun I => if I = ⊥ then 0 else υ I with hυ'
  have hNP : Ideal.absNorm (Pa K V a) ≠ 0 := fun h =>
    Pa_ne_bot K V a (Ideal.absNorm_eq_zero_iff.1 h)
  have hpos : 0 < Real.sqrt (residueK K * eulerE K) :=
    Real.sqrt_pos.2 (mul_pos (dedekindZeta_residue_pos K.K) (eulerE_pos K))
  have h := small_of_delange K.F hD (fun I => Set.indicator (EQO.Sa K V a) (fun _ => (1 : ℝ)) I) 1
    (fun I => Set.indicator_nonneg (fun _ _ => zero_le_one) I)
    (fun I => Set.indicator_le_self' (fun _ _ => zero_le_one) I)
    (by simp [hbot]) υ'
    (fun I => by
      by_cases hI : I = ⊥
      · simp [hυ', hI]
      · simp only [hυ', if_neg hI]; exact hle I hI)
    (1 / 2) (fun s => cFac K V a s * g s) (fun _ => 0)
    (fun s => υ (Pa K V a) * ((Ideal.absNorm (Pa K V a) : ℕ) : ℂ) ^ (-s) * H s)
    (fun s => (starRingEnd ℂ) (υ (Pa K V a)) * ((Ideal.absNorm (Pa K V a) : ℕ) : ℂ) ^ (-s) * H' s)
    (by norm_num)
    (fun s hs => ((differentiable_cFac K V a).analyticAt s).mul (hg s hs))
    (fun _ _ => analyticAt_const)
    (fun s hs => (analyticAt_const_cpow _ _ hNP s).mul (hHa s hs))
    (fun s hs => (analyticAt_const_cpow _ _ hNP s).mul (hHa' s hs))
    (mul_ne_zero (cFac_one_ne_zero K V a hP) (by rw [hg1]; exact_mod_cast hpos.ne'))
    (sa_w_series K V a hP hD1)
    (fun s hs => by
      have e : ∀ I : Ideal (𝓞 K.F),
          ((Set.indicator (EQO.Sa K V a) (fun _ => (1 : ℝ)) I : ℝ) : ℂ) * υ' I *
            ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) =
          if I ∈ EQO.Sa K V a then υ I * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) else 0 := by
        intro I
        by_cases hI : I ∈ EQO.Sa K V a
        · have h0 : I ≠ ⊥ := hI.1.1
          simp [hυ', hI, h0]
        · simp [hI]
      rw [tsum_congr e, sa_series K V a hmul s, if_pos hP, hH s hs])
    (fun s hs => by
      have e : ∀ I : Ideal (𝓞 K.F),
          ((Set.indicator (EQO.Sa K V a) (fun _ => (1 : ℝ)) I : ℝ) : ℂ) *
            (starRingEnd ℂ) (υ' I) * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) =
          if I ∈ EQO.Sa K V a then (fun I => (starRingEnd ℂ) (υ I)) I *
            ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) else 0 := by
        intro I
        by_cases hI : I ∈ EQO.Sa K V a
        · have h0 : I ≠ ⊥ := hI.1.1
          simp [hυ', hI, h0]
        · simp [hI]
      rw [tsum_congr e, sa_series K V a (υ := fun I => (starRingEnd ℂ) (υ I))
        (isGrossen_conj hGr1).1.1 s, if_pos hP, hH' s hs])
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with y hy
  have e0 := finsum_eq_sum_idLe K.F (EQO.Sa K V a) hbot υ (y := y) (by linarith)
  rw [show (∑ᶠ (𝔪 : Ideal (𝓞 K.F)) (_ : 𝔪 ∈ EQO.Sa K V a ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y), υ 𝔪) = _
    from e0]
  have hsum : ∑ I ∈ idLe K.F ⌊y⌋₊,
      ((Set.indicator (EQO.Sa K V a) (fun _ => (1 : ℝ)) I : ℝ) : ℂ) * υ' I =
      ∑ I ∈ idLe K.F ⌊y⌋₊,
        ((Set.indicator (EQO.Sa K V a) (fun _ => (1 : ℝ)) I : ℝ) : ℂ) * υ I := by
    refine Finset.sum_congr rfl fun I hI => ?_
    have hI0 : I ≠ ⊥ := ((mem_idLe' K.F).1 hI).1
    simp only [hυ', if_neg hI0]
  rw [hsum]
  have hLg : 0 < Real.log y := Real.log_pos hy
  have e1 : Real.log y ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt (Real.log y))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hLg.le]; norm_num
  rw [e1]
  have hq : ((Real.sqrt (Real.log y) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hLg).ne'
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast (by linarith : y ≠ 0)
  push_cast
  field_simp

end
end EQE
end PartIV
end ArithmeticRigidity
