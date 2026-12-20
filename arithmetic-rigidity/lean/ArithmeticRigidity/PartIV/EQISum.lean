/-
# Part IV, Lemma `nc:lem:integral`(b): sums over ideals, the product over `𝒬_γ`

See the header of `EQIFinal.lean`. Here: `summable_absNorm_rpow` (ideals of a number field),
`summable_prime_rpow`, the statement (P) `PrimeSum`, and `qProdForm_of_primeSum`.
-/
import ArithmeticRigidity.PartIV.EQIChain

open MeasureTheory Filter Topology NumberField
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQI

noncomputable section

/-! ## Sums over the ideals of a number field -/

section Ideals

variable (k : Type) [Field k] [NumberField k]

/-- The ideals of norm `n`. -/
def idEq (n : ℕ) : Finset (Ideal (𝓞 k)) :=
  (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 k) n).toFinset

theorem mem_idEq {n : ℕ} {I : Ideal (𝓞 k)} : I ∈ idEq k n ↔ Ideal.absNorm I = n := by
  simp [idEq]

theorem card_idLe_le : ∃ C : ℝ, ∀ N : ℕ,
    (((Finset.Icc 1 N).biUnion (idEq k)).card : ℝ) ≤ C * N := by
  have h := (Ideal.tendsto_norm_le_div_atTop k).comp tendsto_natCast_atTop_atTop
  obtain ⟨C, hC⟩ := h.bddAbove_range
  refine ⟨C, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := hC (Set.mem_range_self N)
  simp only [Function.comp_apply] at h1
  rw [div_le_iff₀ hN'] at h1
  refine le_trans ?_ h1
  have hfin : Finite {I : Ideal (𝓞 k) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ)} := by
    simp only [Nat.cast_le]
    exact (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 k) N).to_subtype
  have : ((Finset.Icc 1 N).biUnion (idEq k)).card ≤
      Nat.card {I : Ideal (𝓞 k) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ)} := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective
      (fun I : (Finset.Icc 1 N).biUnion (idEq k) => ⟨I.1, ?_⟩) ?_
    · obtain ⟨n, hn, hI⟩ := Finset.mem_biUnion.1 I.2
      rw [mem_idEq] at hI
      rw [hI]
      exact_mod_cast (Finset.mem_Icc.1 hn).2
    · intro a b hab
      exact Subtype.ext (Subtype.mk.inj hab)
  exact_mod_cast this

/-- `∑_I N(I)^{-x} < ∞` for `x > 1` (the term of the zero ideal is `0`). -/
theorem summable_absNorm_rpow {x : ℝ} (hx : 1 < x) :
    Summable (fun I : Ideal (𝓞 k) => ((Ideal.absNorm I : ℕ) : ℝ) ^ (-x)) := by
  obtain ⟨C, hC⟩ := card_idLe_le k
  set c : ℕ → ℝ := fun n => if n = 0 then 0 else ((idEq k n).card : ℝ) with hc
  have hc0 : ∀ n, 0 ≤ c n := fun n => by simp only [hc]; split_ifs <;> positivity
  have hsum : ∀ n, ∑ j ∈ Finset.range n, c j ≤ C * n := by
    intro n
    have h1 : ∑ j ∈ Finset.range n, c j ≤ ∑ j ∈ Finset.Icc 1 n, ((idEq k j).card : ℝ) := by
      have h2 : ∑ j ∈ Finset.range n, c j = ∑ j ∈ (Finset.range n).filter (· ≠ 0),
          ((idEq k j).card : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hc]; split_ifs <;> simp_all
      rw [h2]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => by positivity)
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_Icc]; omega
    refine h1.trans ((le_of_eq ?_).trans (hC n))
    rw [Finset.card_biUnion]
    · push_cast; rfl
    · intro i _ j _ hij
      show Disjoint (idEq k i) (idEq k j)
      rw [Finset.disjoint_left]
      intro I hI hJ
      rw [mem_idEq] at hI hJ
      exact hij (hI.symm.trans hJ)
  have hL : LSeriesSummable (fun n => (c n : ℂ)) (x : ℂ) :=
    LSeriesSummable_of_sum_range_le_and_nonneg hsum hc0 (by simpa using hx)
  have hL' : Summable (fun n : ℕ => c n * (n : ℝ) ^ (-x)) := by
    refine (hL.norm).congr fun n => ?_
    rw [LSeries.norm_term_eq]
    split_ifs with h0
    · simp [hc, h0]
    · simp only [Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg (hc0 n)]
      rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  rw [← (Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 k) => Ideal.absNorm I)).summable_iff]
  refine (summable_sigma_of_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).2 ?_
  have hfin : ∀ n : ℕ, Finite {I : Ideal (𝓞 k) // Ideal.absNorm I = n} := fun n =>
    (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 k) n).to_subtype
  refine ⟨fun n => Summable.of_finite, ?_⟩
  refine hL'.congr fun n => ?_
  have h1 : ∀ y : {I : Ideal (𝓞 k) // Ideal.absNorm I = n},
      ((fun I : Ideal (𝓞 k) => ((Ideal.absNorm I : ℕ) : ℝ) ^ (-x)) ∘
        (Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 k) => Ideal.absNorm I))) ⟨n, y⟩ =
      (n : ℝ) ^ (-x) := fun y => by
    simp [Equiv.sigmaFiberEquiv, y.2]
  rw [show (∑' y : {I : Ideal (𝓞 k) // Ideal.absNorm I = n}, ((Ideal.absNorm ((Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 k) => Ideal.absNorm I)) ⟨n, y⟩) : ℕ) : ℝ) ^ (-x)) = ∑' _y : {I : Ideal (𝓞 k) // Ideal.absNorm I = n}, (n : ℝ) ^ (-x) from tsum_congr h1, tsum_const, nsmul_eq_mul]
  by_cases h0 : n = 0
  · subst h0
    simp [hc, Real.zero_rpow (by linarith : -x ≠ 0)]
  · simp only [hc, ite_eq_right_iff.2 (fun h => absurd h h0)]
    congr 1
    norm_cast
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun I => ?_)
    rw [mem_idEq]

end Ideals

/-! ## The product over `𝒬_γ` -/

open PartIII EQ EQS

attribute [local instance] numberField_K numberField_F

variable (K : CField)

theorem two_le_absNorm (𝔭 : PrimeF K) : 2 ≤ Ideal.absNorm 𝔭.asIdeal := by
  have h0 : Ideal.absNorm 𝔭.asIdeal ≠ 0 := fun h => 𝔭.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm 𝔭.asIdeal ≠ 1 := fun h =>
    𝔭.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem norm_uP (𝔭 : PrimeF K) (s : ℂ) :
    ‖uP K 𝔭 s‖ = ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-s.re) := by
  unfold uP
  rw [Complex.norm_natCast_cpow_of_pos (by have := two_le_absNorm K 𝔭; omega)]
  simp

/-- `∑_𝔭 N𝔭^{-x} < ∞` for `x > 1`. -/
theorem summable_prime_rpow {x : ℝ} (hx : 1 < x) :
    Summable (fun 𝔭 : PrimeF K => ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-x)) :=
  (summable_absNorm_rpow K.F hx).comp_injective
    (i := fun 𝔭 : PrimeF K => 𝔭.asIdeal) (fun _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h)

theorem rpow_le_three_quarters (𝔭 : PrimeF K) {σ : ℝ} (hσ : 3 / 4 < σ) :
    ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-σ) ≤ 3 / 4 := by
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℕ) := by exact_mod_cast two_le_absNorm K 𝔭
  have h1 : ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by linarith)
      _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine h1.trans ?_
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_le_comm₀ (by positivity) (by norm_num)]
  exact Real.le_sqrt_of_sq_le (by norm_num)

/-- **(P) The prime sum** (proof of Lemma `nc:lem:integral`(b): "By (H) for the class characters
of `K`, `∑_{𝔭 ∈ 𝒬_γ} N𝔭^{-s} = κ_γ log(1/(s-1)) +` a function holomorphic near `Re s ≥ 1`").
It follows from `HeckeL K.K` (for the nontrivial characters of `Cl_K`, which are
Grössencharacters modulo `(1)` not of the form `N^{it}`) and `HeckeZeta K.K` (for the trivial
one): the primes of `K` above `𝒬_γ` are those whose class lies in `φ⁻¹{γ, γ⁻¹}` (for `γ ≠ 1`),
two above each `𝔭 ∈ 𝒬_γ`, of norm `N𝔭`. -/
def PrimeSum (γ : Ggrp K) : Prop :=
  ∃ H : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ H s) ∧
    ∀ s : ℂ, 1 < s.re →
      ∑' 𝔭 : Qset K γ, uP K 𝔭.1 s = (kappaG K γ : ℂ) * (-Complex.log (s - 1)) + H s

/-- The term `log(1 - c N𝔭^{-s}) + c N𝔭^{-s}` of the remainder. -/
def remTerm (c : ℝ) (𝔭 : PrimeF K) (s : ℂ) : ℂ :=
  Complex.log (1 + -((c : ℂ) * uP K 𝔭 s)) + (c : ℂ) * uP K 𝔭 s

theorem norm_cu_le {c : ℝ} (hc : |c| ≤ 1) (𝔭 : PrimeF K) (s : ℂ) :
    ‖-((c : ℂ) * uP K 𝔭 s)‖ ≤ ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-s.re) := by
  rw [norm_neg, norm_mul, Complex.norm_real, norm_uP, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc

theorem norm_remTerm_le {c : ℝ} (hc : |c| ≤ 1) (𝔭 : PrimeF K) {s : ℂ} (hs : 3 / 4 < s.re) :
    ‖remTerm K c 𝔭 s‖ ≤ 2 * ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  set w : ℂ := -((c : ℂ) * uP K 𝔭 s) with hw
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℕ) := by exact_mod_cast two_le_absNorm K 𝔭
  have hw1 : ‖w‖ ≤ ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) :=
    (norm_cu_le K hc 𝔭 s).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hw2 : ‖w‖ ≤ 3 / 4 := (norm_cu_le K hc 𝔭 s).trans (rpow_le_three_quarters K 𝔭 hs)
  have h := Complex.norm_log_one_add_sub_self_le (z := w) (by linarith)
  have e : remTerm K c 𝔭 s = Complex.log (1 + w) - w := by
    unfold remTerm; rw [hw]; ring
  rw [e]
  refine h.trans ?_
  have h3 : (1 - ‖w‖)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h4 : ‖w‖ ^ 2 ≤ ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    calc ‖w‖ ^ 2 ≤ (((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hw1 2
      _ = ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have h5 : 0 ≤ ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_nonneg (by linarith) _
  have h6 : 0 ≤ (1 - ‖w‖)⁻¹ := inv_nonneg.2 (by linarith)
  calc ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2
      ≤ ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * 4 / 2 := by
        gcongr
    _ = _ := by ring

theorem differentiableOn_remTerm {c : ℝ} (hc : |c| ≤ 1) (𝔭 : PrimeF K) :
    DifferentiableOn ℂ (remTerm K c 𝔭) {s : ℂ | 3 / 4 < s.re} := by
  intro s hs
  have hs' : 3 / 4 < s.re := hs
  have hN : ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℂ) ≠ 0 := by
    have := two_le_absNorm K 𝔭
    exact_mod_cast (by omega : Ideal.absNorm 𝔭.asIdeal ≠ 0)
  have hu : DifferentiableAt ℂ (fun s : ℂ => uP K 𝔭 s) s := by
    unfold uP
    exact (differentiableAt_id.neg).const_cpow (Or.inl hN)
  have hw : DifferentiableAt ℂ (fun s : ℂ => 1 + -((c : ℂ) * uP K 𝔭 s)) s :=
    (differentiableAt_const _).add ((hu.const_mul _).neg)
  have hmem : 1 + -((c : ℂ) * uP K 𝔭 s) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one
      (lt_of_le_of_lt ((norm_cu_le K hc 𝔭 s).trans (rpow_le_three_quarters K 𝔭 hs'))
        (by norm_num))
  exact ((hw.clog hmem).add (hu.const_mul _)).differentiableWithinAt

/-- **The product over `𝒬_γ`** from the prime sum: for `0 ≤ z ≤ 1`,
`∏_{𝔭 ∈ 𝒬_γ} (1 - (1-z) N𝔭^{-s}) = (s-1)^{(1-z) κ_γ} g₂(s)`, `g₂` holomorphic without zeros near
`Re s ≥ 1` (the product converges for `Re s > 1`). -/
theorem qProdForm_of_primeSum (γ : Ggrp K) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (h : PrimeSum K γ) :
    QProdForm K γ z ∧ ∀ s : ℂ, 1 < s.re →
      Multipliable (fun 𝔭 : Qset K γ => 1 - ((1 - z : ℝ) : ℂ) * uP K 𝔭.1 s) := by
  obtain ⟨H, hH, hsum⟩ := h
  set c : ℝ := 1 - z with hcdef
  have hc : |c| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  set R : ℂ → ℂ := fun s => ∑' 𝔭 : Qset K γ, remTerm K c 𝔭.1 s with hR
  have hsumm32 : Summable (fun 𝔭 : Qset K γ =>
      2 * ((Ideal.absNorm 𝔭.1.asIdeal : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    ((summable_prime_rpow K (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2).subtype _
  have hopen : IsOpen {s : ℂ | 3 / 4 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hRd : DifferentiableOn ℂ R {s : ℂ | 3 / 4 < s.re} :=
    Complex.differentiableOn_tsum_of_summable_norm hsumm32
      (fun 𝔭 => differentiableOn_remTerm K hc 𝔭.1) hopen
      (fun 𝔭 s hs => norm_remTerm_le K hc 𝔭.1 hs)
  have hRa : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ R s := fun s hs =>
    hRd.analyticAt (hopen.mem_nhds (by show 3 / 4 < s.re; linarith))
  -- for `Re s > 1`
  have key : ∀ s : ℂ, 1 < s.re →
      Summable (fun 𝔭 : Qset K γ => Complex.log (1 + -((c : ℂ) * uP K 𝔭.1 s))) ∧
      ∑' 𝔭 : Qset K γ, Complex.log (1 + -((c : ℂ) * uP K 𝔭.1 s)) =
        R s - (c : ℂ) * ∑' 𝔭 : Qset K γ, uP K 𝔭.1 s := by
    intro s hs
    have h1 : Summable (fun 𝔭 : Qset K γ => remTerm K c 𝔭.1 s) :=
      Summable.of_norm_bounded hsumm32 (fun 𝔭 => norm_remTerm_le K hc 𝔭.1 (by linarith))
    have h2 : Summable (fun 𝔭 : Qset K γ => uP K 𝔭.1 s) := by
      refine Summable.of_norm ?_
      simp only [norm_uP]
      exact (summable_prime_rpow K hs).subtype _
    have h3 : Summable (fun 𝔭 : Qset K γ => (c : ℂ) * uP K 𝔭.1 s) := h2.mul_left _
    have e : (fun 𝔭 : Qset K γ => Complex.log (1 + -((c : ℂ) * uP K 𝔭.1 s))) =
        fun 𝔭 : Qset K γ => remTerm K c 𝔭.1 s - (c : ℂ) * uP K 𝔭.1 s := by
      funext 𝔭; unfold remTerm; ring
    rw [e]
    exact ⟨h1.sub h3, by rw [h1.tsum_sub h3, tsum_mul_left]⟩
  have hne : ∀ (s : ℂ), 1 < s.re → ∀ 𝔭 : Qset K γ, 1 + -((c : ℂ) * uP K 𝔭.1 s) ≠ 0 :=
    fun s hs 𝔭 => Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one
      (lt_of_le_of_lt ((norm_cu_le K hc 𝔭.1 s).trans
        (rpow_le_three_quarters K 𝔭.1 (by linarith))) (by norm_num)))
  have hterm : ∀ s : ℂ, (fun 𝔭 : Qset K γ => 1 - ((1 - z : ℝ) : ℂ) * uP K 𝔭.1 s) =
      fun 𝔭 : Qset K γ => 1 + -((c : ℂ) * uP K 𝔭.1 s) := fun s => by
    funext 𝔭; rw [sub_eq_add_neg]
  refine ⟨⟨fun s => Complex.exp (R s - (c : ℂ) * H s), fun s hs => ?_, Complex.exp_ne_zero _,
    fun s hs => ?_⟩, fun s hs => ?_⟩
  · exact ((hRa s hs).sub (analyticAt_const.mul (hH s hs))).cexp
  · have hs1 : s - 1 ≠ 0 := by
      intro h0
      have : s.re = 1 := by rw [sub_eq_zero.1 h0]; simp
      linarith
    unfold QProd
    rw [hterm s, ← Complex.cexp_tsum_eq_tprod (hne s hs) (key s hs).1, (key s hs).2, hsum s hs,
      Complex.cpow_def_of_ne_zero hs1, ← Complex.exp_add]
    congr 1
    have hcc : (c : ℂ) = 1 - (z : ℂ) := by rw [hcdef]; push_cast; ring
    push_cast
    rw [hcc]
    ring
  · rw [hterm s]
    exact Complex.multipliable_of_summable_log (key s hs).1

end
end EQI
end PartIV
end ArithmeticRigidity
