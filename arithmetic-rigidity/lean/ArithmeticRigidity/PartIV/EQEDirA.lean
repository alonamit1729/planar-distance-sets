/-
# Part IV, Section `nc:sec:EQ`: Lemma `nc:lem:dirichlet`(a) (package `EQE`)

See the header of `EQEFinal.lean`. Here, from (D) and `HeckeZeta K.K`:

* `sa_one`: `∑_{𝔫 ∈ S prime to V} N𝔫^{-s} = 𝒟₁(s) ∏_{v ∈ V} (1 - N𝔭_v^{-m_v s})`;
* `cFac_one`: the value at `s = 1` of the finite factor is `d_a` (`EQO.dProd`);
* **`dirichletA`**: `#{𝔪 ∈ S_a : N𝔪 ≤ y} = (d_a b_K + o(1)) y/√(log y)`.
-/
import ArithmeticRigidity.PartIV.EQESa
import ArithmeticRigidity.PartIV.EQEConst
import ArithmeticRigidity.PartIV.EQETaub

open Filter Topology NumberField IsDedekindDomain
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace EQE

open PartIII EQ EQS EQI

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (V : Finset (PrimeF K)) (a : PrimeF K → ℕ)

/-- `𝔭 𝒪_K` is prime iff `𝔭` is neither split nor ramified (`kindOf K 𝔭 = .inert`). -/
theorem inert_iff (v : PrimeF K) : IsInert K v ↔ ¬ (IsSplitPrime K v ∨ IsRamPrime K v) := by
  constructor
  · rintro h (h1 | h1)
    · exact not_prime_of_split K h1 h
    · exact not_isRam_of_inert K h h1
  · intro h
    by_contra hin
    exact h (Or.inr (isRam_of_not_prime K (fun h1 => h (Or.inl h1)) hin))

theorem one_sub_nP_pow_ne_zero (v : PrimeF K) {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    (1 : ℂ) + -(nP K.F v s) ^ mD K v ≠ 0 :=
  Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one (lt_of_le_of_lt
    ((norm_neg_nP_pow_le K.F v (mD_ne_zero K v) s (by linarith)).2.trans
      (rpow_le_three_quarters K.F v hs)) (by norm_num)))

/-- `∑_{𝔫 ∈ S prime to V} N𝔫^{-s} = 𝒟₁(s) ∏_{v ∈ V} (1 - N𝔭_v^{-m_v s})`. -/
theorem sa_one {s : ℂ} (hs : 1 < s.re) :
    ∑' I, saTerm K V (fun _ => 1) s I = D1 K s * ∏ v ∈ V, (1 + -(nP K.F v s) ^ mD K v) := by
  obtain ⟨hg, heq⟩ := sa_euler K V (υ := fun _ => (1 : ℂ)) (fun _ _ _ _ => by simp) rfl
    (fun _ _ => by simp) hs
  obtain ⟨hf, hD1⟩ := D1_eq_exp K hs
  have hdiff : ∀ 𝔭 : PrimeF K, Complex.log (1 + -(nP K.F 𝔭 s) ^ mD K 𝔭) -
      Complex.log (1 + -saA K V (fun _ => 1) s 𝔭) =
      if 𝔭 ∈ V then Complex.log (1 + -(nP K.F 𝔭 s) ^ mD K 𝔭) else 0 := by
    intro 𝔭
    unfold saA
    by_cases h : 𝔭 ∈ V
    · simp [h]
    · simp [h]
  have h1 : ∑' 𝔭 : PrimeF K, Complex.log (1 + -(nP K.F 𝔭 s) ^ mD K 𝔭) -
      ∑' 𝔭 : PrimeF K, Complex.log (1 + -saA K V (fun _ => 1) s 𝔭) =
      ∑ v ∈ V, Complex.log (1 + -(nP K.F v s) ^ mD K v) := by
    rw [← hf.tsum_sub hg, tsum_congr hdiff, tsum_eq_sum (s := V) (fun b hb => if_neg hb)]
    exact Finset.sum_congr rfl fun v hv => if_pos hv
  rw [heq, hD1]
  unfold d1Log
  have h2 : -∑' 𝔭 : PrimeF K, Complex.log (1 + -saA K V (fun _ => 1) s 𝔭) =
      -∑' 𝔭 : PrimeF K, Complex.log (1 + -(nP K.F 𝔭 s) ^ mD K 𝔭) +
        ∑ v ∈ V, Complex.log (1 + -(nP K.F v s) ^ mD K v) := by
    rw [← h1]; ring
  rw [h2, Complex.exp_add, Complex.exp_sum]
  congr 1
  exact Finset.prod_congr rfl fun v _ =>
    Complex.exp_log (one_sub_nP_pow_ne_zero K v (by linarith))

/-- The finite factor of the series of `S_a`. -/
def cFac (s : ℂ) : ℂ :=
  (if Pa K V a ∈ SNorm K then ((Ideal.absNorm (Pa K V a) : ℕ) : ℂ) ^ (-s) else 0) *
    ∏ v ∈ V, (1 + -(nP K.F v s) ^ mD K v)

theorem differentiable_cFac : Differentiable ℂ (cFac K V a) := by
  unfold cFac
  refine Differentiable.mul ?_ (Differentiable.fun_finsetProd fun v _ =>
    (differentiable_const _).add ((differentiable_nP K.F v).pow _).neg)
  split_ifs
  · have hN : ((Ideal.absNorm (Pa K V a) : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast fun h => Pa_ne_bot K V a (Ideal.absNorm_eq_zero_iff.1 h)
    exact fun s => (differentiableAt_id.neg).const_cpow (Or.inl hN)
  · exact differentiable_const _

theorem nP_one (v : PrimeF K) : nP K.F v 1 = ((Ideal.absNorm v.asIdeal : ℕ) : ℂ)⁻¹ := by
  unfold nP; rw [Complex.cpow_neg_one]

/-- The value of the finite factor at `s = 1` is `d_a`. -/
theorem cFac_one : cFac K V a 1 = (EQO.dProd K V a : ℂ) := by
  have key : ∀ v ∈ V, (IsInert K v → Even (a v)) → (EQO.dLoc K v (a v) : ℂ) =
      (((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ a v)⁻¹ * (1 + -(nP K.F v 1) ^ mD K v) := by
    intro v _ hev
    unfold EQO.dLoc qv
    rw [nP_one]
    by_cases hin : IsInert K v
    · have hm : mD K v = 2 := by unfold mD; rw [if_pos hin]
      rw [if_neg ((inert_iff K v).1 hin), if_pos (hev hin), hm]
      push_cast; ring
    · have hm : mD K v = 1 := by unfold mD; rw [if_neg hin]
      have : IsSplitPrime K v ∨ IsRamPrime K v := by
        by_contra h; exact hin ((inert_iff K v).2 h)
      rw [if_pos this, hm]
      push_cast; ring
  unfold cFac EQO.dProd
  by_cases hP : Pa K V a ∈ SNorm K
  · have hev := (Pa_mem_iff K V a).1 hP
    rw [if_pos hP, Complex.cpow_neg_one]
    unfold Pa
    rw [map_prod]
    push_cast
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [key v hv (hev v hv), map_pow]
    push_cast; ring
  · rw [if_neg hP, zero_mul]
    rw [Pa_mem_iff] at hP
    push Not at hP
    obtain ⟨v, hv, hin, hodd⟩ := hP
    have : EQO.dLoc K v (a v) = 0 := by
      unfold EQO.dLoc
      rw [if_neg ((inert_iff K v).1 hin), if_neg (Nat.not_even_iff_odd.2 hodd)]
    rw [Finset.prod_eq_zero hv this]
    simp

theorem bK_eq : EQO.bK K = Real.sqrt (residueK K * eulerE K) / Real.sqrt Real.pi := by
  unfold EQO.bK LOneChi
  have hF : residueF K ≠ 0 := (dedekindZeta_residue_pos K.F).ne'
  have hK : 0 ≤ residueK K := (dedekindZeta_residue_pos K.K).le
  rw [mul_div_cancel₀ _ hF, Real.sqrt_div (mul_nonneg hK (eulerE_pos K).le)]

/-- **Lemma `nc:lem:dirichlet`(a)**: `#{𝔪 ∈ S_a : N𝔪 ≤ y} = (d_a b_K + o(1)) y/√(log y)`. -/
theorem dirichletA (hD : Delange) (hZ : HeckeZeta K.K) :
    Tendsto (fun y : ℝ => (({𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ EQO.Sa K V a ∧
      (Ideal.absNorm 𝔪 : ℝ) ≤ y}).ncard : ℝ) * (Real.sqrt (Real.log y) / y)) atTop
      (𝓝 (EQO.dProd K V a * EQO.bK K)) := by
  by_cases hP : Pa K V a ∈ SNorm K
  swap
  · have hempty : ∀ I : Ideal (𝓞 K.F), I ∉ EQO.Sa K V a := fun I hI => by
      obtain ⟨J, rfl⟩ := Pa_dvd_of_mem K V a hI
      exact hP ((mem_Sa_mul K V a J).1 hI).1
    have hd : EQO.dProd K V a = 0 := by
      have := cFac_one K V a
      unfold cFac at this
      rw [if_neg hP, zero_mul] at this
      exact_mod_cast this.symm
    rw [hd, zero_mul]
    refine tendsto_const_nhds.congr fun y => ?_
    have : {𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ EQO.Sa K V a ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun I h => hempty I h.1
    rw [this]; simp
  obtain ⟨g, hg, hg1, hD1⟩ := d1Value K hZ
  have hbot : (⊥ : Ideal (𝓞 K.F)) ∉ EQO.Sa K V a := fun h => h.1.1 rfl
  set w : Ideal (𝓞 K.F) → ℝ := fun I => Set.indicator (EQO.Sa K V a) (fun _ => (1 : ℝ)) I with hw
  have hser : ∀ s : ℂ, 1 < s.re →
      ∑' I : Ideal (𝓞 K.F), (w I : ℂ) * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) =
        (s - 1) ^ (-((1 / 2 : ℝ) : ℂ)) * (cFac K V a s * g s) + 0 := by
    intro s hs
    have e : ∀ I : Ideal (𝓞 K.F), (w I : ℂ) * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) =
        if I ∈ EQO.Sa K V a then (fun _ : Ideal (𝓞 K.F) => (1 : ℂ)) I *
          ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) else 0 := by
      intro I
      by_cases h : I ∈ EQO.Sa K V a <;> simp [hw, h]
    rw [tsum_congr e, sa_series K V a (υ := fun _ => (1 : ℂ)) (fun _ _ _ _ => by simp) s,
      sa_one K V hs, hD1 s hs]
    unfold cFac
    rw [if_pos hP, if_pos hP]
    push_cast
    ring
  have hc1 : cFac K V a 1 ≠ 0 := by
    unfold cFac
    rw [if_pos hP]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun v _ =>
      one_sub_nP_pow_ne_zero K v (by norm_num))
    rw [Complex.cpow_neg_one]
    refine inv_ne_zero ?_
    exact_mod_cast fun h => Pa_ne_bot K V a (Ideal.absNorm_eq_zero_iff.1 h)
  have hpos : 0 < Real.sqrt (residueK K * eulerE K) :=
    Real.sqrt_pos.2 (mul_pos (dedekindZeta_residue_pos K.K) (eulerE_pos K))
  have h := delange_ideals K.F hD w 1
    (fun I => Set.indicator_nonneg (fun _ _ => zero_le_one) I)
    (fun I => Set.indicator_le_self' (fun _ _ => zero_le_one) I)
    (by simp [hw, hbot]) (1 / 2) (fun s => cFac K V a s * g s) (fun _ => 0) (by norm_num)
    (fun s hs => ((differentiable_cFac K V a).analyticAt s).mul (hg s hs))
    (fun _ _ => analyticAt_const)
    (mul_ne_zero hc1 (by rw [hg1]; exact_mod_cast hpos.ne')) hser
  have hlim : (cFac K V a 1 * g 1).re / Real.Gamma (1 / 2) = EQO.dProd K V a * EQO.bK K := by
    rw [cFac_one, hg1, ← Complex.ofReal_mul, Complex.ofReal_re, Real.Gamma_one_half_eq, bK_eq]
    ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with y hy
  rw [ncard_eq_sum_idLe K.F _ hbot (by linarith)]
  have hL : 0 < Real.log y := Real.log_pos hy
  have e1 : Real.log y ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt (Real.log y))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hL.le]; norm_num
  rw [e1]
  have : Real.sqrt (Real.log y) ≠ 0 := (Real.sqrt_pos.2 hL).ne'
  field_simp
  rfl

end
end EQE
end PartIV
end ArithmeticRigidity
