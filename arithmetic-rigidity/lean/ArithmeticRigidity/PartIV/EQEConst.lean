/-
# Part IV, Section `nc:sec:EQ`: the constant of `𝒟₁` (package `EQE`)

See the header of `EQEFinal.lean`. Here:

* `absNorm_map`: `N(𝔪𝒪_K) = N𝔪²`; `absNorm_Pov`: the exact norm `N𝔓 = N𝔭^{m_𝔭}` of the prime
  above a prime `𝔭` of `F` that does not split (`m_𝔭 = 2` inert, `1` ramified);
* `stableEquiv`: the primes of `F` that do not split and the conjugation-stable primes of `K`;
* `exp_hD_one : exp(h(1)) = E` (`eulerE`);
* **`d1Value`**: `𝒟₁(s) = (s-1)^{-1/2} g₁(s)` with `g₁(1) = √(ρ_K E)`.
-/
import ArithmeticRigidity.PartIV.EQED1
import ArithmeticRigidity.PartIV.PFNorm
import ArithmeticRigidity.PartIV.LemGFibre

open Filter Topology NumberField IsDedekindDomain
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace EQE

open PartIII EQ EQS EQI

noncomputable section

attribute [local instance] numberField_K numberField_F algebraFK

variable (K : CField)

/-! ## Exact norms -/

theorem absNorm_map (I : Ideal (𝓞 K.F)) :
    Ideal.absNorm (I.map (inclO K)) = Ideal.absNorm I ^ 2 := by
  have h := Ideal.absNorm_algebraMap (𝓞 K.F) (𝓞 K.K) I
  have h2 : Module.finrank (𝓞 K.F) (𝓞 K.K) = 2 := by
    rw [← finrank_FK K]
    exact (IsFractionRing.finrank_eq (𝓞 K.F) K.F (𝓞 K.K) K.K).symm
  rw [h2] at h
  exact h

/-- The exact norm of the prime above a prime that does not split. -/
theorem absNorm_Pov {𝔭 : PrimeF K} (hns : ¬ IsSplitPrime K 𝔭) :
    Ideal.absNorm (Pov K 𝔭).asIdeal = Ideal.absNorm 𝔭.asIdeal ^ mD K 𝔭 := by
  have hmap := absNorm_map K 𝔭.asIdeal
  by_cases hin : IsInert K 𝔭
  · have hk : kindOf K 𝔭 = .inert := by
      unfold kindOf; simp [hns, not_isRam_of_inert K hin]
    obtain ⟨D, -⟩ := NKLevel.nonSplitData_inert K 𝔭 hk
    have h1 : D.𝔓.asIdeal = (Pov K 𝔭).asIdeal :=
      NKLevel.unique_prime_over K hns (liesOver_Pov K 𝔭) D.𝔓.isPrime
        (by rw [D.map_eq, pow_one])
    have hm : mD K 𝔭 = 2 := by unfold mD; rw [if_pos hin]
    rw [D.map_eq, pow_one, h1] at hmap
    rw [hm, hmap]
  · have hram := isRam_of_not_prime K hns hin
    have hk : kindOf K 𝔭 = .ramified := by unfold kindOf; simp [hns, hram]
    obtain ⟨D, -⟩ := NKLevel.nonSplitData_ramified K 𝔭 hk
    have h1 : D.𝔓.asIdeal = (Pov K 𝔭).asIdeal :=
      NKLevel.unique_prime_over K hns (liesOver_Pov K 𝔭) D.𝔓.isPrime
        (by rw [D.map_eq]; exact Ideal.pow_le_self two_ne_zero)
    have hm : mD K 𝔭 = 1 := by unfold mD; rw [if_neg hin]
    rw [D.map_eq, map_pow, h1] at hmap
    rw [hm, pow_one]
    exact Nat.pow_left_injective two_ne_zero hmap

theorem nP_Pov {𝔭 : PrimeF K} (hns : ¬ IsSplitPrime K 𝔭) (s : ℂ) :
    nP K.K (Pov K 𝔭) s = (nP K.F 𝔭 s) ^ mD K 𝔭 := by
  unfold nP
  rw [absNorm_Pov K hns, cast_pow_cpow]

/-- At a prime that does not split, the term of `h` is `-log(1 - N𝔓^{-s})`. -/
theorem tTerm_eq {𝔭 : PrimeF K} (hns : ¬ IsSplitPrime K 𝔭) (s : ℂ) :
    tTerm K 𝔭 s = -Complex.log (1 + -(nP K.K (Pov K 𝔭) s)) := by
  unfold tTerm
  rw [if_neg hns, pow_one, ← nP_Pov K hns]
  ring

/-! ## The primes of `K` that are stable under conjugation -/

theorem stable_Pov {𝔭 : PrimeF K} (hns : ¬ IsSplitPrime K 𝔭) : IsConjStablePrime K (Pov K 𝔭) := by
  by_contra hcon
  exact hns ⟨Pov K 𝔭, liesOver_Pov K 𝔭, hcon⟩

theorem not_split_below {𝔓 : PrimeK K} (h : IsConjStablePrime K 𝔓) :
    ¬ IsSplitPrime K (EQO.belowP K 𝔓) :=
  fun hs => LemG.not_stable_of_split hs (EQO.liesOver_belowP K 𝔓) h

theorem Pov_below {𝔓 : PrimeK K} (h : IsConjStablePrime K 𝔓) : Pov K (EQO.belowP K 𝔓) = 𝔓 := by
  refine HeightOneSpectrum.ext ?_
  refine (NKLevel.unique_prime_over K (not_split_below K h) (liesOver_Pov K _) 𝔓.isPrime ?_).symm
  rw [Ideal.map_le_iff_le_comap]
  exact le_of_eq (EQO.liesOver_belowP K 𝔓).symm

/-- The primes of `F` that do not split in `K`, and the primes of `K` stable under `τ`. -/
def stableEquiv : {𝔭 : PrimeF K // ¬ IsSplitPrime K 𝔭} ≃ {𝔓 : PrimeK K // IsConjStablePrime K 𝔓} where
  toFun 𝔭 := ⟨Pov K 𝔭.1, stable_Pov K 𝔭.2⟩
  invFun 𝔓 := ⟨EQO.belowP K 𝔓.1, not_split_below K 𝔓.2⟩
  left_inv 𝔭 := Subtype.ext (EQO.belowP_eq K (liesOver_Pov K 𝔭.1))
  right_inv 𝔓 := Subtype.ext (Pov_below K 𝔓.2)

/-! ## `exp(h(1)) = E` -/

/-- The real term of `h(1)`. -/
def rTerm (𝔭 : PrimeF K) : ℝ :=
  if IsSplitPrime K 𝔭 then 0 else -Real.log (1 - ((Ideal.absNorm (Pov K 𝔭).asIdeal : ℕ) : ℝ)⁻¹)

theorem inv_absNorm_lt_one (𝔓 : PrimeK K) : ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ)⁻¹ < 1 := by
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔓.asIdeal : ℕ) := by exact_mod_cast two_le_absNorm K.K 𝔓
  exact inv_lt_one_of_one_lt₀ (by linarith)

theorem tTerm_one (𝔭 : PrimeF K) : tTerm K 𝔭 1 = (rTerm K 𝔭 : ℂ) := by
  unfold rTerm
  by_cases hns : IsSplitPrime K 𝔭
  · unfold tTerm; rw [if_pos hns, if_pos hns]; simp
  · rw [tTerm_eq K hns, if_neg hns]
    have h1 := inv_absNorm_lt_one K (Pov K 𝔭)
    have e : (1 : ℂ) + -(nP K.K (Pov K 𝔭) 1) =
        ((1 - ((Ideal.absNorm (Pov K 𝔭).asIdeal : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
      unfold nP
      rw [Complex.cpow_neg_one]
      push_cast; ring
    rw [e, ← Complex.ofReal_log (by linarith)]
    push_cast; ring

theorem summable_rTerm : Summable (rTerm K) := by
  have ht : Summable (fun 𝔭 : PrimeF K => tTerm K 𝔭 1) :=
    Summable.of_norm_bounded (summable_uB K) (fun 𝔭 => norm_tTerm_le K 𝔭 (by norm_num))
  rw [← Complex.summable_ofReal]
  exact ht.congr (tTerm_one K)

theorem hD_one : hD K 1 = ((∑' 𝔭 : PrimeF K, rTerm K 𝔭 : ℝ) : ℂ) := by
  unfold hD
  rw [Complex.ofReal_tsum]
  exact tsum_congr (tTerm_one K)

/-- **`exp(h(1)) = E`**. -/
theorem exp_hD_one : Complex.exp (hD K 1) = (eulerE K : ℂ) := by
  rw [hD_one, ← Complex.ofReal_exp]
  congr 1
  have h1 := (summable_rTerm K).hasSum.rexp
  rw [← h1.tprod_eq]
  unfold eulerE
  rw [← (stableEquiv K).tprod_eq]
  have h2 : ∀ 𝔭 : PrimeF K, (Real.exp ∘ rTerm K) 𝔭 =
      Set.mulIndicator {𝔭 : PrimeF K | ¬ IsSplitPrime K 𝔭}
        (fun 𝔭 => (1 - ((Ideal.absNorm (Pov K 𝔭).asIdeal : ℕ) : ℝ)⁻¹)⁻¹) 𝔭 := by
    intro 𝔭
    simp only [Function.comp_apply, rTerm]
    by_cases hns : IsSplitPrime K 𝔭
    · rw [if_pos hns, Real.exp_zero, Set.mulIndicator_of_notMem (by simpa using hns)]
    · rw [if_neg hns, Real.exp_neg, Real.exp_log (by linarith [inv_absNorm_lt_one K (Pov K 𝔭)]),
        Set.mulIndicator_of_mem (by simpa using hns)]
  rw [tprod_congr h2, ← tprod_subtype]
  rfl

/-! ## The value `g₁(1)` -/

theorem eulerE_pos : 0 < eulerE K := by
  have h : (eulerE K : ℂ) = ((Real.exp (∑' 𝔭 : PrimeF K, rTerm K 𝔭) : ℝ) : ℂ) := by
    rw [← exp_hD_one, hD_one, Complex.ofReal_exp]
  rw [Complex.ofReal_inj.1 h]
  exact Real.exp_pos _

theorem D1_real {x : ℝ} (hx : 1 < x) : ∃ r : ℝ, 0 ≤ r ∧ D1 K (x : ℂ) = (r : ℂ) := by
  have hs : 1 < ((x : ℂ)).re := by simpa using hx
  refine ⟨∑' I : Ideal (𝓞 K.F), if I ∈ SNorm K then ((Ideal.absNorm I : ℕ) : ℝ) ^ (-x) else 0,
    tsum_nonneg fun I => by split_ifs <;> positivity, ?_⟩
  rw [D1_eq_tsum K hs, Complex.ofReal_tsum]
  refine tsum_congr fun I => ?_
  unfold d1Term
  split_ifs
  · rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]; simp
  · simp

/-- **`𝒟₁(s) = (s-1)^{-1/2} g₁(s)` with `g₁(1) = √(ρ_K E)`**. -/
theorem d1Value (hZ : HeckeZeta K.K) :
    ∃ g : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ g s) ∧
      g 1 = ((Real.sqrt (residueK K * eulerE K) : ℝ) : ℂ) ∧
      ∀ s : ℂ, 1 < s.re → D1 K s = (s - 1) ^ (-(1 / 2 : ℂ)) * g s := by
  obtain ⟨g, hg, -, hD1⟩ := d1Form K hZ
  obtain ⟨g0, hg0, hzeta, -⟩ := hZ
  refine ⟨g, hg, ?_, hD1⟩
  have hgc : Tendsto (fun x : ℝ => g (x : ℂ)) (𝓝[>] 1) (𝓝 (g 1)) := by
    have h1 : ContinuousAt g ((1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_one]; exact (hg 1 (by simp)).continuousAt
    have := (h1.comp (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ)))).tendsto
    simpa [Function.comp_def] using this.mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x := self_mem_nhdsWithin
  -- for real `x > 1`: `g(x) = (x-1)^{1/2} 𝒟₁(x)`
  have hgx : ∀ x : ℝ, 1 < x → g (x : ℂ) = ((x : ℂ) - 1) ^ (1 / 2 : ℂ) * D1 K (x : ℂ) := by
    intro x hx
    have hs : 1 < ((x : ℂ)).re := by simpa using hx
    have h0 : (x : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hx.ne'
    rw [hD1 _ hs, ← mul_assoc, ← Complex.cpow_add _ _ h0]
    norm_num
  -- `g(1)` is real and nonnegative
  have hreal : g 1 ∈ {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := by
    have hcl : IsClosed {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} :=
      (isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_re)
    refine hcl.mem_of_tendsto hgc ?_
    filter_upwards [hmem] with x hx
    obtain ⟨r, hr0, hr⟩ := D1_real K hx
    rw [hgx x hx, hr]
    have e : ((x : ℂ) - 1) ^ (1 / 2 : ℂ) = (((x - 1) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by linarith)]; push_cast; rfl
    rw [e, ← Complex.ofReal_mul]
    exact ⟨Complex.ofReal_im _, by
      rw [Complex.ofReal_re]; exact mul_nonneg (Real.rpow_nonneg (by linarith) _) hr0⟩
  -- `g(1)² = ρ_K E`
  have hsq : g 1 ^ 2 = ((residueK K * eulerE K : ℝ) : ℂ) := by
    have hha : ContinuousAt (hD K) 1 :=
      ((differentiableOn_hD K).differentiableAt
        ((isOpen_re_gt _).mem_nhds (by show (3 / 4 : ℝ) < (1 : ℂ).re; norm_num))).continuousAt
    have hR : Tendsto (fun x : ℝ => ((dedekindZeta_residue K.K : ℂ) + ((x : ℂ) - 1) * g0 (x : ℂ)) *
        Complex.exp (hD K (x : ℂ))) (𝓝[>] 1)
        (𝓝 (((dedekindZeta_residue K.K : ℂ) + ((1 : ℂ) - 1) * g0 1) * Complex.exp (hD K 1))) := by
      have hc : ContinuousAt (fun s : ℂ => ((dedekindZeta_residue K.K : ℂ) + (s - 1) * g0 s) *
          Complex.exp (hD K s)) ((1 : ℝ) : ℂ) := by
        rw [Complex.ofReal_one]
        exact (continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
          (hg0.continuous.continuousAt))).mul hha.cexp
      have := (hc.comp (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ)))).tendsto
      simpa [Function.comp_def] using this.mono_left nhdsWithin_le_nhds
    have hL : Tendsto (fun x : ℝ => g (x : ℂ) ^ 2) (𝓝[>] 1) (𝓝 (g 1 ^ 2)) := hgc.pow 2
    have heq : ∀ᶠ x : ℝ in 𝓝[>] 1, g (x : ℂ) ^ 2 =
        ((dedekindZeta_residue K.K : ℂ) + ((x : ℂ) - 1) * g0 (x : ℂ)) *
          Complex.exp (hD K (x : ℂ)) := by
      filter_upwards [hmem] with x hx
      have hs : 1 < ((x : ℂ)).re := by simpa using hx
      have h0 : (x : ℂ) - 1 ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast hx.ne'
      have e1 : (((x : ℂ) - 1) ^ (1 / 2 : ℂ)) ^ 2 = (x : ℂ) - 1 := by
        rw [← Complex.cpow_nat_mul]; norm_num
      have e2 : D1 K (x : ℂ) ^ 2 = dedekindZeta K.K (x : ℂ) * Complex.exp (hD K (x : ℂ)) := by
        rw [(D1_eq_exp K hs).2, ← Complex.exp_natCast_mul, dedekindZeta_eq_exp hs, ← Complex.exp_add]
        congr 1
        exact_mod_cast two_d1Log K hs
      rw [hgx x hx, mul_pow, e1, e2, hzeta _ hs]
      field_simp
    have := tendsto_nhds_unique (hL.congr' heq) hR
    rw [this, exp_hD_one]
    simp [residueK]
  obtain ⟨him, hre⟩ := hreal
  have hg1 : g 1 = ((g 1).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [hg1] at hsq ⊢
  have h2 : (g 1).re ^ 2 = residueK K * eulerE K := by exact_mod_cast hsq
  congr 1
  rw [← h2, Real.sqrt_sq hre]

end
end EQE
end PartIV
end ArithmeticRigidity
