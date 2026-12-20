/-
# Part IV, Section `nc:sec:EQ`: Lemma `nc:lem:dirichlet`(c) (package `EQE`)

See the header of `EQEFinal.lean`. For a number field `k`:

* `count_ideals`: `#{𝔪 ≠ 0 : N𝔪 ≤ y} = (ρ_k + o(1)) y` (Mathlib);
* `isGrossen_conj`, `isNormPower_of_conj`: the conjugate of a Grössencharacter;
* `hecke_small`: `∑_{N𝔪 ≤ y} υ(𝔪) = o(y)` for a Grössencharacter `υ` modulo `(1)` that is not of
  the form `N^{it}`, from (D), (H).
-/
import ArithmeticRigidity.PartIV.EQETaub

open Filter Topology NumberField
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace EQE

open EQ EQI

noncomputable section

variable (k : Type) [Field k] [NumberField k]

/-- **Lemma `nc:lem:dirichlet`(c), first part** (Mathlib's count of ideals). -/
theorem count_ideals :
    Tendsto (fun y : ℝ => (({𝔪 : Ideal (𝓞 k) | 𝔪 ≠ ⊥ ∧
      (Ideal.absNorm 𝔪 : ℝ) ≤ y}).ncard : ℝ) / y) atTop (𝓝 (dedekindZeta_residue k)) := by
  have h := Ideal.tendsto_norm_le_div_atTop₀ k
  rw [← dedekindZeta_residue_def] at h
  refine h.congr fun y => ?_
  congr 2
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr ⟨fun I => ⟨I.1.1, mem_nonZeroDivisors_iff_ne_zero.1 I.1.2, I.2⟩,
    fun 𝔪 => ⟨⟨𝔪.1, mem_nonZeroDivisors_iff_ne_zero.2 𝔪.2.1⟩, 𝔪.2.2⟩, fun _ => rfl, fun _ => rfl⟩

variable {k}

theorem isCoprime_top' (I : Ideal (𝓞 k)) : IsCoprime I (⊤ : Ideal (𝓞 k)) := by
  rw [← Ideal.one_eq_top]; exact isCoprime_one_right

theorem heckeSeries_top' (υ : Ideal (𝓞 k) → ℂ) (s : ℂ) :
    heckeSeries k ⊤ υ s = ∑' I, heckeTerm k υ s I := by
  unfold heckeSeries heckeTerm
  refine tsum_congr fun I => ?_
  simp [isCoprime_top' I]

/-- The conjugate of a Grössencharacter modulo `𝔣` is one. -/
theorem isGrossen_conj {𝔣 : Ideal (𝓞 k)} {υ : Ideal (𝓞 k) → ℂ} (h : IsGrossen k 𝔣 υ) :
    IsGrossen k 𝔣 (fun I => (starRingEnd ℂ) (υ I)) := by
  obtain ⟨⟨hm, hn⟩, ωf, ωinf, ⟨hc, hmul, hnorm⟩, hα⟩ := h
  refine ⟨⟨fun A B hA hB => by show (starRingEnd ℂ) (υ (A * B)) = _; rw [hm A B hA hB, map_mul],
    fun A hA => by show ‖(starRingEnd ℂ) (υ A)‖ = 1; rw [RCLike.norm_conj]; exact hn A hA⟩,
    ωf.ringHomComp (starRingEnd ℂ), fun x => (starRingEnd ℂ) (ωinf x),
    ⟨Complex.continuous_conj.comp_continuousOn hc,
      fun x y hx hy => by show (starRingEnd ℂ) (ωinf (x * y)) = _; rw [hmul x y hx hy, map_mul],
      fun x hx => by show ‖(starRingEnd ℂ) (ωinf x)‖ = 1; rw [RCLike.norm_conj]; exact hnorm x hx⟩,
    fun α hα0 hcop => ?_⟩
  show (starRingEnd ℂ) (υ (Ideal.span {α})) = _
  rw [hα α hα0 hcop, map_mul]
  rfl

theorem conj_natCast_cpow (n : ℕ) (t : ℝ) :
    (starRingEnd ℂ) ((n : ℂ) ^ ((t : ℂ) * Complex.I)) = (n : ℂ) ^ (((-t : ℝ) : ℂ) * Complex.I) := by
  have harg : ((n : ℂ)).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm
  have h := Complex.cpow_conj (n : ℂ) ((t : ℂ) * Complex.I) harg
  rw [Complex.conj_natCast] at h
  rw [← h]
  congr 1
  simp

/-- If the conjugate of `υ` is of the form `N^{it}`, so is `υ`. -/
theorem isNormPower_of_conj {𝔣 : Ideal (𝓞 k)} {υ : Ideal (𝓞 k) → ℂ}
    (h : IsNormPower k 𝔣 (fun I => (starRingEnd ℂ) (υ I))) : IsNormPower k 𝔣 υ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨-t, fun 𝔠 h0 hc => ?_⟩
  have := congrArg (starRingEnd ℂ) (ht 𝔠 h0 hc)
  rw [Complex.conj_conj] at this
  rw [this, conj_natCast_cpow]

theorem sub_one_ne_zero {s : ℂ} (hs : 1 < s.re) : s - 1 ≠ 0 := by
  intro h
  have : s.re = 1 := by rw [sub_eq_zero.1 h]; simp
  linarith

/-- **Lemma `nc:lem:dirichlet`(c), second part**: `∑_{N𝔪 ≤ y} υ(𝔪) = o(y)` for a
Grössencharacter `υ` modulo `(1)` that is not of the form `N^{it}`. -/
theorem hecke_small (hD : Delange) (hL : HeckeL k) (hZ : HeckeZeta k) (υ : Ideal (𝓞 k) → ℂ)
    (hG : IsGrossen k ⊤ υ) (hN : ¬ IsNormPower k ⊤ υ) :
    Tendsto (fun y : ℝ => (∑ᶠ 𝔪 ∈ {𝔪 : Ideal (𝓞 k) | 𝔪 ∈ {𝔪 : Ideal (𝓞 k) | 𝔪 ≠ ⊥} ∧
      (Ideal.absNorm 𝔪 : ℝ) ≤ y}, υ 𝔪) / (y : ℂ)) atTop (𝓝 0) := by
  obtain ⟨g0, hg0, hzeta, -⟩ := hZ
  obtain ⟨L, hLd, hLs, -⟩ := hL ⊤ υ (by simp) hG hN
  obtain ⟨L', hLd', hLs', -⟩ := hL ⊤ _ (by simp) (isGrossen_conj hG)
    (fun h => hN (isNormPower_of_conj h))
  set w : Ideal (𝓞 k) → ℝ := fun I => Set.indicator {𝔪 : Ideal (𝓞 k) | 𝔪 ≠ ⊥} (fun _ => (1 : ℝ)) I
    with hw
  set υ' : Ideal (𝓞 k) → ℂ := fun I => if I = ⊥ then 0 else υ I with hυ'
  have hw1 : ∀ I, I ≠ ⊥ → w I = 1 := fun I hI => by simp [hw, hI]
  have hwb : w ⊥ = 0 := by simp [hw]
  have hterm : ∀ (χ : Ideal (𝓞 k) → ℂ) (χ' : Ideal (𝓞 k) → ℂ), (∀ I, I ≠ ⊥ → χ' I = χ I) →
      ∀ (s : ℂ) (I : Ideal (𝓞 k)), ((w I : ℂ) * χ' I) * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) =
        heckeTerm k χ s I := by
    intro χ χ' hχ s I
    unfold heckeTerm
    by_cases hI : I = ⊥
    · simp [hI, hwb]
    · rw [if_pos hI, hw1 I hI, hχ I hI]; simp
  have h := small_of_delange k hD w 1 (fun I => Set.indicator_nonneg (fun _ _ => zero_le_one) I)
    (fun I => Set.indicator_le_self' (fun _ _ => zero_le_one) I) hwb υ'
    (fun I => by
      by_cases hI : I = ⊥
      · simp [hυ', hI]
      · simp only [hυ', if_neg hI]; exact (hG.1.2 I hI).le)
    1 (fun _ => (dedekindZeta_residue k : ℂ)) g0 L L' one_pos (fun _ _ => analyticAt_const)
    (fun s _ => hg0.analyticAt s) (fun s _ => hLd.analyticAt s) (fun s _ => hLd'.analyticAt s)
    (by exact_mod_cast (dedekindZeta_residue_pos k).ne')
    (fun s hs => by
      rw [Complex.ofReal_one, Complex.cpow_neg_one, ← div_eq_inv_mul, ← hzeta s hs,
        ← tsum_heckeTerm_one hs]
      refine tsum_congr fun I => ?_
      have := hterm (fun _ => 1) (fun _ => 1) (fun _ _ => rfl) s I
      rw [← this]; ring)
    (fun s hs => by
      rw [hLs s hs, heckeSeries_top']
      exact tsum_congr fun I => hterm υ υ' (fun I hI => by simp [hυ', hI]) s I)
    (fun s hs => by
      rw [hLs' s hs, heckeSeries_top']
      exact tsum_congr fun I => hterm (fun I => (starRingEnd ℂ) (υ I))
        (fun I => (starRingEnd ℂ) (υ' I)) (fun I hI => by simp [hυ', hI]) s I)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with y hy
  have e := finsum_eq_sum_idLe k {𝔪 : Ideal (𝓞 k) | 𝔪 ≠ ⊥} (by simp) υ hy
  rw [show (∑ᶠ (𝔪 : Ideal (𝓞 k)) (_ : 𝔪 ≠ ⊥ ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y), υ 𝔪) = _ from e]
  congr 1
  · refine Finset.sum_congr rfl fun I hI => ?_
    have hI0 : I ≠ ⊥ := ((mem_idLe' k).1 hI).1
    simp only [hυ', hw, if_neg hI0]
  · rw [sub_self, Real.rpow_zero, mul_one]

end
end EQE
end PartIV
end ArithmeticRigidity
