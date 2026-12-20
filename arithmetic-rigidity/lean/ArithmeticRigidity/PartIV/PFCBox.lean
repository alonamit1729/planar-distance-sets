/-
# Part IV, Proposition `nc:prop:F`, Step 2/5: the box with an arbitrary class `g₀`

Paper: `hexagon/part4.tex`, lines 2599-2609 (`nc:eq:orth` with the class `g_π`), 2711 ("In
particular every pattern occurs"). Abstract; no hypotheses; axioms `propext`,
`Classical.choice`, `Quot.sound`.

* `boxSolG g lo hi g₀`: the exponent vectors `k` of the box with `∏ g_i^{k_i} = g₀`.
* `card_mul_boxSolG` (`nc:eq:orth` for `ξ̃ = 1`):
  `|G| · #{…} = ∑_χ χ̄(g₀) ∏_i ∑_{k=lo_i}^{hi_i} χ(g_i)^k`.
* `boxSolG_bound`: `| |G| · #{…} - |Box| | ≤ |G| (√3/2)^{k₁} |Box|` under the hypothesis of
  `boxSol_bound`; `boxSolG_nonempty`: if moreover `|G| (√3/2)^{k₁} < 1`, there is a solution.
-/
import ArithmeticRigidity.PartIV.PFCChar

open Finset
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace PFC

noncomputable section

variable {ι : Type*} [Fintype ι] {G : Type*} [CommGroup G]

/-- The exponent vectors `k` of the box with `∏ g_i^{k_i} = g₀`. -/
def boxSolG (g : ι → G) (lo hi : ι → ℤ) (g₀ : G) : Finset (ι → ℤ) :=
  (box lo hi).filter fun k => ∏ i, g i ^ k i = g₀

theorem mem_boxSolG {g : ι → G} {lo hi : ι → ℤ} {g₀ : G} {k : ι → ℤ} :
    k ∈ boxSolG g lo hi g₀ ↔ (∀ i, lo i ≤ k i ∧ k i ≤ hi i) ∧ ∏ i, g i ^ k i = g₀ := by
  simp [boxSolG, mem_box]

variable [Finite G]

/-- **`nc:eq:orth`** (for `ξ̃ = 1`) with the class `g₀ = g_π`. -/
theorem card_mul_boxSolG (g : ι → G) (lo hi : ι → ℤ) (g₀ : G) :
    (Nat.card G : ℂ) * ((boxSolG g lo hi g₀).card : ℂ)
      = ∑ χ : G →* ℂˣ, ((χ g₀⁻¹ : ℂˣ) : ℂ) *
          ∏ i, ∑ k ∈ Finset.Icc (lo i) (hi i), ((χ (g i) : ℂˣ) : ℂ) ^ k := by
  have h1 : ∀ χ : G →* ℂˣ, ((χ g₀⁻¹ : ℂˣ) : ℂ) *
      ∏ i, ∑ k ∈ Finset.Icc (lo i) (hi i), ((χ (g i) : ℂˣ) : ℂ) ^ k
      = ∑ x ∈ box lo hi, ((χ (g₀⁻¹ * ∏ i, g i ^ x i) : ℂˣ) : ℂ) := by
    intro χ
    rw [Finset.prod_univ_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [map_mul, Units.val_mul, map_prod, Units.coe_prod]
    congr 1
    exact prod_congr rfl fun i _ => by rw [map_zpow, Units.val_zpow_eq_zpow_val]
  have hfilt : (box lo hi).filter (fun x => g₀⁻¹ * ∏ i, g i ^ x i = 1) = boxSolG g lo hi g₀ := by
    unfold boxSolG
    refine Finset.filter_congr fun x _ => ?_
    rw [inv_mul_eq_one]
    exact eq_comm
  rw [sum_congr rfl fun χ _ => h1 χ, sum_comm, sum_congr rfl fun x _ => sum_char _, sum_ite,
    sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm, hfilt]

/-- The count for an arbitrary class: `| |G| N - |Box| | ≤ |G| (√3/2)^{k₁} |Box|`. -/
theorem boxSolG_bound (g : ι → G) {lo hi : ι → ℤ} (h : ∀ i, lo i ≤ hi i) (g₀ : G) (k₁ : ℕ)
    (hT : ∀ χ : G →* ℂˣ, χ ≠ 1 → ∃ T : Finset ι, k₁ ≤ T.card ∧
      ∀ i ∈ T, lo i < hi i ∧ ((χ (g i) : ℂˣ) : ℂ).re ≤ 1 / 2) :
    |(Nat.card G : ℝ) * ((boxSolG g lo hi g₀).card : ℝ) - ∏ i, ((hi i : ℝ) - lo i + 1)|
      ≤ (Nat.card G : ℝ) * (Real.sqrt 3 / 2) ^ k₁ * ∏ i, ((hi i : ℝ) - lo i + 1) := by
  set B : ℝ := ∏ i, ((hi i : ℝ) - lo i + 1) with hB
  have hBn : ∀ i, (0 : ℝ) ≤ (hi i : ℝ) - lo i + 1 := fun i => by
    have : (lo i : ℝ) ≤ hi i := by exact_mod_cast h i
    linarith
  have hB0 : 0 ≤ B := prod_nonneg fun i _ => hBn i
  set r : ℝ := Real.sqrt 3 / 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    have : Real.sqrt 3 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [hr]; linarith
  set S : (G →* ℂˣ) → ℂ := fun χ => ((χ g₀⁻¹ : ℂˣ) : ℂ) *
    ∏ i, ∑ k ∈ Finset.Icc (lo i) (hi i), ((χ (g i) : ℂˣ) : ℂ) ^ k with hS
  have hS1 : S 1 = (B : ℂ) := by
    simp only [hS, MonoidHom.one_apply, Units.val_one, one_mul]
    exact prod_box_card h
  have hmain : (Nat.card G : ℂ) * ((boxSolG g lo hi g₀).card : ℂ) - (B : ℂ)
      = ∑ χ ∈ (univ : Finset (G →* ℂˣ)).erase 1, S χ := by
    rw [card_mul_boxSolG, ← hS1, ← Finset.add_sum_erase _ _ (mem_univ (1 : G →* ℂˣ))]
    ring
  have hterm : ∀ χ : G →* ℂˣ, χ ≠ 1 → ‖S χ‖ ≤ r ^ k₁ * B := by
    intro χ hχ
    obtain ⟨T, hTc, hT'⟩ := hT χ hχ
    calc ‖S χ‖ = ∏ i, ‖∑ k ∈ Finset.Icc (lo i) (hi i), ((χ (g i) : ℂˣ) : ℂ) ^ k‖ := by
          rw [hS, norm_mul, norm_char, one_mul, norm_prod]
      _ ≤ ∏ i, ((if i ∈ T then r else 1) * ((hi i : ℝ) - lo i + 1)) := by
          refine prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
          split_ifs with hi'
          · exact norm_sum_Icc_le (norm_char χ (g i)) (hT' i hi').2 (hT' i hi').1
          · rw [one_mul]; exact norm_sum_Icc_le_card (norm_char χ (g i)) (h i)
      _ = r ^ T.card * B := by
          rw [prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, prod_const]
      _ ≤ r ^ k₁ * B := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1 hTc) hB0
  have hnorm : |(Nat.card G : ℝ) * ((boxSolG g lo hi g₀).card : ℝ) - B|
      = ‖(Nat.card G : ℂ) * ((boxSolG g lo hi g₀).card : ℂ) - (B : ℂ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  rw [hnorm, hmain]
  calc ‖∑ χ ∈ (univ : Finset (G →* ℂˣ)).erase 1, S χ‖
      ≤ ∑ χ ∈ (univ : Finset (G →* ℂˣ)).erase 1, ‖S χ‖ := norm_sum_le _ _
    _ ≤ ∑ _χ ∈ (univ : Finset (G →* ℂˣ)).erase 1, r ^ k₁ * B :=
        sum_le_sum fun χ hχ => hterm χ (Finset.ne_of_mem_erase hχ)
    _ = (((univ : Finset (G →* ℂˣ)).erase 1).card : ℝ) * (r ^ k₁ * B) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (Nat.card G : ℝ) * (r ^ k₁ * B) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hr0 _) hB0)
        have h1 : ((univ : Finset (G →* ℂˣ)).erase 1).card ≤ Nat.card G := by
          rw [← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ, Nat.card_eq_fintype_card]
          exact (Finset.card_erase_le).trans (le_of_eq Finset.card_univ)
        exact_mod_cast h1
    _ = (Nat.card G : ℝ) * r ^ k₁ * B := by ring

/-- If `|G| (√3/2)^{k₁} < 1`, every class `g₀` is attained in the box. -/
theorem boxSolG_nonempty (g : ι → G) {lo hi : ι → ℤ} (h : ∀ i, lo i ≤ hi i) (g₀ : G) (k₁ : ℕ)
    (hT : ∀ χ : G →* ℂˣ, χ ≠ 1 → ∃ T : Finset ι, k₁ ≤ T.card ∧
      ∀ i ∈ T, lo i < hi i ∧ ((χ (g i) : ℂˣ) : ℂ).re ≤ 1 / 2)
    (hk : (Nat.card G : ℝ) * (Real.sqrt 3 / 2) ^ k₁ < 1) :
    (boxSolG g lo hi g₀).Nonempty := by
  have hb := boxSolG_bound g h g₀ k₁ hT
  have hB : 0 < ∏ i, ((hi i : ℝ) - lo i + 1) := prod_pos fun i _ => by
    have : (lo i : ℝ) ≤ hi i := by exact_mod_cast h i
    linarith
  rw [← Finset.card_pos]
  by_contra hcon
  have h0 : (boxSolG g lo hi g₀).card = 0 := by omega
  rw [h0, Nat.cast_zero, mul_zero, zero_sub, abs_neg, abs_of_pos hB] at hb
  nlinarith

end
end PFC
end PartIV
end ArithmeticRigidity
