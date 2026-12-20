/-
# Part IV, Proposition `nc:prop:F`, Steps 2-5: abstract ingredients for `nc:eq:xiavg`

Paper: `hexagon/part4.tex`, lines 2596-2601 (`nc:eq:orth` for a general `ξ̃`), 2693-2695 (the
extension `ξ̃`, "(P)"), 2713-2720 (`nc:eq:xiavg`). No hypotheses; axioms `propext`,
`Classical.choice`, `Quot.sound`.

* `divisibleCircle`, **`exists_extension`**: a character (a homomorphism to `Circle`) of a subgroup
  of an abelian group extends to the group (Baer's criterion, `Module.Baer.of_isDivisibleBy`).
* **`card_mul_boxSum`** (`nc:eq:orth` for a general twist): for `g : ι → G`, `z : ι → ℂ`,
  `|G| ∑_{k ∈ Box, ∏ g_i^{k_i} = 1} ∏ z_i^{k_i} = ∑_χ ∏_i ∑_{k=lo_i}^{hi_i} (χ(g_i) z_i)^k`
  (`PFC.card_mul_boxSol` is the case `z = 1`).
* **`boxSum_bound`**: if `|z_i| = 1` and for every character `χ` of `G` (the trivial one included)
  at least `k₁` indices have `lo_i < hi_i` and `Re(χ(g_i) z_i) ≤ 1/2`, then
  `|G| |∑ …| ≤ |G| (√3/2)^{k₁} |Box|`.
-/
import ArithmeticRigidity.PartIV.PFCChar

open Finset
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace PFX

open PFC

noncomputable section

/-! ## Extension of characters -/

/-- The circle group is divisible. -/
theorem divisibleCircle : IsDivisibleBy (Additive Circle) ℕ where
  exists_div z n hn := by
    refine ⟨Additive.ofMul (Circle.exp (Complex.arg (Additive.toMul z : Circle) / n)), ?_⟩
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_ofMul, ← Circle.exp_natCast_mul]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [mul_div_cancel₀ _ hn', Circle.exp_arg]

/-- **(P) of the paper** (extension of characters): a character of a subgroup of an abelian group
extends to the group (the circle is divisible). -/
theorem exists_extension {A : Type*} [CommGroup A] (H : Subgroup A) (f : H →* Circle) :
    ∃ F : A →* Circle, ∀ h : H, F (h : A) = f h := by
  have := divisibleCircle
  obtain ⟨g, hg⟩ := (Module.Baer.of_isDivisibleBy (Additive Circle)).extension_property_addMonoidHom
    (MonoidHom.toAdditive H.subtype) (fun x y h => Additive.toMul.injective
      (Subtype.ext (congrArg Additive.toMul h))) (MonoidHom.toAdditive f)
  refine ⟨MonoidHom.toAdditive.symm g, fun h => ?_⟩
  exact congrArg Additive.toMul (DFunLike.congr_fun hg (Additive.ofMul h))

/-! ## The twisted box sums (`nc:eq:orth` for a general `ξ̃`) -/

section Box

variable {ι : Type*} [Fintype ι] {G : Type*} [CommGroup G] [Finite G]

/-- **`nc:eq:orth`** for a general twist: with `z_i = ξ̃(τ𝔓_i/𝔓_i)`,
`|G| ∑_{k ∈ Box, ∏ g_i^{k_i} = 1} ∏ z_i^{k_i} = ∑_χ ∏_i ∑_{k=lo_i}^{hi_i} (χ(g_i) z_i)^k`. -/
theorem card_mul_boxSum (g : ι → G) (z : ι → ℂ) (lo hi : ι → ℤ) :
    (Nat.card G : ℂ) * ∑ k ∈ boxSol g lo hi, ∏ i, z i ^ k i
      = ∑ χ : G →* ℂˣ, ∏ i, ∑ k ∈ Finset.Icc (lo i) (hi i), (((χ (g i) : ℂˣ) : ℂ) * z i) ^ k := by
  have h1 : ∀ χ : G →* ℂˣ,
      ∏ i, ∑ k ∈ Finset.Icc (lo i) (hi i), (((χ (g i) : ℂˣ) : ℂ) * z i) ^ k
      = ∑ x ∈ box lo hi, ((χ (∏ i, g i ^ x i) : ℂˣ) : ℂ) * ∏ i, z i ^ x i := by
    intro χ
    rw [Finset.prod_univ_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [map_prod, Units.coe_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [map_zpow, Units.val_zpow_eq_zpow_val, mul_zpow]
  rw [sum_congr rfl fun χ _ => h1 χ, sum_comm]
  have h2 : ∀ x ∈ box lo hi, ∑ χ : G →* ℂˣ, ((χ (∏ i, g i ^ x i) : ℂˣ) : ℂ) * ∏ i, z i ^ x i
      = if ∏ i, g i ^ x i = 1 then (Nat.card G : ℂ) * ∏ i, z i ^ x i else 0 := by
    intro x _
    rw [← sum_mul, sum_char]
    split_ifs <;> simp
  rw [sum_congr rfl h2, ← sum_filter, mul_sum]
  rfl

/-- The twisted sum over the box is small: if for **every** character `χ` of `G` at least `k₁`
indices `i` have `lo_i < hi_i` and `Re (χ(g_i) z_i) ≤ 1/2` (`|z_i| = 1`), then
`|G| |∑_{k ∈ Box, ∏ g_i^{k_i} = 1} ∏ z_i^{k_i}| ≤ |G| (√3/2)^{k₁} |Box|`. -/
theorem boxSum_bound (g : ι → G) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) {lo hi : ι → ℤ}
    (h : ∀ i, lo i ≤ hi i) (k₁ : ℕ)
    (hT : ∀ χ : G →* ℂˣ, ∃ T : Finset ι, k₁ ≤ T.card ∧
      ∀ i ∈ T, lo i < hi i ∧ (((χ (g i) : ℂˣ) : ℂ) * z i).re ≤ 1 / 2) :
    (Nat.card G : ℝ) * ‖∑ k ∈ boxSol g lo hi, ∏ i, z i ^ k i‖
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
  set S : (G →* ℂˣ) → ℂ := fun χ =>
    ∏ i, ∑ k ∈ Finset.Icc (lo i) (hi i), (((χ (g i) : ℂˣ) : ℂ) * z i) ^ k with hS
  have hn : ∀ (χ : G →* ℂˣ) (i : ι), ‖((χ (g i) : ℂˣ) : ℂ) * z i‖ = 1 := fun χ i => by
    rw [norm_mul, norm_char, hz, one_mul]
  have hterm : ∀ χ : G →* ℂˣ, ‖S χ‖ ≤ r ^ k₁ * B := by
    intro χ
    obtain ⟨T, hTc, hT'⟩ := hT χ
    calc ‖S χ‖ = ∏ i, ‖∑ k ∈ Finset.Icc (lo i) (hi i), (((χ (g i) : ℂˣ) : ℂ) * z i) ^ k‖ :=
          norm_prod _ _
      _ ≤ ∏ i, ((if i ∈ T then r else 1) * ((hi i : ℝ) - lo i + 1)) := by
          refine prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
          split_ifs with hi'
          · exact norm_sum_Icc_le (hn χ i) (hT' i hi').2 (hT' i hi').1
          · rw [one_mul]; exact norm_sum_Icc_le_card (hn χ i) (h i)
      _ = r ^ T.card * B := by
          rw [prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, prod_const]
      _ ≤ r ^ k₁ * B := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1 hTc) hB0
  have hnorm : (Nat.card G : ℝ) * ‖∑ k ∈ boxSol g lo hi, ∏ i, z i ^ k i‖
      = ‖(Nat.card G : ℂ) * ∑ k ∈ boxSol g lo hi, ∏ i, z i ^ k i‖ := by
    rw [norm_mul, Complex.norm_natCast]
  rw [hnorm, card_mul_boxSum]
  calc ‖∑ χ : G →* ℂˣ, S χ‖ ≤ ∑ χ : G →* ℂˣ, ‖S χ‖ := norm_sum_le _ _
    _ ≤ ∑ _χ : G →* ℂˣ, r ^ k₁ * B := sum_le_sum fun χ _ => hterm χ
    _ = (Nat.card G : ℝ) * (r ^ k₁ * B) := by
        rw [sum_const, nsmul_eq_mul, card_univ, ← Nat.card_eq_fintype_card,
          CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ]
    _ = (Nat.card G : ℝ) * r ^ k₁ * B := by ring

end Box

end
end PFX
end PartIV
end ArithmeticRigidity
