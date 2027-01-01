/-
Estimate (12.3) of Section 12.1 of Price's manuscript (Hexagon 2612.03581v1): the comparisons
from the retained sides at prescribed first-residue multipliers.

"At prescribed first-residue multipliers on the tested coordinates, comparisons from these sides
to another rectangle in the middle range number at most `O(n³L(S^{O_C(1)}/√N + K₀^{−1/4}))`
(12.3) by (11.3) applied on both sides. Only the source parent count is needed. Its log is
`O_b(H)`." (Section 12.1)

THIS FILE (Claude).
* `atomConst`, `one_le_atomConst`: the constant of (12.3), that of `comparisonEstimate_depths`.
* `card_atom_le`: **(12.3)**: a family `𝒜` of comparisons from `A × B` into `P × P` in the middle
  range, whose motions have unit multipliers with the same first residues at the two
  coordinates of every place of `I`, numbers at most `C n³(L√λ + K₀^{−1/4})` when the parents of
  both sides number at most `K₀^{1/10}` and every child holds at most `λ` of its parent, at the
  parent depths `pd` and child depths `pd + 1` of those coordinates.
-/
import ArithmeticRigidity.AssertionB.LightParents

open Finset NumberField IsDedekindDomain
open scoped WithZero Pointwise

namespace ArithmeticRigidity.AssertionB

/-- The constant of (12.3): that of `comparisonEstimate_depths`, (11.3) on both sides. -/
noncomputable def atomConst : ℝ := Classical.choose comparisonEstimate_depths.{0, 0}

theorem one_le_atomConst : 1 ≤ atomConst :=
  (Classical.choose_spec comparisonEstimate_depths.{0, 0}).1

section Atoms

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {J : Finset (HeightOneSpectrum (𝓞 K))} {a z a' : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
  {h pd : ↥J × Fin 2 → ℕ}

open scoped Classical in
/-- **(12.3)** (Section 12.1: "At prescribed first-residue multipliers on the tested coordinates,
comparisons from these sides to another rectangle in the middle range number at most
`O(n³L(S^{O_C(1)}/√N + K₀^{−1/4}))` by (11.3) applied on both sides"): comparisons from `A × B`
into `P × P` in the middle range whose motions have unit multipliers with the same first residues
at both coordinates of every place of `I` number at most `C n³(L√λ + K₀^{−1/4})`, when each side
has at most `K₀^{1/10}` labels and every child (depths `pd + 1`) holds at most `λ` of its parent
(depths `pd`) on both sides. -/
theorem card_atom_le (I : Finset ↥J)
    (hδ : ∀ k : ↥I × Fin 2, (pd (k.1.1, k.2) : ℤ) + 1 ≤ (h (k.1.1, k.2) : ℤ))
    (ha : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0) (ha' : ∀ k : ↥J × Fin 2, a' k.1.1 k.2 ≠ 0)
    {P A B : Finset K} (hA : A ⊆ P) (hB : B ⊆ P) {lam K₀ : ℝ} (hlam : 0 ≤ lam)
    (hnA : (#(A.image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤ K₀ ^ (1 / 10 : ℝ))
    (hnB : (#(B.image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤ K₀ ^ (1 / 10 : ℝ))
    (hLK : Real.log (2 * #P) ≤ K₀ ^ (1 / 100 : ℝ)) (hCK : atomConst ≤ K₀)
    (hchA : ∀ x ∈ A, (#(A.filter fun x' =>
        childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x) =
          childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x')) : ℝ) ≤
      lam * #(A.filter fun x' =>
        parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x)) =
          parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x'))))
    (hchB : ∀ x ∈ B, (#(B.filter fun x' =>
        childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x) =
          childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x')) : ℝ) ≤
      lam * #(B.filter fun x' =>
        parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x)) =
          parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x'))))
    (𝒜 : Finset ((K × K) × (K × K))) (h𝒜 : 𝒜 ⊆ cmpBetween (A ×ˢ B) (P ×ˢ P))
    (hne : ∀ q ∈ 𝒜, q.1.1 ≠ q.1.2) (hmid : ∀ q ∈ 𝒜, MidRange P K₀ (motK q))
    (hunit : ∀ q ∈ 𝒜, ∀ k : ↥I × Fin 2,
      k.1.1.1.valuation K (motSlope hK a a' (motK q) (k.1.1, k.2)) = 1)
    (hsame : ∀ q ∈ 𝒜, ∀ q' ∈ 𝒜, ∀ k : ↥I × Fin 2,
      k.1.1.1.valuation K (motSlope hK a a' (motK q) (k.1.1, k.2) -
        motSlope hK a a' (motK q') (k.1.1, k.2)) < 1) :
    (#𝒜 : ℝ) ≤ atomConst * #P ^ 3 * (Real.log (2 * #P) * Real.sqrt lam + K₀ ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨-, hspec⟩ := Classical.choose_spec comparisonEstimate_depths.{0, 0}
  rcases 𝒜.eq_empty_or_nonempty with he | ⟨q₁, hq₁⟩
  · rw [he, card_empty, Nat.cast_zero]
    rcases Nat.eq_zero_or_pos #P with hP | hP
    · rw [hP]
      simp
    · have h2 : (1 : ℝ) ≤ 2 * #P := by
        have : (1 : ℝ) ≤ #P := by exact_mod_cast hP
        linarith
      have hL : 0 ≤ Real.log (2 * #P) := Real.log_nonneg h2
      have hC := one_le_atomConst
      have hK₀ : 0 ≤ K₀ := le_trans (by linarith) hCK
      have : 0 ≤ K₀ ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hK₀ _
      positivity
  -- the count by motions
  have hcount : (#𝒜 : ℝ) ≤ ∑ g ∈ 𝒜.image motK,
      (#(A.filter fun x => g.1 * x + g.2 ∈ P) : ℝ) * #(B.filter fun x => g.1 * x + g.2 ∈ P) := by
    have hle := card_le_sum_of_motion (𝒬 := 𝒜) motK
      (fun q hq q' _ hg h1 => eq_of_motK_eq (hne q hq) hg h1)
      (fun g => A.filter fun x => g.1 * x + g.2 ∈ P) (fun g => B.filter fun x => g.1 * x + g.2 ∈ P)
      (fun q hq => by
        obtain ⟨h1, h2, -⟩ := mem_cmpBetween.1 (h𝒜 hq)
        refine mem_filter.2 ⟨(mem_product.1 h1).1, ?_⟩
        rw [motK_apply_fst]
        exact (mem_product.1 h2).1)
      (fun q hq => by
        obtain ⟨h1, h2, -⟩ := mem_cmpBetween.1 (h𝒜 hq)
        refine mem_filter.2 ⟨(mem_product.1 h1).2, ?_⟩
        rw [motK_apply_snd (hne q hq)]
        exact (mem_product.1 h2).2)
    exact_mod_cast hle
  have key := hspec (K := K) (algebraMap K ℂ) (ν := ↥I × Fin 2)
    (fun k => k.1.1.1.valuation K) (fun k => ncoord hK a z k.1.1.1 k.2)
    (fun k => ncoord hK a' z k.1.1.1 k.2) (fun k => (pd (k.1.1, k.2) : ℤ))
    (fun k => motSlope hK a a' (motK q₁) (k.1.1, k.2)) (hunit q₁ hq₁) (A' := P) (B' := P)
    hA hB subset_rfl subset_rfl hlam
    (le_trans (by exact_mod_cast card_image_depthClass_le hδ subset_rfl) hnA)
    (le_trans (by exact_mod_cast card_image_depthClass_le hδ subset_rfl) hnB) hLK hCK
    (fun x hx => by
      rw [depthClass_child_eq hδ A x, depthClass_parent_eq hδ A x]
      exact hchA x hx)
    (fun x hx => by
      rw [depthClass_child_eq hδ B x, depthClass_parent_eq hδ B x]
      exact hchB x hx)
    (𝒜.image motK)
    (fun g hg => by
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
      obtain ⟨-, -, hd⟩ := mem_cmpBetween.1 (h𝒜 hq)
      exact ⟨norm_motK (hne q hq) hd, (hmid q hq).1, (hmid q hq).2⟩)
    (fun g hg => by
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
      refine ⟨fun k => motSlope hK a a' (motK q) (k.1.1, k.2),
        fun k => motShift hK z a' z (motK q) (k.1.1, k.2), fun k => ⟨hunit q hq k,
          hsame q hq q₁ hq₁ k, fun x _ => ?_⟩⟩
      exact ncoord_direct (ha (k.1.1, k.2)) (ha' (k.1.1, k.2)) (motK q) x)
  exact hcount.trans key

end Atoms

end ArithmeticRigidity.AssertionB
