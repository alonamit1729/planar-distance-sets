import ArithmeticRigidity.PartIV.HeckeStatement
import ArithmeticRigidity.PartIV.MertSplit

/-!
# `Mert.MertensK K` and `SplitMertens K` from `HeckeMertensWeak K.K`

`mertensK`, `splitMertens`; `pair_sum`: a sum over the primes of `K` equals the sum over the
pairs above split primes of `F` up to a bounded error. No hypotheses left; no issues.
-/

open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace Hecke

open PartIII Sieve

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

attribute [local instance] numberField_K numberField_F

variable (K : CField)

theorem primesUpTo_eq (y : ℝ) : primesUpTo K.K y = Mert.primesKUpTo K y := by
  ext 𝔓
  rw [mem_primesUpTo, Mert.mem_primesKUpTo]

/-- **Mertens' theorem for `K`** from `HeckeMertens`. -/
theorem mertensK (h : HeckeMertensWeak K.K) : Mert.MertensK K := by
  obtain ⟨C, hC⟩ := h.1
  refine ⟨C, fun y hy => ?_⟩
  rw [← primesUpTo_eq]
  exact hC y hy

/-- **Mertens' theorem for the split primes of `F`** from `HeckeMertens`. -/
theorem splitMertens (h : HeckeMertensWeak K.K) : SplitMertens K :=
  Mert.splitMertens_of K (mertensK K h)

variable {K}

/-- A sum over the primes of `K` of norm `≤ y` of terms of size `≤ 1/N𝔓` is, up to `O_K(1)`,
the sum over the pairs of primes above the split primes of `F` of norm `≤ y`. -/
theorem pair_sum {π₁ π₂ : PrimeF K → PrimeK K}
    (hπ : ∀ 𝔭 : PrimeF K, IsSplitPrime K 𝔭 →
      π₁ 𝔭 ≠ π₂ 𝔭 ∧ (∀ 𝔓 : PrimeK K, LiesOver K 𝔓 𝔭 ↔ 𝔓 = π₁ 𝔭 ∨ 𝔓 = π₂ 𝔭) ∧
      Ideal.absNorm (π₁ 𝔭).asIdeal = qv K 𝔭 ∧ Ideal.absNorm (π₂ 𝔭).asIdeal = qv K 𝔭) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ g : PrimeK K → ℂ,
      (∀ 𝔓, ‖g 𝔓‖ ≤ 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ)) → ∀ y : ℝ,
      ‖∑ 𝔓 ∈ Mert.primesKUpTo K y, g 𝔓 - ∑ 𝔭 ∈ splitUpTo K y, (g (π₁ 𝔭) + g (π₂ 𝔭))‖ ≤ C₁ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := Mert.sum_stable_le K
  refine ⟨C₁, hC₁0, fun g hg y => ?_⟩
  set S := splitUpTo K y with hS
  set T := Mert.primesKUpTo K y with hT
  have hsplit : ∀ 𝔭 ∈ S, IsSplitPrime K 𝔭 := fun 𝔭 h => (mem_splitUpTo.1 h).1
  have hinj : ∀ π : PrimeF K → PrimeK K, (∀ 𝔭 ∈ S, LiesOver K (π 𝔭) 𝔭) →
      Set.InjOn π (S : Set (PrimeF K)) := fun π hπo 𝔭 h𝔭 𝔮 h𝔮 he =>
    LemR.liesOver_unique (hπo 𝔭 h𝔭) (he ▸ hπo 𝔮 h𝔮)
  have ho₁ : ∀ 𝔭 ∈ S, LiesOver K (π₁ 𝔭) 𝔭 := fun 𝔭 h =>
    ((hπ 𝔭 (hsplit 𝔭 h)).2.1 _).2 (Or.inl rfl)
  have ho₂ : ∀ 𝔭 ∈ S, LiesOver K (π₂ 𝔭) 𝔭 := fun 𝔭 h =>
    ((hπ 𝔭 (hsplit 𝔭 h)).2.1 _).2 (Or.inr rfl)
  set A := S.image π₁ ∪ S.image π₂ with hA
  have hdisj : Disjoint (S.image π₁) (S.image π₂) := by
    rw [Finset.disjoint_left]
    intro 𝔓 h1 h2
    obtain ⟨𝔭, h𝔭, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨𝔮, h𝔮, he⟩ := Finset.mem_image.1 h2
    have : 𝔮 = 𝔭 := LemR.liesOver_unique (ho₂ 𝔮 h𝔮) (he ▸ ho₁ 𝔭 h𝔭)
    rw [this] at he
    exact (hπ 𝔭 (hsplit 𝔭 h𝔭)).1 he.symm
  have hsumA : ∑ 𝔓 ∈ A, g 𝔓 = ∑ 𝔭 ∈ S, (g (π₁ 𝔭) + g (π₂ 𝔭)) := by
    rw [hA, Finset.sum_union hdisj, Finset.sum_image (hinj π₁ ho₁),
      Finset.sum_image (hinj π₂ ho₂), Finset.sum_add_distrib]
  have hAT : A ⊆ T := by
    intro 𝔓 h
    rw [hT, Mert.mem_primesKUpTo]
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨𝔭, h𝔭, rfl⟩ := Finset.mem_image.1 h
      rw [(hπ 𝔭 (hsplit 𝔭 h𝔭)).2.2.1]; exact (mem_splitUpTo.1 h𝔭).2
    · obtain ⟨𝔭, h𝔭, rfl⟩ := Finset.mem_image.1 h
      rw [(hπ 𝔭 (hsplit 𝔭 h𝔭)).2.2.2]; exact (mem_splitUpTo.1 h𝔭).2
  have hstab : ∀ 𝔓 ∈ T \ A, IsConjStablePrime K 𝔓 := by
    intro 𝔓 h𝔓
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 h𝔓
    by_contra hns
    have hs : IsSplitPrime K (Mert.below 𝔓) := ⟨𝔓, Mert.below_liesOver 𝔓, hns⟩
    obtain ⟨-, hov, hn1, hn2⟩ := hπ (Mert.below 𝔓) hs
    have hmem : Mert.below 𝔓 ∈ S := by
      rw [hS, mem_splitUpTo]
      refine ⟨hs, ?_⟩
      have hle : (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ y := (Mert.mem_primesKUpTo K).1 h1
      rcases (hov 𝔓).1 (Mert.below_liesOver 𝔓) with h | h
      · rw [← hn1, ← h]; exact hle
      · rw [← hn2, ← h]; exact hle
    apply h2
    rw [hA, Finset.mem_union]
    rcases (hov 𝔓).1 (Mert.below_liesOver 𝔓) with h | h
    · exact Or.inl (Finset.mem_image.2 ⟨_, hmem, h.symm⟩)
    · exact Or.inr (Finset.mem_image.2 ⟨_, hmem, h.symm⟩)
  have hdecomp : ∑ 𝔓 ∈ T, g 𝔓 = ∑ 𝔓 ∈ T \ A, g 𝔓 + ∑ 𝔓 ∈ A, g 𝔓 :=
    (Finset.sum_sdiff hAT).symm
  rw [hdecomp, hsumA, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun 𝔓 _ => hg 𝔓).trans ?_)
  exact hC₁ (T \ A) hstab

end

end Hecke
end PartIV
end ArithmeticRigidity
