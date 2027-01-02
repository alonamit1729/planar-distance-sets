module

public import Erdos89.LargeCase

@[expose] public section

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial
set_option maxHeartbeats 1000000
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : Conditions P F θ}

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

/- The extra test is restricted to unobstructed places, at intermediate norms. -/
namespace WindowData
variable (a₁ : WindowData P F X)

def supplement := a₁.ordinary.filter fun p => exp X < log (primeSize p) ∧ F.mirror.act p ≠ p

theorem in_supplement : p₀ ∈ a₁.supplement ↔
    p₀ ∈ a₁.ordinary ∧ exp X < log (primeSize p₀) ∧ F.mirror.act p₀ ≠ p₀ := mem_filter

theorem paired : Paired F a₁.supplement := by
  refine ⟨?_,fun _ hp => (a₁.in_supplement.mp hp).2.2⟩
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := a₁.in_supplement.mp hp
  rw [a₁.in_supplement,a₁.ordinary_iff,F.mirror.size,F.mirror.inv p,a₁.mirror_iff]
  exact ⟨a₁.ordinary_iff.mp h₁,h₂,h₃.symm⟩

theorem choice : ∃ T, Half F a₁.supplement T :=
  (choose_avoidance a₁.paired ∅).imp fun _ h => h.1

theorem supplement_disjoint (hs : Half F (Main P F (old X)) S₀) (ht : Half F a₁.supplement T₀) :
    Disjoint T₀ S₀ := by
  apply disjoint_left.mpr
  intro p hp h
  have hi : highMark X < log (primeSize p) := by
    rw [← high_eq]
    exact (swap_iff.mp (hs.sub h)).1
  exact hi.not_ge (a₁.ordinary_iff.mp (a₁.in_supplement.mp (ht.sub hp)).1).2

theorem passed_zero (ht : Half F a₁.supplement T₀) (h : s ∈ pass F T₀ P)
    (hn : vec s ≠ 0) (hp : p₀ ∈ T₀) : Descent.step F (vec s) p₀ = 0 := by
  have hu := a₁.natural (vec_product (mem_pass.mp h).1) hn
    (a₁.ordinary_iff.mp (a₁.in_supplement.mp (ht.sub hp)).1).1
  have hl : ¬1 ≤ Descent.step F (vec s) p₀ :=
    fun hh => (mem_pass.mp h).2 p₀ hp (.inr hh)
  omega

theorem extra_fixed (ht : Half F a₁.supplement T₀) (hc : c ∈ a₁.pairs S₀)
    (h₁ : c.1 ∈ pass F T₀ P) (h₂ : c.2 ∈ pass F T₀ P) :
    a₁.variableSet (exp X) (rotation c) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p h
  obtain ⟨hp,hl,hu⟩ := a₁.in_variable.mp h
  have he := by_length a₁.ctx.room a₁.ctx.nonreal (a₁.pairs_all hc) p
  rw [by_rotation a₁.ctx.room (a₁.pairs_all hc)] at hu
  have hh {q : Place F.K} (hq : q ∈ T₀) :
      Descent.step F (vec c.1) q = Descent.step F (vec c.2) q := by
    rw [a₁.passed_zero ht h₁ (a₁.good (a₁.pair_left hc)).ne hq,
      a₁.passed_zero ht h₂ (a₁.good (a₁.pair_right hc)).ne hq]
  by_cases hs : F.mirror.act p = p
  · rw [hs] at he
    omega
  by_cases hq : p ∈ T₀
  · have := hh hq
    omega
  have := hh (ht.other (a₁.in_supplement.mpr ⟨hp,hl,hs⟩) hq)
  omega

end WindowData

abbrev joint (F : StableField) (S₀ T₀ : Finset (Place F.K)) (P : Finset ℂ) :=
  pass F S₀ P ∩ pass F T₀ P

theorem extra_short :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ T₀ : Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
      Half F a₁.supplement T₀ → Short P F X (joint F S₀ T₀ P ∩ a₁.safe S₀) := by
  filter_upwards [short_profile (a:=1) (by norm_num) le_rfl] with X h P F a₁ S₀ T₀ hs ht
  refine ⟨_,Subset.rfl,h a₁ hs (comparisons_mono inter_subset_right _) ?_,?_⟩
  · intro c hc
    obtain ⟨h₁,h₂,he⟩ := mem_comparisons.mp hc
    have hc' := (comparisons_mono inter_subset_right (shade P F)) hc
    rw [one_mul,a₁.extra_fixed ht hc' (mem_inter.mp (mem_inter.mp h₁).1).2
      (mem_inter.mp (mem_inter.mp h₂).1).2,price,sum_empty]
    exact (exp_pos _).le
  rw [sdiff_self]
  unfold Negligible
  rw [show (⊥ : Finset Comparison) = ∅ from rfl,image_empty,sum_empty]
  exact mul_nonneg (dust_pos ..).le (Nat.cast_nonneg _)

end Rebox

end Terminal

end Wide

end Signal
end Erdos89.Rotation
