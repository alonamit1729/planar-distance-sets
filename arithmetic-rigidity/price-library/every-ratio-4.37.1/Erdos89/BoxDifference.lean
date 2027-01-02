module

public import Erdos89.DisplacementList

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

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

variable {U₁ U₂ : Finset ℂ} {D₁ D₂ E₁ E₂ : Finset Segment} {B₀ : Finset (Segment × ℂ)}

def light (P : Finset ℂ) (E : Finset Segment) (ω : ℝ) :=
  P.filter fun z => freq E Prod.snd z ≤ 8*ω*P.card

theorem light_large (hw : 0 < ω) (hn : 0 < P.card)
    (he : (E.card:ℝ) ≤ 1.1*ω*P.card^2) :
    ((P \ light P E ω).card:ℝ) ≤ P.card/4 := by
  have hl (z) (hz : z ∈ P \ light P E ω) : 8*ω*P.card ≤ freq E Prod.snd z :=
    le_of_not_ge fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 8*ω*P.card)
  linarith [Levels.labels_lower hl,show 0 ≤ ω*P.card^2 by positivity]

theorem middle_size (hw : 0 < ω) (hn : 0 < P.card)
    (he : (E₁.card:ℝ) ≤ 1.1*ω*P.card^2) (he' : (E₂.card:ℝ) ≤ 1.1*ω*P.card^2) :
    (P.card:ℝ)/2 ≤ (light P E₁ ω ∩ light P E₂ ω).card := by
  have h := Levels.loss_inter (light_large hw hn he)
    (filter_subset _ _) (light_large hw hn he')
  have ht : light P E₁ ω ∩ light P E₂ ω ⊆ P := inter_subset_left.trans (filter_subset _ _)
  have hs : ((P \ (light P E₁ ω ∩ light P E₂ ω)).card:ℝ) +
      (light P E₁ ω ∩ light P E₂ ω).card = P.card := by
    exact_mod_cast card_sdiff_add_card_eq_card ht
  linarith

def joints (D : Finset Segment) (U : Finset ℂ) (F : StableField)
    (S₀ T₀ : Finset (Place F.K)) :=
  (D ×ˢ U).filter fun t => Pass F S₀ (t.1.1,t.2) ∧ Pass F T₀ (t.1.2,t.2)

theorem joints_count :
    ((joints D U F S₀ T₀).card:ℝ) =
      ∑ s ∈ D, ((Room.centers F S₀ T₀ U s).card:ℝ) := by
  unfold joints Room.centers
  rw [← sum_boole,sum_product]
  exact sum_congr rfl fun _ _ => sum_boole _ _

theorem joint_first (hB : B₀ ⊆ joints D U F S₀ T₀) (hd : D ⊆ P ×ˢ P) (hu : U ⊆ P)
    {v : Segment × ℂ} (hv : v ∈ B₀) :
    (v.1.1,v.2) ∈ pass F S₀ P ∧ (v.1.2,v.2) ∈ pass F T₀ P := by
  obtain ⟨h,hh,hh'⟩ := mem_filter.mp (hB hv)
  obtain ⟨hs,hz⟩ := mem_product.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp (hd hs)
  exact ⟨mem_pass.mpr ⟨mem_product.mpr ⟨hx,hu hz⟩,hh⟩,mem_pass.mpr ⟨mem_product.mpr ⟨hy,hu hz⟩,hh'⟩⟩


end Orders

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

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

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

variable {U₁ U₂ : Finset ℂ} {D₁ D₂ E₁ E₂ : Finset Segment} {B₀ : Finset (Segment × ℂ)}

theorem discard_leg (f g : Segment × ℂ → Segment) (hw : 0 < ω)
    (he : (E₁.card:ℝ) ≤ K) (hf : ∀ x ∈ B₀, f x ∈ E₁)
    (hg : ∀ x ∈ B₀, g x ∈ E₂)
    (hl : ∀ x ∈ B₀, (g x).2 ∈ light P E₂ ω)
    (hi : ∀ x y, f x = f y → (g x).2 = (g y).2)
    (hin : ∀ x y, f x = f y → g x = g y → x = y) :
    (B₀.card:ℝ) ≤ K*(8*ω*P.card) := by
  refine count_by hf he (by positivity) fun A ha hA => ?_
  rcases A.eq_empty_or_nonempty with h | ⟨z,hz⟩
  · rw [h,card_empty,Nat.cast_zero]; positivity
  apply le_trans _ (mem_filter.mp (hl _ (ha hz))).2
  apply Nat.cast_le.mpr
  exact card_le_card_of_injOn g (fun x hx =>
    mem_filter.mpr ⟨hg _ (ha hx),hi _ _ (hA _ hx _ hz)⟩)
    (fun x hx y hy h => hin _ _ (hA _ hx _ hy) h)

theorem missed_triples (hw : 0 < ω) (hd : D ⊆ P ×ˢ P)
    (hu : U ⊆ light P (pass F S₀ P) ω ∩ light P (pass F T₀ P) ω)
    (h₁ : ((pass F S₀ P \ D₁).card:ℝ) ≤ K)
    (h₂ : ((pass F T₀ P \ D₂).card:ℝ) ≤ K)
    (hb : B₀ ⊆ joints D U F S₀ T₀)
    (hh : ∀ t ∈ B₀, (t.1.1,t.2) ∉ D₁ ∨ (t.1.2,t.2) ∉ D₂) :
    (B₀.card:ℝ) ≤ K*(8*ω*P.card)+K*(8*ω*P.card) := by
  let f (t : Segment × ℂ) := (t.1.1,t.2)
  let g (t : Segment × ℂ) := (t.1.2,t.2)
  have hU : U ⊆ P := hu.trans (inter_subset_left.trans (filter_subset _ _))
  have h (t : Segment × ℂ) (ht : t ∈ B₀) := joint_first hb hd hU ht
  have hl (t : Segment × ℂ) (ht : t ∈ B₀) :=
    mem_inter.mp (hu (mem_product.mp (mem_filter.mp (hb ht)).1).2)
  have hi (t u : Segment × ℂ) (hf : f t = f u) (hg : g t = g u) : t = u :=
    by simp only [f,g,Prod.mk.injEq] at hf hg; exact Prod.ext (Prod.ext hf.1 hg.1) hf.2
  refine Erdos89.Classes.card_or (fun t => f t ∉ D₁) (fun t => g t ∉ D₂) hh ?_ ?_
  · intro A ha hh
    exact discard_leg f g hw h₁ (fun t ht => mem_sdiff.mpr ⟨(h _ (ha ht)).1,hh _ ht⟩)
      (fun _ ht => (h _ (ha ht)).2) (fun _ ht => (hl _ (ha ht)).2)
      (fun _ _ h => by simpa only [f,g] using (Prod.mk.inj h).2) hi
  intro A ha hh
  exact discard_leg g f hw h₂ (fun t ht => mem_sdiff.mpr ⟨(h _ (ha ht)).2,hh _ ht⟩)
    (fun _ ht => (h _ (ha ht)).1) (fun _ ht => (hl _ (ha ht)).1)
    (fun _ _ h => by simpa only [f,g] using (Prod.mk.inj h).2) (fun t u hg hf => hi t u hf hg)

def forms (D₁ D₂ : Finset Segment) (s : Segment) :=
  freq (D₂.image vec ×ˢ D₁.image vec) vec (vec s)

theorem retained_triples (h : ∀ s ∈ D, forms D₁ D₂ s ≤ X)
    (hb : B₀ ⊆ joints D U F S₀ T₀) (hx : 0 ≤ X)
    (hh : ∀ t ∈ B₀, (t.1.1,t.2) ∈ D₁ ∧ (t.1.2,t.2) ∈ D₂) :
    (B₀.card:ℝ) ≤ D.card*X := by
  have hD (t : Segment × ℂ) (ht : t ∈ B₀) : t.1 ∈ D :=
    (mem_product.mp (mem_filter.mp (hb ht)).1).1
  refine count_by hD le_rfl hx fun A ha hA => ?_
  rcases A.eq_empty_or_nonempty with hz|⟨r,hr⟩
  · simpa [hz] using hx
  apply le_trans _ (h _ (hD _ (ha hr)))
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun t : Segment × ℂ => (t.2-t.1.2,t.2-t.1.1))
  · intro t ht
    obtain ⟨h₁,h₂⟩ := hh _ (ha ht)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem vec h₂,mem_image_of_mem vec h₁⟩,
      by rw [← hA t ht r hr]; unfold vec; dsimp; ring⟩
  · intro t ht u hu h
    have he : t.1 = u.1 := hA _ ht _ hu
    have he' : t.2-t.1.2 = u.2-u.1.2 := congrArg Prod.fst h
    rw [he] at he'
    exact Prod.ext he (sub_left_inj.mp he')


end Orders

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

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

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

variable {U₁ U₂ : Finset ℂ} {D₁ D₂ E₁ E₂ : Finset Segment} {B₀ : Finset (Segment × ℂ)}

theorem opposite_rate (h : Half F S₀ T₀) :
    passingRate (T₀.image F.mirror.act) = passingRate T₀ := by
  unfold passingRate
  rw [show volume (T₀.image F.mirror.act) = volume T₀ by
    linarith [half_volume h,half_volume (other h)]]

theorem few_rare (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (hf : Half F S₀ T₀)
    (h₁ : ((pass F T₀ P \ D₁).card:ℝ) ≤ ε*passingRate T₀*P.card^2)
    (h₂ : ((pass F (T₀.image F.mirror.act) P \ D₂).card:ℝ) ≤ ε*passingRate T₀*P.card^2)
    (he : exp (-Y/3) ≤ ε)
    (hd : D ⊆ P ×ˢ P)
    (hD : ∀ s ∈ D, forms D₁ D₂ s ≤ passingRate T₀^2*P.card/4) :
    (D.card:ℝ) ≤ 100*ε*P.card^2 := by
  let B := T₀.image F.mirror.act
  let ω := passingRate T₀
  let U := light P (pass F T₀ P) ω ∩ light P (pass F B P) ω
  have hU : U ⊆ P := inter_subset_left.trans (filter_subset _ _)
  have hw : 0 < ω := omega_pos _
  have hn : 0 < P.card := rm.populated hh
  have he' : 0 < ε := (exp_pos _).trans_le he
  have ht := (rm.total hh hy (half_range hr (other hf))).2
  rw [opposite_rate hf] at ht
  have hu : (P.card:ℝ)/2 ≤ U.card :=
    middle_size hw hn (rm.total hh hy (half_range hr hf)).2 ht
  have hl := (rm.common_sum hh hy hr hf hd hU).lower
  rw [← joints_count] at hl
  let K := ε*ω*P.card^2
  have hu' : ((joints D U F T₀ B).card:ℝ) ≤
      (K*(8*ω*P.card)+K*(8*ω*P.card)) + D.card*(ω^2*P.card/4) := by
    refine Erdos89.Classes.card_or
      (fun t => (t.1.1,t.2) ∉ D₁ ∨ (t.1.2,t.2) ∉ D₂)
      (fun t => (t.1.1,t.2) ∈ D₁ ∧ (t.1.2,t.2) ∈ D₂) ?_ ?_ ?_
    · intro t _
      exact or_iff_not_imp_right.mpr not_and_or.mp
    · exact fun _ hb h => missed_triples hw hd (Subset.refl U) h₁ h₂ hb h
    · exact fun _ hb h => retained_triples hD hb (by positivity) h
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ω^2*P.card)
  have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ ω^2*D.card by positivity)
  have h₄ := mul_le_mul_of_nonneg_right he (show 0 ≤ ω^2*P.card^3 by positivity)
  have h₅ : 0 ≤ ε*ω^2*P.card^3 := by positivity
  unfold K at hu'
  linarith

theorem frequent_count (hn : 0 < P.card) (hw : 0 < ω)
    (h₁ : ((D₁.image vec).card:ℝ) ≤ ω*P.card*X)
    (h₂ : ((D₂.image vec).card:ℝ) ≤ ω*P.card*X)
    (hD : ∀ s ∈ D, ω^2*P.card/4 ≤ forms D₁ D₂ s) :
    ((D.image vec).card:ℝ) ≤ 4*P.card*X^2 := by
  have hl (x) (hx : x ∈ D.image vec) :
      ω^2*P.card/4 ≤ freq (D₂.image vec ×ˢ D₁.image vec) vec x := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    exact hD s hs
  have h := Levels.labels_lower hl
  rw [card_product,Nat.cast_mul] at h
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ω^2*P.card)
  linarith [mul_le_mul h₂ h₁ (by positivity) ((Nat.cast_nonneg _).trans h₂)]


end Orders

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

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

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

variable {U₁ U₂ : Finset ℂ} {D₁ D₂ E₁ E₂ : Finset Segment} {B₀ : Finset (Segment × ℂ)}

theorem extract_set (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (hf : Half F S₀ T₀)
    (h₁ : ((pass F T₀ P \ D₁).card:ℝ) ≤ ε*passingRate T₀*P.card^2)
    (h₂ : ((pass F (T₀.image F.mirror.act) P \ D₂).card:ℝ) ≤ ε*passingRate T₀*P.card^2)
    (he : exp (-Y/3) ≤ ε)
    (hd₁ : ((D₁.image vec).card:ℝ) ≤ passingRate T₀*P.card*X)
    (hd₂ : ((D₂.image vec).card:ℝ) ≤ passingRate T₀*P.card*X) :
    ∃ V ⊆ P, ((P \ V).card:ℝ) ≤ 400*ε*P.card ∧ ((V-V).card:ℝ) ≤ P.card*(32*X^4) := by
  let D := (P ×ˢ P).filter fun s => passingRate T₀^2*P.card/4 ≤ forms D₁ D₂ s
  have hn := rm.populated hh
  have hm : ((P ×ˢ P \ D).card:ℝ) ≤ 100*ε*P.card^2 :=
    few_rare rm hh hy hr hf h₁ h₂ he sdiff_subset (fun s hs => le_of_not_ge
      (fun h => (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,h⟩)))
  have hu : ((D.image vec).card:ℝ) ≤ 4*P.card*X^2 :=
    frequent_count hn (omega_pos _) hd₁ hd₂ (fun _ h => (mem_filter.mp h).2)
  obtain ⟨V,hV,hv,hD⟩ := Levels.neighbor_subset P D
  refine ⟨V,hV,le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr hn),le_of_mul_le_mul_right ?_
    (Nat.cast_pos.mpr hn)⟩
  · linarith
  · linarith [pow_le_pow_left₀ (by positivity) hu 2]

/-- Chapter 29. A large subset of a set in the current box has
    small difference set, at any prescribed positive exponent. -/
theorem difference_set (hb : 0 < b) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}
      (_ctx : Conditions P F t),
      ∃ V ⊆ P, ((P \ V).card:ℝ) ≤ exp (-d*t)*P.card ∧
        ((V-V).card:ℝ) ≤ P.card*big b t := by
  obtain ⟨d,hd,hedge⟩ := edge_list (show 0 < b/2 by positivity)
  have hl : ∀ᶠ t : ℝ in atTop, 3*d*t ≤ exp (100*t) := by rate_bound
  have he : ∀ᶠ t : ℝ in atTop, 400*exp (-d*t) ≤ exp (-(d/2)*t) := by rate_bound
  have hB : ∀ᶠ t : ℝ in atTop, 32*big (b/2) t^4 ≤ big b t := by tower_bound
  refine ⟨d/2,by positivity,?_⟩
  filter_upwards [hedge,scale_event,hl,he,hB] with t hedge sc hl he hb' P F ctx
  have sc := sc P ctx.space
  obtain ⟨T₀,hf⟩ := Terminal.select F (L P.card) (exp (100*t))
  obtain ⟨D₁,_,h₁,h₁'⟩ := hedge ctx hf
  obtain ⟨D₂,_,h₂,h₂'⟩ := hedge ctx (other hf)
  rw [opposite_rate hf] at h₂ h₂'
  obtain ⟨V,hV,hv,hv'⟩ := extract_set ctx.room sc.ample sc.high (swap_range _ _ _) hf
    h₁ h₂ (exp_le_exp.mpr (by linarith)) h₁' h₂'
  exact ⟨V,hV,hv.trans (mul_le_mul_of_nonneg_right he (by positivity)),
    hv'.trans (mul_le_mul_of_nonneg_left hb' (by positivity))⟩


end Orders

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
