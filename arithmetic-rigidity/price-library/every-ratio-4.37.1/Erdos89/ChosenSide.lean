module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.PassingDensity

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

def alike (sh : Scene P F b X) (c : Comparison) :=
  ∀ p, Outer sh p → cutoff 0.07 X P.card < prime p →
    step F (vec c.1) p = step F (vec c.2) p

theorem Heavy.alike (h : Heavy s₀ c) (sc : Screening s₀) : alike s₀ c := by
  intro p hp hx
  have he := h.beyond sc hp hx
  rw [rot_order s₀ h.pair] at he
  exact (sub_eq_zero.mp he).symm

structure Anchored (sh : Scene P F b X) (D : Finset Segment) : Prop where
  safe : ∀ t ∈ D, Safe sh t
  common : ∀ c ∈ comparisons D lengthOf, alike sh c

theorem Anchored.mono (h : Anchored s₀ D) (hs : E ⊆ D) : Anchored s₀ E :=
  ⟨fun _ ht => h.safe _ (hs ht),fun _ hc => h.common _ (comparisons_mono hs _ hc)⟩

theorem Anchored.off (h : Anchored s₀ D) : D ⊆ P.offDiag := fun _ ht => (h.safe _ ht).off

theorem Anchored.all (h : Anchored s₀ D) : comparisons D lengthOf ⊆ Motion.all P :=
  comparisons_mono h.off _

theorem reference_number (sh : Scene P F b X)
    (hm : (D.card:ℝ)^2 ≤ distinctDistances P * (exp (0.10*X) * (P.card:ℝ)^3)) :
    (D.card:ℝ) ≤ exp ((-0.245*b)*X) * (P.card:ℝ)^2 := by
  have hp : 1 ≤ P.card := by linarith [sh.card]
  have hh := (ratio_le_iff hp _).mp sh.few
  rw [sh.sqrt_size,mul_div_assoc,div_eq_mul_inv,← exp_neg] at hh
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp
  refine le_trans hm ((mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_)
  rw [show exp (0.01*X)*((P.card:ℝ)*exp (-(b/2*X)))*(exp (0.10*X)*(P.card:ℝ)^3) =
    exp (0.01*X+(-(b/2*X))+0.10*X)* (P.card:ℝ)^4 by rw [exp_add,exp_add]; ring,
    mul_pow,sq (exp _),← exp_add,← pow_mul]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right sh.large.le sh.xp,sh.xp])) (by positivity)

theorem references_for_safe :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : Scene P F b X)
      (D : Finset Segment), (∀ t ∈ D, Safe sh t) →
      ∃ E ⊆ D, Anchored sh E ∧ ((D \ E).card:ℝ) ≤ exp ((-0.245*b)*X) * (P.card:ℝ)^2 := by
  obtain ⟨C,hc,hC⟩ := sparse_count
  filter_upwards [short_band hC (zero_le_one.trans hc),screening] with X ht sc P F b sh D hd
  have hs : D ⊆ P.offDiag := fun _ h => (hd _ h).off
  obtain ⟨r,B,hb,h₁,h₂⟩ := Classes.references D lengthOf (alike sh) (distanceSet P)
    (fun t h => mem_image_of_mem _ (hs h))
  have hf : Classes.failures D lengthOf (alike sh) ⊆ Motion.all P :=
    (filter_subset ..).trans (comparisons_mono hs _)
  have h₃ := ht P _ hf (fun c hc => by
    apply le_of_not_ge
    intro hm
    have hs := (mem_comparisons.mp (mem_filter.mp hc).1).1
    have hh : Heavy sh c := ⟨hf hc,hd _ hs,hm⟩
    exact (mem_filter.mp hc).2 (hh.alike (sc P F b sh)))
  have hx := reference_number sh (h₁.trans (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)))
  refine ⟨D \ B,sdiff_subset,⟨fun _ h => hd _ (mem_sdiff.mp h).1,?_⟩,?_⟩
  · intro c h p hp hz
    obtain ⟨hl,hr,he⟩ := mem_comparisons.mp h
    obtain ⟨hL,hL'⟩ := mem_sdiff.mp hl
    obtain ⟨hR,hR'⟩ := mem_sdiff.mp hr
    have ht := (h₂ _ hL hL').2 p hp hz
    have hu := (h₂ _ hR hR').2 p hp hz
    change step F (vec (r (lengthOf c.1))) p = _ at ht
    rw [he] at ht
    exact ht.symm.trans hu
  have he : D \ (D \ B) = B := Finset.sdiff_sdiff_eq_self hb
  rw [he]; exact hx


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

theorem Scene.sparse_diagonal (sh : Scene P F b X) :
    (P.card:ℝ) ≤ 2 * dust b X * (P.card:ℝ)^2 := by
  rw [dust_inv,← sh.total]
  have hp := sh.np
  exact le_of_eq (by field_simp)

theorem marked_budget (hb : 1000 < b) :
    ∀ᶠ X in atTop, 2*dust b X + dust 0.007 X + exp ((-0.245*b)*X) ≤ exp ((-0.24*b)*X) := by
  have hh : ∀ᶠ X : ℝ in atTop, 4 * exp ((-0.245*b)*X) ≤ exp ((-0.24*b)*X) := by
    with_reducible bounded_rate
    linarith
  filter_upwards [hh,dust_linear (a := 0.007) (by norm_num) (0.245*b),eventually_ge_atTop 0]
    with X ht hs hx
  rw [neg_mul 0.245] at ht ⊢
  linarith only [ht,hs,dust_anti hx (show 0.007 ≤ b by linarith)]

theorem choose_anchored (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X),
      ∃ D, Anchored sh D ∧ (((P ×ˢ P) \ D).card:ℝ) ≤ exp ((-0.24*b)*X) * (P.card:ℝ)^2 := by
  filter_upwards [marked_budget hb,references_for_safe,safe_discard b] with X he h h' P F sh
  let A := P.offDiag.filter (Safe sh)
  have hs : A ⊆ P.offDiag := filter_subset ..
  have hd := h' P F sh (P.offDiag \ A) sdiff_subset
    (fun _ h ht => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,ht⟩))
  obtain ⟨D,hu,hD,hw⟩ := h P F b sh A (fun _ h => (mem_filter.mp h).2)
  refine ⟨D,hD,le_trans ?_ (mul_le_mul_of_nonneg_right he (sq_nonneg _))⟩
  have hx := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card (hD.off.trans product_off))
  have hy := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card hu)
  have hz := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card hs)
  have hp := Nat.mul_le_mul_left P.card (show 1 ≤ P.card by linarith [sh.card])
  rw [Nat.mul_one] at hp
  rw [Nat.cast_add,card_product,Nat.cast_mul] at hx
  rw [Nat.cast_add] at hy
  rw [Nat.cast_add,offDiag_card,Nat.cast_sub hp,Nat.cast_mul] at hz
  linarith only [hx,hy,hz,hd,hw,sh.sparse_diagonal]


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

theorem Paired.take_out (h : Paired F I) (hp : p₀ ∈ I) :
    ∃ J : Finset (Place F.K), Paired F J ∧ p₀ ∉ J ∧ F.mirror.act p₀ ∉ J ∧
       I = insert p₀ (insert (F.mirror.act p₀) J) ∧ J.card < I.card := by
  let J := I \ {p₀,F.mirror.act p₀}
  have hx : ∀ p ∈ J, p ∈ I ∧ p ≠ p₀ ∧ p ≠ F.mirror.act p₀ := by
    intro p hp
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hp
    exact ⟨ht,fun he => hn (mem_insert.mpr (.inl he)),
      fun he => hn (mem_insert.mpr (.inr (mem_singleton.mpr he)))⟩
  have hk : p₀ ∉ J := fun h => (hx _ h).2.1 rfl
  have hl : F.mirror.act p₀ ∉ J := fun h => (hx _ h).2.2 rfl
  refine ⟨J,⟨?_,fun _ ht => h.moved _ (hx _ ht).1⟩,hk,hl,?_,?_⟩
  · intro p ht
    obtain ⟨ht,h₁,h₂⟩ := hx _ ht
    refine mem_sdiff.mpr ⟨h.stable _ ht,fun he => ?_⟩
    rcases mem_insert.mp he with he|he
    · exact h₂ ((F.mirror.inv p).symm.trans (congrArg _ he))
    exact h₁ (F.mirror.inv.injective (mem_singleton.mp he))
  · have hs : {p₀,F.mirror.act p₀} ⊆ I :=
      insert_subset hp (singleton_subset_iff.mpr (h.stable _ hp))
    exact (union_sdiff_of_subset hs).symm.trans (by rw [insert_union,singleton_union])
  exact card_lt_card ⟨sdiff_subset,fun he => hk (he hp)⟩

theorem Half.extend (h : Half F J I)
    (hn : p₀ ∉ J) (hq : F.mirror.act p₀ ∉ J) (hne : F.mirror.act p₀ ≠ p₀) :
    Half F (insert p₀ (insert (F.mirror.act p₀) J)) (insert p₀ I) := by
  constructor
  · have hs : I.image F.mirror.act ⊆ J := h.full ▸ subset_union_right
    rw [image_insert,disjoint_insert_left,disjoint_insert_right]
    exact ⟨fun hp => (mem_insert.mp hp).elim hne.symm (fun hh => hn (hs hh)),
      fun hp => hq (h.sub hp),h.separate⟩
  rw [image_insert,h.full]
  ext p
  simp only [mem_insert,mem_union]
  tauto

theorem Half.extend' (h : Half F J I)
    (hn : p₀ ∉ J) (hq : F.mirror.act p₀ ∉ J) (hne : F.mirror.act p₀ ≠ p₀) :
    Half F (insert p₀ (insert (F.mirror.act p₀) J)) (insert (F.mirror.act p₀) I) := by
  have hh := h.extend hq (by rwa [F.mirror.inv]) (by rw [F.mirror.inv];exact hne.symm)
  rwa [F.mirror.inv,insert_comm] at hh


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

def missing (F : StableField) (p : Place F.K) (D : Finset Segment) :=
  D.filter fun s => ¬ agrees F s p

theorem choose_first (F : StableField) (I : Finset (Place F.K)) (p : Place F.K)
    (D : Finset Segment) :
    survivors F (insert p I) D = survivors F I (missing F p D) := by
  apply Finset.ext
  intro s
  simp only [survives_iff,passes,forall_mem_insert,missing,mem_filter]
  tauto

def halfWeight (F : StableField) (I : Finset (Place F.K)) (s : Segment) :=
  (1/2:ℝ)^(markedAt F I s).card

theorem half_insert (h : p₀ ∉ I) :
    halfWeight F (insert p₀ I) s =
      if agrees F s p₀ then halfWeight F I s / 2 else halfWeight F I s := by
  unfold halfWeight markedAt
  rw [filter_insert]
  have hn : p₀ ∉ I.filter (agrees F s) := fun hp => h (mem_filter.mp hp).1
  split
  · rw [card_insert_of_notMem hn,pow_succ]; ring
  rfl

theorem avoid_mid (hp : p₀ ∉ I) (hq : q₀ ∉ I) (hne : q₀ ≠ p₀) (D : Finset Segment) :
    (∑ s ∈ missing F p₀ D, halfWeight F I s) + (∑ s ∈ missing F q₀ D, halfWeight F I s) ≤
      2 * ∑ s ∈ D, halfWeight F (insert p₀ (insert q₀ I)) s := by
  have hn : p₀ ∉ insert q₀ I := by simp [hp,hne.symm]
  rw [missing,missing,sum_filter,sum_filter,← sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [half_insert hn,half_insert hq]
  have ht : 0 ≤ halfWeight F I s := by unfold halfWeight; positivity
  split_ifs <;> linarith

theorem choose_avoidance (h : Paired F I) (D : Finset Segment) :
    ∃ J, Half F I J ∧ ((survivors F J D).card:ℝ) ≤ ∑ s ∈ D, halfWeight F I s := by
  induction I using Finset.strongInductionOn generalizing D with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|⟨p,hp⟩
    · exact ⟨∅,⟨by simp,by simp⟩,by simp [survivors,halfWeight,markedAt]; exact card_filter_le ..⟩
    obtain ⟨K,hk,hn,hq,he,hl⟩ := h.take_out hp
    have ht : K ⊂ I := ssubset_iff_of_subset (by rw [he]; intro x hx; simp [hx]) |>.mpr
      ⟨p,hp,hn⟩
    have hm := avoid_mid hn hq (h.moved _ hp) D
    rw [← he] at hm
    obtain ⟨J,hj,hj'⟩ := ih K ht hk (missing F p D)
    obtain ⟨J',ha,ha'⟩ := ih K ht hk (missing F (F.mirror.act p) D)
    rcases le_total ((survivors F J (missing F p D)).card:ℝ)
        (survivors F J' (missing F (F.mirror.act p) D)).card with hy|hy
    · refine ⟨insert p J,he.symm ▸ hj.extend hn hq (h.moved _ hp),?_⟩
      rw [choose_first]; linarith only [hm,hj',ha',hy]
    refine ⟨insert (F.mirror.act p) J',he.symm ▸ ha.extend' hn hq (h.moved _ hp),?_⟩
    rw [choose_first]; linarith only [hm,hj',ha',hy]


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

theorem fraction_split (j : ℕ) (x : ℝ) :
    (1/2:ℝ)^j ≤ exp (-x)^2 + exp x * (0.36:ℝ)^j := by
  have hp : 0 ≤ (1/2:ℝ)^j := by positivity
  rcases le_total ((1/2:ℝ)^j) (exp (-x)^2) with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
  rw [← div_le_iff₀' (exp_pos x),div_eq_inv_mul,← exp_neg]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_right h (sq_nonneg _)) ?_
  rw [← pow_succ',pow_right_comm,pow_right_comm 0.36]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem half_charge (F : StableField) (I : Finset (Place F.K)) (hd : D ⊆ P ×ˢ P) (x : ℝ) :
    ∑ s ∈ D, halfWeight F I s ≤ D.card * exp (-x)^2 +
      exp x * totalWeight F I (noExtra F.K) P P 0.36 := by
  simp only [totalWeight,weight_empty,one_mul]
  have hm := sum_le_sum (s := D) (fun s _ => fraction_split (markedAt F I s).card x)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum] at hm
  refine hm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le))
  exact sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => by positivity)

theorem moment_limit (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I : Finset (Place F.K)), Windowed sh I →
      totalWeight F I (noExtra F.K) P P 0.36 ≤
        (exp (-(0.64*volume I)) + 2*exp (-(b*X))) * (P.card:ℝ)^2 := by
  filter_upwards [sample_estimate b,window_price hb,dust_linear (a := 0.00007) (by norm_num) b]
    with X he hw hx P F sh I hi
  have ht := he _ _ sh _ _ _ (hw _ _ sh _ hi) P Subset.rfl P Subset.rfl 0.36 (by
    constructor <;> norm_num)
  rw [main_empty,mul_one,show (1:ℝ)-0.36 = 0.64 by norm_num] at ht
  rw [neg_mul] at hx
  have hh := (dust_anti sh.xp (by norm_num : (0.00007:ℝ) ≤ 0.35)).trans hx
  linarith only [(le_abs_self _).trans ht,
    mul_le_mul_of_nonneg_right hh (sq_nonneg (P.card:ℝ)),
    mul_le_mul_of_nonneg_right hx (sq_nonneg (P.card:ℝ))]


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

theorem mark_price (t m : ℝ) (ht : 0 ≤ t) (hm : m ≤ t) :
    exp (-0.24*t) * exp (-((0.14*m - 0.005*t)))^2 +
      exp ((0.14*m - 0.005*t)) * (exp (-(0.64*m)) + 2*exp (-t)) ≤
        4*exp (-0.005*t) * exp (-(m/2)) := by
  let a := exp ((-0.005*t) + -(m/2))
  have ha : exp (-0.24*t) * exp (-((0.14*m - 0.005*t)))^2 ≤ a := by
    rw [sq,← exp_add,← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have hb : exp ((0.14*m - 0.005*t)) * exp (-(0.64*m)) ≤ a := by
    rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  have hc : exp ((0.14*m - 0.005*t)) * exp (-t) ≤ a := by
    rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  rw [mul_assoc 4,← exp_add]
  change _ ≤ 4*a
  linarith only [ha,hb,hc]

theorem mark_charge (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X),
      Mild sh → ∀ D ⊆ P ×ˢ P, (D.card:ℝ) ≤ exp ((-0.24*b)*X) * (P.card:ℝ)^2 →
      ∑ s ∈ D, halfWeight F (tests sh) s ≤
        0.1 * exp (-(volume (tests sh)/2)) * (P.card:ℝ)^2 := by
  filter_upwards [moment_limit hb,small_constant (a := 0.005*b) (C := 0.025)
    (by linarith) (by norm_num),eventually_ge_atTop 13] with X ht he hx P F sh hm D hd hh
  have hy := hm.total (tests_fit sh).range
  have h₁ := mark_price (b*X) (volume (tests sh))
    (mul_nonneg (by linarith) sh.xp) (by linarith)
  have h₂ : 4*exp (-0.005*(b*X)) ≤ 0.1 := by
    rw [← mul_assoc (-0.005), neg_mul 0.005 b]
    linarith
  have h₃ := (mul_le_mul_of_nonneg_right h₁ (sq_nonneg (P.card:ℝ))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le) (sq_nonneg _))
  refine (half_charge F (tests sh) hd ((0.14*volume (tests sh) - 0.005*(b*X)))).trans ?_
  rw [mul_assoc (-0.24)] at hh
  have hk := ht P F sh _ (tests_fit sh)
  linarith only [h₃,mul_le_mul_of_nonneg_right hh (sq_nonneg (exp (-((0.14*volume (tests sh) - 0.005*(b*X)))))),
    mul_le_mul_of_nonneg_left hk (exp_pos ((0.14*volume (tests sh) - 0.005*(b*X)))).le]

theorem chosen_side (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X),
      Mild sh → ∃ (I : Finset (Place F.K)) (D : Finset Segment),
        Half F (tests sh) I ∧ Anchored sh D ∧
        ((accepted F I P \ D).card:ℝ) ≤ 0.1 * passingRate I * (P.card:ℝ)^2 := by
  filter_upwards [mark_charge hb,choose_anchored hb] with X ht he P F sh hm
  obtain ⟨D,hd,hh⟩ := he P F sh
  have hx := ht P F sh hm _ sdiff_subset hh
  obtain ⟨I,hi,hj⟩ := choose_avoidance (tests_paired sh) ((P ×ˢ P) \ D)
  have hp : accepted F I P \ D = survivors F I ((P ×ˢ P) \ D) := by
    apply Finset.ext
    intro s
    constructor
    · intro h
      obtain ⟨ha,hh⟩ := Finset.mem_sdiff.mp h
      obtain ⟨hu,hv⟩ := survives_iff.mp ha
      exact survives_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hu,hh⟩,hv⟩
    intro h
    obtain ⟨ha,hh⟩ := survives_iff.mp h
    obtain ⟨hu,hv⟩ := Finset.mem_sdiff.mp ha
    exact Finset.mem_sdiff.mpr ⟨survives_iff.mpr ⟨hu,hh⟩,hv⟩
  refine ⟨I,D,hi,hd,?_⟩
  rw [hp]
  rw [hi.balance,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hx
  exact hj.trans hx


end Initial

end Signal
end Erdos89.Rotation

end
