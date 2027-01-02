module

public import Erdos89.DomainRates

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

theorem image_tiles {f : ℂ → ℂ} (hf : Function.Injective f) (hd : Local.Tiled D K) :
    Local.Tiled (D.image (Prod.map f f)) K := by
  induction hd with
  | rect U V =>
    have he : (U ×ˢ V).image (Prod.map f f) = U.image f ×ˢ V.image f := by
      ext s
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        exact mem_product.mpr ⟨mem_image_of_mem _ (mem_product.mp hx).1,
          mem_image_of_mem _ (mem_product.mp hx).2⟩
      intro h
      obtain ⟨x,hx,he⟩ := mem_image.mp (mem_product.mp h).1
      obtain ⟨y,hy,he'⟩ := mem_image.mp (mem_product.mp h).2
      exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,Prod.ext he he'⟩
    rw [he]
    exact .rect .. 
  | empty => rw [image_empty]; exact .empty
  | join _ _ h ih₁ ih₂ =>
    rw [image_union]
    refine .join ih₁ ih₂ (disjoint_left.mpr ?_)
    intro s hs ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨y,hy,he⟩ := mem_image.mp ht
    exact disjoint_left.mp h hx ((hf.prodMap hf he) ▸ hy)
  | mono _ h ih => exact ih.mono h

def overlapTiles (f : ℂ → ℂ) (D E : Finset Segment) :=
  D.filter fun s => Prod.map f f s ∈ E

theorem overlap_rect (f : ℂ → ℂ) (U V : Finset ℂ) (he : Local.Tiled E K) :
    Local.Tiled (overlapTiles f (U ×ˢ V) E) K := by
  induction he with
  | rect A B =>
    have he : overlapTiles f (U ×ˢ V) (A ×ˢ B) =
        (U.filter (fun x => f x ∈ A)) ×ˢ (V.filter (fun x => f x ∈ B)) := by
      ext s
      simp only [overlapTiles,mem_filter,mem_product,Prod.map]
      tauto
    rw [he]; exact .rect ..
  | empty => rw [show overlapTiles f (U ×ˢ V) ∅ = ∅ by simp [overlapTiles]]; exact .empty
  | @join D E _ _ _ _ h ih₁ ih₂ =>
    have hx : overlapTiles f (U ×ˢ V) (D ∪ E) =
        overlapTiles f (U ×ˢ V) D ∪ overlapTiles f (U ×ˢ V) E := by
      simp only [overlapTiles,mem_union,filter_or]
    rw [hx]
    exact .join ih₁ ih₂ (disjoint_left.mpr fun _ ha hb =>
      disjoint_left.mp h (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  | mono _ h ih => exact ih.mono h

theorem overlap_tiles (f : ℂ → ℂ) (hd : Local.Tiled D H) (he : Local.Tiled E K) :
    Local.Tiled (overlapTiles f D E) (H*K) := by
  induction hd with
  | rect U V => rw [one_mul]; exact overlap_rect _ _ _ he 
  | empty => simp [overlapTiles,Local.Tiled.empty]
  | join _ _ h ih₁ ih₂ =>
    rw [overlapTiles,filter_union,add_mul]
    exact .join ih₁ ih₂ (disjoint_left.mpr fun _ ha hb =>
      disjoint_left.mp h (mem_filter.mp ha).1 (mem_filter.mp hb).1)
  | mono _ h ih => exact ih.mono (mul_le_mul_of_nonneg_right h (tiled_nonneg he))

def drawn (o : Bool) (g : Motion) (D : Finset Segment) := overlapTiles (send o g) D D

theorem drawn_sub (hd : D ⊆ P ×ˢ P) :
    drawn o g D ⊆ dom o P g ×ˢ dom o P g := by
  intro s hs
  obtain ⟨ha,hb⟩ := mem_filter.mp hs
  exact mem_product.mpr
    ⟨mem_filter.mpr ⟨(mem_product.mp (hd ha)).1,(mem_product.mp (hd hb)).1⟩,
      mem_filter.mpr ⟨(mem_product.mp (hd ha)).2,(mem_product.mp (hd hb)).2⟩⟩


end Weighted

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

/-- The original comparison family, before sieving either segment. -/
def raw (P : Finset ℂ) (D : Finset Segment) := comparisons (D ∩ P.offDiag) lengthOf

theorem raw_sub (P : Finset ℂ) (D : Finset Segment) : raw P D ⊆ All P :=
  comparisons_mono inter_subset_right _

theorem family_sub (hd : D ⊆ P ×ˢ P) : family P F S₀ D ⊆ raw P D :=
  comparisons_mono (fun _ h => mem_inter.mpr ⟨(usable_spec hd h).1,weight_off hd h⟩) _

theorem raw_drawn (hc : c ∈ raw P D) (o : Bool) : c.1 ∈ drawn o (move o c) D := by
  have he : Prod.map (send o (move o c)) (send o (move o c)) c.1 = c.2 :=
    Prod.ext (send_fst o c) (send_snd o (raw_sub _ _ hc))
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hc
  exact mem_filter.mpr ⟨(mem_inter.mp h₁).1,he.symm ▸ (mem_inter.mp h₂).1⟩

theorem move_of_send (o : Bool) (g : Motion) (hs : vec s ≠ 0) :
    move o (s,Prod.map (send o g) (send o g) s) = g := by
  have h : (send o g s.2-send o g s.1)/(twist o s.2-twist o s.1) = g.u := by
    unfold vec at hs
    rw [send_sub,← twist_sub,mul_div_cancel_right₀ _ (twist_ne hs o)]
  change Motion.mk ((send o g s.2-send o g s.1)/(twist o s.2-twist o s.1))
    (send o g s.1-(send o g s.2-send o g s.1)/(twist o s.2-twist o s.1)*twist o s.1) = g
  rw [h,show send o g s.1 = g.u*twist o s.1+g.v by rfl,add_sub_cancel_left]

theorem drawn_size (hd : D ⊆ P ×ˢ P) (o : Bool) (hu : ‖g.u‖ = 1) :
    (drawn o g D).card ≤ (fiber o (raw P D) g).card + Spin.freq o P g := by
  have hs : drawn o g D ⊆ (fiber o (raw P D) g).image Prod.fst ∪ (dom o P g).diag := by
    intro s hs
    by_cases he : s.1 = s.2
    · exact mem_union_right _ (mem_diag.mpr ⟨(mem_product.mp (drawn_sub hd hs)).1,he⟩)
    apply mem_union_left
    obtain ⟨ha,hb⟩ := mem_filter.mp hs
    have hx := mem_product.mp (hd ha)
    have hy := mem_product.mp (hd hb)
    have h₁ := mem_offDiag.mpr (show s.1 ∈ P ∧ s.2 ∈ P ∧ s.1 ≠ s.2 from ⟨hx.1,hx.2,he⟩)
    let t := Prod.map (send o g) (send o g) s
    have hv : vec t = g.u * twist o (vec s) := send_sub .. 
    have hn := vec_ne_zero (show s ∈ P.offDiag from h₁)
    have ht : t ∈ P.offDiag := by
      refine mem_offDiag.mpr ⟨hy.1,hy.2,fun h => ?_⟩
      have ha : vec t = 0 := sub_eq_zero.mpr h.symm
      exact mul_ne_zero (nz_of_unit hu) (twist_ne hn o) (hv.symm.trans ha)
    have hh : lengthOf s = lengthOf t := by
      rw [← norm_vec,← norm_vec t,hv,norm_mul,hu,one_mul,twist_norm]
    exact mem_image.mpr ⟨(s,t),mem_fiber.mpr ⟨mem_comparisons.mpr
      ⟨mem_inter.mpr ⟨ha,h₁⟩,mem_inter.mpr ⟨hb,ht⟩,hh⟩,move_of_send o g hn⟩,rfl⟩
  refine ((card_le_card hs).trans (card_union_le ..)).trans ?_
  rw [diag_card]
  exact Nat.add_le_add_right card_image_le _


end Weighted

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

theorem recenter_value (ha : Balanced F H g.u r₀) (hu : Angle F g.u)
    (ho : vec s ∈ F.K) (hn : vec s ≠ 0) (hp : Paired F T₀)
    (he : ∀ p ∈ T₀, 3*H < log (primeSize p) ∧ step F g.u p = 0) (z : ℂ) (o : Bool) :
    value F a T₀ (Prod.map (recenter o r₀ z) (recenter o r₀ z) s) = value F a T₀ s := by
  let t := Prod.map (recenter o r₀ z) (recenter o r₀ z) s
  have ht : vec t ≠ 0 := by
    rw [show vec t = r₀ * twist o (vec s) from recenter_vec ..]
    exact mul_ne_zero ha.ne (twist_ne hn _)
  rw [value_eq,value_eq,count_hits,count_hits,← reflect_sum hp o (score F s)]
  congr 1
  refine sum_congr rfl fun p h => ?_
  rw [score_step ht,score_step hn,recenter_step ha hu ho hn (he p h).1 (he p h).2]

def crossWeight (F : StableField) (S₀ : Finset (Place F.K)) (o : Bool) (c : Comparison) :=
  Zed F S₀ (move o c).u

def crossTotal (P : Finset ℂ) (F : StableField) (S₀ : Finset (Place F.K))
    (D : Finset Segment) (o : Bool) (g : Motion) :=
  ∑ c ∈ fiber o (family P F S₀ D) g, crossWeight F S₀ (!o) c

theorem first_bound (ctx : Conditions P F θ) (h : Abundant P F θ) (hd : D ⊆ P ×ˢ P)
    (hu : Angle F g.u) (o : Bool) (k : ℕ) :
    crossTotal P F (tests P F θ) D o g ≤
      ∑ s ∈ drawn o g D, value F 0.75 (localTests F P θ g.u k) s := by
  let T := localTests F P θ g.u k
  let A := family P F (tests P F θ) D
  have ha : A ⊆ All P := family_all hd
  have hs : (fiber o A g).image Prod.fst ⊆ drawn o g D := by
    intro s hs
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hs
    obtain ⟨hca,hcg⟩ := mem_fiber.mp hc
    rw [← hcg]
    exact raw_drawn (family_sub hd hca) _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => val_nonneg _ (by norm_num) _ _))
  rw [sum_image (source_inj ha _ _)]
  apply sum_le_sum
  intro c hc
  obtain ⟨hc,he⟩ := mem_fiber.mp hc
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hc
  apply unpaid ctx.room (test_high h) (test_range _ _ _) (test_paired ..)
    ctx.nonreal (ha hc) (usable_spec hd h₁).2.1 (usable_spec hd h₂).2.1 o (filter_subset _ _)
  intro p hp
  have hi : reflectPlace F o p ∈ T := by
    cases o
    · exact hp
    exact (local_paired hu P θ k).stable _ hp
  rw [he]
  exact (window_iff.mp hi).2.2.2

theorem transfer_to_box (ctx : Conditions P F θ) (h : Abundant P F θ) (hd : D ⊆ P ×ˢ P)
    (ha : Balanced F (exp (3*θ)) g.u r₀) (hu : Angle F g.u) (o : Bool) (k : ℕ) (z : ℂ) :
    crossTotal P F (tests P F θ) D o g ≤
      ∑ s ∈ (drawn o g D).image (Prod.map (recenter o r₀ z) (recenter o r₀ z)),
        value F 0.75 (localTests F P θ g.u k) s := by
  have hi := recenter_inj o ha.ne z
  rw [sum_image (hi.prodMap hi).injOn]
  refine (first_bound ctx h hd hu o k).trans (le_of_eq (sum_congr rfl ?_))
  intro s hs
  have hx := vec_in ctx.room (hd (mem_filter.mp hs).1)
  by_cases hn : vec s = 0
  · apply congrArg (survive _ _)
    funext p
    simp only [mark,Hit,recenter_vec,hn,show twist o 0 = 0 by cases o <;> simp [twist],
      mul_zero,true_or,if_true]
  symm
  apply recenter_value ha hu hx hn (local_paired hu P θ k)
  intro p hp
  obtain ⟨hp,_,_,he⟩ := window_iff.mp hp
  have h₁ := (test_range F P θ p hp).1
  have h₂ := test_high h
  unfold High at h₂
  have hm := ctx.room.min
  refine ⟨?_,he⟩
  nlinarith [sq_nonneg (exp (3*θ)^2-1)]


end Weighted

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

def occurrences (P : Finset ℂ) (D : Finset Segment) (o : Bool) (g : Motion) : ℝ :=
  (fiber o (raw P D) g).card

theorem occ_nn (P : Finset ℂ) (D : Finset Segment) (o : Bool) (g : Motion) :
    0 ≤ occurrences P D o g := Nat.cast_nonneg _

theorem cross_le (hd : D ⊆ P ×ˢ P) (o : Bool) (g : Motion) :
    crossTotal P F S₀ D o g ≤ occurrences P D o g := by
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) (fun _ _ => zed_le _ _ _)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (family_sub hd)))

theorem errors :
    ∀ᶠ t : ℝ in atTop, ∀ {k : ℕ} {Z C N : ℝ}, 0 < k → exp (1000*t)*1000000 ≤ L k →
      exp (1000*t) ≤ Z → 0 ≤ C → N ≤ C+k →
      1.05*N + big 200 t * big 200 t * (exp (-Z/3)*k^2) ≤
        4*(C+dust 999 t*(k:ℝ)^2) := by
  have h₁ : ∀ᶠ t : ℝ in atTop, 3*(2*exp (200*t)+exp (999*t)+1) ≤ exp (1000*t) := by rate_bound
  filter_upwards [h₁] with t h₁ k Z C N hk hl hz hc hn
  have h₂ : big 200 t * big 200 t * exp (-Z/3) ≤ dust 999 t := by
    rw [big,dust,← exp_add,← exp_add,exp_le_exp]
    linarith
  have h₃ : 1 ≤ dust 999 t*k := by
    have h : exp (exp (999*t)+1) ≤ exp (L k) :=
      exp_le_exp.mpr (by linarith [exp_pos (200*t),exp_pos (1000*t)])
    rw [exp_length hk,exp_add] at h
    rw [dust,exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
    nlinarith [add_one_le_exp 1,exp_pos (exp (999*t))]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) k)
  linarith only [h₄,hn,hc,Nat.cast_nonneg (α:=ℝ) k,
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (k:ℝ))]

theorem domain_sieve (ctx : Conditions P F θ) (hd : LargeFamily P θ D)
    (h : Abundant P F θ) (hu : Angle F g.u) (hf : 2 ≤ Spin.freq o P g)
    (hl : lowerCut F P θ g.u (Spin.freq o P g) < limit (L (Spin.freq o P g))) :
    let k := Spin.freq o P g
    crossTotal P F (tests P F θ) D o g ≤ model 0.75 (localTests F P θ g.u k) *
      (1.05*(drawn o g D).card +
        big 200 θ * big 200 θ * (exp (-lowerCut F P θ g.u k/3) * k^2)) := by
  intro k
  obtain ⟨z,hz⟩ := dom_nonempty hf
  obtain ⟨r,ha⟩ := balance_domain ctx.room g.u
  let f := recenter o r z
  have hi := recenter_inj o ha.ne z
  let U := (dom o P g).image f
  let E := (drawn o g D).image (Prod.map f f)
  have hsub : E ⊆ U ×ˢ U := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hy⟩ := mem_product.mp (drawn_sub hd.sub hs)
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩
  have he : U.card = k := card_image_of_injective _ hi
  have he' : E.card = (drawn o g D).card := card_image_of_injective _ (hi.prodMap hi)
  have hbox : DomainBox F P (exp (3*θ)) g.u U := recenter_box ctx.room ha hu hz hf
  obtain ⟨rm⟩ := hbox.room ctx.room
  have hra : Range (localTests F P θ g.u k) (L U.card) (lowerCut F P θ g.u k) := by
    rw [he]; exact window_range _ _ _ _ _
  have hh : Ample U (5*exp (3*θ)+gap F P g.u U.card) := by
    rw [Ample,he]; exact (ready_local hl).1
  have hy : High (5*exp (3*θ)+gap F P g.u U.card) (lowerCut F P θ g.u k) := by
    rw [he]; exact inner_high _ _ _ (exp_pos _).le
  have ht : Local.Tiled E (big 200 θ * big 200 θ) :=
    image_tiles hi (overlap_tiles _ hd.tiled hd.tiled)
  have hv := (tiled_sieve rm hh hy hra (by norm_num : (0:ℝ) ≤ 0.75)
    (by norm_num) ht hsub).upper
  rw [he,he'] at hv
  exact (transfer_to_box ctx h hd.sub ha hu o k z).trans hv


end Weighted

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

theorem domain_bound :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      Conditions P F t → LargeFamily P t D → ∀ {g : Motion}, Angle F g.u →
      ∀ {o : Bool}, 2 ≤ Spin.freq o P g →
      let k := Spin.freq o P g
      crossTotal P F (tests P F t) D o g ≤
        model 0.75 (tests P F t) * exp 23 *
          (qFactor P.card k * EFactor F P t g.u k *
            (occurrences P D o g + dust 999 t*(k:ℝ)^2)) := by
  filter_upwards [abundant,q_model,errors] with t ha hq he P F D ctx hd g hu o hf
  intro k
  have hk : 1 ≤ k := le_trans (by decide) hf
  have hl : k ≤ P.card := card_le_card (filter_subset _ _)
  have hh := hq ctx hu hk hl
  let C := occurrences P D o g
  let V := C + dust 999 t*(k:ℝ)^2
  have hc : 0 ≤ C := occ_nn ..
  have hv : C ≤ V := le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (sq_nonneg _))
  have hx := hc.trans hv
  have h₁ : crossTotal P F (tests P F t) D o g ≤
      model 0.75 (localTests F P t g.u k) * (4*V) := by
    rcases le_or_gt (limit (L k)) (lowerCut F P t g.u k) with h|h
    · rw [small_local h,model,volume,sum_empty,mul_zero,neg_zero,exp_zero,one_mul]
      exact (cross_le hd.sub o g).trans (by change C ≤ _; linarith)
    refine (domain_sieve ctx hd (ha ctx) hu hf h).trans ?_
    refine mul_le_mul_of_nonneg_left (he hk (ready_local h).2 (inner_large _ _ _) hc ?_)
      (model_pos ..).le
    unfold C occurrences
    exact_mod_cast drawn_size hd.sub o hu.unit
  refine (h₁.trans (mul_le_mul_of_nonneg_right hh (by positivity))).trans ?_
  have hq₁ := qFactor_pos P.card k
  have hq₂ : 0 < EFactor F P t g.u k := exp_pos _
  have hq₃ := model_pos 0.75 (tests P F t)
  have h₂ : exp 21*4 ≤ exp 23 := by
    rw [show (23:ℝ) = 21+2 by norm_num,exp_add]
    exact mul_le_mul_of_nonneg_left
      (by linarith [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]) (exp_pos _).le
  change _ ≤ _ * (qFactor P.card k * EFactor F P t g.u k * V)
  linarith only [mul_le_mul_of_nonneg_right h₂
    (by positivity : 0 ≤ model 0.75 (tests P F t)*qFactor P.card k*EFactor F P t g.u k*V)]


end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
