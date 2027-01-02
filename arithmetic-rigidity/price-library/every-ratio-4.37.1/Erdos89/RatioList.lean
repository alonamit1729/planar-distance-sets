module

public import Erdos89.TerminalCleanup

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

/-- All exchanged ideals in the window, indexed by ideal norm. -/
def swaps (F : StableField) (Λ Y : ℝ) :=
  (below F.K (limit Λ)).filter fun p => Y < log (primeSize p) ∧ F.mirror.act p ≠ p

theorem swap_iff : p₀ ∈ swaps F Λ Y ↔
    Y < log (primeSize p₀) ∧ log (primeSize p₀) ≤ limit Λ ∧ F.mirror.act p₀ ≠ p₀ := by
  rw [swaps,mem_filter,below_iff]
  tauto

theorem swap_range (F : StableField) (Λ Y : ℝ) : Range (swaps F Λ Y) Λ Y :=
  fun _ hp => ⟨(swap_iff.mp hp).1,(swap_iff.mp hp).2.1⟩

theorem swap_paired (F : StableField) (Λ Y : ℝ) : Paired F (swaps F Λ Y) := by
  refine ⟨?_,fun _ hp => (swap_iff.mp hp).2.2⟩
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := swap_iff.mp hp
  rw [swap_iff,F.mirror.size,F.mirror.inv p]
  exact ⟨h₁,h₂,Ne.symm h₃⟩

theorem select (F : StableField) (Λ Y : ℝ) : ∃ T, Half F (swaps F Λ Y) T :=
  (choose_avoidance (swap_paired F Λ Y) ∅).imp fun _ h => h.1

theorem other (h : Half F S₀ T₀) : Half F S₀ (T₀.image F.mirror.act) := by
  have he : (T₀.image F.mirror.act).image F.mirror.act = T₀ := by
    rw [image_image,show F.mirror.act ∘ F.mirror.act = id from funext F.mirror.inv,image_id]
  exact ⟨by rw [he]; exact h.separate.symm,by rw [he,union_comm]; exact h.full⟩

theorem vec_in (rm : Room P F H) (hs : s ∈ P ×ˢ P) : vec s ∈ F.K :=
  F.K.sub_mem (rm.field (mem_product.mp hs).2) (rm.field (mem_product.mp hs).1)

theorem off_sub (P : Finset ℂ) : P.offDiag ⊆ P ×ˢ P := fun _ hs =>
  mem_product.mpr ⟨(mem_offDiag.mp hs).1,(mem_offDiag.mp hs).2.1⟩

theorem comparison_in (rm : Room P F H) (hc : c ∈ Motion.all P) : rotation c ∈ F.K := by
  obtain ⟨hs,hs',_⟩ := mem_comparisons.mp hc
  exact F.K.div_mem (vec_in rm (off_sub _ hs'))
    (vec_in rm (off_sub _ hs))

theorem by_rotation (rm : Room P F H) (hc : c ∈ Motion.all P) (p : Place F.K) :
    step F (rotation c) p = step F (vec c.2) p - step F (vec c.1) p := by
  have ht := (mem_comparisons.mp hc).1
  rw [← rot_vec hc,step_mul (comparison_in rm hc)
    (vec_in rm (off_sub _ ht)) (nz_of_unit (Motion.unit hc)) (vec_ne_zero ht),
    add_sub_cancel_right]

theorem by_length (rm : Room P F H) (h : Nonreal F) (hc : c ∈ Motion.all P) (p : Place F.K) :
    step F (vec c.1) p + step F (vec c.1) (F.mirror.act p) =
    step F (vec c.2) p + step F (vec c.2) (F.mirror.act p) := by
  have hr := reverse_order h (comparison_in rm hc) (Motion.unit hc) p
  rw [by_rotation rm hc,by_rotation rm hc] at hr
  omega

theorem good_length (hs : Good rm X Y Z s) (hs' : Good rm X Y Z s')
    (he : lengthOf s = lengthOf s') : (s,s') ∈ Motion.all P :=
  mem_comparisons.mpr ⟨hs.off,hs'.off,he⟩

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

theorem vec_bound (rm : Room P F H) (hs : s ∈ P ×ˢ P) :
    Capped F (vec s) (2*radius F H (L P.card)) := by
  rw [two_mul]
  exact (rm.cap _ (mem_product.mp hs).2).sub (rm.cap _ (mem_product.mp hs).1)

theorem whole_vec (rm : Room P F H) (hs : s ∈ P ×ˢ P) :
    Whole F (rm.clearedVec s) (radius F (4*H) (L P.card)) := by
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  have hl : (rm.common s:ℝ) ≤ exp (3*H) :=
    (rm.common_le hs).trans (exp_le_exp.mpr (by linarith [rm.min]))
  have h₁ := rm.cleared hx (dvd_mul_right _ _) hl
  have h₂ := rm.cleared hy (dvd_mul_left _ _) hl
  refine ⟨?_,((vec_bound rm hs).scale _).mono ?_⟩
  · rw [Room.clearedVec,dil,vec,mul_sub]
    exact h₂.1.sub h₁.1
  have ht : 2 ≤ exp H := by linarith [add_one_le_exp H,rm.min]
  rw [radius,radius]
  apply le_trans (b := exp (2*H) * (exp H * exp (H+stretch F (L P.card))))
  · exact mul_le_mul (rm.common_le hs) (mul_le_mul_of_nonneg_right ht (exp_pos _).le)
      (by positivity) (exp_pos _).le
  rw [← exp_add,← exp_add,exp_le_exp]; linarith

theorem wide_size (rm : Room P F H) (hh : Ample P H) (hs : s ∈ P ×ˢ P) (hn : vec s ≠ 0) :
    log (sizeI (carrierI F (rm.clearedVec s))) ≤ 2*L P.card := by
  have hn' : rm.clearedVec s ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (rm.common_pos hs).ne') hn
  apply (carrier_bound (whole_vec rm hs) hn').trans
  rw [radius,log_exp]
  have hd : (F.degree:ℝ) ≤ H := rm.dim
  nlinarith [stretch_dim F (L P.card),(rm.span hh).covered,rm.min]

theorem step_int (rm : Room P F H) (hs : s ∈ P ×ˢ P) (hn : vec s ≠ 0) (p : Place F.K) :
    (ord p (principal (rm.integer s)) : ℤ) =
      step F (rm.common s) p + step F (vec s) p := by
  have hm : (rm.common s:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (rm.common_pos hs).ne'
  rw [Room.integer,← reprZ_ord (whole_in (whole_vec rm hs)) (mul_ne_zero hm hn)]
  exact step_mul (by simp) (vec_in rm hs) hm hn _

theorem intact (rm : Room P F H) (hy : High H Y) (hs : s ∈ P ×ˢ P) (hn : vec s ≠ 0)
    (hp : Y < log (primeSize p₀)) :
    step F (vec s) p₀ = ↑(ord p₀ (carrierI F (rm.clearedVec s)).val) := by
  have hu : rm.common s < prime p₀ := by
    have ht := (rm.common_le hs).trans ((exp_le_exp.mpr (by linarith [rm.min] : 2*H ≤ 3*H)))
    exact_mod_cast ht.trans_lt (rm.high_unit hy hp)
  rw [carrierI_val (whole_in (whole_vec rm hs))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (rm.common_pos hs).ne') hn)]
  change _ = (ord p₀ (principal (rm.integer s)) : ℤ)
  rw [step_int rm hs hn,nat_unit (rm.common_pos hs) hu,zero_add]

theorem step_nonneg (rm : Room P F H) (hy : High H Y) (hs : s ∈ P ×ˢ P) (hn : vec s ≠ 0)
    (hp : Y < log (primeSize p₀)) : 0 ≤ step F (vec s) p₀ := by
  rw [intact rm hy hs hn hp]; omega

theorem forced_zero (rm : Room P F H) (hy : High H Y) (hs : s ∈ P ×ˢ P) (hn : vec s ≠ 0)
    (hp : Y < log (primeSize p₀)) (ht : Pass F S₀ s) (hi : p₀ ∈ S₀) :
    step F (vec s) p₀ = 0 := by
  have hl : ¬1 ≤ step F (vec s) p₀ := fun h => ht _ hi (Or.inr h)
  have := step_nonneg rm hy hs hn hp
  omega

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

/-- Only the primes too large to sieve are recorded in addition to length. -/
def tall (P : Finset ℂ) (F : StableField) (s : Segment) (p : Place F.K) :=
  if limit (L P.card) < log (primeSize p) then (step F (vec s) p).toNat else 0

def shade (P : Finset ℂ) (F : StableField) (s : Segment) :=
  (lengthOf s,tall P F s)

theorem tall_small (sc : Scale P H X Y Z) (h : Good rm X Y Z s) (p : Place F.K) :
    tall P F s p ≤ 2000000 := by
  unfold tall
  split_ifs with hp
  · rw [intact rm sc.high h.mem h.ne (sc.log_cap.trans_lt hp),Int.toNat_natCast]
    have hl := (ord_log_le (carrierI F (rm.clearedVec s)) p).trans
      (wide_size rm sc.ample h.mem h.ne)
    have hn : 0 < L P.card := L_pos (card_pos.mpr ⟨s.1,(mem_product.mp h.mem).1⟩)
    change L P.card / 1000000 < _ at hp
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply le_of_mul_le_mul_right _ (by linarith : 0 < log (primeSize p))
    linarith
  exact Nat.zero_le _

def primeList (rm : Room P F H) (s : Segment) :=
  barred F (large (carrierI F (rm.clearedVec s)) (limit (L P.card)))

theorem list_size (hh : Ample P H) (h : Good rm X Y Z s) :
    (primeList rm s).card ≤ 4000000 := by
  have hn : 0 < L P.card := L_pos (card_pos.mpr ⟨s.1,(mem_product.mp h.mem).1⟩)
  refine (barred_size _).trans (Nat.mul_le_mul_left 2 (card_large (m:=2000000) ?_ ?_))
  · unfold limit; positivity
  unfold limit; push_cast; linarith [wide_size rm hh h.mem h.ne]

theorem large_of_step (hy : High H Y) (h : Good rm X Y Z s)
    (hp : Y < log (primeSize p₀)) (hh : limit (L P.card) < log (primeSize p₀))
    (hi : 1 ≤ step F (vec s) p₀) :
    p₀ ∈ large (carrierI F (rm.clearedVec s)) (limit (L P.card)) := by
  rw [intact rm hy h.mem h.ne hp] at hi
  refine mem_large.mpr ⟨hh,?_⟩
  simpa only [pow_one] using
    (ord_ge p₀ (nonZeroDivisors.ne_zero (carrierI F (rm.clearedVec s)).property) (m:=1)).mp
      (by exact_mod_cast hi)

theorem tall_support (sc : Scale P H X Y Z) (hr : Nonreal F)
    (h : Good rm X Y Z s) (h' : Good rm X Y Z s') (he : lengthOf s = lengthOf s')
    (hn : p₀ ∉ primeList rm s') : tall P F s p₀ = 0 := by
  unfold tall
  split_ifs with hp
  · have hv := sc.log_cap.trans_lt hp
    have hp' : limit (L P.card) < log (primeSize (F.mirror.act p₀)) := by
      rwa [F.mirror.size]
    have hv' := sc.log_cap.trans_lt hp'
    have ht := by_length rm hr (good_length h h' he) p₀
    change step F (vec s) p₀ + step F (vec s) (F.mirror.act p₀) =
      step F (vec s') p₀ + step F (vec s') (F.mirror.act p₀) at ht
    have hm := step_nonneg rm sc.high h.mem h.ne hv'
    by_contra hx
    apply hn
    apply mem_union.mpr
    by_cases hl : 1 ≤ step F (vec s') p₀
    · exact Or.inl (large_of_step sc.high h' hv hp hl)
    exact Or.inr (mem_image.mpr ⟨_,large_of_step sc.high h' hv' hp' (by omega),F.mirror.inv _⟩)
  rfl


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

theorem count_words {α β : Type} [DecidableEq α] [DecidableEq β] {A : Finset α}
    (B : Finset β) {w : α → β → ℕ} (m : ℕ) (n : ℕ)
    (hc : B.card ≤ n) (hw : ∀ x ∈ A, ∀ y, w x y ≤ m)
    (hz : ∀ x ∈ A, ∀ y ∉ B, w x y = 0) :
    ((A.image w).card:ℝ) ≤ ((m:ℝ)+1)^n := by
  let f (x : α) (y : B) : Fin (m+1) := ⟨min (w x y.val) m,by omega⟩
  have hi : (A.image w).card ≤ (A.image f).card := by
    apply Classes.image_refine
    intro x hx z hz' he
    funext y
    by_cases hy : y ∈ B
    · have h := congrArg Fin.val (congrFun he ⟨y,hy⟩)
      simpa only [f,min_eq_left (hw _ hx y),min_eq_left (hw _ hz' y)] using h
    rw [hz _ hx _ hy,hz _ hz' _ hy]
  refine (Nat.cast_le.mpr (hi.trans (card_le_univ _))).trans ?_
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  push_cast
  exact pow_le_pow_right₀ (by simp) hc

def shadeCost : ℝ := (2000000+1 : ℝ)^4000000

theorem shade_pos : 0 < shadeCost := by unfold shadeCost; positivity

theorem shade_count (sc : Scale P H X Y Z) (hr : Nonreal F)
    (hd : ∀ s ∈ D, Good rm X Y Z s) :
    ((D.image (shade P F)).card:ℝ) ≤ distinctDistances P * shadeCost := by
  refine image_by _ (f:=lengthOf) ?_ shade_pos.le ?_
  · exact Nat.cast_le.mpr (card_le_card (image_mono lengthOf (show D ⊆ P.offDiag from fun s hs => (hd s hs).off)))
  intro B hb he
  obtain rfl|⟨s,hs⟩ := B.eq_empty_or_nonempty
  · simpa using shade_pos.le
  have hi : (B.image (shade P F)).card ≤ (B.image (tall P F)).card :=
    Classes.image_refine fun _ hx _ hy ht => Prod.ext (he _ hx _ hy) ht
  refine (Nat.cast_le.mpr hi).trans ?_
  apply count_words (primeList rm s) 2000000 4000000 (list_size sc.ample (hd _ (hb hs)))
  · exact fun _ h => tall_small sc (hd _ (hb h))
  exact fun _ h _ hn => tall_support sc hr (hd _ (hb h)) (hd _ (hb hs)) (he _ h _ hs) hn

theorem chosen_iff : s ∈ chosen rm S₀ X Y Z ↔ Good rm X Y Z s ∧ Pass F S₀ s := by
  rw [chosen,pass,kept,mem_filter,mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.mem,h.2⟩,h.1⟩⟩

theorem shade_all (hd : ∀ s ∈ D, Good rm X Y Z s) :
    comparisons D (shade P F) ⊆ Motion.all P := by
  intro c hc
  obtain ⟨h₁,h₂,h₃⟩ := mem_comparisons.mp hc
  exact good_length (hd _ h₁) (hd _ h₂) (congrArg Prod.fst h₃)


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

theorem high_match (sc : Scale P H X Y Z) (hr : Nonreal F)
    (ht : Half F (swaps F (L P.card) Y) S₀)
    (h : s ∈ chosen rm S₀ X Y Z) (h' : s' ∈ chosen rm S₀ X Y Z)
    (he : shade P F s = shade P F s') (hp : Y < log (primeSize p₀)) :
    step F (vec s) p₀ = step F (vec s') p₀ := by
  obtain ⟨h,hs⟩ := chosen_iff.mp h
  obtain ⟨h',hs'⟩ := chosen_iff.mp h'
  by_cases hb : limit (L P.card) < log (primeSize p₀)
  · have hl : tall P F s p₀ = tall P F s' p₀ := congrFun (congrArg Prod.snd he) _
    rw [tall,if_pos hb,tall,if_pos hb] at hl
    have ha := step_nonneg rm sc.high h.mem h.ne hp
    have ha' := step_nonneg rm sc.high h'.mem h'.ne hp
    omega
  have hg := by_length rm hr (good_length h h' (congrArg Prod.fst he)) p₀
  change step F (vec s) p₀ + step F (vec s) (F.mirror.act p₀) =
    step F (vec s') p₀ + step F (vec s') (F.mirror.act p₀) at hg
  by_cases hf : F.mirror.act p₀ = p₀
  · rw [hf] at hg
    omega
  by_cases hm : p₀ ∈ S₀
  · rw [forced_zero rm sc.high h.mem h.ne hp hs hm,forced_zero rm sc.high h'.mem h'.ne hp hs' hm]
  have hi := ht.other (swap_iff.mpr ⟨hp,le_of_not_gt hb,hf⟩) hm
  have hv : Y < log (primeSize (F.mirror.act p₀)) := by rwa [F.mirror.size]
  rw [forced_zero rm sc.high h.mem h.ne hv hs hi,forced_zero rm sc.high h'.mem h'.ne hv hs' hi] at hg
  exact add_right_cancel hg

def label (rm : Room P F H) (Y : ℝ) (s : Segment) :=
  ((low rm Y s).val,rm.common s)

theorem low_match (h : Good rm X Y Z s) (h' : Good rm X Y Z s')
    (he : label rm Y s = label rm Y s') (hp : log (primeSize p₀) ≤ Y) :
    step F (vec s) p₀ = step F (vec s') p₀ := by
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  have hl := congrArg (fun I => (ord p₀ I:ℤ)) ha
  simp only [low,part_ord,if_pos hp,step_int rm h.mem h.ne,step_int rm h'.mem h'.ne,hb] at hl
  exact add_left_cancel hl

theorem label_cost (hz : 0 ≤ Z) (hd : ∀ s ∈ D, Good rm X Y Z s) :
    ((D.image (label rm Y)).card:ℝ) ≤ exp (Z + bonus F.K Z) * exp (2*H) := by
  let f (s : Segment) := (low rm Y s).val
  have hf : ((D.image f).card:ℝ) ≤ exp (Z + bonus F.K Z) := by
    apply ideal_count hz
    intro I hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact ⟨nonZeroDivisors.ne_zero (low rm Y x).property,(hd _ hx).small⟩
  have hs : D.image (label rm Y) ⊆ D.image f ×ˢ Icc 1 ⌊exp (2*H)⌋₊ := by
    intro u hu
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨mem_image_of_mem f hs,mem_Icc.mpr ⟨rm.common_pos (hd _ hs).mem,
      Nat.le_floor (rm.common_le (hd _ hs).mem)⟩⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_product,Nat.cast_mul]
  exact mul_le_mul hf (by simpa using Nat.floor_le (exp_pos (2*H)).le) (by positivity) (exp_pos _).le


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

/-- Bins in the logarithmic embedding, also allowing an arbitrary origin. -/
theorem flags_card (ha : 0 ≤ a) (h : ∀ u ∈ U, ∀ σ, |logs F u σ - b| ≤ a) :
    ((U.image (flags F)).card:ℝ) ≤ (2*(a+3)+1)^F.degree := by
  let m := ⌈a+2⌉₊
  let f (u : ℂ) (σ : F.K →+* ℂ) := flags F u σ - ⌊b⌋
  have hs : U.image f ⊆ sides (fun _ => m) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    apply Fintype.mem_piFinset.mpr
    intro σ
    apply mem_Icc.mpr
    have hb : a+2 ≤ (m:ℝ) := Nat.le_ceil _
    have he := abs_le.mp (h _ hu σ)
    have hh := Int.lt_floor_add_one (logs F u σ)
    have hl := Int.floor_le (logs F u σ)
    have h₁ := Int.floor_le b
    have h₂ := Int.lt_floor_add_one b
    unfold f flags
    exact_mod_cast (show -(m:ℝ) ≤ (⌊logs F u σ⌋:ℝ) - ⌊b⌋ ∧
      (⌊logs F u σ⌋:ℝ) - ⌊b⌋ ≤ m from ⟨by linarith,by linarith⟩)
  have hc : (U.image (flags F)).card ≤ (U.image f).card := by
    apply Classes.image_refine
    intro x _ y _ he
    funext σ
    exact sub_left_inj.mp (congrFun he σ)
  apply (Nat.cast_le.mpr (hc.trans (card_le_card hs))).trans
  rw [card_sides,prod_const,card_univ,NumberField.Embeddings.card]
  push_cast
  have ht : (m:ℝ) ≤ a+3 := by
    unfold m
    linarith [Nat.ceil_lt_add_one (show 0 ≤ a+2 by positivity)]
  unfold StableField.degree at *
  gcongr

theorem log_vec (h : Good rm X Y Z s) (σ : F.K →+* ℂ) :
    log (radius F H (L P.card)) - X ≤ logs F (vec s) σ ∧
    logs F (vec s) σ ≤ log (radius F H (L P.card)) + 2 := by
  have hl : width P F H X < ‖σ (pick F (vec s))‖ :=
    lt_of_not_ge (fun he => h.spread ⟨σ,he⟩)
  have hu := picked (vec_bound rm h.mem) σ
  have hr : 0 < radius F H (L P.card) := exp_pos _
  have hp : 0 < width P F H X := mul_pos hr (exp_pos _)
  have ht := log_le_log hp hl.le
  have hq := log_le_log (hp.trans hl) hu
  rw [width,log_mul hr.ne' (exp_pos _).ne',log_exp] at ht
  rw [log_mul (by norm_num) hr.ne'] at hq
  unfold logs
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem log_rot (h : Good rm X Y Z c.1) (h' : Good rm X Y Z c.2) (σ : F.K →+* ℂ) :
    |logs F (rotation c) σ| ≤ X+2 := by
  have hp (s : Segment) (hs : Good rm X Y Z s) : ‖σ (pick F (vec s))‖ ≠ 0 :=
    (norm_pos_iff.mpr ((map_ne_zero σ).mpr (pick_ne (vec_in rm hs.mem) hs.ne))).ne'
  change |log ‖σ (pick F (vec c.2 / vec c.1))‖| ≤ X + 2
  rw [pick_div (vec_in rm h'.mem) (vec_in rm h.mem),map_div₀,
    norm_div,log_div (hp _ h') (hp _ h)]
  change |logs F (vec c.2) σ - logs F (vec c.1) σ| ≤ X + 2
  rw [abs_le]
  constructor <;> linarith [log_vec h σ,log_vec h' σ]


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

def tickets (rm : Room P F H) (Y : ℝ) (c : Comparison) :=
  (label rm Y c.1,label rm Y c.2)

def matched (rm : Room P F H) (S₀ : Finset (Place F.K)) (X Y Z : ℝ) :=
  comparisons (chosen rm S₀ X Y Z) (shade P F)

theorem match_all : matched rm S₀ X Y Z ⊆ Motion.all P :=
  shade_all (fun _ h => (chosen_iff.mp h).1)

theorem ticket_count (hz : 0 ≤ Z) :
    (((matched rm S₀ X Y Z).image (tickets rm Y)).card:ℝ) ≤
      (exp (Z + bonus F.K Z) * exp (2*H))^2 := by
  let B := (chosen rm S₀ X Y Z).image (label rm Y)
  have hb : (B.card:ℝ) ≤ exp (Z + bonus F.K Z) * exp (2*H) :=
    label_cost hz fun _ hs => (chosen_iff.mp hs).1
  have hs : (matched rm S₀ X Y Z).image (tickets rm Y) ⊆ B ×ˢ B := by
    intro z hz
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hc
    exact mem_product.mpr ⟨mem_image_of_mem _ h₁,mem_image_of_mem _ h₂⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_product,Nat.cast_mul,← sq]
  gcongr

theorem same_rates (sc : Scale P H X Y Z) (hr : Nonreal F)
    (ht : Half F (swaps F (L P.card) Y) S₀)
    (hc : c ∈ matched rm S₀ X Y Z) (hd : c' ∈ matched rm S₀ X Y Z)
    (he : tickets rm Y c = tickets rm Y c') :
    rates F (rotation c) = rates F (rotation c') := by
  have hl := match_all hc
  have hl' := match_all hd
  obtain ⟨h₁,h₂,he₁⟩ := mem_comparisons.mp hc
  obtain ⟨h₃,h₄,he₂⟩ := mem_comparisons.mp hd
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  funext p
  apply (step_iff (comparison_in rm hl) (comparison_in rm hl')
    (nz_of_unit (Motion.unit hl)) (nz_of_unit (Motion.unit hl'))).mp
  rw [by_rotation rm hl,by_rotation rm hl']
  rcases le_or_gt (log (primeSize p)) Y with hp|hp
  · rw [low_match (chosen_iff.mp h₁).1 (chosen_iff.mp h₃).1 ha hp,
      low_match (chosen_iff.mp h₂).1 (chosen_iff.mp h₄).1 hb hp]
  rw [high_match sc hr ht h₁ h₂ he₁ hp,high_match sc hr ht h₃ h₄ he₂ hp,
    sub_self,sub_self]

def ratioCost (F : StableField) (H X Z : ℝ) :=
  (exp (Z + bonus F.K Z) * exp (2*H))^2 *
    ((2*(X+2+3)+1)^F.degree * (2*exp 1+1)^F.degree)

theorem ratio_list (sc : Scale P H X Y Z) (hr : Nonreal F)
    (ht : Half F (swaps F (L P.card) Y) S₀) :
    (((matched rm S₀ X Y Z).image rotation).card:ℝ) ≤ ratioCost F H X Z := by
  have hx : 0 ≤ X + 2 := by nlinarith [sc.enough]
  refine image_by rotation (ticket_count sc.zpos.le) (by positivity) ?_
  intro B hb he
  have hf : ∀ u ∈ B.image rotation, ∀ σ, |logs F u σ - 0| ≤ X+2 := by
    intro u hu σ
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
    obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp (hb hc)
    rw [sub_zero]
    exact log_rot (chosen_iff.mp h₁).1 (chosen_iff.mp h₂).1 σ
  refine count_by (fun x h => mem_image_of_mem (flags F) h)
    (flags_card hx hf) (by positivity) ?_
  intro A ha he'
  refine order_flag_size ?_ ?_ he'
  · intro x h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp (ha h)
    exact ⟨comparison_in rm (match_all (hb hc)),nz_of_unit (Motion.unit (match_all (hb hc)))⟩
  intro x h y h'
  obtain ⟨c,hc,rfl⟩ := mem_image.mp (ha h)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp (ha h')
  exact same_rates sc hr ht (hb hc) (hb hd) (he _ hc _ hd)


end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
