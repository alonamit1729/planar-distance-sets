module

public import Erdos89.InnerDegree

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

/-! The exceptional sets may be counted at a higher cutoff than the retained
    differences.  The resulting loss in density is at most linear in the
    ratio of the two cutoffs. -/

theorem upper_square (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (hd : E ⊆ pass F S₀ P) (ho : E ⊆ P.offDiag)
    (hw : 2*passingRate S₀ ≤ w₁) (hr₁ : 0 < r₁) (he : r₁ ≤ exp (Y/3)) :
    Small.PairUpper P E w₁ r₁ := by
  have hp := omega_pos S₀
  have hw' : 0 ≤ w₁ := by linarith
  have hi : exp (-Y/3) * P.card ≤ (P.card:ℝ)/r₁ := by
    rw [neg_div,exp_neg,mul_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) hr₁ he
  have rect (U V : Finset ℂ) (hu : U ⊆ P) (hv : V ⊆ P) :
      ((kept F S₀ (U ×ˢ V)).card:ℝ) ≤
        w₁ * (U.card*V.card + P.card * (P.card/r₁)) := by
    refine (rm.rectangle hh hy hr hu hv).upper.trans ?_
    have hs : √(U.card:ℝ)*√(V.card:ℝ) ≤ P.card := by
      apply le_trans _ (Real.mul_self_sqrt (Nat.cast_nonneg P.card)).le
      gcongr
    apply le_trans _ (mul_le_mul_of_nonneg_right hw (by positivity))
    have hh' := mul_le_mul hi hs (by positivity) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hh' hp.le,
      show 0 ≤ passingRate S₀ * U.card * V.card by positivity,
      show 0 ≤ passingRate S₀ * P.card * (P.card/r₁) by positivity]
  refine ⟨hw',hr₁,ho,?_,?_⟩
  · intro U hu D hD hu'
    have hs : D ⊆ pass F S₀ U := fun _ hc =>
      mem_pass.mpr ⟨hu' hc,(mem_pass.mp (hd (hD hc))).2⟩
    apply (Nat.cast_le.mpr (card_le_card hs)).trans
    apply (rm.plain hh hy hr hu).upper.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)) (by positivity))
    have hb := mul_le_mul_of_nonneg_right hi (mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) U.card))
    linarith [show 0 ≤ passingRate S₀ * U.card^2 by positivity,
      show 0 ≤ passingRate S₀ * U.card * (P.card/r₁) by positivity]
  · intro U hu D hD hu'
    have hs : D ⊆ kept F S₀ (U ×ˢ P) ∪ kept F S₀ (P ×ˢ U) := by
      intro s hs
      obtain ⟨ht,hp⟩ := mem_pass.mp (hd (hD hs))
      rcases hu' _ hs with h | h
      · exact mem_union_left _ (mem_kept.mpr ⟨mem_product.mpr ⟨h,(mem_product.mp ht).2⟩,hp⟩)
      · exact mem_union_right _ (mem_kept.mpr ⟨mem_product.mpr ⟨(mem_product.mp ht).1,h⟩,hp⟩)
    apply (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))).trans
    rw [Nat.cast_add]
    linarith [rect U P hu (Subset.refl _),rect P U (Subset.refl _) hu]

theorem lift_cutoff (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (hd : E ⊆ pass F S₀ P) (ho : E ⊆ P.offDiag)
    (hz : 1 ≤ Z) (hr₁ : 0 < r₁) (he : r₁ ≤ exp (Z*Y/3)) :
    Small.PairUpper P E (2*exp 13*Z*passingRate S₀) r₁ := by
  have hy' : 0 < Y := by linarith [hy.lower rm.min]
  have hl := le_mul_of_one_le_left hy'.le hz
  refine upper_square rm hh (hy.mono hl) (above_range hr _)
    (hd.trans (kept_mono (filter_subset _ _) (Subset.refl _))) ho ?_ hr₁ he
  have hb := raise_bound (rm.interval hy hr) hl
  rw [mul_div_cancel_right₀ _ hy'.ne'] at hb
  linarith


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

theorem determined_card {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {U : Finset α} {f : α → β} {g : α → γ}
    (h : ∀ x ∈ U, ∀ y ∈ U, f x = f y → g x = g y)
    (hn : ((U.image f).card:ℝ) ≤ N) : ((U.image g).card:ℝ) ≤ N := by
  rw [← mul_one N]
  refine image_by g hn zero_le_one fun B hb hh => ?_
  apply Nat.cast_le_one.mpr
  refine card_le_one.mpr ?_
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  exact h _ (hb hx) _ (hb hy) (hh _ hx _ hy)

def points (rm : Room P F H) : Realization P F :=
  ⟨1,0,one_ne_zero,fun x hx => by simpa only [one_mul,add_zero] using rm.field hx⟩

def reader (rm : Room P F H) := Axis.original (points rm) false

theorem reader_eq (rm : Room P F H) (hs : s ∈ P ×ˢ P) :
    (reader rm).delta s = pick F (vec s) := by
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  have he : ((reader rm).delta s : ℂ) = vec s := by
    simpa [reader,Axis.original,points,Spin.twist,vec,Axis.delta] using
      (reader rm).sub _ hy _ hx
  rw [← he,pick_coe]

theorem reader_rate (rm : Room P F H) (hs : s ∈ P ×ˢ P) (p : Place F.K) :
    FinitePlace.val p ((reader rm).delta s) = rates F (vec s) p := by
  rw [reader_eq rm hs]; rfl

theorem order_bounds (hs : Good rm X Y Z s) (hp : log (primeSize p₀) ≤ Y) :
    -(4*H^2) ≤ (step F (vec s) p₀:ℝ) ∧ (step F (vec s) p₀:ℝ) ≤ 2*Z := by
  have hi := (ord_log_le (low rm Y s) p₀).trans hs.small
  rw [low,part_ord,if_pos hp] at hi
  have hu : (ord p₀ (principal (rm.integer s)):ℝ) ≤ 2*Z := by
    linarith [mul_le_mul_of_nonneg_left (log_prime p₀)
      (Nat.cast_nonneg (α:=ℝ) (ord p₀ (principal (rm.integer s))))]
  have he := congrArg (fun z : ℤ => (z:ℝ)) (step_int rm hs.mem hs.ne p₀)
  push_cast at he
  have hw := (whole_const F (rm.common s)).mono (rm.common_le hs.mem)
  have hn : (rm.common s:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (rm.common_pos hs.mem).ne'
  have h₀ : (0:ℝ) ≤ step F (rm.common s) p₀ := by
    exact_mod_cast step_ge (whole_in hw) hn p₀
  have hl := step_upper hw hn p₀
  rw [log_exp] at hl
  have hd := mul_le_mul_of_nonneg_right rm.dim rm.lower.le
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (ord p₀ (principal (rm.integer s)))]

theorem integer_count {α : Type*} {U : Finset α} {f : α → ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x ∈ U, -a ≤ (f x:ℝ) ∧ (f x:ℝ) ≤ b) :
    ((U.image f).card:ℝ) ≤ a+b+1 := by
  have hs : U.image f ⊆ Icc (-⌊a⌋) ⌊b⌋ := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [mem_Icc,neg_le,Int.le_floor,Int.cast_neg,Int.le_floor]
    exact ⟨neg_le.mp (h x hx).1,(h x hx).2⟩
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by
    linarith [Int.floor_nonneg.mpr ha,Int.floor_nonneg.mpr hb])]
  push_cast
  linarith [Int.floor_le a,Int.floor_le b]

theorem reader_count (hd : ∀ s ∈ D, Good rm X Y Z s) (hz : 0 ≤ Z)
    (hp : log (primeSize p₀) ≤ Y) :
    ((D.image (fun s => FinitePlace.val p₀ ((reader rm).delta s))).card:ℝ) ≤
      4*H^2+2*Z+1 := by
  refine determined_card ?_ (integer_count (f:=fun s => step F (vec s) p₀)
    (by positivity) (by positivity) (fun _ hs => order_bounds (hd _ hs) hp))
  intro s hs s' hs' he
  have h := hd _ hs
  have h' := hd _ hs'
  rw [reader_rate rm h.mem,reader_rate rm h'.mem]
  exact (step_iff (vec_in rm h.mem) (vec_in rm h'.mem) h.ne h'.ne).mp he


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

abbrev clean (ctx : Conditions P F θ) (S₀ : Finset (Place F.K)) :=
  chosen ctx.room S₀ (exp (10*θ)) (exp (100*θ)) (exp (111*θ))

abbrev listAt (rm : Room P F H) (I : Finset (Place F.K)) :=
  Erdos89.Classes.valuations (reader rm) id I

abbrev floorPrimes (F : StableField) (θ : ℝ) := Terminal.below F.K (exp (100*θ))

theorem clean_off (ctx : Conditions P F θ) (S₀ : Finset (Place F.K)) :
    clean ctx S₀ ⊆ P.offDiag := fun _ h => (chosen_iff.mp h).1.off

theorem clean_pass (ctx : Conditions P F θ) (S₀ : Finset (Place F.K)) :
    clean ctx S₀ ⊆ pass F S₀ P := filter_subset _ _

theorem read_limit :
    ∀ᶠ θ : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (ctx : Conditions P F θ)
      (S₀ : Finset (Place F.K)) (p : Place F.K), p ∈ floorPrimes F θ →
      (((clean ctx S₀).image (fun s => FinitePlace.val p ((reader ctx.room).delta s))).card:ℝ) ≤
        exp (120*θ) := by
  have hl : ∀ᶠ θ : ℝ in atTop, 4*exp (3*θ)^2+2*exp (111*θ)+1 ≤ exp (120*θ) := by rate_bound
  filter_upwards [hl] with θ h P F ctx S₀ p hp
  exact (reader_count (rm:=ctx.room) (fun _ hs => (chosen_iff.mp hs).1)
    (exp_pos _).le (below_iff.mp hp)).trans h

theorem stretch : Tendsto (fun t : ℝ => 100000000*t) atTop atTop :=
  tendsto_id.const_mul_atTop (by norm_num)

theorem few_primes (ctx : Conditions P F θ)
    (hi : ∀ p ∈ Aₛ, (prime p:ℝ) ≤ exp a) :
    (Aₛ.card:ℝ) ≤ (exp a + 1) * θ^3 :=
  (Small.small_size (Levels.multiplicity Aₛ) (by positivity) hi (exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left ctx.deg (by positivity))

theorem pattern_upper (hb : 0 < b) (a : ℝ) :
    ∀ᶠ t : ℝ in atTop,
      Small.patternLimit (exp (a*t)) (exp (b/5*t)) (exp (120*t)) ≤ big b t := by
  have he : ∀ᶠ t : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ exp (b/5*t) →
      ((n:ℝ)+1) * exp (a*t)^n * exp (120*t)^n ≤ big b t := by
    apply uniform_nat (by positivity)
    intro f hf
    tower_bound
  filter_upwards [he] with t ht
  simpa only [Small.patternLimit,Nat.cast_add,Nat.cast_one] using ht _ (Nat.floor_le (exp_pos _).le)

theorem dim (ctx : Conditions P F θ) (ht : 0 ≤ θ) :
    (Module.finrank ℚ F.K:ℝ) ≤ 100*(100000000*θ)^3 :=
  ctx.deg.trans (by linarith [show 0 ≤ θ^3 by positivity])

theorem initial_upper (sc : Scale P (exp (3*θ)) (exp (10*θ)) (exp (100*θ)) (exp (111*θ)))
    (ctx : Conditions P F θ) (hh : Half F (Main P F θ) S₀) :
    Small.PairUpper P (clean ctx S₀) (2*passingRate S₀) (exp (exp (100*θ)/3)) :=
  upper_square ctx.room sc.ample sc.high (half_range (swap_range _ _ _) hh)
    (clean_pass ..) (clean_off ..) le_rfl (exp_pos _) le_rfl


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

/-- Small rational primes. The list works simultaneously for all lengths. -/
theorem small_list (ha : 1 ≤ a) (hb : 0 < b) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}
      (ctx : Conditions P F t) {S₀ : Finset (Place F.K)}, Half F (Main P F t) S₀ →
      ∀ Aₛ ⊆ floorPrimes F t, (∀ p ∈ Aₛ, (prime p:ℝ) ≤ exp (a*(100000000*t))) →
      ∃ D ⊆ clean ctx S₀, (((clean ctx S₀) \ D).card:ℝ) ≤ exp (-d*t)*passingRate S₀*P.card^2 ∧
        ((D.image (listAt ctx.room Aₛ)).card:ℝ) ≤ big b t := by
  obtain ⟨C,hc,hC⟩ := sparse_count
  obtain ⟨η,t₀,l,n,hex⟩ := exponents ha (show 0 < b/1000000000 by positivity)
  let d := η*1000000
  have he := hex.saving
  have hl : ∀ᶠ t : ℝ in atTop,
      (exp ((a*100000000)*t)+1)*t^3 ≤ exp ((a*100000000+1)*t) := by
    rate_bound
  have hr : ∀ᶠ t : ℝ in atTop, 3*((n:ℝ)*a+η)*(100000000*t) ≤ exp (100*t) := by
    rate_bound
  have hw : ∀ᶠ t : ℝ in atTop, 2*exp ((-η/2*100000000)*t) ≤ exp (-d*t) := by
    unfold d
    rate_bound
  refine ⟨d,by unfold d; positivity,?_⟩
  filter_upwards [hl,hr,hw,pattern_upper hb (a*100000000+1),read_limit,scale_event,
    stretch.eventually (hex.orders (by norm_num : (0:ℝ) < 0.000001)),Weighted.box_region hC hc,
    eventually_ge_atTop (0:ℝ)] with t hl hr hw hpat hread hscale horder hreg ht P F ctx S₀ hh Aₛ hs hi
  have hu := initial_upper (hscale P ctx.space) ctx hh
  have hr' : exp (((n:ℝ)*a+η)*(100000000*t)) ≤ exp (exp (100*t)/3) :=
    exp_le_exp.mpr (by linarith)
  have ho := horder (hreg ctx) (points ctx.room) (dim ctx ht) hu hu.weight hr' Aₛ hi (reader ctx.room)
  rw [show 2*(b/1000000000)*(100000000*t) = b/5*t by ring] at ho
  have hA : (Aₛ.card:ℝ) ≤ exp ((a*100000000+1)*t) := by
    rw [mul_assoc a] at hl
    exact (few_primes ctx hi).trans hl
  obtain ⟨D,hD,hcost,hlist⟩ := ho.patterns
    (one_le_exp_iff.mpr (by positivity : 0 ≤ 120*t))
    (one_le_exp_iff.mpr (by have : 0 ≤ a := (by linarith); positivity)) hA
    (D:=clean ctx S₀) (fun i h => hread ctx _ i (hs h))
  rw [inter_eq_right.mpr hD] at hlist
  refine ⟨D,hD,hcost.trans ?_,hlist.trans hpat⟩
  rw [mul_assoc (-η/2)] at hw
  linarith [mul_le_mul_of_nonneg_right hw
    (show 0 ≤ passingRate S₀*P.card^2 by have := omega_pos S₀; positivity)]


end Orders

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
