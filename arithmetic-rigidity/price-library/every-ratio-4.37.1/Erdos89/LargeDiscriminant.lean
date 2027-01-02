module

-- Modified by Alon Amit’s PriceC48 campaign for fixed distance coefficients (2027-01-01).
-- Modified again in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.NormCost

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

theorem one_height (sh : Scene P F b X) (hs : S ⊆ Motion.all P)
    (hc : c ∈ Motion.all P) (hr : ∀ d ∈ S, rotation d = rotation c)
    (hh : ¬ Limited F (rotation c) (exp (2*X))) (hx : 10 ≤ exp (2*X)) :
    (S.card:ℝ) ≤ exp (53 * exp (0.00001*X) - exp (2*X)/4) * (P.card:ℝ)^3 := by
  have hl : exp (exp (2*X)/4) ≤ (sh.chart.M sh.o:ℝ) := by
    refine le_trans (exp_le_exp.mpr ?_) sh.long
    exact (div_le_self (exp_pos _).le (by norm_num)).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) sh.xp))
  have ht : ∀ x ∈ sources S, rotation c * x + 0 ∈ P-P := by
    intro v hv
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    rw [← hr _ hd,add_zero,rot_vec (hs hd)]
    exact vec_mem' (mem_comparisons.mp (hs hd)).2.1
  have he := diff_overlap sh.small (chart_run sh.chart sh.o) (sources_sub hs) ht
    (rot_in sh hc) (nz_of_unit (Motion.unit hc)) hx hl hh
  refine (comparison_bound hs (fun d hd e h => (hr _ hd).trans (hr _ h).symm)).trans
    ((mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans ?_)
  rw [mul_assoc,← pow_succ']
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (by linarith only [sh.doubling])) (by positivity)

theorem SmallList.mono (h : SmallList X S) {S' : Finset Comparison} (hs : S' ⊆ S) :
    SmallList X S' := le_trans (Nat.cast_le.mpr (card_le_card (image_mono _ hs))) h

theorem height_discard :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (_sh : Scene P F b X)
      (S : Finset Comparison), S ⊆ Motion.all P → SmallList X S →
      (∀ c ∈ S, ¬ Limited F (rotation c) (exp (2*X))) →
        (S.card:ℝ) ≤ dust 1 X * (P.card:ℝ)^3 := by
  have hx : ∀ᶠ X : ℝ in atTop, 10 ≤ exp (2*X) := by with_reducible bounded_rate
  have ht : ∀ᶠ X : ℝ in atTop,
      4 * (exp (1.1*X) + 53 * exp (0.00001*X) + exp (1*X)) ≤ exp (2*X) := by
    with_reducible bounded_rate
  filter_upwards [ht,hx] with X hh hx P F b sh S hs hn hc
  have hm : big 1.1 X * exp (53*exp (0.00001*X)-exp (2*X)/4) ≤ dust 1 X := by
    unfold big dust; rw [← exp_add,exp_le_exp]; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
  rw [mul_assoc]
  refine count_by (fun _ h => mem_image_of_mem rotation h) hn (by positivity) ?_
  intro V hv hr
  rcases V.eq_empty_or_nonempty with h|⟨c,hc'⟩
  · rw [h,card_empty,Nat.cast_zero]; positivity
  exact one_height sh (hv.trans hs) (hs (hv hc')) (fun _ h => hr _ h c hc') (hc _ (hv hc')) hx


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

theorem by_colors [DecidableEq α] (col : Segment → α)
    (hm : ((E.image col).card:ℝ) ≤ distinctDistances P * exp (0.04*X))
    (hc : ((comparisons E col \ S).card:ℝ) ≤ ω * exp (0.22*X) * (P.card:ℝ)^3)
    (_hw : 0 ≤ ω) : Bounds.Control P S E ω X := by
  intro A ha
  have hh := comparisons_cs (S := A) (f := col) (fun _ h => mem_image_of_mem col (ha h))
  have hr := Nat.cast_le (α := ℝ) |>.mpr hh
  rw [Nat.cast_mul,Nat.cast_pow] at hr
  refine hr.trans ?_
  · refine mul_le_mul hm ?_ (Nat.cast_nonneg _) (by positivity)
    have hs : comparisons A col \ S ⊆ comparisons E col \ S :=
      sdiff_subset_sdiff (comparisons_mono ha col) Subset.rfl
    have ht : comparisons A col ∩ S ⊆ S ∩ A ×ˢ A := by
      intro c h
      obtain ⟨h₁,h₂⟩ := mem_inter.mp h
      obtain ⟨hl,hr,_⟩ := mem_comparisons.mp h₁
      exact mem_inter.mpr ⟨h₂,mem_product.mpr ⟨hl,hr⟩⟩
    rw [← card_sdiff_add_card_inter (comparisons A col) S,Nat.cast_add,add_comm]
    exact add_le_add (Nat.cast_le.mpr (card_le_card ht))
      ((Nat.cast_le.mpr (card_le_card hs)).trans hc)

structure Choices (P : Finset ℂ) (D E : Finset Segment) (b X ω : ℝ) : Prop where
  pos : exp (-b*X) ≤ ω
  passing : exp (0.4*X) ≤ ω * √(L P.card)
  pairs : D ⊆ P ×ˢ P
  retain : E ⊆ D
  basic : Bounds.coarse P D ω 2 X
  soft : Bounds.fine P D ω X
  kept : ω * (1/5) * (P.card:ℝ)^2 ≤ E.card
  strong : exp (0.41*X) ≤ ω * √(L P.card)

structure Coding [DecidableEq α] (sh : Scene P F b X) (E : Finset Segment)
    (ω : ℝ) (col : Segment → α) (S : Finset Comparison) : Prop where
  count : ((E.image col).card:ℝ) ≤ distinctDistances P * exp (0.04*X)
  valid : ∀ c ∈ S, Checked sh c
  few : SmallList X S
  loss : ((comparisons E col \ S).card:ℝ) ≤ ω * exp (0.2*X) * (P.card:ℝ)^3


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

theorem dust_linear (ha : 0 < a) (b : ℝ) :
    ∀ᶠ X in atTop, dust a X ≤ exp (-b*X) := by
  have hh : ∀ᶠ X : ℝ in atTop, b*X ≤ exp (a*X) := by with_reducible bounded_rate; assumption
  filter_upwards [hh] with X hx
  exact exp_le_exp.mpr (by linarith)

theorem Scene.nbig :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (_ : Scene P F b X),
      big 9 X < (P.card:ℝ) := by
  have hh : ∀ᶠ X in atTop, 2*big 9 X + 1 ≤ big 10 X := by tower_bound
  filter_upwards [hh] with X hx P F b sh
  have ht : big 10 X ≤ big b X := exp_le_exp.mpr
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [sh.large]) sh.xp))
  linarith only [hx,ht,sh.total]

theorem color_box (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (D E : Finset Segment) (ω : ℝ), Choices P D E b X ω →
      ∀ (α : Type) (_ : DecidableEq α) (col : Segment → α) (S : Finset Comparison),
      Coding sh E ω col S → Bounds.Yields P F X (1/20) := by
  have hh : ∀ᶠ X : ℝ in atTop, exp (0.2*X) + 1 ≤ exp (0.22*X) := by
    with_reducible bounded_rate
  filter_upwards [Bounds.first (C := 2) (c₀ := 1/5) (by norm_num) (by norm_num),
    initial_information,height_discard,Scene.nbig,dust_linear (a := 1) (by norm_num) b,hh]
    with X hf hi ht hn hd hx P F sh D E ω he α i col S hc
  let S' := S.filter fun c => Limited F (rotation c) (exp (2*X))
  have hp : 0 < ω := lt_of_lt_of_le (exp_pos _) he.pos
  have hl : ((S \ S').card:ℝ) ≤ dust 1 X * (P.card:ℝ)^3 := by
    refine ht _ _ _ sh _ (fun _ h => (hc.valid _ (mem_sdiff.mp h).1).pair)
      (hc.few.mono sdiff_subset) ?_
    intro c h hx
    exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,hx⟩)
  have ha : ((comparisons E col \ S').card:ℝ) ≤ ω * exp (0.22*X) * (P.card:ℝ)^3 := by
    have hs : comparisons E col \ S' ⊆ (comparisons E col \ S) ∪ (S \ S') := by
      intro c h
      obtain ⟨hu,hv⟩ := mem_sdiff.mp h
      by_cases hy : c ∈ S
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hy,hv⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hu,hy⟩)
    refine le_trans (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le ..))) ?_
    rw [Nat.cast_add]
    refine le_trans (add_le_add hc.loss hl) ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_left hx hp.le)) (by positivity)
    rw [mul_add,mul_one]
    exact add_le_add le_rfl (hd.trans he.pos)
  have ho := hi P F b sh S' (fun _ h => hc.valid _ (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)
  have hC : Bounds.Data P F X ω 2 D E S' :=
    ⟨sh.card,Bounds.dist_budget sh.few sh.card hp.le he.strong,hn P F b sh,⟨_,exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by norm_num) sh.xp),⟨sh.toLayout⟩⟩,hp,he.passing,
      he.pairs,he.retain,he.basic,he.soft,ho,by_colors col hc.count ha hp.le⟩
  convert hf P F ω D E S' hC he.kept using 1
  norm_num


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

theorem trivial_pass (P : Finset ℂ) (D : Finset Segment) (hh : 1 ≤ ω*C)
    (he : 0 ≤ ε) (hw : 0 ≤ ω) : Passing.Upper P D ω C ε := by
  intro A _ B _
  have ht : Passing.hits D (A ×ˢ B) ≤ ((A ×ˢ B).card:ℝ) := Nat.cast_le.mpr
    (card_le_card inter_subset_right)
  rw [card_product,Nat.cast_mul] at ht
  refine le_trans ht ?_
  rw [mul_add,← mul_assoc,← mul_assoc]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) hh)
      (Nat.cast_nonneg _)) (by positivity)

theorem Scene.sqrt_size (sh : Scene P F b X) : √(L P.card) = exp ((b/2)*X) := by
  rw [sh.log_size]
  have hh : exp (b*X) = (exp (b/2*X))^2 := by rw [sq,← exp_add]; ring_nf
  rw [hh,sqrt_sq (exp_pos _).le]

theorem Scene.full (sh : Scene P F b X) (hs : E ⊆ P.offDiag)
    (he : (1:ℝ) * (1/5) * (P.card:ℝ)^2 ≤ E.card) :
    Choices P (P ×ˢ P) E b X 1 := by
  have hb : 0 < b := by linarith [sh.large]
  have hx := sh.xp
  refine ⟨exp_le_one_iff.mpr ?_,?_,Subset.rfl,hs.trans product_off,?_,?_,he,?_⟩
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) hx
  · rw [one_mul,sh.sqrt_size]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [sh.large]) hx)
  · exact trivial_pass P _ (by norm_num) (mul_self_nonneg _) zero_le_one
  · exact trivial_pass P _ (by rw [one_mul]; exact big_one' ..) (exp_pos _).le zero_le_one
  rw [one_mul,sh.sqrt_size]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [sh.large]) hx)

theorem small_constant (ha : 0 < a) (hc : 0 < C) :
    ∀ᶠ X : ℝ in atTop, exp (-a*X) ≤ C := by
  have hh : ∀ᶠ X : ℝ in atTop, C⁻¹ ≤ exp (a*X) := by
    filter_upwards [eventually_ge_atTop (C⁻¹/a)] with X h
    exact ((div_le_iff₀' ha).mp h).trans (le_trans (le_add_of_nonneg_right zero_le_one)
      (add_one_le_exp _))
  filter_upwards [hh] with X h
  rw [neg_mul,exp_neg]
  exact (inv_le_comm₀ (exp_pos _) hc).mpr h

theorem unsound_cost (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (D : Finset Segment), D ⊆ P.offDiag → (∀ s ∈ D, ¬ Sound sh s) →
        (D.card:ℝ) ≤ (1/5) * (P.card:ℝ)^2 := by
  filter_upwards [safe_discard b, high_cost b, dust_linear (a := 0.007) (by norm_num) 0.003,
    small_constant (a := 0.003) (C := 1/10) (by norm_num) (by norm_num)]
    with X hs hh hx he P F sh D hd ht
  have hm : dust 0.007 X + exp (-0.003*X) ≤ 1/5 := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  rw [add_mul]
  refine either_count (fun s => ¬ Safe sh s)
    (fun s => expLen X < (markedAt F (channels sh) s).card)
    (fun _ h => hs _ _ sh _ (h.trans hd)) (fun _ h => hh _ _ sh _ (h.trans (hd.trans product_off))) ?_
  intro s h
  by_contra! hr
  exact ht s h ⟨hr.1,hr.2⟩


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

def ordinary (sh : Scene P F b X) := P.offDiag.filter (Sound sh)

theorem many_ordinary (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X),
      Choices P (P ×ˢ P) (ordinary sh) b X 1 := by
  filter_upwards [unsound_cost b] with X h P F sh
  have hs : ordinary sh ⊆ P.offDiag := filter_subset ..
  have hl := h P F sh _ (sdiff_subset (s := P.offDiag) (t := ordinary sh))
    (fun _ hd ht => (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨(mem_sdiff.mp hd).1,ht⟩))
  refine sh.full hs ?_
  have ht : 2 ≤ (P.card:ℝ) := by exact_mod_cast sh.card
  have h₀ := Nat.mul_le_mul_left P.card (show 1 ≤ P.card by linarith [sh.card])
  rw [Nat.mul_one] at h₀
  have he := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [offDiag_card,Nat.cast_sub h₀,Nat.cast_add,Nat.cast_mul] at he
  nlinarith only [ht,hl,he]

def light (sh : Scene P F b X) :=
  (comparisons (ordinary sh) lengthOf).filter fun c =>
    Heavy sh c ∧ price (negative sh (rotation c)) ≤ exp X

theorem ordinary_checked (h : c ∈ comparisons (ordinary s₀) lengthOf) :
    Checked s₀ c ∧ Sound s₀ c.1 := by
  obtain ⟨hl,hr,he⟩ := mem_comparisons.mp h
  have ha := (mem_filter.mp hl).2
  have hb := (mem_filter.mp hr).2
  exact ⟨⟨mem_comparisons.mpr ⟨ha.safe.off,hb.safe.off,he⟩,ha.safe.clean,hb.safe.clean⟩,ha⟩

theorem plain_loss (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X),
      exp (0.8*X) ≤ delta F.K →
        ((comparisons (ordinary sh) lengthOf \ light sh).card:ℝ) ≤
          1 * exp (0.2*X) * (P.card:ℝ)^3 := by
  obtain ⟨C,hc,hC⟩ := sparse_count
  have hh : ∀ᶠ X : ℝ in atTop, exp (0.10*X)+1 ≤ exp (0.2*X) := by with_reducible bounded_rate
  filter_upwards [short_band hC (zero_le_one.trans hc),costly_count b,hh] with X hb ht hx P F sh hd
  have hm : exp (0.10*X) + dust 0.3 X ≤ exp (0.2*X) := add_le_add le_rfl
    (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le)) |>.trans hx
  rw [one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
  rw [add_mul]
  refine either_count (fun c => mass P (ofPair c) ≤ big 0.09 X) (Costly sh)
    (fun V hv => hb _ _ (fun _ h => (ordinary_checked (mem_sdiff.mp (hv h)).1).1.pair))
    (fun V _ => ht P F sh hd V) ?_
  intro c h
  obtain ⟨hc',he⟩ := mem_sdiff.mp h
  obtain ⟨hs,hr⟩ := ordinary_checked hc'
  by_cases hh : mass P (ofPair c) ≤ big 0.09 X
  · exact .inl hh
  have hH : Heavy sh c := ⟨hs.pair,hr.safe,le_of_not_ge hh⟩
  exact .inr ⟨hs,hH,hr,le_of_not_ge fun hq => he (mem_filter.mpr ⟨hc',hH,hq⟩)⟩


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

theorem large_discriminant (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (_sh : Scene P F b X),
      exp (0.8*X) ≤ delta F.K → Bounds.Yields P F X (1/20) := by
  filter_upwards [color_box b,plain_loss b,many_ordinary b,outer_list] with
    X hc he ha hl P F sh hd
  refine hc P F sh _ _ _ (ha P F sh) ℝ inferInstance lengthOf (light sh)
    ⟨?_,?_,?_,he P F sh hd⟩
  · have h : (ordinary sh).image lengthOf ⊆ distanceSet P := image_mono _ (filter_subset ..)
    exact (Nat.cast_le.mpr (card_le_card h)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (one_le_exp_iff.mpr (mul_nonneg (by norm_num) sh.xp)))
  · intro c h
    exact (ordinary_checked (mem_filter.mp h).1).1
  exact hl P F b sh _ (fun _ h => (ordinary_checked (mem_filter.mp h).1).1)
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)


end Initial

end Signal
end Erdos89.Rotation

end
