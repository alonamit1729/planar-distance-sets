module

public import Erdos89.GridThick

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

namespace Obstruction
open Erdos89.Scale Weighted
variable {q : ℝ}

variable {R R' : Finset Comparison}

structure Batch (P : Finset ℂ) (q : ℝ) (R : Finset Comparison) : Prop where
  all_mem : R ⊆ all P
  mid : ∀ z ∈ R, Middle P (middle q) (ofPair z)
  large : allowance P q < R.card
  light : ∀ a, ((R.filter (fun z => left z = a)).card:ℝ) ≤ exp (850*q)*P.card*L P.card

theorem trim_batch (hr : Large n q C) (hC : SparseCount C) (ctx : Conditions P F θ)
    (hR : R ⊆ all P) (hm : ∀ z ∈ R, Middle P (middle q) (ofPair z))
    (hb : 2*allowance P q < R.card) : ∃ U ⊆ R, Batch P q U := by
  let U := R.filter (fun z => left z ∉ thick P q R)
  have hu : U ⊆ R := filter_subset ..
  refine ⟨U,hu,hu.trans hR,fun _ hz => hm _ (hu hz),?_,?_⟩
  · have hh := thick_count hr hC ctx hR hm
    have ht := congrArg (Nat.cast (R:=ℝ))
      (card_filter_add_card_filter_not (s:=R) (fun z => left z ∈ thick P q R))
    rw [Nat.cast_add] at ht
    unfold U
    linarith
  intro a
  by_cases h : ∃ z ∈ U, left z = a
  · obtain ⟨z,hz,rfl⟩ := h
    have hl := (mem_matchesOf.mp (left_mem (hR (hu hz)))).1
    refine (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu))).trans (le_of_not_gt ?_)
    exact fun he => (mem_filter.mp hz).2 (mem_filter.mpr ⟨hl,he⟩)
  push Not at h
  rw [filter_false_of_mem h,card_empty,Nat.cast_zero]
  have := ctx.Lpos
  positivity

theorem collect (hC : SparseCount C) :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {n : ℕ} {q : ℝ},
      Conditions P F t → Calibrated n t q C →
      ∃ R ⊆ all P, (∀ c ∈ R, Middle P (middle q) (ofPair c)) ∧
        (∀ c ∈ R, ¬Close F (exp (3*t)) (exp (10*t)) P c.1) ∧
        6 * allowance P q < R.card := by
  filter_upwards [all_energy,short_allowance,abundant] with t he hs ha P F n q ctx H
  obtain ⟨T,hT,hm,h₁⟩ := Local.retain (F:=all P) (fun c => Middle P (middle q) (ofPair c))
    (d:=allowance P q) fun _ h h' =>
      (hC.outside H.const.nonneg H.middle_ge h h').trans (middle_allowance ctx H)
  have hl := (ha ctx).scale
  have hp : 0 < P.card := lt_of_lt_of_le (by decide) ctx.many
  have hx : exp (10*t) ≤ L P.card := by linarith [hl.small,hl.width,ctx.Lpos,exp_pos (100*t)]
  obtain ⟨R,hR,hr,h₂⟩ := Local.retain (F:=T) (fun c => ¬Close F (exp (3*t)) (exp (10*t)) P c.1)
    (d:=allowance P q) fun _ h h' =>
      (close_pairs hC H.const.nonneg ctx.room hp hx (by linarith [hl.enough,sq_nonneg (exp (3*t))])
        (h.trans hT) (fun c hc => not_not.mp (h' c hc))).trans (hs ctx H)
  exact ⟨R,hR.trans hT,fun _ h => hm _ (hR h),hr,
    by linarith only [he ctx H,h₁,h₂,allowance_pos ctx q]⟩


end Obstruction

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
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {st' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : Conditions P F θ}

namespace Obstruction
open Erdos89.Scale Weighted
variable {q : ℝ}

variable {R R' : Finset Comparison}

open Law

namespace Batch

open Erdos89.Scale.Sample

variable (st : Batch P q R)

include st in
theorem nonempty : R.Nonempty := by
  have hl : 0 ≤ L P.card := by
    by_cases h : P.card = 0
    · simp [L,h]
    exact (L_pos (by omega : 1 ≤ P.card)).le
  have hh : 0 ≤ allowance P q := by unfold allowance Tilted.base; positivity
  exact card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (hh.trans_lt st.large))

def law := Law.uniform R st.nonempty

include st in
theorem left_mem (hz : c ∈ R) : left c ∈ P ×ˢ P :=
  (mem_matchesOf.mp (Motion.left_mem (st.all_mem hz))).1

include st in
theorem full (ctx : Conditions P F θ) :
    3 * log P.card + W P.card - 100*q ≤ log R.card := by
  apply le_trans _ (Real.log_le_log (allowance_pos ctx q) st.large.le)
  have hp := ctx.npos
  have hl := ctx.Lpos
  rw [allowance,Tilted.base,Real.log_mul (by positivity) (exp_pos _).ne',
    Real.log_mul hl.ne' (by positivity),log_exp,Real.log_pow,W]
  push_cast; linarith

theorem pair (ctx : Conditions P F θ) (hr : Large n q C) :
    2 * log P.card - 1001*q ≤ st.law.ent left := by
  apply le_trans _ (from_fibers (r:=850*q+log P.card+W P.card) st.nonempty left ?_)
  · linarith [st.full ctx,hr.ge]
  intro a
  rw [exp_add,exp_add,exp_log ctx.npos,exp_W ctx.Lpos]
  exact adjust_filter (st.light a)

theorem dependence (ctx : Conditions P F θ) (hr : Large n q C) :
    st.law.info source target ≤ 1001*q := by
  have h₁ : st.law.ent source ≤ log P.card :=
    st.law.ent_upper fun _ hz => (mem_product.mp (st.left_mem hz)).1
  have h₂ : st.law.ent target ≤ log P.card :=
    st.law.ent_upper fun _ hz => (mem_product.mp (st.left_mem hz)).2
  have h₃ : 2 * log P.card - 1001*q ≤ st.law.ent (joint source target) := st.pair ctx hr
  unfold Law.info
  linarith

variable {α : Type*}

theorem entropy_of_cells (ctx : Conditions P F θ) (hr : Large n q C) (X : ℂ → α) {d : ℝ}
    (hb : ∀ a, ((P.filter fun x => X x = a).card:ℝ) ≤ exp (-d) * P.card) :
    2*d - 1001*q ≤ st.law.ent (joint (X ∘ source) (X ∘ target)) := by
  let Y := joint (X ∘ source) (X ∘ target)
  have hn : 0 < (P.card:ℝ) := ctx.npos
  have he : ∀ j ∈ st.law.values Y,
      ((st.law.after left Y j).card:ℝ) ≤ exp (2*(-d+log P.card)) := by
    rintro ⟨a,b⟩ _
    have hs : st.law.after left Y (a,b) ⊆
        (P.filter fun x => X x = a) ×ˢ (P.filter fun x => X x = b) := by
      intro m hm
      obtain ⟨z,hz,hy,rfl⟩ := st.law.mem_after.mp hm
      have hh := mem_product.mp (st.left_mem hz)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hh.1,(Prod.mk.inj hy).1⟩,
        mem_filter.mpr ⟨hh.2,(Prod.mk.inj hy).2⟩⟩
    apply (Nat.cast_le.mpr (card_le_card hs)).trans
    rw [card_product,Nat.cast_mul,two_mul,exp_add,exp_add,exp_log hn]
    exact mul_le_mul (hb _) (hb _) (Nat.cast_nonneg _) (by positivity)
  have hh := (st.pair ctx hr).trans (st.law.ent_cost he)
  change _ ≤ st.law.ent Y
  linarith


end Batch

end Obstruction

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

theorem charge (h : Large n q C) (ctx : Conditions P F θ) {a : ℝ} (hc : 0 < C)
    (ha : 3*Real.log P.card+W P.card-100*q ≤ a) :
    loss P.card (binLimit q) C a ≤ 302*q := by
  have hn := ctx.npos
  have hl := ctx.Lpos
  have hb := h.binLimit_cap
  have he := h.const
  have hf : Motion.fee P.card (binLimit q) C ≤ exp (50*q+W P.card) := by
    rw [Motion.fee,exp_add,Weighted.exp_W hl]
    refine mul_le_mul_of_nonneg_right ?_ hl.le
    cap_bound
    rw [max_eq_left (by linarith [h.ge])]
    linarith [h.size]
  have hf' : 0 < Motion.fee P.card (binLimit q) C := by rw [Motion.fee]; positivity
  have hg : 16*C*P.card^3*L P.card ≤ exp (50*q+3*Real.log P.card+W P.card) := by
    rw [exp_add,Weighted.exp_W hl]
    refine mul_le_mul_of_nonneg_right ?_ hl.le
    have hb' : Cap P.card (Real.log P.card) := ⟨hn.le,(exp_log hn).symm.le⟩
    cap_bound
    linarith [h.size]
  have hg' : 0 < 16*C*P.card^3*L P.card := by positivity
  unfold loss
  linarith only [ha,log_le_log hf' hf,log_le_log hg' hg,log_exp (50*q+W P.card),
    log_exp (50*q+3*Real.log P.card+W P.card),h.ge]

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

omit [Fintype β] in
theorem Batch.impossible {L : ChartGrid K ι} {o : γ → ℕ}
    {f : ℂ → Pencil.Stream γ ι} {t : Motion → γ → K} {V : Comparison → β}
    (s : Batch P q R) (h : Large n q C) (hc : 0 < C)
    (ctx : Conditions P F θ) (hC : SparseCount C)
    (hg : GapAt K q) (hb : (100*q)^2 ≤ (Fintype.card γ:ℝ))
    (hp : Trial L h.widths o s.law f t V)
    (hN : Trial.Capacity h.widths s.law f (binLimit q))
    {α : Type} (J : Comparison → α)
    (hJ : ∀ x ∈ s.law.space, ∀ z ∈ s.law.space, J x = J z →
      ∀ i, ‖point (fine f x i - fine f z i)‖ ≤ exp (level q 30)+1)
    (hd : axesCount γ ι * level q 30 - 1 ≤ s.law.cond (fine f) (joint J V)) :
    False := by
  obtain ⟨B,hB,hg'⟩ := hg.get h
  have ht := hp.bound hg' hB hC hc h.middle_ge (le_trans (by decide : 1 ≤ 2) ctx.many)
    s.all_mem s.mid h.limit_middle hN J hJ hd
  rw [add_sub_cancel_right] at ht
  have hu := charge h ctx hc (a:=s.law.ent id)
    (by rw [Batch.law,Law.ent_uniform]; exact s.full ctx)
  have h₁ : 10000*q ≤ Fintype.card γ * (1/q) := by
    rw [← mul_div_assoc,le_div_iff₀ h.posq]
    linarith only [hb]
  linarith only [ht,hu,h₁,s.dependence ctx h,h.ge]

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

def flat (z : ℂ → γ → Coord ι) (x : ℂ) : γ × ι → ℝ := fun i => z x i.1 i.2

structure CellGrid (P : Finset ℂ) (q T : ℝ) (z : ℂ → γ → Coord ι) : Prop where
  many : (100*q)^2 ≤ (Fintype.card γ:ℝ)
  size : (Fintype.card ((γ × ι) ⊕ (γ × ι)):ℝ) ≤ level q 2
  lo : level q 400 ≤ T
  hi : T ≤ level q 2300
  diameter : ∀ x ∈ P, ∀ y ∈ P, ∀ i, |flat z x i - flat z y i| ≤ exp (T / level q 100)
  population : ∀ a, ((P.filter (fun x => Mesh.bin T 0 (flat z x) = a)).card:ℝ) ≤
    exp (2*(T/level q 60) - Fintype.card (γ × ι) * T) * P.card

namespace CellGrid
variable {T : ℝ} {z : ℂ → γ → Coord ι} (D : CellGrid P q T z)

include D in
theorem terminal_entropy (h : Large n q C) (ctx : Conditions P F θ) (s : Batch P q R) :
    Fintype.card ((γ × ι) ⊕ (γ × ι)) * T - 4*(T/level q 60) - 1001*q ≤
      s.law.ent (Mesh.bin T 0 ∘ joined (flat z)) := by
  let X := Mesh.bin T 0 ∘ flat z
  have hv := s.entropy_of_cells ctx h X
    (d:=Fintype.card (γ × ι) * T - 2*(T/level q 60))
    (fun a => by
      rw [neg_sub]
      exact adjust_filter (D.population a))
  refine le_trans ?_ (hv.trans (s.law.ent_mono ?_))
  · rw [Fintype.card_sum,Nat.cast_add]; linarith only
  intro x hx y hy he
  apply Prod.ext
  · ext1 i
    exact congrFun he (Sum.inl i)
  ext1 i
  exact congrFun he (Sum.inr i)

include D in
theorem endpoint_gap (s : Batch P q R)
    (x) (hx : x ∈ s.law.space) (y) (hy : y ∈ s.law.space) (i) :
    |joined (flat z) x i - joined (flat z) y i| ≤ exp (T/level q 100) := by
  have hx' := Finset.mem_product.mp (s.left_mem hx)
  have hy' := Finset.mem_product.mp (s.left_mem hy)
  cases i with
  | inl j => exact D.diameter _ hx'.1 _ hy'.1 j
  | inr j => exact D.diameter _ hx'.2 _ hy'.2 j

include D in
theorem room (h : Large n q C) {d : ℝ} (hd : d < T) :
    exp (d+level q 30) * exp (T/level q 100) ≤ exp (3*T) := by
  have ht := (level_pos ..).trans_le D.lo
  have h₁ := h.level_mono (show (30:ℝ) ≤ 400 by norm_num)
  have h₂ : T/level q 100 ≤ T := div_le_self ht.le
    (by linarith [h.tall (show (1:ℝ) ≤ 100 by norm_num)])
  rw [← exp_add,exp_le_exp]
  linarith [D.lo]

end CellGrid

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

def endsAt (z : ℂ → γ → Coord ι) (x y : Comparison) (i : γ) : Pencil.Block ι :=
  (z (Sample.source x) i - z (Sample.source y) i,z (Sample.target x) i - z (Sample.target y) i)

structure ExactChart (R : Finset Comparison) (L : ChartGrid K ι) (D : Widths)
    (z : ℂ → γ → Coord ι) (t : Motion → γ → K) : Prop where
  regular : ∀ x ∈ R, ∀ i, L.Regular D (t (ofPair x) i)
  graph : ∀ x ∈ R, ∀ y ∈ R, ofPair x = ofPair y → ∀ i,
    normal (t (ofPair x) i) (L.frame (endsAt z x y i)) = 0

theorem exact_rounded {L : ChartGrid K ι} {D : Widths} {u : K}
    (hr : L.Regular D u) {Z : Pencil.Block ι} (he : normal u (L.frame Z) = 0)
    {r : ℝ} {v : Tile ι} (hv : ‖point v - r • Z‖ ≤ 1) :
    ‖normal u (L.center v)‖ ≤ exp (5*D.k) := by
  have hh : ‖normal u (L.frame (r • Z))‖ ≤ 1 := by
    have hx : (L.frame Z).2 = u • (L.frame Z).1 := sub_eq_zero.mp he
    rw [map_smul]
    change ‖r • (L.frame Z).2 - u • (r • (L.frame Z).1)‖ ≤ 1
    rw [hx,smul_comm r u,sub_self,norm_zero]
    norm_num
  have hg : ‖L.frame (r • Z) - L.center v‖ ≤ 100 := by
    rw [ChartGrid.center,norm_sub_rev,← map_sub]
    exact (L.fup _).trans (by linarith)
  apply (norm_le_insert (normal u (L.frame (r • Z))) _).trans
  rw [← map_sub]
  apply le_trans (add_le_add hh ((normal_bound _ _).trans
    (mul_le_mul (add_le_add_right hr.norm _) hg (norm_nonneg _)
      (by unfold Widths.L; positivity))))
  unfold Widths.L
  cap_bound
  simp only [max_eq_right D.kp.le]
  rw [max_eq_right (by linarith [D.kp])]
  linarith [D.big]

theorem ExactChart.trial {z : ℂ → γ → Coord ι} {t : Motion → γ → K}
    {L : ChartGrid K ι} {o : γ → ℕ}
    (h : Large n q C) (s : Batch P q R) (ho : Function.Injective o)
    (hg : ExactChart R L h.widths z t) (d b : ℝ) :
    Trial L h.widths o s.law (tags (Equiv.refl _) (flat z) d b) t (slopeCode q t) := by
  refine ⟨ho,hg.regular,fun _ _ _ _ hc => code_approx h hc,?_⟩
  intro x hx y hy he i _
  exact exact_rounded (r:=exp d) (hg.regular x hx i) (hg.graph x hx y hy he i)
    (pair_round (Equiv.refl _) (flat z) d b x y i)

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

theorem CellGrid.exclude [Nonempty ι] {T : ℝ} {z : ℂ → γ → Coord ι}
    (D : CellGrid P q T z) (h : Large n q C) (ctx : Conditions P F θ)
    (hC : SparseCount C) (hc : 0 < C) (g : GapAt K q)
    (s : Batch P q R) {t : Motion → γ → K} {L : ChartGrid K ι}
    (hg : ExactChart R L h.widths z t) : False := by
  let e := Equiv.refl (γ × ι)
  have he : axesCount γ ι = Fintype.card ((γ × ι) ⊕ (γ × ι)) := by
    rw [axesCount,Fintype.card_sum,Fintype.card_prod]; ring
  have hn : (Fintype.card γ : ℝ) ≤ level q 2 := by
    apply le_trans _ D.size
    rw [← he,axesCount]
    exact_mod_cast Nat.le_mul_of_pos_right _ (by have := Fintype.card_pos (α:=ι); omega)
  have hv := code_entropy h hn (p:=s.law) (t:=t) (fun x hx i => (hg.regular x hx i).norm)
  obtain ⟨d,a,b,_,hd,_,_,_,_,_,hk⟩ :=
    Mesh.choose_step h D.lo D.size (D.endpoint_gap s) hv (D.terminal_entropy h ctx s)
  let w := level q 30
  let f := tags e (flat z) (d+w) b
  let J := Mesh.bin d a ∘ joined (flat z)
  let o (i : γ) := ((Fintype.equivFin γ) i).val
  have ho : Function.Injective o := fun _ _ he => (Fintype.equivFin γ).injective (Fin.ext he)
  have hs := hg.trial h s ho (d+w) b
  have h₁ : Trial.Capacity h.widths s.law f (binLimit q) := by
    apply capacity_of_diameter (M:=3*T)
    · change level q 30 ≤ 3*T
      linarith [D.lo,h.level_mono (show (30:ℝ) ≤ 400 by norm_num),level_pos q 30]
    · intro x hx y hy i
      exact tags_gap e (exp_pos _).le (fun k =>
        (mul_le_mul_of_nonneg_left (D.endpoint_gap s x hx y hy k) (exp_pos _).le).trans
          (D.room h hd)) _
    apply h.limit_size D.hi
    rw [he]; exact D.size
  refine s.impossible h hc ctx hC g D.many hs h₁ J ?_ ?_
  · intro x _ y _ hxy i
    apply tags_gap e (exp_pos _).le _ i
    intro j
    rw [exp_add,mul_comm (exp d),mul_assoc]
    exact mul_le_of_le_one_right (exp_pos _).le
      (Mesh.same_bin (t:=d) (a:=a) (u:=joined (flat z) x) (v:=joined (flat z) y) hxy j)
  rw [he]
  apply hk.trans_eq
  exact s.law.cond_congr (fun _ _ _ _ _ => (tags_eq e).symm)

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end
