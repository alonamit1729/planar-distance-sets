module

public import Erdos89.PrimeFew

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

/-- Assemble the prescribed valuations on a finite set of places. -/
def prescribed (T : Finset (Place L₀)) (f : Place L₀ → ℕ) : NZ L₀ :=
  ∏ p ∈ T, packet {p} (f p)

theorem prescribed_order (T : Finset (Place L₀)) (f : Place L₀ → ℕ) (p : Place L₀) :
    ord p (prescribed T f) = if p ∈ T then f p else 0 := by
  induction T using Finset.induction_on with
  | empty =>
    have h := ord_mul p (I := 1) (J := 1) one_ne_zero one_ne_zero
    rw [one_mul] at h
    rw [prescribed,prod_empty,Submonoid.coe_one,if_neg (notMem_empty p)]
    omega
  | @insert a T ha ih =>
    rw [prescribed,prod_insert ha,Submonoid.coe_mul]
    change ord p ((packet {a} (f a)).val * (prescribed T f).val) = _
    rw [ord_mul p (nonZeroDivisors.ne_zero
      (packet {a} (f a)).property) (nonZeroDivisors.ne_zero (prescribed T f).property),
      packet_order,ih]
    by_cases hh : p = a
    · subst p; simp [ha]
    simp [hh]

def back (c : Comparison) := (rotation c)⁻¹

theorem back_unit (hc : c ∈ Motion.all P) : ‖back c‖ = 1 := by
  rw [back,norm_inv,rotation,Motion.unit hc,inv_one]

theorem back_in (sh : Scene P F b X) (hc : c ∈ Motion.all P) : back c ∈ F.K :=
  F.K.inv_mem (rot_in sh hc)

theorem back_order (sh : Scene P F b X) (hc : c ∈ Motion.all P) (p : Place F.K) :
    step F (back c) p = -step F (rotation c) p := by
  rw [back,Descent.step,Descent.step,rates_inv (rot_in sh hc),WithZero.log_inv]

def partialIdeal (sh : Scene P F b X) (Z : ℝ) (u : ℂ) :=
  prescribed (excluded sh ∪ belowLog F.K Z) (plus F u)

theorem partial_ord (sh : Scene P F b X) (Z : ℝ) (u : ℂ) (p : Place F.K) :
    ord p (partialIdeal sh Z u) = if Records sh Z p then plus F u p else 0 := by
  simp only [partialIdeal,prescribed_order,mem_union,belowLog_iff,Records]
  split <;> simp_all

def profileTail (sh : Scene P F b X) (u : ℂ) := negative sh u⁻¹

theorem Heavy.profile (h : Heavy s₀ c) (sc : Screening s₀) :
    Profile (F := F) (partialIdeal s₀ (exp (0.1*X)) (back c)) (back c)
      (profileTail s₀ (back c)) := by
  refine ⟨back_in s₀ h.pair,back_unit h.pair,nonZeroDivisors.ne_zero
    (partialIdeal _ _ _).property,fun p => ?_⟩
  have hi : (back c)⁻¹ = rotation c := inv_inv _
  simp only [partial_ord,bit,profileTail,hi,h.negative_iff sc]
  by_cases hh : Records s₀ (exp (0.1*X)) p
  · simp [hh,Outer]
  have ho : Outer s₀ p := hh
  rw [if_neg hh, zero_add,plus,back_order s₀ h.pair]
  by_cases hn : step F (rotation c) p < 0
  · rw [if_pos ⟨ho,hn⟩,(h.at_prime sc ho hn).1]; decide
  rw [if_neg (fun he => hn he.2)]
  omega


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

def coarseLog (F : StableField) (X : ℝ) :=
  (big 0.00001 X+1) + (F.degree+1)*(big 0.00001 X+1)

theorem coarseLog_pos (F : StableField) (X : ℝ) : 0 ≤ coarseLog F X := by
  unfold coarseLog big; positivity

theorem displacement_limit (sh : Scene P F b X) (hx : x ∈ P-P) :
    Limited F x (big 0.00001 X+1) := by
  have hh := big_pos' 0.00001 X
  refine ⟨1,one_pos,by rw [Nat.cast_one]; exact one_le_exp_iff.mpr (by positivity),?_⟩
  rw [Nat.cast_one,one_mul,exp_add]
  exact (sh.segment_whole hx).mono (by
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (big 0.00001 X)).le])

theorem rotation_limit (sh : Scene P F b X) (hc : c ∈ Motion.all P) :
    Limited F (rotation c) (coarseLog F X) ∧ Limited F (back c) (coarseLog F X) := by
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hc
  have hl := displacement_limit sh (vec_mem' h₁)
  have hr := displacement_limit sh (vec_mem' h₂)
  change Limited F (vec c.2 / vec c.1) _ ∧ Limited F (vec c.2 / vec c.1)⁻¹ _
  rw [inv_div,div_eq_mul_inv,div_eq_mul_inv (vec c.1)]
  exact ⟨hr.mul (limited_inverse hl (vec_ne_zero h₁)),hl.mul (limited_inverse hr (vec_ne_zero h₂))⟩

theorem order_budget :
    ∀ᶠ X in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.00001*X) →
      orderLimit F (coarseLog F X) ≤ big 0.001 X ∧
      (2*((F.degree+1)*coarseLog F X+2)+1)^F.degree ≤ big 0.001 X := by
  apply uniform_field (by norm_num)
  intro F hf
  unfold orderLimit coarseLog
  rw [eventually_and]; constructor <;> tower_bound

structure Checked (sh : Scene P F b X) (c : Comparison) : Prop where
  pair : c ∈ Motion.all P
  src : Clean sh (vec c.1)
  dst : Clean sh (vec c.2)

def doubleRecord (sh : Scene P F b X) (Z : ℝ) (c : Comparison) :=
  (record sh Z c.1, record sh Z c.2)

theorem by_records {c' : Comparison} (hc : Checked s₀ c) (hc' : Checked s₀ c')
    (he : doubleRecord s₀ Z c = doubleRecord s₀ Z c') (hp : Records s₀ Z p₀) :
    step F (rotation c) p₀ = step F (rotation c') p₀ := by
  obtain ⟨hl,hr,_⟩ := mem_comparisons.mp hc.pair
  obtain ⟨hl',hr',_⟩ := mem_comparisons.mp hc'.pair
  rw [rot_order s₀ hc.pair,rot_order s₀ hc'.pair]
  exact congrArg₂ (·-·)
    (record_eq (general_off hr) (general_off hr') hc.dst hc'.dst (congrArg Prod.snd he) hp)
    (record_eq (general_off hl) (general_off hl') hc.src hc'.src (congrArg Prod.fst he) hp)

theorem double_bound (ha : 0.025 ≤ a) (hu : a ≤ 1) (hc : 0.051 < d) (hd : a+0.012 < d) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : Scene P F b X)
      (S : Finset Comparison), (∀ c ∈ S, Checked sh c) →
        ((S.image (doubleRecord sh (exp (a*X)))).card:ℝ) ≤ (big d X)^2 := by
  filter_upwards [record_limit ha hu hc hd] with X hx P F b sh S h
  let I := P.offDiag.filter (fun t => Clean sh (vec t))
  let A := I.image (record sh (exp (a*X)))
  have hh : (A.card:ℝ) ≤ big d X :=
    hx P F b sh I ((filter_subset ..).trans product_off) (fun _ ht => (mem_filter.mp ht).2)
  have hs : S.image (doubleRecord sh (exp (a*X))) ⊆ A ×ˢ A := by
    intro v hv
    obtain ⟨c,hc',rfl⟩ := mem_image.mp hv
    obtain ⟨hl,hr,_⟩ := mem_comparisons.mp (h c hc').pair
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨hl,(h c hc').src⟩),
      mem_image_of_mem _ (mem_filter.mpr ⟨hr,(h c hc').dst⟩)⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_product,Nat.cast_mul,← sq]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hh _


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

theorem Scene.deg' (sh : Scene P F b X) : (F.degree:ℝ) ≤ exp (0.001*X) :=
  sh.deg.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) sh.xp))

theorem initial_information :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : Scene P F b X)
      (S : Finset Comparison), (∀ c ∈ S, Checked sh c) →
      (∀ c ∈ S, Limited F (rotation c) (exp (2*X))) → Bounds.Information P S F X := by
  have hh : ∀ᶠ X in atTop, (big 0.07 X)^2+1 ≤ big 0.11 X := by tower_bound
  filter_upwards [double_bound (a := 0.025) (d := 0.07) le_rfl (by norm_num)
    (by norm_num) (by norm_num),hh] with X hR ht P F b sh S hc hl
  refine ⟨sh.deg',fun _ h => (hc _ h).pair,hl,le_trans (add_le_add_left
    (le_trans (Nat.cast_le.mpr (Classes.image_refine ?_)) (hR _ _ _ sh _ hc)) _) ht⟩
  intro c h c' h' he
  funext p
  simp only [Function.comp_apply,early]
  split
  next hh =>
    have hp : Records sh (exp (0.025*X)) p := .inr
      (((log_le_iff_le_exp (Counting.rat_pos _)).mpr hh).trans (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by norm_num) sh.xp)))
    have h₁ := (hc c h).pair
    have h₂ := (hc c' h').pair
    exact (step_iff (rot_in sh h₁) (rot_in sh h₂) (nz_of_unit (Motion.unit h₁))
      (nz_of_unit (Motion.unit h₂))).mp (by_records (hc _ h) (hc _ h') he hp)
  rfl

theorem partial_same {c' : Comparison} (hc : Checked s₀ c) (hc' : Checked s₀ c')
    (he : doubleRecord s₀ Z c = doubleRecord s₀ Z c') :
    partialIdeal s₀ Z (back c) = partialIdeal s₀ Z (back c') := by
  apply Subtype.ext
  refine ord_ext (nonZeroDivisors.ne_zero (partialIdeal _ _ _).property)
    (nonZeroDivisors.ne_zero (partialIdeal _ _ _).property) (fun p => ?_)
  rw [partial_ord,partial_ord]
  split
  next hp => rw [plus,plus,back_order s₀ hc.pair,back_order s₀ hc'.pair,by_records hc hc' he hp]
  rfl

theorem profile_same {B₀ : Ideal (𝓞 F.K)} (h : Nonreal F)
    (hu : Profile B₀ u T₀) (hv : Profile B₀ v S₀)
    (he : (packet T₀ 1).val = (packet S₀ 1).val) : rates F u = rates F v := by
  have ht : plus F u = plus F v := by
    funext p
    rw [hu.balance,hv.balance,bit,bit,← packet_order,← packet_order,he]
  funext p
  apply (step_iff hu.field hv.field (nz_of_unit hu.unit) (nz_of_unit hv.unit)).mp
  rw [step_plus h hu.field hu.unit,step_plus h hv.field hv.unit,ht]

theorem packet_log (T : Finset (Place L₀)) :
    logN (packet T 1).val = price T := by
  change log (sizeI (packet T 1)) = _
  rw [packet_size,log_exp,Nat.cast_one,one_mul]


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

theorem count_packets :
    ∀ᶠ X in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.00001*X) →
     ∀ (S : Finset Comparison) (T : Comparison → Finset (Place F.K)),
       (∀ c ∈ S, price (T c) ≤ exp X) →
       ((S.image (fun c => (packet (T c) 1).val)).card:ℝ) ≤ big 1.01 X := by
  have ht : ∀ᶠ X : ℝ in atTop, exp X + (24+16*(exp X+1))*exp (0.00001*X) ≤ exp (1.01*X) := by
    have h : ∀ᶠ X : ℝ in atTop, exp (1*X) + (24+16*(exp (1*X)+1))*exp (0.00001*X) ≤ exp (1.01*X) := by
      with_reducible bounded_rate
    simpa only [one_mul] using h
  filter_upwards [ht] with X h F hd S T he
  refine le_trans (Counting.ideal_count (exp_pos X).le ?_) (exp_le_exp.mpr (le_trans ?_ h))
  · intro I hi
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
    exact ⟨nonZeroDivisors.ne_zero (packet (T c) 1).property, (packet_log _).le.trans (he c hc)⟩
  unfold Counting.bonus
  apply add_le_add_right
  exact mul_le_mul (by linarith [log_le_sub_one_of_pos (show 0 < exp X+1 by positivity)])
    hd (Nat.cast_nonneg _) (by positivity)

def SmallList (X : ℝ) (S : Finset Comparison) :=
  ((S.image rotation).card:ℝ) ≤ big 1.1 X

theorem list_bound :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : Scene P F b X)
      (S : Finset Comparison), (∀ c ∈ S, Checked sh c) →
      ∀ (T : Comparison → Finset (Place F.K)),
      (∀ c ∈ S, price (T c) ≤ exp X) →
      (∀ c ∈ S, ∀ c' ∈ S, doubleRecord sh (exp X) c = doubleRecord sh (exp X) c' →
        (packet (T c) 1).val = (packet (T c') 1).val →
        rates F (back c) = rates F (back c')) → SmallList X S := by
  have hh : ∀ᶠ X in atTop, big 1.02 X ^ 2 * (big 1.01 X * big 0.001 X) ≤ big 1.1 X := by
    tower_bound
  filter_upwards [double_bound (a := 1) (d := 1.02) (by norm_num) le_rfl
    (by norm_num) (by norm_num),count_packets,order_budget,hh] with X hR hp ho ht
  intro P F b sh S hc T he hr
  have hl : (S.image rotation).card ≤ (S.image back).card :=
    Classes.image_refine (fun _ _ _ _ h => inv_injective h)
  have hd := hR _ _ _ sh S hc
  rw [one_mul] at hd
  refine (Nat.cast_le.mpr hl).trans (le_trans (image_by back hd
    (mul_nonneg (big_pos' ..).le (big_pos' ..).le) ?_) ht)
  intro V hv hv'
  refine image_by back (hp F sh.deg V T (fun _ h => he _ (hv h))) (big_pos' ..).le ?_
  intro U hu hu'
  refine le_trans (order_size (coarseLog_pos F X) ?_ ?_) (ho F sh.deg).1
  · intro u h
    obtain ⟨c,hc',rfl⟩ := mem_image.mp h
    have hm := (hc _ (hv (hu hc'))).pair
    exact ⟨nz_of_unit (back_unit hm),(rotation_limit sh hm).2⟩
  · intro u h v h'
    obtain ⟨c,hc',rfl⟩ := mem_image.mp h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h'
    exact hr _ (hv (hu hc')) _ (hv (hu hq)) (hv' _ (hu hc') _ (hu hq)) (hu' _ hc' _ hq)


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

theorem outer_list :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : Scene P F b X)
      (S : Finset Comparison), (∀ c ∈ S, Checked sh c) →
      (∀ c ∈ S, Heavy sh c) →
      (∀ c ∈ S, price (negative sh (rotation c)) ≤ exp X) → SmallList X S := by
  filter_upwards [list_bound, screening] with X h hs P F b sh S hc ht hp
  refine h P F b sh S hc (fun c => negative sh (rotation c)) hp ?_
  intro c h₁ c' h₂ he hq
  have hr := (ht c h₁).profile (hs P F b sh)
  have hr' := (ht c' h₂).profile (hs P F b sh)
  have hh : partialIdeal sh (exp (0.1*X)) (back c) = partialIdeal sh (exp (0.1*X)) (back c') := by
    apply Subtype.ext
    refine ord_ext (nonZeroDivisors.ne_zero (partialIdeal _ _ _).property)
      (nonZeroDivisors.ne_zero (partialIdeal _ _ _).property) (fun p => ?_)
    rw [partial_ord,partial_ord]
    split
    next hp =>
      have ha := record_mono sh (exp_le_exp.mpr (mul_le_of_le_one_left sh.xp (by norm_num))) hp
      rw [plus,plus,back_order sh (hc _ h₁).pair,back_order sh (hc _ h₂).pair,
        by_records (hc _ h₁) (hc _ h₂) he ha]
    rfl
  rw [hh] at hr
  refine profile_same sh.nonreal hr hr' ?_
  simpa only [profileTail,back,inv_inv] using hq

theorem fixed_list :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : Scene P F b X)
      (S : Finset Comparison), (∀ c ∈ S, Checked sh c) →
      (∀ c ∈ S, ∀ p, ¬ Records sh (exp X) p → step F (rotation c) p = 0) →
      SmallList X S := by
  filter_upwards [list_bound] with X h P F b sh S hc hp
  refine h P F b sh S hc (fun _ => ∅) (by simp [price, (exp_pos X).le]) ?_
  intro c h₁ c' h₂ he _
  funext p
  have h₁' := (hc _ h₁).pair
  have h₂' := (hc _ h₂).pair
  apply (step_iff (back_in sh h₁') (back_in sh h₂')
    (nz_of_unit (back_unit h₁')) (nz_of_unit (back_unit h₂'))).mp
  rw [back_order sh h₁',back_order sh h₂']
  by_cases hh : Records sh (exp X) p
  · exact congrArg Neg.neg (by_records (hc _ h₁) (hc _ h₂) he hh)
  rw [hp _ h₁ _ hh,hp _ h₂ _ hh]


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

theorem sum_group {α β : Type*} [DecidableEq β] {A : Finset α} {f : α → β} {g : α → ℝ}
    (ha : ((A.image f).card:ℝ) ≤ C) (hb : 0 ≤ R)
    (h : ∀ y ∈ A.image f, ∀ B ⊆ A, (∀ x ∈ B, f x = y) → ∑ x ∈ B, g x ≤ R) :
    ∑ x ∈ A, g x ≤ C * R := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hb)
  rw [← nsmul_eq_mul,← sum_fiberwise_of_maps_to (fun _ h => mem_image_of_mem f h)]
  exact Finset.sum_le_card_nsmul _ _ _ fun _ hy =>
    h _ hy _ (filter_subset ..) (fun _ hx => (mem_filter.mp hx).2)

def poolTag (sh : Scene P F b X) (u : ℂ) :=
  (partialIdeal sh (exp (0.1*X)) u, Rotation.flags F u)

theorem pool_count :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : Scene P F b X)
      (S : Finset Comparison), (∀ c ∈ S, Checked sh c) →
       (((S.image back).image (poolTag sh)).card:ℝ) ≤ big 0.14 X := by
  have hh : ∀ᶠ X in atTop, big 0.12 X^2 * big 0.001 X ≤ big 0.14 X := by tower_bound
  filter_upwards [hh,double_bound (a := 0.1) (d := 0.12) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num),order_budget] with X hx hr ho P F b sh S hc
  let A := (S.image back).image (partialIdeal sh (exp (0.1*X)))
  let B := (S.image back).image (Rotation.flags F)
  have ha : (A.card:ℝ) ≤ (big 0.12 X)^2 := by
    unfold A; rw [image_image]
    exact le_trans (Nat.cast_le.mpr (Classes.image_refine
      (fun x hx y hy he => partial_same (hc _ hx) (hc _ hy) he))) (hr _ _ _ sh S hc)
  have hb : (B.card:ℝ) ≤ big 0.001 X := by
    refine le_trans (flag_card (coarseLog_pos F X) ?_) (ho F sh.deg).2
    intro u hu
    obtain ⟨c,hc',rfl⟩ := mem_image.mp hu
    have hm := (hc _ hc').pair
    exact ⟨nz_of_unit (back_unit hm),(rotation_limit sh hm).2⟩
  have hs : (S.image back).image (poolTag sh) ⊆ A ×ˢ B := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨mem_image_of_mem _ hu, mem_image_of_mem _ hu⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_product,Nat.cast_mul]
  exact le_trans (mul_le_mul ha hb (Nat.cast_nonneg _) (sq_nonneg _)) hx

theorem Scene.disc_max :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (_ : Scene P F b X),
      delta F.K ≤ big 0.01 X := by
  filter_upwards [scene_costs] with X h P F b sh
  refine le_trans (prepared_discr sh.toPrepared) (le_trans (h F sh.deg).2.2.2 ?_)
  exact exp_le_exp.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) sh.xp))

structure Costly (sh : Scene P F b X) (c : Comparison) : Prop where
  clean : Checked sh c
  heavy : Heavy sh c
  sound : Sound sh c.1
  large : exp X ≤ price (negative sh (rotation c))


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

theorem tail_back (sh : Scene P F b X) (c : Comparison) :
    profileTail sh (back c) = negative sh (rotation c) := by rw [profileTail,back,inv_inv]

theorem costly_weight (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X),
      exp (0.8*X) ≤ delta F.K → ∀ S : Finset Comparison, (∀ c ∈ S, Costly sh c) →
        ∑ u ∈ S.image back, exp (-price (profileTail sh u)) ≤ dust 0.4 X := by
  have he : ∀ᶠ X in atTop, exp (b*X) ≤ big 0.01 X := by tower_bound
  have hj : ∀ᶠ X in atTop, big 0.14 X * dust 0.5 X ≤ dust 0.4 X := by tower_bound
  filter_upwards [weighted,Scene.disc_max,screening,pool_count,he,hj]
    with X hw hm hs hc he hj P F sh hd S ha
  have ht := hs P F b sh
  refine le_trans (sum_group (hc P F b sh S (fun c h => (ha c h).clean))
    (dust_pos ..).le ?_) hj
  intro y _ V hv hy
  have hl : (expLen X:ℝ) ≤ exp (0.005*X) :=
    (len_le X).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) sh.xp))
  refine hw F sh.deg' sh.nonreal hd (hm P F b sh) (expLen X) hl V y.1.val
    (profileTail sh) ?_ ?_ ?_ ?_
  · intro u hu v hv'
    exact congrArg Prod.snd ((hy u hu).trans (hy v hv').symm)
  · intro u hu
    have hh : partialIdeal sh (exp (0.1*X)) u = y.1 := congrArg Prod.fst (hy u hu)
    rw [← hh]
    obtain ⟨c,hc,rfl⟩ := mem_image.mp (hv hu)
    exact (ha c hc).heavy.profile ht
  · intro u hu
    obtain ⟨c,hc,rfl⟩ := mem_image.mp (hv hu)
    rw [tail_back]
    exact ((ha _ hc).heavy.ready (ha _ hc).sound).few
  intro u hu
  obtain ⟨c,hc,rfl⟩ := mem_image.mp (hv hu)
  rw [tail_back]
  exact ⟨(ha _ hc).large,((ha _ hc).heavy.price_limit ht (ha _ hc).sound).2.trans he⟩

def sources (S : Finset Comparison) := S.image (fun c => vec c.1)

theorem sources_sub (hs : S ⊆ Motion.all P) : sources S ⊆ P-P := by
  intro u hu
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
  exact vec_mem' (mem_comparisons.mp (hs hc)).1

theorem comparison_bound (hs : S ⊆ Motion.all P)
    (hr : ∀ c ∈ S, ∀ e ∈ S, rotation c = rotation e) :
    (S.card:ℝ) ≤ ((sources S).card:ℝ) * (P.card:ℝ)^2 := by
  let f := fun c : Comparison => (vec c.1,c.1.1,c.2.1)
  have hm : S.image f ⊆ sources S ×ˢ (P ×ˢ P) := by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hr,_⟩ := mem_comparisons.mp (hs hc)
    exact mem_product.mpr ⟨mem_image_of_mem _ hc,
      mem_product.mpr ⟨(mem_offDiag.mp hl).1,(mem_offDiag.mp hr).1⟩⟩
  have hj : Set.InjOn f (S:Set Comparison) := by
    intro c hc d hd he
    obtain ⟨hv,h₁,h₂⟩ : vec c.1 = vec d.1 ∧ c.1.1 = d.1.1 ∧ c.2.1 = d.2.1 := by
      simpa only [f,Prod.mk.injEq] using he
    have ht : vec c.2 = vec d.2 := by
      rw [← rot_vec (hs hc),← rot_vec (hs hd),hv,hr _ hc _ hd]
    exact Prod.ext (Prod.ext h₁ (by rw [← vec_expr c.1,← vec_expr d.1,h₁,hv]))
      (Prod.ext h₂ (by rw [← vec_expr c.2,← vec_expr d.2,h₂,ht]))
  rw [← card_image_of_injOn hj,sq,← Nat.cast_mul,← Nat.cast_mul,← card_product,← card_product]
  exact Nat.cast_le.mpr (card_le_card hm)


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

theorem one_cost (sc : Screening s₀) (h : ∀ c ∈ S, Costly s₀ c)
    (hu : u ∈ S.image back) {V : Finset Comparison} (hv : V ⊆ S) (he : ∀ c ∈ V, back c = u) :
    (V.card:ℝ) ≤ budget X^2 * (P.card:ℝ)^3 * exp (-price (profileTail s₀ u)) := by
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
  have hs : V ⊆ Motion.all P := fun _ hh => (h _ (hv hh)).heavy.pair
  have hr : ∀ d ∈ V, rotation d = rotation c := fun d hd => inv_injective (he d hd)
  have ht := ((h c hc).heavy.price_limit sc (h c hc).sound).1
  rw [tail_back]
  refine (comparison_bound hs (fun d hd e hy => (hr d hd).trans (hr _ hy).symm)).trans ?_
  have hw : ∀ x ∈ sources V, x ≠ 0 → ∀ p ∈ negative s₀ (rotation c), ((1:ℕ):ℤ) ≤ step F x p := by
    intro x hx _ p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    have hh := (h d (hv hd)).heavy.ratio p
    rw [hr d hd] at hh
    have hn := (mem_filter.mp hp).2
    omega
  refine (mul_le_mul_of_nonneg_right (sc.screen.pay ht (sources_sub hs) hw) (sq_nonneg _)).trans ?_
  rw [Nat.cast_one,neg_mul,one_mul]
  exact le_of_eq (by ring)

theorem costly_count (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X),
      exp (0.8*X) ≤ delta F.K → ∀ S : Finset Comparison, (∀ c ∈ S, Costly sh c) →
        (S.card:ℝ) ≤ dust 0.3 X * (P.card:ℝ)^3 := by
  have hh : ∀ᶠ X in atTop, budget X^2 * dust 0.4 X ≤ dust 0.3 X := by
    unfold budget; tower_bound
  filter_upwards [costly_weight b,screening,hh] with X hw hs hx P F sh hd S ha
  have ht := mul_le_mul_of_nonneg_left (hw P F sh hd S ha)
    (by positivity : 0 ≤ budget X^2 * (P.card:ℝ)^3)
  rw [Finset.mul_sum,mul_right_comm] at ht
  refine le_trans ?_ (ht.trans (mul_le_mul_of_nonneg_right hx (by positivity)))
  exact cover_sum (fun c u => back c = u) (fun _ h => ⟨_,mem_image_of_mem back h,rfl⟩) _
    (fun u hu _ hv he => one_cost (hs _ _ _ sh) ha hu hv he)


end Initial

end Signal
end Erdos89.Rotation

end
