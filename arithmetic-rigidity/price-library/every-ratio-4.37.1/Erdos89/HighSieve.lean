module

public import Erdos89.SheetSieve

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

def legs (F : StableField) (S₀ T₀ : Finset (Place F.K)) (t : Segment × ℂ) :=
  value F 1 S₀ (t.1.1,t.2) * value F 1 T₀ (t.1.2,t.2)

namespace Room
variable (rm : Room P F H)

def triple (x : Segment × ℂ) := (rm.tag x.1,rm.den x.2)

def labels (H : ℝ) := (names H ×ˢ names H) ×ˢ names H

theorem triple_mem (he : E ⊆ P ×ˢ P) (hu : U ⊆ P)
    {t : Segment × ℂ} (ht : t ∈ E ×ˢ U) : rm.triple t ∈ labels H :=
  mem_product.mpr ⟨rm.pair_name (he (mem_product.mp ht).1),rm.name (hu (mem_product.mp ht).2)⟩

theorem triple_eq (E : Finset Segment) (U : Finset ℂ) (i : (ℕ × ℕ) × ℕ) :
    ((E ×ˢ U).filter fun t => rm.triple t = i) =
      (E.filter (fun s => rm.tag s = i.1)) ×ˢ rm.sheet U i.2 := by
  ext t
  simp only [triple,sheet,mem_filter,mem_product,Prod.ext_iff]
  tauto

theorem card_sample (hh : Ample P H) (hu : U ⊆ P) (m : ℕ) :
    ((rm.sheet U m).card:ℝ) ≤ exp (L P.card) := by
  rw [exp_length (rm.populated hh)]
  have hc : ((rm.sheet U m).card:ℝ) ≤ P.card :=
    Nat.cast_le.mpr (card_le_card ((rm.range_sheet _ _).trans hu))
  linarith [Nat.cast_nonneg (α := ℝ) P.card]

theorem fixed_three (hh : Ample P H) (hy : High H Y) (hr : Range (S₀ ∪ T₀) (L P.card) Y)
    (hd : Disjoint S₀ T₀) (he : E ⊆ P ×ˢ P) (hu : U ⊆ P)
    {i : (ℕ × ℕ) × ℕ} (hi : i ∈ labels H) :
    let D := (E ×ˢ U).filter fun t => rm.triple t = i
    Estimate (∑ t ∈ D, legs F S₀ T₀ t) (∑ _ ∈ D, (1:ℝ)) (model 1 (S₀ ∪ T₀))
      (exp (-Y/2)*exp (3*L P.card+6*(4*H)^2)) := by
  obtain ⟨hi',hi₃⟩ := mem_product.mp hi
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi'
  let n := i.1.1*i.1.2*i.2
  have hp : 0 < n := Nat.mul_pos (Nat.mul_pos (names_prop hi₁).1 (names_prop hi₂).1)
    (names_prop hi₃).1
  have hl : (n:ℝ) ≤ exp (3*H) := by
    unfold n; push_cast
    rw [show 3*H = H+H+H by ring,exp_add,exp_add]
    gcongr <;> first | exact (names_prop hi₁).2 | exact (names_prop hi₂).2 | exact (names_prop hi₃).2
  have ha₁ : i.1.1 ∣ n := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have ha₂ : i.1.2 ∣ n := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have ha₃ : i.2 ∣ n := dvd_mul_left _ _
  let E' := E.filter (fun s => rm.tag s = i.1)
  have hsub : E' ⊆ rm.sheet P i.1.1 ×ˢ rm.sheet P i.1.2 := by
    rw [← rm.tag_split]
    exact filter_subset_filter _ he
  have hb := (rm.span hh).split_test (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole (Subset.refl _) hx ha₁ hl) (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole (Subset.refl _) hx ha₂ hl) (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole hu hx ha₃ hl) hsub hd (rm.interval hy hr)
    (rm.card_sample hh (Subset.refl _) _) (rm.card_sample hh (Subset.refl _) _)
    (rm.card_sample hh hu _)
  rw [triple_eq]
  dsimp only
  rw [sum_const,nsmul_eq_mul,mul_one,card_product,Nat.cast_mul]
  refine Eq.mpr (congrArg (fun z => Estimate z _ _ _) ?_) hb
  apply sum_congr rfl
  intro t ht
  obtain ⟨h₁,h₂⟩ := mem_product.mp ht
  obtain ⟨h₃,h₄⟩ := mem_product.mp (hsub h₁)
  obtain ⟨hz,hz'⟩ := mem_filter.mp h₂
  obtain ⟨hx,hx'⟩ := mem_filter.mp h₃
  obtain ⟨hy',hy''⟩ := mem_filter.mp h₄
  exact congrArg₂ (· * ·)
    (rm.sample_clear hy (hr.mono subset_union_left) hx (hu hz) (by rwa [hx']) (by rwa [hz']) hp hl 1).symm
    (rm.sample_clear hy (hr.mono subset_union_right) hy' (hu hz) (by rwa [hy'']) (by rwa [hz']) hp hl 1).symm

include rm in
theorem three (hh : Ample P H) (hy : High H Y) (hr : Range (S₀ ∪ T₀) (L P.card) Y)
    (hd : Disjoint S₀ T₀) (he : E ⊆ P ×ˢ P) (hu : U ⊆ P) :
    Estimate (∑ t ∈ E ×ˢ U, legs F S₀ T₀ t) (E.card*U.card) (model 1 (S₀ ∪ T₀))
      (exp (-Y/3)*P.card^3) := by
  have hb := Estimate.collect (f := legs F S₀ T₀) (e := fun _ => (1:ℝ))
    (fun _ ht => rm.triple_mem he hu ht) (fun _ h => rm.fixed_three hh hy hr hd he hu h)
  rw [sum_const,nsmul_eq_mul,mul_one,card_product,Nat.cast_mul] at hb
  apply hb.weaken (model_pos _ _).le
  rw [labels,card_product,card_product,Nat.cast_mul,Nat.cast_mul,exp_add (3*L P.card),
    show 3*L P.card = (↑(3:ℕ):ℝ)*L P.card by norm_num,exp_nat_mul,exp_length (rm.populated hh)]
  have hl : ((names H).card:ℝ)*(names H).card*(names H).card*exp (-Y/2)*exp (6*(4*H)^2)*8 ≤
      exp (-Y/3) := by
    apply le_trans (b := exp H * exp H * exp H * exp (-Y/2)*exp (6*(4*H)^2)*exp 8)
    · gcongr <;> first | exact names_le _ | linarith [add_one_le_exp 8]
    simp only [← exp_add,exp_le_exp]
    nlinarith [hy.large rm.min,rm.min]
  linarith [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (P.card:ℝ)^3)]
end Room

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

theorem omega_pos (T : Finset (Place L₀)) : 0 < passingRate T := exp_pos _

theorem omega_le (T : Finset (Place L₀)) : passingRate T ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (volume_nonneg _))

theorem mem_kept : s ∈ kept F S₀ E ↔ s ∈ E ∧ Pass F S₀ s := mem_filter

theorem mem_pass : s ∈ pass F S₀ P ↔ s ∈ P ×ˢ P ∧ Pass F S₀ s := mem_filter

theorem pass_subset (F : StableField) (S₀ : Finset (Place F.K)) (P : Finset ℂ) :
    pass F S₀ P ⊆ P ×ˢ P := filter_subset _ _

theorem kept_mono (hs : T₀ ⊆ S₀) (he : E ⊆ D) :
    kept F S₀ E ⊆ kept F T₀ D := fun s h => by
  obtain ⟨ht,hh⟩ := mem_kept.mp h
  exact mem_kept.mpr ⟨he ht,fun _ hp => hh _ (hs hp)⟩

theorem pass_inter (hs : E ⊆ P ×ˢ P) : pass F S₀ P ∩ E = kept F S₀ E := by
  ext x
  rw [mem_inter,mem_pass,mem_kept]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩⟩

theorem value_sum (F : StableField) (S₀ : Finset (Place F.K)) (E : Finset Segment) :
    ∑ s ∈ E, value F 1 S₀ s = ((kept F S₀ E).card:ℝ) := by
  simp only [value_pass,sum_boole,kept]

theorem sqrt_le_add (m n : ℕ) : √(m:ℝ)*√(n:ℝ) ≤ m+n := by
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m),
    Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), sq_nonneg (√(m:ℝ)-√(n:ℝ)),
    Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]

namespace Room
variable (rm : Room P F H)
include rm

theorem rectangle (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hu : U ⊆ P) (hv : V ⊆ P) :
    Estimate ((kept F S₀ (U ×ˢ V)).card:ℝ) (U.card*V.card) (passingRate S₀)
      (exp (-Y/3)*P.card*(√(U.card:ℝ) * √(V.card:ℝ))) := by
  simpa only [value_sum,model,one_mul,passingRate] using
    (sieve (rm := rm) hh hy hr zero_le_one le_rfl hu hv)

theorem plain (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y) (hu : U ⊆ P) :
    Estimate ((pass F S₀ U).card:ℝ) (U.card^2) (passingRate S₀)
      (exp (-Y/3)*P.card*U.card) := by
  have h := rectangle (rm := rm) hh hy hr hu hu
  rwa [Real.mul_self_sqrt (Nat.cast_nonneg _),← sq] at h

theorem bounds (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y) :
    Passing.Upper P (pass F S₀ P) (passingRate S₀) 2 (exp (-Y/3)) ∧
    Passing.Lower P (pass F S₀ P) (passingRate S₀) (1/2) (exp (-Y/3)) := by
  have hm := omega_pos S₀
  have e (U V : Finset ℂ) (hu : U ⊆ P) (hv : V ⊆ P) :
      Estimate (Passing.hits (pass F S₀ P) (U ×ˢ V)) (U.card*V.card) (passingRate S₀)
        (exp (-Y/3)*P.card*(U.card+V.card)) := by
    rw [Passing.hits,pass_inter (product_subset_product hu hv)]
    exact (rectangle (rm := rm) hh hy hr hu hv).weaken hm.le
      (mul_le_mul_of_nonneg_left (sqrt_le_add _ _) (by positivity))
  constructor
  · intro U hu V hv
    exact (e U V hu hv).upper.trans
      (by linarith [show 0 ≤ passingRate S₀ * U.card * V.card by positivity])
  · intro U hu V hv
    linarith [(e U V hu hv).lower,show 0 ≤ passingRate S₀ * U.card * V.card by positivity]
end Room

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

def raiseTo (S₀ : Finset (Place L₀)) (Z : ℝ) :=
  S₀.filter fun p => Z < log (primeSize p)

theorem above_range (h : Range S₀ Λ Y) (Z : ℝ) :
    Range (raiseTo S₀ Z) Λ Z :=
  fun _ hp => ⟨(mem_filter.mp hp).2,(h _ (mem_filter.mp hp).1).2⟩

theorem vol_interval (hd : PrimeMass.threshold F (delta F.K) ≤ Y)
    (hy : 1 ≤ Y) (hz : Y ≤ Z)
    (h : ∀ p ∈ S₀, Y ≤ log (primeSize p) ∧ log (primeSize p) ≤ Z) :
    volume S₀ ≤ log (Z/Y) + 13 := by
  simpa only [volume,chance,one_div] using PrimeMass.mertens le_rfl hy hd hz h

theorem raise_bound (hi : Interval S₀ Λ Y) (hz : Y ≤ Z) :
    passingRate (raiseTo S₀ Z) ≤ passingRate S₀ * (exp 13 * (Z/Y)) := by
  have hl : 1 ≤ Y := by linarith [hi.start]
  have hm : ∀ p ∈ S₀ \ raiseTo S₀ Z, Y ≤ log (primeSize p) ∧ log (primeSize p) ≤ Z := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    exact ⟨(hi.range _ h).1.le,not_lt.mp fun he => h' (mem_filter.mpr ⟨h,he⟩)⟩
  have hv := vol_interval hi.good hl hz hm
  have he : volume (S₀ \ raiseTo S₀ Z) = volume S₀ - volume (raiseTo S₀ Z) :=
    sum_sdiff_eq_sub (filter_subset _ _)
  have hp : 0 < Z/Y := div_pos (by linarith) (by linarith)
  rw [he] at hv
  unfold passingRate
  rw [← exp_log hp,← exp_add,← exp_add,exp_le_exp]
  linarith

namespace Room
variable (rm : Room P F H)
include rm

theorem dense_pass (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hu : U ⊆ P) (hx : 0 ≤ X) (hd : P.card*exp (-X) ≤ U.card) :
    ((pass F S₀ U).card:ℝ) ≤ passingRate S₀ * (exp 16 * (1 + X/Y)) * U.card^2 := by
  let Z := Y + 3*X
  have hz : Y ≤ Z := by unfold Z; linarith
  have hd' := plain (rm := rm) hh (hy.mono hz) (above_range hr _) hu
  have hs : exp (-Z/3)*P.card ≤ U.card := by
    rw [mul_comm]
    apply le_trans _ hd
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply exp_le_exp.mpr
    unfold Z
    linarith [hy.lower rm.min]
  have h₁ : pass F S₀ U ⊆ pass F (raiseTo S₀ Z) U :=
    kept_mono (filter_subset _ _) (Subset.refl _)
  have h₂ : 1.05*(U.card:ℝ)^2+exp (-Z/3)*P.card*U.card ≤ 3*U.card^2 := by
    linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) U.card),
      sq_nonneg (U.card:ℝ)]
  apply (Nat.cast_le.mpr (card_le_card h₁)).trans
  apply hd'.upper.trans
  have hy' : 0 < Y := by linarith [hy.lower rm.min]
  have hz' : 0 < Z := hy'.trans_le hz
  apply (mul_le_mul (raise_bound (rm.interval hy hr) hz) h₂ (by positivity)
    (mul_nonneg (omega_pos _).le (by positivity))).trans
  have he : 9*exp 13 ≤ exp 16 := by
    have h9 : (9:ℝ) ≤ exp 3 := by
      have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.5)
        (by linarith [exp_one_gt_d9] : (2.5:ℝ) ≤ exp 1) 3
      rw [← exp_nat_mul] at ht
      norm_num at ht
      linarith
    rw [show (16:ℝ) = 3+13 by norm_num,exp_add]
    gcongr
  have h₃ : exp 13*(Z/Y)*3 ≤ exp 16*(1+X/Y) := by
    rw [show Z/Y = 1+3*(X/Y) by unfold Z; field_simp]
    linarith [mul_le_mul_of_nonneg_right he (div_nonneg hx hy'.le),exp_pos 13]
  linarith [mul_le_mul_of_nonneg_right h₃ (mul_nonneg (omega_pos S₀).le (sq_nonneg (U.card:ℝ)))]

theorem thin_pass (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hu : U ⊆ P) (hx : 0 ≤ X) (hd : (U.card:ℝ) ≤ P.card*exp (-X)) :
    ((pass F S₀ U).card:ℝ) ≤ passingRate S₀ * exp (18-X/2) * P.card * U.card := by
  by_cases hc : U.card = 0
  · have h0 := card_eq_zero.mp hc
    simp [h0,pass,kept]
  have hn := rm.populated hh
  have hu' : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
  let Z := log (P.card/U.card:ℝ)
  have hp : 0 < (P.card/U.card:ℝ) := by positivity
  have he : (P.card:ℝ)*exp (-Z) = U.card := by
    unfold Z; rw [exp_neg,exp_log hp]; field_simp
  have hz : X ≤ Z := by
    rw [← neg_le_neg_iff,← exp_le_exp]
    exact le_of_mul_le_mul_left (he.le.trans hd) (Nat.cast_pos.mpr hn)
  have hy' := hy.lower rm.min
  have ha : (1+Z/Y)*exp 16*exp (-Z) ≤ exp (18-X/2) := by
    have hh : 1+Z/Y ≤ 2*exp (Z/2) := by
      linarith [div_le_self (hx.trans hz) (by linarith : 1 ≤ Y),add_one_le_exp (Z/2)]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
      (exp_pos _).le) (exp_pos _).le).trans
    rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
    apply (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 2] : 2 ≤ exp 2)
      (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]; linarith
  refine (dense_pass (rm := rm) hh hy hr hu (hx.trans hz) he.le).trans ?_
  have hh' := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ passingRate S₀ * P.card * U.card by have := omega_pos S₀; positivity)
  linarith [congrArg (fun z => passingRate S₀ * (1+Z/Y)*exp 16*U.card*z) he]
end Room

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

theorem Interval.volume_le (hi : Interval S₀ Λ Y) (hl : Y ≤ Λ) :
    volume S₀ ≤ log Λ - log Y + 13 := by
  have hy : 0 < Y := by linarith [hi.start]
  rw [← log_div (hy.trans_le hl).ne' hy.ne']
  exact vol_interval hi.good (by linarith [hi.start]) hl (fun p hp =>
    ⟨(hi.range p hp).1.le,(hi.range p hp).2.trans (by unfold limit; linarith)⟩)

theorem half_density (hi : Interval S₀ Λ Y) (hl : Y ≤ Λ) (hf : Half F S₀ T₀) :
    exp (log Y/2 - 7) ≤ passingRate T₀ * √Λ := by
  have hy : 0 < Y := by linarith [hi.start]
  have hp := hy.trans_le hl
  have hm := omega_pos T₀
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_mul hm.ne'
    (Real.sqrt_pos.mpr hp).ne',passingRate,log_exp,log_sqrt hp.le]
  linarith [hi.volume_le hl,hf.balance]

theorem half_model (hf : Half F S₀ T₀) : model 1 S₀ = passingRate T₀ ^ 2 := by
  rw [model,one_mul,hf.balance,passingRate,sq,← exp_add]; congr 1; ring

theorem pass_cost (F : StableField) (S : Finset (Place F.K)) (s : Segment) :
    0 ≤ value F 1 S s := by rw [value_pass]; split <;> norm_num

theorem value_mem (F : StableField) (S : Finset (Place F.K)) (P : Finset ℂ) (hs : s ∈ P ×ˢ P) :
    value F 1 S s = if s ∈ pass F S P then 1 else 0 := by
  simp [value_pass,mem_pass,hs]

theorem tiny_error (hy : 1000 ≤ Y) : exp (-Y/3) ≤ 1/100 := by
  rw [show -Y/3 = -(Y/3) by ring,exp_neg,inv_eq_one_div]
  gcongr
  linarith [add_one_le_exp (Y/3)]

namespace Room
variable (rm : Room P F H)
include rm

theorem total (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y) :
    0.9*passingRate S₀*P.card^2 ≤ ((pass F S₀ P).card:ℝ) ∧
      ((pass F S₀ P).card:ℝ) ≤ 1.1*passingRate S₀*P.card^2 := by
  have h := plain (rm := rm) hh hy hr (Subset.refl _)
  have hp : 0 ≤ passingRate S₀*P.card^2 := by have := omega_pos S₀; positivity
  have he := mul_le_mul_of_nonneg_right (tiny_error (hy.lower rm.min)) hp
  constructor <;> linarith [h.lower,h.upper]

def centers (F : StableField) (S₀ T₀ : Finset (Place F.K)) (U : Finset ℂ) (s : Segment) :=
  U.filter fun z => Pass F S₀ (s.1,z) ∧ Pass F T₀ (s.2,z)

theorem common_sum (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hf : Half F S₀ T₀) (he : E ⊆ P ×ˢ P) (hu : U ⊆ P) :
    let B := T₀.image F.mirror.act
    Estimate (∑ s ∈ E, ((centers F T₀ B U s).card:ℝ))
      (E.card*U.card) (passingRate T₀ ^ 2) (exp (-Y/3)*P.card^3) := by
  have hr' := hr
  rw [hf.full] at hr'
  have h := three (rm := rm) hh hy hr' hf.separate he hu
  rw [← hf.full,half_model hf,sum_product] at h
  have e (s : Segment) :
      (∑ z ∈ U, legs F T₀ (T₀.image F.mirror.act) (s,z)) =
        ((centers F T₀ (T₀.image F.mirror.act) U s).card:ℝ) := by
    unfold centers
    rw [← sum_boole]
    refine sum_congr rfl fun z _ => ?_
    simp only [legs,value_pass]
    split_ifs <;> simp_all
  simpa only [e] using h
end Room

end Wide

end Signal
end Erdos89.Rotation

end
