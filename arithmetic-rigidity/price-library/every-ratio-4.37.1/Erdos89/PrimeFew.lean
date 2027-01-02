module

public import Erdos89.SegmentDiscard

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

def Outside (sh : Scene P F b X) (m : ℕ) (s : Segment) :=
  ∃ T : Finset (Place F.K), eligible sh 0.07 T ∧ ¬fills sh 0.07 m T ∧
    pop (label F m T) P ≤ cutoff 0.07 X P.card ∧ label F m T s.1 = label F m T s.2

def Squared (sh : Scene P F b X) (s : Segment) :=
  ∃ p : Place F.K, eligible sh 0.07 {p} ∧ fills sh 0.07 2 {p} ∧
    exp (2 * price {p}) ≤ cutoff 0.07 X P.card ∧ label F 2 {p} s.1 = label F 2 {p} s.2

theorem bad_packets (h : Screen s₀ 0.07) (hm : 0 < m) (hd : D ⊆ P ×ˢ P)
    (he : ∀ s ∈ D, Outside s₀ m s) :
    (D.card:ℝ) ≤ dust 0.06 X * (P.card:ℝ)^2 := by
  unfold Outside at he
  choose! f hf hh hk hs using he
  let I := D.image f
  have ht : ∀ T ∈ I, eligible s₀ 0.07 T ∧ ¬fills s₀ 0.07 m T ∧
      pop (label F m T) P ≤ cutoff 0.07 X P.card := by
    intro T hT
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hT
    exact ⟨hf _ ht,hh _ ht,hk _ ht⟩
  have hp := h.bad (fun _ hi => (ht _ hi).1) hm (fun _ hi => (ht _ hi).2.1)
    (fun _ hi => (ht _ hi).2.2)
  rw [show (0.07:ℝ) - 0.01 = 0.06 by norm_num] at hp
  refine le_trans ?_ hp
  refine cover_sum (fun s T => label F m T s.1 = label F m T s.2)
    (fun s hh => ⟨_,mem_image_of_mem f hh,hs s hh⟩) _ ?_
  exact fun _ _ _ hu hh => Nat.cast_le.mpr (card_le_card
    fun _ h => mem_filter.mpr ⟨hd (hu h),hh _ h⟩)

theorem cutoff_le (a X : ℝ) (n : ℕ) : cutoff a X n ≤ n :=
  mul_le_of_le_one_right (Nat.cast_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le))

theorem singleton_price (p : Place F.K) : price {p} = log (primeSize p) := sum_singleton ..

theorem square_card (h : Screen s₀ 0.07) (hf : fills s₀ 0.07 2 {p₀}) :
    ((hits (label F 2 {p₀}) P P).card:ℝ) ≤
      budget X ^2 * (P.card:ℝ)^2 * ((prime p₀:ℝ)⁻¹)^2 := by
  let f := label F 2 {p₀}
  have hb := h.reg.hits (admits_residue _) (show P ⊆ P from Subset.rfl)
    (show P ⊆ P from Subset.rfl) (r₀ := f)
  have ht := h.rich hf
  rw [singleton_price,Nat.cast_ofNat,show (2:ℝ) = (↑(2:ℕ):ℝ) by norm_num,exp_nat_mul,
    exp_log (primeSize_pos _)] at ht
  have hl := (pow_le_pow_left₀ (Counting.rat_pos p₀).le (Counting.rat_size _) 2).trans ht
  have hu := pop_pos f s₀.small.nonempty
  have hp := Counting.rat_pos p₀
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans ?_
  change ((hits f P P).card:ℝ) * (budget X * pop f P) ≤ _
  have hh := h.reg.pos
  have he := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ budget X * pop f P)
  exact he.trans_eq (by field_simp)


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

theorem scene_price (s : Scene P F b X) (hh : exp (2*price {p₀}) ≤ cutoff a X P.card) :
    log (prime p₀) ≤ exp (b*X) := by
  have hp := Counting.rat_pos p₀
  rw [singleton_price] at hh
  have ht : exp (2 * log (primeSize p₀)) ≤ big b X :=
    (hh.trans (cutoff_le ..)).trans (le_trans
      (by linarith [Nat.cast_nonneg (α := ℝ) P.card]) s.total.le)
  exact (log_le_log hp (Counting.rat_size _)).trans (by
    linarith only [Counting.log_prime p₀,exp_le_exp.mp ht])

theorem lower_error (s : Scene P F b X) (he : eligible s a {p₀}) :
    big a X ≤ prime p₀ :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr ((he.valid p₀ (mem_singleton_self _)).lower))

theorem prime_bound (s : Scene P F b X) (hh : ∀ p ∈ S₀, log (prime p) ≤ exp (b*X)) :
    ∑ p ∈ S₀, (prime p:ℝ)⁻¹ ≤ (12+8*(b*X+1))*exp (0.00001*X) := by
  refine (Counting.prime_sum (exp_pos _).le hh).trans ?_
  have hx := mul_nonneg (show 0 ≤ b by linarith [s.large]) s.xp
  have hl : log (exp (b*X) + 1) ≤ b*X+1 := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    rw [exp_add]
    linarith only [one_le_exp_iff.mpr hx,mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (b*X)).le]
  exact mul_le_mul (by linarith) s.deg (Nat.cast_nonneg _) (by positivity)

theorem square_sum (s : Scene P F b X)
    (he : ∀ p ∈ S₀, eligible s 0.07 {p}) (hh : ∀ p ∈ S₀, log (prime p) ≤ exp (b*X)) :
    ∑ p ∈ S₀, ((prime p:ℝ)⁻¹)^2 ≤ (12+8*(b*X+1))*exp (0.00001*X) * dust 0.07 X := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (prime_bound s hh) (dust_pos ..).le)
  rw [Finset.sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [sq,dust_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (big_pos' ..) (lower_error _ (he p hp))) (by positivity)

theorem square_bad (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (D : Finset Segment), D ⊆ P ×ˢ P → (∀ s ∈ D, Squared sh s) →
        (D.card:ℝ) ≤ dust 0.06 X * (P.card:ℝ)^2 := by
  have h : ∀ᶠ X in atTop, (budget X ^2 * ((12+8*(b*X+1))*exp (0.00001*X))) *
      dust 0.07 X ≤ dust 0.06 X := by unfold budget; tower_bound
  filter_upwards [h,ready_screen (a := 0.07) le_rfl (by norm_num)] with X hx hR
  intro P F sh D hd he
  rcases D.eq_empty_or_nonempty with he'|⟨s,hs⟩
  · rw [he',card_empty,Nat.cast_zero]; exact mul_nonneg (dust_pos ..).le (sq_nonneg _)
  have : Nonempty (Place F.K) := ⟨(he _ hs).choose⟩
  unfold Squared at he
  choose! f hf hh hk hs using he
  let I := D.image f
  have ht : ∀ p ∈ I, eligible sh 0.07 {p} ∧ fills sh 0.07 2 {p} ∧ log (prime p) ≤ exp (b*X) := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact ⟨hf _ ht,hh _ ht,scene_price sh (hk _ ht)⟩
  have hu := square_sum sh (fun _ h => (ht _ h).1) (fun _ h => (ht _ h).2.2)
  have hl := mul_le_mul_of_nonneg_right hx (sq_nonneg (P.card:ℝ))
  refine le_trans ?_ hl
  have hj := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ budget X^2 * (P.card:ℝ)^2)
  refine le_trans ?_ (hj.trans_eq (by ring))
  rw [Finset.mul_sum]
  refine cover_sum (fun s p => label F 2 {p} s.1 = label F 2 {p} s.2)
    (fun s hh => ⟨_,mem_image_of_mem f hh,hs s hh⟩) _ ?_
  intro p hp V hv hv'
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans (square_card (hR P F b sh) (ht _ hp).2.1)
  exact fun _ h => mem_filter.mpr ⟨hd (hv h),hv' _ h⟩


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

structure Safe (sh : Scene P F b X) (s : Segment) : Prop where
  off : s ∈ P.offDiag
  clean : Clean sh (vec s)
  first : ¬ Outside sh 1 s
  second : ¬ Outside sh 2 s
  square : ¬ Squared sh s

theorem safe_discard (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (D : Finset Segment), D ⊆ P.offDiag → (∀ s ∈ D, ¬ Safe sh s) →
        (D.card:ℝ) ≤ dust 0.007 X * (P.card:ℝ)^2 := by
  have h₁ : ∀ᶠ X in atTop, 4 * dust 0.008 X ≤ dust 0.007 X := by tower_bound
  filter_upwards [h₁,square_bad b,clean_pairs,ready_screen (a := 0.07) le_rfl (by norm_num)]
    with X h₁ hs hc hh
  intro P F sh D hd he
  let r := dust 0.008 X * (P.card:ℝ)^2
  let t := dust 0.06 X * (P.card:ℝ)^2
  have hp := hd.trans product_off
  refine le_trans (b := r + (t + (t+t))) ?_ ?_
  · refine either_count (fun s => ¬ Clean sh (vec s))
      (fun s => Outside sh 1 s ∨ Outside sh 2 s ∨ Squared sh s)
      (fun A ha => hc P F b sh _ (ha.trans hd)) ?_ ?_
    · intro A ha ht
      refine either_count (Outside sh 1) (fun s => Outside sh 2 s ∨ Squared sh s)
        (fun B hb => bad_packets (hh P F b sh) (by decide) (hb.trans (ha.trans hp))) ?_ ht
      exact fun B hb => either_count (Outside sh 2) (Squared sh)
        (fun C hc => bad_packets (hh P F b sh) (by decide) (hc.trans (hb.trans (ha.trans hp))))
        (fun C hc => hs P F sh _ (hc.trans (hb.trans (ha.trans hp))))
    intro p h
    by_contra! ht
    exact he _ h ⟨hd h,ht.1,ht.2.1,ht.2.2.1,ht.2.2.2⟩
  · have ht : t ≤ r := mul_le_mul_of_nonneg_right
      (dust_anti sh.xp (by norm_num)) (sq_nonneg _)
    have hp : 4*r ≤ dust 0.007 X * (P.card:ℝ)^2 :=
      (mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
    linarith only [ht,hp]

theorem supported (sh : Scene P F b X) (hs : s ∈ P.offDiag) :
    label F m T₀ s.1 = label F m T₀ s.2 ↔ ∀ p ∈ T₀, (m:ℤ) ≤ step F (vec s) p := by
  obtain ⟨hl,hr,hn⟩ := mem_offDiag.mp hs
  rw [eq_comm,label_eq (sh.inP _ hr) (sh.inP _ hl) hn.symm]
  rfl

theorem Safe.paid (h : Safe s₀ s) (hm : m = 1 ∨ m = 2)
    (he : eligible s₀ 0.07 T₀) (hd : ∀ p ∈ T₀, (m:ℤ) ≤ step F (vec s) p)
    (hl : pop (label F m T₀) P ≤ cutoff 0.07 X P.card) : fills s₀ 0.07 m T₀ := by
  by_contra hh
  have ho : Outside s₀ m s := ⟨_,he,hh,hl,(supported s₀ h.off).mpr hd⟩
  rcases hm with rfl|rfl
  · exact h.first ho
  exact h.second ho

theorem Safe.singular (h : Safe s₀ s) (he : eligible s₀ 0.07 {p₀})
    (hd : 2 ≤ step F (vec s) p₀) (hf : fills s₀ 0.07 2 {p₀}) :
    cutoff 0.07 X P.card < exp (2 * price {p₀}) := by
  apply lt_of_not_ge
  exact fun hq => h.square ⟨_,he,hf,hq,(supported s₀ h.off).mpr (by simpa)⟩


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

theorem rot_in (sh : Scene P F b X) (hc : c ∈ Motion.all P) : rotation c ∈ F.K := by
  obtain ⟨hl,hr,_⟩ := mem_comparisons.mp hc
  exact F.K.div_mem (in_K (whole_in (sh.segment_whole (vec_mem' hr))))
    (in_K (whole_in (sh.segment_whole (vec_mem' hl))))

theorem rot_vec (hc : c ∈ Motion.all P) : rotation c * vec c.1 = vec c.2 :=
  div_mul_cancel₀ _ (vec_ne_zero (mem_comparisons.mp hc).1)

theorem rot_order (sh : Scene P F b X) (hc : c ∈ Motion.all P) (p : Place F.K) :
    step F (rotation c) p = step F (vec c.2) p - step F (vec c.1) p := by
  have hl := (mem_comparisons.mp hc).1
  rw [eq_sub_iff_add_eq,← step_mul (rot_in sh hc)
    (in_K (whole_in (sh.segment_whole (vec_mem' hl)))) (nz_of_unit (Motion.unit hc))
    (vec_ne_zero hl),rot_vec hc]

theorem negative_on (sh : Scene P F b X) (hc : c ∈ Motion.all P)
    (hx : x ∈ domain P (ofPair c)) (hy : y ∈ domain P (ofPair c)) (he : x ≠ y)
    (p : Place F.K) : -step F (rotation c) p ≤ step F (x-y) p := by
  have hh : rotation c * (x-y) ∈ P-P := by
    rw [show rotation c * (x-y) = (ofPair c).act x - (ofPair c).act y by
      rw [rotation,act,act];ring]
    exact sub_mem_sub (mem_domain.mp hx).2 (mem_domain.mp hy).2
  have hf := whole_in (sh.segment_whole hh)
  have ht := nz_of_unit (Motion.unit hc)
  have hz := sub_ne_zero.mpr he
  have h := step_ge hf (mul_ne_zero ht hz) p
  rw [step_mul (rot_in sh hc) (F.K.sub_mem (in_K (sh.inP _ (mem_domain.mp hx).1))
    (in_K (sh.inP _ (mem_domain.mp hy).1))) ht hz] at h
  omega

structure Heavy (sh : Scene P F b X) (c : Comparison) : Prop where
  pair : c ∈ Motion.all P
  source : Safe sh c.1
  many : big 0.09 X ≤ mass P (ofPair c)

structure Screening (s : Scene P F b X) : Prop where
  screen : Screen s 0.07
  margin : budget X ^ 2 / big 0.09 X ≤ dust (0.07+0.008) X

theorem screening : ∀ᶠ X in atTop,
    ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : Scene P F b X), Screening sh := by
  have hh : ∀ᶠ X in atTop, budget X ^ 2 / big 0.09 X ≤ dust (0.07+0.008) X := by
    unfold budget; tower_bound
  filter_upwards [ready_screen (a := 0.07) le_rfl (by norm_num),hh] with X h h' P F b sh
  exact ⟨h P F b sh,h'⟩

theorem Heavy.ratio (h : Heavy s₀ c) (p : Place F.K) :
    -step F (rotation c) p ≤ step F (vec c.1) p := by
  have ht := s₀.segment_whole (vec_mem' (mem_comparisons.mp h.pair).2.1)
  have hn := vec_ne_zero (mem_comparisons.mp h.pair).2.1
  rw [rot_order s₀ h.pair]
  have := step_ge (whole_in ht) hn p
  omega

theorem Heavy.bound (h : Heavy s₀ c) (sc : Screening s₀)
    (hd : ∀ p ∈ T₀, (m:ℤ) ≤ -step F (rotation c) p) :
    budget X * pop (label F m T₀) P ≤ cutoff 0.07 X P.card := by
  have hh := sc.screen.classes (domain_sub P (ofPair c))
    (fun _ hx _ hy he p hp => (hd p hp).trans (negative_on s₀ h.pair hx hy he p))
  have hw := (mul_le_mul_of_nonneg_right h.many (pop_nonneg _ _)).trans hh
  unfold cutoff
  refine le_trans ?_ (mul_le_mul_of_nonneg_left sc.margin (Nat.cast_nonneg _))
  rw [← mul_div_assoc,le_div_iff₀ (big_pos' ..)]
  linarith only [mul_le_mul_of_nonneg_left hw sc.screen.reg.pos.le]

theorem Heavy.packet (h : Heavy s₀ c) (sc : Screening s₀) (hm : m = 1 ∨ m = 2)
    (he : eligible s₀ 0.07 T₀) (hd : ∀ p ∈ T₀, (m:ℤ) ≤ -step F (rotation c) p) :
    fills s₀ 0.07 m T₀ ∧ exp (m * price T₀) ≤ cutoff 0.07 X P.card := by
  have ht := h.bound sc hd
  have hf := h.source.paid hm he (fun _ hp => (hd _ hp).trans (h.ratio _))
    ((le_mul_of_one_le_left (pop_nonneg ..) sc.screen.reg.cost).trans ht)
  exact ⟨hf,(sc.screen.rich hf).trans ht⟩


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

theorem short_band (hC : SparseCount C) (hc : 0 ≤ C) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (S : Finset Comparison), S ⊆ Motion.all P →
      (∀ c ∈ S, mass P (ofPair c) ≤ big 0.09 X) →
      (S.card:ℝ) ≤ exp (0.10*X) * (P.card:ℝ)^3 := by
  have hh : ∀ᶠ X : ℝ in atTop, 8 * C * (1 + exp (0.09*X)) ≤ exp (0.10*X) := by
    with_reducible bounded_rate
  filter_upwards [hh,eventually_ge_atTop 0] with X hh hx P S hs hm
  have hp : 2 ≤ big 0.09 X := by
    unfold big; linarith only [add_one_le_exp (exp (0.09*X)),
      one_le_exp_iff.mpr (by positivity : 0 ≤ 0.09*X)]
  have ht := hC.cost_band hc hs le_rfl hp (fun _ h => ⟨mass_lower (hs h), hm _ h⟩)
  unfold big at ht; rw [log_exp] at ht
  refine ht.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (P.card:ℝ)^3),
    (by positivity : 0 ≤ 8*C*(P.card:ℝ)^3*log 2)]

theorem record_flip (sh : Scene P F b X) :
    Records sh Z (F.mirror.act p₀) ↔ Records sh Z p₀ := by
  rw [Records,Records,excluded_flip,mirror_prime]

theorem record_mono (sh : Scene P F b X) (hz : Z ≤ T) (h : Records sh Z p₀) :
    Records sh T p₀ := h.imp_right fun hh => hh.trans hz

theorem amp_le (h : exp (a*X) ≤ log (prime p₀)) : amp a X ≤ prime p₀ :=
  Nat.ceil_le.mpr ((exp_le_exp.mpr h).trans_eq (exp_log (Counting.rat_pos _)))

theorem amp_mono (hx : 0 ≤ X) (ha : a ≤ d) : amp a X ≤ amp d X :=
  Nat.ceil_mono (exp_le_exp.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hx)))

def Outer (sh : Scene P F b X) (p : Place F.K) := ¬ Records sh (exp (0.1*X)) p

theorem Outer.large (h : Outer s₀ p₀) : amp 0.1 X ≤ prime p₀ :=
  amp_le (le_of_not_ge fun hh => h (.inr hh))

theorem Outer.plain (h : Outer s₀ p₀) : p₀ ∉ excluded s₀ := fun hh => h (.inl hh)

theorem Outer.proper (h : Outer s₀ p₀) (hv : Clean s₀ v) (hp : p₀ ∈ supp F v) :
    ¬ Defect F v p₀ := fun hd => hv.proper
      ⟨_,h.large,(excluded_hit _ h.plain hv.integral hv.nz).mp hp,hd⟩

theorem Outer.unique (h : Outer s₀ p₀) (hv : Clean s₀ v) (hp : p₀ ∈ supp F v)
    (hq : q₀ ∈ supp F v) (he : prime p₀ = prime q₀) : p₀ = q₀ := by
  by_contra ht
  exact h.proper hv hp ⟨hp,.inr ⟨_,hq,he,ht⟩⟩

theorem Outer.good (h : Outer s₀ p₀) (hv : Clean s₀ v) (hp : p₀ ∈ supp F v) :
    Eligible F s₀.axis (amp 0.07 X) p₀ := by
  have ho := outside _ h.plain
  exact ⟨by_contra fun he => h.proper hv hp ⟨hp,.inl he⟩,
    ho.2,ho.1,(amp_mono s₀.xp (by norm_num)).trans h.large⟩

theorem len_pos (hx : 0 ≤ X) : 1 ≤ expLen X :=
  Nat.le_floor (by rw [Nat.cast_one]; exact one_le_exp_iff.mpr (by positivity))

theorem singleton_ok (h : Eligible F s₀.axis (amp a X) p₀) :
    eligible s₀ a {p₀} := by
  refine ⟨by simpa using len_pos s₀.xp,?_,by simpa⟩
  unfold Distinct; rw [coe_singleton]; exact Set.injOn_singleton _ _

theorem price_prime (h : Ideal.absNorm p₀.asIdeal = prime p₀) :
    price {p₀} = log (prime p₀) := by rw [singleton_price,primeSize,h]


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

theorem Heavy.source_hit (h : Heavy s₀ c) (hn : step F (rotation c) p₀ < 0) :
    p₀ ∈ supp F (vec c.1) := by
  have hv := h.source.clean
  exact (mem_supp hv.integral hv.nz).mpr ((by omega : 1 ≤ -step F (rotation c) p₀).trans
    (h.ratio _))

theorem Heavy.at_prime (h : Heavy s₀ c) (sc : Screening s₀) (ho : Outer s₀ p₀)
    (hn : step F (rotation c) p₀ < 0) :
    step F (rotation c) p₀ = -1 ∧ (prime p₀:ℝ) ≤ cutoff 0.07 X P.card := by
  have hg := ho.good h.source.clean (h.source_hit hn)
  have he := singleton_ok hg
  constructor
  · by_contra hh
    have hd : 2 ≤ -step F (rotation c) p₀ := by omega
    have ht := h.packet sc (m := 2) (.inr rfl) he (by simpa)
    exact (h.source.singular he (hd.trans (h.ratio _)) ht.1).not_ge (by simpa using ht.2)
  · have hd : 1 ≤ -step F (rotation c) p₀ := by omega
    have ht := h.packet sc (m := 1) (.inl rfl) he (by simpa)
    simpa only [Nat.cast_one,one_mul,price_prime hg.degree,exp_log (Counting.rat_pos _)] using ht.2

theorem Heavy.beyond (h : Heavy s₀ c) (sc : Screening s₀) (ho : Outer s₀ p₀)
    (hp : cutoff 0.07 X P.card < prime p₀) : step F (rotation c) p₀ = 0 := by
  rcases lt_trichotomy (step F (rotation c) p₀) 0 with hy|hy|hy
  · exact False.elim (hp.not_ge (h.at_prime sc ho hy).2)
  · exact hy
  have hn : step F (rotation c) (F.mirror.act p₀) < 0 := by
    rw [reverse_order s₀.nonreal (rot_in s₀ h.pair) (Motion.unit h.pair)]
    exact neg_neg_of_pos hy
  have ho' : Outer s₀ (F.mirror.act p₀) := fun hf => ho ((record_flip _).mp hf)
  have ht := (h.at_prime sc ho' hn).2
  rw [mirror_prime] at ht
  exact False.elim (hp.not_ge ht)

def channels (sh : Scene P F b X) :=
  (belowLog F.K (exp (b*X))).filter fun p => Outer sh p ∧
    Ideal.absNorm p.asIdeal = prime p ∧ (prime p:ℝ) ≤ cutoff 0.07 X P.card

theorem channel_iff :
    p₀ ∈ channels s₀ ↔ Outer s₀ p₀ ∧ Ideal.absNorm p₀.asIdeal = prime p₀ ∧
      (prime p₀:ℝ) ≤ cutoff 0.07 X P.card := by
  rw [channels,mem_filter,belowLog_iff,and_iff_right_iff_imp]
  intro h
  have hn : (P.card:ℝ) ≤ big b X :=
    le_trans (by linarith [Nat.cast_nonneg (α := ℝ) P.card]) s₀.total.le
  exact (log_le_iff_le_exp (Counting.rat_pos _)).mpr (h.2.2.trans ((cutoff_le ..).trans hn))

theorem channel_good (hp : p₀ ∈ channels s₀) : Eligible F s₀.axis (amp 0.07 X) p₀ := by
  have h := channel_iff.mp hp
  have ht := outside _ h.1.plain
  exact ⟨h.2.1,ht.2,ht.1,(amp_mono s₀.xp (by norm_num)).trans h.1.large⟩

def negative (sh : Scene P F b X) (u : ℂ) :=
  (channels sh).filter fun p => step F u p < 0

theorem Heavy.negative_iff (h : Heavy s₀ c) (sc : Screening s₀) :
    p₀ ∈ negative s₀ (rotation c) ↔ Outer s₀ p₀ ∧ step F (rotation c) p₀ < 0 := by
  rw [negative,mem_filter,channel_iff]
  refine ⟨fun hh => ⟨hh.1.1,hh.2⟩,fun hh => ⟨⟨hh.1,?_,(h.at_prime sc hh.1 hh.2).2⟩,hh.2⟩⟩
  exact (hh.1.good h.source.clean (h.source_hit hh.2)).degree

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

def agrees (F : StableField) (s : Segment) (p : Place F.K) :=
  label F 1 {p} s.1 = label F 1 {p} s.2

def markedAt (F : StableField) (U : Finset (Place F.K)) (s : Segment) :=
  U.filter (agrees F s)

theorem agrees_iff (sh : Scene P F b X) (hs : s ∈ P.offDiag) :
    agrees F s p₀ ↔ p₀ ∈ supp F (vec s) := by
  have hw := whole_in (sh.segment_whole (vec_mem' hs))
  rw [agrees, supported sh hs, mem_supp hw (vec_ne_zero hs)]
  simp

theorem joint_agrees (sh : Scene P F b X) (hs : s ∈ P ×ˢ P) :
    label F 1 T₀ s.1 = label F 1 T₀ s.2 ↔ ∀ p ∈ T₀, agrees F s p := by
  exact label_agrees (sh.inP _ (mem_product.mp hs).1) (sh.inP _ (mem_product.mp hs).2)

theorem sum_marks (hd : D ⊆ P ×ˢ P) (F : StableField) (I : Finset (Place F.K)) :
    ∑ s ∈ D, ((markedAt F I s).card:ℝ) ≤ ∑ p ∈ I, ((Signal.hits (label F 1 {p}) P P).card:ℝ) := by
  unfold markedAt
  simp_rw [← Finset.sum_boole]
  rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  rw [Finset.sum_boole]
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hd))

theorem observed_single (h : Screen s₀ a)
    (he : ∀ p ∈ T₀, Eligible F s₀.axis (amp a X) p)
    (hh : ∀ p ∈ T₀, (prime p:ℝ) ≤ cutoff a X P.card) :
    ∑ p ∈ T₀, ((Signal.hits (label F 1 {p}) P P).card:ℝ) ≤
      ((∑ p ∈ T₀, (prime p:ℝ)⁻¹) + dust (a-0.01) X) * (P.card:ℝ)^2 := by
  let f := fun p : Place F.K => ({p} : Finset (Place F.K))
  have hl : ∀ T ∈ T₀.image f, eligible s₀ a T := by
    intro T ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    exact singleton_ok (he p hp)
  have ht : ∀ T ∈ T₀.image f, exp (price T) ≤ cutoff a X P.card := by
    intro T hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    rw [show f p = {p} by rfl,price_prime (he _ hp).degree, exp_log (Counting.rat_pos _)]
    exact hh _ hp
  have hb := h.error hl ht (U := P) (V := P) Subset.rfl Subset.rfl
  rw [sum_image (by intro u _ v _; simp [f])] at hb
  rw [add_mul,Finset.sum_mul]
  refine le_trans ?_ (add_le_add_right hb _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [cost,packet_discrepancy,show f p = {p} by rfl,prod_singleton,primeSize,(he p hp).degree]
  linarith only [le_abs_self (((Signal.hits (label F 1 {p}) P P).card:ℝ) -
    (P.card:ℝ)*P.card*(prime p:ℝ)⁻¹)]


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

theorem sum_marks_le (hd : D ⊆ P ×ˢ P) (h : Screen s₀ 0.07) :
    ∑ s ∈ D, ((markedAt F (channels s₀) s).card:ℝ) ≤
      ((12+8*(b*X+1))*exp (0.00001*X) + 1) * (P.card:ℝ)^2 := by
  refine (sum_marks hd ..).trans ((observed_single h (fun _ hp => channel_good hp)
    (fun _ hp => (channel_iff.mp hp).2.2)).trans ?_)
  refine mul_le_mul_of_nonneg_right (add_le_add (prime_bound s₀ ?_) ?_) (sq_nonneg _)
  · intro p hp; exact belowLog_iff.mp (mem_filter.mp hp).1
  · exact exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le)

theorem high_cost (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (D : Finset Segment), D ⊆ P ×ˢ P →
      (∀ s ∈ D, expLen X < (markedAt F (channels sh) s).card) →
        (D.card:ℝ) ≤ exp (-0.003*X) * (P.card:ℝ)^2 := by
  have h : ∀ᶠ X : ℝ in atTop, (12+8*(b*X+1))*exp (0.00001*X)+1 ≤ exp (0.001*X) := by
    with_reducible bounded_rate
  filter_upwards [h, screening] with X hx ht P F sh D hd he
  have hh := (sum_marks_le hd (ht P F b sh).screen).trans
    (mul_le_mul_of_nonneg_right hx (sq_nonneg _))
  have hm : (D.card:ℝ) * exp (0.004*X) ≤ ∑ s ∈ D, ((markedAt F (channels sh) s).card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun s hs => (Nat.lt_of_floor_lt (he s hs)).le
  refine le_of_mul_le_mul_right ((hm.trans hh).trans_eq ?_) (exp_pos (0.004*X))
  rw [mul_right_comm (exp (-0.003*X)),← exp_add]
  ring_nf

structure Sound (sh : Scene P F b X) (s : Segment) : Prop where
  safe : Safe sh s
  low : (markedAt F (channels sh) s).card ≤ expLen X

theorem Heavy.ready (h : Heavy s₀ c) (he : Sound s₀ c.1) :
    eligible s₀ 0.07 (negative s₀ (rotation c)) := by
  have hv := he.safe.clean
  have ht : ∀ p ∈ negative s₀ (rotation c), p ∈ supp F (vec c.1) :=
    fun p hp => h.source_hit (mem_filter.mp hp).2
  refine ⟨le_trans (card_le_card ?_) he.low,?_,fun _ hp => channel_good (mem_filter.mp hp).1⟩
  · intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(agrees_iff s₀ he.safe.off).mpr (ht p hp)⟩
  · intro p hp q hq
    have ho := (channel_iff.mp (mem_filter.mp hp).1).1
    exact ho.unique hv (ht p hp) (ht q hq)

theorem Heavy.price_limit (h : Heavy s₀ c) (sc : Screening s₀) (he : Sound s₀ c.1) :
    fills s₀ 0.07 1 (negative s₀ (rotation c)) ∧
    price (negative s₀ (rotation c)) ≤ exp (b*X) := by
  have ht := h.packet sc (m := 1) (.inl rfl) (h.ready he) (fun p hp => by
    have hi : step F (rotation c) p < 0 := (mem_filter.mp hp).2; omega)
  refine ⟨ht.1,exp_le_exp.mp ?_⟩
  have hn : (P.card:ℝ) ≤ big b X :=
    le_trans (by linarith [Nat.cast_nonneg (α := ℝ) P.card]) s₀.total.le
  simpa only [big,Nat.cast_one,one_mul] using ht.2.trans ((cutoff_le ..).trans hn)


end Initial

end Signal
end Erdos89.Rotation

end
