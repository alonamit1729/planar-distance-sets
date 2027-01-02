module

public import Erdos89.PrimeAbundance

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

theorem tiled_nonneg (ht : Local.Tiled D K) : 0 ≤ K := by
  induction ht with
  | rect => norm_num
  | empty => exact le_rfl
  | join _ _ _ h₁ h₂ => exact add_nonneg h₁ h₂
  | mono _ h h' => exact h'.trans h

theorem tiled_bound {w : Segment → ℝ}
    (hμ : 0 ≤ μ) (hm : 0 ≤ M₀)
    (h : ∀ U ⊆ P, ∀ V ⊆ P, Estimate (∑ s ∈ U ×ˢ V, w s) (U.card*V.card) μ M₀)
    (ht : Local.Tiled D K) (hd : D ⊆ P ×ˢ P) :
    Estimate (∑ s ∈ D, w s) D.card μ (K*M₀) := by
  induction ht with
  | rect U V =>
    rw [card_product,Nat.cast_mul,one_mul]
    obtain h₁|h₁ := U.eq_empty_or_nonempty
    · simp [Estimate,h₁,mul_nonneg hμ hm]
    obtain h₂|h₂ := V.eq_empty_or_nonempty
    · simp [Estimate,h₂,mul_nonneg hμ hm]
    have hs (x y : ℂ) (hx : x ∈ U) (hy : y ∈ V) : x ∈ P ∧ y ∈ P :=
      mem_product.mp (hd (show (x,y) ∈ U ×ˢ V from mem_product.mpr ⟨hx,hy⟩))
    exact h U (fun x hx => (hs x _ hx h₂.choose_spec).1)
      V (fun y hy => (hs _ y h₁.choose_spec hy).2)
  | empty => simp [Estimate]
  | @join D E x y ht₁ ht₂ hde ih₁ ih₂ =>
    have hh := add_le_add (ih₁ (subset_union_left.trans hd)) (ih₂ (subset_union_right.trans hd))
    unfold Estimate
    rw [sum_union hde,card_union_of_disjoint hde,Nat.cast_add,add_mul,
      add_sub_add_comm]
    exact (abs_add_le _ _).trans (hh.trans (le_of_eq (by ring)))
  | mono _ h ih => exact (ih hd).weaken hμ (mul_le_mul_of_nonneg_right h hm)

theorem tiled_sieve (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (ht : Local.Tiled D K) (hd : D ⊆ P ×ˢ P) :
    Estimate (∑ s ∈ D, value F a S₀ s) D.card (model a S₀)
      (K*(exp (-Y/3)*(P.card:ℝ)^2)) := by
  refine tiled_bound (model_pos ..).le (by positivity) ?_ ht hd
  intro U hu V hv
  apply (Room.sieve (rm:=rm) hh hy hr ha ha' hu hv).weaken (model_pos ..).le
  have hv₁ : √(U.card:ℝ)*√(V.card:ℝ) ≤ P.card := by
    rw [← sqrt_mul (Nat.cast_nonneg _),← sqrt_sq (Nat.cast_nonneg P.card),
      sq (P.card:ℝ)]
    exact sqrt_le_sqrt (mul_le_mul (Nat.cast_le.mpr (card_le_card hu))
      (Nat.cast_le.mpr (card_le_card hv)) (by positivity) (by positivity))
  rw [mul_assoc,sq]
  gcongr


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

theorem squares_blocks (j : ℕ) (hy : 1000 ≤ Y)
    (ht : PrimeMass.threshold F (delta F.K) ≤ Y)
    (hr : ∀ p ∈ S₀, Y < log (primeSize p) ∧ log (primeSize p) ≤ 2^j*Y) :
    ∑ p ∈ S₀, chance p ^ 2 ≤ exp (15-Y) := by
  induction j generalizing S₀ Y with
  | zero =>
    have he : S₀ = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      obtain ⟨h₁,h₂⟩ := hr _ hp
      simp only [pow_zero,one_mul] at h₂
      exact h₁.not_ge h₂
    rw [he,sum_empty]; positivity
  | succ j ih =>
    let f (p : Place F.K) := log (primeSize p) ≤ 2*Y
    have hb : ∀ p ∈ S₀.filter f, Y ≤ log (primeSize p) ∧ log (primeSize p) ≤ 2*Y :=
      fun p hp => ⟨(hr _ (mem_filter.mp hp).1).1.le,(mem_filter.mp hp).2⟩
    have bl : Block (S₀.filter f) Y :=
      ⟨hy,hb,vol_band le_rfl (by linarith) ht hb⟩
    have hd : ∀ p ∈ S₀.filter (fun p => ¬f p),
        2*Y < log (primeSize p) ∧ log (primeSize p) ≤ 2^j*(2*Y) := by
      intro p hp
      rw [← mul_assoc,← pow_succ]
      exact ⟨lt_of_not_ge (mem_filter.mp hp).2,(hr _ (mem_filter.mp hp).1).2⟩
    rw [← sum_filter_add_sum_filter_not S₀ f]
    have he : exp (15-2*Y) ≤ exp (14-Y) := exp_le_exp.mpr (by linarith)
    refine (add_le_add bl.squares (ih (by linarith) (by linarith) hd)).trans ?_
    rw [show 15-Y = 14-Y+1 by ring,exp_add]
    nlinarith [add_one_le_exp 1,exp_pos (14-Y)]

theorem chance_square (hi : Interval S₀ Λ Y) (hl : 0 ≤ Λ) :
    ∑ p ∈ S₀, chance p ^ 2 ≤ exp (15-Y) := by
  obtain ⟨j,_,hj⟩ := hi.depth hl
  exact squares_blocks _ hi.start hi.good hj

def hitList (F : StableField) (S₀ : Finset (Place F.K)) (s : Segment) :=
  S₀.filter (Hit F s)

theorem value_eq (F : StableField) (a : ℝ) (S₀ : Finset (Place F.K)) (s : Segment) :
    value F a S₀ s = (1-a)^(hitList F S₀ s).card := by
  rw [← prod_const,hitList,prod_filter]
  apply prod_congr rfl
  intro p _
  simp only [Bonferroni.scale,mark]
  split_ifs <;> simp

theorem val_nonneg (F : StableField) (ha : a ≤ 1) (S₀ : Finset (Place F.K)) (s : Segment) :
    0 ≤ value F a S₀ s := by rw [value_eq]; exact pow_nonneg (by linarith) _

theorem val_sub (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hs : T₀ ⊆ S₀) (s : Segment) :
    value F a S₀ s ≤ value F a T₀ s := by
  rw [value_eq,value_eq]
  exact pow_le_pow_of_le_one (by linarith) (by linarith)
    (card_le_card (filter_subset_filter _ hs))

theorem half_eq (F : StableField) (S₀ : Finset (Place F.K)) (s : Segment) :
    value F 0.5 S₀ s = exp (-(log 2 * (hitList F S₀ s).card)) := by
  rw [value_eq,mul_comm,exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2),← inv_pow]
  norm_num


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

theorem value_test (rm : Room P F H) (hh : Ample P H)
    (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hi : logN I₀.val ≤ L P.card/32) (hf : Free I₀ S₀) :
    ∑ s ∈ P ×ˢ P, rm.test I₀ s * value F a S₀ s ≤
      (model a S₀*P.card^2) * exp (71*H^2) * (sizeI I₀)⁻¹ := by
  have hs := (rm.extra_sieve hh hy hr ha ha' hf hi
    (Subset.refl _) (Subset.refl _)).upper
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hs
  have hp : 0 ≤ model a S₀ := (model_pos ..).le
  change _ ≤ model a S₀ * _ at hs
  apply hs.trans
  have h : 1.05*exp (70*H^2) + exp (-Y/3) ≤ exp (71*H^2) := by
    rw [show 71*H^2 = H^2+70*H^2 by ring,exp_add]
    have he : 3 ≤ exp (H^2) := by nlinarith [rm.min,add_one_le_exp (H^2)]
    have he' : 1 ≤ exp (70*H^2) := one_le_exp_iff.mpr (by positivity)
    nlinarith [tiny_error (hy.lower rm.min)]
  have := sizeI_pos I₀
  linarith [mul_le_mul_of_nonneg_left (all_test rm hh hi) hp,
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ model a S₀*P.card^2*(sizeI I₀)⁻¹)]


theorem hit_dvd (rm : Room P F H) (hy : High H Y) (hp : Y < log (primeSize p₀))
    (hs : s ∈ P ×ˢ P) (hh : Hit F s p₀) :
    p₀.asIdeal ∣ principal (rm.integer s) := by
  by_cases hn : vec s = 0
  · exact Ideal.dvd_span_singleton.mpr (by
      have he : rm.clearedVec s = 0 := by rw [Room.clearedVec,dil,hn,mul_zero]
      rw [Room.integer,he,show reprZ F 0 = 0 by simpa using reprZ_nat F 0]
      exact Ideal.zero_mem _)
  have h := hh.resolve_left hn
  rw [intact rm hy hs hn hp,carrierI_val (whole_in (whole_vec rm hs))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (rm.common_pos hs).ne') hn)] at h
  have hz : rm.integer s ≠ 0 := reprZ_ne (whole_in (whole_vec rm hs))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (rm.common_pos hs).ne') hn)
  simpa only [pow_one] using (ord_ge p₀ (Lattice.principal_ne.mpr hz) (m:=1)).mp (by exact_mod_cast h)

def pair (F : StableField) (p : Place F.K) := ({F.mirror.act p,p} : Finset (Place F.K))

theorem pair_sub (h : Paired F S₀) (hp : p₀ ∈ S₀) : pair F p₀ ⊆ S₀ := by
  simp only [pair,insert_subset_iff,singleton_subset_iff]
  exact ⟨h.stable _ hp,hp⟩

theorem pair_value (hp : F.mirror.act p₀ ≠ p₀) :
    price (pair F p₀) = 2*log (primeSize p₀) ∧
    volume (pair F p₀) = 2*chance p₀ ∧
    (sizeI (packet (pair F p₀) 1))⁻¹ = chance p₀^2 := by
  have he : price (pair F p₀) = 2*log (primeSize p₀) := by
    simp [price,pair,hp,F.mirror.size,two_mul]
  refine ⟨he,?_,?_⟩
  · simp [volume,pair,chance,hp,F.mirror.size,two_mul]
  rw [packet_size,he,Nat.cast_one,one_mul,two_mul,exp_add,exp_log (primeSize_pos _),
    chance,inv_pow,sq]

theorem packet_free {A : Finset (Place F.K)} (hd : Disjoint A S₀) : Free (packet A 1) S₀ := by
  intro p hp
  change IsCoprime (factors A ^ 1) _
  rw [pow_one]
  exact (other_prime (disjoint_right.mp hd hp)).symm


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

def Double (F : StableField) (s : Segment) (p : Place F.K) :=
  Hit F s p ∧ Hit F s (F.mirror.act p)

def Single (F : StableField) (S₀ : Finset (Place F.K)) (s : Segment) :=
  ∀ p ∈ S₀, ¬Double F s p

theorem double_one (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (ht : Paired F S₀) (hp : p₀ ∈ S₀) :
    ∑ s ∈ P ×ˢ P with Double F s p₀, value F 0.5 S₀ s ≤
      model 0.5 S₀ * P.card^2 * exp (1+71*H^2) * chance p₀^2 := by
  let A := pair F p₀
  let B := S₀ \ A
  have hb : B ⊆ S₀ := sdiff_subset
  have hs : A ⊆ S₀ := pair_sub ht hp
  obtain ⟨he,he',hn⟩ := pair_value (ht.moved _ hp)
  have hi : logN (packet A 1).val ≤ L P.card/32 := by
    rw [packet_log,he]
    have h := (hr p₀ hp).2
    unfold limit at h
    have h' : 0 ≤ L P.card := le_trans (by positivity) hh
    linarith
  have hf : Free (packet A 1) B := packet_free (disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
  have hu := value_test rm hh hy (hr.mono hb) (by norm_num : (0:ℝ) ≤ 0.5)
    (by norm_num) hi hf
  have hm : model 0.5 B ≤ model 0.5 S₀ * exp 1 := by
    have he₁ : volume B + volume A = volume S₀ := sum_sdiff hs
    unfold model
    rw [← exp_add,exp_le_exp]
    change volume A = _ at he'
    linarith [(chance_range p₀).2]
  refine le_trans ?_ (hu.trans ?_)
  · rw [sum_filter]
    apply sum_le_sum
    intro s hs'
    split_ifs with hd
    · have h : rm.test (packet A 1) s = 1 := by
        apply if_pos
        apply Ideal.dvd_span_singleton.mp
        apply packet_iff.mpr
        intro q hq
        rw [pow_one]
        have h' : Hit F s q := by
          rcases mem_insert.mp hq with rfl|hj
          · exact hd.2
          rw [mem_singleton.mp hj]
          exact hd.1
        exact hit_dvd rm hy (hr _ (hs hq)).1 hs' h'
      rw [h,one_mul]
      exact val_sub (by norm_num) (by norm_num) hb _
    exact mul_nonneg (rm.test_nonneg ..) (val_nonneg _ (by norm_num) _ _)
  rw [hn,exp_add]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (by positivity)) (exp_pos _).le)
    (sq_nonneg _)).trans (le_of_eq (by ring))

theorem double_loss (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (ht : Paired F S₀) :
    ∑ s ∈ P ×ˢ P with ¬Single F S₀ s, value F 0.5 S₀ s ≤
      model 0.5 S₀ * P.card^2 * exp (-Y/2) := by
  have hl : 0 ≤ L P.card := le_trans (by positivity) hh
  have hw := model_pos 0.5 S₀
  calc
    _ ≤ ∑ p ∈ S₀, ∑ s ∈ P ×ˢ P with Double F s p, value F 0.5 S₀ s := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun s hs => ?_
      have h (p : Place F.K) (_ : p ∈ S₀) :
          0 ≤ if Double F s p then value F 0.5 S₀ s else 0 := by
        split_ifs
        · exact val_nonneg _ (by norm_num) _ _
        exact le_rfl
      by_cases hn : ¬Single F S₀ s
      · rw [if_pos hn]
        unfold Single at hn
        push Not at hn
        obtain ⟨p,hp,hp'⟩ := hn
        simpa only [if_pos hp'] using single_le_sum h hp
      rw [if_neg hn]
      exact sum_nonneg h
    _ ≤ ∑ p ∈ S₀, model 0.5 S₀ * P.card^2 * exp (1+71*H^2) * chance p^2 :=
      sum_le_sum fun _ hp => double_one rm hh hy hr ht hp
    _ ≤ _ := by
      rw [← mul_sum,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (mul_le_mul_of_nonneg_left (chance_square (rm.interval hy hr) hl) (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]
      unfold High at hy
      nlinarith [rm.min,sq_nonneg (H^2-2)]


end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
