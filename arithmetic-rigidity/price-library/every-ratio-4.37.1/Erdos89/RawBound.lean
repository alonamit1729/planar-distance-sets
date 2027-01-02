module

public import Erdos89.LastDouble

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

open Tilted
variable {Γ₀ Γ₁ : Finset Motion}

theorem corrected_bound {b : ℝ}
    (h : ∀ T ⊆ S₀, Paired F T → Single F T s → b ≤ value F 0.75 T s)
    (ht : Paired F S₀) :
    b ≤ value F 0.75 S₀ s + surcharge F S₀ s := by
  by_cases hn : Single F S₀ s
  · exact (h _ (Subset.refl _) ht hn).trans (le_add_of_nonneg_right (surcharge_nn ..))
  have he : (S₀.filter (Double F s)).Nonempty := by
    unfold Single at hn
    push Not at hn
    obtain ⟨p,hp,hd⟩ := hn
    exact ⟨p,mem_filter.mpr ⟨hp,hd⟩⟩
  obtain ⟨p,hp,hm⟩ := exists_max_image (S₀.filter (Double F s)) (fun q => log (primeSize q)) he
  have h₁ : Paired F (raiseTo S₀ (log (primeSize p))) := by
    refine ⟨fun q hq => mem_filter.mpr ⟨ht.stable _ (mem_filter.mp hq).1,?_⟩,
      fun _ hq => ht.moved _ (mem_filter.mp hq).1⟩
    rw [F.mirror.size]; exact (mem_filter.mp hq).2
  have h₂ : Single F (raiseTo S₀ (log (primeSize p))) s := by
    intro q hq hd
    exact (hm q (mem_filter.mpr ⟨(mem_filter.mp hq).1,hd⟩)).not_gt (mem_filter.mp hq).2
  refine (h _ (filter_subset _ _) h₁ h₂).trans ?_
  apply le_add_of_nonneg_of_le (val_nonneg _ (by norm_num) _ _)
  exact single_le_sum (f:=fun p => value F 0.75 (raiseTo S₀ (log (primeSize p))) s)
    (fun _ _ => val_nonneg _ (by norm_num) _ _) hp

theorem recentered_debt (rm : Room P F H) (hc : c ∈ All P) (o : Bool)
    (ha : Balanced F H (move o c).u r₀) (hu : Angle F (move o c).u) (z : ℂ)
    (he : ∀ p ∈ T₀, 3*H < log (primeSize p) ∧ step F (move o c).u p = 0)
    (ht : Paired F T₀) (hp : p₀ ∈ T₀)
    (hs : Single F T₀ (Prod.map (recenter o r₀ z) (recenter o r₀ z) c.1)) :
    score F (Prod.map (recenter o r₀ z) (recenter o r₀ z) c.1) p₀ ≤
      debt F (move (!o) c).u (F.mirror.act p₀) := by
  let t := Prod.map (recenter o r₀ z) (recenter o r₀ z) c.1
  have hn := vec_ne_zero (mem_comparisons.mp hc).1
  have ho := vec_in rm (off_sub _ (mem_comparisons.mp hc).1)
  have ht' : vec t ≠ 0 := by
    rw [show vec t = r₀ * twist o (vec c.1) from recenter_vec ..]
    exact mul_ne_zero ha.ne (twist_ne hn _)
  rw [score]
  split_ifs with hh
  · have h₁ := hh.resolve_left ht'
    have h₂ : ¬1 ≤ step F (vec t) (F.mirror.act p₀) := fun h => hs p₀ hp ⟨hh,Or.inr h⟩
    have hm := he _ (ht.stable p₀ hp)
    have hm' := hm.2
    rw [step_move rm hc] at hm'
    rw [recenter_step ha hu ho hn (he _ hp).1 (he _ hp).2] at h₁
    unfold t at h₂
    rw [recenter_step ha hu ho hn hm.1 hm.2] at h₂
    have hr : reflectPlace F (!o) (F.mirror.act p₀) = reflectPlace F o p₀ := by
      cases o
      · exact F.mirror.inv _
      rfl
    rw [debt,step_move rm hc,hr,if_pos (by omega)]
  exact Nat.zero_le _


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

open Tilted
variable {Γ₀ Γ₁ : Finset Motion}

def rawTotal (P : Finset ℂ) (F : StableField) (S₀ : Finset (Place F.K))
    (D : Finset Segment) (o : Bool) (g : Motion) :=
  ∑ c ∈ fiber o (raw P D) g, crossWeight F S₀ (!o) c

theorem raw_le (P : Finset ℂ) (D : Finset Segment) (o : Bool) (g : Motion) :
    rawTotal P F S₀ D o g ≤ occurrences P D o g := by
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) (fun _ _ => zed_le _ _ _)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact le_rfl

theorem raw_transfer (ctx : Conditions P F θ) (h : Abundant P F θ)
    (ha : Balanced F (exp (3*θ)) g.u r₀) (hu : Angle F g.u) (o : Bool) (k : ℕ) (z : ℂ) :
    rawTotal P F (tests P F θ) D o g ≤
      ∑ s ∈ (drawn o g D).image (Prod.map (recenter o r₀ z) (recenter o r₀ z)),
        (value F 0.75 (localTests F P θ g.u k) s + surcharge F (localTests F P θ g.u k) s) := by
  have hi := recenter_inj o ha.ne z
  have hs : (fiber o (raw P D) g).image Prod.fst ⊆ drawn o g D := by
    intro s hs
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hs
    obtain ⟨hca,hcg⟩ := mem_fiber.mp hc
    rw [← hcg]
    exact raw_drawn hca _
  rw [sum_image (hi.prodMap hi).injOn]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => add_nonneg (val_nonneg _ (by norm_num) _ _) (surcharge_nn ..)))
  rw [sum_image (source_inj (raw_sub _ _) _ _)]
  apply sum_le_sum
  intro c hc
  obtain ⟨hc',rfl⟩ := mem_fiber.mp hc
  refine corrected_bound ?_ (local_paired hu P θ k)
  intro T hb ht hx
  have he : ∀ p ∈ T, 3*exp (3*θ) < log (primeSize p) ∧ step F (move o c).u p = 0 := by
    intro p hp
    obtain ⟨hp,_,_,he⟩ := window_iff.mp (hb hp)
    have h₁ := (test_range F P θ p hp).1
    have h₂ := test_high h
    unfold High at h₂
    have hm := ctx.room.min
    refine ⟨?_,he⟩
    nlinarith [sq_nonneg (exp (3*θ)^2-1)]
  rw [crossWeight,Zed,value_eq,show (1:ℝ)-0.75 = 0.25 by norm_num]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  rw [count_hits,card_marked (test_paired ..) true]
  have ht' : T ⊆ tests P F θ := hb.trans (filter_subset _ _)
  exact (sum_le_sum (g:=fun p => debt F (move (!o) c).u (reflectPlace F true p))
    (fun _ hp => recentered_debt ctx.room (raw_sub _ _ hc') o ha hu z he ht hp hx)).trans
      (sum_le_sum_of_subset_of_nonneg ht' fun _ _ _ => Nat.zero_le _)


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

open Tilted
variable {Γ₀ Γ₁ : Finset Motion}

theorem raw_sieve (ctx : Conditions P F θ) (hd : LargeFamily P θ D)
    (h : Abundant P F θ) (hu : Angle F g.u) (hf : 2 ≤ Spin.freq o P g)
    (hl : lowerCut F P θ g.u (Spin.freq o P g) < limit (L (Spin.freq o P g))) :
    let k := Spin.freq o P g
    rawTotal P F (tests P F θ) D o g ≤ model 0.75 (localTests F P θ g.u k) *
      (2*(1.05*(drawn o g D).card +
        big 200 θ * big 200 θ * (exp (-lowerCut F P θ g.u k/3) * k^2))) := by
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
  have hw := surcharge_bound rm hh hy hra (local_paired hu P θ k) hsub
  rw [he] at hw
  refine (raw_transfer ctx h ha hu o k z).trans ?_
  rw [sum_add_distrib]
  have hb : 1 ≤ big 200 θ := one_le_exp_iff.mpr (exp_pos _).le
  have h₁ := one_le_mul_of_one_le_of_one_le hb hb
  have h₂ := (model_pos 0.75 (localTests F P θ g.u k)).le
  have h₃ : (0:ℝ) ≤ (drawn o g D).card := Nat.cast_nonneg _
  linarith only [hv,hw,mul_nonneg h₂ h₃,mul_le_mul_of_nonneg_right h₁
    (mul_nonneg h₂ (mul_nonneg (exp_pos (-lowerCut F P θ g.u k/3)).le (sq_nonneg (k:ℝ))))]


theorem raw_bound :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      Conditions P F t → LargeFamily P t D → ∀ {g : Motion}, Angle F g.u →
      ∀ {o : Bool}, 2 ≤ Spin.freq o P g →
      let k := Spin.freq o P g
      rawTotal P F (tests P F t) D o g ≤
        model 0.75 (tests P F t) * exp 24 *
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
  have h₁ : rawTotal P F (tests P F t) D o g ≤
      model 0.75 (localTests F P t g.u k) * (8*V) := by
    rcases le_or_gt (limit (L k)) (lowerCut F P t g.u k) with h|h
    · rw [small_local h,model,volume,sum_empty,mul_zero,neg_zero,exp_zero,one_mul]
      exact (raw_le P D o g).trans (by change C ≤ _; linarith)
    refine (raw_sieve ctx hd (ha ctx) hu hf h).trans ?_
    apply mul_le_mul_of_nonneg_left _ (model_pos ..).le
    have hn : ((drawn o g D).card:ℝ) ≤ C+k := by
      unfold C occurrences
      exact_mod_cast drawn_size hd.sub o hu.unit
    rw [show 8*V = 2*(4*V) by ring]
    exact mul_le_mul_of_nonneg_left (he hk (ready_local h).2 (inner_large _ _ _) hc hn)
      (by norm_num)
  refine (h₁.trans (mul_le_mul_of_nonneg_right hh (by positivity))).trans ?_
  have hq₁ := qFactor_pos P.card k
  have hq₂ : 0 < EFactor F P t g.u k := exp_pos _
  have hq₃ := model_pos 0.75 (tests P F t)
  have h₂ : exp 21*8 ≤ exp 24 := by
    rw [show (24:ℝ) = 21+3 by norm_num,exp_add]
    exact mul_le_mul_of_nonneg_left
      (by linarith [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]) (exp_pos _).le
  change _ ≤ _ * (qFactor P.card k * EFactor F P t g.u k * V)
  linarith only [mul_le_mul_of_nonneg_right h₂
    (by positivity : 0 ≤ model 0.75 (tests P F t)*qFactor P.card k*EFactor F P t g.u k*V)]




end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
