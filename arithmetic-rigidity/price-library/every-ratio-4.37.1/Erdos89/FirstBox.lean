module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.InitialBox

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

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

theorem conj_fixed (hr : bar F = 1) (hx : x ∈ F.K) : conj x = x :=
  congrArg (fun z : F.K => (z:ℂ)) (DFunLike.congr_fun hr (⟨x,hx⟩ : F.K))

theorem real_distances (hr : bar F = 1) (hu : ∀ x ∈ P, x ∈ F.K) (hp : P.Nonempty) :
    P.card ≤ distinctDistances P + 1 := by
  obtain ⟨x,hx,hm⟩ := exists_min_image P Complex.re hp
  have hs : P ⊆ insert x ((distanceSet P).image fun d : ℝ => x+(d:ℂ)) := by
    intro y hy
    by_cases h : y = x
    · exact mem_insert.mpr (.inl h)
    refine mem_insert.mpr (.inr (mem_image.mpr ⟨dist y x,
      mem_image.mpr ⟨(y,x),mem_offDiag.mpr ⟨hy,hx,h⟩,rfl⟩,?_⟩))
    have hh := conj_fixed hr (F.K.sub_mem (hu _ hy) (hu _ hx))
    obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp hh
    have ht : 0 ≤ r := by
      rw [← Complex.ofReal_re r,← hr,Complex.sub_re]
      exact sub_nonneg.mpr (hm _ hy)
    rw [dist_eq_norm,hr,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,← hr,add_sub_cancel]
  exact (card_le_card hs).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le _))

theorem nonreal_of_few :
    ∀ᶠ n in atTop, ∀ (P : Finset ℂ), P.card = n → ratio P ≤ exp (W n / 100) →
      ∀ F : StableField, (∀ x ∈ P, x ∈ F.K) → Nonreal F := by
  filter_upwards [tendsto_W.eventually (eventually_ge_atTop 10),eventually_ge_atTop 4]
    with n hx hn P he hp F hf
  subst n
  have h₁ : (4:ℝ) ≤ P.card := by exact_mod_cast hn
  have h₂ : 4 ≤ exp (0.49*W P.card) := by
    have := add_one_le_exp (0.49*W P.card)
    linarith
  have h₃ := Growth.count_dist (by omega : 1 ≤ P.card) hp
  rw [le_div_iff₀ (exp_pos _)] at h₃
  intro hr
  have h₄ := Nat.cast_le (α := ℝ) |>.mpr (real_distances hr hf (card_pos.mp (by omega)))
  rw [Nat.cast_add,Nat.cast_one] at h₄
  linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (distinctDistances P)),
    h₁,h₃,h₄]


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

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

def speed (b : ℝ) := 0.00001*(1/b)

theorem setup (hb : 1000 < b) :
    ∀ᶠ n in atTop, ∀ (P : Finset ℂ), P.card = n → ratio P ≤ exp (0.01*((1/b)*W n)) →
      ∀ F : StableField, Prepared P F (exp (speed b * W n)) →
        Nonempty (Scene P F b ((1/b)*W n)) := by
  have hp : 0 < b := by linarith
  have hv : 0 < 1/b := by positivity
  have h₁ : 1/b < 1/1000 := by rw [div_lt_div_iff₀ hp (by norm_num)]; linarith
  have hf : Tendsto (fun n => (1/b)*W n) atTop atTop := tendsto_W.const_mul_atTop hv
  have hd : ∀ᶠ x : ℝ in atTop, 100*x^2 ≤ exp (speed b * x) := by
    have hs : 0 < speed b := mul_pos (by norm_num) hv
    with_reducible bounded_rate
    all_goals exact hs
  have hw : speed b + 0.4*(1/b) < 0.08 := by unfold speed;linarith
  have hl : speed b + 10*(1/b) < 1 := by unfold speed;linarith
  filter_upwards [wide_field (by positivity : 0 < 0.4*(1/b)) hw,
    long_side (by positivity : 0 < 10*(1/b)) hl,nonreal_of_few,
    hf.eventually (eventually_ge_atTop 1),tendsto_W.eventually hd,eventually_ge_atTop 2]
    with n hG hL hn hx hs hc P he h F r
  subst n
  rw [speed,mul_assoc] at r hs hL hG
  have hW0 : 0 < W P.card := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos hv.le (not_lt.mp hneg)
    linarith
  have hwide : ratio P ≤ exp (W P.card / 100) := by
    refine h.trans (exp_le_exp.mpr ?_)
    have := mul_le_mul_of_nonneg_right (show 1/b ≤ 1 by linarith) hW0.le
    linarith
  have hu := hn P rfl hwide F (fun _ hp => in_K (whole_in (r.whole _ hp)))
  have hg := hG P rfl hwide r
  obtain ⟨i,hi⟩ := hL P rfl r.toLayout
  have hr := r.degree.trans hs
  refine ⟨⟨r,i,?_,?_,hr,?_,hb,hx,hc,h,hu⟩⟩
  · rw [big,← mul_assoc]; exact hi
  · intro E hE
    apply hg _ (r.chart.proper.nonzero i) E
    intro j hj
    apply hE j
    rwa [big,← mul_assoc]
  rw [← mul_assoc, mul_one_div_cancel hp.ne',one_mul]

theorem prepared_box (hb : 1000 < b) :
    ∀ᶠ n in atTop, ∀ (P : Finset ℂ), P.card = n → ratio P ≤ exp (0.01*((1/b)*W n)) →
      ∀ F : StableField, Prepared P F (exp (speed b * W n)) →
        ∃ Q ⊆ P, 1/20*(P.card:ℝ) ≤ Q.card ∧
          InBox Q (exp (20*((1/b)*W n))) (100*W n^2) := by
  have hp : 0 < b := by linarith
  have ht := tendsto_W.const_mul_atTop (by positivity : 0 < 1/b)
  filter_upwards [setup hb,ht.eventually (initial_box hb)] with n h h' P he hr F r
  obtain ⟨sh⟩ := h P he hr F r
  obtain ⟨Q,hq,hm,G,_,hd,hb⟩ := h' P F sh
  subst n
  exact ⟨Q,hq,hm,G,(Nat.cast_le.mpr hd).trans r.degree,hb⟩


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

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

theorem pull_box (hu : u ≠ 0) (h : InBox (Progress.copy P u v) T d) : InBox P T d := by
  obtain ⟨F,hf,⟨A⟩⟩ := h
  have hm : ∀ x ∈ P, u*x+v ∈ Progress.copy P u v := fun _ hx => mem_image_of_mem _ hx
  have he (x : ℂ) : (A.u*u)*x + (A.u*v + A.v) = A.u * (u*x+v) + A.v := by ring
  let r : Realization P F :=
    ⟨A.u*u,A.u*v + A.v,mul_ne_zero A.hu hu,fun x hx => by rw [he];exact A.image _ (hm _ hx)⟩
  have hr (x : ℂ) (hx : x ∈ P) : (⟨r.u*x+r.v,r.image x hx⟩ : F.K) =
      (⟨A.u*(u*x+v)+A.v,A.image _ (hm _ hx)⟩ : F.K) := Subtype.ext (he _)
  refine ⟨F,hf,⟨⟨r,A.lattice,A.nonzero,A.R,A.pos,A.paired,A.discr,?_,?_,?_⟩⟩⟩
  · have hv := A.volume
    rw [copy_card P hu] at hv
    exact hv
  · intro x hx σ
    rw [hr x hx]
    exact A.bounded _ (hm _ hx) σ
  intro x hx
  rw [hr x hx]
  exact A.clears _ (hm _ hx)

theorem lift_box (hu : u ≠ 0) (hs : Q ⊆ Progress.copy P u v) (h : InBox Q T d) :
    ∃ V ⊆ P, V.card = Q.card ∧ InBox V T d := by
  have hh : Set.SurjOn (fun x => u*x+v) (P:Set ℂ) (Q:Set ℂ) := by
    rw [Set.SurjOn,← coe_image]
    exact hs
  obtain ⟨V,hv,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hh
  change Progress.copy V u v = Q at he
  refine ⟨V,hv,(copy_card V hu v).symm.trans (congrArg Finset.card he),pull_box (v := v) hu ?_⟩
  rwa [he]

theorem toward_first (hb : 1000 < b) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1/4 →
      ∃ Q ⊆ P, (1/80:ℝ)*n ≤ Q.card ∧ InBox Q (exp ((20/b)*W n)) (100*W n^2) := by
  have hp : 0 < b := by linarith
  have hv : 0 < speed b := by unfold speed;positivity
  obtain ⟨m,h⟩ := eventually_atTop.1 ((prepared_box hb).and
    ((eventually_ge_atTop 1).and (tendsto_W.eventually (eventually_ge_atTop 0))))
  filter_upwards [compress hv,eventually_ge_atTop (4*m)] with n hc hn P he hr
  obtain ⟨A,ha,hl,u,v,F,hu,hs,⟨r⟩⟩ := hc P he hr
  have hk := copy_card A hu v
  obtain ⟨ht,h₁,h₂⟩ := h (Progress.copy A u v).card (by omega)
  obtain ⟨Q,hq,hQ,hb'⟩ := ht _ rfl (le_trans (by linarith) (one_le_exp (by positivity))) F r
  obtain ⟨V,hV,hv',H⟩ := lift_box hu hq hb'
  have hd : (Progress.copy A u v).card ≤ n := by rw [hk,← he];exact card_le_card ha
  have hw : W (Progress.copy A u v).card ≤ W n := log_le_log (L_pos h₁) (L_mono h₁ hd)
  refine ⟨V,hV.trans ha,?_,H.mono (exp_le_exp.mpr ?_) ?_⟩
  · rw [hv']
    rw [hk] at hQ
    have hg : (n:ℝ) ≤ 4*A.card := by exact_mod_cast hl
    linarith only [hg,hQ]
  · rw [← mul_assoc,← mul_div_assoc,mul_one]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ hw _) (by norm_num)


end Initial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
namespace Erdos89

/-- Quantitative form of the first box theorem. -/
theorem first_box_finite {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 0.01) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1/4 →
      ∃ Q ⊆ P, (1/80:ℝ)*n ≤ Q.card ∧ InBox Q (exp (δ*W n)) (100*W n^2) := by
  have hb : 1000 < 20/δ := (lt_div_iff₀ hd).mpr (by linarith)
  have hh := Rotation.Signal.Initial.toward_first hb
  rwa [show (20:ℝ)/(20/δ) = δ by field_simp] at hh

/-- The first-box assertion B. -/
theorem first_box : FirstBox := by
  intro P h _
  refine ⟨0.01,by norm_num,fun δ hd hu => ⟨1/80,by norm_num,Eventually.frequently ?_⟩⟩
  filter_upwards [h.1.eventually (first_box_finite hd hu),
    h.2.eventually_le_const (by norm_num : (0:ℝ) < 1/4)] with i hi hr
  exact hi _ rfl hr
end Erdos89

end
