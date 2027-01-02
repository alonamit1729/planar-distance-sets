module

public import Erdos89.SmoothException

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

/-- Cardinality of a small region in the normalized embeddings. -/
def embAt (σ : F.K →+* ℂ) (z : ℂ) := σ (pick F z)

theorem embAt_sub (σ : F.K →+* ℂ) (hx : x ∈ F.K) (hy : y ∈ F.K) :
    embAt σ (x-y) = embAt σ x - embAt σ y := by
  rw [embAt,pick_sub hx hy,map_sub]; rfl

theorem embAt_mul (σ : F.K →+* ℂ) (hx : x ∈ F.K) (hy : y ∈ F.K) :
    embAt σ (x*y) = embAt σ x * embAt σ y := by
  rw [embAt,pick_mul hx hy,map_mul]; rfl

theorem embAt_cast (σ : F.K →+* ℂ) (n : ℕ) : embAt σ n = n := by
  have h : pick F (n:ℂ) = n := F.K.subtype.injective
    ((pick_spec (by simp)).trans (map_natCast F.K.subtype n).symm)
  rw [embAt,h,map_natCast]

theorem embAt_eval (σ : F.K →+* ℂ) (z : 𝓞 F.K) : embAt σ (F.evalC z) = emb σ z := by
  have h : pick F (F.evalC z) = (z:F.K) :=
    F.K.subtype.injective (pick_spec (eval_in F z |> in_K))
  rw [embAt,h]; rfl

theorem emb_rep (σ : F.K →+* ℂ) (hx : x ∈ integral F) :
    emb σ (reprZ F x) = embAt σ x := by
  rw [← embAt_eval,eval_rep hx]

theorem embAt_dil (σ : F.K →+* ℂ) (hx : x ∈ F.K) (n : ℕ) :
    embAt σ (dil n x) = n * embAt σ x := by
  rw [dil,embAt_mul _ (by simp) hx,embAt_cast]

def Fits (F : StableField) (f : (F.K →+* ℂ) → ℝ) (U : Finset ℂ) :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ σ, ‖embAt σ x - embAt σ y‖ ≤ exp (f σ)

theorem Fits.sub {f : (F.K →+* ℂ) → ℝ} (h : Fits F f U) (hs : V ⊆ U) :
    Fits F f V := fun _ hx _ hy => h _ (hs hx) _ (hs hy)

theorem sheet_occupancy (rm : Room P F H) {f : (F.K →+* ℂ) → ℝ}
    (h : Fits F f U) (hu : U ⊆ P) (hm : m ∈ names H) (hs : ∑ σ, f σ ≤ X) (hx : 0 ≤ X) :
    ((rm.sheet U m).card:ℝ) ≤ exp (X+4*H^2) := by
  by_cases hn : (rm.sheet U m).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    exact (exp_pos _).le
  obtain ⟨y,hy⟩ := hn
  let r := fun x => reprZ F (dil m x - dil m y)
  have hh (x) (h : x ∈ rm.sheet U m) : dil m x ∈ integral F :=
    whole_in (rm.sheet_whole hu h dvd_rfl
      ((names_prop hm).2.trans (exp_le_exp.mpr (by linarith [rm.min]))))
  have he (x) (h : x ∈ rm.sheet U m) : F.evalC (r x) = dil m x - dil m y :=
    eval_rep ((integral F).sub_mem (hh x h) (hh y hy))
  have hi : Set.InjOn r ↑(rm.sheet U m) := by
    intro x hx z hz e
    have e' := congrArg F.evalC e
    rw [he x hx,he z hz] at e'
    exact dil_inj (names_prop hm).1 (sub_left_inj.mp e')
  have hb : Packing.Contained 1 ((rm.sheet U m).image r) (fun σ => H+f σ) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    refine ⟨by rw [Ideal.one_eq_top]; exact Submodule.mem_top,fun σ => ?_⟩
    rw [← embAt_eval,he x hx,embAt_sub _ (in_K (hh x hx)) (in_K (hh y hy)),
      embAt_dil _ (rm.field (hu (mem_filter.mp hx).1)),
      embAt_dil _ (rm.field (hu (mem_filter.mp hy).1)),← mul_sub,norm_mul,Complex.norm_natCast,exp_add]
    exact mul_le_mul (names_prop hm).2
      (h x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 σ) (norm_nonneg _) (exp_pos _).le
  have hf : ∑ σ : F.K →+* ℂ, (H+f σ) ≤ logN (1 : Ideal (𝓞 F.K)) + (X+2*H^2) := by
    rw [sum_add_distrib,sum_const,card_univ,Embeddings.card,nsmul_eq_mul,logN,map_one,
      Nat.cast_one,log_one]
    change (F.degree:ℝ)*H + _ ≤ _
    nlinarith [rm.dim,rm.min]
  have heq : deg F.K = (F.degree:ℝ) := rfl
  have hv : deg F.K * delta F.K / 2 ≤ X+2*H^2 := by
    rw [heq]
    nlinarith [rm.dim,rm.disc,rm.min,dim_one F]
  have hbound := Packing.box_bound one_ne_zero hb hf hv
  rw [card_image_of_injOn hi,heq] at hbound
  apply hbound.trans
  apply exp_le_exp.mpr
  have hp : 0 ≤ delta F.K := PrimeMass.discr_log_nonneg _
  nlinarith [rm.min,rm.dim,dim_one F]

theorem occupancy (rm : Room P F H) {f : (F.K →+* ℂ) → ℝ}
    (h : Fits F f U) (hu : U ⊆ P) (hs : ∑ σ, f σ ≤ X) (hx : 0 ≤ X) :
    (U.card:ℝ) ≤ exp (X+5*H^2) := by
  apply le_trans (b := ((names H).card:ℝ) * exp (X+4*H^2))
  · rw [← nsmul_eq_mul,← sum_const,card_eq_sum_card_fiberwise
      (f := rm.den) (t := names H) (s := U) (fun _ hx => rm.name (hu hx)),Nat.cast_sum]
    exact sum_le_sum (fun _ hm => sheet_occupancy rm h hu hm hs hx)
  apply (mul_le_mul_of_nonneg_right (names_le _) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  nlinarith [rm.min]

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

abbrev Key := ℤ × ℤ

def nbr (z : ℤ) := Icc (z-1) (z+1)

def around (z : Key) := nbr z.1 ×ˢ nbr z.2

def locate (R : ℝ) (z : ℂ) : Key := (⌊z.re/R⌋,⌊z.im/R⌋)

def patch (P : Finset ℂ) (f : ℂ → ℂ) (R : ℝ) (i : Key) :=
  P.filter fun x => i ∈ around (locate R (f x))

def keys (P : Finset ℂ) (f : ℂ → ℂ) (R : ℝ) := P.image (fun x => locate R (f x))

theorem near_floor {a b : ℝ} (h : |a-b| ≤ R) (hr : 0 < R) : ⌊a/R⌋ ∈ nbr ⌊b/R⌋ := by
  have h₁ : a/R ≤ b/R + 1 := by
    rw [← sub_le_iff_le_add',← sub_div]
    exact (div_le_one hr).mpr (abs_le.mp h).2
  have h₂ : b/R ≤ a/R + 1 := by
    rw [← sub_le_iff_le_add',← sub_div]
    exact (div_le_one hr).mpr (by linarith [(abs_le.mp h).1])
  have he := Int.floor_mono h₁
  have he' := Int.floor_mono h₂
  rw [Int.floor_add_one] at he he'
  exact mem_Icc.mpr ⟨by omega,he⟩

theorem near_cell (h : ‖x-y‖ ≤ R) (hr : 0 < R) :
    locate R x ∈ around (locate R y) := by
  refine mem_product.mpr ⟨near_floor ?_ hr,near_floor ?_ hr⟩
  · exact (Complex.abs_re_le_norm (x-y)).trans h
  · exact (Complex.abs_im_le_norm (x-y)).trans h

theorem floor_diam {a b : ℝ} {i : ℤ} (h : i ∈ nbr ⌊a/R⌋) (h' : i ∈ nbr ⌊b/R⌋)
    (hr : 0 < R) : |a-b| ≤ 3*R := by
  obtain ⟨ha,hA⟩ := mem_Icc.mp h
  obtain ⟨hb,hB⟩ := mem_Icc.mp h'
  have hl : (⌊a/R⌋:ℝ) ≤ ⌊b/R⌋+2 := by exact_mod_cast (by omega : ⌊a/R⌋ ≤ ⌊b/R⌋+2)
  have hu : (⌊b/R⌋:ℝ) ≤ ⌊a/R⌋+2 := by exact_mod_cast (by omega : ⌊b/R⌋ ≤ ⌊a/R⌋+2)
  have e₁ : a/R - b/R ≤ 3 := by linarith [Int.lt_floor_add_one (a/R),Int.floor_le (b/R)]
  have e₂ : b/R - a/R ≤ 3 := by linarith [Int.lt_floor_add_one (b/R),Int.floor_le (a/R)]
  rw [← sub_div,div_le_iff₀ hr] at e₁ e₂
  exact abs_le.mpr ⟨by linarith,e₁⟩

theorem patch_diam {f : ℂ → ℂ} {i : Key} (hr : 0 < R)
    (hx : x ∈ patch P f R i) (hy : y ∈ patch P f R i) :
    ‖f x - f y‖ ≤ 6*R := by
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp (mem_filter.mp hx).2
  obtain ⟨hy₁,hy₂⟩ := mem_product.mp (mem_filter.mp hy).2
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (floor_diam hx₁ hy₁ hr) (floor_diam hx₂ hy₂ hr)).trans (by linarith))

theorem patch_cover {f : ℂ → ℂ} (hr : 0 < R) (hs : s ∈ P ×ˢ P)
    (hn : ‖f s.1 - f s.2‖ ≤ R) :
    ∃ i ∈ keys P f R, s ∈ patch P f R i ×ˢ patch P f R i := by
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  exact ⟨locate R (f s.1),mem_image_of_mem _ hx,
    mem_product.mpr ⟨mem_filter.mpr ⟨hx,near_cell (by simpa using hr.le) hr⟩,
      mem_filter.mpr ⟨hy,near_cell hn hr⟩⟩⟩

theorem patch_sum (P : Finset ℂ) (f : ℂ → ℂ) (R : ℝ) :
    ∑ i ∈ keys P f R, ((patch P f R i).card:ℝ) ≤ 9*P.card := by
  have he (z : ℤ) : (nbr z).card = 3 := by rw [nbr,Int.card_Icc]; omega
  have h (i : Key) : ((patch P f R i).card:ℝ) =
      ∑ x ∈ P, if i ∈ around (locate R (f x)) then (1:ℝ) else 0 := by
    rw [sum_boole]; rfl
  simp_rw [h]
  rw [sum_comm,mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x _
  rw [sum_boole]
  have hlo : (keys P f R).filter (· ∈ around (locate R (f x))) ⊆ around (locate R (f x)) :=
    fun _ hi => (mem_filter.mp hi).2
  exact Nat.cast_le (α := ℝ) |>.mpr (card_le_card hlo) |>.trans (by rw [around,card_product,he,he]; norm_num)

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

def width (P : Finset ℂ) (F : StableField) (H X : ℝ) :=
  radius F H (L P.card) * exp (-X)

def Close (F : StableField) (H X : ℝ) (P : Finset ℂ) (s : Segment) :=
  ∃ σ : F.K →+* ℂ, ‖embAt σ (vec s)‖ ≤ width P F H X

theorem width_pos (P : Finset ℂ) (F : StableField) (H X : ℝ) : 0 < width P F H X :=
  mul_pos (exp_pos _) (exp_pos _)

theorem diff_bound (rm : Room P F H) (hx : x ∈ P) (hy : y ∈ P)
    (σ : F.K →+* ℂ) :
    ‖embAt σ x - embAt σ y‖ ≤ 2*radius F H (L P.card) := by
  apply (norm_sub_le _ _).trans
  rw [two_mul]
  exact add_le_add (picked (rm.cap _ hx) _) (picked (rm.cap _ hy) _)

theorem radius_weight (P : Finset ℂ) (F : StableField) (H : ℝ) (a : ℝ) :
    a * radius F H (L P.card) ≤ exp (H+stretch F (L P.card)+a) := by
  rw [radius,exp_add (H+stretch F _),mul_comm a]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp a]) (exp_pos _).le

theorem thin_patch (rm : Room P F H) (hp : 0 < P.card) (hl : X ≤ L P.card)
    (σ : F.K →+* ℂ) (i : Key) :
    ((patch P (embAt σ) (width P F H X) i).card:ℝ) ≤
      P.card*exp (10*H^2 - X) := by
  let U := patch P (embAt σ) (width P F H X) i
  let f : (F.K →+* ℂ) → ℝ :=
    fun τ => H+stretch F (L P.card)+6 - (if τ = σ then X else 0)
  have hs : U ⊆ P := filter_subset _ _
  have h : Fits F f U := by
    intro x hx y hy τ
    unfold f
    split
    · rename_i he
      subst τ
      apply (patch_diam (width_pos P F H X) hx hy).trans
      rw [width,← mul_assoc,sub_eq_add_neg,exp_add _ (-X)]
      exact mul_le_mul_of_nonneg_right (radius_weight P F H 6) (exp_pos _).le
    · rw [sub_zero]
      exact (diff_bound rm (hs hx) (hs hy) τ).trans
        ((radius_weight P F H 2).trans (exp_le_exp.mpr (by linarith)))
  have hsum : ∑ τ, f τ ≤ L P.card+3*H^2-X := by
    unfold f
    rw [sum_sub_distrib,sum_ite_eq_of_mem' _ σ (fun _ => X) (mem_univ _),
      sum_const,card_univ,Embeddings.card,nsmul_eq_mul]
    change (F.degree:ℝ)*_ - _ ≤ _
    nlinarith [rm.dim,rm.min,stretch_dim F (L P.card)]
  have hv := occupancy rm h hs hsum (by nlinarith)
  apply hv.trans
  calc
    _ ≤ exp (L P.card) * exp (10*H^2-X-1) := by
      rw [← exp_add,exp_le_exp]
      nlinarith [rm.min]
    _ ≤ _ := by
      rw [exp_length hp,exp_sub]
      field_simp
      linarith [add_one_le_exp 1]

theorem close_at (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (hl : X ≤ L P.card)
    (σ : F.K →+* ℂ) (hd : D ⊆ pass F S₀ P)
    (hn : ∀ s ∈ D, ‖embAt σ (vec s)‖ ≤ width P F H X) :
    (D.card:ℝ) ≤ passingRate S₀ * (1.05*exp (10*H^2-X)+exp (-Y/3)) * P.card * (9*P.card) := by
  let U := patch P (embAt σ) (width P F H X)
  let I := keys P (embAt σ) (width P F H X)
  let C := passingRate S₀ * (1.05*exp (10*H^2-X)+exp (-Y/3)) * P.card
  have hpos : 0 ≤ C := by unfold C; have := omega_pos S₀; positivity
  have hcov : ∀ s ∈ D, ∃ i ∈ I, s ∈ U i ×ˢ U i := by
    intro s hs
    have ht := (mem_pass.mp (hd hs)).1
    apply patch_cover (width_pos _ _ _ _) ht
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    have he := hn _ hs
    rw [vec,embAt_sub _ (rm.field hb) (rm.field ha),norm_sub_rev] at he
    exact he
  apply le_trans _ (mul_le_mul_of_nonneg_left (patch_sum P (embAt σ) (width P F H X)) hpos)
  rw [mul_sum]
  apply cover_sum (fun s i => s ∈ U i ×ˢ U i) hcov
  intro i _ E he hs
  have hsub : E ⊆ pass F S₀ (U i) := fun s h =>
    mem_pass.mpr ⟨hs s h,(mem_pass.mp (hd (he h))).2⟩
  have h1 := (Room.plain (rm := rm) hh hy hr (show U i ⊆ P from filter_subset _ _)).upper
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  apply h1.trans
  have h2 : ((U i).card:ℝ) ≤ P.card * exp (10*H^2-X) :=
    thin_patch rm (rm.populated hh) hl σ i
  unfold C
  linarith [mul_le_mul_of_nonneg_right h2
    (mul_nonneg (omega_pos S₀).le (Nat.cast_nonneg (α := ℝ) (U i).card))]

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

structure Scale (P : Finset ℂ) (H X Y Z : ℝ) : Prop where
  ample : Ample P H
  high : High H Y
  enough : 100*H^2 ≤ X
  span : X ≤ Y
  log_cap : Y ≤ limit (L P.card)
  zpos : 0 < Z
  small : Z+Y ≤ L P.card/32
  gain : 71*H^2 + 15*((12+8*log (Y+1))*H) + X ≤ Z/Y
  width : X ≤ Z

theorem close_bound (rm : Room P F H) (sc : Scale P H X Y Z)
    (hr : Range S₀ (L P.card) Y) (hd : D ⊆ pass F S₀ P)
    (hn : ∀ s ∈ D, Close F H X P s) :
    (D.card:ℝ) ≤ passingRate S₀*P.card^2 * exp (-X/4) := by
  have hl : X ≤ L P.card := by linarith [sc.span,sc.small,sc.zpos,sc.enough,sq_nonneg H]
  have hh : 1000000 ≤ X := by nlinarith [rm.min,sc.enough]
  let c := passingRate S₀ * (1.05*exp (10*H^2-X)+exp (-Y/3)) * P.card * (9*P.card)
  have h₁ : (D.card:ℝ) ≤ (F.degree:ℝ)*c := by
    rw [StableField.degree,← Embeddings.card F.K ℂ,← card_univ]
    apply cover_by (fun s σ => ‖embAt σ (vec s)‖ ≤ width P F H X)
    · intro s hs
      obtain ⟨σ,hσ⟩ := hn _ hs
      exact ⟨σ,mem_univ _,hσ⟩
    · intro σ _ A h h'
      exact close_at rm sc.ample sc.high hr hl σ (h.trans hd) h'
  have h₂ : 9*(F.degree:ℝ)*(1.05*exp (10*H^2-X)+exp (-Y/3)) ≤ exp (-X/4) := by
    have ht : 1.05*exp (10*H^2-X)+exp (-Y/3) ≤ 3*exp (-X/3) := by
      linarith [exp_le_exp.mpr (by linarith [sc.enough] : 10*H^2-X ≤ -X/3),
        exp_le_exp.mpr (by linarith [sc.span] : -Y/3 ≤ -X/3),exp_pos (-X/3)]
    have hd : 27*(F.degree:ℝ) ≤ exp (X/12) := by
      nlinarith [rm.min,rm.dim,sc.enough,add_one_le_exp (X/12)]
    have he : exp (X/12) * exp (-X/3) = exp (-X/4) := by rw [← exp_add]; congr 1; ring
    linarith [mul_le_mul_of_nonneg_right hd (exp_pos (-X/3)).le,
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) F.degree)]
  unfold c at h₁
  linarith [mul_le_mul_of_nonneg_right h₂ (mul_nonneg (omega_pos S₀).le
    (sq_nonneg (P.card:ℝ)))]

structure Good (rm : Room P F H) (X Y Z : ℝ) (s : Segment) : Prop where
  mem : s ∈ P ×ˢ P
  spread : ¬Close F H X P s
  small : logN (low rm Y s).val ≤ Z

def chosen (rm : Room P F H) (S₀ : Finset (Place F.K)) (X Y Z : ℝ) :=
  (pass F S₀ P).filter (Good rm X Y Z)

theorem Good.ne (h : Good rm X Y Z s) : vec s ≠ 0 := by
  intro he
  apply h.spread
  refine ⟨F.K.subtype,?_⟩
  rw [he,show embAt (F := F) F.K.subtype 0 = 0 by simpa using embAt_cast (F := F) F.K.subtype 0]
  exact (norm_zero.trans_le (width_pos _ _ _ _).le)

theorem Good.off (h : Good rm X Y Z s) : s ∈ P.offDiag :=
  mem_offDiag.mpr ⟨(mem_product.mp h.mem).1,(mem_product.mp h.mem).2,fun e =>
    h.ne (sub_eq_zero.mpr e.symm)⟩

theorem cleanup (rm : Room P F H) (sc : Scale P H X Y Z) (hr : Range S₀ (L P.card) Y) :
    ((pass F S₀ P \ chosen rm S₀ X Y Z).card:ℝ) ≤
      passingRate S₀*P.card^2 * exp (-X/5) := by
  let D := pass F S₀ P
  let A := D.filter (Close F H X P)
  let B := D.filter fun s => Z < logN (low rm Y s).val
  have hs : D \ chosen rm S₀ X Y Z ⊆ A ∪ B := by
    intro s hs
    obtain ⟨h,h'⟩ := mem_sdiff.mp hs
    by_cases hc : Close F H X P s
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hc⟩)
    have hz : Z < logN (low rm Y s).val :=
      not_le.mp fun hh => h' (mem_filter.mpr ⟨h,(⟨(mem_pass.mp h).1,hc,hh⟩ : Good rm X Y Z s)⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,hz⟩)
  have h₁ := close_bound rm sc hr (show A ⊆ D from filter_subset _ _)
    (fun _ hs => (mem_filter.mp hs).2)
  have hg : 71*H^2 + 15*((12+8*log (Y+1))*deg F.K) + X ≤ Z/Y := by
    have ht : 0 ≤ log (Y+1) := log_nonneg (by linarith [sc.high.lower rm.min])
    apply le_trans _ sc.gain
    have hd : deg F.K ≤ H := rm.dim
    gcongr
  have h₂ := small_orders rm sc.ample sc.high hr sc.zpos sc.small hg
  have h₃ : exp (-X/4)+exp (-X) ≤ exp (-X/5) := by
    have hx : 100 ≤ X := by nlinarith [sc.enough,rm.min]
    have hb : 2*exp (-X/4) ≤ exp (-X/5) := by
      apply (mul_le_mul_of_nonneg_right
        (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) (exp_pos _).le).trans
      rw [← exp_add,exp_le_exp]
      linarith
    linarith [exp_le_exp.mpr (by linarith : -X ≤ -X/4)]
  apply (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))).trans
  rw [Nat.cast_add]
  exact (add_le_add h₁ h₂).trans (by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h₃
      (mul_nonneg (omega_pos S₀).le (sq_nonneg _)))

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
