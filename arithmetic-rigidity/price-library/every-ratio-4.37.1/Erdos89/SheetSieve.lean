module

public import Erdos89.SplitTests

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

/-- Balanced box with separate integer denominators. -/
structure Room (P : Finset ℂ) (F : StableField) (H : ℝ) where
  min : 100 ≤ H
  dim : (F.degree:ℝ) ≤ H
  disc : delta F.K ≤ H
  den : ℂ → ℕ
  pos : ∀ x ∈ P, 0 < den x
  den_le : ∀ x ∈ P, (den x:ℝ) ≤ exp H
  ok : ∀ x ∈ P, IsIntegral ℤ ((den x:ℂ)*x)
  cap : ∀ x ∈ P, Capped F x (radius F H (L P.card))

def Ample (P : Finset ℂ) (H : ℝ) := 10000000 * H^4 ≤ L P.card

def High (H Y : ℝ) := 100 * H^4 ≤ Y

def Range (S₀ : Finset (Place F.K)) (Λ Y : ℝ) :=
  ∀ p ∈ S₀, Y < log (primeSize p) ∧ log (primeSize p) ≤ limit Λ

theorem Range.mono (h : Range S₀ Λ Y) (hs : T₀ ⊆ S₀) : Range T₀ Λ Y :=
  fun _ hp => h _ (hs hp)

theorem High.large (h : High H Y) (hh : 100 ≤ H) : 1000000*H^2 ≤ Y := by
  unfold High at h
  nlinarith [mul_le_mul_of_nonneg_right (show 10000 ≤ H^2 by nlinarith) (sq_nonneg H)]

theorem High.lower (h : High H Y) (hh : 100 ≤ H) : 1000 ≤ Y := by
  nlinarith [h.large hh]

theorem High.mono (h : High H Y) (hy : Y ≤ T) : High H T := le_trans h hy

theorem prime_norm_log (p : Place F.K) :
    log (primeSize p) ≤ (F.degree:ℝ)*log (prime p) := by
  have hp : 0 < (prime p:ℝ) := Nat.cast_pos.mpr (natPrime p).pos
  rw [← log_pow]
  exact log_le_log (primeSize_pos _) (by unfold primeSize StableField.degree; exact_mod_cast Levels.norm_le_prime_pow p)

theorem exp_length (hn : 0 < n) : exp (L n) = 2*n :=
  exp_log (by positivity)

namespace Room
variable (rm : Room P F H)

include rm
theorem field (hx : x ∈ P) : x ∈ F.K := (rm.cap x hx).mem


theorem lower : 0 < H := by linarith [rm.min]

theorem span (h : Ample P H) : Span F (4*H) (L P.card) := by
  refine ⟨by linarith [rm.min],by linarith [rm.disc,rm.min],by linarith [rm.dim,rm.min],?_⟩
  unfold Ample at h
  linarith [show 0 ≤ H^4 from by positivity]

theorem populated (h : Ample P H) : 0 < P.card := by
  by_contra! hn
  have hl := (rm.span h).large
  have hz : P.card = 0 := by omega
  norm_num [L,hz] at hl

theorem threshold (hy : High H Y) : PrimeMass.threshold F (delta F.K) ≤ Y := by
  apply le_trans _ hy
  unfold PrimeMass.threshold PrimeMass.allowance PrimeMass.height
  have hm := rm.min
  have hh : 0 ≤ H := rm.lower.le
  calc
    _ ≤ H * (H + 2 + H*(3*H+10)) := by
      refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) F.degree)).trans
        (mul_le_mul_of_nonneg_right rm.dim (by positivity : 0 ≤ H + 2 + H*(3*H+10)))
      · apply add_le_add (by linarith [rm.dim])
        exact (mul_le_mul_of_nonneg_left (by linarith [rm.disc] : 3*delta F.K+10 ≤ 3*H+10)
          (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right rm.dim (by positivity))
    _ ≤ _ := by
      have hl : H^3 ≤ H^4 := pow_le_pow_right₀ (by linarith : 1 ≤ H) (by decide)
      have hk : H^2 ≤ H^3 := pow_le_pow_right₀ (by linarith : 1 ≤ H) (by decide)
      nlinarith

theorem interval (hy : High H Y) (hr : Range S₀ Λ Y) : Interval S₀ Λ Y :=
  ⟨hy.lower rm.min,rm.threshold hy,hr⟩

theorem high_unit (hy : High H Y) (hp : Y < log (primeSize p₀)) :
    exp (3*H) < (prime p₀:ℝ) := by
  apply (lt_log_iff_exp_lt (Nat.cast_pos.mpr (natPrime p₀).pos)).mp
  by_contra! h
  have hb := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) F.degree)
  nlinarith [hy.large rm.min,rm.min,rm.dim,prime_norm_log p₀]
end Room

def dil (n : ℕ) (x : ℂ) := (n:ℂ)*x

theorem dil_inj (hn : 0 < n) : Function.Injective (dil n) :=
  fun _ _ h => mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h

theorem Room.cleared (rm : Room P F H) (hx : x ∈ P) (hd : rm.den x ∣ n)
    (hn : (n:ℝ) ≤ exp (3*H)) : Whole F (dil n x) (radius F (4*H) (L P.card)) := by
  refine ⟨?_,((rm.cap _ hx).scale n).mono ?_⟩
  · obtain ⟨k,rfl⟩ := hd
    rw [dil,Nat.cast_mul,mul_comm (rm.den x:ℂ),mul_assoc]
    exact (isIntegral_natCast k).mul (rm.ok _ hx)
  · apply (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans
    simp only [radius]
    rw [← exp_add,exp_le_exp]; linarith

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

theorem step_nat (p : Place F.K) (hm : 0 < m) :
    Descent.step F (m:ℂ) p = ↑(ord p (principal (m:𝓞 F.K))) := by
  simpa only [map_natCast] using step_eval (F := F) (Nat.cast_ne_zero.mpr hm.ne' :
    (m : 𝓞 F.K) ≠ 0) p

theorem nat_unit (hm : 0 < m) (hu : m < prime p₀) : Descent.step F (m:ℂ) p₀ = 0 := by
  rw [step_nat _ hm]
  have h : ¬1 ≤ ord p₀ (principal (m:𝓞 F.K)) :=
    mt (natural_order p₀ hm.ne').mp (fun h => (not_le.mpr hu) (Nat.le_of_dvd hm h))
  omega

theorem scale_step (hx : x ∈ F.K) (hn : x ≠ 0) (hm : 0 < m) (hu : m < prime p₀) :
    Descent.step F (dil m x) p₀ = Descent.step F x p₀ := by
  rw [dil,step_mul (show (m:ℂ) ∈ F.K by simp) hx (Nat.cast_ne_zero.mpr hm.ne') hn,
    nat_unit hm hu,zero_add]

def Hit (F : StableField) (s : Segment) (p : Place F.K) : Prop :=
  vec s = 0 ∨ 1 ≤ Descent.step F (vec s) p

def mark (F : StableField) (s : Segment) (p : Place F.K) : ℝ :=
  if Hit F s p then 1 else 0

def value (F : StableField) (a : ℝ) (S : Finset (Place F.K)) (s : Segment) :=
  survive a S (mark F s)

def Pass (F : StableField) (S : Finset (Place F.K)) (s : Segment) :=
  ∀ p ∈ S, ¬Hit F s p

def kept (F : StableField) (S : Finset (Place F.K)) (D : Finset Segment) :=
  D.filter (Pass F S)

def pass (F : StableField) (S : Finset (Place F.K)) (P : Finset ℂ) :=
  kept F S (P ×ˢ P)

theorem value_pass (F : StableField) (S : Finset (Place F.K)) (s : Segment) :
    value F 1 S s = if Pass F S s then 1 else 0 := by
  have e (p : Place F.K) : (1 - 1 * mark F s p) = if ¬Hit F s p then 1 else 0 := by
    unfold mark; split <;> simp_all
  unfold value survive Bonferroni.avoid Bonferroni.scale
  simp_rw [e]
  rw [prod_boole]; exact if_congr Iff.rfl rfl rfl

theorem label_mark (hx : x ∈ integral F) (hy : y ∈ integral F) (p : Place F.K) :
    reprZ F x - reprZ F y ∈ p.asIdeal ↔ Hit F (x,y) p := by
  have e : (packet {p} 1).val = p.asIdeal := by simp [packet_val]
  rw [← e,← Ideal.Quotient.eq,eq_comm]
  change Signal.label F 1 {p} y = Signal.label F 1 {p} x ↔ y-x = 0 ∨ 1 ≤ Descent.step F (y-x) p
  by_cases he : y = x
  · simp [he]
  rw [single_one hy hx he,mem_supp ((integral F).sub_mem hy hx) (sub_ne_zero.mpr he),
    or_iff_right (sub_ne_zero.mpr he)]

theorem sample_scale (hx : x ∈ F.K) (hy : y ∈ F.K)
    (hx' : dil m x ∈ integral F) (hy' : dil m y ∈ integral F)
    (hm : 0 < m) (hu : m < prime p₀) :
    sample F (dil m) (dil m) (x,y) p₀ = mark F (x,y) p₀ := by
  have e : Hit F (dil m x,dil m y) p₀ ↔ Hit F (x,y) p₀ := by
    unfold Hit vec
    simp only [dil,← mul_sub]
    by_cases he : y-x = 0
    · simp [he]
    have h : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [or_iff_right (mul_ne_zero h he),or_iff_right he]
    rw [show (m:ℂ)*(y-x) = dil m (y-x) from rfl,scale_step (F.K.sub_mem hy hx) he hm hu]
  unfold sample mark
  simp only [label_mark hx' hy',e]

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

theorem Estimate.collect {ι α : Type} [DecidableEq ι] {I : Finset ι} {U : Finset α}
    {g : α → ι} {f e : α → ℝ} (hg : ∀ x ∈ U, g x ∈ I)
    (h : ∀ i ∈ I, Estimate (∑ x ∈ U with g x = i, f x) (∑ x ∈ U with g x = i, e x) μ ε) :
    Estimate (∑ x ∈ U, f x) (∑ x ∈ U, e x) μ (I.card*ε) := by
  unfold Estimate at *
  rw [← sum_fiberwise_of_maps_to hg f,← sum_fiberwise_of_maps_to hg e,sum_mul,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [← mul_sum,sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul]

def names (H : ℝ) := Icc 1 ⌊exp H⌋₊

theorem names_le (H : ℝ) : ((names H).card:ℝ) ≤ exp H := by
  simp only [names,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (exp_pos _).le

theorem names_prop (h : m ∈ names H) : 0 < m ∧ (m:ℝ) ≤ exp H :=
  ⟨(mem_Icc.mp h).1, (Nat.cast_le.mpr (mem_Icc.mp h).2).trans (Nat.floor_le (exp_pos _).le)⟩

namespace Room
variable (rm : Room P F H)

def sheet (U : Finset ℂ) (m : ℕ) := U.filter (rm.den · = m)

def tag (s : Segment) := (rm.den s.1,rm.den s.2)

def common (s : Segment) := rm.den s.1 * rm.den s.2

def clearedVec (s : Segment) := dil (rm.common s) (vec s)

def integer (s : Segment) := reprZ F (rm.clearedVec s)

def test (I₀ : NZ F.K) (s : Segment) : ℝ := if rm.integer s ∈ I₀.val then 1 else 0

theorem test_nonneg (I₀ : NZ F.K) (s : Segment) : 0 ≤ rm.test I₀ s := by
  unfold test; split <;> simp

theorem name (hx : x ∈ P) : rm.den x ∈ names H :=
  mem_Icc.mpr ⟨rm.pos x hx,Nat.le_floor (rm.den_le x hx)⟩

theorem pair_name (hx : s ∈ P ×ˢ P) : rm.tag s ∈ names H ×ˢ names H :=
  mem_product.mpr ⟨rm.name (mem_product.mp hx).1,rm.name (mem_product.mp hx).2⟩

theorem range_sheet (U : Finset ℂ) (m : ℕ) : rm.sheet U m ⊆ U := filter_subset _ _

theorem tag_split (U V : Finset ℂ) (i : ℕ × ℕ) :
    ((U ×ˢ V).filter fun s => rm.tag s = i) = rm.sheet U i.1 ×ˢ rm.sheet V i.2 := by
  ext s
  simp only [sheet,tag,mem_filter,mem_product,Prod.ext_iff]
  tauto

theorem sheet_whole (hu : U ⊆ P) (hx : x ∈ rm.sheet U m) (hd : m ∣ n)
    (hn : (n:ℝ) ≤ exp (3*H)) :
    Whole F (dil n x) (radius F (4*H) (L P.card)) :=
  rm.cleared (hu (mem_filter.mp hx).1) (by rwa [(mem_filter.mp hx).2]) hn

theorem common_pos (hs : s ∈ P ×ˢ P) : 0 < rm.common s :=
  Nat.mul_pos (rm.pos _ (mem_product.mp hs).1) (rm.pos _ (mem_product.mp hs).2)

theorem common_le (hs : s ∈ P ×ˢ P) : (rm.common s:ℝ) ≤ exp (2*H) := by
  rw [common,Nat.cast_mul,two_mul,exp_add]
  exact mul_le_mul (rm.den_le _ (mem_product.mp hs).1) (rm.den_le _ (mem_product.mp hs).2)
    (Nat.cast_nonneg _) (exp_pos _).le

theorem sample_clear (hy : High H Y) (hr : Range S₀ Λ Y) (hx : x ∈ P) (hy' : y ∈ P)
    (h₁ : rm.den x ∣ n) (h₂ : rm.den y ∣ n) (hn : 0 < n) (hl : (n:ℝ) ≤ exp (3*H))
    (a : ℝ) :
    survive a S₀ (sample F (dil n) (dil n) (x,y)) = value F a S₀ (x,y) := by
  apply prod_congr rfl
  intro p hp
  have hs : n < prime p := by exact_mod_cast hl.trans_lt (rm.high_unit hy (hr p hp).1)
  rw [Bonferroni.scale,Bonferroni.scale,sample_scale (rm.field hx) (rm.field hy')
    (whole_in (rm.cleared hx h₁ hl)) (whole_in (rm.cleared hy' h₂ hl)) hn hs]

theorem test_eq (hs : s ∈ P ×ˢ P) (hn : rm.common s = n) (I₀ : NZ F.K) :
    rm.test I₀ s = collision I₀ (dil n) (dil n) s := by
  subst n
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  have ht : (rm.common s:ℝ) ≤ exp (3*H) :=
    (rm.common_le hs).trans (exp_le_exp.mpr (by linarith [rm.lower]))
  have xh := whole_in (rm.cleared hx (dvd_mul_right _ _) ht)
  have yh := whole_in (rm.cleared hy (dvd_mul_left _ _) ht)
  change dil (rm.common s) s.1 ∈ integral F at xh
  change dil (rm.common s) s.2 ∈ integral F at yh
  have e : rm.integer s = -(reprZ F (dil (rm.common s) s.1) -
      reprZ F (dil (rm.common s) s.2)) := by
    apply F.evalC_injective
    rw [integer,clearedVec,vec,dil,mul_sub]
    rw [map_neg,map_sub,eval_rep xh,eval_rep yh,neg_sub]
    exact eval_rep ((integral F).sub_mem yh xh)
  unfold test collision
  rw [e,Submodule.neg_mem_iff]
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

namespace Room
variable (rm : Room P F H)

theorem fixed (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hf : Free I₀ S₀) (hi : logN I₀.val ≤ L P.card/32)
    (hu : U ⊆ P) (hv : V ⊆ P) {i : ℕ × ℕ} (hn : i ∈ names H ×ˢ names H) :
    let D := (U ×ˢ V).filter fun s => rm.tag s = i
    Estimate (∑ s ∈ D, rm.test I₀ s * value F a S₀ s)
      (∑ s ∈ D, rm.test I₀ s) (model a S₀)
      (exp (-Y/2)*((sizeI I₀)⁻¹ * (exp (L P.card+4*(4*H)^2) *
        (√(U.card:ℝ) * √(V.card:ℝ))))) := by
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hn
  let n := i.1*i.2
  have hp : 0 < n := Nat.mul_pos (names_prop hi₁).1 (names_prop hi₂).1
  have hl : (n:ℝ) ≤ exp (3*H) := by
    unfold n; rw [Nat.cast_mul]
    apply (mul_le_mul (names_prop hi₁).2 (names_prop hi₂).2 (Nat.cast_nonneg _) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]; linarith [rm.lower]
  have ha₁ : i.1 ∣ n := dvd_mul_right _ _
  have ha₂ : i.2 ∣ n := dvd_mul_left _ _
  have hb := (rm.span hh).pair (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole hu hx ha₁ hl) (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole hv hx ha₂ hl)
  have hs := hb.sieve (rm.interval hy hr) hf hi ha ha'
  let D := rm.sheet U i.1 ×ˢ rm.sheet V i.2
  have he (s : Segment) (hs : s ∈ D) :
      rm.test I₀ s = collision I₀ (dil n) (dil n) s ∧
      value F a S₀ s = survive a S₀ (sample F (dil n) (dil n) s) := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hs
    obtain ⟨hx,hx'⟩ := mem_filter.mp h₁
    obtain ⟨ht,ht'⟩ := mem_filter.mp h₂
    exact ⟨rm.test_eq (mem_product.mpr ⟨hu hx,hv ht⟩) (by rw [common,hx',ht']) _,
      (rm.sample_clear hy hr (hu hx) (hv ht) (by rwa [hx']) (by rwa [ht']) hp hl a).symm⟩
  have he₁ : (∑ s ∈ D, rm.test I₀ s * value F a S₀ s) =
      measure D (sample F (dil n) (dil n)) S₀ a (collision I₀ (dil n) (dil n)) :=
    sum_congr rfl fun s hs => congrArg₂ (· * ·) (he s hs).1 (he s hs).2
  have he₂ : (∑ s ∈ D, rm.test I₀ s) =
      ∑ s ∈ D, collision I₀ (dil n) (dil n) s :=
    sum_congr rfl fun s hs => (he s hs).1
  rw [tag_split]
  dsimp only
  rw [he₁,he₂]
  apply hs.weaken (model_pos _ _).le
  have := sizeI_pos I₀
  gcongr
  · exact rm.range_sheet _ _
  · exact rm.range_sheet _ _

include rm in
theorem pair_error (hh : Ample P H) (hy : High H Y) :
    (((names H ×ˢ names H).card:ℝ)*exp (-Y/2))*exp (L P.card+4*(4*H)^2)
      ≤ exp (-Y/3)*P.card := by
  have hn := (rm.span hh).large
  rw [card_product,Nat.cast_mul,exp_add,exp_length (rm.populated hh)]
  have hl : ((names H).card:ℝ)*(names H).card*exp (-Y/2)*exp (4*(4*H)^2)*2 ≤
      exp (-Y/3) := by
    apply le_trans (b := exp H * exp H * exp (-Y/2)*exp (4*(4*H)^2)*exp 1)
    · gcongr <;> first | exact names_le _ | linarith [add_one_le_exp 1]
    simp only [← exp_add,exp_le_exp]
    nlinarith [hy.large rm.min,rm.min]
  linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) P.card)]

theorem extra_sieve (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hf : Free I₀ S₀) (hi : logN I₀.val ≤ L P.card/32)
    (hu : U ⊆ P) (hv : V ⊆ P) :
    Estimate (∑ s ∈ U ×ˢ V, rm.test I₀ s * value F a S₀ s)
      (∑ s ∈ U ×ˢ V, rm.test I₀ s) (model a S₀)
      (exp (-Y/3)*P.card*((sizeI I₀)⁻¹ * (√(U.card:ℝ) * √(V.card:ℝ)))) := by
  apply (Estimate.collect (fun _ hs => rm.pair_name (product_subset_product hu hv hs))
    (fun _ h => rm.fixed hh hy hr ha ha' hf hi hu hv h)).weaken (model_pos _ _).le
  have := sizeI_pos I₀
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (rm.pair_error hh hy) (by positivity))

theorem one (s : Segment) : rm.test 1 s = 1 := by
  unfold test
  change (if _ ∈ (1 : Ideal (𝓞 F.K)) then _ else _) = _
  rw [Ideal.one_eq_top,if_pos Submodule.mem_top]

include rm in
theorem sieve (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hu : U ⊆ P) (hv : V ⊆ P) :
    Estimate (∑ s ∈ U ×ˢ V, value F a S₀ s) (U.card*V.card) (model a S₀)
      (exp (-Y/3)*P.card*(√(U.card:ℝ) * √(V.card:ℝ))) := by
  have hi : logN (1 : NZ F.K).val ≤ L P.card/32 := by
    change logN (1 : Ideal (𝓞 F.K)) ≤ _
    rw [logN,map_one,Nat.cast_one,log_one]
    linarith [(rm.span hh).large]
  simpa only [rm.one,one_mul,sum_const,nsmul_eq_mul,mul_one,sizeI_one,inv_one,
    card_product,Nat.cast_mul] using rm.extra_sieve hh hy hr ha ha' (free_unit _) hi hu hv

end Room

end Wide

end Signal
end Erdos89.Rotation

end
