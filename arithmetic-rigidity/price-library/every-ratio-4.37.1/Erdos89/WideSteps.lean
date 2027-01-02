module

public import Erdos89.PopulationBand

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A E T B : Finset G}
    {k l m n : ℕ} {t K : ℝ} {h : G → ℝ}

set_option linter.unusedSectionVars false

/-- Only arguments from the support plus one copy of A enter the
sampling estimate. No density in an ambient group is required. -/
def valid (A B : Finset G) (h : G → ℝ) (k : ℕ) (t : ℝ) :=
  accurate (fun x : B => centered A h x) k t A.card

theorem valid_card (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (ht : 0 < t) (hu : t ≤ 1)
    (hd : 4 * B.card * Real.exp (-(k:ℝ)*t^2/4) ≤ t*A.card) :
    A.card ^ k ≤ 2 * (valid A B h k t).card := by
  have hv := accurate_card (f:=fun x : B => centered A h x) (fun _ => centered_abs ha hh _)
    (fun _ => centered_sum ha _ _) ht hu (Nat.cast_pos.mpr (card_pos.mpr ha))
    (k:=k) (by rw [Fintype.card_coe]; exact hd)
  rw [Fintype.card_coe] at hv
  exact hv

theorem valid_error (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hb : ∀ x ∉ B, ∀ a ∈ A, h (x-a) = 0)
    (ht : 0 < t) {w : Fin k → A} (hw : w ∈ valid A B h k t)
    {S : Finset G} (hS : S.card = A.card) :
    |∑ x ∈ S, err (centered A h) w x| ≤ 2*k*t*A.card := by
  let f : B → A → ℝ := fun x => centered A h x
  let J := badArgs f t w
  let U := J.image Subtype.val
  have hu : (U.card:ℝ) ≤ t*A.card := by
    unfold U
    rw [card_image_of_injective _ Subtype.val_injective]
    exact (mem_filter.mp hw).2
  have he (x : G) : |err (centered A h) w x| ≤ k*t + (if x ∈ U then (k:ℝ) else 0) := by
    split
    · apply le_add_of_nonneg_of_le (by positivity)
      apply (abs_sum_le_sum_abs _ _).trans
      simpa using sum_le_card_nsmul univ (fun i => |centered A h x (w i)|) 1
        (fun _ _ => centered_abs ha hh _ _)
    · rename_i hx
      rw [add_zero]
      by_cases hx' : x ∈ B
      · exact le_of_not_gt fun h' => hx (mem_image.mpr
          ⟨⟨x,hx'⟩,mem_filter.mpr ⟨mem_univ _,h'⟩,rfl⟩)
      · have hh : ∀ a : A, centered A h x a = 0 := by
          intro a
          unfold centered
          rw [hb _ hx' _ a.property,sum_eq_zero (fun a ha => hb _ hx' a ha)]
          simp
        simp only [err,hh,sum_const_zero,abs_zero]
        positivity
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun x _ => he x)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,hS,← sum_filter,sum_const,nsmul_eq_mul]
  have hle : S.filter (fun x => x ∈ U) ⊆ U := fun _ h => (mem_filter.mp h).2
  linarith [mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hle)).trans hu)
    (Nat.cast_nonneg k)]

theorem local_probe (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hb : ∀ x ∉ B, ∀ a ∈ A, h (x-a) = 0)
    (ht : 0 < t) {w : Fin k → A} (hw : w ∈ valid A B h k t) (x : G) :
    |probeSum h w x - k * correlate A h x / A.card| ≤ 2*k*t*A.card := by
  let f := fun a => x+a
  have hi : Function.Injective f := fun _ _ e => add_left_cancel e
  have h' := valid_error ha hh hb ht hw (card_image_of_injective A hi)
  rw [sum_image hi.injOn] at h'
  rw [← sum_err]
  exact h'

theorem local_shift (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hb : ∀ x ∉ B, ∀ a ∈ A, h (x-a) = 0) (hk : 0 < k) (ht : 0 < t)
    {v w : Fin k → A} (hv : v ∈ valid A B h k t) (hw : w ∈ valid A B h k t)
    {u : G} (hu : ∀ i, (w i:G) = (v i:G)+u) (x : G) :
    correlate A h x ≤ correlate A h (x+u) + 4*t*A.card^2 := by
  have h₀ := local_probe ha hh hb ht hv x
  have h₁ := local_probe ha hh hb ht hw (x+u)
  have h₂ : probeSum h w (x+u) = probeSum h v x := by
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro i _
    rw [hu,add_right_comm x u a,add_sub_add_right_eq_sub]
  rw [h₂] at h₁
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
  have hk' := Nat.cast_pos (α:=ℝ) |>.mpr hk
  have he : (k:ℝ) * correlate A h x / A.card - k * correlate A h (x+u) / A.card ≤
      4*k*t*A.card := by linarith [(abs_le.mp h₀).1,(abs_le.mp h₁).2]
  rw [← sub_div,div_le_iff₀ hp] at he
  apply le_of_mul_le_mul_left _ hk'
  linarith

end Erdos89.Additive

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A E T B : Finset G}
    {k l m n : ℕ} {t K : ℝ} {h : G → ℝ}

set_option linter.unusedSectionVars false

theorem pool {α β : Type*} [DecidableEq β] {D : Finset α} {I : Finset β}
    (f : α → β) (hi : I.Nonempty) (hf : ∀ x ∈ D, f x ∈ I) :
    ∃ F ⊆ D, D.card ≤ F.card*I.card ∧ ∀ x ∈ F, ∀ y ∈ F, f x = f y := by
  obtain ⟨y,_,hy⟩ := I.exists_max_image (fun y => (D.filter fun x => f x = y).card) hi
  exact ⟨_,filter_subset ..,card_le_mul_card_image_of_maps_to hf _ hy,
    fun _ h _ h' => (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm⟩

theorem common_translates (ha : A.Nonempty) (W : Finset (Fin k → A)) :
    ∃ T ⊆ A, W.card * A.card ≤ T.card * (A+A).card^k ∧
    ∀ x ∈ T, ∀ y ∈ T, ∃ v ∈ W, ∃ w ∈ W, ∀ i, (w i : G) = (v i : G) + (x-y) := by
  let f := fun z : (Fin k → A) × G => fun i => (z.1 i : G) + z.2
  let D := W ×ˢ A
  let I := Fintype.piFinset fun _ : Fin k => A+A
  have hi : I.Nonempty := by
    obtain ⟨x,hx⟩ := ha
    exact ⟨fun _ => x+x,Fintype.mem_piFinset.mpr fun _ => add_mem_add hx hx⟩
  have hf : ∀ x ∈ D, f x ∈ I := fun z hz => Fintype.mem_piFinset.mpr fun i =>
    add_mem_add (z.1 i).property (mem_product.mp hz).2
  obtain ⟨F,hF,hs,he⟩ := pool f hi hf
  have hin : Set.InjOn Prod.snd (↑F : Set ((Fin k → A) × G)) := by
    intro x hx y hy h
    refine Prod.ext ?_ h
    funext i
    apply Subtype.ext
    have hh := congrFun (he x hx y hy) i
    simp only [f,h] at hh
    exact add_right_cancel hh
  refine ⟨F.image Prod.snd,?_,?_,?_⟩
  · exact image_subset_iff.mpr fun _ h => (mem_product.mp (hF h)).2
  · rw [card_image_iff.mpr hin]
    simpa [D,I,Fintype.card_piFinset] using hs
  · intro x hx y hy
    obtain ⟨⟨v,x⟩,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨w,y⟩,hw,rfl⟩ := mem_image.mp hy
    refine ⟨v,(mem_product.mp (hF hv)).1,w,(mem_product.mp (hF hw)).1,?_⟩
    intro i
    have h : (w i : G) + y = (v i : G) + x := congrFun (he _ hw _ hv) i
    change (w i : G) = (v i : G) + (x-y)
    rw [← add_sub_assoc,← h,add_sub_cancel_right]

theorem double_step (ha : A.Nonempty) (ht : T ⊆ A) (he : E ⊆ A) :
    ∃ D ⊆ T, T.card * E.card ≤ D.card * (A+A-A).card ∧
    ∀ x ∈ D, ∀ y ∈ D, ∃ a ∈ E, ∃ b ∈ E, (2:ℕ) • (x-y) = a-b := by
  let f := fun z : G × G => z.1+z.1-z.2
  have hf : ∀ x ∈ T ×ˢ E, f x ∈ A+A-A := fun z hz =>
    sub_mem_sub (add_mem_add (ht (mem_product.mp hz).1) (ht (mem_product.mp hz).1))
      (he (mem_product.mp hz).2)
  obtain ⟨F,hF,hs,hq⟩ := pool f ((ha.add ha).sub ha) hf
  have hin : Set.InjOn Prod.fst (↑F : Set (G × G)) := by
    intro x hx y hy h
    refine Prod.ext h ?_
    have he := hq _ hx _ hy
    simpa only [f,h,sub_right_inj] using he
  refine ⟨F.image Prod.fst,image_subset_iff.mpr (fun _ h => (mem_product.mp (hF h)).1),?_,?_⟩
  · rw [card_image_iff.mpr hin]
    rwa [card_product] at hs
  · intro x hx y hy
    obtain ⟨⟨x,a⟩,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨y,b⟩,hb,rfl⟩ := mem_image.mp hy
    refine ⟨a,(mem_product.mp (hF ha)).2,b,(mem_product.mp (hF hb)).2,?_⟩
    have hh : x+x-a = y+y-b := hq _ ha _ hb
    simp only [two_smul]
    linear_combination (norm:=abel) hh

end Erdos89.Additive

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A E T B : Finset G}
    {k l m n : ℕ} {t K : ℝ} {h : G → ℝ}

set_option linter.unusedSectionVars false

def steps (A : Finset G) (h : G → ℝ) (T : Finset G) (t : ℝ) (m : ℕ) :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ i : ℕ, i < 2^m → ∀ x : G,
    correlate A h x ≤ correlate A h (x + i • (a-b)) + m*(4*t*A.card^2)

theorem steps_succ (ht : 0 ≤ t)
    (hs : ∀ a ∈ T, ∀ b ∈ T, ∀ x, correlate A h x ≤ correlate A h (x+(a-b)) + 4*t*A.card^2)
    (he : steps A h E t m) (hd : B ⊆ T)
    (hd' : ∀ x ∈ B, ∀ y ∈ B, ∃ a ∈ E, ∃ b ∈ E, (2:ℕ) • (x-y) = a-b) :
    steps A h B t (m+1) := by
  intro a ha b hb i hi x
  obtain ⟨u,hu,v,hv,h⟩ := hd' a ha b hb
  rw [pow_succ] at hi
  have h₀ := he _ hu _ hv (i/2) (by omega) x
  rw [← h,smul_smul] at h₀
  rw [Nat.cast_add,Nat.cast_one]
  rcases (show i = i/2*2 ∨ i = i/2*2+1 by omega) with h₁|h₁
  · rw [← h₁] at h₀
    linarith only [h₀,mul_nonneg ht (sq_nonneg (A.card:ℝ))]
  · have h₂ : x + i • (a-b) = x + (i/2*2) • (a-b) + (a-b) := by
      nth_rw 1 [h₁]
      rw [add_smul,one_smul,add_assoc]
    rw [h₂]
    linarith only [h₀,hs _ (hd ha) _ (hd hb) (x+(i/2*2) • (a-b))]

theorem binary_periods (ha : A.Nonempty)
    (ht : 0 ≤ t) (hk : 1 ≤ K)
    (hs : T ⊆ A) (hc : (A.card:ℝ) ≤ K*T.card)
    (hd : ((A+A-A).card:ℝ) ≤ K*A.card)
    (he : ∀ a ∈ T, ∀ b ∈ T, ∀ x, correlate A h x ≤ correlate A h (x+(a-b)) + 4*t*A.card^2)
    (m : ℕ) :
    ∃ E ⊆ A, (A.card:ℝ) ≤ K^(2*m) * E.card ∧ steps A h E t m := by
  induction m with
  | zero =>
    refine ⟨A,Subset.rfl,by simp,?_⟩
    intro a _ b _ i hi x
    simp only [pow_zero,Nat.lt_one_iff] at hi
    simp [hi]
  | succ m ih =>
    obtain ⟨E,hE,hm,he'⟩ := ih
    obtain ⟨D,hD,h₀,h₁⟩ := double_step ha hs hE
    refine ⟨D,hD.trans hs,?_,steps_succ ht he he' hD h₁⟩
    have hpos := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
    have hK : 0 < K := by linarith
    have h₂ : (E.card:ℝ) ≤ K^2*D.card := by
      apply le_of_mul_le_mul_left _ hpos
      have hh : (T.card:ℝ)*E.card ≤ D.card*(A+A-A).card := by exact_mod_cast h₀
      apply (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) E.card)).trans
      rw [mul_assoc]
      apply (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hd
        (Nat.cast_nonneg D.card))) hK.le).trans_eq
      ring
    exact hm.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ K^(2*m))).trans_eq (by
      rw [Nat.mul_succ,pow_add]; ring))

def halo (A : Finset G) (x : G) : ℝ := if x ∈ A-A then 1 else 0

theorem halo_bound (A : Finset G) (x : G) : 0 ≤ halo A x ∧ halo A x ≤ 1 := by
  unfold halo
  split <;> norm_num

theorem halo_support (A : Finset G) (x : G) (hx : x ∉ A+A-A)
    (a : G) (ha : a ∈ A) : halo A (x-a) = 0 := by
  apply if_neg
  rintro h
  obtain ⟨u,hu,v,hv,h⟩ := mem_sub.mp h
  exact hx (mem_sub.mpr ⟨_,add_mem_add hu ha,v,hv,by linear_combination (norm:=abel) h⟩)

theorem halo_zero (A : Finset G) : correlate A (halo A) 0 = (A.card:ℝ)^2 := by
  have hh (a) (ha : a ∈ A) : (∑ b ∈ A, halo A (0+a-b)) = (A.card:ℝ) := by
    rw [← mul_one (A.card:ℝ),← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun b hb => if_pos (by rw [zero_add]; exact sub_mem_sub ha hb)
  unfold correlate
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,sq]

theorem halo_mem {x : G} (h : 0 < correlate A (halo A) x) : x ∈ (A+A)-(A+A) := by
  by_contra hn
  apply h.ne'
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro b hb
  apply if_neg
  intro h
  obtain ⟨u,hu,v,hv,h⟩ := mem_sub.mp h
  exact hn (mem_sub.mpr ⟨_,add_mem_add hu hb,_,add_mem_add hv ha,
    by linear_combination (norm:=abel) h⟩)

end Erdos89.Additive

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A E T B : Finset G}
    {k l m n : ℕ} {t K : ℝ} {h : G → ℝ}

set_option linter.unusedSectionVars false

def tolerance (m : ℕ) := (8*(m:ℝ)^2)⁻¹

def samples (m : ℕ) := 4096*m^5

theorem tolerance_pos (hm : 1 ≤ m) : 0 < tolerance m := by
  unfold tolerance
  have : 0 < m := by omega
  positivity

theorem tolerance_cost (hm : 1 ≤ m) :
    tolerance m ≤ 1 ∧ 4*exp m * exp (-(samples m:ℝ)*(tolerance m)^2/4) ≤ tolerance m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  unfold tolerance
  constructor
  · exact inv_le_one_of_one_le₀ (by nlinarith)
  have he : -(samples m:ℝ)*((8*(m:ℝ)^2)⁻¹)^2/4 = -16*(m:ℝ) := by
    unfold samples
    push_cast
    field_simp
    <;> ring
  rw [he,mul_assoc,← Real.exp_add,show (m:ℝ)+ -16*m = -(15*m) by ring,Real.exp_neg,
    ← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h₀ : 6*(m:ℝ) ≤ exp (7*m) := by linarith [add_one_le_exp (7*m)]
  have h₁ := pow_le_pow_left₀ (by positivity) h₀ 2
  rw [sq (exp _),← Real.exp_add] at h₁
  exact le_trans (by nlinarith) (Real.exp_le_exp.mpr (show 7*(m:ℝ)+7*m ≤ 15*m by linarith))

theorem sampled (ha : A.Nonempty) (hm : 1 ≤ m)
    (hc : ((A+A).card:ℝ) ≤ exp m * A.card)
    (hd : ((A+A-A).card:ℝ) ≤ exp m * A.card) :
    ∃ T ⊆ A, (A.card:ℝ) ≤ exp (m*((samples m:ℝ)+1))*T.card ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ x, correlate A (halo A) x ≤
        correlate A (halo A) (x+(a-b)) + 4*tolerance m*A.card^2 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hk : 0 < samples m := by unfold samples; exact Nat.mul_pos (by decide) (pow_pos hm _)
  have hp : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ha)
  let W := valid A (A+A-A) (halo A) (samples m) (tolerance m)
  obtain ⟨hu,he⟩ := tolerance_cost hm
  have hs : A.card ^ samples m ≤ 2 * W.card := by
    apply valid_card ha (halo_bound A) (tolerance_pos hm) hu
    have hh := mul_le_mul_of_nonneg_right hd
      (exp_pos (-(samples m:ℝ)*(tolerance m)^2/4)).le
    linarith only [hh,mul_le_mul_of_nonneg_right he hp.le]
  obtain ⟨T,hT,h₁,h₂⟩ := common_translates ha W
  refine ⟨T,hT,?_,?_⟩
  · have hs' : (A.card:ℝ)^samples m ≤ 2*(W.card:ℝ) := by exact_mod_cast hs
    have ht' : (W.card:ℝ)*A.card ≤ T.card*((A+A).card:ℝ)^samples m := by exact_mod_cast h₁
    have hl : 2 ≤ exp m := by linarith [add_one_le_exp m]
    have hn := ht'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hc _) (Nat.cast_nonneg _))
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (A.card:ℝ)^samples m)
    calc
      _ ≤ 2 * (W.card * (A.card:ℝ)) := by rw [← mul_assoc]; gcongr
      _ ≤ exp m * (T.card * (exp m * A.card)^samples m) := by gcongr
      _ = _ := by rw [mul_pow,mul_add,mul_one,mul_comm _ (samples m:ℝ),
        Real.exp_add,Real.exp_nat_mul]; ring
  · intro a ha' b hb x
    obtain ⟨v,hv,w,hw,h⟩ := h₂ _ ha' _ hb
    exact local_shift ha (halo_bound A) (halo_support A) hk (tolerance_pos hm) hv hw h x

end Erdos89.Additive

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A E T B : Finset G}
    {k l m n : ℕ} {t K : ℝ} {h : G → ℝ}

set_option linter.unusedSectionVars false

def binaryLoss (m : ℕ) := 2*(m:ℝ)^2*((samples m:ℝ)+1)

def LongSet (A E : Finset G) (m : ℕ) :=
  ∀ (I : Finset ℕ) (g : ℕ → G) (c : ℕ → ℕ), I.card ≤ m →
    (∀ i ∈ I, g i ∈ E-E) → (∀ i ∈ I, c i < 2^m) →
      ∑ i ∈ I, c i • g i ∈ (A+A)-(A+A)

theorem steps.total (hs : steps A h E t m)
    {ι : Type*} {I : Finset ι} {g : ι → G} {c : ι → ℕ}
    (hg : ∀ i ∈ I, g i ∈ E-E) (hc : ∀ i ∈ I, c i < 2^m) :
    correlate A h 0 ≤ correlate A h (∑ i ∈ I, c i • g i) +
      I.card*(m*(4*t*A.card^2)) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have he := ih (fun _ hj => hg _ (mem_insert_of_mem hj)) (fun _ hj => hc _ (mem_insert_of_mem hj))
    obtain ⟨a,ha,b,hb,h₁⟩ := mem_sub.mp (hg _ (mem_insert_self ..))
    have hv := hs a ha b hb _ (hc _ (mem_insert_self ..)) (∑ j ∈ I, c j • g j)
    rw [h₁,add_comm _ (c i • g i)] at hv
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    linarith only [he,hv]

theorem steps.long (ha : A.Nonempty) (hm : 1 ≤ m)
    (hs : steps A (halo A) E (tolerance m) m)
    {ι : Type*} {I : Finset ι} {g : ι → G} {c : ι → ℕ} (hi : I.card ≤ m)
    (hg : ∀ i ∈ I, g i ∈ E-E) (hc : ∀ i ∈ I, c i < 2^m) :
    ∑ i ∈ I, c i • g i ∈ (A+A)-(A+A) := by
  have he := hs.total hg hc
  rw [halo_zero] at he
  have hp := tolerance_pos hm
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hh : (I.card:ℝ)*(m*(4*tolerance m*A.card^2)) ≤ (A.card:ℝ)^2/2 := by
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi)
      (by positivity : 0 ≤ m*(4*tolerance m*A.card^2))).trans_eq
    unfold tolerance
    field_simp
    <;> ring
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
  apply halo_mem
  linarith only [he,hh,sq_pos_of_pos hn]

theorem Small.local_steps (h : Small A k) (hm : 3*k ≤ m) :
    ∃ E ⊆ A, (A.card:ℝ) ≤ exp (binaryLoss m)*E.card ∧
      steps A (halo A) E (tolerance m) m := by
  have hp := h.pos
  have hm' : 1 ≤ m := by omega
  have h₀ : ((A+A-A).card:ℝ) ≤ exp m * A.card := by
    have he := h.growth 2 1
    rw [two_nsmul,one_nsmul] at he
    push_cast at he
    apply he.trans
    gcongr
    exact_mod_cast (show (2+1)*k ≤ m by omega)
  have h₁ : ((A+A).card:ℝ) ≤ exp m * A.card := by
    obtain ⟨x,hx⟩ := h.nonempty
    apply le_trans _ h₀
    apply Nat.cast_le.mpr
    exact card_le_card_of_injOn (fun a => a-x) (fun _ ha => sub_mem_sub ha hx)
      (fun _ _ _ _ e => sub_left_inj.mp e)
  obtain ⟨T,hT,h₂,h₃⟩ := sampled h.nonempty hm' h₁ h₀
  have h₄ : exp m ≤ exp (m*((samples m:ℝ)+1)) := by
    gcongr
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) (samples m)])
  obtain ⟨E,hE,hc,he⟩ := binary_periods h.nonempty (tolerance_pos hm').le
    (Real.one_le_exp_iff.mpr (by positivity)) hT h₂
    (h₀.trans (mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg _))) h₃ m
  refine ⟨E,hE,hc.trans_eq ?_,he⟩
  rw [← Real.exp_nat_mul]
  unfold binaryLoss
  push_cast
  ring_nf

end Erdos89.Additive

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A E T B : Finset G}
    {k l m n : ℕ} {t K : ℝ} {h : G → ℝ}

set_option linter.unusedSectionVars false

theorem reps {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty α]
    (A : Finset α) (f : α → β) :
    ∃ T ⊆ A, T.card = (A.image f).card ∧ Set.InjOn f (T : Set α) := by
  have hh : ∀ y ∈ A.image f, ∃ x ∈ A, f x = y := fun _ h => mem_image.mp h
  choose! g hg he using hh
  let T := (A.image f).image g
  have eq : T.image f = A.image f := by
    unfold T
    rw [image_image]
    exact (image_congr (g:=id) (fun y hy => he y hy)).trans image_id
  have hc : T.card = (A.image f).card :=
    le_antisymm card_image_le (eq ▸ card_image_le (s:=T) (f:=f))
  exact ⟨T,image_subset_iff.mpr hg,hc,card_image_iff.mp (eq ▸ hc.symm)⟩

variable {L : Type*} [AddCommGroup L] [DecidableEq L]

theorem diff_fiber (f : G →+ L) (h : ∀ x ∈ E, ∀ y ∈ E, f x = f y) :
    (A.image f).card * E.card ≤ (A-E).card := by
  obtain ⟨T,ht,he,hi⟩ := reps A f
  rw [← he,← card_product]
  apply card_le_card_of_injOn (fun p => p.1-p.2)
  · intro p hp
    exact sub_mem_sub (ht (mem_product.mp hp).1) (mem_product.mp hp).2
  · intro p hp q hq he
    obtain ⟨a,b⟩ := mem_product.mp hp
    obtain ⟨c,d⟩ := mem_product.mp hq
    have h₀ := congrArg f he
    simp only [map_sub,h _ b _ d,sub_left_inj] at h₀
    have h₁ := hi a c h₀
    simp only [h₁,sub_right_inj] at he
    exact Prod.ext h₁ he

theorem Small.visible (h : Small A k) (f : G →+ L)
    (hE : E ⊆ A) (hc : (A.card:ℝ) ≤ exp (binaryLoss m)*E.card)
    (hh : exp (binaryLoss m+k) < (A.image f).card) :
    ∃ a ∈ E-E, f a ≠ 0 := by
  by_contra! hf
  have he := diff_fiber (A:=A) f (E:=E) (fun _ ha _ hb =>
    sub_eq_zero.mp ((map_sub f _ _).symm.trans (hf _ (sub_mem_sub ha hb))))
  have hs : ((A.image f).card:ℝ)*E.card ≤ exp k * A.card := by
    apply le_trans _ h.diff
    exact_mod_cast he.trans (card_le_card (Finset.sub_subset_sub Subset.rfl hE))
  have hn : (0:ℝ) < E.card := pos_of_mul_pos_right
    ((Nat.cast_pos.mpr (card_pos.mpr h.nonempty)).trans_le hc) (exp_pos _).le
  rw [Real.exp_add] at hh
  linarith only [hs,mul_lt_mul_of_pos_right hh hn,mul_le_mul_of_nonneg_left hc (exp_pos k).le]

theorem steps.single (ha : A.Nonempty) (hm : 1 ≤ m)
    (hs : steps A (halo A) E (tolerance m) m) {x : G} (hx : x ∈ E-E)
    (i : ℕ) (hi : i < 2^m) :
    i • x ∈ (A+A)-(A+A) := by
  simpa using hs.long ha hm (I:={0}) (g:=fun _ : ℕ => x) (c:=fun _ => i)
    (by simpa) (fun _ _ => hx) (fun _ _ => hi)

end Erdos89.Additive

end
