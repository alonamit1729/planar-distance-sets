module

public import Erdos89.WordShifts

@[expose] public section

/-!
# Almost periods for an additive correlation
-/

noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}

variable {h : G → ℝ}

def correlate (A : Finset G) (h : G → ℝ) (x : G) :=
  ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)

def centered (A : Finset G) (h : G → ℝ) (x : G) (a : A) :=
  h (x-(a:G)) - (∑ b ∈ A, h (x-b)) / A.card

omit [DecidableEq G] [Fintype G] in
theorem centered_sum (ha : A.Nonempty) (h : G → ℝ) (x : G) :
    ∑ a, centered A h x a = 0 := by
  have hp : (A.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr ha)).ne'
  simp only [centered,sum_sub_distrib,sum_coe_sort A (fun a => h (x-a)),sum_const,card_univ,
    Fintype.card_coe,nsmul_eq_mul,mul_div_cancel₀ _ hp,sub_self]

omit [DecidableEq G] [Fintype G] in
theorem centered_abs (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (x : G) (a : A) :
    |centered A h x a| ≤ 1 := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
  have h₀ : (0:ℝ) ≤ ∑ b ∈ A, h (x-b) := sum_nonneg (fun _ _ => (hh _).1)
  have h₁ : (∑ b ∈ A, h (x-b)) / A.card ≤ 1 := by
    rw [div_le_iff₀ hp,one_mul]
    simpa using sum_le_card_nsmul A (fun b => h (x-b)) 1 (fun _ _ => (hh _).2)
  rw [centered,abs_le]
  constructor <;> linarith [(hh (x-(a:G))).1,(hh (x-(a:G))).2,div_nonneg h₀ hp.le]

def probeSum (h : G → ℝ) (w : Fin k → A) (x : G) :=
  ∑ a ∈ A, ∑ i, h (x+a-(w i:G))

omit [DecidableEq G] [Fintype G] in
theorem sum_err (A : Finset G) (w : Fin k → A) (h : G → ℝ) (x : G) :
    (∑ a ∈ A, err (centered A h) w (x+a)) =
      probeSum h w x - k * correlate A h x / A.card := by
  simp only [err,centered,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    probeSum,correlate,← mul_sum,← sum_div,mul_div_assoc]

theorem probe_approx (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (ht : 0 < t)
    {w : Fin k → A} (hw : w ∈ accurate (centered A h) k t A.card) (x : G) :
    |probeSum h w x - k * correlate A h x / A.card| ≤ 2*k*t*A.card := by
  let f := fun a => x+a
  have hi : Function.Injective f := fun _ _ e => add_left_cancel e
  have hc : ((A.image f).card : ℝ) = A.card := by rw [card_image_of_injective _ hi]
  have h' := accurate_error (centered_abs ha hh) ht.le hw hc
  rw [sum_image hi.injOn] at h'
  rw [← sum_err]
  exact h'

theorem shift_estimate (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hk : 0 < k) (ht : 0 < t) {v w : Fin k → A}
    (hv : v ∈ accurate (centered A h) k t A.card)
    (hw : w ∈ accurate (centered A h) k t A.card)
    {u : G} (hu : ∀ i, (w i:G) = (v i:G)+u) (x : G) :
    correlate A h x ≤ correlate A h (x+u) + 4*t*A.card^2 := by
  have h₀ := probe_approx ha hh ht hv x
  have h₁ := probe_approx ha hh ht hw (x+u)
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
