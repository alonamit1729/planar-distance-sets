module

public import Erdos89.UniformPlaces

@[expose] public section

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField
set_option linter.unusedSectionVars false
variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

/-- Fixed exponents for the medium characteristics. In particular the
price exponent t is independent of the final moment n. -/
structure Exponents (A γ η t : ℝ) (l n : ℕ) : Prop where
  high : 1 ≤ A
  low : 0 < γ
  start : 0 < l
  cost : 20000000000 < (l:ℝ)*γ
  base : 20000000000 < t
  cover : (↑(2*(8*l)):ℝ)*A < t
  saving : 0 < η
  margin : η < γ / 100
  budget : 4*((l:ℝ)+1)*η < 0.001
  length : 8*l ≤ n
  moment : 66*t+η < (n:ℝ)*γ

theorem exponents (hA : 1 ≤ A) (hg : 0 < γ) :
    ∃ η t l n, Exponents A γ η t l n := by
  obtain ⟨l,hl⟩ := exists_nat_gt (20000000000 / γ)
  have h := (div_lt_iff₀ hg).mp hl
  have hp : (0:ℝ) < l := (by positivity : (0:ℝ) < 20000000000 / γ).trans hl
  have h₁ : 0 < 4*((l:ℝ)+1) := by positivity
  obtain ⟨η,he,hη⟩ := exists_between
    (show (0:ℝ) < min (γ/100) (0.001/(4*((l:ℝ)+1))) by positivity)
  let t : ℝ := 20000000001 + ↑(2*(8*l))*A
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((66*t+η)/γ) (↑(8*l):ℝ))
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hn
  refine ⟨η,t,l,n,hA,hg,Nat.cast_pos.mp hp,h,?_,?_,he,(lt_min_iff.mp hη).1,?_,
    (Nat.cast_lt.mp hb).le,(div_lt_iff₀ hg).mp ha⟩
  · have hh : 0 ≤ (↑(2*(8*l)):ℝ)*A := mul_nonneg (by positivity) (by linarith)
    unfold t
    linarith
  · unfold t
    linarith
  · rw [mul_comm]
    exact (lt_div_iff₀ h₁).mp (lt_min_iff.mp hη).2

variable {t : ℝ}

theorem Exponents.limits (h : Exponents A γ η t l n) :
    ∀ᶠ x in atTop, 2 * exp (1260000*x)^9204 * ((exp (0.7*x)^64)^17)^8 ≤ exp (γ*x)^l ∧
      exp (A*x)^(2*(8*l)) ≤ exp (t*x) ∧
      2 * exp (1260000*x)^9204 ≤ exp (t*x)^16 ∧
      2 * Small.overhead n * exp (0.7*x) ≤ exp (t*x) ∧
      2^n * (2 * exp (t*x)^66) * (1 + A*x)^n * exp (η*x) ≤ exp (γ*x)^n := by
  have hc := h.cost
  have hb := h.base
  have hm := h.moment
  have hl := h.cover
  simp_rw [pow_scale γ, pow_scale t _ 16]
  repeat' apply Eventually.and
  · rate_bound
  · exact (Rate.pow (Rate.power A) _).le hl
  · rate_bound
  · rate_bound
  · rate_bound
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField
set_option linter.unusedSectionVars false
variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

variable {t : ℝ} (h : Exponents A γ η t l n)
include h

theorem Exponents.area :
    ∀ᶠ x in atTop, 1000 * Small.overhead n * exp (η*x) ≤ exp ((2*η)*x) ∧
      exp ((2*η)*x) ^ 4 ≤ exp (0.001*x) ∧
      3 * (4 * (256 * exp ((2*η)*x)^2)) ^ (l+1) ≤ exp (0.001*x) := by
  have he := h.saving
  have hb := h.budget
  have hp : 1 ≤ l := h.start
  have hl : (1:ℝ) ≤ l := by exact_mod_cast hp
  repeat' apply Eventually.and
  · rate_bound
  · rate_bound
    nlinarith
  · rate_bound

theorem Exponents.rates :
    ∀ᶠ x in atTop,
      100*x^3 * (7 / exp (η*x)) ≤ exp ((-η/2)*x) ∧
      (exp (γ*x)+1)*(100*x^3) + 100*x^3 *
        (exp ((2*η)*x)^3 + (8*l:ℕ) + (8*l:ℕ) + (exp (γ*x)+n)) ≤ exp ((2*γ)*x) := by
  have he := h.saving
  have hb := h.margin
  have hg := h.low
  apply Eventually.and
  · rate_bound
  · rate_bound
    exact ⟨⟨by linarith,hg⟩,by linarith,hg⟩

theorem Exponents.space (hd : 0 < δ) :
    ∀ᶠ x in atTop, (exp (A*x) + 1)*(100*x^3) ≤ big (δ/4) x ∧
      exp (100*x^3*(A*x)) ≤ big (δ/4) x ∧
      (big (δ/4) x)^(n+1) * (big (δ/4) x)^(2*n) ≤ big δ x ∧
      ((exp (0.7*x)^64)^17)^4 ≤ big δ x ∧
      (exp (t*x)^1024)^80 ≤ big δ x ∧ (exp (t*x)^1024)^40 ≤ big δ x ∧
      exp (A*x)^n * exp (t*x)^8 ≤ big δ x ∧
      16 * exp ((2*η)*x) < big δ x := by
  repeat' apply Eventually.and
  · apply Rate.subpower
    · rate_term
    · positivity
  · simp only [big,exp_le_exp]
    rate_bound
  · simp_rw [← pow_add]
    exact big_pow (by linarith) _
  · apply Rate.subpower _ hd
    rate_term
  · apply Rate.subpower _ hd
    rate_term
  · apply Rate.subpower _ hd
    rate_term
  · apply Rate.subpower _ hd
    rate_term
  · filter_upwards [((Rate.const 17).mul (Rate.power (2*η))).subpower hd] with x hx
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by norm_num) (exp_pos _)) hx
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField
set_option linter.unusedSectionVars false
variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

variable {t : ℝ} (h : Exponents A γ η t l n)
include h

set_option maxHeartbeats 1500000 in
theorem Exponents.schedule (hd : 0 < δ) :
    ∀ᶠ x in atTop, ∀ {P C H N}, Region P C H N δ x →
      ∀ {F : StableField}, (Module.finrank ℚ F.K:ℝ) ≤ 100*x^3 →
      ∀ I : Finset (Place F.K), Set.InjOn prime (I : Set (Place F.K)) →
      (∀ i ∈ I, exp (γ*x) ≤ (prime i:ℝ)) → (∀ i ∈ I, (prime i:ℝ) ≤ exp (A*x)) →
      ∃ k m, Small.Schedule P I (F := F) id C H (exp (0.001*x)) (exp (0.7*x))
        (exp (100*x)) N (big (δ/2) x) (exp (0.001*x)) (exp (210*x))
        (big (δ/4) x) (exp (1260000*x)) (exp ((2*η)*x)) (exp (η*x)) (exp (t*x)) k m n l := by
  have st := stage_choice hd (le_refl 100)
  rw [show (2:ℝ)*100+10 = 210 by norm_num] at st
  have ht : 0 < t := by linarith [h.base]
  have hA : 0 ≤ A := by linarith [h.high]
  filter_upwards [st,space_choice hd (show (0:ℝ) < 210 by norm_num)
      (show (5000:ℝ)*210 ≤ 1260000 by norm_num) A n,
    h.limits,h.area,h.space hd,grows (show (0:ℝ) < 0.7 by norm_num) (Small.overhead n),
    grows h.saving 16,grows ht 1024,big_ge (show 0 < δ/4 by positivity) (n+1),
    eventually_ge_atTop (0:ℝ)] with x hs hr hl ha hd' hy hv ht' hb hx P C H N hP F hf I ip hlo hhi
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hl
  obtain ⟨h₅,h₆,h₇⟩ := ha
  obtain ⟨h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅⟩ := hd'
  obtain ⟨k,m,hr⟩ := hr
  have he : 1 ≤ exp (A*x) := one_le_exp_iff.mpr (mul_nonneg hA hx)
  have hz := hP.space.trans hP.cap
  have hs' := hs hP
  have hi : (I.card:ℝ) ≤ big (δ/4) x := by
    apply le_trans (Small.small_size (Levels.multiplicity I) (by positivity) hhi (exp_pos _).le)
    exact le_trans (mul_le_mul_of_nonneg_left hf (by positivity)) h₈
  refine ⟨k,m,⟨⟨hs',ip,fun i h => ?_,fun _ ho hc => hr.joint (ps := id) he hhi ho hc⟩,
    ⟨hi,hb,h₁₀.trans hP.many,h₅,hv,h₆⟩,
    ⟨hs'.base,hy,h.length,h.start,h₁₁.trans hP.space,?_⟩,
    ⟨⟨hP.toRegular,hP.one,ht',h₁₂.trans hz,h₁₃.trans hP.space⟩,?_,?_,h₃,h₄⟩,
    h₁₅.trans_le hz,h₇⟩⟩
  · exact (norm_estimate (ps := id) hf hA hx hhi i h).trans h₉
  · intro D ho hc
    exact h₁.trans (Levels.prod_lower id (exp_pos _).le hlo ho hc)
  · intro D ho hc
    exact (Levels.prod_upper id he hhi ho hc).trans h₂
  · intro D ho hc
    exact (mul_le_mul_of_nonneg_right (Levels.prod_upper id he hhi ho hc)
      (by positivity)).trans (h₁₄.trans hP.space)
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField
set_option linter.unusedSectionVars false
variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

variable {t : ℝ} (h : Exponents A γ η t l n)
include h

theorem Exponents.orders (hd : 0 < δ) :
    ∀ᶠ x in atTop, ∀ {P C H N}, Region P C H N δ x →
      ∀ {F : StableField}, Realization P F → (Module.finrank ℚ F.K:ℝ) ≤ 100*x^3 →
      ∀ {E w r}, Small.PairUpper P E w r → 0 ≤ w → exp ((n*A+η)*x) ≤ r →
      ∀ I : Finset (Place F.K), (∀ i ∈ I, (prime i:ℝ) ≤ exp (A*x)) →
      ∀ {i : Bool} (X : Axis P F i), Small.MostlyFixed X id I E
        (exp ((-η/2)*x) * w * P.card^2) (exp ((2*γ)*x)) := by
  filter_upwards [h.schedule hd,h.limits,h.rates,eventually_ge_atTop (0:ℝ)]
    with x hs hl hb hx P C H N hP F hF hf E w r p hw hr I hi i X
  have hA : 0 ≤ A := by linarith [h.high]
  have he := h.saving
  have hv : exp (η*x) ≤ r := le_trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hx)) hr
  have ht : exp (A*x)^n ≤ r := by
    rw [pow_scale]
    exact le_trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he.le) hx)) hr
  have h₁ := hl.2.2.2.2
  rw [← log_exp (A*x)] at h₁
  have ho := Levels.layered (X := X) (G := I) (exp_pos (γ*x)).le
    (fun O hO ip lo => by
      have up : ∀ i ∈ O, (prime i:ℝ) ≤ exp (A*x) := fun i h => hi _ (hO h)
      obtain ⟨k,m,c⟩ := hs hP hf O ip lo up
      exact Levels.from_schedule c hF p hv ht (one_le_exp_iff.mpr (mul_nonneg hA hx))
        up (exp_pos _) h₁ X)
  apply Levels.fixed_mono ho
  · calc
      _ = (Module.finrank ℚ F.K:ℝ) * (7 / exp (η*x)) * w * P.card^2 := by ring
      _ ≤ _ := by
        gcongr
        exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans hb.1
  · apply le_trans _ hb.2
    gcongr

omit h in
theorem all_small (hd : 0 < δ) (hA : 1 ≤ A) (hg : 0 < γ) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ x in atTop, ∀ {P C H N}, Region P C H N δ x →
      ∀ {F : StableField}, Realization P F → (Module.finrank ℚ F.K:ℝ) ≤ 100*x^3 →
      ∀ I : Finset (Place F.K), (∀ i ∈ I, (prime i:ℝ) ≤ exp (A*x)) →
      ∀ {i : Bool} (X : Axis P F i), Small.MostlyFixed X id I P.offDiag
        (exp ((-e)*x) * P.card^2) (exp ((2*γ)*x)) := by
  obtain ⟨η,t,l,n,h⟩ := exponents hA hg
  refine ⟨η/2,half_pos h.saving,?_⟩
  filter_upwards [h.orders hd] with x hs P C H N hP F hF hf I hi i X
  simpa only [neg_div,mul_one] using
    hs hP hF hf (Small.plain P (exp_pos _)) zero_le_one le_rfl I hi X
end Erdos89.Growth

end
