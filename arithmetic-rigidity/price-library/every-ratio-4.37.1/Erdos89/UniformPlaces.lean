module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.OrderLayers

@[expose] public section

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

/-- Polynomial order in the variable exp x, allowing subpower factors. -/
def Rate (f : ℝ → ℝ) (a : ℝ) :=
  ∀ b : ℝ, a < b → ∀ᶠ x in atTop, |f x| ≤ exp (b*x)

theorem grows (ha : 0 < a) (t : ℝ) :
    ∀ᶠ x in atTop, t ≤ exp (a*x) :=
  (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually (eventually_ge_atTop t)

theorem Rate.lt (h : Rate f a) (hb : a < b) :
    ∀ᶠ x in atTop, f x < exp (b*x) := by
  obtain ⟨c,ha,hc⟩ := exists_between hb
  filter_upwards [h c ha, eventually_gt_atTop 0] with x hx hx'
  exact ((le_abs_self _).trans hx).trans_lt (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hc hx'))

theorem Rate.le (h : Rate f a) (hb : a < b) :
    ∀ᶠ x in atTop, f x ≤ exp (b*x) := (h.lt hb).mono fun _ h => h.le

theorem Rate.const (t : ℝ) : Rate (fun _ => t) 0 := fun _ h => grows h |t|

theorem Rate.self : Rate (fun x => x) 0 := by
  intro b hb
  filter_upwards [grows (half_pos hb) (2/b),eventually_ge_atTop 0] with x hx hx'
  rw [abs_of_nonneg hx', show b*x = b/2*x + b/2*x by ring,exp_add]
  have ht : b/2*x ≤ exp (b/2*x) := by linarith [add_one_le_exp (b/2*x)]
  exact le_trans (le_of_eq (show x = 2/b*(b/2*x) by field_simp))
    (mul_le_mul hx ht (by positivity) (exp_pos _).le)

theorem Rate.power (a : ℝ) : Rate (fun x => exp (a*x)) a := by
  intro b hb
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le hx)

theorem Rate.mul (h : Rate f a) (k : Rate g b) : Rate (fun x => f x * g x) (a+b) := by
  intro c hc
  obtain ⟨u,hu,hv⟩ := exists_between (show a < c-b by linarith)
  filter_upwards [h u hu,k (c-u) (by linarith)] with x hx hy
  rw [abs_mul,show c*x = u*x+(c-u)*x by ring,exp_add]
  exact mul_le_mul hx hy (abs_nonneg _) (exp_pos _).le

theorem Rate.div (h : Rate f a) (b : ℝ) : Rate (fun x => f x / exp (b*x)) (a-b) := by
  simpa only [neg_mul,exp_neg,sub_eq_add_neg,div_eq_mul_inv] using h.mul (Rate.power (-b))

theorem Rate.pow (h : Rate f a) (n : ℕ) : Rate (fun x => f x ^ n) (n*a) := by
  induction n with
  | zero => simpa using Rate.const 1
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ,add_mul,one_mul] using ih.mul h

theorem Rate.add (h : Rate f a) (k : Rate g b) : Rate (fun x => f x + g x) (max a b) := by
  intro c hc
  obtain ⟨u,hu,hv⟩ := exists_between hc
  filter_upwards [h u ((le_max_left _ _).trans_lt hu),k u ((le_max_right _ _).trans_lt hu),
    grows (sub_pos.mpr hv) 2] with x hx hy hz
  calc
    _ ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ exp (u*x) + exp (u*x) := add_le_add hx hy
    _ ≤ exp (c*x) := by
      rw [← two_mul,show c*x = (c-u)*x+u*x by ring,exp_add]
      exact mul_le_mul_of_nonneg_right hz (exp_pos _).le

theorem Rate.mono (h : Rate f a) (hb : a ≤ b) : Rate f b :=
  fun c hc => h c (hb.trans_lt hc)

theorem Rate.ceil (h : Rate f 0) : Rate (fun x => (⌈f x⌉₊ : ℝ)) 0 := by
  intro c hc
  filter_upwards [h c hc, (Rate.const 2 |>.mul h).le (b := c) (by simpa),
    grows hc 2] with x hx hy hz
  rw [abs_of_nonneg (by positivity)]
  by_cases hf : f x ≤ 0
  · simp [Nat.ceil_eq_zero.mpr hf,(exp_pos _).le]
  · linarith [Nat.ceil_lt_add_one (not_le.mp hf).le]
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

theorem Rate.small (h : Rate f a) (ha : a < 0) (ht : 0 < b) :
    ∀ᶠ x in atTop, f x ≤ b := by
  obtain ⟨c,ha,hc⟩ := exists_between ha
  filter_upwards [h.le ha,grows (neg_pos.mpr hc) b⁻¹] with x hx hy
  rw [neg_mul,exp_neg, inv_le_inv₀ ht (exp_pos _)] at hy
  exact hx.trans hy

theorem Rate.subpower (h : Rate f a) (hb : 0 < b) :
    ∀ᶠ x in atTop, f x ≤ exp (exp (b*x)) := by
  filter_upwards [h.le (lt_add_one a),((Rate.const (a+1)).mul Rate.self).le (b := b) (by simpa)]
    with x hx hy
  exact hx.trans (exp_le_exp.mpr hy)

theorem pow_scale (a x : ℝ) (n : ℕ) :
    exp (a*x) ^ n = exp ((n*a)*x) := by rw [mul_assoc,exp_nat_mul]

theorem add_scale (a b x : ℝ) :
    exp (a*x) * exp (b*x) = exp ((a+b)*x) := by rw [add_mul,exp_add]

theorem exp_unit (x : ℝ) : exp x = exp (1*x) := by rw [one_mul]

theorem pow_scale_le (x y : ℝ) (n : ℕ) : exp x ^ n ≤ exp y ↔ (n:ℝ)*x ≤ y := by
  rw [← exp_nat_mul, exp_le_exp]

theorem double (ha : a < b) (n : ℕ) :
    ∀ᶠ x in atTop, exp (exp (a*x)) ^ n ≤ exp (exp (b*x)) := by
  simp_rw [pow_scale_le]
  exact ((Rate.const n).mul (Rate.power a)).le (by simpa using ha)

/-- Compute an exponent by structural recursion on products, sums, and powers. -/
macro "rate_term" : tactic =>
  `(tactic| (repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))

macro "rate_bound" : tactic =>
  `(tactic| (first | apply Rate.le | apply Rate.lt <;> skip
             rate_term
             all_goals (try norm_num)
             all_goals (try linarith)))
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

def big (δ x : ℝ) := exp (exp (δ*x))

theorem big_ge (hd : 0 < δ) (C : ℝ) : ∀ᶠ x in atTop, C ≤ big δ x :=
  (Rate.const C).subpower hd

theorem big_bound (ha : 0 < δ) (b : ℝ) :
    ∀ᶠ x in atTop, exp (b*x) ≤ big δ x := (Rate.power b).subpower ha

theorem big_pow (ha : a < b) (n : ℕ) :
    ∀ᶠ x in atTop, big a x ^ n ≤ big b x := double ha n

theorem big_mono (hx : 0 ≤ x) (ha : a ≤ b) : big a x ≤ big b x :=
  exp_le_exp.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hx))

theorem big_one (a x : ℝ) : 1 ≤ big a x := one_le_exp_iff.mpr (exp_pos _).le

def bins (c x : ℝ) := ⌈c*x⌉₊

theorem bins_rate (c : ℝ) : Rate (fun x => (bins c x : ℝ)) 0 :=
  Rate.ceil (by exact Rate.mul (Rate.const c) Rate.self |>.mono (by simp))

theorem slack_rate (c : ℝ) : Rate (fun x =>
    Additive.binaryLoss (200*bins c x) + bins c x) 0 := by
  unfold Additive.binaryLoss Additive.samples
  push_cast
  apply Rate.mono
  repeat' first | exact bins_rate c | apply Rate.const | apply Rate.mul | apply Rate.add | apply Rate.pow
  norm_num

theorem bin_choices (hc : 0 < c) (hd : 0 < δ) (n : ℕ) :
    ∀ᶠ x in atTop, 0 < bins c x ∧ 2*n ≤ 200*bins c x ∧
      exp (c*x) ≤ exp (bins c x) ∧ exp (c*x) ^ 50 ≤ 2 ^ (200*bins c x) ∧
      (2:ℝ) ^ (200*bins c x) ≤ big δ x ∧
      exp (Additive.binaryLoss (200*bins c x) + bins c x) ≤ big δ x := by
  have hm : ∀ᶠ x in atTop, ((200:ℝ)*bins c x) * log 2 ≤ exp (δ*x) := by
    apply Rate.le
    · exact ((Rate.const 200 |>.mul (bins_rate c)).mul (Rate.const _))
    · simpa
  filter_upwards [hm,(slack_rate c).le hd,
    (tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop (2*(n:ℝ))),
    eventually_gt_atTop (0:ℝ)] with x h₁ h₂ h₃ hx
  have hk : c*x ≤ bins c x := Nat.le_ceil _
  have h₄ : 2*(n:ℝ) ≤ bins c x := le_trans h₃ hk
  have h₅ : 2*n ≤ bins c x := by exact_mod_cast h₄
  have h₆ : 0 < c*x := mul_pos hc hx
  have he : (2:ℝ) ^ (200*bins c x) = exp ((200*bins c x)*log 2) := by
    rw [← Nat.cast_ofNat (n := 200) (R := ℝ), ← Nat.cast_mul,exp_nat_mul,exp_log (by norm_num)]
  refine ⟨Nat.ceil_pos.mpr h₆, by omega, exp_le_exp.mpr hk,?_,?_,exp_le_exp.mpr h₂⟩
  · rw [he,← exp_nat_mul,exp_le_exp]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (bins c x) : (0:ℝ) ≤ _)]
  · rw [he]
    exact exp_le_exp.mpr h₁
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

/-- Room for simultaneous tests on any sublist of at most n primes,
each at most exp(A*x). -/
structure Space (K Q Z B M t : ℝ) (n : ℕ) (k m : ℕ) extends Reserves K Z B M k m where
  size : 2 * n ≤ m
  signs : (4:ℝ) ^ n ≤ M
  primes : t ^ n ≤ 2 ^ m
  sample : 8 * ((n:ℝ)*2) ≤ Q
  pack : B * (B ^ 257) ^ (n * 2) ≤ K

theorem space_choice (hd : 0 < δ) (hz : 0 < a) (hb : 5000*a ≤ b) (A : ℝ) (n : ℕ) :
    ∀ᶠ x in atTop, ∃ k m, Space (big (δ/2) x) (exp (0.001*x)) (exp (a*x))
      (big (δ/4) x) (exp (b*x)) (exp (A*x)) n k m := by
  let c := max b (n*A)
  have hc : b ≤ c := le_max_left _ _
  have hc' : n*A ≤ c := le_max_right _ _
  have hb' : 0 < b := by linarith
  have hd' : 0 < δ/4 := by positivity
  have hd'' : δ/4 < δ/2 := by linarith
  filter_upwards [bin_choices (hb'.trans_le hc) hd' n,
    grows hz 1024, grows hb' (4^n),grows (show (0:ℝ) < 0.001 by norm_num) (8*(n*2)),
    (Rate.pow (Rate.power a) 1000).subpower hd',
    big_pow hd'' 512,big_pow hd'' (1+257*(n*2)),eventually_ge_atTop 0]
    with x h h₁ h₂ h₃ h₄ h₅ h₆ hx
  obtain ⟨hk,hl,he,hs,hu,hd⟩ := h
  have hm : exp (b*x) ≤ exp (c*x) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hx)
  refine ⟨bins c x, 200*bins c x,
    ⟨⟨⟨h₁,h₄,h₅⟩,?_,hm.trans he,hk,by omega,(pow_le_pow_left₀ (exp_pos _).le hm _).trans hs,
      hu,hd⟩,hl,h₂,?_,h₃,?_⟩⟩
  · rw [pow_scale,exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by norm_num; exact hb) hx
  · apply le_trans _ hs
    rw [pow_scale,pow_scale,exp_le_exp]
    apply mul_le_mul_of_nonneg_right _ hx
    push_cast
    linarith
  · rwa [pow_add,pow_one,pow_mul] at h₆

theorem Space.joint (r : Space K Q Z B M T n k m)
    (ht : 1 ≤ T) (hp : ∀ i ∈ I, (prime (ps i) : ℝ) ≤ T) (ho : O ⊆ I) (hc : O.card ≤ n)
    (ip : Function.Injective (prime ∘ Small.atList ps O)) :
    JointRoom (system (Small.atList ps O) ip) K Q Z B M k m := by
  have hb : 1 ≤ B := le_trans (one_le_pow₀ (by linarith [r.base] : 1 ≤ Z)) r.large
  refine ⟨r.toReserves,?_,?_,?_,?_,?_⟩
  · rw [Fintype.card_coe]
    exact (Nat.mul_le_mul_left _ hc).trans r.size
  · rw [Fintype.card_coe]
    exact (pow_le_pow_right₀ (by norm_num) hc).trans r.signs
  · have h := (Levels.prod_upper ps ht hp ho hc).trans r.primes
    unfold Digits.moduli system Small.atList
    rw [Finset.univ_eq_attach,prod_attach O (fun i => prime (ps i))]
    unfold Classes.prodP at h
    exact_mod_cast h
  · rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
    push_cast
    exact (by gcongr : 8*((O.card : ℝ)*2) ≤ 8*((n:ℝ)*2)).trans r.sample
  · rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
    apply le_trans _ r.pack
    gcongr
    exact one_le_pow₀ hb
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

/-- x is log S. This input also permits the more restrictive number
of rectangles available for points that already lie in a box. -/
structure Region (P : Finset ℂ) (C H N δ x : ℝ) extends Regular P C H where
  one : 1 ≤ C
  cap : H ≤ P.card
  space : big δ x ≤ H
  many : big δ x ≤ N
  law : RectLaw P H N (2 * exp (0.001*x) * exp (0.001*x)^2)
    (Local.scale P C / exp (0.7*x))

theorem stage_choice (hd : 0 < δ) (hj : 100 ≤ j) :
    ∀ᶠ x in atTop, ∀ {P C H N}, Region P C H N δ x →
      Stage P C H (exp (0.001*x)) (exp (0.7*x)) (exp (j*x)) N
        (big (δ/2) x) (exp (0.001*x)) (exp ((2*j+10)*x)) := by
  have hs : ∀ᶠ x in atTop, exp (j*x)^2 * 1024 * exp (0.7*x) ≤ exp ((2*j+10)*x) := by
    rate_bound
  have ht : ∀ᶠ x in atTop, 4 * exp (0.001*x) * exp (j*x) ≤ exp ((2*j+10)*x) := by
    rate_bound
  have hr : ∀ᶠ x in atTop, exp (0.7*x)^110 ≤ exp (j*x) := by rate_bound
  have hl : ∀ᶠ x in atTop, exp (0.001*x) ≤ exp (0.7*x) := by rate_bound
  filter_upwards [hs,ht,hr,hl,
    grows (show (0:ℝ) < 0.7 by norm_num) 1024, grows (show (0:ℝ) < 0.001 by norm_num) 4096,
    big_pow (show δ/2 < δ by linarith) 2,big_bound (half_pos hd) j,
    (Rate.pow (Rate.power 0.7) 100).subpower hd]
    with x hs ht hr hl hy hq hk hj' hu P C H N h
  have h₁ := big_one (δ/2) x
  have h₂ := (le_self_pow₀ h₁ (by decide : 2 ≠ 0)).trans hk
  refine ⟨h.toRegular,hy,by linarith,by linarith,hl,hr,?_,hs,ht,hk.trans h.space,
    (h₂.trans h.space).trans h.cap,hu.trans h.space,h.law⟩
  apply le_trans _ (hk.trans h.many)
  rw [sq]
  exact mul_le_mul_of_nonneg_right hj' (by linarith)

theorem region_first (C : ℝ) (hc : 1 ≤ C) (hC : SparseCount C) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ exp (W n / 100) →
      ∀ N, big 0.1 (W n) ≤ N → Region P C (big 0.15 (W n)) N 0.1 (W n) := by
  have he : ∀ᶠ x in atTop, 4 * (2*exp (0.001*x)*exp (0.001*x)^2)^2 * exp (0.01*x) *
      (C * exp (1*x) / exp (0.7*x) + 128*C*exp (0.15*x)) < exp (0.5*x) := by
    rate_bound
  have hu : ∀ᶠ x in atTop, 2 * (2*exp (0.001*x)*exp (0.001*x)^2) ≤ big 0.15 x := by
    apply Rate.subpower
    · rate_term
    · norm_num
  have hn : ∀ᶠ x in atTop, 2 * big 0.15 x ≤ big 1 x := by
    filter_upwards [big_ge (show (0:ℝ) < 0.15 by norm_num) 2,
      big_pow (show (0.15:ℝ) < 1 by norm_num) 2] with x hx hy
    exact le_trans (by rw [sq]; gcongr) hy
  filter_upwards [tendsto_W.eventually he,tendsto_W.eventually hu,
    tendsto_W.eventually hn,tendsto_W.eventually (big_ge (show (0:ℝ) < 0.15 by norm_num) 2),
    tendsto_W.eventually (eventually_ge_atTop 0),eventually_ge_atTop 1]
    with n he hu hn h₂ hx h₁ P hP hp N hN
  subst n
  have hw : exp (W P.card) = L P.card := exp_log (L_pos h₁)
  have hn' : big 0.15 (W P.card) ≤ P.card := by
    have h : big 1 (W P.card) = 2 * (P.card:ℝ) := by
      rw [big,one_mul,hw,L,exp_log (by positivity)]
    rw [h] at hn
    linarith
  have hr : Regular P C (big 0.15 (W P.card)) := ⟨hC,by linarith,h₁,h₂⟩
  have hp' : ratio P ≤ exp (0.01*W P.card) := by
    rwa [show (0.01:ℝ)*W P.card = W P.card / 100 by ring]
  refine ⟨hr,hc,hn',big_mono hx (by norm_num),hN,hr.first hp' (by positivity) (hu.trans hn') ?_⟩
  rw [one_mul,hw,show (0.5:ℝ)*W P.card = W P.card / 2 by ring,Real.exp_half,hw] at he
  unfold Local.scale big
  rw [log_exp]
  convert mul_lt_mul_of_pos_left he (by positivity : 0 < (P.card:ℝ)^3) using 1
  ring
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

theorem all_normal (hd : 0 < δ) (hj : 100 ≤ j) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ x in atTop, ∀ {P C H N}, Region P C H N δ x →
      ∀ {F}, Realization P F → ∀ (I : Finset (Place F.K)), (I.card : ℝ) ≤ N →
      (∀ i ∈ I, exp (A*x) ≤ (prime i : ℝ)) →
      ∃ U axes, ((P \ U).card:ℝ) ≤ 192 * P.card / exp (0.001*x) ∧
        Normalized P U I id axes (exp (j*x)) := by
  let z := 2*j+10
  let b := 5000*z
  have hz : 0 < z := by unfold z; linarith
  refine ⟨50*b, by unfold b z; linarith, ?_⟩
  filter_upwards [stage_choice hd hj,space_choice hd hz (le_refl b) 1 1,
    grows (show (0:ℝ) < 0.001 by norm_num) 4096] with x hs hr hR P C H N h F r I hi hp
  obtain ⟨k,m,hr⟩ := hr
  obtain ⟨U,axes,hl,hu⟩ := normalize_places (ps := id) (hs h) hr.toReserves hR r hi
    (fun i hi => by rw [pow_scale]; norm_num; exact hp i hi)
  exact ⟨U,axes,(le_div_iff₀ (exp_pos _)).mpr (by rw [mul_comm]; exact hl.le),hu⟩

theorem norm_estimate (hd : (Module.finrank ℚ F.K : ℝ) ≤ 100*x^3)
    (hA : 0 ≤ A) (hx : 0 ≤ x) (h : ∀ i ∈ I, (prime (ps i) : ℝ) ≤ exp (A*x)) (i : ι)
    (hi : i ∈ I) :
    (Ideal.absNorm (ps i).asIdeal : ℝ) ≤ exp (100*x^3*(A*x)) := by
  apply le_trans (Nat.cast_le.mpr (Levels.norm_le_prime_pow (ps i)))
  rw [Nat.cast_pow]
  apply le_trans (pow_le_pow_left₀ (by positivity) (h i hi) _)
  rw [← exp_nat_mul,exp_le_exp]
  exact mul_le_mul_of_nonneg_right hd (by positivity)
end Erdos89.Growth

end
