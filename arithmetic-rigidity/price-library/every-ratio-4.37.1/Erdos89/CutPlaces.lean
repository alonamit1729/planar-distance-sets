module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.ChoiceOrders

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

open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}

theorem expW (hn : 1 ≤ n) : exp (W n) = L n := exp_log (L_pos hn)

theorem bigW (hn : 1 ≤ n) : big 1 (W n) = 2 * (n:ℝ) := by
  rw [big,one_mul,expW hn,L,exp_log (by positivity)]

theorem power_size (a : ℝ) : ∀ᶠ n in atTop, exp (a*W n) ≤ (n:ℝ) := by
  filter_upwards [tendsto_W.eventually
    (((Rate.const 2).mul (Rate.power a)).subpower (by norm_num : (0:ℝ) < 1)),
    eventually_ge_atTop 1] with n h hn
  change 2*exp (a*W n) ≤ big 1 (W n) at h
  rw [bigW hn] at h
  linarith

theorem power_root (a : ℝ) : ∀ᶠ n in atTop, exp (a*W n) ≤ √(n:ℝ) := by
  filter_upwards [power_size (2*a)] with n hn
  rw [Real.le_sqrt (exp_pos _).le (by positivity),pow_scale]
  push_cast
  exact hn

theorem sqrtL (hn : 1 ≤ n) : √(L n) = exp (0.5*W n) := by
  rw [show (0.5:ℝ)*W n = W n/2 by ring,exp_half,expW hn]

theorem count_dist (hn : 1 ≤ P.card) (hp : ratio P ≤ exp (W P.card / 100)) :
    (distinctDistances P:ℝ) ≤ P.card / exp (0.49*W P.card) := by
  rw [ratio_le_iff hn,sqrtL hn,
    show (0.5:ℝ)*W P.card = W P.card / 100 + 0.49*W P.card by ring,exp_add] at hp
  rwa [mul_div_mul_left _ _ (exp_pos _).ne'] at hp

theorem eq_field (n : ℕ) : Spatial.fieldSpread n = big 0.00045 (W n) := by
  unfold Spatial.fieldSpread Spatial.spreadF Erdos89.Scale.level big
  congr 2
  ring

theorem root_price (hn : 1 ≤ P.card) (hp : ratio P ≤ exp (W P.card / 100))
    {p : ℝ} (hc : p ≤ exp (a*W P.card) * P.card ^ 3)
    (hw : 0 ≤ W P.card) (h : a-0.49 ≤ -2*b) :
    √((distinctDistances P:ℝ) * p) ≤ exp (-b*W P.card)*P.card^2 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ P.card / exp (0.49*W P.card) * (exp (a*W P.card) * P.card ^ 3) :=
      (mul_le_mul_of_nonneg_left hc (by positivity)).trans
        (mul_le_mul_of_nonneg_right (count_dist hn hp) (by positivity))
    _ = exp ((a-0.49)*W P.card)*(P.card:ℝ)^4 := by rw [sub_mul,exp_sub]; ring
    _ ≤ exp ((-2*b)*W P.card)*(P.card:ℝ)^4 := by gcongr
    _ = _ := by rw [mul_pow, pow_scale, show ((2:ℕ):ℝ)* -b = -2*b by push_cast; ring]; ring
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

open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}

def lineCap (x : ℝ) := ⌈exp (0.08*x)⌉₊

theorem lineCap_ge (x : ℝ) : exp (0.08*x) ≤ lineCap x := Nat.le_ceil _
theorem lineCap_le (x : ℝ) : (lineCap x:ℝ) ≤ exp (0.08*x)+1 :=
  (Nat.ceil_lt_add_one (exp_pos _).le).le

theorem line_price :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ exp (W n / 100) →
      lineCost P (lineCap (W n)) ≤ exp (-0.06*W n)*n^2 := by
  have hr : ∀ᶠ x in atTop, 1 / exp (0.49*x) + (192 / exp (0.08*x) +
      (4 / exp (0.49*x)) * (exp (0.08*x) + 1)) ≤ exp (-0.06*x) := by rate_bound
  filter_upwards [tendsto_W.eventually hr,power_size 0.49,eventually_ge_atTop 1]
    with n ht hl hn P hP hp
  subst n
  have hn' : 1 ≤ P.card / exp (0.49*W P.card) := (one_le_div (exp_pos _)).mpr hl
  have h₁ := count_dist hn hp
  have h₂ : 2*(distinctDistances P:ℝ)+2 ≤ 4 * (P.card/exp (0.49*W P.card)) := by linarith
  unfold lineCost
  calc
    _ ≤ P.card / exp (0.49*W P.card)*P.card +
        (192 * (P.card:ℝ)^2 / exp (0.08*W P.card) +
        4 * (P.card/exp (0.49*W P.card)) * (P.card * (exp (0.08*W P.card)+1))) := by
      refine add_le_add (le_mul_of_one_le_left (by positivity) hn') (add_le_add ?_ ?_)
      · exact div_le_div_of_nonneg_left (by positivity) (exp_pos _) (lineCap_ge _)
      · exact mul_le_mul h₂ (mul_le_mul_of_nonneg_left (lineCap_le _) (by positivity))
          (by positivity) (by positivity)
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right ht (sq_nonneg (P.card:ℝ)) using 1 <;> first | rfl | ring

theorem compare_price (_hC : 0 ≤ C) (h₀ : 0 ≤ C₀) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n →
      comparisonCost P C C₀ (exp (4*W n)) (Spatial.fieldSpread n) (8*lineCap (W n)) ≤
        exp (0.15*W n)*n^3 := by
  have hr : ∀ᶠ x in atTop, C₀ * (8*(exp (0.08*x)+1)+1) * (1+exp (0.00045*x)) +
      2 * (40 * (C * exp (1*x)) / exp (2*x)) ≤ exp (0.15*x) := by rate_bound
  filter_upwards [tendsto_W.eventually hr,eventually_ge_atTop 1] with n ht hn P hP
  subst n
  rw [one_mul,expW hn] at ht
  unfold comparisonCost Local.scale
  rw [eq_field,big,log_exp,← exp_half,show 4*W P.card/2=2*W P.card by ring]
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (P.card:ℝ)^3))
  rw [add_mul]
  apply add_le_add
  · gcongr
    exact lineCap_le _
  · exact le_of_eq (by ring)

theorem section_price (hC : 0 ≤ C) (h₀ : 0 ≤ C₀) (hg : γ ≤ 0.001) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ exp (W n / 100) →
      4 * exp (γ*W n) * sectionCost P C C₀ (exp (4*W n)) (Spatial.fieldSpread n)
        (exp (γ*W n)) (lineCap (W n)) ≤ exp (-0.04*W n)*n^2 := by
  have hr : ∀ᶠ x in atTop, 4 * exp (γ*x) *
      (exp (-0.06*x) + exp (γ*x)*(6 / exp (4*x)) + exp (-0.15*x)) ≤ exp (-0.04*x) := by
    rate_bound
    simp only [max_lt_iff,add_max]
    constructor <;> linarith
  filter_upwards [line_price,compare_price hC h₀,tendsto_W.eventually hr,
    tendsto_W.eventually (eventually_ge_atTop 0),eventually_ge_atTop 1]
    with n hl hc ht hw hn P hP hp
  subst n
  have hm := root_price (b := 0.15) hn hp (hc P rfl) hw (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (P.card:ℝ)^2))
  rw [mul_assoc (4 * _),add_mul,add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hl P rfl hp) ?_) hm) (by positivity)
  exact le_of_eq (by ring)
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

open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}

def width (n : ℕ) := exp (4*W n)
def topHeight (n : ℕ) := √(n:ℝ) * width n ^ 501

theorem width_ge (t : ℝ) : ∀ᶠ n in atTop, t ≤ width n :=
  tendsto_W.eventually (grows (by norm_num : (0:ℝ)<4) t)

theorem ample_windows (m : ℕ) (hm : 2 ≤ m) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ᶠ n : ℕ in atTop, Windows m (n:ℝ) (width n) (exp (b*W n)) (topHeight n) (√n) := by
  obtain ⟨a,ha,h⟩ := windows_exponent m hm
  have ha' : (1024:ℝ) ≤ a := by exact_mod_cast ha
  refine ⟨↑a*4,by linarith,?_⟩
  filter_upwards [width_ge 2048,width_ge ((m:ℝ)*2*1024),width_ge (2^m*1024),
    width_ge (2*5^m),width_ge ((2*5^m)^m),width_ge (10^(2*(2*m))),
    power_root ((100:ℝ)*(a*4)),eventually_ge_atTop 1] with n h₁ h₂ h₃ h₄ h₅ h₆ h₇ hn
  rw [← pow_scale]
  refine h _ _ _ _ h₁ ((le_div_iff₀ (by norm_num)).mpr h₂)
    ((le_div_iff₀ (by norm_num)).mpr h₃) h₄ h₅ h₆ ?_
    (Real.sqrt_le_self_iff.mpr (.inr (by exact_mod_cast hn))) ?_
  · rw [width,pow_scale,pow_scale]
    push_cast
    exact h₇
  · unfold topHeight
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (show 1 ≤ width n by linarith) (by decide : 202 ≤ 501))
      (Real.sqrt_nonneg _)

theorem quotas (hg : 0 < γ) (hu : γ ≤ 0.001) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ n in atTop, ∀ d : ℝ, 0 ≤ d → d ≤ 100*(W n)^3 →
      Quotas k (exp (γ*W n)) d (width n) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2004 / γ)
  have hk' : 1 ≤ k := Nat.cast_pos.mp ((by positivity : (0:ℝ)<2004 / γ).trans hk)
  have hr : ∀ᶠ x in atTop, exp (4*x)^501 ≤ exp (γ*x)^k := by
    simp_rw [pow_scale γ]
    have := (div_lt_iff₀ hg).mp hk
    rate_bound
  have hs : ∀ᶠ x in atTop, 100*x^3 ≤ exp (γ*x) := by rate_bound
  refine ⟨k,hk',?_⟩
  filter_upwards [tendsto_W.eventually hr,tendsto_W.eventually hs,
    tendsto_W.eventually (grows hg 8),tendsto_W.eventually (grows hg (2*k)),
    tendsto_W.eventually (eventually_ge_atTop 0)]
    with n hr hs ht ht' hw d h₀ h₁
  exact ⟨ht,h₀,h₁.trans hs,hk',ht',
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith : γ ≤ 4) hw),hr⟩

theorem top_traffic (hC : SparseCount C) (hc : 1 ≤ C) :
    ∀ᶠ n in atTop, topHeight n ≤ √(n:ℝ) * Spatial.fieldSpread n ^ 50 ∧
      ∀ {P U : Finset ℂ}, P.card = n → U ⊆ P → Traffic P U C (topHeight n) (√n) (width n) := by
  filter_upwards [width_ge 1024,eventually_ge_atTop 1,
    tendsto_W.eventually ((Rate.pow (Rate.power 4) 501).subpower
      (show (0:ℝ) < 0.00045 by norm_num))] with n hw hn h
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hz := Real.one_le_sqrt.mpr hn'
  have h₁ : 1 ≤ width n := by linarith
  constructor
  · rw [eq_field]
    exact mul_le_mul_of_nonneg_left
      (le_trans h (le_self_pow₀ (big_one _ _) (by decide : 50 ≠ 0))) (by positivity)
  · intro P U hP hu
    refine ⟨hC,hc,hu,hw,by linarith,?_,?_⟩
    · exact le_trans (by linarith : 2 ≤ width n)
        (le_trans (le_self_pow₀ h₁ (by decide : 501 ≠ 0))
          (le_mul_of_one_le_left (by positivity) hz))
    · rw [hP,topHeight,mul_comm _ (√(n:ℝ)),← mul_assoc,Real.mul_self_sqrt (by positivity)]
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

open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}

theorem cover_range (hg : 0 < γ) (hb : 1 ≤ b) :
    ∀ᶠ n in atTop, ∃ l : ℕ, (l:ℝ) ≤ exp (γ*W n) ∧
        √(n:ℝ) ≤ (exp (b*W n)^100)^(2^l : ℕ) := by
  filter_upwards [tendsto_W.eventually ((bins_rate 2).le hg),eventually_ge_atTop 1,
    tendsto_W.eventually (eventually_ge_atTop 1)] with n hl hn hx
  let l := bins 2 (W n)
  have h₁ : 2*W n ≤ l := Nat.le_ceil _
  have h₂ : exp (W n) ≤ (2:ℝ)^l := by
    have he : (2:ℝ)^l = exp ((l:ℝ)*log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
    rw [he,exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg l : (0:ℝ) ≤ l)]
  have h₃ : 1 ≤ ((100:ℕ):ℝ)*(b*W n) := by
    push_cast
    nlinarith [one_le_mul_of_one_le_of_one_le hb hx]
  refine ⟨l,hl,?_⟩
  calc
    _ ≤ (n:ℝ) := Real.sqrt_le_self_iff.mpr (.inr (by exact_mod_cast hn))
    _ ≤ big 1 (W n) := by rw [bigW hn]; linarith
    _ ≤ _ := by
      rw [big,one_mul,← exp_nat_mul,← exp_nat_mul,exp_le_exp]
      apply h₂.trans
      rw [Nat.cast_pow,Nat.cast_ofNat]
      exact le_mul_of_one_le_right (by positivity) h₃

theorem per_length_mono {α : Type*} [DecidableEq α] {f : Segment → α}
    (h : PerLength D f a) (ha : a ≤ b) : PerLength D f b :=
  fun S hs x hx => (h S hs x hx).trans ha

theorem cost_lists (hg : 0 < γ) :
    ∀ᶠ x in atTop, 4 * exp (γ*x) * listBound (exp (γ*x)) (exp (4*x)) ≤ big (6*γ) x := by
  have hr : ∀ᶠ x in atTop, 8*exp (γ*x)*(exp (γ*x)^5+1) ≤ exp (7*γ*x) := by
    rate_bound
    rw [add_max,max_lt_iff]
    constructor <;> linarith
  have hs : ∀ᶠ x in atTop, 7*γ*x + exp (γ*x)^5 * (511*(4*x)) ≤ exp (6*γ*x) := by
    rate_bound
    constructor <;> linarith
  filter_upwards [hr,hs,eventually_ge_atTop 0] with x hr hs hx
  have hf := Nat.floor_le (by positivity : 0 ≤ exp (γ*x)^5)
  unfold listBound
  push_cast
  calc
    _ = 8*exp (γ*x)*(↑⌊exp (γ*x)^5⌋₊+1) * ((exp (4*x)^511)^⌊exp (γ*x)^5⌋₊) := by ring
    _ ≤ exp (7*γ*x) * exp (exp (γ*x)^5 * (511*(4*x))) := by
      apply mul_le_mul _ _ (by positivity) (exp_pos _).le
      · exact le_trans (by gcongr) hr
      · rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp]
        push_cast
        gcongr
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr hs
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

open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}

theorem cut_product (hU : U ⊆ P) (_hV : V ⊆ P) (h₁ : ((P \ U).card:ℝ) ≤ a)
    (h₂ : ((P \ V).card:ℝ) ≤ b) (h₃ : (((U ∩ V) ×ˢ (U ∩ V) \ D).card:ℝ) ≤ c) :
    ((P ×ˢ P \ D).card:ℝ) ≤ 2 * P.card * (a+b) + c := by
  apply sdiff_prod_add ((inter_subset_left : U ∩ V ⊆ U).trans hU) h₃
  have he : P \ (U ∩ V) ⊆ P \ U ∪ P \ V := by grind
  apply le_trans (Nat.cast_le.mpr ((card_le_card he).trans (card_union_le _ _)))
  rw [Nat.cast_add]
  exact add_le_add h₁ h₂

theorem cut_loss :
    ∀ᶠ x in atTop, ∀ n : ℝ,
      2*n*(192*n/exp (0.001*x)+exp (-x/200)*n) + exp (-0.04*x)*n^2 ≤
      exp (-0.0005*x)*n^2 := by
  have hr : ∀ᶠ x in atTop, 2*(192/exp (0.001*x)+exp (-0.005*x))+exp (-0.04*x) ≤
      exp (-0.0005*x) := by rate_bound
  filter_upwards [hr] with x hx n
  rw [show -x/200 = -0.005*x by ring]
  convert mul_le_mul_of_nonneg_right hx (sq_nonneg n) using 1 <;> first | rfl | ring

def Listed (P : Finset ℂ) (A γ : ℝ) :=
  ∀ {F : StableField}, Realization P F → (Module.finrank ℚ F.K:ℝ) ≤ 100*(W P.card)^3 →
    ∀ I : Finset (Place F.K), (∀ i ∈ I, exp (A*W P.card) ≤ (prime i:ℝ)) →
    ∀ {i : Bool} (X : Axis P F i), ∃ D ⊆ P.offDiag,
      ((P ×ˢ P \ D).card:ℝ) ≤ exp (-0.0005*W P.card)*P.card^2 ∧
      PerLength D (valuations X id I) (big (6*γ) (W P.card))

theorem all_large (hg : 0 < γ) (hu : γ ≤ 0.001) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ exp (W n / 100) →
      Listed P A γ := by
  obtain ⟨k,hk,hq⟩ := quotas hg hu
  obtain ⟨b,hb,hw⟩ := ample_windows (2*k) (by omega)
  obtain ⟨C,hc,hC⟩ := sparse_count
  obtain ⟨C₀,hc₀,hs⟩ := Spatial.spread_result
  obtain ⟨A,hA,hn⟩ := all_normal (show (0:ℝ)<0.1 by norm_num) (show 100 ≤ 100*b by linarith)
  have hc' : 0 ≤ C := by linarith
  have hc₀' : 0 ≤ C₀ := by linarith
  refine ⟨max A (100*b),hA.trans (le_max_left _ _),?_⟩
  filter_upwards [hq,hw,hs,region_first C hc hC,tendsto_W.eventually hn,top_traffic hC hc,
    cover_range hg hb,tendsto_W.eventually (cost_lists hg),section_price hc' hc₀' hu,
    tendsto_W.eventually cut_loss,tendsto_W.eventually (eventually_ge_atTop 0)]
    with n hq hw hs hr hn ht hl hcost hsec hcut hx P hP hp F hf hd I hi i X
  subst n
  let N := max (big 0.1 (W P.card)) (I.card:ℝ)
  obtain ⟨U,axes,h₁,hU⟩ := hn (hr P rfl hp N (le_max_left _ _)) hf I (le_max_right _ _)
    (fun i hi' => (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)).trans (hi i hi'))
  obtain ⟨V,hV,h₂,hLow,_⟩ := hs P rfl hp
  have hh : U ∩ V ⊆ P := (inter_subset_left : U ∩ V ⊆ U).trans hU.sub
  have hL : Spatial.LowOn (U ∩ V) P.card (Spatial.fieldSpread P.card) C₀ :=
    fun T h => hLow T (h.trans (inter_subset_right))
  have he : exp (b*W P.card)^100 = exp (100*b*W P.card) := by rw [pow_scale]; push_cast; rfl
  obtain ⟨l,hlt,hl⟩ := hl
  have hc : 0 < lineCap (W P.card) := Nat.ceil_pos.mpr (exp_pos _)
  obtain ⟨D,hD,h₃,hlist⟩ := large_orders hw (hU.mono (inter_subset_left : U ∩ V ⊆ U)) he.le
    (fun i hi' => he.le.trans ((exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)).trans (hi i hi')))
    hl (hq _ (by positivity) hd) (multiplicity I) hlt (ht.2 rfl hh) ht.1 hL hc
  have hd' := hD.trans (offDiag_mono hh)
  exact ⟨D,hd',(cut_product hU.sub hV h₁ h₂ (h₃.trans (hsec P rfl hp))).trans (hcut _),
    per_length_mono (original_orders X hlist hd') hcost⟩
end Erdos89.Growth

end
