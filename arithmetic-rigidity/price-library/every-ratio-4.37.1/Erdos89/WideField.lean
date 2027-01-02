module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.HeightPass

@[expose] public section

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}

/-- A proper progression together with quantitative bounds used on difference sets. -/
structure Layout (P : Finset ℂ) (Y : ℝ) where
  k : ℕ
  r : ℕ
  chart : Chart P (Fin r)
  small : Additive.Small P k
  doubling : (k:ℝ) ≤ Y
  rank : (r:ℝ) ≤ Y
  cover : (chart.A.card:ℝ) ≤ exp Y
  size : (P.card:ℝ) ≤ exp Y * chart.U.card
  upper : (chart.U.card:ℝ) ≤ exp Y * P.card

theorem layout (h : Additive.Small P k) (hs : 9*k+Additive.loss k ≤ Y)
    (hr : (rankBound k:ℝ) ≤ Y) : Nonempty (Layout P Y) := by
  obtain ⟨r,hr',a,ht,ha⟩ := proper_cover h
  have hh : 0 ≤ Additive.loss k := by unfold Additive.loss; positivity
  refine ⟨k,r,a,h,by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)],
    (Nat.cast_le.mpr hr').trans hr,ha.trans (exp_le_exp.mpr hs),
    ht.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith
      [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])) (by positivity)),?_⟩
  refine (Nat.cast_le.mpr (card_le_card a.inside)).trans ((h.growth 4 4).trans ?_)
  gcongr
  push_cast
  linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

theorem Whole.add (h : Whole F x H) (h' : Whole F y J) : Whole F (x+y) (H+J) :=
  ⟨h.1.add h'.1,h.2.add h'.2⟩

theorem Whole.nsmul (h : ∀ x ∈ P, Whole F x H) (hy : y ∈ n • P) :
    Whole F y (n*H) := by
  induction n generalizing y with
  | zero =>
    rw [zero_smul,Finset.mem_zero] at hy
    subst y
    exact ⟨isIntegral_zero,0,by simp,fun σ => by simp⟩
  | succ n ih =>
    rw [succ_nsmul] at hy
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hy
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (ih ha).add (h b hb)

theorem Chart.whole (a : Chart P ι) (h : ∀ x ∈ P, Whole F x H) (hy : y ∈ a.U) :
    Whole F y (8*H) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp (a.inside hy)
  convert (Whole.nsmul h hu).sub (Whole.nsmul h hv) using 1
  push_cast
  ring

theorem Chart.coeff_whole (a : Chart P ι) (h : ∀ x ∈ P, Whole F x H) (i : ι) :
    Whole F (a.β i) (8*H) := a.whole h (a.proper.mem i)

/-- Integral positions, with all heights measured in the minimal field. -/
structure Prepared (P : Finset ℂ) (F : StableField) (Y : ℝ) extends Layout P Y where
  degree : (F.degree:ℝ) ≤ 100 * W P.card ^ 2
  minimal : Minimal P F
  whole : ∀ x ∈ P, Whole F x (exp (exp Y))
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}

theorem spread_four (b x : ℝ) : 4*big b x ≤ exp (spreadIndex b x) := by
  have h : 4 ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [add_one_le_exp 1]
  rw [big,mul_comm]
  exact (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans
    ((exp_add ..).symm.le.trans (exp_le_exp.mpr (Nat.le_ceil _)))

theorem spread_small_four (h : 0 < P.card) (hn : n ≤ 4*P.card)
    (hp : ((P-P).card:ℝ) ≤ n * big b W₀) :
    Additive.Small P (spreadIndex b W₀) := by
  refine ⟨spread_pos .., card_pos.mp h,hp.trans ?_⟩
  have ht : (n:ℝ) ≤ 4*P.card := by exact_mod_cast hn
  calc
    _ ≤ 4 * P.card * big b W₀ := mul_le_mul_of_nonneg_right ht (exp_pos _).le
    _ = 4 * big b W₀ * P.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (spread_four ..) (by positivity)

theorem fresh_layout (hb : 0 < b) (hρ : 20*b < ρ) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, n ≤ 4*P.card → ((P-P).card:ℝ) ≤ n*big b (W n) →
      Nonempty (Layout P (exp (ρ * W P.card))) := by
  filter_upwards [eventually_gt_atTop 0,W_fraction 4,tendsto_W.eventually (eventually_ge_atTop 2),
    tendsto_W.eventually ((loss_rate hb).le (b := 10*b) (by linarith)),
    tendsto_W.eventually ((rank_rate hb).le (b := 10*b) (by linarith))]
    with n hn hw hm hs ht P hp hd
  have hu : exp (10*b*W n) ≤ exp (ρ * W P.card) := by
    rw [exp_le_exp]
    nlinarith [hw _ hp]
  exact layout (spread_small_four (by omega) hp hd) (hs.trans hu) (ht.trans hu)

def copy (P : Finset ℂ) (u v : ℂ) := P.image fun x => u*x+v

theorem copy_card (P : Finset ℂ) (hu : x ≠ 0) (y : ℂ) : (copy P x y).card = P.card :=
  card_image_of_injective _ (affine_inj hu y)

theorem copy_diff (P : Finset ℂ) (x y : ℂ) : (copy P x y - copy P x y).card ≤ (P-P).card := by
  unfold copy
  rw [image_difference]
  exact card_image_le

theorem fresh_model (hb : 0 < b) (hd : 0 < d) (hρ : 20*b < ρ) (hρ' : 2*d ≤ ρ) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, n ≤ 4*P.card → ((P-P).card:ℝ) ≤ n*big b (W n) →
      Low P (exp (big d (W n))) →
      ∃ (u v : ℂ) (F : StableField), u ≠ 0 ∧
        Nonempty (Prepared (copy P u v) F (exp (ρ * W P.card))) := by
  filter_upwards [fresh_layout hb hρ,W_fraction 4,tendsto_W.eventually (eventually_ge_atTop 2)]
    with n hn hw hm P hp ht hh
  obtain ⟨F,u,v,hu,hf,hmin,hwhole⟩ := hh
  have he := copy_card P hu v
  obtain ⟨a⟩ := hn (copy P u v) (by rwa [he]) ((Nat.cast_le.mpr (copy_diff P u v)).trans ht)
  have hl : big d (W n) ≤ big ρ (W P.card) :=
    exp_le_exp.mpr (exp_le_exp.mpr (by nlinarith [hw _ hp]))
  rw [he] at a
  refine ⟨u,v,F,hu,⟨a,by rwa [he],hmin.affine hu v,?_⟩⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact (hwhole _ hz).mono (exp_le_exp.mpr hl)
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}

/-- A version of the height-compression conclusion sufficient for the first box.
    The power is arbitrary. The fixed positive fraction lets the hypothesis on
    the normalized distance count persist along a bad sequence. -/
theorem compress (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1/4 →
      ∃ Q ⊆ P, n ≤ 4*Q.card ∧ ∃ (u v : ℂ) (F : StableField), u ≠ 0 ∧
        ratio (copy Q u v) ≤ 4*ratio P ∧
        Nonempty (Prepared (copy Q u v) F (exp (ρ * W (copy Q u v).card))) := by
  let b := min (ρ/1000) 0.0001
  have hb : 0 < b := by unfold b; positivity
  have hb₁ : b ≤ ρ/1000 := min_le_left ..
  have hb₂ : b ≤ 0.0001 := min_le_right ..
  filter_upwards [height_reduction hb (by linarith) (show 200*b < ρ/2 by linarith),
    fresh_model hb (half_pos hρ) (show 20*b < ρ by linarith) (by linarith)]
    with n hn hf P he hp
  obtain ⟨Q,hq,hm,ht,hu,hv⟩ := hn P he hp
  obtain ⟨u,v,F,h,u'⟩ := hf Q hm hu hv
  refine ⟨Q,hq,hm,u,v,F,h,(scaled_ratio Q h v).trans ht,?_⟩
  rwa [copy_card Q h v]
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}

variable {E₀ : Subfield ℂ} {α : Type} [DecidableEq α] {T : Finset α}

theorem multiplier_by_labels (f : ℂ → α) (ht : ∀ x ∈ P, f x ∈ T)
    (hz : z ≠ 0) (he : ∀ x ∈ P, ∀ y ∈ P, f x = f y → (x-y)/z ∈ E₀)
    (hg : T.card ^ 2 < (domain P g).card) : g.u ∈ E₀ := by
  have hs : (T ×ˢ T).card < (domain P g).card := by rwa [card_product,← sq]
  obtain ⟨p,hp,q,hq,hpq,hh⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hs
    (f := fun p => (f p,f (g.act p))) (fun p hp => mem_product.mpr
      ⟨ht _ (mem_domain.mp hp).1,ht _ (mem_domain.mp hp).2⟩)
  obtain ⟨h,h'⟩ := Prod.mk.inj hh
  obtain ⟨ha,hb⟩ := mem_domain.mp hp
  obtain ⟨hc,hd⟩ := mem_domain.mp hq
  have hu := E₀.div_mem (he _ hb _ hd h') (he _ ha _ hc h)
  rwa [div_div_div_cancel_right₀ hz,act,act,add_sub_add_right_eq_sub,← mul_sub,
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr hpq)] at hu

theorem by_labels (h : Minimal P F) (ho : Over P (coord P H))
    (f : ℂ → α) (ht : ∀ x ∈ P, f x ∈ T)
    (hz : z ≠ 0) (he : ∀ x ∈ P, ∀ y ∈ P, f x = f y → (x-y)/z ∈ E₀)
    (hh : (T.card:ℝ) < H) : F.K ≤ E₀ := by
  refine (h _ ho).trans (Subfield.closure_le.mpr ?_)
  rintro _ ⟨c,_,hc,rfl⟩
  apply multiplier_by_labels f ht hz he
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_pow]
  exact (pow_lt_pow_left₀ hh (Nat.cast_nonneg _) (by decide : 2 ≠ 0)).trans_le hc.2.1

namespace Chart
variable (a : Chart P ι)

def frozen (Z : ℝ) (i : ι) : ℕ := if (a.M i:ℝ) < exp Z then 2*a.M i else 0
def lowPart (Z : ℝ) (x : ℂ) (i : ι) : ℤ :=
  if (a.M i:ℝ) < exp Z then a.coeff x i else 0

theorem low_mem (Z : ℝ) (hx : x ∈ P) : a.lowPart Z x ∈ sides (a.frozen Z) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  unfold lowPart frozen
  split
  · apply mem_Icc.mpr
    exact_mod_cast abs_le.mp (a.bound _ hx i)
  · simp [interval]

theorem low_size (hZ : 0 ≤ Z) : ((sides (a.frozen Z)).card:ℝ) ≤ (5*exp Z)^Fintype.card ι := by
  rw [card_sides,Nat.cast_prod]
  have ht := one_le_exp_iff.mpr hZ
  rw [← card_univ,← prod_const]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  unfold frozen
  split <;> push_cast <;> linarith
end Chart
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}

namespace Chart
variable (a : Chart P ι) {E₀ : Subfield ℂ}

theorem frozen_diff (he : ∀ i, exp Z ≤ a.M i → a.β i / z ∈ E₀)
    (hx : x ∈ P) (hy : y ∈ P) (hl : a.label x = a.label y)
    (hh : a.lowPart Z x = a.lowPart Z y) : (x-y)/z ∈ E₀ := by
  have h : x-y = form a.β (a.coeff x-a.coeff y) := by
    rw [form_sub]
    exact (congrArg₂ (· - ·) (a.value _ hx) (a.value _ hy)).trans (by rw [hl,add_sub_add_left_eq_sub])
  rw [h,form,sum_div]
  apply E₀.sum_mem
  intro i _
  by_cases hi : (a.M i:ℝ) < exp Z
  · have ht := congrFun hh i
    simp only [lowPart,hi,if_true] at ht
    simp [ht]
  rw [mul_div_assoc]
  exact E₀.mul_mem (E₀.intCast_mem _) (he i (le_of_not_gt hi))

theorem generate (h : Minimal P F) (ho : Over P (coord P H))
    (hZ : 0 ≤ Z) (hh : a.A.card*(5*exp Z)^Fintype.card ι < H)
    (hz : z ≠ 0) (he : ∀ i, exp Z ≤ a.M i → a.β i / z ∈ E₀) :
    F.K ≤ E₀ := by
  apply by_labels h ho (fun x => (a.label x,a.lowPart Z x))
    (fun x hx => mem_product.mpr ⟨a.mem _ hx,a.low_mem Z hx⟩) hz
  · intro x hx y hy h₀
    exact a.frozen_diff he hx hy (Prod.mk.inj h₀).1 (Prod.mk.inj h₀).2
  rw [card_product,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (a.low_size hZ) (by positivity)).trans_lt hh

theorem wide (hZ : 0 ≤ Z) (h : (5*exp Z)^Fintype.card ι < (a.U.card:ℝ)) :
    ∃ i, exp Z ≤ (a.M i:ℝ) := by
  by_contra! hn
  apply h.not_ge
  rw [← a.proper.size,card_sides,Nat.cast_prod,← card_univ,← prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) ?_
  intro i _
  push_cast
  linarith [hn i,one_le_exp_iff.mpr hZ]

end Chart

namespace Layout
variable (a : Layout P Y)
theorem labels (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
    a.chart.A.card * (5 * exp Z)^Fintype.card (Fin a.r) ≤ exp (Y * (101+Z)) := by
  have hc : Cap (a.chart.A.card:ℝ) Y := ⟨by positivity,a.cover⟩
  rw [Fintype.card_fin]
  cap_bound
  nlinarith [a.rank,mul_le_mul_of_nonneg_right a.rank hz]

theorem wide (hy : 0 ≤ Y) (hz : 0 ≤ Z) (h : exp (Y * (101+Z)) < P.card) :
    ∃ i, exp Z ≤ (a.chart.M i:ℝ) := by
  apply a.chart.wide hz
  apply lt_of_mul_lt_mul_left _ (exp_pos Y).le
  refine lt_of_le_of_lt ?_ (h.trans_le a.size)
  rw [Fintype.card_fin]
  cap_bound
  nlinarith [a.rank,mul_le_mul_of_nonneg_right a.rank hz]

end Layout
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}

theorem below_card (ha : a < 1) :
    ∀ᶠ n : ℕ in atTop, big a (W n) < n := by
  have ht : ∀ᶠ x in atTop, exp (a*x) + 1 < exp (1*x) := by
    rate_bound
    all_goals grind
  filter_upwards [tendsto_W.eventually ht,eventually_gt_atTop 0] with n hn hp
  rw [one_mul,W,exp_log (L_pos hp)] at hn
  have he : exp (a*W n) < log n := by
    rw [L,log_mul (by norm_num) (by positivity)] at hn
    unfold W L
    rw [log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact (exp_lt_exp.mpr he).trans_eq (exp_log (by positivity))

theorem side_estimate (ha : 0 < a) (hb : ρ+a < b) :
    ∀ᶠ x in atTop, exp (exp (ρ*x)*(101+exp (a*x))) < big b x := by
  unfold big
  simp_rw [exp_lt_exp]
  rate_bound
  all_goals grind

theorem long_side (ha : 0 < a) (hb : ρ+a < 1) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ∀ l : Layout P (exp (ρ*W n)),
      ∃ i, big a (W n) ≤ (l.chart.M i:ℝ) := by
  obtain ⟨b,hb,hb'⟩ := exists_between hb
  filter_upwards [below_card hb',tendsto_W.eventually (side_estimate ha hb)]
    with n hn he P hp l
  exact l.wide (exp_pos _).le (exp_pos _).le (by rw [hp]; exact he.trans hn)

theorem wide_field (ha : 0 < a) (hb : ρ+a < 0.08) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ Real.exp (W n / 100) →
      ∀ {F : StableField} (l : Prepared P F (exp (ρ*W n))) (z : ℂ), z ≠ 0 →
        ∀ E : Subfield ℂ, (∀ i, big a (W n) ≤ l.chart.M i → l.chart.β i / z ∈ E) →
        F.K ≤ E := by
  obtain ⟨C,hc,hC⟩ := Motion.sparse_count
  filter_upwards [Scale.eventually_large C (by linarith),tendsto_W.eventually (side_estimate ha hb)]
    with n hn he
  rintro P rfl hp F l z hz E h
  have hr : Scale.Regime P (W P.card / 100) C :=
    ⟨hn,hp,hC⟩
  have ht := (l.toLayout.labels (exp_pos _).le (exp_pos (a*W P.card)).le).trans_lt he
  rw [show big 0.08 (W P.card) = Scale.middle (W P.card/100) by
    unfold big Scale.middle; congr 2; ring] at ht
  exact l.chart.generate l.minimal hr.over (exp_pos _).le ht hz h
end Erdos89.Progress

end
