module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.IntegralImage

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

theorem energy_cap (hZ : 100 ≤ Z) (hr : Cap R Z) (hn : Cap N Z) (hx : Cap X Z) :
    Cap (1+(1+Model.energyCost R N X * 16)) (1000*Z) := by
  unfold Model.energyCost Model.equationCost Model.fee
  cap_bound
  simp only [max_self]
  grind

theorem basic_cap (hx : 0 ≤ X) (hx' : X ≤ Z) : Cap X Z :=
  ⟨hx,hx'.trans (by linarith [add_one_le_exp Z])⟩

theorem x_cap (hZ : 100 ≤ Z) (hm : Cap (m:ℝ) Z) :
    Cap (6 * (4 * (m:ℝ)^8)^3) (30*Z) := by
  cap_bound
  linarith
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

def dimension (r : ℕ) := (17 * (r*2) + 2) ^ (r*2)

theorem root_cap (hZ : 100 ≤ Z) (hr : (r:ℝ) ≤ Z) (hn : Cap (n:ℝ) Z)
    (hx : Cap X (30*Z)) (hd : (dimension r:ℝ) ≤ Z) :
    Cap (Model.rootBound r n X) (40000*Z^2) := by
  have hc := energy_cap (show 100 ≤ 30*Z by linarith)
    ((basic_cap (Nat.cast_nonneg r) hr).mono (by linarith))
    (hn.mono (by linarith)) hx
  have ht := basic_cap (Nat.cast_nonneg _) hd
  apply ((ht.mul hc).pow (dimension r)).mono
  nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ Z by linarith)]

theorem form_cap (hZ : 100 ≤ Z) (hr : (r:ℝ) ≤ Z) (hn : Cap (n:ℝ) Z)
    (hx : Cap X (30*Z)) (hd : (dimension r:ℝ) ≤ Z) :
    Cap (Model.perForm r n X) (1000000*Z^3) := by
  have hb := root_cap hZ hr hn hx hd
  have hc := basic_cap (Nat.cast_nonneg _) hr
  unfold Model.perForm Model.tupleCost
  cap_bound
  have hz' : 0 ≤ Z := by linarith
  rw [max_eq_left (show 0 ≤ 40000*Z^2 by positivity),max_eq_right (by positivity)]
  have hz : Z^2 ≤ Z^3 := pow_le_pow_right₀ (by linarith) (by decide)
  nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg Z)]

theorem chart_cap (hZ : 100 ≤ Z) (hr : (r:ℝ) ≤ Z) (hn : Cap (n:ℝ) Z)
    (hm : Cap (m:ℝ) Z) (hd : (dimension r:ℝ) ≤ Z) (hk : (k:ℝ) ≤ Z) :
    Cap (chartHeight r n m k) (1000000*Z^4) := by
  apply ((form_cap hZ hr hn (x_cap hZ hm) hd).pow k).mono
  have : 0 ≤ Z := by linarith
  exact (mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq (by ring)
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

def spreadIndex (b x : ℝ) := ⌈exp (b*x)+2⌉₊

theorem spread_pos (b x : ℝ) : 0 < spreadIndex b x := Nat.ceil_pos.mpr (by positivity)

theorem spread_large (b x : ℝ) : 2*big b x ≤ exp (spreadIndex b x) := by
  rw [big,mul_comm]
  exact (mul_le_mul_of_nonneg_left (show 2 ≤ exp 2 by linarith [add_one_le_exp 2])
    (exp_pos _).le).trans ((exp_add ..).symm.le.trans (exp_le_exp.mpr (Nat.le_ceil _)))

theorem spread_rate (hb : 0 < b) : Rate (fun x => (spreadIndex b x:ℝ)) b := by
  intro c hc
  have hx : ∀ᶠ x in atTop, exp (b*x)+2+1 ≤ exp (c*x) := by
    rate_bound
    all_goals simp [hc,hb.trans hc]
  filter_upwards [hx] with x hx
  rw [abs_of_nonneg (by positivity)]
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans hx

theorem rank_rate (hb : 0 < b) :
    Rate (fun x => (rankBound (spreadIndex b x):ℝ)) (4*b) := by
  unfold rankBound
  push_cast
  apply Rate.mono
  · exact (Rate.const _).mul (((Rate.const _).mul (spread_rate hb)).pow 4)
  simp

theorem loss_rate (hb : 0 < b) :
    Rate (fun x => 9*spreadIndex b x + Additive.loss (spreadIndex b x)) (8*b) := by
  unfold Additive.loss
  apply Rate.mono
  · exact ((Rate.const _).mul (spread_rate hb)).add ((Rate.const _).mul ((rank_rate hb).pow 2))
  push_cast
  exact max_le (by linarith) (by linarith)

def parameters (r : ℕ) := (r+1)^2*(r+1) + ((r+1)^2+(r+1)^2)

theorem card_params (r : ℕ) : Fintype.card (Chart.Params (Fin r)) = parameters r := by
  simp [Chart.Params,Chart.Double,parameters,sq]

theorem params_mono (hr : r ≤ m) : parameters r ≤ parameters m := by
  unfold parameters
  gcongr

theorem params_rate (hb : 0 < b) :
    Rate (fun x => (parameters (rankBound (spreadIndex b x)):ℝ)) (12*b) := by
  unfold parameters
  push_cast
  have h : Rate (fun x => (rankBound (spreadIndex b x):ℝ)+1) (4*b) :=
    ((rank_rate hb).add (Rate.const 1)).mono (max_le le_rfl (by positivity))
  apply Rate.mono
  · exact ((h.pow 2).mul h).add ((h.pow 2).add (h.pow 2))
  push_cast
  simp only [max_self]
  exact max_le (by linarith) (by linarith)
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

theorem dimension_price (hb : 0 < b) :
    ∀ᶠ x in atTop, ∀ r : ℕ, (r:ℝ) ≤ exp (13*b*x) → (dimension r:ℝ) ≤ big (40*b) x := by
  have hu : ∀ᶠ x in atTop,
      exp (13*b*x)*2 * (17*(exp (13*b*x)*2)+2) ≤ exp (40*b*x) := by
    rate_bound
    all_goals grind
  filter_upwards [hu] with x hx r hr
  rw [dimension,big]
  push_cast
  exact ((basic_cap (by positivity) (le_refl (17*((r:ℝ)*2)+2))).pow _).out
    (le_trans (b := exp (13*b*x)*2 * (17*(exp (13*b*x)*2)+2)) (by push_cast; gcongr) hx)

theorem market (hb : 0 < b) (hρ : 200*b < ρ) :
    ∀ᶠ x in atTop, ∀ (r n m k : ℕ),
      r ≤ rankBound (spreadIndex b x) → Cap (n:ℝ) (exp x) → Cap (m:ℝ) (exp x) →
      (k:ℝ) ≤ big (10*b) x →
      chartHeight (Fintype.card (Chart.Params (Fin r))) n m k ≤ exp (big ρ x) := by
  filter_upwards [dimension_price hb, (params_rate hb).le (b := 13*b) (by linarith),
    big_bound (show 0 < 40*b by positivity) (13*b),
    big_bound (show 0 < 40*b by positivity) 1,
    big_ge (show 0 < 40*b by positivity) 1000000,
    big_pow (show 40*b < ρ/5 by linarith) 5,
    eventually_ge_atTop (0:ℝ)] with x hd hr h₁ h₂ h₃ h₄ hx r n m k hk hn hm ht
  rw [one_mul] at h₂
  have hu : (parameters r:ℝ) ≤ exp (13*b*x) := (Nat.cast_le.mpr (params_mono hk)).trans hr
  rw [card_params]
  refine (chart_cap (show 100 ≤ big (40*b) x by linarith) (hu.trans h₁)
    (hn.mono h₂) (hm.mono h₂) (hd _ hu) (ht.trans (big_mono hx (by linarith)))).out ?_
  calc
    _ ≤ big (40*b) x ^ 5 := by
      rw [show 5 = 4+1 by rfl,pow_succ' _ 4]
      exact mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ ≤ big ρ x := h₄.trans (big_mono hx (by linarith))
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

theorem large_fraction {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) (l : ℕ) :
    ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ l*m → p m := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop (l*M)] with n hn m hm
  exact hM _ (le_of_not_gt fun hc => (hn.trans_le hm).not_ge (Nat.mul_le_mul_left _ hc.le))

theorem W_fraction (l : ℕ) :
    ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ l*m → W n ≤ W m + 1 := by
  have hu := large_fraction (tendsto_L.eventually (eventually_ge_atTop (log (l:ℝ)))) l
  filter_upwards [hu,eventually_gt_atTop 0] with n hn hp m hm
  have hm' := Nat.pos_of_mul_pos_left (hp.trans_le hm)
  have hl := Nat.pos_of_mul_pos_right (hp.trans_le hm)
  have h₁ := L_mono hp hm
  change L n ≤ log (2*↑(l*m)) at h₁
  rw [Nat.cast_mul,mul_left_comm (2:ℝ),log_mul (by positivity) (by positivity)] at h₁
  change L n ≤ log (l:ℝ) + L m at h₁
  have h₂ : L n ≤ 2 * L m := by linarith [hn m hm]
  have h₃ := Real.log_le_log (L_pos hp) h₂
  rw [log_mul (by norm_num) (L_pos hm').ne'] at h₃
  unfold W
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem card_cap (hn : 1 ≤ n) (hm : m ≤ n) : Cap (m:ℝ) (exp (W n)) := by
  unfold W
  rw [exp_log (L_pos hn)]
  refine ⟨by positivity,?_⟩
  rw [L,exp_log (by positivity)]
  linarith [show (m:ℝ) ≤ n by exact_mod_cast hm]

theorem retain_half (h : Q ⊆ P) (h' : ((P\Q).card:ℝ) ≤ 1/2*P.card) :
    P.card ≤ 2*Q.card := by
  have he := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card h)
  rw [Nat.cast_add] at he
  exact_mod_cast (show (P.card:ℝ) ≤ 2*Q.card by linarith)

theorem ratio_half (h : Q ⊆ P) (hn : 0 < P.card) (hs : P.card ≤ 2*Q.card)
    (hp : ratio P ≤ X) (hx : 0 ≤ X) : ratio Q ≤ 2*X := by
  have hq : 0 < Q.card := by omega
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Q.card by positivity)
  have ht : (P.card:ℝ) ≤ 2*Q.card := by exact_mod_cast hs
  nlinarith [ratio_subset h hq]

theorem spread_small (h : 0 < P.card) (hn : n ≤ 2*P.card)
    (hp : ((P-P).card:ℝ) ≤ n * big b W₀) :
    Additive.Small P (spreadIndex b W₀) := by
  refine ⟨spread_pos .., card_pos.mp h,hp.trans ?_⟩
  have ht : (n:ℝ) ≤ 2*P.card := by exact_mod_cast hn
  calc
    _ ≤ 2 * P.card * big b W₀ := mul_le_mul_of_nonneg_right ht (exp_pos _).le
    _ = 2 * big b W₀ * P.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (spread_large ..) (by positivity)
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

theorem lost_price (C : ℝ) :
    ∀ᶠ x in atTop, 64 * C * exp (0.1*x) + 1 ≤ exp (0.2*x) := by rate_bound

theorem recovery (hC : SparseCount C) (hc : 0 ≤ C) :
    ∀ᶠ m in atTop, ∀ (V : Finset ℂ), V.card = m → ratio V ≤ 1/2 →
      ∀ {r : ℕ} (a : Chart V (Fin r)), (a.A.card:ℝ)^2 ≤ big 0.1 (W m) →
      ∃ Q ⊆ V, V.card ≤ 2*Q.card ∧ ratio Q ≤ 2*ratio V ∧
        Low Q (chartHeight (Fintype.card (Chart.Params (Fin r))) Q.card V.card a.A.card) := by
  have ht : ∀ᶠ x : ℝ in atTop, exp (-0.1*x) ≤ 1/2 :=
    (Rate.power _).small (by norm_num) (by norm_num)
  filter_upwards [eventually_gt_atTop 0,large_fraction ready 2,
    tendsto_W.eventually (eventually_ge_atTop 0),tendsto_W.eventually ht,
    tendsto_W.eventually (big_ge (by norm_num : (0:ℝ)<0.1) 2),
    tendsto_W.eventually (lost_price C)] with m hm hd hw hs h₂ hc'
  rintro V rfl hp r a ha
  let H := big 0.1 (W V.card)
  have hprice : 64 * C * (V.card:ℝ)^3 * log H + (V.card:ℝ)^3 ≤
      exp (0.2 * W V.card) * (V.card:ℝ)^3 := by
    rw [show log H = exp (0.1*W V.card) by exact log_exp _]
    linarith only [mul_le_mul_of_nonneg_right hc' (pow_nonneg (Nat.cast_nonneg V.card) 3)]
  have h₃ := (Real.sqrt_le_sqrt (a.lost_sq hC hc h₂ ha)).trans
    (root_price hm (le_trans (by linarith) (one_le_exp_W (hd V.card (by omega)).1)) hprice hw
      (show (0.2:ℝ)-0.49 ≤ -2*0.1 by norm_num))
  rw [Real.sqrt_sq (by positivity)] at h₃
  obtain ⟨x,hx,Q,hq,hq',hr⟩ := a.plenty hm h₃
  have hhalf := retain_half hq (hq'.trans (mul_le_mul_of_nonneg_right hs (by positivity)))
  have ht := ratio_half hq hm hhalf (le_refl _) (by unfold ratio; positivity)
  exact ⟨Q,hq,hhalf,ht,a.low hq hx ha h₂ hr
    (le_trans (by linarith) (one_le_exp_W (hd _ hhalf).1)) (hd _ hhalf)⟩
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

theorem offset_limit (hb : 0 < b) (hb' : b < 0.001) :
    ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ 2*m →
      (big (10*b) (W n))^2 ≤ big 0.1 (W m) := by
  filter_upwards [W_fraction 2,tendsto_W.eventually (eventually_ge_atTop 2),
    tendsto_W.eventually (big_pow (show 10*b < 0.05 by linarith) 2)]
    with n hn hw hp m hm
  exact hp.trans (exp_le_exp.mpr (exp_le_exp.mpr (by linarith [hn m hm])))

theorem height_pass (hb : 0 < b) (hb' : b < 0.001) (hρ : 200*b < ρ) :
    ∀ᶠ n in atTop, ∀ V : Finset ℂ, V.card ≤ n → n ≤ 2*V.card → ratio V ≤ 1/2 →
      ((V-V).card:ℝ) ≤ n*big b (W n) →
      ∃ Q ⊆ V, n ≤ 4*Q.card ∧ ratio Q ≤ 2*ratio V ∧
        Low Q (exp (big ρ (W n))) := by
  obtain ⟨C,hc,hC⟩ := Motion.sparse_count
  filter_upwards [eventually_gt_atTop 0,large_fraction (recovery hC (by linarith)) 2,
    offset_limit hb hb',tendsto_W.eventually (market hb hρ),
    tendsto_W.eventually ((loss_rate hb).le (b := 10*b) (by linarith))]
    with n hn hr ho hp hs V hv hv' hq hd
  have h₀ : 0 < V.card := by omega
  have hm := spread_small h₀ hv' hd
  obtain ⟨r,hr',a,_,ha⟩ := proper_cover hm
  have hl : (a.A.card:ℝ) ≤ big (10*b) (W n) := ha.trans (exp_le_exp.mpr hs)
  have ht := (pow_le_pow_left₀ (by positivity) hl 2).trans (ho _ hv')
  obtain ⟨Q,hQ,hQ',ht',h⟩ := hr _ hv' _ rfl hq a ht
  exact ⟨Q,hQ,by omega,ht',h.mono (hp r Q.card V.card a.A.card hr'
    (card_cap hn ((card_le_card hQ).trans hv)) (card_cap hn hv) hl)⟩

theorem height_reduction (hb : 0 < b) (hb' : b < 0.001) (hρ : 200*b < ρ) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1/4 →
      ∃ Q ⊆ P, n ≤ 4*Q.card ∧ ratio Q ≤ 4*ratio P ∧
        ((Q-Q).card:ℝ) ≤ n*big b (W n) ∧ Low Q (exp (big ρ (W n))) := by
  obtain ⟨d,hd,h⟩ := first_doubling hb
  have ht := (Rate.power (-d)).small (neg_neg_of_pos hd) (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [h,degree_bound, height_pass hb hb' hρ, tendsto_W.eventually ht,
    tendsto_W.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0]
    with n h₀ h₁ h₂ hs hw hn
  rintro P rfl hp
  obtain ⟨F,hF,⟨a⟩⟩ := h₁ P rfl (by linarith)
  obtain ⟨V,hv,hl,hu⟩ := h₀ P rfl
    (le_trans (by linarith) (Real.one_le_exp (div_nonneg (by linarith) (by norm_num)))) a
    (hF.trans (by gcongr;decide))
  have h₃ := retain_half hv (hl.trans (mul_le_mul_of_nonneg_right hs (by positivity)))
  have h₄ := ratio_half hv hn h₃ (le_refl _) (by unfold ratio; positivity)
  obtain ⟨Q,hq,hm,hq',h₅⟩ := h₂ V (card_le_card hv) h₃ (by linarith) hu
  have hy : Q-Q ⊆ V-V := Finset.sub_subset_sub hq hq
  exact ⟨Q,hq.trans hv,hm,by linarith,(Nat.cast_le.mpr (card_le_card hy)).trans hu,h₅⟩
end Erdos89.Progress

end
