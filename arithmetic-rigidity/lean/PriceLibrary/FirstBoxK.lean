/-
Assertion B of Price's Lean library at every ratio bound `θ`, with every proportion below `9/10`.

This file is adapted from `Erdos89/RotationBox.lean`, `Erdos89/HeightPass.lean`,
`Erdos89/WideField.lean`, `Erdos89/PassingDensity.lean`, `Erdos89/ChosenSide.lean`,
`Erdos89/InitialBox.lean`, `Erdos89/LargeDiscriminant.lean` and `Erdos89/FirstBox.lean` of Liam
Price's repository https://github.com/Leeham06972452/erdos-89 (commit
`67b7fdf2b2a0d928684fc9c16f3d07635a594814`), which is licensed under the Apache License 2.0 (a
copy is in `LICENSE-erdos-89` in this folder). It compiles against that library extended to every
ratio bound, not against the library as published. It is `PriceKBridge/FirstBoxK.lean` of
`../price-library/every-ratio/` (Lean 4.35.0), compiled here in Lean 4.37.1 against the port of
the extended library in `../price-library/every-ratio-4.37.1/`.

The extension. In the published library, the statements of Assertions A and B that this file uses
assume `ratio P ≤ 1` (some assume `1/2` or `1/4`). In the extended library they assume
`ratio P ≤ exp (W n / 100)` instead, and the rotation step assumes `ratio P ≤ exp (0.01 X)`, where
`X = W n / b` with `b > 1000`. Both bounds grow with `n`, so they eventually exceed every constant
(`eventually_le_exp_W`). The proofs absorb the extra factor in slack they already have.

Changes. Every lemma here whose name ends in `_hon` is the lemma of the same name without the
suffix in the extended library, with the same proof, except that a constant it records is replaced
by the bound its inputs already prove:

* `reduce_weak_hon`, `first_hon`: the margin `c₀/2` becomes any `c₀ - ρ C > 0`, so the conclusion
  is `Yields ρ` for every `ρ < c₀ / C` (in place of `c₀ / (2C)`);
* `pass_budget_hon`, `upper_rect_hon`, `pass_regular_hon`: the density constant `2` becomes
  `1 + η`, and `0.9` becomes `1 - 2η`, for any `η > 0`;
* `ChoicesHon` is `Choices` with the density constant `C` and the kept proportion `c₁` as
  parameters (`Choices` has `2` and `1/5`); like `Choices`, it carries the passing bound
  `strong : exp (0.41 X) ≤ ω √L` that the distance budget needs;
* `mark_charge_hon`, `chosen_side_hon`: `0.1` becomes any `η > 0`;
* `fringe_tally_hon`, `fringe_discard_hon`: `0.005 X` becomes `(0.002 + η) X`, and `0.25` becomes
  `0.1 + 50 η`;
* `retain_hon`, `passing_choices_hon`: the kept proportion `1/5` becomes `0.9 - 53 η`;
* `unsound_cost_hon`, `many_ordinary_hon`, `Scene.full_hon`: `1/5` becomes `η`, and the kept
  proportion `1/5` becomes `1 - 2 η`; the density constant is `1`;
* `color_box_hon`, `small_discriminant_hon`, `large_discriminant_hon`, `initial_box_hon`,
  `prepared_box_hon`: `Yields (1/20)` becomes `Yields ρ` for every `ρ < 9/10`;
* `recovery_hon`, `height_pass_hon`, `height_reduction_hon`, `compress_hon`: each halving
  becomes a loss of at most `η |V|`, the hypothesis `ratio ≤ 1/2` (or `1/4`) becomes `ratio ≤ θ`
  for any `θ`, and the ratio grows by `1/(1 - η)` in place of `2`;
* `toward_first_hon`, `first_box_all`: proportion `c₀` for every `c₀ < 9/10` at every ratio
  bound `θ`, in place of `1/80` at ratio `1/4`.

The only loss that is not `o(1)` is the Markov cut of `fringe_discard`: the pairs with more than
`0.02 X` fringe marks are discarded, while the average number of fringe marks is at most about
`0.002 X`. That is where `9/10` comes from.
-/
import Erdos89

set_option autoImplicit false

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

/-! ## Part A: the rotation-to-box step with the honest margin (`RotationBox.lean`) -/

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open Growth Project Passing
namespace Bounds
variable {ω ε C₀ c₀ ξ : ℝ}

theorem reduce_weak_hon {q : Setup P U F ι H K a Z b} {c' : ℝ}
    (hd : D ⊆ P ×ˢ P) (he : E ⊆ D) (hω : 0 < ω) (hc : 0 < C)
    (hu : Upper P D ω C ε) (hε : 0 ≤ ε)
    (hn : ω*c₀*(P.card:ℝ)^2 ≤ E.card) (hl : hits E q.holes ≤ ω*ξ*(P.card:ℝ)^2)
    (ht : ξ + ε*(1+exp K) ≤ c₀ - c') :
    c'/C*(P.card:ℝ)^2 ≤ q.links.card := by
  have hg : hits E q.links ≤ hits D q.links := Nat.cast_le.mpr
    (card_le_card (inter_subset_inter he (Subset.refl _)))
  rw [div_mul_eq_mul_div,div_le_iff₀ hc]
  apply le_of_mul_le_mul_left _ hω
  have h1 := q.hits_add (he.trans hd)
  have h2 := q.count_links hu hω.le hε
  have h3 := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ ω*(P.card:ℝ)^2)
  linarith only [hn,h1,h2,h3,hg,hl]

/-- The positive proportion form of the rotation-to-box step, with every proportion
`ρ < c₀ / C`. -/
theorem first_hon (hc : 0 < C) (hρ : 0 < ρ) (hlt : ρ*C < c₀) :
    ∀ᶠ x in atTop, ∀ (P : Finset ℂ) (G : StableField) (ω : ℝ) (D E : Finset Segment)
      (S : Finset Comparison), Data P G x ω C D E S →
      ω*c₀*(P.card:ℝ)^2 ≤ E.card → Yields P G x ρ := by
  filter_upwards [transfer hc.le,weak_rate hc (show 0 < 2*(c₀-ρ*C) by linarith),
    weak_rate one_pos (show 0 < 2*ρ by linarith)] with x ht hr hr' P G ω D E S data hn
  obtain ⟨_,_,q,hl,hq⟩ := ht P G ω D E S data
  have h1 : exp (-0.06*x)+error x*error x*(1+big 0.11 x) ≤ c₀ - ρ*C := by linarith [hr.1]
  have h2 : exp (-exp (0.11*x)) ≤ ρ := by
    have h := hr'.2
    rwa [show 2*ρ/(2*1) = ρ by ring] at h
  have h3 := reduce_weak_hon (c' := ρ*C) data.pairs data.retain data.pos hc data.basic
    (mul_self_nonneg _) hn hl h1
  rw [mul_div_assoc,div_self hc.ne',mul_one] at h3
  exact hq _ h2 h3

end Bounds
end Erdos89.Rotation

/-! ## Part C: the compression with honest losses (`HeightPass.lean`, `WideField.lean`) -/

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

/-- Losing at most `η |P|` points keeps `(1 - η) |P|` of them. -/
theorem retain_frac (h : Q ⊆ P) {η : ℝ} (h' : ((P\Q).card:ℝ) ≤ η*P.card) :
    (1-η)*P.card ≤ Q.card := by
  have he := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card h)
  rw [Nat.cast_add] at he
  linarith

/-- Every constant is eventually below the ratio bound `exp (W n / 100)` of `Scale.Regime`. -/
theorem eventually_le_exp_W (K : ℝ) : ∀ᶠ n : ℕ in atTop, K ≤ Real.exp (W n / 100) :=
  (Real.tendsto_exp_atTop.comp
    (tendsto_W.atTop_div_const (show (0:ℝ) < 100 by norm_num))).eventually_ge_atTop K

/-- The ratio of a subset with `(1 - η)` of the points grows by at most `1/(1 - η)`. -/
theorem ratio_frac (h : Q ⊆ P) (hn : 0 < P.card) {η : ℝ} (hη : η < 1)
    (hs : (1-η)*P.card ≤ Q.card) (hq : 1 ≤ Q.card) : ratio Q ≤ ratio P/(1-η) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 := ratio_subset h hq
  have h2 : 0 ≤ ratio Q := by unfold ratio; positivity
  have h3 := mul_le_mul_of_nonneg_left hs h2
  have hp : (0:ℝ) < P.card := by exact_mod_cast hn
  have h4 : (ratio Q*(1-η))*P.card ≤ ratio P*P.card :=
    calc (ratio Q*(1-η))*P.card = ratio Q*((1-η)*P.card) := by ring
      _ ≤ ratio Q*Q.card := h3
      _ ≤ ratio P*P.card := h1
  exact le_of_mul_le_mul_right h4 hp

theorem recovery_hon (hC : SparseCount C) (hc : 0 ≤ C) {η θ₁ : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1/2) :
    ∀ᶠ m in atTop, ∀ (V : Finset ℂ), V.card = m → ratio V ≤ θ₁ →
      ∀ {r : ℕ} (a : Chart V (Fin r)), (a.A.card:ℝ)^2 ≤ big 0.1 (W m) →
      ∃ Q ⊆ V, (1-η)*V.card ≤ Q.card ∧ ratio Q ≤ ratio V/(1-η) ∧
        Low Q (chartHeight (Fintype.card (Chart.Params (Fin r))) Q.card V.card a.A.card) := by
  have ht : ∀ᶠ x : ℝ in atTop, exp (-0.1*x) ≤ η :=
    (Rate.power _).small (by norm_num) hη
  filter_upwards [eventually_gt_atTop 0,large_fraction ready 2,
    tendsto_W.eventually (eventually_ge_atTop 0),tendsto_W.eventually ht,
    tendsto_W.eventually (big_ge (by norm_num : (0:ℝ)<0.1) 2),
    tendsto_W.eventually (lost_price C),eventually_le_exp_W θ₁,
    large_fraction (eventually_le_exp_W (θ₁/(1-η))) 2] with m hm hd hw hs h₂ hc' hk1 hk2
  rintro V rfl hp r a ha
  let H := big 0.1 (W V.card)
  have hprice : 64 * C * (V.card:ℝ)^3 * log H + (V.card:ℝ)^3 ≤
      exp (0.2 * W V.card) * (V.card:ℝ)^3 := by
    rw [show log H = exp (0.1*W V.card) by exact log_exp _]
    linarith only [mul_le_mul_of_nonneg_right hc' (pow_nonneg (Nat.cast_nonneg V.card) 3)]
  have h₃ := (Real.sqrt_le_sqrt (a.lost_sq hC hc h₂ ha)).trans
    (root_price hm (hp.trans hk1) hprice hw (show (0.2:ℝ)-0.49 ≤ -2*0.1 by norm_num))
  rw [Real.sqrt_sq (by positivity)] at h₃
  obtain ⟨x,hx,Q,hq,hq',hr⟩ := a.plenty hm h₃
  have hf : ((V\Q).card:ℝ) ≤ η*V.card :=
    hq'.trans (mul_le_mul_of_nonneg_right hs (by positivity))
  have hk := retain_frac hq hf
  have hhalf := retain_half hq (hf.trans (mul_le_mul_of_nonneg_right hη' (by positivity)))
  have hq1 : 1 ≤ Q.card := by omega
  have ht := ratio_frac hq hm (by linarith) hk hq1
  have hr1 : ratio V/(1-η) ≤ Real.exp (W Q.card / 100) :=
    (div_le_div_of_nonneg_right hp (by linarith)).trans (hk2 _ hhalf)
  exact ⟨Q,hq,hk,ht,a.low hq hx ha h₂ hr (ht.trans hr1) (hd _ hhalf)⟩

theorem height_pass_hon (hb : 0 < b) (hb' : b < 0.001) (hρ : 200*b < ρ) {η θ₁ : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1/2) :
    ∀ᶠ n in atTop, ∀ V : Finset ℂ, V.card ≤ n → n ≤ 2*V.card → ratio V ≤ θ₁ →
      ((V-V).card:ℝ) ≤ n*big b (W n) →
      ∃ Q ⊆ V, (1-η)*V.card ≤ Q.card ∧ ratio Q ≤ ratio V/(1-η) ∧
        Low Q (exp (big ρ (W n))) := by
  obtain ⟨C,hc,hC⟩ := Motion.sparse_count
  filter_upwards [eventually_gt_atTop 0,
    large_fraction (recovery_hon hC (by linarith) (θ₁ := θ₁) hη hη') 2,
    offset_limit hb hb',tendsto_W.eventually (market hb hρ),
    tendsto_W.eventually ((loss_rate hb).le (b := 10*b) (by linarith))]
    with n hn hr ho hp hs V hv hv' hq hd
  have h₀ : 0 < V.card := by omega
  have hm := spread_small h₀ hv' hd
  obtain ⟨r,hr',a,_,ha⟩ := proper_cover hm
  have hl : (a.A.card:ℝ) ≤ big (10*b) (W n) := ha.trans (exp_le_exp.mpr hs)
  have ht := (pow_le_pow_left₀ (by positivity) hl 2).trans (ho _ hv')
  obtain ⟨Q,hQ,hQ',ht',h⟩ := hr _ hv' _ rfl hq a ht
  exact ⟨Q,hQ,hQ',ht',h.mono (hp r Q.card V.card a.A.card hr'
    (card_cap hn ((card_le_card hQ).trans hv)) (card_cap hn hv) hl)⟩

theorem height_reduction_hon (hb : 0 < b) (hb' : b < 0.001) (hρ : 200*b < ρ) {η θ : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1/2) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ θ →
      ∃ Q ⊆ P, (1-η)^2*n ≤ Q.card ∧ ratio Q ≤ θ/(1-η)^2 ∧
        ((Q-Q).card:ℝ) ≤ n*big b (W n) ∧ Low Q (exp (big ρ (W n))) := by
  obtain ⟨d,hd,h⟩ := first_doubling hb
  have ht := (Rate.power (-d)).small (neg_neg_of_pos hd) hη
  have h1η : 0 < 1-η := by linarith
  filter_upwards [h,degree_bound_exp,height_pass_hon hb hb' hρ hη hη' (θ₁ := θ/(1-η)),
    tendsto_W.eventually ht,tendsto_W.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0,
    eventually_le_exp_W θ]
    with n h₀ h₁ h₂ hs hw hn hk
  rintro P rfl hp
  obtain ⟨F,hF,⟨a⟩⟩ := h₁ P rfl (hp.trans hk)
  obtain ⟨V,hv,hl,hu⟩ := h₀ P rfl (hp.trans hk) a (hF.trans (by gcongr;decide))
  have hf : ((P\V).card:ℝ) ≤ η*P.card :=
    hl.trans (mul_le_mul_of_nonneg_right hs (by positivity))
  have hk := retain_frac hv hf
  have h₃ := retain_half hv (hf.trans (mul_le_mul_of_nonneg_right hη' (by positivity)))
  have hv1 : 1 ≤ V.card := by omega
  have h₄ := ratio_frac hv hn (by linarith) hk hv1
  have h₅ : ratio V ≤ θ/(1-η) := h₄.trans (div_le_div_of_nonneg_right hp h1η.le)
  obtain ⟨Q,hq,hm,hq',h₆⟩ := h₂ V (card_le_card hv) h₃ h₅ hu
  have hy : Q-Q ⊆ V-V := Finset.sub_subset_sub hq hq
  refine ⟨Q,hq.trans hv,?_,?_,(Nat.cast_le.mpr (card_le_card hy)).trans hu,h₆⟩
  · have := mul_le_mul_of_nonneg_left hk h1η.le
    nlinarith
  · calc ratio Q ≤ ratio V/(1-η) := hq'
      _ ≤ θ/(1-η)/(1-η) := div_le_div_of_nonneg_right h₅ h1η.le
      _ = θ/(1-η)^2 := by rw [div_div, sq]

theorem compress_hon (hρ : 0 < ρ) {η θ : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ θ →
      ∃ Q ⊆ P, (1-η)^2*n ≤ Q.card ∧ ∃ (u v : ℂ) (F : StableField), u ≠ 0 ∧
        ratio (copy Q u v) ≤ θ/(1-η)^2 ∧
        Nonempty (Prepared (copy Q u v) F (exp (ρ * W (copy Q u v).card))) := by
  let b := min (ρ/1000) 0.0001
  have hb : 0 < b := by unfold b; positivity
  have hb₁ : b ≤ ρ/1000 := min_le_left ..
  have hb₂ : b ≤ 0.0001 := min_le_right ..
  filter_upwards [height_reduction_hon hb (by linarith) (show 200*b < ρ/2 by linarith)
      (θ := θ) hη hη',
    fresh_model hb (half_pos hρ) (show 20*b < ρ by linarith) (by linarith)]
    with n hn hf P he hp
  obtain ⟨Q,hq,hm,ht,hu,hv⟩ := hn P he hp
  have hm4 : n ≤ 4*Q.card := by
    have h4 : (1:ℝ)/4 ≤ (1-η)^2 := by nlinarith
    have : (n:ℝ) ≤ 4*Q.card := by
      have := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) n)
      linarith
    exact_mod_cast this
  obtain ⟨u,v,F,h,u'⟩ := hf Q hm4 hu hv
  refine ⟨Q,hq,hm,u,v,F,h,(scaled_ratio Q h v).trans ht,?_⟩
  rwa [copy_card Q h v]

end Erdos89.Progress

/-! ## Part B: the first box from a prepared set, with honest bookkeeping
(`PassingDensity.lean`, `ChosenSide.lean`, `InitialBox.lean`, `LargeDiscriminant.lean`,
`FirstBox.lean`) -/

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

theorem pass_budget_hon (b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X in atTop, ∀ ω : ℝ, exp (-(b/2)*X) ≤ ω →
      dust 0.35 X ≤ (ω*(Bounds.error X * Bounds.error X))^2 ∧
      dust 0.35 X ≤ η*ω ∧ dust 0.00007 X ≤ η*ω ∧ 1 ≤ ω*big 0.11 X := by
  filter_upwards [pass_budget b,relative_dust (a := 0.00007) (by norm_num) (b/2) hη,
    eventually_ge_atTop 0] with X hp hs hX ω h
  obtain ⟨h1,-,-,h4⟩ := hp ω h
  have ht : dust 0.00007 X ≤ η*ω := hs.trans (mul_le_mul_of_nonneg_left h hη.le)
  exact ⟨h1,(dust_anti hX (by norm_num)).trans ht,ht,h4⟩

theorem upper_rect_hon {A N B R η : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hω : 0 ≤ ω) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hr : R ≤ A*B)
    (hc : R ≤ A*B*ω + ((ω*ε)^2*N^2 + A*B*(η*ω))) :
    R ≤ ω * ((1+η)*A*B + ε*N*(A+B)) := by
  by_cases hh : ω*ε*N ≤ A
  · have ht := mul_le_mul_of_nonneg_left hh (mul_nonneg (mul_nonneg hω hε) hN)
    linarith only [hc,ht,mul_nonneg (mul_nonneg hA hB) hω,
      mul_nonneg (mul_nonneg (mul_nonneg hω hε) hN) hB]
  linarith only [hr,mul_le_mul_of_nonneg_right (le_of_not_ge hh) hB,
    mul_nonneg (mul_nonneg hA hB) hω,mul_nonneg (mul_nonneg (mul_nonneg hA hB) hω) hη,
    mul_nonneg (mul_nonneg (mul_nonneg hω hε) hN) hA]

theorem pass_regular_hon (hb : 1000 < b) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I : Finset (Place F.K)), Mild sh → Half F (tests sh) I →
       Bounds.coarse P (accepted F I P) (passingRate I) (1+η) X ∧
       Bounds.fine P (accepted F I P) (passingRate I) X ∧
       (1-2*η) * passingRate I * (P.card:ℝ)^2 ≤ (accepted F I P).card := by
  filter_upwards [pass_budget_hon b hη,pass_estimate hb,eventually_ge_atTop 100]
    with X hh hs hx P F sh I hm ht
  have hp := (half_pass hm ht hx).1
  obtain ⟨he,hd,hl,hg⟩ := hh _ hp
  have h := hs P F sh I ((tests_fit sh).mono ht.sub)
  refine ⟨?_,trivial_pass P _ hg (exp_pos _).le (pass_pos _).le,?_⟩
  · intro U hu V hv
    rw [accepted,pass_rect _ _ hu hv]
    have hj : ((survivors F I (U ×ˢ V)).card:ℝ) ≤ (U.card:ℝ)*V.card := by
      rw [← Nat.cast_mul,← card_product]
      exact Nat.cast_le.mpr (card_le_card (filter_subset ..))
    refine upper_rect_hon (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (pass_pos _).le (mul_self_nonneg _) hη.le hj ?_
    have hc := (le_abs_self _).trans (h U hu V hv)
    linarith only [hc,mul_le_mul_of_nonneg_right he (sq_nonneg (P.card:ℝ)),
      mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (U.card:ℝ)*V.card)]
  have hr := (abs_sub_le_iff.mp (h P Subset.rfl P Subset.rfl)).2
  unfold accepted
  linarith only [hr,mul_le_mul_of_nonneg_right hd (sq_nonneg (P.card:ℝ)),
    mul_le_mul_of_nonneg_right hl (sq_nonneg (P.card:ℝ))]

/-- `Choices` with the density constant `C` and the kept proportion `c₁` as parameters. -/
structure ChoicesHon (P : Finset ℂ) (D E : Finset Segment) (b X ω C c₁ : ℝ) : Prop where
  pos : exp (-b*X) ≤ ω
  passing : exp (0.4*X) ≤ ω * √(L P.card)
  pairs : D ⊆ P ×ˢ P
  retain : E ⊆ D
  basic : Bounds.coarse P D ω C X
  soft : Bounds.fine P D ω X
  kept : ω * c₁ * (P.card:ℝ)^2 ≤ E.card
  strong : exp (0.41*X) ≤ ω * √(L P.card)

theorem passing_choices_hon (hb : 1000 < b) {η : ℝ} (hη : 0 < η) (lam : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I : Finset (Place F.K)), Mild sh → Half F (tests sh) I →
      ∀ E ⊆ accepted F I P, ((accepted F I P \ E).card:ℝ) ≤
        lam * passingRate I * (P.card:ℝ)^2 →
        ChoicesHon P (accepted F I P) E b X (passingRate I) (1+η) (1-2*η-lam) := by
  filter_upwards [pass_regular_hon hb hη,eventually_ge_atTop 100]
    with X hh hx P F sh I hm ht E he hl
  obtain ⟨ha,hb',hc⟩ := hh P F sh I hm ht
  have hp := half_pass hm ht hx
  refine ⟨le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) sh.xp)) hp.1,
    hp.2,filter_subset ..,he,ha,hb',?_,half_pass_strong hm ht hx⟩
  have hr := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card he)
  rw [Nat.cast_add] at hr
  linarith only [hr,hc,hl]

theorem mark_charge_hon (hb : 1000 < b) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X),
      Mild sh → ∀ D ⊆ P ×ˢ P, (D.card:ℝ) ≤ exp ((-0.24*b)*X) * (P.card:ℝ)^2 →
      ∑ s ∈ D, halfWeight F (tests sh) s ≤
        η * exp (-(volume (tests sh)/2)) * (P.card:ℝ)^2 := by
  filter_upwards [moment_limit hb,small_constant (a := 0.005*b) (C := η/4)
    (by linarith) (by positivity),eventually_ge_atTop 13] with X ht he hx P F sh hm D hd hh
  have hy := hm.total (tests_fit sh).range
  have h₁ := mark_price (b*X) (volume (tests sh))
    (mul_nonneg (by linarith) sh.xp) (by linarith)
  have h₂ : 4*exp (-0.005*(b*X)) ≤ η := by
    rw [← mul_assoc (-0.005), neg_mul 0.005 b]
    linarith
  have h₃ := (mul_le_mul_of_nonneg_right h₁ (sq_nonneg (P.card:ℝ))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le) (sq_nonneg _))
  refine (half_charge F (tests sh) hd ((0.14*volume (tests sh) - 0.005*(b*X)))).trans ?_
  rw [mul_assoc (-0.24)] at hh
  have hk := ht P F sh _ (tests_fit sh)
  linarith only [h₃,mul_le_mul_of_nonneg_right hh
      (sq_nonneg (exp (-((0.14*volume (tests sh) - 0.005*(b*X)))))),
    mul_le_mul_of_nonneg_left hk (exp_pos ((0.14*volume (tests sh) - 0.005*(b*X)))).le]

theorem chosen_side_hon (hb : 1000 < b) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X),
      Mild sh → ∃ (I : Finset (Place F.K)) (D : Finset Segment),
        Half F (tests sh) I ∧ Anchored sh D ∧
        ((accepted F I P \ D).card:ℝ) ≤ η * passingRate I * (P.card:ℝ)^2 := by
  filter_upwards [mark_charge_hon hb hη,choose_anchored hb] with X ht he P F sh hm
  obtain ⟨D,hd,hh⟩ := he P F sh
  have hx := ht P F sh hm _ sdiff_subset hh
  obtain ⟨I,hi,hj⟩ := choose_avoidance (tests_paired sh) ((P ×ˢ P) \ D)
  have hp : accepted F I P \ D = survivors F I ((P ×ˢ P) \ D) := by
    apply Finset.ext
    intro s
    constructor
    · intro h
      obtain ⟨ha,hh⟩ := Finset.mem_sdiff.mp h
      obtain ⟨hu,hv⟩ := survives_iff.mp ha
      exact survives_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hu,hh⟩,hv⟩
    intro h
    obtain ⟨ha,hh⟩ := survives_iff.mp h
    obtain ⟨hu,hv⟩ := Finset.mem_sdiff.mp ha
    exact Finset.mem_sdiff.mpr ⟨survives_iff.mpr ⟨hu,hh⟩,hv⟩
  refine ⟨I,D,hi,hd,?_⟩
  rw [hp]
  rw [hi.balance,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hx
  exact hj.trans hx

theorem fringe_tally_hon (hb : 1000 < b) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I : Finset (Place F.K)), Mild sh → Half F (tests sh) I →
      tally F (fringe sh) (accepted F I P) ≤ (0.002+η)*X * passingRate I * (P.card:ℝ)^2 := by
  obtain ⟨C,hc⟩ := close_tally hb
  unfold NearEstimate at hc
  filter_upwards [hc,far_tally hb,eventually_ge_atTop ((14+C)/η)]
    with X hh ht hx P F sh I hm hi
  let r := fun p : Place F.K => log (prime p) ≤ frontier b (b-0.001) X
  have hu := hh P F sh I ((fringe sh).filter (fun p => ¬ r p)) hm hi (filter_subset ..)
    (fun _ hp => le_of_not_ge (mem_filter.mp hp).2)
  have hv := ht P F sh I ((fringe sh).filter r) hm hi (filter_subset ..)
    (fun _ hp => (mem_filter.mp hp).2)
  rw [tally_split F (fringe sh) _ r]
  refine (add_le_add hv hu).trans ?_
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [(div_le_iff₀ hη).mp hx]) (pass_pos _).le)
    (sq_nonneg _)

theorem fringe_discard_hon (hb : 1000 < b) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I : Finset (Place F.K)), Mild sh → Half F (tests sh) I →
      ∀ D ⊆ accepted F I P, (∀ s ∈ D, ¬ sparse_tail sh s) →
        (D.card:ℝ) ≤ (0.1+50*η) * passingRate I * (P.card:ℝ)^2 := by
  filter_upwards [fringe_tally_hon hb hη] with X ht P F sh I hm hi D hd he
  have hh := (tally_mono hd).trans (ht P F sh I hm hi)
  apply le_of_mul_le_mul_right _ (mul_pos (by norm_num : (0:ℝ) < 0.02)
    (zero_lt_one.trans_le sh.pos))
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (b := tally F (fringe sh) D) ?_ (hh.trans_eq (by ring))
  exact sum_le_sum (fun _ h => le_of_not_ge (he _ h))

theorem retain_hon (hb : 1000 < b) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X), Mild sh →
      ∃ (I : Finset (Place F.K)) (E : Finset Segment), Retained sh I E ∧
        ChoicesHon P (accepted F I P) E b X (passingRate I) (1+η) (1-2*η-(0.1+51*η)) := by
  filter_upwards [chosen_side_hon hb hη,passing_choices_hon hb hη (0.1+51*η),
    fringe_discard_hon hb hη] with X hc hp hf P F sh h
  obtain ⟨I,D,hi,hd,hm⟩ := hc P F sh h
  let A := accepted F I P
  let E := (A ∩ D).filter (sparse_tail sh)
  have hs : E ⊆ A := (filter_subset ..).trans inter_subset_left
  have ht : E ⊆ D := (filter_subset ..).trans inter_subset_right
  refine ⟨I,E,⟨hi,hd.mono ht,fun _ h => (survives_iff.mp (hs h)).2,
    fun _ h => (mem_filter.mp h).2⟩,hp P F sh I h hi E hs ?_⟩
  have hl : η*passingRate I*(P.card:ℝ)^2 + (0.1+50*η)*passingRate I*(P.card:ℝ)^2 ≤
      (0.1+51*η)*passingRate I*(P.card:ℝ)^2 := le_of_eq (by ring)
  refine le_trans ?_ hl
  refine either_count (fun s => s ∉ D) (fun s => ¬ sparse_tail sh s)
    ?_ (fun B hb => hf P F sh I h hi B (hb.trans sdiff_subset)) ?_
  · intro B hb he
    have hB : B ⊆ A \ D := fun _ ht =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp (hb ht)).1,he _ ht⟩
    exact (Nat.cast_le.mpr (card_le_card hB)).trans hm
  intro s h
  obtain ⟨hu,hv⟩ := mem_sdiff.mp h
  by_contra! h
  exact hv (mem_filter.mpr ⟨mem_inter.mpr ⟨hu,h.1⟩,h.2⟩)

theorem color_box_hon (b : ℝ) {C c₁ : ℝ} (hC : 0 < C) (hρ : 0 < ρ) (hlt : ρ*C < c₁) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (D E : Finset Segment) (ω : ℝ), ChoicesHon P D E b X ω C c₁ →
      ∀ (α : Type) (_ : DecidableEq α) (col : Segment → α) (S : Finset Comparison),
      Coding sh E ω col S → Bounds.Yields P F X ρ := by
  have hh : ∀ᶠ X : ℝ in atTop, exp (0.2*X) + 1 ≤ exp (0.22*X) := by
    with_reducible bounded_rate
  filter_upwards [Bounds.first_hon hC hρ hlt,
    initial_information,height_discard,Scene.nbig,dust_linear (a := 1) (by norm_num) b,hh]
    with X hf hi ht hn hd hx P F sh D E ω he α i col S hc
  let S' := S.filter fun c => Limited F (rotation c) (exp (2*X))
  have hp : 0 < ω := lt_of_lt_of_le (exp_pos _) he.pos
  have hl : ((S \ S').card:ℝ) ≤ dust 1 X * (P.card:ℝ)^3 := by
    refine ht _ _ _ sh _ (fun _ h => (hc.valid _ (mem_sdiff.mp h).1).pair)
      (hc.few.mono sdiff_subset) ?_
    intro c h hx
    exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,hx⟩)
  have ha : ((comparisons E col \ S').card:ℝ) ≤ ω * exp (0.22*X) * (P.card:ℝ)^3 := by
    have hs : comparisons E col \ S' ⊆ (comparisons E col \ S) ∪ (S \ S') := by
      intro c h
      obtain ⟨hu,hv⟩ := mem_sdiff.mp h
      by_cases hy : c ∈ S
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hy,hv⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hu,hy⟩)
    refine le_trans (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le ..))) ?_
    rw [Nat.cast_add]
    refine le_trans (add_le_add hc.loss hl) ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right
      (le_trans ?_ (mul_le_mul_of_nonneg_left hx hp.le)) (by positivity)
    rw [mul_add,mul_one]
    exact add_le_add le_rfl (hd.trans he.pos)
  have ho := hi P F b sh S' (fun _ h => hc.valid _ (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)
  have hD : Bounds.Data P F X ω C D E S' :=
    ⟨sh.card,Bounds.dist_budget sh.few sh.card hp.le he.strong,hn P F b sh,⟨_,exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by norm_num) sh.xp),⟨sh.toLayout⟩⟩,hp,he.passing,
      he.pairs,he.retain,he.basic,he.soft,ho,by_colors col hc.count ha hp.le⟩
  exact hf P F ω D E S' hD he.kept

theorem small_discriminant_hon (hb : 1000 < b) {η : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (hlt : ρ*(1+η) < 1-2*η-(0.1+51*η)) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (_ : Scene P F b X),
      delta F.K ≤ exp (0.8*X) → Bounds.Yields P F X ρ := by
  filter_upwards [color_box_hon b (by linarith : (0:ℝ) < 1+η) hρ hlt,retain_hon hb hη,
    mild_field,fixed_list] with X hc hr hm hl P F sh hd
  obtain ⟨I,E,h,h'⟩ := hr P F sh (hm P F b sh hd)
  let col := tint sh
  have ht : ∀ c ∈ comparisons E col, Checked sh c :=
    fun _ hh => h.checked (tint_sub hh)
  have ha := hl _ _ _ sh _ ht (fun _ hh _ hp => h.fixed hh hp)
  refine hc P F sh _ _ _ h' _ inferInstance col (comparisons E col)
    ⟨h.colors,ht,ha,?_⟩
  rw [sdiff_self]
  change ((∅ : Finset Comparison).card:ℝ) ≤ _
  rw [card_empty,Nat.cast_zero]
  exact mul_nonneg (mul_nonneg (pass_pos _).le (exp_pos _).le) (by positivity)

theorem Scene.full_hon (sh : Scene P F b X) (hs : E ⊆ P.offDiag) {c₁ : ℝ}
    (he : (1:ℝ) * c₁ * (P.card:ℝ)^2 ≤ E.card) :
    ChoicesHon P (P ×ˢ P) E b X 1 1 c₁ := by
  have hb : 0 < b := by linarith [sh.large]
  have hx := sh.xp
  refine ⟨exp_le_one_iff.mpr ?_,?_,Subset.rfl,hs.trans product_off,?_,?_,he,?_⟩
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) hx
  · rw [one_mul,sh.sqrt_size]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [sh.large]) hx)
  · exact trivial_pass P _ (by norm_num) (mul_self_nonneg _) zero_le_one
  · exact trivial_pass P _ (by rw [one_mul]; exact big_one' ..) (exp_pos _).le zero_le_one
  rw [one_mul,sh.sqrt_size]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [sh.large]) hx)

theorem unsound_cost_hon (b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (D : Finset Segment), D ⊆ P.offDiag → (∀ s ∈ D, ¬ Sound sh s) →
        (D.card:ℝ) ≤ η * (P.card:ℝ)^2 := by
  filter_upwards [safe_discard b, high_cost b, dust_linear (a := 0.007) (by norm_num) 0.003,
    small_constant (a := 0.003) (C := η/2) (by norm_num) (by positivity)]
    with X hs hh hx he P F sh D hd ht
  have hm : dust 0.007 X + exp (-0.003*X) ≤ η := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  rw [add_mul]
  refine either_count (fun s => ¬ Safe sh s)
    (fun s => expLen X < (markedAt F (channels sh) s).card)
    (fun _ h => hs _ _ sh _ (h.trans hd))
    (fun _ h => hh _ _ sh _ (h.trans (hd.trans product_off))) ?_
  intro s h
  by_contra! hr
  exact ht s h ⟨hr.1,hr.2⟩

theorem many_ordinary_hon (b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X),
      ChoicesHon P (P ×ˢ P) (ordinary sh) b X 1 1 (1-2*η) := by
  filter_upwards [unsound_cost_hon b hη,Scene.nbig,big_ge (by norm_num : (0:ℝ) < 9) (1/η)]
    with X h hn hbig P F sh
  have hs : ordinary sh ⊆ P.offDiag := filter_subset ..
  have hl := h P F sh _ (sdiff_subset (s := P.offDiag) (t := ordinary sh))
    (fun _ hd ht => (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨(mem_sdiff.mp hd).1,ht⟩))
  refine sh.full_hon hs ?_
  have ht : 2 ≤ (P.card:ℝ) := by exact_mod_cast sh.card
  have h₀ := Nat.mul_le_mul_left P.card (show 1 ≤ P.card by linarith [sh.card])
  rw [Nat.mul_one] at h₀
  have he := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [offDiag_card,Nat.cast_sub h₀,Nat.cast_add,Nat.cast_mul] at he
  have hk : 1 ≤ η*P.card := by
    have h1 := (hbig.trans (hn P F b sh).le)
    rw [div_le_iff₀ hη] at h1
    linarith
  have hk' : (P.card:ℝ) ≤ η*(P.card:ℝ)^2 := by nlinarith
  nlinarith only [ht,hl,he,hk']

theorem large_discriminant_hon (b : ℝ) {η : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (hlt : ρ*1 < 1-2*η) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (_sh : Scene P F b X),
      exp (0.8*X) ≤ delta F.K → Bounds.Yields P F X ρ := by
  filter_upwards [color_box_hon b one_pos hρ hlt,plain_loss b,many_ordinary_hon b hη,outer_list] with
    X hc he ha hl P F sh hd
  refine hc P F sh _ _ _ (ha P F sh) ℝ inferInstance lengthOf (light sh)
    ⟨?_,?_,?_,he P F sh hd⟩
  · have h : (ordinary sh).image lengthOf ⊆ distanceSet P := image_mono _ (filter_subset ..)
    exact (Nat.cast_le.mpr (card_le_card h)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (one_le_exp_iff.mpr (mul_nonneg (by norm_num) sh.xp)))
  · intro c h
    exact (ordinary_checked (mem_filter.mp h).1).1
  exact hl P F b sh _ (fun _ h => (ordinary_checked (mem_filter.mp h).1).1)
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)

/-- The two discriminant ranges give every proportion below `9/10` of the initial point set. -/
theorem initial_box_hon (hb : 1000 < b) (hρ : 0 < ρ) (hρ' : ρ < 9/10) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (_ : Scene P F b X),
      Bounds.Yields P F X ρ := by
  set η := (9/10-ρ)/100 with hηdef
  have hη : 0 < η := by rw [hηdef]; linarith
  have h1 : ρ*(1+η) < 1-2*η-(0.1+51*η) := by
    rw [hηdef]
    nlinarith [mul_pos (show (0:ℝ) < 9/10-ρ by linarith) (show (0:ℝ) < 47-ρ by linarith)]
  have h2 : ρ*1 < 1-2*η := by rw [hηdef]; linarith
  filter_upwards [small_discriminant_hon hb hη hρ h1,large_discriminant_hon b hη hρ h2]
    with X hs hl P F sh
  exact (le_total (delta F.K) (exp (0.8*X))).elim (hs P F sh) (hl P F sh)

theorem prepared_box_hon (hb : 1000 < b) (hρ : 0 < ρ) (hρ' : ρ < 9/10) :
    ∀ᶠ n in atTop, ∀ (P : Finset ℂ), P.card = n → ratio P ≤ exp (0.01*((1/b)*W n)) →
      ∀ F : StableField, Prepared P F (exp (speed b * W n)) →
        ∃ Q ⊆ P, ρ*(P.card:ℝ) ≤ Q.card ∧
          InBox Q (exp (20*((1/b)*W n))) (100*W n^2) := by
  have hp : 0 < b := by linarith
  have ht := tendsto_W.const_mul_atTop (by positivity : 0 < 1/b)
  filter_upwards [setup hb,ht.eventually (initial_box_hon hb hρ hρ')] with n h h' P he hr F r
  obtain ⟨sh⟩ := h P he hr F r
  obtain ⟨Q,hq,hm,G,_,hd,hb⟩ := h' P F sh
  subst n
  exact ⟨Q,hq,hm,G,(Nat.cast_le.mpr hd).trans r.degree,hb⟩

end Initial
end Signal
end Erdos89.Rotation

/-! ## Part D: the first box at every ratio bound (`FirstBox.lean`) -/

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

namespace Signal
open Growth Signal Descent Erdos89.FinitePlace
namespace Initial

/-- `toward_first` at every ratio bound `θ` with every proportion `c₀ < 9/10`. -/
theorem toward_first_hon (hb : 1000 < b) {θ c₀ : ℝ} (hc : c₀ < 9/10) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ θ →
      ∃ Q ⊆ P, c₀*n ≤ Q.card ∧ InBox Q (exp ((20/b)*W n)) (100*W n^2) := by
  -- the proportion of the box step, and the loss allowed in the compression
  set ρ' : ℝ := (max c₀ 0 + 9/10)/2 with hρ'
  have hρ0 : 0 < ρ' := by rw [hρ']; linarith [le_max_right c₀ 0]
  have hρ9 : ρ' < 9/10 := by rw [hρ']; linarith [max_lt hc (by norm_num : (0:ℝ) < 9/10)]
  have hcρ : max c₀ 0 < ρ' := by rw [hρ']; linarith [max_lt hc (by norm_num : (0:ℝ) < 9/10)]
  set μ : ℝ := max (max c₀ 0/ρ') 0 with hμ
  have hμ1 : μ < 1 := by
    rw [hμ]
    refine max_lt ?_ one_pos
    rw [div_lt_one hρ0]; exact hcρ
  have hμ0 : 0 ≤ μ := le_max_right _ _
  set η : ℝ := (1-μ)/4 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hη1 : η ≤ 1/2 := by rw [hη]; linarith
  have hsq : μ ≤ (1-η)^2 := by rw [hη]; nlinarith
  have hcμ : max c₀ 0 ≤ ρ'*(1-η)^2 := by
    have h1 : max c₀ 0/ρ' ≤ (1-η)^2 := (le_max_left _ _).trans hsq
    rw [div_le_iff₀ hρ0] at h1
    linarith
  have hv : 0 < speed b := by unfold speed; positivity
  have hp : 0 < b := by linarith
  have hbW := (Real.tendsto_exp_atTop.comp ((tendsto_W.const_mul_atTop
    (show (0:ℝ) < 1/b by positivity)).const_mul_atTop
      (show (0:ℝ) < 0.01 by norm_num))).eventually_ge_atTop (θ/(1-η)^2)
  obtain ⟨m,h⟩ := eventually_atTop.1 ((prepared_box_hon hb hρ0 hρ9).and
    ((eventually_ge_atTop 1).and ((tendsto_W.eventually (eventually_ge_atTop 0)).and hbW)))
  filter_upwards [compress_hon hv (θ := θ) hη0 hη1,eventually_ge_atTop (4*m)]
    with n hc' hn P he hr
  obtain ⟨A,ha,hl,u,v,F,hu,hs,⟨r⟩⟩ := hc' P he hr
  have hk := copy_card A hu v
  have h4 : (1:ℝ)/4 ≤ (1-η)^2 := by rw [hη]; nlinarith
  have hA4 : n ≤ 4*A.card := by
    have : (n:ℝ) ≤ 4*A.card := by
      have := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) n)
      linarith
    exact_mod_cast this
  obtain ⟨ht,h₁,h₂,h₃⟩ := h (Progress.copy A u v).card (by omega)
  have hs1 : ratio (Progress.copy A u v) ≤ exp (0.01*((1/b)*W (Progress.copy A u v).card)) :=
    hs.trans h₃
  obtain ⟨Q,hq,hQ,hb'⟩ := ht _ rfl hs1 F r
  obtain ⟨V,hV,hv',H⟩ := lift_box hu hq hb'
  have hd : (Progress.copy A u v).card ≤ n := by rw [hk,← he];exact card_le_card ha
  have hw : W (Progress.copy A u v).card ≤ W n := log_le_log (L_pos h₁) (L_mono h₁ hd)
  refine ⟨V,hV.trans ha,?_,H.mono (exp_le_exp.mpr ?_) ?_⟩
  · rw [hv']
    rw [hk] at hQ
    have h5 : c₀*n ≤ max c₀ 0 * n := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    have h6 : max c₀ 0 * n ≤ ρ'*((1-η)^2*n) := by
      have := mul_le_mul_of_nonneg_right hcμ (Nat.cast_nonneg (α := ℝ) n)
      linarith
    have h7 : ρ'*((1-η)^2*n) ≤ ρ'*A.card := mul_le_mul_of_nonneg_left hl hρ0.le
    linarith
  · rw [← mul_assoc,← mul_div_assoc,mul_one]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ hw _) (by norm_num)

end Initial
end Signal
end Erdos89.Rotation

namespace Erdos89

/-- **Assertion B of Price's Lean library at every ratio bound, with every proportion below
`9/10`**: the quantitative first box theorem `first_box_finite`, which has ratio `1/4` and
proportion `1/80`, for every ratio bound `θ`, with honest bookkeeping. -/
theorem first_box_all {δ θ c₀ : ℝ} (hd : 0 < δ) (hu : δ ≤ 0.01) (hc : c₀ < 9/10) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ θ →
      ∃ Q ⊆ P, c₀*n ≤ Q.card ∧ InBox Q (exp (δ*W n)) (100*W n^2) := by
  have hb : 1000 < 20/δ := (lt_div_iff₀ hd).mpr (by linarith)
  have hh := Rotation.Signal.Initial.toward_first_hon hb (θ := θ) hc
  rwa [show (20:ℝ)/(20/δ) = δ by field_simp] at hh

end Erdos89

#print axioms Erdos89.Rotation.Bounds.first_hon
#print axioms Erdos89.Progress.compress_hon
#print axioms Erdos89.Rotation.Signal.Initial.initial_box_hon
#print axioms Erdos89.first_box_all
