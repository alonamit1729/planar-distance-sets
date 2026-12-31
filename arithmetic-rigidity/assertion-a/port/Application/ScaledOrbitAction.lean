module

public import Application.ScaledFlag
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The orbit-to-action implication with the exponents of §8.3

The witness requirements and the larger-family bounds on the multipliers
are exactly those available on the first real chart. All changes and
the threshold are simultaneous in the motion index.
-/

public section
open Real Filter PiLp
namespace PriceEntropy
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

/-- Continuous version of the reference action on one reciprocal block. -/
noncomputable def reciprocalOperator {k : Type} [RCLike k] (z : k) :
    BlockCol k →L[ℝ] BlockCol k := (Reciprocal.action z).toContinuousLinearMap

/-- The four possible outputs. The two blocks of a nearly real orbit
receive the same real multiplier, in consecutive positions. -/
@[expose] def ScaledOrbits {E F κ J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Field F] {m : ℕ} (t : E →ₗ[ℝ] (κ → ℂ)) (σ : κ ↪ (F →+* ℂ))
    (a : J → F) (G' : Finset J) (L : ℝ) (f : Fin m → F →+* ℂ) (k : OrbitClass) : Prop :=
  let W := log L
  let A := W^3000
  let T := L^(1/20000:ℝ)
  let u := fun i j => f i (a j)
  match k with
  | .real => ScaledFlag t σ a G' L A T (fun i j => reciprocalOperator (u i j).re)
  | .compact => ScaledFlag t σ a G' L A T (fun i j => compactOperator (u i j))
  | .nearReal => ScaledFlag t σ a G' L A T (m := m*2)
      (fun i j => reciprocalOperator (u ((finProdFinEquiv (m := m) (n := 2)).symm i).1 j).re)
  | .separated => ScaledFlag t σ a G' L (L^(3/10000:ℝ)) (L^(1/1000:ℝ))
      (fun i j => reciprocalOperator (u i j))

private theorem eventually_orbit_costs :
    ∀ᶠ L : ℝ in atTop, let W := log L
      let Q := L^(1/10000:ℝ)
      10000 ≤ W ∧ W^500 ≤ Q ∧
      exp (21*W^500) * exp (2*W^400) ≤ exp (W^3000/4) ∧
      exp (W^510) * exp (2*W^400) ≤ exp (W^3000/4) ∧
      exp (21*Q) * exp (2*W^400) ≤ exp (L^(3/10000:ℝ)/4) := by
  have ho := isLittleO_log_rpow_rpow_atTop ((500:ℕ):ℝ) (by norm_num : (0:ℝ)<1/10000)
  filter_upwards [eventually_ge_atTop (1:ℝ),ho.bound zero_lt_one,
    tendsto_log_atTop.eventually (eventually_ge_atTop (10000:ℝ))] with L hl ho hw
  intro W Q
  change 10000 ≤ W at hw
  have h1 : 1 ≤ W := by linarith only [hw]
  have h0 := zero_le_one.trans h1
  have hp := zero_lt_one.trans_le hl
  rw [rpow_natCast,norm_of_nonneg (pow_nonneg h0 _), one_mul,
    norm_of_nonneg (rpow_nonneg hp.le _)] at ho
  change W^500 ≤ Q at ho
  have h4 := pow_le_pow_right₀ h1 (show 400 ≤ 500 from by decide)
  have h5 := pow_le_pow_right₀ h1 (show 500 ≤ 510 from by decide)
  have hh : 10000*W^510 ≤ W^3000 := by
    apply (mul_le_mul_of_nonneg_right hw (pow_nonneg h0 _)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ h1 (by decide)
  refine ⟨hw,ho,?_,?_,?_⟩ <;> rw [← exp_add,exp_le_exp]
  · linarith only [hh,h4,h5,pow_nonneg h0 500]
  · linarith only [hh,h4,h5,pow_nonneg h0 500]
  · have hq : 10000 ≤ Q :=
      le_trans (hw.trans (le_self_pow₀ h1 (by decide : 500 ≠ 0))) ho
    have hq₀ : 0 ≤ Q := by linarith only [hq]
    have hq₂ : 10000 * Q ≤ L^(3/10000:ℝ) := by
      apply (mul_le_mul_of_nonneg_right hq hq₀).trans
      unfold Q
      rw [← rpow_add hp]
      exact rpow_le_rpow_of_exponent_le hl (by norm_num)
    linarith only [hq₂,ho,h4,hq₀]

/-- From the orthogonal flag and the actual scalar witnesses to (8.2).
No operator on any scaled space, estimate for a spectral projection,
or norm bound on the initial diagonalization is an input. -/
theorem eventually_scaled_orbits :
    ∀ᶠ L : ℝ in atTop, ∀ {E F κ J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [Field F] {m : ℕ}
      (k : OrbitClass) (t : E →ₗ[ℝ] (κ → ℂ)) (τ : F ≃+* F)
      (f : Fin m → F →+* ℂ) (σ : κ ↪ (F →+* ℂ))
      (a : J → F) (G G' : Finset J),
      let W := log L
      let Q := L^(1/10000:ℝ)
      let u := fun i j => f i (a j)
      m = ⌈W^2⌉₊ → G' ⊆ G →
      (match k with
       | .real => OrthogonalBlocks t τ f σ (fun z => (z.re,(z⁻¹).re))
       | .compact => OrthogonalBlocks t τ f σ id
       | .nearReal | .separated => OrthogonalBlocks t τ f σ (fun z => (z,z⁻¹))) →
      (∀ j, τ (a j) = (a j)⁻¹) →
      (∀ j ∈ G, ∃ N : E →L[ℝ] E, ‖N‖ ≤ exp (2*W^400) ∧
        ∀ x l, t (N x) l = σ l (a j) * t x l) →
      (∀ j ∈ G, ∀ i, u i j ≠ 0 ∧ |log ‖u i j‖| ≤ 2071*W^3) →
      (∃ j ∈ G', ∀ i, exp (-W^500) ≤ ‖(u i j)^2 - 1‖) →
      (k = .real → ∀ j i, (u i j).im = 0) →
      (k = .compact → ∀ j ∈ G', ∀ i, |‖u i j‖-1| ≤ exp (-Q)) →
      (k = .nearReal → ∀ j ∈ G', ∀ i, |(u i j).im| ≤ exp (-Q) ∧
        (u i j).re ≠ 0 ∧ |log ‖(u i j).re‖| ≤ 2071*W^3 + 1 ∧
        ‖(u i j)⁻¹ - (((u i j).re)⁻¹ : ℝ)‖ ≤ exp (-Q/2)) →
      (∃ j ∈ G', ∀ i,
        (k = .compact → exp (-(2*W^500)) < |(u i j).im|) ∧
        (k = .nearReal → exp (-(2*W^500)) < |‖u i j‖-1|)) →
      (k = .separated → ∀ i,
        (∃ j ∈ G, exp (-Q) < |‖u i j‖-1|) ∧
        (∃ j ∈ G, exp (-Q) < |(u i j).im| ∧ exp (-(2*Q)) ≤ |((u i j)⁻¹).im|)) →
      ScaledOrbits t σ a G' L f k := by
  filter_upwards [eventually_scale_conditioned,
    eventually_scale_refined,eventually_orbit_costs] with L hR hT hcost
  intro E F κ J _ _ _ _ m k t τ f σ a G G' W Q u hme hg hb ht hm hl hwit hr hc hn hgap hs
  obtain ⟨hw,hq,hcostR,hcostC,hcostS⟩ := hcost
  change 10000 ≤ W at hw
  change W^500 ≤ Q at hq
  have h₁ : 1 ≤ W := by linarith only [hw]
  have hQ := (pow_nonneg (zero_le_one.trans h₁) 500).trans hq
  have hW₂ : 1 ≤ W^2 := one_le_pow₀ h₁
  have hW₃ : 1 ≤ W^3 := one_le_pow₀ h₁
  have hml : W^2 ≤ (m:ℝ) := hme ▸ Nat.le_ceil _
  have hmu : (m:ℝ) < W^2 + 1 := by rw [hme]; exact Nat.ceil_lt_add_one (sq_nonneg _)
  have hmin := hW₂.trans hml
  have hmax : (m:ℝ) ≤ 10*W^2 := by linarith only [hmu,hW₂]
  have hh : 2071*W^3 + 1 ≤ 3000*W^3 := by linarith only [hW₃]
  have hδ : (0:ℝ) ≤ exp (-Q/2) := (exp_pos _).le
  obtain ⟨j,hj,hgap⟩ := hgap
  cases k with
  | real =>
    obtain ⟨l,hl',hwit⟩ := hwit
    have h := OrthogonalBlocks.condition_real hb ht hm hw (hr rfl) hl
      ⟨l,hg hl',hwit⟩ G'
    refine hR (W^3000) (L^(1/20000:ℝ)) 0 (exp (21*W^500))
      (fun i k => reciprocalOperator (u i k).re) hmin hmax le_rfl
      (.inr ⟨rfl,rfl,hδ⟩) (exp_pos _).le hcostR ?_ ?_
    · intro k hk i v
      have he : ((u i k).re : ℂ) = u i k :=
        Complex.ext rfl ((Complex.ofReal_im _).trans (hr rfl k i).symm)
      have hne : (u i k).re ≠ 0 := fun h =>
        (hl k (hg hk) i).1 (he.symm.trans (by rw [h,Complex.ofReal_zero]))
      refine Reciprocal.norm_action_bounds hne ?_ v
      rw [← Complex.norm_real, he]
      exact (hl k (hg hk) i).2.trans (by linarith only [hh] : 2071*W^3 ≤ 3000*W^3)
    · obtain ⟨A,U,S,hS,ha⟩ := h
      refine ⟨A,U,S,hS,?_⟩
      intro k hk N hN
      obtain ⟨B,ht',ha',he⟩ := ha k hk N hN
      refine ⟨B,ht',ha',?_⟩
      intro i x
      rw [he i x]
      exact (by simp [reciprocalOperator,u])
  | compact =>
    have h := OrthogonalBlocks.condition_compact hb ht hm hw
      ⟨j,hg hj,fun i => (hgap i).1 rfl⟩
      (fun k hk i => ⟨(hl k (hg hk) i).1,hc rfl k hk i⟩)
    refine hR (W^3000) (L^(1/20000:ℝ)) (exp (-Q)) (exp (W^510))
      (fun i k => compactOperator (u i k)) hmin hmax (exp_pos _).le
      (.inr ⟨rfl,rfl,exp_le_exp.mpr (by change -Q ≤ -Q/2; linarith)⟩)
      (exp_pos _).le hcostC ?_ h
    intro k _ i v
    rw [norm_compactOperator]
    exact ⟨le_mul_of_one_le_left (norm_nonneg _) (one_le_exp (by
      change 0 ≤ 3000*W^3; linarith only [hW₃])),le_mul_of_one_le_left
      (norm_nonneg _) (one_le_exp (by change 0 ≤ 3000*W^3; linarith only [hW₃]))⟩
  | nearReal =>
    have h := OrthogonalBlocks.condition_near_real hb ht hm hw hQ hl
      ⟨j,hg hj,fun i => (hgap i).2 rfl⟩
      (fun k hk i => ⟨(hn rfl k hk i).1,(hn rfl k hk i).2.2.2⟩)
    refine hT (W^3000) (L^(1/20000:ℝ)) (exp (-Q/2)) (exp (21*W^500))
      (fun i k => reciprocalOperator (u i k).re)
      (by push_cast; linarith only [hmin]) (by push_cast; linarith only [hmu,hW₂])
      hδ (.inr ⟨rfl,rfl,le_rfl⟩) (exp_pos _).le hcostR ?_ h
    intro k hk i v
    obtain ⟨_,hneq,hlog,_⟩ := hn rfl k hk i
    exact Reciprocal.norm_action_bounds hneq (hlog.trans hh) v
  | separated =>
    have h := OrthogonalBlocks.condition_separated hb ht hm hw hq hl (hs rfl) G'
    refine hR (L^(3/10000:ℝ)) (L^(1/1000:ℝ)) 0 (exp (21*Q))
      (fun i k => reciprocalOperator (u i k)) hmin hmax le_rfl
      (.inl ⟨rfl,rfl,rfl⟩) (exp_pos _).le hcostS ?_ ?_
    · intro k hk i v
      obtain ⟨hne,hlog⟩ := hl k (hg hk) i
      exact Reciprocal.norm_action_bounds hne
        (hlog.trans (by linarith only [hh] : 2071*W^3 ≤ 3000*W^3)) v
    · obtain ⟨A,U,S,hS,ha⟩ := h
      refine ⟨A,U,S,hS,?_⟩
      intro k hk N hN
      obtain ⟨B,ht',ha',he⟩ := ha k hk N hN
      refine ⟨B,ht',ha',?_⟩
      intro i x
      rw [he i x]
      exact (by simp [reciprocalOperator,u])

end PriceEntropy
