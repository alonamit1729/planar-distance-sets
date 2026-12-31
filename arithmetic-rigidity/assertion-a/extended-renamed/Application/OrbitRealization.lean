module

public import Application.ScaledOrbitAction
public import Application.RotationBlockMixed
import all Application.ScaledOrbitAction
import all Application.ConditionedFlag
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Realization of scaled orbit actions by point blocks

The same motion can be assigned to many comparison labels. The
identification works for every assignment and choice of points.
-/

public section
open Real
namespace PriceEntropy
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

/-- The prescribed operators arise from point blocks with multipliers in
the original embedding list, uniformly over every retained label assignment. -/
@[expose] def ChartRealization {I J K : Type} [RCLike K] {r : ℕ} (u : I → J → ℂ)
    (G : Finset J) (W Q : ℝ) (D : Fin r → J → BlockCol K →L[ℝ] BlockCol K) : Prop :=
  ∀ {Y γ : Type} (ψ : γ → J), (∀ j, ψ j ∈ G) → ∀ (i : Fin r) (p : Y → BlockCol K),
    ∃ b : PointBlock K Y γ W, b.point = p ∧
      (∀ j x, b.comparisonMap j x = D i (ψ j) x) ∧
      MultiplierChart (fun t j => u t (ψ j)) W Q b


private theorem reciprocal_realization {I J K : Type} [RCLike K] {r : ℕ}
    (u : I → J → ℂ) (G : Finset J) {W Q : ℝ} (hw : 10000 ≤ W)
    (v : Fin r → J → K) (e : K → ℂ) (he : Isometry e)
    (h : ∀ i, ∃ b c : I, ∀ j ∈ G,
      v i j ≠ 0 ∧ |log ‖v i j‖| ≤ 2071*W^3 + 1 ∧
      ‖u b j - e (v i j)‖ ≤ exp (-Q/2) ∧
      ‖u c j - e ((v i j)⁻¹)‖ ≤ exp (-Q/2)) :
    ChartRealization u G W Q (fun i j => reciprocalOperator (v i j)) := by
  intro Y γ ψ hψ i p
  obtain ⟨b,c,hbc⟩ := h i
  let z : γ → K := fun j => v i (ψ j)
  have hn (j) : z j ≠ 0 := (hbc _ (hψ j)).1
  have hm (j) : ‖z j‖ + ‖(z j)⁻¹‖ ≤ exp (W^4/2) := by
    apply Reciprocal.multiplier_bound (C := 2072) (hn j)
      (by linarith only [hw]) (by linarith only [hw])
    exact (hbc _ (hψ j)).2.1.trans
      (by linarith only [one_le_pow₀ (show 1 ≤ W by linarith only [hw]) (n := 3)])
  refine ⟨Reciprocal.block p z hn hm, rfl, ?_,
    .reciprocal b c e he p z hn hm (fun j => (hbc _ (hψ j)).2.2.1)
      (fun j => (hbc _ (hψ j)).2.2.2)⟩
  intro j x
  rw [Reciprocal.comparisonMap_block]
  rfl

private theorem reciprocal_label {F : Type*} [Field F] {m : ℕ}
    {k : OrbitClass} (hk : k ≠ .compact) (τ : F ≃+* F) (f : Fin m → F →+* ℂ)
    (σ : Fin (m*k.width) ↪ (F →+* ℂ))
    (hord : ∀ i j, σ (finProdFinEquiv (i,j)) =
      OrbitClass.entry star (fun g : F →+* ℂ => g.comp τ.toRingHom) (f i) k j)
    (i : Fin m) : ∃ l, σ l = (f i).comp τ.toRingHom := by
  cases k with
  | compact => exact False.elim (hk rfl)
  | real => exact ⟨_,hord i ⟨1,by decide⟩⟩
  | nearReal | separated => exact ⟨_,hord i ⟨2,by decide⟩⟩


private theorem compact_realization {I J : Type} {m : ℕ}
    (u : I → J → ℂ) (G : Finset J) {W Q : ℝ} (hw : 1 ≤ W)
    (v : Fin m → J → ℂ) (h : ∀ i, ∃ b, u b = v i)
    (hv : ∀ j ∈ G, ∀ i, |‖v i j‖ - 1| ≤ exp (-Q/2)) :
    ChartRealization u G W Q (fun i j => compactOperator (v i j)) := by
  intro Y γ ψ hψ i p
  obtain ⟨b,hb⟩ := h i
  refine ⟨PointBlock.compact p (fun j => u b (ψ j)) hw, rfl, ?_,
    .compact b p hw (fun j => by rw [hb]; exact hv _ (hψ j) i)⟩
  intro j x
  rw [hb]
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  change Complex.orthonormalBasisOneI.repr.symm
    ((PointBlock.compact p (fun j => v i (ψ j)) hw).comparisonMap j x) =
    Complex.orthonormalBasisOneI.repr.symm
      ((PointBlock.compact (fun _ : Unit => 0) (fun _ : Unit => v i (ψ j))
        (le_refl 1)).comparisonMap () x)
  simp only [PointBlock.compact, PointBlock.comparisonMap_rotation]

private theorem lookup_inverse {F : Type*} [Field F] {m : ℕ} {J : Type}
    {k : OrbitClass} (hk : k ≠ .compact) (τ : F ≃+* F) (f : Fin m → F →+* ℂ)
    (σ : Fin (m*k.width) ↪ (F →+* ℂ)) (a : J → F)
    (hfirst : ∀ i, ∃ l, σ l = f i)
    (hord : ∀ i j, σ (finProdFinEquiv (i,j)) =
      OrbitClass.entry star (fun g : F →+* ℂ => g.comp τ.toRingHom) (f i) k j)
    (ha : ∀ j, τ (a j) = (a j)⁻¹)
    (i : Fin m) : ∃ b c, ∀ j, σ b (a j) = f i (a j) ∧ σ c (a j) = (f i (a j))⁻¹ := by
  obtain ⟨b,hb⟩ := hfirst i
  obtain ⟨c,hc⟩ := reciprocal_label hk τ f σ hord i
  exact ⟨b,c,fun j => by rw [hb,hc,RingHom.comp_apply]; simp [ha]⟩


/-- Each outcome of the scaled orbit theorem comes with a realization
by point blocks at the original embeddings, including the two copies
of each nearly real orbit. -/
theorem ScaledOrbits.exists_realization {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Field F] {J : Type} {m : ℕ} {L : ℝ} {k : OrbitClass}
    {t : E →ₗ[ℝ] (Fin (m*k.width) → ℂ)} {f : Fin m → F →+* ℂ}
    {σ : Fin (m*k.width) ↪ (F →+* ℂ)} {a : J → F} {G G' : Finset J}
    (hs : ScaledOrbits t σ a G' L f k) (τ : F ≃+* F) :
    let W := log L
    let Q := L^(1/10000:ℝ)
    let u := fun i j => σ i (a j)
    let v := fun i j => f i (a j)
    0 ≤ L → 10000 ≤ W → m = ⌈W^2⌉₊ → G' ⊆ G →
    (∀ i, ∃ l, σ l = f i) →
    (∀ i j, σ (finProdFinEquiv (i,j)) =
      OrbitClass.entry star (fun g : F →+* ℂ => g.comp τ.toRingHom) (f i) k j) →
    (∀ j, τ (a j) = (a j)⁻¹) →
    (∀ j ∈ G, ∀ i, u i j ≠ 0 ∧ |log ‖u i j‖| ≤ 2071*W^3) →
    (k = .real → ∀ j i, (v i j).im = 0) →
    (k = .compact → ∀ j ∈ G', ∀ i, |‖v i j‖-1| ≤ exp (-Q)) →
    (k = .nearReal → ∀ j ∈ G', ∀ i, |(v i j).im| ≤ exp (-Q) ∧
      (v i j).re ≠ 0 ∧ |log ‖(v i j).re‖| ≤ 2071*W^3 + 1 ∧
      ‖(v i j)⁻¹ - (((v i j).re)⁻¹ : ℝ)‖ ≤ exp (-Q/2)) →
    ∃ (r : ℕ) (A T : ℝ), W^2 ≤ (r:ℝ) ∧ (r:ℝ) ≤ 10*W^2 ∧
      ((A = L^(3/10000:ℝ) ∧ T = L^(1/1000:ℝ)) ∨
       (A = W^3000 ∧ T = L^(1/20000:ℝ))) ∧
      ((∃ D : Fin r → J → BlockCol ℝ →L[ℝ] BlockCol ℝ,
        ScaledFlag t σ a G' L A T D ∧ ChartRealization u G' W Q D) ∨
       (∃ D : Fin r → J → BlockCol ℂ →L[ℝ] BlockCol ℂ,
        ScaledFlag t σ a G' L A T D ∧ ChartRealization u G' W Q D)) := by
  intro W Q u v hL hw hme hg hfirst hord ha hlog hreal hcp hnear
  have hw₁ : 1 ≤ W := by linarith only [hw]
  have hw₂ : 1 ≤ W^2 := one_le_pow₀ hw₁
  have hml : W^2 ≤ (m:ℝ) := by rw [hme]; exact Nat.le_ceil _
  have hmu : (m:ℝ) < W^2 + 1 := by rw [hme]; exact Nat.ceil_lt_add_one (sq_nonneg _)
  have hm : (m:ℝ) ≤ 10*W^2 := by linarith only [hmu,hw₂]
  have hQ : 0 ≤ Q := rpow_nonneg hL _
  have hδ : exp (-Q) ≤ exp (-Q/2) := exp_le_exp.mpr (by linarith only [hQ])
  have hz : 0 ≤ exp (-Q/2) := (exp_pos _).le
  have hv (j) (hj : j ∈ G') (i) :
      v i j ≠ 0 ∧ |log ‖v i j‖| ≤ 2071*W^3 := by
    obtain ⟨l,hl⟩ := hfirst i
    have h := hlog j (hg hj) l
    unfold u at h
    rw [hl] at h
    exact h
  have hpair (hk : k ≠ .compact) (i : Fin m) :
      ∃ b c, ∀ j, u b j = v i j ∧ u c j = (v i j)⁻¹ :=
    lookup_inverse hk τ f σ a hfirst hord ha i
  cases k with
  | real =>
    refine ⟨m,W^3000,L^(1/20000:ℝ),hml,hm,.inr ⟨rfl,rfl⟩,
      .inl ⟨fun i j => reciprocalOperator (v i j).re,hs,?_⟩⟩
    refine reciprocal_realization u G' hw (fun i j => (v i j).re) _
      Complex.isometry_ofReal ?_
    intro i
    obtain ⟨b,c,hbc⟩ := hpair (by decide) i
    refine ⟨b,c,fun j hj => ?_⟩
    have he : ((v i j).re : ℂ) = v i j :=
      Complex.ext rfl ((Complex.ofReal_im _).trans (hreal rfl j i).symm)
    obtain ⟨hne,hlog'⟩ := hv j hj i
    refine ⟨fun h => hne (he.symm.trans (by rw [h, Complex.ofReal_zero])), ?_, ?_, ?_⟩
    · rw [← Complex.norm_real, he]
      exact hlog'.trans (le_add_of_nonneg_right zero_le_one)
    · rw [(hbc j).1, he, sub_self, norm_zero]
      exact hz
    · rw [(hbc j).2, Complex.ofReal_inv, he, sub_self, norm_zero]
      exact hz
  | compact =>
    refine ⟨m,W^3000,L^(1/20000:ℝ),hml,hm,.inr ⟨rfl,rfl⟩,
      .inl ⟨fun i j => compactOperator (v i j),hs,?_⟩⟩
    refine compact_realization u G' hw₁ v ?_ (fun j hj i => (hcp rfl j hj i).trans hδ)
    intro i
    obtain ⟨b,hb⟩ := hfirst i
    exact ⟨b,funext fun j => by unfold u v; rw [hb]⟩
  | nearReal =>
    let d : Fin (m*2) → Fin m := fun i => ((finProdFinEquiv (m := m) (n := 2)).symm i).1
    refine ⟨m*2,W^3000,L^(1/20000:ℝ),by push_cast; linarith only [hml,hw₂],
      by push_cast; linarith only [hmu,hw₂],.inr ⟨rfl,rfl⟩,
      .inl ⟨fun i j => reciprocalOperator (v (d i) j).re,hs,?_⟩⟩
    refine reciprocal_realization u G' hw (fun i j => (v (d i) j).re) _
      Complex.isometry_ofReal ?_
    intro i
    obtain ⟨b,c,hbc⟩ := hpair (by decide) (d i)
    refine ⟨b,c,fun j hj => ?_⟩
    obtain ⟨hi,hne,hl,hr⟩ := hnear rfl j hj (d i)
    refine ⟨hne,hl,?_,?_⟩
    · rw [(hbc j).1, show v (d i) j - ((v (d i) j).re : ℂ) =
        ((v (d i) j).im : ℂ) * Complex.I from
        sub_eq_iff_eq_add'.mpr (v (d i) j).re_add_im.symm,
        norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact hi.trans hδ
    · rw [(hbc j).2]
      exact hr
  | separated =>
    refine ⟨m,L^(3/10000:ℝ),L^(1/1000:ℝ),hml,hm,.inl ⟨rfl,rfl⟩,
      .inr ⟨fun i j => reciprocalOperator (v i j),hs,?_⟩⟩
    refine reciprocal_realization u G' hw v id (fun _ _ => rfl) ?_
    intro i
    obtain ⟨b,c,hbc⟩ := hpair (by decide) i
    refine ⟨b,c,fun j hj => ?_⟩
    obtain ⟨hne,hlog'⟩ := hv j hj i
    refine ⟨hne,hlog'.trans (le_add_of_nonneg_right zero_le_one),?_,?_⟩
    · rw [(hbc j).1, id_eq, sub_self, norm_zero]
      exact hz
    · rw [(hbc j).2, id_eq, sub_self, norm_zero]
      exact hz

end PriceEntropy
