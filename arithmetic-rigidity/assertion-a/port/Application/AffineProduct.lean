module

public import Application.AffineBlocks
public import Application.ProductTest
public import Reusable.Analysis.OrthogonalSum
public import Reusable.MeasureTheory.VolumePiLp

/-!
# Affine entropy with transformed block tests, Price (4.10)

The ambient block decomposition is fixed. Each block's tangent coordinates
may depend on the motion. The tests and their linear changes depend on the
first output but are common to all motions. Neither a Gaussian entropy bound
nor a comparison involving perturbed channel densities is an input.
-/

public section

open MeasureTheory Real Finset

namespace PriceEntropy

variable {X Y G I ι κ Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [Fintype Y] [DecidableEq Y] [Fintype G] [DecidableEq G] [Fintype I]
  [DecidableEq κ] [Fintype Λ] [DecidableEq Λ]
  {E F : I → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
  {Q J n C A V : ℝ} {M : G → Finset Y} {tr : Finset G}
  {s : Finset ι} {P : ι → ℝ} {g : ι → G} {z : ι → Y × Y} {S : Finset Y}
  {Z : Y → X} {cells : Finset κ} {group : κ → Λ} {fine : ι → κ}

/-- Finite lower bound (4.10) for transformed block tests. D is the paired
ambient dimension, so hN equals half the ambient Gaussian entropy. The
left side in this display is the expected block log normalizer minus the
conditional first entropy, plus hN and half the unconditional first entropy.
The sign convention puts all errors on the right. -/
theorem MiddleGeometry.affine_product
    (h : MiddleGeometry M tr n (exp (log (2 * n) ^ (3 / 20 : ℝ))) C)
    (hk : (8 * C) ^ 2 ≤ exp (log (2 * n) ^ (3 / 20 : ℝ)))
    (hQ : 4096 ≤ Q) (hV : Q ^ 30 ≤ V) (hVL : V ≤ log (2 * n) ^ (2 / 25 : ℝ))
    (hJ : Q ^ 12 ≤ J) (hd : (Module.finrank ℝ X : ℝ) ≤ 80 * Q ^ 2)
    (hr : (Fintype.card I : ℝ) ≤ 10 * Q ^ 2)
    (hp : ∀ i ∈ s, 0 < P i) (hp₁ : ∑ i ∈ s, P i = 1)
    (hsq : ∑ i ∈ s, P i ^ 2 ≤ exp A / (n ^ 3 * log (2 * n)))
    (hz : ∀ i ∈ s, z i ∈ (M (g i) ∩ S) ×ˢ (M (g i) ∩ S))
    (hi : ∀ i ∈ s, ∀ j ∈ s, g i = g j → z i = z j → i = j)
    (β : X ≃ₗᵢ[ℝ] PiLp 2 E)
    (split : G → ∀ i, E i ≃ₗᵢ[ℝ] WithLp 2 (F i × F i))
    (e : G → X ≃ₗᵢ[ℝ] WithLp 2 (PiLp 2 F × PiLp 2 F)) (b : G → PiLp 2 F)
    (hZ : ∀ a ∈ S, ‖Z a‖ ≤ 2 * exp V)
    (hg : ∀ j, ∀ a ∈ M j ∩ S, (e j (Z a)).snd = b j)
    (grid : NestedGrid X cells group Q J)
    (hf : ∀ i ∈ s, fine i ∈ cells)
    (hcell : ∀ i ∈ s, Z (z i).1 ∈ grid.region (fine i))
    (hm : ∀ j, 0 < ∑ a ∈ cells with group a = j, ∑ i ∈ s with fine i = a, P i)
    (rep : Λ → X ≃ₗᵢ[ℝ] WithLp 2 (PiLp 2 F × PiLp 2 F))
    (hrep : ∀ i ∈ s, ‖(e (g i)).firstSubspace.starProjection -
      (rep (group (fine i))).firstSubspace.starProjection‖ ≤ exp (Q ^ 8) * exp (-J) / 2)
    (hcomp : ∀ j, ‖(e j).firstSubspace.starProjection -
      (β.trans (LinearIsometryEquiv.sumSplittings (split j))).firstSubspace.starProjection‖ ≤
        exp (-3 * J))
    (w : ∀ i, X → E i → ℝ) (B : ∀ i, X → E i ≃L[ℝ] E i)
    (hdet : ∀ i y, |LinearMap.det (B i y).toLinearEquiv.toLinearMap| = 1)
    (hfor : ∀ i y, ‖(B i y).toContinuousLinearMap‖ ≤ exp (11 * Q^6))
    (hinv : ∀ i y, ‖(B i y).symm.toContinuousLinearMap‖ ≤ exp (11 * Q^6))
    (hmeas : Measurable (fun u : X × X => ∏ i, w i u.1 (B i u.1 (β u.2 i))))
    (hw : ∀ i y v, 0 ≤ w i y v) (hu : ∀ i y v, w i y v ≤ exp Q)
    (hs : ∀ i y v, w i y v ≠ 0 → ‖v‖ ≤ exp Q)
    (hl : ∀ i y v v', |w i y v - w i y v'| ≤ exp Q * ‖v-v'‖)
    (h₁ : ∀ i y, (∫ v, w i y v ^ (4 / 3 : ℝ)) = 1) :
    let σ := exp (J / 8)
    let D := Module.finrank ℝ X
    let hN := (D : ℝ) / 4 * (log (2 * π) + 2 * log σ + 1)
    let Δ := NestedGrid.deficit D J cells group s P fine
    let m := fun j => ∑ i ∈ s with g i = j, P i
    let law := fun j a => (∑ i ∈ s with g i = j ∧ z i = a, P i) / m j
    let y := fun j => firstOutput (M j ∩ S) (law j) σ Z
    let Y₀ := fun x => ∑ i ∈ s, P i * gaussianDifference σ (x, Z (z i).1)
    let c := fun j x i => ∫ v, (∫ t, w i x (B i x
      ((split j i).symm (WithLp.toLp 2 (t,v))))) ^ 2
    let score := fun j x => y j x * (log (y j x) + ∑ i, log (c j x i))
    Integrable (fun x => Y₀ x * log (Y₀ x)) volume ∧
    (∀ j, 0 < m j → Integrable (score j) volume) ∧
    (∑ j, m j * ∫ x, score j x) + hN - (∫ x, Y₀ x * log (Y₀ x)) / 2 ≤
      2 * A + 5 * log C + 3 * log V + 35 + Δ / 2 := by
  let W := fun u : X × X => ∏ i, w i u.1 (B i u.1 (β u.2 i))
  have hβ : MeasurePreserving (fun x => (β x).ofLp) volume volume :=
    (PiLp.volume_preserving_ofLp_pi E).comp β.measurePreserving
  have hemb : MeasurableEmbedding (fun x => (β x).ofLp) :=
    (MeasurableEquiv.toLp 2 (∀ i, E i)).symm.measurableEmbedding.comp
      β.toMeasurableEquiv.measurableEmbedding
  have hctr (x x' : X) (i : I) : ‖β x i - β x' i‖ ≤ ‖x-x'‖ := by
    simpa only [map_sub, PiLp.sub_apply] using
      (PiLp.norm_apply_le (β (x-x')) i).trans_eq (β.norm_map (x-x'))
  have hnorm (x : X) : ‖x‖ ≤ ∑ i, ‖β x i‖ := by
    classical
    have hsum : ∑ i, PiLp.single 2 i (β x i) = β x := by ext j; simp
    simpa only [hsum, β.norm_map, PiLp.norm_single] using
      norm_sum_le Finset.univ (fun i => PiLp.single 2 i (β x i))
  have hW : GraphTest W Q :=
    GraphTest.of_transformed_product hQ hr _ hβ hemb hctr hnorm w B hdet hfor hinv
      hmeas (fun _ _ => rfl) hw hu hs hl h₁
  let f := fun j => β.trans (LinearIsometryEquiv.sumSplittings (split j))
  let blocks : ∀ j, BlockFactors F W (f j) := fun j => {
    tangent := WithLp.ofLp
    normal := WithLp.ofLp
    tan_vol := PiLp.volume_preserving_ofLp_pi F
    nor_vol := PiLp.volume_preserving_ofLp_pi F
    tan_emb := (MeasurableEquiv.toLp 2 (∀ i, F i)).symm.measurableEmbedding
    nor_emb := (MeasurableEquiv.toLp 2 (∀ i, F i)).symm.measurableEmbedding
    weight := fun y i t v => w i y (B i y ((split j i).symm (WithLp.toLp 2 (t,v))))
    split := by
      intro y t v
      let a := (LinearIsometryEquiv.sumSplittings (split j)).symm (WithLp.toLp 2 (t,v))
      change (∏ i, w i y (B i y (β (β.symm a) i))) = _
      rw [β.apply_symm_apply]
      rfl
  }
  exact h.affine_blocks hk hQ hV hVL hJ hd hp hp₁ hsq hz hi e f b hZ hg hW grid hf hcell hm
    rep hrep hcomp blocks

end PriceEntropy
