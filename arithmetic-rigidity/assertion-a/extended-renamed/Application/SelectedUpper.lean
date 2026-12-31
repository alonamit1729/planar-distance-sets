module

public import Application.AffineCoordinates
public import Application.MatchedScore
public import Application.PackedTest
import Mathlib.Tactic.Linarith

/-!
# Testing the geometric entropy bound with the selected Gaussian scores

The comparison sees a single test depending on the noisy observation.
Each of its factors reads its own prefix. The proof identifies its log
normalizers and all of the weighted likelihood terms in the two bounds.
-/

public section

open MeasureTheory Real Finset InformationTheory WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3800000

variable {α γ Y κ Λ : Type} [Fintype α] [Fintype γ] [DecidableEq γ]
  [Fintype Y] [DecidableEq Y] [DecidableEq κ] [Fintype Λ] [DecidableEq Λ]
  {K : ℕ → Type} [∀ n, RCLike (K n)]
  {L : ℕ} {Q J V C₀ n C A : ℝ} {d : α → ℝ} {t : α → γ}
  {z : α → (Y × Y) × (Y × Y)} {M : γ → Finset (Y × Y)} {tr : Finset γ}
  {S : Finset (Y × Y)} {cells : Finset κ} {group : κ → Λ} {fine : α → κ}

/-- The affine estimate in the exact coordinates of the Gaussian sum.
Each finite menu is common to all labels. The measurable selection may
depend on the observed past and current noisy block. -/
theorem AffineCoordinates.predictive_upper
    (P : AffineCoordinates K L Q J V C₀ d t z M S cells group fine)
    (h : MiddleGeometry M tr n (exp (log (2 * n) ^ (3 / 20 : ℝ))) C)
    (hk : (8 * C) ^ 2 ≤ exp (log (2 * n) ^ (3 / 20 : ℝ)))
    (hQ : 4096 ≤ Q) (hV : Q ^ 30 ≤ V) (hVL : V ≤ log (2 * n) ^ (2 / 25 : ℝ))
    (hJ : Q ^ 12 ≤ J) (hr : (L : ℝ) ≤ 10 * Q ^ 2)
    (ht : Function.Surjective t) (hp : ∀ i, 0 < d i) (hp₁ : ∑ i, d i = 1)
    (hsq : ∑ i, d i ^ 2 ≤ exp A / (n ^ 3 * log (2 * n)))
    (hz : ∀ i, z i ∈ (M (t i) ∩ S) ×ˢ (M (t i) ∩ S))
    (hi : ∀ i j, t i = t j → z i = z j → i = j)
    {m : ℕ → ℕ} (w : ∀ i, Fin (m i) → BlockPair (K i) → ℝ)
    (B : ∀ i, Fin (m i) → Matrix (Fin 2) (Fin 2) (K i))
    (hw : ∀ i k, PackedTest Q (w i k) ∧ (B i k).det = 1 ∧
      ‖(B i k).toEuclideanLin.toContinuousLinearMap‖ ≤ exp (10 * Q ^ 6))
    (g : ∀ i, Past K i × BlockPair (K i) → Fin (m i))
    (hg : ∀ i, Measurable (g i) ∧ Measurable
      (fun x : (Past K i × BlockPair (K i)) × BlockPair (K i) =>
        w i (g i x.1) (leftColumns (B i (g i x.1)) x.2))) :
    let σ := exp (J / 8)
    let h i a (x : Past K i) := gaussianDifference σ (x, packBlocks K i (fun r => P.loc r.val a))
    let μ i := volume.withDensity (fun x => ENNReal.ofReal (mixtureDensity univ d (h i) x))
    let p i := mixturePosterior univ d (h i)
    let score i x := ∫ y, ∑ j, (∑ b with t b = j, p i x b * gaussianColumns σ (P.loc i b) y) *
      log (sliceC (P.u i j) (w i (g i (x,y)) ∘ leftColumns (B i (g i (x,y)))))
    let H i := (Module.finrank ℝ (BlockCol (K i)) : ℝ) / 2 * (log (2 * π) + 2 * log σ + 1)
    let Δ := NestedGrid.deficit (Module.finrank ℝ (Past K L)) J cells group univ d fine
    (∑ j, prefixScore (univ.filter fun b => t b = j) d (h L)) +
      (∑ i ∈ range L, ∫ x, score i x ∂μ i) + (∑ i ∈ range L, H i) - prefixScore univ d (h L) / 2 ≤
      2 * A + 5 * log C + 3 * log V + 35 + Δ / 2 := by
  intro σ h' μ p score H Δ
  let r (i : Fin L) (x : Past K L) := g i.val (readBlock K i x)
  let W (i : Fin L) (x : Past K L) (v : WithLp 2 (BlockPair (K i.val))) :=
    w i.val (r i x) v.ofLp
  let R (i : Fin L) (x : Past K L) := columnChange (hw i.val (r i x)).2.1
  let E (i : Fin L) := WithLp 2 (BlockPair (K i.val))
  let U (i : Fin L) := BlockCol (K i.val)
  let β := LinearIsometryEquiv.refl ℝ (Past K L)
  let split (j : γ) (i : Fin L) := sliceSplit (P.unit i.val j)
  have hq : exp (10 * Q ^ 6) ≤ exp (11 * Q ^ 6) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hd : (Module.finrank ℝ (Past K L) : ℝ) ≤ 80 * Q ^ 2 :=
    (past_dimension_le K L).trans (by linarith only [hr])
  have hm : Measurable (fun x : Past K L × Past K L => ∏ i, W i x.1 (R i x.1 (β x.2 i))) := by
    refine Finset.measurable_fun_prod _ fun i _ => ?_
    have hv : Measurable (fun x : Past K L => (x i).ofLp) :=
      (MeasurableEquiv.toLp 2 _).symm.measurable.comp (PiLp.continuous_apply 2 E i).measurable
    exact (hg i.val).2.comp (((measurable_readBlock K i).comp measurable_fst).prodMk
      (hv.comp measurable_snd))
  have h₁ (i : Fin L) (x : Past K L) : (∫ v, W i x v ^ (4 / 3 : ℝ)) = 1 :=
    (integral_packedColumns (fun v => w i.val (r i x) v ^ (4 / 3 : ℝ))).trans
      (hw i.val (r i x)).1.1.mass
  have upper := h.affine_product (I := Fin L) (E := E) (F := U)
    (s := univ) (g := t) (P := d) (z := z) (S := S) (Z := P.Z) (fine := fine)
    hk hQ hV hVL hJ hd (by simpa using hr)
    (fun i _ => hp i) hp₁ hsq (fun i _ => hz i) (fun i _ j _ => hi i j)
    β split P.e P.b P.bounded P.on_plane P.grid (fun i _ => P.used i)
    (fun i _ => P.contains i) P.occupied P.rep (fun i _ => P.rounding i) P.comparison W R
    (fun i x => abs_det_columnChange (hw i.val (r i x)).2.1)
    (fun i x => (norm_columnChange_le (hw i.val (r i x)).2.1).trans
      ((hw i.val (r i x)).2.2.trans hq))
    (fun i x => (norm_columnChange_symm_le (hw i.val (r i x)).2.1).trans
      ((hw i.val (r i x)).2.2.trans hq))
    hm (fun i x v => (hw i.val (r i x)).1.1.nonneg v.ofLp)
    (fun i x => (hw i.val (r i x)).1.2.1)
    (fun i x => (hw i.val (r i x)).1.2.2.1)
    (fun i x => (hw i.val (r i x)).1.2.2.2) h₁
  let c (i : ℕ) (j : γ) (k : Fin (m i)) := log (sliceC (P.u i j) (w i k ∘ leftColumns (B i k)))
  let F (i : ℕ) (j : γ) := c i j ∘ g i
  have hf (i j) : Measurable (F i j) := (measurable_of_finite _).comp (hg i).1
  have hb (i j) : ∃ C : ℝ, ∀ x, |F i j x| ≤ C := by
    obtain ⟨b,hb⟩ := Finite.bddAbove_range fun k => |c i j k|
    exact ⟨b, fun x => hb ⟨g i x,rfl⟩⟩
  have he := gaussian_predictive_eq_terminal d t z (fun j => M j ∩ S) P.Z P.loc F
    ht hp hp₁ hz P.center (exp_pos (J/8)) hf hb
  exact he.le.trans upper.2.2

end PriceEntropy
