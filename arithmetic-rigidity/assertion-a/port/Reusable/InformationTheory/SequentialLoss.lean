module

public import Reusable.InformationTheory.SequentialProduct
import Reusable.InformationTheory.PosteriorExpectation
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Predictive losses on a finite sequence of independent channels

For a finite prior, the posterior expectation of a bounded loss of a label
and the observations through the current time agrees with the prior
expectation under the full product experiment. Labels may repeat.
-/

public section

open MeasureTheory Finset

namespace InformationTheory

variable {B : ℕ → Type*} [∀ n, MeasurableSpace (B n)]
  (ν : ∀ n, Measure (B n)) [∀ n, SigmaFinite (ν n)]

private theorem integral_loss_extension {n L : ℕ} (hn : n < L)
    (k : ∀ m, B m → ℝ) (h₁ : ∀ m < L, (∫ y, k m y ∂ν m) = 1)
    (F : ((∀ r : Fin n, B r.val) × B n) → ℝ) :
    let ρ m := Measure.pi fun r : Fin m => ν r.val
    let K m (x : ∀ r : Fin m, B r.val) := ∏ r : Fin m, k r.val (x r)
    (∫ z, (K n z.1 * k n z.2) * F z ∂(ρ n).prod (ν n)) =
      ∫ y, K L y * F (fun r : Fin n => y ⟨r.val, r.isLt.trans hn⟩, y ⟨n,hn⟩) ∂ρ L := by
  intro ρ K
  let G m (h : n < m) (y : ∀ r : Fin m, B r.val) :=
    K m y * F (fun r : Fin n => y ⟨r.val, r.isLt.trans h⟩, y ⟨n,h⟩)
  have ha m z : K (m+1) (appendObs B m z) = K m z.1 * k m z.2 := by
    have h : appendObs B m z = Fin.snoc (α := fun r => B r.val) z.1 z.2 := rfl
    rw [h]
    unfold K
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    rfl
  have hc m z (r : Fin m) : appendObs B m z r.castSucc = z.1 r :=
    Fin.snoc_castSucc (α := fun r => B r.val) z.2 z.1 r
  have H (m : ℕ) (h : n < m) (hm : m ≤ L) :
      (∫ z, (K n z.1 * k n z.2) * F z ∂(ρ n).prod (ν n)) =
        ∫ y, G m h y ∂ρ m := by
    induction m, h using Nat.le_induction with
    | base =>
      rw [← (append_measure ν n).integral_comp' (G (n+1) _)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change _ = K (n+1) (appendObs B n z) *
        F (fun r : Fin n => appendObs B n z r.castSucc, appendObs B n z (Fin.last n))
      have hl : appendObs B n z (Fin.last n) = z.2 :=
        Fin.snoc_last (α := fun r => B r.val) z.2 z.1
      simp only [ha, hc, hl]
    | succ m h ih =>
      have hm' : m < L := hm
      rw [ih hm'.le, ← (append_measure ν m).integral_comp' (G (m+1) _)]
      have he (z) : G (m+1) (Nat.le_succ_of_le h) (appendObs B m z) = G m h z.1 * k m z.2 := by
        change K (m+1) (appendObs B m z) *
          F (fun r : Fin n => appendObs B m z (Fin.mk r.val (r.isLt.trans h)).castSucc,
             appendObs B m z (Fin.mk n h).castSucc) = _
        simp only [ha, hc, G]
        exact mul_right_comm _ _ _
      simp only [he]
      rw [integral_prod_mul (G m h) (k m), h₁ m hm', mul_one]
  exact H L hn le_rfl


private theorem integrable_product_likelihood {m : ℕ} (k : ∀ r, B r → ℝ)
    (h₁ : ∀ r < m, (∫ y, k r y ∂ν r) = 1) :
    Integrable (fun x : ∀ r : Fin m, B r.val => ∏ r : Fin m, k r.val (x r))
      (Measure.pi fun r : Fin m => ν r.val) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_fintype_prod_eq_prod (fun r : Fin m => k r.val)]
  exact (prod_eq_one fun r _ => h₁ r.val r.isLt).trans_ne one_ne_zero

variable {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]

/-- A bounded measurable loss can use both a label and observations through
time `n`. Taking its predictive expectation, with posterior weights based on
the first `n` observations and the current likelihood summed over each label,
gives the prior-weighted integral on the entire history. Weights and channel
densities can vanish and the prior need not be normalized. -/
theorem integral_product_predictive_loss {L n : ℕ} (hn : n < L)
    (d : α → ℝ) (t : α → γ) (hd : ∀ b, 0 ≤ d b)
    (k : ∀ r, α → B r → ℝ)
    (hk : ∀ r < L, ∀ b y, 0 ≤ k r b y)
    (hm : ∀ r < L, ∀ b, Measurable (k r b))
    (h₁ : ∀ r < L, ∀ b, (∫ y, k r b y ∂ν r) = 1)
    (F : γ → ((∀ r : Fin n, B r.val) × B n) → ℝ)
    (hF : ∀ j, Measurable (F j)) (hC : ∀ j, ∃ C : ℝ, ∀ u, |F j u| ≤ C) :
    let ρ m := Measure.pi fun r : Fin m => ν r.val
    let K m b (x : ∀ r : Fin m, B r.val) := ∏ r : Fin m, k r.val b (x r)
    let p := mixturePosterior univ d (K n)
    let μ := (ρ n).withDensity (fun x => ENNReal.ofReal (mixtureDensity univ d (K n) x))
    let G b (y : ∀ r : Fin L, B r.val) :=
      K L b y * F (t b) (fun r : Fin n => y ⟨r.val, r.isLt.trans hn⟩, y ⟨n,hn⟩)
    (∀ b, Integrable (G b) (ρ L)) ∧
      (∫ x, (∫ y, ∑ j, (∑ b with t b = j, p x b * k n b y) * F j (x,y) ∂ν n) ∂μ) =
        ∑ b, d b * ∫ y, G b y ∂ρ L := by
  intro ρ K p μ G
  have hi m (h : m ≤ L) b : Integrable (K m b) (ρ m) :=
    integrable_product_likelihood ν (fun r => k r b) (fun r hr => h₁ r (hr.trans_le h) b)
  constructor
  · intro b
    let π (y : ∀ r : Fin L, B r.val) :=
      (fun r : Fin n => y ⟨r.val, r.isLt.trans hn⟩, y ⟨n,hn⟩)
    have hπ : Measurable π := by
      apply Measurable.prodMk
      · exact measurable_pi_iff.mpr fun r => measurable_pi_apply (Fin.mk r.val (r.isLt.trans hn))
      · exact measurable_pi_apply (Fin.mk n hn)
    obtain ⟨C,h⟩ := hC (t b)
    exact (hi L le_rfl b).mul_bdd ((hF (t b)).comp hπ).aestronglyMeasurable
      (c := C) (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using h (π y))
  let f b (x : ∀ r : Fin n, B r.val) (y : B n) := k n b y * F (t b) (x,y)
  let E b x := ∫ y, f b x y ∂ν n
  have hki b := Integrable.of_integral_ne_zero ((h₁ n hn b).trans_ne one_ne_zero)
  have hfi b x : Integrable (f b x) (ν n) := by
    obtain ⟨C,h⟩ := hC (t b)
    have hmeas : Measurable (fun y => F (t b) (x,y)) :=
      (hF (t b)).comp (measurable_const.prodMk measurable_id)
    exact (hki b).mul_bdd hmeas.aestronglyMeasurable (c := C)
      (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using h (x,y))
  have hf x :
      (∫ y, ∑ j, (∑ b with t b = j, p x b * k n b y) * F j (x,y) ∂ν n) =
        ∑ b, p x b * E b x := by
    have he y : (∑ j, (∑ b with t b = j, p x b * k n b y) * F j (x,y)) =
        ∑ b, p x b * f b x y := by
      rw [← sum_fiberwise univ t (fun b => p x b * f b x y)]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun b hb => ?_
      simp only [mul_assoc, f, (mem_filter.mp hb).2]
    simp_rw [he]
    rw [integral_finsetSum _ (fun b _ => (hfi b x).const_mul (p x b))]
    simp only [integral_const_mul, E]
  let T b (z : (∀ r : Fin n, B r.val) × B n) := (K n b z.1 * k n b z.2) * F (t b) z
  have hiT b : Integrable (T b) ((ρ n).prod (ν n)) := by
    obtain ⟨C,h⟩ := hC (t b)
    exact ((hi n hn.le b).mul_prod (hki b)).mul_bdd (hF (t b)).aestronglyMeasurable (c := C)
      (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using h z)
  have hT b x : (∫ y, T b (x,y) ∂ν n) = K n b x * E b x := by
    simp only [T, mul_assoc, integral_const_mul, E, f]
  have hiE b : Integrable (fun x => K n b x * E b x) (ρ n) := by
    simpa only [hT] using (hiT b).integral_prod_left
  have hK b x : 0 ≤ K n b x := prod_nonneg fun r _ => hk r.val (r.isLt.trans hn) b (x r)
  have hKm b : Measurable (K n b) := measurable_fun_prod univ fun r _ =>
    (hm r.val (r.isLt.trans hn) b).comp (measurable_pi_apply r)
  simp_rw [hf]
  apply (integral_mixturePosterior (s := univ) (p := d) (k := K n) (L := E)
    (fun b _ => hd b) (fun b _ => hK b) (fun b _ => hKm b) (fun b _ => hiE b)).2.trans
  refine sum_congr rfl fun b _ => congrArg (d b * ·) ?_
  have he := integral_loss_extension ν hn (fun r => k r b) (fun r hr => h₁ r hr b) (F (t b))
  change (∫ z, T b z ∂(ρ n).prod (ν n)) = ∫ y, G b y ∂ρ L at he
  rw [integral_prod _ (hiT b)] at he
  simpa only [hT] using he

end InformationTheory
