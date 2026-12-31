module

public import Reusable.InformationTheory.MixtureKL
public import Reusable.InformationTheory.FiniteMutualInfo

/-!
# Mutual information under finite input channels

Product kernels send the independent input reference to the product of
the output references. The joint input can have an arbitrary support.
Throughout, the underlying density integrals are real integrals.
-/

public section

open MeasureTheory Real Finset

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Finite mixture contraction when a reference weight can vanish
outside the support of the input. -/
theorem mixture_kl_of_support {ι : Type*} {s : Finset ι} {p q : ι → ℝ} {k : ι → Ω → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hac : ∀ i ∈ s, 0 < p i → 0 < q i)
    (hk : ∀ i ∈ s, ∀ x, 0 ≤ k i x) (hk₁ : ∀ i ∈ s, (∫ x, k i x ∂μ) = 1) :
    let P := mixtureDensity s p k
    let Q := mixtureDensity s q k
    Integrable (fun x => P x * log (P x / Q x)) μ ∧
      (∫ x, P x * log (P x / Q x) ∂μ) ≤ ∑ i ∈ s, p i * log (p i / q i) := by
  let t := s.filter fun i => 0 < q i
  have hs : t ⊆ s := filter_subset _ _
  have ht (i) (hi : i ∈ s) (hi' : i ∉ t) : p i = 0 ∧ q i = 0 := by
    have h : ¬ 0 < q i := fun he => hi' (mem_filter.mpr ⟨hi,he⟩)
    exact ⟨le_antisymm (not_lt.mp (mt (hac i hi) h)) (hp i hi),
      le_antisymm (not_lt.mp h) (hq i hi)⟩
  have ep : mixtureDensity t p k = mixtureDensity s p k := by
    funext x
    exact sum_subset hs (fun i hi hi' => by rw [(ht i hi hi').1, zero_mul])
  have eq : mixtureDensity t q k = mixtureDensity s q k := by
    funext x
    exact sum_subset hs (fun i hi hi' => by rw [(ht i hi hi').2, zero_mul])
  have he : (∑ i ∈ t, p i * log (p i / q i)) = ∑ i ∈ s, p i * log (p i / q i) :=
    sum_subset hs (fun i hi hi' => by rw [(ht i hi hi').1, zero_mul])
  have hl := (mixture_kl (s := t) (p := p) (q := q) (k := k)
    (fun i hi => hp i (hs hi)) (fun i hi => (mem_filter.mp hi).2)
    (fun i hi => hk i (hs hi)) (fun i hi => hk₁ i (hs hi))).2.2.2.2
  rw [ep,eq,he] at hl
  exact hl

private theorem sum_weighted_fibers {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (w : α → ℝ) (a : α → ι) (g : ι → ℝ) :
    (∑ j, (∑ i ∈ s with a i = j, w i) * g j) = ∑ i ∈ s, w i * g (a i) := by
  refine Eq.trans ?_ (s.sum_fiberwise a (fun i => w i * g (a i)))
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

/-- Relative entropy of the output of product kernels against the
independently mixed reference is bounded by the mutual information of
the original pair of labels. The weight of every label pair is the sum
over all input atoms with that pair, including repeated observations.
The inequality also holds for unnormalized weights with the same formula. -/
theorem mixture_kl_le_finsetMutualInfo {α ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {s : Finset α} {w : α → ℝ}
    (a : α → ι × κ) (k : ι → Ω → ℝ) (l : κ → Ω → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hk : ∀ i j x, 0 ≤ k i x * l j x)
    (hk₁ : ∀ i j, (∫ x, k i x * l j x ∂μ) = 1) :
    let P := fun x => ∑ i ∈ s, w i * (k (a i).1 x * l (a i).2 x)
    let B := fun x => ∑ i ∈ s, w i * k (a i).1 x
    let C := fun x => ∑ i ∈ s, w i * l (a i).2 x
    let p := fun y => ∑ i ∈ s with a i = y, w i
    Integrable (fun x => P x * log (P x / (B x * C x))) μ ∧
      (∫ x, P x * log (P x / (B x * C x)) ∂μ) ≤ finsetMutualInfo univ p := by
  intro P B C p
  let b := fun i => ∑ y with y.1 = i, p y
  let c := fun j => ∑ y with y.2 = j, p y
  let q := fun y : ι × κ => b y.1 * c y.2
  let g := fun (y : ι × κ) x => k y.1 x * l y.2 x
  have hp (y) : 0 ≤ p y := sum_nonneg fun i hi => hw i (mem_filter.mp hi).1
  have hq (y) : 0 ≤ q y := mul_nonneg (sum_nonneg fun i _ => hp i) (sum_nonneg fun i _ => hp i)
  have h (y : ι × κ) (hy : y ∈ univ) (hpos : 0 < p y) : 0 < q y :=
    mul_pos (hpos.trans_le (single_le_sum (fun i _ => hp i) (mem_filter.mpr ⟨hy,rfl⟩)))
      (hpos.trans_le (single_le_sum (fun i _ => hp i) (mem_filter.mpr ⟨hy,rfl⟩)))
  have he := mixture_kl_of_support (p := p) (q := q) (k := g) (s := univ)
    (fun y _ => hp y) (fun y _ => hq y) h (fun y _ => hk y.1 y.2)
    (fun y _ => hk₁ y.1 y.2)
  have ep : mixtureDensity univ p g = P :=
    funext fun x => sum_weighted_fibers s w a (fun y => g y x)
  have eq : mixtureDensity univ q g = fun x => B x * C x := by
    funext x
    have eb : (∑ i, b i * k i x) = B x :=
      (sum_weighted_fibers univ p Prod.fst (fun i => k i x)).trans
        (sum_weighted_fibers s w a (fun y => k y.1 x))
    have ec : (∑ j, c j * l j x) = C x :=
      (sum_weighted_fibers univ p Prod.snd (fun j => l j x)).trans
        (sum_weighted_fibers s w a (fun y => l y.2 x))
    rw [← eb,← ec,sum_mul_sum,mixtureDensity,Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      mul_mul_mul_comm (b i) (c j) (k i x) (l j x)
  dsimp only at he
  rw [ep,eq] at he
  exact he

end InformationTheory
