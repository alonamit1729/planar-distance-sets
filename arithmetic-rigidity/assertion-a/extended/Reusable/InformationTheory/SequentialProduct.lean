module

public import Reusable.InformationTheory.MixturePosterior
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Sequential product channels on two observables

The joint forecasts condition on the full history, while each reference
forecast uses only the likelihoods of the corresponding observable.
The paired input is an arbitrary finite law, allowing repeated labels.
-/

public section

open MeasureTheory Finset Real

namespace InformationTheory

variable {α ι κ Ω Ψ : Type*} [Fintype α]

private theorem mixture_diag [DecidableEq α] (w : α → ℝ)
    (k l : α → Ω → ℝ) (x : Ω) :
    mixtureDensity univ (fun a : α × α => if a.1 = a.2 then w a.1 else 0)
        (fun a y => k a.1 y * l a.2 y) x =
      mixtureDensity univ w (fun a y => k a y * l a y) x := by
  simp [mixtureDensity, Fintype.sum_prod_type, ite_mul]

private theorem mixture_prod (w : α → ℝ)
    (k l : α → Ω → ℝ) (x : Ω) :
    mixtureDensity univ (fun a : α × α => w a.1 * w a.2)
        (fun a y => k a.1 y * l a.2 y) x =
      mixtureDensity univ w k x * mixtureDensity univ w l x := by
  rw [mixtureDensity, Fintype.sum_prod_type, mixtureDensity, mixtureDensity, sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_mul_mul_comm ..

private theorem predictive (w : α → ℝ) (k : α → Ω → ℝ) (l : α → Ψ → ℝ) (x : Ω) (y : Ψ) :
    mixtureDensity univ (mixturePosterior univ w k x) l y =
      mixtureDensity univ w (fun i (u : Ω × Ψ) => k i u.1 * l i u.2) (x,y) /
        mixtureDensity univ w k x := by
  simp only [mixtureDensity, mixturePosterior, div_mul_eq_mul_div, mul_assoc, sum_div]

private theorem predictive_diag [DecidableEq α] (w : α → ℝ)
    (k l : α → Ω → ℝ) (f g : α → Ψ → ℝ) (x : Ω) (y : Ψ) :
    mixtureDensity univ (mixturePosterior univ
      (fun a : α × α => if a.1 = a.2 then w a.1 else 0)
      (fun a z => k a.1 z * l a.2 z) x) (fun a z => f a.1 z * g a.2 z) y =
    mixtureDensity univ (mixturePosterior univ w (fun a z => k a z * l a z) x)
      (fun a z => f a z * g a z) y := by
  rw [predictive, predictive, mixture_diag]
  simp [mixtureDensity, Fintype.sum_prod_type, ite_mul]

private theorem predictive_prod (w : α → ℝ) (k l : α → Ω → ℝ)
    (f g : α → Ψ → ℝ) (x : Ω) (y : Ψ) :
    mixtureDensity univ (mixturePosterior univ (fun a : α × α => w a.1 * w a.2)
      (fun a z => k a.1 z * l a.2 z) x) (fun a z => f a.1 z * g a.2 z) y =
    mixtureDensity univ (mixturePosterior univ w k x) f y *
      mixtureDensity univ (mixturePosterior univ w l x) g y := by
  rw [predictive, predictive, predictive, mixture_prod, div_mul_div_comm]
  congr 1
  rw [mixtureDensity, Fintype.sum_prod_type, mixtureDensity, mixtureDensity, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ac_rfl

/-- The sum of average predictive costs is at most the discrete mutual
information of two finite observables. The actual predictive density uses
both likelihoods to update the weights on atoms. The comparison is the
product of the two forecasts, each updated with just one likelihood.
The two observation spaces need not be displayed in separated coordinates.
It suffices that each product of component likelihoods integrates to one.
The proof allows repetitions of either observable and zeros in the weights. -/
theorem sum_predictive_kl_le_finsetMutualInfo [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A B : ℕ → Type*}
    [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSpace (B n)]
    {ρ : ∀ n, Measure (A n)} {ν : ∀ n, Measure (B n)}
    [∀ n, SFinite (ρ n)] [∀ n, SFinite (ν n)] [IsProbabilityMeasure (ρ 0)]
    {N : ℕ} (e : ∀ n, n < N → A n × B n ≃ᵐ A (n+1))
    (w : α → ℝ) (a : α → ι × κ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (k : ∀ n, ι → A n → ℝ) (l : ∀ n, κ → A n → ℝ)
    (f : ∀ n, ι → B n → ℝ) (g : ∀ n, κ → B n → ℝ)
    (h₀ : ∀ i j x, k 0 i x * l 0 j x = 1)
    (hn : ∀ n < N, ∀ i j y, 0 ≤ f n i y * g n j y)
    (h₁ : ∀ n < N, ∀ i j, (∫ y, f n i y * g n j y ∂ν n) = 1)
    (he : ∀ n (hn : n < N), MeasurePreserving (e n hn) ((ρ n).prod (ν n)) (ρ (n+1)))
    (hstep : ∀ n (hn : n < N) i j u, k (n+1) i (e n hn u) * l (n+1) j (e n hn u) =
      (k n i u.1 * l n j u.1) * (f n i u.2 * g n j u.2)) :
    let p n x := mixturePosterior univ w (fun i z => k n (a i).1 z * l n (a i).2 z) x
    let v n x := mixturePosterior univ w (fun i z => k n (a i).1 z) x
    let r n x := mixturePosterior univ w (fun i z => l n (a i).2 z) x
    let d n x := mixtureDensity univ w (fun i z => k n (a i).1 z * l n (a i).2 z) x
    let P n x y := ∑ i, p n x i * (f n (a i).1 y * g n (a i).2 y)
    let L n x y := ∑ i, v n x i * f n (a i).1 y
    let R n x y := ∑ i, r n x i * g n (a i).2 y
    let cost n x := d n x * ∫ y, P n x y * log (P n x y / (L n x y * R n x y)) ∂ν n
    (∀ n < N, Integrable (cost n) (ρ n)) ∧
      (∑ n ∈ range N, ∫ x, cost n x ∂ρ n) ≤
        finsetMutualInfo univ (fun z => ∑ i with a i = z, w i) := by
  classical
  intro p v r d P L R cost
  let b (j : α × α) := if j.1 = j.2 then w j.1 else 0
  let c (j : α × α) := w j.1 * w j.2
  let K (n : ℕ) (j : α × α) (x : A n) := k n (a j.1).1 x * l n (a j.2).2 x
  let F (n : ℕ) (j : α × α) (y : B n) := f n (a j.1).1 y * g n (a j.2).2 y
  have hb : ∀ j ∈ univ, 0 ≤ b j := fun j _ => ite_nonneg (hw _) le_rfl
  have hc : ∀ j ∈ univ, 0 ≤ c j := fun j _ => mul_nonneg (hw _) (hw _)
  have hac : ∀ j ∈ univ, 0 < b j → 0 < c j := by
    rintro ⟨i,j⟩ _ h
    simp only [b] at h
    split at h
    · subst j
      exact mul_pos h h
    · exact (lt_irrefl _ h).elim
  have hD (n : ℕ) (x : A n) : mixtureDensity univ b (K n) x = d n x :=
    mixture_diag w (fun i => k n (a i).1) (fun i => l n (a i).2) x
  have hC (n : ℕ) (x : A n) : mixtureDensity univ c (K n) x =
      (∑ i, w i * k n (a i).1 x) * ∑ i, w i * l n (a i).2 x :=
    mixture_prod w (fun i => k n (a i).1) (fun i => l n (a i).2) x
  have hinit (x : A 0) : mixtureDensity univ b (K 0) x = mixtureDensity univ c (K 0) x := by
    rw [hD, hC, sum_mul_sum]
    simp only [d, mixtureDensity, mul_mul_mul_comm (w _) (k 0 _ _), h₀, mul_one, hw₁, ← mul_sum]
  have hz : ∀ i ∈ univ, ∀ x, 0 ≤ K 0 i x := by simp [K, h₀]
  have hz₁ : ∀ i ∈ univ, (∫ x, K 0 i x ∂ρ 0) = 1 := by simp [K, h₀]
  obtain ⟨hi, ht, _⟩ := mixture_kl_chain_sum (f := K) (g := F) e hb hc hac hz hz₁ hinit
    (fun n h i _ y => hn n h _ _ y) (fun n h i _ => h₁ n h _ _) he
    (fun n h i u => hstep n h _ _ u)
  have hP n (x : A n) (y : B n) :
      mixtureDensity univ (mixturePosterior univ b (K n) x) (F n) y = P n x y :=
    predictive_diag w (fun i => k n (a i).1) (fun i => l n (a i).2)
      (fun i => f n (a i).1) (fun i => g n (a i).2) x y
  have hQ n (x : A n) (y : B n) :
      mixtureDensity univ (mixturePosterior univ c (K n) x) (F n) y = L n x y * R n x y :=
    predictive_prod w (fun i => k n (a i).1) (fun i => l n (a i).2)
      (fun i => f n (a i).1) (fun i => g n (a i).2) x y
  simp only [hP, hQ, hC, hD] at hi ht
  have H n (h : n ≤ N) : (∀ i j x, 0 ≤ k n i x * l n j x) ∧
      (∀ i j, (∫ x, k n i x * l n j x ∂ρ n) = 1) := by
    induction n with
    | zero => simp [h₀]
    | succ n ih =>
      have hlt : n < N := h
      obtain ⟨hpos,hmass⟩ := ih hlt.le
      constructor
      · intro i j x
        obtain ⟨u,rfl⟩ := (e n hlt).surjective x
        rw [hstep]
        exact mul_nonneg (hpos i j u.1) (hn n hlt i j u.2)
      · intro i j
        rw [← (he n hlt).integral_comp' (fun x => k (n+1) i x * l (n+1) j x)]
        simp only [hstep]
        rw [integral_prod_mul (fun x => k n i x * l n j x) (fun y => f n i y * g n j y),
          hmass i j, h₁ n hlt i j, one_mul]
  obtain ⟨hpos,hmass⟩ := H N le_rfl
  exact ⟨hi, ht.trans_le (mixture_kl_le_finsetMutualInfo (s := univ) a (k N) (l N)
    (fun i _ => hw i) hpos hmass).2⟩


variable (B : ℕ → Type*) [∀ n, MeasurableSpace (B n)]

/-- Append the next observation to a finite history in a dependent family of spaces. -/
@[expose] def appendObs (n : ℕ) :
    ((∀ i : Fin n, B i.val) × B n) ≃ᵐ (∀ i : Fin (n+1), B i.val) where
  toEquiv := (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun i => B i.val))
  measurable_toFun := by
    apply measurable_pi_iff.mpr
    intro i
    induction i using Fin.lastCases with
    | last =>
      change Measurable (fun x : ((∀ i : Fin n, B i.val) × B n) =>
        Fin.snoc (α := fun i => B i.val) x.1 x.2 (Fin.last n))
      simp only [Fin.snoc_last]
      exact measurable_snd
    | cast i =>
      change Measurable (fun x : ((∀ i : Fin n, B i.val) × B n) =>
        Fin.snoc (α := fun i => B i.val) x.1 x.2 i.castSucc)
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply i).comp measurable_fst
  measurable_invFun := (measurable_pi_iff.mpr fun i => measurable_pi_apply i.castSucc).prodMk
    (measurable_pi_apply (Fin.last n))

variable {B} (ν : ∀ n, Measure (B n)) [∀ n, SigmaFinite (ν n)]

/-- Appending an observation preserves the product of the reference measures. -/
theorem append_measure (n : ℕ) : MeasurePreserving (appendObs B n)
    ((Measure.pi fun i : Fin n => ν i.val).prod (ν n))
    (Measure.pi fun i : Fin (n+1) => ν i.val) := by
  refine ⟨(appendObs B n).measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
  rw [(appendObs B n).map_apply, Fin.prod_univ_castSucc]
  have he : (appendObs B n) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (fun i : Fin n => s i.castSucc)) ×ˢ s (Fin.last n) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    change (∀ i : Fin (n+1), Fin.snoc (α := fun i => B i.val) u.1 u.2 i ∈ s i) ↔ _
    constructor
    · intro h
      exact ⟨fun i => by simpa using h i.castSucc, by simpa using h (Fin.last n)⟩
    · rintro ⟨h₁,h₂⟩ i
      induction i using Fin.lastCases with
      | last => simpa
      | cast i => simpa using h₁ i
  rw [he, Measure.prod_prod, Measure.pi_pi]
  rfl

/-- A finite sequence of independent product channels has cumulative
predictive divergence at most the input mutual information. The observation
dimension and reference measure may vary between steps. Prefix likelihoods
are computed as products of the previous channel densities. -/
theorem sum_product_predictive_kl_le_finsetMutualInfo
    [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {N : ℕ}
    (w : α → ℝ) (a : α → ι × κ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (f : ∀ n, ι → B n → ℝ) (g : ∀ n, κ → B n → ℝ)
    (hn : ∀ n < N, ∀ i j y, 0 ≤ f n i y * g n j y)
    (h₁ : ∀ n < N, ∀ i j, (∫ y, f n i y * g n j y ∂ν n) = 1) :
    let ρ n := Measure.pi fun i : Fin n => ν i.val
    let k n i (x : ∀ t : Fin n, B t.val) := ∏ t : Fin n, f t.val i (x t)
    let l n j (x : ∀ t : Fin n, B t.val) := ∏ t : Fin n, g t.val j (x t)
    let p n x := mixturePosterior univ w (fun i z => k n (a i).1 z * l n (a i).2 z) x
    let v n x := mixturePosterior univ w (fun i z => k n (a i).1 z) x
    let r n x := mixturePosterior univ w (fun i z => l n (a i).2 z) x
    let d n x := mixtureDensity univ w (fun i z => k n (a i).1 z * l n (a i).2 z) x
    let P n x y := ∑ i, p n x i * (f n (a i).1 y * g n (a i).2 y)
    let L n x y := ∑ i, v n x i * f n (a i).1 y
    let R n x y := ∑ i, r n x i * g n (a i).2 y
    let cost n x := d n x * ∫ y, P n x y * log (P n x y / (L n x y * R n x y)) ∂ν n
    (∀ n < N, Integrable (cost n) (ρ n)) ∧
      (∑ n ∈ range N, ∫ x, cost n x ∂ρ n) ≤
        finsetMutualInfo univ (fun z => ∑ i with a i = z, w i) := by
  intro ρ k l
  let : ∀ n, SFinite (ρ n) := fun n => by unfold ρ; infer_instance
  let : IsProbabilityMeasure (ρ 0) := ⟨Measure.pi_empty_univ _⟩
  refine sum_predictive_kl_le_finsetMutualInfo (ρ := ρ)
    (fun n _ => appendObs B n) w a hw hw₁ k l f g ?_ hn h₁ (fun n _ => append_measure ν n) ?_
  · simp [k,l]
  intro n _ i j u
  have ha : appendObs B n u = Fin.snoc (α := fun i => B i.val) u.1 u.2 := rfl
  rw [ha]
  unfold k l
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (fun t : Fin (n+1) =>
    g t.val j (Fin.snoc (α := fun i => B i.val) u.1 u.2 t))]
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  exact mul_mul_mul_comm ..

end InformationTheory
