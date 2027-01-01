/-
Section 14.1 of Price's manuscript (Hexagon 2612.03581v1), "Removing averages on additive lines":
the bounds of (14.1) for `|f|`, the number of chosen directions, and the estimate (14.4). The
manuscript's text is quoted in `LineRemoval.lean`.

THIS FILE (Claude):
* `corrBounds_abs_tconv`: for any weights `K` on `R`, `x ↦ |∑_t K(t)a(x + t)|` has the bounds
  (14.1) of `a` with the loss multiplied by `∑_t |K(t)|`; `corrBounds_abs_removeAt`: so `|f|` has
  them with the loss `NX`, `N = ∏_i (1 + #𝒱_i)` ("taking any of these averages preserves the bounds
  for nonnegative arrays").
* `sum_sq_avgL_avgL_le`: `‖E_VE_Wa‖₂² ≤ rX²/P` for two different directions at one coordinate
  (the `β` of (14.3) in `LineRemoval.lean`).
* `card_mul_le_of_sel`, `card_mul_le_of_sel'`: **the number of chosen directions**. If every
  direction of `𝒱_i` has `‖E_V a‖₂² ≥ θ`, then `#𝒱_i θ ≤ #𝒱_i rX²/P + rX²` (the diagonal, and the
  off-diagonal sum bounded through the sums of `a` over the lines of coordinate `i`), so
  `#𝒱_i θ ≤ 2rX²` when `θ ≥ 2rX²/P`.
* **(14.4)** (`corr_removeAt_ge`): for `g` as in (14.2) and `∏_i (1 + #𝒱_i/p_i) ≤ 9/8`,
  `⟨gf, b⟩ ≥ M(g)/2`. `affPair g`: the map of a pair array; `corr_univ_eq`, `corr_tconv`: the
  correlation as a sum over sources; `sum_corr_translate`: the translations vanishing on `S` give
  `M_S(g)`; `sum_prod_mul_corr`: expanding `∏_i (α_i 1_{t_i = 0} + β_i)`;
  `sum_powerset_corr_le`: each proper `S` costs at most `100^{−m}M(g)` by (14.2), so the
  expansion is at most `∏_i α_i (1 + (2^m − 1)100^{−m}) M(g)`; `sum_mul_ge_of_abs_sub`: the
  comparison of the expanded product with its main term, through `abs_prod_sub_sub_le` of
  `LineRemoval.lean` and `∑_{V ∈ 𝒱_i} 1_V/p_i ≤ (#𝒱_i 1_{0} + 1)/p_i` (`sum_lineK_le`).
  Small facts used: `tconv_nonneg`, `affPair_injective`, `corr_nonneg`.
* **Section 14.1 as the manuscript states it** (`removal_of_selection`): for the chosen directions
  `𝒱_i = {V : ‖E_V a‖₂² ≥ θ}` (`selDirs`) with `θ ≥ 2rX²/P`, all of the above at once, with
  `‖E_V f‖₂² ≤ θ + mN⁴rX²/P` for every direction `V` (selected or not) and `N = ∏_i (1 + #𝒱_i)`.
-/
import ArithmeticRigidity.AssertionB.LineRemoval

open Finset

namespace ArithmeticRigidity.AssertionB

theorem tconv_nonneg {R α : Type*} [AddCommGroup R] [Fintype α] {φ : α → R} {K : α → ℝ}
    {w : R → ℝ} (hK : ∀ c, 0 ≤ K c) (hw : ∀ x, 0 ≤ w x) (x : R) : 0 ≤ tconv φ K w x :=
  Finset.sum_nonneg (fun c _ => mul_nonneg (hK c) (hw _))

/-- **Comparison with the main term**: if `|K − D| ≤ Q − D` and `C ≥ 0`, then
`∑ KC ≥ 2∑ DC − ∑ QC`. -/
theorem sum_mul_ge_of_abs_sub {α : Type*} (s : Finset α) {K D Q C : α → ℝ}
    (hC : ∀ t ∈ s, 0 ≤ C t) (h : ∀ t ∈ s, |K t - D t| ≤ Q t - D t) :
    2 * ∑ t ∈ s, D t * C t - ∑ t ∈ s, Q t * C t ≤ ∑ t ∈ s, K t * C t := by
  have hpt : ∀ t ∈ s, 2 * (D t * C t) - Q t * C t ≤ K t * C t := by
    intro t ht
    have h1 := (abs_le.1 (h t ht)).1
    have h2 := hC t ht
    nlinarith
  calc 2 * ∑ t ∈ s, D t * C t - ∑ t ∈ s, Q t * C t = ∑ t ∈ s, (2 * (D t * C t) - Q t * C t) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ ∑ t ∈ s, K t * C t := Finset.sum_le_sum hpt

section Bounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

/-- **The bounds (14.1) for `|∑_t K(t)a(x + t)|`**: those of `a`, with the loss multiplied by the
total weight `∑_t |K(t)|`. -/
theorem corrBounds_abs_tconv {a : (∀ i, F i) → ℝ} {r P X : ℝ} (ha : CorrBounds a r P X)
    (K : (∀ i, F i) → ℝ) : CorrBounds (fun x => |tconv id K a x|) r P ((∑ t, |K t|) * X) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := ha
  refine ⟨fun x => abs_nonneg _, ?_, ?_, ?_, ?_⟩
  · have h := sum_abs_tconv_le_of id K h0 univ (B := r * X)
      (fun t => by rw [sum_shift a (id t)]; exact h1)
    calc ∑ x, |tconv id K a x| ≤ (∑ t, |K t|) * (r * X) := h
      _ = r * ((∑ t, |K t|) * X) := by ring
  · intro x
    have h := sum_abs_tconv_le_of id K h0 {x} (B := X) (fun t => by
      rw [Finset.sum_singleton]
      exact h2 _)
    simpa using h
  · intro i c
    have h := sum_abs_tconv_le_of id K h0 (univ.filter (fun x : ∀ i, F i => x i = c))
      (B := r * X / P) (fun t => by
        rw [sum_filter_translate]
        refine (Finset.sum_congr (Finset.filter_congr (fun y _ => ?_)) (fun _ _ => rfl)).trans_le
          (h3 i (c + t i))
        simp [sub_eq_iff_eq_add])
    calc ∑ x ∈ univ.filter (fun x : ∀ i, F i => x i = c), |tconv id K a x|
        ≤ (∑ t, |K t|) * (r * X / P) := h
      _ = r * ((∑ t, |K t|) * X) / P := by ring
  · intro i v
    have h := sum_abs_tconv_le_of id K h0
      (univ.filter (fun x : ∀ i, F i => ∀ j, j ≠ i → x j = v j))
      (B := (ringChar (F i) : ℝ) * X) (fun t => by
        rw [sum_filter_translate]
        refine (Finset.sum_congr (Finset.filter_congr (fun y _ => ?_)) (fun _ _ => rfl)).trans_le
          (h4 i (v + t))
        simp [sub_eq_iff_eq_add])
    calc ∑ x ∈ univ.filter (fun x : ∀ i, F i => ∀ j, j ≠ i → x j = v j), |tconv id K a x|
        ≤ (∑ t, |K t|) * ((ringChar (F i) : ℝ) * X) := h
      _ = (ringChar (F i) : ℝ) * ((∑ t, |K t|) * X) := by ring

variable [∀ i, Fact (ringChar (F i)).Prime]

/-- **The bounds of (14.1) for `|f|`**, with the loss `NX`. -/
theorem corrBounds_abs_removeAt (𝒱 : ∀ i, Finset (Finset (F i))) (h𝒱 : ∀ i, 𝒱 i ⊆ lines (F i))
    {a : (∀ i, F i) → ℝ} {r P X : ℝ} (ha : CorrBounds a r P X) (hr : 0 ≤ r) (hP : 0 < P) :
    CorrBounds (fun x => |removeAt 𝒱 univ a x|) r P (remNorm 𝒱 * X) := by
  have hX : 0 ≤ X := (ha.1 0).trans (ha.2.2.1 0)
  exact (corrBounds_abs_tconv ha (remKer 𝒱 univ)).mono hr hP
    (mul_le_mul_of_nonneg_right (sum_abs_remKer_le 𝒱 h𝒱 univ) hX)

/-- **`‖E_VE_Wa‖₂² ≤ rX²/P`** for two different directions at one coordinate. -/
theorem sum_sq_avgL_avgL_le {a : (∀ i, F i) → ℝ} {r P X : ℝ} (ha : CorrBounds a r P X)
    (hP : 0 < P) {i : ι} (hp : P ≤ ringChar (F i)) {L L' : Finset (F i)}
    (hL : L ∈ lines (F i)) (hL' : L' ∈ lines (F i)) (hne : L ≠ L') :
    ∑ x, avgL i L (avgL i L' a) x ^ 2 ≤ r * X ^ 2 / P := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := ha
  have hX : 0 ≤ X := (h0 0).trans (h2 0)
  have hrX : 0 ≤ r * X := (Finset.sum_nonneg (fun x _ => h0 x)).trans h1
  have hp0 : (0 : ℝ) < ringChar (F i) := hP.trans_le hp
  have hv0 : ∀ x, 0 ≤ avgL i L (avgL i L' a) x :=
    tconv_nonneg (lineK_nonneg L) (tconv_nonneg (lineK_nonneg L') h0)
  have hvle : ∀ x, avgL i L (avgL i L' a) x ≤ X / ringChar (F i) := by
    intro x
    have h := avgL_avgL_le hL hL' hne h0 (B := (ringChar (F i) : ℝ) * X) (h4 i) x
    calc avgL i L (avgL i L' a) x ≤ (ringChar (F i) : ℝ)⁻¹ ^ 2 * ((ringChar (F i) : ℝ) * X) := h
      _ = X / ringChar (F i) := by
        field_simp
  have hsum : ∑ x, avgL i L (avgL i L' a) x = ∑ x, a x := by
    simp only [avgL, sum_tconv, sum_lineK (nonempty_of_mem_lines hL),
      sum_lineK (nonempty_of_mem_lines hL'), one_mul]
  calc ∑ x, avgL i L (avgL i L' a) x ^ 2
      ≤ ∑ x, X / ringChar (F i) * avgL i L (avgL i L' a) x :=
        Finset.sum_le_sum (fun x _ => by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (hvle x) (hv0 x))
    _ = X / ringChar (F i) * ∑ x, a x := by rw [← Finset.mul_sum, hsum]
    _ ≤ X / ringChar (F i) * (r * X) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ X / P * (r * X) := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hX hP hp) hrX
    _ = r * X ^ 2 / P := by ring

/-- **The number of chosen directions**: if every direction of `𝒱ᵢ` has `‖E_V a‖₂² ≥ θ`, then
`#𝒱ᵢ θ ≤ #𝒱ᵢ rX²/P + rX²`. -/
theorem card_mul_le_of_sel {a : (∀ i, F i) → ℝ} {r P X θ : ℝ} (ha : CorrBounds a r P X)
    (hP : 0 < P) {i : ι} (hp : P ≤ ringChar (F i)) {𝒱i : Finset (Finset (F i))}
    (h𝒱 : 𝒱i ⊆ lines (F i)) (hθ : ∀ L ∈ 𝒱i, θ ≤ ∑ x, avgL i L a x ^ 2) :
    (#𝒱i : ℝ) * θ ≤ (#𝒱i : ℝ) * (r * X ^ 2 / P) + r * X ^ 2 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := ha
  have hX : 0 ≤ X := (h0 0).trans (h2 0)
  have hrX : 0 ≤ r * X := (Finset.sum_nonneg (fun x _ => h0 x)).trans h1
  have hp0 : (0 : ℝ) < ringChar (F i) := hP.trans_le hp
  have hpt : ∀ x, ∑ L ∈ 𝒱i, avgL i L a x ≤ (#𝒱i : ℝ) * X / ringChar (F i) + X := by
    intro x
    have e : ∑ L ∈ 𝒱i, avgL i L a x =
        ∑ τ : F i, (∑ L ∈ 𝒱i, lineK L τ) * a (x + Pi.single i τ) := by
      simp only [avgL, tconv, Finset.sum_mul]
      exact Finset.sum_comm
    have hfib : ∑ τ : F i, a (x + Pi.single i τ) ≤ (ringChar (F i) : ℝ) * X := by
      rw [sum_single_eq_fiber]
      exact h4 i x
    have hd : ∑ τ : F i, dlt τ * ((#𝒱i : ℝ) * (ringChar (F i) : ℝ)⁻¹ * a (x + Pi.single i τ)) =
        (#𝒱i : ℝ) * (ringChar (F i) : ℝ)⁻¹ * a x := by
      rw [sum_dlt_mul]
      simp
    rw [e]
    calc ∑ τ : F i, (∑ L ∈ 𝒱i, lineK L τ) * a (x + Pi.single i τ)
        ≤ ∑ τ : F i, ((#𝒱i : ℝ) * dlt τ + 1) * (ringChar (F i) : ℝ)⁻¹ *
            a (x + Pi.single i τ) := by
          refine Finset.sum_le_sum (fun τ _ => mul_le_mul_of_nonneg_right ?_ (h0 _))
          refine (sum_lineK_le h𝒱 τ).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          unfold dlt
          split_ifs <;> simp
      _ = ∑ τ : F i, (dlt τ * ((#𝒱i : ℝ) * (ringChar (F i) : ℝ)⁻¹ * a (x + Pi.single i τ)) +
            (ringChar (F i) : ℝ)⁻¹ * a (x + Pi.single i τ)) :=
          Finset.sum_congr rfl (fun τ _ => by ring)
      _ = (#𝒱i : ℝ) * (ringChar (F i) : ℝ)⁻¹ * a x +
            (ringChar (F i) : ℝ)⁻¹ * ∑ τ : F i, a (x + Pi.single i τ) := by
          rw [Finset.sum_add_distrib, hd, ← Finset.mul_sum]
      _ ≤ (#𝒱i : ℝ) * (ringChar (F i) : ℝ)⁻¹ * X +
            (ringChar (F i) : ℝ)⁻¹ * ((ringChar (F i) : ℝ) * X) := by
          gcongr
          exact h2 x
      _ = (#𝒱i : ℝ) * X / ringChar (F i) + X := by
          field_simp
  have hsum : (#𝒱i : ℝ) * θ ≤ ∑ L ∈ 𝒱i, ∑ x, avgL i L a x ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hθ
  have hsq : ∑ L ∈ 𝒱i, ∑ x, avgL i L a x ^ 2 = ∑ x, a x * ∑ L ∈ 𝒱i, avgL i L a x := by
    rw [Finset.sum_congr rfl (fun L hL => sum_sq_avgL_eq (h𝒱 hL) a), Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hfin : ((#𝒱i : ℝ) * X / ringChar (F i) + X) * (r * X) ≤
      (#𝒱i : ℝ) * (r * X ^ 2 / P) + r * X ^ 2 := by
    have h5 : (#𝒱i : ℝ) * X / ringChar (F i) ≤ (#𝒱i : ℝ) * X / P :=
      div_le_div_of_nonneg_left (by positivity) hP hp
    calc ((#𝒱i : ℝ) * X / ringChar (F i) + X) * (r * X) ≤ ((#𝒱i : ℝ) * X / P + X) * (r * X) :=
          mul_le_mul_of_nonneg_right (by linarith) hrX
      _ = (#𝒱i : ℝ) * (r * X ^ 2 / P) + r * X ^ 2 := by ring
  calc (#𝒱i : ℝ) * θ ≤ ∑ L ∈ 𝒱i, ∑ x, avgL i L a x ^ 2 := hsum
    _ = ∑ x, a x * ∑ L ∈ 𝒱i, avgL i L a x := hsq
    _ ≤ ∑ x, a x * ((#𝒱i : ℝ) * X / ringChar (F i) + X) :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hpt x) (h0 x))
    _ = ((#𝒱i : ℝ) * X / ringChar (F i) + X) * ∑ x, a x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
    _ ≤ ((#𝒱i : ℝ) * X / ringChar (F i) + X) * (r * X) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (#𝒱i : ℝ) * (r * X ^ 2 / P) + r * X ^ 2 := hfin

/-- **The number of chosen directions**, simple form: `#𝒱ᵢ θ ≤ 2rX²` when `θ ≥ 2rX²/P`. -/
theorem card_mul_le_of_sel' {a : (∀ i, F i) → ℝ} {r P X θ : ℝ} (ha : CorrBounds a r P X)
    (hP : 0 < P) {i : ι} (hp : P ≤ ringChar (F i)) {𝒱i : Finset (Finset (F i))}
    (h𝒱 : 𝒱i ⊆ lines (F i)) (hθ : ∀ L ∈ 𝒱i, θ ≤ ∑ x, avgL i L a x ^ 2)
    (hθP : 2 * (r * X ^ 2 / P) ≤ θ) : (#𝒱i : ℝ) * θ ≤ 2 * (r * X ^ 2) := by
  have h := card_mul_le_of_sel ha hP hp h𝒱 hθ
  have h0 : (0 : ℝ) ≤ #𝒱i := Nat.cast_nonneg _
  nlinarith

end Bounds

section Correlation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

/-- **The map of a pair array**: `x ↦ (μ_i x_i + τ_i)_i` for `g_i = (μ_i, τ_i)`. -/
def affPair (g : ∀ i, F i × F i) (x : ∀ i, F i) : ∀ i, F i := fun i => (g i).1 * x i + (g i).2

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] in
theorem affPair_injective {g : ∀ i, F i × F i} (hg : ∀ i, (g i).1 ≠ 0) :
    Function.Injective (affPair g) := by
  intro x y h
  funext i
  have h' := congr_fun h i
  simp only [affPair] at h'
  exact mul_left_cancel₀ (hg i) (add_right_cancel h')

theorem corr_univ_eq (g : ∀ i, F i × F i) (u w : (∀ i, F i) → ℝ) :
    corr univ g u w = ∑ x, u x * w (affPair g x) := by
  unfold corr
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single (affPair g x)]
  · exact ite_eq_left (fun i _ => rfl)
  · intro y _ hy
    refine ite_eq_right (fun h => hy ?_)
    exact (funext (fun i => h i (mem_univ i))).symm
  · intro h
    exact absurd (mem_univ _) h

/-- `⟨g(∑_t K(t)a(·+t)), b⟩ = ∑_t K(t)⟨g a(·+t), b⟩`. -/
theorem corr_tconv (g : ∀ i, F i × F i) (K a b : (∀ i, F i) → ℝ) :
    corr univ g (tconv id K a) b = ∑ t, K t * corr univ g (fun x => a (x + t)) b := by
  simp only [corr_univ_eq, tconv, id, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun x _ => ?_))
  ring

/-- **The translations vanishing on `S`**: `∑_{t, t_S = 0} ⟨g a(·+t), b⟩ = M_S(g)`. -/
theorem sum_corr_translate {g : ∀ i, F i × F i} (hg : ∀ i, (g i).1 ≠ 0) (S : Finset ι)
    (a b : (∀ i, F i) → ℝ) :
    ∑ t : ∀ i, F i, (if ∀ i ∈ S, t i = 0 then corr univ g (fun x => a (x + t)) b else 0) =
      corr S g a b := by
  have hbij : Function.Bijective (affPair g) := (affPair_injective hg).bijective_of_finite
  have hR : corr S g a b = ∑ x', ∑ x,
      if ∀ i ∈ S, x' i = x i then a x' * b (affPair g x) else 0 := by
    unfold corr
    refine Finset.sum_congr rfl (fun x' _ => ?_)
    symm
    refine Fintype.sum_bijective (affPair g) hbij _ _ (fun x => ?_)
    have hiff : (∀ i ∈ S, x' i = x i) ↔ ∀ i ∈ S, (g i).1 * x' i + (g i).2 = affPair g x i :=
      ⟨fun h i hi => by rw [h i hi]; rfl,
        fun h i hi => mul_left_cancel₀ (hg i) (add_right_cancel (h i hi))⟩
    by_cases h : ∀ i ∈ S, x' i = x i
    · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h)]
  have hL : ∀ t : ∀ i, F i,
      (if ∀ i ∈ S, t i = 0 then corr univ g (fun x => a (x + t)) b else 0) =
        ∑ x, if ∀ i ∈ S, t i = 0 then a (x + t) * b (affPair g x) else 0 := by
    intro t
    rw [corr_univ_eq]
    by_cases h : ∀ i ∈ S, t i = 0
    · rw [ite_eq_left h]
      exact Finset.sum_congr rfl (fun x _ => (ite_eq_left h).symm)
    · rw [ite_eq_right h]
      exact (Finset.sum_eq_zero (fun x _ => ite_eq_right h)).symm
  rw [hR, Finset.sum_congr rfl (fun t _ => hL t), Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun t => ?_)
  have hiff : (∀ i ∈ S, t i = 0) ↔ ∀ i ∈ S, (Equiv.addLeft x t) i = x i :=
    ⟨fun h i hi => by simp [h i hi], fun h i hi => by simpa using h i hi⟩
  by_cases h : ∀ i ∈ S, t i = 0
  · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h)]

theorem corr_nonneg {a b : (∀ i, F i) → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (J : Finset ι) (g : ∀ i, F i × F i) : 0 ≤ corr J g a b := by
  unfold corr
  refine Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => ?_))
  split_ifs
  · exact mul_nonneg (ha x) (hb y)
  · exact le_refl 0

/-- **Expanding `∏_i (α_i 1_{t_i = 0} + β_i)`** against the correlations of the translates. -/
theorem sum_prod_mul_corr {g : ∀ i, F i × F i} (hg : ∀ i, (g i).1 ≠ 0) (α β : ι → ℝ)
    (a b : (∀ i, F i) → ℝ) :
    ∑ t : ∀ i, F i, (∏ i, (α i * dlt (t i) + β i)) * corr univ g (fun x => a (x + t)) b =
      ∑ S ∈ (univ : Finset ι).powerset,
        (∏ i ∈ S, α i) * (∏ i ∈ univ \ S, β i) * corr S g a b := by
  simp only [Finset.prod_add, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [← sum_corr_translate hg S a b, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.prod_mul_distrib]
  have hd : ∏ i ∈ S, dlt (t i) = if ∀ i ∈ S, t i = 0 then 1 else 0 := by
    by_cases h : ∀ i ∈ S, t i = 0
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one (fun i hi => by simp [dlt, h i hi])
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i, hi, hti⟩ := h
      exact Finset.prod_eq_zero hi (by simp [dlt, hti])
  rw [hd]
  by_cases h : ∀ i ∈ S, t i = 0
  · rw [ite_eq_left h, ite_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    ring

variable [∀ i, Fact (ringChar (F i)).Prime]

/-- **The proper sets of coordinates**: by (14.2) each costs at most `100^{−m}M(g)`. -/
theorem sum_powerset_corr_le {a b : (∀ i, F i) → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    {m : ℕ} (hm : Fintype.card ι = m) {g : ∀ i, F i × F i}
    (hgJ : ∀ J ⊂ (univ : Finset ι), corr J g a b ≤
      (100 : ℝ)⁻¹ ^ m * (∏ i ∈ univ \ J, (ringChar (F i) : ℝ)) * corr univ g a b)
    {α : ι → ℝ} (hα1 : ∀ i, 1 ≤ α i) :
    ∑ S ∈ (univ : Finset ι).powerset,
        (∏ i ∈ S, α i) * (∏ i ∈ univ \ S, (ringChar (F i) : ℝ)⁻¹) * corr S g a b ≤
      (∏ i, α i) * (1 + ((2 : ℝ) ^ m - 1) * (100 : ℝ)⁻¹ ^ m) * corr univ g a b := by
  have hpos : ∀ i, (0 : ℝ) < ringChar (F i) :=
    fun i => Nat.cast_pos.2 (Fact.out : (ringChar (F i)).Prime).pos
  have hM0 := corr_nonneg ha hb univ g
  have hα0 : ∀ i, 0 ≤ α i := fun i => le_trans zero_le_one (hα1 i)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self univ)]
  have h1 : (∏ i ∈ univ, α i) * (∏ i ∈ univ \ univ, (ringChar (F i) : ℝ)⁻¹) * corr univ g a b =
      (∏ i, α i) * corr univ g a b := by
    simp
  have h2 : ∀ S ∈ (univ : Finset ι).powerset.erase univ,
      (∏ i ∈ S, α i) * (∏ i ∈ univ \ S, (ringChar (F i) : ℝ)⁻¹) * corr S g a b ≤
        (∏ i, α i) * (100 : ℝ)⁻¹ ^ m * corr univ g a b := by
    intro S hS
    have hSsub : S ⊂ univ :=
      Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, Finset.ne_of_mem_erase hS⟩
    have hJ := hgJ S hSsub
    have hprod : (∏ i ∈ univ \ S, (ringChar (F i) : ℝ)⁻¹) *
        (∏ i ∈ univ \ S, (ringChar (F i) : ℝ)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one (fun i _ => inv_mul_cancel₀ (hpos i).ne')
    have hαS0 : 0 ≤ ∏ i ∈ S, α i := Finset.prod_nonneg (fun i _ => hα0 i)
    have hαS : ∏ i ∈ S, α i ≤ ∏ i, α i := by
      rw [← Finset.prod_sdiff (Finset.subset_univ S)]
      have h1' : 1 ≤ ∏ i ∈ univ \ S, α i := Finset.one_le_prod₀ (fun i _ => hα1 i)
      nlinarith
    have hinv0 : 0 ≤ ∏ i ∈ univ \ S, (ringChar (F i) : ℝ)⁻¹ :=
      Finset.prod_nonneg (fun i _ => inv_nonneg.2 (hpos i).le)
    calc (∏ i ∈ S, α i) * (∏ i ∈ univ \ S, (ringChar (F i) : ℝ)⁻¹) * corr S g a b
        ≤ (∏ i ∈ S, α i) * (∏ i ∈ univ \ S, (ringChar (F i) : ℝ)⁻¹) *
            ((100 : ℝ)⁻¹ ^ m * (∏ i ∈ univ \ S, (ringChar (F i) : ℝ)) * corr univ g a b) := by
          gcongr
      _ = (∏ i ∈ S, α i) * (100 : ℝ)⁻¹ ^ m * corr univ g a b *
            ((∏ i ∈ univ \ S, (ringChar (F i) : ℝ)⁻¹) *
              (∏ i ∈ univ \ S, (ringChar (F i) : ℝ))) := by ring
      _ = (∏ i ∈ S, α i) * (100 : ℝ)⁻¹ ^ m * corr univ g a b := by rw [hprod, mul_one]
      _ ≤ (∏ i, α i) * (100 : ℝ)⁻¹ ^ m * corr univ g a b := by gcongr
  have hcard : (#((univ : Finset ι).powerset.erase univ) : ℝ) = (2 : ℝ) ^ m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_powerset_self _), Finset.card_powerset,
      Finset.card_univ, hm, Nat.cast_sub Nat.one_le_two_pow]
    simp
  calc (∏ i ∈ univ, α i) * (∏ i ∈ univ \ univ, (ringChar (F i) : ℝ)⁻¹) * corr univ g a b +
        ∑ S ∈ (univ : Finset ι).powerset.erase univ,
          (∏ i ∈ S, α i) * (∏ i ∈ univ \ S, (ringChar (F i) : ℝ)⁻¹) * corr S g a b
      ≤ (∏ i, α i) * corr univ g a b + ∑ S ∈ (univ : Finset ι).powerset.erase univ,
          (∏ i, α i) * (100 : ℝ)⁻¹ ^ m * corr univ g a b := by
        rw [h1]
        exact add_le_add le_rfl (Finset.sum_le_sum h2)
    _ = (∏ i, α i) * (1 + ((2 : ℝ) ^ m - 1) * (100 : ℝ)⁻¹ ^ m) * corr univ g a b := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        ring

/-- **(14.4)**: for `g` as in (14.2) and `∏_i (1 + #𝒱_i/p_i) ≤ 9/8`, `⟨gf, b⟩ ≥ M(g)/2`, where
`f = ∏_i (1 − ∑_{V ∈ 𝒱_i} E_V) a`. -/
theorem corr_removeAt_ge (𝒱 : ∀ i, Finset (Finset (F i))) (h𝒱 : ∀ i, 𝒱 i ⊆ lines (F i))
    {a b : (∀ i, F i) → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) {m : ℕ}
    (hm : Fintype.card ι = m) {η r : ℝ} {g : ∀ i, F i × F i} (hg : CorrMap a b m η r g)
    (hα : ∏ i, (1 + (#(𝒱 i) : ℝ) / ringChar (F i)) ≤ 9 / 8) :
    corr univ g a b / 2 ≤ corr univ g (removeAt 𝒱 univ a) b := by
  obtain ⟨hg0, -, hgJ⟩ := hg
  have hC0 : ∀ t : ∀ i, F i, 0 ≤ corr univ g (fun x => a (x + t)) b :=
    fun t => corr_nonneg (fun x => ha _) hb univ g
  have hM0 := corr_nonneg ha hb univ g
  have hc0 : ∀ i (τ : F i), 0 ≤ ∑ L ∈ 𝒱 i, lineK L τ :=
    fun i τ => Finset.sum_nonneg (fun L _ => lineK_nonneg L τ)
  have hK : ∀ t : ∀ i, F i,
      remKer 𝒱 univ t = ∏ i, (dlt (t i) - ∑ L ∈ 𝒱 i, lineK L (t i)) := by
    intro t
    simp [remKer, remW]
  have hD : ∀ t : ∀ i, F i, ∏ i, dlt (t i) = if t = 0 then 1 else 0 := by
    intro t
    have h := remKer_empty 𝒱 t
    simpa [remKer] using h
  have hsumD : ∑ t : ∀ i, F i, (∏ i, dlt (t i)) * corr univ g (fun x => a (x + t)) b =
      corr univ g a b := by
    simp [hD]
  have hlow := sum_mul_ge_of_abs_sub (univ : Finset (∀ i, F i)) (K := remKer 𝒱 univ)
    (D := fun t => ∏ i, dlt (t i)) (Q := fun t => ∏ i, (dlt (t i) + ∑ L ∈ 𝒱 i, lineK L (t i)))
    (C := fun t => corr univ g (fun x => a (x + t)) b) (fun t _ => hC0 t)
    (fun t _ => by
      rw [hK t]
      exact abs_prod_sub_sub_le univ (fun i => dlt_nonneg _) (fun i => hc0 i _))
  rw [hsumD] at hlow
  have hfac : ∀ i (τ : F i), dlt τ + ∑ L ∈ 𝒱 i, lineK L τ ≤
      (1 + (#(𝒱 i) : ℝ) / ringChar (F i)) * dlt τ + (ringChar (F i) : ℝ)⁻¹ := by
    intro i τ
    have h := sum_lineK_le (h𝒱 i) τ
    have hp : (0 : ℝ) ≤ (ringChar (F i) : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    by_cases hτ : τ = 0
    · have hd : dlt τ = 1 := by simp [dlt, hτ]
      rw [ite_eq_left hτ] at h
      rw [hd, div_eq_mul_inv]
      linarith
    · have hd : dlt τ = 0 := by simp [dlt, hτ]
      rw [ite_eq_right hτ, one_mul] at h
      rw [hd]
      linarith
  have hQ : ∑ t : ∀ i, F i, (∏ i, (dlt (t i) + ∑ L ∈ 𝒱 i, lineK L (t i))) *
      corr univ g (fun x => a (x + t)) b ≤
        (9 / 8) * (1 + 1 / 50) * corr univ g a b := by
    have hα1 : ∀ i, 1 ≤ 1 + (#(𝒱 i) : ℝ) / ringChar (F i) :=
      fun i => le_add_of_nonneg_right (by positivity)
    calc ∑ t : ∀ i, F i, (∏ i, (dlt (t i) + ∑ L ∈ 𝒱 i, lineK L (t i))) *
          corr univ g (fun x => a (x + t)) b
        ≤ ∑ t : ∀ i, F i, (∏ i, ((1 + (#(𝒱 i) : ℝ) / ringChar (F i)) * dlt (t i) +
            (ringChar (F i) : ℝ)⁻¹)) * corr univ g (fun x => a (x + t)) b := by
          refine Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right ?_ (hC0 t))
          exact Finset.prod_le_prod₀ (fun i _ => add_nonneg (dlt_nonneg _) (hc0 i _))
            (fun i _ => hfac i (t i))
      _ = ∑ S ∈ (univ : Finset ι).powerset,
            (∏ i ∈ S, (1 + (#(𝒱 i) : ℝ) / ringChar (F i))) *
              (∏ i ∈ univ \ S, (ringChar (F i) : ℝ)⁻¹) * corr S g a b :=
          sum_prod_mul_corr hg0 _ _ a b
      _ ≤ (∏ i, (1 + (#(𝒱 i) : ℝ) / ringChar (F i))) *
            (1 + ((2 : ℝ) ^ m - 1) * (100 : ℝ)⁻¹ ^ m) * corr univ g a b :=
          sum_powerset_corr_le ha hb hm hgJ hα1
      _ ≤ (9 / 8) * (1 + 1 / 50) * corr univ g a b := by
          have h50 := two_pow_sub_one_mul_le m
          have h2m : (0 : ℝ) ≤ (2 : ℝ) ^ m - 1 := by
            have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
            linarith
          have hq0 : 0 ≤ ((2 : ℝ) ^ m - 1) * (100 : ℝ)⁻¹ ^ m := mul_nonneg h2m (by positivity)
          have hα0 : 0 ≤ ∏ i, (1 + (#(𝒱 i) : ℝ) / ringChar (F i)) :=
            Finset.prod_nonneg (fun i _ => le_trans zero_le_one (hα1 i))
          have hprod : (∏ i, (1 + (#(𝒱 i) : ℝ) / ringChar (F i))) *
              (1 + ((2 : ℝ) ^ m - 1) * (100 : ℝ)⁻¹ ^ m) ≤ (9 / 8) * (1 + 1 / 50) :=
            mul_le_mul hα (by linarith) (by linarith) (by norm_num)
          exact mul_le_mul_of_nonneg_right hprod hM0
  have hf : corr univ g (removeAt 𝒱 univ a) b =
      ∑ t, remKer 𝒱 univ t * corr univ g (fun x => a (x + t)) b := corr_tconv g _ a b
  linarith

end Correlation

section Selection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fact (ringChar (F i)).Prime]

/-- **The chosen directions** at coordinate `i`: the directions `V` with `‖E_V a‖₂² ≥ θ`. -/
noncomputable def selDirs (a : (∀ i, F i) → ℝ) (θ : ℝ) (i : ι) : Finset (Finset (F i)) :=
  (lines (F i)).filter (fun L => θ ≤ ∑ x, avgL i L a x ^ 2)

theorem selDirs_subset (a : (∀ i, F i) → ℝ) (θ : ℝ) (i : ι) : selDirs a θ i ⊆ lines (F i) :=
  Finset.filter_subset _ _

/-- **Section 14.1** for the chosen directions `𝒱_i = {V : ‖E_V a‖₂² ≥ θ}`, `θ ≥ 2rX²/P`, with
`f = ∏_i (1 − ∑_{V ∈ 𝒱_i} E_V) a` and `N = ∏_i (1 + #𝒱_i)`: `#𝒱_i θ ≤ 2rX²`; `|f|` has the bounds
(14.1) with the loss `NX`; `‖f‖₂² ≤ ‖a‖₂² + mN⁴rX²/P` and `‖E_V f‖₂² ≤ θ + mN⁴rX²/P` for every
direction `V` (14.3); and `⟨gf, b⟩ ≥ M(g)/2` for `g` as in (14.2) when
`∏_i (1 + #𝒱_i/p_i) ≤ 9/8` (14.4). -/
theorem removal_of_selection {a : (∀ i, F i) → ℝ} {r P X θ : ℝ} (ha : CorrBounds a r P X)
    (hr : 0 ≤ r) (hP : 0 < P) (hp : ∀ i, P ≤ ringChar (F i)) (hθ : 2 * (r * X ^ 2 / P) ≤ θ) :
    (∀ i, (#(selDirs a θ i) : ℝ) * θ ≤ 2 * (r * X ^ 2)) ∧
    CorrBounds (fun x => |removeAt (selDirs a θ) univ a x|) r P (remNorm (selDirs a θ) * X) ∧
    ∑ x, removeAt (selDirs a θ) univ a x ^ 2 ≤
      ∑ x, a x ^ 2 + Fintype.card ι * remNorm (selDirs a θ) ^ 4 * (r * X ^ 2 / P) ∧
    (∀ i, ∀ V ∈ lines (F i), ∑ x, avgL i V (removeAt (selDirs a θ) univ a) x ^ 2 ≤
      θ + Fintype.card ι * remNorm (selDirs a θ) ^ 4 * (r * X ^ 2 / P)) ∧
    ∀ (b : (∀ i, F i) → ℝ), (∀ x, 0 ≤ b x) → ∀ (m : ℕ), Fintype.card ι = m →
      ∀ (η : ℝ) (g : ∀ i, F i × F i), CorrMap a b m η r g →
        ∏ i, (1 + (#(selDirs a θ i) : ℝ) / ringChar (F i)) ≤ 9 / 8 →
          corr univ g a b / 2 ≤ corr univ g (removeAt (selDirs a θ) univ a) b := by
  have h𝒱 : ∀ i, selDirs a θ i ⊆ lines (F i) := selDirs_subset a θ
  have hX : 0 ≤ X := (ha.1 0).trans (ha.2.2.1 0)
  have hβ0 : 0 ≤ r * X ^ 2 / P := by positivity
  have hβ : ∀ i, ∀ L ∈ selDirs a θ i, ∀ L' ∈ selDirs a θ i, L ≠ L' →
      ∑ x, avgL i L (avgL i L' a) x ^ 2 ≤ r * X ^ 2 / P :=
    fun i L hL L' hL' hne => sum_sq_avgL_avgL_le ha hP (hp i) (h𝒱 i hL) (h𝒱 i hL') hne
  refine ⟨fun i => card_mul_le_of_sel' ha hP (hp i) (h𝒱 i)
      (fun L hL => (Finset.mem_filter.1 hL).2) hθ,
    corrBounds_abs_removeAt _ h𝒱 ha hr hP, sum_sq_removeAt_univ_le _ h𝒱 a hβ0 hβ,
    fun i V hV => ?_, fun b hb m hm η g hg hα => corr_removeAt_ge _ h𝒱 ha.1 hb hm hg hα⟩
  have hm1 : (1 : ℝ) ≤ Fintype.card ι := by
    have h0 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
    exact_mod_cast h0
  have hθ0 : 0 ≤ θ := by linarith
  have hN : 0 ≤ remNorm (selDirs a θ) ^ 4 * (r * X ^ 2 / P) := mul_nonneg (by positivity) hβ0
  by_cases hsel : V ∈ selDirs a θ i
  · have h := sum_sq_avgL_removeAt_sel_le _ h𝒱 hsel a hβ0 hβ
    linarith [mul_le_mul_of_nonneg_right hm1 hN]
  · have hlt : ∑ x, avgL i V a x ^ 2 < θ := by
      simp only [selDirs, Finset.mem_filter, not_and, not_le] at hsel
      exact hsel hV
    have h := sum_sq_avgL_removeAt_le _ h𝒱 hV a hβ0 hβ
    linarith

end Selection

end ArithmeticRigidity.AssertionB
