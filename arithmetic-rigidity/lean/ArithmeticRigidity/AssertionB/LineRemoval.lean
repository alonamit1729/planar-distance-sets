/-
Section 14.1 of Price's manuscript (Hexagon 2612.03581v1), "Removing averages on additive lines":
the function `f` and the estimate (14.3).

Section 14.1: "Choose `ϵ = ϵ(P) → 0` so slowly that `P^ϵ → ∞` and the losses in (14.1), and `1/η`,
are `P^{o(ϵ)}`. Use
  `V_i = {V : ‖E_V a‖₂² ≥ rP^{−ϵ}},   f = ∏_i (1 − ∑_{V ∈ V_i} E_V) a.`
There are `P^{o(1)}` chosen directions at each coordinate. Indeed in `⟨E_V a, a⟩` the diagonal
contributes at most `rP^{−1+o(1)}`. The summed off-diagonal contributions over all directions at `i`
are bounded by `p_i^{−1}‖a_{[m]∖{i}}‖₂² ≤ rP^{o(ϵ)}`, by uniqueness of the direction of a nonzero
difference. Consequently `‖f‖₁ ≤ rP^{o(1)}`, `‖f‖_∞ ≤ P^{o(1)}`, and the two marginal bounds in
(14.1) hold for `|f|` as well, since taking any of these averages preserves the bounds for
nonnegative arrays.
   We also need the sharper estimates
  `‖f‖₂ ≤ √r P^{o(ϵ)},   ‖E_V f‖₂ ≤ √r P^{−ϵ/3} for every direction.`                  (14.3)
For each `i`, in the joint spectral decomposition of the commuting projections, the operator
`1 − ∑_{V ∈ V_i} E_V` has norm at most one except on characters trivial on at least two of the
selected directions. For two distinct directions at `i`,
  `‖E_V E_W a‖₂² ≤ p_i^{−2}‖a_{[m]∖{i}}‖₂² ≤ rP^{−1+o(1)},`
by partitioning into cosets of their sum. Thus the entire exceptional part of `a` has squared norm
at most `rP^{−1+o(1)}`, which remains true after applying the product of the operators. Off that
exceptional part the product has norm at most one, and kills the range of every selected `E_V`.
This proves (14.3), using the selection threshold for unselected `V`.
   For `g` as in (14.2),
  `⟨gf, b⟩ ≥ M(g)/2.`                                                                    (14.4)
To check this, expand the product defining `f`. In a summand averaging at the coordinates of a
nonempty set `I`, for source `x` and target `y` we need `x_i = (g^{−1}y)_i` off `I`. For the
coordinates in `I` where there is inequality, the direction is specified. For each coordinate of
equality in `I` one pays at most `P^{o(1)}` possible directions but retains the factor `1/p_i`.
Summing absolute values over all choices of directions for this `I` therefore costs at most
  `M_{I^c}(g)/q_I + ∑_{D ⊊ I} P^{o(1)} q_{I∖D}^{−1} M_{D^c}(g)/q_D.`
This is at most `(10^{−2m} + o(1))M(g)`, which proves (14.4)."

THIS FILE (Claude): Section 14.1 for any choice of directions `𝒱_i` (finite sets of directions at
the coordinates `i`), with explicit losses in place of `P^{o(1)}`, `P^{o(ϵ)}`: the function `f` and
the estimate (14.3). The bounds of (14.1) for `|f|`, the number of chosen directions and (14.4)
are in `RemovalBounds.lean`.
* `dlt`: the unit mass at `0`; `remW 𝒱 i`: the weights of `1 − ∑_{V ∈ 𝒱_i} E_V` at coordinate `i`
  (`tconv_remW`); `remKer 𝒱 s`: those of the product over `i ∈ s`; `removeAt 𝒱 s u`: the product
  applied to `u`, so that `f = removeAt 𝒱 univ a`. `removeAt_empty`, `removeAt_insert`: the product
  one coordinate at a time. `remNorm 𝒱 = ∏_i (1 + #𝒱_i)` bounds the total weight
  (`sum_abs_remKer_le`). `avgL_removeAt`: the averages commute with the product.
* **(14.3)** (`sum_sq_removeAt_univ_le`, `sum_sq_avgL_removeAt_le`,
  `sum_sq_avgL_removeAt_sel_le`): if `‖E_V E_W u‖₂² ≤ β` for any two different chosen directions
  at the same coordinate, then `‖f‖₂² ≤ ‖a‖₂² + mN⁴β`, `‖E_U f‖₂² ≤ ‖E_U a‖₂² + mN⁴β` for every
  direction `U`, and `‖E_U f‖₂² ≤ N⁴β` for a chosen `U`, with `N = remNorm 𝒱`. In place of the
  spectral decomposition: `‖(1 − ∑_V E_V)w‖₂² = ‖w‖₂² − ∑_V ‖E_Vw‖₂² + ∑_{V ≠ W} ‖E_VE_Ww‖₂²`
  (`sum_sq_tconv_remW_le`), and the product is applied one coordinate at a time.
* Two inequalities for (14.4): `|∏(x_i − y_i) − ∏x_i| ≤ ∏(x_i + y_i) − ∏x_i` for `x, y ≥ 0`
  (`abs_prod_sub_sub_le`) and `(2^m − 1)100^{−m} ≤ 1/50` (`two_pow_sub_one_mul_le`).
-/
import ArithmeticRigidity.AssertionB.LineAverages
import ArithmeticRigidity.AssertionB.AffineCorrelations

open Finset

namespace ArithmeticRigidity.AssertionB

/-- The unit mass at `0`. -/
noncomputable def dlt {𝕜 : Type*} [Zero 𝕜] [DecidableEq 𝕜] (τ : 𝕜) : ℝ := if τ = 0 then 1 else 0

theorem dlt_nonneg {𝕜 : Type*} [Zero 𝕜] [DecidableEq 𝕜] (τ : 𝕜) : 0 ≤ dlt τ := by
  unfold dlt
  split_ifs <;> norm_num

theorem sum_dlt_mul {𝕜 : Type*} [Zero 𝕜] [DecidableEq 𝕜] [Fintype 𝕜] (g : 𝕜 → ℝ) :
    ∑ τ, dlt τ * g τ = g 0 := by
  simp [dlt]

/-- `|∏(x_i − y_i) − ∏x_i| ≤ ∏(x_i + y_i) − ∏x_i` for `x, y ≥ 0`. -/
theorem abs_prod_sub_sub_le {β : Type*} (s : Finset β) {x y : β → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) :
    |∏ i ∈ s, (x i - y i) - ∏ i ∈ s, x i| ≤ ∏ i ∈ s, (x i + y i) - ∏ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj]
    have hB : 0 ≤ ∏ i ∈ s, x i := Finset.prod_nonneg (fun i _ => hx i)
    have hAC : |∏ i ∈ s, (x i - y i)| ≤ ∏ i ∈ s, (x i + y i) := by
      have h1 := abs_sub_abs_le_abs_sub (∏ i ∈ s, (x i - y i)) (∏ i ∈ s, x i)
      rw [abs_of_nonneg hB] at h1
      linarith
    have e : (x j - y j) * ∏ i ∈ s, (x i - y i) - x j * ∏ i ∈ s, x i =
        x j * (∏ i ∈ s, (x i - y i) - ∏ i ∈ s, x i) - y j * ∏ i ∈ s, (x i - y i) := by ring
    rw [e]
    calc |x j * (∏ i ∈ s, (x i - y i) - ∏ i ∈ s, x i) - y j * ∏ i ∈ s, (x i - y i)|
        ≤ |x j * (∏ i ∈ s, (x i - y i) - ∏ i ∈ s, x i)| + |y j * ∏ i ∈ s, (x i - y i)| :=
          abs_sub _ _
      _ = x j * |∏ i ∈ s, (x i - y i) - ∏ i ∈ s, x i| + y j * |∏ i ∈ s, (x i - y i)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hx j), abs_of_nonneg (hy j)]
      _ ≤ x j * (∏ i ∈ s, (x i + y i) - ∏ i ∈ s, x i) + y j * ∏ i ∈ s, (x i + y i) := by
          gcongr
          · exact hx j
          · exact hy j
      _ = (x j + y j) * ∏ i ∈ s, (x i + y i) - x j * ∏ i ∈ s, x i := by ring

/-- `(2^m − 1)100^{−m} ≤ 1/50`. -/
theorem two_pow_sub_one_mul_le (m : ℕ) : ((2 : ℝ) ^ m - 1) * (100 : ℝ)⁻¹ ^ m ≤ 1 / 50 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · norm_num
  · have h0 : (0 : ℝ) ≤ (100 : ℝ)⁻¹ ^ m := by positivity
    have h1 : ((2 : ℝ) ^ m - 1) * (100 : ℝ)⁻¹ ^ m ≤ (2 : ℝ) ^ m * (100 : ℝ)⁻¹ ^ m := by nlinarith
    have h2 : (2 : ℝ) ^ m * (100 : ℝ)⁻¹ ^ m = (1 / 50) ^ m := by
      rw [← mul_pow]
      norm_num
    have h3 : ((1 : ℝ) / 50) ^ m ≤ 1 / 50 := by
      calc ((1 : ℝ) / 50) ^ m ≤ (1 / 50) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
        _ = 1 / 50 := by norm_num
    linarith

section Removal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

variable (𝒱 : ∀ i, Finset (Finset (F i)))

/-- **The weights of `1 − ∑_{V ∈ 𝒱_i} E_V`** at coordinate `i`. -/
noncomputable def remW (i : ι) (τ : F i) : ℝ := dlt τ - ∑ L ∈ 𝒱 i, lineK L τ

/-- **The weights of `∏_{i ∈ s} (1 − ∑_{V ∈ 𝒱_i} E_V)`** on `R = ∏_i F_i`. -/
noncomputable def remKer (s : Finset ι) (t : ∀ i, F i) : ℝ :=
  ∏ i, if i ∈ s then remW 𝒱 i (t i) else dlt (t i)

/-- **`∏_{i ∈ s} (1 − ∑_{V ∈ 𝒱_i} E_V) u`**; for `s` all coordinates and `u = a` this is the
function `f` of Section 14.1. -/
noncomputable def removeAt (s : Finset ι) (u : (∀ i, F i) → ℝ) : (∀ i, F i) → ℝ :=
  tconv id (remKer 𝒱 s) u

/-- The bound `N = ∏_i (1 + #𝒱_i)` for the total weight of the product. -/
noncomputable def remNorm : ℝ := ∏ i, (1 + (#(𝒱 i) : ℝ))

omit [Fintype ι] in
theorem tconv_dlt (i : ι) (w : (∀ i, F i) → ℝ) : tconv (Pi.single i) dlt w = w := by
  funext x
  simp [tconv, dlt]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (F i)] in
theorem remW_eq (i : ι) : remW 𝒱 i = dlt - ∑ L ∈ 𝒱 i, lineK L := by
  funext τ
  simp [remW, Finset.sum_apply]

omit [Fintype ι] in
/-- `(1 − ∑_{V ∈ 𝒱_i} E_V) w = w − ∑_V E_V w`. -/
theorem tconv_remW (i : ι) (w : (∀ i, F i) → ℝ) :
    tconv (Pi.single i) (remW 𝒱 i) w = w - ∑ L ∈ 𝒱 i, avgL i L w := by
  rw [remW_eq, tconv_sub, tconv_finset_sum, tconv_dlt]
  rfl

omit [∀ i, Fintype (F i)] in
theorem remKer_empty (t : ∀ i, F i) : remKer 𝒱 ∅ t = if t = 0 then 1 else 0 := by
  by_cases ht : t = 0
  · subst ht
    simp [remKer, dlt]
  · rw [show (if t = 0 then (1 : ℝ) else 0) = 0 from by simp [ht]]
    obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
      by_contra h
      push Not at h
      exact ht (funext h)
    exact Finset.prod_eq_zero (mem_univ i) (by simp [dlt, hi])

theorem removeAt_empty (u : (∀ i, F i) → ℝ) : removeAt 𝒱 ∅ u = u := by
  funext x
  simp [removeAt, tconv, remKer_empty]

omit [∀ i, Fintype (F i)] in
theorem remKer_insert {j : ι} {s : Finset ι} (hj : j ∉ s) (τ : F j) {t : ∀ i, F i}
    (ht : t j = 0) : remKer 𝒱 (insert j s) (Pi.single j τ + t) = remW 𝒱 j τ * remKer 𝒱 s t := by
  unfold remKer
  rw [Fintype.prod_eq_mul_prod_compl j, Fintype.prod_eq_mul_prod_compl j
    (fun i => if i ∈ s then remW 𝒱 i (t i) else dlt (t i))]
  have h1 : (if j ∈ insert j s then remW 𝒱 j ((Pi.single j τ + t) j)
      else dlt ((Pi.single j τ + t) j)) = remW 𝒱 j τ := by
    simp [ht]
  have h2 : (if j ∈ s then remW 𝒱 j (t j) else dlt (t j)) = 1 := by
    simp [hj, ht, dlt]
  have h3 : ∀ i ∈ ({j}ᶜ : Finset ι), (if i ∈ insert j s then remW 𝒱 i ((Pi.single j τ + t) i)
      else dlt ((Pi.single j τ + t) i)) = (if i ∈ s then remW 𝒱 i (t i) else dlt (t i)) := by
    intro i hi
    have hij : i ≠ j := by simpa using hi
    simp [hij]
  rw [h1, h2, one_mul, Finset.prod_congr rfl h3]

/-- **The product one coordinate at a time**: for `j ∉ s`,
`∏_{i ∈ s ∪ {j}} (1 − ∑ E_V) u = (1 − ∑_{V ∈ 𝒱_j} E_V) ∏_{i ∈ s} (1 − ∑ E_V) u`. -/
theorem removeAt_insert {j : ι} {s : Finset ι} (hj : j ∉ s) (u : (∀ i, F i) → ℝ) :
    removeAt 𝒱 (insert j s) u = tconv (Pi.single j) (remW 𝒱 j) (removeAt 𝒱 s u) := by
  funext x
  simp only [removeAt, tconv, id, Finset.mul_sum]
  rw [← Finset.sum_product' (f := fun τ t => remW 𝒱 j τ * (remKer 𝒱 s t *
    u (x + Pi.single j τ + t)))]
  have hvan : ∀ p ∈ (univ : Finset (F j)) ×ˢ (univ : Finset (∀ i, F i)),
      remW 𝒱 j p.1 * (remKer 𝒱 s p.2 * u (x + Pi.single j p.1 + p.2)) ≠ 0 → p.2 j = 0 := by
    intro p _ hp
    by_contra h
    apply hp
    have h0 : remKer 𝒱 s p.2 = 0 := Finset.prod_eq_zero (mem_univ j) (by simp [hj, dlt, h])
    simp [h0]
  rw [← Finset.sum_filter_of_ne hvan]
  symm
  refine Finset.sum_nbij' (fun p => Pi.single j p.1 + p.2) (fun t => (t j, Function.update t j 0))
    ?_ ?_ ?_ ?_ ?_
  · intro p _
    exact mem_univ _
  · intro t _
    simp
  · intro p hp
    simp only [mem_filter] at hp
    refine Prod.ext ?_ ?_
    · simp [hp.2]
    · funext i
      by_cases hi : i = j
      · subst hi
        simp [hp.2]
      · simp [hi]
  · intro t _
    funext i
    by_cases hi : i = j
    · subst hi
      simp
    · simp [hi]
  · intro p hp
    simp only [mem_filter] at hp
    rw [remKer_insert 𝒱 hj p.1 hp.2, add_assoc]
    ring

theorem avgL_removeAt (i : ι) (L : Finset (F i)) (s : Finset ι) (w : (∀ i, F i) → ℝ) :
    avgL i L (removeAt 𝒱 s w) = removeAt 𝒱 s (avgL i L w) := by
  unfold avgL removeAt
  exact tconv_comm _ _ _ _ _

omit [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] in
theorem card_le_remNorm (j : ι) : (#(𝒱 j) : ℝ) ≤ remNorm 𝒱 := by
  unfold remNorm
  rw [← Finset.mul_prod_erase univ _ (mem_univ j)]
  have h1 : 1 ≤ ∏ i ∈ univ.erase j, (1 + (#(𝒱 i) : ℝ)) :=
    Finset.one_le_prod₀ (fun i _ => le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h0 : (0 : ℝ) ≤ #(𝒱 j) := Nat.cast_nonneg _
  nlinarith

omit [DecidableEq ι] [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] in
theorem one_le_remNorm : 1 ≤ remNorm 𝒱 :=
  Finset.one_le_prod₀ (fun _i _ => le_add_of_nonneg_right (Nat.cast_nonneg _))

variable [∀ i, Fact (ringChar (F i)).Prime]

omit [Fintype ι] [DecidableEq ι] in
theorem sum_abs_remW_le (i : ι) (h𝒱 : 𝒱 i ⊆ lines (F i)) :
    ∑ τ, |remW 𝒱 i τ| ≤ 1 + (#(𝒱 i) : ℝ) := by
  calc ∑ τ, |remW 𝒱 i τ| ≤ ∑ τ, (dlt τ + ∑ L ∈ 𝒱 i, lineK L τ) := by
        refine Finset.sum_le_sum (fun τ _ => ?_)
        unfold remW
        have h1 := dlt_nonneg τ
        have h2 : 0 ≤ ∑ L ∈ 𝒱 i, lineK L τ := Finset.sum_nonneg (fun L _ => lineK_nonneg L τ)
        rw [abs_le]
        constructor <;> linarith
    _ = 1 + (#(𝒱 i) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        have h1 : ∑ τ : F i, dlt τ = 1 := by simp [dlt]
        rw [h1, Finset.sum_congr rfl (fun L hL => sum_lineK (nonempty_of_mem_lines (h𝒱 hL)))]
        simp

/-- The total weight of the product over `s` is at most `N = ∏_i (1 + #𝒱_i)`. -/
theorem sum_abs_remKer_le (h𝒱 : ∀ i, 𝒱 i ⊆ lines (F i)) (s : Finset ι) :
    ∑ t, |remKer 𝒱 s t| ≤ remNorm 𝒱 := by
  have hprod : ∑ t, |remKer 𝒱 s t| =
      ∏ i, ∑ τ, |(if i ∈ s then remW 𝒱 i τ else dlt τ)| := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [remKer, Finset.abs_prod]
  rw [hprod, remNorm]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    (fun i _ => ?_)
  split_ifs
  · exact sum_abs_remW_le 𝒱 i (h𝒱 i)
  · have h1 : ∑ τ : F i, |dlt τ| = 1 := by
      simp only [abs_of_nonneg (dlt_nonneg _)]
      simp [dlt]
    rw [h1]
    have := (#(𝒱 i)).cast_nonneg (α := ℝ)
    linarith

/-- The product over `s` multiplies the sum of squares by at most `N²`. -/
theorem sum_sq_removeAt_le_norm (h𝒱 : ∀ i, 𝒱 i ⊆ lines (F i)) (s : Finset ι)
    (v : (∀ i, F i) → ℝ) : ∑ x, removeAt 𝒱 s v x ^ 2 ≤ remNorm 𝒱 ^ 2 * ∑ x, v x ^ 2 := by
  refine (sum_sq_tconv_le id (remKer 𝒱 s) v).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (sum_abs_remKer_le 𝒱 h𝒱 s) 2)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- `‖E_L w‖₂² = ⟨w, E_L w⟩` for a direction `L`. -/
theorem sum_sq_avgL_eq {i : ι} {L : Finset (F i)} (hL : L ∈ lines (F i)) (w : (∀ i, F i) → ℝ) :
    ∑ x, avgL i L w x ^ 2 = ∑ x, w x * avgL i L w x := by
  calc ∑ x, avgL i L w x ^ 2 = ∑ x, avgL i L w x * avgL i L w x := by simp only [pow_two]
    _ = ∑ x, w x * avgL i L (avgL i L w) x := sum_avgL_mul hL _ _
    _ = ∑ x, w x * avgL i L w x := by rw [avgL_avgL hL]

/-- **One coordinate of (14.3)**:
`‖(1 − ∑_V E_V)w‖₂² ≤ ‖w‖₂² + ∑_{V ≠ W} ‖E_VE_Ww‖₂²`, from
`‖(1 − ∑_V E_V)w‖₂² = ‖w‖₂² − ∑_V ‖E_Vw‖₂² + ∑_{V ≠ W} ‖E_VE_Ww‖₂²`. -/
theorem sum_sq_tconv_remW_le (i : ι) (h𝒱 : 𝒱 i ⊆ lines (F i)) (w : (∀ i, F i) → ℝ) :
    ∑ x, tconv (Pi.single i) (remW 𝒱 i) w x ^ 2 ≤
      ∑ x, w x ^ 2 + ∑ L ∈ 𝒱 i, ∑ L' ∈ (𝒱 i).erase L, ∑ x, avgL i L (avgL i L' w) x ^ 2 := by
  rw [tconv_remW]
  simp only [Pi.sub_apply, Finset.sum_apply]
  have hsq : ∀ L ∈ 𝒱 i, ∀ L' ∈ 𝒱 i,
      ∑ x, avgL i L w x * avgL i L' w x = ∑ x, avgL i L (avgL i L' w) x ^ 2 := by
    intro L hL L' hL'
    have hL1 := h𝒱 hL
    have hL2 := h𝒱 hL'
    have hc : avgL i L (avgL i L' w) = avgL i L' (avgL i L w) := by
      unfold avgL
      exact tconv_comm _ _ _ _ _
    have e1 : ∑ x, avgL i L w x * avgL i L' w x = ∑ x, w x * avgL i L (avgL i L' w) x :=
      sum_avgL_mul hL1 w _
    have e2 : ∑ x, avgL i L (avgL i L' w) x ^ 2 = ∑ x, w x * avgL i L (avgL i L' w) x := by
      calc ∑ x, avgL i L (avgL i L' w) x ^ 2
          = ∑ x, avgL i L (avgL i L' w) x * avgL i L (avgL i L' w) x := by simp only [pow_two]
        _ = ∑ x, avgL i L' w x * avgL i L (avgL i L (avgL i L' w)) x := sum_avgL_mul hL1 _ _
        _ = ∑ x, avgL i L' w x * avgL i L' (avgL i L w) x := by rw [avgL_avgL hL1, hc]
        _ = ∑ x, w x * avgL i L' (avgL i L' (avgL i L w)) x := sum_avgL_mul hL2 _ _
        _ = ∑ x, w x * avgL i L (avgL i L' w) x := by rw [avgL_avgL hL2, hc]
    rw [e1, e2]
  have hwA : ∀ L ∈ 𝒱 i, ∑ x, w x * avgL i L w x = ∑ x, avgL i L w x ^ 2 :=
    fun L hL => (sum_sq_avgL_eq (h𝒱 hL) w).symm
  have hsplit : ∀ L ∈ 𝒱 i, ∑ L' ∈ 𝒱 i, ∑ x, avgL i L (avgL i L' w) x ^ 2 =
      ∑ x, avgL i L w x ^ 2 + ∑ L' ∈ (𝒱 i).erase L, ∑ x, avgL i L (avgL i L' w) x ^ 2 := by
    intro L hL
    rw [← Finset.add_sum_erase _ (fun L' => ∑ x, avgL i L (avgL i L' w) x ^ 2) hL,
      avgL_avgL (h𝒱 hL)]
  have hexp : ∑ x, (w x - ∑ L ∈ 𝒱 i, avgL i L w x) ^ 2 =
      ∑ x, w x ^ 2 - 2 * ∑ L ∈ 𝒱 i, ∑ x, w x * avgL i L w x +
        ∑ L ∈ 𝒱 i, ∑ L' ∈ 𝒱 i, ∑ x, avgL i L w x * avgL i L' w x := by
    have h1 : ∀ x, (w x - ∑ L ∈ 𝒱 i, avgL i L w x) ^ 2 = w x ^ 2 -
        2 * ∑ L ∈ 𝒱 i, w x * avgL i L w x +
          ∑ L ∈ 𝒱 i, ∑ L' ∈ 𝒱 i, avgL i L w x * avgL i L' w x := by
      intro x
      rw [← Finset.mul_sum, ← Finset.sum_mul_sum]
      ring
    have h2 : ∑ x, ∑ L ∈ 𝒱 i, w x * avgL i L w x = ∑ L ∈ 𝒱 i, ∑ x, w x * avgL i L w x :=
      Finset.sum_comm
    have h3 : ∑ x, ∑ L ∈ 𝒱 i, ∑ L' ∈ 𝒱 i, avgL i L w x * avgL i L' w x =
        ∑ L ∈ 𝒱 i, ∑ L' ∈ 𝒱 i, ∑ x, avgL i L w x * avgL i L' w x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun L _ => Finset.sum_comm)
    rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, h2, h3]
  rw [hexp, Finset.sum_congr rfl hwA,
    Finset.sum_congr rfl (fun L hL => Finset.sum_congr rfl (hsq L hL)),
    Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have h0 : 0 ≤ ∑ L ∈ 𝒱 i, ∑ x, avgL i L w x ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  linarith

/-- **(14.3) over the coordinates of `s`**: if `‖E_VE_Wu‖₂² ≤ β` for any two different chosen
directions at the same coordinate, the product over `s` adds at most `#𝒱_j² N² β` to `‖u‖₂²` for
each `j ∈ s`. -/
theorem sum_sq_removeAt_le (h𝒱 : ∀ i, 𝒱 i ⊆ lines (F i)) (u : (∀ i, F i) → ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∀ L ∈ 𝒱 i, ∀ L' ∈ 𝒱 i, L ≠ L' → ∑ x, avgL i L (avgL i L' u) x ^ 2 ≤ β)
    (s : Finset ι) :
    ∑ x, removeAt 𝒱 s u x ^ 2 ≤
      ∑ x, u x ^ 2 + ∑ j ∈ s, (#(𝒱 j) : ℝ) ^ 2 * remNorm 𝒱 ^ 2 * β := by
  induction s using Finset.induction_on with
  | empty => simp [removeAt_empty]
  | insert j s hj ih =>
    rw [removeAt_insert 𝒱 hj, Finset.sum_insert hj]
    refine (sum_sq_tconv_remW_le 𝒱 j (h𝒱 j) _).trans ?_
    have hterm : ∀ L ∈ 𝒱 j, ∀ L' ∈ (𝒱 j).erase L,
        ∑ x, avgL j L (avgL j L' (removeAt 𝒱 s u)) x ^ 2 ≤ remNorm 𝒱 ^ 2 * β := by
      intro L hL L' hL'
      rw [avgL_removeAt, avgL_removeAt]
      refine (sum_sq_removeAt_le_norm 𝒱 h𝒱 s _).trans ?_
      exact mul_le_mul_of_nonneg_left
        (hβ j L hL L' (Finset.mem_of_mem_erase hL') (Finset.ne_of_mem_erase hL').symm)
        (sq_nonneg _)
    have hstep : ∑ L ∈ 𝒱 j, ∑ L' ∈ (𝒱 j).erase L,
        ∑ x, avgL j L (avgL j L' (removeAt 𝒱 s u)) x ^ 2 ≤
          (#(𝒱 j) : ℝ) ^ 2 * remNorm 𝒱 ^ 2 * β := by
      calc _ ≤ ∑ L ∈ 𝒱 j, ∑ L' ∈ (𝒱 j).erase L, remNorm 𝒱 ^ 2 * β :=
            Finset.sum_le_sum (fun L hL => Finset.sum_le_sum (fun L' hL' => hterm L hL L' hL'))
        _ ≤ ∑ L ∈ 𝒱 j, (#(𝒱 j) : ℝ) * (remNorm 𝒱 ^ 2 * β) := by
            refine Finset.sum_le_sum (fun L _ => ?_)
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 Finset.card_erase_le) (by positivity)
        _ = (#(𝒱 j) : ℝ) ^ 2 * remNorm 𝒱 ^ 2 * β := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
    linarith

/-- **(14.3), first half**: `‖f‖₂² ≤ ‖a‖₂² + mN⁴β` (here for any `u` in place of `a`). -/
theorem sum_sq_removeAt_univ_le (h𝒱 : ∀ i, 𝒱 i ⊆ lines (F i)) (u : (∀ i, F i) → ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∀ L ∈ 𝒱 i, ∀ L' ∈ 𝒱 i, L ≠ L' → ∑ x, avgL i L (avgL i L' u) x ^ 2 ≤ β) :
    ∑ x, removeAt 𝒱 univ u x ^ 2 ≤ ∑ x, u x ^ 2 + Fintype.card ι * remNorm 𝒱 ^ 4 * β := by
  refine (sum_sq_removeAt_le 𝒱 h𝒱 u hβ0 hβ univ).trans ?_
  have hj : ∀ j, (#(𝒱 j) : ℝ) ^ 2 * remNorm 𝒱 ^ 2 * β ≤ remNorm 𝒱 ^ 4 * β := by
    intro j
    have h1 : (#(𝒱 j) : ℝ) ^ 2 ≤ remNorm 𝒱 ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (card_le_remNorm 𝒱 j) 2
    calc (#(𝒱 j) : ℝ) ^ 2 * remNorm 𝒱 ^ 2 * β ≤ remNorm 𝒱 ^ 2 * remNorm 𝒱 ^ 2 * β := by
          gcongr
      _ = remNorm 𝒱 ^ 4 * β := by ring
  have hs : ∑ j, (#(𝒱 j) : ℝ) ^ 2 * remNorm 𝒱 ^ 2 * β ≤ ∑ _j : ι, remNorm 𝒱 ^ 4 * β :=
    Finset.sum_le_sum (fun j _ => hj j)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  linarith

/-- **(14.3), second half, any direction**: `‖E_U f‖₂² ≤ ‖E_U a‖₂² + mN⁴β`; for an unselected
`U` the selection threshold bounds `‖E_U a‖₂²`. -/
theorem sum_sq_avgL_removeAt_le (h𝒱 : ∀ i, 𝒱 i ⊆ lines (F i)) {i : ι} {U : Finset (F i)}
    (hU : U ∈ lines (F i)) (u : (∀ i, F i) → ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∀ L ∈ 𝒱 i, ∀ L' ∈ 𝒱 i, L ≠ L' → ∑ x, avgL i L (avgL i L' u) x ^ 2 ≤ β) :
    ∑ x, avgL i U (removeAt 𝒱 univ u) x ^ 2 ≤
      ∑ x, avgL i U u x ^ 2 + Fintype.card ι * remNorm 𝒱 ^ 4 * β := by
  rw [avgL_removeAt]
  refine sum_sq_removeAt_univ_le 𝒱 h𝒱 _ hβ0 (fun j L hL L' hL' hne => ?_)
  have hc : avgL j L (avgL j L' (avgL i U u)) = avgL i U (avgL j L (avgL j L' u)) := by
    unfold avgL
    rw [tconv_comm (Pi.single j) (Pi.single i) (lineK L') (lineK U),
      tconv_comm (Pi.single j) (Pi.single i) (lineK L) (lineK U)]
  rw [hc]
  exact (sum_sq_avgL_le i (nonempty_of_mem_lines hU) _).trans (hβ j L hL L' hL' hne)

/-- **(14.3), second half, a chosen direction**: `‖E_U f‖₂² ≤ N⁴β`, since
`E_U(1 − ∑_{V ∈ 𝒱_i} E_V) = −∑_{V ≠ U} E_UE_V`. -/
theorem sum_sq_avgL_removeAt_sel_le (h𝒱 : ∀ i, 𝒱 i ⊆ lines (F i)) {i : ι} {U : Finset (F i)}
    (hU : U ∈ 𝒱 i) (u : (∀ i, F i) → ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∀ L ∈ 𝒱 i, ∀ L' ∈ 𝒱 i, L ≠ L' → ∑ x, avgL i L (avgL i L' u) x ^ 2 ≤ β) :
    ∑ x, avgL i U (removeAt 𝒱 univ u) x ^ 2 ≤ remNorm 𝒱 ^ 4 * β := by
  have hT := removeAt_insert 𝒱 (Finset.notMem_erase i univ) u
  rw [Finset.insert_erase (mem_univ i)] at hT
  have hE : avgL i U (removeAt 𝒱 univ u) =
      -∑ L ∈ (𝒱 i).erase U, avgL i L (avgL i U (removeAt 𝒱 (univ.erase i) u)) := by
    rw [hT]
    have hc : avgL i U (tconv (Pi.single i) (remW 𝒱 i) (removeAt 𝒱 (univ.erase i) u)) =
        tconv (Pi.single i) (remW 𝒱 i) (avgL i U (removeAt 𝒱 (univ.erase i) u)) := by
      unfold avgL
      exact tconv_comm _ _ _ _ _
    rw [hc, tconv_remW, ← Finset.add_sum_erase _
      (fun L => avgL i L (avgL i U (removeAt 𝒱 (univ.erase i) u))) hU, avgL_avgL (h𝒱 i hU)]
    abel
  rw [hE]
  simp only [Pi.neg_apply, Finset.sum_apply, neg_sq]
  have hterm : ∀ L ∈ (𝒱 i).erase U,
      ∑ x, avgL i L (avgL i U (removeAt 𝒱 (univ.erase i) u)) x ^ 2 ≤ remNorm 𝒱 ^ 2 * β := by
    intro L hL
    rw [avgL_removeAt, avgL_removeAt]
    refine (sum_sq_removeAt_le_norm 𝒱 h𝒱 _ _).trans ?_
    exact mul_le_mul_of_nonneg_left
      (hβ i L (Finset.mem_of_mem_erase hL) U hU (Finset.ne_of_mem_erase hL)) (sq_nonneg _)
  have hcard : (#((𝒱 i).erase U) : ℝ) ≤ remNorm 𝒱 :=
    (Nat.cast_le.2 Finset.card_erase_le).trans (card_le_remNorm 𝒱 i)
  have hN0 : 0 ≤ remNorm 𝒱 := le_trans zero_le_one (one_le_remNorm 𝒱)
  calc ∑ x, (∑ L ∈ (𝒱 i).erase U, avgL i L (avgL i U (removeAt 𝒱 (univ.erase i) u)) x) ^ 2
      ≤ ∑ x, (#((𝒱 i).erase U) : ℝ) *
          ∑ L ∈ (𝒱 i).erase U, avgL i L (avgL i U (removeAt 𝒱 (univ.erase i) u)) x ^ 2 :=
        Finset.sum_le_sum (fun x _ => sq_sum_le_card_mul_sum_sq)
    _ = (#((𝒱 i).erase U) : ℝ) *
          ∑ L ∈ (𝒱 i).erase U, ∑ x, avgL i L (avgL i U (removeAt 𝒱 (univ.erase i) u)) x ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (#((𝒱 i).erase U) : ℝ) * ∑ _L ∈ (𝒱 i).erase U, remNorm 𝒱 ^ 2 * β :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Nat.cast_nonneg _)
    _ = (#((𝒱 i).erase U) : ℝ) * (#((𝒱 i).erase U) : ℝ) * (remNorm 𝒱 ^ 2 * β) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ remNorm 𝒱 * remNorm 𝒱 * (remNorm 𝒱 ^ 2 * β) := by
        gcongr
    _ = remNorm 𝒱 ^ 4 * β := by ring

end Removal

end ArithmeticRigidity.AssertionB
