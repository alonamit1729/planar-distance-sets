/-
Lifting the motion equation: Section 22.4 of Price's manuscript (Hexagon 2612.03581v1).

"For fixed offsets `s, t ∈ A − A`, consider

  `w = t + αy = u(s + αx) = uv`,  `v, w ∈ U ∖ {0}`,   (22.6)

with `|x_i|, |y_i| ≤ 4M_i` integral, for all middle rotations satisfying (22.3). [...] If just
one rotation occurs, the number of possible `v`'s is at most `n exp(O(R^0.01) − cF₀/d)` by
(22.4) on `U`, since `U` has log doubling `O(κ)` by (5.2) and the longest progression in `B`
suffices.

If two distinct rotations `u₁, u₂` occur, take one witness `x⁽ʲ⁾, y⁽ʲ⁾` for each. Set

  `c = (y⁽¹⁾ − y⁽²⁾ − u₁x⁽¹⁾ + u₂x⁽²⁾) / (u₁ − u₂)`,  `c′ = u₁(c + x⁽¹⁾) − y⁽¹⁾`.

Then `s = αc`, `t = αc′`. There is a common integer `1 ≤ m₀ ≤ e^{R³}` putting `c, c′` in
`𝒪_E^r` on multiplication, with the resulting entries bounded by `e^{R³}M_i` in coordinate `i`
at every embedding. Indeed the rotations are cleared by their denominator norms, and the
inverse of their cleared nonzero difference by its norm. [...] For every solution of (22.6)
with these offsets,

  `[c′ + y] = u[c + x]`   (22.7)

in `W_*`. The equality holds upon evaluation, and clearing the relation, also clearing `u`,
gives integral coefficients within the bounds defining `N_H`."

Here `E` is a number field, `α : E^r → K` is `E`-linear, and `W_* = E^r / N_H`, so (22.7) says
that `c′ + y − u(c + x)` lies in `N_H` (`relSpan α M H` of `ModuleOverE.lean`).

* `card_filter_mul_mem_le_of_height`: one rotation. For `U = P − P` with `|U| ≤ e^κ n`, a
  progression of length `N` in `2U` and `h(u), log N ≥ F₀`, at most
  `n exp(11κ − F₀/(14d))` elements `v ∈ U` have `uv ∈ U`.
* `card_filter_mul_mem_le_of_progression`: the same for the progression `B ⊆ 2U` of (22.1),
  whose longest direction supplies the progression (`exists_long_direction`).
* `liftC`, `liftC'`: the vectors `c`, `c′`.
* `offsets_eq_of_witnesses`: `s = αc` and `t = αc′`.
* `ClearedBy u Q` (from `ModuleOverE.lean`): `u` has an integer denominator at most `Q` and
  conjugates at most `Q` in absolute value, as a rotation of height at most `log Q` has.
* `exists_cofactor`: a nonzero integer of `E` with conjugates at most `B` divides a positive
  integer `n₀ ≤ B^d`, with a cofactor whose conjugates are at most `B^{d−1}`.
* `exists_clearing`: the integer `m₀ ≤ Q (2Q³)^d`, with the entries of `m₀c` and `m₀c′`
  bounded by `8Q (2Q³)^d M_i` and `16Q² (2Q³)^d M_i`.
* `exists_clearing_explicit`: for `4d + 3 ≤ R` and `Q = e^{R²}`, all three are at most
  `e^{R³}`, as in the manuscript.
* `lift_mem_relSpan`: the last step, for `R ≥ 2` and `H ≥ e^{R⁵}`.
* `lifted_motion_equation`: equation (22.7); `lifted_motion_equation_quotient`: the same as an
  equality of classes in `E^r / N_H`.
* `lifted_motion_equation_of_height`: the same in the words of the manuscript, for integer
  vectors and rotations of height at most `R²` in a number field containing `E`.
-/
import ArithmeticRigidity.AssertionB.ModuleOverE

open Finset
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

/-! ### One rotation -/

section OneRotation

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

/-- Estimate (22.4) on `U = P − P`: if `|U| ≤ e^κ |P|` and `2U` contains a progression of
length `N`, then for `u ≠ 0` at most
`|P| exp(9κ + (15/7) log 2 − min(log N, h(u)) / (14d))` elements `v ∈ U` have `uv ∈ U`. -/
theorem card_filter_mul_mem_le {P : Finset K} {u : K} (hu : u ≠ 0) {a s : K} {N : ℕ} {κ : ℝ}
    (hκ : (#(P - P) : ℝ) ≤ Real.exp κ * #P) (hs : s ≠ 0) (hN : 1 ≤ N)
    (hprog : ∀ k < N, a + (k : K) * s ∈ (P - P) + (P - P)) :
    (#((P - P).filter (fun v => u * v ∈ P - P)) : ℝ) ≤
      #P * Real.exp (9 * κ + 15 / 7 * Real.log 2
        - min (Real.log N) (rotHeight K u) / (14 * finrank ℚ K)) := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  have hb := card_sub_sub_sub_le hP hκ
  have hprog' : ∀ k < N,
      a + (k : K) * s ∈ ((P - P) - (P - P)) + ((P - P) - (P - P)) := by
    intro k hk
    obtain ⟨y, hy, z, hz, hyz⟩ := mem_add.1 (hprog k hk)
    obtain ⟨p, hp⟩ := hP
    have h0 : (0 : K) ∈ P - P := mem_sub.2 ⟨p, hp, p, hp, sub_self p⟩
    rw [← hyz]
    exact add_mem_add (mem_sub.2 ⟨y, hy, 0, h0, sub_zero y⟩)
      (mem_sub.2 ⟨z, hz, 0, h0, sub_zero z⟩)
  have h2 := overlap_le_of_height (V := P - P) u 0 hb hs hN hprog'
  simp only [add_zero] at h2
  have h1 : #((P - P).filter (fun v => u * v ∈ P - P)) ≤
      #((P - P) ∩ (P - P).image (fun x => u * x)) := by
    have hsub : ((P - P).filter (fun v => u * v ∈ P - P)).image (fun x => u * x) ⊆
        (P - P) ∩ (P - P).image (fun x => u * x) := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
      rw [mem_filter] at hv
      exact mem_inter.2 ⟨hv.2, mem_image_of_mem _ hv.1⟩
    calc #((P - P).filter (fun v => u * v ∈ P - P))
        = #(((P - P).filter (fun v => u * v ∈ P - P)).image (fun x => u * x)) :=
          (card_image_of_injective _ (mul_right_injective₀ hu)).symm
      _ ≤ _ := card_le_card hsub
  set m := min (Real.log N) (rotHeight K u) / (14 * finrank ℚ K) with hm
  calc (#((P - P).filter (fun v => u * v ∈ P - P)) : ℝ)
      ≤ #((P - P) ∩ (P - P).image (fun x => u * x)) := by exact_mod_cast h1
    _ ≤ #(P - P) * Real.exp (2 * (4 * κ) + 15 / 7 * Real.log 2 - m) := h2
    _ ≤ (Real.exp κ * #P) * Real.exp (2 * (4 * κ) + 15 / 7 * Real.log 2 - m) := by gcongr
    _ = #P * Real.exp (9 * κ + 15 / 7 * Real.log 2 - m) := by
        rw [mul_comm (Real.exp κ), mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- **Section 22.4 of the manuscript, one rotation.** If a single rotation `u` of height at
least `F₀` occurs in (22.6), the possible `v` lie in `{v ∈ U : uv ∈ U}`, of size at most
`n exp(11κ − F₀ / (14d))`. Here `κ ≥ 1`, `|U| ≤ e^κ n`, and `2U` contains a progression
of length `N` with `log N ≥ F₀`. -/
theorem card_filter_mul_mem_le_of_height {P : Finset K} {u : K} (hu : u ≠ 0) {a s : K}
    {N : ℕ} {κ F₀ : ℝ} (hκ1 : 1 ≤ κ) (hκ : (#(P - P) : ℝ) ≤ Real.exp κ * #P) (hs : s ≠ 0)
    (hN : 1 ≤ N) (hprog : ∀ k < N, a + (k : K) * s ∈ (P - P) + (P - P))
    (hF : F₀ ≤ rotHeight K u) (hNF : F₀ ≤ Real.log N) :
    (#((P - P).filter (fun v => u * v ∈ P - P)) : ℝ) ≤
      #P * Real.exp (11 * κ - F₀ / (14 * finrank ℚ K)) := by
  refine (card_filter_mul_mem_le hu hκ hs hN hprog).trans ?_
  have hd : (0 : ℝ) < 14 * finrank ℚ K := by
    have : 0 < finrank ℚ K := finrank_pos
    positivity
  have hmin : F₀ ≤ min (Real.log N) (rotHeight K u) := le_min hNF hF
  have hdiv := div_le_div_of_nonneg_right hmin hd.le
  have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  gcongr
  linarith

/-- "The longest progression in `B` suffices": a box with `∏_i (2M_i + 1) ≥ X` has a
direction with `(2M_i + 1)^r ≥ X`. -/
theorem exists_long_direction {ι : Type*} [Fintype ι] [Nonempty ι] (M : ι → ℕ) {X : ℝ}
    (hX : X ≤ ∏ i, (2 * (M i : ℝ) + 1)) :
    ∃ i, X ≤ (2 * (M i : ℝ) + 1) ^ Fintype.card ι := by
  obtain ⟨i, hi⟩ := Finite.exists_max M
  refine ⟨i, hX.trans ?_⟩
  calc ∏ j, (2 * (M j : ℝ) + 1) ≤ ∏ _j : ι, (2 * (M i : ℝ) + 1) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => by
          have h : (M j : ℝ) ≤ M i := by exact_mod_cast hi j
          linarith)
    _ = (2 * (M i : ℝ) + 1) ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]

/-- **Section 22.4, one rotation, for the progression of (22.1).** Let the progression
`B = {∑_i x_i β_i : |x_i| ≤ M_i}` lie in `2U`, with `r ≥ 1` nonzero directions `β_i`, and let
`X ≤ ∏_i (2M_i + 1)` (for instance `X = |B|`) have `log X ≥ r F₀`. Then for a rotation `u`
of height at least `F₀` at most `n exp(11κ − F₀ / (14d))` elements `v ∈ U` have `uv ∈ U`. -/
theorem card_filter_mul_mem_le_of_progression {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Finset K} {u : K} (hu : u ≠ 0) {β : ι → K} {M : ι → ℕ} (hβ : ∀ i, β i ≠ 0)
    (hB : ∀ x : ι → ℤ, (∀ i, |x i| ≤ M i) → ∑ i, (x i : K) * β i ∈ (P - P) + (P - P))
    {κ F₀ X : ℝ} (hκ1 : 1 ≤ κ) (hκ : (#(P - P) : ℝ) ≤ Real.exp κ * #P) (hX0 : 0 < X)
    (hX : X ≤ ∏ i, (2 * (M i : ℝ) + 1)) (hXF : F₀ * Fintype.card ι ≤ Real.log X)
    (hF : F₀ ≤ rotHeight K u) :
    (#((P - P).filter (fun v => u * v ∈ P - P)) : ℝ) ≤
      #P * Real.exp (11 * κ - F₀ / (14 * finrank ℚ K)) := by
  obtain ⟨i, hi⟩ := exists_long_direction M hX
  set N : ℕ := 2 * M i + 1 with hN
  have hNr : (N : ℝ) = 2 * (M i : ℝ) + 1 := by
    rw [hN]
    push_cast
    ring
  have hr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hlog : F₀ ≤ Real.log N := by
    have h1 : Real.log X ≤ Real.log ((2 * (M i : ℝ) + 1) ^ Fintype.card ι) :=
      Real.log_le_log hX0 hi
    rw [Real.log_pow] at h1
    have h2 : F₀ * Fintype.card ι ≤ Real.log (2 * (M i : ℝ) + 1) * Fintype.card ι := by
      rw [mul_comm (Real.log _)]
      exact hXF.trans h1
    rw [hNr]
    exact le_of_mul_le_mul_right h2 hr
  refine card_filter_mul_mem_le_of_height hu (a := -(M i : K) * β i) (s := β i) (N := N)
    hκ1 hκ (hβ i) (by omega) ?_ hF hlog
  intro k hk
  classical
  have hx : ∀ j, |(Pi.single i ((k : ℤ) - M i) : ι → ℤ) j| ≤ M j := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, abs_le]
      constructor <;> omega
    · rw [Pi.single_eq_of_ne hj]
      simp
  have hsum : ∑ j, ((Pi.single i ((k : ℤ) - M i) : ι → ℤ) j : K) * β j =
      -(M i : K) * β i + (k : K) * β i := by
    rw [Fintype.sum_eq_single i (fun j hj => by rw [Pi.single_eq_of_ne hj]; simp),
      Pi.single_eq_same]
    push_cast
    ring
  rw [← hsum]
  exact hB _ hx

end OneRotation

/-! ### Two rotations: the offsets -/

section TwoRotations

variable {E V W : Type*} [Field E] [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]

/-- The vector `c = (y⁽¹⁾ − y⁽²⁾ − u₁x⁽¹⁾ + u₂x⁽²⁾) / (u₁ − u₂)` of Section 22.4. -/
def liftC (u₁ u₂ : E) (x₁ y₁ x₂ y₂ : V) : V :=
  (u₁ - u₂)⁻¹ • (y₁ - y₂ - u₁ • x₁ + u₂ • x₂)

/-- The vector `c′ = u₁(c + x⁽¹⁾) − y⁽¹⁾` of Section 22.4. -/
def liftC' (u₁ u₂ : E) (x₁ y₁ x₂ y₂ : V) : V :=
  u₁ • (liftC u₁ u₂ x₁ y₁ x₂ y₂ + x₁) - y₁

/-- **Section 22.4: `s = αc` and `t = αc′`.** Two witnesses of the motion equation (22.6)
with distinct rotations determine the offsets. -/
theorem offsets_eq_of_witnesses (α : V →ₗ[E] W) {u₁ u₂ : E} (hu : u₁ ≠ u₂) {s t : W}
    {x₁ y₁ x₂ y₂ : V} (h₁ : t + α y₁ = u₁ • (s + α x₁)) (h₂ : t + α y₂ = u₂ • (s + α x₂)) :
    s = α (liftC u₁ u₂ x₁ y₁ x₂ y₂) ∧ t = α (liftC' u₁ u₂ x₁ y₁ x₂ y₂) := by
  have hne : u₁ - u₂ ≠ 0 := sub_ne_zero.2 hu
  have hs' : (u₁ - u₂) • s = α (y₁ - y₂ - u₁ • x₁ + u₂ • x₂) := by
    have e1 : α y₁ = u₁ • (s + α x₁) - t := by rw [← h₁]; abel
    have e2 : α y₂ = u₂ • (s + α x₂) - t := by rw [← h₂]; abel
    simp only [map_sub, map_add, map_smul, sub_smul]
    rw [e1, e2, smul_add, smul_add]
    abel
  have hs : s = α (liftC u₁ u₂ x₁ y₁ x₂ y₂) := by
    rw [liftC, map_smul, ← hs', inv_smul_smul₀ hne]
  refine ⟨hs, ?_⟩
  rw [liftC', map_sub, map_smul, map_add, ← hs, ← h₁]
  abel

/-- "The equality holds upon evaluation": for a further solution `t + αy = u(s + αx)` of
(22.6) with the same offsets, `α(c′ + y − u(c + x)) = 0`. -/
theorem eval_lift_eq_zero (α : V →ₗ[E] W) {u₁ u₂ : E} (hu : u₁ ≠ u₂) {s t : W}
    {x₁ y₁ x₂ y₂ : V} (h₁ : t + α y₁ = u₁ • (s + α x₁)) (h₂ : t + α y₂ = u₂ • (s + α x₂))
    {u : E} {x y : V} (h : t + α y = u • (s + α x)) :
    α (liftC' u₁ u₂ x₁ y₁ x₂ y₂ + y - u • (liftC u₁ u₂ x₁ y₁ x₂ y₂ + x)) = 0 := by
  obtain ⟨hs, ht⟩ := offsets_eq_of_witnesses α hu h₁ h₂
  rw [map_sub, map_add, map_smul, map_add, ← hs, ← ht, h]
  exact sub_self _

end TwoRotations

section Coordinates

variable {E ι : Type*} [Field E]

theorem liftC_apply (u₁ u₂ : E) (x₁ y₁ x₂ y₂ : ι → E) (i : ι) :
    liftC u₁ u₂ x₁ y₁ x₂ y₂ i = (u₁ - u₂)⁻¹ * (y₁ i - y₂ i - u₁ * x₁ i + u₂ * x₂ i) := by
  simp [liftC]

theorem liftC'_apply (u₁ u₂ : E) (x₁ y₁ x₂ y₂ : ι → E) (i : ι) :
    liftC' u₁ u₂ x₁ y₁ x₂ y₂ i = u₁ * (liftC u₁ u₂ x₁ y₁ x₂ y₂ i + x₁ i) - y₁ i := by
  simp only [liftC', Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]

/-- An integer vector, read in `E^r`. -/
def intVec (E : Type*) [Field E] (x : ι → ℤ) : ι → E := fun i => (x i : E)

/-- An integer vector with `|x_i| ≤ b_i` has entries in `𝒪_E` and conjugates at most `b_i`. -/
theorem intBounded_intVec {x : ι → ℤ} {b : ι → ℝ} (h : ∀ i, |(x i : ℝ)| ≤ b i) :
    IntBounded (intVec E x) b := fun i =>
  ⟨isIntegral_intCast (x i), fun σ => by
    rw [intVec, map_intCast, Complex.norm_intCast]
    exact h i⟩

end Coordinates

/-! ### Two rotations: clearing denominators -/

section Clearing

open NumberField Module

variable {E : Type*} [Field E] [NumberField E]

/-- The norm of the ideal generated by an integer `δ` of `E` is the product of the absolute
values of the conjugates of `δ`. -/
theorem natCast_absNorm_span_singleton (δ : 𝓞 E) :
    ((Ideal.absNorm (Ideal.span {δ}) : ℕ) : ℝ) = ∏ σ : E →+* ℂ, ‖σ (δ : E)‖ := by
  rw [Ideal.absNorm_span_singleton]
  have h1 : algebraMap ℚ ℂ (Algebra.norm ℚ (δ : E)) = ∏ σ : E →ₐ[ℚ] ℂ, σ (δ : E) :=
    Algebra.norm_eq_prod_embeddings ℚ ℂ _
  have h2 : ∏ σ : E →+* ℂ, ‖σ (δ : E)‖ = ∏ σ : E →ₐ[ℚ] ℂ, ‖σ (δ : E)‖ :=
    Fintype.prod_equiv (RingHom.equivRatAlgHom E ℂ) _ _ (fun σ => rfl)
  rw [h2, ← norm_prod, ← h1, ← Algebra.coe_norm_int]
  simp [Nat.cast_natAbs]

/-- A nonzero integer `δ` of `E` whose conjugates are at most `B` in absolute value divides a
positive integer `n₀ ≤ B^d`, where `d = [E : ℚ]`, and the conjugates of the cofactor
`δ′ = n₀ / δ`, again an integer of `E`, are at most `B^{d−1}` in absolute value. -/
theorem exists_cofactor {δ : E} (hint : IsIntegral ℤ δ) (h0 : δ ≠ 0) {B : ℝ}
    (hB : ∀ σ : E →+* ℂ, ‖σ δ‖ ≤ B) :
    ∃ (n₀ : ℕ) (δ' : E), 1 ≤ n₀ ∧ (n₀ : ℝ) ≤ B ^ finrank ℚ E ∧ IsIntegral ℤ δ' ∧
      (n₀ : E) = δ * δ' ∧ ∀ σ : E →+* ℂ, ‖σ δ'‖ ≤ B ^ (finrank ℚ E - 1) := by
  classical
  set δ₀ : 𝓞 E := ⟨δ, hint⟩ with hδ₀
  have hδ₀c : (δ₀ : E) = δ := rfl
  have hδ₀0 : δ₀ ≠ 0 := by
    intro h
    apply h0
    rw [← hδ₀c, h]
    rfl
  set n₀ : ℕ := Ideal.absNorm (Ideal.span {δ₀}) with hn₀
  have hn₀0 : n₀ ≠ 0 := fun h =>
    hδ₀0 (Ideal.span_singleton_eq_bot.1 (Ideal.absNorm_eq_zero_iff.1 h))
  obtain ⟨δ₁, hδ₁⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {δ₀}))
  have hprod : (n₀ : ℝ) = ∏ σ : E →+* ℂ, ‖σ δ‖ := natCast_absNorm_span_singleton δ₀
  have heq : (n₀ : E) = δ * (δ₁ : E) := by
    have h := congrArg (algebraMap (𝓞 E) E) hδ₁
    rw [map_natCast, map_mul] at h
    exact h
  refine ⟨n₀, (δ₁ : E), Nat.one_le_iff_ne_zero.2 hn₀0, ?_, RingOfIntegers.isIntegral_coe δ₁,
    heq, fun σ => ?_⟩
  · rw [hprod, ← NumberField.Embeddings.card E ℂ, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun σ _ => norm_nonneg _) (fun σ _ => hB σ)
  · have hσ0 : ‖σ δ‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero σ).2 h0)
    have h1 : (n₀ : ℝ) = ‖σ δ‖ * ‖σ (δ₁ : E)‖ := by
      have h := congrArg (fun z : E => ‖σ z‖) heq
      simpa [map_mul, norm_mul] using h
    have h2 : ‖σ δ‖ * ∏ σ' ∈ (univ : Finset (E →+* ℂ)).erase σ, ‖σ' δ‖ = (n₀ : ℝ) := by
      rw [hprod]
      exact Finset.mul_prod_erase univ (fun σ' : E →+* ℂ => ‖σ' δ‖) (mem_univ σ)
    have h3 : ‖σ (δ₁ : E)‖ = ∏ σ' ∈ (univ : Finset (E →+* ℂ)).erase σ, ‖σ' δ‖ :=
      mul_left_cancel₀ hσ0 (h1.symm.trans h2.symm)
    rw [h3]
    have hcard : #((univ : Finset (E →+* ℂ)).erase σ) = finrank ℚ E - 1 := by
      rw [Finset.card_erase_of_mem (mem_univ σ), Finset.card_univ,
        NumberField.Embeddings.card E ℂ]
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun σ' _ => norm_nonneg _) (fun σ' _ => hB σ')

/-- **Section 22.4 of the manuscript: the common integer `m₀`.** Let the distinct `u₁, u₂` have
integer denominators at most `Q` and conjugates at most `Q` in absolute value, and let the
witnesses `x⁽ʲ⁾, y⁽ʲ⁾` have entries in `𝒪_E` with conjugates at most `4M_i`. Then there is an
integer `1 ≤ m₀ ≤ Q (2Q³)^d`, `d = [E : ℚ]`, such that `m₀c` and `m₀c′` have entries in
`𝒪_E`, with conjugates at most `8Q (2Q³)^d M_i` and `16Q² (2Q³)^d M_i` in coordinate `i`.
The proof takes `m₀ = D₁ |N(δ)|`, where `D_j` clears `u_j` and `δ = D₁D₂(u₁ − u₂)`. -/
theorem exists_clearing {ι : Type*} {u₁ u₂ : E} (hu : u₁ ≠ u₂) {Q : ℝ} (hQ : 1 ≤ Q)
    (h₁ : ClearedBy u₁ Q) (h₂ : ClearedBy u₂ Q) {M : ι → ℝ} {x₁ y₁ x₂ y₂ : ι → E}
    (hx₁ : IntBounded x₁ (fun i => 4 * M i)) (hy₁ : IntBounded y₁ (fun i => 4 * M i))
    (hx₂ : IntBounded x₂ (fun i => 4 * M i)) (hy₂ : IntBounded y₂ (fun i => 4 * M i)) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ (m₀ : ℝ) ≤ Q * (2 * Q ^ 3) ^ finrank ℚ E ∧
      IntBounded (fun i => (m₀ : E) * liftC u₁ u₂ x₁ y₁ x₂ y₂ i)
        (fun i => 8 * Q * (2 * Q ^ 3) ^ finrank ℚ E * M i) ∧
      IntBounded (fun i => (m₀ : E) * liftC' u₁ u₂ x₁ y₁ x₂ y₂ i)
        (fun i => 16 * Q ^ 2 * (2 * Q ^ 3) ^ finrank ℚ E * M i) := by
  obtain ⟨⟨D₁, hD₁1, hD₁Q, hD₁int⟩, hσ₁⟩ := h₁
  obtain ⟨⟨D₂, hD₂1, hD₂Q, hD₂int⟩, hσ₂⟩ := h₂
  have hQ0 : 0 ≤ Q := by linarith
  have hD₁0 : (D₁ : E) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hD₂0 : (D₂ : E) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsub : u₁ - u₂ ≠ 0 := sub_ne_zero.2 hu
  -- the cleared rotations and their cleared difference
  obtain ⟨a₁, ha₁⟩ : ∃ a : E, a = (D₁ : E) * u₁ := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a : E, a = (D₂ : E) * u₂ := ⟨_, rfl⟩
  rw [← ha₁] at hD₁int
  rw [← ha₂] at hD₂int
  obtain ⟨δ, hδ⟩ : ∃ δ : E, δ = (D₂ : E) * a₁ - (D₁ : E) * a₂ := ⟨_, rfl⟩
  have hδeq : δ = (D₁ : E) * (D₂ : E) * (u₁ - u₂) := by rw [hδ, ha₁, ha₂]; ring
  have hδ0 : δ ≠ 0 := by
    rw [hδeq]
    exact mul_ne_zero (mul_ne_zero hD₁0 hD₂0) hsub
  have hδint : IsIntegral ℤ δ := by
    rw [hδ]
    exact ((isIntegral_natCast D₂).mul hD₁int).sub ((isIntegral_natCast D₁).mul hD₂int)
  have ha₁σ : ∀ σ : E →+* ℂ, ‖σ a₁‖ ≤ Q ^ 2 := by
    intro σ
    rw [ha₁, map_mul, map_natCast, norm_mul, Complex.norm_natCast, pow_two]
    exact mul_le_mul hD₁Q (hσ₁ σ) (norm_nonneg _) hQ0
  have ha₂σ : ∀ σ : E →+* ℂ, ‖σ a₂‖ ≤ Q ^ 2 := by
    intro σ
    rw [ha₂, map_mul, map_natCast, norm_mul, Complex.norm_natCast, pow_two]
    exact mul_le_mul hD₂Q (hσ₂ σ) (norm_nonneg _) hQ0
  have hδσ : ∀ σ : E →+* ℂ, ‖σ δ‖ ≤ 2 * Q ^ 3 := by
    intro σ
    have e : σ δ = (D₂ : ℂ) * σ a₁ - (D₁ : ℂ) * σ a₂ := by
      rw [hδ, map_sub, map_mul, map_mul, map_natCast, map_natCast]
    have hA : ‖σ a₁‖ ≤ Q ^ 2 := ha₁σ σ
    have hB : ‖σ a₂‖ ≤ Q ^ 2 := ha₂σ σ
    calc ‖σ δ‖ ≤ ‖(D₂ : ℂ) * σ a₁‖ + ‖(D₁ : ℂ) * σ a₂‖ := by rw [e]; exact norm_sub_le _ _
      _ = D₂ * ‖σ a₁‖ + D₁ * ‖σ a₂‖ := by
          rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      _ ≤ Q * Q ^ 2 + Q * Q ^ 2 := by gcongr
      _ = 2 * Q ^ 3 := by ring
  -- the norm of the difference and its cofactor
  obtain ⟨n₀, δ', hn₀1, hn₀B, hδ'int, hn₀eq, hδ'σ⟩ := exists_cofactor hδint hδ0 hδσ
  set d := finrank ℚ E with hd
  have hd1 : 1 ≤ d := finrank_pos
  set Bd' : ℝ := (2 * Q ^ 3) ^ (d - 1) with hBd'
  have hBd'0 : 0 ≤ Bd' := by positivity
  have hBd : (2 * Q ^ 3) ^ d = 2 * Q ^ 3 * Bd' := by
    rw [hBd', ← pow_succ']
    congr 1
    omega
  rw [hBd] at hn₀B ⊢
  -- the cleared numerator of `c`
  obtain ⟨num, hnum⟩ : ∃ f : ι → E, ∀ i, f i =
      (D₁ : E) * (D₂ : E) * (y₁ i - y₂ i) - (D₂ : E) * a₁ * x₁ i + (D₁ : E) * a₂ * x₂ i :=
    ⟨_, fun _ => rfl⟩
  have hc : ∀ i, (n₀ : E) * liftC u₁ u₂ x₁ y₁ x₂ y₂ i = δ' * num i := by
    intro i
    rw [liftC_apply, hn₀eq, hδeq, hnum i, ha₁, ha₂]
    field_simp
  have hnumint : ∀ i, IsIntegral ℤ (num i) := fun i => by
    rw [hnum i]
    exact ((((isIntegral_natCast D₁).mul (isIntegral_natCast D₂)).mul
      ((hy₁ i).1.sub (hy₂ i).1)).sub
      (((isIntegral_natCast D₂).mul hD₁int).mul (hx₁ i).1)).add
      (((isIntegral_natCast D₁).mul hD₂int).mul (hx₂ i).1)
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (E →+* ℂ))
  have hM0 : ∀ i, 0 ≤ M i := fun i => by
    have h : ‖σ₀ (x₁ i)‖ ≤ 4 * M i := (hx₁ i).2 σ₀
    have h' := norm_nonneg (σ₀ (x₁ i))
    linarith
  have hQ23 : Q ^ 2 ≤ Q ^ 3 := pow_le_pow_right₀ hQ (by norm_num)
  have hnumσ : ∀ i (σ : E →+* ℂ), ‖σ (num i)‖ ≤ 16 * Q ^ 3 * M i := by
    intro i σ
    have e : σ (num i) = (D₁ : ℂ) * (D₂ : ℂ) * (σ (y₁ i) - σ (y₂ i))
        - (D₂ : ℂ) * σ a₁ * σ (x₁ i) + (D₁ : ℂ) * σ a₂ * σ (x₂ i) := by
      rw [hnum i]
      simp only [map_add, map_sub, map_mul, map_natCast]
    have hy₁' : ‖σ (y₁ i)‖ ≤ 4 * M i := (hy₁ i).2 σ
    have hy₂' : ‖σ (y₂ i)‖ ≤ 4 * M i := (hy₂ i).2 σ
    have hx₁' : ‖σ (x₁ i)‖ ≤ 4 * M i := (hx₁ i).2 σ
    have hx₂' : ‖σ (x₂ i)‖ ≤ 4 * M i := (hx₂ i).2 σ
    have hA : ‖σ a₁‖ ≤ Q ^ 2 := ha₁σ σ
    have hB : ‖σ a₂‖ ≤ Q ^ 2 := ha₂σ σ
    have hMi : 0 ≤ M i := hM0 i
    have t1 : ‖(D₁ : ℂ) * (D₂ : ℂ) * (σ (y₁ i) - σ (y₂ i))‖ ≤
        D₁ * D₂ * (‖σ (y₁ i)‖ + ‖σ (y₂ i)‖) := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      gcongr
      exact norm_sub_le _ _
    have t2 : ‖(D₂ : ℂ) * σ a₁ * σ (x₁ i)‖ = D₂ * ‖σ a₁‖ * ‖σ (x₁ i)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
    have t3 : ‖(D₁ : ℂ) * σ a₂ * σ (x₂ i)‖ = D₁ * ‖σ a₂‖ * ‖σ (x₂ i)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
    calc ‖σ (num i)‖
        ≤ ‖(D₁ : ℂ) * (D₂ : ℂ) * (σ (y₁ i) - σ (y₂ i))‖ + ‖(D₂ : ℂ) * σ a₁ * σ (x₁ i)‖
          + ‖(D₁ : ℂ) * σ a₂ * σ (x₂ i)‖ := by
          rw [e]
          exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ D₁ * D₂ * (‖σ (y₁ i)‖ + ‖σ (y₂ i)‖) + D₂ * ‖σ a₁‖ * ‖σ (x₁ i)‖
          + D₁ * ‖σ a₂‖ * ‖σ (x₂ i)‖ := by
          rw [t2, t3]
          linarith
      _ ≤ Q * Q * (4 * M i + 4 * M i) + Q * Q ^ 2 * (4 * M i) + Q * Q ^ 2 * (4 * M i) := by
          gcongr
      _ ≤ 16 * Q ^ 3 * M i := by
          nlinarith [mul_le_mul_of_nonneg_right hQ23 hMi]
  refine ⟨D₁ * n₀, Nat.mul_pos (by omega) (by omega), ?_, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hD₁Q hn₀B (Nat.cast_nonneg _) hQ0
  · intro i
    have e : ((D₁ * n₀ : ℕ) : E) * liftC u₁ u₂ x₁ y₁ x₂ y₂ i = (D₁ : E) * (δ' * num i) := by
      push_cast
      rw [mul_assoc, hc i]
    refine ⟨?_, fun σ => ?_⟩
    · show IsIntegral ℤ (((D₁ * n₀ : ℕ) : E) * liftC u₁ u₂ x₁ y₁ x₂ y₂ i)
      rw [e]
      exact (isIntegral_natCast D₁).mul (hδ'int.mul (hnumint i))
    · show ‖σ (((D₁ * n₀ : ℕ) : E) * liftC u₁ u₂ x₁ y₁ x₂ y₂ i)‖ ≤
        8 * Q * (2 * Q ^ 3 * Bd') * M i
      rw [e, map_mul, map_mul, map_natCast, norm_mul, norm_mul, Complex.norm_natCast]
      have h1 : ‖σ δ'‖ ≤ Bd' := hδ'σ σ
      have h2 : ‖σ (num i)‖ ≤ 16 * Q ^ 3 * M i := hnumσ i σ
      have hMi : 0 ≤ M i := hM0 i
      calc (D₁ : ℝ) * (‖σ δ'‖ * ‖σ (num i)‖) ≤ Q * (Bd' * (16 * Q ^ 3 * M i)) := by gcongr
        _ = 8 * Q * (2 * Q ^ 3 * Bd') * M i := by ring
  · intro i
    have e : ((D₁ * n₀ : ℕ) : E) * liftC' u₁ u₂ x₁ y₁ x₂ y₂ i =
        a₁ * (δ' * num i + (n₀ : E) * x₁ i) - (D₁ : E) * (n₀ : E) * y₁ i := by
      rw [liftC'_apply]
      push_cast
      rw [ha₁]
      linear_combination ((D₁ : E) * u₁) * hc i
    refine ⟨?_, fun σ => ?_⟩
    · show IsIntegral ℤ (((D₁ * n₀ : ℕ) : E) * liftC' u₁ u₂ x₁ y₁ x₂ y₂ i)
      rw [e]
      exact (hD₁int.mul ((hδ'int.mul (hnumint i)).add
        ((isIntegral_natCast n₀).mul (hx₁ i).1))).sub
        (((isIntegral_natCast D₁).mul (isIntegral_natCast n₀)).mul (hy₁ i).1)
    · show ‖σ (((D₁ * n₀ : ℕ) : E) * liftC' u₁ u₂ x₁ y₁ x₂ y₂ i)‖ ≤
        16 * Q ^ 2 * (2 * Q ^ 3 * Bd') * M i
      have e2 : σ (a₁ * (δ' * num i + (n₀ : E) * x₁ i) - (D₁ : E) * (n₀ : E) * y₁ i) =
          σ a₁ * (σ δ' * σ (num i) + (n₀ : ℂ) * σ (x₁ i))
            - (D₁ : ℂ) * (n₀ : ℂ) * σ (y₁ i) := by
        simp only [map_add, map_sub, map_mul, map_natCast]
      rw [e, e2]
      have h1 : ‖σ δ'‖ ≤ Bd' := hδ'σ σ
      have h2 : ‖σ (num i)‖ ≤ 16 * Q ^ 3 * M i := hnumσ i σ
      have hx₁' : ‖σ (x₁ i)‖ ≤ 4 * M i := (hx₁ i).2 σ
      have hy₁' : ‖σ (y₁ i)‖ ≤ 4 * M i := (hy₁ i).2 σ
      have hA : ‖σ a₁‖ ≤ Q ^ 2 := ha₁σ σ
      have hMi : 0 ≤ M i := hM0 i
      have hQ45 : Q ^ 4 ≤ Q ^ 5 := pow_le_pow_right₀ hQ (by norm_num)
      have t0 : ‖σ δ' * σ (num i) + (n₀ : ℂ) * σ (x₁ i)‖ ≤
          ‖σ δ'‖ * ‖σ (num i)‖ + n₀ * ‖σ (x₁ i)‖ := by
        calc ‖σ δ' * σ (num i) + (n₀ : ℂ) * σ (x₁ i)‖
            ≤ ‖σ δ' * σ (num i)‖ + ‖(n₀ : ℂ) * σ (x₁ i)‖ := norm_add_le _ _
          _ = ‖σ δ'‖ * ‖σ (num i)‖ + n₀ * ‖σ (x₁ i)‖ := by
              rw [norm_mul, norm_mul, Complex.norm_natCast]
      have t1 : ‖σ a₁ * (σ δ' * σ (num i) + (n₀ : ℂ) * σ (x₁ i))‖ ≤
          ‖σ a₁‖ * (‖σ δ'‖ * ‖σ (num i)‖ + n₀ * ‖σ (x₁ i)‖) := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left t0 (norm_nonneg _)
      have t2 : ‖(D₁ : ℂ) * (n₀ : ℂ) * σ (y₁ i)‖ = D₁ * n₀ * ‖σ (y₁ i)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      calc ‖σ a₁ * (σ δ' * σ (num i) + (n₀ : ℂ) * σ (x₁ i))
            - (D₁ : ℂ) * (n₀ : ℂ) * σ (y₁ i)‖
          ≤ ‖σ a₁‖ * (‖σ δ'‖ * ‖σ (num i)‖ + n₀ * ‖σ (x₁ i)‖)
            + D₁ * n₀ * ‖σ (y₁ i)‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [t2]
            linarith
        _ ≤ Q ^ 2 * (Bd' * (16 * Q ^ 3 * M i) + 2 * Q ^ 3 * Bd' * (4 * M i))
            + Q * (2 * Q ^ 3 * Bd') * (4 * M i) := by gcongr
        _ ≤ 16 * Q ^ 2 * (2 * Q ^ 3 * Bd') * M i := by
            nlinarith [mul_le_mul_of_nonneg_right hQ45 (mul_nonneg hBd'0 hMi)]

/-- **The integer `m₀` in the manuscript's parameters.** For `4d + 3 ≤ R` and rotations
cleared at `e^{R²}` (height at most `R²`): `1 ≤ m₀ ≤ e^{R³}`, and `m₀c`, `m₀c′` have entries
in `𝒪_E` with conjugates at most `e^{R³} M_i` in coordinate `i`. -/
theorem exists_clearing_explicit {ι : Type*} {u₁ u₂ : E} (hu : u₁ ≠ u₂) {R : ℝ}
    (hR : 4 * (finrank ℚ E : ℝ) + 3 ≤ R)
    (h₁ : ClearedBy u₁ (Real.exp (R ^ 2))) (h₂ : ClearedBy u₂ (Real.exp (R ^ 2)))
    {M : ι → ℝ} {x₁ y₁ x₂ y₂ : ι → E}
    (hx₁ : IntBounded x₁ (fun i => 4 * M i)) (hy₁ : IntBounded y₁ (fun i => 4 * M i))
    (hx₂ : IntBounded x₂ (fun i => 4 * M i)) (hy₂ : IntBounded y₂ (fun i => 4 * M i)) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ (m₀ : ℝ) ≤ Real.exp (R ^ 3) ∧
      IntBounded (fun i => (m₀ : E) * liftC u₁ u₂ x₁ y₁ x₂ y₂ i)
        (fun i => Real.exp (R ^ 3) * M i) ∧
      IntBounded (fun i => (m₀ : E) * liftC' u₁ u₂ x₁ y₁ x₂ y₂ i)
        (fun i => Real.exp (R ^ 3) * M i) := by
  have hQ1 : 1 ≤ Real.exp (R ^ 2) := Real.one_le_exp (sq_nonneg R)
  obtain ⟨m₀, hm1, hmQ, hc, hc'⟩ := exists_clearing hu hQ1 h₁ h₂ hx₁ hy₁ hx₂ hy₂
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (E →+* ℂ))
  have hM0 : ∀ i, 0 ≤ M i := fun i => by
    have h : ‖σ₀ (x₁ i)‖ ≤ 4 * M i := (hx₁ i).2 σ₀
    have h' := norm_nonneg (σ₀ (x₁ i))
    linarith
  set Q := Real.exp (R ^ 2) with hQdef
  set d := finrank ℚ E with hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (finrank_pos : 0 < finrank ℚ E)
  have hQ0 : 0 ≤ Q := by linarith
  have hpow0 : 0 ≤ (2 * Q ^ 3) ^ d := by positivity
  have key : 16 * Q ^ 2 * (2 * Q ^ 3) ^ d ≤ Real.exp (R ^ 3) := by
    have h16 : (16 : ℝ) ≤ Real.exp 15 := by
      have := Real.add_one_le_exp 15
      linarith
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp 1
      linarith
    have hR7 : 7 ≤ R := by linarith
    calc 16 * Q ^ 2 * (2 * Q ^ 3) ^ d
        ≤ Real.exp 15 * Q ^ 2 * (Real.exp 1 * Q ^ 3) ^ d := by gcongr
      _ = Real.exp (15 + 2 * R ^ 2 + d * (1 + 3 * R ^ 2)) := by
          have e1 : Q ^ 2 = Real.exp (2 * R ^ 2) := by
            rw [hQdef, ← Real.exp_natCast_mul]
            norm_num
          have e2 : (Real.exp 1 * Q ^ 3) ^ d = Real.exp (d * (1 + 3 * R ^ 2)) := by
            rw [hQdef, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_natCast_mul]
            norm_num
          rw [e1, e2, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (R ^ 3) := by
          apply Real.exp_le_exp.2
          have h49 : (49 : ℝ) ≤ R ^ 2 := by nlinarith
          have hA : (4 * (d : ℝ) + 3) * R ^ 2 ≤ R * R ^ 2 :=
            mul_le_mul_of_nonneg_right hR (sq_nonneg R)
          have hB : ((d : ℝ) + 1) * 49 ≤ ((d : ℝ) + 1) * R ^ 2 :=
            mul_le_mul_of_nonneg_left h49 (by linarith)
          have hR3 : R ^ 3 = R * R ^ 2 := by ring
          nlinarith
  have hQQ : Q ≤ 16 * Q ^ 2 := by nlinarith
  have k1 : Q * (2 * Q ^ 3) ^ d ≤ Real.exp (R ^ 3) :=
    (mul_le_mul_of_nonneg_right hQQ hpow0).trans key
  have k2 : 8 * Q * (2 * Q ^ 3) ^ d ≤ Real.exp (R ^ 3) :=
    (mul_le_mul_of_nonneg_right (by nlinarith : 8 * Q ≤ 16 * Q ^ 2) hpow0).trans key
  exact ⟨m₀, hm1, hmQ.trans k1,
    hc.mono fun i => mul_le_mul_of_nonneg_right k2 (hM0 i),
    hc'.mono fun i => mul_le_mul_of_nonneg_right key (hM0 i)⟩

/-- **Section 22.4 of the manuscript, the last step of (22.7).** "Clearing the relation, also
clearing `u`, gives integral coefficients within the bounds defining `N_H`": if `m₀ ≤ e^{R³}`
puts `c, c′` in `𝒪_E^r` with entries bounded by `e^{R³}M_i`, the entries of `x, y` are
integers of `E` bounded by `4M_i`, `u` is cleared at `e^{R²}`, and `c′ + y − u(c + x)`
evaluates to 0, then it lies in `N_H` for every `H ≥ e^{R⁵}`, `R ≥ 2`. -/
theorem lift_mem_relSpan {K ι : Type*} [AddCommGroup K] [Module E K]
    (α : (ι → E) →ₗ[E] K) {M : ι → ℝ} {R H : ℝ} (hR : 2 ≤ R) (hH : Real.exp (R ^ 5) ≤ H)
    {u : E} (hu : ClearedBy u (Real.exp (R ^ 2))) {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (hm₀R : (m₀ : ℝ) ≤ Real.exp (R ^ 3)) {c c' x y : ι → E}
    (hc : IntBounded (fun i => (m₀ : E) * c i) (fun i => Real.exp (R ^ 3) * M i))
    (hc' : IntBounded (fun i => (m₀ : E) * c' i) (fun i => Real.exp (R ^ 3) * M i))
    (hx : IntBounded x (fun i => 4 * M i)) (hy : IntBounded y (fun i => 4 * M i))
    (hrel : α (c' + y - u • (c + x)) = 0) :
    c' + y - u • (c + x) ∈ relSpan α M H := by
  obtain ⟨⟨D, hD1, hDQ, hDint⟩, hσ⟩ := hu
  set Q := Real.exp (R ^ 2) with hQdef
  set T := Real.exp (R ^ 3) with hTdef
  have hQ1 : 1 ≤ Q := Real.one_le_exp (sq_nonneg R)
  have hQ0 : 0 ≤ Q := by linarith
  have hT0 : 0 ≤ T := (Real.exp_pos _).le
  have hm₀E : (m₀ : E) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hDE : (D : E) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (E →+* ℂ))
  have hM0 : ∀ i, 0 ≤ M i := fun i => by
    have h : ‖σ₀ (x i)‖ ≤ 4 * M i := (hx i).2 σ₀
    have h' := norm_nonneg (σ₀ (x i))
    linarith
  -- `10 Q² T ≤ e^{R⁵} ≤ H`
  have hsize : 10 * Q ^ 2 * T ≤ H := by
    have h10 : (10 : ℝ) ≤ Real.exp 9 := by
      have := Real.add_one_le_exp 9
      linarith
    calc 10 * Q ^ 2 * T ≤ Real.exp 9 * Q ^ 2 * T := by gcongr
      _ = Real.exp (9 + 2 * R ^ 2 + R ^ 3) := by
          have e1 : Q ^ 2 = Real.exp (2 * R ^ 2) := by
            rw [hQdef, ← Real.exp_natCast_mul]
            norm_num
          rw [e1, hTdef, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (R ^ 5) := by
          apply Real.exp_le_exp.2
          have h4 : (4 : ℝ) ≤ R ^ 2 := by nlinarith
          have h3 : 2 * R ^ 2 ≤ R * R ^ 2 := mul_le_mul_of_nonneg_right hR (sq_nonneg R)
          have h30 : 0 ≤ R ^ 3 := by positivity
          have h5 : 4 * R ^ 3 ≤ R ^ 2 * R ^ 3 := mul_le_mul_of_nonneg_right h4 h30
          have hR3 : R ^ 3 = R * R ^ 2 := by ring
          have hR5 : R ^ 5 = R ^ 2 * R ^ 3 := by ring
          nlinarith
      _ ≤ H := hH
  set z : ι → E := ((m₀ : E) * (D : E)) • (c' + y - u • (c + x)) with hz
  have hzmem : z ∈ shortRelations α M H := by
    refine ⟨by rw [hz, map_smul, hrel, smul_zero], fun i => ?_⟩
    have e : z i = (D : E) * ((m₀ : E) * c' i) + (m₀ : E) * (D : E) * y i
        - (D : E) * u * ((m₀ : E) * c i) - (D : E) * u * ((m₀ : E) * x i) := by
      simp only [hz, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
      ring
    refine ⟨?_, fun σ => ?_⟩
    · rw [e]
      exact ((((isIntegral_natCast D).mul (hc' i).1).add
        (((isIntegral_natCast m₀).mul (isIntegral_natCast D)).mul (hy i).1)).sub
        (hDint.mul (hc i).1)).sub (hDint.mul ((isIntegral_natCast m₀).mul (hx i).1))
    · show ‖σ (z i)‖ ≤ H * M i
      have e2 : σ (z i) = (D : ℂ) * σ ((m₀ : E) * c' i) + (m₀ : ℂ) * (D : ℂ) * σ (y i)
          - (D : ℂ) * σ u * σ ((m₀ : E) * c i) - (D : ℂ) * σ u * ((m₀ : ℂ) * σ (x i)) := by
        rw [e]
        simp only [map_add, map_sub, map_mul, map_natCast]
      have hc1 : ‖σ ((m₀ : E) * c' i)‖ ≤ T * M i := (hc' i).2 σ
      have hc2 : ‖σ ((m₀ : E) * c i)‖ ≤ T * M i := (hc i).2 σ
      have hx' : ‖σ (x i)‖ ≤ 4 * M i := (hx i).2 σ
      have hy' : ‖σ (y i)‖ ≤ 4 * M i := (hy i).2 σ
      have hu' : ‖σ u‖ ≤ Q := hσ σ
      have hMi : 0 ≤ M i := hM0 i
      have s1 : ‖(D : ℂ) * σ ((m₀ : E) * c' i)‖ = D * ‖σ ((m₀ : E) * c' i)‖ := by
        rw [norm_mul, Complex.norm_natCast]
      have s2 : ‖(m₀ : ℂ) * (D : ℂ) * σ (y i)‖ = m₀ * D * ‖σ (y i)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      have s3 : ‖(D : ℂ) * σ u * σ ((m₀ : E) * c i)‖ = D * ‖σ u‖ * ‖σ ((m₀ : E) * c i)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_natCast]
      have s4 : ‖(D : ℂ) * σ u * ((m₀ : ℂ) * σ (x i))‖ = D * ‖σ u‖ * (m₀ * ‖σ (x i)‖) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      calc ‖σ (z i)‖
          ≤ ‖(D : ℂ) * σ ((m₀ : E) * c' i)‖ + ‖(m₀ : ℂ) * (D : ℂ) * σ (y i)‖
            + ‖(D : ℂ) * σ u * σ ((m₀ : E) * c i)‖
            + ‖(D : ℂ) * σ u * ((m₀ : ℂ) * σ (x i))‖ := by
            rw [e2]
            exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
              (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
        _ = D * ‖σ ((m₀ : E) * c' i)‖ + m₀ * D * ‖σ (y i)‖
            + D * ‖σ u‖ * ‖σ ((m₀ : E) * c i)‖ + D * ‖σ u‖ * (m₀ * ‖σ (x i)‖) := by
            rw [s1, s2, s3, s4]
        _ ≤ Q * (T * M i) + T * Q * (4 * M i) + Q * Q * (T * M i)
            + Q * Q * (T * (4 * M i)) := by gcongr
        _ ≤ 10 * Q ^ 2 * T * M i := by
            have hQQ : Q ≤ Q ^ 2 := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_right hQQ (mul_nonneg hT0 hMi)]
        _ ≤ H * M i := mul_le_mul_of_nonneg_right hsize hMi
  have hback : c' + y - u • (c + x) = ((m₀ : E) * (D : E))⁻¹ • z := by
    rw [hz, inv_smul_smul₀ (mul_ne_zero hm₀E hDE)]
  rw [hback]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hzmem)

/-- **Equation (22.7) of the manuscript.** Let `u₁ ≠ u₂` and `u` be cleared at `e^{R²}`
(rotations of height at most `R²`), with `4d + 3 ≤ R` for `d = [E : ℚ]`, and let
`(x⁽¹⁾, y⁽¹⁾)`, `(x⁽²⁾, y⁽²⁾)`, `(x, y)` solve the motion equation (22.6) with the offsets
`s, t` and the rotations `u₁`, `u₂`, `u`, all with entries in `𝒪_E` bounded by `4M_i`.
Then `c′ + y − u(c + x) ∈ N_H` for every `H ≥ e^{R⁵}`, that is `[c′ + y] = u[c + x]` in
`W_* = E^r / N_H`. -/
theorem lifted_motion_equation {K ι : Type*} [AddCommGroup K] [Module E K]
    (α : (ι → E) →ₗ[E] K) {M : ι → ℝ} {R H : ℝ} (hR : 4 * (finrank ℚ E : ℝ) + 3 ≤ R)
    (hH : Real.exp (R ^ 5) ≤ H) {u₁ u₂ u : E} (h12 : u₁ ≠ u₂)
    (hu₁ : ClearedBy u₁ (Real.exp (R ^ 2))) (hu₂ : ClearedBy u₂ (Real.exp (R ^ 2)))
    (hu : ClearedBy u (Real.exp (R ^ 2))) {s t : K} {x₁ y₁ x₂ y₂ x y : ι → E}
    (hx₁ : IntBounded x₁ (fun i => 4 * M i)) (hy₁ : IntBounded y₁ (fun i => 4 * M i))
    (hx₂ : IntBounded x₂ (fun i => 4 * M i)) (hy₂ : IntBounded y₂ (fun i => 4 * M i))
    (hx : IntBounded x (fun i => 4 * M i)) (hy : IntBounded y (fun i => 4 * M i))
    (h₁ : t + α y₁ = u₁ • (s + α x₁)) (h₂ : t + α y₂ = u₂ • (s + α x₂))
    (h : t + α y = u • (s + α x)) :
    liftC' u₁ u₂ x₁ y₁ x₂ y₂ + y - u • (liftC u₁ u₂ x₁ y₁ x₂ y₂ + x) ∈ relSpan α M H := by
  obtain ⟨m₀, hm1, hmR, hc, hc'⟩ := exists_clearing_explicit h12 hR hu₁ hu₂ hx₁ hy₁ hx₂ hy₂
  have hd0 : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  exact lift_mem_relSpan α (by linarith) hH hu hm1 hmR hc hc' hx hy
    (eval_lift_eq_zero α h12 h₁ h₂ h)

/-- Equation (22.7) as an equality of classes in `W_* = E^r / N_H`: `[c′ + y] = u[c + x]`. -/
theorem lifted_motion_equation_quotient {K ι : Type*} [AddCommGroup K] [Module E K]
    (α : (ι → E) →ₗ[E] K) {M : ι → ℝ} {R H : ℝ} (hR : 4 * (finrank ℚ E : ℝ) + 3 ≤ R)
    (hH : Real.exp (R ^ 5) ≤ H) {u₁ u₂ u : E} (h12 : u₁ ≠ u₂)
    (hu₁ : ClearedBy u₁ (Real.exp (R ^ 2))) (hu₂ : ClearedBy u₂ (Real.exp (R ^ 2)))
    (hu : ClearedBy u (Real.exp (R ^ 2))) {s t : K} {x₁ y₁ x₂ y₂ x y : ι → E}
    (hx₁ : IntBounded x₁ (fun i => 4 * M i)) (hy₁ : IntBounded y₁ (fun i => 4 * M i))
    (hx₂ : IntBounded x₂ (fun i => 4 * M i)) (hy₂ : IntBounded y₂ (fun i => 4 * M i))
    (hx : IntBounded x (fun i => 4 * M i)) (hy : IntBounded y (fun i => 4 * M i))
    (h₁ : t + α y₁ = u₁ • (s + α x₁)) (h₂ : t + α y₂ = u₂ • (s + α x₂))
    (h : t + α y = u • (s + α x)) :
    (Submodule.Quotient.mk (liftC' u₁ u₂ x₁ y₁ x₂ y₂ + y) : (ι → E) ⧸ relSpan α M H) =
      u • Submodule.Quotient.mk (liftC u₁ u₂ x₁ y₁ x₂ y₂ + x) := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  exact lifted_motion_equation α hR hH h12 hu₁ hu₂ hu hx₁ hy₁ hx₂ hy₂ hx hy h₁ h₂ h

/-- **Equation (22.7) in the words of the manuscript.** `E` is a subfield of the number field
`K`, heights are taken in `K`, the rotations `u₁ ≠ u₂` and `u` of `E` have height at most
`R²`, and the three solutions of (22.6) are integer vectors with `|x_i|, |y_i| ≤ 4M_i`. -/
theorem lifted_motion_equation_of_height {K ι : Type*} [Field K] [NumberField K] [Algebra E K]
    (α : (ι → E) →ₗ[E] K) {M : ι → ℝ} {R H : ℝ} (hR : 4 * (finrank ℚ E : ℝ) + 3 ≤ R)
    (hH : Real.exp (R ^ 5) ≤ H) {u₁ u₂ u : E} (h12 : u₁ ≠ u₂)
    (hu₁ : rotHeight K (algebraMap E K u₁) ≤ R ^ 2)
    (hu₂ : rotHeight K (algebraMap E K u₂) ≤ R ^ 2)
    (hu : rotHeight K (algebraMap E K u) ≤ R ^ 2) {s t : K} {x₁ y₁ x₂ y₂ x y : ι → ℤ}
    (hx₁ : ∀ i, |(x₁ i : ℝ)| ≤ 4 * M i) (hy₁ : ∀ i, |(y₁ i : ℝ)| ≤ 4 * M i)
    (hx₂ : ∀ i, |(x₂ i : ℝ)| ≤ 4 * M i) (hy₂ : ∀ i, |(y₂ i : ℝ)| ≤ 4 * M i)
    (hx : ∀ i, |(x i : ℝ)| ≤ 4 * M i) (hy : ∀ i, |(y i : ℝ)| ≤ 4 * M i)
    (h₁ : t + α (intVec E y₁) = u₁ • (s + α (intVec E x₁)))
    (h₂ : t + α (intVec E y₂) = u₂ • (s + α (intVec E x₂)))
    (h : t + α (intVec E y) = u • (s + α (intVec E x))) :
    liftC' u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂) + intVec E y
        - u • (liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂)
          + intVec E x) ∈ relSpan α M H :=
  lifted_motion_equation α hR hH h12 (clearedBy_of_rotHeight_algebraMap hu₁)
    (clearedBy_of_rotHeight_algebraMap hu₂) (clearedBy_of_rotHeight_algebraMap hu)
    (intBounded_intVec hx₁) (intBounded_intVec hy₁) (intBounded_intVec hx₂)
    (intBounded_intVec hy₂) (intBounded_intVec hx) (intBounded_intVec hy) h₁ h₂ h

end Clearing

end ArithmeticRigidity.AssertionB
