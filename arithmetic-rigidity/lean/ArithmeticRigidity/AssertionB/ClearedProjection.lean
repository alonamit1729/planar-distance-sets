/-
# Section 22.5 of Price's manuscript: the coordinate that carries the denominator

In the paragraph "Nonzero projection" of Section 22.5 of Price, *Distinct distances in the
plane* (Hexagon 2612.03581v1), after estimate (22.9), the manuscript reads:

> The denominator ideal of `u` in `E` is supported over a prescribed set of at most `R¹²`
> rational primes depending on `z, s, t`. Indeed the two projections in (22.7) have a common
> clearing integer by §§22.3–22.4, independent of `u, x, y`. The cleared `z` has a nonzero
> integral coordinate with conjugates bounded by `e^{R¹¹}`, using the bounds on projected
> standard vectors and on the short widths. Indeed multiplying that coordinate by `u` gives
> the corresponding coordinate of the other cleared projection, which is integral. Hence the
> denominator ideal divides the principal ideal of the chosen nonzero coordinate.

Here `z = ψ([c + x]) ≠ 0` for a solution `t + αy = u(s + αx)` of (22.6), `c, c′` are the lifted
offsets of Section 22.4 with their integer `m₀`, and (22.7) is `[c′ + y] = u[c + x]`. With the
basis `ψ(w_l)`, `l ∈ I₀`, of `W_*/W₀` and the integer `D` of Section 22.3
(`exists_cleared_basis_projLong`), the common clearing integer is `D m₀`.

* `mk_eq_sum_wCls`, `projLong_mk_eq_sum`: `[v] = ∑_i v_i w_i` and `ψ([v]) = ∑_i v_i ψ(w_i)`.
* `clearedCoord a v l = ∑_i v_i a_{il}` is the coordinate at `ψ(w_l)` of `D ψ([v])`, if
  `D ψ(w_i) = ∑_{l ∈ I₀} a_{il} ψ(w_l)` for every `i` (`smul_projLong_mk_eq_sum`).
* `clearedCoord_eq_of_projLong_eq_smul`: if `ψ([v′]) = u ψ([v])`, the coordinates of `v′` are
  `u` times those of `v`. `exists_clearedCoord_ne_zero`: if `ψ([v]) ≠ 0`, one of the
  coordinates of `v` is not zero.
* `exists_integral_coordinate_of_two_witnesses`: the statement of the manuscript. For a
  two-witness offset pair and a class `z ≠ 0` there is `ζ ∈ 𝒪_E`, `ζ ≠ 0`, with conjugates at
  most `e^{R¹¹}`, such that `uζ ∈ 𝒪_E` for every rotation `u` that has a solution of (22.6)
  with `ψ([c + x]) = z`. The number `ζ` depends on `z` and on the two witnesses only.
* `exists_integral_coordinate_of_height`: the same for integer vectors and heights in `K`, in
  the words of `sourcesProj`: there is a nonzero `ζ ∈ 𝒪_E` with `N(ζ) ≤ e^{d R¹¹}`,
  `d = [E : ℚ]`, such that the denominator ideal of `u` divides `(ζ)` whenever `u` has a
  source displacement with class `z`.

What the manuscript does next with this, the sum over the denominators, is not in this file.
-/
import ArithmeticRigidity.AssertionB.ProjectionFibers

open Finset Module NumberField

namespace ArithmeticRigidity.AssertionB

section Coordinates

variable {E K ι : Type*} [Field E] [AddCommGroup K] [Module E K] [Fintype ι] [DecidableEq ι]

/-- `[v] = ∑_i v_i w_i` in `W_* = E^r / N_H`. -/
theorem mk_eq_sum_wCls (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (v : ι → E) :
    (Submodule.Quotient.mk v : (ι → E) ⧸ relSpan α M H) = ∑ i, v i • wCls α M H i := by
  have hv : v = ∑ i, v i • (Pi.single i 1 : ι → E) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [← Submodule.mkQ_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

/-- `ψ([v]) = ∑_i v_i ψ(w_i)`. -/
theorem projLong_mk_eq_sum (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (Lg : Set ι)
    (v : ι → E) :
    projLong α M H Lg (Submodule.Quotient.mk v) =
      ∑ i, v i • projLong α M H Lg (wCls α M H i) := by
  rw [mk_eq_sum_wCls, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

/-- The cleared coordinate of a vector `v` at the index `l`: `∑_i v_i a_{il}`. -/
def clearedCoord (a : ι → ι → E) (v : ι → E) (l : ι) : E := ∑ i, v i * a i l

/-- If `D ψ(w_i) = ∑_{l ∈ I₀} a_{il} ψ(w_l)` for every `i`, then
`D ψ([v]) = ∑_{l ∈ I₀} (∑_i v_i a_{il}) ψ(w_l)`. -/
theorem smul_projLong_mk_eq_sum (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (Lg : Set ι)
    {I₀ : Finset ι} {D : E} {a : ι → ι → E}
    (ha : ∀ i, D • projLong α M H Lg (wCls α M H i) =
      ∑ l ∈ I₀, a i l • projLong α M H Lg (wCls α M H l)) (v : ι → E) :
    D • projLong α M H Lg (Submodule.Quotient.mk v) =
      ∑ l ∈ I₀, clearedCoord a v l • projLong α M H Lg (wCls α M H l) := by
  rw [projLong_mk_eq_sum, Finset.smul_sum]
  have h1 : ∀ i, D • v i • projLong α M H Lg (wCls α M H i) =
      ∑ l ∈ I₀, (v i * a i l) • projLong α M H Lg (wCls α M H l) := fun i => by
    rw [smul_comm, ha, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => smul_smul _ _ _
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [clearedCoord, Finset.sum_smul]

/-- "Multiplying that coordinate by `u` gives the corresponding coordinate of the other
cleared projection": if the `ψ(w_l)`, `l ∈ I₀`, are independent and `ψ([v′]) = u ψ([v])`, then
the coordinates of `v′` are `u` times the coordinates of `v`. -/
theorem clearedCoord_eq_of_projLong_eq_smul (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ)
    (Lg : Set ι) {I₀ : Finset ι} {D : E} {a : ι → ι → E}
    (hli : LinearIndepOn E (fun l => projLong α M H Lg (wCls α M H l)) (I₀ : Set ι))
    (ha : ∀ i, D • projLong α M H Lg (wCls α M H i) =
      ∑ l ∈ I₀, a i l • projLong α M H Lg (wCls α M H l)) {u : E} {v v' : ι → E}
    (h : projLong α M H Lg (Submodule.Quotient.mk v') =
      u • projLong α M H Lg (Submodule.Quotient.mk v)) {l : ι} (hl : l ∈ I₀) :
    u * clearedCoord a v l = clearedCoord a v' l := by
  have h1 := smul_projLong_mk_eq_sum α M H Lg ha v'
  rw [h, smul_comm, smul_projLong_mk_eq_sum α M H Lg ha v, Finset.smul_sum] at h1
  have h2 : ∑ l ∈ I₀, (u * clearedCoord a v l - clearedCoord a v' l) •
      projLong α M H Lg (wCls α M H l) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← smul_smul]
    rw [h1, sub_self]
  exact sub_eq_zero.1 (linearIndepOn_finset_iff.1 hli _ h2 l hl)

/-- "The cleared `z` has a nonzero coordinate": if `D ≠ 0` and `ψ([v]) ≠ 0`, one of the
coordinates of `v` is not zero. -/
theorem exists_clearedCoord_ne_zero (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (Lg : Set ι)
    {I₀ : Finset ι} {D : E} (hD : D ≠ 0) {a : ι → ι → E}
    (ha : ∀ i, D • projLong α M H Lg (wCls α M H i) =
      ∑ l ∈ I₀, a i l • projLong α M H Lg (wCls α M H l)) {v : ι → E}
    (hv : projLong α M H Lg (Submodule.Quotient.mk v) ≠ 0) :
    ∃ l ∈ I₀, clearedCoord a v l ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := smul_projLong_mk_eq_sum α M H Lg ha v
  rw [Finset.sum_eq_zero fun l hl => by rw [hcon l hl, zero_smul]] at h1
  exact hv ((smul_eq_zero.1 h1).resolve_left hD)

end Coordinates

section Integral

variable {E K ι : Type*} [Field E] [NumberField E] [Fintype ι] [DecidableEq ι]

omit [NumberField E] [DecidableEq ι] in
/-- A coordinate `∑_i v_i a_{il}` of an integral vector is integral. -/
theorem clearedCoord_isIntegral {a : ι → ι → E} {v : ι → E} {l : ι}
    (hv : ∀ i, IsIntegral ℤ (v i)) (ha : ∀ i, IsIntegral ℤ (a i l)) :
    IsIntegral ℤ (clearedCoord a v l) :=
  IsIntegral.sum _ fun i _ => (hv i).mul (ha i)

omit [DecidableEq ι] in
/-- The conjugates of a coordinate `∑_i v_i a_{il}` are at most `r B` if every product
`v_i a_{il}` has conjugates at most `B`. -/
theorem norm_clearedCoord_le {a : ι → ι → E} {v : ι → E} {l : ι} {B : ℝ} (σ : E →+* ℂ)
    (h : ∀ i, ‖σ (v i)‖ * ‖σ (a i l)‖ ≤ B) :
    ‖σ (clearedCoord a v l)‖ ≤ Fintype.card ι * B := by
  rw [clearedCoord, map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_mul, norm_mul]
  exact h i

/-- `5 r e^{R³} e^{R⁸} e^{R¹⁰} ≤ e^{R¹¹}` for `2r ≤ R` and `R ≥ 8`. -/
theorem coordinate_bound_le_exp {r : ℕ} {R : ℝ} (hr : 2 * (r : ℝ) ≤ R) (hR : 8 ≤ R) :
    (r : ℝ) * (5 * Real.exp (R ^ 3) * Real.exp (R ^ 8) * Real.exp (R ^ 10)) ≤
      Real.exp (R ^ 11) := by
  have h1 : 5 * (r : ℝ) ≤ Real.exp R := by
    have h2 := Real.add_one_le_exp (R / 2)
    have h3 : Real.exp R = Real.exp (R / 2) * Real.exp (R / 2) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h3]
    nlinarith
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have h4 : R + R ^ 3 + R ^ 8 + R ^ 10 ≤ R ^ 11 := by
    have h5 : R ≤ R ^ 10 := le_self_pow₀ hR1 (by norm_num)
    have h6 : R ^ 3 ≤ R ^ 10 := pow_le_pow_right₀ hR1 (by norm_num)
    have h7 : R ^ 8 ≤ R ^ 10 := pow_le_pow_right₀ hR1 (by norm_num)
    have h8 : 8 * R ^ 10 ≤ R * R ^ 10 := by gcongr
    have h9 : R * R ^ 10 = R ^ 11 := by ring
    linarith
  calc (r : ℝ) * (5 * Real.exp (R ^ 3) * Real.exp (R ^ 8) * Real.exp (R ^ 10))
      = (5 * (r : ℝ)) * (Real.exp (R ^ 3) * Real.exp (R ^ 8) * Real.exp (R ^ 10)) := by ring
    _ ≤ Real.exp R * (Real.exp (R ^ 3) * Real.exp (R ^ 8) * Real.exp (R ^ 10)) := by gcongr
    _ = Real.exp (R + R ^ 3 + R ^ 8 + R ^ 10) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
        ring
    _ ≤ Real.exp (R ^ 11) := Real.exp_le_exp.2 h4

variable [AddCommGroup K] [Module E K]

/-- **Section 22.5: the nonzero integral coordinate.** Let `(s, t)` be a two-witness offset
pair: the rotations `u₁ ≠ u₂`, cleared at `e^{R²}`, have solutions of (22.6) with these
offsets, and `c` is the lifted offset of Section 22.4. Let `e^{R⁵} ≤ H ≤ e^{2R⁵}`, let the
widths outside `Lg` be at most `e^{R⁸}`, `[E : ℚ] ≤ d`, `2rd ≤ R` and `8d ≤ R`. Then for every
class `z ≠ 0` of `W_*/W₀` there is `ζ ∈ 𝒪_E`, `ζ ≠ 0`, with conjugates at most `e^{R¹¹}`, such
that `uζ ∈ 𝒪_E` for every `u` cleared at `e^{R²}` that has a solution `t + αy = u(s + αx)` with
`ψ([c + x]) = z`. -/
theorem exists_integral_coordinate_of_two_witnesses (α : (ι → E) →ₗ[E] K) {M : ι → ℝ}
    {R H : ℝ} {d : ℕ} (Lg : Set ι) (hd : finrank ℚ E ≤ d)
    (hr : 2 * ((Fintype.card ι : ℝ) * d) ≤ R) (hR : 8 * (d : ℝ) ≤ R)
    (hH1 : Real.exp (R ^ 5) ≤ H) (hH2 : H ≤ Real.exp (2 * R ^ 5))
    (hshort : ∀ i, i ∉ Lg → M i ≤ Real.exp (R ^ 8)) {u₁ u₂ : E} (h12 : u₁ ≠ u₂)
    (hu₁ : ClearedBy u₁ (Real.exp (R ^ 2))) (hu₂ : ClearedBy u₂ (Real.exp (R ^ 2)))
    {s t : K} {x₁ y₁ x₂ y₂ : ι → E}
    (hx₁ : IntBounded x₁ (fun i => 4 * M i)) (hy₁ : IntBounded y₁ (fun i => 4 * M i))
    (hx₂ : IntBounded x₂ (fun i => 4 * M i)) (hy₂ : IntBounded y₂ (fun i => 4 * M i))
    (h₁ : t + α y₁ = u₁ • (s + α x₁)) (h₂ : t + α y₂ = u₂ • (s + α x₂))
    {z : ((ι → E) ⧸ relSpan α M H) ⧸ longSpan α M H Lg} (hz : z ≠ 0) :
    ∃ ζ : E, ζ ≠ 0 ∧ IsIntegral ℤ ζ ∧ (∀ σ : E →+* ℂ, ‖σ ζ‖ ≤ Real.exp (R ^ 11)) ∧
      ∀ (u : E) (x y : ι → E), ClearedBy u (Real.exp (R ^ 2)) →
        IntBounded x (fun i => 4 * M i) → IntBounded y (fun i => 4 * M i) →
        t + α y = u • (s + α x) →
        projLong α M H Lg (Submodule.Quotient.mk (liftC u₁ u₂ x₁ y₁ x₂ y₂ + x)) = z →
        IsIntegral ℤ (u * ζ) := by
  classical
  have hd1 : 1 ≤ d := le_trans (Nat.succ_le_of_lt (finrank_pos (R := ℚ) (M := E))) hd
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hdE : (finrank ℚ E : ℝ) ≤ d := by exact_mod_cast hd
  have hR8 : (8 : ℝ) ≤ R := by linarith
  have hR' : 4 * (finrank ℚ E : ℝ) + 3 ≤ R := by linarith
  have hr0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hr' : 2 * (Fintype.card ι : ℝ) ≤ R := by nlinarith
  have hH0 : 0 ≤ H := (Real.exp_pos _).le.trans hH1
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (E →+* ℂ))
  have hM0 : ∀ i, 0 ≤ M i := fun i => by
    have h : ‖σ₀ (x₁ i)‖ ≤ 4 * M i := (hx₁ i).2 σ₀
    have h' := norm_nonneg (σ₀ (x₁ i))
    linarith
  -- the integer `m₀` of Section 22.4 and the basis and the integer `D` of Section 22.3
  obtain ⟨m₀, hm1, hmR, hc, hc'⟩ := exists_clearing_explicit h12 hR' hu₁ hu₂ hx₁ hy₁ hx₂ hy₂
  obtain ⟨I₀, D, -, hD1, -, hli, -, hcoef, -⟩ :=
    exists_cleared_basis_projLong_explicit α Lg hd hr hR hH0 hH2 hshort
  choose a₀ ha₀int ha₀bd ha₀eq using hcoef
  have hm0 : (m₀ : E) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hD0 : (D : E) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- the coefficients, put to zero at the long indices
  set a : ι → ι → E := fun i l => if i ∈ Lg then 0 else a₀ i l with ha_def
  have ha : ∀ i, (D : E) • projLong α M H Lg (wCls α M H i) =
      ∑ l ∈ I₀, a i l • projLong α M H Lg (wCls α M H l) := fun i => by
    by_cases hi : i ∈ Lg
    · have h0 : projLong α M H Lg (wCls α M H i) = 0 :=
        (projLong_eq_zero_iff α M H Lg _).2 (wCls_mem_longSpan α M H hi)
      rw [h0, smul_zero]
      refine (Finset.sum_eq_zero fun l _ => ?_).symm
      simp [ha_def, hi]
    · rw [ha₀eq i]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [ha_def, hi]
  have haint : ∀ i l, IsIntegral ℤ (a i l) := fun i l => by
    by_cases hi : i ∈ Lg
    · simp [ha_def, hi, isIntegral_zero]
    · simpa [ha_def, hi] using ha₀int i l
  set c := liftC u₁ u₂ x₁ y₁ x₂ y₂ with hc_def
  set c' := liftC' u₁ u₂ x₁ y₁ x₂ y₂ with hc'_def
  -- integrality and size of the cleared vectors `m₀ (c + x)`
  have hvint : ∀ (b x : ι → E), IntBounded (fun i => (m₀ : E) * b i)
      (fun i => Real.exp (R ^ 3) * M i) → IntBounded x (fun i => 4 * M i) →
      ∀ i, IsIntegral ℤ (((m₀ : E) • (b + x)) i) := fun b x hb hx i => by
    have h : ((m₀ : E) • (b + x)) i = (m₀ : E) * b i + (m₀ : E) * x i := by
      simp [mul_add]
    rw [h]
    exact (hb i).1.add ((isIntegral_natCast m₀).mul (hx i).1)
  have hprod : ∀ (b x : ι → E), IntBounded (fun i => (m₀ : E) * b i)
      (fun i => Real.exp (R ^ 3) * M i) → IntBounded x (fun i => 4 * M i) →
      ∀ (σ : E →+* ℂ) (i l : ι), ‖σ (((m₀ : E) • (b + x)) i)‖ * ‖σ (a i l)‖ ≤
        5 * Real.exp (R ^ 3) * Real.exp (R ^ 8) * Real.exp (R ^ 10) := fun b x hb hx σ i l => by
    by_cases hi : i ∈ Lg
    · have h0 : a i l = 0 := by simp [ha_def, hi]
      rw [h0, map_zero, norm_zero, mul_zero]
      positivity
    · have h : ((m₀ : E) • (b + x)) i = (m₀ : E) * b i + (m₀ : E) * x i := by
        simp [mul_add]
      have h1 : ‖σ ((m₀ : E) * b i)‖ ≤ Real.exp (R ^ 3) * M i := (hb i).2 σ
      have h2 : ‖σ ((m₀ : E) * x i)‖ ≤ Real.exp (R ^ 3) * (4 * M i) := by
        rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
        exact mul_le_mul hmR ((hx i).2 σ) (norm_nonneg _) (Real.exp_pos _).le
      have h3 : ‖σ (((m₀ : E) • (b + x)) i)‖ ≤ 5 * Real.exp (R ^ 3) * Real.exp (R ^ 8) := by
        rw [h, map_add]
        refine (norm_add_le _ _).trans ?_
        have h4 := hshort i hi
        have h5 := hM0 i
        have h6 : Real.exp (R ^ 3) * M i ≤ Real.exp (R ^ 3) * Real.exp (R ^ 8) :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
        linarith
      have h7 : ‖σ (a i l)‖ ≤ Real.exp (R ^ 10) := by
        have h8 : a i l = a₀ i l := by simp [ha_def, hi]
        rw [h8]
        exact ha₀bd i l σ
      exact mul_le_mul h3 h7 (norm_nonneg _) (by positivity)
  by_cases hex : ∃ (u : E) (x y : ι → E), ClearedBy u (Real.exp (R ^ 2)) ∧
      IntBounded x (fun i => 4 * M i) ∧ IntBounded y (fun i => 4 * M i) ∧
      t + α y = u • (s + α x) ∧ projLong α M H Lg (Submodule.Quotient.mk (c + x)) = z
  · obtain ⟨u₀, x₀, y₀, -, hx₀, -, -, hz₀⟩ := hex
    -- the cleared vector of `z` and its nonzero coordinate
    have hv₀ : projLong α M H Lg (Submodule.Quotient.mk ((m₀ : E) • (c + x₀))) =
        (m₀ : E) • z := by
      rw [Submodule.Quotient.mk_smul, map_smul, hz₀]
    have hv₀ne : projLong α M H Lg (Submodule.Quotient.mk ((m₀ : E) • (c + x₀))) ≠ 0 := by
      rw [hv₀]
      exact smul_ne_zero hm0 hz
    obtain ⟨l, hl, hne⟩ := exists_clearedCoord_ne_zero α M H Lg hD0 ha hv₀ne
    refine ⟨clearedCoord a ((m₀ : E) • (c + x₀)) l, hne,
      clearedCoord_isIntegral (hvint c x₀ hc hx₀) fun i => haint i l, fun σ => ?_,
      fun u x y hu hx hy he hzx => ?_⟩
    · exact (norm_clearedCoord_le σ fun i => hprod c x₀ hc hx₀ σ i l).trans
        (coordinate_bound_le_exp hr' hR8)
    · have h227 : (Submodule.Quotient.mk (c' + y) : (ι → E) ⧸ relSpan α M H) =
          u • Submodule.Quotient.mk (c + x) :=
        lifted_motion_equation_quotient α hR' hH1 h12 hu₁ hu₂ hu hx₁ hy₁ hx₂ hy₂ hx hy h₁ h₂ he
      have hv' : projLong α M H Lg (Submodule.Quotient.mk ((m₀ : E) • (c' + y))) =
          u • projLong α M H Lg (Submodule.Quotient.mk ((m₀ : E) • (c + x₀))) := by
        rw [hv₀, Submodule.Quotient.mk_smul, map_smul, h227, map_smul, hzx, smul_comm]
      rw [clearedCoord_eq_of_projLong_eq_smul α M H Lg hli ha hv' hl]
      exact clearedCoord_isIntegral (hvint c' y hc' hy) fun i => haint i l
  · refine ⟨1, one_ne_zero, isIntegral_one, fun σ => ?_, fun u x y hu hx hy he hzx => ?_⟩
    · rw [map_one, norm_one]
      exact Real.one_le_exp (by positivity)
    · exact absurd ⟨u, x, y, hu, hx, hy, he, hzx⟩ hex

end Integral

section Height

variable {E K ι : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
  [DecidableEq K] [Fintype ι] [DecidableEq ι]

/-- **Section 22.5: "the denominator ideal divides the principal ideal of the chosen nonzero
coordinate".** In the setting of estimate (22.9) (`card_sourcesProj_mul_le_of_two_witnesses`),
with `H ≤ e^{2R⁵}`, short widths at most `e^{R⁸}`, `[E : ℚ] ≤ d`, `2rd ≤ R` and `8d ≤ R`: for
every class `z ≠ 0` there is `ζ ∈ 𝒪_E`, `ζ ≠ 0`, with conjugates at most `e^{R¹¹}`, so
`N(ζ) ≤ e^{[E:ℚ] R¹¹}`, such that the denominator ideal of `u` divides `(ζ)` for every rotation
`u` of height at most `R²` that has a source displacement with class `z`. -/
theorem exists_integral_coordinate_of_height (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) {R H : ℝ}
    {d : ℕ} (Lg : Set ι) (hd : finrank ℚ E ≤ d) (hr : 2 * ((Fintype.card ι : ℝ) * d) ≤ R)
    (hR : 8 * (d : ℝ) ≤ R) (hH1 : Real.exp (R ^ 5) ≤ H) (hH2 : H ≤ Real.exp (2 * R ^ 5))
    (hshort : ∀ i, i ∉ Lg → (M i : ℝ) ≤ Real.exp (R ^ 8)) {u₁ u₂ : E} (h12 : u₁ ≠ u₂)
    (hu₁ : rotHeight K (algebraMap E K u₁) ≤ R ^ 2)
    (hu₂ : rotHeight K (algebraMap E K u₂) ≤ R ^ 2) {s t : K} {x₁ y₁ x₂ y₂ : ι → ℤ}
    (hx₁ : ∀ i, |x₁ i| ≤ 4 * M i) (hy₁ : ∀ i, |y₁ i| ≤ 4 * M i)
    (hx₂ : ∀ i, |x₂ i| ≤ 4 * M i) (hy₂ : ∀ i, |y₂ i| ≤ 4 * M i)
    (h₁ : t + α (intVec E y₁) = u₁ • (s + α (intVec E x₁)))
    (h₂ : t + α (intVec E y₂) = u₂ • (s + α (intVec E x₂)))
    {z : ((ι → E) ⧸ relSpan α (fun i => (M i : ℝ)) H) ⧸
      longSpan α (fun i => (M i : ℝ)) H Lg} (hz : z ≠ 0) :
    ∃ ζ : 𝓞 E, ζ ≠ 0 ∧ (∀ σ : E →+* ℂ, ‖σ (ζ : E)‖ ≤ Real.exp (R ^ 11)) ∧
      ((Ideal.absNorm (Ideal.span {ζ}) : ℕ) : ℝ) ≤ Real.exp (finrank ℚ E * R ^ 11) ∧
      ∀ u : E, rotHeight K (algebraMap E K u) ≤ R ^ 2 →
        (sourcesProj α M H Lg
          (liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂))
          s t u z).Nonempty →
        denIdeal E u ∣ Ideal.span {ζ} := by
  have hcast : ∀ {x : ι → ℤ}, (∀ i, |x i| ≤ 4 * M i) → ∀ i, |(x i : ℝ)| ≤ 4 * (M i : ℝ) :=
    fun hx i => by exact_mod_cast hx i
  obtain ⟨ζ, hne, hint, hbd, hall⟩ := exists_integral_coordinate_of_two_witnesses α Lg hd hr hR
    hH1 hH2 hshort h12 (clearedBy_of_rotHeight_algebraMap hu₁)
    (clearedBy_of_rotHeight_algebraMap hu₂) (intBounded_intVec (hcast hx₁))
    (intBounded_intVec (hcast hy₁)) (intBounded_intVec (hcast hx₂))
    (intBounded_intVec (hcast hy₂)) h₁ h₂ hz
  obtain ⟨ζ', rfl⟩ : ∃ ζ' : 𝓞 E, (ζ' : E) = ζ := ⟨⟨ζ, hint⟩, rfl⟩
  refine ⟨ζ', fun h => hne (by rw [h]; rfl), hbd, ?_, fun u hu hne' => ?_⟩
  · rw [natCast_absNorm_span_singleton, ← NumberField.Embeddings.card E ℂ, ← Finset.card_univ,
      Real.exp_natCast_mul, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun σ _ => norm_nonneg _) (fun σ _ => hbd σ)
  · obtain ⟨v, hv⟩ := hne'
    obtain ⟨x, y, hx, hy, hzx, he, -⟩ := mem_sourcesProj.1 hv
    have h := hall u (intVec E x) (intVec E y) (clearedBy_of_rotHeight_algebraMap hu)
      (intBounded_intVec (hcast hx)) (intBounded_intVec (hcast hy)) he hzx
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, mem_denIdeal, mul_comm]
    exact h

end Height

end ArithmeticRigidity.AssertionB
