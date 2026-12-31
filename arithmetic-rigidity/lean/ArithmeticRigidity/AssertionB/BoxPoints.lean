/-
Assertion B of Price's manuscript (Hexagon 2612.03581v1), Section 22.7, last paragraph:
the points of the box.

The paragraph reads: "For `p, q` satisfying (22.12), take `x = x_p − x_q`. Then `[c + x]`
belongs to `W₀`, is in `e^{2R³} 𝒦` by §22.4, and becomes an element of `Λ` upon
multiplication by `m₀ ≤ e^{R³}`. Evaluating gives `z = (p − q)/γ ∈ E`, since `αc = s`, with
`m₀ z ∈ 𝔞` and `|σz| ≤ e^{2R³} T_σ` for every embedding. By the discriminant bound of §22.3
and the volume estimate these are box parameters at most `R²⁰`. Fix `q` with at least the
average number of first partners in `𝓔`. The two size conclusions of Proposition 22.1
follow."

Here `𝓔` is the relation of (22.12) (`LabelRelation.lean`), `c` is the lift of the pair of
offsets of `p` and `q` (`ExceptionalPairs.lean`), `W₀` is the span of the long directions
(`LongIndices.lean`), `𝔞` and the radii `T_σ` are those of `IdealRadii.lean`, and
`γ = φ(w_*) = α e_{i₀}` for the generator `w_* = w_{i₀}`.

* `exists_box_point`: the first 3 sentences, for one pair `(p, q) ∈ 𝓔`: there is `z ∈ E`
  with `p − q = z γ`, `|z|_w ≤ e^{2R³} T_w` at every place `w`, and `m z ∈ 𝔞` for an
  integer `1 ≤ m ≤ e^{R³}`.
* `log_abs_discr_adjoin_le`, `log_abs_discr_adjoin_le_pow`: the discriminant bound of
  Section 22.3: for `E = ℚ(S)` of degree `d`, with `S` a set of elements of height at
  most `R²`, `log |disc E| ≤ 2 d (d − 1) (1 + 2R²)`, which is at most `R¹⁰` when
  `8 d ≤ R`.
* `box_of_relation`: the box, in the setting of estimate (22.5): the ideal `𝔞`, the
  radii `T_w ≥ 1` with `∏_σ T_σ ≤ n e^{R⁷} √|disc E| N𝔞`, `log |disc E| ≤ R¹⁰`, and for
  every pair `(p, q) ∈ 𝓔` the number `z` above.
* `box_of_relation_param`: the same with the radii `e^{2R³} T_σ`, as box parameters at
  most `R²⁰`: `log |disc E| ≤ R²⁰`, `∏_σ ρ_σ ≤ n e^{R²⁰} N𝔞`, `|σ z| ≤ ρ_σ`, and
  `m z ∈ 𝔞` with `1 ≤ m ≤ e^{R²⁰}`.
* `card_eq_sum_card_rows`, `exists_row_card_ge`, `exists_row_card_ge_mul`: the number of
  pairs of a relation on `P` is the sum of the sizes of its rows, some `q` has at least the
  average number of first partners, and at least `b n` of them if the relation has at least
  `b n²` pairs.

The size conclusion that Assertion B uses follows from the last statement and the count
`rel_relLabels_large` of the pairs of `𝓔` (`LabelRelation.lean`).
-/
import ArithmeticRigidity.AssertionB.IdealRadii
import ArithmeticRigidity.AssertionB.LabelRelation

open Finset Module NumberField
open scoped Pointwise nonZeroDivisors

namespace ArithmeticRigidity.AssertionB

/-! ### The rows of a relation -/

section Rows

variable {α : Type*} [DecidableEq α]

/-- The number of pairs of a relation on `P` is the sum over `q` of the number of first
partners of `q`. -/
theorem card_eq_sum_card_rows {P : Finset α} {Erel : Finset (α × α)} (hE : Erel ⊆ P ×ˢ P) :
    #Erel = ∑ q ∈ P, #(P.filter fun p => (p, q) ∈ Erel) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := P)
    (fun x hx => (Finset.mem_product.1 (hE hx)).2)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.card_image_of_injective (P.filter fun p => (p, q) ∈ Erel)
    (f := fun p => (p, q)) (fun a b h => (Prod.mk.injEq _ _ _ _ ▸ h).1)]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨hab, rfl⟩
    exact ⟨a, ⟨(Finset.mem_product.1 (hE hab)).1, hab⟩, rfl, rfl⟩
  · rintro ⟨p, ⟨-, hp⟩, rfl, rfl⟩
    exact ⟨hp, rfl⟩

/-- "Fix `q` with at least the average number of first partners in `𝓔`." -/
theorem exists_row_card_ge {P : Finset α} (hP : P.Nonempty) {Erel : Finset (α × α)}
    (hE : Erel ⊆ P ×ˢ P) :
    ∃ q ∈ P, #Erel ≤ #P * #(P.filter fun p => (p, q) ∈ Erel) := by
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image P
    (fun q => #(P.filter fun p => (p, q) ∈ Erel)) hP
  refine ⟨q, hq, ?_⟩
  rw [card_eq_sum_card_rows hE]
  calc ∑ q' ∈ P, #(P.filter fun p => (p, q') ∈ Erel)
      ≤ ∑ _q' ∈ P, #(P.filter fun p => (p, q) ∈ Erel) := Finset.sum_le_sum hmax
    _ = #P * #(P.filter fun p => (p, q) ∈ Erel) := by rw [Finset.sum_const, smul_eq_mul]

/-- The size of the row: if the relation has at least `b n²` pairs, some `q` has at least
`b n` first partners. -/
theorem exists_row_card_ge_mul {P : Finset α} (hP : P.Nonempty) {Erel : Finset (α × α)}
    (hE : Erel ⊆ P ×ˢ P) {b : ℝ} (hb : b * (#P : ℝ) ^ 2 ≤ #Erel) :
    ∃ q ∈ P, b * #P ≤ #(P.filter fun p => (p, q) ∈ Erel) := by
  obtain ⟨q, hq, h⟩ := exists_row_card_ge hP hE
  refine ⟨q, hq, ?_⟩
  have hn : (0 : ℝ) < #P := by exact_mod_cast hP.card_pos
  have h' : (#Erel : ℝ) ≤ #P * #(P.filter fun p => (p, q) ∈ Erel) := by exact_mod_cast h
  refine le_of_mul_le_mul_left ?_ hn
  calc (#P : ℝ) * (b * #P) = b * (#P : ℝ) ^ 2 := by ring
    _ ≤ #P * #(P.filter fun p => (p, q) ∈ Erel) := hb.trans h'

end Rows

/-! ### Two inequalities between real numbers -/

/-- `e^{R³} + 4 ≤ e^{2R³}` for `R ≥ 3`. -/
theorem exp_add_four_le {R : ℝ} (hR : 3 ≤ R) :
    Real.exp (R ^ 3) + 4 ≤ Real.exp (2 * R ^ 3) := by
  have h1 : (27 : ℝ) ≤ R ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hR 3
    norm_num at this
    exact this
  have h2 : R ^ 3 + 1 ≤ Real.exp (R ^ 3) := Real.add_one_le_exp _
  have h3 : Real.exp (2 * R ^ 3) = Real.exp (R ^ 3) * Real.exp (R ^ 3) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h3]
  nlinarith

/-- The discriminant bound of Section 22.3 is at most `R¹⁰`: if `8 d ≤ R` and `d ≥ 1`, then
`2 d (d − 1) (1 + 2R²) ≤ R¹⁰`. -/
theorem discr_exponent_le {R d : ℝ} (hd : 1 ≤ d) (hR : 8 * d ≤ R) :
    2 * d * (d - 1) + 2 * d * (2 * (d - 1) * R ^ 2) ≤ R ^ 10 := by
  have hR8 : 8 ≤ R := by linarith
  have hR2 : (64 : ℝ) ≤ R ^ 2 := by nlinarith
  have hd0 : 0 ≤ d - 1 := by linarith
  have ha : 64 * (d * (d - 1)) ≤ R ^ 2 := by nlinarith
  have hb : 64 * (d * (d - 1) * R ^ 2) ≤ R ^ 2 * R ^ 2 :=
    calc 64 * (d * (d - 1) * R ^ 2) = 64 * (d * (d - 1)) * R ^ 2 := by ring
      _ ≤ R ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_right ha (by positivity)
  have h4 : R ^ 4 ≤ R ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : R ^ 2 * R ^ 2 = R ^ 4 := by ring
  have h6 : R ^ 2 ≤ R ^ 4 := by nlinarith
  have h7 : 2 * d * (d - 1) + 2 * d * (2 * (d - 1) * R ^ 2) =
      2 * (d * (d - 1)) + 4 * (d * (d - 1) * R ^ 2) := by ring
  rw [h7]
  linarith

/-! ### One pair of the relation -/

section Point

variable {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι] [DecidableEq ι]
  {α : (ι → E) →ₗ[E] K} {M : ι → ℕ} {H : ℝ} {Lg : Set ι}

/-- If `W₀` has dimension at most 1 and contains a generator `w_{i₀} ≠ 0`, it is a line. -/
theorem finrank_longSpan_eq_one {i₀ : ι} (hi₀ : i₀ ∈ Lg)
    (hw : wCls α (fun i => (M i : ℝ)) H i₀ ≠ 0)
    (h : finrank E (longSpan α (fun i => (M i : ℝ)) H Lg) ≤ 1) :
    finrank E (longSpan α (fun i => (M i : ℝ)) H Lg) = 1 := by
  refine le_antisymm h ?_
  rw [Submodule.one_le_finrank_iff]
  intro hbot
  have h1 := wCls_mem_longSpan α (fun i => (M i : ℝ)) H hi₀
  rw [hbot, Submodule.mem_bot] at h1
  exact hw h1

variable [NumberField E] [NumberField K] [DecidableEq K]

open Classical in
/-- **The point of the box that belongs to a pair of the relation.** Let `(p, q)` be a pair
of the relation `𝓔` of (22.12), and let `w_* = w_{i₀} ≠ 0` for a long index `i₀`. Then
there is `z ∈ E` with `p − q = z · α e_{i₀}`, with `|z|_w ≤ e^{2R³} T_w` at every place `w`
of `E`, and with `m z ∈ 𝔞` for an integer `1 ≤ m ≤ e^{R³}`. The rotations of `𝒰` have
height at most `R²`, and `R ≥ 4 [E:ℚ] + 3`. -/
theorem exists_box_point {U : Finset K} {𝒰 : Finset E} {𝒪 : Finset (K × K)} {P A : Finset K}
    {sOf : K → K} {xOf : K → ι → ℤ} {R : ℝ}
    (hR : 4 * (finrank ℚ E : ℝ) + 3 ≤ R)
    (h𝒰 : ∀ u ∈ 𝒰, rotHeight K (algebraMap E K u) ≤ R ^ 2)
    (hrep : ∀ p ∈ P, sOf p ∈ A ∧ (∀ i, |xOf p i| ≤ 2 * (M i : ℤ)) ∧
      p = sOf p + α (intVec E (xOf p)))
    {i₀ : ι} (hi₀ : i₀ ∈ Lg) (hw : wCls α (fun i => (M i : ℝ)) H i₀ ≠ 0)
    {p q : K}
    (hpq : (p, q) ∈ rel P (ptLabel α M H Lg sOf xOf)
      (relLabels α M H Lg U 𝒰 𝒪 (P.image (ptLabel α M H Lg sOf xOf)))) :
    ∃ z : E, p - q = z • α (Pi.single i₀ 1) ∧
      (∀ w : InfinitePlace E,
        w z ≤ Real.exp (2 * R ^ 3) * lineRadius α (fun i => (M i : ℝ)) H i₀ w) ∧
      ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Real.exp (R ^ 3) ∧
        (m : E) * z ∈ lineIdeal α (fun i => (M i : ℝ)) H hw := by
  classical
  obtain ⟨hp, hq, hdim, o, -, hlift, hs, hψ⟩ := mem_rel_relLabels.1 hpq
  have hdim1 := finrank_longSpan_eq_one hi₀ hw hdim
  have hR3 : 3 ≤ R := by
    have : (0 : ℝ) ≤ (finrank ℚ E : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨c, hcdef⟩ : ∃ c : ι → E, c = liftOf α M U 𝒰 o := ⟨_, rfl⟩
  have hc : IsLift α M U 𝒰 o c := hcdef ▸ isLift_liftOf hlift
  rw [← hcdef] at hψ
  obtain ⟨-, hxp, hpe⟩ := hrep p hp
  obtain ⟨-, hxq, hqe⟩ := hrep q hq
  -- the vector `v = c + x_p − x_q`
  obtain ⟨v, hv⟩ : ∃ v : ι → E, v = c + (intVec E (xOf p) - intVec E (xOf q)) := ⟨_, rfl⟩
  -- its class lies in `W₀`
  have hvW : (Submodule.Quotient.mk v : (ι → E) ⧸ relSpan α (fun i => (M i : ℝ)) H) ∈
      longSpan α (fun i => (M i : ℝ)) H Lg := by
    rw [← projLong_eq_zero_iff, hv, Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub,
      map_add, map_sub, hψ]
    abel
  obtain ⟨z, hz⟩ := exists_smul_wCls_eq α (fun i => (M i : ℝ)) H hi₀ hw hdim1 hvW
  -- evaluation: `p − q = α v = z · α e_{i₀}`
  have hαv : α v = z • α (Pi.single i₀ 1) := by
    have h2 := congrArg (evalQ α (fun i => (M i : ℝ)) H) hz
    rw [evalQ_mk, map_smul] at h2
    exact h2
  have hev : p - q = z • α (Pi.single i₀ 1) := by
    have h3 : p - q = (sOf p + α (intVec E (xOf p))) - (sOf q + α (intVec E (xOf q))) := by
      rw [← hpe, ← hqe]
    rw [h3, ← hαv, hv, map_add, map_sub, ← eval_eq_of_isLift hc, ← hs]
    abel
  -- the integer `m₀` of Section 22.4
  obtain ⟨u₁, u₂, x₁, y₁, x₂, y₂, hu, hs₁, hs₂, hcl⟩ := hc
  have hb : ∀ {x : ι → ℤ}, (∀ i, |x i| ≤ 4 * (M i : ℤ)) →
      IntBounded (intVec E x) (fun i => 4 * (M i : ℝ)) := fun hx =>
    intBounded_intVec (fun i => by exact_mod_cast hx i)
  obtain ⟨m, hm1, hmR, hmc, -⟩ := exists_clearing_explicit hu hR
    (clearedBy_of_rotHeight_algebraMap (h𝒰 u₁ hs₁.1))
    (clearedBy_of_rotHeight_algebraMap (h𝒰 u₂ hs₂.1))
    (hb hs₁.2.1) (hb hs₁.2.2.1) (hb hs₂.2.1) (hb hs₂.2.2.1)
  rw [← hcl] at hmc
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  refine ⟨z, hev, ?_, m, hm1, hmR, ?_⟩
  · -- the sizes
    refine apply_le_mul_lineRadius hw (Real.exp_pos _) (x := v) (fun i σ => ?_) hz
    have hM0 : (0 : ℝ) ≤ M i := Nat.cast_nonneg _
    have h1 : ‖σ (c i)‖ ≤ Real.exp (R ^ 3) * M i := by
      have h := (hmc i).2 σ
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h
      have h0 : 0 ≤ ‖σ (c i)‖ := norm_nonneg _
      nlinarith
    have h2 : ‖σ (intVec E (xOf p) i - intVec E (xOf q) i)‖ ≤ 4 * M i := by
      rw [intVec, intVec, ← Int.cast_sub, map_intCast, Complex.norm_intCast]
      have h3 : |xOf p i - xOf q i| ≤ 4 * (M i : ℤ) := by
        have h4 := abs_sub (xOf p i) (xOf q i)
        have h5 := hxp i
        have h6 := hxq i
        linarith
      exact_mod_cast h3
    have h3 : v i = c i + (intVec E (xOf p) i - intVec E (xOf q) i) := by
      rw [hv]
      rfl
    rw [h3, map_add]
    have h4 := norm_add_le (σ (c i)) (σ (intVec E (xOf p) i - intVec E (xOf q) i))
    have h5 := exp_add_four_le hR3
    nlinarith
  · -- `m z ∈ 𝔞`
    rw [mem_lineIdeal]
    refine ⟨fun i => (m : E) * v i, fun i => ?_, ?_⟩
    · have h3 : (m : E) * v i =
          (m : E) * c i + (m : E) * (((xOf p i - xOf q i : ℤ) : E)) := by
        rw [hv]
        simp only [Pi.add_apply, Pi.sub_apply, intVec, Int.cast_sub]
        ring
      show IsIntegral ℤ ((m : E) * v i)
      rw [h3]
      exact (hmc i).1.add ((isIntegral_natCast m).mul (isIntegral_intCast _))
    · have h3 : (fun i => (m : E) * v i) = (m : E) • v := by
        ext i
        simp [smul_eq_mul]
      rw [h3, Submodule.Quotient.mk_smul, hz, smul_smul]

end Point

/-! ### The discriminant bound of Section 22.3 -/

section Discriminant

variable {K : Type*} [Field K] [NumberField K]

/-- **The discriminant bound of Section 22.3**: "its discriminant has log at most
`O((d + 2)⁵ (R² + 1))`, also a bound for `log |disc E|`". For `E = ℚ(S)` of degree `d`,
where the elements of `S` have height at most `R²`:
`log |disc E| ≤ 2 d (d − 1) + 2 d · 2 (d − 1) R²`. -/
theorem log_abs_discr_adjoin_le {S : Set K} {R : ℝ} (hS : ∀ u ∈ S, rotHeight K u ≤ R ^ 2) :
    Real.log |(discr (IntermediateField.adjoin ℚ S) : ℝ)| ≤
      2 * (finrank ℚ (IntermediateField.adjoin ℚ S) : ℝ) *
          ((finrank ℚ (IntermediateField.adjoin ℚ S) : ℝ) - 1) +
        2 * (finrank ℚ (IntermediateField.adjoin ℚ S) : ℝ) *
          (2 * ((finrank ℚ (IntermediateField.adjoin ℚ S) : ℝ) - 1) * R ^ 2) := by
  classical
  have hd1 : 1 ≤ finrank ℚ (IntermediateField.adjoin ℚ S) := finrank_pos
  obtain ⟨vs, -, hmon, hli, hspan, hcard⟩ := exists_monomial_basis_adjoin (F := ℚ) S
    (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨γ, m, hint, hG, -, -⟩ := exists_integral_basis hS hmon hli hspan hcard
  obtain ⟨Δ, -, hΔ, hΔle⟩ := exists_discr_int γ hint hG
  have h1 : |discr (IntermediateField.adjoin ℚ S)| ≤ |Δ| :=
    abs_numberField_discr_le γ hint hΔ
  have h1' : |(discr (IntermediateField.adjoin ℚ S) : ℝ)| ≤ |(Δ : ℝ)| := by
    exact_mod_cast h1
  have hpos : 0 < |(discr (IntermediateField.adjoin ℚ S) : ℝ)| :=
    abs_pos.2 (by exact_mod_cast discr_ne_zero (IntermediateField.adjoin ℚ S))
  have hn : Fintype.card vs = finrank ℚ (IntermediateField.adjoin ℚ S) := by
    rw [Fintype.card_coe]
    exact hcard
  rw [hn] at hΔle
  have hD : ((finrank ℚ (IntermediateField.adjoin ℚ S) - 1 : ℕ) : ℝ) =
      (finrank ℚ (IntermediateField.adjoin ℚ S) : ℝ) - 1 := by
    rw [Nat.cast_sub hd1, Nat.cast_one]
  have hg0 : 0 ≤ 2 * ((finrank ℚ (IntermediateField.adjoin ℚ S) - 1 : ℕ) : ℝ) * R ^ 2 := by
    positivity
  have h2 := discrBound_le_exp (le_refl (finrank ℚ (IntermediateField.adjoin ℚ S))) hd1 hg0
  have h3 := Real.log_le_log hpos (h1'.trans (hΔle.trans h2))
  rw [Real.log_exp, hD] at h3
  exact h3

/-- The discriminant bound of Section 22.3 in the form that Section 22.7 uses:
`log |disc E| ≤ R¹⁰` when `[E:ℚ] ≤ d` and `8 d ≤ R`. -/
theorem log_abs_discr_adjoin_le_pow {S : Set K} {R : ℝ} {d : ℕ}
    (hd : finrank ℚ (IntermediateField.adjoin ℚ S) ≤ d) (hR : 8 * (d : ℝ) ≤ R)
    (hS : ∀ u ∈ S, rotHeight K u ≤ R ^ 2) :
    Real.log |(discr (IntermediateField.adjoin ℚ S) : ℝ)| ≤ R ^ 10 := by
  have hd1 : (1 : ℝ) ≤ (finrank ℚ (IntermediateField.adjoin ℚ S) : ℝ) := by
    exact_mod_cast (finrank_pos : 0 < finrank ℚ (IntermediateField.adjoin ℚ S))
  have hd' : (finrank ℚ (IntermediateField.adjoin ℚ S) : ℝ) ≤ d := by exact_mod_cast hd
  exact (log_abs_discr_adjoin_le hS).trans (discr_exponent_le hd1 (by linarith))

end Discriminant

/-! ### Box parameters at most `R²⁰` -/

/-- `2 R³ f + R⁷ + R¹⁰ / 2 ≤ R²⁰` for `0 ≤ 8 f ≤ R` and `R ≥ 8`. -/
theorem box_exponent_le {R f : ℝ} (hf0 : 0 ≤ f) (hf : 8 * f ≤ R) (hR : 8 ≤ R) :
    2 * R ^ 3 * f + R ^ 7 + R ^ 10 / 2 ≤ R ^ 20 := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hR3 : 0 ≤ R ^ 3 := by positivity
  have h1 : 2 * R ^ 3 * f ≤ R ^ 4 := by
    have h := mul_le_mul_of_nonneg_left hf hR3
    have h' : 0 ≤ R ^ 3 * f := mul_nonneg hR3 hf0
    have e : R ^ 3 * R = R ^ 4 := by ring
    nlinarith
  have h4 : R ^ 4 ≤ R ^ 10 := pow_le_pow_right₀ hR1 (by norm_num)
  have h7 : R ^ 7 ≤ R ^ 10 := pow_le_pow_right₀ hR1 (by norm_num)
  have h10 : (3 : ℝ) ≤ R ^ 10 := by
    have h := one_le_pow₀ hR1 (n := 9)
    have e : R ^ 10 = R ^ 9 * R := by ring
    nlinarith
  have h20 : 3 * R ^ 10 ≤ R ^ 20 := by
    have e : R ^ 20 = R ^ 10 * R ^ 10 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h10 (by positivity)
  have h0 : 0 ≤ R ^ 10 := by positivity
  linarith

section Parameters

variable {E : Type*} [Field E] [NumberField E]

/-- **"These are box parameters at most `R²⁰`."** Let `[E:ℚ] ≤ d` with `8 d ≤ R`, let
`log |disc E| ≤ R¹⁰`, and let radii `T_σ` satisfy the volume estimate
`∏_σ T_σ ≤ n e^{R⁷} √|disc E| N`. Then the radii `ρ_σ = e^{2R³} T_σ` satisfy
`∏_σ ρ_σ ≤ n e^{R²⁰} N`. -/
theorem prod_exp_mul_radii_le {R n N : ℝ} {d : ℕ} (hn : 0 ≤ n) (hN : 0 ≤ N)
    (hd : finrank ℚ E ≤ d) (hR : 8 * (d : ℝ) ≤ R)
    (hdisc : Real.log |(discr E : ℝ)| ≤ R ^ 10) {T : InfinitePlace E → ℝ}
    (hvol : ∏ σ : E →+* ℂ, T (InfinitePlace.mk σ) ≤
      n * Real.exp (R ^ 7) * Real.sqrt |(discr E : ℝ)| * N) :
    ∏ σ : E →+* ℂ, Real.exp (2 * R ^ 3) * T (InfinitePlace.mk σ) ≤
      n * Real.exp (R ^ 20) * N := by
  have hf1 : (1 : ℝ) ≤ (finrank ℚ E : ℝ) := by
    exact_mod_cast (finrank_pos : 0 < finrank ℚ E)
  have hf : (finrank ℚ E : ℝ) ≤ d := by exact_mod_cast hd
  have hf0 : (0 : ℝ) ≤ (finrank ℚ E : ℝ) := Nat.cast_nonneg _
  have hR8 : 8 ≤ R := by linarith
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Embeddings.card E ℂ]
  have hpos : 0 < |(discr E : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero E)
  have hsq : Real.sqrt |(discr E : ℝ)| ≤ Real.exp (R ^ 10 / 2) := by
    rw [Real.exp_half]
    exact Real.sqrt_le_sqrt ((Real.log_le_iff_le_exp hpos).1 hdisc)
  have hpow : Real.exp (2 * R ^ 3) ^ finrank ℚ E =
      Real.exp (2 * R ^ 3 * (finrank ℚ E : ℝ)) := by
    rw [mul_comm (2 * R ^ 3), Real.exp_natCast_mul]
  rw [hpow]
  have hE0 : 0 ≤ Real.exp (2 * R ^ 3 * (finrank ℚ E : ℝ)) := (Real.exp_pos _).le
  have hexp := box_exponent_le hf0 (by linarith) hR8
  calc Real.exp (2 * R ^ 3 * (finrank ℚ E : ℝ)) * ∏ σ : E →+* ℂ, T (InfinitePlace.mk σ)
      ≤ Real.exp (2 * R ^ 3 * (finrank ℚ E : ℝ)) *
          (n * Real.exp (R ^ 7) * Real.exp (R ^ 10 / 2) * N) := by
        refine mul_le_mul_of_nonneg_left (hvol.trans ?_) hE0
        gcongr
    _ = n * Real.exp (2 * R ^ 3 * (finrank ℚ E : ℝ) + R ^ 7 + R ^ 10 / 2) * N := by
        rw [Real.exp_add, Real.exp_add]
        ring
    _ ≤ n * Real.exp (R ^ 20) * N := by
        gcongr

end Parameters

/-! ### The box -/

section Box

variable {E K ι : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
  {α : (ι → E) →ₗ[E] K} {M : ι → ℕ} {H : ℝ} {Lg : Set ι}

open Classical in
/-- **The box of Section 22.7, with parameters at most `R²⁰`.** Let `[E:ℚ] ≤ d` with
`8 d ≤ R`, let `w_* = w_{i₀} ≠ 0` for a long index `i₀` with `M_{i₀} ≥ 1`, and assume the
discriminant bound `log |disc E| ≤ R¹⁰` and the volume estimate
`∏_σ T_σ ≤ n e^{R⁷} √|disc E| N𝔞` (`log_abs_discr_adjoin_le_pow` and
`prod_lineRadius_le_explicit` prove them in the setting of the manuscript). Then there are
a nonzero fractional ideal `𝔞` of `E` and positive radii `ρ`, one for each place of `E`,
with `log |disc E| ≤ R²⁰` and `∏_σ ρ_σ ≤ n e^{R²⁰} N𝔞`, such that for every pair `(p, q)`
of the relation `𝓔` the number `z = (p − q)/γ`, `γ = α e_{i₀}`, lies in `E`, has
`|σ z| ≤ ρ_σ` for every embedding `σ`, and has `m z ∈ 𝔞` for an integer `1 ≤ m ≤ e^{R²⁰}`. -/
theorem box_of_relation_param {U : Finset K} {𝒰 : Finset E} {𝒪 : Finset (K × K)}
    {P A : Finset K} {sOf : K → K} {xOf : K → ι → ℤ} {R : ℝ} {d : ℕ}
    (hd : finrank ℚ E ≤ d) (hR : 8 * (d : ℝ) ≤ R)
    (h𝒰 : ∀ u ∈ 𝒰, rotHeight K (algebraMap E K u) ≤ R ^ 2)
    (hrep : ∀ p ∈ P, sOf p ∈ A ∧ (∀ i, |xOf p i| ≤ 2 * (M i : ℤ)) ∧
      p = sOf p + α (intVec E (xOf p)))
    {i₀ : ι} (hi₀ : i₀ ∈ Lg) (hM : 1 ≤ M i₀) (hw : wCls α (fun i => (M i : ℝ)) H i₀ ≠ 0)
    (hdisc : Real.log |(discr E : ℝ)| ≤ R ^ 10)
    (hvol : ∏ σ : E →+* ℂ, lineRadius α (fun i => (M i : ℝ)) H i₀ (InfinitePlace.mk σ) ≤
      #P * Real.exp (R ^ 7) * Real.sqrt |(discr E : ℝ)| *
        (FractionalIdeal.absNorm (lineIdeal α (fun i => (M i : ℝ)) H hw) : ℝ)) :
    ∃ 𝔞 : FractionalIdeal (𝓞 E)⁰ E, 𝔞 ≠ 0 ∧ ∃ ρ : InfinitePlace E → ℝ, (∀ w, 0 < ρ w) ∧
      Real.log |(discr E : ℝ)| ≤ R ^ 20 ∧
      ∏ σ : E →+* ℂ, ρ (InfinitePlace.mk σ) ≤
        #P * Real.exp (R ^ 20) * (FractionalIdeal.absNorm 𝔞 : ℝ) ∧
      ∀ p q : K, (p, q) ∈ rel P (ptLabel α M H Lg sOf xOf)
          (relLabels α M H Lg U 𝒰 𝒪 (P.image (ptLabel α M H Lg sOf xOf))) →
        ∃ z : E, p - q = z • α (Pi.single i₀ 1) ∧
          (∀ σ : E →+* ℂ, ‖σ z‖ ≤ ρ (InfinitePlace.mk σ)) ∧
          ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Real.exp (R ^ 20) ∧ (m : E) * z ∈ 𝔞 := by
  have hf1 : (1 : ℝ) ≤ (finrank ℚ E : ℝ) := by
    exact_mod_cast (finrank_pos : 0 < finrank ℚ E)
  have hf : (finrank ℚ E : ℝ) ≤ d := by exact_mod_cast hd
  have hR8 : 8 ≤ R := by linarith
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hR4 : 4 * (finrank ℚ E : ℝ) + 3 ≤ R := by linarith
  have h10 : R ^ 10 ≤ R ^ 20 := pow_le_pow_right₀ hR1 (by norm_num)
  have h3 : R ^ 3 ≤ R ^ 20 := pow_le_pow_right₀ hR1 (by norm_num)
  have hT1 : ∀ w, 1 ≤ lineRadius α (fun i => (M i : ℝ)) H i₀ w := fun w =>
    one_le_lineRadius hw (fun i => Nat.cast_nonneg _) (by exact_mod_cast hM) w
  have hprod := prod_exp_mul_radii_le (n := #P)
    (N := (FractionalIdeal.absNorm (lineIdeal α (fun i => (M i : ℝ)) H hw) : ℝ))
    (T := lineRadius α (fun i => (M i : ℝ)) H i₀) (Nat.cast_nonneg _)
    (Rat.cast_nonneg.2 (FractionalIdeal.absNorm_nonneg _)) hd hR hdisc hvol
  refine ⟨lineIdeal α (fun i => (M i : ℝ)) H hw, lineIdeal_ne_zero hw,
    fun w => Real.exp (2 * R ^ 3) * lineRadius α (fun i => (M i : ℝ)) H i₀ w,
    fun w => mul_pos (Real.exp_pos _) (lt_of_lt_of_le one_pos (hT1 w)), hdisc.trans h10,
    hprod, ?_⟩
  intro p q hpq
  obtain ⟨z, hz, hsize, m, hm1, hmR, hmz⟩ := exists_box_point hR4 h𝒰 hrep hi₀ hw hpq
  refine ⟨z, hz, fun σ => ?_, m, hm1, hmR.trans (Real.exp_le_exp.2 h3), hmz⟩
  rw [← InfinitePlace.apply]
  exact hsize _

end Box

/-! ### The box with the parameters of the manuscript -/

section Explicit

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- **The box of Section 22.7 in the manuscript's parameters.** In the setting of estimate
(22.5) (`ncard_latticeInterBody_le_explicit`), with `E = ℚ(S)`, let `i₀` be a long index
with `M_{i₀} ≥ 1` and `γ = β_{i₀} ≠ 0`, and let the rotations of `𝒰` have height at most
`R²`. Then there are a nonzero fractional ideal `𝔞` of `E` and positive radii `ρ` with
`log |disc E| ≤ R²⁰` and `∏_σ ρ_σ ≤ n e^{R²⁰} N𝔞`, such that for every pair `(p, q)` of the
relation `𝓔` of (22.12) the number `z = (p − q)/γ` lies in `E`, has `|σ z| ≤ ρ_σ` for
every embedding `σ` of `E`, and has `m z ∈ 𝔞` for an integer `1 ≤ m ≤ e^{R²⁰}`. -/
theorem box_of_relation_explicit {P : Finset K} {S : Set K} {κ R : ℝ} {d : ℕ}
    (hP : P.Nonempty) (hd : finrank ℚ (IntermediateField.adjoin ℚ S) ≤ d)
    (hr : 2 * ((Fintype.card ι : ℝ) * d) ≤ R) (hR : 8 * (d : ℝ) ≤ R) (hκ : κ ≤ R ^ 4)
    (hK₀ : (#(P - P) : ℝ) ≤ Real.exp κ * #P)
    (hS : ∀ u ∈ S, u ≠ 0 ∧ rotHeight K u ≤ R ^ 2 ∧
      ∃ t : K, (#P : ℝ) * Real.exp (-R ^ 4) ≤ #(P ∩ P.image (fun x => u * x + t)))
    (β : ι → K) (M : ι → ℕ) (hB : prog β M ⊆ (P - P) + (P - P)) {H : ℝ}
    (hH1 : Real.exp (R ^ 5) ≤ H) (hH2 : H ≤ Real.exp (2 * R ^ 5))
    (hstable :
      relSpan (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β)
          (fun i => (M i : ℝ)) H =
        relSpan (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β)
          (fun i => (M i : ℝ)) (H * Real.exp (2 * R ^ 3)))
    {Lg : Set ι} {i₀ : ι} (hi₀ : i₀ ∈ Lg) (hM : 1 ≤ M i₀) (hβ : β i₀ ≠ 0)
    {U : Finset K} {𝒰 : Finset (IntermediateField.adjoin ℚ S)}
    (h𝒰 : ∀ u ∈ 𝒰, rotHeight K (algebraMap (IntermediateField.adjoin ℚ S) K u) ≤ R ^ 2)
    {𝒪 : Finset (K × K)} {A : Finset K} {sOf : K → K} {xOf : K → ι → ℤ}
    (hrep : ∀ p ∈ P, sOf p ∈ A ∧ (∀ i, |xOf p i| ≤ 2 * (M i : ℤ)) ∧
      p = sOf p + Fintype.linearCombination (IntermediateField.adjoin ℚ S) β
        (intVec (IntermediateField.adjoin ℚ S) (xOf p))) :
    ∃ 𝔞 : FractionalIdeal (𝓞 (IntermediateField.adjoin ℚ S))⁰ (IntermediateField.adjoin ℚ S),
      𝔞 ≠ 0 ∧ ∃ ρ : InfinitePlace (IntermediateField.adjoin ℚ S) → ℝ, (∀ w, 0 < ρ w) ∧
      Real.log |(discr (IntermediateField.adjoin ℚ S) : ℝ)| ≤ R ^ 20 ∧
      ∏ σ : IntermediateField.adjoin ℚ S →+* ℂ, ρ (InfinitePlace.mk σ) ≤
        #P * Real.exp (R ^ 20) * (FractionalIdeal.absNorm 𝔞 : ℝ) ∧
      ∀ p q : K, (p, q) ∈ rel P
          (ptLabel (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β) M H Lg sOf xOf)
          (relLabels (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β) M H Lg U 𝒰 𝒪
            (P.image
              (ptLabel (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β) M H Lg
                sOf xOf))) →
        ∃ z : IntermediateField.adjoin ℚ S, p - q = z • β i₀ ∧
          (∀ σ : IntermediateField.adjoin ℚ S →+* ℂ, ‖σ z‖ ≤ ρ (InfinitePlace.mk σ)) ∧
          ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Real.exp (R ^ 20) ∧
            (m : IntermediateField.adjoin ℚ S) * z ∈ 𝔞 := by
  have hsingle : Fintype.linearCombination (IntermediateField.adjoin ℚ S) β (Pi.single i₀ 1) =
      β i₀ := by
    rw [Fintype.linearCombination_apply_single, one_smul]
  have hw : wCls (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β)
      (fun i => (M i : ℝ)) H i₀ ≠ 0 :=
    wCls_ne_zero _ _ _ (by rw [hsingle]; exact hβ)
  have hdisc := log_abs_discr_adjoin_le_pow hd hR (fun u hu => (hS u hu).2.1)
  have hvol := prod_lineRadius_le_explicit hP hd hr hR hκ hK₀ hS β M hB hH1 hH2 hstable hM hw
  obtain ⟨𝔞, h𝔞, ρ, hρ, h1, h2, h3⟩ := box_of_relation_param (U := U) (𝒪 := 𝒪) hd hR h𝒰 hrep
    hi₀ hM hw hdisc hvol
  refine ⟨𝔞, h𝔞, ρ, hρ, h1, h2, fun p q hpq => ?_⟩
  obtain ⟨z, hz, hrest⟩ := h3 p q hpq
  exact ⟨z, by rw [hz, hsingle], hrest⟩

end Explicit

end ArithmeticRigidity.AssertionB
