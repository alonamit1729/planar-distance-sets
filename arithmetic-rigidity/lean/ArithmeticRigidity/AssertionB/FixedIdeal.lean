/-
Rotations with a given denominator ideal: the count "at fixed ideal" of Section 22.2 of
Price's manuscript (Hexagon 2612.03581v1), with explicit constants.

"At fixed ideal the count is at most `exp(O(d² + d log(2 + q)))`, using unit bins for the
log moduli in `[−q, q]` as there."   (Section 22.2)

"Each full denominator determines the ideal of a rotation by conjugation. At a fixed ideal
in `E` the log count of rotations is `O(d² + d log(2 + R))` by §22.2, since the
corresponding height in `E` is at most the height in `K`."   (Section 22.5)

Here `E` is a number field of degree `d` with a field automorphism `τ`, which in the
manuscript is complex conjugation, and a *rotation* is an element `u` with `u · τ(u) = 1`.
The denominator ideal `denIdeal E u` is the one of `Overlap.lean`: the integers `x` of `E`
with `x u` integral.

* `isIntegral_div_of_denIdeal_eq`: if `u`, `u'` have the same denominator ideal and
  `u⁻¹`, `u'⁻¹` have the same denominator ideal, then `u' / u` is an algebraic integer.
  The proof uses no factorization: `u · den(u) = den(u⁻¹)` as sets, so `u' / u` maps the
  nonzero finitely generated module `den(u⁻¹)` into itself.
* `denIdeal_ringEquiv_eq`: an automorphism carries equal denominator ideals to equal
  denominator ideals.
* `isIntegral_div_of_rotation`: two rotations with the same denominator ideal differ by
  a unit. This is "each full denominator determines the ideal of a rotation by
  conjugation".
* `ncard_boundedIntegers_exp_one_le`: at most `e^{9d²}` algebraic integers of `E` have
  all conjugates at most `e` in absolute value.
* `card_le_of_integral_ratios`: the same count for any set of nonzero elements whose ratios
  are algebraic integers; it is used again in Section 21.1.
* `card_rotations_of_denIdeal_le`: **the count at a fixed ideal.** At most
  `(2q + 2)^d · e^{9d²}` rotations with a given denominator ideal have all conjugates at
  most `e^q` in absolute value. The logarithms `log |σ u|` lie in `[−q, q]`, their integer
  parts take at most `(2q + 2)^d` values, and two rotations with the same integer parts
  differ by a unit with conjugates at most `e`.
* `card_rotations_of_denIdeal_le_of_height`: the same when the height `h(u) ≤ q` is taken
  in a number field `K` that contains `E`, as in Section 22.5.
* `two_mul_add_two_pow_mul_exp`: the bound is `exp(9d² + d log(2q + 2))`.
-/
import ArithmeticRigidity.AssertionB.HeightCount
import ArithmeticRigidity.AssertionB.ModuleOverE

open Finset

namespace ArithmeticRigidity.AssertionB

section FixedIdeal

open NumberField Module

variable {E : Type*} [Field E] [NumberField E]

/-- If `u` and `u'` have the same denominator ideal, and `u⁻¹` and `u'⁻¹` have the same
denominator ideal, then `u' / u` is an algebraic integer: it maps the nonzero finitely
generated module `den(u⁻¹) = u · den(u)` into itself. -/
theorem isIntegral_div_of_denIdeal_eq {u u' : E} (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h : denIdeal E u = denIdeal E u') (hinv : denIdeal E u⁻¹ = denIdeal E u'⁻¹) :
    IsIntegral ℤ (u' / u) := by
  let ι : 𝓞 E →ₗ[ℤ] E := (Algebra.linearMap (𝓞 E) E).restrictScalars ℤ
  let N : Submodule ℤ E := ((denIdeal E u⁻¹).restrictScalars ℤ).map ι
  have hmem : ∀ y : E, y ∈ N ↔ ∃ x : 𝓞 E, x ∈ denIdeal E u⁻¹ ∧ (x : E) = y := fun y =>
    Submodule.mem_map
  have hN : N ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (denIdeal_ne_bot (u⁻¹ : E))
    intro hbot
    have hxN : (x : E) ∈ N := (hmem _).2 ⟨x, hx, rfl⟩
    rw [hbot, Submodule.mem_bot] at hxN
    exact hx0 (RingOfIntegers.coe_eq_zero_iff.1 hxN)
  have hfg : N.FG := (IsNoetherian.noetherian _).map ι
  refine isIntegral_of_smul_mem_submodule N hN hfg (u' / u) ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (hmem y).1 hy
  rw [mem_denIdeal] at hx
  obtain ⟨x₁, hx₁e⟩ : ∃ x₁ : 𝓞 E, (x₁ : E) = (x : E) * u⁻¹ := ⟨⟨_, hx⟩, rfl⟩
  have hx₁ : x₁ ∈ denIdeal E u' := by
    rw [← h, mem_denIdeal, hx₁e, mul_assoc, inv_mul_cancel₀ hu, mul_one]
    exact RingOfIntegers.isIntegral_coe x
  rw [mem_denIdeal] at hx₁
  obtain ⟨x₂, hx₂e⟩ : ∃ x₂ : 𝓞 E, (x₂ : E) = (x₁ : E) * u' := ⟨⟨_, hx₁⟩, rfl⟩
  refine (hmem _).2 ⟨x₂, ?_, ?_⟩
  · rw [hinv, mem_denIdeal, hx₂e, mul_assoc, mul_inv_cancel₀ hu', mul_one]
    exact RingOfIntegers.isIntegral_coe x₁
  · rw [hx₂e, hx₁e, smul_eq_mul]
    field_simp

omit [NumberField E] in
/-- A field automorphism carries equal denominator ideals to equal denominator ideals:
`x τ(w)` is integral exactly when `τ⁻¹(x) w` is. -/
theorem denIdeal_ringEquiv_eq (τ : E ≃+* E) {u u' : E} (h : denIdeal E u = denIdeal E u') :
    denIdeal E (τ u) = denIdeal E (τ u') := by
  have key : ∀ (w : E) (x : 𝓞 E), x ∈ denIdeal E (τ w) ↔
      (RingOfIntegers.mapRingEquiv τ).symm x ∈ denIdeal E w := by
    intro w x
    rw [mem_denIdeal, mem_denIdeal, RingOfIntegers.mapRingEquiv_symm_apply]
    constructor
    · intro hx
      have h1 := map_isIntegral_int τ.symm hx
      rwa [map_mul, RingEquiv.symm_apply_apply] at h1
    · intro hx
      have h1 := map_isIntegral_int τ hx
      rwa [map_mul, RingEquiv.apply_symm_apply] at h1
  ext x
  rw [key u x, key u' x, h]

/-- **Each full denominator determines the ideal of a rotation by conjugation**
(Section 22.5): two rotations with the same denominator ideal differ by an algebraic
integer, and by symmetry by a unit. -/
theorem isIntegral_div_of_rotation (τ : E ≃+* E) {u u' : E} (hu : u * τ u = 1)
    (hu' : u' * τ u' = 1) (h : denIdeal E u = denIdeal E u') : IsIntegral ℤ (u' / u) := by
  have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one hu
  have hu'0 : u' ≠ 0 := left_ne_zero_of_mul_eq_one hu'
  have h1 : u⁻¹ = τ u := (eq_inv_of_mul_eq_one_right hu).symm
  have h2 : u'⁻¹ = τ u' := (eq_inv_of_mul_eq_one_right hu').symm
  refine isIntegral_div_of_denIdeal_eq hu0 hu'0 h ?_
  rw [h1, h2]
  exact denIdeal_ringEquiv_eq τ h

/-- At most `e^{9d²}` algebraic integers of a number field of degree `d` have all
conjugates at most `e` in absolute value. -/
theorem ncard_boundedIntegers_exp_one_le :
    ((boundedIntegers E (Real.exp 1)).ncard : ℝ) ≤ Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) := by
  set d := finrank ℚ E with hd
  have hd1 : 1 ≤ d := finrank_pos
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  set B := Real.exp 1 with hB
  have hB1 : 1 ≤ B := Real.one_le_exp (by norm_num)
  set C := coeffBound E B with hC
  have hchoose : ((d.choose (d / 2) : ℕ) : ℝ) ≤ 2 ^ d := by
    exact_mod_cast Nat.choose_le_two_pow d (d / 2)
  have hBd1 : 1 ≤ B ^ d := one_le_pow₀ hB1
  have h2d1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hprod1 : (1 : ℝ) ≤ 2 ^ d * B ^ d := by nlinarith
  have hCle : (C : ℝ) ≤ 2 * (2 ^ d * B ^ d) := by
    have hx0 : 0 ≤ max B 1 ^ d * ((d.choose (d / 2) : ℕ) : ℝ) := by positivity
    have h1 : (C : ℝ) < max B 1 ^ d * ((d.choose (d / 2) : ℕ) : ℝ) + 1 :=
      Nat.ceil_lt_add_one hx0
    rw [max_eq_left hB1] at h1
    have h2 : B ^ d * ((d.choose (d / 2) : ℕ) : ℝ) ≤ B ^ d * 2 ^ d := by gcongr
    nlinarith
  have h2C : (2 * (C : ℝ) + 1) ≤ 2 ^ (d + 3) * B ^ d := by
    rw [pow_add]
    nlinarith
  have h1 : ((boundedIntegers E B).ncard : ℝ) ≤ (2 * (C : ℝ) + 1) ^ (d + 1) * (d : ℝ) := by
    exact_mod_cast ncard_boundedIntegers_le E B
  have hdexp : (d : ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  have h2pow : (2 : ℝ) ^ (d + 3) = Real.exp (((d + 3 : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  have hBpow : B ^ d = Real.exp ((d : ℝ) * 1) := by
    rw [hB, ← Real.exp_natCast_mul]
  have hpow : ((2 : ℝ) ^ (d + 3) * B ^ d) ^ (d + 1) =
      Real.exp (((d + 1 : ℕ) : ℝ) * (((d + 3 : ℕ) : ℝ) * Real.log 2 + (d : ℝ) * 1)) := by
    rw [h2pow, hBpow, ← Real.exp_add, ← Real.exp_natCast_mul]
  have h2C0 : (0 : ℝ) ≤ 2 * (C : ℝ) + 1 := by positivity
  have hℓ0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hℓ7 : Real.log 2 ≤ 0.7 := by
    have := Real.log_two_lt_d9; linarith
  calc ((boundedIntegers E B).ncard : ℝ)
      ≤ (2 * (C : ℝ) + 1) ^ (d + 1) * (d : ℝ) := h1
    _ ≤ ((2 : ℝ) ^ (d + 3) * B ^ d) ^ (d + 1) * Real.exp d := by gcongr
    _ = Real.exp (((d + 1 : ℕ) : ℝ) * (((d + 3 : ℕ) : ℝ) * Real.log 2 + (d : ℝ) * 1) + d) := by
        rw [hpow, ← Real.exp_add]
    _ ≤ Real.exp (9 * (d : ℝ) ^ 2) := by
        apply Real.exp_le_exp.2
        push_cast
        set x : ℝ := (d : ℝ) with hx
        set ℓ : ℝ := Real.log 2 with hℓ
        have hx0 : 0 ≤ x := by linarith
        have hA : (x + 1) * (x + 3) ≤ 8 * x ^ 2 := by nlinarith
        have h_a : (x + 1) * ((x + 3) * ℓ) ≤ 5.6 * x ^ 2 := by
          calc (x + 1) * ((x + 3) * ℓ) = ((x + 1) * (x + 3)) * ℓ := by ring
            _ ≤ (8 * x ^ 2) * 0.7 := mul_le_mul hA hℓ7 hℓ0 (by positivity)
            _ = 5.6 * x ^ 2 := by ring
        have h_b : (x + 1) * (x * 1) ≤ 2 * x ^ 2 := by nlinarith
        have h_d : x ≤ x ^ 2 := by nlinarith
        nlinarith

/-- **The count at a fixed ideal**, for any set of nonzero elements whose ratios are algebraic
integers: at most `(2q + 2)^d · e^{9d²}` of them have all `log |σ u|` in `[−q, q]`. -/
theorem card_le_of_integral_ratios {q : ℝ} (hq : 0 ≤ q) (S : Finset E) (h0 : ∀ u ∈ S, u ≠ 0)
    (hint : ∀ u ∈ S, ∀ u' ∈ S, IsIntegral ℤ (u' / u))
    (hlog : ∀ u ∈ S, ∀ σ : E →+* ℂ, -q ≤ Real.log ‖σ u‖ ∧ Real.log ‖σ u‖ ≤ q) :
    (#S : ℝ) ≤ (2 * q + 2) ^ finrank ℚ E * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) := by
  classical
  set d := finrank ℚ E with hd
  let f : E → (E →+* ℂ) → ℤ := fun u σ => ⌊Real.log ‖σ u‖⌋
  let Bn : Finset ((E →+* ℂ) → ℤ) := Fintype.piFinset fun _ => Finset.Icc ⌊-q⌋ ⌊q⌋
  have hpos : ∀ u ∈ S, ∀ σ : E →+* ℂ, 0 < ‖σ u‖ := fun u hu σ =>
    norm_pos_iff.2 ((map_ne_zero σ).2 (h0 u hu))
  have hmaps : ∀ u ∈ S, f u ∈ Bn := by
    intro u hu
    rw [Fintype.mem_piFinset]
    intro σ
    rw [Finset.mem_Icc]
    exact ⟨Int.floor_le_floor (hlog u hu σ).1, Int.floor_le_floor (hlog u hu σ).2⟩
  -- each bin holds at most as many elements as there are small units
  set n := (boundedIntegers E (Real.exp 1)).ncard with hn
  have hfib : ∀ b ∈ Bn, #{u ∈ S | f u = b} ≤ n := by
    intro b _
    rcases Finset.eq_empty_or_nonempty {u ∈ S | f u = b} with hempty | ⟨u₀, hu₀⟩
    · rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · rw [Finset.mem_filter] at hu₀
      obtain ⟨hu₀S, hu₀b⟩ := hu₀
      have hinj : Function.Injective fun u : E => u / u₀ := fun a b hab =>
        (div_left_inj₀ (h0 u₀ hu₀S)).1 hab
      have hsub : (({u ∈ S | f u = b}.image fun u : E => u / u₀ : Finset E) : Set E) ⊆
          boundedIntegers E (Real.exp 1) := by
        intro y hy
        rw [Finset.mem_coe, Finset.mem_image] at hy
        obtain ⟨u, hu, rfl⟩ := hy
        rw [Finset.mem_filter] at hu
        obtain ⟨huS, hub⟩ := hu
        refine ⟨hint u₀ hu₀S u huS, fun σ => ?_⟩
        have hfl : ⌊Real.log ‖σ u‖⌋ = ⌊Real.log ‖σ u₀‖⌋ :=
          (congrFun hub σ).trans (congrFun hu₀b σ).symm
        have habs := Int.abs_sub_lt_one_of_floor_eq_floor hfl
        have hpu := hpos u huS σ
        have hpu₀ := hpos u₀ hu₀S σ
        rw [map_div₀, norm_div]
        have hlt : Real.log (‖σ u‖ / ‖σ u₀‖) ≤ 1 := by
          rw [Real.log_div hpu.ne' hpu₀.ne']
          exact (le_abs_self _).trans habs.le
        exact (Real.log_le_iff_le_exp (div_pos hpu hpu₀)).1 hlt
      calc #{u ∈ S | f u = b} = #({u ∈ S | f u = b}.image fun u : E => u / u₀) :=
            (Finset.card_image_of_injective _ hinj).symm
        _ = (({u ∈ S | f u = b}.image fun u : E => u / u₀ : Finset E) : Set E).ncard :=
            (Set.ncard_coe_finset _).symm
        _ ≤ n := Set.ncard_le_ncard hsub (boundedIntegers_finite E _)
  have hcard : #S ≤ n * #Bn := Finset.card_le_mul_card_image_of_maps_to hmaps n hfib
  -- the number of bins
  have hm0 : (0 : ℤ) ≤ ⌊q⌋ + 1 - ⌊-q⌋ := by
    have h1 : (0 : ℤ) ≤ ⌊q⌋ := Int.floor_nonneg.2 hq
    have h2 : ⌊-q⌋ ≤ 0 := by
      have h3 : ⌊-q⌋ ≤ ⌊(0 : ℝ)⌋ := Int.floor_le_floor (by linarith)
      simpa using h3
    omega
  have hmr : (((⌊q⌋ + 1 - ⌊-q⌋).toNat : ℕ) : ℝ) ≤ 2 * q + 2 := by
    have h1 : (((⌊q⌋ + 1 - ⌊-q⌋).toNat : ℕ) : ℤ) = ⌊q⌋ + 1 - ⌊-q⌋ := Int.toNat_of_nonneg hm0
    have h2 : (((⌊q⌋ + 1 - ⌊-q⌋).toNat : ℕ) : ℝ) = ((⌊q⌋ + 1 - ⌊-q⌋ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, h1]
    rw [h2]
    push_cast
    have h3 := Int.floor_le q
    have h4 := Int.lt_floor_add_one (-q)
    linarith
  have hBn : (#Bn : ℝ) ≤ (2 * q + 2) ^ d := by
    have h1 : #Bn = (⌊q⌋ + 1 - ⌊-q⌋).toNat ^ d := by
      rw [Fintype.card_piFinset]
      simp only [Finset.prod_const, Finset.card_univ, Int.card_Icc]
      rw [NumberField.Embeddings.card E ℂ]
    rw [h1, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmr d
  calc (#S : ℝ) ≤ (n : ℝ) * #Bn := by exact_mod_cast hcard
    _ ≤ Real.exp (9 * (d : ℝ) ^ 2) * (2 * q + 2) ^ d :=
        mul_le_mul ncard_boundedIntegers_exp_one_le hBn (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = (2 * q + 2) ^ d * Real.exp (9 * (d : ℝ) ^ 2) := mul_comm _ _

/-- **Section 22.2 of the manuscript: the count at a fixed ideal.** In a number field `E`
of degree `d` with an automorphism `τ`, at most `(2q + 2)^d · e^{9d²}` elements `u` with
`u · τ(u) = 1` have a given denominator ideal and all conjugates at most `e^q` in absolute
value. -/
theorem card_rotations_of_denIdeal_le (τ : E ≃+* E) (𝔟 : Ideal (𝓞 E)) {q : ℝ} (hq : 0 ≤ q)
    (S : Finset E)
    (hS : ∀ u ∈ S, u * τ u = 1 ∧ denIdeal E u = 𝔟 ∧ ∀ σ : E →+* ℂ, ‖σ u‖ ≤ Real.exp q) :
    (#S : ℝ) ≤ (2 * q + 2) ^ finrank ℚ E * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) := by
  have h0 : ∀ u ∈ S, u ≠ 0 := fun u hu => left_ne_zero_of_mul_eq_one (hS u hu).1
  refine card_le_of_integral_ratios hq S h0 (fun u hu u' hu' => isIntegral_div_of_rotation τ
    (hS u hu).1 (hS u' hu').1 ((hS u hu).2.1.trans (hS u' hu').2.1.symm)) fun u hu σ => ?_
  -- the logarithms of the conjugates lie in `[-q, q]`
  obtain ⟨hrot, -, hconj⟩ := hS u hu
  have hp : 0 < ‖σ u‖ := norm_pos_iff.2 ((map_ne_zero σ).2 (h0 u hu))
  refine ⟨?_, (Real.log_le_iff_le_exp hp).2 (hconj σ)⟩
  have h1 : ‖σ u‖ * ‖σ (τ u)‖ = 1 := by
    rw [← norm_mul, ← map_mul, hrot, map_one, norm_one]
  have h2 : ‖σ (τ u)‖ ≤ Real.exp q := hconj (σ.comp (τ : E →+* E))
  have h3 : 0 < ‖σ (τ u)‖ :=
    norm_pos_iff.2 ((map_ne_zero σ).2 (right_ne_zero_of_mul_eq_one hrot))
  have h4 : Real.log ‖σ u‖ = -Real.log ‖σ (τ u)‖ := by
    have h5 := Real.log_mul hp.ne' h3.ne'
    rw [h1, Real.log_one] at h5
    linarith
  have h6 : Real.log ‖σ (τ u)‖ ≤ q := (Real.log_le_iff_le_exp h3).2 h2
  rw [h4]
  linarith

/-- The count at a fixed ideal when the height is taken in a number field `K` that
contains `E`, as in Section 22.5: "the corresponding height in `E` is at most the height in
`K`". -/
theorem card_rotations_of_denIdeal_le_of_height {K : Type*} [Field K] [NumberField K]
    [Algebra E K] (τ : E ≃+* E) (𝔟 : Ideal (𝓞 E)) {q : ℝ} (hq : 0 ≤ q) (S : Finset E)
    (hS : ∀ u ∈ S, u * τ u = 1 ∧ denIdeal E u = 𝔟 ∧ rotHeight K (algebraMap E K u) ≤ q) :
    (#S : ℝ) ≤ (2 * q + 2) ^ finrank ℚ E * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) :=
  card_rotations_of_denIdeal_le τ 𝔟 hq S fun u hu =>
    ⟨(hS u hu).1, (hS u hu).2.1, (clearedBy_of_rotHeight_algebraMap (hS u hu).2.2).2⟩

/-- The bound of the count at a fixed ideal in the form of the manuscript,
`exp(O(d² + d log(2 + q)))`. -/
theorem two_mul_add_two_pow_mul_exp (d : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    (2 * q + 2) ^ d * Real.exp (9 * (d : ℝ) ^ 2) =
      Real.exp (9 * (d : ℝ) ^ 2 + d * Real.log (2 * q + 2)) := by
  have hpos : (0 : ℝ) < 2 * q + 2 := by linarith
  rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log hpos, mul_comm]

end FixedIdeal

end ArithmeticRigidity.AssertionB
