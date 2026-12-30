/-
The number of elements of bounded height in a number field: the count of Section 22.2 of
Price's manuscript (Hexagon 2612.03581v1), with an explicit constant.

"The number of rotations of height `≤ q` is at most `exp(O(d²(q+1)))`, since the integer
denominator norm clears them into integral elements with every conjugate bounded by
`e^{2q}`."

Here `h` is the height `rotHeight` of `Overlap.lean`. The theorem `ncard_height_le` gives

  `#{u ∈ K : h(u) ≤ q} ≤ exp(7 d² (q + 1))`   for every `q ≥ 0`,

where `d` is the degree of `K`. It counts all elements of `K`, not only rotations.

The proof is the one of the manuscript. If `h(u) ≤ q`, the norm `m` of the denominator
ideal of `u` is a positive integer at most `e^q`, the element `m u` is an algebraic
integer, and every conjugate of `m u` has absolute value at most `e^{2q}`
(`height_subset`). An algebraic integer with conjugates bounded by `B` is a root of a
nonzero integer polynomial of degree at most `d` whose coefficients are at most
`B^d · binom(d, ⌊d/2⌋)` in absolute value, and there are at most `(2C + 1)^(d+1)` such
polynomials, each with at most `d` roots (`ncard_boundedIntegers_le`).
-/
import ArithmeticRigidity.AssertionB.Overlap

open Finset
open scoped Pointwise Polynomial

namespace ArithmeticRigidity.AssertionB

section Count

open NumberField Module

variable (K : Type*) [Field K] [NumberField K]

/-- The algebraic integers of `K` whose conjugates all have absolute value at most `B`. -/
def boundedIntegers (B : ℝ) : Set K :=
  {x : K | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ B}

theorem boundedIntegers_finite (B : ℝ) : (boundedIntegers K B).Finite :=
  NumberField.Embeddings.finite_of_norm_le K ℂ B

/-- The bound for the coefficients of the minimal polynomial of an element of
`boundedIntegers K B`. -/
noncomputable def coeffBound (B : ℝ) : ℕ :=
  ⌈max B 1 ^ finrank ℚ K * ((finrank ℚ K).choose (finrank ℚ K / 2) : ℝ)⌉₊

/-- At most `(2C + 1)^(d+1) · d` algebraic integers of `K` have all conjugates bounded by
`B`, where `C = coeffBound K B`. -/
theorem ncard_boundedIntegers_le (B : ℝ) :
    (boundedIntegers K B).ncard ≤
      (2 * coeffBound K B + 1) ^ (finrank ℚ K + 1) * finrank ℚ K := by
  classical
  set d := finrank ℚ K with hd
  set C := coeffBound K B with hC
  let Fs : Finset ℤ[X] :=
    (Fintype.piFinset (fun _ : Fin (d + 1) => Finset.Icc (-(C : ℤ)) C)).image
      (Polynomial.ofFn (d + 1))
  let T : Finset K := Fs.biUnion (fun f => (f.aroots K).toFinset)
  have hsub : boundedIntegers K B ⊆ ↑T := by
    intro x hx
    have h_map := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx.1
    have hdeg : (minpoly ℤ x).natDegree ≤ d := by
      rw [← (minpoly.monic hx.1).natDegree_map (algebraMap ℤ ℚ), ← h_map]
      exact minpoly.natDegree_le x
    have hcoeff : ∀ i, (minpoly ℤ x).coeff i ∈ Finset.Icc (-(C : ℤ)) C := by
      intro i
      have h1 : ‖(minpoly ℚ x).coeff i‖ ≤ (C : ℝ) :=
        (NumberField.Embeddings.coeff_bdd_of_norm_le hx.2 i).trans (Nat.le_ceil _)
      rw [h_map, Polynomial.coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs] at h1
      rw [Finset.mem_Icc, ← abs_le]
      exact_mod_cast h1
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨minpoly ℤ x, ?_, ?_⟩
    · rw [Finset.mem_image]
      refine ⟨Polynomial.toFn (d + 1) (minpoly ℤ x), ?_,
        Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le hdeg)⟩
      rw [Fintype.mem_piFinset]
      intro i
      simpa [Polynomial.toFn] using hcoeff i
    · rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
      exact ⟨minpoly.ne_zero hx.1, minpoly.aeval ℤ x⟩
  have hFs : #Fs ≤ (2 * C + 1) ^ (d + 1) := by
    refine Finset.card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    have : ((C : ℤ) + 1 - -(C : ℤ)).toNat = 2 * C + 1 := by omega
    rw [this]
  have hT : #T ≤ (2 * C + 1) ^ (d + 1) * d := by
    calc #T ≤ ∑ f ∈ Fs, #((f.aroots K).toFinset) := Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ Fs, d := by
          refine Finset.sum_le_sum fun f hf => ?_
          obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hf
          refine (Multiset.toFinset_card_le _).trans ?_
          refine (Polynomial.card_roots_map_le_natDegree (f := algebraMap ℤ K) _).trans ?_
          exact Nat.lt_succ_iff.1 (Polynomial.ofFn_natDegree_lt (Nat.succ_le_succ (Nat.zero_le d)) v)
      _ = #Fs * d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * C + 1) ^ (d + 1) * d := Nat.mul_le_mul_right d hFs
  calc (boundedIntegers K B).ncard ≤ (↑T : Set K).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet T)
    _ = #T := Set.ncard_coe_finset T
    _ ≤ _ := hT

/-- An element of height at most `q` is `v / m` with `m` a positive integer at most `e^q`
and `v` an algebraic integer whose conjugates are at most `e^{2q}` in absolute value. -/
theorem height_subset (q : ℝ) :
    {u : K | rotHeight K u ≤ q} ⊆ (fun p : ℕ × K => p.2 / (p.1 : K)) ''
      (Set.Icc 1 ⌊Real.exp q⌋₊ ×ˢ boundedIntegers K (Real.exp (2 * q))) := by
  intro u hu
  have hh : Real.log (Ideal.absNorm (denIdeal K u)) +
      ∑ σ : K →+* ℂ, Real.posLog ‖σ u‖ ≤ q := hu
  set m := Ideal.absNorm (denIdeal K u) with hm
  have hm0 : m ≠ 0 := fun h => denIdeal_ne_bot u (Ideal.absNorm_eq_zero_iff.1 h)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
  have hsum0 : 0 ≤ ∑ σ : K →+* ℂ, Real.posLog ‖σ u‖ :=
    Finset.sum_nonneg fun σ _ => Real.posLog_nonneg
  have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hmq : (m : ℝ) ≤ Real.exp q := by
    rw [← Real.log_le_iff_le_exp (by linarith)]
    linarith
  have hconj : ∀ σ : K →+* ℂ, ‖σ u‖ ≤ Real.exp q := by
    intro σ
    have h1 : Real.posLog ‖σ u‖ ≤ ∑ σ : K →+* ℂ, Real.posLog ‖σ u‖ :=
      Finset.single_le_sum (f := fun σ : K →+* ℂ => Real.posLog ‖σ u‖)
        (fun σ _ => Real.posLog_nonneg) (Finset.mem_univ σ)
    rcases eq_or_lt_of_le (norm_nonneg (σ u)) with h0 | hpos
    · rw [← h0]; exact (Real.exp_pos q).le
    · rw [← Real.log_le_iff_le_exp hpos]
      have h2 : Real.log ‖σ u‖ ≤ Real.posLog ‖σ u‖ := le_max_right _ _
      linarith
  have hint : IsIntegral ℤ ((m : K) * u) := by
    have h := Ideal.absNorm_mem (denIdeal K u)
    rw [mem_denIdeal] at h
    simpa using h
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.2 hm0
  refine ⟨(m, (m : K) * u), ⟨⟨Nat.one_le_iff_ne_zero.2 hm0, Nat.le_floor hmq⟩, hint, ?_⟩, ?_⟩
  · intro σ
    rw [map_mul, map_natCast, norm_mul]
    have hnm : ‖(m : ℂ)‖ = m := by simp
    rw [hnm, two_mul, Real.exp_add]
    exact mul_le_mul hmq (hconj σ) (norm_nonneg _) (Real.exp_pos q).le
  · show (m : K) * u / (m : K) = u
    field_simp

/-- Finitely many elements of `K` have height at most `q`. -/
theorem height_finite (q : ℝ) : {u : K | rotHeight K u ≤ q}.Finite :=
  (((Set.finite_Icc 1 ⌊Real.exp q⌋₊).prod
    (boundedIntegers_finite K (Real.exp (2 * q)))).image _).subset (height_subset K q)

theorem ncard_height_le_mul (q : ℝ) :
    {u : K | rotHeight K u ≤ q}.ncard ≤
      ⌊Real.exp q⌋₊ * (boundedIntegers K (Real.exp (2 * q))).ncard := by
  have hfin := (Set.finite_Icc 1 ⌊Real.exp q⌋₊).prod
    (boundedIntegers_finite K (Real.exp (2 * q)))
  calc {u : K | rotHeight K u ≤ q}.ncard
      ≤ ((fun p : ℕ × K => p.2 / (p.1 : K)) ''
          (Set.Icc 1 ⌊Real.exp q⌋₊ ×ˢ boundedIntegers K (Real.exp (2 * q)))).ncard :=
        Set.ncard_le_ncard (height_subset K q) (hfin.image _)
    _ ≤ (Set.Icc 1 ⌊Real.exp q⌋₊ ×ˢ boundedIntegers K (Real.exp (2 * q))).ncard :=
        Set.ncard_image_le hfin
    _ = (Set.Icc 1 ⌊Real.exp q⌋₊).ncard * (boundedIntegers K (Real.exp (2 * q))).ncard :=
        Set.ncard_prod
    _ = ⌊Real.exp q⌋₊ * (boundedIntegers K (Real.exp (2 * q))).ncard := by
        congr 1
        rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
        omega

/-- **The number of elements of height at most `q`** in a number field of degree `d` is at
most `exp(7 d² (q + 1))`. -/
theorem ncard_height_le {q : ℝ} (hq : 0 ≤ q) :
    ({u : K | rotHeight K u ≤ q}.ncard : ℝ) ≤
      Real.exp (7 * (finrank ℚ K : ℝ) ^ 2 * (q + 1)) := by
  set d := finrank ℚ K with hd
  have hd1 : 1 ≤ d := finrank_pos
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  set B := Real.exp (2 * q) with hB
  have hB1 : 1 ≤ B := Real.one_le_exp (by linarith)
  set C := coeffBound K B with hC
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
  have hcount := ncard_height_le_mul K q
  have hbdd := ncard_boundedIntegers_le K B
  have h1 : ({u : K | rotHeight K u ≤ q}.ncard : ℝ) ≤
      (⌊Real.exp q⌋₊ : ℝ) * ((2 * (C : ℝ) + 1) ^ (d + 1) * (d : ℝ)) := by
    have h : {u : K | rotHeight K u ≤ q}.ncard ≤
        ⌊Real.exp q⌋₊ * ((2 * C + 1) ^ (d + 1) * d) :=
      hcount.trans (Nat.mul_le_mul_left _ hbdd)
    exact_mod_cast h
  have hfloor : (⌊Real.exp q⌋₊ : ℝ) ≤ Real.exp q := Nat.floor_le (Real.exp_pos q).le
  have hdexp : (d : ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  have h2pow : (2 : ℝ) ^ (d + 3) = Real.exp (((d + 3 : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  have hBpow : B ^ d = Real.exp ((d : ℝ) * (2 * q)) := by
    rw [hB, ← Real.exp_natCast_mul]
  have hpow : ((2 : ℝ) ^ (d + 3) * B ^ d) ^ (d + 1) =
      Real.exp (((d + 1 : ℕ) : ℝ) * (((d + 3 : ℕ) : ℝ) * Real.log 2 + (d : ℝ) * (2 * q))) := by
    rw [h2pow, hBpow, ← Real.exp_add, ← Real.exp_natCast_mul]
  have h2C0 : (0 : ℝ) ≤ 2 * (C : ℝ) + 1 := by positivity
  have hℓ0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hℓ7 : Real.log 2 ≤ 0.7 := by
    have := Real.log_two_lt_d9; linarith
  calc ({u : K | rotHeight K u ≤ q}.ncard : ℝ)
      ≤ (⌊Real.exp q⌋₊ : ℝ) * ((2 * (C : ℝ) + 1) ^ (d + 1) * (d : ℝ)) := h1
    _ ≤ Real.exp q * (((2 : ℝ) ^ (d + 3) * B ^ d) ^ (d + 1) * Real.exp d) := by gcongr
    _ = Real.exp (q + (((d + 1 : ℕ) : ℝ) *
          (((d + 3 : ℕ) : ℝ) * Real.log 2 + (d : ℝ) * (2 * q)) + d)) := by
        rw [hpow, ← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (7 * (d : ℝ) ^ 2 * (q + 1)) := by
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
        have h_b : (x + 1) * (x * (2 * q)) ≤ 4 * x ^ 2 * q := by
          nlinarith [mul_nonneg (mul_nonneg hx0 hq) (sub_nonneg.2 hdr)]
        have h_c : q ≤ x ^ 2 * q := by
          nlinarith [mul_nonneg hq (by nlinarith : (0 : ℝ) ≤ x ^ 2 - 1)]
        have h_d : x ≤ x ^ 2 := by nlinarith
        nlinarith [mul_nonneg (sq_nonneg x) hq]

end Count

end ArithmeticRigidity.AssertionB
