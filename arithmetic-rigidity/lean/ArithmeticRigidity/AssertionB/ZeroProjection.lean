/-
The second exceptional count of Section 22.5 of Price's manuscript (Hexagon 2612.03581v1),
"At least two long directions, zero projection": estimate (22.11) for one rotation.

"Suppose `dim_E W₀ ≥ 2`, `z = 0`. Both classes in (22.7) belong to `W₀` and become elements
of `Λ₀` on multiplication by `m₀D₀`. At a prime ideal `𝔭` in `𝔟 = den_E u`, the source
element `m₀D₀[c + x]` therefore belongs locally to `𝔟Λ₀`, by (22.7). For each rational prime
put `j_p = max_{𝔭 ∣ p} ⌈v_𝔭(𝔟)/e(𝔭/p)⌉` with ramification index `e(𝔭/p)`. Then
`∏ p^{j_p} ≤ N_E 𝔟 ≤ e^{R²}`. For `p ∤ m₀D₀`, `j_p > 0`, use one maximizing `𝔭`. […] By the
Chinese remainder theorem and `M_i ≥ e^{R⁸}` on long variables, the number of possible source
displacements is at most `n e^{O(r + R^{0.01})} ∏_{p ∤ m₀D₀} p^{−2j_p}`. (22.11)
Indeed the entire displacement box has the indicated prefactor, and counting uniform residues
in the long intervals loses at most a factor `2^r`."

The setting is the one of `ProjectionFibers.lean` and `ClearedProjection.lean`: number
fields `E ⊆ K`, the evaluation `α : E^r → K`, integer widths `M_i`, a level `H` with
`e^{R⁵} ≤ H ≤ e^{2R⁵}`, a set `Lg` of long indices, two witnesses `u₁ ≠ u₂` of height at most
`R²` with the same offsets `s`, `t`, and the lifted offset `c` of Section 22.4. For a rotation
`u`, `sourcesProj … u 0` is the set of the source displacements `v = s + αx` of the solutions
of (22.6) with `ψ([c + x]) = 0`.

What is proved.

* `intDen u`: the least positive integer `q` with `q u` integral. It is the number
  `∏_p p^{j_p}` of the manuscript: `q u` is integral exactly when `v_𝔭(q) ≥ v_𝔭(𝔟)` at every
  prime `𝔭`, that is when `p^{j_p}` divides `q` for every `p`. This equality with the
  formula for `j_p` is not proved in Lean. The count uses two properties of the number, and
  these are proved for `intDen`: `intDen_le_absNorm_denIdeal` and `intDen_le_exp_rotHeight`
  (`∏ p^{j_p} ≤ N_E 𝔟 ≤ e^{h(u)}`), and `exists_valuation_of_prime_dvd_intDen` (the
  maximizing `𝔭`: for a prime `p` with `p^j ∥ intDen u`, `j ≥ 1`, there is a prime `𝔭` of `E`
  above `p` at which `u p^j` is integral and `u p^{j−1}` is not).
* `exists_modulus_smul_mk_eq`: "both classes become elements of `Λ₀` on multiplication by
  `m₀D₀`", for the target class. There is an integer `1 ≤ m ≤ e^{R¹⁰ + R³}` (the product
  `m₀D₀`), depending on the two witnesses only, such that for every solution of (22.6) with a
  rotation `u` and `ψ([c + x]) = 0` one has `m u [c + x] = [η]` with `η ∈ 𝒪_E^r` zero at the
  short indices.
* `exists_modulus_card_sourcesProj_zero_le`: **estimate (22.11).** If `dim_E W₀ ≥ 2` and the
  long widths are at least `e^{R⁸}`, then for every rotation `u` of height at most `R²` and
  every positive integer `Q` that is prime to `m` and has `p^{j_p} ∥ Q` at each of its primes
  (so `Q` divides `∏_{p ∤ m} p^{j_p}`, and may be equal to it),

    `#(sourcesProj … u 0) · Q² ≤ 8^r · ∏_i (2M_i + 1)`.

  The product is the number of integer points of the box, which is `|B|` when the
  progression is proper. Properness is not used here.
* `primePart P n` is the part `∏_{p : P p} p^{v_p(n)}` of `n` at the primes with the property
  `P`, and `exists_modulus_card_sourcesProj_zero_le_primePart` is the estimate for
  `Q = ∏_{p ∤ m} p^{j_p}`, the product in (22.11).

The proof: two solutions `x`, `x′` with the same short coordinates give
`m u ∑_{i long} (x_i − x′_i) w_i = ∑_{i long} η_i w_i` with `η_i ∈ 𝒪_E`
(the source side needs no clearing: only the difference of two sources enters).
`exists_two_coordinates` of `ValuationBasis.lean` then gives, for each prime `p ∣ Q`, the two
long coordinates in which `x ≡ x′` modulo `p^{j_p}` follows from the same congruence in the
other long coordinates, and `card_mul_sq_le_of_congruences` of `BoxCongruences.lean` counts.

Not in this file: the combination of (22.11) with (22.4) to the powers 3/4 and 1/4, and the
sum over the rotations.
-/
import ArithmeticRigidity.AssertionB.BoxCongruences
import ArithmeticRigidity.AssertionB.NonzeroProjection
import ArithmeticRigidity.AssertionB.ValuationBasis

open Finset Module NumberField

namespace ArithmeticRigidity.AssertionB

/-! ### The part of an integer at some of its primes -/

section PrimePart

open Classical in
/-- The part of the positive integer `n` at the primes with the property `P`:
`∏_{p : P p} p^{v_p(n)}`. -/
noncomputable def primePart (P : ℕ → Prop) (n : ℕ) : ℕ :=
  (n.factorization.filter P).prod (· ^ ·)

open Classical in
theorem prime_of_mem_support_filter_factorization {P : ℕ → Prop} {n p : ℕ}
    (hp : p ∈ (n.factorization.filter P).support) : p.Prime := by
  by_contra hnp
  apply Finsupp.mem_support_iff.1 hp
  rw [Finsupp.filter_apply]
  split_ifs
  · exact Nat.factorization_eq_zero_of_not_prime n hnp
  · rfl

open Classical in
theorem factorization_primePart (P : ℕ → Prop) (n : ℕ) :
    (primePart P n).factorization = n.factorization.filter P :=
  Nat.factorization_prod_pow_eq_self fun _ hp => prime_of_mem_support_filter_factorization hp

open Classical in
theorem primePart_ne_zero (P : ℕ → Prop) (n : ℕ) : primePart P n ≠ 0 := by
  unfold primePart
  rw [Finsupp.prod]
  exact Finset.prod_ne_zero_iff.2 fun p hp =>
    pow_ne_zero _ (prime_of_mem_support_filter_factorization hp).ne_zero

open Classical in
/-- A prime factor `p` of the part of `n` at the primes with the property `P` has the
property, and its exponent there is its exponent in `n`. -/
theorem factorization_primePart_of_dvd (P : ℕ → Prop) {n p : ℕ} (hp : p.Prime)
    (hpd : p ∣ primePart P n) : P p ∧ (primePart P n).factorization p = n.factorization p := by
  have h1 : 0 < (primePart P n).factorization p :=
    hp.factorization_pos_of_dvd (primePart_ne_zero P n) hpd
  rw [factorization_primePart] at h1 ⊢
  by_cases hP : P p
  · exact ⟨hP, Finsupp.filter_apply_pos _ _ hP⟩
  · rw [Finsupp.filter_apply_neg _ _ hP] at h1
    exact absurd h1 (lt_irrefl _)

end PrimePart

/-! ### The integer denominator -/

section IntDen

open IsDedekindDomain

variable {E : Type*} [Field E] [NumberField E]

/-- The norm of the denominator ideal of `u` clears `u`. -/
theorem isIntegral_absNorm_denIdeal_mul (u : E) :
    IsIntegral ℤ ((Ideal.absNorm (denIdeal E u) : E) * u) := by
  have hmem : ((Ideal.absNorm (denIdeal E u) : ℕ) : 𝓞 E) ∈ denIdeal E u := Ideal.absNorm_mem _
  rw [mem_denIdeal] at hmem
  simpa using hmem

theorem exists_pos_isIntegral_natCast_mul (u : E) :
    ∃ q : ℕ, 0 < q ∧ IsIntegral ℤ ((q : E) * u) :=
  ⟨Ideal.absNorm (denIdeal E u),
    Nat.pos_of_ne_zero fun h => denIdeal_ne_bot u (Ideal.absNorm_eq_zero_iff.1 h),
    isIntegral_absNorm_denIdeal_mul u⟩

open Classical in
/-- The integer denominator of `u`: the least positive integer `q` with `q u` integral. It is
`∏_p p^{j_p}` in the notation of Section 22.5 of the manuscript. -/
noncomputable def intDen (u : E) : ℕ := Nat.find (exists_pos_isIntegral_natCast_mul u)

open Classical in
theorem intDen_pos (u : E) : 0 < intDen u :=
  (Nat.find_spec (exists_pos_isIntegral_natCast_mul u)).1

open Classical in
theorem isIntegral_intDen_mul (u : E) : IsIntegral ℤ ((intDen u : E) * u) :=
  (Nat.find_spec (exists_pos_isIntegral_natCast_mul u)).2

open Classical in
theorem intDen_le {u : E} {q : ℕ} (hq : 0 < q) (h : IsIntegral ℤ ((q : E) * u)) :
    intDen u ≤ q :=
  Nat.find_min' (exists_pos_isIntegral_natCast_mul u) ⟨hq, h⟩

/-- "`∏ p^{j_p} ≤ N_E 𝔟`". -/
theorem intDen_le_absNorm_denIdeal (u : E) : intDen u ≤ Ideal.absNorm (denIdeal E u) :=
  intDen_le (Nat.pos_of_ne_zero fun h => denIdeal_ne_bot u (Ideal.absNorm_eq_zero_iff.1 h))
    (isIntegral_absNorm_denIdeal_mul u)

/-- "`∏ p^{j_p} ≤ N_E 𝔟 ≤ e^{R²}`": the integer denominator is at most `e^{h(u)}`, for the
height `h` of a number field `K` that contains `E`. -/
theorem intDen_le_exp_rotHeight {K : Type*} [Field K] [NumberField K] [Algebra E K] (u : E) :
    (intDen u : ℝ) ≤ Real.exp (rotHeight K (algebraMap E K u)) := by
  have h0 : Ideal.absNorm (denIdeal E u) ≠ 0 := fun h =>
    denIdeal_ne_bot u (Ideal.absNorm_eq_zero_iff.1 h)
  have hN0 : (0 : ℝ) < Ideal.absNorm (denIdeal E u) := by
    exact_mod_cast Nat.pos_of_ne_zero h0
  have h1 : (intDen u : ℝ) ≤ Ideal.absNorm (denIdeal E u) := by
    exact_mod_cast intDen_le_absNorm_denIdeal u
  have h2 := log_absNorm_denIdeal_le_rotHeight (K := K) u
  calc (intDen u : ℝ) ≤ Ideal.absNorm (denIdeal E u) := h1
    _ = Real.exp (Real.log (Ideal.absNorm (denIdeal E u))) := (Real.exp_log hN0).symm
    _ ≤ Real.exp (rotHeight K (algebraMap E K u)) := Real.exp_le_exp.2 h2

/-- Let `q` be a positive integer with `q u` integral and no smaller positive integer with
this property, and let `p` be a prime factor of `q`, `p^j ∥ q`. Then there is a prime `𝔭` of
`E` above `p` at which `u p^j` is integral and `u p^{j−1}` is not. -/
theorem exists_valuation_of_minimal {u : E} {q : ℕ} (hq0 : q ≠ 0)
    (hint : IsIntegral ℤ ((q : E) * u))
    (hmin : ∀ q' : ℕ, 0 < q' → q' < q → ¬IsIntegral ℤ ((q' : E) * u)) {p : ℕ} (hp : p.Prime)
    (hpd : p ∣ q) :
    ∃ v : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ v.asIdeal ∧
      v.valuation E (u * (p : E) ^ q.factorization p) ≤ 1 ∧
      1 < v.valuation E (u * (p : E) ^ (q.factorization p - 1)) := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = q.factorization p := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = q / p ^ q.factorization p := ⟨_, rfl⟩
  have hj1 : 1 ≤ j := by
    rw [hj]
    exact hp.factorization_pos_of_dvd hq0 hpd
  have hqt : p ^ j * t = q := by
    rw [hj, ht]
    exact Nat.ordProj_mul_ordCompl_eq_self q p
  have htp : ¬p ∣ t := by
    rw [ht]
    exact Nat.not_dvd_ordCompl hp hq0
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hqt
    exact hq0 hqt.symm
  -- `q′ = p^{j−1} t` is a smaller positive integer
  have hqq' : q = p * (p ^ (j - 1) * t) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj1, hqt]
  have hq'pos : 0 < p ^ (j - 1) * t := Nat.mul_pos (pow_pos hp.pos _) ht0
  have hq'lt : p ^ (j - 1) * t < q := by
    conv_rhs => rw [hqq']
    exact lt_mul_of_one_lt_left hq'pos hp.one_lt
  have hnot := hmin _ hq'pos hq'lt
  obtain ⟨v, hv⟩ : ∃ v : HeightOneSpectrum (𝓞 E),
      1 < v.valuation E (((p ^ (j - 1) * t : ℕ) : E) * u) := by
    by_contra hcon
    push Not at hcon
    exact hnot (isIntegral_of_forall_valuation_le_one hcon)
  have hvq : v.valuation E ((q : E) * u) ≤ 1 := valuation_le_one_of_isIntegral v hint
  -- `v` lies above `p`
  have hpv : (p : 𝓞 E) ∈ v.asIdeal := by
    by_contra hnm
    have h1 : v.valuation E (p : E) = 1 := by
      have h2 : (p : E) = algebraMap (𝓞 E) E (p : 𝓞 E) := by rw [map_natCast]
      rw [h2, HeightOneSpectrum.valuation_eq_one_iff_notMem]
      exact hnm
    have h3 : (q : E) * u = (p : E) * (((p ^ (j - 1) * t : ℕ) : E) * u) := by
      conv_lhs => rw [hqq']
      push_cast
      ring
    rw [h3, map_mul, h1, one_mul] at hvq
    exact absurd hv (not_lt.2 hvq)
  have hvt : v.valuation E (t : E) = 1 := valuation_natCast_eq_one hp hpv htp
  rw [← hj]
  refine ⟨v, hpv, ?_, ?_⟩
  · have h1 : (q : E) * u = (t : E) * (u * (p : E) ^ j) := by
      rw [← hqt]
      push_cast
      ring
    rw [h1, map_mul, hvt, one_mul] at hvq
    exact hvq
  · have h1 : ((p ^ (j - 1) * t : ℕ) : E) * u = (t : E) * (u * (p : E) ^ (j - 1)) := by
      push_cast
      ring
    rw [h1, map_mul, hvt, one_mul] at hv
    exact hv

/-- **"Use one maximizing `𝔭`."** Let `p` be a prime factor of the integer denominator of
`u`, `p^j ∥ intDen u`. There is a prime `𝔭` of `E` above `p` at which `u p^j` is integral and
`u p^{j−1}` is not. -/
theorem exists_valuation_of_prime_dvd_intDen {u : E} {p : ℕ} (hp : p.Prime)
    (hpd : p ∣ intDen u) :
    ∃ v : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ v.asIdeal ∧
      v.valuation E (u * (p : E) ^ (intDen u).factorization p) ≤ 1 ∧
      1 < v.valuation E (u * (p : E) ^ ((intDen u).factorization p - 1)) :=
  exists_valuation_of_minimal (intDen_pos u).ne' (isIntegral_intDen_mul u)
    (fun _ hpos hlt hint => absurd (intDen_le hpos hint) (not_le.2 hlt)) hp hpd

end IntDen

/-! ### The classes after multiplication by `m₀D₀` -/

section Clearing

variable {E K ι : Type*} [Field E] [NumberField E] [AddCommGroup K] [Module E K] [Fintype ι]
  [DecidableEq ι]

omit [NumberField E] in
/-- The class of a vector that vanishes outside the set `F` of indices is the combination of
the classes `w_i`, `i ∈ F`, with its entries as coefficients. -/
theorem mk_eq_sum_wCls_of_eq_zero (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (F : Finset ι)
    (z : ι → E) (hz : ∀ i, i ∉ F → z i = 0) :
    (Submodule.Quotient.mk z : (ι → E) ⧸ relSpan α M H) = ∑ i ∈ F, z i • wCls α M H i := by
  rw [mk_eq_sum_wCls]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  rw [hz i hi, zero_smul]

/-- **Section 22.5, second count: "both classes in (22.7) belong to `W₀` and become elements
of `Λ₀` on multiplication by `m₀D₀`".** Let `(s, t)` be a two-witness offset pair with the
lifted offset `c`, in the setting of `exists_integral_coordinate_of_two_witnesses`. There is
an integer `1 ≤ m ≤ e^{R¹⁰ + R³}` such that for every solution `t + αy = u(s + αx)` with `u`
cleared at `e^{R²}` and `ψ([c + x]) = 0`, the class `m u [c + x]` is the class of a vector
`η ∈ 𝒪_E^r` that is zero at the short indices. -/
theorem exists_modulus_smul_mk_eq (α : (ι → E) →ₗ[E] K) {M : ι → ℝ} {R H : ℝ} {d : ℕ}
    (Lg : Set ι) (hd : finrank ℚ E ≤ d) (hr : 2 * ((Fintype.card ι : ℝ) * d) ≤ R)
    (hR : 8 * (d : ℝ) ≤ R) (hH1 : Real.exp (R ^ 5) ≤ H) (hH2 : H ≤ Real.exp (2 * R ^ 5))
    (hshort : ∀ i, i ∉ Lg → M i ≤ Real.exp (R ^ 8)) {u₁ u₂ : E} (h12 : u₁ ≠ u₂)
    (hu₁ : ClearedBy u₁ (Real.exp (R ^ 2))) (hu₂ : ClearedBy u₂ (Real.exp (R ^ 2)))
    {s t : K} {x₁ y₁ x₂ y₂ : ι → E}
    (hx₁ : IntBounded x₁ (fun i => 4 * M i)) (hy₁ : IntBounded y₁ (fun i => 4 * M i))
    (hx₂ : IntBounded x₂ (fun i => 4 * M i)) (hy₂ : IntBounded y₂ (fun i => 4 * M i))
    (h₁ : t + α y₁ = u₁ • (s + α x₁)) (h₂ : t + α y₂ = u₂ • (s + α x₂)) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Real.exp (R ^ 10 + R ^ 3) ∧
      ∀ (u : E) (x y : ι → E), ClearedBy u (Real.exp (R ^ 2)) →
        IntBounded x (fun i => 4 * M i) → IntBounded y (fun i => 4 * M i) →
        t + α y = u • (s + α x) →
        projLong α M H Lg (Submodule.Quotient.mk (liftC u₁ u₂ x₁ y₁ x₂ y₂ + x)) = 0 →
        ∃ η : ι → E, (∀ i, IsIntegral ℤ (η i)) ∧ (∀ i, i ∉ Lg → η i = 0) ∧
          ((m : E) * u) • (Submodule.Quotient.mk (liftC u₁ u₂ x₁ y₁ x₂ y₂ + x) :
            (ι → E) ⧸ relSpan α M H) = Submodule.Quotient.mk η := by
  have hd1 : 1 ≤ d := le_trans (Nat.succ_le_of_lt (finrank_pos (R := ℚ) (M := E))) hd
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hdE : (finrank ℚ E : ℝ) ≤ d := by exact_mod_cast hd
  have hR' : 4 * (finrank ℚ E : ℝ) + 3 ≤ R := by linarith
  have hH0 : 0 ≤ H := (Real.exp_pos _).le.trans hH1
  -- the integer `m₀` of Section 22.4 and the integer `D` of Section 22.3
  obtain ⟨m₀, hm1, hmR, -, hc'⟩ := exists_clearing_explicit h12 hR' hu₁ hu₂ hx₁ hy₁ hx₂ hy₂
  obtain ⟨I₀, D, -, hD1, hDR, -, -, -, hD⟩ :=
    exists_cleared_basis_projLong_explicit α Lg hd hr hR hH0 hH2 hshort
  refine ⟨D * m₀, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_,
    fun u x y hu hx hy he hz => ?_⟩
  · rw [Nat.cast_mul, Real.exp_add]
    exact mul_le_mul hDR hmR (Nat.cast_nonneg _) (Real.exp_pos _).le
  · obtain ⟨c, hc_def⟩ : ∃ c : ι → E, c = liftC u₁ u₂ x₁ y₁ x₂ y₂ := ⟨_, rfl⟩
    obtain ⟨c', hc'_def⟩ : ∃ c' : ι → E, c' = liftC' u₁ u₂ x₁ y₁ x₂ y₂ := ⟨_, rfl⟩
    rw [← hc_def] at hz ⊢
    have h227 : (Submodule.Quotient.mk (c' + y) : (ι → E) ⧸ relSpan α M H) =
        u • Submodule.Quotient.mk (c + x) := by
      rw [hc_def, hc'_def]
      exact lifted_motion_equation_quotient α hR' hH1 h12 hu₁ hu₂ hu hx₁ hy₁ hx₂ hy₂ hx hy
        h₁ h₂ he
    have hmem : (Submodule.Quotient.mk (c + x) : (ι → E) ⧸ relSpan α M H) ∈
        longSpan α M H Lg := (projLong_eq_zero_iff α M H Lg _).1 hz
    have hmem' : (Submodule.Quotient.mk ((m₀ : E) • (c' + y)) : (ι → E) ⧸ relSpan α M H) ∈
        longSpan α M H Lg := by
      rw [Submodule.Quotient.mk_smul, h227]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hmem)
    have hint : ∀ i, IsIntegral ℤ (((m₀ : E) • (c' + y)) i) := fun i => by
      have h : ((m₀ : E) • (c' + y)) i = (m₀ : E) * c' i + (m₀ : E) * y i := by
        simp [mul_add]
      rw [h, hc'_def]
      exact (hc' i).1.add ((isIntegral_natCast m₀).mul (hy i).1)
    obtain ⟨η, hηint, hη0, hηeq⟩ := hD _ hint hmem'
    refine ⟨η, hηint, hη0, ?_⟩
    rw [← hηeq, Submodule.Quotient.mk_smul, h227, Nat.cast_mul, smul_smul, smul_smul, mul_assoc]

end Clearing

/-! ### Estimate (22.11) -/

section Count

variable {E K ι : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
  [DecidableEq K] [Fintype ι] [DecidableEq ι]

open Classical in
/-- **Estimate (22.11) of the manuscript.** Let `(s, t)` be a two-witness offset pair with
the lifted offset `c`, in the setting of estimate (22.9), with `H ≤ e^{2R⁵}`, short widths at
most `e^{R⁸}`, long widths at least `e^{R⁸}`, `[E : ℚ] ≤ d`, `2rd ≤ R`, `8d ≤ R`, and let
`dim_E W₀ ≥ 2`. There is an integer `1 ≤ m ≤ e^{R¹⁰ + R³}` (the product `m₀D₀`) such that for
every rotation `u` of height at most `R²` and every integer `Q` whose primes `p` do not
divide `m` and have the same exponent in `Q` as in the integer denominator `∏_p p^{j_p}` of
`u`, the number of source displacements `v = s + αx` of the solutions of (22.6) with
`ψ([c + x]) = 0` satisfies

  `#(sourcesProj … u 0) · Q² ≤ 8^r · ∏_i (2M_i + 1)`. -/
theorem exists_modulus_card_sourcesProj_zero_le (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) {R H : ℝ}
    {d : ℕ} (Lg : Set ι) (hd : finrank ℚ E ≤ d) (hr : 2 * ((Fintype.card ι : ℝ) * d) ≤ R)
    (hR : 8 * (d : ℝ) ≤ R) (hH1 : Real.exp (R ^ 5) ≤ H) (hH2 : H ≤ Real.exp (2 * R ^ 5))
    (hshort : ∀ i, i ∉ Lg → (M i : ℝ) ≤ Real.exp (R ^ 8))
    (hlong : ∀ i, i ∈ Lg → Real.exp (R ^ 8) ≤ M i)
    (hdim : 2 ≤ finrank E (longSpan α (fun i => (M i : ℝ)) H Lg)) {u₁ u₂ : E}
    (h12 : u₁ ≠ u₂) (hu₁ : rotHeight K (algebraMap E K u₁) ≤ R ^ 2)
    (hu₂ : rotHeight K (algebraMap E K u₂) ≤ R ^ 2) {s t : K} {x₁ y₁ x₂ y₂ : ι → ℤ}
    (hx₁ : ∀ i, |x₁ i| ≤ 4 * M i) (hy₁ : ∀ i, |y₁ i| ≤ 4 * M i)
    (hx₂ : ∀ i, |x₂ i| ≤ 4 * M i) (hy₂ : ∀ i, |y₂ i| ≤ 4 * M i)
    (h₁ : t + α (intVec E y₁) = u₁ • (s + α (intVec E x₁)))
    (h₂ : t + α (intVec E y₂) = u₂ • (s + α (intVec E x₂))) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Real.exp (R ^ 10 + R ^ 3) ∧
      ∀ (u : E) (Q : ℕ), rotHeight K (algebraMap E K u) ≤ R ^ 2 →
        (∀ p : ℕ, p.Prime → p ∣ Q →
          ¬p ∣ m ∧ Q.factorization p = (intDen u).factorization p) →
        #(sourcesProj α M H Lg
          (liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂)) s t u 0) *
            Q ^ 2 ≤ 8 ^ Fintype.card ι * ∏ i, (2 * M i + 1) := by
  have hcast : ∀ {x : ι → ℤ}, (∀ i, |x i| ≤ 4 * M i) → ∀ i, |(x i : ℝ)| ≤ 4 * (M i : ℝ) :=
    fun hx i => by exact_mod_cast hx i
  have hd1 : (1 : ℝ) ≤ d := by
    exact_mod_cast le_trans (Nat.succ_le_of_lt (finrank_pos (R := ℚ) (M := E))) hd
  have hR1 : (1 : ℝ) ≤ R := by linarith
  obtain ⟨m, hm1, hmR, hall⟩ := exists_modulus_smul_mk_eq α Lg hd hr hR hH1 hH2 hshort h12
    (clearedBy_of_rotHeight_algebraMap hu₁) (clearedBy_of_rotHeight_algebraMap hu₂)
    (intBounded_intVec (hcast hx₁)) (intBounded_intVec (hcast hy₁))
    (intBounded_intVec (hcast hx₂)) (intBounded_intVec (hcast hy₂)) h₁ h₂
  refine ⟨m, hm1, hmR, fun u Q hu hQ => ?_⟩
  rcases Nat.eq_zero_or_pos Q with hQ0 | hQpos
  · rw [hQ0]
    simp
  have hQne : Q ≠ 0 := hQpos.ne'
  obtain ⟨c, hc⟩ : ∃ c : ι → E,
      c = liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂) := ⟨_, rfl⟩
  rw [← hc] at hall ⊢
  -- the integer vectors of the solutions
  obtain ⟨Xv, hXv⟩ : ∃ Xv : Finset (ι → ℤ), Xv = (intBox fun i => 4 * M i).filter fun x =>
      projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk (c + intVec E x)) = 0 ∧
        ∃ y : ι → ℤ, (∀ i, |y i| ≤ 4 * M i) ∧
          t + α (intVec E y) = u • (s + α (intVec E x)) := ⟨_, rfl⟩
  have hmemX : ∀ x, x ∈ Xv ↔ (∀ i, |x i| ≤ 4 * M i) ∧
      projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk (c + intVec E x)) = 0 ∧
        ∃ y : ι → ℤ, (∀ i, |y i| ≤ 4 * M i) ∧
          t + α (intVec E y) = u • (s + α (intVec E x)) := fun x => by
    rw [hXv, Finset.mem_filter, mem_intBox]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
  have hbox : Xv ⊆ intBox fun i => 4 * M i := by
    rw [hXv]
    exact Finset.filter_subset _ _
  have hcardle : #(sourcesProj α M H Lg c s t u 0) ≤ #Xv := by
    have hsub : sourcesProj α M H Lg c s t u 0 ⊆ Xv.image fun x => s + α (intVec E x) := by
      intro v hv
      obtain ⟨x, y, hx, hy, hz, he, rfl⟩ := mem_sourcesProj.1 hv
      exact Finset.mem_image.2 ⟨x, (hmemX x).2 ⟨hx, hz, y, hy, he⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  -- the integral vector `η` of each solution
  have hη : ∀ x ∈ Xv, ∃ η : ι → E, (∀ i, IsIntegral ℤ (η i)) ∧ (∀ i, i ∉ Lg → η i = 0) ∧
      ((m : E) * u) • (Submodule.Quotient.mk (c + intVec E x) :
        (ι → E) ⧸ relSpan α (fun i => (M i : ℝ)) H) = Submodule.Quotient.mk η := by
    intro x hx
    obtain ⟨hxb, hz, y, hyb, he⟩ := (hmemX x).1 hx
    exact hall u (intVec E x) (intVec E y) (clearedBy_of_rotHeight_algebraMap hu)
      (intBounded_intVec (hcast hxb)) (intBounded_intVec (hcast hyb)) he hz
  choose! η hηint hη0 hηeq using hη
  -- the long indices as a finite set, the short ones as its complement
  obtain ⟨LgF, hLgF⟩ : ∃ LgF : Finset ι, LgF = Finset.univ.filter (· ∈ Lg) := ⟨_, rfl⟩
  have hmemF : ∀ i, i ∈ LgF ↔ i ∈ Lg := fun i => by
    rw [hLgF, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hcoe : (LgF : Set ι) = Lg := Set.ext fun i => hmemF i
  have hmemS : ∀ i, i ∈ LgFᶜ ↔ i ∉ Lg := fun i => by rw [Finset.mem_compl, hmemF]
  have hdim' : 2 ≤ finrank E
      (Submodule.span E (wCls α (fun i => (M i : ℝ)) H '' (LgF : Set ι))) := by
    rw [hcoe]
    exact hdim
  -- two solutions with the same short coordinates
  have hdiff : ∀ x ∈ Xv, ∀ x' ∈ Xv, (∀ i ∈ LgFᶜ, x i = x' i) →
      ((m : E) * u) • ∑ i ∈ LgF, ((x i - x' i : ℤ) : E) • wCls α (fun i => (M i : ℝ)) H i =
        ∑ i ∈ LgF, (η x i - η x' i) • wCls α (fun i => (M i : ℝ)) H i := by
    intro x hx x' hx' hSx
    have hz : ∀ i, i ∉ LgF → ((x i - x' i : ℤ) : E) = 0 := fun i hi => by
      rw [hSx i (Finset.mem_compl.2 hi), sub_self, Int.cast_zero]
    have hη' : ∀ i, i ∉ LgF → η x i - η x' i = 0 := fun i hi => by
      have hiL : i ∉ Lg := fun h => hi ((hmemF i).2 h)
      rw [hη0 x hx i hiL, hη0 x' hx' i hiL, sub_self]
    rw [← mk_eq_sum_wCls_of_eq_zero α _ H LgF (fun i => ((x i - x' i : ℤ) : E)) hz,
      ← mk_eq_sum_wCls_of_eq_zero α _ H LgF (fun i => η x i - η x' i) hη']
    have e1 : (fun i => ((x i - x' i : ℤ) : E)) = (c + intVec E x) - (c + intVec E x') := by
      funext i
      simp [intVec]
    have e2 : (fun i => η x i - η x' i) = η x - η x' := rfl
    rw [e1, e2, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, smul_sub, hηeq x hx,
      hηeq x' hx']
  -- the count in the box
  have hcount : #Xv * Q ^ 2 ≤
      (∏ i ∈ LgFᶜ, (2 * (4 * M i) + 1)) * ∏ i ∈ LgFᶜᶜ, (2 * (4 * M i) + Q) := by
    refine card_mul_sq_le_of_congruences (fun i => 4 * M i) LgFᶜ hQne Xv hbox fun p hpP => ?_
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpP
    have hpQ : p ∣ Q := Nat.dvd_of_mem_primeFactors hpP
    obtain ⟨hpm, hfac⟩ := hQ p hp hpQ
    have hj1 : 0 < Q.factorization p := hp.factorization_pos_of_dvd hQne hpQ
    have hpd : p ∣ intDen u := by
      apply Nat.dvd_of_factorization_pos
      rw [← hfac]
      exact hj1.ne'
    obtain ⟨v, hpv, hle, hlt⟩ := exists_valuation_of_prime_dvd_intDen hp hpd
    rw [← hfac] at hle hlt
    obtain ⟨k, hk⟩ : ∃ k, Q.factorization p = k + 1 := ⟨Q.factorization p - 1, by omega⟩
    rw [hk] at hle hlt ⊢
    rw [Nat.add_sub_cancel] at hlt
    obtain ⟨a, ha, b, hb, hab, hmain⟩ := exists_two_coordinates
      (wCls α (fun i => (M i : ℝ)) H) LgF hdim' v hp hpv hlt hle hpm
    refine ⟨a, b, hab, fun h => Finset.mem_compl.1 h ha, fun h => Finset.mem_compl.1 h hb,
      fun x hx x' hx' hSx hrest => ?_⟩
    exact hmain (fun i => x i - x' i) (fun i => η x i - η x' i)
      (fun i _ => (hηint x hx i).sub (hηint x' hx' i)) (hdiff x hx x' hx' hSx)
      (fun i hi hia hib => hrest i (fun h => Finset.mem_compl.1 h hi) hia hib)
  -- `Q` is at most the long widths
  have hQM : ∀ i, i ∈ Lg → Q ≤ M i := by
    intro i hi
    have hdvd : Q ∣ intDen u := by
      rw [← Nat.factorization_le_iff_dvd hQne (intDen_pos u).ne']
      intro p
      by_cases hp : p.Prime
      · by_cases hpQ : p ∣ Q
        · exact (hQ p hp hpQ).2.le
        · rw [Nat.factorization_eq_zero_of_not_dvd hpQ]
          exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.zero_le _
    have h1 : (Q : ℝ) ≤ intDen u := by exact_mod_cast Nat.le_of_dvd (intDen_pos u) hdvd
    have h2 : (intDen u : ℝ) ≤ Real.exp (R ^ 2) :=
      (intDen_le_exp_rotHeight (K := K) u).trans (Real.exp_le_exp.2 hu)
    have h3 : Real.exp (R ^ 2) ≤ Real.exp (R ^ 8) :=
      Real.exp_le_exp.2 (pow_le_pow_right₀ hR1 (by norm_num))
    have h4 : (Q : ℝ) ≤ M i := by linarith [hlong i hi]
    exact_mod_cast h4
  calc #(sourcesProj α M H Lg c s t u 0) * Q ^ 2 ≤ #Xv * Q ^ 2 :=
        Nat.mul_le_mul_right _ hcardle
    _ ≤ (∏ i ∈ LgFᶜ, (2 * (4 * M i) + 1)) * ∏ i ∈ LgFᶜᶜ, (2 * (4 * M i) + Q) := hcount
    _ ≤ (∏ i ∈ LgFᶜ, (8 * (2 * M i + 1))) * ∏ i ∈ LgFᶜᶜ, (8 * (2 * M i + 1)) := by
        refine Nat.mul_le_mul (Finset.prod_le_prod fun i _ => by omega)
          (Finset.prod_le_prod fun i hi => ?_)
        have hiL : i ∈ Lg := by
          rw [compl_compl] at hi
          exact (hmemF i).1 hi
        have h5 := hQM i hiL
        omega
    _ = 8 ^ Fintype.card ι * ∏ i, (2 * M i + 1) := by
        rw [Finset.prod_mul_prod_compl LgFᶜ, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ]

open Classical in
/-- **Estimate (22.11) with the product of the manuscript.** In the setting of
`exists_modulus_card_sourcesProj_zero_le` there is an integer `1 ≤ m ≤ e^{R¹⁰ + R³}` such that
for every rotation `u` of height at most `R²`

  `#(sourcesProj … u 0) · (∏_{p ∤ m} p^{j_p})² ≤ 8^r · ∏_i (2M_i + 1)`,

where `∏_p p^{j_p}` is the integer denominator of `u`. -/
theorem exists_modulus_card_sourcesProj_zero_le_primePart (α : (ι → E) →ₗ[E] K) (M : ι → ℕ)
    {R H : ℝ} {d : ℕ} (Lg : Set ι) (hd : finrank ℚ E ≤ d)
    (hr : 2 * ((Fintype.card ι : ℝ) * d) ≤ R) (hR : 8 * (d : ℝ) ≤ R)
    (hH1 : Real.exp (R ^ 5) ≤ H) (hH2 : H ≤ Real.exp (2 * R ^ 5))
    (hshort : ∀ i, i ∉ Lg → (M i : ℝ) ≤ Real.exp (R ^ 8))
    (hlong : ∀ i, i ∈ Lg → Real.exp (R ^ 8) ≤ M i)
    (hdim : 2 ≤ finrank E (longSpan α (fun i => (M i : ℝ)) H Lg)) {u₁ u₂ : E}
    (h12 : u₁ ≠ u₂) (hu₁ : rotHeight K (algebraMap E K u₁) ≤ R ^ 2)
    (hu₂ : rotHeight K (algebraMap E K u₂) ≤ R ^ 2) {s t : K} {x₁ y₁ x₂ y₂ : ι → ℤ}
    (hx₁ : ∀ i, |x₁ i| ≤ 4 * M i) (hy₁ : ∀ i, |y₁ i| ≤ 4 * M i)
    (hx₂ : ∀ i, |x₂ i| ≤ 4 * M i) (hy₂ : ∀ i, |y₂ i| ≤ 4 * M i)
    (h₁ : t + α (intVec E y₁) = u₁ • (s + α (intVec E x₁)))
    (h₂ : t + α (intVec E y₂) = u₂ • (s + α (intVec E x₂))) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Real.exp (R ^ 10 + R ^ 3) ∧
      ∀ u : E, rotHeight K (algebraMap E K u) ≤ R ^ 2 →
        #(sourcesProj α M H Lg
          (liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂)) s t u 0) *
            primePart (fun p => ¬p ∣ m) (intDen u) ^ 2 ≤
          8 ^ Fintype.card ι * ∏ i, (2 * M i + 1) := by
  obtain ⟨m, hm1, hmR, hall⟩ := exists_modulus_card_sourcesProj_zero_le α M Lg hd hr hR hH1 hH2
    hshort hlong hdim h12 hu₁ hu₂ hx₁ hy₁ hx₂ hy₂ h₁ h₂
  exact ⟨m, hm1, hmR, fun u hu => hall u _ hu fun p hp hpd =>
    factorization_primePart_of_dvd _ hp hpd⟩

end Count

end ArithmeticRigidity.AssertionB
