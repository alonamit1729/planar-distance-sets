/-
The first exceptional count of Section 22.5 of Price's manuscript (Hexagon 2612.03581v1),
"Nonzero projection", for one two-witness offset pair.

"Use `h(u) ≥ log N_E den_E u`, keeping `e^{−c₁F₀/(2d)}` in (22.9). Sum over `u` by (22.10)
and over `z` by `T m₁ = |B|`. This gives the required saving since `d = R^{o(1)}`, even
with the `e^{O(R^{0.01})}` overhead from (22.1) and offset choices."

The setting is the one of `ProjectionFibers.lean` and `ClearedProjection.lean`: number
fields `E ⊆ K`, `d = [K : ℚ]`, the evaluation `α : E^r → K`, integer widths `M_i`, a level
`H` with `e^{R⁵} ≤ H ≤ e^{2R⁵}`, a set `Lg` of long indices, two witnesses `u₁ ≠ u₂` of
height at most `R²` with the same offsets `s`, `t`, and the lifted offset `c` of
Section 22.4. For a rotation `u` and a class `z`, `sourcesProj … u z` is the set of source
displacements `v = s + αx` of the solutions of (22.6) with `ψ([c + x]) = z`.

What is proved.

* `denIdeal_eq_comap`, `absNorm_denIdeal_le_absNorm_denIdeal`,
  `log_absNorm_denIdeal_le_rotHeight`: for `u ∈ E` the denominator ideal in `E` is the
  contraction of the denominator ideal in `K`, so its norm is not larger, and
  `h(u) ≥ log N_E den_E u` for the height `h` of `K`.
* `exp_neg_height_le`: if `h(u) ≥ F₀` then
  `e^{−h(u)/(14d)} ≤ e^{−F₀/(28d)} · (N_E den_E u)^{−1/(28d)}`. With `c₁ = 1/14` this keeps
  `e^{−c₁F₀/(2d)}` and leaves the weight `(N_E den_E u)^{−c₁/(2d)}`, which is at most the
  weight with exponent `c₁/(8d)` of the manuscript.
* `sum_card_sourcesProj_nonzero_le`: **the first exceptional count.** Let `𝒰` be a finite
  set of rotations of `E` (`u · τ(u) = 1` for an automorphism `τ` of `E`) with
  `F₀ ≤ h(u) ≤ R²`, each with the orders of some `w ∈ T` at the primes of `K` above the
  rational primes `p ≤ R^J`, `J = (d + 2)^{10} ⌈log R⌉`. Then the number of pairs `(u, v)`
  with `u ∈ 𝒰` and `v` a source displacement of nonzero class is at most

    `9^r · |B| · exp(18 r − F₀/(28d)) · (2R² + 2)^{[E:ℚ]} · e^{9[E:ℚ]²} · e · #T`,

  where `|B|` is the number of values of `α` on the integer box of widths `M_i`.
* `card_pairs_nonzero_le`: the same bound for any finite set of such pairs.

In the manuscript `r ≤ R^{0.01}` by (22.1), `#T ≤ e^{R^{0.1}}` by (22.3), `F₀ = R^{0.2}` and
`d = R^{o(1)}`, so the bound is `|B| e^{−R^{0.2 − o(1)}}`. The sum over the offset pairs, the
one-rotation case and the second count (`z = 0`, `dim_E W₀ ≥ 2`) are not in this file.
-/
import ArithmeticRigidity.AssertionB.ClearedProjection
import ArithmeticRigidity.AssertionB.DenominatorSum

open Finset Module NumberField

namespace ArithmeticRigidity.AssertionB

/-! ### The norm of the denominator ideal in `E` and in `K` -/

section NormCompare

variable {E K : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]

/-- For `u ∈ E` the denominator ideal in `E` is the contraction of the denominator ideal
in `K`. -/
theorem denIdeal_eq_comap (u : E) :
    denIdeal E u =
      Ideal.comap (algebraMap (𝓞 E) (𝓞 K)) (denIdeal K (algebraMap E K u)) := by
  ext x
  rw [Ideal.mem_comap, mem_denIdeal, mem_denIdeal]
  have h : ((algebraMap (𝓞 E) (𝓞 K) x : 𝓞 K) : K) * algebraMap E K u =
      algebraMap E K ((x : E) * u) := by
    rw [map_mul]
    rfl
  rw [h]
  exact isIntegral_algebraMap_iff.symm

/-- The norm of the denominator ideal in `E` is at most the norm of the denominator ideal
in `K`: the quotient by the first embeds into the quotient by the second. -/
theorem absNorm_denIdeal_le_absNorm_denIdeal (u : E) :
    Ideal.absNorm (denIdeal E u) ≤ Ideal.absNorm (denIdeal K (algebraMap E K u)) := by
  have hfin : Finite (𝓞 K ⧸ denIdeal K (algebraMap E K u)) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (denIdeal_ne_bot _)
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply, denIdeal_eq_comap (K := K) u]
  exact Nat.card_le_card_of_injective _ Ideal.quotientMap_injective

/-- "`h(u) ≥ log N_E den_E u`" (Section 22.5), for the height of `K`. -/
theorem log_absNorm_denIdeal_le_rotHeight (u : E) :
    Real.log (Ideal.absNorm (denIdeal E u)) ≤ rotHeight K (algebraMap E K u) := by
  have h0 : Ideal.absNorm (denIdeal E u) ≠ 0 := fun h =>
    denIdeal_ne_bot u (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : (Ideal.absNorm (denIdeal E u) : ℝ) ≤
      Ideal.absNorm (denIdeal K (algebraMap E K u)) := by
    exact_mod_cast absNorm_denIdeal_le_absNorm_denIdeal u
  have h2 : Real.log (Ideal.absNorm (denIdeal E u)) ≤
      Real.log (Ideal.absNorm (denIdeal K (algebraMap E K u))) :=
    Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0) h1
  have h3 : 0 ≤ ∑ σ : K →+* ℂ, Real.posLog ‖σ (algebraMap E K u)‖ :=
    Finset.sum_nonneg fun σ _ => Real.posLog_nonneg
  unfold rotHeight
  linarith

/-- The saving of (22.9) splits into a saving in the lower bound `F₀` of the height and a
weight of the denominator ideal: `e^{−h/(14d)} ≤ e^{−F₀/(28d)} · (N_E den_E u)^{−1/(28d)}`. -/
theorem exp_neg_height_le {F₀ : ℝ} {u : E} (hF : F₀ ≤ rotHeight K (algebraMap E K u)) :
    Real.exp (-(rotHeight K (algebraMap E K u) / (14 * finrank ℚ K))) ≤
      Real.exp (-(F₀ / (28 * finrank ℚ K))) *
        normWeight (1 / (28 * (finrank ℚ K : ℝ))) (denIdeal E u) := by
  set d : ℝ := (finrank ℚ K : ℝ) with hd
  set h := rotHeight K (algebraMap E K u) with hh
  have hd0 : 0 < d := by
    rw [hd]
    exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have h0 : Ideal.absNorm (denIdeal E u) ≠ 0 := fun h =>
    denIdeal_ne_bot u (Ideal.absNorm_eq_zero_iff.1 h)
  have hN0 : (0 : ℝ) < Ideal.absNorm (denIdeal E u) := by
    exact_mod_cast Nat.pos_of_ne_zero h0
  have hlog : Real.log (Ideal.absNorm (denIdeal E u)) ≤ h :=
    log_absNorm_denIdeal_le_rotHeight u
  rw [normWeight_apply, Real.rpow_def_of_pos hN0, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h28 : (0 : ℝ) ≤ 28 * d := by positivity
  have e1 : F₀ / (28 * d) ≤ h / (28 * d) := div_le_div_of_nonneg_right hF h28
  have e2 : Real.log (Ideal.absNorm (denIdeal E u)) / (28 * d) ≤ h / (28 * d) :=
    div_le_div_of_nonneg_right hlog h28
  have e3 : h / (14 * d) = h / (28 * d) + h / (28 * d) := by
    field_simp
    ring
  have e4 : Real.log (Ideal.absNorm (denIdeal E u)) * -(1 / (28 * d)) =
      -(Real.log (Ideal.absNorm (denIdeal E u)) / (28 * d)) := by ring
  rw [e4, e3]
  linarith

end NormCompare

/-! ### The count -/

section Count

variable {E K ι : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
  [DecidableEq K] [Fintype ι] [DecidableEq ι]

open Classical in
/-- **Section 22.5 of the manuscript: the first exceptional count, for one two-witness
offset pair.** In the setting of estimate (22.9) and of the coordinate `ζ`, let `𝒰` be a
finite set of rotations of `E` with `F₀ ≤ h(u) ≤ R²`, each with the orders of some `w ∈ T`
at the primes above the rational primes `p ≤ R^J`. Then the number of pairs `(u, v)` of a
rotation `u ∈ 𝒰` and a source displacement `v` of nonzero class `z` is at most

  `9^r · |B| · exp(18 r − F₀/(28d)) · (2R² + 2)^{[E:ℚ]} · e^{9[E:ℚ]²} · e · #T`. -/
theorem sum_card_sourcesProj_nonzero_le (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) {R H F₀ : ℝ}
    {d : ℕ} {Lg : Set ι} (hd : finrank ℚ E ≤ d) (hr : 2 * ((Fintype.card ι : ℝ) * d) ≤ R)
    (hR : 8 * (d : ℝ) ≤ R) (hH1 : Real.exp (R ^ 5) ≤ H) (hH2 : H ≤ Real.exp (2 * R ^ 5))
    (hshort : ∀ i, i ∉ Lg → (M i : ℝ) ≤ Real.exp (R ^ 8)) {i₀ : ι} (hi₀ : i₀ ∈ Lg)
    (hα : α (Pi.single i₀ 1) ≠ 0) (hlong : Real.exp (R ^ 8) ≤ M i₀) {u₁ u₂ : E}
    (h12 : u₁ ≠ u₂) (hu₁ : rotHeight K (algebraMap E K u₁) ≤ R ^ 2)
    (hu₂ : rotHeight K (algebraMap E K u₂) ≤ R ^ 2) {s t : K} {x₁ y₁ x₂ y₂ : ι → ℤ}
    (hx₁ : ∀ i, |x₁ i| ≤ 4 * M i) (hy₁ : ∀ i, |y₁ i| ≤ 4 * M i)
    (hx₂ : ∀ i, |x₂ i| ≤ 4 * M i) (hy₂ : ∀ i, |y₂ i| ≤ 4 * M i)
    (h₁ : t + α (intVec E y₁) = u₁ • (s + α (intVec E x₁)))
    (h₂ : t + α (intVec E y₂) = u₂ • (s + α (intVec E x₂)))
    (τ : E ≃+* E) (T : Finset K) (𝒰 : Finset E)
    (h𝒰 : ∀ u ∈ 𝒰, u * τ u = 1 ∧ F₀ ≤ rotHeight K (algebraMap E K u) ∧
      rotHeight K (algebraMap E K u) ≤ R ^ 2 ∧ ∃ w ∈ T,
        SameOrdersUpTo K (R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊)) (algebraMap E K u) w) :
    ∑ u ∈ 𝒰, ∑ z ∈ ((intBox fun i => 4 * M i).image fun x =>
        projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk
          (liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂) +
            intVec E x))).erase 0,
        (#(sourcesProj α M H Lg
          (liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂)) s t u z) : ℝ) ≤
      9 ^ Fintype.card ι * #((intBox M).image (evInt α)) *
        Real.exp (18 * Fintype.card ι - F₀ / (28 * finrank ℚ K)) *
        ((2 * R ^ 2 + 2) ^ finrank ℚ E * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) *
          (Real.exp 1 * #T)) := by
  set c := liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂) with hc
  set Zv := ((intBox fun i => 4 * M i).image fun x =>
    projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk (c + intVec E x))) with hZv
  set Tn : ℕ := #((intBox M).image (projInt α (fun i => (M i : ℝ)) H Lg)) with hTn
  set Bn : ℕ := #((intBox M).image (evInt α)) with hBn
  set Fib : ℝ := (2 * R ^ 2 + 2) ^ finrank ℚ E * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) with hFib
  set W : ℝ := (Bn : ℝ) * Real.exp (18 * Fintype.card ι - F₀ / (28 * finrank ℚ K)) *
    (Fib * (Real.exp 1 * #T)) with hW
  have hdK : (0 : ℝ) < finrank ℚ K := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have hR' : 4 * (finrank ℚ E : ℝ) + 3 ≤ R := by
    have h1 : (finrank ℚ E : ℝ) ≤ d := by exact_mod_cast hd
    have h2 : (1 : ℝ) ≤ finrank ℚ E := by exact_mod_cast (finrank_pos : 0 < finrank ℚ E)
    linarith
  have hFib0 : 0 ≤ Fib := by
    have h1 : (0 : ℝ) ≤ 2 * R ^ 2 + 2 := by positivity
    exact mul_nonneg (pow_nonneg h1 _) (Real.exp_pos _).le
  have hW0 : 0 ≤ W := by
    have h1 : (0 : ℝ) ≤ Real.exp 1 * #T := by positivity
    have h2 : (0 : ℝ) ≤ (Bn : ℝ) * Real.exp (18 * Fintype.card ι - F₀ / (28 * finrank ℚ K)) := by
      positivity
    exact mul_nonneg h2 (mul_nonneg hFib0 h1)
  have hTn1 : 1 ≤ Tn := card_image_intBox_pos _ M
  have hTnpos : (0 : ℝ) < Tn := by exact_mod_cast hTn1
  -- one class `z ≠ 0`
  have hz : ∀ z ∈ Zv.erase 0,
      (Tn : ℝ) * ∑ u ∈ 𝒰, (#(sourcesProj α M H Lg c s t u z) : ℝ) ≤ W := by
    intro z hz
    have hz0 : z ≠ 0 := (Finset.mem_erase.1 hz).1
    obtain ⟨ζ, hζ0, -, hζN, hζdvd⟩ := exists_integral_coordinate_of_height α M Lg hd hr hR hH1
      hH2 hshort h12 hu₁ hu₂ hx₁ hy₁ hx₂ hy₂ h₁ h₂ hz0
    set 𝒰z := 𝒰.filter fun u => (sourcesProj α M H Lg c s t u z).Nonempty with h𝒰z
    have hsplit : ∑ u ∈ 𝒰, (#(sourcesProj α M H Lg c s t u z) : ℝ) =
        ∑ u ∈ 𝒰z, (#(sourcesProj α M H Lg c s t u z) : ℝ) := by
      rw [h𝒰z, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with h
      · rfl
      · rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.card_empty, Nat.cast_zero]
    have hterm : ∀ u ∈ 𝒰z, (Tn : ℝ) * #(sourcesProj α M H Lg c s t u z) ≤
        (Bn : ℝ) * Real.exp (18 * Fintype.card ι - F₀ / (28 * finrank ℚ K)) *
          normWeight (1 / (28 * (finrank ℚ K : ℝ))) (denIdeal E u) := by
      intro u hu
      obtain ⟨hu𝒰, -⟩ := Finset.mem_filter.1 hu
      obtain ⟨hrot, hF, hh, -⟩ := h𝒰 u hu𝒰
      have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one hrot
      have h229 := card_sourcesProj_mul_le_of_two_witnesses α M hR' hH1 hi₀ hα hlong h12 hu0
        hu₁ hu₂ hh hx₁ hy₁ hx₂ hy₂ h₁ h₂ z
      refine h229.trans ?_
      have hw := exp_neg_height_le (K := K) hF
      have hBn0 : (0 : ℝ) ≤ Bn := Nat.cast_nonneg _
      rw [sub_eq_add_neg, Real.exp_add, sub_eq_add_neg, Real.exp_add]
      calc (Bn : ℝ) * (Real.exp (18 * Fintype.card ι) *
            Real.exp (-(rotHeight K (algebraMap E K u) / (14 * finrank ℚ K))))
          ≤ (Bn : ℝ) * (Real.exp (18 * Fintype.card ι) *
            (Real.exp (-(F₀ / (28 * finrank ℚ K))) *
              normWeight (1 / (28 * (finrank ℚ K : ℝ))) (denIdeal E u))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le) hBn0
        _ = (Bn : ℝ) * (Real.exp (18 * Fintype.card ι) *
              Real.exp (-(F₀ / (28 * finrank ℚ K)))) *
            normWeight (1 / (28 * (finrank ℚ K : ℝ))) (denIdeal E u) := by ring
    have hθ : 1 / (112 * (finrank ℚ K : ℝ)) ≤ 1 / (28 * (finrank ℚ K : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hsumw : ∑ u ∈ 𝒰z, normWeight (1 / (28 * (finrank ℚ K : ℝ))) (denIdeal E u) ≤
        Fib * (Real.exp 1 * #T) := by
      refine sum_rotations_normWeight_le (K := K) τ hR' hθ hζ0 hζN T 𝒰z ?_
      intro u hu
      obtain ⟨hu𝒰, hne⟩ := Finset.mem_filter.1 hu
      obtain ⟨hrot, -, hh, hlist⟩ := h𝒰 u hu𝒰
      refine ⟨hrot, hh, ?_, hlist⟩
      exact (Ideal.span_singleton_le_iff_mem _).1 (Ideal.dvd_iff_le.1 (hζdvd u hh hne))
    rw [hsplit, Finset.mul_sum]
    calc ∑ u ∈ 𝒰z, (Tn : ℝ) * #(sourcesProj α M H Lg c s t u z)
        ≤ ∑ u ∈ 𝒰z, (Bn : ℝ) * Real.exp (18 * Fintype.card ι - F₀ / (28 * finrank ℚ K)) *
            normWeight (1 / (28 * (finrank ℚ K : ℝ))) (denIdeal E u) := Finset.sum_le_sum hterm
      _ = (Bn : ℝ) * Real.exp (18 * Fintype.card ι - F₀ / (28 * finrank ℚ K)) *
            ∑ u ∈ 𝒰z, normWeight (1 / (28 * (finrank ℚ K : ℝ))) (denIdeal E u) := by
          rw [Finset.mul_sum]
      _ ≤ W := mul_le_mul_of_nonneg_left hsumw (by positivity)
  -- the number of classes
  have hZcard : (#(Zv.erase 0) : ℝ) ≤ 9 ^ Fintype.card ι * Tn := by
    have h1 : #(Zv.erase 0) ≤ #Zv := Finset.card_le_card (Finset.erase_subset _ _)
    have h2 := card_image_projLong_add_le α (fun i => (M i : ℝ)) H Lg M c
    exact_mod_cast h1.trans h2
  rw [Finset.sum_comm]
  have hsum : (Tn : ℝ) * ∑ z ∈ Zv.erase 0, ∑ u ∈ 𝒰, (#(sourcesProj α M H Lg c s t u z) : ℝ) ≤
      Tn * (9 ^ Fintype.card ι * W) := by
    rw [Finset.mul_sum]
    calc ∑ z ∈ Zv.erase 0, (Tn : ℝ) * ∑ u ∈ 𝒰, (#(sourcesProj α M H Lg c s t u z) : ℝ)
        ≤ ∑ _z ∈ Zv.erase 0, W := Finset.sum_le_sum hz
      _ = #(Zv.erase 0) * W := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 9 ^ Fintype.card ι * Tn * W := mul_le_mul_of_nonneg_right hZcard hW0
      _ = Tn * (9 ^ Fintype.card ι * W) := by ring
  have hfinal := le_of_mul_le_mul_left hsum hTnpos
  calc ∑ z ∈ Zv.erase 0, ∑ u ∈ 𝒰, (#(sourcesProj α M H Lg c s t u z) : ℝ)
      ≤ 9 ^ Fintype.card ι * W := hfinal
    _ = 9 ^ Fintype.card ι * (Bn : ℝ) *
          Real.exp (18 * Fintype.card ι - F₀ / (28 * finrank ℚ K)) *
          (Fib * (Real.exp 1 * #T)) := by
        rw [hW]
        ring

/-- A finite set of pairs `(u, v)` with `u ∈ 𝒰` and `v ∈ S u z` for some `z ∈ Z` has at most
`∑_u ∑_z #(S u z)` elements. -/
theorem card_pairs_le_sum {A B C : Type*} [DecidableEq A] [DecidableEq B] (𝒰 : Finset A)
    (Z : Finset C) (S : A → C → Finset B) (Prs : Finset (A × B))
    (h : ∀ p ∈ Prs, p.1 ∈ 𝒰 ∧ ∃ z ∈ Z, p.2 ∈ S p.1 z) :
    #Prs ≤ ∑ u ∈ 𝒰, ∑ z ∈ Z, #(S u z) := by
  have hsub : Prs ⊆ 𝒰.biUnion fun u => Z.biUnion fun z => (S u z).image fun v => (u, v) := by
    intro p hp
    obtain ⟨hp1, z, hz, hp2⟩ := h p hp
    exact Finset.mem_biUnion.2 ⟨p.1, hp1, Finset.mem_biUnion.2
      ⟨z, hz, Finset.mem_image.2 ⟨p.2, hp2, rfl⟩⟩⟩
  calc #Prs ≤ #(𝒰.biUnion fun u => Z.biUnion fun z => (S u z).image fun v => (u, v)) :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ 𝒰, #(Z.biUnion fun z => (S u z).image fun v => (u, v)) := Finset.card_biUnion_le
    _ ≤ ∑ u ∈ 𝒰, ∑ z ∈ Z, #(S u z) := by
        refine Finset.sum_le_sum fun u _ => ?_
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => ?_)
        exact Finset.card_image_le

open Classical in
/-- **Section 22.5 of the manuscript: "the number of distinct pairs `u`, `v` in (22.6) for
which `z ≠ 0`"**, for one two-witness offset pair: any finite set of pairs `(u, v)` of a
rotation `u ∈ 𝒰` and a source displacement `v` of a solution of (22.6) with nonzero class
has at most `9^r · |B| · exp(18 r − F₀/(28d)) · (2R² + 2)^{[E:ℚ]} · e^{9[E:ℚ]²} · e · #T`
elements. -/
theorem card_pairs_nonzero_le (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) {R H F₀ : ℝ}
    {d : ℕ} {Lg : Set ι} (hd : finrank ℚ E ≤ d) (hr : 2 * ((Fintype.card ι : ℝ) * d) ≤ R)
    (hR : 8 * (d : ℝ) ≤ R) (hH1 : Real.exp (R ^ 5) ≤ H) (hH2 : H ≤ Real.exp (2 * R ^ 5))
    (hshort : ∀ i, i ∉ Lg → (M i : ℝ) ≤ Real.exp (R ^ 8)) {i₀ : ι} (hi₀ : i₀ ∈ Lg)
    (hα : α (Pi.single i₀ 1) ≠ 0) (hlong : Real.exp (R ^ 8) ≤ M i₀) {u₁ u₂ : E}
    (h12 : u₁ ≠ u₂) (hu₁ : rotHeight K (algebraMap E K u₁) ≤ R ^ 2)
    (hu₂ : rotHeight K (algebraMap E K u₂) ≤ R ^ 2) {s t : K} {x₁ y₁ x₂ y₂ : ι → ℤ}
    (hx₁ : ∀ i, |x₁ i| ≤ 4 * M i) (hy₁ : ∀ i, |y₁ i| ≤ 4 * M i)
    (hx₂ : ∀ i, |x₂ i| ≤ 4 * M i) (hy₂ : ∀ i, |y₂ i| ≤ 4 * M i)
    (h₁ : t + α (intVec E y₁) = u₁ • (s + α (intVec E x₁)))
    (h₂ : t + α (intVec E y₂) = u₂ • (s + α (intVec E x₂)))
    (τ : E ≃+* E) (T : Finset K) (𝒰 : Finset E)
    (h𝒰 : ∀ u ∈ 𝒰, u * τ u = 1 ∧ F₀ ≤ rotHeight K (algebraMap E K u) ∧
      rotHeight K (algebraMap E K u) ≤ R ^ 2 ∧ ∃ w ∈ T,
        SameOrdersUpTo K (R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊)) (algebraMap E K u) w)
    (Prs : Finset (E × K))
    (hPrs : ∀ p ∈ Prs, p.1 ∈ 𝒰 ∧ ∃ z, z ≠ 0 ∧ p.2 ∈ sourcesProj α M H Lg
      (liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂)) s t p.1 z) :
    (#Prs : ℝ) ≤
      9 ^ Fintype.card ι * #((intBox M).image (evInt α)) *
        Real.exp (18 * Fintype.card ι - F₀ / (28 * finrank ℚ K)) *
        ((2 * R ^ 2 + 2) ^ finrank ℚ E * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) *
          (Real.exp 1 * #T)) := by
  have hmain := sum_card_sourcesProj_nonzero_le α M (F₀ := F₀) hd hr hR hH1 hH2 hshort hi₀ hα
    hlong h12 hu₁ hu₂ hx₁ hy₁ hx₂ hy₂ h₁ h₂ τ T 𝒰 h𝒰
  refine le_trans ?_ hmain
  have hcard := card_pairs_le_sum 𝒰 (((intBox fun i => 4 * M i).image fun x =>
    projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk
      (liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂) +
        intVec E x))).erase 0)
    (fun u z => sourcesProj α M H Lg
      (liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂)) s t u z) Prs (by
      intro p hp
      obtain ⟨hp1, z, hz0, hp2⟩ := hPrs p hp
      refine ⟨hp1, z, Finset.mem_erase.2 ⟨hz0, ?_⟩, hp2⟩
      obtain ⟨x, y, hx, -, hzx, -, -⟩ := mem_sourcesProj.1 hp2
      exact Finset.mem_image.2 ⟨x, mem_intBox.2 (by exact_mod_cast hx), hzx⟩)
  exact_mod_cast hcard

end Count

end ArithmeticRigidity.AssertionB
