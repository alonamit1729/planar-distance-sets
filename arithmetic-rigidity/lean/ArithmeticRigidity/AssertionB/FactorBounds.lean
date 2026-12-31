/-
Section 20.1 of Price's manuscript (Hexagon 2612.03581v1), first part: the rational values of one
coordinate at integer parameters, from one polynomial `F(T, Y)`.

"By (19.1), for each rational coordinate variable `Y` there is a nonzero `F(T, Y) ∈ ℤ[T, Y]`
vanishing at every solution, of degree `≤ e^{O(m′)}` and log coefficient size `≤ e^{O(m′)} h`.
Factor over `ℚ`, taking primitive integral factors. Their degrees and log coefficient sizes
satisfy the same bounds with enlarged absolute constants. Indeed for `D = deg F` substitute
`T = X`, `Y = X^{1+D}`, preserving coefficients of each factor without overlap. For a univariate
divisor bound its coefficients by the absolute leading coefficient times the product of `1 + |ρ|`
over its roots `ρ`. Use the elementary root bound for the original polynomial and divisibility of
the leading coefficient. This costs a polynomial factor in `D` in log size.
   Omit zeros of factors in `T` alone, and zeros of leading coefficients of the other factors in
`Y`. For an irreducible factor `F₀` of `Y`-degree `l ≥ 2` with leading coefficient `A₀(T)`, form
`A₀(T)^{l−1} F₀(T, Y/A₀(T))`. This is integral and monic in `Y` and irreducible over `ℚ(T)`, hence
irreducible in `ℚ[T, Y]`. A rational root of the initial specialization now gives an integral
root. The total degree and log coefficient size are still at most `e^{O(m′)}` and `e^{O(m′)} h`
respectively, by expansion. For an irreducible integral polynomial of this form with total degree
`D₁` and maximum coefficient modulus `H₁`, §20.3 bounds the number of integers `|t| ≤ B` giving
an integral root by `O(B^{1/2} (1 + D₁ + log(2BH₁))^{24})`."

"Thus for all remaining integer parameters every rational coordinate of an actual solution comes
from some factor linear in `Y`, giving a rational function."

Here the two steps come in the other order, which needs no irreducibility over `ℚ(T)`: the monic
transform `A^{l−1} F(T, Y/A)` (Mathlib's `integralNormalization`) is taken of `F` itself, with
`A(T)` the leading coefficient of `F` in `Y`, and then factored in `ℤ[T][Y]` into monic
irreducible factors. At an integer `t` with `A(t) ≠ 0`, a rational root `y` of `F(t, Y)` gives
the integral root `A(t) y` of the monic transform (rational root theorem), hence of one monic
irreducible factor. A factor `Y + p(T)` of degree `1` in `Y` gives `y = −p(t)/A(t)`, and the
factors of degree at least `2` have few integer parameters with an integral root by Section 20.3
(`IntegralRoots.lean`).

* `kron`, `kron_coeff`: **the Kronecker substitution** `T ↦ X^{l+1}`, `Y ↦ X` (the manuscript
  substitutes the other way round), injective on coefficients for `Y`-degree at most `l`.
* `abs_coeff_le_of_dvd`: **the divisor bound** by the Mahler measure (Mignotte): the coefficients
  of a divisor `g` of a nonzero integer polynomial `f` are at most `2^{deg g} ∑ |f_i|`.
* `factor_bounds`: **the factor bounds of Section 20.1**: a divisor of `F(T, Y)` has `Y`-degree at
  most that of `F`, `T`-degrees at most those of `F`, and coefficients at most
  `2^{E(l+1)+l} (E + 1)(l + 1) H`.
* `integralNormalization_bounds`: the monic transform has `T`-degrees at most `lE` and
  coefficients at most `2^{lE} ((E + 1) H)^l`.
* `exists_monic_factors`: the monic irreducible factors of a monic polynomial in `ℤ[T][Y]`, at most
  its degree of them, catch every integer zero.
* `exists_rational_specializations`: **the conclusion for one coordinate**: outside at most
  `E + l C (1 + 4((l + 1)(E + 1))² + l log H + log 2B)^{11} √B` integers `|t| ≤ B`, `A(t) ≠ 0`
  and every rational root of `F(t, Y)` is `−p(t)/A(t)` for one of at most `l` polynomials `p` of
  degree at most `lE`.
-/
import ArithmeticRigidity.AssertionB.IntegralRoots
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.NumberTheory.MahlerMeasure

open Finset Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticRigidity.AssertionB

/-! ### Kronecker substitution -/

/-- **Kronecker substitution** `T = X^{l+1}`, `Y = X`: for polynomials of degree at most `l` in
`Y` the coefficients of the image are those of the polynomial, without overlap. -/
noncomputable def kron (l : ℕ) : ℤ[X][Y] →+* ℤ[X] :=
  eval₂RingHom (expand ℤ (l + 1)).toRingHom X

theorem kron_eq_sum {l : ℕ} {P : ℤ[X][Y]} (hP : P.natDegree ≤ l) :
    kron l P = ∑ j ∈ range (l + 1), expand ℤ (l + 1) (P.coeff j) * X ^ j := by
  rw [kron, coe_eval₂RingHom, eval₂_eq_sum_range' _ (by omega : P.natDegree < l + 1)]
  rfl

theorem kron_coeff {l : ℕ} {P : ℤ[X][Y]} (hP : P.natDegree ≤ l) (a : ℕ) {b : ℕ} (hb : b ≤ l) :
    (kron l P).coeff (a * (l + 1) + b) = (P.coeff b).coeff a := by
  rw [kron_eq_sum hP, finsetSum_coeff, Finset.sum_eq_single b]
  · rw [coeff_mul_X_pow', ite_eq_left (by omega), Nat.add_sub_cancel, coeff_expand (by omega),
      ite_eq_left (dvd_mul_left _ _), Nat.mul_div_cancel _ (by omega)]
  · intro j hj hjb
    rw [coeff_mul_X_pow']
    split_ifs with h
    · rw [coeff_expand (by omega), ite_eq_right]
      intro hdvd
      have h1 : j ≡ a * (l + 1) + b [MOD l + 1] := (Nat.modEq_iff_dvd' h).2 hdvd
      have h2 : j % (l + 1) = (a * (l + 1) + b) % (l + 1) := h1
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : b < l + 1),
        Nat.mod_eq_of_lt (by simp at hj; omega)] at h2
      exact hjb h2
    · rfl
  · intro hb'
    exact absurd (mem_range.2 (by omega)) hb'

/-- Every coefficient of the substitution is a coefficient of the polynomial. -/
theorem kron_coeff_eq {l : ℕ} {P : ℤ[X][Y]} (hP : P.natDegree ≤ l) (n : ℕ) :
    (kron l P).coeff n = (P.coeff (n % (l + 1))).coeff (n / (l + 1)) := by
  have h := kron_coeff hP (n / (l + 1)) (Nat.lt_succ_iff.1 (Nat.mod_lt n (by omega)))
  rwa [Nat.div_add_mod'] at h

theorem natDegree_kron_le {l E : ℕ} {P : ℤ[X][Y]} (hP : P.natDegree ≤ l)
    (hE : ∀ j, (P.coeff j).natDegree ≤ E) : (kron l P).natDegree ≤ E * (l + 1) + l := by
  rw [kron_eq_sum hP]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_expand, natDegree_X_pow]
  have := hE j
  have hj' : j ≤ l := by simp at hj; omega
  nlinarith

theorem kron_ne_zero {l : ℕ} {P : ℤ[X][Y]} (hP : P.natDegree ≤ l) (h0 : P ≠ 0) :
    kron l P ≠ 0 := by
  intro h
  apply h0
  ext b a
  by_cases hb : b ≤ l
  · rw [← kron_coeff hP a hb, h]; rfl
  · rw [coeff_eq_zero_of_natDegree_lt (p := P) (by omega)]; rfl

/-! ### Mignotte's bound for the factors of an integer polynomial -/

theorem norm_coeff_map_int (p : ℤ[X]) (n : ℕ) :
    ‖(p.map (Int.castRingHom ℂ)).coeff n‖ = |(p.coeff n : ℝ)| := by
  rw [coeff_map, eq_intCast, Complex.norm_intCast]

theorem mahlerMeasure_map_int_le (p : ℤ[X]) :
    (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤
      ∑ i ∈ range (p.natDegree + 1), |(p.coeff i : ℝ)| := by
  refine (mahlerMeasure_le_sum_norm_coeff _).trans (le_of_eq ?_)
  rw [sum_over_range _ (fun n => norm_zero), natDegree_map_eq_of_injective
    (RingHom.injective_int (Int.castRingHom ℂ))]
  exact sum_congr rfl fun i _ => norm_coeff_map_int p i

/-- **Mignotte's bound**: a divisor `g` of a nonzero integer polynomial `f` has coefficients
at most `2^{deg g}` times the sum of the absolute values of the coefficients of `f`. -/
theorem abs_coeff_le_of_dvd {g f : ℤ[X]} (hgf : g ∣ f) (hf : f ≠ 0) (n : ℕ) :
    |(g.coeff n : ℝ)| ≤ 2 ^ g.natDegree * ∑ i ∈ range (f.natDegree + 1), |(f.coeff i : ℝ)| := by
  obtain ⟨h, rfl⟩ := hgf
  have hh : h ≠ 0 := right_ne_zero_of_mul hf
  have h1 := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure n
    (g.map (Int.castRingHom ℂ)) (h.map (Int.castRingHom ℂ)) (one_le_mahlerMeasure_of_ne_zero hh)
  have h2 : (g.map (Int.castRingHom ℂ)).natDegree = g.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) _
  have h3 : g.map (Int.castRingHom ℂ) * h.map (Int.castRingHom ℂ) =
      (g * h).map (Int.castRingHom ℂ) := (Polynomial.map_mul _).symm
  rw [norm_coeff_map_int, h2, h3] at h1
  refine h1.trans (mul_le_mul ?_ (mahlerMeasure_map_int_le _) (mahlerMeasure_nonneg _)
    (by positivity))
  exact_mod_cast Nat.choose_le_two_pow _ _

/-- **Factor bounds (Section 20.1)**: a divisor of a nonzero polynomial `F(T, Y)` of degree at
most `l` in `Y`, of degree at most `E` in `T`, with coefficients at most `H`, has the same
degree bounds, and coefficients at most `2^{E(l+1)+l} (E+1)(l+1) H`. -/
theorem factor_bounds {F P : ℤ[X][Y]} (hPF : P ∣ F) (hF : F ≠ 0) {l E : ℕ} {H : ℝ}
    (hl : F.natDegree ≤ l) (hE : ∀ j, (F.coeff j).natDegree ≤ E)
    (hH : ∀ j i, |((F.coeff j).coeff i : ℝ)| ≤ H) :
    P.natDegree ≤ l ∧ (∀ j, (P.coeff j).natDegree ≤ E) ∧
      ∀ j i, |((P.coeff j).coeff i : ℝ)| ≤ 2 ^ (E * (l + 1) + l) * ((E + 1) * (l + 1) * H) := by
  have hPl : P.natDegree ≤ l := (natDegree_le_of_dvd hPF hF).trans hl
  have hkF := natDegree_kron_le hl hE
  have hdvd : kron l P ∣ kron l F := map_dvd (kron l) hPF
  have hk0 := kron_ne_zero hl hF
  have hkP := (natDegree_le_of_dvd hdvd hk0).trans hkF
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0 0)
  refine ⟨hPl, fun j => ?_, fun j i => ?_⟩
  · by_cases hj : j ≤ l
    · refine natDegree_le_iff_coeff_eq_zero.2 fun a ha => ?_
      rw [← kron_coeff hPl a hj]
      refine coeff_eq_zero_of_natDegree_lt (hkP.trans_lt ?_)
      have h1 : E + 1 ≤ a := by exact_mod_cast ha
      have h2 : (E + 1) * (l + 1) ≤ a * (l + 1) := Nat.mul_le_mul_right _ h1
      have h3 : (E + 1) * (l + 1) = E * (l + 1) + l + 1 := by ring
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (p := P) (by omega)]; simp
  · by_cases hj : j ≤ l
    · rw [← kron_coeff hPl i hj]
      refine (abs_coeff_le_of_dvd hdvd hk0 _).trans ?_
      refine mul_le_mul (pow_le_pow_right₀ (by norm_num) hkP) ?_ (by positivity) (by positivity)
      calc ∑ i ∈ range ((kron l F).natDegree + 1), |((kron l F).coeff i : ℝ)|
          ≤ ∑ i ∈ range (E * (l + 1) + l + 1), |((kron l F).coeff i : ℝ)| :=
            sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
              fun _ _ _ => abs_nonneg _
        _ ≤ ∑ i ∈ range (E * (l + 1) + l + 1), H := by
            refine sum_le_sum fun n _ => ?_
            rw [kron_coeff_eq hl]; exact hH _ _
        _ = (E + 1) * (l + 1) * H := by
            rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (p := P) (by omega)]
      simp only [coeff_zero, Int.cast_zero, abs_zero]
      positivity

/-! ### The monic transform `A^{l−1} F(T, Y/A)` -/

theorem mahlerMeasure_pow' (p : ℂ[X]) (n : ℕ) : (p ^ n).mahlerMeasure = p.mahlerMeasure ^ n := by
  induction n with
  | zero => simp [mahlerMeasure_one]
  | succ n ih => rw [pow_succ, mahlerMeasure_mul, ih, pow_succ]

theorem mahlerMeasure_le_of_bounds {p : ℤ[X]} {E : ℕ} {H : ℝ} (hE : p.natDegree ≤ E)
    (hH : ∀ i, |(p.coeff i : ℝ)| ≤ H) :
    (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (E + 1) * H := by
  refine (mahlerMeasure_map_int_le p).trans ?_
  calc ∑ i ∈ range (p.natDegree + 1), |(p.coeff i : ℝ)|
      ≤ ∑ i ∈ range (E + 1), |(p.coeff i : ℝ)| :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          fun _ _ _ => abs_nonneg _
    _ ≤ ∑ i ∈ range (E + 1), H := sum_le_sum fun i _ => hH i
    _ = (E + 1) * H := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- Coefficients of `p q^k` for integer polynomials, by the Mahler measure. -/
theorem abs_coeff_mul_pow_le {p q : ℤ[X]} {k D : ℕ} {Hp Hq : ℝ}
    (hdeg : (p * q ^ k).natDegree ≤ D)
    (hp : (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ Hp)
    (hq : (q.map (Int.castRingHom ℂ)).mahlerMeasure ≤ Hq) (n : ℕ) :
    |((p * q ^ k).coeff n : ℝ)| ≤ 2 ^ D * (Hp * Hq ^ k) := by
  have hq0 : 0 ≤ Hq := (mahlerMeasure_nonneg _).trans hq
  have h1 := norm_coeff_le_choose_mul_mahlerMeasure n ((p * q ^ k).map (Int.castRingHom ℂ))
  rw [norm_coeff_map_int, natDegree_map_eq_of_injective (RingHom.injective_int _),
    Polynomial.map_mul, Polynomial.map_pow, mahlerMeasure_mul, mahlerMeasure_pow'] at h1
  refine h1.trans (mul_le_mul ?_ (mul_le_mul hp (pow_le_pow_left₀ (mahlerMeasure_nonneg _) hq _)
    (pow_nonneg (mahlerMeasure_nonneg _) _) ((mahlerMeasure_nonneg _).trans hp))
    (mul_nonneg (mahlerMeasure_nonneg _) (pow_nonneg (mahlerMeasure_nonneg _) _)) (by positivity))
  exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hdeg)

/-- **The monic transform of Section 20.1**: `A^{l−1} F(T, Y/A)` (`integralNormalization`) of a
polynomial of degree at most `l` in `Y`, at most `E` in `T`, with coefficients at most `H ≥ 1`,
has degrees at most `lE` in `T`, and coefficients at most `2^{lE} ((E + 1) H)^l`. -/
theorem integralNormalization_bounds {F : ℤ[X][Y]} {l E : ℕ} {H : ℝ}
    (hl : F.natDegree ≤ l) (hE : ∀ j, (F.coeff j).natDegree ≤ E)
    (hH : ∀ j i, |((F.coeff j).coeff i : ℝ)| ≤ H) (hH1 : 1 ≤ H) :
    (∀ j, (F.integralNormalization.coeff j).natDegree ≤ l * E) ∧
      ∀ j i, |((F.integralNormalization.coeff j).coeff i : ℝ)| ≤
        2 ^ (l * E) * ((E + 1) * H) ^ l := by
  have hEH : 1 ≤ ((E : ℝ) + 1) * H := by nlinarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
  have hM : ∀ j, ((F.coeff j).map (Int.castRingHom ℂ)).mahlerMeasure ≤ (E + 1) * H :=
    fun j => mahlerMeasure_le_of_bounds (hE j) (hH j)
  -- the degrees and the coefficients of `F_j A^k` for `F_j ≠ 0`
  have key : ∀ j, F.coeff j ≠ 0 → F.degree ≠ j →
      (F.coeff j * F.leadingCoeff ^ (F.natDegree - 1 - j)).natDegree ≤ l * E ∧
        ∀ i, |((F.coeff j * F.leadingCoeff ^ (F.natDegree - 1 - j)).coeff i : ℝ)| ≤
          2 ^ (l * E) * ((E + 1) * H) ^ l := by
    intro j hj hd
    have hF : F ≠ 0 := fun h => hj (by rw [h, coeff_zero])
    have hjn : j ≤ F.natDegree := le_natDegree_of_ne_zero hj
    have hjn' : j ≠ F.natDegree := fun h => hd (by rw [degree_eq_natDegree hF, h])
    have hk : F.natDegree - 1 - j + 1 ≤ l := by omega
    have hdeg : (F.coeff j * F.leadingCoeff ^ (F.natDegree - 1 - j)).natDegree ≤ l * E := by
      refine natDegree_mul_le.trans ?_
      refine (add_le_add (hE j) (natDegree_pow_le.trans
        (Nat.mul_le_mul_left _ (hE F.natDegree)))).trans ?_
      have : (F.natDegree - 1 - j + 1) * E ≤ l * E := Nat.mul_le_mul_right _ hk
      nlinarith
    refine ⟨hdeg, fun i => (abs_coeff_mul_pow_le hdeg (hM j) (hM F.natDegree) i).trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (E + 1) * H * ((E + 1) * H) ^ (F.natDegree - 1 - j)
        = ((E + 1) * H) ^ (F.natDegree - 1 - j + 1) := by ring
      _ ≤ ((E + 1) * H) ^ l := pow_le_pow_right₀ hEH hk
  refine ⟨fun j => ?_, fun j i => ?_⟩
  · rw [integralNormalization_coeff]
    split_ifs with hd
    · simp
    · by_cases hj : F.coeff j = 0
      · simp [hj]
      · exact (key j hj hd).1
  · rw [integralNormalization_coeff]
    split_ifs with hd
    · have h1 : |((1 : ℤ[X]).coeff i : ℝ)| ≤ 1 := by
        rw [coeff_one]; split_ifs <;> simp
      exact h1.trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_pow₀ hEH))
    · by_cases hj : F.coeff j = 0
      · simp only [hj, zero_mul, coeff_zero, Int.cast_zero, abs_zero]; positivity
      · exact (key j hj hd).2 i

/-! ### Monic irreducible factors -/

theorem mul_self_eq_one_of_isUnit {u : ℤ[X]} (hu : IsUnit u) : u * u = 1 := by
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.1 hu
  rcases Int.isUnit_iff.1 hr with rfl | rfl <;> simp

/-- The irreducible factors of a monic polynomial of `ℤ[T][Y]`, made monic: their number is at
most the degree, and every integral zero of the polynomial is a zero of one of them. -/
theorem exists_monic_factors {N : ℤ[X][Y]} (hN : N.Monic) :
    ∃ s : Multiset ℤ[X][Y], (∀ P ∈ s, P.Monic ∧ Irreducible P ∧ P ∣ N) ∧
      Multiset.card s ≤ N.natDegree ∧
      ∀ t y : ℤ, N.evalEval t y = 0 → ∃ P ∈ s, P.evalEval t y = 0 := by
  have hN0 : N ≠ 0 := hN.ne_zero
  set fs := UniqueFactorizationMonoid.factors N with hfs
  have hfac : ∀ P ∈ fs, Irreducible P ∧ P ∣ N ∧ IsUnit P.leadingCoeff := fun P hP =>
    ⟨UniqueFactorizationMonoid.irreducible_of_factor P hP,
      UniqueFactorizationMonoid.dvd_of_mem_factors hP,
      hN.isUnit_leadingCoeff_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_factors hP)⟩
  refine ⟨fs.map fun P => C P.leadingCoeff * P, fun Q hQ => ?_, ?_, fun t y hty => ?_⟩
  · obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.1 hQ
    obtain ⟨hirr, hdvd, hu⟩ := hfac P hP
    have hCu : IsUnit (C P.leadingCoeff : ℤ[X][Y]) := isUnit_C.2 hu
    refine ⟨?_, ?_, ?_⟩
    · rw [Monic, leadingCoeff_mul, leadingCoeff_C, mul_self_eq_one_of_isUnit hu]
    · exact (associated_unit_mul_left P _ hCu).symm.irreducible hirr
    · exact (hCu.mul_left_dvd).2 hdvd
  · rw [Multiset.card_map]
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hN0
    have h0 : (0 : ℤ[X][Y]) ∉ fs := fun h => (hfac 0 h).1.ne_zero rfl
    have hdeg : N.natDegree = (fs.map natDegree).sum := by
      rw [← hu, natDegree_mul (by simpa using h0) u.ne_zero, natDegree_multiset_prod _ h0,
        natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
    rw [hdeg]
    have h1 : ∀ P ∈ fs, 1 ≤ P.natDegree := by
      intro P hP
      by_contra h
      obtain ⟨hirr, -, hu⟩ := hfac P hP
      have h2 : P = C P.leadingCoeff := by
        rw [eq_C_of_natDegree_eq_zero (p := P) (by omega), leadingCoeff_C]
      exact hirr.not_isUnit (h2 ▸ isUnit_C.2 hu)
    calc Multiset.card fs = (fs.map fun _ => 1).sum := by simp
      _ ≤ (fs.map natDegree).sum := Multiset.sum_map_le_sum_map _ _ h1
  · obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hN0
    have h1 : fs.prod.evalEval t y * (u : ℤ[X][Y]).evalEval t y = 0 := by
      rw [← evalEval_mul, hu, hty]
    have h2 : (u : ℤ[X][Y]).evalEval t y ≠ 0 := by
      have := (u.isUnit.map (evalEvalRingHom t y))
      exact this.ne_zero
    have h3 : fs.prod.evalEval t y = 0 := (mul_eq_zero.1 h1).resolve_right h2
    rw [evalEval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h3
    obtain ⟨P, hP, hP0⟩ := h3
    exact ⟨_, Multiset.mem_map_of_mem _ hP, by rw [evalEval_mul, hP0, mul_zero]⟩

/-! ### Rational roots at integer parameters -/

theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h n
    _ = Real.exp n := by rw [← Real.exp_natCast_mul, mul_one]

theorem self_le_exp (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

/-- The arithmetic of the bound in `exists_rational_specializations`. -/
theorem log_factor_bound {l E B Hn : ℕ} {H HP : ℝ} (hH1 : 1 ≤ H) (hB : 1 ≤ B)
    (hHP : HP = 2 ^ (l * E * (l + 1) + l) * ((l * E + 1) * (l + 1) *
      (2 ^ (l * E) * ((E + 1) * H) ^ l)))
    (hHn : (Hn : ℝ) ≤ 2 * HP) (hHn1 : 1 ≤ Hn) :
    1 + (l * (E + 1) : ℕ) + Real.log (2 * B * Hn) ≤
      1 + 4 * (((l : ℝ) + 1) * (E + 1)) ^ 2 + l * Real.log H + Real.log (2 * B) := by
  have hH0 : 0 < H := by linarith
  set K : ℕ := 1 + (l * E * (l + 1) + l) + (l * E + 1) * (l + 1) + l * E + l * E with hK
  have h1 : 2 * HP ≤ Real.exp (K + l * Real.log H) := by
    have e1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have e2 : ((l : ℝ) * E + 1) * (l + 1) ≤ Real.exp (((l * E + 1) * (l + 1) : ℕ) : ℝ) := by
      push_cast; exact self_le_exp _
    have e3 : ((E : ℝ) + 1) ^ l ≤ Real.exp ((l * E : ℕ) : ℝ) := by
      calc ((E : ℝ) + 1) ^ l ≤ Real.exp E ^ l :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (E : ℝ)]) l
        _ = Real.exp ((l * E : ℕ) : ℝ) := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
    have e4 : H ^ l = Real.exp (l * Real.log H) := by
      rw [Real.exp_natCast_mul, Real.exp_log hH0]
    have e5 : (2 : ℝ) ^ (l * E * (l + 1) + l) ≤ Real.exp ((l * E * (l + 1) + l : ℕ) : ℝ) :=
      two_pow_le_exp _
    have e6 : (2 : ℝ) ^ (l * E) ≤ Real.exp ((l * E : ℕ) : ℝ) := two_pow_le_exp _
    rw [hHP]
    calc 2 * (2 ^ (l * E * (l + 1) + l) * ((l * E + 1) * (l + 1) *
          (2 ^ (l * E) * ((E + 1) * H) ^ l)))
        = 2 * 2 ^ (l * E * (l + 1) + l) * (((l : ℝ) * E + 1) * (l + 1)) * 2 ^ (l * E) *
            ((E : ℝ) + 1) ^ l * H ^ l := by rw [mul_pow]; ring
      _ ≤ Real.exp 1 * Real.exp ((l * E * (l + 1) + l : ℕ) : ℝ) *
            Real.exp (((l * E + 1) * (l + 1) : ℕ) : ℝ) * Real.exp ((l * E : ℕ) : ℝ) *
            Real.exp ((l * E : ℕ) : ℝ) * H ^ l := by gcongr
      _ = Real.exp (K + l * Real.log H) := by
          rw [e4, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
            ← Real.exp_add, hK]
          push_cast; ring_nf
  have h2 : Real.log (2 * B * Hn) ≤ Real.log (2 * B) + (K + l * Real.log H) := by
    have hB' : (0 : ℝ) < 2 * B := by positivity
    have hHn' : (0 : ℝ) < Hn := by exact_mod_cast hHn1
    rw [Real.log_mul hB'.ne' hHn'.ne']
    have := Real.log_le_log hHn' (hHn.trans h1)
    rw [Real.log_exp] at this
    linarith
  have h3 : (1 : ℝ) + (l * (E + 1) : ℕ) + K ≤ 1 + 4 * (((l : ℝ) + 1) * (E + 1)) ^ 2 := by
    rw [hK]; push_cast
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
    nlinarith [mul_nonneg hl0 hE0, mul_nonneg (mul_nonneg hl0 hl0) hE0,
      mul_nonneg (mul_nonneg hl0 hl0) (mul_nonneg hE0 hE0), mul_nonneg hl0 (mul_nonneg hE0 hE0)]
  linarith

/-- **Section 20.1: the rational specializations of one coordinate.** Let `F(T, Y)` be a nonzero
integer polynomial of degree at most `l` in `Y` and at most `E` in `T`, with coefficients at
most `H ≥ 1`, and leading coefficient `A(T)` in `Y`. Then there are a set `X` of at most
`E + l C (1 + 4((l + 1)(E + 1))² + l log H + log 2B)^{11} √B` integers and at most `l`
polynomials `p(T)` of degree at most `lE`, such that for every integer `|t| ≤ B` outside `X`,
`A(t) ≠ 0`, and every rational root `y` of `F(t, Y)` is `−p(t)/A(t)` for one of the `p`. Here
`C` is the absolute constant of Section 20.3. -/
theorem exists_rational_specializations : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : ℤ[X][Y]) (l E B : ℕ) (H : ℝ), F ≠ 0 → F.natDegree ≤ l →
      (∀ j, (F.coeff j).natDegree ≤ E) → (∀ j i, |((F.coeff j).coeff i : ℝ)| ≤ H) → 1 ≤ H →
      1 ≤ B → ∃ (Xc : Finset ℤ) (R : Finset ℤ[X]),
        (#Xc : ℝ) ≤ E + l * (C * (1 + 4 * (((l : ℝ) + 1) * (E + 1)) ^ 2 + l * Real.log H +
          Real.log (2 * B)) ^ 11 * √B) ∧
        #R ≤ l ∧ (∀ p ∈ R, p.natDegree ≤ l * E) ∧
        ∀ t : ℤ, |t| ≤ B → t ∉ Xc → F.leadingCoeff.eval t ≠ 0 ∧
          ∀ y : ℚ, aeval y (F.map (evalRingHom t)) = 0 →
            ∃ p ∈ R, y = -((p.eval t : ℤ) : ℚ) / ((F.leadingCoeff.eval t : ℤ) : ℚ) := by
  obtain ⟨C, hC0, hC⟩ := exists_card_integral_roots_le
  refine ⟨C, hC0, fun F l E B H hF hl hE hH hH1 hB => ?_⟩
  classical
  have hNm : F.integralNormalization.Monic := monic_integralNormalization hF
  obtain ⟨hNE, hNH⟩ := integralNormalization_bounds hl hE hH hH1
  have hNl : F.integralNormalization.natDegree ≤ l := by
    rw [natDegree_integralNormalization]; exact hl
  obtain ⟨s, hs, hcard, hroot⟩ := exists_monic_factors hNm
  set HP : ℝ := 2 ^ (l * E * (l + 1) + l) * ((l * E + 1) * (l + 1) *
    (2 ^ (l * E) * ((E + 1) * H) ^ l)) with hHP
  have hfb : ∀ P ∈ s, P.natDegree ≤ l ∧ (∀ j, (P.coeff j).natDegree ≤ l * E) ∧
      ∀ j i, |((P.coeff j).coeff i : ℝ)| ≤ HP := fun P hP => by
    have h := factor_bounds (hs P hP).2.2 hNm.ne_zero hNl hNE hNH
    push_cast at h
    exact h
  have hHP1 : 1 ≤ HP := by
    have hEH : 1 ≤ ((E : ℝ) + 1) * H := by nlinarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
    rw [hHP]
    refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_mul_of_one_le_of_one_le ?_ (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by norm_num)) (one_le_pow₀ hEH)))
    have : (1 : ℝ) ≤ l * E + 1 := by nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l),
      (Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
    nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  set Hn : ℕ := ⌈HP⌉₊ with hHn
  have hHn1 : 1 ≤ Hn := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne'
  have hHn2 : (Hn : ℝ) ≤ 2 * HP := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ HP)
    linarith
  -- the exceptional sets
  set SP : ℤ[X][Y] → Finset ℤ := fun P =>
    (Icc (-(B : ℤ)) B).filter fun t => ∃ y : ℤ, P.evalEval t y = 0 with hSP
  set S₀ := (Icc (-(B : ℤ)) B).filter fun t => F.leadingCoeff.eval t = 0 with hS₀
  set Xc := S₀ ∪ (s.toFinset.filter fun P => 2 ≤ P.natDegree).biUnion SP with hXc
  set R := (s.toFinset.filter fun P => P.natDegree = 1).image fun P => P.coeff 0 with hR
  have hs_card : #s.toFinset ≤ l := (Multiset.toFinset_card_le s).trans (hcard.trans hNl)
  refine ⟨Xc, R, ?_, ?_, ?_, ?_⟩
  · -- the count
    have h0 : (#S₀ : ℝ) ≤ E := by
      have hA0 : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hF
      have h1 : S₀ ⊆ F.leadingCoeff.roots.toFinset := fun t ht => by
        rw [Multiset.mem_toFinset, mem_roots hA0]
        exact (mem_filter.1 ht).2
      have h2 := (card_le_card h1).trans ((Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans (hE F.natDegree)))
      exact_mod_cast h2
    have hPb : ∀ P ∈ s.toFinset.filter (fun P => 2 ≤ P.natDegree),
        (#(SP P) : ℝ) ≤ C * (1 + 4 * (((l : ℝ) + 1) * (E + 1)) ^ 2 + l * Real.log H +
          Real.log (2 * B)) ^ 11 * √B := by
      intro P hP
      obtain ⟨hP1, hP2⟩ := mem_filter.1 hP
      have hPs := Multiset.mem_toFinset.1 hP1
      obtain ⟨hPm, hPirr, -⟩ := hs P hPs
      obtain ⟨hd1, hd2, hd3⟩ := hfb P hPs
      have h1 := hC P (l * (E + 1)) Hn B hPm hPirr hP2 (hd1.trans (by nlinarith))
        (fun j => (hd2 j).trans (by nlinarith))
        (fun j i => by
          have h3 : (|(P.coeff j).coeff i| : ℝ) ≤ Hn := (hd3 j i).trans (Nat.le_ceil _)
          exact_mod_cast h3) hB (SP P) fun t ht => by
            obtain ⟨h4, h5⟩ := mem_filter.1 ht
            exact ⟨abs_le.2 (mem_Icc.1 h4), h5⟩
      refine h1.trans ?_
      have h2 := log_factor_bound (l := l) (E := E) (B := B) hH1 hB hHP hHn2 hHn1
      have h3 : 0 ≤ 1 + ((l * (E + 1) : ℕ) : ℝ) + Real.log (2 * B * Hn) := by
        have : 0 ≤ Real.log (2 * B * Hn) := Real.log_nonneg (by
          have : (1 : ℝ) ≤ B := by exact_mod_cast hB
          have : (1 : ℝ) ≤ Hn := by exact_mod_cast hHn1
          nlinarith)
        positivity
      gcongr
    calc (#Xc : ℝ) ≤ #S₀ + #((s.toFinset.filter fun P => 2 ≤ P.natDegree).biUnion SP) := by
          exact_mod_cast card_union_le _ _
      _ ≤ E + ∑ P ∈ s.toFinset.filter (fun P => 2 ≤ P.natDegree), (#(SP P) : ℝ) := by
          gcongr
          exact_mod_cast card_biUnion_le
      _ ≤ E + ∑ P ∈ s.toFinset.filter (fun P => 2 ≤ P.natDegree),
            C * (1 + 4 * (((l : ℝ) + 1) * (E + 1)) ^ 2 + l * Real.log H +
              Real.log (2 * B)) ^ 11 * √B := by gcongr with P hP; exact hPb P hP
      _ ≤ E + l * (C * (1 + 4 * (((l : ℝ) + 1) * (E + 1)) ^ 2 + l * Real.log H +
              Real.log (2 * B)) ^ 11 * √B) := by
          rw [sum_const, nsmul_eq_mul]
          gcongr
          · have : 0 ≤ 1 + 4 * (((l : ℝ) + 1) * (E + 1)) ^ 2 + l * Real.log H +
                Real.log (2 * B) := by
              have : 0 ≤ Real.log H := Real.log_nonneg hH1
              have : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by
                have : (1 : ℝ) ≤ B := by exact_mod_cast hB
                linarith)
              positivity
            positivity
          · exact_mod_cast (card_filter_le _ _).trans hs_card
  · exact card_image_le.trans ((card_filter_le _ _).trans hs_card)
  · intro p hp
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hp
    exact (hfb P (Multiset.mem_toFinset.1 (mem_filter.1 hP).1)).2.1 0
  · intro t ht htX
    have hAt : F.leadingCoeff.eval t ≠ 0 := by
      intro h0
      exact htX (mem_union_left _ (mem_filter.2 ⟨mem_Icc.2 (abs_le.1 ht), h0⟩))
    refine ⟨hAt, fun y hy => ?_⟩
    have hGlc : (F.map (evalRingHom t)).leadingCoeff = F.leadingCoeff.eval t :=
      leadingCoeff_map_of_leadingCoeff_ne_zero _ hAt
    have h1 := integralNormalization_aeval_eq_zero (A := ℚ) hy
      (fun x hx => RingHom.injective_int (algebraMap ℤ ℚ) (hx.trans (map_zero _).symm))
    rw [integralNormalization_map (evalRingHom t) F hAt, hGlc] at h1
    obtain ⟨y', hy'⟩ := isInteger_of_is_root_of_monic (hNm.map (evalRingHom t)) h1
    have h2 : F.integralNormalization.evalEval t y' = 0 := by
      rw [← map_evalRingHom_eval]
      rw [← hy', aeval_algebraMap_apply] at h1
      have h3 : aeval y' (F.integralNormalization.map (evalRingHom t)) = 0 :=
        RingHom.injective_int (algebraMap ℤ ℚ) (h1.trans (map_zero _).symm)
      rwa [aeval_def, Algebra.algebraMap_self, eval₂_id] at h3
    obtain ⟨P, hP, hP0⟩ := hroot t y' h2
    obtain ⟨hPm, hPirr, -⟩ := hs P hP
    rcases (show P.natDegree = 0 ∨ P.natDegree = 1 ∨ 2 ≤ P.natDegree by omega) with hd | hd | hd
    · exact absurd (eq_one_of_monic_natDegree_zero hPm hd ▸ isUnit_one) hPirr.not_isUnit
    · refine ⟨P.coeff 0, mem_image_of_mem _ (mem_filter.2 ⟨Multiset.mem_toFinset.2 hP, hd⟩), ?_⟩
      rw [Polynomial.Monic.eq_X_add_C hPm hd, evalEval_add, evalEval_X, evalEval_C] at hP0
      have hAt' : ((F.leadingCoeff.eval t : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hAt
      have h4 : (y' : ℚ) = -(((P.coeff 0).eval t : ℤ) : ℚ) := by
        have : (y' : ℚ) + (((P.coeff 0).eval t : ℤ) : ℚ) = 0 := by exact_mod_cast hP0
        linarith
      rw [eq_div_iff hAt', ← h4]
      have h5 : (y' : ℚ) = ((F.leadingCoeff.eval t : ℤ) : ℚ) * y := by simpa using hy'
      rw [h5]; ring
    · exact absurd (mem_union_right _ (mem_biUnion.2 ⟨P, mem_filter.2
        ⟨Multiset.mem_toFinset.2 hP, hd⟩, mem_filter.2 ⟨mem_Icc.2 (abs_le.1 ht), y', hP0⟩⟩)) htX

end ArithmeticRigidity.AssertionB
