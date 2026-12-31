/-
Section 20.3 of Price's manuscript (Hexagon 2612.03581v1): a uniform bound for the number of
integers `t` at which an irreducible polynomial `F(t, Y)` has an integral root.

"Let `F ∈ ℤ[T, Y]` be irreducible over `ℚ`, monic of degree `l ≥ 2` in `Y`, of total degree
`D_1` with maximum coefficient modulus `H_1`. Take `B ≥ 2` and `R = R_0 + D_1 + ⌈log(2BH_1)⌉`,
where `R_0` is a sufficiently large absolute integer. We count integers `|t| ≤ B` for which
`F(t, y) = 0` for some `y ∈ ℤ`. [...] Summing over the classes and restoring the discarded zeros
gives `2D_1² + R⁶ l R^10 √B (lk + D_1 l) ≪ R^24 √B`, as claimed."

Section 20.1 uses this bound for the factors of the eliminated equations; what matters there is
that the dependence on the degree and on the logarithm of the coefficients is polynomial.

The theorem here has the exponent 11 in place of 24. The proof follows the manuscript (the
`p`-adic determinant method of Bombieri and Pila, and Heath-Brown), with one change. In a residue
class modulo a prime `p ≥ 2√B` the manuscript shows that all `M × M` determinants of monomials
vanish. Here Thue's pigeonhole principle gives directly a polynomial `∑ h_{ij} T^i Y^j` with
small integral coefficients, `|h_{ij}| ≤ A/B^i`, that is divisible by `p^M` on the class and
smaller than `p^M` in absolute value, hence zero there. This needs no determinants, and Newton's
iteration in `ℤ[Z]` takes the place of Hensel's lemma.

* `card_common_zeros_le`: an irreducible `F`, monic in `Y`, and a nonzero `G` of smaller degree in
  `Y` have common zeros `(t, y)` for at most `2 (deg_Y F) E` values of `t`, if `E` bounds the
  degrees in `T` (their resultant).
* `exists_local_branch`: on the integral points of `F = 0` in a residue class with
  `∂F/∂Y ≢ 0 mod p`, `y ≡ f(t − a) mod p^e` for a polynomial `f ∈ ℤ[Z]`.
* `exists_auxiliary_coeffs`: the pigeonhole principle for the coefficients `h_{ij}`.
* `card_class_le`: the count for one residue class.
* `card_integral_points_le`: the sum over the classes and over a set of primes.
* `exists_many_primes`: enough primes between `2s` and `32 R⁴ s` (Chebyshev's bound, in Mathlib).
* `exists_card_integral_roots_le`: **the bound of Section 20.3**: at most
  `C (1 + D + log(2BH))^11 √B` integers `|t| ≤ B`, for degrees at most `D` and coefficients at
  most `H`, with an absolute constant `C` (the proof gives `C = 2049 · 2^12`).
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

open Finset Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticRigidity.AssertionB

/-- The determinant of a matrix of polynomials of degree at most `E`. -/
theorem natDegree_det_le_card_mul {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℤ[X]) {E : ℕ} (h : ∀ i j, (M i j).natDegree ≤ E) :
    M.det.natDegree ≤ Fintype.card n * E := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact (sum_le_card_nsmul _ _ E fun i _ => h _ _).trans (by simp)

/-- **Common zeros of an irreducible polynomial and a polynomial of smaller degree.** -/
theorem card_common_zeros_le {F G : ℤ[X][Y]} (hF : F.Monic) (hirr : Irreducible F) (hG : G ≠ 0)
    (hdeg : G.natDegree < F.natDegree) {E : ℕ} (hFE : ∀ j, (F.coeff j).natDegree ≤ E)
    (hGE : ∀ j, (G.coeff j).natDegree ≤ E) (S : Finset ℤ)
    (hS : ∀ t ∈ S, ∃ y : ℤ, F.evalEval t y = 0 ∧ G.evalEval t y = 0) :
    #S ≤ 2 * F.natDegree * E := by
  classical
  set K := FractionRing ℤ[X]
  have hinj : Function.Injective (algebraMap ℤ[X] K) := IsFractionRing.injective _ _
  have hF' : Irreducible (F.map (algebraMap ℤ[X] K)) :=
    (hF.irreducible_iff_irreducible_map_fraction_map (K := K)).1 hirr
  have hG' : G.map (algebraMap ℤ[X] K) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff hinj]
  have hcop : IsCoprime (F.map (algebraMap ℤ[X] K)) (G.map (algebraMap ℤ[X] K)) := by
    rw [hF'.coprime_iff_not_dvd]
    intro hd
    have := natDegree_le_of_dvd hd hG'
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj] at this
    lia
  set r : ℤ[X] := resultant F G with hr
  have hr0 : r ≠ 0 := by
    intro h0
    have h1 : resultant (F.map (algebraMap ℤ[X] K)) (G.map (algebraMap ℤ[X] K)) = 0 := by
      rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
        resultant_map_map, ← hr, h0, map_zero]
    exact (resultant_eq_zero_iff.1 h1).2 hcop
  have hrdeg : r.natDegree ≤ 2 * F.natDegree * E := by
    have h1 : r.natDegree ≤ Fintype.card (Fin (F.natDegree + G.natDegree)) * E := by
      refine natDegree_det_le_card_mul _ fun i j => ?_
      rw [sylvester]
      refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
      · simp only [Matrix.of_apply, Fin.addCases_left]
        split_ifs
        · exact hGE _
        · simp
      · simp only [Matrix.of_apply, Fin.addCases_right]
        split_ifs
        · exact hFE _
        · simp
    refine h1.trans ?_
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (by lia)
  have hroot : S ⊆ r.roots.toFinset := by
    intro t ht
    obtain ⟨y, h1, h2⟩ := hS t ht
    obtain ⟨P, Q, -, -, h3⟩ := exists_mul_add_mul_eq_C_resultant F G le_rfl le_rfl
      (Or.inl (by lia : F.natDegree ≠ 0))
    have h4 := congrArg (evalEval t y) h3
    rw [evalEval_add, evalEval_mul, evalEval_mul, h1, h2, evalEval_C] at h4
    simp only [zero_mul, add_zero] at h4
    rw [Multiset.mem_toFinset, mem_roots hr0, IsRoot, hr, ← h4]
  calc #S ≤ #r.roots.toFinset := card_le_card hroot
    _ ≤ Multiset.card r.roots := Multiset.toFinset_card_le _
    _ ≤ r.natDegree := card_roots' _
    _ ≤ _ := hrdeg

/-- **Newton's iteration along a residue class.**  If `∂F/∂Y` is a unit at `(a, b)` modulo `p`,
then on the integral points of `F = 0` in the class of `(a, b)` the ordinate is, modulo any power
of `p`, a polynomial in `t - a`. -/
theorem exists_local_branch (F : ℤ[X][Y]) {p : ℕ} (hp : p.Prime) (a b : ℤ)
    (hb : ¬ (p : ℤ) ∣ (derivative F).evalEval a b) (e : ℕ) :
    ∃ f : ℤ[X], ∀ t y : ℤ, (p : ℤ) ∣ t - a → (p : ℤ) ∣ y - b → F.evalEval t y = 0 →
      (p : ℤ) ^ e ∣ y - f.eval (t - a) := by
  -- an inverse of the derivative
  obtain ⟨w, c, hw⟩ : ∃ w c : ℤ, w * (derivative F).evalEval a b = 1 + p * c := by
    have h1 : IsCoprime ((derivative F).evalEval a b) (p : ℤ) :=
      ((Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 hb).symm
    obtain ⟨u, v, huv⟩ := h1
    exact ⟨u, -v, by linear_combination huv⟩
  -- reduction modulo `p`
  have hred : ∀ t y : ℤ, (p : ℤ) ∣ t - a → (p : ℤ) ∣ y - b →
      (p : ℤ) ∣ (derivative F).evalEval t y - (derivative F).evalEval a b := by
    intro t y ht hy
    have h1 : (derivative F).evalEval t y - (derivative F).evalEval a b =
        (((derivative F).eval (C y)).eval t - ((derivative F).eval (C y)).eval a) +
        (((derivative F).eval (C y)).eval a - ((derivative F).eval (C b)).eval a) := by
      rw [evalEval, evalEval]; ring
    rw [h1]
    refine dvd_add (ht.trans (sub_dvd_eval_sub _ _ _)) ?_
    have h2 : ((derivative F).eval (C y)).eval a - ((derivative F).eval (C b)).eval a =
        ((derivative F).map (evalRingHom a)).eval y -
          ((derivative F).map (evalRingHom a)).eval b := by
      rw [map_evalRingHom_eval, map_evalRingHom_eval]
    rw [h2]
    exact hy.trans (sub_dvd_eval_sub _ _ _)
  induction e with
  | zero => exact ⟨0, fun t y _ _ _ => by simp⟩
  | succ e ih =>
    rcases Nat.eq_zero_or_pos e with rfl | he
    · exact ⟨C b, fun t y _ hy _ => by simpa using hy⟩
    obtain ⟨f, hf⟩ := ih
    set G : ℤ[X] := F.eval₂ (compRingHom (X + C a)) f with hG
    have hGe : ∀ z : ℤ, G.eval z = F.evalEval (z + a) (f.eval z) := by
      intro z
      rw [hG, ← coe_evalRingHom, hom_eval₂, ← eval₂_evalRingHom]
      congr 1
      ext <;> simp
    refine ⟨f - C w * G, fun t y ht hy h0 => ?_⟩
    obtain ⟨u, hu⟩ := hf t y ht hy h0
    obtain ⟨q, hq⟩ := hred t y ht hy
    -- Taylor's formula at `y`
    set Ft : ℤ[X] := F.map (evalRingHom t) with hFt
    obtain ⟨k, hk⟩ := Ft.binom_expansion y (-((p : ℤ) ^ e * u))
    have h1 : Ft.eval y = 0 := by rw [hFt, map_evalRingHom_eval, h0]
    have h2 : Ft.derivative.eval y = (derivative F).evalEval t y := by
      rw [hFt, derivative_map, map_evalRingHom_eval]
    have h3 : G.eval (t - a) = Ft.eval (y + -((p : ℤ) ^ e * u)) := by
      rw [hGe, hFt, map_evalRingHom_eval]
      congr 1
      · ring
      · linarith
    rw [h1, h2] at hk
    have h4 : y - (f - C w * G).eval (t - a) =
        (p : ℤ) ^ e * u + w * (0 + (derivative F).evalEval t y * -((p : ℤ) ^ e * u) +
          k * (-((p : ℤ) ^ e * u)) ^ 2) := by
      rw [eval_sub, eval_mul, eval_C, h3, hk]
      linear_combination hu
    have h5 : y - (f - C w * G).eval (t - a) =
        (p : ℤ) ^ (e + 1) * (-(c * u) - w * q * u + w * k * u ^ 2 * p ^ (e - 1)) := by
      rw [h4]
      have h6 : (p : ℤ) ^ (e + 1) = p ^ e * p := pow_succ _ _
      have h7 : (p : ℤ) ^ e = p ^ (e - 1) * p := by
        rw [← pow_succ]; congr 1; lia
      have h8 : (derivative F).evalEval t y = (derivative F).evalEval a b + p * q := by
        linear_combination hq
      rw [h8, h6]
      have h9 : ((p : ℤ) ^ e) ^ 2 = p ^ e * p * p ^ (e - 1) := by
        rw [sq]; nth_rw 2 [h7]; ring
      linear_combination (-(p : ℤ) ^ e * u) * hw + (w * k * u ^ 2) * h9
    rw [h5]
    exact dvd_mul_right _ _

/-- **An auxiliary polynomial modulo `p ^ e` (Thue's pigeonhole).**  Among the polynomials
`∑ h_{ij} T^i Y^j` with `0 ≤ h_{ij} ≤ N i j`, two agree modulo `p ^ e` along the branch
`Y = f (T - a)`, once there are more than `p ^ (e + (e - 1) + ... + 1)` of them. -/
theorem exists_auxiliary_coeffs {p : ℕ} (hp : 0 < p) (a : ℤ) (f : ℤ[X]) (k l e : ℕ)
    (N : Fin k × Fin l → ℕ) (hN : ∏ m ∈ range e, p ^ (e - m) < ∏ x, (N x + 1)) :
    ∃ h : Fin k × Fin l → ℤ, h ≠ 0 ∧ (∀ x, |h x| ≤ N x) ∧
      ∀ t y : ℤ, (p : ℤ) ∣ t - a → (p : ℤ) ^ e ∣ y - f.eval (t - a) →
        (p : ℤ) ^ e ∣ ∑ x, h x * t ^ (x.1 : ℕ) * y ^ (x.2 : ℕ) := by
  classical
  have : ∀ m : Fin e, NeZero (p ^ (e - (m : ℕ))) := fun m => ⟨(pow_pos hp _).ne'⟩
  -- the monomials along the branch
  set q : Fin k × Fin l → ℤ[X] := fun x => (X + C a) ^ (x.1 : ℕ) * f ^ (x.2 : ℕ) with hq
  let Φ : (∀ x : Fin k × Fin l, Fin (N x + 1)) → ∀ m : Fin e, ZMod (p ^ (e - (m : ℕ))) :=
    fun g m => ((∑ x, ((g x : ℕ) : ℤ) * (q x).coeff m : ℤ) : ZMod (p ^ (e - (m : ℕ))))
  obtain ⟨g, g', hne, hΦ⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ (by
    rw [Fintype.card_pi, Fintype.card_pi]
    simp only [ZMod.card, Fintype.card_fin]
    rwa [Finset.prod_range (fun m => p ^ (e - m))] at hN)
  set h : Fin k × Fin l → ℤ := fun x => ((g x : ℕ) : ℤ) - ((g' x : ℕ) : ℤ) with hh
  refine ⟨h, ?_, fun x => ?_, fun t y ht hy => ?_⟩
  · intro h0
    apply hne
    funext x
    have h1 := congrFun h0 x
    simp only [hh, Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at h1
    exact Fin.ext h1
  · have h1 := (g x).2
    have h2 := (g' x).2
    simp only [hh, abs_le]
    constructor <;> lia
  -- the combination along the branch
  set Q : ℤ[X] := ∑ x, C (h x) * q x with hQ
  have hcoef : ∀ m < e, (p : ℤ) ^ (e - m) ∣ Q.coeff m := by
    intro m hm
    have h1 := congrFun hΦ ⟨m, hm⟩
    simp only [Φ] at h1
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    have h2 : Q.coeff m = (∑ x, ((g x : ℕ) : ℤ) * (q x).coeff m) -
        ∑ x, ((g' x : ℕ) : ℤ) * (q x).coeff m := by
      rw [hQ, finsetSum_coeff, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by rw [coeff_C_mul, hh]; ring
    rw [h2]
    exact_mod_cast h1
  have hQz : ∀ z : ℤ, (p : ℤ) ∣ z → (p : ℤ) ^ e ∣ Q.eval z := by
    intro z hz
    rw [eval_eq_sum_range]
    refine dvd_sum fun m _ => ?_
    rcases lt_or_ge m e with hm | hm
    · have h1 : (p : ℤ) ^ e = p ^ (e - m) * p ^ m := by rw [← pow_add]; congr 1; lia
      rw [h1]
      exact mul_dvd_mul (hcoef m hm) (pow_dvd_pow_of_dvd hz m)
    · exact (pow_dvd_pow _ hm).trans ((pow_dvd_pow_of_dvd hz m).mul_left _)
  have h1 := hQz (t - a) ht
  have h2 : Q.eval (t - a) = ∑ x, h x * t ^ (x.1 : ℕ) * (f.eval (t - a)) ^ (x.2 : ℕ) := by
    rw [hQ, eval_finsetSum]
    refine sum_congr rfl fun x _ => ?_
    simp only [hq, eval_mul, eval_C, eval_pow, eval_add, eval_X, sub_add_cancel]
    ring
  have h3 : (p : ℤ) ^ e ∣ (∑ x, h x * t ^ (x.1 : ℕ) * y ^ (x.2 : ℕ)) - Q.eval (t - a) := by
    rw [h2, ← sum_sub_distrib]
    refine dvd_sum fun x _ => ?_
    rw [← mul_sub]
    exact (hy.trans (sub_dvd_pow_sub_pow _ _ _)).mul_left _
  simpa using dvd_add h3 h1

/-- `∏_{m < e} p ^ (e - m) = p ^ (e (e + 1) / 2)`, in the form used below. -/
theorem prod_pow_sub_le {p : ℕ} (hp : 0 < p) (e : ℕ) :
    ∏ m ∈ range e, p ^ (e - m) ≤ p ^ ((e / 2 + 1) * e) := by
  rw [prod_pow_eq_pow_sum]
  refine Nat.pow_le_pow_right hp ?_
  have h1 : (∑ m ∈ range e, (e - m)) * 2 = e * (e + 1) := by
    have h2 : ∑ m ∈ range e, (e - m) = ∑ m ∈ range e, (m + 1) := by
      rw [← sum_range_reflect (fun m => m + 1) e]
      exact sum_congr rfl fun m hm => by have := mem_range.1 hm; lia
    rw [h2, sum_add_distrib, add_mul, sum_range_id_mul_two]
    simp only [sum_const, card_range, smul_eq_mul, mul_one]
    rcases e with _ | e
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  have h3 : e + 1 ≤ 2 * (e / 2 + 1) := by lia
  nlinarith


/-- The bivariate polynomial `∑ h_{ij} T^i Y^j`. -/
noncomputable def boxPoly {k l : ℕ} (h : Fin k × Fin l → ℤ) : ℤ[X][Y] :=
  ∑ x, C (C (h x) * X ^ (x.1 : ℕ)) * X ^ (x.2 : ℕ)

theorem evalEval_boxPoly {k l : ℕ} (h : Fin k × Fin l → ℤ) (t y : ℤ) :
    (boxPoly h).evalEval t y = ∑ x, h x * t ^ (x.1 : ℕ) * y ^ (x.2 : ℕ) := by
  rw [boxPoly, evalEval_finsetSum]
  refine sum_congr rfl fun x _ => ?_
  rw [evalEval_mul, evalEval_C, evalEval_pow, evalEval_X]
  simp

theorem coeff_boxPoly {k l : ℕ} (h : Fin k × Fin l → ℤ) (j : ℕ) :
    (boxPoly h).coeff j = ∑ x, if j = (x.2 : ℕ) then C (h x) * X ^ (x.1 : ℕ) else 0 := by
  rw [boxPoly, finsetSum_coeff]
  exact sum_congr rfl fun x _ => by rw [coeff_C_mul_X_pow]

theorem boxPoly_ne_zero {k l : ℕ} {h : Fin k × Fin l → ℤ} (h0 : h ≠ 0) : boxPoly h ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  intro hz
  apply hx
  have h1 := congrArg (fun P : ℤ[X][Y] => (P.coeff (x.2 : ℕ)).coeff (x.1 : ℕ)) hz
  simp only [coeff_boxPoly, finsetSum_coeff, coeff_zero] at h1
  rw [Finset.sum_eq_single x] at h1
  · simpa using h1
  · intro x' _ hne
    split_ifs with h2
    · rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.2, mul_zero]
      intro h3
      exact absurd (Prod.ext (Fin.ext h3.symm) (Fin.ext h2.symm)) hne
    · simp
  · simp

theorem natDegree_boxPoly_lt {k l : ℕ} (hl : 0 < l) (h : Fin k × Fin l → ℤ) :
    (boxPoly h).natDegree < l := by
  rw [Nat.lt_iff_le_pred hl, natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_boxPoly]
  refine sum_eq_zero fun x _ => ?_
  have := x.2.2
  split_ifs with h1
  · lia
  · rfl

theorem natDegree_coeff_boxPoly_le {k l : ℕ} (h : Fin k × Fin l → ℤ) (j : ℕ) :
    ((boxPoly h).coeff j).natDegree ≤ k := by
  rw [coeff_boxPoly]
  refine natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
  split_ifs
  · exact (natDegree_C_mul_X_pow_le _ _).trans x.1.2.le
  · simp

/-- The sum of the exponents of `T` over the box of monomials. -/
theorem sum_two_mul_fst (k l : ℕ) : ∑ x : Fin k × Fin l, 2 * (x.1 : ℕ) = (k - 1) * (k * l) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← mul_sum, ← mul_sum, Fin.sum_univ_eq_sum_range (fun i => i), mul_comm 2,
    sum_range_id_mul_two]
  ring

/-- **One residue class** (the determinant argument of Section 20.3, with a pigeonhole in place of
the determinants): the integral points of an irreducible curve in one residue class modulo a prime
`p ≥ 2 s`, at which `∂F/∂Y` is a unit, lie on another curve of small degree. -/
theorem card_class_le {F : ℤ[X][Y]} (hF : F.Monic) (hirr : Irreducible F) {l : ℕ}
    (hl : F.natDegree = l) (hl2 : 2 ≤ l) {p s k U E : ℕ} (hp : p.Prime) (hs : 1 ≤ s)
    (hps : 2 * s ≤ p) (hk : 1 ≤ k) (hU : 1 ≤ U)
    (hnum : k * l * U ^ (l - 1) < 2 ^ (k * l - (k * l / 2 + 1)))
    (hE : ∀ j, (F.coeff j).natDegree ≤ E) (hkE : k ≤ E) (a b : ℤ)
    (hb : ¬ (p : ℤ) ∣ (derivative F).evalEval a b) (S : Finset ℤ)
    (hS : ∀ t ∈ S, |t| ≤ (s : ℤ) ^ 2 ∧ ∃ y : ℤ, |y| ≤ U ∧ F.evalEval t y = 0 ∧
      (p : ℤ) ∣ t - a ∧ (p : ℤ) ∣ y - b) :
    #S ≤ 2 * l * E := by
  set M := k * l with hM
  have hM2 : 2 * k ≤ M := by rw [hM]; nlinarith
  have hp0 : 0 < p := hp.pos
  obtain ⟨f, hf⟩ := exists_local_branch F hp a b hb M
  set A := s ^ (k - 1) * p ^ (M / 2 + 1) with hA
  set N : Fin k × Fin l → ℕ := fun x => A / s ^ (2 * (x.1 : ℕ)) with hN
  have hsp : ∀ i : ℕ, 0 < s ^ i := fun i => pow_pos hs i
  have hcard : #(univ : Finset (Fin k × Fin l)) = M := by simp [hM]
  have hcount : ∏ m ∈ range M, p ^ (M - m) < ∏ x, (N x + 1) := by
    refine (prod_pow_sub_le hp0 M).trans_lt ?_
    have h1 : ∏ _x : Fin k × Fin l, A < ∏ x : Fin k × Fin l, s ^ (2 * (x.1 : ℕ)) * (N x + 1) := by
      have : Nonempty (Fin k × Fin l) := ⟨(⟨0, hk⟩, ⟨0, by lia⟩)⟩
      refine prod_lt_prod_of_nonempty₀ (fun x _ => ?_) (fun x _ => ?_) univ_nonempty
      · exact mul_pos (hsp _) (pow_pos hp0 _)
      · exact Nat.lt_mul_div_succ _ (hsp _)
    rw [prod_const, hcard, prod_mul_distrib, prod_pow_eq_pow_sum, sum_two_mul_fst, ← hM, hA,
      mul_pow, ← pow_mul, ← pow_mul] at h1
    exact lt_of_mul_lt_mul_left h1 (Nat.zero_le _)
  obtain ⟨h, h0, hbd, hdvd⟩ := exists_auxiliary_coeffs hp0 a f k l M N hcount
  -- the size of the auxiliary polynomial
  have hsize : M * (A * U ^ (l - 1)) < p ^ M := by
    have h1 : p ^ M = p ^ (M / 2 + 1) * p ^ (M - (M / 2 + 1)) := by
      rw [← pow_add]; congr 1; lia
    have h2 : 2 ^ (M - (M / 2 + 1)) * s ^ (k - 1) ≤ p ^ (M - (M / 2 + 1)) := by
      calc 2 ^ (M - (M / 2 + 1)) * s ^ (k - 1)
          ≤ 2 ^ (M - (M / 2 + 1)) * s ^ (M - (M / 2 + 1)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (by lia))
        _ = (2 * s) ^ (M - (M / 2 + 1)) := (mul_pow _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_left hps _
    calc M * (A * U ^ (l - 1)) = p ^ (M / 2 + 1) * ((M * U ^ (l - 1)) * s ^ (k - 1)) := by
          rw [hA]; ring
      _ < p ^ (M / 2 + 1) * (2 ^ (M - (M / 2 + 1)) * s ^ (k - 1)) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hnum (hsp _)) (pow_pos hp0 _)
      _ ≤ p ^ (M / 2 + 1) * p ^ (M - (M / 2 + 1)) := Nat.mul_le_mul_left _ h2
      _ = p ^ M := h1.symm
  have hzero : ∀ t ∈ S, ∃ y : ℤ, F.evalEval t y = 0 ∧ (boxPoly h).evalEval t y = 0 := by
    intro t ht
    obtain ⟨htB, y, hy, hFy, hta, hyb⟩ := hS t ht
    refine ⟨y, hFy, ?_⟩
    rw [evalEval_boxPoly]
    refine Int.eq_zero_of_abs_lt_dvd (hdvd t y hta (hf t y hta hyb hFy)) ?_
    refine lt_of_le_of_lt ?_ (by exact_mod_cast hsize :
      ((M : ℤ) * (A * (U : ℤ) ^ (l - 1))) < (p : ℤ) ^ M)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ x : Fin k × Fin l, |h x * t ^ (x.1 : ℕ) * y ^ (x.2 : ℕ)| ≤
        (A : ℤ) * (U : ℤ) ^ (l - 1) := by
      intro x
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      have h2 : |h x| * |t| ^ (x.1 : ℕ) ≤ (A : ℤ) := by
        calc |h x| * |t| ^ (x.1 : ℕ) ≤ (N x : ℤ) * ((s : ℤ) ^ 2) ^ (x.1 : ℕ) :=
              mul_le_mul (hbd x) (pow_le_pow_left₀ (abs_nonneg _) htB _) (by positivity)
                (by positivity)
          _ = ((A / s ^ (2 * (x.1 : ℕ)) * s ^ (2 * (x.1 : ℕ)) : ℕ) : ℤ) := by
              rw [← pow_mul]; push_cast [hN]; rfl
          _ ≤ A := by exact_mod_cast Nat.div_mul_le_self _ _
      have h3 : |y| ^ (x.2 : ℕ) ≤ (U : ℤ) ^ (l - 1) :=
        (pow_le_pow_left₀ (abs_nonneg _) hy _).trans
          (pow_le_pow_right₀ (by exact_mod_cast hU) (by have := x.2.2; lia))
      exact mul_le_mul h2 h3 (by positivity) (by positivity)
    refine (sum_le_card_nsmul _ _ _ fun x _ => h1 x).trans ?_
    rw [hcard, nsmul_eq_mul]
  have := card_common_zeros_le hF hirr (boxPoly_ne_zero h0)
    (by rw [hl]; exact natDegree_boxPoly_lt (by lia) h) hE
    (fun j => (natDegree_coeff_boxPoly_le h j).trans hkE) S hzero
  rwa [hl] at this

/-- The residue pairs of an integral curve, monic in `Y`, modulo a prime. -/
theorem card_residue_pairs_le {F : ℤ[X][Y]} (hF : F.Monic) (p : ℕ) [Fact p.Prime] :
    #{x : ZMod p × ZMod p | (F.map (mapRingHom (Int.castRingHom (ZMod p)))).evalEval x.1 x.2 = 0} ≤
      F.natDegree * p := by
  classical
  have h1 : ∀ c ∈ (univ : Finset (ZMod p)),
      #{x ∈ ({x : ZMod p × ZMod p | (F.map (mapRingHom (Int.castRingHom (ZMod p)))).evalEval
        x.1 x.2 = 0} : Finset (ZMod p × ZMod p)) | x.1 = c} ≤ F.natDegree := by
    intro c _
    set P : (ZMod p)[X] := (F.map (mapRingHom (Int.castRingHom (ZMod p)))).map (evalRingHom c)
      with hP
    have hPm : P.Monic := (hF.map _).map _
    have hPd : P.natDegree = F.natDegree := by
      rw [hP, (hF.map _).natDegree_map, hF.natDegree_map]
    rw [← hPd]
    refine le_trans ?_ ((Multiset.toFinset_card_le _).trans (card_roots' P))
    refine card_le_card_of_injOn Prod.snd (fun x hx => ?_) (fun x hx x' hx' h => ?_)
    · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
      rw [mem_coe, Multiset.mem_toFinset, mem_roots hPm.ne_zero, IsRoot, hP, map_evalRingHom_eval,
        ← hx.2]
      exact hx.1
    · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hx'
      exact Prod.ext (hx.2.trans hx'.2.symm) h
  refine (card_le_mul_card_image_of_maps_to (fun x _ => mem_univ (Prod.fst x)) _ h1).trans ?_
  rw [card_univ, ZMod.card]

/-- **The count of Section 20.3 for given primes**: the integers `t` at which an irreducible
polynomial, monic in `Y`, has an integral root, over a set of primes with a large product. -/
theorem card_integral_points_le {F : ℤ[X][Y]} (hF : F.Monic) (hirr : Irreducible F) {l : ℕ}
    (hl : F.natDegree = l) (hl2 : 2 ≤ l) {s k U E Z : ℕ} (𝒬 : Finset ℕ)
    (h𝒬 : ∀ p ∈ 𝒬, p.Prime ∧ 2 * s ≤ p ∧ p ≤ Z) (hs : 1 ≤ s) (hk : 1 ≤ k) (hU : 1 ≤ U)
    (hnum : k * l * U ^ (l - 1) < 2 ^ (k * l - (k * l / 2 + 1)))
    (hE : ∀ j, (F.coeff j).natDegree ≤ E) (hkE : k ≤ E) (S : Finset ℤ)
    (hS : ∀ t ∈ S, |t| ≤ (s : ℤ) ^ 2 ∧ ∃ y : ℤ, |y| ≤ U ∧ F.evalEval t y = 0 ∧
      |(derivative F).evalEval t y| < 2 ^ #𝒬) :
    #S ≤ 2 * l * E + #𝒬 * (2 * l * E * (l * Z)) := by
  classical
  have hS' : ∀ t : ℤ, ∃ y : ℤ, t ∈ S → |y| ≤ U ∧ F.evalEval t y = 0 ∧
      |(derivative F).evalEval t y| < 2 ^ #𝒬 := by
    intro t
    by_cases ht : t ∈ S
    · obtain ⟨y, hy⟩ := (hS t ht).2
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose y hy using hS'
  -- the zeros of the discriminant
  have hS0 : #{t ∈ S | (derivative F).evalEval t (y t) = 0} ≤ 2 * l * E := by
    rw [← hl]
    refine card_common_zeros_le hF hirr (G := derivative F) ?_ ?_ hE (fun j => ?_) _ fun t ht => ?_
    · intro h0
      have := derivative_eq_zero.1 h0
      lia
    · exact natDegree_derivative_lt (by lia)
    · rw [coeff_derivative]
      refine (natDegree_mul_le).trans ?_
      have h1 : ((j : ℤ[X]) + 1).natDegree = 0 := by
        rw [← Nat.cast_one, ← Nat.cast_add]; exact natDegree_natCast _
      rw [h1, add_zero]
      exact hE _
    · rw [mem_filter] at ht
      exact ⟨y t, (hy t ht.1).2.1, ht.2⟩
  -- the other points have a prime
  have hsub : ({t ∈ S | ¬ (derivative F).evalEval t (y t) = 0} : Finset ℤ) ⊆
      𝒬.biUnion fun p => {t ∈ S | ¬ (p : ℤ) ∣ (derivative F).evalEval t (y t)} := by
    intro t ht
    rw [mem_filter] at ht
    rw [mem_biUnion]
    by_contra! hcon
    have hall : ∀ p ∈ 𝒬, (p : ℤ) ∣ (derivative F).evalEval t (y t) := by
      intro p hp
      by_contra h1
      exact hcon p hp (mem_filter.2 ⟨ht.1, h1⟩)
    have h1 : ∏ p ∈ 𝒬, p ∣ ((derivative F).evalEval t (y t)).natAbs :=
      Finset.prod_primes_dvd _ (fun p hp => (h𝒬 p hp).1.prime)
        fun p hp => Int.natCast_dvd.1 (hall p hp)
    have h2 : 2 ^ #𝒬 ≤ ∏ p ∈ 𝒬, p := by
      rw [← prod_const]
      exact prod_le_prod fun p hp => (h𝒬 p hp).1.two_le
    have h3 := Nat.le_of_dvd (Int.natAbs_pos.2 ht.2) h1
    have h4 := (hy t ht.1).2.2
    rw [Int.abs_eq_natAbs] at h4
    have h5 : ((derivative F).evalEval t (y t)).natAbs < 2 ^ #𝒬 := by exact_mod_cast h4
    exact absurd (h2.trans h3) (not_le.2 h5)
  -- one prime
  have hprime : ∀ p ∈ 𝒬, #{t ∈ S | ¬ (p : ℤ) ∣ (derivative F).evalEval t (y t)} ≤
      2 * l * E * (l * Z) := by
    intro p hp
    obtain ⟨hpp, hps, hpZ⟩ := h𝒬 p hp
    have : Fact p.Prime := ⟨hpp⟩
    let φ : ℤ → ZMod p × ZMod p := fun t => ((t : ZMod p), ((y t : ℤ) : ZMod p))
    refine (card_le_mul_card_image_of_maps_to (f := φ)
      (t := {x : ZMod p × ZMod p |
        (F.map (mapRingHom (Int.castRingHom (ZMod p)))).evalEval x.1 x.2 = 0})
      (fun t ht => ?_) (2 * l * E) (fun c _ => ?_)).trans
        (Nat.mul_le_mul_left _ ((card_residue_pairs_le hF p).trans ?_))
    · rw [mem_filter] at ht
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have h1 := map_mapRingHom_evalEval (Int.castRingHom (ZMod p)) t (y t) (p := F)
      simp only [eq_intCast] at h1
      rw [h1, (hy t ht.1).2.1, Int.cast_zero]
    · rcases Finset.eq_empty_or_nonempty
        {t ∈ {t ∈ S | ¬ (p : ℤ) ∣ (derivative F).evalEval t (y t)} | φ t = c} with h0 | ⟨t₀, ht₀⟩
      · rw [h0, card_empty]; exact Nat.zero_le _
      rw [mem_filter, mem_filter] at ht₀
      refine card_class_le hF hirr hl hl2 hpp hs hps hk hU hnum hE hkE t₀ (y t₀) ht₀.1.2 _
        fun t ht => ?_
      rw [mem_filter, mem_filter] at ht
      have h1 := ht.2.trans ht₀.2.symm
      rw [Prod.ext_iff] at h1
      refine ⟨(hS t ht.1.1).1, y t, (hy t ht.1.1).1, (hy t ht.1.1).2.1, ?_, ?_⟩
      · exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1.1.symm
      · exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1.2.symm
    · rw [hl]
      exact Nat.mul_le_mul_left _ hpZ
  calc #S = #{t ∈ S | (derivative F).evalEval t (y t) = 0} +
        #{t ∈ S | ¬ (derivative F).evalEval t (y t) = 0} :=
        (card_filter_add_card_filter_not _).symm
    _ ≤ 2 * l * E + #𝒬 * (2 * l * E * (l * Z)) :=
        Nat.add_le_add hS0 ((card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ hprime))

/-- The value of a polynomial with bounded coefficients at a bounded integer. -/
theorem abs_eval_le_of_coeff_le {G : ℤ[X]} {D H B : ℕ} (hG : G.natDegree ≤ D)
    (hH : ∀ i, |G.coeff i| ≤ H) (hB : 1 ≤ B) {t : ℤ} (ht : |t| ≤ B) :
    |G.eval t| ≤ ((D + 1) * H * B ^ D : ℕ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((H * B ^ D : ℕ) : ℤ) ?_).trans ?_)
  · intro i hi
    have hi' : i ≤ D := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [abs_mul, abs_pow]
    push_cast
    refine mul_le_mul (hH i) ((pow_le_pow_left₀ (abs_nonneg _) ht _).trans
      (pow_le_pow_right₀ (by exact_mod_cast hB) hi')) (by positivity) (by positivity)
  · rw [card_range, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)

/-- The root bound for a polynomial that is monic in `Y`. -/
theorem abs_root_le {F : ℤ[X][Y]} (hF : F.Monic) {W : ℕ} {t y : ℤ}
    (hW : ∀ j, |(F.coeff j).eval t| ≤ W) (h0 : F.evalEval t y = 0) : |y| ≤ W + 1 := by
  set P : ℝ[X] := (F.map (evalRingHom t)).map (Int.castRingHom ℝ) with hP
  have hPm : P.Monic := (hF.map _).map _
  have hroot : P.IsRoot (y : ℝ) := by
    have h1 : P.eval ((Int.castRingHom ℝ) y) =
        (Int.castRingHom ℝ) ((F.map (evalRingHom t)).eval y) := by rw [hP, eval_map_apply]
    rw [map_evalRingHom_eval, h0, map_zero] at h1
    exact h1
  have h1 := hroot.norm_lt_cauchyBound hPm.ne_zero
  have h2 : cauchyBound P ≤ (W : NNReal) + 1 := by
    rw [cauchyBound, hPm.leadingCoeff, nnNorm_one, div_one]
    gcongr
    refine Finset.sup_le fun j _ => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, hP, coeff_map, coeff_map, coe_evalRingHom, eq_intCast,
      Real.norm_eq_abs, ← Int.cast_abs, NNReal.coe_natCast, ← Int.cast_natCast (R := ℝ),
      Int.cast_le]
    exact hW j
  have h3 : ‖(y : ℝ)‖ ≤ (W : ℝ) + 1 := by exact_mod_cast (h1.le.trans h2)
  rw [Real.norm_eq_abs, ← Int.cast_abs] at h3
  exact_mod_cast h3

/-- The size of the derivative at a bounded point. -/
theorem abs_derivative_le {F : ℤ[X][Y]} {l W U : ℕ} (hl : F.natDegree = l) (hl0 : 0 < l) {t y : ℤ}
    (hW : ∀ j, |(F.coeff j).eval t| ≤ W) (hU : 1 ≤ U) (hy : |y| ≤ U) :
    |(derivative F).evalEval t y| ≤ (l * l * W * U ^ (l - 1) : ℕ) := by
  rw [← map_evalRingHom_eval]
  have hdeg : ((derivative F).map (evalRingHom t)).natDegree < l := by
    refine (natDegree_map_le).trans_lt ?_
    rw [← hl]
    exact natDegree_derivative_lt (by lia)
  rw [eval_eq_sum_range' hdeg]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_card_nsmul _ _ ((l * W * U ^ (l - 1) : ℕ) : ℤ) ?_).trans ?_)
  · intro j hj
    have hj' := mem_range.1 hj
    rw [abs_mul, abs_pow, coeff_map, coeff_derivative, coe_evalRingHom, eval_mul, abs_mul]
    have h1 : |((j : ℤ[X]) + 1).eval t| ≤ (l : ℤ) := by
      rw [eval_add, eval_natCast, eval_one, abs_of_nonneg (by positivity)]
      exact_mod_cast hj'
    push_cast
    calc |(F.coeff (j + 1)).eval t| * |((j : ℤ[X]) + 1).eval t| * |y| ^ j
        ≤ W * l * (U : ℤ) ^ (l - 1) := by
          refine mul_le_mul (mul_le_mul (hW _) h1 (abs_nonneg _) (by positivity))
            ((pow_le_pow_left₀ (abs_nonneg _) hy _).trans
              (pow_le_pow_right₀ (by exact_mod_cast hU) (by lia))) (by positivity) (by positivity)
      _ = _ := by ring
  · rw [card_range, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)

/-- **Enough primes** between `2 s` and `32 R ^ 4 s` (Chebyshev). -/
theorem exists_many_primes {R s : ℕ} (hR : 2 ≤ R) (hs : 1 ≤ s) (hsR : s ≤ 2 ^ R) :
    ∃ 𝒬 : Finset ℕ, (∀ p ∈ 𝒬, p.Prime ∧ 2 * s ≤ p ∧ p ≤ 32 * R ^ 4 * s) ∧
      #𝒬 = 3 * R ^ 3 + 1 := by
  classical
  set Z := 32 * R ^ 4 * s with hZ
  have hR3 : 8 ≤ R ^ 3 := by simpa using Nat.pow_le_pow_left hR 3
  have hR4 : 16 ≤ R ^ 4 := by simpa using Nat.pow_le_pow_left hR 4
  have hZ4 : 4 ≤ Z := by rw [hZ]; nlinarith
  have hZ2 : Z ≤ 2 ^ (6 * R) := by
    have h1 : R ≤ 2 ^ (R - 1) := by
      have := Nat.lt_two_pow_self (n := R - 1)
      lia
    calc Z ≤ 2 ^ 5 * (2 ^ (R - 1)) ^ 4 * 2 ^ R := by
          rw [hZ]
          exact Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h1 4)) hsR
      _ = 2 ^ (5 + (R - 1) * 4 + R) := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (6 * R) := Nat.pow_le_pow_right (by norm_num) (by lia)
  have hpi : 5 * R ^ 3 * s ≤ Nat.primeCounting Z := by
    have h1 := Chebyshev.pi_ge_of_four_le hZ4
    have h2 : (0 : ℝ) < Real.log Z := Real.log_pos (by exact_mod_cast (by lia : 1 < Z))
    have h3 : Real.log Z ≤ 6 * R * Real.log 2 := by
      calc Real.log Z ≤ Real.log ((2 : ℝ) ^ (6 * R)) :=
            Real.log_le_log (by exact_mod_cast (by lia : 0 < Z)) (by exact_mod_cast hZ2)
        _ = 6 * R * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    rw [div_le_iff₀ h2] at h1
    have h4 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h5 : (Z : ℝ) * Real.log 2 ≤ Nat.primeCounting Z * (6 * R) * Real.log 2 := by
      calc (Z : ℝ) * Real.log 2 ≤ Nat.primeCounting Z * Real.log Z := h1
        _ ≤ Nat.primeCounting Z * (6 * R * Real.log 2) :=
            mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
        _ = _ := by ring
    have h6 : Z ≤ Nat.primeCounting Z * (6 * R) := by
      exact_mod_cast le_of_mul_le_mul_right h5 h4
    have h7 : (5 * R ^ 3 * s) * (6 * R) ≤ Nat.primeCounting Z * (6 * R) := by
      refine le_trans ?_ h6
      rw [hZ]
      calc 5 * R ^ 3 * s * (6 * R) = 30 * (R ^ 4 * s) := by ring
        _ ≤ 32 * (R ^ 4 * s) := Nat.mul_le_mul_right _ (by norm_num)
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h7 (by lia)
  have hcard : 3 * R ^ 3 + 1 ≤ #{p ∈ Nat.primesLE Z | 2 * s ≤ p} := by
    have h1 : #{p ∈ Nat.primesLE Z | ¬ 2 * s ≤ p} ≤ 2 * s := by
      calc _ ≤ #(range (2 * s)) := card_le_card fun p hp => by
            rw [mem_filter] at hp; exact mem_range.2 (not_le.1 hp.2)
        _ = _ := card_range _
    have h2 := card_filter_add_card_filter_not (s := Nat.primesLE Z) (fun p => 2 * s ≤ p)
    rw [Nat.primesLE_card_eq_primeCounting] at h2
    have h3 : 3 * R ^ 3 + 1 + 2 * s ≤ 5 * R ^ 3 * s := by nlinarith
    lia
  obtain ⟨𝒬, h𝒬, hc⟩ := exists_subset_card_eq hcard
  refine ⟨𝒬, fun p hp => ?_, hc⟩
  have h1 := h𝒬 hp
  rw [mem_filter, Nat.mem_primesLE] at h1
  exact ⟨h1.1.2, h1.2, h1.1.1⟩

/-- The count with an integer parameter `R` for the logarithmic size. -/
theorem card_integral_roots_le_nat {F : ℤ[X][Y]} (hF : F.Monic) (hirr : Irreducible F)
    (hl2 : 2 ≤ F.natDegree) {D H B R : ℕ} (hlD : F.natDegree ≤ D)
    (hdeg : ∀ j, (F.coeff j).natDegree ≤ D) (hH : ∀ j i, |(F.coeff j).coeff i| ≤ H)
    (hB : 1 ≤ B) (hDR : D ≤ R) (hR : 2 * B * H ≤ 2 ^ R) (S : Finset ℤ)
    (hS : ∀ t ∈ S, |t| ≤ B ∧ ∃ y : ℤ, F.evalEval t y = 0) :
    #S ≤ 2049 * R ^ 11 * (Nat.sqrt B + 1) := by
  classical
  obtain ⟨l, hl⟩ : ∃ l, F.natDegree = l := ⟨_, rfl⟩
  rw [hl] at hl2 hlD
  have hR2 : 2 ≤ R := hl2.trans (hlD.trans hDR)
  have hH1 : 1 ≤ H := by
    have h1 := hH F.natDegree 0
    simp only [hF.coeff_natDegree, coeff_one, ↓reduceIte, abs_one] at h1
    exact_mod_cast h1
  set s := Nat.sqrt B + 1 with hs
  have hs1 : 1 ≤ s := Nat.succ_le_succ (Nat.zero_le _)
  have hsB : B ≤ s ^ 2 := by rw [sq]; exact (Nat.lt_succ_sqrt B).le
  have hsR : s ≤ 2 ^ R := by
    refine le_trans ?_ hR
    have h1 := Nat.sqrt_le_self B
    calc s ≤ 2 * B * 1 := by lia
      _ ≤ 2 * B * H := Nat.mul_le_mul_left _ hH1
  obtain ⟨𝒬, h𝒬, h𝒬c⟩ := exists_many_primes hR2 hs1 hsR
  -- the sizes
  set U := 2 ^ (2 * R ^ 2) with hU
  have hU1 : 1 ≤ U := Nat.one_le_two_pow
  set W := (D + 1) * H * B ^ D with hW
  have hRR : R + 1 ≤ R ^ 2 := by nlinarith
  have hWU : W + 1 ≤ U := by
    have h1 : D + 1 ≤ 2 ^ R := by
      have := Nat.lt_two_pow_self (n := R)
      lia
    have h2 : H * B ^ D ≤ 2 ^ (R ^ 2) := by
      calc H * B ^ D ≤ H ^ D * B ^ D := Nat.mul_le_mul_right _ (Nat.le_self_pow (by lia) _)
        _ = (B * H) ^ D := by rw [mul_pow, mul_comm]
        _ ≤ (2 ^ R) ^ D := Nat.pow_le_pow_left (by nlinarith) _
        _ = 2 ^ (R * D) := (pow_mul _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have h3 : W ≤ 2 ^ (R + R ^ 2) := by
      calc W = (D + 1) * (H * B ^ D) := by rw [hW]; ring
        _ ≤ 2 ^ R * 2 ^ (R ^ 2) := Nat.mul_le_mul h1 h2
        _ = _ := (pow_add _ _ _).symm
    calc W + 1 ≤ 2 ^ (R + R ^ 2) + 2 ^ (R + R ^ 2) := Nat.add_le_add h3 Nat.one_le_two_pow
      _ = 2 ^ (R + R ^ 2 + 1) := by rw [pow_succ]; ring
      _ ≤ U := Nat.pow_le_pow_right (by norm_num) (by lia)
  have hV : l * l * W * U ^ (l - 1) < 2 ^ #𝒬 := by
    have h1 : l ≤ 2 ^ l := Nat.lt_two_pow_self.le
    have h2 : U * U ^ (l - 1) = U ^ l := by rw [← pow_succ']; congr 1; lia
    calc l * l * W * U ^ (l - 1) ≤ 2 ^ l * 2 ^ l * U * U ^ (l - 1) := by
          gcongr
          lia
      _ = 2 ^ (l + l + 2 * R ^ 2 * l) := by
          rw [mul_assoc, h2, hU, ← pow_mul, ← pow_add, ← pow_add]
      _ < 2 ^ #𝒬 := by
          refine Nat.pow_lt_pow_right (by norm_num) ?_
          rw [h𝒬c]
          have h3 : l ≤ R := hlD.trans hDR
          have h4 : R ^ 2 * l ≤ R ^ 3 := by
            calc R ^ 2 * l ≤ R ^ 2 * R := Nat.mul_le_mul_left _ h3
              _ = R ^ 3 := by ring
          have h5 : 2 * R ≤ R ^ 3 := by nlinarith
          nlinarith
  have hnum : 8 * R ^ 2 * l * U ^ (l - 1) < 2 ^ (8 * R ^ 2 * l - (8 * R ^ 2 * l / 2 + 1)) := by
    have h1 : 8 * R ^ 2 * l < 2 ^ (3 + R ^ 2 * l) := by
      rw [pow_add]
      have := Nat.lt_two_pow_self (n := R ^ 2 * l)
      calc 8 * R ^ 2 * l = 8 * (R ^ 2 * l) := by ring
        _ < 8 * 2 ^ (R ^ 2 * l) := by lia
        _ = _ := by norm_num
    calc 8 * R ^ 2 * l * U ^ (l - 1) < 2 ^ (3 + R ^ 2 * l) * U ^ (l - 1) :=
          Nat.mul_lt_mul_of_pos_right h1 (pow_pos hU1 _)
      _ = 2 ^ (3 + R ^ 2 * l + 2 * R ^ 2 * (l - 1)) := by rw [hU, ← pow_mul, ← pow_add]
      _ ≤ _ := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by lia⟩
          have h2 : 8 * R ^ 2 * (m + 1) / 2 = 4 * R ^ 2 * (m + 1) := by
            rw [show 8 * R ^ 2 * (m + 1) = 2 * (4 * R ^ 2 * (m + 1)) by ring]
            exact Nat.mul_div_cancel_left _ (by norm_num)
          rw [h2, Nat.add_sub_cancel]
          have h3 : 4 ≤ R ^ 2 := by nlinarith
          have h4 : 8 * R ^ 2 * (m + 1) = 8 * (R ^ 2 * m) + 8 * R ^ 2 := by ring
          have h5 : 4 * R ^ 2 * (m + 1) = 4 * (R ^ 2 * m) + 4 * R ^ 2 := by ring
          have h6 : R ^ 2 * (m + 1) = R ^ 2 * m + R ^ 2 := by ring
          have h7 : 2 * R ^ 2 * m = 2 * (R ^ 2 * m) := by ring
          rw [h4, h5, h6, h7]
          lia
  have hDE : D ≤ 8 * R ^ 2 := by nlinarith
  have hmain := card_integral_points_le hF hirr hl hl2 (s := s) (k := 8 * R ^ 2) (U := U)
    (E := 8 * R ^ 2) (Z := 32 * R ^ 4 * s) 𝒬 h𝒬 hs1 (by nlinarith) hU1 hnum
    (fun j => (hdeg j).trans hDE) le_rfl S fun t ht => by
      obtain ⟨htB, y, hy⟩ := hS t ht
      have h1 : ∀ j, |(F.coeff j).eval t| ≤ W := fun j =>
        abs_eval_le_of_coeff_le (hdeg j) (hH j) hB htB
      have h2 : |y| ≤ U := (abs_root_le hF h1 hy).trans (by exact_mod_cast hWU)
      refine ⟨htB.trans (by exact_mod_cast hsB), y, h2, hy, ?_⟩
      refine (abs_derivative_le hl (by lia) h1 hU1 h2).trans_lt ?_
      exact_mod_cast hV
  refine hmain.trans ?_
  rw [h𝒬c]
  have hlR : l ≤ R := hlD.trans hDR
  have h1 : 2 * l * (8 * R ^ 2) ≤ 16 * R ^ 3 := by
    calc 2 * l * (8 * R ^ 2) ≤ 2 * R * (8 * R ^ 2) := by gcongr
      _ = _ := by ring
  have h2 : l * (32 * R ^ 4 * s) ≤ 32 * R ^ 5 * s := by
    calc l * (32 * R ^ 4 * s) ≤ R * (32 * R ^ 4 * s) := Nat.mul_le_mul_right _ hlR
      _ = _ := by ring
  have h3 : 3 * R ^ 3 + 1 ≤ 4 * R ^ 3 := by
    have : 1 ≤ R ^ 3 := Nat.one_le_pow _ _ (by lia)
    lia
  have h4 : 16 * R ^ 3 ≤ R ^ 11 * s := by
    have h5 : 16 ≤ R ^ 8 := le_trans (by norm_num) (Nat.pow_le_pow_left hR2 8)
    calc 16 * R ^ 3 ≤ R ^ 8 * R ^ 3 := Nat.mul_le_mul_right _ h5
      _ = R ^ 11 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hs1
  calc 2 * l * (8 * R ^ 2) + (3 * R ^ 3 + 1) * (2 * l * (8 * R ^ 2) * (l * (32 * R ^ 4 * s)))
      ≤ 16 * R ^ 3 + 4 * R ^ 3 * (16 * R ^ 3 * (32 * R ^ 5 * s)) := by gcongr
    _ = 16 * R ^ 3 + 2048 * (R ^ 11 * s) := by ring
    _ ≤ R ^ 11 * s + 2048 * (R ^ 11 * s) := Nat.add_le_add_right h4 _
    _ = _ := by ring

/-- **The uniform bound for integral roots of Section 20.3.**  Let `F ∈ ℤ[T, Y]` be irreducible,
monic in `Y` of degree at least `2`, with degrees at most `D` in `Y` and in `T` and with
coefficients of absolute value at most `H`.  Among the integers `|t| ≤ B` at most
`C (1 + D + log (2 B H)) ^ 11 √B` have an integer `y` with `F(t, y) = 0`; the constant `C` is
absolute.  (The manuscript has the exponent `24`.) -/
theorem exists_card_integral_roots_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : ℤ[X][Y]) (D H B : ℕ), F.Monic → Irreducible F → 2 ≤ F.natDegree → F.natDegree ≤ D →
      (∀ j, (F.coeff j).natDegree ≤ D) → (∀ j i, |(F.coeff j).coeff i| ≤ H) → 1 ≤ B →
      ∀ S : Finset ℤ, (∀ t ∈ S, |t| ≤ B ∧ ∃ y : ℤ, F.evalEval t y = 0) →
        (#S : ℝ) ≤ C * (1 + D + Real.log (2 * B * H)) ^ 11 * √B := by
  refine ⟨2049 * 2 ^ 12, by positivity, ?_⟩
  intro F D H B hF hirr hl2 hlD hdeg hH hB S hS
  have hH1 : 1 ≤ H := by
    have h1 := hH F.natDegree 0
    simp only [hF.coeff_natDegree, coeff_one, ↓reduceIte, abs_one] at h1
    exact_mod_cast h1
  set R := D + Nat.clog 2 (2 * B * H) with hR
  have h1 := card_integral_roots_le_nat hF hirr hl2 hlD hdeg hH hB (R := R) (by lia)
    ((Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (by lia))) S hS
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hBH : (2 : ℝ) ≤ 2 * B * H := by nlinarith
  have hlog0 : 0 ≤ Real.log (2 * B * H) := Real.log_nonneg (by linarith)
  -- the parameter
  have h2 : (R : ℝ) ≤ 2 * (1 + D + Real.log (2 * B * H)) := by
    have h3 : (Nat.clog 2 (2 * B * H) : ℝ) ≤ 2 * Real.log (2 * B * H) + 1 := by
      have h4 : 1 < 2 * B * H := by
        have : 1 ≤ B * H := Nat.mul_pos hB hH1
        nlinarith
      have h5 := Nat.pow_pred_clog_lt_self 2 h4
      have h6 : ((Nat.clog 2 (2 * B * H)).pred : ℝ) * Real.log 2 ≤ Real.log (2 * B * H) := by
        rw [← Real.log_pow]
        refine Real.log_le_log (by positivity) ?_
        exact_mod_cast h5.le
      have h7 : (Nat.clog 2 (2 * B * H) : ℝ) ≤ (Nat.clog 2 (2 * B * H)).pred + 1 := by
        exact_mod_cast Nat.le_add_of_sub_le (Nat.pred_eq_sub_one (n := Nat.clog 2 (2 * B * H))).ge
      have h8 : (0.5 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have h9 : (0 : ℝ) ≤ (Nat.clog 2 (2 * B * H)).pred := Nat.cast_nonneg _
      nlinarith
    rw [hR]
    push_cast
    have : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    linarith
  have h3 : ((Nat.sqrt B + 1 : ℕ) : ℝ) ≤ 2 * √B := by
    have h4 : (Nat.sqrt B : ℝ) ≤ √B := Real.nat_sqrt_le_real_sqrt
    have h5 : (1 : ℝ) ≤ √B := Real.one_le_sqrt.2 hB'
    push_cast
    linarith
  calc (#S : ℝ) ≤ ((2049 * R ^ 11 * (Nat.sqrt B + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    _ = 2049 * (R : ℝ) ^ 11 * ((Nat.sqrt B + 1 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ 2049 * (2 * (1 + D + Real.log (2 * B * H))) ^ 11 * (2 * √B) := by gcongr
    _ = _ := by rw [mul_pow]; ring

end ArithmeticRigidity.AssertionB
