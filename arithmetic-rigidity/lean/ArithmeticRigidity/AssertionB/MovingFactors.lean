/-
Lemma 20.1 of Price's manuscript (Hexagon 2612.03581v1): the factors of a moving product.

"Let `C` consist of all first and second projective factors over `k` of `[M(e, e)]`, taking
representatives with first nonzero coordinate equal to 1 in the chosen basis. By §19.4 its size
is at most `e^{O(m²)}`, independently of `a, b`. Each `C ∈ C` has `ev(C) ≠ 0`, by evaluation of
the nonzero multiple of `M(e, e)`. It has log size `≤ e^{O((m′)²)} h` by (19.1) for a prescribed
affine product with this first factor normalization, using the elementary root bounds as in
§19.1.
Lemma 20.1 (Factors of a moving product). Let `2 ≤ B ≤ N`. Except at most
                          `e^{O((m′)⁴)} (1 + h)^{O(1)} B^{1/2}`                          (20.2)
integers `|t| ≤ B`, every factorization `M(w, w′) = Q(t)` in which `w, w′` are projections of
integer vectors of entries bounded in absolute value by `N` satisfies one of the following.
  • One of `w, w′` is projectively in `C`.
  • For some `C ∈ C`, `λ ∈ k^×`, and `v = te + a` or `te + b`,
                    `ev(w) = λ ev(C) ev(v),   M(e, w) = λ M(C, v).`                    (20.3)"

"Evaluate (20.5) while keeping `T` formal, obtaining
               `ev(f(T)) ev(g(T)) = (T + ev(a))(T + ev(b))`   in `K[T]`.
The leading factors have nonzero evaluation, so by unique factorization
`ev(f(T)) = ev(C)(T + ev(a))` or the version with `b`. We have `w = λ(Ct + C′)` for some
`λ ∈ k^×`, by specialization. [...] Thus the evaluation identity in (20.3) holds. Written in the
original product list, this is a relation with coefficients of log size `≤ e^{O((m′)⁴)} h < Gh`,
using the chosen basis generators for `C`, and the given integer representatives for `w, v`. By
§19.3 it holds also in `F`, giving the second identity in (20.3)."

The lemma is proved first over `k`, for a symmetric bilinear map `M` (coefficients `μ`) with no
zero divisors through any embedding (Lemma 19.1), and then in the model of §19.3, where `E` and
`F` are the coordinates modulo the short relations (`QuotCoords`), `M(x, y) = π(x ⊗ y)`, and `e`
is the class of the entry `1` of the list. The estimate (19.1) is the named hypothesis
`EliminationEstimate` (`Elimination.lean`); nothing else is assumed. The differences from the
manuscript:
* A factor is normalized at any coordinate where it is nonzero (one chart for each `j ∈ S`), so
  `𝒞` is the union over the charts, of size at most `|ι| exp(C (N + 1)²)`, `N = |ι| d`,
  `d = [k : ℚ]`. Since `M` is symmetric, first and second factors are the same set.
* The exceptional integers number at most `|ι| mpBound C N W B`, that is
  `|ι| exp(C (N + 1)²) (1 + log W + log 2B)¹¹ √B`, the shape of (20.2); they come from
  `exists_moving_specializations` (`MovingProduct.lean`), one chart at a time.
* The normalized linear solutions `(C, C′, D, D′)` of (20.5) are a fibre of the product of two
  linear vectors (`linProd`, which has no zero divisors when `M` has none), so (19.1) without
  parameter bounds them, as the manuscript says; only the size of `C′` is used.
* The second identity is transferred without `λ`: evaluation gives `ev(C′) = ev(a) ev(C)` (or
  `b`), the relation `M(e, C′) = M(C, a)` has log size at most `log (2 X E²)`, with `E` the size
  bound of `C` and `C′`, so it holds in `F`, and then
  `M(e, w) = λ (t M(e, C) + M(e, C′)) = λ (t M(C, e) + M(C, a)) = λ M(C, te + a)`.
  So neither `λ` nor `w` needs a bound, and `w, w′` need only lie in `E`.

* `exists_fibre_set`: normalized fibers without parameter (§19.4): one finite set of size
  `exp(C (N + 1)²)` and one clearing integer.
* `factor_cases`: the alternatives of Section 20.2 at one specialization (`polynomial_factors`).
* `exists_moving_factors`: **Lemma 20.1 over `k`**.
* `proj_tens_eq_bilk`, `proj_single_symm`, `eval_cases`, `transfer_cross`, `model_third`: `M` as a
  bilinear map, its symmetry, the evaluation identity and the transfer without `λ`.
* `exists_moving_factors_model`: **Lemma 20.1** in the model of §19.3.
-/
import ArithmeticRigidity.AssertionB.PolynomialFactors
import ArithmeticRigidity.AssertionB.ShortModel

open Finset Polynomial Module

namespace ArithmeticRigidity.AssertionB

section Fibres

variable {k : Type*} [Field k] {ι κ : Type*}

/-- The constant terms of the system (20.4) without parameter, `M(c, d) = E₀`: `−E₀`, `−1`, `0`. -/
def mpC0 (E₀ : κ → k) : κ ⊕ Option (ι ⊕ ι) → k
  | Sum.inl u => -E₀ u
  | Sum.inr none => -1
  | Sum.inr (some _) => 0

theorem mpC0_C (E₀ : κ → k) :
    (fun e => Polynomial.C (mpC0 (ι := ι) E₀ e)) = mpC (fun u => Polynomial.C (E₀ u)) := by
  funext e
  rcases e with u | _ | _ <;> simp [mpC0, mpC]

end Fibres

/-- The count of the equations of the system (20.4) without parameter. -/
theorem fibre_card_arith (n m : ℕ) (hn : 1 ≤ n) (hm : (m : ℝ) ≤ 3 * ((n : ℝ) + 1) ^ 2) :
    ((m + (n + n + 1) : ℕ) : ℝ) ≤ 1 * (((n + n : ℕ) : ℝ) + 1) ^ 4 := by
  push_cast
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy : (9 : ℝ) ≤ ((n : ℝ) + n + 1) ^ 2 := by nlinarith
  calc (m : ℝ) + (n + n + 1) ≤ 3 * ((n : ℝ) + 1) ^ 2 + (n + n + 1) := by linarith
    _ ≤ 9 * ((n : ℝ) + n + 1) ^ 2 := by nlinarith
    _ ≤ ((n : ℝ) + n + 1) ^ 2 * ((n : ℝ) + n + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hy (by positivity)
    _ = 1 * ((n : ℝ) + n + 1) ^ 4 := by ring

/-- **Normalized fibers without parameter (Sections 19.4 and 20)**: the pairs `(c, d)` supported on
`S` with `M(c, d) = E₀ ≠ 0` and `c_{j₀} = 1` lie in one finite set of at most `exp(C (N + 1)²)`
pairs, `N = 2 |ι| d`, and one positive integer at most `elimBound C N W`, `W = weilBound d G X`,
clears all their coordinates to integers with conjugates of that size: "By §19.4 its size is at
most `e^{O(m²)}`, independently of `a, b`. [...] It has log size `≤ e^{O((m′)²)} h` by (19.1)
for a prescribed affine product with this first factor normalization". -/
theorem exists_fibre_set (hE : EliminationEstimate) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {k : Type} [Field k] [NumberField k] {J : Type} [Fintype J] [DecidableEq J]
    (ω : Basis J ℚ k), (∀ j, IsIntegral ℤ (ω j)) → ∀ {G : ℝ}, 1 ≤ G →
    (∀ j (σ : k →+* ℂ), ‖σ (ω j)‖ ≤ G) →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (μ : ι → ι → κ → k) (E₀ : κ → k)
    (S : Finset ι) (j₀ : ι) (D₀ : ℤ) (X : ℝ), j₀ ∈ S → D₀ ≠ 0 → (|D₀| : ℝ) ≤ X →
    (Fintype.card κ : ℝ) ≤ 3 * (Fintype.card ι + 1) ^ 2 →
    (∀ i j u, IsIntegral ℤ ((D₀ : k) * μ i j u) ∧ ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * μ i j u)‖ ≤ X) →
    (∀ u, IsIntegral ℤ ((D₀ : k) * E₀ u) ∧ ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * E₀ u)‖ ≤ X) →
    (∀ σ : k →+* ℂ, ∀ c d : ι → ℂ, (∀ i ∉ S, c i = 0) → (∀ i ∉ S, d i = 0) →
      bil (fun i j u => σ (μ i j u)) c d = 0 → c = 0 ∨ d = 0) →
    E₀ ≠ 0 →
    ∃ (F : Finset ((ι → k) × (ι → k))) (D : ℕ), 1 ≤ D ∧
      (#F : ℝ) ≤ elimCount C (2 * Fintype.card ι * Fintype.card J) ∧
      (D : ℝ) ≤ elimBound C (2 * Fintype.card ι * Fintype.card J) (weilBound (Fintype.card J) G X) ∧
      ∀ c d : ι → k, (∀ i ∉ S, c i = 0) → (∀ i ∉ S, d i = 0) → c j₀ = 1 → bilk μ c d = E₀ →
        (c, d) ∈ F ∧ ∀ i,
          (IsIntegral ℤ ((D : k) * c i) ∧ ∀ σ : k →+* ℂ, ‖σ ((D : k) * c i)‖ ≤
            elimBound C (2 * Fintype.card ι * Fintype.card J) (weilBound (Fintype.card J) G X)) ∧
          (IsIntegral ℤ ((D : k) * d i) ∧ ∀ σ : k →+* ℂ, ‖σ ((D : k) * d i)‖ ≤
            elimBound C (2 * Fintype.card ι * Fintype.card J)
              (weilBound (Fintype.card J) G X)) := by
  obtain ⟨C, hC0, hC⟩ := exists_small_solutions hE 1
  refine ⟨C, hC0, ?_⟩
  intro k _ _ J _ _ ω hint G hG1 hG ι κ _ _ _ μ E₀ S j₀ D₀ X hj₀ hD₀ hD₀X hκ hμ hE₀ hzd hE0
  classical
  have hD₀1 : (1 : ℝ) ≤ |(D₀ : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hD₀
  have hX1 : 1 ≤ X := by
    have : |(D₀ : ℝ)| ≤ X := by simpa [Int.cast_abs] using hD₀X
    linarith
  have : Nonempty ι := ⟨j₀⟩
  have : Nonempty (ι ⊕ ι) := ⟨Sum.inl j₀⟩
  have hι : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hcard : (Fintype.card (κ ⊕ Option (ι ⊕ ι)) : ℝ) ≤ 1 * (Fintype.card (ι ⊕ ι) + 1) ^ 4 := by
    have := fibre_card_arith (Fintype.card ι) (Fintype.card κ) hι hκ
    simp only [Fintype.card_sum, Fintype.card_option]
    convert this using 2
  have hD₀k : IsIntegral ℤ ((D₀ : k)) ∧ ∀ σ : k →+* ℂ, ‖σ ((D₀ : k))‖ ≤ X := by
    refine ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := k) (x := D₀), fun σ => ?_⟩
    rw [map_intCast, Complex.norm_intCast]
    simpa [Int.cast_abs] using hD₀X
  have h0k : IsIntegral ℤ (0 : k) ∧ ∀ σ : k →+* ℂ, ‖σ (0 : k)‖ ≤ X :=
    ⟨isIntegral_zero, fun σ => by rw [map_zero, norm_zero]; linarith⟩
  have hq : ∀ e a b, IsIntegral ℤ ((D₀ : k) * mpQ μ e a b) ∧
      ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * mpQ μ e a b)‖ ≤ X := by
    rintro (u | o) (i | i) (j | j) <;> simp only [mpQ, mul_zero] <;>
      first | exact h0k | exact hμ i j u
  have hl : ∀ e a, IsIntegral ℤ ((D₀ : k) * mpL (κ := κ) S j₀ e a) ∧
      ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * mpL (κ := κ) S j₀ e a)‖ ≤ X := by
    intro e a
    rcases mpL_cases (k := k) S j₀ e a with h | h <;> rw [h]
    · rw [mul_zero]; exact h0k
    · rw [mul_one]; exact hD₀k
  have hc : ∀ e, IsIntegral ℤ ((D₀ : k) * mpC0 (ι := ι) E₀ e) ∧
      ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * mpC0 (ι := ι) E₀ e)‖ ≤ X := by
    rintro (u | _ | _)
    · simp only [mpC0, mul_neg, map_neg, norm_neg]
      exact ⟨(hE₀ u).1.neg, (hE₀ u).2⟩
    · simp only [mpC0, mul_neg, mul_one, map_neg, norm_neg]
      exact ⟨hD₀k.1.neg, hD₀k.2⟩
    · simp only [mpC0, mul_zero]; exact h0k
  have hfin : ∀ σ : k →+* ℂ, {z : ι ⊕ ι → ℂ | ∀ e, quadEvalσ σ (mpQ μ) (mpL S j₀)
      (fun e => Polynomial.C (mpC0 E₀ e)) 0 z e = 0}.Finite := by
    intro σ
    rw [mpC0_C]
    refine finite_mp_fibre μ S j₀ _ σ hj₀ (hzd σ) 0 ?_
    intro h
    apply hE0
    funext u
    have h1 := congrFun h u
    simp only [eval₂_C, Pi.zero_apply, map_eq_zero] at h1
    exact h1
  obtain ⟨Z, D, hD1, hZc, hDb, hZ⟩ := hC ω hint hG1 hG (mpQ μ) (mpL S j₀) (mpC0 E₀) D₀ X hD₀ hX1
    hcard hq hl hc hfin
  have h2 : Fintype.card (ι ⊕ ι) = 2 * Fintype.card ι := by rw [Fintype.card_sum]; ring
  rw [h2] at hZc hDb hZ
  refine ⟨Z.image (fun z => ((fun i => z (Sum.inl i)), (fun i => z (Sum.inr i)))), D, hD1,
    ?_, hDb, ?_⟩
  · exact (Nat.cast_le.2 Finset.card_image_le).trans hZc
  · intro c d hc hd hcj hcd
    have hsys : ∀ e, quadEvalk (mpQ μ) (mpL S j₀) (fun e => Polynomial.C (mpC0 E₀ e)) 0
        (Sum.elim c d) e = 0 := by
      rw [mpC0_C]
      refine (quadEvalk_mp_iff μ S j₀ _ 0 c d).2 ⟨hc, hd, hcj, fun u => ?_⟩
      rw [eval_C]
      exact congrFun hcd u
    obtain ⟨hmem, hco⟩ := hZ _ hsys
    exact ⟨Finset.mem_image.2 ⟨_, hmem, rfl⟩, fun i => ⟨hco (Sum.inl i), hco (Sum.inr i)⟩⟩

section Cases

variable {k : Type*} [Field k] {ι κ : Type*} [Fintype ι]

theorem bilk_comm {μ : ι → ι → κ → k} (hsym : ∀ i j u, μ i j u = μ j i u) (x y : ι → k) :
    bilk μ x y = bilk μ y x := by
  funext u
  simp only [bilk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hsym]
  ring

theorem bilk_zero_left (μ : ι → ι → κ → k) (y : ι → k) : bilk μ 0 y = 0 := by
  funext u; simp [bilk]

theorem bilk_zero_right (μ : ι → ι → κ → k) (x : ι → k) : bilk μ x 0 = 0 := by
  funext u; simp [bilk]

/-- Rescaling a factorization: `M(s⁻¹ x, s y) = M(x, y)`. -/
theorem bilk_inv_smul (μ : ι → ι → κ → k) {s : k} (hs : s ≠ 0) (x y : ι → k) :
    bilk μ (s⁻¹ • x) (s • y) = bilk μ x y := by
  rw [bilk_smul_left, bilk_smul_right, smul_smul, inv_mul_cancel₀ hs, one_smul]

omit [Fintype ι] in
theorem linVec_eq_zero_iff (x y : ι → k) (i : ι) : linVec x y i = 0 ↔ x i = 0 ∧ y i = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun p : k[X] => p.coeff 1) h
    have h0 := congrArg (fun p : k[X] => p.coeff 0) h
    simp [linVec, coeff_X] at h1 h0
    exact ⟨h1, h0⟩
  · rintro ⟨h1, h0⟩
    simp [linVec, h1, h0]

theorem eval_eq_vtop {f : ι → k[X]} (hf : vdeg f = 0) (t : k) (i : ι) :
    (f i).eval t = vtop f i := by
  have h := natDegree_le_vdeg f i
  rw [hf] at h
  rw [eq_C_of_natDegree_le_zero h, eval_C, vtop, hf]

omit [Fintype ι] in
/-- A nonzero vector supported on `S` has a nonzero coordinate in `S`. -/
theorem exists_normalize {S : Finset ι} {x : ι → k} (hx : x ≠ 0) (hxS : ∀ i ∉ S, x i = 0) :
    ∃ j ∈ S, x j ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  refine ⟨j, ?_, hj⟩
  by_contra hjS
  exact hj (hxS j hjS)

variable [DecidableEq k] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Lemma 20.1 for one specialization (Section 20.2)**: if `M(c, d) = Q(t)` with `c_{j₀} = 1`
specializes a polynomial solution `M(c̃, d̃) = 𝔄_c 𝔄_d Q` with `𝔄_c(t), 𝔄_d(t) ≠ 0`, then `c` or
`d` is proportional to a normalized factor of `M(e, e)`, or `c` is proportional to `t C₁ + C₀`
for a normalized solution `(C₁, C₀, D₁, D₀)` of (20.5) written coefficientwise. -/
theorem factor_cases (μ : ι → ι → κ → k) (S : Finset ι) (σ : k →+* ℂ)
    (hzd : ∀ c d : ι → ℂ, (∀ i ∉ S, c i = 0) → (∀ i ∉ S, d i = 0) →
      bil (fun i j u => σ (μ i j u)) c d = 0 → c = 0 ∨ d = 0)
    (hsym : ∀ i j u, μ i j u = μ j i u)
    {e a b : ι → k} (heS : ∀ i ∉ S, e i = 0) (haS : ∀ i ∉ S, a i = 0) (hbS : ∀ i ∉ S, b i = 0)
    (he : e ≠ 0) (hea : ∀ r : k, r • e + a ≠ 0) (heb : ∀ r : k, r • e + b ≠ 0)
    {cv dv : ι → k[X]} {Dc Dd : k[X]} (hcS : ∀ i ∉ S, cv i = 0) (hdS : ∀ i ∉ S, dv i = 0)
    (hid : ∀ u, polyM μ cv dv u = Dc * Dd * polyM μ (linVec e a) (linVec e b) u)
    {t : k} {c d : ι → k} {j₀ : ι} (hcj : c j₀ = 1) (hd0 : d ≠ 0)
    (hDc : Dc.eval t ≠ 0) (hDd : Dd.eval t ≠ 0)
    (hc : ∀ i, Dc.eval t * c i = (cv i).eval t) (hd : ∀ i, Dd.eval t * d i = (dv i).eval t) :
    (∃ j ∈ S, ∃ x y : ι → k, x j = 1 ∧ (∀ i ∉ S, x i = 0) ∧ (∀ i ∉ S, y i = 0) ∧
      bilk μ x y = bilk μ e e ∧ ∃ l : k, c = l • x) ∨
    (∃ j ∈ S, ∃ x y : ι → k, x j = 1 ∧ (∀ i ∉ S, x i = 0) ∧ (∀ i ∉ S, y i = 0) ∧
      bilk μ x y = bilk μ e e ∧ ∃ l : k, d = l • x) ∨
    (∃ j ∈ S, ∃ C₁ C₀ D₁ D₀ : ι → k, C₁ j = 1 ∧ (∀ i ∉ S, C₁ i = 0) ∧ (∀ i ∉ S, C₀ i = 0) ∧
      (∀ i ∉ S, D₁ i = 0) ∧ (∀ i ∉ S, D₀ i = 0) ∧ bilk μ C₁ D₁ = bilk μ e e ∧
      bilk μ C₁ D₀ + bilk μ C₀ D₁ = bilk μ e b + bilk μ a e ∧ bilk μ C₀ D₀ = bilk μ a b ∧
      ∃ l : k, l ≠ 0 ∧ c = l • (t • C₁ + C₀)) := by
  have hcv0 : cv ≠ 0 := by
    intro h
    have := hc j₀
    rw [hcj, mul_one, h, Pi.zero_apply, eval_zero] at this
    exact hDc this
  have hdv0 : dv ≠ 0 := by
    intro h
    apply hd0
    funext i
    have := hd i
    rw [h, Pi.zero_apply, eval_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hDd
  obtain ⟨P, R, f, g, hP, hR, hcvf, hdvg, -, -, hfS, hgS, -, hcases⟩ :=
    polynomial_factors μ S σ hzd heS he (rootFree_Q μ S σ hzd heS haS hbS he hea heb) hcv0 hdv0
      hcS hdS hid
  -- the values at `t`
  have hcP : ∀ i, Dc.eval t * c i = P.eval t * (f i).eval t := fun i => by
    rw [hc i, hcvf i, eval_mul]
  have hdR : ∀ i, Dd.eval t * d i = R.eval t * (g i).eval t := fun i => by
    rw [hd i, hdvg i, eval_mul]
  have hPt : P.eval t ≠ 0 := by
    intro h
    have := hcP j₀
    rw [hcj, mul_one, h, zero_mul] at this
    exact hDc this
  have hcf : c = (P.eval t / Dc.eval t) • fun i => (f i).eval t := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hDc, mul_comm, hcP i]
  have hdg : d = (R.eval t / Dd.eval t) • fun i => (g i).eval t := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hDd, mul_comm, hdR i]
  have hf0 : f ≠ 0 := by
    intro h
    apply hcv0
    funext i
    rw [hcvf i, h, Pi.zero_apply, mul_zero]
  have hg0 : g ≠ 0 := by
    intro h
    apply hdv0
    funext i
    rw [hdvg i, h, Pi.zero_apply, mul_zero]
  rcases hcases with ⟨hv, hlead⟩ | ⟨hv, hlead⟩ | ⟨C₁, C₀, D₁, D₀, hf, hg, hC₁, h1, h2, h3⟩
  · -- a constant first factor
    left
    obtain ⟨j, hjS, hj⟩ := exists_normalize (vtop_ne_zero hf0) (vtop_supp hfS)
    refine ⟨j, hjS, (vtop f j)⁻¹ • vtop f, vtop f j • vtop g, ?_, fun i hi => ?_,
      fun i hi => ?_, ?_, P.eval t / Dc.eval t * vtop f j, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hj]
    · rw [Pi.smul_apply, vtop_supp hfS i hi, smul_zero]
    · rw [Pi.smul_apply, vtop_supp hgS i hi, smul_zero]
    · rw [bilk_inv_smul μ hj, hlead]
    · rw [hcf, smul_smul, mul_assoc, mul_inv_cancel₀ hj, mul_one]
      congr 1
      funext i
      exact eval_eq_vtop hv t i
  · -- a constant second factor
    right; left
    obtain ⟨j, hjS, hj⟩ := exists_normalize (vtop_ne_zero hg0) (vtop_supp hgS)
    refine ⟨j, hjS, (vtop g j)⁻¹ • vtop g, vtop g j • vtop f, ?_, fun i hi => ?_,
      fun i hi => ?_, ?_, R.eval t / Dd.eval t * vtop g j, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hj]
    · rw [Pi.smul_apply, vtop_supp hgS i hi, smul_zero]
    · rw [Pi.smul_apply, vtop_supp hfS i hi, smul_zero]
    · rw [bilk_inv_smul μ hj, bilk_comm hsym, hlead]
    · rw [hdg, smul_smul, mul_assoc, mul_inv_cancel₀ hj, mul_one]
      congr 1
      funext i
      exact eval_eq_vtop hv t i
  · -- two linear factors
    right; right
    have hC₁S : ∀ i ∉ S, C₁ i = 0 := fun i hi =>
      ((linVec_eq_zero_iff C₁ C₀ i).1 (by rw [← hf]; exact hfS i hi)).1
    have hC₀S : ∀ i ∉ S, C₀ i = 0 := fun i hi =>
      ((linVec_eq_zero_iff C₁ C₀ i).1 (by rw [← hf]; exact hfS i hi)).2
    have hD₁S : ∀ i ∉ S, D₁ i = 0 := fun i hi =>
      ((linVec_eq_zero_iff D₁ D₀ i).1 (by rw [← hg]; exact hgS i hi)).1
    have hD₀S : ∀ i ∉ S, D₀ i = 0 := fun i hi =>
      ((linVec_eq_zero_iff D₁ D₀ i).1 (by rw [← hg]; exact hgS i hi)).2
    obtain ⟨j, hjS, hj⟩ := exists_normalize hC₁ hC₁S
    set s := C₁ j with hs
    refine ⟨j, hjS, s⁻¹ • C₁, s⁻¹ • C₀, s • D₁, s • D₀, ?_, fun i hi => ?_, fun i hi => ?_,
      fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_, P.eval t / Dc.eval t * s, ?_, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, ← hs, inv_mul_cancel₀ hj]
    · rw [Pi.smul_apply, hC₁S i hi, smul_zero]
    · rw [Pi.smul_apply, hC₀S i hi, smul_zero]
    · rw [Pi.smul_apply, hD₁S i hi, smul_zero]
    · rw [Pi.smul_apply, hD₀S i hi, smul_zero]
    · rw [bilk_inv_smul μ hj, h1]
    · rw [bilk_inv_smul μ hj, bilk_inv_smul μ hj, h2]
    · rw [bilk_inv_smul μ hj, h3]
    · exact mul_ne_zero (div_ne_zero hPt hDc) hj
    · rw [hcf, hf]
      funext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, linVec_eval]
      field_simp

end Cases

/-! ### Bounds -/

/-- A vector `x` has size at most `H`: a positive integer `D ≤ H` makes all its coordinates
integral with conjugates at most `H` (log size `log H`, in the sense of Section 19). -/
def VecSize {k : Type*} [Field k] {ι : Type*} (x : ι → k) (H : ℝ) : Prop :=
  ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ) ≤ H ∧ ∀ i, IsIntegral ℤ ((D : k) * x i) ∧
    ∀ σ : k →+* ℂ, ‖σ ((D : k) * x i)‖ ≤ H

/-- The bound `weilBound d G (2 n² X³)` for the cleared coefficients of the systems of
Lemma 20.1, `n = |ι|`. -/
noncomputable def mfW (d n : ℕ) (G X : ℝ) : ℝ := weilBound d G (2 * (n : ℝ) ^ 2 * X ^ 3)

theorem mf_count_arith {Cf Cm : ℝ} (hCf : 0 ≤ Cf) (hCm : 0 ≤ Cm) {m N : ℕ} (hm : m ≤ 4 * N) :
    elimCount Cf m ≤ elimCount (16 * Cf + Cm) N := by
  unfold elimCount
  apply Real.exp_le_exp.2
  have hm' : (m : ℝ) ≤ 4 * N := by exact_mod_cast hm
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : ((m : ℝ) + 1) ^ 2 ≤ 16 * ((N : ℝ) + 1) ^ 2 := by nlinarith
  calc Cf * ((m : ℝ) + 1) ^ 2 ≤ Cf * (16 * ((N : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left h1 hCf
    _ = 16 * Cf * ((N : ℝ) + 1) ^ 2 := by ring
    _ ≤ (16 * Cf + Cm) * ((N : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [hCm]) (by positivity)

theorem mf_bound_arith {Cf Cm : ℝ} (hCf : 0 ≤ Cf) (hCm : 0 ≤ Cm) {m N : ℕ} (hm : m ≤ 4 * N)
    {W : ℝ} (hW : 1 ≤ W) : elimBound Cf m W ≤ elimBound (16 * Cf + Cm) N W := by
  unfold elimBound
  apply Real.exp_le_exp.2
  have hl : 0 ≤ 1 + Real.log W := by have := Real.log_nonneg hW; linarith
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hl
  have hm' : (m : ℝ) ≤ 4 * N := by exact_mod_cast hm
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : Cf * ((m : ℝ) + 1) ≤ Cf * (4 * ((N : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hCf
  have h2 : Cf * (4 * ((N : ℝ) + 1)) ≤ (16 * Cf + Cm) * ((N : ℝ) + 1) := by
    have : Cf * (4 * ((N : ℝ) + 1)) = 4 * Cf * ((N : ℝ) + 1) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith [hCm]) (by positivity)
  linarith

theorem mf_mp_arith {Cf Cm : ℝ} (hCf : 0 ≤ Cf) (N : ℕ) {W B : ℝ} (hW : 1 ≤ W)
    (hB : 1 ≤ B) : mpBound Cm N W B ≤ mpBound (16 * Cf + Cm) N W B := by
  unfold mpBound
  have h2 : 0 ≤ (1 + Real.log W + Real.log (2 * B)) ^ 11 * √B := by
    have := Real.log_nonneg hW
    have : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
    positivity
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) h2
  exact mul_le_mul_of_nonneg_right (by linarith [hCf]) (by positivity)

theorem bilk_bound {k : Type*} [Field k] {ι κ : Type*} [Fintype ι] (μ : ι → ι → κ → k) {D₀ : ℤ}
    {X : ℝ} (hX : 0 ≤ X)
    (hμ : ∀ i j u, IsIntegral ℤ ((D₀ : k) * μ i j u) ∧ ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * μ i j u)‖ ≤ X)
    {x y : ι → k}
    (hx : ∀ i, IsIntegral ℤ ((D₀ : k) * x i) ∧ ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * x i)‖ ≤ X)
    (hy : ∀ i, IsIntegral ℤ ((D₀ : k) * y i) ∧ ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * y i)‖ ≤ X) (u : κ) :
    IsIntegral ℤ ((D₀ : k) ^ 3 * bilk μ x y u) ∧
      ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) ^ 3 * bilk μ x y u)‖ ≤ (Fintype.card ι : ℝ) ^ 2 * X ^ 3 := by
  have heq : (D₀ : k) ^ 3 * bilk μ x y u =
      ∑ i, ∑ j, ((D₀ : k) * μ i j u) * (((D₀ : k) * x i) * ((D₀ : k) * y j)) := by
    simp only [bilk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [heq]
  refine ⟨IsIntegral.sum _ fun i _ => IsIntegral.sum _ fun j _ =>
    (hμ i j u).1.mul ((hx i).1.mul (hy j).1), fun σ => ?_⟩
  have hterm : ∀ i j, ‖σ (((D₀ : k) * μ i j u) * (((D₀ : k) * x i) * ((D₀ : k) * y j)))‖ ≤
      X ^ 3 := by
    intro i j
    rw [map_mul σ ((D₀ : k) * μ i j u), map_mul σ ((D₀ : k) * x i), norm_mul, norm_mul]
    calc _ ≤ X * (X * X) := mul_le_mul ((hμ i j u).2 σ)
          (mul_le_mul ((hx i).2 σ) ((hy j).2 σ) (norm_nonneg _) hX) (by positivity) hX
      _ = X ^ 3 := by ring
  rw [map_sum]
  calc ‖∑ i, σ (∑ j, ((D₀ : k) * μ i j u) * (((D₀ : k) * x i) * ((D₀ : k) * y j)))‖
      ≤ ∑ _i : ι, ∑ _j : ι, X ^ 3 := by
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [map_sum]
        exact norm_sum_le_of_le _ fun j _ => hterm i j
    _ = (Fintype.card ι : ℝ) ^ 2 * X ^ 3 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-! ### Lemma 20.1 over `k` -/

/-- **Lemma 20.1 over `k` (Section 20)**: for a symmetric bilinear map `M` without zero divisors on
vectors supported on `S` and a nonzero `e` supported on `S`, there is one finite set `𝒞` of
normalized factors of `M(e, e)`, of size at most `|ι| exp(C (N + 1)²)`, `N = |ι| d`, whose members
have sizes at most `elimBound C N W`, such that for all `a`, `b` supported on `S` with `e, a` and
`e, b` independent pairs and every `B ≥ 1`, outside at most `|ι| mpBound C N W B` integers
`|t| ≤ B`, every factorization `M(w, w′) = Q(t)` with `w`, `w′` supported on `S` has `w` or `w′`
proportional to a member of `𝒞`, or `w = λ (t C₁ + C₀)` with `λ ≠ 0`, `C₁ ∈ 𝒞` and
`(C₁, C₀, D₁, D₀)` a solution of (20.5) written coefficientwise, `C₀` of the same size. Here
`W = weilBound d G (2 |ι|² X³)` and `X` bounds `D₀ μ`, `D₀ e`, `D₀ a`, `D₀ b`: "Let `C` consist
of all first and second projective factors over `k` of `[M(e, e)]` [...] By §19.4 its size is at
most `e^{O(m²)}`, independently of `a, b`." -/
theorem exists_moving_factors (hE : EliminationEstimate) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {k : Type} [Field k] [NumberField k] {J : Type} [Fintype J] [DecidableEq J]
    (ω : Basis J ℚ k), (∀ j, IsIntegral ℤ (ω j)) → ∀ {G : ℝ}, 1 ≤ G →
    (∀ j (σ : k →+* ℂ), ‖σ (ω j)‖ ≤ G) →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (μ : ι → ι → κ → k) (S : Finset ι) (e : ι → k) (D₀ : ℤ) (X : ℝ), D₀ ≠ 0 →
    (|D₀| : ℝ) ≤ X → (Fintype.card κ : ℝ) ≤ (Fintype.card ι + 1) ^ 2 →
    (∀ i j u, μ i j u = μ j i u) →
    (∀ i j u, IsIntegral ℤ ((D₀ : k) * μ i j u) ∧ ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * μ i j u)‖ ≤ X) →
    (∀ i, IsIntegral ℤ ((D₀ : k) * e i) ∧ ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * e i)‖ ≤ X) →
    (∀ i ∉ S, e i = 0) → e ≠ 0 →
    (∀ σ : k →+* ℂ, ∀ c d : ι → ℂ, (∀ i ∉ S, c i = 0) → (∀ i ∉ S, d i = 0) →
      bil (fun i j u => σ (μ i j u)) c d = 0 → c = 0 ∨ d = 0) →
    ∃ 𝒞 : Finset (ι → k),
      (#𝒞 : ℝ) ≤ Fintype.card ι * elimCount C (Fintype.card ι * Fintype.card J) ∧
      (∀ x ∈ 𝒞, (∃ j ∈ S, x j = 1) ∧ (∀ i ∉ S, x i = 0) ∧
        (∃ y : ι → k, bilk μ x y = bilk μ e e) ∧
        VecSize x (elimBound C (Fintype.card ι * Fintype.card J)
          (mfW (Fintype.card J) (Fintype.card ι) G X))) ∧
      ∀ a b : ι → k,
      (∀ i, IsIntegral ℤ ((D₀ : k) * a i) ∧ ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * a i)‖ ≤ X) →
      (∀ i, IsIntegral ℤ ((D₀ : k) * b i) ∧ ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * b i)‖ ≤ X) →
      (∀ i ∉ S, a i = 0) → (∀ i ∉ S, b i = 0) → (∀ r : k, r • e + a ≠ 0) →
      (∀ r : k, r • e + b ≠ 0) → ∀ B : ℕ, 1 ≤ B → ∃ Xc : Finset ℤ,
        (#Xc : ℝ) ≤ Fintype.card ι * mpBound C (Fintype.card ι * Fintype.card J)
          (mfW (Fintype.card J) (Fintype.card ι) G X) B ∧
        ∀ t : ℤ, |t| ≤ B → t ∉ Xc → ∀ w w' : ι → k, (∀ i ∉ S, w i = 0) →
          (∀ i ∉ S, w' i = 0) → bilk μ w w' = bilk μ ((t : k) • e + a) ((t : k) • e + b) →
          (∃ x ∈ 𝒞, ∃ l : k, w = l • x) ∨ (∃ x ∈ 𝒞, ∃ l : k, w' = l • x) ∨
          (∃ C₁ ∈ 𝒞, ∃ C₀ D₁ D₀ : ι → k, ∃ l : k, l ≠ 0 ∧ w = l • ((t : k) • C₁ + C₀) ∧
            bilk μ C₁ D₁ = bilk μ e e ∧ bilk μ C₁ D₀ + bilk μ C₀ D₁ = bilk μ e b + bilk μ a e ∧
            bilk μ C₀ D₀ = bilk μ a b ∧ (∀ i ∉ S, C₀ i = 0) ∧
            VecSize C₀ (elimBound C (Fintype.card ι * Fintype.card J)
              (mfW (Fintype.card J) (Fintype.card ι) G X))) := by
  obtain ⟨Cf, hCf0, hCf⟩ := exists_fibre_set hE
  obtain ⟨Cm, hCm0, hCm⟩ := exists_moving_specializations hE
  refine ⟨16 * Cf + Cm, by positivity, ?_⟩
  intro k _ _ J _ _ ω hint G hG1 hG ι κ _ _ _ _ μ S e D₀ X hD₀ hD₀X hκ hsym hμ he heS he0 hzd
  classical
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (k →+* ℂ))
  -- basic facts
  have hD₀X' : |(D₀ : ℝ)| ≤ X := by simpa [Int.cast_abs] using hD₀X
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ |(D₀ : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hD₀
    linarith
  have hX0 : 0 ≤ X := by linarith
  have hJ : 1 ≤ Fintype.card J := by
    have : Nonempty J := ω.index_nonempty
    exact Fintype.card_pos
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 he0
  have : Nonempty ι := ⟨i₀⟩
  have hι : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  set X₃ : ℝ := 2 * (Fintype.card ι : ℝ) ^ 2 * X ^ 3 with hX₃
  have hX3 : X ^ 3 ≤ X₃ := by
    have h1 : (1 : ℝ) ≤ 2 * (Fintype.card ι : ℝ) ^ 2 := by nlinarith
    have h2 : 0 ≤ X ^ 3 := by positivity
    rw [hX₃]
    nlinarith
  have hX₃1 : 1 ≤ X₃ := le_trans (one_le_pow₀ hX1) hX3
  have hX₃0 : 0 ≤ X₃ := by linarith
  have hW1 : 1 ≤ mfW (Fintype.card J) (Fintype.card ι) G X := one_le_weilBound hJ hG1 hX₃1
  -- the cleared coefficients
  have hD₀int : IsIntegral ℤ (D₀ : k) := by
    simpa using isIntegral_algebraMap (R := ℤ) (A := k) (x := D₀)
  have hD₀3 : D₀ ^ 3 ≠ 0 := pow_ne_zero 3 hD₀
  have hD₀3X : (|((D₀ ^ 3 : ℤ) : ℝ)| : ℝ) ≤ X₃ := by
    push_cast
    rw [abs_pow]
    exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hD₀X' 3) hX3
  have hcast : ((D₀ ^ 3 : ℤ) : k) = (D₀ : k) ^ 3 := by push_cast; ring
  have h0k : IsIntegral ℤ (((D₀ ^ 3 : ℤ) : k) * 0) ∧
      ∀ σ : k →+* ℂ, ‖σ (((D₀ ^ 3 : ℤ) : k) * 0)‖ ≤ X₃ :=
    ⟨by rw [mul_zero]; exact isIntegral_zero, fun σ => by
      rw [mul_zero, map_zero, norm_zero]; exact hX₃0⟩
  have hμ3 : ∀ i j u, IsIntegral ℤ (((D₀ ^ 3 : ℤ) : k) * μ i j u) ∧
      ∀ σ : k →+* ℂ, ‖σ (((D₀ ^ 3 : ℤ) : k) * μ i j u)‖ ≤ X₃ := by
    intro i j u
    have heq : ((D₀ ^ 3 : ℤ) : k) * μ i j u = (D₀ : k) ^ 2 * ((D₀ : k) * μ i j u) := by
      rw [hcast]; ring
    rw [heq]
    refine ⟨(hD₀int.pow 2).mul (hμ i j u).1, fun σ => ?_⟩
    rw [map_mul, norm_mul, map_pow, norm_pow, map_intCast, Complex.norm_intCast]
    calc |(D₀ : ℝ)| ^ 2 * ‖σ ((D₀ : k) * μ i j u)‖ ≤ X ^ 2 * X :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hD₀X' 2) ((hμ i j u).2 σ) (norm_nonneg _)
            (by positivity)
      _ = X ^ 3 := by ring
      _ ≤ X₃ := hX3
  have hbil3 : ∀ {x y : ι → k},
      (∀ i, IsIntegral ℤ ((D₀ : k) * x i) ∧ ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * x i)‖ ≤ X) →
      (∀ i, IsIntegral ℤ ((D₀ : k) * y i) ∧ ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * y i)‖ ≤ X) → ∀ u,
      IsIntegral ℤ (((D₀ ^ 3 : ℤ) : k) * bilk μ x y u) ∧
        ∀ σ : k →+* ℂ, ‖σ (((D₀ ^ 3 : ℤ) : k) * bilk μ x y u)‖ ≤
          (Fintype.card ι : ℝ) ^ 2 * X ^ 3 := by
    intro x y hx hy u
    rw [hcast]
    exact bilk_bound μ hX0 hμ hx hy u
  have hsq : (Fintype.card ι : ℝ) ^ 2 * X ^ 3 ≤ X₃ := by
    rw [hX₃]
    have : 0 ≤ (Fintype.card ι : ℝ) ^ 2 * X ^ 3 := by positivity
    linarith
  -- the normalized factors of `M(e, e)`
  set E₀ : κ → k := bilk μ e e with hE₀
  have hE0 : E₀ ≠ 0 := by
    intro h
    rcases bilk_eq_zero μ S σ₀ (hzd σ₀) heS heS h with h1 | h1 <;> exact he0 h1
  have hE₀3 : ∀ u, IsIntegral ℤ (((D₀ ^ 3 : ℤ) : k) * E₀ u) ∧
      ∀ σ : k →+* ℂ, ‖σ (((D₀ ^ 3 : ℤ) : k) * E₀ u)‖ ≤ X₃ := fun u =>
    ⟨(hbil3 he he u).1, fun σ => ((hbil3 he he u).2 σ).trans hsq⟩
  have hκ3 : (Fintype.card κ : ℝ) ≤ 3 * (Fintype.card ι + 1) ^ 2 := by
    have : (0 : ℝ) ≤ (Fintype.card ι + 1) ^ 2 := by positivity
    linarith
  have hFj := fun (j : S) => hCf ω hint hG1 hG μ E₀ S j (D₀ ^ 3) X₃ j.2 hD₀3 hD₀3X hκ3 hμ3 hE₀3
    hzd hE0
  choose F Dj hDj1 hFc hDjb hFm using hFj
  have h2N : 2 * Fintype.card ι * Fintype.card J ≤ 4 * (Fintype.card ι * Fintype.card J) := by
    rw [mul_assoc]; omega
  have hEb : elimBound Cf (2 * Fintype.card ι * Fintype.card J)
      (weilBound (Fintype.card J) G X₃) ≤ elimBound (16 * Cf + Cm)
        (Fintype.card ι * Fintype.card J) (mfW (Fintype.card J) (Fintype.card ι) G X) :=
    mf_bound_arith hCf0 hCm0 h2N hW1
  obtain ⟨𝒞, h𝒞⟩ : ∃ 𝒞 : Finset (ι → k), 𝒞 = Finset.univ.biUnion fun j : S =>
      ((F j).filter fun p => (∀ i ∉ S, p.1 i = 0) ∧ (∀ i ∉ S, p.2 i = 0) ∧ p.1 j = 1 ∧
        bilk μ p.1 p.2 = E₀).image Prod.fst := ⟨_, rfl⟩
  have h𝒞mem : ∀ j ∈ S, ∀ x y : ι → k, (∀ i ∉ S, x i = 0) → (∀ i ∉ S, y i = 0) → x j = 1 →
      bilk μ x y = E₀ → x ∈ 𝒞 := by
    intro j hj x y hx hy hxj hxy
    rw [h𝒞, Finset.mem_biUnion]
    exact ⟨⟨j, hj⟩, Finset.mem_univ _, Finset.mem_image.2 ⟨(x, y), Finset.mem_filter.2
      ⟨(hFm ⟨j, hj⟩ x y hx hy hxj hxy).1, hx, hy, hxj, hxy⟩, rfl⟩⟩
  refine ⟨𝒞, ?_, ?_, ?_⟩
  · -- the size of `𝒞`
    rw [h𝒞]
    have h1 : #(Finset.univ.biUnion fun j : S => ((F j).filter fun p => (∀ i ∉ S, p.1 i = 0) ∧
        (∀ i ∉ S, p.2 i = 0) ∧ p.1 j = 1 ∧ bilk μ p.1 p.2 = E₀).image Prod.fst) ≤
        ∑ j : S, #(F j) :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ =>
        Finset.card_image_le.trans (Finset.card_filter_le _ _))
    have hS : (Fintype.card S : ℝ) ≤ Fintype.card ι := by
      rw [Fintype.card_coe]; exact_mod_cast Finset.card_le_univ S
    calc _ ≤ ((∑ j : S, #(F j) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = ∑ j : S, (#(F j) : ℝ) := by push_cast; rfl
      _ ≤ ∑ _j : S, elimCount Cf (2 * Fintype.card ι * Fintype.card J) :=
          Finset.sum_le_sum fun j _ => hFc j
      _ = Fintype.card S * elimCount Cf (2 * Fintype.card ι * Fintype.card J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card ι * elimCount (16 * Cf + Cm) (Fintype.card ι * Fintype.card J) :=
          mul_le_mul hS (mf_count_arith hCf0 hCm0 h2N) (Real.exp_pos _).le (by positivity)
  · -- the members of `𝒞`
    intro x hx
    rw [h𝒞, Finset.mem_biUnion] at hx
    obtain ⟨j, -, hx⟩ := hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨-, hp1, hp2, hp3, hp4⟩ := Finset.mem_filter.1 hp
    have hco := (hFm j p.1 p.2 hp1 hp2 hp3 hp4).2
    exact ⟨⟨j, j.2, hp3⟩, hp1, ⟨p.2, hp4⟩, Dj j, hDj1 j, (hDjb j).trans hEb,
      fun i => ⟨(hco i).1.1, fun σ => ((hco i).1.2 σ).trans hEb⟩⟩
  · -- the factorizations at the parameters `t`
    intro a b ha hb haS hbS hea heb B hB
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
    set Q : κ → k[X] := polyM μ (linVec e a) (linVec e b) with hQdef
    have hQroot : ∀ σ : k →+* ℂ, RootFree σ Q := fun σ =>
      rootFree_Q μ S σ (hzd σ) heS haS hbS he0 hea heb
    have hQne : ∀ (σ : k →+* ℂ) (z : ℂ), (fun u => (Q u).eval₂ σ z) ≠ 0 := by
      intro σ z h
      obtain ⟨u, hu⟩ := hQroot σ z
      exact hu (congrFun h u)
    have hQdeg : ∀ u, (Q u).natDegree ≤ 4 := by
      intro u
      refine natDegree_le_iff_coeff_eq_zero.2 fun m hm => polyM_coeff_gt μ _ _ u ?_
      have h1 := vdeg_linVec_le e a
      have h2 := vdeg_linVec_le e b
      omega
    have hR₀3 : ∀ u, IsIntegral ℤ (((D₀ ^ 3 : ℤ) : k) * (bilk μ e b u + bilk μ a e u)) ∧
        ∀ σ : k →+* ℂ, ‖σ (((D₀ ^ 3 : ℤ) : k) * (bilk μ e b u + bilk μ a e u))‖ ≤ X₃ := by
      intro u
      rw [mul_add]
      refine ⟨(hbil3 he hb u).1.add (hbil3 ha he u).1, fun σ => ?_⟩
      rw [map_add]
      calc _ ≤ ‖σ (((D₀ ^ 3 : ℤ) : k) * bilk μ e b u)‖ +
            ‖σ (((D₀ ^ 3 : ℤ) : k) * bilk μ a e u)‖ := norm_add_le _ _
        _ ≤ (Fintype.card ι : ℝ) ^ 2 * X ^ 3 + (Fintype.card ι : ℝ) ^ 2 * X ^ 3 :=
            add_le_add ((hbil3 he hb u).2 σ) ((hbil3 ha he u).2 σ)
        _ = X₃ := by rw [hX₃]; ring
    have hP₀3 : ∀ u, IsIntegral ℤ (((D₀ ^ 3 : ℤ) : k) * bilk μ a b u) ∧
        ∀ σ : k →+* ℂ, ‖σ (((D₀ ^ 3 : ℤ) : k) * bilk μ a b u)‖ ≤ X₃ := fun u =>
      ⟨(hbil3 ha hb u).1, fun σ => ((hbil3 ha hb u).2 σ).trans hsq⟩
    have hQc : ∀ u m, IsIntegral ℤ (((D₀ ^ 3 : ℤ) : k) * (Q u).coeff m) ∧
        ∀ σ : k →+* ℂ, ‖σ (((D₀ ^ 3 : ℤ) : k) * (Q u).coeff m)‖ ≤ X₃ := by
      intro u m
      obtain ⟨h2, h1, h0⟩ := polyM_linVec_coeff μ e a e b u
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ 2 < m) with rfl | rfl | rfl | hm
      · rw [hQdef, h0]; exact hP₀3 u
      · rw [hQdef, h1]; exact hR₀3 u
      · rw [hQdef, h2]; exact hE₀3 u
      · have h1 := vdeg_linVec_le e a
        have h2 := vdeg_linVec_le e b
        rw [hQdef, polyM_coeff_gt μ _ _ u (by omega)]
        exact h0k
    -- the exceptional parameters, one chart at a time
    have hMj := fun (j : S) => hCm ω hint hG1 hG μ Q S j (D₀ ^ 3) X₃ j.2 hD₀3 hD₀3X hκ hQdeg
      hμ3 hQc hzd hQne B hB
    choose Xc T hXc hT hsp using hMj
    -- the linear solutions, one chart at a time
    set E₂ : κ ⊕ κ ⊕ κ → k := Sum.elim E₀ (Sum.elim (bilk μ e b + bilk μ a e) (bilk μ a b))
      with hE₂
    have hE2 : E₂ ≠ 0 := by
      intro h
      apply hE0
      funext u
      exact congrFun h (Sum.inl u)
    have hκ₂ : (Fintype.card (κ ⊕ κ ⊕ κ) : ℝ) ≤ 3 * (Fintype.card (ι ⊕ ι) + 1) ^ 2 := by
      simp only [Fintype.card_sum]
      push_cast
      have h0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      nlinarith
    have hμ₂3 : ∀ x y w, IsIntegral ℤ (((D₀ ^ 3 : ℤ) : k) * linProd μ x y w) ∧
        ∀ σ : k →+* ℂ, ‖σ (((D₀ ^ 3 : ℤ) : k) * linProd μ x y w)‖ ≤ X₃ := by
      intro x y w
      rcases linProd_cases μ x y w with h | ⟨i, j, u, h⟩ <;> rw [h]
      · exact h0k
      · exact hμ3 i j u
    have hE₂3 : ∀ w, IsIntegral ℤ (((D₀ ^ 3 : ℤ) : k) * E₂ w) ∧
        ∀ σ : k →+* ℂ, ‖σ (((D₀ ^ 3 : ℤ) : k) * E₂ w)‖ ≤ X₃ := by
      rintro (u | u | u)
      · exact hE₀3 u
      · exact hR₀3 u
      · exact hP₀3 u
    have hzd₂ : ∀ σ : k →+* ℂ, ∀ c d : ι ⊕ ι → ℂ, (∀ i ∉ S.disjSum S, c i = 0) →
        (∀ i ∉ S.disjSum S, d i = 0) → bil (fun i j u => σ (linProd μ i j u)) c d = 0 →
        c = 0 ∨ d = 0 := by
      intro σ c d hc hd h
      rw [linProd_map σ μ] at h
      exact linProd_noZD _ S (hzd σ) c d hc hd h
    have hF₂j := fun (j : S) => hCf ω hint hG1 hG (linProd μ) E₂ (S.disjSum S) (Sum.inl j)
      (D₀ ^ 3) X₃ (Finset.inl_mem_disjSum.2 j.2) hD₀3 hD₀3X hκ₂ hμ₂3 hE₂3 hzd₂ hE2
    choose F₂ D₂ hD₂1 hF₂c hD₂b hF₂m using hF₂j
    have h4N : 2 * Fintype.card (ι ⊕ ι) * Fintype.card J ≤ 4 * (Fintype.card ι * Fintype.card J) :=
      le_of_eq (by rw [Fintype.card_sum]; ring)
    have hEb₂ : elimBound Cf (2 * Fintype.card (ι ⊕ ι) * Fintype.card J)
        (weilBound (Fintype.card J) G X₃) ≤ elimBound (16 * Cf + Cm)
          (Fintype.card ι * Fintype.card J) (mfW (Fintype.card J) (Fintype.card ι) G X) :=
      mf_bound_arith hCf0 hCm0 h4N hW1
    refine ⟨Finset.univ.biUnion Xc, ?_, ?_⟩
    · -- the count of the exceptions
      have hS : (Fintype.card S : ℝ) ≤ Fintype.card ι := by
        rw [Fintype.card_coe]; exact_mod_cast Finset.card_le_univ S
      have h0 : 0 ≤ mpBound Cm (Fintype.card ι * Fintype.card J)
          (weilBound (Fintype.card J) G X₃) B := by
        unfold mpBound
        have := Real.log_nonneg hW1
        have : 0 ≤ Real.log (2 * (B : ℝ)) := Real.log_nonneg (by linarith)
        have : 0 ≤ 1 + Real.log (weilBound (Fintype.card J) G X₃) + Real.log (2 * (B : ℝ)) := by
          change 0 ≤ 1 + Real.log (mfW (Fintype.card J) (Fintype.card ι) G X) +
            Real.log (2 * (B : ℝ))
          linarith
        positivity
      calc (#(Finset.univ.biUnion Xc) : ℝ) ≤ ((∑ j : S, #(Xc j) : ℕ) : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ = ∑ j : S, (#(Xc j) : ℝ) := by push_cast; rfl
        _ ≤ ∑ _j : S, mpBound Cm (Fintype.card ι * Fintype.card J)
              (weilBound (Fintype.card J) G X₃) B := Finset.sum_le_sum fun j _ => hXc j
        _ = Fintype.card S * mpBound Cm (Fintype.card ι * Fintype.card J)
              (weilBound (Fintype.card J) G X₃) B := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ Fintype.card ι * mpBound (16 * Cf + Cm) (Fintype.card ι * Fintype.card J)
              (mfW (Fintype.card J) (Fintype.card ι) G X) B :=
            mul_le_mul hS (mf_mp_arith hCf0 _ hW1 hB1) h0 (by positivity)
    · -- the alternatives
      intro t ht htX w w' hwS hw'S hww'
      have hQt : bilk μ ((t : k) • e + a) ((t : k) • e + b) ≠ 0 := by
        intro h
        obtain ⟨u, hu⟩ := hQroot σ₀ (σ₀ (t : k))
        rw [eval₂_at_apply, hQdef, polyM_linVec_eval, h, Pi.zero_apply, map_zero] at hu
        exact hu rfl
      have hw0 : w ≠ 0 := by
        intro h
        rw [h, bilk_zero_left] at hww'
        exact hQt hww'.symm
      have hw'0 : w' ≠ 0 := by
        intro h
        rw [h, bilk_zero_right] at hww'
        exact hQt hww'.symm
      obtain ⟨j₀, hj₀S, hwj⟩ := exists_normalize hw0 hwS
      set c : ι → k := (w j₀)⁻¹ • w with hc
      set d : ι → k := w j₀ • w' with hd
      have hcS : ∀ i ∉ S, c i = 0 := fun i hi => by rw [hc, Pi.smul_apply, hwS i hi, smul_zero]
      have hdS : ∀ i ∉ S, d i = 0 := fun i hi => by rw [hd, Pi.smul_apply, hw'S i hi, smul_zero]
      have hcj : c j₀ = 1 := by rw [hc, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hwj]
      have hd0 : d ≠ 0 := smul_ne_zero hwj hw'0
      have hw : w = w j₀ • c := by rw [hc, smul_smul, mul_inv_cancel₀ hwj, one_smul]
      have hw' : w' = (w j₀)⁻¹ • d := by rw [hd, smul_smul, inv_mul_cancel₀ hwj, one_smul]
      have hcd : ∀ u, ∑ i, ∑ j, μ i j u * (c i * d j) = (Q u).eval (t : k) := by
        intro u
        have h := congrFun ((bilk_inv_smul μ hwj w w').trans hww') u
        rw [hQdef, polyM_linVec_eval]
        exact h
      have htX' : t ∉ Xc ⟨j₀, hj₀S⟩ := fun h =>
        htX (Finset.mem_biUnion.2 ⟨⟨j₀, hj₀S⟩, Finset.mem_univ _, h⟩)
      obtain ⟨p, hp, hDct, hDdt, hct, hdt⟩ := hsp ⟨j₀, hj₀S⟩ t ht htX' c d hcS hdS hcj hcd
      obtain ⟨-, -, hcvS, hdvS, -, hid⟩ := hT ⟨j₀, hj₀S⟩ p hp
      rcases factor_cases μ S σ₀ (hzd σ₀) hsym heS haS hbS he0 hea heb hcvS hdvS
          (fun u => hid u) hcj hd0 hDct hDdt hct hdt with
        ⟨j, hjS, x, y, hxj, hxS, hyS, hxy, l, hcl⟩ | ⟨j, hjS, x, y, hxj, hxS, hyS, hxy, l, hdl⟩ |
        ⟨j, hjS, C₁, C₀, D₁, D₀', hC₁j, hC₁S, hC₀S, hD₁S, hD₀S, h1, h2, h3, l, hl0, hcl⟩
      · exact Or.inl ⟨x, h𝒞mem j hjS x y hxS hyS hxj hxy, w j₀ * l,
          hw.trans (by rw [hcl, smul_smul])⟩
      · exact Or.inr (Or.inl ⟨x, h𝒞mem j hjS x y hxS hyS hxj hxy, (w j₀)⁻¹ * l,
          hw'.trans (by rw [hdl, smul_smul])⟩)
      · right; right
        have hsupp₁ : ∀ x ∉ S.disjSum S, Sum.elim C₁ C₀ x = 0 := by
          rintro (i | i) hi
          · exact hC₁S i fun h => hi (Finset.inl_mem_disjSum.2 h)
          · exact hC₀S i fun h => hi (Finset.inr_mem_disjSum.2 h)
        have hsupp₂ : ∀ x ∉ S.disjSum S, Sum.elim D₁ D₀' x = 0 := by
          rintro (i | i) hi
          · exact hD₁S i fun h => hi (Finset.inl_mem_disjSum.2 h)
          · exact hD₀S i fun h => hi (Finset.inr_mem_disjSum.2 h)
        have hprod : bilk (linProd μ) (Sum.elim C₁ C₀) (Sum.elim D₁ D₀') = E₂ := by
          rw [bilk_linProd, h1, h2, h3]
        have hco := (hF₂m ⟨j, hjS⟩ (Sum.elim C₁ C₀) (Sum.elim D₁ D₀') hsupp₁ hsupp₂ hC₁j
          hprod).2
        refine ⟨C₁, h𝒞mem j hjS C₁ D₁ hC₁S hD₁S hC₁j h1, C₀, D₁, D₀', w j₀ * l,
          mul_ne_zero hwj hl0, hw.trans (by rw [hcl, smul_smul]), h1, h2, h3, hC₀S,
          D₂ ⟨j, hjS⟩, hD₂1 _, (hD₂b _).trans hEb₂, fun i => ⟨(hco (Sum.inr i)).1.1,
            fun σ => ((hco (Sum.inr i)).1.2 σ).trans hEb₂⟩⟩

/-! ### The model: evaluation and transfer -/

section ModelFacts

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → K} {h h' B₂ : ℝ}

/-- `M(x, y) = π(x ⊗ y)` is the bilinear map with coefficients `μ_{ij} = π(e_{(i, j)})`. -/
theorem proj_tens_eq_bilk (c₂ : QuotCoords (relProd k α h) B₂) (x y : ι → k) :
    c₂.π (tens x y) = bilk (fun i j u => c₂.π (Pi.single (i, j) 1) u) x y := by
  conv_lhs => rw [eq_sum_single (tens x y)]
  rw [map_sum]
  funext u
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bilk, tens,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq ι] in
theorem linEval_single (α : ι → K) [DecidableEq ι] (i : ι) :
    linEval (k := k) α (Pi.single i 1) = α i := by
  rw [linEval_apply]
  simp [Pi.single_apply]

theorem prodEval_single (α : ι → K) (i j : ι) :
    prodEval (k := k) α (Pi.single (i, j) 1) = α i * α j := by
  rw [prodEval_apply]
  simp [Pi.single_apply]

/-- **`M` is symmetric** (Section 19.3: "Symmetry follows from exchange of factors"). -/
theorem proj_single_symm (c₂ : QuotCoords (relProd k α h) B₂) (hh : 0 ≤ h) (i j : ι) :
    c₂.π (Pi.single (i, j) 1) = c₂.π (Pi.single (j, i) 1) := by
  rw [← sub_eq_zero, ← map_sub]
  have h1 : (1 : ℝ) ≤ Real.exp h := Real.one_le_exp hh
  refine proj_eq_zero_of_prodEval c₂ rfl ?_ one_ne_zero (fun p => ?_) (fun p σ => ?_)
  · rw [map_sub, prodEval_single, prodEval_single, mul_comm, sub_self]
  · rw [one_mul, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp only [sub_zero, zero_sub, sub_self] <;>
      first | exact isIntegral_one | exact isIntegral_one.neg | exact isIntegral_zero
  · rw [one_mul, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp only [sub_zero, zero_sub, sub_self, map_neg, map_one, map_zero, norm_neg,
      norm_one, norm_zero] <;> linarith

/-- The evaluation identity of Section 20.2: if `xu = 1`, `xv + yu = β + α'` and `yv = α'β`
(the evaluated (20.5)), then `y = α' x` or `y = β x`. -/
theorem eval_cases {F : Type*} [Field F] {x y u v α' β : F} (E1 : x * u = 1)
    (E2 : x * v + y * u = β + α') (E3 : y * v = α' * β) : y = α' * x ∨ y = β * x := by
  have key : (y - α' * x) * (y - β * x) = 0 := by
    linear_combination (-y ^ 2) * E1 + (x * y) * E2 + (-x ^ 2) * E3
  rcases mul_eq_zero.1 key with h | h
  · left; linear_combination h
  · right; linear_combination h

variable [CharZero k]

/-- **The transfer of Section 20.2 without `λ`**: if `ev(e) ev(y) = ev(x) ev(a)` and the four
vectors have bounded sizes, the relation `M(e, y) = M(x, a)` holds by §19.3. -/
theorem transfer_cross (c₂ : QuotCoords (relProd k α h) B₂)
    (hstab : relProd k α h = relProd k α h') {e y x a : ι → k}
    (hev : linEval α e * linEval α y = linEval α x * linEval α a) {D₀ Dy Dx : ℕ} {X E : ℝ}
    (hD₀ : 1 ≤ D₀) (hDy : 1 ≤ Dy) (hDx : 1 ≤ Dx) (hDyE : (Dy : ℝ) ≤ E) (hDxE : (Dx : ℝ) ≤ E)
    (he : ∀ i, IsIntegral ℤ ((D₀ : k) * e i) ∧ ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * e i)‖ ≤ X)
    (ha : ∀ i, IsIntegral ℤ ((D₀ : k) * a i) ∧ ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * a i)‖ ≤ X)
    (hy : ∀ i, IsIntegral ℤ ((Dy : k) * y i) ∧ ∀ σ : k →+* ℂ, ‖σ ((Dy : k) * y i)‖ ≤ E)
    (hx : ∀ i, IsIntegral ℤ ((Dx : k) * x i) ∧ ∀ σ : k →+* ℂ, ‖σ ((Dx : k) * x i)‖ ≤ E)
    (hX : 0 ≤ X) (hE : 2 * X * E ^ 2 ≤ Real.exp h') :
    c₂.π (tens e y) = c₂.π (tens x a) := by
  rw [← sub_eq_zero, ← map_sub]
  have hnat : ∀ n : ℕ, IsIntegral ℤ (n : k) := fun n => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := k) (x := (n : ℤ))
  have hN : ((D₀ * Dy * Dx : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  have heq : ∀ p : ι × ι, ((D₀ * Dy * Dx : ℕ) : k) * (tens e y - tens x a) p =
      ((D₀ : k) * e p.1) * ((Dy : k) * y p.2) * (Dx : k) -
        ((Dx : k) * x p.1) * ((D₀ : k) * a p.2) * (Dy : k) := by
    intro p
    simp only [Pi.sub_apply, tens]
    push_cast
    ring
  have hE0 : 0 ≤ E := le_trans (by exact_mod_cast (Nat.zero_le Dy)) hDyE
  refine proj_eq_zero_of_prodEval c₂ hstab ?_ hN (fun p => ?_) (fun p σ => ?_)
  · rw [map_sub, prodEval_tens, prodEval_tens, hev, sub_self]
  · rw [heq p]
    exact (((he _).1.mul (hy _).1).mul (hnat _)).sub (((hx _).1.mul (ha _).1).mul (hnat _))
  · rw [heq p, map_sub]
    refine (norm_sub_le _ _).trans ?_
    have e1 : ‖σ (((D₀ : k) * e p.1) * ((Dy : k) * y p.2) * (Dx : k))‖ =
        ‖σ ((D₀ : k) * e p.1)‖ * ‖σ ((Dy : k) * y p.2)‖ * (Dx : ℝ) := by
      rw [map_mul σ (((D₀ : k) * e p.1) * ((Dy : k) * y p.2)), map_mul σ ((D₀ : k) * e p.1),
        norm_mul, norm_mul, map_natCast, Complex.norm_natCast]
    have e2 : ‖σ (((Dx : k) * x p.1) * ((D₀ : k) * a p.2) * (Dy : k))‖ =
        ‖σ ((Dx : k) * x p.1)‖ * ‖σ ((D₀ : k) * a p.2)‖ * (Dy : ℝ) := by
      rw [map_mul σ (((Dx : k) * x p.1) * ((D₀ : k) * a p.2)), map_mul σ ((Dx : k) * x p.1),
        norm_mul, norm_mul, map_natCast, Complex.norm_natCast]
    rw [e1, e2]
    have t1 : ‖σ ((D₀ : k) * e p.1)‖ * ‖σ ((Dy : k) * y p.2)‖ * (Dx : ℝ) ≤ X * E * E :=
      mul_le_mul (mul_le_mul ((he _).2 σ) ((hy _).2 σ) (norm_nonneg _) hX) hDxE
        (Nat.cast_nonneg _) (by positivity)
    have t2 : ‖σ ((Dx : k) * x p.1)‖ * ‖σ ((D₀ : k) * a p.2)‖ * (Dy : ℝ) ≤ E * X * E :=
      mul_le_mul (mul_le_mul ((hx _).2 σ) ((ha _).2 σ) (norm_nonneg _) hE0) hDyE
        (Nat.cast_nonneg _) (by positivity)
    have : X * E * E + E * X * E = 2 * X * E ^ 2 := by ring
    linarith

/-- **The linear case of Section 20.2 in the model**: from a solution `(C₁, C₀, D₁, D₀)` of (20.5)
written coefficientwise and `w = λ (t C₁ + C₀)`, evaluation gives `ev(C₀) = ev(a) ev(C₁)` or
`ev(b) ev(C₁)`, the transfer gives `M(e, C₀) = M(C₁, a)` (or `b`), and (20.3) follows with
`v = t e + a` (or `t e + b`): `ev(w) = λ ev(C₁) ev(v)` and `M(e, w) = λ M(C₁, v)`. -/
theorem model_third (c₂ : QuotCoords (relProd k α h) B₂) (hh : 0 ≤ h)
    (hstab : relProd k α h = relProd k α h') {e a b C₁ C₀ D₁ D₀ w : ι → k} {l t : k}
    (hev : linEval α e = 1) (hw : w = l • (t • C₁ + C₀))
    (h1 : c₂.π (tens C₁ D₁) = c₂.π (tens e e))
    (h2 : c₂.π (tens C₁ D₀) + c₂.π (tens C₀ D₁) = c₂.π (tens e b) + c₂.π (tens a e))
    (h3 : c₂.π (tens C₀ D₀) = c₂.π (tens a b)) {Ne N₁ N₀ : ℕ} {X E : ℝ}
    (hNe : 1 ≤ Ne) (hN₁ : 1 ≤ N₁) (hN₀ : 1 ≤ N₀) (hN₁E : (N₁ : ℝ) ≤ E) (hN₀E : (N₀ : ℝ) ≤ E)
    (he : ∀ i, IsIntegral ℤ ((Ne : k) * e i) ∧ ∀ σ : k →+* ℂ, ‖σ ((Ne : k) * e i)‖ ≤ X)
    (ha : ∀ i, IsIntegral ℤ ((Ne : k) * a i) ∧ ∀ σ : k →+* ℂ, ‖σ ((Ne : k) * a i)‖ ≤ X)
    (hb : ∀ i, IsIntegral ℤ ((Ne : k) * b i) ∧ ∀ σ : k →+* ℂ, ‖σ ((Ne : k) * b i)‖ ≤ X)
    (hC₁ : ∀ i, IsIntegral ℤ ((N₁ : k) * C₁ i) ∧ ∀ σ : k →+* ℂ, ‖σ ((N₁ : k) * C₁ i)‖ ≤ E)
    (hC₀ : ∀ i, IsIntegral ℤ ((N₀ : k) * C₀ i) ∧ ∀ σ : k →+* ℂ, ‖σ ((N₀ : k) * C₀ i)‖ ≤ E)
    (hX : 0 ≤ X) (hE : 2 * X * E ^ 2 ≤ Real.exp h') :
    ∃ v : ι → k, (v = t • e + a ∨ v = t • e + b) ∧
      linEval α w = l • (linEval α C₁ * linEval α v) ∧ c₂.π (tens e w) = l • c₂.π (tens C₁ v) := by
  have hP : ∀ x y : ι → k, prodEval α (c₂.π (tens x y)) = linEval α x * linEval α y :=
    prodEval_proj_tens c₂
  have E1 : linEval α C₁ * linEval α D₁ = 1 := by
    have := congrArg (prodEval α) h1
    rw [hP, hP, hev, one_mul] at this
    exact this
  have E2 : linEval α C₁ * linEval α D₀ + linEval α C₀ * linEval α D₁ =
      linEval α b + linEval α a := by
    have := congrArg (prodEval α) h2
    rw [map_add, map_add, hP, hP, hP, hP, hev, one_mul, mul_one] at this
    exact this
  have E3 : linEval α C₀ * linEval α D₀ = linEval α a * linEval α b := by
    have := congrArg (prodEval α) h3
    rw [hP, hP] at this
    exact this
  have hsymM : c₂.π (tens e C₁) = c₂.π (tens C₁ e) := by
    rw [proj_tens_eq_bilk, proj_tens_eq_bilk]
    exact bilk_comm (fun i j u => congrFun (proj_single_symm c₂ hh i j) u) e C₁
  have key : ∀ {v₀ : ι → k}, linEval α C₀ = linEval α v₀ * linEval α C₁ →
      (∀ i, IsIntegral ℤ ((Ne : k) * v₀ i) ∧ ∀ σ : k →+* ℂ, ‖σ ((Ne : k) * v₀ i)‖ ≤ X) →
      linEval α w = l • (linEval α C₁ * linEval α (t • e + v₀)) ∧
        c₂.π (tens e w) = l • c₂.π (tens C₁ (t • e + v₀)) := by
    intro v₀ hy hv₀
    have htr : c₂.π (tens e C₀) = c₂.π (tens C₁ v₀) :=
      transfer_cross c₂ hstab (by rw [hev, one_mul, hy, mul_comm]) hNe hN₀ hN₁ hN₀E hN₁E he hv₀
        hC₀ hC₁ hX hE
    constructor
    · rw [hw, map_smul, map_add, map_smul, hy, map_add, map_smul, hev]
      congr 1
      rw [Algebra.smul_def, Algebra.smul_def, mul_one]
      ring
    · rw [hw, tens_smul_right, map_smul, tens_add_right, tens_smul_right, map_add, map_smul, hsymM,
        htr, tens_add_right, tens_smul_right, map_add, map_smul]
  rcases eval_cases E1 E2 E3 with hy | hy
  · exact ⟨t • e + a, Or.inl rfl, key hy ha⟩
  · exact ⟨t • e + b, Or.inr rfl, key hy hb⟩

end ModelFacts

/-- **Lemma 20.1 (Factors of a moving product), in the model of Section 19.3.** Let `E`, `F` be the
coordinates modulo the short relations (`c₁`, `c₂`), `M(x, y) = π(x ⊗ y)`, `e` the class of the
entry `1` of the list, and assume the span of the relations among products is stable from `h` to
`h'` (§19.3) and `M` has no zero divisors through every embedding (Lemma 19.1). Then there is one
finite set `𝒞` of normalized factors of `M(e, e)`, with `ev(C) ≠ 0`, of size at most
`|ι| exp(C (N + 1)²)` (`N = |ι| d`), independent of `a`, `b`, such that for all `a`, `b ∈ E` with
`e, a` and `e, b` independent and every `B ≥ 1`, except at most `|ι| mpBound C N W B` integers
`|t| ≤ B`, every factorization `M(w, w′) = Q(t)` in `E` satisfies one of the following.
* One of `w, w′` is projectively in `𝒞`.
* For some `C ∈ 𝒞`, `λ ∈ k^×`, and `v = te + a` or `te + b`,
  `ev(w) = λ ev(C) ev(v)`, `M(e, w) = λ M(C, v)`. (20.3)
The hypothesis `2 X elimBound² ≤ e^{h'}` is the manuscript's "`< Gh`": the relation transferred
has log size at most that. No bound on `w` is needed, since `λ` is not transferred. -/
theorem exists_moving_factors_model (hE : EliminationEstimate) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {k : Type} [Field k] [NumberField k] {J : Type} [Fintype J] [DecidableEq J]
    (ω : Basis J ℚ k), (∀ j, IsIntegral ℤ (ω j)) → ∀ {G : ℝ}, 1 ≤ G →
    (∀ j (σ : k →+* ℂ), ‖σ (ω j)‖ ≤ G) →
    ∀ {K : Type} [Field K] [Algebra k K] {ι : Type} [Fintype ι] [DecidableEq ι] (α : ι → K)
    {h h' B₁ B₂ : ℝ} (c₁ : QuotCoords (relLin k α h) B₁) (c₂ : QuotCoords (relProd k α h) B₂)
    (i₁ : ι) (e : ι → k) (X : ℝ), relProd k α h = relProd k α h' → 0 ≤ h → α i₁ = 1 →
    e = c₁.π (Pi.single i₁ 1) → B₁ * B₂ ≤ X →
    (∀ (σ : k →+* ℂ) (c c' : ι → ℂ), (∀ i ∉ c₁.S, c i = 0) → (∀ i ∉ c₁.S, c' i = 0) →
      (∀ u, ∑ i, ∑ j, c i * c' j * σ (c₂.π (Pi.single (i, j) 1) u) = 0) → c = 0 ∨ c' = 0) →
    2 * X * elimBound C (Fintype.card ι * Fintype.card J)
      (mfW (Fintype.card J) (Fintype.card ι) G X) ^ 2 ≤ Real.exp h' →
    ∃ 𝒞 : Finset (ι → k),
      (#𝒞 : ℝ) ≤ Fintype.card ι * elimCount C (Fintype.card ι * Fintype.card J) ∧
      (∀ x ∈ 𝒞, (∀ i ∉ c₁.S, x i = 0) ∧ (∃ j ∈ c₁.S, x j = 1) ∧ linEval α x ≠ 0 ∧
        (∃ y : ι → k, c₂.π (tens x y) = c₂.π (tens e e)) ∧
        VecSize x (elimBound C (Fintype.card ι * Fintype.card J)
          (mfW (Fintype.card J) (Fintype.card ι) G X))) ∧
      ∀ a b : ι → k,
      (∀ i, IsIntegral ℤ (((c₁.D * c₂.D : ℕ) : k) * a i) ∧
        ∀ σ : k →+* ℂ, ‖σ (((c₁.D * c₂.D : ℕ) : k) * a i)‖ ≤ X) →
      (∀ i, IsIntegral ℤ (((c₁.D * c₂.D : ℕ) : k) * b i) ∧
        ∀ σ : k →+* ℂ, ‖σ (((c₁.D * c₂.D : ℕ) : k) * b i)‖ ≤ X) →
      (∀ i ∉ c₁.S, a i = 0) → (∀ i ∉ c₁.S, b i = 0) → (∀ r : k, r • e + a ≠ 0) →
      (∀ r : k, r • e + b ≠ 0) → ∀ B : ℕ, 1 ≤ B → ∃ Xc : Finset ℤ,
        (#Xc : ℝ) ≤ Fintype.card ι * mpBound C (Fintype.card ι * Fintype.card J)
          (mfW (Fintype.card J) (Fintype.card ι) G X) B ∧
        ∀ t : ℤ, |t| ≤ B → t ∉ Xc → ∀ w w' : ι → k, (∀ i ∉ c₁.S, w i = 0) →
          (∀ i ∉ c₁.S, w' i = 0) →
          c₂.π (tens w w') = c₂.π (tens ((t : k) • e + a) ((t : k) • e + b)) →
          (∃ x ∈ 𝒞, ∃ l : k, w = l • x) ∨ (∃ x ∈ 𝒞, ∃ l : k, w' = l • x) ∨
          (∃ x ∈ 𝒞, ∃ l : k, l ≠ 0 ∧ ∃ v : ι → k,
            (v = (t : k) • e + a ∨ v = (t : k) • e + b) ∧
            linEval α w = l • (linEval α x * linEval α v) ∧
            c₂.π (tens e w) = l • c₂.π (tens x v)) := by
  obtain ⟨C, hC0, hC⟩ := exists_moving_factors hE
  refine ⟨C, hC0, ?_⟩
  intro k _ _ J _ _ ω hint G hG1 hG K _ _ ι _ _ α h h' B₁ B₂ c₁ c₂ i₁ e X hstab hh hα he hBX
    hzd₀ hh'
  obtain ⟨μ, hμdef⟩ : ∃ μ : ι → ι → ι × ι → k, μ = fun i j u => c₂.π (Pi.single (i, j) 1) u :=
    ⟨_, rfl⟩
  have hM : ∀ x y : ι → k, c₂.π (tens x y) = bilk μ x y := fun x y => by
    rw [hμdef]; exact proj_tens_eq_bilk c₂ x y
  have hsym : ∀ i j u, μ i j u = μ j i u := fun i j u => by
    rw [hμdef]; exact congrFun (proj_single_symm c₂ hh i j) u
  have hzd : ∀ σ : k →+* ℂ, ∀ c d : ι → ℂ, (∀ i ∉ c₁.S, c i = 0) → (∀ i ∉ c₁.S, d i = 0) →
      bil (fun i j u => σ (μ i j u)) c d = 0 → c = 0 ∨ d = 0 := by
    intro σ c d hc hd hb
    refine hzd₀ σ c d hc hd fun u => ?_
    have := congrFun hb u
    simp only [bil, hμdef, Pi.zero_apply] at this
    refine Eq.trans ?_ this
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  -- the clearing integer and the bounds
  have hB₁ : (1 : ℝ) ≤ B₁ := le_trans (by exact_mod_cast c₁.one_le) c₁.D_le
  have hB₂ : (1 : ℝ) ≤ B₂ := le_trans (by exact_mod_cast c₂.one_le) c₂.D_le
  have hX1 : 1 ≤ X := by nlinarith
  have hX0 : 0 ≤ X := by linarith
  have hnat : ∀ n : ℕ, IsIntegral ℤ (n : k) := fun n => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := k) (x := (n : ℤ))
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℕ, D₀ = c₁.D * c₂.D := ⟨_, rfl⟩
  have hD₀1 : 1 ≤ D₀ := by
    rw [hD₀]; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := c₁.one_le; omega)
      (by have := c₂.one_le; omega))
  have hD₀X : (|((D₀ : ℤ) : ℝ)| : ℝ) ≤ X := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), hD₀]
    push_cast
    exact le_trans (mul_le_mul c₁.D_le c₂.D_le (Nat.cast_nonneg _) (by linarith)) hBX
  have hμb : ∀ i j u, IsIntegral ℤ (((D₀ : ℤ) : k) * μ i j u) ∧
      ∀ σ : k →+* ℂ, ‖σ (((D₀ : ℤ) : k) * μ i j u)‖ ≤ X := by
    intro i j u
    have heq : ((D₀ : ℤ) : k) * μ i j u =
        (c₁.D : k) * ((c₂.D : k) * c₂.π (Pi.single (i, j) 1) u) := by
      rw [Int.cast_natCast, hD₀, hμdef]; push_cast; ring
    rw [heq]
    refine ⟨(hnat _).mul (c₂.int (i, j) u), fun σ => ?_⟩
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    calc (c₁.D : ℝ) * ‖σ ((c₂.D : k) * c₂.π (Pi.single (i, j) 1) u)‖ ≤ B₁ * B₂ :=
          mul_le_mul c₁.D_le (c₂.bound (i, j) u σ) (norm_nonneg _) (by linarith)
      _ ≤ X := hBX
  have heb : ∀ i, IsIntegral ℤ (((D₀ : ℤ) : k) * e i) ∧
      ∀ σ : k →+* ℂ, ‖σ (((D₀ : ℤ) : k) * e i)‖ ≤ X := by
    intro i
    have heq : ((D₀ : ℤ) : k) * e i = (c₂.D : k) * ((c₁.D : k) * c₁.π (Pi.single i₁ 1) i) := by
      rw [Int.cast_natCast, hD₀, he]; push_cast; ring
    rw [heq]
    refine ⟨(hnat _).mul (c₁.int i₁ i), fun σ => ?_⟩
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    calc (c₂.D : ℝ) * ‖σ ((c₁.D : k) * c₁.π (Pi.single i₁ 1) i)‖ ≤ B₂ * B₁ :=
          mul_le_mul c₂.D_le (c₁.bound i₁ i σ) (norm_nonneg _) (by linarith)
      _ ≤ X := by rw [mul_comm]; exact hBX
  have heS : ∀ i ∉ c₁.S, e i = 0 := fun i hi => by rw [he]; exact c₁.supp _ i hi
  have hev : linEval α e = 1 := by rw [he, linEval_proj, linEval_single, hα]
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hev
    exact zero_ne_one hev
  have hκ : (Fintype.card (ι × ι) : ℝ) ≤ (Fintype.card ι + 1) ^ 2 := by
    rw [Fintype.card_prod]; push_cast; nlinarith
  have hD₀0 : ((D₀ : ℤ)) ≠ 0 := by exact_mod_cast (by omega : D₀ ≠ 0)
  obtain ⟨𝒞, h𝒞c, h𝒞p, hmain⟩ := hC ω hint hG1 hG μ c₁.S e (D₀ : ℤ) X hD₀0 hD₀X hκ hsym hμb heb
    heS he0 hzd
  refine ⟨𝒞, h𝒞c, fun x hx => ?_, ?_⟩
  · obtain ⟨hxj, hxS, ⟨y, hxy⟩, hxsize⟩ := h𝒞p x hx
    have hxy' : c₂.π (tens x y) = c₂.π (tens e e) := by rw [hM, hM]; exact hxy
    refine ⟨hxS, hxj, fun h0 => ?_, ⟨y, hxy'⟩, hxsize⟩
    have := congrArg (prodEval α) hxy'
    rw [prodEval_proj_tens, prodEval_proj_tens, h0, zero_mul, hev, one_mul] at this
    exact zero_ne_one this
  · intro a b ha hb haS hbS hea heb' B hB
    have hD₀k : ((D₀ : ℤ) : k) = ((c₁.D * c₂.D : ℕ) : k) := by rw [Int.cast_natCast, hD₀]
    have ha' : ∀ i, IsIntegral ℤ (((D₀ : ℤ) : k) * a i) ∧
        ∀ σ : k →+* ℂ, ‖σ (((D₀ : ℤ) : k) * a i)‖ ≤ X := by
      rw [hD₀k]; exact ha
    have hb' : ∀ i, IsIntegral ℤ (((D₀ : ℤ) : k) * b i) ∧
        ∀ σ : k →+* ℂ, ‖σ (((D₀ : ℤ) : k) * b i)‖ ≤ X := by
      rw [hD₀k]; exact hb
    obtain ⟨Xc, hXc, halt⟩ := hmain a b ha' hb' haS hbS hea heb' B hB
    refine ⟨Xc, hXc, ?_⟩
    intro t ht htX w w' hwS hw'S hww'
    rcases halt t ht htX w w' hwS hw'S (by rw [← hM, ← hM]; exact hww') with h1 | h1 |
      ⟨C₁, hC₁, C₀, D₁, D₀', l, hl0, hw, h1, h2, h3, -, hC₀size⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · right; right
      obtain ⟨-, -, -, hC₁size⟩ := h𝒞p C₁ hC₁
      obtain ⟨N₁, hN₁, hN₁E, hC₁b⟩ := hC₁size
      obtain ⟨N₀, hN₀, hN₀E, hC₀b⟩ := hC₀size
      have hcast : ((D₀ : ℤ) : k) = (D₀ : k) := Int.cast_natCast D₀
      have he'' : ∀ i, IsIntegral ℤ ((D₀ : k) * e i) ∧
          ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * e i)‖ ≤ X := by rw [← hcast]; exact heb
      have ha'' : ∀ i, IsIntegral ℤ ((D₀ : k) * a i) ∧
          ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * a i)‖ ≤ X := by rw [← hcast]; exact ha'
      have hb'' : ∀ i, IsIntegral ℤ ((D₀ : k) * b i) ∧
          ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * b i)‖ ≤ X := by rw [← hcast]; exact hb'
      obtain ⟨v, hv, hevw, hMw⟩ := model_third c₂ hh hstab hev hw
        (by rw [hM, hM]; exact h1) (by simp only [hM]; exact h2) (by rw [hM, hM]; exact h3)
        hD₀1 hN₁ hN₀ hN₁E hN₀E he'' ha'' hb'' (fun i => hC₁b i) (fun i => hC₀b i) hX0 hh'
      exact ⟨C₁, hC₁, l, hl0, v, hv, hevw, hMw⟩

end ArithmeticRigidity.AssertionB
