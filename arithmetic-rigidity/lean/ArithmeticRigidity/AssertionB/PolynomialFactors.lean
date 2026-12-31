/-
Section 20.2 of Price's manuscript (Hexagon 2612.03581v1): the polynomial factors of the moving
product.

"The vector polynomial `Q(T) = M(Te + a, Te + b)` (20.1) never vanishes at a complex `T`, by
§19.3."

"20.2. Polynomial factors. Choose polynomial representatives `f(T)`, `g(T)` in the two projective
classes of such a rational-function solution, primitive over `k[T]`, by removing the common
polynomial divisor of each tuple. Each vector is nonzero at every finite complex argument. Since
`M` has no zero divisors, `M(f, g)` too is primitive, and by the leading term its degree is
`deg f + deg g`. The primitive vector `Q` has degree two. Proportional primitive tuples over
`k[T]` differ by a scalar in `k^×`. Rescale `g` to get
                  `M(f(T), g(T)) = Q(T),   deg f + deg g = 2.`                  (20.5)
The leading projective factors belong to `C`. [...] Thus a constant factor gives the first
alternative of the lemma.
   Otherwise both factors are linear. [...] To see this directly consider (20.5) as equations on
all their coefficients, including the one normalization. The complex solution set is finite."

Here "primitive" is used in the form "root-free": a vector of polynomials over `k` is root-free
through an embedding `σ` if its coordinates have no common complex zero. A vector with gcd `1` is
root-free (Bezout), and a root-free vector has a unit gcd (a common factor of positive degree has
a complex root). The polynomial vectors come from `exists_moving_specializations`
(`MovingProduct.lean`) as `M(c̃, d̃) = 𝔄_c 𝔄_d Q`; removing the gcds gives `f`, `g` with
`M(f, g)` root-free (no zero divisors through `σ`), and two root-free vectors that differ by a
factor in `k[T]` differ by a constant, which gives (20.5). The degree count uses the vectors of
leading coefficients, whose product is the leading vector of `M(f, g)` because `M` has no zero
divisors. The finiteness of the linear solutions is proved without the values `T = 0, 1, 2`: the
product of two linear vectors, as a bilinear map in their coefficients, has no zero divisors when
`M` has none, so its normalized fibers are finite by §19.4 (`finite_supported_fiber`).

* `polyM`, `polyM_eval₂`, `polyM_mul`: the moving product of vectors of polynomials.
* `RootFree`, `rootFree_of_gcd_eq_one`, `isUnit_gcd_of_rootFree`, `exists_primitive`,
  `rootFree_polyM`, `exists_const_of_rootFree`: primitive representatives and the constant of
  (20.5).
* `bilk`, `vdeg`, `vtop`, `polyM_coeff_vdeg`, `linVec`, `polyM_linVec_coeff`: degrees and leading
  vectors.
* `polynomial_factors`: **Section 20.2**: a polynomial solution of (20.4) has primitive factors `f`,
  `g` with `M(f, g) = Q`, and either one of them is constant, with leading vectors that factor
  `M(e, e)`, or both are linear, `C₁ T + C₀` and `D₁ T + D₀`, and (20.5) holds coefficientwise.
* `rootFree_Q`: (20.1) vanishes at no complex `T` when `e, a` and `e, b` are independent pairs.
* `linProd`, `bilk_linProd`, `linProd_noZD`: the product of two linear vectors as a bilinear map,
  and its absence of zero divisors.
-/
import ArithmeticRigidity.AssertionB.MovingProduct

open Finset Polynomial

namespace ArithmeticRigidity.AssertionB

section PolyVec

variable {k : Type*} [Field k] {ι κ : Type*} [Fintype ι]

/-- The moving product of two vectors of polynomials. -/
noncomputable def polyM (μ : ι → ι → κ → k) (f g : ι → k[X]) (u : κ) : k[X] :=
  ∑ i, ∑ j, C (μ i j u) * (f i * g j)

theorem polyM_eval₂ (μ : ι → ι → κ → k) (f g : ι → k[X]) (σ : k →+* ℂ) (z : ℂ) (u : κ) :
    (polyM μ f g u).eval₂ σ z = bil (fun i j u => σ (μ i j u)) (fun i => (f i).eval₂ σ z)
      (fun j => (g j).eval₂ σ z) u := by
  simp only [polyM, bil, eval₂_finsetSum, eval₂_mul, eval₂_C]

theorem polyM_eval (μ : ι → ι → κ → k) (f g : ι → k[X]) (t : k) (u : κ) :
    (polyM μ f g u).eval t = ∑ i, ∑ j, μ i j u * ((f i).eval t * (g j).eval t) := by
  simp only [polyM, eval_finsetSum, eval_mul, eval_C]

theorem polyM_mul (μ : ι → ι → κ → k) (f g : ι → k[X]) (P R : k[X]) (u : κ) :
    polyM μ (fun i => P * f i) (fun j => R * g j) u = P * R * polyM μ f g u := by
  simp only [polyM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable [DecidableEq k]

/-- A vector of polynomials with no common complex zero through `σ`. -/
def RootFree {ν : Type*} (σ : k →+* ℂ) (f : ν → k[X]) : Prop :=
  ∀ z : ℂ, ∃ i, (f i).eval₂ σ z ≠ 0

theorem rootFree_of_gcd_eq_one {ν : Type*} [Fintype ν] [DecidableEq ν] {f : ν → k[X]}
    (hf : univ.gcd f = 1) (σ : k →+* ℂ) : RootFree σ f := by
  intro z
  obtain ⟨g, hg⟩ := Finset.gcd_eq_sum_mul univ f
  by_contra h
  push Not at h
  have := congrArg (fun p => p.eval₂ σ z) hg
  simp only [hf, eval₂_one, eval₂_finsetSum, eval₂_mul, h, zero_mul, Finset.sum_const_zero] at this
  exact one_ne_zero this

theorem isUnit_gcd_of_rootFree {ν : Type*} [Fintype ν] [DecidableEq ν] {f : ν → k[X]}
    (σ : k →+* ℂ) (hf : RootFree σ f) : IsUnit (univ.gcd f) := by
  set G := univ.gcd f with hG
  have hG0 : G ≠ 0 := by
    intro h0
    rw [hG, Finset.gcd_eq_zero_iff] at h0
    obtain ⟨i, hi⟩ := hf 0
    exact hi (by rw [h0 i (mem_univ _)]; simp)
  by_contra hu
  have hdeg : 0 < (G.map σ).degree := by
    rw [degree_map_eq_of_injective σ.injective]
    rw [Polynomial.isUnit_iff_degree_eq_zero] at hu
    exact lt_of_le_of_ne (zero_le_degree_iff.2 hG0) (Ne.symm hu)
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg
  obtain ⟨i, hi⟩ := hf z
  apply hi
  obtain ⟨q, hq⟩ := Finset.gcd_dvd (mem_univ i) (f := f)
  rw [hq, eval₂_mul]
  have : G.eval₂ σ z = 0 := by rw [eval₂_eq_eval_map]; exact hz
  rw [this, zero_mul]

theorem exists_primitive [DecidableEq ι] [Nonempty ι] (c : ι → k[X]) :
    ∃ (P : k[X]) (f : ι → k[X]), (∀ i, c i = P * f i) ∧ univ.gcd f = 1 ∧ (c ≠ 0 → P ≠ 0) := by
  obtain ⟨f, hf, h1⟩ := Finset.extract_gcd c univ_nonempty
  refine ⟨univ.gcd c, f, fun i => hf i (mem_univ i), h1, fun hc h0 => hc ?_⟩
  funext i
  rw [hf i (mem_univ i), h0, zero_mul]
  rfl

omit [DecidableEq k] in
theorem rootFree_polyM (μ : ι → ι → κ → k) (S : Finset ι) (σ : k →+* ℂ)
    (hzd : ∀ c d : ι → ℂ, (∀ i ∉ S, c i = 0) → (∀ i ∉ S, d i = 0) →
      bil (fun i j u => σ (μ i j u)) c d = 0 → c = 0 ∨ d = 0)
    {f g : ι → k[X]} (hfS : ∀ i ∉ S, f i = 0) (hgS : ∀ i ∉ S, g i = 0) (hf : RootFree σ f)
    (hg : RootFree σ g) : RootFree σ (polyM μ f g) := by
  intro z
  by_contra h
  push Not at h
  have hb : bil (fun i j u => σ (μ i j u)) (fun i => (f i).eval₂ σ z)
      (fun j => (g j).eval₂ σ z) = 0 := by
    funext u
    rw [← polyM_eval₂]
    exact h u
  rcases hzd _ _ (fun i hi => by simp [hfS i hi]) (fun i hi => by simp [hgS i hi]) hb with h1 | h1
  · obtain ⟨i, hi⟩ := hf z
    exact hi (congrFun h1 i)
  · obtain ⟨i, hi⟩ := hg z
    exact hi (congrFun h1 i)

theorem exists_const_of_rootFree {ν : Type*} [Fintype ν] [DecidableEq ν] (σ : k →+* ℂ)
    {R A : k[X]} (hR : R ≠ 0) {Mv Qv : ν → k[X]} (hM : RootFree σ Mv) (hQ : RootFree σ Qv)
    (h : ∀ u, R * Mv u = A * Qv u) : ∃ c : k, c ≠ 0 ∧ ∀ u, Mv u = C c * Qv u := by
  have hgM := isUnit_gcd_of_rootFree σ hM
  have hgQ := isUnit_gcd_of_rootFree σ hQ
  have h1 : A ∣ R := by
    have h2 : A ∣ univ.gcd (fun u => R * Mv u) :=
      Finset.dvd_gcd_iff.2 fun u _ => ⟨Qv u, h u⟩
    have h3 := (Finset.gcd_mul_left' univ Mv R).dvd
    exact (hgM.dvd_mul_right).1 (h2.trans h3)
  have h4 : R ∣ A := by
    have h2 : R ∣ univ.gcd (fun u => A * Qv u) :=
      Finset.dvd_gcd_iff.2 fun u _ => ⟨Mv u, (h u).symm⟩
    have h3 := (Finset.gcd_mul_left' univ Qv A).dvd
    exact (hgQ.dvd_mul_right).1 (h2.trans h3)
  obtain ⟨v, hv⟩ := associated_of_dvd_dvd h4 h1
  obtain ⟨c, hc, hcv⟩ := Polynomial.isUnit_iff.1 v.isUnit
  refine ⟨c, hc.ne_zero, fun u => ?_⟩
  have := h u
  rw [← hv, ← hcv] at this
  exact mul_left_cancel₀ hR (by rw [this]; ring)

end PolyVec


section Degrees

variable {k : Type*} [Field k] {ι κ : Type*} [Fintype ι]

/-- The moving product of two vectors over `k`. -/
def bilk (μ : ι → ι → κ → k) (x y : ι → k) : κ → k :=
  fun u => ∑ i, ∑ j, μ i j u * (x i * y j)

theorem map_bilk (μ : ι → ι → κ → k) (σ : k →+* ℂ) (x y : ι → k) (u : κ) :
    σ (bilk μ x y u) = bil (fun i j u => σ (μ i j u)) (fun i => σ (x i)) (fun j => σ (y j)) u := by
  simp only [bilk, bil, map_sum, map_mul]

/-- No zero divisors over `k`, from no zero divisors through one embedding. -/
theorem bilk_eq_zero (μ : ι → ι → κ → k) (S : Finset ι) (σ : k →+* ℂ)
    (hzd : ∀ c d : ι → ℂ, (∀ i ∉ S, c i = 0) → (∀ i ∉ S, d i = 0) →
      bil (fun i j u => σ (μ i j u)) c d = 0 → c = 0 ∨ d = 0)
    {x y : ι → k} (hx : ∀ i ∉ S, x i = 0) (hy : ∀ i ∉ S, y i = 0) (h : bilk μ x y = 0) :
    x = 0 ∨ y = 0 := by
  have hb : bil (fun i j u => σ (μ i j u)) (fun i => σ (x i)) (fun j => σ (y j)) = 0 := by
    funext u
    rw [← map_bilk, h, Pi.zero_apply, map_zero, Pi.zero_apply]
  rcases hzd _ _ (fun i hi => by simp [hx i hi]) (fun i hi => by simp [hy i hi]) hb with h1 | h1
  · left
    funext i
    exact (map_eq_zero_iff σ σ.injective).1 (congrFun h1 i)
  · right
    funext i
    exact (map_eq_zero_iff σ σ.injective).1 (congrFun h1 i)

/-- The degree of a vector of polynomials. -/
noncomputable def vdeg (f : ι → k[X]) : ℕ := univ.sup fun i => (f i).natDegree

/-- The coefficients at the degree of a vector of polynomials. -/
noncomputable def vtop (f : ι → k[X]) : ι → k := fun i => (f i).coeff (vdeg f)

theorem natDegree_le_vdeg (f : ι → k[X]) (i : ι) : (f i).natDegree ≤ vdeg f :=
  Finset.le_sup (f := fun i => (f i).natDegree) (mem_univ i)

theorem vtop_ne_zero {f : ι → k[X]} (hf : f ≠ 0) : vtop f ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hf
  have hne : (univ : Finset ι).Nonempty := ⟨i₀, mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup univ hne fun j => (f j).natDegree
  intro h
  have h0 : ∀ j, (f j).coeff (vdeg f) = 0 := fun j => congrFun h j
  by_cases hfi : f i = 0
  · have hv : vdeg f = 0 := by
      rw [vdeg, hi, hfi, natDegree_zero]
    have h1 := natDegree_le_vdeg f i₀
    rw [hv] at h1
    apply hi₀
    rw [eq_C_of_natDegree_le_zero h1, ← hv, h0 i₀, map_zero]
    rfl
  · apply hfi
    have h2 := h0 i
    rw [show vdeg f = (f i).natDegree from hi] at h2
    exact leadingCoeff_eq_zero.1 h2

theorem vtop_supp {S : Finset ι} {f : ι → k[X]} (hf : ∀ i ∉ S, f i = 0) :
    ∀ i ∉ S, vtop f i = 0 := by
  intro i hi
  simp [vtop, hf i hi]

theorem polyM_coeff_vdeg (μ : ι → ι → κ → k) (f g : ι → k[X]) (u : κ) :
    (polyM μ f g u).coeff (vdeg f + vdeg g) = bilk μ (vtop f) (vtop g) u := by
  simp only [polyM, finsetSum_coeff, coeff_C_mul, bilk]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_mul_add_eq_of_natDegree_le (natDegree_le_vdeg f i) (natDegree_le_vdeg g j)]
  rfl

theorem polyM_coeff_gt (μ : ι → ι → κ → k) (f g : ι → k[X]) (u : κ) {n : ℕ}
    (h : vdeg f + vdeg g < n) : (polyM μ f g u).coeff n = 0 := by
  simp only [polyM, finsetSum_coeff, coeff_C_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_eq_zero_of_natDegree_lt, mul_zero]
  exact (natDegree_mul_le.trans (add_le_add (natDegree_le_vdeg f i)
    (natDegree_le_vdeg g j))).trans_lt h

/-- The vector of linear polynomials `T x + y`. -/
noncomputable def linVec (x y : ι → k) : ι → k[X] := fun i => C (x i) * X + C (y i)

theorem vdeg_linVec_le (x y : ι → k) : vdeg (linVec x y) ≤ 1 :=
  Finset.sup_le fun _ _ => natDegree_linear_le

theorem linVec_mul (x y x' y' : k) : (C x * X + C y) * (C x' * X + C y') =
    C (x * x') * X ^ 2 + C (x * y' + y * x') * X + C (y * y') := by
  simp only [map_mul, map_add]
  ring

theorem polyM_linVec_coeff (μ : ι → ι → κ → k) (x y x' y' : ι → k) (u : κ) :
    (polyM μ (linVec x y) (linVec x' y') u).coeff 2 = bilk μ x x' u ∧
    (polyM μ (linVec x y) (linVec x' y') u).coeff 1 = bilk μ x y' u + bilk μ y x' u ∧
    (polyM μ (linVec x y) (linVec x' y') u).coeff 0 = bilk μ y y' u := by
  simp only [polyM, linVec, linVec_mul, finsetSum_coeff, coeff_C_mul, coeff_add, coeff_C,
    coeff_X, bilk]
  refine ⟨?_, ?_, ?_⟩ <;> simp [mul_add, Finset.sum_add_distrib]

end Degrees


section Factors

variable {k : Type*} [Field k] [DecidableEq k] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- **Section 20.2, the polynomial factors.** A polynomial solution
`M(c̃, d̃) = 𝔄_c 𝔄_d Q` of (20.4) with `Q(T) = M(T e + a, T e + b)` vanishing at no complex `T`
gives primitive representatives `f`, `g` of the two projective classes with `M(f, g) = Q`
(20.5), and either `f` or `g` is constant, the constant vector being a factor of `M(e, e)` with
the top vector of the other, or both are linear, `f = C T + C′`, `g = D T + D′`, with
`M(C, D) = M(e, e)`, `M(C, D′) + M(C′, D) = M(e, b) + M(a, e)`, `M(C′, D′) = M(a, b)`. -/
theorem polynomial_factors (μ : ι → ι → κ → k) (S : Finset ι) (σ : k →+* ℂ)
    (hzd : ∀ c d : ι → ℂ, (∀ i ∉ S, c i = 0) → (∀ i ∉ S, d i = 0) →
      bil (fun i j u => σ (μ i j u)) c d = 0 → c = 0 ∨ d = 0)
    {e a b : ι → k} (heS : ∀ i ∉ S, e i = 0) (he : e ≠ 0)
    (hQ : RootFree σ (polyM μ (linVec e a) (linVec e b)))
    {cv dv : ι → k[X]} {Dc Dd : k[X]} (hcv0 : cv ≠ 0) (hdv0 : dv ≠ 0)
    (hcS : ∀ i ∉ S, cv i = 0) (hdS : ∀ i ∉ S, dv i = 0)
    (hid : ∀ u, polyM μ cv dv u = Dc * Dd * polyM μ (linVec e a) (linVec e b) u) :
    ∃ (P R : k[X]) (f g : ι → k[X]), P ≠ 0 ∧ R ≠ 0 ∧ (∀ i, cv i = P * f i) ∧
      (∀ i, dv i = R * g i) ∧ RootFree σ f ∧ RootFree σ g ∧ (∀ i ∉ S, f i = 0) ∧
      (∀ i ∉ S, g i = 0) ∧ (∀ u, polyM μ f g u = polyM μ (linVec e a) (linVec e b) u) ∧
      ((vdeg f = 0 ∧ bilk μ (vtop f) (vtop g) = bilk μ e e) ∨
       (vdeg g = 0 ∧ bilk μ (vtop f) (vtop g) = bilk μ e e) ∨
       (∃ C₁ C₀ D₁ D₀ : ι → k, f = linVec C₁ C₀ ∧ g = linVec D₁ D₀ ∧ C₁ ≠ 0 ∧
          bilk μ C₁ D₁ = bilk μ e e ∧ bilk μ C₁ D₀ + bilk μ C₀ D₁ = bilk μ e b + bilk μ a e ∧
          bilk μ C₀ D₀ = bilk μ a b)) := by
  have : Nonempty ι := by
    obtain ⟨i, -⟩ := Function.ne_iff.1 hcv0
    exact ⟨i⟩
  obtain ⟨P, f, hPf, hf1, hP⟩ := exists_primitive cv
  obtain ⟨R₀, g₀, hRg, hg1, hR⟩ := exists_primitive dv
  have hP0 := hP hcv0
  have hR0 := hR hdv0
  have hfr := rootFree_of_gcd_eq_one hf1 σ
  have hgr := rootFree_of_gcd_eq_one hg1 σ
  have hfS : ∀ i ∉ S, f i = 0 := fun i hi => by
    have := hcS i hi
    rw [hPf i] at this
    exact (mul_eq_zero.1 this).resolve_left hP0
  have hgS : ∀ i ∉ S, g₀ i = 0 := fun i hi => by
    have := hdS i hi
    rw [hRg i] at this
    exact (mul_eq_zero.1 this).resolve_left hR0
  -- the constant of (20.5)
  have hM := rootFree_polyM μ S σ hzd hfS hgS hfr hgr
  have hid' : ∀ u, (P * R₀) * polyM μ f g₀ u =
      (Dc * Dd) * polyM μ (linVec e a) (linVec e b) u := by
    intro u
    rw [← hid u, ← polyM_mul]
    congr 1
    · funext i; exact (hPf i).symm
    · funext j; exact (hRg j).symm
  obtain ⟨c, hc0, hc⟩ := exists_const_of_rootFree σ (mul_ne_zero hP0 hR0) hM hQ hid'
  set g : ι → k[X] := fun j => C c⁻¹ * g₀ j with hg
  have hCc : (C c⁻¹ : k[X]) ≠ 0 := by rw [Ne, C_eq_zero]; exact inv_ne_zero hc0
  have hgr' : RootFree σ g := by
    intro z
    obtain ⟨j, hj⟩ := hgr z
    refine ⟨j, ?_⟩
    rw [hg, eval₂_mul, eval₂_C]
    exact mul_ne_zero ((map_ne_zero σ).2 (inv_ne_zero hc0)) hj
  have hgS' : ∀ i ∉ S, g i = 0 := fun i hi => by rw [hg]; simp [hgS i hi]
  have hfg : ∀ u, polyM μ f g u = polyM μ (linVec e a) (linVec e b) u := by
    intro u
    have h1 : polyM μ f g u = C c⁻¹ * polyM μ f g₀ u := by
      have := polyM_mul μ f g₀ 1 (C c⁻¹) u
      simp only [one_mul] at this
      exact this
    rw [h1, hc u, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  refine ⟨P, R₀ * C c, f, g, hP0, mul_ne_zero hR0 (by rw [Ne, C_eq_zero]; exact hc0), hPf,
    fun j => ?_, hfr, hgr', hfS, hgS', hfg, ?_⟩
  · rw [hRg j, hg]
    simp only
    rw [← mul_assoc, mul_assoc R₀, ← C_mul, mul_inv_cancel₀ hc0, C_1, mul_one]
  -- the degrees
  have hf0 : f ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := hfr 0
    exact hi (by rw [h]; simp)
  have hg0 : g ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := hgr' 0
    exact hi (by rw [h]; simp)
  have htop : bilk μ (vtop f) (vtop g) ≠ 0 := by
    intro h
    rcases bilk_eq_zero μ S σ hzd (vtop_supp hfS) (vtop_supp hgS') h with h1 | h1
    · exact vtop_ne_zero hf0 h1
    · exact vtop_ne_zero hg0 h1
  have hee : bilk μ e e ≠ 0 := by
    intro h
    rcases bilk_eq_zero μ S σ hzd heS heS h with h1 | h1 <;> exact he h1
  have hQ2 : ∀ u, (polyM μ (linVec e a) (linVec e b) u).coeff 2 = bilk μ e e u :=
    fun u => (polyM_linVec_coeff μ e a e b u).1
  have hQgt : ∀ u n, 2 < n → (polyM μ (linVec e a) (linVec e b) u).coeff n = 0 := by
    intro u n hn
    exact polyM_coeff_gt μ _ _ u
      (lt_of_le_of_lt (add_le_add (vdeg_linVec_le e a) (vdeg_linVec_le e b)) hn)
  have hsum : vdeg f + vdeg g = 2 := by
    rcases lt_trichotomy (vdeg f + vdeg g) 2 with h | h | h
    · exfalso
      apply hee
      funext u
      rw [← hQ2 u, ← hfg u, polyM_coeff_gt μ f g u h]
      rfl
    · exact h
    · exfalso
      apply htop
      funext u
      rw [← polyM_coeff_vdeg, hfg u, hQgt u _ h]
      rfl
  have htopee : bilk μ (vtop f) (vtop g) = bilk μ e e := by
    funext u
    rw [← polyM_coeff_vdeg, hfg u, hsum, hQ2 u]
  -- the three cases
  rcases Nat.lt_or_ge (vdeg f) 1 with h0 | h1
  · exact Or.inl ⟨by omega, htopee⟩
  rcases Nat.lt_or_ge (vdeg g) 1 with h0' | h1'
  · exact Or.inr (Or.inl ⟨by omega, htopee⟩)
  have hf1 : vdeg f = 1 := by omega
  have hg1 : vdeg g = 1 := by omega
  set C₁ : ι → k := fun i => (f i).coeff 1 with hC₁
  set C₀ : ι → k := fun i => (f i).coeff 0 with hC₀
  set D₁ : ι → k := fun i => (g i).coeff 1 with hD₁
  set D₀ : ι → k := fun i => (g i).coeff 0 with hD₀
  have hfl : f = linVec C₁ C₀ := by
    funext i
    exact eq_X_add_C_of_natDegree_le_one (hf1 ▸ natDegree_le_vdeg f i)
  have hgl : g = linVec D₁ D₀ := by
    funext i
    exact eq_X_add_C_of_natDegree_le_one (hg1 ▸ natDegree_le_vdeg g i)
  have hco : ∀ u, bilk μ C₁ D₁ u = bilk μ e e u ∧
      bilk μ C₁ D₀ u + bilk μ C₀ D₁ u = bilk μ e b u + bilk μ a e u ∧
      bilk μ C₀ D₀ u = bilk μ a b u := by
    intro u
    have h := hfg u
    rw [hfl, hgl] at h
    have hl := polyM_linVec_coeff μ C₁ C₀ D₁ D₀ u
    have hr := polyM_linVec_coeff μ e a e b u
    rw [h] at hl
    exact ⟨hl.1.symm.trans hr.1, hl.2.1.symm.trans hr.2.1, hl.2.2.symm.trans hr.2.2⟩
  have hC₁0 : C₁ ≠ 0 := by
    have : (fun i => (f i).coeff (vdeg f)) ≠ 0 := vtop_ne_zero hf0
    rwa [hf1] at this
  exact Or.inr (Or.inr ⟨C₁, C₀, D₁, D₀, hfl, hgl, hC₁0, funext fun u => (hco u).1,
    funext fun u => (hco u).2.1, funext fun u => (hco u).2.2⟩)

end Factors


section Values

variable {k : Type*} [Field k] {ι κ : Type*} [Fintype ι]

theorem bilk_smul_left (μ : ι → ι → κ → k) (c : k) (x y : ι → k) :
    bilk μ (c • x) y = c • bilk μ x y := by
  funext u
  simp only [bilk, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem bilk_smul_right (μ : ι → ι → κ → k) (c : k) (x y : ι → k) :
    bilk μ x (c • y) = c • bilk μ x y := by
  funext u
  simp only [bilk, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [Fintype ι] in
theorem linVec_eval (x y : ι → k) (t : k) (i : ι) : (linVec x y i).eval t = (t • x + y) i := by
  simp only [linVec, eval_add, eval_mul, eval_C, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem polyM_linVec_eval (μ : ι → ι → κ → k) (e a e' b : ι → k) (t : k) (u : κ) :
    (polyM μ (linVec e a) (linVec e' b) u).eval t = bilk μ (t • e + a) (t • e' + b) u := by
  rw [polyM_eval]
  simp only [linVec_eval, bilk]

omit [Fintype ι] in
theorem linVec_eval₂ (x y : ι → k) (σ : k →+* ℂ) (z : ℂ) (i : ι) :
    (linVec x y i).eval₂ σ z = σ (x i) * z + σ (y i) := by
  simp [linVec]

omit [Fintype ι] in
/-- `T e + a` vanishes at no complex `T` through `σ` when `a` is off the line `k e`. -/
theorem linVec_ne_zero {e a : ι → k} (he : e ≠ 0) (hea : ∀ r : k, r • e + a ≠ 0)
    (σ : k →+* ℂ) (z : ℂ) : (fun i => (linVec e a i).eval₂ σ z) ≠ 0 := by
  intro h
  have h0 : ∀ i, σ (e i) * z + σ (a i) = 0 := fun i => by
    have := congrFun h i
    rwa [linVec_eval₂] at this
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 he
  have hσ : σ (e i₀) ≠ 0 := (map_ne_zero σ).2 hi₀
  have hz : z = σ (-(a i₀) / e i₀) := by
    rw [map_div₀, map_neg]
    field_simp
    linear_combination h0 i₀
  apply hea (-(a i₀) / e i₀)
  funext i
  apply σ.injective
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, ← hz, Pi.zero_apply, map_zero,
    mul_comm]
  exact h0 i

/-- `Q(T) = M(T e + a, T e + b)` vanishes at no complex `T` (Section 20, after (20.1)). -/
theorem rootFree_Q [DecidableEq k] (μ : ι → ι → κ → k) (S : Finset ι) (σ : k →+* ℂ)
    (hzd : ∀ c d : ι → ℂ, (∀ i ∉ S, c i = 0) → (∀ i ∉ S, d i = 0) →
      bil (fun i j u => σ (μ i j u)) c d = 0 → c = 0 ∨ d = 0)
    {e a b : ι → k} (heS : ∀ i ∉ S, e i = 0) (haS : ∀ i ∉ S, a i = 0) (hbS : ∀ i ∉ S, b i = 0)
    (he : e ≠ 0) (hea : ∀ r : k, r • e + a ≠ 0) (heb : ∀ r : k, r • e + b ≠ 0) :
    RootFree σ (polyM μ (linVec e a) (linVec e b)) := by
  intro z
  by_contra h
  push Not at h
  have hb : bil (fun i j u => σ (μ i j u)) (fun i => (linVec e a i).eval₂ σ z)
      (fun j => (linVec e b j).eval₂ σ z) = 0 := by
    funext u
    rw [← polyM_eval₂]
    exact h u
  rcases hzd _ _ (fun i hi => by simp [linVec_eval₂, heS i hi, haS i hi])
    (fun i hi => by simp [linVec_eval₂, heS i hi, hbS i hi]) hb with h1 | h1
  · exact linVec_ne_zero he hea σ z h1
  · exact linVec_ne_zero he heb σ z h1

end Values


section LinearProduct

variable {ι κ : Type*}

/-- **The product of two linear vectors** `C₁ T + C₀`, `D₁ T + D₀` as a bilinear map in their
coefficient vectors `(C₁, C₀)` and `(D₁, D₀)` (left and right copies of `ι`): its three components
are the coefficients of `T²`, `T` and `1`. -/
def linProd {R : Type*} [Zero R] (μ : ι → ι → κ → R) : ι ⊕ ι → ι ⊕ ι → κ ⊕ κ ⊕ κ → R
  | Sum.inl i, Sum.inl j, Sum.inl u => μ i j u
  | Sum.inl i, Sum.inr j, Sum.inr (Sum.inl u) => μ i j u
  | Sum.inr i, Sum.inl j, Sum.inr (Sum.inl u) => μ i j u
  | Sum.inr i, Sum.inr j, Sum.inr (Sum.inr u) => μ i j u
  | _, _, _ => 0

theorem linProd_map {k : Type*} [Field k] (σ : k →+* ℂ) (μ : ι → ι → κ → k) :
    (fun a b w => σ (linProd μ a b w)) = linProd (fun i j u => σ (μ i j u)) := by
  funext a b w
  rcases a with i | i <;> rcases b with j | j <;> rcases w with u | u | u <;> simp [linProd]

theorem linProd_cases {R : Type*} [Zero R] (μ : ι → ι → κ → R) (a b : ι ⊕ ι) (w : κ ⊕ κ ⊕ κ) :
    linProd μ a b w = 0 ∨ ∃ i j u, linProd μ a b w = μ i j u := by
  rcases a with i | i <;> rcases b with j | j <;> rcases w with u | u | u <;> simp [linProd]

variable [Fintype ι]

theorem bilk_linProd {k : Type*} [Field k] (μ : ι → ι → κ → k) (C₁ C₀ D₁ D₀ : ι → k) :
    bilk (linProd μ) (Sum.elim C₁ C₀) (Sum.elim D₁ D₀) =
      Sum.elim (bilk μ C₁ D₁) (Sum.elim (bilk μ C₁ D₀ + bilk μ C₀ D₁) (bilk μ C₀ D₀)) := by
  funext w
  rcases w with u | u | u <;> simp [bilk, linProd, Fintype.sum_sum_type]

variable [Fintype κ]

omit [Fintype κ] in
theorem bil_zero_left (ν : ι → ι → κ → ℂ) (d : ι → ℂ) : bil ν 0 d = 0 := by
  funext u; simp [bil]

omit [Fintype κ] in
theorem bil_zero_right (ν : ι → ι → κ → ℂ) (c : ι → ℂ) : bil ν c 0 = 0 := by
  funext u; simp [bil]

omit [Fintype κ] in
/-- **The product of linear vectors has no zero divisors** when `M` has none (Section 20.2: the
linear factors as solutions of a system without parameter). -/
theorem linProd_noZD (ν : ι → ι → κ → ℂ) (S : Finset ι)
    (hzd : ∀ c d : ι → ℂ, (∀ i ∉ S, c i = 0) → (∀ i ∉ S, d i = 0) → bil ν c d = 0 →
      c = 0 ∨ d = 0)
    (c d : ι ⊕ ι → ℂ) (hc : ∀ a ∉ S.disjSum S, c a = 0) (hd : ∀ a ∉ S.disjSum S, d a = 0)
    (h : bil (linProd ν) c d = 0) : c = 0 ∨ d = 0 := by
  set C₁ : ι → ℂ := fun i => c (Sum.inl i) with hC₁
  set C₀ : ι → ℂ := fun i => c (Sum.inr i) with hC₀
  set D₁ : ι → ℂ := fun i => d (Sum.inl i) with hD₁
  set D₀ : ι → ℂ := fun i => d (Sum.inr i) with hD₀
  have hc' : c = Sum.elim C₁ C₀ := by funext a; rcases a with i | i <;> rfl
  have hd' : d = Sum.elim D₁ D₀ := by funext a; rcases a with i | i <;> rfl
  have h' : bilk (linProd ν) (Sum.elim C₁ C₀) (Sum.elim D₁ D₀) = 0 := by
    rw [← hc', ← hd']; exact h
  rw [bilk_linProd] at h'
  have e1 : bil ν C₁ D₁ = 0 := funext fun u => congrFun h' (Sum.inl u)
  have e2 : bil ν C₁ D₀ + bil ν C₀ D₁ = 0 := funext fun u => congrFun h' (Sum.inr (Sum.inl u))
  have e3 : bil ν C₀ D₀ = 0 := funext fun u => congrFun h' (Sum.inr (Sum.inr u))
  have sC₁ : ∀ i ∉ S, C₁ i = 0 := fun i hi => hc _ (by rwa [Finset.inl_mem_disjSum])
  have sC₀ : ∀ i ∉ S, C₀ i = 0 := fun i hi => hc _ (by rwa [Finset.inr_mem_disjSum])
  have sD₁ : ∀ i ∉ S, D₁ i = 0 := fun i hi => hd _ (by rwa [Finset.inl_mem_disjSum])
  have sD₀ : ∀ i ∉ S, D₀ i = 0 := fun i hi => hd _ (by rwa [Finset.inr_mem_disjSum])
  have hz : ∀ x y : ι → ℂ, x = 0 → y = 0 → Sum.elim x y = 0 := by
    rintro x y rfl rfl; funext a; rcases a with i | i <;> rfl
  rcases hzd C₁ D₁ sC₁ sD₁ e1 with h1 | h1
  · rw [h1, bil_zero_left, zero_add] at e2
    rcases hzd C₀ D₀ sC₀ sD₀ e3 with h2 | h2
    · exact Or.inl (hc'.trans (hz _ _ h1 h2))
    · rcases hzd C₀ D₁ sC₀ sD₁ e2 with h3 | h3
      · exact Or.inl (hc'.trans (hz _ _ h1 h3))
      · exact Or.inr (hd'.trans (hz _ _ h3 h2))
  · rw [h1, bil_zero_right, add_zero] at e2
    rcases hzd C₀ D₀ sC₀ sD₀ e3 with h2 | h2
    · rcases hzd C₁ D₀ sC₁ sD₀ e2 with h3 | h3
      · exact Or.inl (hc'.trans (hz _ _ h3 h2))
      · exact Or.inr (hd'.trans (hz _ _ h1 h3))
    · exact Or.inr (hd'.trans (hz _ _ h1 h2))

end LinearProduct

end ArithmeticRigidity.AssertionB
