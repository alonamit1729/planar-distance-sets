/-
Section 17.1 of Price's manuscript (Hexagon 2612.03581v1), first half, part 1: a rectangle that
balls split at many places is impossible, by (13.1), the rectangle bound and the joint test (12.1).

"17.1. Balls and joint classes for a prescribed list. First consider a rectangle of area at least
`S^{−1/2000}` with the following properties at `b₂` distinct primes from the list. In one
coordinate per prime the first side is inside a ball and the other side outside it. In the other
coordinate either there is an inside and an outside side in one of the two orders, or all
cross-differences have the same absolute value. We show such a rectangle is impossible if `b₂` is
a sufficiently large fixed integer depending only on `ϵ`.
In any inside-outside comparison the order of a difference depends only on the outside endpoint.
For each side form the vector of these orders where that side is outside, allowing an empty
vector. For the points on one side with vectors of mass `≤ S^{−20}`, take them against the
opposite side, orienting with these points first. In comparisons of these segments the first
match must have a prescribed vector difference for each motion, given by multiplier orders.
Partition first matches by this difference. By fixing the target each part has area `≤ S^{−20}`.
By (13.1) and the rectangle bound the area of these segments is `< S^{−0.02}`. Apply this on both
sides.
Refining by the other vectors gives at most `S^{40}` rectangles with total area at least
`S^{−0.002}`. All cross-differences in each coordinate now have fixed order, so both sides lie in
a common ball of the corresponding radius by the ultrametric inequality. Normalize to this ball,
giving unit cross-differences. In the designated first-side coordinate at each prime the first
residue is fixed. Apply (12.1) with `C = 40`. Since the product of the `b₂` primes is at least
`S^{ϵb₂}`, take `ϵb₂ > C₀(40) + 45` for a contradiction." (Section 17.1)

Here `S = L = log(2n)`. The two conditions on a rectangle `A × B` are `Tight` (in the designated
coordinate `d 𝔭` the side `A` is inside a ball and `B` outside it) and, in each coordinate,
`RowFun` (the order of a cross-difference depends on its point of `A` alone) or `ColFun` (on its
point of `B` alone): the rectangle is then a `BallRect`. The vector of orders of a point is
recorded by its class `rowCls`; the light points are those whose class has at most `λn` points,
`λ = L^{−20}`, and their segments number less than `n²L^{−1/10}` (`card_light_rows_lt`, with
`card_mid_marked_le` and `false_of_segs`). On the other side we use the same lemma with the two
sides exchanged, which reverses every segment. The heavy classes give at most `L^{40}` rectangles
of total area at least `n²L^{−1/500}`, the area that (12.1) asks for. The joint test is used
through `TestAt`, its conclusion for one list of places.

* `ordC`, `Tight`, `RowFun`, `ColFun`, `BallRect`: the rectangles.
* `rowCls`, `card_light_rows_lt`: the light vectors, by (13.1) and the rectangle bound.
* `TestAt`, `JointTest.testAt`: the joint test (12.1) for one list.
* `card_mul_le_of_disjoint`: few heavy classes.
* `false_of_ballRect`: **the rectangle is impossible** when `ϵb₂ ≥ C₀(40) + 45`.
* `rows_final`, `ballRect_eventually`: the numerics in `L`.
-/
import ArithmeticRigidity.AssertionB.ListClasses

open Finset NumberField IsDedekindDomain Filter
open scoped WithZero

namespace ArithmeticRigidity.AssertionB

section Numerics

/-- The rectangle bound of `card_light_rows_lt` at `ν = n²L^{−1/10}` and `K₀ = exp(L^{3/20})`,
normalized by `n⁴`. -/
theorem rows_final {n L Cp CG Mc : ℝ} (hn : 0 < n) (hL : 0 < L)
    (h : Cp * (16 * CG + Mc) * L ^ (-(1 / 2 : ℝ)) + Cp * (24 * CG) * L ^ (-(7 / 20 : ℝ)) <
      L ^ (-(1 / 5 : ℝ))) :
    Cp * n / √L * (4 * (CG * n ^ 3 * (4 + 6 * L ^ (3 / 20 : ℝ))) + n ^ 3 * Mc) <
      (n ^ 2 * L ^ (-(1 / 10 : ℝ))) ^ 2 := by
  have hs : 0 < √L := Real.sqrt_pos.2 hL
  have hsq : L ^ (-(1 / 2 : ℝ)) = (√L)⁻¹ := by
    rw [Real.rpow_neg hL.le, Real.sqrt_eq_rpow]
  have h720 : L ^ (-(7 / 20 : ℝ)) = L ^ (3 / 20 : ℝ) * (√L)⁻¹ := by
    rw [← hsq, ← Real.rpow_add hL]
    norm_num
  have h15 : (L ^ (-(1 / 10 : ℝ))) ^ 2 = L ^ (-(1 / 5 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    norm_num
  rw [hsq, h720] at h
  have h2 := mul_lt_mul_of_pos_left h (pow_pos hn 4)
  have lhs : Cp * n / √L * (4 * (CG * n ^ 3 * (4 + 6 * L ^ (3 / 20 : ℝ))) + n ^ 3 * Mc) =
      n ^ 4 * (Cp * (16 * CG + Mc) * (√L)⁻¹ +
        Cp * (24 * CG) * (L ^ (3 / 20 : ℝ) * (√L)⁻¹)) := by
    field_simp
    ring
  have rhs : (n ^ 2 * L ^ (-(1 / 10 : ℝ))) ^ 2 = n ^ 4 * L ^ (-(1 / 5 : ℝ)) := by
    rw [mul_pow, h15]
    ring
  rw [lhs, rhs]
  exact h2

/-- **The numerics of the rectangle** (`false_of_ballRect`): for large `L`, `L ≥ 2`, the rectangle
bound fails at `ν = n²L^{−1/10}` for parts of mass `L^{−20}n²`, the bound of (13.1) for such parts
is at most `n³`, and `L^{−1/500} + 2L^{−1/10} < L^{−1/2000}`. -/
theorem ballRect_eventually (C : ℝ) {CI CG : ℝ} (hCI : 0 ≤ CI) (hCG : 0 ≤ CG) :
    ∀ᶠ L : ℝ in atTop, 2 ≤ L ∧
      max C 0 * (16 * CG + 1) * L ^ (-(1 / 2 : ℝ)) + max C 0 * (24 * CG) * L ^ (-(7 / 20 : ℝ)) <
        L ^ (-(1 / 5 : ℝ)) ∧
      midBnd 1 L CI CG (Real.exp (L ^ (3 / 20 : ℝ))) (L ^ (-20 : ℝ)) ≤ 1 ∧
      L ^ (-(1 / 500 : ℝ)) + 2 * L ^ (-(1 / 10 : ℝ)) < L ^ (-(1 / 2000 : ℝ)) := by
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℝ, k₁ = 1 + 2 * CI * (10 * CG ^ (2 / 3 : ℝ) + 4 * CG + 2) :=
    ⟨_, rfl⟩
  have hk₁0 : 0 ≤ k₁ := by
    have : 0 ≤ 2 * CI * (10 * CG ^ (2 / 3 : ℝ) + 4 * CG + 2) :=
      mul_nonneg (by linarith) (by have := Real.rpow_nonneg hCG (2 / 3 : ℝ); linarith)
    rw [hk₁]
    linarith
  have hε : 0 < 1 / (2 * k₁ + 1) := by positivity
  have h1 := eventually_two_terms (c := 1) (c₁ := max C 0 * (16 * CG + 1))
    (c₂ := max C 0 * (24 * CG)) (e := 1 / 5) (e₁ := 1 / 2) (e₂ := 7 / 20) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := eventually_two_terms (c := 1 / 2) (c₁ := 6 * CI * CG ^ (1 / 2 : ℝ)) (c₂ := 0)
    (e := 0) (e₁ := 4) (e₂ := 4) (by norm_num) (by norm_num) (by norm_num)
  have h3 := eventually_two_terms (c := 1) (c₁ := 1) (c₂ := 2) (e := 1 / 2000) (e₁ := 1 / 500)
    (e₂ := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
  have h4 := eventually_rpow_mul_exp_lt 0 hε
  filter_upwards [h1, h2, h3, h4, eventually_ge_atTop (2 : ℝ)] with L hL1 hL2 hL3 hL4 hL5
  have hL0 : 0 < L := by linarith
  refine ⟨hL5, by simpa only [one_mul] using hL1, ?_, by simpa only [one_mul] using hL3⟩
  have hM := midBnd_le (lam := L ^ (-20 : ℝ)) hL0.le hCI hCG
  rw [← hk₁] at hM
  have e1 : (L ^ (-20 : ℝ)) ^ (1 / 4 : ℝ) = L ^ (-5 : ℝ) := by
    rw [← Real.rpow_mul hL0.le]
    norm_num
  rw [e1] at hM
  have e2 : L ^ (-5 : ℝ) * (2 * L + 1) ≤ 3 * L ^ (-4 : ℝ) := by
    have e3 : L ^ (-4 : ℝ) = L ^ (-5 : ℝ) * L := by
      rw [← Real.rpow_add_one hL0.ne']
      norm_num
    rw [e3]
    have := Real.rpow_nonneg hL0.le (-5 : ℝ)
    nlinarith
  have hE : Real.exp (-(1 / 3) * L ^ (3 / 20 : ℝ)) < 1 / (2 * k₁ + 1) := by
    simpa only [Real.rpow_zero, one_mul] using hL4
  have hk₁E : k₁ * Real.exp (-(1 / 3) * L ^ (3 / 20 : ℝ)) ≤ 1 / 2 := by
    have h0 := mul_le_mul_of_nonneg_left hE.le hk₁0
    have : k₁ * (1 / (2 * k₁ + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]
      linarith
    linarith
  have hpoly : 6 * CI * CG ^ (1 / 2 : ℝ) * L ^ (-4 : ℝ) < 1 / 2 := by
    simpa only [zero_mul, add_zero, neg_zero, Real.rpow_zero, mul_one] using hL2
  have hCG2 : 0 ≤ 2 * CI * CG ^ (1 / 2 : ℝ) := mul_nonneg (by linarith) (Real.rpow_nonneg hCG _)
  have h5 := mul_le_mul_of_nonneg_left e2 hCG2
  have h6 : 2 * CI * CG ^ (1 / 2 : ℝ) * (3 * L ^ (-4 : ℝ)) =
      6 * CI * CG ^ (1 / 2 : ℝ) * L ^ (-4 : ℝ) := by ring
  rw [h6] at h5
  calc midBnd 1 L CI CG (Real.exp (L ^ (3 / 20 : ℝ))) (L ^ (-20 : ℝ)) ≤
        k₁ * Real.exp (-(1 / 3) * L ^ (3 / 20 : ℝ)) +
          2 * CI * CG ^ (1 / 2 : ℝ) * (L ^ (-5 : ℝ) * (2 * L + 1)) := hM
    _ ≤ 1 / 2 + 6 * CI * CG ^ (1 / 2 : ℝ) * L ^ (-4 : ℝ) := add_le_add hk₁E h5
    _ ≤ 1 := by
      have h7 := add_lt_add_left hpoly (1 / 2 : ℝ)
      rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h7
      rw [add_comm]
      exact h7.le

end Numerics

section Rectangles

variable {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K)

/-- The order at `𝔭` of the difference of the coordinates `c` of `x` and `y`. -/
noncomputable def ordC (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (x y : K) : ℤᵐ⁰ :=
  𝔭.valuation K (coordHom hK c x - coordHom hK c y)

/-- In the coordinate `c` at `𝔭` the side `A` is inside a ball and the side `B` outside it: two
points of `A` are closer to each other than a point of `A` and a point of `B`. -/
def Tight (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (A B : Finset K) : Prop :=
  ∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ordC hK 𝔭 c x x' < ordC hK 𝔭 c x y

/-- In the coordinate `c` at `𝔭` the order of a cross-difference depends on its point of `A`
alone. -/
def RowFun (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (A B : Finset K) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ∀ y' ∈ B, ordC hK 𝔭 c x y = ordC hK 𝔭 c x y'

/-- In the coordinate `c` at `𝔭` the order of a cross-difference depends on its point of `B`
alone. -/
def ColFun (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (A B : Finset K) : Prop :=
  ∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ordC hK 𝔭 c x y = ordC hK 𝔭 c x' y

/-- **The rectangles of Section 17.1**: at each place of `T` the side `A` is inside a ball and `B`
outside it in the designated coordinate `d 𝔭`, and in each coordinate the order of a
cross-difference depends on one of its two points alone. -/
def BallRect (T : Finset (HeightOneSpectrum (𝓞 K))) (d : HeightOneSpectrum (𝓞 K) → Fin 2)
    (A B : Finset K) : Prop :=
  ∀ 𝔭 ∈ T, Tight hK 𝔭 (d 𝔭) A B ∧ ∀ c : Fin 2, RowFun hK 𝔭 c A B ∨ ColFun hK 𝔭 c A B

/-- **The joint test (12.1) for one list** `J` of places, with at most `L^C` rectangles and the
constant `C₀`: the conclusion of `JointTest` once the list is fixed. -/
def TestAt (P : Finset K) (J : Finset (HeightOneSpectrum (𝓞 K))) (C C₀ : ℝ) : Prop :=
  ∀ (R : Finset (Finset K × Finset K))
    (a z : Finset K × Finset K → HeightOneSpectrum (𝓞 K) → Fin 2 → K),
    (#R : ℝ) ≤ Real.log (2 * #P) ^ C →
    (∀ ρ ∈ R, ρ.1 ⊆ P ∧ ρ.2 ⊆ P) →
    (∀ ρ ∈ R, ∀ ρ' ∈ R, ρ ≠ ρ' → Disjoint (ρ.1 ×ˢ ρ.2) (ρ'.1 ×ˢ ρ'.2)) →
    Real.log (2 * #P) ^ (-(1 / 500 : ℝ)) * #P ^ 2 ≤ ∑ ρ ∈ R, (#ρ.1 * #ρ.2 : ℝ) →
    (∀ ρ ∈ R, ∀ 𝔭 ∈ J, ∀ c : Fin 2, a ρ 𝔭 c ≠ 0 ∧
      (∀ x ∈ ρ.1, NInt hK (a ρ) (z ρ) 𝔭 c x) ∧ (∀ y ∈ ρ.2, NInt hK (a ρ) (z ρ) 𝔭 c y) ∧
      ∀ x ∈ ρ.1, ∀ y ∈ ρ.2,
        𝔭.valuation K (coordHom hK c x - coordHom hK c y) = 𝔭.valuation K (a ρ 𝔭 c)) →
    ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2,
    ∃ ρ ∈ R, Real.log (2 * #P) ^ (-C - 3) * #P ^ 2 ≤ (#ρ.1 * #ρ.2 : ℝ) ∧
      ∃ A' ⊆ ρ.1, (#ρ.1 : ℝ) ≤ 2 * #A' ∧ ∀ x ∈ A',
        (#(A'.filter fun x' => ∀ 𝔭 ∈ J, SameRes hK (a ρ) 𝔭 (c 𝔭) x x') : ℝ) ≤
          #P * Real.log (2 * #P) ^ C₀ / ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)

/-- The points of `A` whose cross orders against `y₀` agree with those of `x` at every
coordinate of `I`: the class of the vector of orders of `x` (Section 17.1). -/
noncomputable def rowCls (A : Finset K) (I : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (y₀ x : K) : Finset K :=
  A.filter fun x' => ∀ i ∈ I, ordC hK i.1 i.2 x' y₀ = ordC hK i.1 i.2 x y₀

variable {hK}

theorem ordC_comm (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (x y : K) :
    ordC hK 𝔭 c x y = ordC hK 𝔭 c y x :=
  Valuation.map_sub_swap _ _ _

theorem ordC_ne_zero {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {x y : K} (h : x ≠ y) :
    ordC hK 𝔭 c x y ≠ 0 := by
  unfold ordC
  rw [Valuation.ne_zero_iff]
  exact sub_ne_zero.2 fun e => h ((coordHom hK c).injective e)

theorem BallRect.mono {T : Finset (HeightOneSpectrum (𝓞 K))}
    {d : HeightOneSpectrum (𝓞 K) → Fin 2} {A B A' B' : Finset K} (h : BallRect hK T d A B)
    (hA : A' ⊆ A) (hB : B' ⊆ B) : BallRect hK T d A' B' := by
  intro 𝔭 h𝔭
  obtain ⟨ht, hf⟩ := h 𝔭 h𝔭
  refine ⟨fun x hx x' hx' y hy => ht x (hA hx) x' (hA hx') y (hB hy), fun c => ?_⟩
  rcases hf c with hr | hc
  · exact Or.inl fun x hx y hy y' hy' => hr x (hA hx) y (hB hy) y' (hB hy')
  · exact Or.inr fun x hx x' hx' y hy => hc x (hA hx) x' (hA hx') y (hB hy)

/-- Exchanging the two sides turns a coordinate of the second kind into one of the first. -/
theorem rowFun_of_colFun {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {A B : Finset K}
    (h : ColFun hK 𝔭 c A B) : RowFun hK 𝔭 c B A := by
  intro y hy x hx x' hx'
  calc ordC hK 𝔭 c y x = ordC hK 𝔭 c x y := ordC_comm _ _ _ _
    _ = ordC hK 𝔭 c x' y := h x hx x' hx' y hy
    _ = ordC hK 𝔭 c y x' := ordC_comm _ _ _ _

/-- The two sides of a rectangle that is tight at some place are disjoint. -/
theorem disjoint_of_tight {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {A B : Finset K}
    (h : Tight hK 𝔭 c A B) : Disjoint A B :=
  disjoint_left.2 fun x hxA hxB => lt_irrefl _ (h x hxA x hxA x hxB)

theorem mem_rowCls {A : Finset K} {I : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)} {y₀ x x' : K} :
    x' ∈ rowCls hK A I y₀ x ↔ x' ∈ A ∧ ∀ i ∈ I, ordC hK i.1 i.2 x' y₀ = ordC hK i.1 i.2 x y₀ :=
  mem_filter

theorem mem_rowCls_self {A : Finset K} {I : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {y₀ x : K} (hx : x ∈ A) : x ∈ rowCls hK A I y₀ x :=
  mem_rowCls.2 ⟨hx, fun _ _ => rfl⟩

theorem rowCls_subset (A : Finset K) (I : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (y₀ x : K) : rowCls hK A I y₀ x ⊆ A :=
  filter_subset _ _

/-- The class of a member of a class is that class. -/
theorem rowCls_eq_of_mem {A : Finset K} {I : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {y₀ x x' : K} (h : x' ∈ rowCls hK A I y₀ x) : rowCls hK A I y₀ x' = rowCls hK A I y₀ x := by
  have h' := (mem_rowCls.1 h).2
  ext w
  simp only [mem_rowCls]
  constructor
  · rintro ⟨hw, hw'⟩
    exact ⟨hw, fun i hi => (hw' i hi).trans (h' i hi)⟩
  · rintro ⟨hw, hw'⟩
    exact ⟨hw, fun i hi => (hw' i hi).trans (h' i hi).symm⟩

/-- Two classes that meet are equal. -/
theorem rowCls_eq_of_not_disjoint {A : Finset K} {I : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {y₀ x x' : K} (h : ¬ Disjoint (rowCls hK A I y₀ x) (rowCls hK A I y₀ x')) :
    rowCls hK A I y₀ x = rowCls hK A I y₀ x' := by
  obtain ⟨w, hw, hw'⟩ := not_disjoint_iff.1 h
  rw [← rowCls_eq_of_mem hw, ← rowCls_eq_of_mem hw']

omit [NumberField K] in
/-- A set of pairs of `P` whose fibers over the first point have at most `b` points has at most
`|P| b` pairs. -/
theorem card_filter_product_le {α : Type*} (P : Finset α) (p : α × α → Prop) [DecidablePred p]
    {b : ℝ} (h : ∀ x ∈ P, (#(P.filter fun x' => p (x, x')) : ℝ) ≤ b) :
    (#((P ×ˢ P).filter p) : ℝ) ≤ #P * b := by
  have heq : #((P ×ˢ P).filter p) = ∑ x ∈ P, #(P.filter fun x' => p (x, x')) := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun x _ => (card_filter _ _).symm
  rw [heq, Nat.cast_sum]
  calc ∑ x ∈ P, (#(P.filter fun x' => p (x, x')) : ℝ) ≤ ∑ _x ∈ P, b := sum_le_sum h
    _ = #P * b := by rw [sum_const, nsmul_eq_mul]

omit [NumberField K] in
/-- **Few heavy classes**: pairwise disjoint subsets of `S` with at least `t` points each number
at most `|S|/t`. -/
theorem card_mul_le_of_disjoint {α : Type*} [DecidableEq α] {S : Finset α}
    {F : Finset (Finset α)} (hsub : ∀ U ∈ F, U ⊆ S)
    (hdisj : ∀ U ∈ F, ∀ U' ∈ F, U ≠ U' → Disjoint U U') {t : ℝ} (ht : ∀ U ∈ F, t ≤ #U) :
    #F * t ≤ #S := by
  have h1 : #(F.biUnion id) = ∑ U ∈ F, #U := card_biUnion fun U hU U' hU' hne =>
    hdisj U hU U' hU' hne
  have h2 : F.biUnion id ⊆ S := biUnion_subset.2 hsub
  calc (#F : ℝ) * t = ∑ _U ∈ F, t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ U ∈ F, (#U : ℝ) := sum_le_sum ht
    _ = #(F.biUnion id) := by rw [h1, Nat.cast_sum]
    _ ≤ #S := by exact_mod_cast card_le_card h2

/-- **The light vectors** ("For the points on one side with vectors of mass `≤ S^{−20}`, take them
against the opposite side ... By (13.1) and the rectangle bound the area of these segments is
`< S^{−0.02}`"): if at the coordinates `I` the cross orders of `A × B` depend on the point of `A`
alone, the points of `A` whose class has at most `λ|P|` points, taken against `B`, give fewer
than `ν` segments whenever the rectangle bound fails at `ν` with the bound of (13.1) for parts of
mass `λn²`. The first match `(x, x′)` of a comparison is labelled by the differences of the
vectors of orders of `x′` and `x`, which the multiplier of the motion forces. -/
theorem card_light_rows_lt {P : Finset K} {C CI CG K₀ lam ν : ℝ} (hPL : PointLineBound CI)
    (hCI : 0 ≤ CI) (hFD : FewDistances C (P.image (algebraMap K ℂ)))
    (hGK : RichMotionTail (P.image (algebraMap K ℂ)) CG) (hCG : 0 ≤ CG) (hK₀ : 2 ≤ K₀)
    (hl : 0 ≤ lam) (hn : (0 : ℝ) < #P) (hL : 0 < Real.log (2 * #P)) (hν : 0 ≤ ν)
    (hfinal : max C 0 * #P / √(Real.log (2 * #P)) *
      (4 * (CG * #P ^ 3 * (4 + 6 * Real.log K₀)) + midBnd #P (Real.log (2 * #P)) CI CG K₀ lam) <
        ν ^ 2)
    {A B : Finset K} (hA : A ⊆ P) (hB : B ⊆ P) (hAB : Disjoint A B)
    {I : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)} (hI : ∀ i ∈ I, RowFun hK i.1 i.2 A B)
    {y₀ : K} (hy₀ : y₀ ∈ B) :
    (#(A.filter fun x => (#(rowCls hK A I y₀ x) : ℝ) ≤ lam * #P) : ℝ) * #B < ν := by
  classical
  by_contra hcon
  replace hcon := not_lt.1 hcon
  obtain ⟨Al, hAl⟩ : ∃ Al : Finset K,
      Al = A.filter fun x => (#(rowCls hK A I y₀ x) : ℝ) ≤ lam * #P := ⟨_, rfl⟩
  rw [← hAl] at hcon
  have hAlA : Al ⊆ A := by
    rw [hAl]
    exact filter_subset _ _
  have hAlc : ∀ x ∈ Al, (#(rowCls hK A I y₀ x) : ℝ) ≤ lam * #P := by
    intro x hx
    rw [hAl] at hx
    exact (mem_filter.1 hx).2
  have hEoff : Al ×ˢ B ⊆ P.offDiag := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := mem_product.1 hm
    refine mem_offDiag.2 ⟨hA (hAlA hm1), hB hm2, fun h => ?_⟩
    exact disjoint_left.1 hAB (hAlA hm1) (h ▸ hm2)
  have hEν : ν ≤ #(Al ×ˢ B) := by
    rw [card_product, Nat.cast_mul]
    exact hcon
  have hne : ∀ x ∈ A, ∀ i : HeightOneSpectrum (𝓞 K) × Fin 2, ordC hK i.1 i.2 x y₀ ≠ 0 :=
    fun x hx _ => ordC_ne_zero fun e => disjoint_left.1 hAB hx (e ▸ hy₀)
  -- the label of a first match `(x, x′)`: the differences of the vectors of orders
  have hlab : ∀ (m : K × K) (j : HeightOneSpectrum (𝓞 K) × Fin 2 → ℤᵐ⁰),
      (if m.1 ∈ Al ∧ m.2 ∈ Al then some (fun i => if i ∈ I then
        ordC hK i.1 i.2 m.2 y₀ / ordC hK i.1 i.2 m.1 y₀ else 1) else none) = some j →
      m.1 ∈ Al ∧ m.2 ∈ Al ∧ ∀ i ∈ I, ordC hK i.1 i.2 m.2 y₀ / ordC hK i.1 i.2 m.1 y₀ = j i := by
    intro m j h
    by_cases hm : m.1 ∈ Al ∧ m.2 ∈ Al
    · rw [ite_eq_left hm, Option.some_inj] at h
      refine ⟨hm.1, hm.2, fun i hi => ?_⟩
      rw [← h]
      exact (ite_eq_left hi).symm
    · rw [ite_eq_right hm] at h
      exact absurd h (Option.some_ne_none j).symm
  -- each part has at most `λn²` pairs: the targets of one source lie in one class
  have hpart : ∀ j : HeightOneSpectrum (𝓞 K) × Fin 2 → ℤᵐ⁰,
      (#((P ×ˢ P).filter fun m => (if m.1 ∈ Al ∧ m.2 ∈ Al then some (fun i => if i ∈ I then
        ordC hK i.1 i.2 m.2 y₀ / ordC hK i.1 i.2 m.1 y₀ else 1) else none) = some j) : ℝ) ≤
        lam * #P ^ 2 := by
    intro j
    have h := card_filter_product_le P (fun m => (if m.1 ∈ Al ∧ m.2 ∈ Al then
      some (fun i => if i ∈ I then ordC hK i.1 i.2 m.2 y₀ / ordC hK i.1 i.2 m.1 y₀ else 1)
      else none) = some j) (b := lam * #P) ?_
    · calc _ ≤ #P * (lam * #P) := h
        _ = lam * #P ^ 2 := by ring
    intro x _
    refine card_le_of_forall_mem (mul_nonneg hl hn.le) fun x₁ hx₁ => ?_
    obtain ⟨hxAl, hx₁Al, hx₁j⟩ := hlab (x, x₁) j (mem_filter.1 hx₁).2
    refine le_trans (Nat.cast_le.2 (card_le_card (t := rowCls hK A I y₀ x₁) fun x' hx' => ?_))
      (hAlc x₁ hx₁Al)
    obtain ⟨-, hx'Al, hx'j⟩ := hlab (x, x') j (mem_filter.1 hx').2
    refine mem_rowCls.2 ⟨hAlA hx'Al, fun i hi => ?_⟩
    have e := (hx'j i hi).trans (hx₁j i hi).symm
    exact (div_left_inj₀ (hne x (hAlA hxAl) i)).1 e
  -- the multiplier of the motion forces the label
  have hmk : ∀ q ∈ midCmp P K₀ (Al ×ˢ B),
      (if q.1.1 ∈ Al ∧ q.2.1 ∈ Al then some (fun i => if i ∈ I then
        ordC hK i.1 i.2 q.2.1 y₀ / ordC hK i.1 i.2 q.1.1 y₀ else 1) else none) =
      some (fun i : HeightOneSpectrum (𝓞 K) × Fin 2 =>
        if i ∈ I then i.1.valuation K (coordHom hK i.2 (motK q).1) else 1) := by
    intro q hq
    obtain ⟨h1, h2, -⟩ := mem_cmpBetween.1 (mem_midCmp.1 hq).1
    obtain ⟨hx, hy⟩ := mem_product.1 h1
    obtain ⟨hx', hy'⟩ := mem_product.1 h2
    rw [ite_eq_left ⟨hx, hx'⟩, Option.some_inj]
    funext i
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi, ite_eq_left hi]
      have e1 : ordC hK i.1 i.2 q.2.1 y₀ = ordC hK i.1 i.2 q.2.1 q.2.2 :=
        hI i hi _ (hAlA hx') _ hy₀ _ hy'
      have e2 : ordC hK i.1 i.2 q.1.1 y₀ = ordC hK i.1 i.2 q.1.1 q.1.2 :=
        hI i hi _ (hAlA hx) _ hy₀ _ hy
      rw [e1, e2]
      simp only [ordC, motK, map_div₀, map_sub]
    · rw [ite_eq_right hi, ite_eq_right hi]
  have hM : (#(midCmp P K₀ (Al ×ˢ B)) : ℝ) ≤ midBnd #P (Real.log (2 * #P)) CI CG K₀ lam :=
    card_mid_marked_le hPL hCI hGK hCG hl hK₀
      (fun m => if m.1 ∈ Al ∧ m.2 ∈ Al then some (fun i => if i ∈ I then
        ordC hK i.1 i.2 m.2 y₀ / ordC hK i.1 i.2 m.1 y₀ else 1) else none)
      (fun g i => if i ∈ I then i.1.valuation K (coordHom hK i.2 g.1) else 1)
      hpart (fun q hq => cmpBetween_mono hEoff (mem_midCmp.1 hq).1)
      (fun q hq => (mem_midCmp.1 hq).2.1) hmk
  exact false_of_segs hEoff hFD hCG hGK hK₀ hn hL hν hEν hM hfinal

/-- **A ball rectangle at the places `T` is impossible** (Section 17.1) once `ϵ|T| ≥ C₀ + 45`,
where `C₀ = C₀(40)` is the constant of the joint test (12.1) at `C = 40` and every place of `T`
has residue characteristic at least `L^ϵ`. The light vectors on both sides lose fewer than
`2n²L^{−1/10}` pairs (`card_light_rows_lt`, twice); the heavy classes give at most `L^{40}`
rectangles, on each of which every cross order is constant, normalized at a pair of
representatives. Then (12.1) returns a rectangle with `|A| ≥ nL^{−43}` and a subset `A′` of half
of it whose classes have at most `nL^{C₀}/q_T` points; but `A′` is one class, since `A` is inside a
ball at every place of `T`, so `nL^{−43} ≤ 2nL^{C₀}/q_T ≤ 2nL^{−45}`. The numerical hypotheses are
those of `ballRect_eventually`. -/
theorem false_of_ballRect {P : Finset K} {C CI CG C₀ ϵ : ℝ} (hPL : PointLineBound CI)
    (hCI : 0 ≤ CI) (hFD : FewDistances C (P.image (algebraMap K ℂ)))
    (hGK : RichMotionTail (P.image (algebraMap K ℂ)) CG) (hCG : 0 ≤ CG) (hn : (1 : ℝ) ≤ #P)
    (hL2 : 2 ≤ Real.log (2 * #P))
    (hnum : max C 0 * (16 * CG + 1) * Real.log (2 * #P) ^ (-(1 / 2 : ℝ)) +
      max C 0 * (24 * CG) * Real.log (2 * #P) ^ (-(7 / 20 : ℝ)) <
        Real.log (2 * #P) ^ (-(1 / 5 : ℝ)))
    (hMc : midBnd 1 (Real.log (2 * #P)) CI CG (Real.exp (Real.log (2 * #P) ^ (3 / 20 : ℝ)))
      (Real.log (2 * #P) ^ (-20 : ℝ)) ≤ 1)
    (harea' : Real.log (2 * #P) ^ (-(1 / 500 : ℝ)) + 2 * Real.log (2 * #P) ^ (-(1 / 10 : ℝ)) <
      Real.log (2 * #P) ^ (-(1 / 2000 : ℝ)))
    {T : Finset (HeightOneSpectrum (𝓞 K))} (hb : C₀ + 45 ≤ ϵ * #T)
    (hp : ∀ 𝔭 ∈ T, Real.log (2 * #P) ^ ϵ ≤ resChar 𝔭.asIdeal) (htest : TestAt hK P T 40 C₀)
    {d : HeightOneSpectrum (𝓞 K) → Fin 2} {A B : Finset K} (hA : A ⊆ P) (hB : B ⊆ P)
    (hAB : Disjoint A B) (hrect : BallRect hK T d A B)
    (harea : Real.log (2 * #P) ^ (-(1 / 2000 : ℝ)) * #P ^ 2 ≤ #A * #B) : False := by
  classical
  set L := Real.log (2 * (#P : ℝ)) with hLdef
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hn0 : (0 : ℝ) < #P := by linarith
  -- both sides are nonempty
  have hAB0 : (0 : ℝ) < #A * #B :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hL0 _) (pow_pos hn0 2)) harea
  have hA0 : 0 < #A := by
    rcases Nat.eq_zero_or_pos #A with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at hAB0
      exact absurd hAB0 (lt_irrefl 0)
    · exact h0
  have hB0 : 0 < #B := by
    rcases Nat.eq_zero_or_pos #B with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at hAB0
      exact absurd hAB0 (lt_irrefl 0)
    · exact h0
  obtain ⟨x₀, hx₀⟩ := card_pos.1 hA0
  obtain ⟨y₀, hy₀⟩ := card_pos.1 hB0
  -- the coordinates of the two kinds
  obtain ⟨IA, hIA⟩ : ∃ IA : Finset (HeightOneSpectrum (𝓞 K) × Fin 2),
      IA = (T ×ˢ univ).filter fun i => RowFun hK i.1 i.2 A B := ⟨_, rfl⟩
  obtain ⟨IB, hIB⟩ : ∃ IB : Finset (HeightOneSpectrum (𝓞 K) × Fin 2),
      IB = (T ×ˢ univ).filter fun i => ¬ RowFun hK i.1 i.2 A B := ⟨_, rfl⟩
  have hIA' : ∀ i ∈ IA, RowFun hK i.1 i.2 A B := by
    intro i hi
    rw [hIA] at hi
    exact (mem_filter.1 hi).2
  have hIB' : ∀ i ∈ IB, RowFun hK i.1 i.2 B A := by
    intro i hi
    rw [hIB] at hi
    obtain ⟨hiT, hnr⟩ := mem_filter.1 hi
    exact rowFun_of_colFun (((hrect i.1 (mem_product.1 hiT).1).2 i.2).resolve_left hnr)
  have hcover : ∀ 𝔭 ∈ T, ∀ c : Fin 2, (𝔭, c) ∈ IA ∨ (𝔭, c) ∈ IB := by
    intro 𝔭 h𝔭 c
    have hmem : (𝔭, c) ∈ T ×ˢ (univ : Finset (Fin 2)) := mem_product.2 ⟨h𝔭, mem_univ _⟩
    by_cases hr : RowFun hK 𝔭 c A B
    · left
      rw [hIA]
      exact mem_filter.2 ⟨hmem, hr⟩
    · right
      rw [hIB]
      exact mem_filter.2 ⟨hmem, hr⟩
  -- the light vectors on both sides, by (13.1) and the rectangle bound
  have hl : (0 : ℝ) ≤ L ^ (-20 : ℝ) := Real.rpow_nonneg hL0.le _
  have hν : (0 : ℝ) ≤ #P ^ 2 * L ^ (-(1 / 10 : ℝ)) :=
    mul_nonneg (pow_nonneg hn0.le 2) (Real.rpow_nonneg hL0.le _)
  have hK₀ : 2 ≤ Real.exp (L ^ (3 / 20 : ℝ)) := by
    have h1 : 1 ≤ L ^ (3 / 20 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have h2 := Real.add_one_le_exp (L ^ (3 / 20 : ℝ))
    linarith
  have hfinal : max C 0 * #P / √L * (4 * (CG * #P ^ 3 *
      (4 + 6 * Real.log (Real.exp (L ^ (3 / 20 : ℝ))))) +
        midBnd #P L CI CG (Real.exp (L ^ (3 / 20 : ℝ))) (L ^ (-20 : ℝ))) <
      (#P ^ 2 * L ^ (-(1 / 10 : ℝ))) ^ 2 := by
    rw [Real.log_exp, midBnd_eq]
    refine rows_final hn0 hL0 ?_
    have hC0 : 0 ≤ max C 0 := le_max_right _ _
    have h1 : 0 ≤ L ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hL0.le _
    have h2 : max C 0 * (16 * CG + midBnd 1 L CI CG (Real.exp (L ^ (3 / 20 : ℝ)))
        (L ^ (-20 : ℝ))) * L ^ (-(1 / 2 : ℝ)) ≤ max C 0 * (16 * CG + 1) * L ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC0) h1
    linarith
  have hlA := card_light_rows_lt hPL hCI hFD hGK hCG hK₀ hl hn0 hL0 hν hfinal hA hB hAB hIA' hy₀
  have hlB := card_light_rows_lt hPL hCI hFD hGK hCG hK₀ hl hn0 hL0 hν hfinal hB hA hAB.symm
    hIB' hx₀
  -- the heavy points
  obtain ⟨Ah, hAh⟩ : ∃ Ah : Finset K,
      Ah = A.filter fun x => ¬ ((#(rowCls hK A IA y₀ x) : ℝ) ≤ L ^ (-20 : ℝ) * #P) := ⟨_, rfl⟩
  obtain ⟨Bh, hBh⟩ : ∃ Bh : Finset K,
      Bh = B.filter fun y => ¬ ((#(rowCls hK B IB x₀ y) : ℝ) ≤ L ^ (-20 : ℝ) * #P) := ⟨_, rfl⟩
  have hAsplit : (#(A.filter fun x => (#(rowCls hK A IA y₀ x) : ℝ) ≤ L ^ (-20 : ℝ) * #P) : ℝ) +
      #Ah = #A := by
    rw [hAh]
    exact_mod_cast card_filter_add_card_filter_not _
  have hBsplit : (#(B.filter fun y => (#(rowCls hK B IB x₀ y) : ℝ) ≤ L ^ (-20 : ℝ) * #P) : ℝ) +
      #Bh = #B := by
    rw [hBh]
    exact_mod_cast card_filter_add_card_filter_not _
  have hAhA : Ah ⊆ A := by
    rw [hAh]
    exact filter_subset _ _
  have hBhB : Bh ⊆ B := by
    rw [hBh]
    exact filter_subset _ _
  have hAheavy : ∀ x ∈ Ah, L ^ (-20 : ℝ) * #P < #(rowCls hK A IA y₀ x) := by
    intro x hx
    rw [hAh] at hx
    exact not_le.1 (mem_filter.1 hx).2
  have hBheavy : ∀ y ∈ Bh, L ^ (-20 : ℝ) * #P < #(rowCls hK B IB x₀ y) := by
    intro y hy
    rw [hBh] at hy
    exact not_le.1 (mem_filter.1 hy).2
  have hheavy : L ^ (-(1 / 500 : ℝ)) * #P ^ 2 ≤ (#Ah : ℝ) * #Bh := by
    have hal := Nat.cast_nonneg (α := ℝ)
      #(A.filter fun x => (#(rowCls hK A IA y₀ x) : ℝ) ≤ L ^ (-20 : ℝ) * #P)
    have hbl := Nat.cast_nonneg (α := ℝ)
      #(B.filter fun y => (#(rowCls hK B IB x₀ y) : ℝ) ≤ L ^ (-20 : ℝ) * #P)
    have hP2 : (0 : ℝ) < #P ^ 2 := pow_pos hn0 2
    have h1 := mul_lt_mul_of_pos_right harea' hP2
    have h2 := mul_nonneg hal hbl
    nlinarith
  -- the rectangles: pairs of heavy classes
  obtain ⟨R, hR⟩ : ∃ R : Finset (Finset K × Finset K),
      R = (Ah ×ˢ Bh).image fun m => (rowCls hK A IA y₀ m.1, rowCls hK B IB x₀ m.2) := ⟨_, rfl⟩
  have hmemR : ∀ ρ ∈ R, ∃ x ∈ Ah, ∃ y ∈ Bh,
      ρ = (rowCls hK A IA y₀ x, rowCls hK B IB x₀ y) := by
    intro ρ hρ
    rw [hR] at hρ
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hρ
    exact ⟨m.1, (mem_product.1 hm).1, m.2, (mem_product.1 hm).2, rfl⟩
  have hdisjR : ∀ ρ ∈ R, ∀ ρ' ∈ R, ρ ≠ ρ' → Disjoint (ρ.1 ×ˢ ρ.2) (ρ'.1 ×ˢ ρ'.2) := by
    intro ρ hρ ρ' hρ' hne
    obtain ⟨x, -, y, -, rfl⟩ := hmemR ρ hρ
    obtain ⟨x', -, y', -, rfl⟩ := hmemR ρ' hρ'
    rw [disjoint_product]
    by_contra hcon
    rw [not_or] at hcon
    exact hne (by rw [rowCls_eq_of_not_disjoint hcon.1, rowCls_eq_of_not_disjoint hcon.2])
  have hsumR : (#Ah : ℝ) * #Bh ≤ ∑ ρ ∈ R, (#ρ.1 * #ρ.2 : ℝ) := by
    have h1 : #(R.biUnion fun ρ => ρ.1 ×ˢ ρ.2) = ∑ ρ ∈ R, #(ρ.1 ×ˢ ρ.2) :=
      card_biUnion fun ρ hρ ρ' hρ' hne => hdisjR ρ hρ ρ' hρ' hne
    have h2 : Ah ×ˢ Bh ⊆ R.biUnion fun ρ => ρ.1 ×ˢ ρ.2 := by
      intro m hm
      refine mem_biUnion.2 ⟨(rowCls hK A IA y₀ m.1, rowCls hK B IB x₀ m.2), ?_, ?_⟩
      · rw [hR]
        exact mem_image_of_mem _ hm
      · exact mem_product.2 ⟨mem_rowCls_self (hAhA (mem_product.1 hm).1),
          mem_rowCls_self (hBhB (mem_product.1 hm).2)⟩
    have h3 := card_le_card h2
    rw [h1, card_product] at h3
    have h4 : ((#Ah * #Bh : ℕ) : ℝ) ≤ ((∑ ρ ∈ R, #(ρ.1 ×ˢ ρ.2) : ℕ) : ℝ) := by exact_mod_cast h3
    simp only [Nat.cast_mul, Nat.cast_sum, card_product] at h4
    exact h4
  -- at most `L^{20}` heavy classes on each side
  have hfew : ∀ (S S' : Finset K) (I : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)) (w₀ : K),
      S ⊆ P → S' ⊆ S → (∀ x ∈ S', L ^ (-20 : ℝ) * #P < #(rowCls hK S I w₀ x)) →
      (#(S'.image fun x => rowCls hK S I w₀ x) : ℝ) ≤ L ^ (20 : ℝ) := by
    intro S S' I w₀ hSP hS'S hheavy
    have h := card_mul_le_of_disjoint (S := S) (F := S'.image fun x => rowCls hK S I w₀ x)
      (t := L ^ (-20 : ℝ) * #P) ?_ ?_ ?_
    · have hSn : (#S : ℝ) ≤ #P := by exact_mod_cast card_le_card hSP
      have e : L ^ (-20 : ℝ) * L ^ (20 : ℝ) = 1 := by
        rw [← Real.rpow_add hL0]
        norm_num
      have hpos : 0 < L ^ (-20 : ℝ) * #P := mul_pos (Real.rpow_pos_of_pos hL0 _) hn0
      refine le_of_mul_le_mul_right ?_ hpos
      calc _ ≤ (#S : ℝ) := h
        _ ≤ #P := hSn
        _ = L ^ (20 : ℝ) * (L ^ (-20 : ℝ) * #P) := by
          rw [← mul_assoc, mul_comm (L ^ (20 : ℝ)), e, one_mul]
    · intro U hU
      obtain ⟨x, -, rfl⟩ := mem_image.1 hU
      exact rowCls_subset _ _ _ _
    · intro U hU U' hU' hne
      obtain ⟨x, -, rfl⟩ := mem_image.1 hU
      obtain ⟨x', -, rfl⟩ := mem_image.1 hU'
      by_contra hd
      exact hne (rowCls_eq_of_not_disjoint hd)
    · intro U hU
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hU
      exact (hheavy x hx).le
  have hRcard : (#R : ℝ) ≤ L ^ (40 : ℝ) := by
    have hsub : R ⊆ (Ah.image fun x => rowCls hK A IA y₀ x) ×ˢ
        (Bh.image fun y => rowCls hK B IB x₀ y) := by
      intro ρ hρ
      obtain ⟨x, hx, y, hy, rfl⟩ := hmemR ρ hρ
      exact mem_product.2 ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩
    have h1 := card_le_card hsub
    rw [card_product] at h1
    have h2 : (#R : ℝ) ≤ #(Ah.image fun x => rowCls hK A IA y₀ x) *
        #(Bh.image fun y => rowCls hK B IB x₀ y) := by exact_mod_cast h1
    have e : L ^ (40 : ℝ) = L ^ (20 : ℝ) * L ^ (20 : ℝ) := by
      rw [← Real.rpow_add hL0]
      norm_num
    rw [e]
    exact h2.trans (mul_le_mul (hfew A Ah IA y₀ hA hAhA hAheavy) (hfew B Bh IB x₀ hB hBhB hBheavy)
      (Nat.cast_nonneg _) (Real.rpow_nonneg hL0.le _))
  -- on a rectangle every cross order is constant
  have hcross : ∀ x ∈ A, ∀ y ∈ B, ∀ x₁ ∈ rowCls hK A IA y₀ x, ∀ x' ∈ rowCls hK A IA y₀ x,
      ∀ y₁ ∈ rowCls hK B IB x₀ y, ∀ y' ∈ rowCls hK B IB x₀ y, ∀ 𝔭 ∈ T, ∀ c : Fin 2,
      ordC hK 𝔭 c x' y' = ordC hK 𝔭 c x₁ y₁ := by
    intro x _ y _ x₁ hx₁ x' hx' y₁ hy₁ y' hy' 𝔭 h𝔭 c
    have hx₁A := rowCls_subset _ _ _ _ hx₁
    have hx'A := rowCls_subset _ _ _ _ hx'
    have hy₁B := rowCls_subset _ _ _ _ hy₁
    have hy'B := rowCls_subset _ _ _ _ hy'
    rcases hcover 𝔭 h𝔭 c with hi | hi
    · have hr := hIA' (𝔭, c) hi
      calc ordC hK 𝔭 c x' y' = ordC hK 𝔭 c x' y₀ := hr x' hx'A y' hy'B y₀ hy₀
        _ = ordC hK 𝔭 c x y₀ := (mem_rowCls.1 hx').2 (𝔭, c) hi
        _ = ordC hK 𝔭 c x₁ y₀ := ((mem_rowCls.1 hx₁).2 (𝔭, c) hi).symm
        _ = ordC hK 𝔭 c x₁ y₁ := hr x₁ hx₁A y₀ hy₀ y₁ hy₁B
    · have hr := hIB' (𝔭, c) hi
      calc ordC hK 𝔭 c x' y' = ordC hK 𝔭 c y' x' := ordC_comm _ _ _ _
        _ = ordC hK 𝔭 c y' x₀ := hr y' hy'B x' hx'A x₀ hx₀
        _ = ordC hK 𝔭 c y x₀ := (mem_rowCls.1 hy').2 (𝔭, c) hi
        _ = ordC hK 𝔭 c y₁ x₀ := ((mem_rowCls.1 hy₁).2 (𝔭, c) hi).symm
        _ = ordC hK 𝔭 c y₁ x₁ := hr y₁ hy₁B x₀ hx₀ x₁ hx₁A
        _ = ordC hK 𝔭 c x₁ y₁ := ordC_comm _ _ _ _
  -- the normalizations, at a pair of representatives
  obtain ⟨rep, hrep⟩ : ∃ rep : Finset K → K, ∀ S : Finset K, S.Nonempty → rep S ∈ S :=
    ⟨fun S => if h : S.Nonempty then h.choose else 0, fun S hS => by
      dsimp only
      rw [dite_eq_left hS]
      exact hS.choose_spec⟩
  have hrepR : ∀ ρ ∈ R, ∃ x ∈ A, ∃ y ∈ B, rep ρ.1 ∈ rowCls hK A IA y₀ x ∧
      rep ρ.2 ∈ rowCls hK B IB x₀ y ∧ ρ = (rowCls hK A IA y₀ x, rowCls hK B IB x₀ y) := by
    intro ρ hρ
    obtain ⟨x, hx, y, hy, rfl⟩ := hmemR ρ hρ
    exact ⟨x, hAhA hx, y, hBhB hy, hrep _ ⟨x, mem_rowCls_self (hAhA hx)⟩,
      hrep _ ⟨y, mem_rowCls_self (hBhB hy)⟩, rfl⟩
  have hconst : ∀ ρ ∈ R, ∀ x ∈ ρ.1, ∀ y ∈ ρ.2, ∀ 𝔭 ∈ T, ∀ c : Fin 2,
      ordC hK 𝔭 c x y = ordC hK 𝔭 c (rep ρ.1) (rep ρ.2) := by
    intro ρ hρ x' hx' y' hy' 𝔭 h𝔭 c
    obtain ⟨x, hx, y, hy, h1, h2, rfl⟩ := hrepR ρ hρ
    exact hcross x hx y hy _ h1 x' hx' _ h2 y' hy' 𝔭 h𝔭 c
  have hrepmem : ∀ ρ ∈ R, rep ρ.1 ∈ ρ.1 ∧ rep ρ.2 ∈ ρ.2 ∧ ρ.1 ⊆ A ∧ ρ.2 ⊆ B := by
    intro ρ hρ
    obtain ⟨x, -, y, -, h1, h2, rfl⟩ := hrepR ρ hρ
    exact ⟨h1, h2, rowCls_subset _ _ _ _, rowCls_subset _ _ _ _⟩
  obtain ⟨a, ha⟩ : ∃ a : Finset K × Finset K → HeightOneSpectrum (𝓞 K) → Fin 2 → K,
      a = fun ρ _ c => coordHom hK c (rep ρ.1) - coordHom hK c (rep ρ.2) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Finset K × Finset K → HeightOneSpectrum (𝓞 K) → Fin 2 → K,
      z = fun ρ _ c => coordHom hK c (rep ρ.2) := ⟨_, rfl⟩
  have hva : ∀ ρ 𝔭 c, 𝔭.valuation K (a ρ 𝔭 c) = ordC hK 𝔭 c (rep ρ.1) (rep ρ.2) := by
    intro ρ 𝔭 c
    rw [ha]
    rfl
  have hnorm : ∀ ρ ∈ R, ∀ 𝔭 ∈ T, ∀ c : Fin 2, a ρ 𝔭 c ≠ 0 ∧
      (∀ x ∈ ρ.1, NInt hK (a ρ) (z ρ) 𝔭 c x) ∧ (∀ y ∈ ρ.2, NInt hK (a ρ) (z ρ) 𝔭 c y) ∧
      ∀ x ∈ ρ.1, ∀ y ∈ ρ.2,
        𝔭.valuation K (coordHom hK c x - coordHom hK c y) = 𝔭.valuation K (a ρ 𝔭 c) := by
    intro ρ hρ 𝔭 h𝔭 c
    obtain ⟨hr1, hr2, hρA, hρB⟩ := hrepmem ρ hρ
    refine ⟨?_, fun x hx => ?_, fun y hy => ?_, fun x hx y hy => ?_⟩
    · rw [ha]
      exact sub_ne_zero.2 fun e =>
        disjoint_left.1 hAB (hρA hr1) (((coordHom hK c).injective e) ▸ hρB hr2)
    · show 𝔭.valuation K (coordHom hK c x - z ρ 𝔭 c) ≤ 𝔭.valuation K (a ρ 𝔭 c)
      rw [hva, hz]
      exact (hconst ρ hρ x hx (rep ρ.2) hr2 𝔭 h𝔭 c).le
    · show 𝔭.valuation K (coordHom hK c y - z ρ 𝔭 c) ≤ 𝔭.valuation K (a ρ 𝔭 c)
      rw [hva, hz]
      have e : coordHom hK c y - coordHom hK c (rep ρ.2) =
          (coordHom hK c y - coordHom hK c (rep ρ.1)) +
            (coordHom hK c (rep ρ.1) - coordHom hK c (rep ρ.2)) := by ring
      dsimp only
      rw [e]
      refine Valuation.map_add_le _ ?_ le_rfl
      exact ((ordC_comm 𝔭 c y (rep ρ.1)).trans (hconst ρ hρ (rep ρ.1) hr1 y hy 𝔭 h𝔭 c)).le
    · rw [hva]
      exact hconst ρ hρ x hx y hy 𝔭 h𝔭 c
  have hsubR : ∀ ρ ∈ R, ρ.1 ⊆ P ∧ ρ.2 ⊆ P := fun ρ hρ =>
    ⟨(hrepmem ρ hρ).2.2.1.trans hA, (hrepmem ρ hρ).2.2.2.trans hB⟩
  obtain ⟨ρ, hρ, hρarea, A', hA'sub, hA'half, hA'cls⟩ :=
    htest R a z hRcard hsubR hdisjR (hheavy.trans hsumR) hnorm d
  obtain ⟨hr1, hr2, hρA, hρB⟩ := hrepmem ρ hρ
  -- `A′` is a single class in the designated coordinates
  have e43 : (-40 - 3 : ℝ) = -43 := by norm_num
  rw [e43] at hρarea
  have hρ1pos : (0 : ℝ) < #ρ.1 := by
    have h43 : (0 : ℝ) < L ^ (-43 : ℝ) * #P ^ 2 :=
      mul_pos (Real.rpow_pos_of_pos hL0 _) (pow_pos hn0 2)
    have h := lt_of_lt_of_le h43 hρarea
    rcases Nat.eq_zero_or_pos #ρ.1 with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at h
      exact absurd h (lt_irrefl 0)
    · exact_mod_cast h0
  obtain ⟨x, hx⟩ : A'.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #A' := by linarith
    exact_mod_cast this
  have hclass := hA'cls x hx
  have hfull : A'.filter (fun x' => ∀ 𝔭 ∈ T, SameRes hK (a ρ) 𝔭 (d 𝔭) x x') = A' := by
    refine filter_true_of_mem fun x' hx' 𝔭 h𝔭 => ?_
    show 𝔭.valuation K (coordHom hK (d 𝔭) x' - coordHom hK (d 𝔭) x) <
      𝔭.valuation K (a ρ 𝔭 (d 𝔭))
    rw [hva]
    have ht := (hrect 𝔭 h𝔭).1 x (hρA (hA'sub hx)) x' (hρA (hA'sub hx')) (rep ρ.2) (hρB hr2)
    rw [hconst ρ hρ x (hA'sub hx) (rep ρ.2) hr2 𝔭 h𝔭 (d 𝔭), ordC_comm 𝔭 (d 𝔭) x x'] at ht
    exact ht
  rw [hfull] at hclass
  -- the product of the primes is at least `L^{C₀ + 45}`
  have hprod : L ^ (C₀ + 45) ≤ ∏ 𝔭 ∈ T, (resChar 𝔭.asIdeal : ℝ) := by
    calc L ^ (C₀ + 45) ≤ L ^ (ϵ * #T) := Real.rpow_le_rpow_of_exponent_le hL1 hb
      _ = ∏ _𝔭 ∈ T, L ^ ϵ := by
        rw [prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      _ ≤ ∏ 𝔭 ∈ T, (resChar 𝔭.asIdeal : ℝ) :=
        prod_le_prod₀ (fun _ _ => (Real.rpow_pos_of_pos hL0 _).le) hp
  have hρ2 : (#ρ.2 : ℝ) ≤ #P := by exact_mod_cast card_le_card (hsubR ρ hρ).2
  have h1 : L ^ (-43 : ℝ) * #P ≤ #ρ.1 := by
    have h := hρarea.trans (mul_le_mul_of_nonneg_left hρ2 (Nat.cast_nonneg (α := ℝ) #ρ.1))
    have h' : L ^ (-43 : ℝ) * #P * #P ≤ #ρ.1 * #P := by
      calc L ^ (-43 : ℝ) * #P * #P = L ^ (-43 : ℝ) * #P ^ 2 := by ring
        _ ≤ _ := h
    exact le_of_mul_le_mul_right h' hn0
  have h2 : (#A' : ℝ) ≤ #P * L ^ (-45 : ℝ) := by
    calc (#A' : ℝ) ≤ #P * L ^ C₀ / ∏ 𝔭 ∈ T, (resChar 𝔭.asIdeal : ℝ) := hclass
      _ ≤ #P * L ^ C₀ / L ^ (C₀ + 45) :=
        div_le_div_of_nonneg_left (mul_nonneg hn0.le (Real.rpow_nonneg hL0.le _))
          (Real.rpow_pos_of_pos hL0 _) hprod
      _ = #P * L ^ (-45 : ℝ) := by
        rw [mul_div_assoc, ← Real.rpow_sub hL0, show C₀ - (C₀ + 45) = (-45 : ℝ) by ring]
  have e : L ^ (-43 : ℝ) = L ^ (-45 : ℝ) * L ^ (2 : ℝ) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hL4 : (4 : ℝ) ≤ L ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  have hpos : 0 < L ^ (-45 : ℝ) * #P := mul_pos (Real.rpow_pos_of_pos hL0 _) hn0
  have h3 : L ^ (-45 : ℝ) * #P * L ^ (2 : ℝ) ≤ L ^ (-45 : ℝ) * #P * 2 := by
    calc L ^ (-45 : ℝ) * #P * L ^ (2 : ℝ) = L ^ (-43 : ℝ) * #P := by rw [e]; ring
      _ ≤ #ρ.1 := h1
      _ ≤ 2 * #A' := hA'half
      _ ≤ 2 * (#P * L ^ (-45 : ℝ)) := by linarith
      _ = L ^ (-45 : ℝ) * #P * 2 := by ring
  have h4 := le_of_mul_le_mul_left h3 hpos
  linarith

end Rectangles

/-- **The joint test (12.1) for one list at a time**: the conclusion of `JointTest`, with its
quantifiers, written through `TestAt`. -/
theorem JointTest.testAt (h : JointTest) (Cd : ℝ) {C : ℝ} (hC : 1 ≤ C) :
    ∃ C₀ : ℝ, ∀ (B : ℝ) (m : ℕ), ∃ n₀ : ℕ,
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P →
      ∀ hK : ConjStable K, FewDistances Cd (P.image (algebraMap K ℂ)) →
      ∀ J : Finset (HeightOneSpectrum (𝓞 K)), #J ≤ m →
        Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) ↑J →
        (∀ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) ≤ Real.log (2 * #P) ^ B ∧
          Real.log (Ideal.absNorm 𝔭.asIdeal) ≤ Real.sqrt (Real.log (2 * #P) ^ (1 / 200 : ℝ))) →
        TestAt hK P J C C₀ :=
  h Cd C hC

end ArithmeticRigidity.AssertionB
