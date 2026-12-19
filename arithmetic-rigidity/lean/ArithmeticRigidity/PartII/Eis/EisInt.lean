import Mathlib
import ArithmeticRigidity.PartII.Reduction

/-!
# Part II for `ℤ[ω]`: the Eisenstein integers as a ring

Model: `EisInt := QuadraticAlgebra ℤ (-1) (-1)` (Mathlib's `QuadraticAlgebra R a b`, `ω² = a + bω`),
that is pairs `(re, im)` standing for `re + im·ω` with `ω² = -1 - ω`. Mathlib gives the commutative
ring, `star` (`star (x + yω) = (x - y) - yω`), and the multiplicative `norm`
(`x² - xy + y²`). Mathlib has no Euclidean structure on it (`Mathlib.NumberTheory.Zsqrtd` covers
`ℤ[√d]` only, and `Mathlib/NumberTheory/FLT/Three.lean` works in `𝓞 K` for an abstract cyclotomic
field); it is proved here (`EisInt.instEuclideanDomain`).

The API mirrors the names of `Zsqrtd`/`GaussianInt` that the `ℤ[i]` files use (`norm_mul`,
`norm_conj`, `norm_eq_mul_conj`, `norm_eq_one_iff`, `toComplex`, …), so that those files can be
ported by substitution.

No `sorry`, no `axiom`.
-/

namespace ArithmeticRigidity.PartII.Eis

/-- The Eisenstein integers `ℤ[ω]`, `ω² + ω + 1 = 0`; `⟨x, y⟩` is `x + yω`. -/
abbrev EisInt : Type := QuadraticAlgebra ℤ (-1) (-1)

namespace EisInt


theorem norm_def (z : EisInt) : z.norm = z.re ^ 2 - z.re * z.im + z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]; ring

theorem four_mul_norm (z : EisInt) : 4 * z.norm = (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 := by
  rw [norm_def]; ring

theorem norm_nonneg (z : EisInt) : 0 ≤ z.norm := by
  have := four_mul_norm z
  nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]

theorem norm_eq_zero {z : EisInt} : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h4 := four_mul_norm z
    rw [h] at h4
    have him : z.im = 0 := by
      have : z.im ^ 2 = 0 := by nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]
      exact (pow_eq_zero_iff two_ne_zero).mp this
    have hre : z.re = 0 := by
      have : (2 * z.re - z.im) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]
      have := (pow_eq_zero_iff two_ne_zero).mp this
      omega
    exact QuadraticAlgebra.ext hre him
  · rintro rfl; simp

theorem norm_pos {z : EisInt} : 0 < z.norm ↔ z ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, norm_eq_zero]
  exact ⟨fun h => h.2, fun h => ⟨norm_nonneg z, h⟩⟩

theorem norm_mul (z w : EisInt) : (z * w).norm = z.norm * w.norm := map_mul _ z w

theorem norm_conj (z : EisInt) : (star z).norm = z.norm := QuadraticAlgebra.norm_star z

theorem norm_eq_mul_conj (z : EisInt) : (z.norm : EisInt) = z * star z := by
  have := QuadraticAlgebra.algebraMap_norm_eq_mul_star z
  rw [← this]; rfl

theorem norm_intCast (n : ℤ) : (n : EisInt).norm = n * n := by
  rw [QuadraticAlgebra.norm_intCast]; simp [sq]

theorem norm_natCast (n : ℕ) : (n : EisInt).norm = n * n := by
  rw [QuadraticAlgebra.norm_natCast]; simp [sq]

theorem re_sub (z w : EisInt) : (z - w).re = z.re - w.re := rfl

theorem im_sub (z w : EisInt) : (z - w).im = z.im - w.im := rfl

theorem intCast_mul_re (n : ℤ) (z : EisInt) : ((n : EisInt) * z).re = n * z.re := by simp

theorem intCast_mul_im (n : ℤ) (z : EisInt) : ((n : EisInt) * z).im = n * z.im := by simp

/-- An integer divides `z` if and only if it divides both coordinates. -/
theorem intCast_dvd (n : ℤ) (z : EisInt) : (n : EisInt) ∣ z ↔ n ∣ z.re ∧ n ∣ z.im := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨⟨w.re, by simp⟩, ⟨w.im, by simp⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a, b⟩, by ext <;> simp [ha, hb]⟩

theorem intCast_dvd_intCast (a b : ℤ) : (a : EisInt) ∣ b ↔ a ∣ b := by
  rw [intCast_dvd]
  simp

theorem norm_eq_one_iff {z : EisInt} : z.norm = 1 ↔ IsUnit z := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff]
  constructor
  · exact Or.inl
  · rintro (h | h)
    · exact h
    · have := norm_nonneg z; omega

/-- The six units: an element of norm one is `±1`, `±ω` or `±(1 + ω)`. -/
theorem eq_of_norm_eq_one {z : EisInt} (h : z.norm = 1) :
    (z.re = 1 ∧ z.im = 0) ∨ (z.re = -1 ∧ z.im = 0) ∨ (z.re = 0 ∧ z.im = 1) ∨
      (z.re = 0 ∧ z.im = -1) ∨ (z.re = 1 ∧ z.im = 1) ∨ (z.re = -1 ∧ z.im = -1) := by
  have h4 := four_mul_norm z
  rw [h] at h4
  have hb : z.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * z.re - z.im)]
  have hb1 : -1 ≤ z.im ∧ z.im ≤ 1 := by constructor <;> nlinarith
  have ha : (2 * z.re - z.im) ^ 2 ≤ 4 := by nlinarith [sq_nonneg z.im]
  have ha1 : -2 ≤ 2 * z.re - z.im ∧ 2 * z.re - z.im ≤ 2 := by constructor <;> nlinarith
  obtain ⟨h1, h2⟩ := hb1
  obtain ⟨h3, h5⟩ := ha1
  have hre : -1 ≤ z.re ∧ z.re ≤ 1 := by constructor <;> omega
  obtain ⟨h6, h7⟩ := hre
  rw [norm_def] at h
  interval_cases hx : z.re <;> interval_cases hy : z.im <;> simp_all

/-! ### The embedding into `ℂ` -/

theorem omega_mul_self : (ω : ℂ) * ω = (-1 : ℤ) • (1 : ℂ) + (-1 : ℤ) • ω := by
  have h3 : (Real.sqrt 3 : ℝ) * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [ω]; nlinarith
  · simp [ω]; ring

/-- The embedding `ℤ[ω] → ℂ`, `x + yω ↦ x + y·ω`. -/
noncomputable def toComplex : EisInt →+* ℂ :=
  (QuadraticAlgebra.lift ⟨ω, omega_mul_self⟩ : EisInt →ₐ[ℤ] ℂ).toRingHom

theorem toComplex_def (z : EisInt) : toComplex z = (z.re : ℂ) + (z.im : ℂ) * ω := by
  simp [toComplex]

theorem toComplex_mem (z : EisInt) : toComplex z ∈ triLattice := ⟨z.re, z.im, toComplex_def z⟩

theorem N_toComplex (z : EisInt) : N (toComplex z) = (z.norm : ℝ) := by
  rw [toComplex_def, N_tri, norm_def]; push_cast; ring

theorem toComplex_eq_zero {z : EisInt} : toComplex z = 0 ↔ z = 0 := by
  rw [← N_eq_zero, N_toComplex]
  exact_mod_cast norm_eq_zero

theorem toComplex_injective : Function.Injective toComplex :=
  (injective_iff_map_eq_zero toComplex).mpr fun _ => toComplex_eq_zero.mp

theorem exists_of_mem_triLattice {z : ℂ} (h : z ∈ triLattice) : ∃ w : EisInt, toComplex w = z := by
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨⟨a, b⟩, toComplex_def _⟩

theorem range_toComplex : Set.range toComplex = triLattice :=
  Set.ext fun _ => ⟨fun ⟨w, hw⟩ => hw ▸ toComplex_mem w, fun h => exists_of_mem_triLattice h⟩

theorem toComplex_star (z : EisInt) : toComplex (star z) = (starRingEnd ℂ) (toComplex z) := by
  rw [toComplex_def, toComplex_def]
  apply Complex.ext <;> simp [ω] <;> ring

/-! ### Euclidean division -/

/-- Rounding division of integers: `2 |a - n·rdiv a n| ≤ n`. -/
def rdiv (a n : ℤ) : ℤ := (2 * a + n) / (2 * n)

theorem rdiv_spec (a : ℤ) {n : ℤ} (hn : 0 < n) :
    -n ≤ 2 * (a - n * rdiv a n) ∧ 2 * (a - n * rdiv a n) < n := by
  unfold rdiv
  have h1 := Int.emod_add_mul_ediv (2 * a + n) (2 * n)
  have h2 := Int.emod_nonneg (2 * a + n) (by omega : 2 * n ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * a + n) (by omega : 0 < 2 * n)
  constructor <;> nlinarith

instance : Div EisInt := ⟨fun x y => ⟨rdiv (x * star y).re y.norm, rdiv (x * star y).im y.norm⟩⟩

instance : Mod EisInt := ⟨fun x y => x - y * (x / y)⟩

theorem div_def (x y : EisInt) :
    x / y = ⟨rdiv (x * star y).re y.norm, rdiv (x * star y).im y.norm⟩ := rfl

theorem mod_def (x y : EisInt) : x % y = x - y * (x / y) := rfl

theorem norm_mod_lt (x : EisInt) {y : EisInt} (hy : y ≠ 0) : (x % y).norm < y.norm := by
  have hn : 0 < y.norm := norm_pos.mpr hy
  set n := y.norm with hn'
  set q := x / y with hq
  have key : (x % y) * star y = x * star y - (n : EisInt) * q := by
    rw [mod_def, sub_mul, mul_right_comm, ← norm_eq_mul_conj]
  have hnorm : (x % y).norm * n = (x * star y - (n : EisInt) * q).norm := by
    rw [← key, norm_mul, norm_conj]
  obtain ⟨a1, a2⟩ := rdiv_spec (x * star y).re hn
  obtain ⟨b1, b2⟩ := rdiv_spec (x * star y).im hn
  have hre : (x * star y - (n : EisInt) * q).re = (x * star y).re - n * rdiv (x * star y).re n := by
    rw [re_sub, intCast_mul_re]; rfl
  have him : (x * star y - (n : EisInt) * q).im = (x * star y).im - n * rdiv (x * star y).im n := by
    rw [im_sub, intCast_mul_im]; rfl
  rw [norm_def (x * star y - (n : EisInt) * q), hre, him] at hnorm
  set u := (x * star y).re - n * rdiv (x * star y).re n
  set v := (x * star y).im - n * rdiv (x * star y).im n
  have hu : 4 * u ^ 2 ≤ n ^ 2 := by nlinarith
  have hv : 4 * v ^ 2 ≤ n ^ 2 := by nlinarith
  have huv : -(4 * (u * v)) ≤ n ^ 2 := by nlinarith
  have : (x % y).norm * n < n * n := by nlinarith
  exact lt_of_mul_lt_mul_right this hn.le

theorem natAbs_norm_mod_lt (x : EisInt) {y : EisInt} (hy : y ≠ 0) :
    (x % y).norm.natAbs < y.norm.natAbs := by
  have := norm_mod_lt x hy
  have := norm_nonneg (x % y)
  omega

theorem norm_le_norm_mul_left (x : EisInt) {y : EisInt} (hy : y ≠ 0) :
    x.norm.natAbs ≤ (x * y).norm.natAbs := by
  rw [norm_mul, Int.natAbs_mul]
  exact le_mul_of_one_le_right (Nat.zero_le _) (Int.natAbs_pos.mpr fun h => hy (norm_eq_zero.mp h))

instance instNontrivial : Nontrivial EisInt := inferInstance

instance instEuclideanDomain : EuclideanDomain EisInt :=
  { QuadraticAlgebra.instCommRing, instNontrivial with
    quotient := (· / ·)
    remainder := (· % ·)
    quotient_zero := fun x => by
      rw [div_def]; ext <;> simp [rdiv]
    quotient_mul_add_remainder_eq := fun x y => by
      show y * (x / y) + x % y = x
      rw [mod_def]; ring
    r := _
    r_wellFounded := (measure (Int.natAbs ∘ QuadraticAlgebra.norm)).wf
    remainder_lt := fun x _ hy => natAbs_norm_mod_lt x hy
    mul_left_not_lt := fun a b hb0 => not_lt_of_ge <| norm_le_norm_mul_left a hb0 }

example : (EuclideanDomain.toCommRing : CommRing EisInt) = QuadraticAlgebra.instCommRing := rfl

end EisInt

end ArithmeticRigidity.PartII.Eis
