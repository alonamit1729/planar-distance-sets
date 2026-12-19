/-
Part II of the paper (`arithmetic-rigidity/hexagon/part2.tex`, labels `ds:`): dense subsets of
the square and triangular lattices.

This file contains

1. the statement of the Main Theorem of Part II (`ds:thm:main`) for `ℤ[i]` and `ℤ[ω]`
   (`MainTheoremGauss`, `MainTheoremEisenstein`); the proofs are `sorry`, tagged `PART-II`;
2. the elementary part of Section 2 (`ds:sec:red`, "Notation and the reduction to norms"):
   the norm, `Φ_n`, `r(n)`, the set of norms `𝒩` and its counting function `𝒩(X)`, the numbers
   `T_n`, the identity `D(S) = #{n ≥ 1 : T_n > 0}`, the remark that only `n ≤ 4R²` occur, and
   invariance under translations and units;
3. the link to `DenseSubsetBound` (`Inputs.lean`): the Main Theorem for `ℤ[i]` (resp. `ℤ[ω]`)
   implies the statement inside `DenseSubsetBound κ` for every `K : CField` with `K.K = Qi`
   and `κ K = cSq` (resp. `K.K = Qω`, `κ K = cTri`). No `sorry` in this part.

Stated but not proved (as `Prop`s `ReductionLemma`, `HalberstamRichertLemma`, nothing asserted):
the two numbered statements of Section 2, Lemma `ds:lem:red` (Reduction; its proof is Fourier
analysis on the torus `ℂ/𝒪`) and Lemma `ds:lem:HR` (a consequence of the Halberstam–Richert
inequality, Mertens' theorem in progressions and the Landau/Bernays asymptotic formula).
Neither is elementary.
-/
import ArithmeticRigidity.Inputs
import ArithmeticRigidity.Geometry

namespace ArithmeticRigidity

namespace PartII

open Complex

/-! ## The lattices and the Main Theorem -/

/-- The square lattice `ℤ[i]`. (The triangular lattice `ℤ[ω]` is `triLattice`, `Defs.lean`.) -/
def gaussLattice : Set ℂ := {z | ∃ a b : ℤ, z = a + b * I}

/-- The lattice disc `𝒪 ∩ {z : |z| ≤ R}`. -/
def latticeDisc (L : Set ℂ) (R : ℝ) : Set ℂ := {z | z ∈ L ∧ ‖z‖ ≤ R}

/-- The Main Theorem of Part II (`ds:thm:main`) for a lattice `L` with constant `c`, in the
paper's order of quantifiers: for all `δ, τ > 0` there is `R₀` such that for all `R ≥ R₀` and
every `S ⊆ L ∩ {|z| ≤ R}` with `|S| ≥ δ |L ∩ {|z| ≤ R}|` we have
`D(S) ≥ (1 - τ) c |S| / √(log |S|)`. (The discs are finite, `latticeDisc_gauss_finite` and
`latticeDisc_tri_finite`, so `Set.ncard` is the number of points.) -/
def MainTheoremFor (L : Set ℂ) (c : ℝ) : Prop :=
  ∀ δ τ : ℝ, 0 < δ → 0 < τ → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ S : Finset ℂ,
    (S : Set ℂ) ⊆ latticeDisc L R → δ * (latticeDisc L R).ncard ≤ S.card →
      (1 - τ) * c * S.card / Real.sqrt (Real.log S.card) ≤ D S

/-- `ds:thm:main` for `𝒪 = ℤ[i]`, `c_𝒪 = c_□`. -/
def MainTheoremGauss : Prop := MainTheoremFor gaussLattice cSq

/-- `ds:thm:main` for `𝒪 = ℤ[ω]`, `c_𝒪 = c_△`. -/
def MainTheoremEisenstein : Prop := MainTheoremFor triLattice cTri

theorem partII_main_gauss : MainTheoremGauss := by
  sorry -- PART-II: ds:thm:main (Sections 3 to 8), not yet formalized

theorem partII_main_eisenstein : MainTheoremEisenstein := by
  sorry -- PART-II: ds:thm:main (Sections 3 to 8), not yet formalized

/-! ## Counting the points of a lattice disc -/

/-- The lattice has integer coordinates `(a, b)` that are bounded by twice the absolute value. -/
def BoxCoords (L : Set ℂ) : Prop :=
  ∃ f : ℤ × ℤ → ℂ, ∀ z ∈ L, ∃ a b : ℤ, z = f (a, b) ∧ |(a : ℝ)| ≤ 2 * ‖z‖ ∧ |(b : ℝ)| ≤ 2 * ‖z‖

theorem boxCoords_gauss : BoxCoords gaussLattice := by
  refine ⟨fun p => p.1 + p.2 * I, ?_⟩
  rintro z ⟨a, b, rfl⟩
  refine ⟨a, b, rfl, ?_, ?_⟩
  · have h := Complex.abs_re_le_norm ((a : ℂ) + b * I)
    simp at h
    linarith [norm_nonneg ((a : ℂ) + b * I)]
  · have h := Complex.abs_im_le_norm ((a : ℂ) + b * I)
    simp at h
    linarith [norm_nonneg ((a : ℂ) + b * I)]

theorem boxCoords_tri : BoxCoords triLattice := by
  refine ⟨fun p => p.1 + p.2 * ω, ?_⟩
  rintro z ⟨a, b, rfl⟩
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hre := Complex.abs_re_le_norm ((a : ℂ) + b * ω)
  have him := Complex.abs_im_le_norm ((a : ℂ) + b * ω)
  have e1 : ((a : ℂ) + b * ω).re = a - b / 2 := by simp [ω]; ring
  have e2 : ((a : ℂ) + b * ω).im = b * (Real.sqrt 3 / 2) := by simp [ω]
  rw [e1] at hre
  rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 3 / 2)] at him
  have hb : |(b : ℝ)| ≤ 2 * ‖(a : ℂ) + b * ω‖ := by
    nlinarith [abs_nonneg (b : ℝ), norm_nonneg ((a : ℂ) + b * ω)]
  refine ⟨a, b, rfl, ?_, hb⟩
  have hb' : |(b : ℝ)| / 2 ≤ ‖(a : ℂ) + b * ω‖ := by
    nlinarith [abs_nonneg (b : ℝ), norm_nonneg ((a : ℂ) + b * ω)]
  have : |(a : ℝ)| ≤ |(a : ℝ) - b / 2| + |(b : ℝ)| / 2 := by
    have := abs_add_le ((a : ℝ) - b / 2) (b / 2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    simpa using this
  linarith

/-- A lattice disc of radius `R` lies in the image of a box of `(4R + 1)²` integer points. -/
theorem exists_finset_latticeDisc {L : Set ℂ} (hL : BoxCoords L) (R : ℝ) :
    ∃ F : Finset ℂ, latticeDisc L R ⊆ F ∧ (0 ≤ R → (F.card : ℝ) ≤ (4 * R + 1) ^ 2) := by
  obtain ⟨f, hf⟩ := hL
  set m : ℤ := ⌊2 * R⌋ with hm
  refine ⟨((Finset.Icc (-m) m) ×ˢ (Finset.Icc (-m) m)).image f, ?_, ?_⟩
  · rintro z ⟨hz, hzR⟩
    obtain ⟨a, b, rfl, ha, hb⟩ := hf z hz
    have key : ∀ c : ℤ, |(c : ℝ)| ≤ 2 * ‖f (a, b)‖ → c ∈ Finset.Icc (-m) m := by
      intro c hc
      have h1 : |(c : ℝ)| ≤ 2 * R := by linarith
      have h2 : ((|c| : ℤ) : ℝ) ≤ 2 * R := by push_cast; exact h1
      have h3 : |c| ≤ m := Int.le_floor.mpr h2
      rw [Finset.mem_Icc]
      exact abs_le.mp h3
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
    exact ⟨(a, b), ⟨key a ha, key b hb⟩, rfl⟩
  · intro hR
    have hm0 : 0 ≤ m := Int.floor_nonneg.mpr (by linarith)
    have hmR : (m : ℝ) ≤ 2 * R := Int.floor_le _
    have hc : ((Finset.Icc (-m) m).card : ℝ) = 2 * m + 1 := by
      rw [Int.card_Icc]
      have : ((m + 1 - -m).toNat : ℤ) = 2 * m + 1 := by
        rw [Int.toNat_of_nonneg (by linarith)]; ring
      exact_mod_cast this
    calc ((((Finset.Icc (-m) m) ×ˢ (Finset.Icc (-m) m)).image f).card : ℝ)
        ≤ (((Finset.Icc (-m) m) ×ˢ (Finset.Icc (-m) m)).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
      _ = (2 * m + 1) ^ 2 := by rw [Finset.card_product]; push_cast; rw [hc]; ring
      _ ≤ (4 * R + 1) ^ 2 := by
          have : (0 : ℝ) ≤ m := by exact_mod_cast hm0
          nlinarith

theorem latticeDisc_finite {L : Set ℂ} (hL : BoxCoords L) (R : ℝ) : (latticeDisc L R).Finite := by
  obtain ⟨F, hF, -⟩ := exists_finset_latticeDisc hL R
  exact F.finite_toSet.subset hF

theorem latticeDisc_gauss_finite (R : ℝ) : (latticeDisc gaussLattice R).Finite :=
  latticeDisc_finite boxCoords_gauss R

theorem latticeDisc_tri_finite (R : ℝ) : (latticeDisc triLattice R).Finite :=
  latticeDisc_finite boxCoords_tri R

theorem ncard_latticeDisc_le {L : Set ℂ} (hL : BoxCoords L) {R : ℝ} (hR : 0 ≤ R) :
    ((latticeDisc L R).ncard : ℝ) ≤ (4 * R + 1) ^ 2 := by
  obtain ⟨F, hF, hc⟩ := exists_finset_latticeDisc hL R
  have h : (latticeDisc L R).ncard ≤ F.card := by
    rw [← Set.ncard_coe_finset F]
    exact Set.ncard_le_ncard hF F.finite_toSet
  exact le_trans (by exact_mod_cast h) (hc hR)

theorem card_le_of_subset_latticeDisc {L : Set ℂ} (hL : BoxCoords L) {R : ℝ} (hR : 0 ≤ R)
    {S : Finset ℂ} (hS : (S : Set ℂ) ⊆ latticeDisc L R) : (S.card : ℝ) ≤ (4 * R + 1) ^ 2 := by
  obtain ⟨F, hF, hc⟩ := exists_finset_latticeDisc hL R
  have h : S.card ≤ F.card := Finset.card_le_card (by exact_mod_cast hS.trans hF)
  exact le_trans (by exact_mod_cast h) (hc hR)

/-! ## The link to `DenseSubsetBound` -/

/-- A field of the paper has degree at least `2`, because it is not real. -/
theorem two_le_degree (K : CField) : 2 ≤ K.degree := by
  have := K.finite
  have hpos : 0 < Module.finrank ℚ K.K := Module.finrank_pos
  have hne : Module.finrank ℚ K.K ≠ 1 := by
    intro h
    have hbot : K.K = ⊥ := IntermediateField.finrank_eq_one_iff.mp h
    obtain ⟨z, hz, him⟩ := K.not_real
    rw [hbot, IntermediateField.mem_bot] at hz
    obtain ⟨q, rfl⟩ := hz
    exact him (by simp)
  unfold CField.degree
  omega

/-- The Main Theorem for a lattice `L` gives the statement inside `DenseSubsetBound` for every
field whose boxes of integers lie in the discs of `L`. The density hypothesis `δ R^[K:ℚ] ≤ |S|`
is turned into the paper's hypothesis `|S| ≥ δ' |L ∩ {|z| ≤ R}|` with `δ' = δ / 25`, by
`|L ∩ {|z| ≤ R}| ≤ (4R + 1)² ≤ 25 R²` for `R ≥ 1`; and `|S| ≥ n₁` forces `R ≥ max(R₀, 1)`. -/
theorem denseBound_of_mainTheoremFor {L : Set ℂ} {c : ℝ} (hL : BoxCoords L)
    (h : MainTheoremFor L c) (K : CField) (hK : ∀ R : ℝ, intBox K.K R ⊆ latticeDisc L R)
    (δ τ : ℝ) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ n₁ : ℕ, ∀ (R : ℝ) (S : Finset ℂ), 0 < R →
      (S : Set ℂ) ⊆ intBox K.K R → n₁ ≤ S.card → δ * R ^ K.degree ≤ S.card →
        (1 - τ) * c * S.card / Real.sqrt (Real.log S.card) ≤ D S := by
  obtain ⟨R₀, hR₀⟩ := h (δ / 25) τ (by positivity) hτ
  set M : ℝ := max R₀ 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  refine ⟨⌈(4 * M + 1) ^ 2⌉₊ + 1, ?_⟩
  intro R S hR hS hn hd
  have hSL : (S : Set ℂ) ⊆ latticeDisc L R := hS.trans (hK R)
  have hcard := card_le_of_subset_latticeDisc hL hR.le hSL
  have hlt : (4 * M + 1) ^ 2 < (S.card : ℝ) := by
    have h1 : (4 * M + 1) ^ 2 ≤ (⌈(4 * M + 1) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈(4 * M + 1) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ S.card := by exact_mod_cast hn
    push_cast at h2
    linarith
  have hMR : M < R := by
    by_contra hcon
    have hcon : R ≤ M := not_lt.mp hcon
    have : (4 * R + 1) ^ 2 ≤ (4 * M + 1) ^ 2 := by gcongr
    linarith
  have hR1 : 1 ≤ R := by linarith
  have hRR₀ : R₀ ≤ R := le_trans (le_max_left _ _) hMR.le
  apply hR₀ R hRR₀ S hSL
  have h1 := ncard_latticeDisc_le hL hR.le
  have h2 : (4 * R + 1) ^ 2 ≤ 25 * R ^ 2 := by nlinarith
  have h3 : R ^ 2 ≤ R ^ K.degree := pow_le_pow_right₀ hR1 (two_le_degree K)
  calc δ / 25 * ((latticeDisc L R).ncard : ℝ) ≤ δ / 25 * (25 * R ^ K.degree) := by
        gcongr; linarith
    _ = δ * R ^ K.degree := by ring
    _ ≤ S.card := hd

/-! ## The integers of `ℚ(i)` and `ℚ(ω)` -/

theorem exists_int_of_isIntegral_ratCast {q : ℚ} (h : IsIntegral ℤ (q : ℂ)) :
    ∃ m : ℤ, q = m := by
  have h' : IsIntegral ℤ q := by
    have : IsIntegral ℤ (algebraMap ℚ ℂ q) := by simpa using h
    exact (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)).mp this
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp h'
  exact ⟨m, by simpa using hm.symm⟩

theorem sq_mod_four (x : ℤ) : (x % 2 = 0 ∧ x ^ 2 % 4 = 0) ∨ (x % 2 = 1 ∧ x ^ 2 % 4 = 1) := by
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · left
    obtain ⟨a, rfl⟩ : ∃ a, x = 2 * a := ⟨x / 2, by omega⟩
    refine ⟨h, ?_⟩
    have : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
    rw [this]
    generalize a ^ 2 = t
    omega
  · right
    obtain ⟨a, rfl⟩ : ∃ a, x = 2 * a + 1 := ⟨x / 2, by omega⟩
    refine ⟨h, ?_⟩
    have : (2 * a + 1) ^ 2 = 4 * (a ^ 2 + a) + 1 := by ring
    rw [this]
    generalize a ^ 2 + a = t
    omega

theorem I_mem : I ∈ Qi := IntermediateField.mem_adjoin_simple_self ℚ I

theorem I_integral_rat : IsIntegral ℚ I :=
  IsIntegral.of_pow (n := 2) (by norm_num) (by rw [I_sq]; exact isIntegral_one.neg)

theorem I_integral : IsIntegral ℤ I :=
  IsIntegral.of_pow (n := 2) (by norm_num) (by rw [I_sq]; exact isIntegral_one.neg)

theorem ω_integral_int : IsIntegral ℤ ω := by
  have h : ω ^ 3 = 1 := by linear_combination (ω - 1) * ω_sq
  exact IsIntegral.of_pow (n := 3) (by norm_num) (h ▸ isIntegral_one)

theorem intCast_integral (c : ℤ) : IsIntegral ℤ (c : ℂ) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := c))

/-- Every element of `ℚ(i)` is `p + q i` with `p, q` rational. -/
theorem exists_rat_of_mem_Qi {z : ℂ} (hz : z ∈ Qi) : ∃ p q : ℚ, z = p + q * I := by
  have hz' : z ∈ Algebra.adjoin ℚ {I} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic I_integral_rat.isAlgebraic]
    exact hz
  clear hz
  induction hz' using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact ⟨0, 1, by simp [hx]⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, q, rfl⟩ := hx
    obtain ⟨p', q', rfl⟩ := hy
    exact ⟨p + p', q + q', by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, q, rfl⟩ := hx
    obtain ⟨p', q', rfl⟩ := hy
    exact ⟨p * p' - q * q', p * q' + q * p', by
      push_cast; linear_combination (q : ℂ) * q' * I_sq⟩

/-- The integers of `ℚ(i)` are the Gaussian integers: an element of `ℚ(i)` that is integral
over `ℤ` is `a + b i` with `a, b ∈ ℤ`. -/
theorem mem_gaussLattice_of_isIntegral {z : ℂ} (hz : z ∈ Qi) (hi : IsIntegral ℤ z) :
    z ∈ gaussLattice := by
  obtain ⟨p, q, rfl⟩ := exists_rat_of_mem_Qi hz
  have hc : IsIntegral ℤ ((starRingEnd ℂ) ((p : ℂ) + q * I)) :=
    map_isIntegral_int (starRingEnd ℂ) hi
  have hconj : (starRingEnd ℂ) ((p : ℂ) + q * I) = (p : ℂ) + q * (-I) := by simp
  rw [hconj] at hc
  obtain ⟨m, hm⟩ := exists_int_of_isIntegral_ratCast (q := 2 * p) (by
    have := hi.add hc
    convert this using 1
    push_cast; ring)
  obtain ⟨k, hk⟩ := exists_int_of_isIntegral_ratCast (q := 2 * q) (by
    have := ((hi.sub hc).mul I_integral).neg
    convert this using 1
    push_cast; linear_combination (2 * (q : ℂ)) * I_sq)
  obtain ⟨n, hn⟩ := exists_int_of_isIntegral_ratCast (q := p ^ 2 + q ^ 2) (by
    have := hi.mul hc
    convert this using 1
    push_cast; linear_combination (q : ℂ) ^ 2 * I_sq)
  have e : m ^ 2 + k ^ 2 = 4 * n := by
    have : (m : ℚ) ^ 2 + (k : ℚ) ^ 2 = 4 * n := by rw [← hm, ← hk, ← hn]; ring
    exact_mod_cast this
  have hpar : m % 2 = 0 ∧ k % 2 = 0 := by
    rcases sq_mod_four m with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases sq_mod_four k with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      generalize m ^ 2 = M at * <;> generalize k ^ 2 = K at * <;> omega
  obtain ⟨a, rfl⟩ : ∃ a, m = 2 * a := ⟨m / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, k = 2 * b := ⟨k / 2, by omega⟩
  have hp : p = a := by push_cast at hm; linarith
  have hq : q = b := by push_cast at hk; linarith
  exact ⟨a, b, by rw [hp, hq]; push_cast; ring⟩

/-- The integers of `ℚ(ω)` are the Eisenstein integers `a + b ω`, `a, b ∈ ℤ`. -/
theorem mem_triLattice_of_isIntegral {z : ℂ} (hz : z ∈ Qω) (hi : IsIntegral ℤ z) :
    z ∈ triLattice := by
  obtain ⟨p, q, rfl⟩ := exists_rat_of_mem_Qω hz
  have hc : IsIntegral ℤ ((starRingEnd ℂ) ((p : ℂ) + q * ω)) :=
    map_isIntegral_int (starRingEnd ℂ) hi
  have hconj : (starRingEnd ℂ) ((p : ℂ) + q * ω) = (p : ℂ) + q * (-1 - ω) := by
    simp [ω_conj]
  rw [hconj] at hc
  have hω := ω_integral_int
  obtain ⟨m, hm⟩ := exists_int_of_isIntegral_ratCast (q := 2 * p - q) (by
    have := hi.add hc
    convert this using 1
    push_cast; ring)
  obtain ⟨k, hk⟩ := exists_int_of_isIntegral_ratCast (q := 3 * q) (by
    have := ((hi.sub hc).mul ((hω.add hω).add isIntegral_one)).neg
    convert this using 1
    push_cast; linear_combination (4 * (q : ℂ)) * ω_sq)
  obtain ⟨n, hn⟩ := exists_int_of_isIntegral_ratCast (q := p ^ 2 - p * q + q ^ 2) (by
    have := hi.mul hc
    convert this using 1
    push_cast; linear_combination (q : ℂ) ^ 2 * ω_sq)
  have e : 3 * m ^ 2 + k ^ 2 = 12 * n := by
    have : 3 * (m : ℚ) ^ 2 + (k : ℚ) ^ 2 = 12 * n := by rw [← hm, ← hk, ← hn]; ring
    exact_mod_cast this
  have h3 : (3 : ℤ) ∣ k := by
    have : (3 : ℤ) ∣ k ^ 2 := by
      generalize m ^ 2 = M at *; generalize k ^ 2 = K at *; omega
    exact Int.prime_three.dvd_of_dvd_pow this
  obtain ⟨j, rfl⟩ := h3
  have hq : q = j := by push_cast at hk; linarith
  have e' : m ^ 2 + 3 * j ^ 2 = 4 * n := by
    have : (3 * j) ^ 2 = 9 * j ^ 2 := by ring
    rw [this] at e
    linarith
  have hpar : (m + j) % 2 = 0 := by
    rcases sq_mod_four m with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases sq_mod_four j with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      generalize m ^ 2 = M at * <;> generalize j ^ 2 = J at * <;> omega
  obtain ⟨a, ha⟩ : ∃ a, m + j = 2 * a := ⟨(m + j) / 2, by omega⟩
  have hp : p = a := by
    have h1 : (m : ℚ) + j = 2 * a := by exact_mod_cast ha
    rw [hq] at hm
    linarith
  exact ⟨a, j, by rw [hp, hq]; push_cast; ring⟩

/-- The box of integers of `ℚ(i)` of radius `R` lies in the disc `ℤ[i] ∩ {|z| ≤ R}`. -/
theorem intBox_Qi_subset (R : ℝ) : intBox Qi R ⊆ latticeDisc gaussLattice R := by
  rintro z ⟨h, hi, hσ⟩
  refine ⟨mem_gaussLattice_of_isIntegral h hi, ?_⟩
  have := hσ (algebraMap Qi ℂ)
  exact this

/-- The box of integers of `ℚ(ω)` of radius `R` lies in the disc `ℤ[ω] ∩ {|z| ≤ R}`. -/
theorem intBox_Qω_subset (R : ℝ) : intBox Qω R ⊆ latticeDisc triLattice R := by
  rintro z ⟨h, hi, hσ⟩
  refine ⟨mem_triLattice_of_isIntegral h hi, ?_⟩
  have := hσ (algebraMap Qω ℂ)
  exact this

/-- Conversely the disc lies in the box: the two embeddings of `ℚ(i)` are the inclusion and
complex conjugation. So `intBox Qi R` is exactly the disc `{z ∈ ℤ[i] : |z| ≤ R}`. -/
theorem latticeDisc_gauss_subset_intBox (R : ℝ) : latticeDisc gaussLattice R ⊆ intBox Qi R := by
  rintro z ⟨⟨a, b, rfl⟩, hR⟩
  have hmem : (a : ℂ) + b * I ∈ Qi :=
    Qi.add_mem (intCast_mem Qi a) (Qi.mul_mem (intCast_mem Qi b) I_mem)
  refine ⟨hmem, (intCast_integral a).add ((intCast_integral b).mul I_integral), ?_⟩
  intro σ
  set j : Qi := ⟨I, I_mem⟩ with hj
  have hz : (⟨(a : ℂ) + b * I, hmem⟩ : Qi) = (a : Qi) + (b : Qi) * j := Subtype.ext (by simp [j])
  have hj2 : j ^ 2 = -1 := Subtype.ext (by simp [j])
  have hw : σ j ^ 2 = -1 := by rw [← map_pow, hj2]; simp
  have hcase : σ j = I ∨ σ j = -I := by
    have : (σ j - I) * (σ j + I) = 0 := by linear_combination hw - I_sq
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rw [hz, map_add, map_mul, map_intCast, map_intCast]
  rcases hcase with h | h <;> rw [h]
  · exact hR
  · have : (a : ℂ) + b * -I = (starRingEnd ℂ) ((a : ℂ) + b * I) := by simp
    rw [this, Complex.norm_conj]
    exact hR

theorem intBox_Qi_eq (R : ℝ) : intBox Qi R = latticeDisc gaussLattice R :=
  Set.Subset.antisymm (intBox_Qi_subset R) (latticeDisc_gauss_subset_intBox R)

/-- The two embeddings of `ℚ(ω)` are the inclusion and complex conjugation; `intBox Qω R` is
exactly the disc `{z ∈ ℤ[ω] : |z| ≤ R}`. -/
theorem latticeDisc_tri_subset_intBox (R : ℝ) : latticeDisc triLattice R ⊆ intBox Qω R := by
  rintro z ⟨⟨a, b, rfl⟩, hR⟩
  have hmem : (a : ℂ) + b * ω ∈ Qω :=
    Qω.add_mem (intCast_mem Qω a) (Qω.mul_mem (intCast_mem Qω b) ω_mem)
  refine ⟨hmem, (intCast_integral a).add ((intCast_integral b).mul ω_integral_int), ?_⟩
  intro σ
  set j : Qω := ⟨ω, ω_mem⟩ with hj
  have hz : (⟨(a : ℂ) + b * ω, hmem⟩ : Qω) = (a : Qω) + (b : Qω) * j := Subtype.ext (by simp [j])
  have hj2 : j ^ 2 = -1 - j := Subtype.ext (by simp [j, ω_sq])
  have hw : σ j ^ 2 = -1 - σ j := by rw [← map_pow, hj2]; simp
  have hcase : σ j = ω ∨ σ j = -1 - ω := by
    have : (σ j - ω) * (σ j - (-1 - ω)) = 0 := by linear_combination hw - ω_sq
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  rw [hz, map_add, map_mul, map_intCast, map_intCast]
  rcases hcase with h | h <;> rw [h]
  · exact hR
  · have : (a : ℂ) + b * (-1 - ω) = (starRingEnd ℂ) ((a : ℂ) + b * ω) := by simp [ω_conj]
    rw [this, Complex.norm_conj]
    exact hR

theorem intBox_Qω_eq (R : ℝ) : intBox Qω R = latticeDisc triLattice R :=
  Set.Subset.antisymm (intBox_Qω_subset R) (latticeDisc_tri_subset_intBox R)

/-! ## The Main Theorem gives the instances of `DenseSubsetBound` at `ℚ(i)` and `ℚ(ω)` -/

/-- The Main Theorem for `ℤ[i]` implies the statement inside `DenseSubsetBound κ` at every
`K : CField` with `K.K = Qi`, with `κ K = c_□`. -/
theorem denseSubsetBound_gauss (h : MainTheoremGauss) (K : CField) (hK : K.K = Qi)
    (δ τ : ℝ) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ n₁ : ℕ, ∀ (R : ℝ) (S : Finset ℂ), 0 < R →
      (S : Set ℂ) ⊆ intBox K.K R → n₁ ≤ S.card → δ * R ^ K.degree ≤ S.card →
        (1 - τ) * cSq * S.card / Real.sqrt (Real.log S.card) ≤ D S :=
  denseBound_of_mainTheoremFor boxCoords_gauss h K (fun R => hK ▸ intBox_Qi_subset R) δ τ hδ hτ

/-- The Main Theorem for `ℤ[ω]` implies the statement inside `DenseSubsetBound κ` at every
`K : CField` with `K.K = Qω`, with `κ K = c_△`. -/
theorem denseSubsetBound_eisenstein (h : MainTheoremEisenstein) (K : CField) (hK : K.K = Qω)
    (δ τ : ℝ) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ n₁ : ℕ, ∀ (R : ℝ) (S : Finset ℂ), 0 < R →
      (S : Set ℂ) ⊆ intBox K.K R → n₁ ≤ S.card → δ * R ^ K.degree ≤ S.card →
        (1 - τ) * cTri * S.card / Real.sqrt (Real.log S.card) ≤ D S :=
  denseBound_of_mainTheoremFor boxCoords_tri h K (fun R => hK ▸ intBox_Qω_subset R) δ τ hδ hτ

/-- The two Main Theorems give the conclusion of `DenseSubsetBound κ` at the fields `ℚ(i)` and
`ℚ(ω)`, for every `κ` with the values of `Gap`. -/
theorem denseSubsetBound_at_Qi_Qω (hG : MainTheoremGauss) (hE : MainTheoremEisenstein)
    (κ : CField → ℝ) (hκ : Gap κ) (K : CField) (hK : K.K = Qi ∨ K.K = Qω)
    (δ τ : ℝ) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ n₁ : ℕ, ∀ (R : ℝ) (S : Finset ℂ), 0 < R →
      (S : Set ℂ) ⊆ intBox K.K R → n₁ ≤ S.card → δ * R ^ K.degree ≤ S.card →
        (1 - τ) * κ K * S.card / Real.sqrt (Real.log S.card) ≤ D S := by
  rcases hK with hK | hK
  · rw [hκ.2.1 K hK]; exact denseSubsetBound_gauss hG K hK δ τ hδ hτ
  · rw [hκ.1 K hK]; exact denseSubsetBound_eisenstein hE K hK δ τ hδ hτ

/-! ## Section 2: the reduction to norms (elementary part) -/

/-- The norm `N(z) = |z|²`. -/
noncomputable def N (z : ℂ) : ℝ := Complex.normSq z

theorem N_eq (z : ℂ) : N z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z

theorem N_neg (z : ℂ) : N (-z) = N z := by simp [N]

theorem N_eq_zero {z : ℂ} : N z = 0 ↔ z = 0 := Complex.normSq_eq_zero

theorem N_mul (z w : ℂ) : N (z * w) = N z * N w := by simp [N]

theorem N_gauss (a b : ℤ) : N ((a : ℂ) + b * I) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
  rw [N, Complex.normSq_apply]; simp; ring

theorem N_tri (a b : ℤ) : N ((a : ℂ) + b * ω) = (a : ℝ) ^ 2 - a * b + (b : ℝ) ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e1 : ((a : ℂ) + b * ω).re = a - b / 2 := by simp [ω]; ring
  have e2 : ((a : ℂ) + b * ω).im = b * (Real.sqrt 3 / 2) := by simp [ω]
  rw [N, Complex.normSq_apply, e1, e2]
  linear_combination ((b : ℝ) ^ 2 / 4) * h3

/-- `Φ_n = {d ∈ 𝒪 : N(d) = n}`. -/
def Phi (L : Set ℂ) (n : ℕ) : Set ℂ := {d | d ∈ L ∧ N d = n}

/-- `r(n) = |Φ_n|`. -/
noncomputable def r (L : Set ℂ) (n : ℕ) : ℕ := (Phi L n).ncard

/-- The set of norms `𝒩 = {N(z) : z ∈ 𝒪, z ≠ 0}`. -/
def normSet (L : Set ℂ) : Set ℕ := {n | ∃ z ∈ L, z ≠ 0 ∧ N z = n}

/-- The counting function `𝒩(X) = #{n ≤ X : n ∈ 𝒩}`. -/
noncomputable def normCount (L : Set ℂ) (X : ℝ) : ℕ := {n : ℕ | n ∈ normSet L ∧ (n : ℝ) ≤ X}.ncard

/-- `T_n = #{(z, z') ∈ S² : N(z - z') = n}`. -/
noncomputable def T (S : Finset ℂ) (n : ℕ) : ℕ :=
  ((S ×ˢ S).filter fun p : ℂ × ℂ => N (p.1 - p.2) = n).card

/-- The squared distances of `S`: the `n ≥ 1` with `T_n > 0`. -/
def normDiffs (S : Finset ℂ) : Set ℕ := {n | 1 ≤ n ∧ 0 < T S n}

theorem T_pos_iff {S : Finset ℂ} {n : ℕ} :
    0 < T S n ↔ ∃ x ∈ S, ∃ y ∈ S, N (x - y) = n := by
  unfold T
  rw [Finset.card_pos]
  constructor
  · rintro ⟨⟨x, y⟩, hxy⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hxy
    exact ⟨x, hxy.1.1, y, hxy.1.2, hxy.2⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨(x, y), by simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hx, hy⟩, h⟩⟩

theorem mem_normDiffs {S : Finset ℂ} {n : ℕ} :
    n ∈ normDiffs S ↔ 1 ≤ n ∧ ∃ x ∈ S, ∃ y ∈ S, N (x - y) = n := by
  show (1 ≤ n ∧ 0 < T S n) ↔ _
  rw [T_pos_iff]

/-- `T_n = Σ_{z ∈ S} #{z' ∈ S : N(z - z') = n}`. -/
theorem T_eq_sum (S : Finset ℂ) (n : ℕ) :
    T S n = ∑ z ∈ S, (S.filter fun z' => N (z - z') = n).card := by
  unfold T
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.card_filter]

/-- `Φ_n = -Φ_n`. -/
theorem neg_mem_Phi {L : Set ℂ} (hneg : ∀ z ∈ L, -z ∈ L) {n : ℕ} {d : ℂ} (hd : d ∈ Phi L n) :
    -d ∈ Phi L n := ⟨hneg d hd.1, by rw [N_neg]; exact hd.2⟩

/-- `T_n` is symmetric in the pair: the squared distances can be read from either order. -/
theorem N_sub_comm (x y : ℂ) : N (x - y) = N (y - x) := by rw [← N_neg, neg_sub]

/-- The lattice has integer norms of differences. -/
def IntegralNorms (L : Set ℂ) : Prop := ∀ x ∈ L, ∀ y ∈ L, ∃ n : ℕ, N (x - y) = n

theorem integralNorms_gauss : IntegralNorms gaussLattice := by
  rintro _ ⟨a, b, rfl⟩ _ ⟨a', b', rfl⟩
  refine ⟨((a - a') ^ 2 + (b - b') ^ 2).toNat, ?_⟩
  have h0 : 0 ≤ (a - a') ^ 2 + (b - b') ^ 2 := by positivity
  have h1 : ((((a - a') ^ 2 + (b - b') ^ 2).toNat : ℤ) : ℝ) = (((a - a') ^ 2 + (b - b') ^ 2 : ℤ) : ℝ) := by
    rw [Int.toNat_of_nonneg h0]
  have h2 : (a : ℂ) + b * I - (a' + b' * I) = ((a - a' : ℤ) : ℂ) + ((b - b' : ℤ) : ℂ) * I := by
    push_cast; ring
  rw [h2, N_gauss]
  rw [Int.cast_natCast] at h1
  rw [h1]; push_cast; ring

theorem integralNorms_tri : IntegralNorms triLattice := by
  rintro _ ⟨a, b, rfl⟩ _ ⟨a', b', rfl⟩
  refine ⟨((a - a') ^ 2 - (a - a') * (b - b') + (b - b') ^ 2).toNat, ?_⟩
  have h0 : 0 ≤ (a - a') ^ 2 - (a - a') * (b - b') + (b - b') ^ 2 := by
    nlinarith [sq_nonneg ((a - a') - (b - b')), sq_nonneg (a - a'), sq_nonneg (b - b')]
  have h1 : ((((a - a') ^ 2 - (a - a') * (b - b') + (b - b') ^ 2).toNat : ℤ) : ℝ)
      = (((a - a') ^ 2 - (a - a') * (b - b') + (b - b') ^ 2 : ℤ) : ℝ) := by
    rw [Int.toNat_of_nonneg h0]
  have h2 : (a : ℂ) + b * ω - (a' + b' * ω) = ((a - a' : ℤ) : ℂ) + ((b - b' : ℤ) : ℂ) * ω := by
    push_cast; ring
  rw [h2, N_tri]
  rw [Int.cast_natCast] at h1
  rw [h1]; push_cast; ring

theorem dist_eq_sqrt_N (x y : ℂ) : dist x y = Real.sqrt (N (x - y)) := by
  rw [dist_eq_norm, N_eq, Real.sqrt_sq (norm_nonneg _)]

/-- The distances of `S` are the square roots of the `n ≥ 1` with `T_n > 0`. -/
theorem distSet_eq_image_normDiffs {L : Set ℂ} (hL : IntegralNorms L) {S : Finset ℂ}
    (hS : (S : Set ℂ) ⊆ L) :
    ((distSet S : Finset ℝ) : Set ℝ) = (fun n : ℕ => Real.sqrt n) '' normDiffs S := by
  ext d
  simp only [Finset.mem_coe, mem_distSet, Set.mem_image, mem_normDiffs]
  constructor
  · rintro ⟨p, hp, q, hq, hne, rfl⟩
    obtain ⟨n, hn⟩ := hL p (hS hp) q (hS hq)
    refine ⟨n, ⟨?_, p, hp, q, hq, hn⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos n with h | h
      · exfalso
        rw [h, Nat.cast_zero, N_eq_zero, sub_eq_zero] at hn
        exact hne hn
      · exact h
    · rw [dist_eq_sqrt_N, hn]
  · rintro ⟨n, ⟨hn1, x, hx, y, hy, hn⟩, rfl⟩
    refine ⟨x, hx, y, hy, ?_, ?_⟩
    · rintro rfl
      rw [sub_self] at hn
      have : N 0 = 0 := N_eq_zero.mpr rfl
      rw [this] at hn
      have : (n : ℝ) = 0 := hn.symm
      have : n = 0 := by exact_mod_cast this
      omega
    · rw [dist_eq_sqrt_N, hn]

/-- Section 2: `D(S) = #{n ≥ 1 : T_n > 0}`, the number of distinct nonzero values of
`N(x - y)`, `x, y ∈ S`. -/
theorem D_eq_ncard_normDiffs {L : Set ℂ} (hL : IntegralNorms L) {S : Finset ℂ}
    (hS : (S : Set ℂ) ⊆ L) : D S = (normDiffs S).ncard := by
  have hinj : Set.InjOn (fun n : ℕ => Real.sqrt n) (normDiffs S) := by
    intro m _ n _ h
    have := Real.sqrt_inj (Nat.cast_nonneg m) (Nat.cast_nonneg n) |>.mp h
    exact_mod_cast this
  rw [← hinj.ncard_image, ← distSet_eq_image_normDiffs hL hS, Set.ncard_coe_finset]
  rfl

theorem D_eq_ncard_normDiffs_gauss {S : Finset ℂ} (hS : (S : Set ℂ) ⊆ gaussLattice) :
    D S = (normDiffs S).ncard := D_eq_ncard_normDiffs integralNorms_gauss hS

theorem D_eq_ncard_normDiffs_tri {S : Finset ℂ} (hS : (S : Set ℂ) ⊆ triLattice) :
    D S = (normDiffs S).ncard := D_eq_ncard_normDiffs integralNorms_tri hS

/-- Section 2: all differences of two points of `S ⊆ {|z| ≤ R}` have norm at most `4R² = X`,
so only `n ≤ X` occur. -/
theorem le_of_T_pos {S : Finset ℂ} {R : ℝ} (hS : ∀ z ∈ S, ‖z‖ ≤ R) {n : ℕ} (h : 0 < T S n) :
    (n : ℝ) ≤ 4 * R ^ 2 := by
  obtain ⟨x, hx, y, hy, hn⟩ := T_pos_iff.mp h
  rw [← hn, N_eq]
  have h1 : ‖x - y‖ ≤ 2 * R := by
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 2 * R := by linarith [hS x hx, hS y hy]
  nlinarith [norm_nonneg (x - y)]

theorem finite_norms_le (L : Set ℂ) (X : ℝ) : {n : ℕ | n ∈ normSet L ∧ (n : ℝ) ≤ X}.Finite := by
  refine (Set.finite_le_nat ⌊X⌋₊).subset ?_
  rintro n ⟨-, hn⟩
  rcases le_or_gt 0 X with hX | hX
  · exact Nat.le_floor hn
  · exfalso
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

/-- The squared distances of a subset of a lattice disc of radius `R` are norms up to `4R²`. -/
theorem normDiffs_subset {L : Set ℂ} (hsub : ∀ x ∈ L, ∀ y ∈ L, x - y ∈ L) {S : Finset ℂ} {R : ℝ}
    (hS : (S : Set ℂ) ⊆ latticeDisc L R) :
    normDiffs S ⊆ {n : ℕ | n ∈ normSet L ∧ (n : ℝ) ≤ 4 * R ^ 2} := by
  intro n hn
  refine ⟨?_, le_of_T_pos (fun z hz => (hS hz).2) hn.2⟩
  obtain ⟨hn1, x, hx, y, hy, h⟩ := mem_normDiffs.mp hn
  refine ⟨x - y, hsub x (hS hx).1 y (hS hy).1, ?_, h⟩
  intro h0
  rw [h0, N_eq_zero.mpr rfl] at h
  have : n = 0 := by exact_mod_cast h.symm
  omega

/-- The elementary upper bound: a subset of a lattice disc of radius `R` has at most `𝒩(4R²)`
distances. -/
theorem D_le_normCount {L : Set ℂ} (hL : IntegralNorms L) (hsub : ∀ x ∈ L, ∀ y ∈ L, x - y ∈ L)
    {S : Finset ℂ} {R : ℝ} (hS : (S : Set ℂ) ⊆ latticeDisc L R) :
    D S ≤ normCount L (4 * R ^ 2) := by
  rw [D_eq_ncard_normDiffs hL (hS.trans fun z hz => hz.1)]
  exact Set.ncard_le_ncard (normDiffs_subset hsub hS) (finite_norms_le L _)

theorem sub_mem_gaussLattice : ∀ x ∈ gaussLattice, ∀ y ∈ gaussLattice, x - y ∈ gaussLattice := by
  rintro _ ⟨a, b, rfl⟩ _ ⟨a', b', rfl⟩
  exact ⟨a - a', b - b', by push_cast; ring⟩

theorem sub_mem_triLattice : ∀ x ∈ triLattice, ∀ y ∈ triLattice, x - y ∈ triLattice := by
  rintro _ ⟨a, b, rfl⟩ _ ⟨a', b', rfl⟩
  exact ⟨a - a', b - b', by push_cast; ring⟩

theorem D_le_normCount_gauss {S : Finset ℂ} {R : ℝ}
    (hS : (S : Set ℂ) ⊆ latticeDisc gaussLattice R) : D S ≤ normCount gaussLattice (4 * R ^ 2) :=
  D_le_normCount integralNorms_gauss sub_mem_gaussLattice hS

theorem D_le_normCount_tri {S : Finset ℂ} {R : ℝ}
    (hS : (S : Set ℂ) ⊆ latticeDisc triLattice R) : D S ≤ normCount triLattice (4 * R ^ 2) :=
  D_le_normCount integralNorms_tri sub_mem_triLattice hS

/-- A norm of `ℤ[i]` is a sum of two squares. -/
theorem mem_normSet_gauss {n : ℕ} :
    n ∈ normSet gaussLattice ↔ 1 ≤ n ∧ ∃ a b : ℤ, (n : ℤ) = a ^ 2 + b ^ 2 := by
  constructor
  · rintro ⟨_, ⟨a, b, rfl⟩, h0, h⟩
    rw [N_gauss] at h
    have h' : (n : ℤ) = a ^ 2 + b ^ 2 := by exact_mod_cast h.symm
    refine ⟨?_, a, b, h'⟩
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exfalso
      apply h0
      rw [hn] at h'
      have h'' : a ^ 2 + b ^ 2 = 0 := by simpa using h'.symm
      have ha : a = 0 := by
        have : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        exact (pow_eq_zero_iff two_ne_zero).mp this
      have hb : b = 0 := by
        have : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        exact (pow_eq_zero_iff two_ne_zero).mp this
      simp [ha, hb]
    · exact hn
  · rintro ⟨hn, a, b, h⟩
    refine ⟨(a : ℂ) + b * I, ⟨a, b, rfl⟩, ?_, ?_⟩
    · intro h0
      have : N ((a : ℂ) + b * I) = 0 := N_eq_zero.mpr h0
      rw [N_gauss] at this
      have : ((n : ℤ) : ℝ) = 0 := by rw [h]; push_cast; exact this
      have : n = 0 := by exact_mod_cast this
      omega
    · rw [N_gauss]
      have : ((n : ℤ) : ℝ) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by rw [h]; push_cast; ring
      rw [← this]; simp

/-- A norm of `ℤ[ω]` is a Loeschian number `a² - ab + b²`. -/
theorem mem_normSet_tri {n : ℕ} :
    n ∈ normSet triLattice ↔ 1 ≤ n ∧ ∃ a b : ℤ, (n : ℤ) = a ^ 2 - a * b + b ^ 2 := by
  constructor
  · rintro ⟨_, ⟨a, b, rfl⟩, h0, h⟩
    rw [N_tri] at h
    have h' : (n : ℤ) = a ^ 2 - a * b + b ^ 2 := by exact_mod_cast h.symm
    refine ⟨?_, a, b, h'⟩
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exfalso
      apply h0
      rw [hn] at h'
      have h'' : a ^ 2 - a * b + b ^ 2 = 0 := by simpa using h'.symm
      have ha : a = 0 := by
        have : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg (a - 2 * b)]
        exact (pow_eq_zero_iff two_ne_zero).mp this
      have hb : b = 0 := by
        have : b ^ 2 = 0 := by nlinarith [sq_nonneg b, sq_nonneg (2 * a - b)]
        exact (pow_eq_zero_iff two_ne_zero).mp this
      simp [ha, hb]
    · exact hn
  · rintro ⟨hn, a, b, h⟩
    refine ⟨(a : ℂ) + b * ω, ⟨a, b, rfl⟩, ?_, ?_⟩
    · intro h0
      have : N ((a : ℂ) + b * ω) = 0 := N_eq_zero.mpr h0
      rw [N_tri] at this
      have : ((n : ℤ) : ℝ) = 0 := by rw [h]; push_cast; exact this
      have : n = 0 := by exact_mod_cast this
      omega
    · rw [N_tri]
      have : ((n : ℤ) : ℝ) = (a : ℝ) ^ 2 - a * b + (b : ℝ) ^ 2 := by rw [h]; push_cast; ring
      rw [← this]; simp

/-! ### Invariance under translations and units -/

/-- `D` is invariant under translation. -/
theorem D_image_add (S : Finset ℂ) (t : ℂ) : D (S.image fun z => z + t) = D S := by
  simpa using D_image_similarity S 1 t one_ne_zero

/-- `D` is invariant under multiplication by a nonzero number, in particular by a unit of `𝒪`. -/
theorem D_image_mul (S : Finset ℂ) {u : ℂ} (hu : u ≠ 0) : D (S.image fun z => u * z) = D S := by
  simpa using D_image_similarity S u 0 hu

/-- The numbers `T_n > 0` are the same for a translate. -/
theorem normDiffs_image_add (S : Finset ℂ) (t : ℂ) :
    normDiffs (S.image fun z => z + t) = normDiffs S := by
  ext n
  simp only [mem_normDiffs, Finset.mem_image]
  constructor
  · rintro ⟨hn, _, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩
    exact ⟨hn, x, hx, y, hy, by rw [← h]; congr 1; ring⟩
  · rintro ⟨hn, x, hx, y, hy, h⟩
    exact ⟨hn, _, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by rw [← h]; congr 1; ring⟩

/-- The numbers `T_n > 0` are the same after multiplication by `u` with `|u| = 1` (a unit). -/
theorem normDiffs_image_mul (S : Finset ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    normDiffs (S.image fun z => u * z) = normDiffs S := by
  have key : ∀ x y : ℂ, N (u * x - u * y) = N (x - y) := by
    intro x y
    rw [← mul_sub, N_mul, N_eq u, hu]; ring
  ext n
  simp only [mem_normDiffs, Finset.mem_image]
  constructor
  · rintro ⟨hn, _, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩
    exact ⟨hn, x, hx, y, hy, by rw [← h, key]⟩
  · rintro ⟨hn, x, hx, y, hy, h⟩
    exact ⟨hn, _, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by rw [← h, key]⟩

/-! ### The two numbered statements of Section 2, stated only

Lemma `ds:lem:red` and Lemma `ds:lem:HR` are not elementary (see the header). They are written
here as `Prop`s for `𝒪 = ℤ[i]`, as in the paper; nothing is asserted about them. -/

section Statements

open Classical

/-- `e(t) = e^{2πit}`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * I)

/-- The real scalar product `⟨θ, z⟩ = Re(θ z̄)`. -/
noncomputable def ip (θ z : ℂ) : ℝ := (θ * (starRingEnd ℂ) z).re

/-- `S_n(θ) = Σ_{d ∈ Φ_n} e(⟨θ, d⟩)`. -/
noncomputable def Sn (L : Set ℂ) (n : ℕ) (θ : ℂ) : ℂ := ∑ᶠ d ∈ Phi L n, e (ip θ d)

/-- The major arcs `𝔐(Q, K; X)` of `ℤ[i]`: within `K/√X` of some `a/q`, `a, q ∈ ℤ[i]`,
`0 < N(q) ≤ Q`. -/
def majorArcs (Q K X : ℝ) : Set ℂ :=
  {θ | ∃ a ∈ gaussLattice, ∃ q ∈ gaussLattice, 0 < N q ∧ N q ≤ Q ∧ ‖θ - a / q‖ ≤ K / Real.sqrt X}

/-- The norms up to `X`, as a finite set. -/
noncomputable def normsUpTo (L : Set ℂ) (X : ℝ) : Finset ℕ :=
  (Finset.range (⌊X⌋₊ + 1)).filter fun n => n ∈ normSet L

/-- `μ̂(θ) = Σ_z μ(z) e(-⟨θ, z⟩)`. -/
noncomputable def hat (μ : ℂ →₀ ℝ) (θ : ℂ) : ℂ := μ.sum fun z w => (w : ℂ) * e (-ip θ z)

/-- `F = 1_S * μ`. -/
noncomputable def smooth (S : Finset ℂ) (μ : ℂ →₀ ℝ) (z : ℂ) : ℝ :=
  μ.sum fun w m => if z - w ∈ S then m else 0

/-- `(F * F̃)(d) = Σ_u F(u) F(u - d)`. -/
noncomputable def autoConv (F : ℂ → ℝ) (d : ℂ) : ℝ := ∑ᶠ u : ℂ, F u * F (u - d)

/-- Statement of Lemma `ds:lem:red` (Reduction), for `𝒪 = ℤ[i]`. Not proved here. -/
def ReductionLemma : Prop :=
  ∀ (R : ℝ) (S : Finset ℂ) (μ : ℂ →₀ ℝ) (Q K ε : ℝ), 0 < R →
    (S : Set ℂ) ⊆ latticeDisc gaussLattice R →
    (∀ z, 0 ≤ μ z) → (∀ z ∈ μ.support, z ∈ gaussLattice) → (μ.sum fun _ w => w) = 1 →
    1 ≤ Q → 1 ≤ K → 0 < ε →
    (∀ θ ∈ majorArcs Q K (4 * R ^ 2), 1 - ‖hat μ θ‖ ^ 2 ≤ ε) →
    (∀ θ, θ ∉ majorArcs Q K (4 * R ^ 2) →
      ∑ n ∈ normsUpTo gaussLattice (4 * R ^ 2), ‖Sn gaussLattice n θ‖ / r gaussLattice n
        ≤ ε * normCount gaussLattice (4 * R ^ 2)) →
    (∀ z, 0 ≤ smooth S μ z ∧ smooth S μ z ≤ 1) ∧
    ∃ err : ℕ → ℝ, (∀ n, 0 ≤ err n) ∧
      ∑ n ∈ normsUpTo gaussLattice (4 * R ^ 2), err n / r gaussLattice n
        ≤ ε * S.card * normCount gaussLattice (4 * R ^ 2) ∧
      ∀ n ∈ normsUpTo gaussLattice (4 * R ^ 2),
        (∑ᶠ d ∈ Phi gaussLattice n, autoConv (smooth S μ) d)
          - ε * S.card * r gaussLattice n - err n ≤ T S n

/-- `ω_𝒫(n)`: the number of primes of `𝒫` that divide `n`. -/
noncomputable def omegaP (P : Set ℕ) (n : ℕ) : ℕ := (n.primeFactors.filter fun p => p ∈ P).card

/-- `ω*_𝒫(n)`: the number of primes of `𝒫` that divide `n` exactly once. -/
noncomputable def omegaStarP (P : Set ℕ) (n : ℕ) : ℕ :=
  (n.primeFactors.filter fun p => p ∈ P ∧ n.factorization p = 1).card

/-- Statement of Lemma `ds:lem:HR` (a consequence of the Halberstam–Richert inequality), for
`𝒪 = ℤ[i]`: `𝒫` a set of split primes (`p ≡ 1 mod 4`), `0 ≤ y ≤ 2`, `X ≥ 2`. Not proved here. -/
def HalberstamRichertLemma : Prop :=
  ∃ C₁ : ℝ, ∀ (P : Set ℕ) (y X : ℝ), (∀ p ∈ P, p.Prime ∧ p % 4 = 1) → 0 ≤ y → y ≤ 2 → 2 ≤ X →
    (∑ n ∈ normsUpTo gaussLattice X, y ^ omegaP P n
        ≤ C₁ * normCount gaussLattice X *
          ∏ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p ∈ P), (1 - (1 - y) / p)) ∧
    (∑ n ∈ normsUpTo gaussLattice X, (2 : ℝ)⁻¹ ^ omegaStarP P n
        ≤ C₁ * normCount gaussLattice X *
          ∏ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p ∈ P),
            (1 - 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2)))

end Statements

theorem card_normsUpTo (L : Set ℂ) {X : ℝ} (hX : 0 ≤ X) :
    (normsUpTo L X).card = normCount L X := by
  classical
  unfold normCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp only [normsUpTo, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, (Nat.le_floor_iff hX).mp (by omega)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by have := (Nat.le_floor_iff hX).mpr h2; omega, h1⟩

end PartII

end ArithmeticRigidity
