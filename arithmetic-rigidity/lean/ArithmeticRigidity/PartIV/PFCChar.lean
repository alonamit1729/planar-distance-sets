/-
# Part IV, Proposition `nc:prop:F`, Steps 2, 3, 5: the finite combinatorics

Paper: `hexagon/part4.tex`, lines 2585-2636 (`nc:eq:orth`, `nc:eq:Ppsi`) and 2703-2711
(`nc:eq:patterns`). Everything here is abstract (a finite abelian group `G`, a finite box of
exponent vectors); no hypotheses; axioms `propext`, `Classical.choice`, `Quot.sound`.

* `sum_char`: orthogonality of the characters of a finite abelian group,
  `∑_χ χ(g) = |G|` if `g = 1` and `0` otherwise.
* `geom_Icc`, `norm_sum_Icc_le`, `norm_sum_Icc_le_card`: the local averages. For `|z| = 1`,
  `Re z ≤ 1/2` and an interval `[lo, hi]` of integers with at least two elements,
  `|∑_{k=lo}^{hi} z^k| ≤ (√3/2)(hi - lo + 1)` (the second statement of `nc:eq:Ppsi`); and always
  `≤ hi - lo + 1`.
* `card_mul_boxSol` (`nc:eq:orth` with `ξ̃ = 1`): for `g : ι → G` and the box
  `∏_i [lo_i, hi_i]`, `|G| · #{k ∈ Box : ∏ g_i^{k_i} = 1} = ∑_χ ∏_i ∑_{k=lo_i}^{hi_i} χ(g_i)^k`.
* `boxSol_bound` (first half of `nc:eq:patterns`): if for every `χ ≠ 1` at least `k₁` indices `i`
  have `lo_i < hi_i` and `Re χ(g_i) ≤ 1/2`, then
  `| |G| · #{…} - |Box| | ≤ |G| (√3/2)^{k₁} |Box|`.
* `ratio_bound` (second half of `nc:eq:patterns`): if `|c N_π - B| ≤ η B` for all `π ∈ Pt`,
  `η ≤ 1/2`, and `r = ∑_π N_π`, then `|N_π/r - 1/|Pt|| ≤ 4η/|Pt|`.
-/
import Mathlib

open Finset
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace PFC

noncomputable section

/-! ## Orthogonality -/

section Orth

variable (G : Type*) [CommGroup G] [Finite G]

instance finite_char : Finite (G →* ℂˣ) :=
  Nat.finite_of_card_ne_zero (by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]; exact Nat.card_pos.ne')

/-- The characters of a finite abelian group, as a `Fintype`. -/
instance fintype_char : Fintype (G →* ℂˣ) := Fintype.ofFinite _

variable {G}

/-- **Orthogonality of characters** of a finite abelian group. -/
theorem sum_char (g : G) :
    ∑ χ : G →* ℂˣ, ((χ g : ℂˣ) : ℂ) = if g = 1 then (Nat.card G : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp only [map_one, Units.val_one, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  · obtain ⟨χ₀, hχ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ h
    have hbij : Function.Bijective fun χ : G →* ℂˣ => χ₀ * χ := Group.mulLeft_bijective χ₀
    have h1 : ∑ χ : G →* ℂˣ, (((χ₀ * χ) g : ℂˣ) : ℂ) = ∑ χ : G →* ℂˣ, ((χ g : ℂˣ) : ℂ) :=
      Fintype.sum_bijective _ hbij _ _ fun _ => rfl
    have h2 : ∑ χ : G →* ℂˣ, (((χ₀ * χ) g : ℂˣ) : ℂ)
        = ((χ₀ g : ℂˣ) : ℂ) * ∑ χ : G →* ℂˣ, ((χ g : ℂˣ) : ℂ) := by
      rw [mul_sum]
      exact sum_congr rfl fun χ _ => by rw [MonoidHom.mul_apply, Units.val_mul]
    have h3 : (((χ₀ g : ℂˣ) : ℂ) - 1) * ∑ χ : G →* ℂˣ, ((χ g : ℂˣ) : ℂ) = 0 := by
      rw [sub_mul, one_mul, ← h2, h1, sub_self]
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd (Units.ext (sub_eq_zero.1 h4)) hχ₀
    · exact h4

theorem norm_char (χ : G →* ℂˣ) (g : G) : ‖((χ g : ℂˣ) : ℂ)‖ = 1 := by
  have h : ((χ g : ℂˣ) : ℂ) ^ Nat.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h Nat.card_pos.ne'

end Orth

/-! ## The local averages -/

theorem Icc_succ_right {lo t : ℤ} (h : lo ≤ t) :
    Finset.Icc lo t = insert t (Finset.Icc lo (t - 1)) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

theorem geom_Icc_nat {z : ℂ} (hz : z ≠ 0) (lo : ℤ) (n : ℕ) :
    (1 - z) * ∑ k ∈ Finset.Icc lo (lo + n - 1), z ^ k = z ^ lo - z ^ (lo + n) := by
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty (by push_cast; omega), sum_empty, mul_zero]
    simp
  | succ n ih =>
    have e : lo + ((n + 1 : ℕ) : ℤ) - 1 = lo + n := by push_cast; ring
    have e' : lo + ((n + 1 : ℕ) : ℤ) = lo + n + 1 := by push_cast; ring
    rw [e, Icc_succ_right (by omega : lo ≤ lo + n), sum_insert (by simp), mul_add, ih, e',
      zpow_add_one₀ hz]
    ring

theorem geom_Icc {z : ℂ} (hz : z ≠ 0) (lo : ℤ) (t : ℤ) (ht : lo ≤ t) :
    (1 - z) * ∑ k ∈ Finset.Icc lo (t - 1), z ^ k = z ^ lo - z ^ t := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = lo + n := ⟨(t - lo).toNat, by omega⟩
  exact geom_Icc_nat hz lo n

theorem card_Icc_int {lo hi : ℤ} (h : lo ≤ hi) :
    ((Finset.Icc lo hi).card : ℝ) = (hi : ℝ) - lo + 1 := by
  rw [Int.card_Icc]
  have : ((hi + 1 - lo).toNat : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg (by omega)
  have h2 : (((hi + 1 - lo).toNat : ℤ) : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by rw [this]
  push_cast at h2
  rw [h2]; ring

theorem norm_sum_Icc_le_card {z : ℂ} (hz : ‖z‖ = 1) {lo hi : ℤ} (h : lo ≤ hi) :
    ‖∑ k ∈ Finset.Icc lo hi, z ^ k‖ ≤ (hi : ℝ) - lo + 1 := by
  calc ‖∑ k ∈ Finset.Icc lo hi, z ^ k‖ ≤ ∑ k ∈ Finset.Icc lo hi, ‖z ^ k‖ := norm_sum_le _ _
    _ = ∑ _k ∈ Finset.Icc lo hi, (1 : ℝ) :=
        sum_congr rfl fun k _ => by rw [norm_zpow, hz, one_zpow]
    _ = (hi : ℝ) - lo + 1 := by rw [sum_const, nsmul_eq_mul, mul_one, card_Icc_int h]

/-- **`nc:eq:Ppsi`, second statement**: `|E(z)| ≤ √3/2` for `|z| = 1`, `Re z ≤ 1/2` and an
interval with at least two elements. -/
theorem norm_sum_Icc_le {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re ≤ 1 / 2) {lo hi : ℤ} (h : lo < hi) :
    ‖∑ k ∈ Finset.Icc lo hi, z ^ k‖ ≤ Real.sqrt 3 / 2 * ((hi : ℝ) - lo + 1) := by
  have hz0 : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz; exact zero_ne_one hz
  have hsq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  have h3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h3' : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlohi : (lo : ℝ) + 1 ≤ hi := by exact_mod_cast h
  rcases eq_or_lt_of_le (Int.add_one_le_iff.2 h) with h1 | h1
  · -- two elements
    have hI : Finset.Icc lo hi = {lo, lo + 1} := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hI, sum_pair (by omega), zpow_add_one₀ hz0]
    have : z ^ lo + z ^ lo * z = z ^ lo * (1 + z) := by ring
    rw [this, norm_mul, norm_zpow, hz, one_zpow, one_mul]
    have hn : ‖1 + z‖ ^ 2 ≤ 3 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, hsq]
      simp
      linarith
    have hn' : ‖1 + z‖ ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_sq (norm_nonneg (1 + z))]
      exact Real.sqrt_le_sqrt hn
    have hcast : (hi : ℝ) = lo + 1 := by rw [← h1]; push_cast; ring
    rw [hcast]
    nlinarith
  · -- at least three elements
    have hg := geom_Icc hz0 lo (hi + 1) (by omega)
    rw [add_sub_cancel_right] at hg
    have hn1 : 1 ≤ ‖1 - z‖ := by
      have : (1 : ℝ) ≤ ‖1 - z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, hsq]
        simp
        linarith
      nlinarith [norm_nonneg (1 - z)]
    have hn2 : ‖(1 - z) * ∑ k ∈ Finset.Icc lo hi, z ^ k‖ ≤ 2 := by
      rw [hg]
      calc ‖z ^ lo - z ^ (hi + 1)‖ ≤ ‖z ^ lo‖ + ‖z ^ (hi + 1)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_zpow, norm_zpow, hz, one_zpow, one_zpow]; norm_num
    rw [norm_mul] at hn2
    have hS := norm_nonneg (∑ k ∈ Finset.Icc lo hi, z ^ k)
    have hle : ‖∑ k ∈ Finset.Icc lo hi, z ^ k‖ ≤ 2 := by nlinarith
    have hhi' : lo + 2 ≤ hi := by omega
    have hhi : (lo : ℝ) + 2 ≤ hi := by exact_mod_cast hhi'
    have h43 : (4 : ℝ) / 3 ≤ Real.sqrt 3 := by nlinarith
    have h5 : (2 : ℝ) ≤ Real.sqrt 3 / 2 * 3 := by linarith
    have h6 : Real.sqrt 3 / 2 * 3 ≤ Real.sqrt 3 / 2 * ((hi : ℝ) - lo + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

/-! ## The box -/

section Box

variable {ι : Type*} [Fintype ι] {G : Type*} [CommGroup G]

/-- The box `∏_i [lo_i, hi_i]` of exponent vectors. -/
def box (lo hi : ι → ℤ) : Finset (ι → ℤ) := Fintype.piFinset fun i => Finset.Icc (lo i) (hi i)

/-- The exponent vectors `k` of the box with `∏ g_i^{k_i} = 1`. -/
def boxSol (g : ι → G) (lo hi : ι → ℤ) : Finset (ι → ℤ) :=
  (box lo hi).filter fun k => ∏ i, g i ^ k i = 1

theorem mem_box {lo hi : ι → ℤ} {k : ι → ℤ} : k ∈ box lo hi ↔ ∀ i, lo i ≤ k i ∧ k i ≤ hi i := by
  simp [box, Fintype.mem_piFinset]

theorem mem_boxSol {g : ι → G} {lo hi : ι → ℤ} {k : ι → ℤ} :
    k ∈ boxSol g lo hi ↔ (∀ i, lo i ≤ k i ∧ k i ≤ hi i) ∧ ∏ i, g i ^ k i = 1 := by
  simp [boxSol, mem_box]

variable [Finite G]

/-- **`nc:eq:orth`** (for `ξ̃ = 1`): orthogonality on `G`, and the product structure of the
character sum over the box. -/
theorem card_mul_boxSol (g : ι → G) (lo hi : ι → ℤ) :
    (Nat.card G : ℂ) * ((boxSol g lo hi).card : ℂ)
      = ∑ χ : G →* ℂˣ, ∏ i, ∑ k ∈ Finset.Icc (lo i) (hi i), ((χ (g i) : ℂˣ) : ℂ) ^ k := by
  have h1 : ∀ χ : G →* ℂˣ, ∏ i, ∑ k ∈ Finset.Icc (lo i) (hi i), ((χ (g i) : ℂˣ) : ℂ) ^ k
      = ∑ x ∈ box lo hi, ((χ (∏ i, g i ^ x i) : ℂˣ) : ℂ) := by
    intro χ
    rw [Finset.prod_univ_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [map_prod, Units.coe_prod]
    exact prod_congr rfl fun i _ => by rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rw [sum_congr rfl fun χ _ => h1 χ, sum_comm, sum_congr rfl fun x _ => sum_char _, sum_ite,
    sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-- The size of the box. -/
theorem prod_box_card {lo hi : ι → ℤ} (h : ∀ i, lo i ≤ hi i) :
    ∏ i, ∑ k ∈ Finset.Icc (lo i) (hi i), ((1 : ℂ)) ^ k
      = ((∏ i, ((hi i : ℝ) - lo i + 1) : ℝ) : ℂ) := by
  push_cast
  refine prod_congr rfl fun i _ => ?_
  simp only [one_zpow, sum_const, nsmul_eq_mul, mul_one]
  have := card_Icc_int (h i)
  exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) this

/-- **`nc:eq:patterns`, first half**: if every nontrivial character `χ` of `G` has at least `k₁`
indices `i` with `lo_i < hi_i` and `Re χ(g_i) ≤ 1/2`, then the number `N` of exponent vectors of
the box with `∏ g_i^{k_i} = 1` satisfies `| |G| N - |Box| | ≤ |G| (√3/2)^{k₁} |Box|`. -/
theorem boxSol_bound (g : ι → G) {lo hi : ι → ℤ} (h : ∀ i, lo i ≤ hi i) (k₁ : ℕ)
    (hT : ∀ χ : G →* ℂˣ, χ ≠ 1 → ∃ T : Finset ι, k₁ ≤ T.card ∧
      ∀ i ∈ T, lo i < hi i ∧ ((χ (g i) : ℂˣ) : ℂ).re ≤ 1 / 2) :
    |(Nat.card G : ℝ) * ((boxSol g lo hi).card : ℝ) - ∏ i, ((hi i : ℝ) - lo i + 1)|
      ≤ (Nat.card G : ℝ) * (Real.sqrt 3 / 2) ^ k₁ * ∏ i, ((hi i : ℝ) - lo i + 1) := by
  set B : ℝ := ∏ i, ((hi i : ℝ) - lo i + 1) with hB
  have hBn : ∀ i, (0 : ℝ) ≤ (hi i : ℝ) - lo i + 1 := fun i => by
    have : (lo i : ℝ) ≤ hi i := by exact_mod_cast h i
    linarith
  have hB0 : 0 ≤ B := prod_nonneg fun i _ => hBn i
  set r : ℝ := Real.sqrt 3 / 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    have : Real.sqrt 3 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [hr]; linarith
  set S : (G →* ℂˣ) → ℂ := fun χ =>
    ∏ i, ∑ k ∈ Finset.Icc (lo i) (hi i), ((χ (g i) : ℂˣ) : ℂ) ^ k with hS
  have hS1 : S 1 = (B : ℂ) := by
    simp only [hS, MonoidHom.one_apply, Units.val_one]
    exact prod_box_card h
  have hmain : (Nat.card G : ℂ) * ((boxSol g lo hi).card : ℂ) - (B : ℂ)
      = ∑ χ ∈ (univ : Finset (G →* ℂˣ)).erase 1, S χ := by
    rw [card_mul_boxSol, ← hS1, ← Finset.add_sum_erase _ _ (mem_univ (1 : G →* ℂˣ))]
    ring
  have hterm : ∀ χ : G →* ℂˣ, χ ≠ 1 → ‖S χ‖ ≤ r ^ k₁ * B := by
    intro χ hχ
    obtain ⟨T, hTc, hT'⟩ := hT χ hχ
    calc ‖S χ‖ = ∏ i, ‖∑ k ∈ Finset.Icc (lo i) (hi i), ((χ (g i) : ℂˣ) : ℂ) ^ k‖ := norm_prod _ _
      _ ≤ ∏ i, ((if i ∈ T then r else 1) * ((hi i : ℝ) - lo i + 1)) := by
          refine prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
          split_ifs with hi'
          · exact norm_sum_Icc_le (norm_char χ (g i)) (hT' i hi').2 (hT' i hi').1
          · rw [one_mul]; exact norm_sum_Icc_le_card (norm_char χ (g i)) (h i)
      _ = r ^ T.card * B := by
          rw [prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, prod_const]
      _ ≤ r ^ k₁ * B := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1 hTc) hB0
  have hnorm : |(Nat.card G : ℝ) * ((boxSol g lo hi).card : ℝ) - B|
      = ‖(Nat.card G : ℂ) * ((boxSol g lo hi).card : ℂ) - (B : ℂ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  rw [hnorm, hmain]
  calc ‖∑ χ ∈ (univ : Finset (G →* ℂˣ)).erase 1, S χ‖
      ≤ ∑ χ ∈ (univ : Finset (G →* ℂˣ)).erase 1, ‖S χ‖ := norm_sum_le _ _
    _ ≤ ∑ _χ ∈ (univ : Finset (G →* ℂˣ)).erase 1, r ^ k₁ * B :=
        sum_le_sum fun χ hχ => hterm χ (Finset.ne_of_mem_erase hχ)
    _ = (((univ : Finset (G →* ℂˣ)).erase 1).card : ℝ) * (r ^ k₁ * B) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (Nat.card G : ℝ) * (r ^ k₁ * B) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hr0 _) hB0)
        have h1 : ((univ : Finset (G →* ℂˣ)).erase 1).card ≤ Nat.card G := by
          rw [← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ, Nat.card_eq_fintype_card]
          exact (Finset.card_erase_le).trans (le_of_eq Finset.card_univ)
        exact_mod_cast h1
    _ = (Nat.card G : ℝ) * r ^ k₁ * B := by ring

end Box

/-! ## From the counts to the proportions -/

/-- **`nc:eq:patterns`, second half**: `|c N_π - B| ≤ η B` for all `π ∈ Pt`, `η ≤ 1/2`, and
`r = ∑_π N_π` give `|N_π/r - 1/|Pt|| ≤ 4η/|Pt|`. -/
theorem ratio_bound {ι : Type*} (Pt : Finset ι) (N : ι → ℝ) {c B η r : ℝ} (hc : 0 < c)
    (hB : 0 < B) (hη : 0 ≤ η) (hη' : η ≤ 1 / 2) (h : ∀ π ∈ Pt, |c * N π - B| ≤ η * B)
    (hr : r = ∑ π ∈ Pt, N π) (π : ι) (hπ : π ∈ Pt) :
    |N π / r - 1 / (Pt.card : ℝ)| ≤ 4 * η / (Pt.card : ℝ) := by
  set n : ℝ := (Pt.card : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Finset.card_pos.2 ⟨π, hπ⟩
  have hcr : c * r - n * B = ∑ π ∈ Pt, (c * N π - B) := by
    rw [hr, mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hcr' : |c * r - n * B| ≤ n * (η * B) := by
    rw [hcr]
    calc |∑ π ∈ Pt, (c * N π - B)| ≤ ∑ π ∈ Pt, |c * N π - B| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _π ∈ Pt, η * B := sum_le_sum h
      _ = n * (η * B) := by rw [sum_const, nsmul_eq_mul]
  have h1 := abs_le.1 hcr'
  have h2 := abs_le.1 (h π hπ)
  have hnB : 0 < n * B := mul_pos hn0 hB
  have hcr0 : n * B / 2 ≤ c * r := by nlinarith [mul_nonneg hn0.le (mul_nonneg hη hB.le)]
  have hcrpos : 0 < c * r := by linarith
  have hr0 : 0 < r := by
    by_contra hcon
    nlinarith [mul_nonneg hc.le (neg_nonneg.2 (not_lt.1 hcon))]
  have key : N π / r - 1 / n = (n * (c * N π - B) - (c * r - n * B)) / (n * (c * r)) := by
    field_simp
    ring
  rw [key, abs_div, abs_of_pos (mul_pos hn0 hcrpos), div_le_div_iff₀ (mul_pos hn0 hcrpos) hn0]
  have hnum : |n * (c * N π - B) - (c * r - n * B)| ≤ 2 * n * (η * B) := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hn0.le (mul_nonneg hη hB.le)]
  calc |n * (c * N π - B) - (c * r - n * B)| * n ≤ 2 * n * (η * B) * n :=
        mul_le_mul_of_nonneg_right hnum hn0.le
    _ = 4 * η * (n * (n * B / 2)) := by ring
    _ ≤ 4 * η * (n * (c * r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcr0 hn0.le) (by positivity)

end
end PFC
end PartIV
end ArithmeticRigidity
