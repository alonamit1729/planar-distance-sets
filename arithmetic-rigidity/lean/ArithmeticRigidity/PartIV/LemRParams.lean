/-
# Part IV, Lemma `nc:lem:R`, item 0: the parameters of the block sieve (`cm:lem:splitsieve`)

Paper: `hexagon/part3.tex`, `cm:eq:Lambdab` and the proof of Lemma `cm:lem:splitsieve`
(paragraphs "Blocks", "The level", "The quantities `G_j` and `V_j`").

## Hypothesis defined here (nothing is asserted)

* **(L)** `BlockMertens K`: at most `N₀` primes of `F` have norm `< w₀`, and `∑ 1/N𝔭 ≤ G` over
  primes of `F` with norm in `[w, w²]`, `w ≥ w₀` (from Mertens' theorem over `ℚ`).

## Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`)

* `level_sum_le`: `∑_{j ≥ 1} (b + 2j - 1) 2^{-(j-1)} ≤ 2b + 6`;
* `choose_b`: for `η ∈ (0,1)` there is an even `b ≥ 2`, `b ≤ C_G log(2/η)`, with
  `Λ_G(b) e^{Λ_G(b)} ≤ η`, where `Λ_G(b) = 2 e^{7G} 2^{-b}`;
* **`splitSieve_of : SplitPair K → BlockMertens K → 𝔞 ≠ 0 → SplitSieve K 𝔞`**
  (Lemma `cm:lem:splitsieve`, in the form used by `LemRSieve.lean`), with
  `D₀ = w₀^{2(N₀+1)}`, level `D₀ z^{4b+12}`, `ε_b = Λ_G(b) e^{Λ_G(b)}`;
* `r1Balanced_of_blocks`, `lemmaRBalanced_of_blocks`, `lemmaR_of_blocks`: the theorems of
  `LemRSieve.lean`, `LemRMinor.lean` with `SplitSieve` replaced by `SplitPair`, `BlockMertens`.

## ISSUES

1. No error found in the paper's proof of `cm:lem:splitsieve`. Differences, all immaterial:
   the blocks are `z_j < N𝔭 ≤ z_{j-1}` (the paper: `z_j ≤ N𝔭 < z_{j-1}`), defined through
   `N𝔭^{2^{j-1}} ≤ z < N𝔭^{2^j}`; `Λ_g(b) = e^{3g} ∑_{n>b} (2g)^n/n!` is replaced by the upper
   bound `2 e^{7G} 2^{-b}` (from `x^n/n! ≤ e^{2x} 2^{-n}`), which makes the choice of `b`
   explicit; `V_j^{-1} ≤ e^{3G}` is obtained from `(1-u)² ≥ e^{-3u}` for `0 ≤ u ≤ 1/4`, so the
   bound `∑ N𝔭^{-2} ≤ g/2` of the paper is not needed.
-/
import ArithmeticRigidity.PartIV.LemRIdeals
import ArithmeticRigidity.PartIV.LemRMinor

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace LemR

open PartIII Geo Sieve

noncomputable section

attribute [local instance] numberField_K numberField_F

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## Elementary inequalities -/

/-- The exponents of the level: `(b + 2j - 1) / 2^{j-1}` for `j ≥ 1`, and `0` for `j = 0`. -/
def gL (b j : ℕ) : ℝ := if j = 0 then 0 else ((b : ℝ) + 2 * j - 1) / 2 ^ (j - 1)

theorem gL_nonneg (b j : ℕ) : 0 ≤ gL b j := by
  unfold gL
  split_ifs with h
  · exact le_rfl
  · have : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    exact div_nonneg (by linarith) (by positivity)

theorem level_sum (b n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), gL b j = 2 * b + 6 - 2 * ((b : ℝ) + 2 * n + 3) / 2 ^ n := by
  induction n with
  | zero => simp [gL]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold gL
    rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel, pow_succ]
    push_cast
    field_simp
    ring

/-- `∑_{j ≥ 1} (b + 2j - 1) 2^{-(j-1)} ≤ 2b + 6`. -/
theorem level_sum_le (b : ℕ) (t : Finset ℕ) : ∑ j ∈ t, gL b j ≤ 2 * b + 6 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg t.subset_range_sup_succ
    fun j _ _ => gL_nonneg b j).trans ?_
  rw [Nat.succ_eq_add_one, level_sum]
  have : (0 : ℝ) ≤ 2 * ((b : ℝ) + 2 * (t.sup id : ℕ) + 3) / 2 ^ (t.sup id) := by positivity
  linarith

theorem geom_le (t : Finset ℕ) : ∑ j ∈ t, (1 / 2 : ℝ) ^ j ≤ 2 :=
  (Finset.sum_le_sum_of_subset_of_nonneg t.subset_range_sup_succ
    fun j _ _ => by positivity).trans (sum_geometric_two_le _)

theorem pow_div_factorial_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp (2 * x) * (1 / 2) ^ n := by
  have h1 : (2 * x) ^ n / (n.factorial : ℝ) ≤ Real.exp (2 * x) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by linarith) (n + 1))
    exact Finset.single_le_sum (f := fun i => (2 * x) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.self_mem_range_succ n)
  have h2 : x ^ n / (n.factorial : ℝ) = (2 * x) ^ n / (n.factorial : ℝ) * (1 / 2) ^ n := by
    have e : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [mul_pow, div_mul_eq_mul_div, mul_comm ((2 : ℝ) ^ n) (x ^ n), mul_assoc, e, mul_one]
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

theorem exp_le_one_sub_sq {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 4) :
    Real.exp (-(3 * u)) ≤ (1 - u) ^ 2 := by
  have h1 : Real.exp (-(3 * u)) = (Real.exp (3 / 2 * u))⁻¹ ^ 2 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h1]
  have h2 : 3 / 2 * u + 1 ≤ Real.exp (3 / 2 * u) := Real.add_one_le_exp _
  have h3 : (Real.exp (3 / 2 * u))⁻¹ ≤ 1 - u := by
    rw [inv_le_comm₀ (Real.exp_pos _) (by linarith)]
    refine le_trans ?_ h2
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  exact pow_le_pow_left₀ (inv_nonneg.2 (Real.exp_pos _).le) h3 2

/-- `Λ_G(b) = 2 e^{7G} 2^{-b}` (a bound for the `Λ` of Lemma `cm:lem:mainterms`). -/
def LamB (G : ℝ) (b : ℕ) : ℝ := 2 * Real.exp (7 * G) * (1 / 2) ^ b

theorem LamB_pos (G : ℝ) (b : ℕ) : 0 < LamB G b := by unfold LamB; positivity

/-- **The choice of `b`** (after `cm:eq:Lambdab`). -/
theorem choose_b {G : ℝ} (hG : 0 < G) : ∃ Cg : ℝ, 0 < Cg ∧ ∀ η : ℝ, 0 < η → η < 1 →
    ∃ b : ℕ, 2 ≤ b ∧ Even b ∧ (b : ℝ) ≤ Cg * Real.log (2 / η) ∧
      LamB G b * Real.exp (LamB G b) ≤ η := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A : ℝ := Real.log 6 + 7 * G with hA
  have hA0 : 0 < A := by
    have : 0 < Real.log 6 := Real.log_pos (by norm_num)
    linarith
  refine ⟨2 * A / Real.log 2 ^ 2 + 2 / Real.log 2 + 4 / Real.log 2, by positivity,
    fun η hη0 hη1 => ?_⟩
  set ℓ : ℝ := Real.log (2 / η) with hℓ
  have hℓ2 : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by
    rw [le_div_iff₀ hη0]; nlinarith)
  set L : ℝ := (A + ℓ) / Real.log 2 with hL
  have hL0 : 0 ≤ L := div_nonneg (by linarith) hl2.le
  refine ⟨2 * (⌈L⌉₊ + 1), by omega, even_two_mul _, ?_, ?_⟩
  · have h1 : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one hL0
    push_cast
    have e1 : A / Real.log 2 ≤ A / Real.log 2 ^ 2 * ℓ := by
      rw [div_mul_eq_mul_div, sq, ← div_div]
      exact div_le_div_of_nonneg_right (by
        rw [le_div_iff₀ hl2]; nlinarith) hl2.le
    have e2 : (1 : ℝ) ≤ ℓ / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
    have e3 : L = A / Real.log 2 + ℓ / Real.log 2 := by rw [hL, add_div]
    have e4 : (2 * A / Real.log 2 ^ 2 + 2 / Real.log 2 + 4 / Real.log 2) * ℓ
        = 2 * (A / Real.log 2 ^ 2 * ℓ) + 2 * (ℓ / Real.log 2) + 4 * (ℓ / Real.log 2) := by ring
    rw [e4]
    linarith
  · have hb : L ≤ ((2 * (⌈L⌉₊ + 1) : ℕ) : ℝ) := by
      have := Nat.le_ceil L
      push_cast
      linarith
    have h2 : (1 / 2 : ℝ) ^ (2 * (⌈L⌉₊ + 1)) ≤ Real.exp (-(A + ℓ)) := by
      have : (1 / 2 : ℝ) ^ (2 * (⌈L⌉₊ + 1))
          = Real.exp (-(Real.log 2 * ((2 * (⌈L⌉₊ + 1) : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        congr 1
        rw [one_div, Real.log_inv]; ring
      rw [this, Real.exp_le_exp, neg_le_neg_iff]
      have := mul_le_mul_of_nonneg_left hb hl2.le
      rwa [hL, mul_div_cancel₀ _ hl2.ne'] at this
    have h3 : Real.exp (-(A + ℓ)) = η / 12 * Real.exp (-(7 * G)) := by
      rw [hA, hℓ, show -(Real.log 6 + 7 * G + Real.log (2 / η))
        = -Real.log 6 + -Real.log (2 / η) + -(7 * G) by ring, Real.exp_add, Real.exp_add,
        Real.exp_neg, Real.exp_neg, Real.exp_log (by norm_num), Real.exp_log (by positivity)]
      field_simp
      ring
    have h4 : LamB G (2 * (⌈L⌉₊ + 1)) ≤ η / 6 := by
      unfold LamB
      have := mul_le_mul_of_nonneg_left (h2.trans_eq h3)
        (show (0 : ℝ) ≤ 2 * Real.exp (7 * G) by positivity)
      refine this.trans_eq ?_
      rw [Real.exp_neg]
      field_simp
      ring
    have h5 : Real.exp (LamB G (2 * (⌈L⌉₊ + 1))) ≤ 3 := by
      refine (Real.exp_le_exp.2 (h4.trans (by linarith : η / 6 ≤ 1))).trans ?_
      have := Real.exp_one_lt_d9
      linarith
    calc LamB G (2 * (⌈L⌉₊ + 1)) * Real.exp (LamB G (2 * (⌈L⌉₊ + 1)))
        ≤ η / 6 * 3 := mul_le_mul h4 h5 (Real.exp_pos _).le (by positivity)
      _ ≤ η := by linarith

/-! ## The blocks -/

variable (K : CField)

local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K

/-- **(L) Primes of `F` in blocks** (`part3.tex`, proof of Lemma `cm:lem:splitsieve`, "The
quantities `G_j` and `V_j`"; a consequence of Mertens' theorem (M_ℚ) and of the fact that at most
`g` primes of `F` lie above a rational prime): there are `w₀ ≥ 4`, `G` (the paper: `G = g`) and
`N₀` (the paper: `N₀ = g w₀`) such that at most `N₀` primes of `F` have norm below `w₀`, and
`∑ 1/N𝔭 ≤ G` over any set of primes of `F` with norms in an interval `[w, w²]`, `w ≥ w₀`. -/
def BlockMertens : Prop :=
  ∃ (w₀ G : ℝ) (N₀ : ℕ), 4 ≤ w₀ ∧ 0 < G ∧
    (∀ 𝒬 : Finset (PrimeF K), (∀ 𝔭 ∈ 𝒬, (qv K 𝔭 : ℝ) < w₀) → 𝒬.card ≤ N₀) ∧
    ∀ (w : ℝ) (𝒬 : Finset (PrimeF K)), w₀ ≤ w →
      (∀ 𝔭 ∈ 𝒬, w ≤ (qv K 𝔭 : ℝ) ∧ (qv K 𝔭 : ℝ) ≤ w ^ 2) → ∑ 𝔭 ∈ 𝒬, 1 / (qv K 𝔭 : ℝ) ≤ G

/-- The block of `𝔭`: `0` if `N𝔭 < w₀`, and otherwise the `j ≥ 1` with
`z^{2^{-j}} < N𝔭 ≤ z^{2^{-(j-1)}}`. -/
def blkOf (w₀ z : ℝ) (𝔭 : PrimeF K) : ℕ :=
  if (qv K 𝔭 : ℝ) < w₀ then 0 else sInf {j : ℕ | z < (qv K 𝔭 : ℝ) ^ (2 ^ j)}

theorem blkOf_spec {w₀ z : ℝ} (hw : 1 < w₀) {𝔭 : PrimeF K} (h1 : w₀ ≤ (qv K 𝔭 : ℝ))
    (h2 : (qv K 𝔭 : ℝ) ≤ z) :
    blkOf K w₀ z 𝔭 ≠ 0 ∧ z < (qv K 𝔭 : ℝ) ^ (2 ^ blkOf K w₀ z 𝔭) ∧
      (qv K 𝔭 : ℝ) ^ (2 ^ (blkOf K w₀ z 𝔭 - 1)) ≤ z := by
  have hq1 : 1 < (qv K 𝔭 : ℝ) := lt_of_lt_of_le hw h1
  set S : Set ℕ := {j : ℕ | z < (qv K 𝔭 : ℝ) ^ (2 ^ j)} with hS
  have hne : S.Nonempty := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt z hq1
    exact ⟨n, hn.trans_le (pow_le_pow_right₀ hq1.le Nat.lt_two_pow_self.le)⟩
  have hb : blkOf K w₀ z 𝔭 = sInf S := if_neg (not_lt.2 h1)
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  rw [hb]
  have h0 : sInf S ≠ 0 := by
    intro h
    have : z < (qv K 𝔭 : ℝ) ^ (2 ^ sInf S) := hmem
    rw [h, pow_zero, pow_one] at this
    exact absurd h2 (not_le.2 this)
  refine ⟨h0, hmem, ?_⟩
  by_contra hc
  have : sInf S - 1 ∈ S := not_le.1 hc
  have := Nat.sInf_le this
  omega

/-- **Lemma `cm:lem:splitsieve`** from the block sieve, the structure of split primes (P) and
the sums over primes in blocks (L). -/
theorem splitSieve_of (hSP : SplitPair K) (hM : BlockMertens K) {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) :
    SplitSieve K 𝔞 := by
  obtain ⟨w₀, G, N₀, hw₀, hG, hN₀, hMer⟩ := hM
  obtain ⟨Cg, hCg, hchoose⟩ := choose_b hG
  have hD₀ : (1 : ℝ) ≤ w₀ ^ (2 * (N₀ + 1)) := one_le_pow₀ (by linarith)
  refine ⟨w₀ ^ (2 * (N₀ + 1)), Cg, fun b => LamB G b * Real.exp (LamB G b), hD₀, hCg, hchoose, ?_⟩
  intro z 𝒬 b hz h𝒬 hb2 hbe
  have hz0 : 0 < z := by linarith
  have hz1 : 1 ≤ z := by linarith
  have hq0 : ∀ 𝔭 : PrimeF K, (0 : ℝ) ≤ (qv K 𝔭 : ℝ) := fun 𝔭 => Nat.cast_nonneg _
  set blk : PrimeF K → ℕ := blkOf K w₀ z with hblkdef
  set k : ℕ → ℕ := fun j => if j = 0 then N₀ else b + 2 * (j - 1) with hkdef
  set zz : ℕ → ℝ := fun j => if j = 0 then w₀ else z ^ (((2 ^ (j - 1) : ℕ) : ℝ)⁻¹) with hzzdef
  have hspec : ∀ 𝔭 ∈ 𝒬, w₀ ≤ (qv K 𝔭 : ℝ) → blk 𝔭 ≠ 0 ∧ z < (qv K 𝔭 : ℝ) ^ (2 ^ blk 𝔭) ∧
      (qv K 𝔭 : ℝ) ^ (2 ^ (blk 𝔭 - 1)) ≤ z := fun 𝔭 h𝔭 h =>
    blkOf_spec K (by linarith) h (h𝒬 𝔭 h𝔭).2
  have hzero : ∀ 𝔭 ∈ 𝒬, blk 𝔭 = 0 → (qv K 𝔭 : ℝ) < w₀ := by
    intro 𝔭 h𝔭 h
    by_contra hc
    exact (hspec 𝔭 h𝔭 (not_lt.1 hc)).1 h
  have hlt : ∀ 𝔭 : PrimeF K, (qv K 𝔭 : ℝ) < w₀ → blk 𝔭 = 0 := fun 𝔭 h => if_pos h
  have hcard0 : (𝒬.filter fun 𝔭 => blk 𝔭 = 0).card ≤ N₀ :=
    hN₀ _ fun 𝔭 h => hzero 𝔭 (Finset.mem_filter.1 h).1 (Finset.mem_filter.1 h).2
  have hk0 : k 0 = N₀ := if_pos rfl
  have hkj : ∀ j, j ≠ 0 → k j = b + 2 * (j - 1) := fun j hj => if_neg hj
  have hzz0 : zz 0 = w₀ := if_pos rfl
  have hzzj : ∀ j, j ≠ 0 → zz j = z ^ (((2 ^ (j - 1) : ℕ) : ℝ)⁻¹) := fun j hj => if_neg hj
  refine splitSieveAt_of_blocks hSP h𝔞 𝒬 (fun 𝔭 h => (h𝒬 𝔭 h).1) blk (𝒬.image blk) k zz
    (fun 𝔭 h => Finset.mem_image_of_mem _ h) ?_ ?_ ?_ ?_ (Lam := LamB G b) ?_ le_rfl
  · -- the `k_j`
    intro j _
    by_cases hj : j = 0
    · right; subst hj; rw [hk0]; exact hcard0
    · left; rw [hkj j hj]; exact hbe.add (even_two_mul _)
  · -- `z_j ≥ 1`
    intro j _
    by_cases hj : j = 0
    · subst hj; rw [hzz0]; linarith
    · rw [hzzj j hj]
      exact Real.one_le_rpow hz1 (inv_nonneg.2 (Nat.cast_nonneg _))
  · -- `N𝔭 ≤ z_j`
    intro 𝔭 h𝔭
    by_cases hq : (qv K 𝔭 : ℝ) < w₀
    · rw [hlt 𝔭 hq, hzz0]; exact hq.le
    · obtain ⟨hne, -, hle⟩ := hspec 𝔭 h𝔭 (not_lt.1 hq)
      rw [hzzj _ hne]
      have := Real.rpow_le_rpow (pow_nonneg (hq0 𝔭) _) hle
        (inv_nonneg.2 (Nat.cast_nonneg (2 ^ (blk 𝔭 - 1))))
      rwa [Real.pow_rpow_inv_natCast (hq0 𝔭) (pow_pos two_pos _).ne'] at this
  · -- the level
    have hterm : ∀ j, zz j ^ (2 * (k j + 1))
        = (if j = 0 then w₀ ^ (2 * (N₀ + 1)) else 1) * z ^ (2 * gL b j) := by
      intro j
      by_cases hj : j = 0
      · subst hj
        rw [hzz0, hk0, if_pos rfl]
        simp [gL]
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        rw [hzzj _ hj, hkj _ hj, if_neg hj, one_mul, ← Real.rpow_natCast, ← Real.rpow_mul hz0.le]
        congr 1
        unfold gL
        rw [if_neg hj]
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        push_cast
        field_simp
        ring
    rw [Finset.prod_congr rfl (fun j _ => hterm j), Finset.prod_mul_distrib]
    have hA : ∏ j ∈ 𝒬.image blk, (if j = 0 then w₀ ^ (2 * (N₀ + 1)) else (1 : ℝ))
        ≤ w₀ ^ (2 * (N₀ + 1)) := by
      rw [Finset.prod_ite_eq']
      split_ifs
      · exact le_rfl
      · exact hD₀
    have hB : ∏ j ∈ 𝒬.image blk, z ^ (2 * gL b j) ≤ z ^ (4 * b + 12) := by
      rw [← Real.rpow_sum_of_pos hz0, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hz1 ?_
      rw [← Finset.mul_sum]
      push_cast
      linarith [level_sum_le b (𝒬.image blk)]
    exact mul_le_mul hA hB (Finset.prod_nonneg fun j _ => (Real.rpow_pos_of_pos hz0 _).le)
      (zero_le_one.trans hD₀)
  · -- `Λ ≤ Λ_G(b)`
    have hterm : ∀ j ∈ 𝒬.image blk,
        (if (𝒬.filter fun 𝔭 => blk 𝔭 = j).card ≤ k j then 0 else
          (∑ 𝔭 ∈ 𝒬.filter (fun 𝔭 => blk 𝔭 = j), hF K 𝔭) ^ (k j + 1)
          / ((k j + 1).factorial : ℝ) / Block.P (hF K) (𝒬.filter fun 𝔭 => blk 𝔭 = j))
        ≤ Real.exp (7 * G) * (1 / 2) ^ b * (1 / 2) ^ j := by
      intro j _
      split_ifs with hc
      · positivity
      have hj : j ≠ 0 := by
        rintro rfl
        rw [hk0] at hc
        exact hc hcard0
      set Qj := 𝒬.filter fun 𝔭 => blk 𝔭 = j with hQj
      have hmem : ∀ 𝔭 ∈ Qj, w₀ ≤ (qv K 𝔭 : ℝ) ∧ z < (qv K 𝔭 : ℝ) ^ (2 ^ j) ∧
          (qv K 𝔭 : ℝ) ^ (2 ^ (j - 1)) ≤ z := by
        intro 𝔭 h
        obtain ⟨h𝔭, hbj⟩ := Finset.mem_filter.1 h
        have hw : w₀ ≤ (qv K 𝔭 : ℝ) := by
          by_contra hlt'
          exact hj (hbj ▸ hlt 𝔭 (not_le.1 hlt'))
        have := hspec 𝔭 h𝔭 hw
        rw [hbj] at this
        exact ⟨hw, this.2⟩
      set Z : ℝ := z ^ (((2 ^ j : ℕ) : ℝ)⁻¹) with hZdef
      have hZ0 : 0 ≤ Z := (Real.rpow_pos_of_pos hz0 _).le
      have hZ : Z ^ (2 ^ j) = z := Real.rpow_inv_natCast_pow hz0.le (pow_pos two_pos _).ne'
      have hint : ∀ 𝔭 ∈ Qj, max Z w₀ ≤ (qv K 𝔭 : ℝ) ∧ (qv K 𝔭 : ℝ) ≤ max Z w₀ ^ 2 := by
        intro 𝔭 h
        obtain ⟨hw, hlt', hle⟩ := hmem 𝔭 h
        have a1 : Z < (qv K 𝔭 : ℝ) := by
          rw [← hZ] at hlt'
          exact (pow_lt_pow_iff_left₀ hZ0 (hq0 𝔭) (pow_pos two_pos _).ne').1 hlt'
        have a2 : (qv K 𝔭 : ℝ) ≤ Z ^ 2 := by
          have e : (Z ^ 2) ^ (2 ^ (j - 1)) = z := by
            obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
            rw [← hZ, ← pow_mul, Nat.succ_sub_one, pow_succ, mul_comm]
          rw [← e] at hle
          exact (pow_le_pow_iff_left₀ (hq0 𝔭) (sq_nonneg Z) (pow_pos two_pos _).ne').1 hle
        exact ⟨max_le a1.le hw, a2.trans (pow_le_pow_left₀ hZ0 (le_max_left _ _) 2)⟩
      have hsum1 : ∑ 𝔭 ∈ Qj, 1 / (qv K 𝔭 : ℝ) ≤ G := hMer (max Z w₀) Qj (le_max_right _ _) hint
      have hu : ∀ 𝔭 ∈ Qj, 0 ≤ 1 / (qv K 𝔭 : ℝ) ∧ 1 / (qv K 𝔭 : ℝ) ≤ 1 / 4 := fun 𝔭 h =>
        ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (hw₀.trans (hmem 𝔭 h).1)⟩
      have hGj : ∑ 𝔭 ∈ Qj, hF K 𝔭 ≤ 2 * G := by
        refine le_trans (Finset.sum_le_sum (g := fun 𝔭 => 2 * (1 / (qv K 𝔭 : ℝ))) fun 𝔭 h => ?_)
          (by rw [← Finset.mul_sum]; linarith)
        unfold hF
        nlinarith [mul_nonneg (hu 𝔭 h).1 (hu 𝔭 h).1]
      have hGj0 : 0 ≤ ∑ 𝔭 ∈ Qj, hF K 𝔭 := Finset.sum_nonneg fun 𝔭 h => by
        unfold hF
        nlinarith [(hu 𝔭 h).1, (hu 𝔭 h).2, mul_nonneg (hu 𝔭 h).1 (hu 𝔭 h).1]
      have hVj : Real.exp (-(3 * G)) ≤ Block.P (hF K) Qj := by
        calc Real.exp (-(3 * G)) ≤ Real.exp (∑ 𝔭 ∈ Qj, -(3 * (1 / (qv K 𝔭 : ℝ)))) := by
              rw [Real.exp_le_exp, Finset.sum_neg_distrib, ← Finset.mul_sum]
              linarith
          _ = ∏ 𝔭 ∈ Qj, Real.exp (-(3 * (1 / (qv K 𝔭 : ℝ)))) := Real.exp_sum _ _
          _ ≤ Block.P (hF K) Qj := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
              fun 𝔭 h => (exp_le_one_sub_sq (hu 𝔭 h).1 (hu 𝔭 h).2).trans_eq (by unfold hF; ring)
      have hn : b + j ≤ k j + 1 := by rw [hkj j hj]; omega
      have s1 : (∑ 𝔭 ∈ Qj, hF K 𝔭) ^ (k j + 1) / ((k j + 1).factorial : ℝ) / Block.P (hF K) Qj
          ≤ (2 * G) ^ (k j + 1) / ((k j + 1).factorial : ℝ) / Real.exp (-(3 * G)) :=
        div_le_div₀ (by positivity)
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ hGj0 hGj _) (by positivity))
          (Real.exp_pos _) hVj
      have s2 := pow_div_factorial_le (x := 2 * G) (by positivity) (k j + 1)
      have s3 : (1 / 2 : ℝ) ^ (k j + 1) ≤ (1 / 2) ^ b * (1 / 2) ^ j := by
        rw [← pow_add]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have s4 : (2 * G) ^ (k j + 1) / ((k j + 1).factorial : ℝ) / Real.exp (-(3 * G))
          ≤ Real.exp (2 * (2 * G)) * ((1 / 2) ^ b * (1 / 2) ^ j) * Real.exp (3 * G) := by
        rw [Real.exp_neg, div_inv_eq_mul]
        exact mul_le_mul_of_nonneg_right (s2.trans (mul_le_mul_of_nonneg_left s3
          (Real.exp_pos _).le)) (Real.exp_pos _).le
      refine s1.trans (s4.trans_eq ?_)
      have : Real.exp (7 * G) = Real.exp (2 * (2 * G)) * Real.exp (3 * G) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (geom_le (𝒬.image blk))
      (show (0 : ℝ) ≤ Real.exp (7 * G) * (1 / 2) ^ b by positivity)
    exact this.trans_eq (by unfold LamB; ring)

/-! ## Lemma R from the remaining hypotheses -/

/-- `nc:eq:R1` for balanced radii, from (P) `SplitPair`, (L) `BlockMertens`, (L) `VLower`. -/
theorem r1Balanced_of_blocks {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (c : ℝ) (hSP : SplitPair K)
    (hM : BlockMertens K) (hV : VLower K) : R1Balanced K 𝔞 c :=
  r1Balanced_of K h𝔞 c (splitSieve_of K hSP hM h𝔞) hV

/-- **Lemma `nc:lem:R` for balanced radii**, from (P) `SplitPair`, `Dichotomy`, `CaseII` and
(L) `BlockMertens`, `VLower`. -/
theorem lemmaRBalanced_of_blocks {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (c : ℝ) (hSP : SplitPair K)
    (hM : BlockMertens K) (hV : VLower K) (hD : Dichotomy K 𝔞 c) (hII : CaseII K 𝔞 c) :
    LemmaRBalanced K 𝔞 c :=
  lemmaRBalanced_of K h𝔞 c (splitSieve_of K hSP hM h𝔞) hV hD hII

/-- **Lemma `nc:lem:R`** (`LemmaR` of `SettingStatements.lean`), from the same hypotheses. -/
theorem lemmaR_of_blocks {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (hSP : SplitPair K) (hM : BlockMertens K)
    (hV : VLower K) (hD : Dichotomy K 𝔞 (balConst K)) (hII : CaseII K 𝔞 (balConst K)) :
    LemmaR K 𝔞 :=
  lemmaR_of K h𝔞 (splitSieve_of K hSP hM h𝔞) hV hD hII

end

end LemR
end PartIV
end ArithmeticRigidity
