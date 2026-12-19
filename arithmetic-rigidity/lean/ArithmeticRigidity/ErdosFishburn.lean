/-
Corollary E of the paper: the conjectures of Erdős and Fishburn for large `k`.
-/
import ArithmeticRigidity.Main

namespace ArithmeticRigidity

open Filter in
/-- `t ↦ t / √(log 2t)` is increasing on `[1, ∞)`. -/
private lemma div_sqrt_log_mono {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    s / Real.sqrt (Real.log (2 * s)) ≤ t / Real.sqrt (Real.log (2 * t)) := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hL : 1 / 2 ≤ Real.log (2 * s) := by
    have h2 : Real.log 2 ≤ Real.log (2 * s) := Real.log_le_log (by norm_num) (by linarith)
    have := Real.log_two_gt_d9
    linarith
  have hLt : Real.log (2 * t) = Real.log (2 * s) + Real.log (t / s) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hu : Real.log (t / s) ≤ t / s - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hu' : s ^ 2 * Real.log (t / s) ≤ s * t - s ^ 2 := by
    have := mul_le_mul_of_nonneg_left hu (sq_nonneg s)
    have e : s ^ 2 * (t / s - 1) = s * t - s ^ 2 := by field_simp
    linarith
  have hu0 : 0 ≤ Real.log (t / s) := Real.log_nonneg (by rw [le_div_iff₀ hs0]; linarith)
  have hLt0 : 0 < Real.log (2 * t) := by linarith
  have key : s ^ 2 * Real.log (2 * t) ≤ t ^ 2 * Real.log (2 * s) := by
    rw [hLt]
    have h1 : 0 ≤ (t + s) * Real.log (2 * s) - s := by nlinarith
    have h2 := mul_nonneg (sub_nonneg.mpr hst) h1
    nlinarith
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr hLt0)]
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero), mul_pow, mul_pow,
    Real.sq_sqrt hLt0.le, Real.sq_sqrt (by linarith)]
  exact key

open Filter in
/-- The asymptotic facts used in Corollary E. -/
private lemma eventually_bounds (A B N : ℝ) (hA : 0 < A) (hB : 1 < B) :
    ∀ᶠ k : ℕ in atTop, 1 ≤ Real.log k ∧ N ≤ A * k * Real.sqrt (Real.log k) ∧
      1 ≤ A * k * Real.sqrt (Real.log k) ∧
      Real.log (2 * (A * k * Real.sqrt (Real.log k))) ≤ B ^ 2 * Real.log k := by
  have hε : 0 < 2 * (B ^ 2 - 1) := by nlinarith
  have h1 : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (1 / (2 * A) ^ 2) * ‖x ^ (2 * (B ^ 2 - 1))‖ :=
    (isLittleO_log_rpow_atTop hε).bound (by positivity)
  have h2 : ∀ᶠ x : ℝ in atTop, Real.exp 1 ≤ x := eventually_ge_atTop _
  have h3 : ∀ᶠ x : ℝ in atTop, max N 1 / A ≤ x := eventually_ge_atTop _
  have h := (h1.and (h2.and h3))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with k ⟨hk1, hk2, hk3⟩
  have hk0 : (0:ℝ) < k := lt_of_lt_of_le (Real.exp_pos 1) hk2
  have hlog : 1 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le hk0]; exact hk2
  have hsq : 1 ≤ Real.sqrt (Real.log k) := by
    rw [Real.one_le_sqrt]; exact hlog
  have hAk : max N 1 ≤ A * k := by
    rw [div_le_iff₀ hA] at hk3; linarith
  have hx : max N 1 ≤ A * k * Real.sqrt (Real.log k) := by
    have : A * k * 1 ≤ A * k * Real.sqrt (Real.log k) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  refine ⟨hlog, le_trans (le_max_left _ _) hx, le_trans (le_max_right _ _) hx, ?_⟩
  -- (2x)^2 ≤ k^(2 B^2)
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.rpow_nonneg hk0.le _)] at hk1
  have hx0 : 0 < 2 * (A * k * Real.sqrt (Real.log k)) := by positivity
  have h4 : (2 * (A * k * Real.sqrt (Real.log k))) ^ 2 ≤ (k:ℝ) ^ (2 * B ^ 2) := by
    have e1 : (2 * (A * k * Real.sqrt (Real.log k))) ^ 2 = (2 * A) ^ 2 * Real.log k * (k:ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
    have e2 : (k:ℝ) ^ (2 * B ^ 2) = (k:ℝ) ^ (2 * (B ^ 2 - 1)) * (k:ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (k:ℝ) 2, ← Real.rpow_add hk0]; congr 1; push_cast; ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hA2 : (0:ℝ) < (2 * A) ^ 2 := by positivity
    calc (2 * A) ^ 2 * Real.log k
        ≤ (2 * A) ^ 2 * (1 / (2 * A) ^ 2 * (k:ℝ) ^ (2 * (B ^ 2 - 1))) :=
          mul_le_mul_of_nonneg_left hk1 hA2.le
      _ = (k:ℝ) ^ (2 * (B ^ 2 - 1)) := by field_simp
  have h5 := Real.log_le_log (by positivity) h4
  rw [Real.log_pow, Real.log_rpow hk0] at h5
  push_cast at h5
  linarith

/-- Corollary E (deduction). `P` has at most `k` distances and at least `ϑ` times as many
points as every set with exactly `k` distances, where `ϑ > c_△ / c_□`. -/
theorem corollaryE_of_inputs (hD : RigidityBelow cSq) (hQ : ExactKConstruction)
    (hc : 0 < cTri ∧ cTri < cSq) (ϑ : ℝ) (hϑ : cTri / cSq < ϑ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P ≤ k →
      (∀ Q : Finset ℂ, D Q = k → ϑ * Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P := by
  obtain ⟨hc0, hc1⟩ := hc
  have hSq : 0 < cSq := hc0.trans hc1
  have hϑ0 : 0 < ϑ := lt_trans (div_pos hc0 hSq) hϑ
  have hlt : cTri / ϑ < cSq := by
    rw [div_lt_iff₀ hSq] at hϑ
    rw [div_lt_iff₀ hϑ0]; linarith
  set c : ℝ := (cTri / ϑ + cSq) / 2 with hcdef
  have hcSq : c < cSq := by rw [hcdef]; linarith
  have hcl : cTri / ϑ < c := by rw [hcdef]; linarith
  have hcpos : 0 < c := lt_trans (div_pos hc0 hϑ0) hcl
  have hinv : 1 / c < ϑ / cTri := by
    rw [div_lt_div_iff₀ hcpos hc0]
    rw [div_lt_iff₀ hϑ0] at hcl; linarith
  set A : ℝ := (ϑ / cTri + 1 / c) / 2 with hAdef
  have hA1 : 1 / c < A := by rw [hAdef]; linarith
  have hA2 : A < ϑ / cTri := by rw [hAdef]; linarith
  have hA0 : 0 < A := lt_trans (by positivity) hA1
  have hB : 1 < c * A := by
    rw [div_lt_iff₀ hcpos] at hA1; linarith
  set η : ℝ := 1 / cTri - A / ϑ with hηdef
  have hη : 0 < η := by
    rw [hηdef, sub_pos, div_lt_div_iff₀ hϑ0 hc0]
    rw [lt_div_iff₀ hc0] at hA2; linarith
  have hAη : ϑ * (1 / cTri - η) = A := by rw [hηdef]; field_simp; ring
  obtain ⟨n₀, hn₀⟩ := hD c hcSq
  obtain ⟨k₁, hk₁⟩ := hQ η hη
  obtain ⟨k₂, hk₂⟩ := Filter.eventually_atTop.mp (eventually_bounds A (c * A) n₀ hA0 hB)
  refine ⟨max k₁ k₂, fun k hk P hDP hP => ?_⟩
  obtain ⟨Q, hQk, hQc⟩ := hk₁ k (le_trans (le_max_left _ _) hk)
  obtain ⟨hlog, hxn, hx1, hxlog⟩ := hk₂ k (le_trans (le_max_right _ _) hk)
  have hPQ := hP Q hQk
  set x : ℝ := A * k * Real.sqrt (Real.log k) with hxdef
  have hxP : x ≤ P.card := by
    have := mul_le_mul_of_nonneg_left hQc hϑ0.le
    have e : ϑ * ((1 / cTri - η) * k * Real.sqrt (Real.log k)) = x := by
      rw [hxdef, ← hAη]; ring
    linarith
  apply hn₀ P
  · exact_mod_cast hxn.trans hxP
  · unfold FewDistances
    have hmono := div_sqrt_log_mono hx1 hxP
    have hsqk : 0 < Real.sqrt (Real.log k) := Real.sqrt_pos.mpr (by linarith)
    have hsq : Real.sqrt (Real.log (2 * x)) ≤ c * A * Real.sqrt (Real.log k) := by
      calc Real.sqrt (Real.log (2 * x)) ≤ Real.sqrt ((c * A) ^ 2 * Real.log k) :=
            Real.sqrt_le_sqrt hxlog
        _ = c * A * Real.sqrt (Real.log k) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hx2 : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
    have hkx : (k:ℝ) ≤ c * (x / Real.sqrt (Real.log (2 * x))) := by
      rw [← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.mpr hx2)]
      calc (k:ℝ) * Real.sqrt (Real.log (2 * x)) ≤ k * (c * A * Real.sqrt (Real.log k)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = c * x := by rw [hxdef]; ring
    calc (D P : ℝ) ≤ k := by exact_mod_cast hDP
      _ ≤ c * (x / Real.sqrt (Real.log (2 * x))) := hkx
      _ ≤ c * ((P.card : ℝ) / Real.sqrt (Real.log (2 * P.card))) :=
          mul_le_mul_of_nonneg_left hmono hcpos.le
      _ = c * P.card / Real.sqrt (Real.log (2 * P.card)) := by ring

/-- The strong conjecture of Erdős and Fishburn for all sufficiently large `k`: every planar
set with exactly `k` distinct distances and the largest possible number of points is similar
to a subset of the triangular lattice. Depends on GOEL and PAPER inputs. -/
theorem erdos_fishburn_strong_large_k :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P = k →
      (∀ Q : Finset ℂ, D Q = k → Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P := by
  obtain ⟨κ, -, hB⟩ := paper_dense_subsets_and_gap
  obtain ⟨-, -, -, h0, h1, -⟩ := hB
  have hSq : 0 < cSq := h0.trans h1
  obtain ⟨k₀, hk₀⟩ := corollaryE_of_inputs theoremD paper_exact_k_construction ⟨h0, h1⟩ 1
    (by rw [div_lt_one hSq]; exact h1)
  refine ⟨k₀, fun k hk P hDP hP => hk₀ k hk P hDP.le fun Q hQ => ?_⟩
  rw [one_mul]
  exact_mod_cast hP Q hQ

end ArithmeticRigidity
