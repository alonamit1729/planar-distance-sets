/-
The numerical facts `0 < c_△ < c_□ < 1.066` (paper, Theorem "The gap"), proved in Lean.

Each Euler product `∏ (1 - p⁻²)⁻¹` over primes in a residue class is compared with the
telescoping product `∏_{n = m}^{N} n² / ((n - 1)(n + 1)) = (N / (N + 1)) · m / (m - 1)` over all
integers `n ≥ m`:

* `1 ≤ P₃ ≤ (4/3) · (5/4) = 5/3`  (the prime 2, then all integers `≥ 5`);
* `9/8 ≤ P₄ ≤ (9/8) · (7/6) = 21/16`  (the prime 3, then all integers `≥ 7`).

Nothing here is assumed.
-/
import ArithmeticRigidity.Defs

namespace ArithmeticRigidity

namespace Constants

/-- The Euler factor `(1 - n⁻²)⁻¹`. -/
noncomputable def fac (n : ℕ) : ℝ := (1 - (n : ℝ) ^ (-2 : ℤ))⁻¹

lemma fac_eq {n : ℕ} (hn : 2 ≤ n) :
    fac n = (n : ℝ) ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) + 1)) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (n : ℝ) + 1 ≠ 0 := by linarith
  have h4 : (n : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (n : ℝ) ^ 2 - 1 = ((n : ℝ) - 1) * ((n : ℝ) + 1) := by ring
    rw [this]; exact mul_ne_zero h1 h3
  unfold fac
  rw [zpow_neg, zpow_ofNat]
  field_simp
  ring

lemma one_le_fac {n : ℕ} (hn : 2 ≤ n) : 1 ≤ fac n := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [fac_eq hn, le_div_iff₀ (by nlinarith)]
  nlinarith

lemma fac_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ fac n := zero_le_one.trans (one_le_fac hn)

/-- The telescoping product. -/
lemma prod_range_fac {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    ∏ i ∈ Finset.range k, fac (m + i) =
      (((m : ℝ) + k - 1) / ((m : ℝ) + k)) * ((m : ℝ) / ((m : ℝ) - 1)) := by
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  induction k with
  | zero =>
    have h0 : (m : ℝ) ≠ 0 := by linarith
    have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
    simp
    field_simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, fac_eq (by omega)]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
    have h3 : (m : ℝ) + k ≠ 0 := by linarith
    have h4 : (m : ℝ) + k - 1 ≠ 0 := by linarith
    have h5 : (m : ℝ) + k + 1 ≠ 0 := by linarith
    push_cast
    have h6 : (m : ℝ) + (k + 1) ≠ 0 := by linarith
    have h7 : (m : ℝ) + k + 1 - 1 ≠ 0 := by linarith
    field_simp
    ring

/-- A finite product of Euler factors over integers `≥ m` is at most `m / (m - 1)`. -/
lemma prod_fac_le_tail {m : ℕ} (hm : 2 ≤ m) (t : Finset ℕ) (ht : ∀ n ∈ t, m ≤ n) :
    ∏ n ∈ t, fac n ≤ (m : ℝ) / ((m : ℝ) - 1) := by
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set k : ℕ := t.sup id + 1 with hk
  have hsub : t ⊆ Finset.Ico m (m + k) := by
    intro n hn
    have : n ≤ t.sup id := Finset.le_sup (f := id) hn
    rw [Finset.mem_Ico]
    exact ⟨ht n hn, by omega⟩
  calc ∏ n ∈ t, fac n ≤ ∏ n ∈ Finset.Ico m (m + k), fac n :=
        Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun n hn => fac_nonneg (hm.trans (ht n hn)))
          (fun n hn _ => one_le_fac (hm.trans (Finset.mem_Ico.mp hn).1))
    _ = (((m : ℝ) + k - 1) / ((m : ℝ) + k)) * ((m : ℝ) / ((m : ℝ) - 1)) := by
        rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left, prod_range_fac hm]
    _ ≤ 1 * ((m : ℝ) / ((m : ℝ) - 1)) := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        apply mul_le_mul_of_nonneg_right
        · rw [div_le_one (by linarith)]; linarith
        · exact div_nonneg (by linarith) (by linarith)
    _ = (m : ℝ) / ((m : ℝ) - 1) := one_mul _

/-- A finite product of Euler factors over integers that are `a` or at least `m`. -/
lemma prod_fac_le {a m : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m) (t : Finset ℕ)
    (ht : ∀ n ∈ t, n = a ∨ m ≤ n) :
    ∏ n ∈ t, fac n ≤ fac a * ((m : ℝ) / ((m : ℝ) - 1)) := by
  have h2 : ∀ n ∈ t, 2 ≤ n := fun n hn => by rcases ht n hn with h | h <;> omega
  calc ∏ n ∈ t, fac n ≤ ∏ n ∈ insert a (t.erase a), fac n := by
        apply Finset.prod_le_prod_of_subset_of_one_le₀
        · intro n hn
          by_cases h : n = a
          · simp [h]
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hn⟩)
        · exact fun n hn => fac_nonneg (h2 n hn)
        · intro n hn _
          rcases Finset.mem_insert.mp hn with h | h
          · exact h ▸ one_le_fac ha
          · exact one_le_fac (h2 n (Finset.mem_of_mem_erase h))
    _ = fac a * ∏ n ∈ t.erase a, fac n := Finset.prod_insert (Finset.notMem_erase a t)
    _ ≤ fac a * ((m : ℝ) / ((m : ℝ) - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (fac_nonneg ha)
        apply prod_fac_le_tail hm
        intro n hn
        obtain ⟨hne, hnt⟩ := Finset.mem_erase.mp hn
        rcases ht n hnt with h | h
        · exact absurd h hne
        · exact h

lemma eulerProd_eq (m r : ℕ) :
    eulerProd m r = ∏' p : {p : ℕ // p.Prime ∧ p % m = r}, fac p := rfl

lemma summable_fac_sub_one : Summable fun n : ℕ => fac (n + 2) - 1 := by
  have hs : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    simpa using this
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · linarith [one_le_fac (n := n + 2) (by omega)]
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [fac_eq (by omega)]
    push_cast
    rw [sub_le_iff_le_add, div_le_iff₀ (by nlinarith)]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have : (1 / ((n : ℝ) + 1) ^ 2 + 1) * (((n : ℝ) + 2 - 1) * ((n : ℝ) + 2 + 1)) -
        ((n : ℝ) + 2) ^ 2 = 2 / ((n : ℝ) + 1) := by
      field_simp
      ring
    have h3 : 0 ≤ 2 / ((n : ℝ) + 1) := by positivity
    linarith

lemma multipliable_fac (m r : ℕ) :
    Multipliable fun p : {p : ℕ // p.Prime ∧ p % m = r} => fac p := by
  have hsum : Summable fun p : {p : ℕ // p.Prime ∧ p % m = r} => fac p - 1 := by
    have h := summable_fac_sub_one
    have h' : Summable fun n : ℕ => fac n - 1 := by
      rw [← summable_nat_add_iff 2]; exact h
    exact h'.subtype _
  have := Real.multipliable_one_add_of_summable hsum
  simpa using this

lemma one_le_fac_subtype {m r : ℕ} (p : {p : ℕ // p.Prime ∧ p % m = r}) : 1 ≤ fac p :=
  one_le_fac p.2.1.two_le

lemma eulerProd_le {m r a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : ∀ p : ℕ, p.Prime → p % m = r → p = a ∨ b ≤ p) :
    eulerProd m r ≤ fac a * ((b : ℝ) / ((b : ℝ) - 1)) := by
  rw [eulerProd_eq]
  refine (multipliable_fac m r).tprod_le_of_prod_le fun s => ?_
  have e : ∏ i ∈ s, fac i =
      ∏ n ∈ s.map (Function.Embedding.subtype _), fac n := by
    rw [Finset.prod_map]; rfl
  rw [e]
  apply prod_fac_le ha hb
  intro n hn
  obtain ⟨p, -, rfl⟩ := Finset.mem_map.mp hn
  exact h p p.2.1 p.2.2

lemma le_eulerProd {m r : ℕ} (p : {p : ℕ // p.Prime ∧ p % m = r}) :
    fac p ≤ eulerProd m r := by
  rw [eulerProd_eq]
  have := (multipliable_fac m r).prod_le_tprod_of_nonneg (s := {p})
    (fun i _ => zero_le_one.trans (one_le_fac_subtype i)) (fun i _ => one_le_fac_subtype i)
  simpa using this

lemma one_le_eulerProd_three : 1 ≤ eulerProd 3 2 :=
  (one_le_fac_subtype _).trans (le_eulerProd ⟨2, by norm_num, by norm_num⟩)

lemma eulerProd_three_le : eulerProd 3 2 ≤ 5 / 3 := by
  have h := eulerProd_le (m := 3) (r := 2) (a := 2) (b := 5) le_rfl (by norm_num) (by
    intro p hp hr
    by_contra hcon
    push Not at hcon
    obtain ⟨h2, h5⟩ := hcon
    have := hp.two_le
    interval_cases p
    · exact h2 rfl
    · omega
    · norm_num at hp)
  rw [fac_eq le_rfl] at h
  norm_num at h
  linarith

lemma le_eulerProd_four : 9 / 8 ≤ eulerProd 4 3 := by
  have h := le_eulerProd (m := 4) (r := 3) ⟨3, by norm_num, by norm_num⟩
  rw [fac_eq (by norm_num)] at h
  norm_num at h
  linarith

lemma eulerProd_four_le : eulerProd 4 3 ≤ 21 / 16 := by
  have h := eulerProd_le (m := 4) (r := 3) (a := 3) (b := 7) (by norm_num) (by norm_num) (by
    intro p hp hr
    by_contra hcon
    push Not at hcon
    obtain ⟨h3, h7⟩ := hcon
    have := hp.two_le
    interval_cases p
    · omega
    · exact h3 rfl
    · omega
    · omega
    · omega)
  rw [fac_eq (by norm_num)] at h
  norm_num at h
  linarith

end Constants

open Constants

/-- `c_△ > 0`. -/
theorem cTri_pos : 0 < cTri := by
  unfold cTri
  have := one_le_eulerProd_three
  have hpi := Real.pi_pos
  apply Real.sqrt_pos.mpr
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  positivity

/-- `c_△ < c_□`. -/
theorem cTri_lt_cSq : cTri < cSq := by
  unfold cTri cSq
  have h1 := one_le_eulerProd_three
  have h2 := eulerProd_three_le
  have h4 := le_eulerProd_four
  have hpi := Real.pi_pos
  have h3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h30 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  apply Real.sqrt_lt_sqrt (by positivity)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply div_lt_div_of_pos_right _ (by positivity)
  nlinarith

/-- `c_□ < 1.066`. -/
theorem cSq_lt : cSq < 1.066 := by
  unfold cSq
  have h4 := eulerProd_four_le
  have h4' := le_eulerProd_four
  have hpi := Real.pi_gt_d2
  rw [Real.sqrt_lt' (by norm_num), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

end ArithmeticRigidity
