/-
# Part IV, Lemma `nc:lem:R`, item 0: the block sieve (Lemmas `cm:lem:comb`, `cm:lem:mainterms`)

Paper: `hexagon/part3.tex`, Section `cm:sec:sieve`, "A block sieve" (Lemma `cm:lem:comb`,
combinatorial inequalities; Lemma `cm:lem:mainterms`, main terms); `part4.tex`, proof of
Lemma `nc:lem:R`, item 0 ("no change").

Both lemmas are proved here in one form, for a weight `h : α → [0, 1]` on an abstract set of
"primes" (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`). For a finite
set `Q` and `k, n : ℕ`:

* `U h Q k = ∑_{T ⊆ Q, |T| ≤ k} (-1)^{|T|} h(T)`, `E h Q n = ∑_{T ⊆ Q, |T| = n} h(T)`,
  `P h Q = ∏_{p ∈ Q} (1 - h(p))`, where `h(T) = ∏_{p ∈ T} h(p)`;
* `bonferroni`: `0 ≤ (-1)^k (U h Q k - P h Q)` (the weighted Bonferroni inequalities);
  `P_le_U`, `U_le_P_add_E`: for even `k`, `P ≤ U_k ≤ P + E_{k+1}`; `U_eq_P`: `U_k = P` for
  `k ≥ |Q|`;
* `E_le`: `E h Q n ≤ (∑_{p ∈ Q} h(p))^n / n!`;
* `prod_bounds`: for blocks `j ∈ s` with `0 ≤ x_j ≤ U_j ≤ x_j + e_j`,
  `∏ x_j ≤ ∏ U_j ≤ ∏ x_j + ∑_l e_l ∏_{j ≠ l} U_j` (the telescoping step of `cm:lem:comb`);
* `error_le`: if moreover `x_j > 0`, then `∑_l e_l ∏_{j ≠ l} U_j ≤ (∏ x_j) Λ e^Λ` with
  `Λ = ∑_j e_j / x_j` (`cm:lem:mainterms`);
* **`block_sieve`**: for blocks `Q_j` and truncations `k_j` (`k_j` even, or `k_j ≥ |Q_j|`),
  `∏_j P_j ≤ ∏_j U_j(k_j) ≤ ∏_j P_j + ∑_l E_l(k_l + 1) ∏_{j ≠ l} U_j(k_j)`, and
  `0 ≤ ∑_l E_l(k_l + 1) ∏_{j ≠ l} U_j(k_j) ≤ (∏_j P_j) Λ e^Λ` if `h < 1`,
  `Λ = ∑_j G_j^{k_j+1} / ((k_j+1)! P_j)`, `G_j = ∑_{p ∈ Q_j} h(p)`.

With `h = 1_{𝒟(y)}` (the indicator of the primes dividing `𝔪_{N(y)}`) this is `cm:eq:comb`:
`∏_j P_j = 1[𝒟 = ∅]`, `∏_j U_j = ϑ⁺(𝒟)`, `E_l(k_l+1) = binom(ω_l, k_l+1)`. With `h = g` it is
Lemma `cm:lem:mainterms`: `∏_j P_j = V`, `∏_j U_j = ∑_T c⁺_T g(T)`.

## ISSUES

1. The paper proves `cm:lem:comb` from the identity `∑_{i ≤ k} (-1)^i binom(ω, i) =
   (-1)^k binom(ω-1, k)` and `cm:lem:mainterms` by taking expectations over a random set. Here
   both follow from the weighted Bonferroni inequalities `bonferroni` (induction on `Q`), which
   avoids the probabilistic argument. No error was found in either lemma.
2. Not formalized here: the expansion of `∏_j U_j` and of the error term into the coefficients
   `c⁺_T`, `c^ℰ_T` (and then into the ideals `𝔠 ∈ A(T)`), which is what `SplitSieve`
   (`LemRSieve.lean`) needs in addition.
-/
import Mathlib

open Finset

namespace ArithmeticRigidity
namespace PartIV
namespace LemR
namespace Block

variable {α : Type*} [DecidableEq α]

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- `U_k(Q) = ∑_{T ⊆ Q, |T| ≤ k} (-1)^{|T|} h(T)`. -/
def U (h : α → ℝ) (Q : Finset α) (k : ℕ) : ℝ :=
  ∑ T ∈ Q.powerset, if T.card ≤ k then (-1) ^ T.card * ∏ p ∈ T, h p else 0

/-- `E_n(Q) = ∑_{T ⊆ Q, |T| = n} h(T)`. -/
def E (h : α → ℝ) (Q : Finset α) (n : ℕ) : ℝ :=
  ∑ T ∈ Q.powerset, if T.card = n then ∏ p ∈ T, h p else 0

/-- `P(Q) = ∏_{p ∈ Q} (1 - h(p))`. -/
def P (h : α → ℝ) (Q : Finset α) : ℝ := ∏ p ∈ Q, (1 - h p)

theorem U_empty (h : α → ℝ) (k : ℕ) : U h ∅ k = 1 := by simp [U]

theorem U_zero (h : α → ℝ) (Q : Finset α) : U h Q 0 = 1 := by
  unfold U
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro T _ hT
    rw [if_neg]
    rw [Nat.le_zero, Finset.card_eq_zero]
    exact hT
  · intro h0; simp at h0

theorem U_insert_succ (h : α → ℝ) {Q : Finset α} {p : α} (hp : p ∉ Q) (k : ℕ) :
    U h (insert p Q) (k + 1) = U h Q (k + 1) - h p * U h Q k := by
  unfold U
  rw [Finset.sum_powerset_insert hp, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun T hT => ?_
  have hpT : p ∉ T := fun h' => hp (Finset.mem_powerset.1 hT h')
  rw [Finset.card_insert_of_notMem hpT, Finset.prod_insert hpT]
  by_cases hc : T.card ≤ k
  · rw [if_pos (Nat.succ_le_succ hc), if_pos hc, pow_succ]; ring
  · rw [if_neg (fun h' => hc (Nat.succ_le_succ_iff.1 h')), if_neg hc]; ring

theorem E_empty_succ (h : α → ℝ) (n : ℕ) : E h ∅ (n + 1) = 0 := by simp [E]

theorem E_zero (h : α → ℝ) (Q : Finset α) : E h Q 0 = 1 := by
  unfold E
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro T _ hT
    rw [if_neg]
    rw [Finset.card_eq_zero]
    exact hT
  · intro h0; simp at h0

theorem E_insert_succ (h : α → ℝ) {Q : Finset α} {p : α} (hp : p ∉ Q) (n : ℕ) :
    E h (insert p Q) (n + 1) = E h Q (n + 1) + h p * E h Q n := by
  unfold E
  rw [Finset.sum_powerset_insert hp, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun T hT => ?_
  have hpT : p ∉ T := fun h' => hp (Finset.mem_powerset.1 hT h')
  rw [Finset.card_insert_of_notMem hpT, Finset.prod_insert hpT]
  by_cases hc : T.card = n
  · rw [if_pos (by rw [hc]), if_pos hc]
  · rw [if_neg (fun h' => hc (Nat.succ_injective h')), if_neg hc, mul_zero]

theorem E_nonneg {h : α → ℝ} (h0 : ∀ p, 0 ≤ h p) (Q : Finset α) (n : ℕ) : 0 ≤ E h Q n := by
  unfold E
  refine Finset.sum_nonneg fun T _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun p _ => h0 p
  · exact le_rfl

theorem E_eq_zero (h : α → ℝ) {Q : Finset α} {n : ℕ} (hn : Q.card < n) : E h Q n = 0 := by
  unfold E
  refine Finset.sum_eq_zero fun T hT => ?_
  rw [if_neg]
  intro hc
  have := Finset.card_le_card (Finset.mem_powerset.1 hT)
  omega

/-- `U_{k+1} = U_k + (-1)^{k+1} E_{k+1}`. -/
theorem U_succ (h : α → ℝ) (Q : Finset α) (k : ℕ) :
    U h Q (k + 1) = U h Q k + (-1) ^ (k + 1) * E h Q (k + 1) := by
  unfold U E
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hc : T.card ≤ k
  · rw [if_pos (Nat.le_succ_of_le hc), if_pos hc, if_neg (by omega), mul_zero, add_zero]
  · by_cases hc' : T.card = k + 1
    · rw [if_pos hc'.le, if_neg hc, if_pos hc', hc', zero_add]
    · rw [if_neg (by omega), if_neg hc, if_neg hc', mul_zero, add_zero]

theorem P_nonneg {h : α → ℝ} (h1 : ∀ p, h p ≤ 1) (Q : Finset α) : 0 ≤ P h Q :=
  Finset.prod_nonneg fun p _ => sub_nonneg.2 (h1 p)

theorem P_le_one {h : α → ℝ} (h0 : ∀ p, 0 ≤ h p) (h1 : ∀ p, h p ≤ 1) (Q : Finset α) :
    P h Q ≤ 1 :=
  Finset.prod_le_one₀ (fun p _ => sub_nonneg.2 (h1 p)) fun p _ => by linarith [h0 p]

theorem P_pos {h : α → ℝ} (h1 : ∀ p, h p < 1) (Q : Finset α) : 0 < P h Q :=
  Finset.prod_pos fun p _ => sub_pos.2 (h1 p)

/-- **The weighted Bonferroni inequalities**: `(-1)^k (U_k(Q) - P(Q)) ≥ 0`. -/
theorem bonferroni {h : α → ℝ} (h0 : ∀ p, 0 ≤ h p) (h1 : ∀ p, h p ≤ 1) (Q : Finset α) :
    ∀ k : ℕ, 0 ≤ (-1 : ℝ) ^ k * (U h Q k - P h Q) := by
  induction Q using Finset.induction_on with
  | empty => intro k; simp [U_empty, P]
  | insert p Q hp ih =>
    intro k
    have hP : P h (insert p Q) = (1 - h p) * P h Q := by
      unfold P; rw [Finset.prod_insert hp]
    cases k with
    | zero =>
      rw [U_zero, pow_zero, one_mul, sub_nonneg]
      exact P_le_one h0 h1 _
    | succ k =>
      rw [U_insert_succ h hp, hP]
      have e : (-1 : ℝ) ^ (k + 1) * (U h Q (k + 1) - h p * U h Q k - (1 - h p) * P h Q)
          = (-1) ^ (k + 1) * (U h Q (k + 1) - P h Q) + h p * ((-1) ^ k * (U h Q k - P h Q)) := by
        rw [pow_succ]; ring
      rw [e]
      exact add_nonneg (ih (k + 1)) (mul_nonneg (h0 p) (ih k))

theorem P_le_U {h : α → ℝ} (h0 : ∀ p, 0 ≤ h p) (h1 : ∀ p, h p ≤ 1) (Q : Finset α) {k : ℕ}
    (hk : Even k) : P h Q ≤ U h Q k := by
  have := bonferroni h0 h1 Q k
  rw [hk.neg_one_pow, one_mul] at this
  linarith

theorem U_le_P_add_E {h : α → ℝ} (h0 : ∀ p, 0 ≤ h p) (h1 : ∀ p, h p ≤ 1) (Q : Finset α) {k : ℕ}
    (hk : Even k) : U h Q k ≤ P h Q + E h Q (k + 1) := by
  have := bonferroni h0 h1 Q (k + 1)
  rw [U_succ, hk.add_one.neg_one_pow] at this
  linarith

/-- The sum is not truncated if `k ≥ |Q|`: `U_k(Q) = P(Q)`. -/
theorem U_eq_P {h : α → ℝ} (h0 : ∀ p, 0 ≤ h p) (h1 : ∀ p, h p ≤ 1) (Q : Finset α) {k : ℕ}
    (hk : Q.card ≤ k) : U h Q k = P h Q := by
  have a := bonferroni h0 h1 Q k
  have b := bonferroni h0 h1 Q (k + 1)
  rw [U_succ, E_eq_zero h (by omega), mul_zero, add_zero, pow_succ] at b
  have : (-1 : ℝ) ^ k * (U h Q k - P h Q) = 0 := by linarith
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' (pow_ne_zero _ (by norm_num))
  · linarith

theorem add_pow_ge {G t : ℝ} (hG : 0 ≤ G) (ht : 0 ≤ t) (n : ℕ) :
    G ^ (n + 1) + (n + 1) * t * G ^ n ≤ (G + t) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ G ^ n := pow_nonneg hG n
    have h2 := mul_le_mul_of_nonneg_right ih (add_nonneg hG ht)
    have e1 : (G + t) ^ (n + 1 + 1) = (G + t) ^ (n + 1) * (G + t) := pow_succ _ _
    have e2 : G ^ (n + 1 + 1) = G ^ n * G * G := by ring
    have e3 : G ^ (n + 1) = G ^ n * G := pow_succ _ _
    rw [e1, e2]
    rw [e3] at h2 ⊢
    push_cast
    nlinarith [mul_nonneg (mul_nonneg h1 ht) ht, mul_nonneg h1 hG]

/-- `n! E_n(Q) ≤ G^n`, `G = ∑_{p ∈ Q} h(p)`. -/
theorem factorial_mul_E_le {h : α → ℝ} (h0 : ∀ p, 0 ≤ h p) (Q : Finset α) :
    ∀ n : ℕ, (n.factorial : ℝ) * E h Q n ≤ (∑ p ∈ Q, h p) ^ n := by
  induction Q using Finset.induction_on with
  | empty =>
    intro n
    cases n with
    | zero => simp [E_zero]
    | succ n => rw [E_empty_succ, mul_zero]; simp
  | insert p Q hp ih =>
    intro n
    cases n with
    | zero => simp [E_zero]
    | succ n =>
      rw [E_insert_succ h hp, Finset.sum_insert hp, Nat.factorial_succ]
      have hG : 0 ≤ ∑ q ∈ Q, h q := Finset.sum_nonneg fun q _ => h0 q
      have a := ih (n + 1)
      have b := ih n
      rw [Nat.factorial_succ] at a
      push_cast at a ⊢
      have c := add_pow_ge hG (h0 p) n
      have d : ((n : ℝ) + 1) * h p * ((n.factorial : ℝ) * E h Q n)
          ≤ ((n : ℝ) + 1) * h p * (∑ q ∈ Q, h q) ^ n :=
        mul_le_mul_of_nonneg_left b (mul_nonneg (by positivity) (h0 p))
      rw [add_comm (h p)]
      nlinarith

theorem E_le {h : α → ℝ} (h0 : ∀ p, 0 ≤ h p) (Q : Finset α) (n : ℕ) :
    E h Q n ≤ (∑ p ∈ Q, h p) ^ n / n.factorial := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact factorial_mul_E_le h0 Q n

/-! ## Products over blocks -/

variable {ι : Type*} [DecidableEq ι]

/-- The telescoping step of `cm:lem:comb`. -/
theorem prod_bounds (s : Finset ι) (x u e : ι → ℝ) (hx : ∀ j ∈ s, 0 ≤ x j)
    (hxu : ∀ j ∈ s, x j ≤ u j) (hue : ∀ j ∈ s, u j ≤ x j + e j) :
    ∏ j ∈ s, x j ≤ ∏ j ∈ s, u j ∧
      ∏ j ∈ s, u j ≤ ∏ j ∈ s, x j + ∑ l ∈ s, e l * ∏ j ∈ s.erase l, u j := by
  refine ⟨Finset.prod_le_prod₀ hx hxu, ?_⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      (fun j hj => hxu j (Finset.mem_insert_of_mem hj))
      (fun j hj => hue j (Finset.mem_insert_of_mem hj))
    have hxa := hx a (Finset.mem_insert_self a s)
    have hua := hue a (Finset.mem_insert_self a s)
    have hu0 : ∀ j ∈ s, 0 ≤ u j := fun j hj =>
      (hx j (Finset.mem_insert_of_mem hj)).trans (hxu j (Finset.mem_insert_of_mem hj))
    have hpu : 0 ≤ ∏ j ∈ s, u j := Finset.prod_nonneg hu0
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.erase_insert ha]
    have h1 : ∑ l ∈ s, e l * ∏ j ∈ (insert a s).erase l, u j
        = u a * ∑ l ∈ s, e l * ∏ j ∈ s.erase l, u j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hla : a ≠ l := fun h => ha (h ▸ hl)
      rw [Finset.erase_insert_of_ne hla, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring
    rw [h1]
    have he0 : 0 ≤ ∑ l ∈ s, e l * ∏ j ∈ s.erase l, u j := by
      refine Finset.sum_nonneg fun l hl => mul_nonneg ?_ (Finset.prod_nonneg fun j hj =>
        hu0 j (Finset.mem_of_mem_erase hj))
      have := hxu l (Finset.mem_insert_of_mem hl)
      have := hue l (Finset.mem_insert_of_mem hl)
      linarith
    have hxua := hxu a (Finset.mem_insert_self a s)
    nlinarith [mul_le_mul_of_nonneg_left ih' hxa, mul_le_mul_of_nonneg_right hua hpu,
      mul_le_mul_of_nonneg_right hxua he0]

/-- `cm:lem:mainterms`: `∑_l e_l ∏_{j ≠ l} u_j ≤ (∏ x_j) Λ e^Λ`, `Λ = ∑_j e_j / x_j`. -/
theorem error_le (s : Finset ι) (x u e : ι → ℝ) (hx : ∀ j ∈ s, 0 < x j)
    (hxu : ∀ j ∈ s, x j ≤ u j) (hue : ∀ j ∈ s, u j ≤ x j + e j) :
    ∑ l ∈ s, e l * ∏ j ∈ s.erase l, u j
      ≤ (∏ j ∈ s, x j) * ((∑ j ∈ s, e j / x j) * Real.exp (∑ j ∈ s, e j / x j)) := by
  have he0 : ∀ j ∈ s, 0 ≤ e j := fun j hj => by
    have := hxu j hj; have := hue j hj; linarith
  have hlam0 : ∀ j ∈ s, 0 ≤ e j / x j := fun j hj => div_nonneg (he0 j hj) (hx j hj).le
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have h1 : ∏ j ∈ s.erase l, u j ≤ ∏ j ∈ s.erase l, x j * Real.exp (e j / x j) := by
    refine Finset.prod_le_prod₀ (fun j hj => ?_) fun j hj => ?_
    · have hj' := Finset.mem_of_mem_erase hj
      exact (hx j hj').le.trans (hxu j hj')
    · have hj' := Finset.mem_of_mem_erase hj
      have h2 := Real.add_one_le_exp (e j / x j)
      have h3 : x j + e j = x j * (e j / x j + 1) := by
        have := (hx j hj').ne'
        field_simp
        ring
      calc u j ≤ x j + e j := hue j hj'
        _ = x j * (e j / x j + 1) := h3
        _ ≤ x j * Real.exp (e j / x j) := mul_le_mul_of_nonneg_left h2 (hx j hj').le
  have h2 : ∏ j ∈ s.erase l, x j * Real.exp (e j / x j)
      = (∏ j ∈ s.erase l, x j) * Real.exp (∑ j ∈ s.erase l, e j / x j) := by
    rw [Finset.prod_mul_distrib, Real.exp_sum]
  have h3 : Real.exp (∑ j ∈ s.erase l, e j / x j) ≤ Real.exp (∑ j ∈ s, e j / x j) := by
    refine Real.exp_le_exp.2 (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun j hj _ => hlam0 j hj)
  have h4 : (∏ j ∈ s, x j) = x l * ∏ j ∈ s.erase l, x j := (Finset.mul_prod_erase s x hl).symm
  have hpx : 0 ≤ ∏ j ∈ s.erase l, x j :=
    Finset.prod_nonneg fun j hj => (hx j (Finset.mem_of_mem_erase hj)).le
  calc e l * ∏ j ∈ s.erase l, u j
      ≤ e l * ((∏ j ∈ s.erase l, x j) * Real.exp (∑ j ∈ s, e j / x j)) := by
        refine mul_le_mul_of_nonneg_left ?_ (he0 l hl)
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left h3 hpx)
    _ = (∏ j ∈ s, x j) * (e l / x l * Real.exp (∑ j ∈ s, e j / x j)) := by
        rw [h4]
        have := (hx l hl).ne'
        field_simp

/-! ## The block sieve -/

/-- The error term `ℰ = ∑_l E_l(k_l + 1) ∏_{j ≠ l} U_j(k_j)`. -/
def Err (h : α → ℝ) (s : Finset ι) (Q : ι → Finset α) (k : ι → ℕ) : ℝ :=
  ∑ l ∈ s, E h (Q l) (k l + 1) * ∏ j ∈ s.erase l, U h (Q j) (k j)

theorem block_local {h : α → ℝ} (h0 : ∀ p, 0 ≤ h p) (h1 : ∀ p, h p ≤ 1) (Q : Finset α) {k : ℕ}
    (hk : Even k ∨ Q.card ≤ k) :
    P h Q ≤ U h Q k ∧ U h Q k ≤ P h Q + E h Q (k + 1) := by
  rcases hk with hk | hk
  · exact ⟨P_le_U h0 h1 Q hk, U_le_P_add_E h0 h1 Q hk⟩
  · rw [U_eq_P h0 h1 Q hk]
    exact ⟨le_rfl, by linarith [E_nonneg h0 Q (k + 1)]⟩

/-- **Lemmas `cm:lem:comb` and `cm:lem:mainterms`, first parts**:
`∏_j P_j ≤ ∏_j U_j ≤ ∏_j P_j + ℰ` and `ℰ ≥ 0`. -/
theorem block_sieve {h : α → ℝ} (h0 : ∀ p, 0 ≤ h p) (h1 : ∀ p, h p ≤ 1) (s : Finset ι)
    (Q : ι → Finset α) (k : ι → ℕ) (hk : ∀ j ∈ s, Even (k j) ∨ (Q j).card ≤ k j) :
    ∏ j ∈ s, P h (Q j) ≤ ∏ j ∈ s, U h (Q j) (k j) ∧
      ∏ j ∈ s, U h (Q j) (k j) ≤ ∏ j ∈ s, P h (Q j) + Err h s Q k ∧ 0 ≤ Err h s Q k := by
  have hb := prod_bounds s (fun j => P h (Q j)) (fun j => U h (Q j) (k j))
    (fun j => E h (Q j) (k j + 1)) (fun j _ => P_nonneg h1 _)
    (fun j hj => (block_local h0 h1 (Q j) (hk j hj)).1)
    (fun j hj => (block_local h0 h1 (Q j) (hk j hj)).2)
  refine ⟨hb.1, hb.2, ?_⟩
  unfold Err
  refine Finset.sum_nonneg fun l _ => mul_nonneg (E_nonneg h0 _ _) (Finset.prod_nonneg fun j hj =>
    (P_nonneg h1 _).trans (block_local h0 h1 (Q j) (hk j (Finset.mem_of_mem_erase hj))).1)

/-- **Lemma `cm:lem:mainterms`, second part**: `ℰ ≤ V Λ e^Λ` with
`Λ = ∑_j G_j^{k_j+1} / ((k_j+1)! V_j)`, when `h < 1`. -/
theorem block_error {h : α → ℝ} (h0 : ∀ p, 0 ≤ h p) (h1 : ∀ p, h p < 1) (s : Finset ι)
    (Q : ι → Finset α) (k : ι → ℕ) (hk : ∀ j ∈ s, Even (k j) ∨ (Q j).card ≤ k j) {Lam : ℝ}
    (hLam : ∑ j ∈ s, (∑ p ∈ Q j, h p) ^ (k j + 1) / (k j + 1).factorial / P h (Q j) ≤ Lam) :
    Err h s Q k ≤ (∏ j ∈ s, P h (Q j)) * (Lam * Real.exp Lam) := by
  have h1' : ∀ p, h p ≤ 1 := fun p => (h1 p).le
  have hb := error_le s (fun j => P h (Q j)) (fun j => U h (Q j) (k j))
    (fun j => E h (Q j) (k j + 1)) (fun j _ => P_pos h1 _)
    (fun j hj => (block_local h0 h1' (Q j) (hk j hj)).1)
    (fun j hj => (block_local h0 h1' (Q j) (hk j hj)).2)
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => P_nonneg h1' _))
  have hl0 : 0 ≤ ∑ j ∈ s, E h (Q j) (k j + 1) / P h (Q j) :=
    Finset.sum_nonneg fun j _ => div_nonneg (E_nonneg h0 _ _) (P_nonneg h1' _)
  have hl : ∑ j ∈ s, E h (Q j) (k j + 1) / P h (Q j) ≤ Lam :=
    le_trans (Finset.sum_le_sum fun j _ =>
      div_le_div_of_nonneg_right (E_le h0 (Q j) (k j + 1)) (P_nonneg h1' _)) hLam
  exact mul_le_mul hl (Real.exp_le_exp.2 hl) (Real.exp_pos _).le (hl0.trans hl)

/-- `block_error`, where the blocks with `|Q_j| ≤ k_j` (for which `U_j = V_j` exactly)
do not contribute to `Λ`. -/
theorem block_error' {h : α → ℝ} (h0 : ∀ p, 0 ≤ h p) (h1 : ∀ p, h p < 1) (s : Finset ι)
    (Q : ι → Finset α) (k : ι → ℕ) (hk : ∀ j ∈ s, Even (k j) ∨ (Q j).card ≤ k j) {Lam : ℝ}
    (hLam : ∑ j ∈ s, (if (Q j).card ≤ k j then 0 else
      (∑ p ∈ Q j, h p) ^ (k j + 1) / (k j + 1).factorial / P h (Q j)) ≤ Lam) :
    Err h s Q k ≤ (∏ j ∈ s, P h (Q j)) * (Lam * Real.exp Lam) := by
  have h1' : ∀ p, h p ≤ 1 := fun p => (h1 p).le
  have hb := error_le s (fun j => P h (Q j)) (fun j => U h (Q j) (k j))
    (fun j => E h (Q j) (k j + 1)) (fun j _ => P_pos h1 _)
    (fun j hj => (block_local h0 h1' (Q j) (hk j hj)).1)
    (fun j hj => (block_local h0 h1' (Q j) (hk j hj)).2)
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => P_nonneg h1' _))
  have hl0 : 0 ≤ ∑ j ∈ s, E h (Q j) (k j + 1) / P h (Q j) :=
    Finset.sum_nonneg fun j _ => div_nonneg (E_nonneg h0 _ _) (P_nonneg h1' _)
  have hl : ∑ j ∈ s, E h (Q j) (k j + 1) / P h (Q j) ≤ Lam := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hLam
    by_cases hc : (Q j).card ≤ k j
    · rw [if_pos hc, E_eq_zero h (Nat.lt_succ_of_le hc), zero_div]
    · rw [if_neg hc]
      exact div_le_div_of_nonneg_right (E_le h0 (Q j) (k j + 1)) (P_nonneg h1' _)
  exact mul_le_mul hl (Real.exp_le_exp.2 hl) (Real.exp_pos _).le (hl0.trans hl)

end Block
end LemR
end PartIV
end ArithmeticRigidity
