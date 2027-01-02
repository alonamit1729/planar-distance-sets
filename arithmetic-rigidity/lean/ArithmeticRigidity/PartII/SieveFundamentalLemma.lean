import Mathlib

/-!
# The fundamental lemma of the sieve, proved

`FundamentalLemma` is the form of the fundamental lemma of sieve theory that the proof of Lemma R
(`ds:lem:R`, `LemmaRProof.lean` and `Eis/LemmaRProof.lean`) uses, and `fundamentalLemma_proof`
proves it. No `sorry`, no `axiom`; `#print axioms` gives `propext`, `Classical.choice`,
`Quot.sound`. So the sieve is not among the classical statements that the main theorems assume.

## History, and why the range of `z` matters

Until 2 January 2027 the fundamental lemma was a hypothesis, copied from Iwaniec–Kowalski,
*Analytic Number Theory*, Lemma 6.3, which is printed for all `z ≤ D`. In that range it is false:
see `SieveLemmaAsPrinted.lean` for the printed statement and a proof of its negation. The book
deduces the lemma from its Theorem 6.1, which covers `z ≤ D^{1/β}` with `β = 9κ + 1`, and applies it
with `κ + 1` in place of `κ`, so the deduction covers `z^{9κ + 10} ≤ D`. The form proved here has
this range with `κ` rounded up: `z^{9k + 10} ≤ D`, `k = ⌈κ⌉`. The proof of Lemma R uses it with
`κ = 2`, so for `z^28 ≤ D`, and this is why Lemma R is now stated for `γ ≤ 1/560` and not for
`γ ≤ 1/20`. The note `arithmetic-rigidity/sieve-lemma/sieve-lemma.pdf` of the repository gives the
counterexample and the proof in words.

A published source for a statement of this kind, with its range, is D. Koukoulopoulos, *The
Distribution of Prime Numbers*, Theorem 19.1: there `D = z^u` with `u ≥ 1 + 2/(e^{0.53/κ} - 1)`,
which is about `7.6` for `κ = 2`.

## The proof

The weights are those of the beta sieve with `β = 9k + 10`: for `d = p₁ ⋯ p_r`, `p₁ > ⋯ > p_r`, the
weight is `(-1)^r` if `p₁ ⋯ p_{m-1} p_m^{β+1} < D` for all odd `m ≤ r` (upper sieve) or for all even
`m ≤ r` (lower sieve), and `0` otherwise. They are treated as sums over decreasing lists of primes,
by recursion on the largest prime.

* `Phi_one_sign`, `ok_sum_lt`: the sign conditions and the support `d < D`.
* `Phi_sub_V`: the difference between the sieve sum and `∏ (1 - g p)` is, up to sign, a sum of
  nonnegative terms `B n`, where `B n` collects the lists whose first violated condition is the one
  at step `n`.
* `B_eq_zero_of_count`: `B n = 0` for `n ≤ s - β`, `s = log D / log z`.
* `B_le`: Rankin's trick with the factor `9`: `B n ≤ 9^{-n} ∏_{p < e^w} (1 - g p)
  ∏_{p ≥ e^w} (1 + 9 g p)`, because a violation at step `n` needs a prime of size at least `e^w`,
  `w = ((β-1)/β)^n log z`.
* `prod_large_le`: the dimension condition bounds `∏_{e^w ≤ p < z} (1 - g p)⁻¹` by
  `e^{n/9} (1 + K/log z)`; with `1 + 9 g ≤ (1 - g)^{-9}` this gives `B_bound`:
  `B n ≤ (e^{19/9}/9)^n e^{β - s} (1 + K/log z)^{10} ∏ (1 - g p)`.
* `q_lt_one`: `e^{19/9} < 9`, so the sum over `n` converges, with `C = e^β / (1 - e^{19/9}/9)`.
-/

open Finset

namespace ArithmeticRigidity.PartII.LemmaRProof

noncomputable section

/-- The primes `p` with `w ≤ p < z`. -/
def primesIn (w z : ℝ) : Finset ℕ :=
  (Finset.range (⌈z⌉₊ + 1)).filter fun p => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z

/-- `P(z)`, the product of the primes less than `z`. -/
def primorialBelow (z : ℝ) : ℕ := ∏ p ∈ primesIn 0 z, p

/-- The multiplicative function with values `g p` at the primes, on squarefree arguments. -/
def gMul (g : ℕ → ℝ) (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, g p

namespace BetaSieve

open _root_.Classical

variable (β : ℝ) (a g : ℕ → ℝ)

/-- The truncation condition at a prime `p` with remaining level `e^u`: at the odd steps
(`b = true`) one needs `p^{β+1} < e^u`, at the even steps nothing. -/
def Cond (b : Bool) (u : ℝ) (p : ℕ) : Prop := b = true → (β + 1) * a p < u

/-- The condition on the whole decreasing list of primes. -/
def ok : Bool → ℝ → List ℕ → Prop
  | _, _, [] => True
  | b, u, p :: L => Cond β a b u p ∧ ok (!b) (u - a p) L

/-- `∏_{p ∈ L} (1 - g p)`. -/
def V (L : List ℕ) : ℝ := (L.map fun p => 1 - g p).prod

/-- The truncated sum `∑ (-1)^r g(p₁) ⋯ g(p_r)` over the sublists of `L` that satisfy `ok`. -/
def Phi : Bool → ℝ → List ℕ → ℝ
  | _, _, [] => 1
  | b, u, p :: L => Phi b u L - if Cond β a b u p then g p * Phi (!b) (u - a p) L else 0

/-- The part of the truncation error that comes from a first violation at step `n`. -/
def B : ℕ → Bool → ℝ → List ℕ → ℝ
  | 0, _, _, _ => 0
  | _ + 1, _, _, [] => 0
  | n + 1, b, u, p :: L => B (n + 1) b u L + g p *
      if Cond β a b u p then B n (!b) (u - a p) L else if n = 0 then V g L else 0

@[simp] theorem V_nil : V g [] = 1 := rfl

@[simp] theorem V_cons (p : ℕ) (L : List ℕ) : V g (p :: L) = (1 - g p) * V g L := by simp [V]

@[simp] theorem B_zero (b : Bool) (u : ℝ) (L : List ℕ) : B β a g 0 b u L = 0 := by
  cases L <;> simp [B]

@[simp] theorem B_nil (n : ℕ) (b : Bool) (u : ℝ) : B β a g n b u [] = 0 := by
  cases n <;> simp [B]

theorem B_cons (n : ℕ) (b : Bool) (u : ℝ) (p : ℕ) (L : List ℕ) :
    B β a g (n + 1) b u (p :: L) = B β a g (n + 1) b u L + g p *
      if Cond β a b u p then B β a g n (!b) (u - a p) L else if n = 0 then V g L else 0 := by
  rw [B]

theorem cond_false (u : ℝ) (p : ℕ) : Cond β a false u p := by simp [Cond]

theorem V_nonneg {L : List ℕ} (hg : ∀ p ∈ L, 0 ≤ g p ∧ g p ≤ 1) : 0 ≤ V g L := by
  refine List.prod_nonneg fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  linarith [(hg p hp).2]

/-! ### The sign conditions -/

theorem Phi_one_sign : ∀ (L : List ℕ) (u : ℝ), L ≠ [] →
    0 ≤ Phi β a (fun _ => 1) true u L ∧ Phi β a (fun _ => 1) false u L ≤ 0
  | [], _, h => absurd rfl h
  | p :: L, u, _ => by
    by_cases hL : L = []
    · subst hL
      simp only [Phi]
      constructor
      · split_ifs <;> norm_num
      · rw [ite_eq_left (cond_false β a u p)]; norm_num
    · have h1 := Phi_one_sign L u hL
      have h2 := Phi_one_sign L (u - a p) hL
      simp only [Phi, Bool.not_true, Bool.not_false]
      constructor
      · split_ifs
        · linarith [h1.1, h2.2]
        · linarith [h1.1]
      · rw [ite_eq_left (cond_false β a u p)]
        linarith [h1.2, h2.1]

/-! ### The support -/

theorem ok_sum_lt (hβ : 1 ≤ β) : ∀ (L : List ℕ) (b : Bool) (u : ℝ),
    L.Pairwise (fun p q => a q ≤ a p) → (∀ p ∈ L, 0 < a p) → (∀ p ∈ L, a p < u) →
    ok β a b u L → L ≠ [] → (L.map a).sum < u
  | [], _, _, _, _, _, _, h => absurd rfl h
  | p :: L, b, u, hs, hpos, hlt, hok, _ => by
    rw [List.map_cons, List.sum_cons]
    have hp0 := hpos p (by simp)
    by_cases hL : L = []
    · subst hL; simpa using hlt p (by simp)
    · obtain ⟨h1, h2⟩ := hok
      rw [List.pairwise_cons] at hs
      have key : ∀ q ∈ L, a q < u - a p := by
        cases b with
        | true =>
          intro q hq
          have h3 : (β + 1) * a p < u := h1 rfl
          nlinarith [hs.1 q hq]
        | false =>
          obtain ⟨q, L', rfl⟩ := List.exists_cons_of_ne_nil hL
          have h3 : (β + 1) * a q < u - a p := h2.1 rfl
          have hq0 := hpos q (by simp)
          intro r hr
          have h4 : a r ≤ a q := by
            rcases List.mem_cons.1 hr with rfl | hr'
            · exact le_rfl
            · exact (List.pairwise_cons.1 hs.2).1 r hr'
          nlinarith
      have := ok_sum_lt hβ L (!b) (u - a p) hs.2 (fun q hq => hpos q (by simp [hq])) key h2 hL
      linarith

/-! ### The truncation error -/

/-- `1` for the upper, `-1` for the lower sieve. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

theorem sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]

theorem Phi_sub_V : ∀ (L : List ℕ) (b : Bool) (u : ℝ) (N : ℕ), L.length < N →
    sg b * (Phi β a g b u L - V g L) = ∑ n ∈ Finset.range N, B β a g n b u L
  | [], b, u, N, _ => by simp [Phi]
  | p :: L, b, u, 0, h => by simp at h
  | p :: L, b, u, N + 1, h => by
    have hN : L.length < N := by simpa using h
    have h1 := Phi_sub_V L b u (N + 1) (by omega)
    have h2 := Phi_sub_V L (!b) (u - a p) N hN
    rw [Finset.sum_range_succ', B_zero, add_zero] at h1 ⊢
    simp only [B_cons, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← h1, V_cons, Phi]
    by_cases hc : Cond β a b u p
    · simp only [ite_eq_left hc]
      rw [← h2, sg_not]; ring
    · simp only [ite_eq_right hc]
      have hb : b = true := by
        by_contra hb
        exact hc fun h => absurd h hb
      have h3 : ∑ n ∈ Finset.range N, (if n = 0 then V g L else 0) = V g L := by
        rw [Finset.sum_ite_eq']
        rw [ite_eq_left (Finset.mem_range.2 (by omega))]
      rw [h3, hb]; simp only [sg, ite_true]; ring

/-- `c_n = ((β-1)/β)^n / (β+1)`. -/
def c (n : ℕ) : ℝ := ((β - 1) / β) ^ n / (β + 1)

variable {β}

theorem c_pos (hβ : 1 < β) (n : ℕ) : 0 < c β n := by
  unfold c
  have : 0 < (β - 1) / β := div_pos (by linarith) (by linarith)
  positivity

theorem c_le (hβ : 1 < β) (n : ℕ) : c β n * (β + 1) ≤ 1 := by
  unfold c
  rw [div_mul_cancel₀ _ (by linarith : β + 1 ≠ 0)]
  refine pow_le_one₀ (div_nonneg (by linarith) (by linarith)) ?_
  rw [div_le_one (by linarith)]; linarith

theorem c_succ (hβ : 1 < β) (n : ℕ) {u x : ℝ} (hx : β * x ≤ u) :
    c β (n + 1) * u ≤ c β n * (u - x) := by
  have h0 : 0 < β := by linarith
  have h1 : c β (n + 1) * u = c β n * ((β - 1) / β * u) := by unfold c; rw [pow_succ]; ring
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (c_pos hβ n).le
  rw [div_mul_eq_mul_div, div_le_iff₀ h0]; nlinarith

/-- No violation at step `n + 1` if all primes are less than `e^{c_n u}`. -/
theorem B_eq_zero_of_small (hβ : 1 < β) : ∀ (L : List ℕ) (n : ℕ) (b : Bool) (u : ℝ),
    (∀ p ∈ L, 0 ≤ a p ∧ a p < c β n * u) → B β a g (n + 1) b u L = 0
  | [], n, b, u, _ => by simp
  | p :: L, n, b, u, h => by
    rw [B_cons, B_eq_zero_of_small hβ L n b u fun q hq => h q (by simp [hq]), zero_add]
    obtain ⟨hp0, hp1⟩ := h p (by simp)
    have hu : 0 < u := by
      by_contra hu
      push Not at hu
      nlinarith [c_pos hβ n]
    have hp2 : (β + 1) * a p < u := by
      have := c_le hβ n
      have h3 : c β n * u * (β + 1) ≤ u := by nlinarith
      nlinarith
    rw [ite_eq_left (show Cond β a b u p from fun _ => hp2)]
    cases n with
    | zero => simp
    | succ m =>
      rw [B_eq_zero_of_small hβ L m (!b) (u - a p) fun q hq => ?_, mul_zero]
      refine ⟨(h q (by simp [hq])).1, (h q (by simp [hq])).2.trans_le (c_succ hβ m ?_)⟩
      nlinarith

/-- No violation at step `n` if `(n + β) log z ≤ u`, where all primes are less than `z`. -/
theorem B_eq_zero_of_count (hβ : 1 < β) {ℓ : ℝ} : ∀ (L : List ℕ) (n : ℕ) (b : Bool) (u : ℝ),
    (∀ p ∈ L, 0 ≤ a p ∧ a p < ℓ) → (n + β) * ℓ ≤ u → B β a g n b u L = 0
  | L, 0, b, u, _, _ => by simp
  | [], n + 1, b, u, _, _ => by simp
  | p :: L, n + 1, b, u, h, hu => by
    push_cast at hu
    obtain ⟨hp0, hp1⟩ := h p (by simp)
    have hL : ∀ q ∈ L, 0 ≤ a q ∧ a q < ℓ := fun q hq => h q (by simp [hq])
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [B_cons, B_eq_zero_of_count hβ L (n + 1) b u hL (by push_cast; exact hu), zero_add]
    have hp2 : (β + 1) * a p < u := by
      have h1 : (β + 1) * a p < (β + 1) * ℓ := by nlinarith
      nlinarith [mul_nonneg hn (hp0.trans hp1.le)]
    rw [ite_eq_left (show Cond β a b u p from fun _ => hp2),
      B_eq_zero_of_count hβ L n (!b) (u - a p) hL (by nlinarith), mul_zero]

/-- The weight of Rankin's trick: `1 - g p` at the primes less than `e^w`, `1 + 9 g p` at the
others. -/
def M (w : ℝ) (L : List ℕ) : ℝ := (L.map fun p => if a p < w then 1 - g p else 1 + 9 * g p).prod

@[simp] theorem M_cons (w : ℝ) (p : ℕ) (L : List ℕ) :
    M a g w (p :: L) = (if a p < w then 1 - g p else 1 + 9 * g p) * M a g w L := by simp [M]

theorem M_nonneg (w : ℝ) {L : List ℕ} (hg : ∀ p ∈ L, 0 ≤ g p ∧ g p < 1) : 0 ≤ M a g w L := by
  refine List.prod_nonneg fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  have := hg p hp
  split_ifs <;> linarith

theorem V_le_M (w : ℝ) : ∀ {L : List ℕ}, (∀ p ∈ L, 0 ≤ g p ∧ g p < 1) → V g L ≤ M a g w L
  | [], _ => by simp [M]
  | p :: L, hg => by
    have hL : ∀ q ∈ L, 0 ≤ g q ∧ g q < 1 := fun q hq => hg q (by simp [hq])
    have hp := hg p (by simp)
    rw [V_cons, M_cons]
    refine mul_le_mul ?_ (V_le_M w hL) (V_nonneg g fun q hq => ⟨(hL q hq).1, (hL q hq).2.le⟩) ?_
    · split_ifs <;> linarith
    · split_ifs <;> linarith

/-- Rankin's trick for the error at step `n + 1`. -/
theorem B_le (hβ : 1 < β) : ∀ (L : List ℕ) (n : ℕ) (b : Bool) (u w : ℝ),
    L.Pairwise (fun p q => a q ≤ a p) → (∀ p ∈ L, 0 ≤ a p) → (∀ p ∈ L, 0 ≤ g p ∧ g p < 1) →
    w ≤ c β n * u → (b = false → ∀ p ∈ L, β * a p ≤ u) →
    B β a g (n + 1) b u L ≤ (1 / 9) ^ (n + 1) * M a g w L
  | [], n, b, u, w, _, _, _, _, _ => by
    rw [B_nil]; unfold M; simp
  | p :: L, n, b, u, w, hs, hpos, hg, hw, hb => by
    have hM := M_nonneg a g w hg
    by_cases hpw : a p < w
    · rw [B_eq_zero_of_small a g hβ]
      · positivity
      · intro q hq
        refine ⟨hpos q hq, lt_of_le_of_lt ?_ (hpw.trans_le hw)⟩
        rcases List.mem_cons.1 hq with rfl | hq'
        · exact le_rfl
        · exact (List.pairwise_cons.1 hs).1 q hq'
    · have hL : ∀ q ∈ L, 0 ≤ g q ∧ g q < 1 := fun q hq => hg q (by simp [hq])
      have hposL : ∀ q ∈ L, 0 ≤ a q := fun q hq => hpos q (by simp [hq])
      have hML := M_nonneg a g w hL
      have hgp := hg p (by simp)
      have hp0 := hpos p (by simp)
      obtain ⟨hs1, hs2⟩ := List.pairwise_cons.1 hs
      have ih := B_le hβ L n b u w hs2 hposL hL hw fun h q hq => hb h q (by simp [hq])
      rw [B_cons, M_cons, ite_eq_right hpw]
      have key : (if Cond β a b u p then B β a g n (!b) (u - a p) L
          else if n = 0 then V g L else 0) ≤ (1 / 9) ^ n * M a g w L := by
        by_cases hc : Cond β a b u p
        · rw [ite_eq_left hc]
          cases n with
          | zero => rw [B_zero]; positivity
          | succ m =>
            have hpu : β * a p ≤ u := by
              cases b with
              | true =>
                have : (β + 1) * a p < u := hc rfl
                nlinarith
              | false => exact hb rfl p (by simp)
            refine B_le hβ L m (!b) (u - a p) w hs2 hposL hL (hw.trans (c_succ hβ m hpu)) ?_
            intro hb' q hq
            have hb1 : b = true := by cases b <;> simp_all
            have : (β + 1) * a p < u := hc hb1
            nlinarith [hs1 q hq]
        · rw [ite_eq_right hc]
          split_ifs with hn
          · subst hn
            rw [pow_zero, one_mul]; exact V_le_M a g w hL
          · positivity
      have := mul_le_mul_of_nonneg_left key hgp.1
      calc _ ≤ (1 / 9) ^ (n + 1) * M a g w L + g p * ((1 / 9) ^ n * M a g w L) := add_le_add ih this
        _ = (1 / 9) ^ (n + 1) * ((1 + 9 * g p) * M a g w L) := by rw [pow_succ]; ring

/-- `1 + 9 g ≤ (1 - g) (1 - g)^{-10}`. -/
theorem M_le (w : ℝ) : ∀ {L : List ℕ}, (∀ p ∈ L, 0 ≤ g p ∧ g p < 1) →
    M a g w L ≤ V g L * (L.map fun p => if a p < w then 1 else (1 - g p)⁻¹).prod ^ 10
  | [], _ => by simp [M]
  | p :: L, hg => by
    have hL : ∀ q ∈ L, 0 ≤ g q ∧ g q < 1 := fun q hq => hg q (by simp [hq])
    obtain ⟨h0, h1⟩ := hg p (by simp)
    have h1' : 0 < 1 - g p := by linarith
    have ih := M_le w hL
    rw [M_cons, V_cons, List.map_cons, List.prod_cons, mul_pow]
    have h2 : (if a p < w then 1 - g p else 1 + 9 * g p)
        ≤ (1 - g p) * (if a p < w then (1 : ℝ) else (1 - g p)⁻¹) ^ 10 := by
      split_ifs
      · simp
      · have h3 : 1 + g p ≤ (1 - g p)⁻¹ := by
          rw [le_inv_comm₀ (by linarith) h1', ← one_div, le_div_iff₀ (by linarith)]
          nlinarith
        have h4 : 1 + 9 * g p ≤ (1 + g p) ^ 9 := by
          have := one_add_mul_le_pow (a := g p) (by linarith) 9
          push_cast at this; linarith
        calc 1 + 9 * g p ≤ ((1 - g p)⁻¹) ^ 9 := h4.trans (pow_le_pow_left₀ (by linarith) h3 9)
          _ = (1 - g p) * (1 - g p)⁻¹ ^ 10 := by
            rw [pow_succ' _ 9, ← mul_assoc, mul_inv_cancel₀ h1'.ne', one_mul]
    calc _ ≤ ((1 - g p) * (if a p < w then (1 : ℝ) else (1 - g p)⁻¹) ^ 10) *
          (V g L * (L.map fun p => if a p < w then 1 else (1 - g p)⁻¹).prod ^ 10) :=
          mul_le_mul h2 ih (M_nonneg a g w hL) (mul_nonneg h1'.le (by positivity))
      _ = _ := by ring


theorem B_nonneg : ∀ (L : List ℕ) (n : ℕ) (b : Bool) (u : ℝ), (∀ p ∈ L, 0 ≤ g p ∧ g p ≤ 1) →
    0 ≤ B β a g n b u L
  | L, 0, b, u, _ => by simp
  | [], n + 1, b, u, _ => by simp
  | p :: L, n + 1, b, u, hg => by
    have hL : ∀ q ∈ L, 0 ≤ g q ∧ g q ≤ 1 := fun q hq => hg q (by simp [hq])
    rw [B_cons]
    refine add_nonneg (B_nonneg L (n + 1) b u hL) (mul_nonneg (hg p (by simp)).1 ?_)
    split_ifs
    · exact B_nonneg L n (!b) (u - a p) hL
    · exact V_nonneg g hL
    · exact le_rfl

/-! ### From lists to divisors -/

/-- The elements of `S` in decreasing order. -/
def srt (S : Finset ℕ) : List ℕ := S.sort (· ≥ ·)

theorem mem_srt {S : Finset ℕ} {p : ℕ} : p ∈ srt S ↔ p ∈ S := Finset.mem_sort _

theorem srt_insert {p : ℕ} {S : Finset ℕ} (h : ∀ q ∈ S, q < p) :
    srt (insert p S) = p :: srt S :=
  Finset.sort_insert _ (fun q hq => (h q hq).le) (fun hp => lt_irrefl _ (h p hp))

theorem srt_pairwise (S : Finset ℕ) : (srt S).Pairwise (fun p q => q ≤ p) :=
  Finset.pairwise_sort S (· ≥ ·)

theorem srt_ne_nil {S : Finset ℕ} (h : S.Nonempty) : srt S ≠ [] := by
  obtain ⟨p, hp⟩ := h
  exact List.ne_nil_of_mem (mem_srt.2 hp)

theorem map_srt_prod (S : Finset ℕ) (f : ℕ → ℝ) : ((srt S).map f).prod = ∏ p ∈ S, f p := by
  rw [Finset.prod_eq_multiset_prod, ← Finset.sort_eq S (· ≥ ·), Multiset.map_coe,
    Multiset.prod_coe]
  rfl

theorem map_srt_sum (S : Finset ℕ) (f : ℕ → ℝ) : ((srt S).map f).sum = ∑ p ∈ S, f p := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq S (· ≥ ·), Multiset.map_coe,
    Multiset.sum_coe]
  rfl

variable (β)

/-- `(-1)^r` if the primes of `S`, in decreasing order, satisfy the truncation conditions. -/
def Lam (b : Bool) (u : ℝ) (S : Finset ℕ) : ℝ :=
  if ok β a b u (srt S) then (-1) ^ S.card else 0

theorem sum_Lam (S : Finset ℕ) : ∀ (b : Bool) (u : ℝ),
    ∑ t ∈ S.powerset, Lam β a b u t * ∏ p ∈ t, g p = Phi β a g b u (srt S) := by
  induction S using Finset.induction_on_max with
  | empty => intro b u; simp [Lam, srt, ok, Phi]
  | insert p S hS ih =>
    intro b u
    have hpS : p ∉ S := fun h => lt_irrefl _ (hS p h)
    rw [Finset.sum_powerset_insert hpS, srt_insert hS, Phi, ih]
    have key : ∀ t ∈ S.powerset, Lam β a b u (insert p t) * ∏ q ∈ insert p t, g q
        = -(if Cond β a b u p then g p * (Lam β a (!b) (u - a p) t * ∏ q ∈ t, g q) else 0) := by
      intro t ht
      have htS := Finset.mem_powerset.1 ht
      have hpt : p ∉ t := fun h => hpS (htS h)
      rw [Finset.prod_insert hpt]
      unfold Lam
      rw [srt_insert (fun q hq => hS q (htS hq)), Finset.card_insert_of_notMem hpt]
      simp only [ok]
      by_cases hc : Cond β a b u p
      · by_cases ho : ok β a (!b) (u - a p) (srt t)
        · simp only [hc, ho, and_self, ite_true]; ring
        · simp [hc, ho]
      · simp [hc]
    rw [Finset.sum_congr rfl key]
    by_cases hc : Cond β a b u p
    · simp only [ite_eq_left hc]
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ih]; ring
    · simp [hc]

theorem sum_divisors_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (f : ℕ → ℝ) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, f d = ∑ t ∈ S.powerset, f (∏ p ∈ t, p) := by
  have hne : ∏ p ∈ S, p ≠ 0 := (Finset.prod_pos fun p hp => (hS p hp).pos).ne'
  have hPF : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod hS
  have hsq : Squarefree (∏ p ∈ S, p) := by
    have := Nat.squarefree_prod_primeFactors (∏ p ∈ S, p)
    rwa [hPF] at this
  symm
  refine Finset.sum_nbij' (fun t => ∏ p ∈ t, p) (fun d => d.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    exact Nat.mem_divisors.2
      ⟨Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.1 ht), hne⟩
  · intro d hd
    have := Nat.primeFactors_mono (Nat.mem_divisors.1 hd).1 hne
    rw [hPF] at this
    exact Finset.mem_powerset.2 this
  · intro t ht
    exact Nat.primeFactors_prod fun p hp => hS p (Finset.mem_powerset.1 ht hp)
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree
      (Squarefree.squarefree_of_dvd (Nat.mem_divisors.1 hd).1 hsq)
  · intro t _; rfl

/-- The weights `λ_d` of the beta sieve of level `D` (upper sieve for `b = true`, lower sieve for
`b = false`). -/
def lam (b : Bool) (D : ℝ) (d : ℕ) : ℝ :=
  if Squarefree d ∧ (d : ℝ) < D then
    Lam β (fun p => Real.log p) b (Real.log D) d.primeFactors else 0

theorem lam_one (b : Bool) {D : ℝ} (hD : 1 < D) : lam β b D 1 = 1 := by
  simp [lam, Lam, srt, ok, hD]

theorem abs_lam_le (b : Bool) (D : ℝ) (d : ℕ) : |lam β b D d| ≤ 1 := by
  unfold lam Lam
  split_ifs <;> simp [abs_pow]

theorem lam_eq_zero (b : Bool) {D : ℝ} {d : ℕ} (h : D ≤ d) : lam β b D d = 0 := by
  unfold lam
  rw [ite_eq_right fun h' => absurd h'.2 (not_lt.2 h)]

/-- The sums over divisors are the truncated sums over lists. -/
theorem sum_lam (hβ : 1 ≤ β) (b : Bool) {D : ℝ} (hD : 1 < D) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) < D) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, lam β b D d * gMul g d
      = Phi β (fun p => Real.log p) g b (Real.log D) (srt S) := by
  rw [sum_divisors_prod fun p hp => (hS p hp).1, ← sum_Lam]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htS := Finset.mem_powerset.1 ht
  have htp : ∀ p ∈ t, p.Prime := fun p hp => (hS p (htS hp)).1
  have hPF : (∏ p ∈ t, p).primeFactors = t := Nat.primeFactors_prod htp
  have hsq : Squarefree (∏ p ∈ t, p) := by
    have := Nat.squarefree_prod_primeFactors (∏ p ∈ t, p)
    rwa [hPF] at this
  unfold gMul lam
  rw [hPF]
  congr 1
  by_cases ho : ok β (fun p => Real.log p) b (Real.log D) (srt t)
  · have hlt : ((∏ p ∈ t, p : ℕ) : ℝ) < D := by
      rcases t.eq_empty_or_nonempty with rfl | hne
      · simpa using hD
      · have h1 := ok_sum_lt β (fun p => Real.log p) hβ (srt t) b (Real.log D)
          ((srt_pairwise t).imp_of_mem fun {p q} hp hq h => Real.log_le_log
            (by exact_mod_cast (htp q (mem_srt.1 hq)).pos) (by exact_mod_cast h))
          (fun p hp => Real.log_pos (by exact_mod_cast (htp p (mem_srt.1 hp)).one_lt))
          (fun p hp => Real.log_lt_log (by exact_mod_cast (htp p (mem_srt.1 hp)).pos)
            (hS p (htS (mem_srt.1 hp))).2) ho (srt_ne_nil hne)
        rw [map_srt_sum, ← Real.log_prod fun p hp => by
          exact_mod_cast (htp p hp).ne_zero] at h1
        have h2 : 0 < ∏ p ∈ t, (p : ℝ) := Finset.prod_pos fun p hp => by
          exact_mod_cast (htp p hp).pos
        push_cast
        exact (Real.log_lt_log_iff h2 (by linarith)).1 h1
    rw [ite_eq_left ⟨hsq, hlt⟩]
  · have h0 : Lam β (fun p => Real.log p) b (Real.log D) t = 0 := ite_eq_right ho
    rw [h0, ite_self]


/-! ### The estimate -/

theorem mem_primesIn {w z : ℝ} {p : ℕ} :
    p ∈ primesIn w z ↔ p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z := by
  unfold primesIn
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h1, h2, h3⟩
    have : p < ⌈z⌉₊ := Nat.lt_ceil.mpr h3
    omega

/-- `((β-1)/β)⁻¹^{k+1} ≤ e^{1/9}` for `β = 9k + 10`. -/
theorem ratio_pow_le (k : ℕ) :
    ((9 * (k : ℝ) + 10) / (9 * k + 9)) ^ (k + 1) ≤ Real.exp (1 / 9) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (9 * (k : ℝ) + 10) / (9 * k + 9) ≤ Real.exp (1 / (9 * (k + 1))) := by
    have h2 := Real.add_one_le_exp (1 / (9 * ((k : ℝ) + 1)))
    refine le_trans (le_of_eq ?_) h2
    field_simp; ring
  calc ((9 * (k : ℝ) + 10) / (9 * k + 9)) ^ (k + 1)
      ≤ Real.exp (1 / (9 * (k + 1))) ^ (k + 1) := pow_le_pow_left₀ (by positivity) h1 _
    _ = Real.exp (1 / 9) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; field_simp

/-- The dimension condition bounds the product over the primes from `e^w` to `z`,
`w = ((β-1)/β)^m log z`. -/
theorem prod_large_le {κ : ℝ} {k : ℕ} (hκk : κ ≤ k) {g : ℕ → ℝ} {K D z : ℝ}
    (hK : 0 ≤ K)
    (hdim : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ D →
      ∏ p ∈ primesIn w z', (1 - g p)⁻¹
        ≤ (Real.log z' / Real.log w) ^ κ * (1 + K / Real.log w))
    (hz : 2 ≤ z) (hzD : z ≤ D) (m : ℕ) :
    ∏ p ∈ primesIn 0 z, (if Real.log p < ((9 * (k : ℝ) + 9) / (9 * k + 10)) ^ m * Real.log z
        then 1 else (1 - g p)⁻¹) ≤ Real.exp (m / 9) * (1 + K / Real.log z) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  set r : ℝ := (9 * (k : ℝ) + 9) / (9 * k + 10) with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  set w : ℝ := r ^ m * Real.log z with hw
  have hw0 : 0 < w := by rw [hw]; positivity
  have hK1 : 1 ≤ 1 + K / Real.log z := by have := div_nonneg hK hlz.le; linarith
  have hE1 : 1 ≤ Real.exp ((m : ℝ) / 9) := Real.one_le_exp (by positivity)
  set W : ℝ := max (Real.exp w) 2 with hW
  have hset : (primesIn 0 z).filter (fun p : ℕ => ¬ Real.log (p : ℝ) < w) = primesIn W z := by
    ext p
    rw [Finset.mem_filter, mem_primesIn, mem_primesIn]
    constructor
    · rintro ⟨⟨h1, -, h3⟩, h4⟩
      have hp0 : (0 : ℝ) < p := by exact_mod_cast h1.pos
      refine ⟨h1, max_le ?_ (by exact_mod_cast h1.two_le), h3⟩
      exact (Real.le_log_iff_exp_le hp0).1 (not_lt.1 h4)
    · rintro ⟨h1, h2, h3⟩
      have hp0 : (0 : ℝ) < p := by exact_mod_cast h1.pos
      exact ⟨⟨h1, hp0.le, h3⟩,
        not_lt.2 ((Real.le_log_iff_exp_le hp0).2 ((le_max_left _ _).trans h2))⟩
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, hset]
  by_cases hWz : W < z
  · have hW2 : 2 ≤ W := le_max_right _ _
    refine (hdim W z hW2 hWz hzD).trans ?_
    set y := Real.log W with hy
    have hy0 : 0 < y := Real.log_pos (by linarith)
    have hwy : w ≤ y := (Real.le_log_iff_exp_le (by linarith)).2 (le_max_left _ _)
    have hyz : y ≤ Real.log z := Real.log_le_log (by linarith) hWz.le
    set ρ := Real.log z / y with hρ
    have hρ1 : 1 ≤ ρ := by rw [hρ, le_div_iff₀ hy0]; linarith
    have hρ0 : 0 ≤ ρ := by linarith
    have h1 : ρ ^ κ ≤ ρ ^ k := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hρ1 hκk
    have h2 : 1 + K / y ≤ ρ * (1 + K / Real.log z) := by
      have : ρ * (1 + K / Real.log z) = ρ + K / y := by rw [hρ]; field_simp
      rw [this]; linarith
    have h3 : ρ ≤ ((9 * (k : ℝ) + 10) / (9 * k + 9)) ^ m := by
      have h4 : ((9 * (k : ℝ) + 10) / (9 * k + 9)) ^ m * r ^ m = 1 := by
        rw [← mul_pow, hr, div_mul_div_comm, mul_comm (9 * (k : ℝ) + 10), div_self (by positivity),
          one_pow]
      rw [hρ, div_le_iff₀ hy0]
      calc Real.log z = ((9 * (k : ℝ) + 10) / (9 * k + 9)) ^ m * (r ^ m * Real.log z) := by
            rw [← mul_assoc, h4, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hwy (by positivity)
    have h5 : ρ ^ (k + 1) ≤ Real.exp (m / 9) := by
      calc ρ ^ (k + 1) ≤ (((9 * (k : ℝ) + 10) / (9 * k + 9)) ^ m) ^ (k + 1) :=
            pow_le_pow_left₀ hρ0 h3 _
        _ = (((9 * (k : ℝ) + 10) / (9 * k + 9)) ^ (k + 1)) ^ m := by
            rw [pow_right_comm]
        _ ≤ Real.exp (1 / 9) ^ m := pow_le_pow_left₀ (by positivity) (ratio_pow_le k) _
        _ = Real.exp (m / 9) := by rw [← Real.exp_natCast_mul]; congr 1; ring
    calc ρ ^ κ * (1 + K / y) ≤ ρ ^ k * (ρ * (1 + K / Real.log z)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ρ ^ (k + 1) * (1 + K / Real.log z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by linarith)
  · have hempty : primesIn W z = ∅ := by
      ext p
      rw [mem_primesIn]
      simp only [Finset.notMem_empty, iff_false]
      rintro ⟨-, h2, h3⟩
      exact hWz (h2.trans_lt h3)
    rw [hempty, Finset.prod_empty]
    nlinarith

/-- The error at step `n`. -/
theorem B_bound {κ : ℝ} {k : ℕ} (hκk : κ ≤ k) {g : ℕ → ℝ} {K D z : ℝ}
    (hK : 0 ≤ K) (hg : ∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p < 1)
    (hdim : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ D →
      ∏ p ∈ primesIn w z', (1 - g p)⁻¹
        ≤ (Real.log z' / Real.log w) ^ κ * (1 + K / Real.log w))
    (hz : 2 ≤ z) (hzD : z ≤ D) (hs : (9 * (k : ℝ) + 10) * Real.log z ≤ Real.log D)
    (n : ℕ) (b : Bool) :
    B (9 * (k : ℝ) + 10) (fun p => Real.log p) g n b (Real.log D) (srt (primesIn 0 z))
      ≤ (Real.exp (19 / 9) / 9) ^ n * (Real.exp ((9 * (k : ℝ) + 10) - Real.log D / Real.log z)
        * (1 + K / Real.log z) ^ 10 * ∏ p ∈ primesIn 0 z, (1 - g p)) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hP : ∀ p ∈ srt (primesIn 0 z), p.Prime ∧ (p : ℝ) < z := fun p hp => by
    have := mem_primesIn.1 (mem_srt.1 hp); exact ⟨this.1, this.2.2⟩
  have hgL : ∀ p ∈ srt (primesIn 0 z), 0 ≤ g p ∧ g p < 1 := fun p hp => hg p (hP p hp).1
  have hV0 : 0 ≤ ∏ p ∈ primesIn 0 z, (1 - g p) := Finset.prod_nonneg fun p hp => by
    linarith [(hg p (mem_primesIn.1 hp).1).2]
  have hK1 : 1 ≤ 1 + K / Real.log z := by have := div_nonneg hK hlz.le; linarith
  have hlog : ∀ p ∈ srt (primesIn 0 z), 0 ≤ Real.log p ∧ Real.log p < Real.log z := fun p hp => by
    have hp0 : (1 : ℝ) < p := by exact_mod_cast (hP p hp).1.one_lt
    exact ⟨Real.log_nonneg hp0.le, Real.log_lt_log (by linarith) (hP p hp).2⟩
  have hβ : (1 : ℝ) < 9 * k + 10 := by linarith
  by_cases hcount : ((n : ℝ) + (9 * k + 10)) * Real.log z ≤ Real.log D
  · rw [B_eq_zero_of_count (fun p => Real.log p) g hβ _ n b _ hlog hcount]
    positivity
  · push Not at hcount
    cases n with
    | zero => rw [B_zero]; positivity
    | succ m =>
      have hexp : 1 ≤ Real.exp (((m + 1 : ℕ) : ℝ) + ((9 * k + 10) - Real.log D / Real.log z)) := by
        refine Real.one_le_exp ?_
        have : Real.log D / Real.log z < ((m + 1 : ℕ) : ℝ) + (9 * k + 10) := by
          rw [div_lt_iff₀ hlz]; exact hcount
        linarith
      set r : ℝ := (9 * (k : ℝ) + 9) / (9 * k + 10) with hr
      have hr0 : 0 < r := by rw [hr]; positivity
      have hrc : (9 * (k : ℝ) + 10 - 1) / (9 * k + 10) = r := by rw [hr]; ring
      have hw : r ^ (m + 1) * Real.log z ≤ c (9 * (k : ℝ) + 10) m * Real.log D := by
        unfold c
        rw [hrc, div_mul_eq_mul_div, le_div_iff₀ (by linarith), pow_succ]
        have h1 : r * (9 * (k : ℝ) + 10 + 1) ≤ 9 * k + 10 := by
          rw [hr, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
        calc r ^ m * r * Real.log z * (9 * (k : ℝ) + 10 + 1)
            = r ^ m * (r * (9 * (k : ℝ) + 10 + 1) * Real.log z) := by ring
          _ ≤ r ^ m * ((9 * k + 10) * Real.log z) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hlz.le) (by positivity)
          _ ≤ r ^ m * Real.log D := mul_le_mul_of_nonneg_left hs (by positivity)
      have h1 := B_le (fun p => Real.log p) g hβ (srt (primesIn 0 z)) m b (Real.log D)
        (r ^ (m + 1) * Real.log z)
        ((srt_pairwise _).imp_of_mem fun {p q} hp hq h => Real.log_le_log
          (by exact_mod_cast (hP q hq).1.pos) (by exact_mod_cast h))
        (fun p hp => (hlog p hp).1) hgL hw
        (fun _ p hp => le_trans (mul_le_mul_of_nonneg_left (hlog p hp).2.le (by linarith)) hs)
      have h2 := M_le (fun p => Real.log p) g (r ^ (m + 1) * Real.log z) hgL
      rw [map_srt_prod] at h2
      have hVe : V g (srt (primesIn 0 z)) = ∏ p ∈ primesIn 0 z, (1 - g p) := map_srt_prod _ _
      rw [hVe] at h2
      have h3 := prod_large_le hκk hK hdim hz hzD (m + 1)
      have hPn : 0 ≤ ∏ p ∈ primesIn 0 z, (if Real.log p < r ^ (m + 1) * Real.log z
          then 1 else (1 - g p)⁻¹) := Finset.prod_nonneg fun p hp => by
        have := (hg p (mem_primesIn.1 hp).1).2
        split_ifs
        · norm_num
        · exact inv_nonneg.2 (by linarith)
      have h4 := pow_le_pow_left₀ hPn h3 10
      have hX : 0 ≤ (1 / 9 : ℝ) ^ (m + 1) * ((∏ p ∈ primesIn 0 z, (1 - g p)) *
          (Real.exp (((m + 1 : ℕ) : ℝ) / 9) * (1 + K / Real.log z)) ^ 10) := by positivity
      calc _ ≤ (1 / 9 : ℝ) ^ (m + 1) * ((∏ p ∈ primesIn 0 z, (1 - g p)) *
            (Real.exp (((m + 1 : ℕ) : ℝ) / 9) * (1 + K / Real.log z)) ^ 10) :=
            h1.trans (mul_le_mul_of_nonneg_left
              (h2.trans (mul_le_mul_of_nonneg_left h4 hV0)) (by positivity))
        _ ≤ (1 / 9 : ℝ) ^ (m + 1) * ((∏ p ∈ primesIn 0 z, (1 - g p)) *
            (Real.exp (((m + 1 : ℕ) : ℝ) / 9) * (1 + K / Real.log z)) ^ 10) *
            Real.exp (((m + 1 : ℕ) : ℝ) + ((9 * k + 10) - Real.log D / Real.log z)) :=
            le_mul_of_one_le_right hX hexp
        _ = _ := by
          have e1 : (Real.exp (19 / 9) / 9) ^ (m + 1) = (1 / 9 : ℝ) ^ (m + 1) *
              (Real.exp (((m + 1 : ℕ) : ℝ) / 9) ^ 10 * Real.exp ((m + 1 : ℕ) : ℝ)) := by
            rw [div_eq_mul_one_div, mul_pow, mul_comm]
            congr 1
            rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
            congr 1; push_cast; ring
          rw [e1, Real.exp_add, mul_pow]; ring

theorem q_lt_one : Real.exp (19 / 9) / 9 < 1 := by
  rw [div_lt_one (by norm_num)]
  have h1 : Real.exp (19 / 9) ^ 9 = Real.exp 1 ^ 19 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; norm_num
  have h2 : Real.exp 1 ^ 19 < (2.7182818286 : ℝ) ^ 19 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by norm_num)
  have h3 : (2.7182818286 : ℝ) ^ 19 < 9 ^ 9 := by norm_num
  refine lt_of_pow_lt_pow_left₀ 9 (by norm_num) ?_
  rw [h1]; exact h2.trans h3

/-- The estimate for the truncated sums. -/
theorem Phi_bound {κ : ℝ} {k : ℕ} (hκk : κ ≤ k) {g : ℕ → ℝ} {K D z : ℝ}
    (hK : 0 ≤ K) (hg : ∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p < 1)
    (hdim : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ D →
      ∏ p ∈ primesIn w z', (1 - g p)⁻¹
        ≤ (Real.log z' / Real.log w) ^ κ * (1 + K / Real.log w))
    (hz : 2 ≤ z) (hzD : z ≤ D) (hs : (9 * (k : ℝ) + 10) * Real.log z ≤ Real.log D) (b : Bool) :
    |Phi (9 * (k : ℝ) + 10) (fun p => Real.log p) g b (Real.log D) (srt (primesIn 0 z))
        - ∏ p ∈ primesIn 0 z, (1 - g p)|
      ≤ Real.exp (9 * (k : ℝ) + 10) / (1 - Real.exp (19 / 9) / 9)
        * Real.exp (-(Real.log D / Real.log z)) * (1 + K / Real.log z) ^ 10
        * ∏ p ∈ primesIn 0 z, (1 - g p) := by
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hq := q_lt_one
  have hq0 : 0 < Real.exp (19 / 9) / 9 := by positivity
  have hgL : ∀ p ∈ srt (primesIn 0 z), 0 ≤ g p ∧ g p ≤ 1 := fun p hp => by
    have := hg p (mem_primesIn.1 (mem_srt.1 hp)).1; exact ⟨this.1, this.2.le⟩
  have hV0 : 0 ≤ ∏ p ∈ primesIn 0 z, (1 - g p) := Finset.prod_nonneg fun p hp => by
    linarith [(hg p (mem_primesIn.1 hp).1).2]
  have hK1 : 1 ≤ 1 + K / Real.log z := by have := div_nonneg hK hlz.le; linarith
  have hVe : V g (srt (primesIn 0 z)) = ∏ p ∈ primesIn 0 z, (1 - g p) := map_srt_prod _ _
  set L := srt (primesIn 0 z) with hL
  have h1 := Phi_sub_V (9 * (k : ℝ) + 10) (fun p => Real.log p) g L b (Real.log D) (L.length + 1)
    (Nat.lt_succ_self _)
  rw [hVe] at h1
  set X := Real.exp ((9 * (k : ℝ) + 10) - Real.log D / Real.log z)
        * (1 + K / Real.log z) ^ 10 * ∏ p ∈ primesIn 0 z, (1 - g p) with hX
  have hX0 : 0 ≤ X := by positivity
  have h2 : ∑ n ∈ Finset.range (L.length + 1),
      B (9 * (k : ℝ) + 10) (fun p => Real.log p) g n b (Real.log D) L
        ≤ (1 - Real.exp (19 / 9) / 9)⁻¹ * X := by
    calc _ ≤ ∑ n ∈ Finset.range (L.length + 1), (Real.exp (19 / 9) / 9) ^ n * X :=
          Finset.sum_le_sum fun n _ => B_bound hκk hK hg hdim hz hzD hs n b
      _ = (∑ n ∈ Finset.range (L.length + 1), (Real.exp (19 / 9) / 9) ^ n) * X := by
          rw [Finset.sum_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hX0
          rw [geom_sum_eq hq.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
          refine mul_le_of_le_one_left (inv_nonneg.2 (by linarith)) ?_
          have : 0 ≤ (Real.exp (19 / 9) / 9) ^ (L.length + 1) := by positivity
          linarith
  have h3 : 0 ≤ ∑ n ∈ Finset.range (L.length + 1),
      B (9 * (k : ℝ) + 10) (fun p => Real.log p) g n b (Real.log D) L :=
    Finset.sum_nonneg fun n _ => B_nonneg _ _ L n b _ hgL
  have h4 : |sg b| = 1 := by cases b <;> simp [sg]
  have h5 : |sg b * (Phi (9 * (k : ℝ) + 10) (fun p => Real.log p) g b (Real.log D) L
      - ∏ p ∈ primesIn 0 z, (1 - g p))| ≤ (1 - Real.exp (19 / 9) / 9)⁻¹ * X := by
    rw [h1, abs_of_nonneg h3]; exact h2
  rw [abs_mul, h4, one_mul] at h5
  refine h5.trans (le_of_eq ?_)
  rw [hX, sub_eq_add_neg (9 * (k : ℝ) + 10), Real.exp_add]; ring

end BetaSieve

/-! ## The statement and its proof -/

/-- **The fundamental lemma of sieve theory**: for `κ > 0` and `D > 1` there are real numbers
`λ_d^±`, depending only on `κ` and `D`, with `λ_1^± = 1`, `|λ_d^±| ≤ 1`, `λ_d^± = 0` for `d ≥ D`, and
`∑_{d ∣ n} λ_d^- ≤ 0 ≤ ∑_{d ∣ n} λ_d^+` for all integers `n > 1` that divide `P(D)`, such that for
every multiplicative `g` with `0 ≤ g(p) < 1` and
`∏_{w ≤ p < z} (1 - g(p))⁻¹ ≤ (log z/log w)^κ (1 + K/log w)` for `2 ≤ w < z ≤ D` one has
`∑_{d ∣ P(z)} λ_d^± g(d) = (1 + O(e^{-s} (1 + K/log z)^{10})) ∏_{p < z} (1 - g(p))`,
`s = log D/log z`, for all `z ≥ 2` with `z^{9k + 10} ≤ D`, `k = ⌈κ⌉`. The implied constant `C`
depends only on `κ`.

This is Iwaniec–Kowalski, Lemma 6.3, with two corrections: the sign conditions are claimed only for
`n ∣ P(D)` (a prime `n ≥ D` violates the printed one), and the estimate only for `z^{9k + 10} ≤ D`
(for `z = D` it is false, `SieveLemmaAsPrinted.lean`). -/
def FundamentalLemma : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ C : ℝ, ∀ D : ℝ, 1 < D → ∃ lamP lamM : ℕ → ℝ,
    lamP 1 = 1 ∧ lamM 1 = 1 ∧ (∀ d, |lamP d| ≤ 1 ∧ |lamM d| ≤ 1) ∧
    (∀ d : ℕ, D ≤ d → lamP d = 0 ∧ lamM d = 0) ∧
    (∀ n : ℕ, 1 < n → n ∣ primorialBelow D →
      ∑ d ∈ n.divisors, lamM d ≤ 0 ∧ 0 ≤ ∑ d ∈ n.divisors, lamP d) ∧
    ∀ (g : ℕ → ℝ) (K : ℝ), 0 ≤ K → (∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p < 1) →
      (∀ w z : ℝ, 2 ≤ w → w < z → z ≤ D →
        ∏ p ∈ primesIn w z, (1 - g p)⁻¹
          ≤ (Real.log z / Real.log w) ^ κ * (1 + K / Real.log w)) →
      ∀ z : ℝ, 2 ≤ z → z ^ (9 * ⌈κ⌉₊ + 10) ≤ D →
        |∑ d ∈ (primorialBelow z).divisors, lamP d * gMul g d - ∏ p ∈ primesIn 0 z, (1 - g p)|
          ≤ C * Real.exp (-(Real.log D / Real.log z)) * (1 + K / Real.log z) ^ 10
            * ∏ p ∈ primesIn 0 z, (1 - g p) ∧
        |∑ d ∈ (primorialBelow z).divisors, lamM d * gMul g d - ∏ p ∈ primesIn 0 z, (1 - g p)|
          ≤ C * Real.exp (-(Real.log D / Real.log z)) * (1 + K / Real.log z) ^ 10
            * ∏ p ∈ primesIn 0 z, (1 - g p)

open BetaSieve in
/-- The fundamental lemma of the sieve, proved with the weights of the beta sieve. -/
theorem fundamentalLemma_proof : FundamentalLemma := by
  intro κ hκ
  set k := ⌈κ⌉₊ with hk
  have hκk : κ ≤ k := Nat.le_ceil κ
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hβ : (1 : ℝ) ≤ 9 * k + 10 := by linarith
  refine ⟨Real.exp (9 * (k : ℝ) + 10) / (1 - Real.exp (19 / 9) / 9), fun D hD =>
    ⟨lam (9 * k + 10) true D, lam (9 * k + 10) false D, lam_one _ _ hD, lam_one _ _ hD,
      fun d => ⟨abs_lam_le _ _ _ _, abs_lam_le _ _ _ _⟩,
      fun d hd => ⟨lam_eq_zero _ _ hd, lam_eq_zero _ _ hd⟩, ?_, ?_⟩⟩
  · -- the sign conditions
    intro n hn hnD
    have hprime : ∀ p ∈ primesIn 0 D, p.Prime := fun p hp => (mem_primesIn.1 hp).1
    have hne : primorialBelow D ≠ 0 := (Finset.prod_pos fun p hp => (hprime p hp).pos).ne'
    have hPF : (primorialBelow D).primeFactors = primesIn 0 D := Nat.primeFactors_prod hprime
    have hsq : Squarefree (primorialBelow D) := by
      have := Nat.squarefree_prod_primeFactors (primorialBelow D)
      rwa [hPF] at this
    have hnS : ∏ p ∈ n.primeFactors, p = n :=
      Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd hnD hsq)
    have hS : ∀ p ∈ n.primeFactors, p.Prime ∧ (p : ℝ) < D := fun p hp => by
      have h1 := Nat.primeFactors_mono hnD hne hp
      rw [hPF] at h1
      exact ⟨(mem_primesIn.1 h1).1, (mem_primesIn.1 h1).2.2⟩
    have hne' : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 hn
    have hsum : ∀ b, ∑ d ∈ n.divisors, lam (9 * (k : ℝ) + 10) b D d
        = Phi (9 * (k : ℝ) + 10) (fun p => Real.log p) (fun _ => 1) b (Real.log D)
          (srt n.primeFactors) := fun b => by
      rw [← sum_lam _ _ hβ b hD hS, hnS]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp [gMul]
    have hsign := Phi_one_sign (9 * (k : ℝ) + 10) (fun p => Real.log p) (srt n.primeFactors)
      (Real.log D) (srt_ne_nil hne')
    rw [hsum, hsum]
    exact ⟨hsign.2, hsign.1⟩
  · -- the estimate
    intro g K hK hg hdim z hz hzD
    have hlz : 0 < Real.log z := Real.log_pos (by linarith)
    have hzD' : z ≤ D := (le_self_pow₀ (by linarith) (by omega)).trans hzD
    have hs : (9 * (k : ℝ) + 10) * Real.log z ≤ Real.log D := by
      have h1 := Real.log_le_log (by positivity) hzD
      rw [Real.log_pow] at h1
      push_cast at h1
      exact h1
    have hS : ∀ p ∈ primesIn 0 z, p.Prime ∧ (p : ℝ) < D := fun p hp =>
      ⟨(mem_primesIn.1 hp).1, (mem_primesIn.1 hp).2.2.trans_le hzD'⟩
    have hfin : ∀ b, |∑ d ∈ (primorialBelow z).divisors, lam (9 * (k : ℝ) + 10) b D d * gMul g d
        - ∏ p ∈ primesIn 0 z, (1 - g p)| ≤ Real.exp (9 * (k : ℝ) + 10)
          / (1 - Real.exp (19 / 9) / 9) * Real.exp (-(Real.log D / Real.log z))
          * (1 + K / Real.log z) ^ 10 * ∏ p ∈ primesIn 0 z, (1 - g p) := fun b => by
      unfold primorialBelow
      rw [sum_lam _ _ hβ b hD hS]
      exact Phi_bound hκk hK hg hdim hz hzD' hs b
    exact ⟨hfin true, hfin false⟩

end

end ArithmeticRigidity.PartII.LemmaRProof
