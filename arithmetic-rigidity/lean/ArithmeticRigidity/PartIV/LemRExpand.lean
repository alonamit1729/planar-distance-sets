/-
# Part IV, Lemma `nc:lem:R`, item 0: the coefficients of the block sieve

Paper: `hexagon/part3.tex`, Lemma `cm:lem:comb` (last assertion: `ϑ⁺(𝒟) = ∑_{T ⊆ 𝒟} c⁺_T`,
`ℰ(𝒟) = ∑_{T ⊆ 𝒟} c^ℰ_T`) and the proof of Lemma `cm:lem:splitsieve`, "From sets of primes to
ideals" (`1[T ⊆ 𝒟(y)] = ∑_{𝔠 ∈ A(T)} ε_𝔠 1_{𝔠𝔞}(y)`).

Abstract form, for a set `α` of "primes of `F`", a set `β` of "primes of `K`", two maps
`π₁, π₂ : α → β` (the two primes above a split prime), blocks `blk : α → ι`, and weights
`w : β → ℝ`, `h(p) = w(π₁ p) + w(π₂ p) - w(π₁ p) w(π₂ p)`. Proved (no `sorry`, no axiom beyond
`propext`, `Classical.choice`, `Quot.sound`):

* `sum_blocks`: `∑_{T ⊆ Q} (-1)^{|T|} h(T) ∏_j f_j(|T ∩ Q_j|) = ∏_j W_j(f_j)`, where
  `W(Q, f) = ∑_{T ⊆ Q} (-1)^{|T|} h(T) f(|T|)`;
* `sum_pairs`: `∑_{S ⊆ 𝒫(Q)} (-1)^{|S|} w(S) Φ(T(S)) = ∑_{T ⊆ Q} (-1)^{|T|} h(T) Φ(T)`, where
  `𝒫(Q) = π₁(Q) ∪ π₂(Q)` and `T(S) = ⋃_{b ∈ S} ϖ(b)` is the set of elements below `S`
  (hypothesis `Pairs`: `ϖ(π₁ p) = ϖ(π₂ p) = {p}`, `π₁ p ≠ π₂ p` for `p ∈ Q`);
* `coefP`, `coefE` (the coefficients `a⁺`, `a^ℰ` as functions of `S ⊆ 𝒫(Q)`, with values in
  `{-1, 0, 1}`: `abs_coefP_le`, `abs_coefE_le`), and
  `sum_coefP : ∑_S a⁺(S) w(S) = ∏_j U_j(k_j)`, `sum_coefE : ∑_S a^ℰ(S) w(S) = ℰ`;
* `coef_support`: if `a⁺(S) ≠ 0` or `a^ℰ(S) ≠ 0` then `|T(S) ∩ Q_j| ≤ k_j + 1` for all `j`;
* **`expand_sieve`**: `P ≤ ∑_S a⁺(S) w(S) ≤ P + ∑_S a^ℰ(S) w(S)`, `0 ≤ ∑_S a^ℰ(S) w(S)`, for all
  weights `w` with `0 ≤ h ≤ 1` (used with `w = 1_{𝔓𝔞}(y)` and with `w = 1/N𝔓`).

## Remark

The paper writes `1[T ⊆ 𝒟(y)] = ∏_{𝔭 ∈ T} (1_{𝔓𝔞} + 1_{𝔓̄𝔞} - 1_{𝔭𝔞})(y)` and indexes the
coefficients by the `3^{|T|}` ideals `∏ 𝔠_𝔭`, `𝔠_𝔭 ∈ {𝔓, 𝔓̄, 𝔭𝒪_K}`. Here they are indexed by
the sets `S` of primes of `K` above `Q` (`𝔠 = ∏_{𝔓 ∈ S} 𝔓`); this is the same family of ideals.
-/
import ArithmeticRigidity.PartIV.LemRBlock

open Finset

namespace ArithmeticRigidity
namespace PartIV
namespace LemR
namespace Block

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]

/-! ## Blocks -/

/-- `W(Q, f) = ∑_{T ⊆ Q} (-1)^{|T|} h(T) f(|T|)`. -/
def W (h : α → ℝ) (Q : Finset α) (f : ℕ → ℝ) : ℝ :=
  ∑ T ∈ Q.powerset, (-1) ^ T.card * (∏ p ∈ T, h p) * f T.card

theorem W_insert (h : α → ℝ) {Q : Finset α} {p : α} (hp : p ∉ Q) (f : ℕ → ℝ) :
    W h (insert p Q) f = W h Q f - h p * W h Q (fun n => f (n + 1)) := by
  unfold W
  rw [Finset.sum_powerset_insert hp, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun T hT => ?_
  have hpT : p ∉ T := fun h' => hp (Finset.mem_powerset.1 hT h')
  rw [Finset.card_insert_of_notMem hpT, Finset.prod_insert hpT, pow_succ]
  ring

theorem U_eq_W (h : α → ℝ) (Q : Finset α) (k : ℕ) :
    U h Q k = W h Q (fun n => if n ≤ k then 1 else 0) := by
  unfold U W
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hc : T.card ≤ k <;> simp [hc]

theorem E_eq_W (h : α → ℝ) (Q : Finset α) (m : ℕ) :
    E h Q m = W h Q (fun n => if n = m then (-1) ^ m else 0) := by
  unfold E W
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hc : T.card = m
  · have h1 : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    simp only [hc, if_true]
    linear_combination (-(∏ p ∈ T, h p)) * h1
  · simp [hc]

/-- The number of elements of `T` in block `j`. -/
def cnt (blk : α → ι) (T : Finset α) (j : ι) : ℕ := (T.filter fun p => blk p = j).card

theorem cnt_insert (blk : α → ι) {T : Finset α} {p : α} (hp : p ∉ T) (j : ι) :
    cnt blk (insert p T) j = if blk p = j then cnt blk T j + 1 else cnt blk T j := by
  unfold cnt
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun h' => hp (Finset.mem_of_mem_filter _ h'))]
  · rfl

/-- **Sums over subsets factor over the blocks.** -/
theorem sum_blocks (h : α → ℝ) (blk : α → ι) (s : Finset ι) (Q : Finset α)
    (hQ : ∀ p ∈ Q, blk p ∈ s) :
    ∀ f : ι → ℕ → ℝ,
      ∑ T ∈ Q.powerset, (-1) ^ T.card * (∏ p ∈ T, h p) * ∏ j ∈ s, f j (cnt blk T j)
        = ∏ j ∈ s, W h (Q.filter fun p => blk p = j) (f j) := by
  induction Q using Finset.induction_on with
  | empty =>
    intro f
    simp [W, cnt]
  | insert p Q hp ih =>
    intro f
    have ih' := ih fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    have hj0 : blk p ∈ s := hQ p (Finset.mem_insert_self p Q)
    set f' : ι → ℕ → ℝ := fun j n => if blk p = j then f j (n + 1) else f j n with hf'
    rw [Finset.sum_powerset_insert hp]
    have h1 : ∑ T ∈ Q.powerset, (-1) ^ (insert p T).card * (∏ q ∈ insert p T, h q)
          * ∏ j ∈ s, f j (cnt blk (insert p T) j)
        = -(h p * ∑ T ∈ Q.powerset, (-1) ^ T.card * (∏ q ∈ T, h q)
          * ∏ j ∈ s, f' j (cnt blk T j)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hpT : p ∉ T := fun h' => hp (Finset.mem_powerset.1 hT h')
      rw [Finset.card_insert_of_notMem hpT, Finset.prod_insert hpT, pow_succ]
      have : ∏ j ∈ s, f j (cnt blk (insert p T) j) = ∏ j ∈ s, f' j (cnt blk T j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [cnt_insert blk hpT]
        simp only [hf']
        split_ifs <;> rfl
      rw [this]
      ring
    rw [h1, ih' f, ih' f']
    -- the right-hand side
    have h2 : ∀ j ∈ s.erase (blk p), W h ((insert p Q).filter fun q => blk q = j) (f j)
        = W h (Q.filter fun q => blk q = j) (f j) := by
      intro j hj
      rw [Finset.filter_insert, if_neg (fun h' => (Finset.ne_of_mem_erase hj) h'.symm)]
    have h3 : ∀ j ∈ s.erase (blk p), W h (Q.filter fun q => blk q = j) (f' j)
        = W h (Q.filter fun q => blk q = j) (f j) := by
      intro j hj
      rw [hf']
      simp only [if_neg (fun h' : blk p = j => (Finset.ne_of_mem_erase hj) h'.symm)]
    have h4 : W h ((insert p Q).filter fun q => blk q = blk p) (f (blk p))
        = W h (Q.filter fun q => blk q = blk p) (f (blk p))
          - h p * W h (Q.filter fun q => blk q = blk p) (f' (blk p)) := by
      rw [Finset.filter_insert, if_pos rfl,
        W_insert h (fun h' => hp (Finset.mem_of_mem_filter _ h'))]
      congr 2
      rw [hf']
      simp
    rw [← Finset.mul_prod_erase s _ hj0, ← Finset.mul_prod_erase s _ hj0,
      ← Finset.mul_prod_erase s _ hj0, h4, Finset.prod_congr rfl h2, Finset.prod_congr rfl h3]
    ring

/-! ## From primes of `F` to pairs of primes of `K` -/

/-- `𝒫(Q) = π₁(Q) ∪ π₂(Q)`. -/
def PP (π₁ π₂ : α → β) (Q : Finset α) : Finset β := Q.image π₁ ∪ Q.image π₂

/-- `h(p) = w(π₁ p) + w(π₂ p) - w(π₁ p) w(π₂ p)`. -/
def hw (π₁ π₂ : α → β) (w : β → ℝ) (p : α) : ℝ := w (π₁ p) + w (π₂ p) - w (π₁ p) * w (π₂ p)

/-- The two elements above `p ∈ Q` are distinct and lie above `p` only (`ϖ b` is the set of
elements below `b`). -/
def Pairs (π₁ π₂ : α → β) (ϖ : β → Finset α) (Q : Finset α) : Prop :=
  ∀ p ∈ Q, ϖ (π₁ p) = {p} ∧ ϖ (π₂ p) = {p} ∧ π₁ p ≠ π₂ p

theorem Pairs.mono {π₁ π₂ : α → β} {ϖ : β → Finset α} {Q Q' : Finset α}
    (H : Pairs π₁ π₂ ϖ Q) (h : Q' ⊆ Q) : Pairs π₁ π₂ ϖ Q' := fun p hp => H p (h hp)

theorem Pairs.notMem {π₁ π₂ : α → β} {ϖ : β → Finset α} {Q : Finset α} {p : α}
    (H : Pairs π₁ π₂ ϖ (insert p Q)) (hp : p ∉ Q) :
    π₁ p ∉ PP π₁ π₂ Q ∧ π₂ p ∉ PP π₁ π₂ Q := by
  have hpp := H p (Finset.mem_insert_self p Q)
  have key : ∀ b, (ϖ b = {p}) → b ∉ PP π₁ π₂ Q := by
    intro b hb hmem
    unfold PP at hmem
    rcases Finset.mem_union.1 hmem with h | h
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
      have := (H q (Finset.mem_insert_of_mem hq)).1
      rw [hb] at this
      exact hp (Finset.singleton_injective this ▸ hq)
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
      have := (H q (Finset.mem_insert_of_mem hq)).2.1
      rw [hb] at this
      exact hp (Finset.singleton_injective this ▸ hq)
  exact ⟨key _ hpp.1, key _ hpp.2.1⟩

theorem PP_insert (π₁ π₂ : α → β) (p : α) (Q : Finset α) :
    PP π₁ π₂ (insert p Q) = insert (π₁ p) (insert (π₂ p) (PP π₁ π₂ Q)) := by
  unfold PP
  ext b
  simp only [Finset.image_insert, Finset.mem_union, Finset.mem_insert]
  tauto

/-- **Expansion over subsets of `𝒫(Q)`.** -/
theorem sum_pairs (π₁ π₂ : α → β) (ϖ : β → Finset α) (w : β → ℝ) (Q : Finset α) :
    Pairs π₁ π₂ ϖ Q → ∀ Φ : Finset α → ℝ,
      ∑ S ∈ (PP π₁ π₂ Q).powerset, (-1) ^ S.card * (∏ b ∈ S, w b) * Φ (S.biUnion ϖ)
        = ∑ T ∈ Q.powerset, (-1) ^ T.card * (∏ p ∈ T, hw π₁ π₂ w p) * Φ T := by
  induction Q using Finset.induction_on with
  | empty =>
    intro _ Φ
    simp [PP]
  | insert p Q hp ih =>
    intro H Φ
    have ih' := ih (H.mono (Finset.subset_insert p Q))
    obtain ⟨h1, h2⟩ := H.notMem hp
    obtain ⟨e1, e2, hne⟩ := H p (Finset.mem_insert_self p Q)
    have h1' : π₁ p ∉ insert (π₂ p) (PP π₁ π₂ Q) := by
      rw [Finset.mem_insert]; rintro (h | h)
      · exact hne h
      · exact h1 h
    rw [PP_insert, Finset.sum_powerset_insert h1', Finset.sum_powerset_insert h2,
      Finset.sum_powerset_insert h2, Finset.sum_powerset_insert hp,
      ← ih' Φ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have e3 : ∑ T ∈ Q.powerset, (-1) ^ (insert p T).card * (∏ q ∈ insert p T, hw π₁ π₂ w q)
          * Φ (insert p T)
        = -(hw π₁ π₂ w p * ∑ T ∈ Q.powerset, (-1) ^ T.card * (∏ q ∈ T, hw π₁ π₂ w q)
          * (fun T => Φ ({p} ∪ T)) T) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hpT : p ∉ T := fun h' => hp (Finset.mem_powerset.1 hT h')
      rw [Finset.card_insert_of_notMem hpT, Finset.prod_insert hpT, pow_succ, Finset.insert_eq]
      ring
    rw [e3, ← ih' fun T => Φ ({p} ∪ T), Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hS' := Finset.mem_powerset.1 hS
    have n2 : π₂ p ∉ S := fun h => h2 (hS' h)
    have n1 : π₁ p ∉ S := fun h => h1 (hS' h)
    have n12 : π₁ p ∉ insert (π₂ p) S := by
      rw [Finset.mem_insert]; rintro (h | h)
      · exact hne h
      · exact n1 h
    rw [Finset.card_insert_of_notMem n12, Finset.card_insert_of_notMem n2,
      Finset.card_insert_of_notMem n1, Finset.prod_insert n12, Finset.prod_insert n2,
      Finset.prod_insert n1]
    simp only [Finset.biUnion_insert, e1, e2, ← Finset.union_assoc, Finset.union_self]
    unfold hw
    simp only [pow_succ]
    ring

/-! ## The coefficients -/

/-- `Φ⁺(T) = ∏_j 1[|T ∩ Q_j| ≤ k_j]`. -/
def phiP (blk : α → ι) (s : Finset ι) (k : ι → ℕ) (T : Finset α) : ℝ :=
  ∏ j ∈ s, if cnt blk T j ≤ k j then 1 else 0

/-- `Φ^ℰ(T) = ∑_l (-1)^{k_l+1} 1[|T ∩ Q_l| = k_l + 1] ∏_{j ≠ l} 1[|T ∩ Q_j| ≤ k_j]`. -/
def phiE (blk : α → ι) (s : Finset ι) (k : ι → ℕ) (T : Finset α) : ℝ :=
  ∑ l ∈ s, (if cnt blk T l = k l + 1 then (-1) ^ (k l + 1) else 0) *
    ∏ j ∈ s.erase l, if cnt blk T j ≤ k j then 1 else 0

theorem phiP_eq (blk : α → ι) (s : Finset ι) (k : ι → ℕ) (T : Finset α) :
    phiP blk s k T = if ∀ j ∈ s, cnt blk T j ≤ k j then 1 else 0 := by
  unfold phiP
  rw [Finset.prod_ite_zero, Finset.prod_const_one]

theorem abs_phiP_le (blk : α → ι) (s : Finset ι) (k : ι → ℕ) (T : Finset α) :
    |phiP blk s k T| ≤ 1 := by
  rw [phiP_eq]; split_ifs <;> simp

theorem phiP_ne_zero {blk : α → ι} {s : Finset ι} {k : ι → ℕ} {T : Finset α}
    (h : phiP blk s k T ≠ 0) : ∀ j ∈ s, cnt blk T j ≤ k j + 1 := by
  rw [phiP_eq] at h
  intro j hj
  by_contra hc
  apply h
  rw [if_neg]
  intro hall
  exact hc ((hall j hj).trans (Nat.le_succ _))

theorem phiE_facts (blk : α → ι) (s : Finset ι) (k : ι → ℕ) (T : Finset α) :
    |phiE blk s k T| ≤ 1 ∧ (phiE blk s k T ≠ 0 → ∀ j ∈ s, cnt blk T j ≤ k j + 1) := by
  by_cases hex : ∃ l ∈ s, cnt blk T l = k l + 1 ∧ ∀ j ∈ s.erase l, cnt blk T j ≤ k j
  · obtain ⟨l, hl, hc, hall⟩ := hex
    have hval : phiE blk s k T = (-1) ^ (k l + 1) := by
      unfold phiE
      rw [Finset.sum_eq_single l]
      · rw [if_pos hc, Finset.prod_ite_zero, Finset.prod_const_one, if_pos hall, mul_one]
      · intro l' hl' hne
        have : ¬ cnt blk T l ≤ k l := by omega
        rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne.symm, hl⟩) (if_neg this), mul_zero]
      · intro h; exact absurd hl h
    refine ⟨by rw [hval]; simp, fun _ j hj => ?_⟩
    by_cases hjl : j = l
    · subst hjl; omega
    · exact (hall j (Finset.mem_erase.2 ⟨hjl, hj⟩)).trans (Nat.le_succ _)
  · have hval : phiE blk s k T = 0 := by
      unfold phiE
      refine Finset.sum_eq_zero fun l hl => ?_
      by_cases hc : cnt blk T l = k l + 1
      · have hz : (∏ j ∈ s.erase l, if cnt blk T j ≤ k j then (1 : ℝ) else 0) = 0 := by
          rw [Finset.prod_ite_zero, if_neg]
          intro hall
          exact hex ⟨l, hl, hc, hall⟩
        rw [hz, mul_zero]
      · rw [if_neg hc, zero_mul]
    exact ⟨by rw [hval]; simp, fun h => absurd hval h⟩

/-- `∑_{T ⊆ Q} (-1)^{|T|} h(T) Φ⁺(T) = ∏_j U_{k_j}(Q_j)`. -/
theorem sum_phiP (h : α → ℝ) (blk : α → ι) (s : Finset ι) (k : ι → ℕ) (Q : Finset α)
    (hQ : ∀ p ∈ Q, blk p ∈ s) :
    ∑ T ∈ Q.powerset, (-1) ^ T.card * (∏ p ∈ T, h p) * phiP blk s k T
      = ∏ j ∈ s, U h (Q.filter fun p => blk p = j) (k j) := by
  have := sum_blocks h blk s Q hQ (fun j n => if n ≤ k j then 1 else 0)
  simp only [U_eq_W]
  exact this

/-- `∑_{T ⊆ Q} (-1)^{|T|} h(T) Φ^ℰ(T) = ℰ`. -/
theorem sum_phiE (h : α → ℝ) (blk : α → ι) (s : Finset ι) (k : ι → ℕ) (Q : Finset α)
    (hQ : ∀ p ∈ Q, blk p ∈ s) :
    ∑ T ∈ Q.powerset, (-1) ^ T.card * (∏ p ∈ T, h p) * phiE blk s k T
      = Err h s (fun j => Q.filter fun p => blk p = j) k := by
  unfold phiE Err
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have := sum_blocks h blk s Q hQ
    (fun j n => if j = l then (if n = k l + 1 then (-1) ^ (k l + 1) else 0)
      else (if n ≤ k j then 1 else 0))
  rw [← Finset.mul_prod_erase s _ hl] at this
  have hL : ∀ T : Finset α, (∏ j ∈ s,
        if j = l then (if cnt blk T j = k l + 1 then (-1 : ℝ) ^ (k l + 1) else 0)
          else (if cnt blk T j ≤ k j then 1 else 0))
      = (if cnt blk T l = k l + 1 then (-1) ^ (k l + 1) else 0) *
        ∏ j ∈ s.erase l, if cnt blk T j ≤ k j then 1 else 0 := by
    intro T
    rw [← Finset.mul_prod_erase s _ hl, if_pos rfl]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [if_neg (Finset.ne_of_mem_erase hj)]
  simp only [hL] at this
  rw [this, E_eq_W]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [U_eq_W]
  simp only [if_neg (Finset.ne_of_mem_erase hj)]

/-- `a⁺(S) = (-1)^{|S|} Φ⁺(T(S))`, `T(S) = ⋃_{b ∈ S} ϖ(b)`. -/
def coefP (ϖ : β → Finset α) (blk : α → ι) (s : Finset ι) (k : ι → ℕ) (S : Finset β) : ℝ :=
  (-1) ^ S.card * phiP blk s k (S.biUnion ϖ)

/-- `a^ℰ(S) = (-1)^{|S|} Φ^ℰ(T(S))`. -/
def coefE (ϖ : β → Finset α) (blk : α → ι) (s : Finset ι) (k : ι → ℕ) (S : Finset β) : ℝ :=
  (-1) ^ S.card * phiE blk s k (S.biUnion ϖ)

theorem abs_coefP_le (ϖ : β → Finset α) (blk : α → ι) (s : Finset ι) (k : ι → ℕ)
    (S : Finset β) : |coefP ϖ blk s k S| ≤ 1 := by
  unfold coefP
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_phiP_le _ _ _ _

theorem abs_coefE_le (ϖ : β → Finset α) (blk : α → ι) (s : Finset ι) (k : ι → ℕ)
    (S : Finset β) : |coefE ϖ blk s k S| ≤ 1 := by
  unfold coefE
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact (phiE_facts _ _ _ _).1

theorem coef_support {ϖ : β → Finset α} {blk : α → ι} {s : Finset ι} {k : ι → ℕ}
    {S : Finset β} (h : coefP ϖ blk s k S ≠ 0 ∨ coefE ϖ blk s k S ≠ 0) :
    ∀ j ∈ s, cnt blk (S.biUnion ϖ) j ≤ k j + 1 := by
  rcases h with h | h
  · exact phiP_ne_zero (right_ne_zero_of_mul h)
  · exact (phiE_facts _ _ _ _).2 (right_ne_zero_of_mul h)

theorem sum_coefP {π₁ π₂ : α → β} {ϖ : β → Finset α} {Q : Finset α} (H : Pairs π₁ π₂ ϖ Q)
    (w : β → ℝ) (blk : α → ι) (s : Finset ι) (k : ι → ℕ) (hQ : ∀ p ∈ Q, blk p ∈ s) :
    ∑ S ∈ (PP π₁ π₂ Q).powerset, coefP ϖ blk s k S * ∏ b ∈ S, w b
      = ∏ j ∈ s, U (hw π₁ π₂ w) (Q.filter fun p => blk p = j) (k j) := by
  rw [← sum_phiP _ blk s k Q hQ, ← sum_pairs π₁ π₂ ϖ w Q H]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold coefP
  ring

theorem sum_coefE {π₁ π₂ : α → β} {ϖ : β → Finset α} {Q : Finset α} (H : Pairs π₁ π₂ ϖ Q)
    (w : β → ℝ) (blk : α → ι) (s : Finset ι) (k : ι → ℕ) (hQ : ∀ p ∈ Q, blk p ∈ s) :
    ∑ S ∈ (PP π₁ π₂ Q).powerset, coefE ϖ blk s k S * ∏ b ∈ S, w b
      = Err (hw π₁ π₂ w) s (fun j => Q.filter fun p => blk p = j) k := by
  rw [← sum_phiE _ blk s k Q hQ, ← sum_pairs π₁ π₂ ϖ w Q H]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold coefE
  ring

theorem prod_P_filter (h : α → ℝ) (blk : α → ι) (s : Finset ι) (Q : Finset α)
    (hQ : ∀ p ∈ Q, blk p ∈ s) : ∏ j ∈ s, P h (Q.filter fun p => blk p = j) = P h Q := by
  unfold P
  exact Finset.prod_fiberwise_of_maps_to hQ _

/-- **The block sieve in expanded form** (`cm:lem:comb` with the coefficients written out). -/
theorem expand_sieve {π₁ π₂ : α → β} {ϖ : β → Finset α} {Q : Finset α} (H : Pairs π₁ π₂ ϖ Q)
    (w : β → ℝ) (h0 : ∀ p, 0 ≤ hw π₁ π₂ w p) (h1 : ∀ p, hw π₁ π₂ w p ≤ 1)
    (blk : α → ι) (s : Finset ι) (k : ι → ℕ) (hQ : ∀ p ∈ Q, blk p ∈ s)
    (hk : ∀ j ∈ s, Even (k j) ∨ (Q.filter fun p => blk p = j).card ≤ k j) :
    P (hw π₁ π₂ w) Q ≤ ∑ S ∈ (PP π₁ π₂ Q).powerset, coefP ϖ blk s k S * ∏ b ∈ S, w b ∧
    ∑ S ∈ (PP π₁ π₂ Q).powerset, coefP ϖ blk s k S * ∏ b ∈ S, w b
      ≤ P (hw π₁ π₂ w) Q + ∑ S ∈ (PP π₁ π₂ Q).powerset, coefE ϖ blk s k S * ∏ b ∈ S, w b ∧
    0 ≤ ∑ S ∈ (PP π₁ π₂ Q).powerset, coefE ϖ blk s k S * ∏ b ∈ S, w b := by
  rw [sum_coefP H w blk s k hQ, sum_coefE H w blk s k hQ, ← prod_P_filter _ blk s Q hQ]
  exact block_sieve h0 h1 s _ k hk

end Block
end LemR
end PartIV
end ArithmeticRigidity
