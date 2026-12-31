module

public import Mathlib.Logic.Function.Conjugate
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Orbit sizes for two commuting involutions

When one involution is fixed-point-free, each orbit consists of one or two
of its two-element orbits. Indexing the resulting partition by a finite
ordinal lets the orbit sizes serve as weights in finite sums.
-/

public section

open Finset

/-- Enumerate the orbits of two commuting involutions on a nonempty finite type,
where `p` acts freely. The weights sum to the size of the type and are determined
by whether `c` fixes a representative, exchanges its pair, or moves the pair. -/
theorem Function.Commute.exists_involution_partition {α : Type*} [Fintype α] [Nonempty α]
    {c p : α → α} (h : Function.Commute c p) (hc : Function.Involutive c)
    (hp : Function.Involutive p) (hfree : ∀ x, p x ≠ x) :
    ∃ r : ℕ, 0 < r ∧ r ≤ Fintype.card α ∧ ∃ (e : Fin r → α) (w : Fin r → ℕ),
      (∑ i, w i) = Fintype.card α ∧
      (∀ x, ∃ i, x = e i ∨ x = c (e i) ∨ x = p (e i) ∨ x = c (p (e i))) ∧
      ∀ i, (c (e i) = e i ∧ w i = 2) ∨ (c (e i) = p (e i) ∧ w i = 2) ∨
        (c (e i) ≠ e i ∧ c (e i) ≠ p (e i) ∧ w i = 4) := by
  classical
  let D (x : α) := ({x, p x} : Finset α)
  let O (x : α) := D x ∪ D (c x)
  have hD (x : α) : (D x).card = 2 := card_pair (hfree x).symm
  have hDp (x : α) : D (p x) = D x := by
    unfold D
    rw [hp x, pair_comm]
  have hOc (x : α) : O (c x) = O x := by
    unfold O
    rw [hc x, union_comm]
  have hOp (x : α) : O (p x) = O x := by
    unfold O
    rw [h x, hDp, hDp]
  have hmem (x y : α) : x ∈ O y ↔ x = y ∨ x = c y ∨ x = p y ∨ x = c (p y) := by
    simp only [O, D, mem_union, mem_insert, mem_singleton, h y]
    rw [or_or_or_comm, or_assoc]
  have horbit (x y : α) : O x = O y ↔ x ∈ O y := by
    constructor
    · intro he
      rw [← he, hmem]
      exact Or.inl rfl
    · intro hx
      rcases (hmem x y).mp hx with rfl | rfl | rfl | rfl
      · rfl
      · exact hOc _
      · exact hOp _
      · rw [hOc, hOp]
  let A := univ.image O
  let σ := Fintype.equivFin ↥A
  let b (x : α) := σ ⟨O x, mem_image_of_mem O (mem_univ x)⟩
  choose e _ he using fun i => mem_image.mp (σ.symm i).property
  have hfiber (i) (x : α) : b x = i ↔ x ∈ O (e i) := by
    unfold b
    rw [← σ.eq_symm_apply, Subtype.ext_iff, ← he, horbit]
  refine ⟨Fintype.card ↥A, ?_, ?_, e, fun i => (O (e i)).card, ?_, ?_, ?_⟩
  · rw [Fintype.card_coe]
    exact card_pos.mpr (univ_nonempty.image O)
  · rw [Fintype.card_coe, ← card_univ]
    exact card_image_le
  · rw [← card_univ (α := α), card_eq_sum_card_fiberwise (f := b) (t := univ)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun i _ => congrArg card ?_
    ext x
    simp [hfiber]
  · exact fun x => ⟨b x, (hmem _ _).mp ((hfiber _ _).mp rfl)⟩
  · intro i
    dsimp only
    generalize e i = x
    by_cases h₀ : c x = x
    · refine Or.inl ⟨h₀, ?_⟩
      unfold O
      rw [h₀, union_self, hD]
    by_cases h₁ : c x = p x
    · refine Or.inr (Or.inl ⟨h₁, ?_⟩)
      unfold O
      rw [h₁, hDp, union_self, hD]
    refine Or.inr (Or.inr ⟨h₀, h₁, ?_⟩)
    have hd : Disjoint (D x) (D (c x)) := by
      rw [disjoint_left]
      intro z hz hz'
      simp only [D, mem_insert, mem_singleton] at hz hz'
      rcases hz with rfl | rfl <;> rcases hz' with heq | heq
      · exact h₀ heq.symm
      · exact h₁ (hp.eq_iff.mp heq.symm)
      · exact h₁ heq.symm
      · exact h₀ (hp.injective heq.symm)
    unfold O
    rw [card_union_of_disjoint hd, hD, hD]
