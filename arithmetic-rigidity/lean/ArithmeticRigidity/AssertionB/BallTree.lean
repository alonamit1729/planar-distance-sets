/-
Integer ultrametrics on a finite set and their trees of balls, for Section 18.1 of Price's
manuscript (Hexagon 2612.03581v1).

"In each case use the finite rooted tree of balls on the point set, suppressing repetitions, with
singleton leaves. [...] Retain nodes with population `> nL^{−T}`. Exclude pairs whose last common
node in any tree is unretained. Maximal unretained nodes bound this loss by `O(n²L^{A+1−T})`
pairs. In each retained tree record the levels of the leaves and branching nodes. Each kind has
at most `L^T` nodes." (Section 18.1)

In place of the chains of retained nodes and their shells, each point gets its threshold level,
the least level at which its ball holds more than `a` points; a pair off the list then has the
light threshold level of one of its points (`light_of_not_mem_levList`).

Main declarations:
* `uball`, `IsUltra`: the balls `{y : e(x, y) ≤ k}` of an integer function `e` on `P`, and the
  ultrametric property; balls of one level are equal or disjoint (`uball_eq_or_disjoint`).
* `thr`: the threshold level of a point, the least level at which its ball has more than `a`
  points.
* `excl`, `card_excl_le`: the pairs whose smallest common ball has at most `a` points (an
  unretained last common node), at most `|P| a` of them.
* `brLevels`, `card_brLevels_mul_le`: the levels at which a ball splits into two balls of more
  than `a` points, at most `|P|/a` of them (a telescoping count over the levels, the retained
  leaves being disjoint).
* `heavy`, `levList`, `card_levList_le`: the threshold levels of at least `b` points, and the list
  `brLevels ∪ heavy`, of size at most `|P|/a + |P|/b`.
* `mem_brLevels_or_thr`, `light_of_not_mem_levList`: the level of a retained pair is a branching
  level or the threshold level of one of its points; off the list, that threshold level belongs
  to fewer than `b` points.
-/
import Mathlib

open Finset

namespace ArithmeticRigidity.AssertionB

section BallTree

variable {α : Type*} [DecidableEq α] (P : Finset α) (e : α → α → ℤ)

/-- The ball of radius `k` about `x` for the integer function `e` on `P`: the points `y` of `P`
with `y = x` or `e x y ≤ k`. -/
def uball (x : α) (k : ℤ) : Finset α := P.filter fun y => y = x ∨ e x y ≤ k

/-- `e` is an integer ultrametric on `P`: symmetric, with the ultrametric inequality for
distinct points. -/
structure IsUltra : Prop where
  symm : ∀ x ∈ P, ∀ y ∈ P, e x y = e y x
  ultra : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z → e x z ≤ max (e x y) (e y z)

variable {P e}

theorem mem_uball {x y : α} {k : ℤ} : y ∈ uball P e x k ↔ y ∈ P ∧ (y = x ∨ e x y ≤ k) :=
  mem_filter

theorem self_mem_uball {x : α} (hx : x ∈ P) (k : ℤ) : x ∈ uball P e x k :=
  mem_uball.2 ⟨hx, Or.inl rfl⟩

theorem uball_subset (x : α) (k : ℤ) : uball P e x k ⊆ P := filter_subset _ _

theorem uball_mono {x : α} {k k' : ℤ} (h : k ≤ k') : uball P e x k ⊆ uball P e x k' := by
  intro y hy
  obtain ⟨hyP, hy⟩ := mem_uball.1 hy
  exact mem_uball.2 ⟨hyP, hy.imp_right fun h' => h'.trans h⟩

theorem mem_uball_level {x y : α} (hy : y ∈ P) : y ∈ uball P e x (e x y) :=
  mem_uball.2 ⟨hy, Or.inr le_rfl⟩

theorem not_mem_uball_pred {x y : α} (hxy : x ≠ y) : y ∉ uball P e x (e x y - 1) := by
  intro h
  rcases (mem_uball.1 h).2 with h | h
  · exact hxy h.symm
  · omega

/-- Every point of a ball is a centre of it (one inclusion). -/
theorem uball_subset_of_mem (hu : IsUltra P e) {x y : α} {k : ℤ} (hx : x ∈ P)
    (hy : y ∈ uball P e x k) : uball P e y k ⊆ uball P e x k := by
  obtain ⟨hyP, hyx⟩ := mem_uball.1 hy
  intro z hz
  obtain ⟨hzP, hzy⟩ := mem_uball.1 hz
  refine mem_uball.2 ⟨hzP, ?_⟩
  by_cases hzx : z = x
  · exact Or.inl hzx
  right
  by_cases hyx' : y = x
  · subst hyx'
    exact hzy.resolve_left hzx
  have h1 : e x y ≤ k := hyx.resolve_left hyx'
  by_cases hzy' : z = y
  · subst hzy'; exact h1
  have h2 : e y z ≤ k := hzy.resolve_left hzy'
  exact (hu.ultra x hx y hyP z hzP (Ne.symm hyx') (Ne.symm hzy') (Ne.symm hzx)).trans
    (max_le h1 h2)

/-- **Every point of a ball is a centre of it.** -/
theorem uball_eq_of_mem (hu : IsUltra P e) {x y : α} {k : ℤ} (hx : x ∈ P)
    (hy : y ∈ uball P e x k) : uball P e y k = uball P e x k := by
  refine (uball_subset_of_mem hu hx hy).antisymm (uball_subset_of_mem hu (mem_uball.1 hy).1 ?_)
  obtain ⟨hyP, hyx⟩ := mem_uball.1 hy
  refine mem_uball.2 ⟨hx, ?_⟩
  rcases hyx with rfl | h
  · exact Or.inl rfl
  · exact Or.inr ((hu.symm y hyP x hx).trans_le h)

/-- Two balls of the same radius are equal or disjoint. -/
theorem uball_eq_or_disjoint (hu : IsUltra P e) {x y : α} (hx : x ∈ P) (hy : y ∈ P) (k : ℤ) :
    uball P e x k = uball P e y k ∨ Disjoint (uball P e x k) (uball P e y k) := by
  by_cases h : ∃ z, z ∈ uball P e x k ∧ z ∈ uball P e y k
  · obtain ⟨z, hzx, hzy⟩ := h
    exact Or.inl ((uball_eq_of_mem hu hx hzx).symm.trans (uball_eq_of_mem hu hy hzy))
  · refine Or.inr (disjoint_left.2 fun z hzx hzy => h ⟨z, hzx, hzy⟩)

/-- The smallest common ball of `x` and `y` is a ball about either of them. -/
theorem uball_level_comm (hu : IsUltra P e) {x y : α} (hx : x ∈ P) (hy : y ∈ P) :
    uball P e y (e y x) = uball P e x (e x y) := by
  rw [← hu.symm x hx y hy]
  exact uball_eq_of_mem hu hx (mem_uball_level hy)

/-! ### The threshold level of a point -/

variable (P e) in
/-- The threshold level of `x`: the least `k` at which the ball about `x` has more than `a`
points. -/
noncomputable def thr (a : ℝ) (x : α) : ℤ := sInf {k : ℤ | a < #(uball P e x k)}

theorem thr_eq {a : ℝ} {x : α} {ℓ : ℤ} (h1 : a < #(uball P e x ℓ))
    (h2 : ¬ a < #(uball P e x (ℓ - 1))) : thr P e a x = ℓ := by
  refine IsLeast.csInf_eq ⟨show ℓ ∈ {k : ℤ | a < #(uball P e x k)} from h1, fun k hk => ?_⟩
  have hk' : a < #(uball P e x k) := hk
  by_contra hlt
  have hsub : uball P e x k ⊆ uball P e x (ℓ - 1) := uball_mono (by omega)
  exact h2 (lt_of_lt_of_le hk' (Nat.cast_le.2 (card_le_card hsub)))

/-! ### The excluded pairs -/

variable (P e) in
/-- The pairs whose smallest common ball has at most `a` points. -/
noncomputable def excl (a : ℝ) : Finset (α × α) :=
  P.offDiag.filter fun p => ¬ a < #(uball P e p.1 (e p.1 p.2))

theorem card_excl_le {a : ℝ} (ha : 0 ≤ a) : (#(excl P e a) : ℝ) ≤ #P * a := by
  have hmaps : Set.MapsTo (fun p : α × α => p.1) (excl P e a) P := fun p hp =>
    (mem_offDiag.1 (mem_filter.1 hp).1).1
  rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  have hfib : ∀ x ∈ P, (#((excl P e a).filter fun p => p.1 = x) : ℝ) ≤ a := by
    intro x _
    set F := (excl P e a).filter fun p => p.1 = x with hF
    rcases F.eq_empty_or_nonempty with h0 | hne
    · rw [h0, card_empty, Nat.cast_zero]; exact ha
    obtain ⟨p₀, hp₀, hmax⟩ := exists_max_image F (fun p => e p.1 p.2) hne
    obtain ⟨hp₀e, hp₀x⟩ := mem_filter.1 hp₀
    obtain ⟨-, hsmall⟩ := mem_filter.1 hp₀e
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = e p₀.1 p₀.2 := ⟨_, rfl⟩
    have hball : uball P e p₀.1 (e p₀.1 p₀.2) = uball P e x k₀ := by rw [hk₀, hp₀x]
    rw [hball] at hsmall
    have hle : #F ≤ #(uball P e x k₀) := by
      refine card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_) ?_
      · obtain ⟨hpe, hpx⟩ := mem_filter.1 (mem_coe.1 hp)
        have hpo := mem_offDiag.1 (mem_filter.1 hpe).1
        refine mem_uball.2 ⟨hpo.2.1, Or.inr ?_⟩
        have h := hmax p (mem_coe.1 hp)
        rw [← hk₀, hpx] at h
        exact h
      · intro p hp q hq hpq
        have hp' := mem_filter.1 (mem_coe.1 hp)
        have hq' := mem_filter.1 (mem_coe.1 hq)
        exact Prod.ext (hp'.2.trans hq'.2.symm) hpq
    exact (Nat.cast_le.2 hle).trans (not_lt.1 hsmall)
  calc ∑ x ∈ P, (#((excl P e a).filter fun p => p.1 = x) : ℝ) ≤ ∑ _x ∈ P, a :=
        sum_le_sum hfib
    _ = #P * a := by rw [sum_const, nsmul_eq_mul]


/-! ### The branching levels -/

variable (P e) in
/-- The levels of the branching nodes: the levels `e x y` of the pairs `x ≠ y` whose children,
the balls of the level below about `x` and about `y`, both have more than `a` points. -/
noncomputable def brLevels (a : ℝ) : Finset ℤ :=
  ((P.offDiag).filter fun p => a < #(uball P e p.1 (e p.1 p.2 - 1)) ∧
    a < #(uball P e p.2 (e p.1 p.2 - 1))).image fun p => e p.1 p.2

variable (P e) in
/-- The balls of level `k` with more than `a` points. -/
noncomputable def rballs (a : ℝ) (k : ℤ) : Finset (Finset α) :=
  (P.image fun x => uball P e x k).filter fun B => a < #B

variable (P e) in
/-- The leaves of level `k`: the balls of `rballs a k` that contain no ball of
`rballs a (k - 1)`. -/
noncomputable def leafBalls (a : ℝ) (k : ℤ) : Finset (Finset α) :=
  (rballs P e a k).filter fun B => ((rballs P e a (k - 1)).filter fun C => C ⊆ B) = ∅

theorem mem_rballs {a : ℝ} {k : ℤ} {B : Finset α} :
    B ∈ rballs P e a k ↔ (∃ x ∈ P, uball P e x k = B) ∧ a < #B := by
  simp only [rballs, mem_filter, mem_image]

theorem rballs_subset {a : ℝ} {k : ℤ} {B : Finset α} (hB : B ∈ rballs P e a k) : B ⊆ P := by
  obtain ⟨⟨x, -, rfl⟩, -⟩ := mem_rballs.1 hB
  exact uball_subset x k

theorem rballs_eq_uball (hu : IsUltra P e) {a : ℝ} {k : ℤ} {B : Finset α}
    (hB : B ∈ rballs P e a k) {z : α} (hz : z ∈ B) : uball P e z k = B := by
  obtain ⟨⟨x, hx, rfl⟩, -⟩ := mem_rballs.1 hB
  exact uball_eq_of_mem hu hx hz

theorem rballs_disjoint (hu : IsUltra P e) {a : ℝ} {k : ℤ} {B B' : Finset α}
    (hB : B ∈ rballs P e a k) (hB' : B' ∈ rballs P e a k) (hne : B ≠ B') : Disjoint B B' := by
  refine disjoint_left.2 fun z hz hz' => hne ?_
  rw [← rballs_eq_uball hu hB hz, rballs_eq_uball hu hB' hz']

/-- Every ball of level `k - 1` with more than `a` points lies in exactly one such ball of
level `k`. -/
theorem card_rballs_pred (hu : IsUltra P e) (a : ℝ) (k : ℤ) :
    #(rballs P e a (k - 1)) =
      ∑ B ∈ rballs P e a k, #((rballs P e a (k - 1)).filter fun C => C ⊆ B) := by
  rw [← card_biUnion]
  · congr 1
    ext C
    simp only [mem_biUnion, mem_filter]
    constructor
    · intro hC
      obtain ⟨⟨x, hx, rfl⟩, hCa⟩ := mem_rballs.1 hC
      refine ⟨uball P e x k, mem_rballs.2 ⟨⟨x, hx, rfl⟩, ?_⟩, hC, uball_mono (by omega)⟩
      exact lt_of_lt_of_le hCa (Nat.cast_le.2 (card_le_card (uball_mono (by omega))))
    · rintro ⟨B, -, hC, -⟩; exact hC
  · intro B hB B' hB' hne
    refine disjoint_left.2 fun C hC hC' => ?_
    obtain ⟨hCr, hCB⟩ := mem_filter.1 hC
    obtain ⟨-, hCB'⟩ := mem_filter.1 hC'
    obtain ⟨⟨x, hx, rfl⟩, -⟩ := mem_rballs.1 hCr
    have hxC := self_mem_uball (e := e) hx (k - 1)
    exact disjoint_left.1 (rballs_disjoint hu hB hB' hne) (hCB hxC) (hCB' hxC)

/-- **One step down the tree**: the balls of level `k - 1` and the leaves of level `k` are at
least as many as the balls of level `k`, plus one if `k` is a branching level. -/
theorem branch_step (hu : IsUltra P e) (a : ℝ) (k : ℤ) :
    (if k ∈ brLevels P e a then 1 else 0) + #(rballs P e a k) ≤
      #(rballs P e a (k - 1)) + #(leafBalls P e a k) := by
  set R := rballs P e a k with hR
  set R' := rballs P e a (k - 1) with hR'
  set ch : Finset α → ℕ := fun B => #(R'.filter fun C => C ⊆ B) with hch
  have hsum : #R' = ∑ B ∈ R, ch B := card_rballs_pred hu a k
  have hleaf : #(leafBalls P e a k) = ∑ B ∈ R, if ch B = 0 then 1 else 0 := by
    rw [← card_filter]
    congr 1
    refine filter_congr fun B _ => ?_
    simp only [hch, card_eq_zero]
    exact Iff.rfl
  have hone : ∀ B ∈ R, 1 ≤ ch B + if ch B = 0 then 1 else 0 := by
    intro B _
    split_ifs <;> omega
  have hR1 : #R ≤ ∑ B ∈ R, (ch B + if ch B = 0 then 1 else 0) := by
    rw [card_eq_sum_ones]; exact sum_le_sum hone
  rw [hsum, hleaf, ← sum_add_distrib]
  split_ifs with hk
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hk
    obtain ⟨hpo, hx1, hy1⟩ := mem_filter.1 hp
    obtain ⟨hx, hy, hxy⟩ := mem_offDiag.1 hpo
    set x := p.1
    set y := p.2
    set k := e x y with hkdef
    have hB₀ : uball P e x k ∈ R := mem_rballs.2 ⟨⟨x, hx, rfl⟩,
      lt_of_lt_of_le hx1 (Nat.cast_le.2 (card_le_card (uball_mono (by omega))))⟩
    have hC₁ : uball P e x (k - 1) ∈ R' := mem_rballs.2 ⟨⟨x, hx, rfl⟩, hx1⟩
    have hC₂ : uball P e y (k - 1) ∈ R' := mem_rballs.2 ⟨⟨y, hy, rfl⟩, hy1⟩
    have hne : uball P e x (k - 1) ≠ uball P e y (k - 1) := by
      intro h
      have := self_mem_uball (e := e) hy (k - 1)
      rw [← h] at this
      exact not_mem_uball_pred hxy this
    have hsub₂ : uball P e y (k - 1) ⊆ uball P e x k := by
      rw [← uball_eq_of_mem hu hx (mem_uball_level hy)]
      exact uball_mono (by omega)
    have h2 : 2 ≤ ch (uball P e x k) := by
      have hpair : ({uball P e x (k - 1), uball P e y (k - 1)} : Finset (Finset α)) ⊆
          R'.filter fun C => C ⊆ uball P e x k := by
        intro C hC
        rcases mem_insert.1 hC with rfl | hC
        · exact mem_filter.2 ⟨hC₁, uball_mono (by omega)⟩
        · rw [mem_singleton.1 hC]; exact mem_filter.2 ⟨hC₂, hsub₂⟩
      have := card_le_card hpair
      rw [card_pair hne] at this
      exact this
    have hpos : 0 < #R := card_pos.2 ⟨_, hB₀⟩
    have herase := add_sum_erase R (fun B => ch B + if ch B = 0 then 1 else 0) hB₀
    have hrest : #(R.erase (uball P e x k)) ≤
        ∑ B ∈ R.erase (uball P e x k), (ch B + if ch B = 0 then 1 else 0) := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun B hB => hone B (mem_of_mem_erase hB)
    rw [card_erase_of_mem hB₀] at hrest
    have h2' : 2 ≤ ch (uball P e x k) + if ch (uball P e x k) = 0 then 1 else 0 := by
      split_ifs <;> omega
    omega
  · omega

theorem branch_count (hu : IsUltra P e) (a : ℝ) (k₀ : ℤ) : ∀ m : ℕ,
    #((range m).filter fun i : ℕ => k₀ + 1 + (i : ℤ) ∈ brLevels P e a) +
        #(rballs P e a (k₀ + m)) ≤
      #(rballs P e a k₀) + ∑ i ∈ range m, #(leafBalls P e a (k₀ + 1 + (i : ℤ)))
  | 0 => by simp
  | m + 1 => by
    have ih := branch_count hu a k₀ m
    have hstep := branch_step hu a (k₀ + 1 + m)
    have h1 : k₀ + 1 + (m : ℤ) - 1 = k₀ + m := by ring
    have h2 : k₀ + ((m + 1 : ℕ) : ℤ) = k₀ + 1 + m := by push_cast; ring
    rw [h1] at hstep
    rw [h2, sum_range_succ, range_add_one, filter_insert]
    split_ifs with hm
    · rw [card_insert_of_notMem (by simp)]
      simp only [hm, ↓reduceIte] at hstep
      omega
    · simp only [hm, ↓reduceIte] at hstep
      omega

/-- Leaves of different levels are disjoint. -/
theorem leafBalls_disjoint (hu : IsUltra P e) {a : ℝ} {k k' : ℤ} (hkk : k < k')
    {B B' : Finset α} (hB : B ∈ leafBalls P e a k) (hB' : B' ∈ leafBalls P e a k') :
    Disjoint B B' := by
  refine disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨hBr, -⟩ := mem_filter.1 hB
  obtain ⟨hB'r, hB'l⟩ := mem_filter.1 hB'
  rw [filter_eq_empty_iff] at hB'l
  have hzP : z ∈ P := rballs_subset hBr hz
  have hBz : uball P e z k = B := rballs_eq_uball hu hBr hz
  have hB'z : uball P e z k' = B' := rballs_eq_uball hu hB'r hz'
  have hmem : uball P e z (k' - 1) ∈ rballs P e a (k' - 1) := by
    refine mem_rballs.2 ⟨⟨z, hzP, rfl⟩, ?_⟩
    have h := (mem_rballs.1 hBr).2
    rw [← hBz] at h
    exact lt_of_lt_of_le h (Nat.cast_le.2 (card_le_card (uball_mono (by omega))))
  have hsub : uball P e z (k' - 1) ⊆ B' := by
    rw [← hB'z]; exact uball_mono (by omega)
  exact hB'l hmem hsub

/-- **The leaves are few**: they are disjoint and each has more than `a` points. -/
theorem sum_leafBalls_mul_le (hu : IsUltra P e) {a : ℝ} (k₀ : ℤ) (M : ℕ) :
    (∑ i ∈ range M, (#(leafBalls P e a (k₀ + 1 + (i : ℤ))) : ℝ)) * a ≤ #P := by
  set Lv : ℕ → Finset (Finset α) := fun i => leafBalls P e a (k₀ + 1 + (i : ℤ)) with hLv
  have hinner : ∀ i, #((Lv i).biUnion id) = ∑ B ∈ Lv i, #B := by
    intro i
    rw [card_biUnion]
    · rfl
    · intro B hB B' hB' hne
      exact rballs_disjoint hu (mem_filter.1 (mem_coe.1 hB)).1 (mem_filter.1 (mem_coe.1 hB')).1 hne
  have houter : #((range M).biUnion fun i => (Lv i).biUnion id) =
      ∑ i ∈ range M, #((Lv i).biUnion id) := by
    rw [card_biUnion]
    intro i _ j _ hij
    show Disjoint ((Lv i).biUnion id) ((Lv j).biUnion id)
    rw [disjoint_biUnion_left]
    intro B hB
    rw [disjoint_biUnion_right]
    intro B' hB'
    rcases lt_or_gt_of_ne hij with h | h
    · exact leafBalls_disjoint hu (by omega) hB hB'
    · exact (leafBalls_disjoint hu (by omega) hB' hB).symm
  have hsubP : ((range M).biUnion fun i => (Lv i).biUnion id) ⊆ P := by
    intro z hz
    simp only [mem_biUnion, id] at hz
    obtain ⟨i, -, B, hB, hzB⟩ := hz
    exact rballs_subset (mem_filter.1 hB).1 hzB
  have hle := card_le_card hsubP
  rw [houter] at hle
  simp only [hinner] at hle
  calc (∑ i ∈ range M, (#(Lv i) : ℝ)) * a = ∑ i ∈ range M, ∑ _B ∈ Lv i, a := by
        rw [sum_mul]; refine sum_congr rfl fun i _ => ?_; rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ range M, ∑ B ∈ Lv i, (#B : ℝ) := by
        refine sum_le_sum fun i _ => sum_le_sum fun B hB => ?_
        exact ((mem_rballs.1 (mem_filter.1 hB).1).2).le
    _ ≤ #P := by exact_mod_cast hle

/-- **The branching levels are few**: at most `|P| / a` of them, for `a ≥ 1`. -/
theorem card_brLevels_mul_le (hu : IsUltra P e) {a : ℝ} (ha : 1 ≤ a) :
    (#(brLevels P e a) : ℝ) * a ≤ #P := by
  set S : ℤ := ∑ p ∈ P.offDiag, |e p.1 p.2| with hS
  have hbd : ∀ p ∈ P.offDiag, |e p.1 p.2| ≤ S := fun p hp =>
    single_le_sum (f := fun p : α × α => |e p.1 p.2|) (fun _ _ => abs_nonneg _) hp
  set k₀ : ℤ := -S - 1 with hk₀
  set M : ℕ := (2 * S + 1).toNat with hM
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  -- no ball of level `k₀` has more than `a` points
  have hR0 : #(rballs P e a k₀) = 0 := by
    rw [card_eq_zero, rballs, filter_eq_empty_iff]
    intro B hB
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hB
    have hsub : uball P e x k₀ ⊆ {x} := by
      intro y hy
      obtain ⟨hyP, hy⟩ := mem_uball.1 hy
      rcases hy with rfl | hy
      · exact mem_singleton_self _
      · by_contra hyx
        have hyx' : y ≠ x := fun h => hyx (h ▸ mem_singleton_self _)
        have h1 := hbd (x, y) (mem_offDiag.2 ⟨hx, hyP, Ne.symm hyx'⟩)
        have h2 := neg_abs_le (e x y)
        dsimp only at h1
        omega
    have := card_le_card hsub
    rw [card_singleton] at this
    exact not_lt.2 (le_trans (by exact_mod_cast this) ha)
  have hcount := branch_count hu a k₀ M
  rw [hR0, zero_add] at hcount
  have hBL : #(brLevels P e a) ≤
      #((range M).filter fun i : ℕ => k₀ + 1 + (i : ℤ) ∈ brLevels P e a) := by
    refine card_le_card_of_injOn (fun k => (k - k₀ - 1).toNat) (fun k hk => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_coe.1 hk)
      have hpo := (mem_filter.1 hp).1
      have h1 := neg_abs_le (e p.1 p.2)
      have h2 := le_abs_self (e p.1 p.2)
      have h3 := hbd p hpo
      have hlt : (e p.1 p.2 - k₀ - 1).toNat < M := by omega
      have heq : k₀ + 1 + ((e p.1 p.2 - k₀ - 1).toNat : ℤ) = e p.1 p.2 := by omega
      refine mem_filter.2 ⟨mem_range.2 hlt, ?_⟩
      show k₀ + 1 + ((e p.1 p.2 - k₀ - 1).toNat : ℤ) ∈ brLevels P e a
      rw [heq]; exact mem_coe.1 hk
    · intro k hk k' hk' hkk
      obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_coe.1 hk)
      obtain ⟨p', hp', rfl⟩ := mem_image.1 (mem_coe.1 hk')
      have h1 := neg_abs_le (e p.1 p.2)
      have h1' := neg_abs_le (e p'.1 p'.2)
      have h3 := hbd p (mem_filter.1 hp).1
      have h3' := hbd p' (mem_filter.1 hp').1
      simp only at hkk
      omega
  have hleaves := sum_leafBalls_mul_le hu (a := a) k₀ M
  have ha0 : 0 ≤ a := by linarith
  calc (#(brLevels P e a) : ℝ) * a
      ≤ (∑ i ∈ range M, (#(leafBalls P e a (k₀ + 1 + (i : ℤ))) : ℝ)) * a := by
        refine mul_le_mul_of_nonneg_right ?_ ha0
        have := hBL.trans (le_trans (Nat.le_add_right _ _) hcount)
        exact_mod_cast this
    _ ≤ #P := hleaves

/-! ### The heavy threshold levels and the list of levels -/

variable (P e) in
/-- The points with threshold level `ℓ`. -/
noncomputable def thrSet (a : ℝ) (ℓ : ℤ) : Finset α := P.filter fun x => thr P e a x = ℓ

variable (P e) in
/-- The heavy threshold levels: those of at least `b` points. -/
noncomputable def heavy (a b : ℝ) : Finset ℤ :=
  (P.image (thr P e a)).filter fun ℓ => b ≤ #(thrSet P e a ℓ)

theorem card_heavy_mul_le (a b : ℝ) : (#(heavy P e a b) : ℝ) * b ≤ #P := by
  have h1 : (#(heavy P e a b) : ℝ) * b ≤ ∑ ℓ ∈ heavy P e a b, (#(thrSet P e a ℓ) : ℝ) := by
    calc (#(heavy P e a b) : ℝ) * b = ∑ _ℓ ∈ heavy P e a b, b := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun ℓ hℓ => (mem_filter.1 hℓ).2
  have h2 : ∑ ℓ ∈ heavy P e a b, (#(thrSet P e a ℓ) : ℝ) ≤
      ∑ ℓ ∈ P.image (thr P e a), (#(thrSet P e a ℓ) : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have h3 : ∑ ℓ ∈ P.image (thr P e a), (#(thrSet P e a ℓ) : ℝ) = #P := by
    rw [card_eq_sum_card_image (thr P e a) P, Nat.cast_sum]
    rfl
  linarith

variable (P e) in
/-- The list of levels of `e`: the branching levels and the heavy threshold levels. -/
noncomputable def levList (a b : ℝ) : Finset ℤ := brLevels P e a ∪ heavy P e a b

theorem card_levList_le (hu : IsUltra P e) {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) :
    (#(levList P e a b) : ℝ) ≤ #P / a + #P / b := by
  have h1 := card_brLevels_mul_le hu ha
  have h2 := card_heavy_mul_le (P := P) (e := e) a b
  have h3 : (#(levList P e a b) : ℝ) ≤ #(brLevels P e a) + #(heavy P e a b) := by
    exact_mod_cast card_union_le _ _
  have ha0 : 0 < a := by linarith
  calc (#(levList P e a b) : ℝ) ≤ #(brLevels P e a) + #(heavy P e a b) := h3
    _ ≤ #P / a + #P / b := add_le_add ((le_div_iff₀ ha0).2 h1) ((le_div_iff₀ hb).2 h2)

/-! ### Where the level of a pair comes from -/

/-- **The level of a retained pair** is a branching level or the threshold level of one of its
points. -/
theorem mem_brLevels_or_thr (hu : IsUltra P e) {a : ℝ} {x y : α} (hx : x ∈ P) (hy : y ∈ P)
    (hxy : x ≠ y) (hr : a < #(uball P e x (e x y))) :
    e x y ∈ brLevels P e a ∨ thr P e a x = e x y ∨ thr P e a y = e x y := by
  by_cases h1 : a < #(uball P e x (e x y - 1))
  · by_cases h2 : a < #(uball P e y (e x y - 1))
    · left
      exact mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_offDiag.2 ⟨hx, hy, hxy⟩, h1, h2⟩, rfl⟩
    · right; right
      refine thr_eq ?_ h2
      rw [uball_eq_of_mem hu hx (mem_uball_level hy)]
      exact hr
  · right; left
    exact thr_eq hr h1

/-- **A pair off the list** has a point whose threshold level is the level of the pair and has
fewer than `b` points. -/
theorem light_of_not_mem_levList (hu : IsUltra P e) {a b : ℝ} {x y : α} (hx : x ∈ P)
    (hy : y ∈ P) (hxy : x ≠ y) (hr : a < #(uball P e x (e x y)))
    (hl : e x y ∉ levList P e a b) :
    (thr P e a x = e x y ∧ (#(thrSet P e a (e x y)) : ℝ) < b) ∨
      (thr P e a y = e x y ∧ (#(thrSet P e a (e x y)) : ℝ) < b) := by
  have hlight : ∀ z ∈ P, thr P e a z = e x y → (#(thrSet P e a (e x y)) : ℝ) < b := by
    intro z hz hzt
    by_contra hb
    exact hl (mem_union_right _ (mem_filter.2 ⟨mem_image.2 ⟨z, hz, hzt⟩, not_lt.1 hb⟩))
  rcases mem_brLevels_or_thr hu hx hy hxy hr with h | h | h
  · exact absurd (mem_union_left _ h) hl
  · exact Or.inl ⟨h, hlight x hx h⟩
  · exact Or.inr ⟨h, hlight y hy h⟩

end BallTree

end ArithmeticRigidity.AssertionB
