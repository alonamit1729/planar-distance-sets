/-
The greedy removal of heavy classes in Section 17.4 of Price's manuscript (Hexagon 2612.03581v1),
in abstract form.

"Maximize (current class mass) · q over all lists of at most b good primes, all single-coordinate
choices, and all classes including outlier symbols. While the maximum exceeds `S^D`, remove a
maximizing class. Stop if at least `nS^{−β}` points have been removed in this step." ... "On any
sublist `J` of the list for `C_i`, each class on `Y` has mass at most `α_i q/q_J` (17.5) by the
maximization, where `q` is the original prime product for `C_i`." (Section 17.4)

`greedy_removal`: classes `{y ∈ W : pred k y}` of a current set `W ⊆ W₀`, indexed by `k ∈ Kd` and
weighted by `w k ≥ 0`. Removing a class of largest weighted size while that exceeds `T ≥ 0`,
either fewer than `N` points are removed in all and every weighted class of the rest is at most
`T`, or the removed classes `Cf k`, `k ∈ R`, are disjoint, each weighted exceeds `T`, together
they have at least `N` points but fewer without the last one, and every class of the rest,
weighted, is at most each removed one, weighted (the maximality behind (17.5)).
-/
import Mathlib

open Finset

namespace ArithmeticRigidity.AssertionB

section Greedy

variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

/-- The removal step by step, by induction on the size of the current set. -/
theorem greedy_aux (W₀ : Finset α) (Kd : Finset κ) (pred : κ → α → Prop)
    [∀ k, DecidablePred (pred k)] (w : κ → ℝ) (hw : ∀ k ∈ Kd, 0 ≤ w k) {T N : ℝ} (hT : 0 ≤ T) :
    ∀ (m : ℕ) (W : Finset α) (R : Finset κ) (Cf : κ → Finset α), #W ≤ m → R ⊆ Kd →
      W = W₀ \ R.biUnion Cf → (∀ k ∈ R, Cf k ⊆ W₀) →
      (∀ k ∈ R, ∀ k' ∈ R, k ≠ k' → Disjoint (Cf k) (Cf k')) →
      (∀ k ∈ R, ∀ y ∈ Cf k, pred k y) → (∀ k ∈ R, T < w k * #(Cf k)) →
      (∀ k ∈ R, ∀ k' ∈ Kd, w k' * #(W.filter (pred k')) ≤ w k * #(Cf k)) →
      (∀ k ∈ R, W.filter (pred k) = ∅) → ∑ k ∈ R, (#(Cf k) : ℝ) < N →
      (∃ Y ⊆ W₀, (#(W₀ \ Y) : ℝ) < N ∧ ∀ k ∈ Kd, w k * #(Y.filter (pred k)) ≤ T) ∨
      ∃ (R : Finset κ) (Cf : κ → Finset α), R ⊆ Kd ∧ (∀ k ∈ R, Cf k ⊆ W₀) ∧
        (∀ k ∈ R, ∀ k' ∈ R, k ≠ k' → Disjoint (Cf k) (Cf k')) ∧
        (∀ k ∈ R, ∀ y ∈ Cf k, pred k y) ∧ (∀ k ∈ R, T < w k * #(Cf k)) ∧
        N ≤ ∑ k ∈ R, (#(Cf k) : ℝ) ∧ (∃ k₀ ∈ R, ∑ k ∈ R.erase k₀, (#(Cf k) : ℝ) < N) ∧
        ∀ k ∈ R, ∀ k' ∈ Kd,
          w k' * #((W₀ \ R.biUnion Cf).filter (pred k')) ≤ w k * #(Cf k) := by
  intro m
  induction m with
  | zero =>
    intro W R Cf hW hRK hWeq hCf hdisj hpred hTC hmax hempty hN
    left
    refine ⟨W, ?_, ?_, ?_⟩
    · rw [hWeq]; exact sdiff_subset
    · have hsub : W₀ \ W ⊆ R.biUnion Cf := by
        intro y hy
        rw [hWeq, mem_sdiff] at hy
        by_contra h
        exact hy.2 (mem_sdiff.2 ⟨hy.1, h⟩)
      calc (#(W₀ \ W) : ℝ) ≤ #(R.biUnion Cf) := by exact_mod_cast card_le_card hsub
        _ ≤ ∑ k ∈ R, (#(Cf k) : ℝ) := by exact_mod_cast card_biUnion_le
        _ < N := hN
    · intro k hk
      have : W = ∅ := card_eq_zero.1 (Nat.le_zero.1 hW)
      simp [this, hT]
  | succ m ih =>
    intro W R Cf hW hRK hWeq hCf hdisj hpred hTC hmax hempty hN
    by_cases hall : ∀ k' ∈ Kd, w k' * #(W.filter (pred k')) ≤ T
    · left
      refine ⟨W, ?_, ?_, hall⟩
      · rw [hWeq]; exact sdiff_subset
      · have hsub : W₀ \ W ⊆ R.biUnion Cf := by
          intro y hy
          rw [hWeq, mem_sdiff] at hy
          by_contra h
          exact hy.2 (mem_sdiff.2 ⟨hy.1, h⟩)
        calc (#(W₀ \ W) : ℝ) ≤ #(R.biUnion Cf) := by exact_mod_cast card_le_card hsub
          _ ≤ ∑ k ∈ R, (#(Cf k) : ℝ) := by exact_mod_cast card_biUnion_le
          _ < N := hN
    push Not at hall
    obtain ⟨k', hk'K, hk'T⟩ := hall
    obtain ⟨ks, hksK, hks⟩ := exists_max_image Kd (fun k => w k * (#(W.filter (pred k)) : ℝ))
      ⟨k', hk'K⟩
    have hksT : T < w ks * #(W.filter (pred ks)) := hk'T.trans_le (hks k' hk'K)
    have hksR : ks ∉ R := by
      intro h
      rw [hempty ks h, card_empty, Nat.cast_zero, mul_zero] at hksT
      linarith
    set Cs := W.filter (pred ks) with hCs
    have hCs0 : 0 < #Cs := by
      rcases Nat.eq_zero_or_pos #Cs with h | h
      · rw [h, Nat.cast_zero, mul_zero] at hksT; linarith
      · exact h
    set R' := insert ks R with hR'
    set Cf' := Function.update Cf ks Cs with hCf'
    have hCf'R : ∀ k ∈ R, Cf' k = Cf k := fun k hk =>
      Function.update_of_ne (fun e : k = ks => hksR (e ▸ hk)) _ _
    have hCf'ks : Cf' ks = Cs := Function.update_self _ _ _
    have hU : R'.biUnion Cf' = Cs ∪ R.biUnion Cf := by
      rw [hR', biUnion_insert, hCf'ks]
      congr 1
      exact biUnion_congr rfl fun k hk => hCf'R k hk
    have hW' : W \ Cs = W₀ \ R'.biUnion Cf' := by
      rw [hU, hWeq]
      ext y
      simp only [mem_sdiff, mem_union, hCs, mem_filter]
      tauto
    have hCsW : Cs ⊆ W := filter_subset _ _
    have hsumR : ∑ k ∈ R', (#(Cf' k) : ℝ) = #Cs + ∑ k ∈ R, (#(Cf k) : ℝ) := by
      rw [hR', sum_insert hksR, hCf'ks]
      congr 1
      exact sum_congr rfl fun k hk => by rw [hCf'R k hk]
    have hRK' : R' ⊆ Kd := insert_subset hksK hRK
    have hCf'W₀ : ∀ k ∈ R', Cf' k ⊆ W₀ := by
      intro k hk
      rcases mem_insert.1 hk with rfl | hk
      · rw [hCf'ks]; exact hCsW.trans (hWeq ▸ sdiff_subset)
      · rw [hCf'R k hk]; exact hCf k hk
    have hdisj' : ∀ k ∈ R', ∀ k'' ∈ R', k ≠ k'' → Disjoint (Cf' k) (Cf' k'') := by
      have hCsU : ∀ k ∈ R, Disjoint Cs (Cf k) := by
        intro k hk
        refine disjoint_left.2 fun y hy hyk => ?_
        have := hCsW hy
        rw [hWeq, mem_sdiff] at this
        exact this.2 (mem_biUnion.2 ⟨k, hk, hyk⟩)
      intro k hk k'' hk'' hne
      by_cases h1 : k = ks
      · have hk''R : k'' ∈ R :=
          (mem_insert.1 hk'').resolve_left fun e => hne (h1.trans e.symm)
        rw [h1, hCf'ks, hCf'R k'' hk''R]; exact hCsU k'' hk''R
      · have hkR : k ∈ R := (mem_insert.1 hk).resolve_left h1
        by_cases h2 : k'' = ks
        · rw [h2, hCf'ks, hCf'R k hkR]; exact (hCsU k hkR).symm
        · have hk''R : k'' ∈ R := (mem_insert.1 hk'').resolve_left h2
          rw [hCf'R k hkR, hCf'R k'' hk''R]; exact hdisj k hkR k'' hk''R hne
    have hpred' : ∀ k ∈ R', ∀ y ∈ Cf' k, pred k y := by
      intro k hk y hy
      rcases mem_insert.1 hk with rfl | hk
      · rw [hCf'ks] at hy; exact (mem_filter.1 hy).2
      · rw [hCf'R k hk] at hy; exact hpred k hk y hy
    have hTC' : ∀ k ∈ R', T < w k * #(Cf' k) := by
      intro k hk
      rcases mem_insert.1 hk with rfl | hk
      · rw [hCf'ks]; exact hksT
      · rw [hCf'R k hk]; exact hTC k hk
    have hmax' : ∀ k ∈ R', ∀ k'' ∈ Kd,
        w k'' * #((W \ Cs).filter (pred k'')) ≤ w k * #(Cf' k) := by
      intro k hk k'' hk''
      have hle : w k'' * #((W \ Cs).filter (pred k'')) ≤ w k'' * #(W.filter (pred k'')) := by
        refine mul_le_mul_of_nonneg_left ?_ (hw k'' hk'')
        exact_mod_cast card_le_card (filter_subset_filter _ sdiff_subset)
      refine hle.trans ?_
      rcases mem_insert.1 hk with rfl | hk
      · rw [hCf'ks]; exact hks k'' hk''
      · rw [hCf'R k hk]; exact hmax k hk k'' hk''
    have hempty' : ∀ k ∈ R', (W \ Cs).filter (pred k) = ∅ := by
      intro k hk
      rcases mem_insert.1 hk with rfl | hk
      · ext y
        simp only [mem_filter, mem_sdiff, hCs, not_and, notMem_empty, iff_false]
        intro ⟨hyW, hy⟩ hp
        exact hy hyW hp
      · refine subset_empty.1 ?_
        rw [← hempty k hk]
        exact filter_subset_filter _ sdiff_subset
    by_cases hstop : N ≤ ∑ k ∈ R', (#(Cf' k) : ℝ)
    · right
      refine ⟨R', Cf', hRK', hCf'W₀, hdisj', hpred', hTC', hstop, ⟨ks, mem_insert_self _ _, ?_⟩, ?_⟩
      · rw [hR', erase_insert hksR]
        calc ∑ k ∈ R, (#(Cf' k) : ℝ) = ∑ k ∈ R, (#(Cf k) : ℝ) :=
              sum_congr rfl fun k hk => by rw [hCf'R k hk]
          _ < N := hN
      · rw [← hW']; exact hmax'
    · push Not at hstop
      refine ih (W \ Cs) R' Cf' ?_ hRK' hW' hCf'W₀ hdisj' hpred' hTC' hmax' hempty' hstop
      have := card_sdiff_add_card_eq_card hCsW
      omega

/-- **The greedy removal of heavy classes** (Section 17.4). -/
theorem greedy_removal (W₀ : Finset α) (Kd : Finset κ) (pred : κ → α → Prop)
    [∀ k, DecidablePred (pred k)] (w : κ → ℝ) (hw : ∀ k ∈ Kd, 0 ≤ w k) {T N : ℝ} (hT : 0 ≤ T)
    (hN : 0 < N) :
    (∃ Y ⊆ W₀, (#(W₀ \ Y) : ℝ) < N ∧ ∀ k ∈ Kd, w k * #(Y.filter (pred k)) ≤ T) ∨
    ∃ (R : Finset κ) (Cf : κ → Finset α), R ⊆ Kd ∧ (∀ k ∈ R, Cf k ⊆ W₀) ∧
      (∀ k ∈ R, ∀ k' ∈ R, k ≠ k' → Disjoint (Cf k) (Cf k')) ∧
      (∀ k ∈ R, ∀ y ∈ Cf k, pred k y) ∧ (∀ k ∈ R, T < w k * #(Cf k)) ∧
      N ≤ ∑ k ∈ R, (#(Cf k) : ℝ) ∧ (∃ k₀ ∈ R, ∑ k ∈ R.erase k₀, (#(Cf k) : ℝ) < N) ∧
      ∀ k ∈ R, ∀ k' ∈ Kd,
        w k' * #((W₀ \ R.biUnion Cf).filter (pred k')) ≤ w k * #(Cf k) := by
  refine greedy_aux W₀ Kd pred w hw hT #W₀ W₀ ∅ (fun _ => ∅) le_rfl (empty_subset _) ?_
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simpa using hN)
  simp

end Greedy

end ArithmeticRigidity.AssertionB
