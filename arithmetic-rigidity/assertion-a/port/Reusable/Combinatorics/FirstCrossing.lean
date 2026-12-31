module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A first crossing for label populations

Consider a sequence of finite partitions that starts with one class and
eventually separates the points. If each class meets only a bounded number
of classes at the next step, the first level with many small classes
still contains many points in moderately large classes.
-/

public section
namespace Finset

variable {α β K : Type*} [DecidableEq β] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem card_le_light_add_twice_heavy (P : Finset α) (f g : α → β)
    {w v b : K} (hn : 0 < (P.card : K)) (hw : 0 ≤ w) (hv : 2*b*w ≤ v)
    (hc : ∀ i ∈ P.image f, (((P.filter fun x => f x = i).image g).card : K) ≤ b) :
    let m (k : α → β) i := ((P.filter fun x => k x = i).card : K) / P.card
    (P.card : K) ≤ ((P.filter fun x => m f (f x) < v).card : K) +
      2 * ((P.filter fun x => w ≤ m g (g x)).card : K) := by
  intro m
  let A := P.filter fun x => m f (f x) < v
  let S := P.filter fun x => w ≤ m g (g x)
  have ha : Set.MapsTo f (A : Set α) (P.image f) :=
    fun _ h => mem_image_of_mem _ (mem_filter.mp h).1
  have hs : Set.MapsTo f (S : Set α) (P.image f) :=
    fun _ h => mem_image_of_mem _ (mem_filter.mp h).1
  rw [card_eq_sum_card_fiberwise ha, card_eq_sum_card_fiberwise hs, card_eq_sum_card_image f P,
    Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  let F := P.filter fun x => f x = i
  rcases lt_or_ge (m f i) v with h|h
  · refine le_add_of_le_of_nonneg (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
    intro x hx
    obtain ⟨hp,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp, he.symm ▸ h⟩,he⟩
  let D := F.filter fun x => ¬ w ≤ m g (g x)
  have hd : (D.card : K) ≤ b * (w * P.card) := by
    have hm : Set.MapsTo g (D : Set α) (F.image g) :=
      fun _ hx => mem_image_of_mem _ (mem_filter.mp hx).1
    rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
    refine (sum_le_sum (g := fun _ => w * P.card) fun k _ => ?_).trans ?_
    · rcases (D.filter fun x => g x = k).eq_empty_or_nonempty with he|⟨x,hx⟩
      · rw [he,card_empty,Nat.cast_zero]
        positivity
      obtain ⟨hx',rfl⟩ := mem_filter.mp hx
      have hl := (div_lt_iff₀ hn).mp (lt_of_not_ge (mem_filter.mp hx').2)
      exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
        (show D ⊆ P from (filter_subset _ _).trans (filter_subset _ _))))).trans hl.le
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hc i hi) (mul_nonneg hw hn.le)
  have hF : 2 * (D.card : K) ≤ F.card := by
    have hh : v * (P.card : K) ≤ F.card := (le_div_iff₀ hn).mp h
    linarith only [hd,hh,mul_le_mul_of_nonneg_right hv hn.le]
  have he : S.filter (fun x => f x = i) = F.filter (fun x => w ≤ m g (g x)) := by
    ext
    simp only [S,F,mem_filter,and_right_comm]
  have he' : ((S.filter fun x => f x = i).card : K) + D.card = F.card := by
    rw [he, ← Nat.cast_add]
    exact congrArg Nat.cast (card_filter_add_card_filter_not (s := F) (fun x => w ≤ m g (g x)))
  refine le_add_of_nonneg_of_le (Nat.cast_nonneg _) ?_
  change (F.card : K) ≤ 2 * ((S.filter fun x => f x = i).card : K)
  linarith only [he',hF]

/-- For a cutoff `v` between the singleton fraction and one, take the
first level with at least half the points in classes of mass below `v`.
At least a quarter of the points there lie in classes of mass at least
`w`, provided `2*b*w ≤ v` for the bound `b` on the number of child labels.
No nesting hypothesis beyond this local bound is required. -/
theorem exists_first_crossing (P : Finset α) (f : ℕ → α → β) {h : ℕ}
    {v w b : K} (hn : 0 < (P.card : K)) (hv : 1 / (P.card : K) < v) (hv' : v ≤ 1)
    (hw : 0 ≤ w) (hb : 2*b*w ≤ v)
    (h₀ : ∀ x ∈ P, ∀ y ∈ P, f 0 x = f 0 y)
    (hh : Set.InjOn (f h) (P : Set α))
    (hc : ∀ j < h, ∀ i ∈ P.image (f j),
      (((P.filter fun x => f j x = i).image (f (j+1))).card : K) ≤ b) :
    let μ (j : ℕ) i := ((P.filter fun x => f j x = i).card : K) / P.card
    let A (j : ℕ) := P.filter fun x => μ j (f j x) < v
    ∃ J ≤ h, (∀ j < J, 2 * ((A j).card : K) < P.card) ∧
      (P.card : K) ≤ 2 * ((A J).card : K) ∧
      (P.card : K) ≤ 4 * ((P.filter fun x => w ≤ μ J (f J x)).card : K) := by
  intro μ A
  let p (j : ℕ) := (P.card : K) ≤ 2 * ((A j).card : K)
  have hstart : ¬p 0 := by
    have ha : A 0 = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      obtain ⟨hp,he⟩ := mem_filter.mp hx
      have heq : (P.filter fun y => f 0 y = f 0 x) = P :=
        filter_eq_self.mpr fun y hy => h₀ y hy x hp
      unfold μ at he
      rw [heq,div_self hn.ne'] at he
      exact not_lt.mpr hv' he
    simp only [p,ha,card_empty,Nat.cast_zero,mul_zero,not_le]
    exact hn
  have hend : p h := by
    have ha : A h = P := by
      refine filter_eq_self.mpr fun x _ => ?_
      have hc' : (P.filter fun y => f h y = f h x).card ≤ 1 := by
        refine card_le_one.mpr fun y hy z hz => ?_
        exact hh (mem_filter.mp hy).1 (mem_filter.mp hz).1
          ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
      refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hn.le) hv
      exact_mod_cast hc'
    unfold p
    rw [ha]
    linarith only [hn]
  have hex : ∃ j, p j := ⟨h,hend⟩
  have hj := Nat.find_spec hex
  have hh' := Nat.find_min' hex hend
  refine ⟨Nat.find hex, hh', fun j hj => lt_of_not_ge (Nat.find_min hex hj), hj, ?_⟩
  obtain ⟨j,he⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by
    intro he
    rw [he] at hj
    exact hstart hj)
  rw [he] at hh' ⊢
  have hprev := lt_of_not_ge (Nat.find_min hex (show j < Nat.find hex by rw [he]; exact j.lt_succ_self))
  have hstep := card_le_light_add_twice_heavy P (f j) (f (j+1)) hn hw hb
    (hc j (Nat.lt_of_succ_le hh'))
  change 2 * ((A j).card : K) < P.card at hprev
  change (P.card : K) ≤ ((A j).card : K) +
    2 * ((P.filter fun x => w ≤ μ (j+1) (f (j+1) x)).card : K) at hstep
  linarith only [hstep,hprev]

end Finset
