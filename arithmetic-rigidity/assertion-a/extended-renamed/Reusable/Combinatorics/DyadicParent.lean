module

public import Reusable.Combinatorics.DyadicGrowth
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Selecting a common dyadic scale and counting points with multiplicities
-/

public section
open Finset
open scoped Pointwise
namespace Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => ι → ℤ

/-- A single dyadic starting scale works for every refinement by a
power of two no larger than the length of a given progression. -/
theorem exists_gridIndex_parent (X : Finset V) {K : ℝ}
    (hx : X.Nonempty) (hk : ((X-X).card : ℝ) ≤ K * X.card)
    (v : V) (hv : v ≠ 0) {M : ℕ} (hM : 1 < M)
    (hline : ∀ n : ℤ, |n| ≤ (M : ℤ) → n • v ∈ (2 : ℕ) • (X-X)) :
    ∃ D : ℕ, ∀ k : ℕ, 2^k ≤ M → k ≤ D ∧
      (2:ℝ)^k * (X.image (Int.gridIndex (2^D))).card ≤
        K^6 * (X.image (Int.gridIndex (2^(D-k)))).card *
          2^Fintype.card ι * 3^Fintype.card ι * 4 := by
  have hne : ∃ l, v l ≠ 0 := by
    by_contra! he
    exact hv (funext he)
  obtain ⟨j,hj⟩ := hne
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun l => |v l|) ⟨j,mem_univ _⟩
  have hpos := (abs_pos.mpr hj).trans_le (hi j (mem_univ _))
  let R := M * (v i).natAbs
  have ha : 1 ≤ (v i).natAbs := Int.natAbs_pos.mpr (abs_pos.mp hpos)
  have hr : M ≤ R := Nat.le_mul_of_pos_right _ ha
  have hh := hM.trans_le hr
  let D := Nat.clog 2 R
  have hlo : R ≤ 2^D := Nat.le_pow_clog (by decide) R
  have hup : 2^D ≤ 2 * R := by
    have h1 : 0 < D := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simpa)
    have h := Nat.pow_pred_clog_lt_self 2 hh
    change 2^(D-1) < R at h
    calc
      _ = 2 * 2^(D-1) := by rw [← pow_succ',Nat.sub_add_cancel h1]
      _ ≤ _ := Nat.mul_le_mul_left _ h.le
  have hR : (R : ℤ) = M * |v i| := by unfold R; rw [Nat.cast_mul, Int.natCast_natAbs]
  refine ⟨D,fun k hk' => ?_⟩
  have hkd := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hk'.trans (hr.trans hlo))
  refine ⟨hkd,?_⟩
  have h := card_gridIndex_refinement_of_progression X hx hk v i (s := 2^D)
    (t := 2^(D-k)) (by positivity : 0 < 2^k) hk' (by positivity)
    (by rw [Nat.cast_pow,Nat.cast_ofNat,← pow_add,Nat.sub_add_cancel hkd])
    (fun l => hi l (mem_univ _))
    (by rw [← hR]; exact_mod_cast hlo)
    (by rw [mul_assoc,← hR]; exact_mod_cast hup)
    (fun n hn hm => hline n (by rwa [abs_of_nonneg hn]))
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

/-- A bound on the multiplicity of each point of a small-difference
image propagates to every integral grid. -/
theorem card_gridFiber_mul_le {α : Type*} (E : Finset α) (z : α → V)
    {K W : ℝ} {s : ℤ} (hs : 0 < s) (hx : E.Nonempty) (hw : 0 ≤ W)
    (u : V) :
    let X := E.image z
    ((X-X).card : ℝ) ≤ K * X.card →
    (∀ v ∈ X, ((E.filter fun x => z x = v).card : ℝ) * X.card ≤ W) →
    ((E.filter fun x => Int.gridIndex s (z x) = u).card : ℝ) *
      (X.image (Int.gridIndex s)).card ≤ W * K^2 * 2^Fintype.card ι := by
  intro X hk hm
  let A := E.filter fun x => Int.gridIndex s (z x) = u
  let B := A.image z
  have hb : B ⊆ X := image_mono z (filter_subset _ _)
  have hf : ∀ v ∈ B, Int.gridIndex s v = u := by
    intro v hv
    obtain ⟨x,h,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp h).2
  have hB := card_mul_card_image_gridIndex_le_of_constant X B hs (hx.image z) hk hb hf
  let q := (X.image (Int.gridIndex s)).card
  have hA : (A.card : ℝ) * X.card ≤ B.card * W := by
    have hmap : Set.MapsTo z (A : Set α) (B : Set V) := fun _ h => mem_image_of_mem _ h
    rw [card_eq_sum_card_fiberwise hmap,Nat.cast_sum,sum_mul]
    refine (sum_le_sum (g := fun _ => W) (fun v hv => ?_)).trans_eq (by rw [sum_const,nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ (show A ⊆ E from filter_subset _ _)))) (Nat.cast_nonneg X.card)).trans
      (hm v (hb hv))
  have hp : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hx.image z))
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    _ = A.card * (X.card : ℝ) * q := by change (A.card : ℝ)*q*X.card = _; ring
    _ ≤ B.card * W * q := mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
    _ = W * ((B.card : ℝ)*q) := by ring
    _ ≤ W * (K^2 * X.card * 2^Fintype.card ι) := mul_le_mul_of_nonneg_left hB hw
    _ = _ := by ring

/-- Remove all fibers below a threshold, paying at most the threshold
times the number of distinct labels. The remaining fibers are intact. -/
theorem exists_subset_large_fibers {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset α) (f : α → β) {τ : ℝ} (ht : 0 ≤ τ) :
    ∃ A ⊆ E, ((E \ A).card : ℝ) ≤ (E.image f).card * τ ∧
      ∀ x ∈ A, τ ≤ ((A.filter fun y => f y = f x).card : ℝ) := by
  classical
  let F u := E.filter fun x => f x = u
  let A := E.filter fun x => τ ≤ ((F (f x)).card : ℝ)
  refine ⟨A,filter_subset _ _,?_,?_⟩
  · have hm : Set.MapsTo f (↑(E \ A) : Set α) (↑(E.image f) : Set β) :=
      fun _ h => mem_image_of_mem _ (mem_sdiff.mp h).1
    rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
    refine (sum_le_sum (g := fun _ => τ) (fun u _ => ?_)).trans_eq (by rw [sum_const,nsmul_eq_mul])
    by_cases h : τ ≤ ((F u).card : ℝ)
    · have he : ((E \ A).filter fun x => f x = u) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨hx',hu⟩ := mem_filter.mp hx
        obtain ⟨hy,hz⟩ := mem_sdiff.mp hx'
        exact hz (mem_filter.mpr ⟨hy,by rwa [hu]⟩)
      rw [he,card_empty,Nat.cast_zero]
      exact ht
    exact (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter (fun x => f x = u) sdiff_subset))).trans (le_of_not_ge h)
  intro x hx
  have ha := (mem_filter.mp hx).2
  refine ha.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro y hy
  obtain ⟨hy',he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy',by rw [he]; exact ha⟩,he⟩

end Finset
