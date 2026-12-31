module

public import Reusable.Combinatorics.DyadicGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth of the number of occupied cells on refining a grid

A progression in a doubled difference set supplies many translates
separated at every finer grid step down to the generating vector's scale.
We charge collisions by the displacement of the parent index and a
residue class of the step number.
-/

public section

open Finset
open scoped Pointwise
namespace Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => ι → ℤ

private theorem grid_offset {s : ℤ} (hs : 0 < s) (x p : ℤ) (h : |p| ≤ s) :
    (x+p)/s - x/s ∈ Icc (-1 : ℤ) 1 := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  have h1 : x/s - 1 ≤ (x+p)/s := by
    rw [Int.le_ediv_iff_mul_le hs, sub_mul,one_mul]
    linarith only [Int.ediv_mul_le x hs.ne',hl]
  have h2 : (x+p)/s ≤ x/s + 1 := by
    rw [Int.ediv_le_iff_le_mul hs]
    linarith only [Int.lt_ediv_add_one_mul_self x hs,hr]
  rw [mem_Icc]
  omega

private theorem fine_dist {t x y : ℤ} (ht : 0 < t) (he : x / t = y / t) : |x-y| < t := by
  have hl := Int.ediv_mul_le x ht.ne'
  have hr := Int.lt_ediv_add_one_mul_self x ht
  rw [he] at hl hr
  rw [abs_lt]
  constructor <;> linarith only [hl,hr,Int.ediv_mul_le y ht.ne',Int.lt_ediv_add_one_mul_self y ht]

private theorem card_translate_grid (X Y : Finset V) (p : ℕ → V)
    {m : ℕ} {s t : ℤ} (hs : 0 < s) (ht : 0 < t) (hm : t*m = s)
    (i : ι) (hp : ∀ j < m, ∀ l, |p j l| ≤ s)
    (he : ∀ j < m, ∀ k < m, j % 4 = k % 4 → |p j i - p k i| < t → j = k)
    (hy : ∀ x ∈ X, ∀ j < m, x + p j ∈ Y) :
    m * (X.image (Int.gridIndex s)).card ≤
      (Y.image (Int.gridIndex t)).card * 3^Fintype.card ι * 4 := by
  classical
  let q := Int.gridIndex (ι := ι) s
  let w := Int.gridIndex (ι := ι) t
  choose! f hf hf' using (fun u (hu : u ∈ X.image q) => mem_image.mp hu)
  let C := Fintype.piFinset (fun _ : ι => Icc (-1 : ℤ) 1)
  have hC : C.card = 3^Fintype.card ι := by
    unfold C
    rw [Fintype.card_piFinset]
    simp [Int.card_Icc]
  let a := fun r : ℕ × V => f r.2 + p r.1
  let code := fun r : ℕ × V => ((w (a r),q (a r) - r.2),r.1 % 4)
  have hb : ((range m) ×ˢ (X.image q)).card ≤
      ((Y.image w ×ˢ C) ×ˢ (range 4)).card := by
    apply card_le_card_of_injOn code
    · rintro ⟨j,u⟩ h
      obtain ⟨hj,hu⟩ := mem_product.mp h
      have hj' := mem_range.mp hj
      refine mem_product.mpr ⟨mem_product.mpr
        ⟨mem_image_of_mem w (hy _ (hf u hu) j hj'),Fintype.mem_piFinset.mpr ?_⟩,
        mem_range.mpr (Nat.mod_lt j (by decide))⟩
      intro l
      change (f u l + p j l)/s - u l ∈ Icc (-1 : ℤ) 1
      have he' := grid_offset hs (f u l) (p j l) (hp j hj' l)
      rw [show f u l/s = u l from congrFun (hf' u hu) l] at he'
      exact he'
    · rintro ⟨j,u⟩ hj ⟨k,v⟩ hk hc
      simp only [code,a,Prod.mk.injEq] at hc
      obtain ⟨⟨hw,hq⟩,hr⟩ := hc
      have hq' : q (f u + p j) = q (f v + p k) := by
        funext l
        change (f u l+p j l)/s = (f v l+p k l)/s
        rw [← hm,← Int.ediv_ediv_of_nonneg ht.le,← Int.ediv_ediv_of_nonneg ht.le]
        exact congrArg (fun z : ℤ => z/m) (congrFun hw l)
      rw [hq'] at hq
      have huv := sub_right_injective hq
      subst v
      refine Prod.ext (he j (mem_range.mp (mem_product.mp hj).1) k
        (mem_range.mp (mem_product.mp hk).1) hr ?_) rfl
      have hi : (f u i + p j i)/t = (f u i + p k i)/t := congrFun hw i
      simpa only [add_sub_add_left_eq_sub] using fine_dist ht hi
  rw [card_product,card_product,card_product,card_range,card_range,hC] at hb
  exact hb

private theorem step_bound {M m : ℕ} {a t : ℤ} (hm : 0 < m) (hl : m ≤ M)
    (ha : 0 ≤ a) (hs : t * m ≤ 2 * M * a) : t ≤ 4 * (↑(M/m) : ℤ) * a := by
  have h1 : M < m * (M/m + 1) := (Nat.div_lt_iff_lt_mul hm).mp
    (Nat.lt_succ_self _) |>.trans_eq (Nat.mul_comm _ _)
  have h2 : 1 ≤ M/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa only [one_mul])
  have h3 : M ≤ m * (2 * (M/m)) := h1.le.trans (Nat.mul_le_mul_left m (by omega))
  have h4 : (M : ℤ) ≤ m * (2 * (↑(M/m) : ℤ)) := by exact_mod_cast h3
  apply le_of_mul_le_mul_right _ (show (0 : ℤ) < m by exact_mod_cast hm)
  linarith only [hs,mul_le_mul_of_nonneg_right h4 ha]

private theorem sep_step {n t : ℤ} {j k : ℕ} (hn : 0 ≤ n) (x : ℤ)
    (ht : t ≤ 4*n*|x|) (he : j % 4 = k % 4)
    (hd : |(j : ℤ)*n*x - k*n*x| < t) : j = k := by
  by_contra h
  have hw : (4 : ℤ) ≤ |(j : ℤ)-k| := by rw [le_abs]; omega
  rw [← sub_mul,← sub_mul,abs_mul,abs_mul,abs_of_nonneg hn] at hd
  exact hd.not_ge (ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw hn) (abs_nonneg _)))

/-- Refinement by a factor `m` yields proportional growth in the number
of occupied cells if a doubled difference set contains a progression
of length at least `m` and diameter between half and all of the coarse
grid step. No hypothesis on separation of the parent cells is needed. -/
theorem card_gridIndex_refinement_of_progression (X : Finset V) {K : ℝ}
    (hx : X.Nonempty) (hk : ((X-X).card : ℝ) ≤ K * X.card)
    (v : V) (i : ι) {m M : ℕ} {s t : ℤ} (hm : 0 < m) (hl : m ≤ M)
    (ht : 0 < t) (hc : t * m = s) (hmax : ∀ l, |v l| ≤ |v i|)
    (h1 : (M : ℤ) * |v i| ≤ s) (h2 : s ≤ 2 * M * |v i|)
    (hv : ∀ j : ℤ, 0 ≤ j → j ≤ M → j • v ∈ (2 : ℕ) • (X-X)) :
    (m : ℝ) * (X.image (Int.gridIndex s)).card ≤
      K^6 * (X.image (Int.gridIndex t)).card * 2^Fintype.card ι * 3^Fintype.card ι * 4 := by
  let n : ℤ := (M/m : ℕ)
  have hn : 0 ≤ n := by unfold n; positivity
  have hw := step_bound hm hl (abs_nonneg (v i)) (hc.le.trans h2)
  let p := fun j : ℕ => ((j : ℤ) * n) • v
  have hjn (j : ℕ) (hj : j < m) : (j : ℤ) * n ≤ M := by
    have h := (Nat.mul_le_mul_right (M/m) hj.le).trans (Nat.mul_div_le M m)
    unfold n
    exact_mod_cast h
  have hp (j : ℕ) (hj : j < m) (l : ι) : |p j l| ≤ s := by
    change |((j : ℤ) * n) • v l| ≤ s
    rw [zsmul_eq_mul,Int.cast_id,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (j : ℤ)*n)]
    exact (mul_le_mul (hjn j hj) (hmax l) (abs_nonneg _) (by positivity)).trans h1
  have he (j : ℕ) (_ : j < m) (k : ℕ) (_ : k < m)
      (e : j % 4 = k % 4) (d : |p j i - p k i| < t) : j = k := by
    apply sep_step hn (v i) hw e
    change |((j : ℤ)*n) • v i - ((k : ℤ)*n) • v i| < t at d
    simpa only [zsmul_eq_mul,Int.cast_id] using d
  have hy (x) (hxx : x ∈ X) (j : ℕ) (hj : j < m) :
      x + p j ∈ (3 : ℕ) • X - (2 : ℕ) • X := by
    have h := add_mem_add (hv ((j : ℤ)*n) (by positivity) (hjn j hj)) hxx
    rw [nsmul_sub,sub_add_eq_add_sub,← succ_nsmul,add_comm _ x] at h
    exact h
  have hs : 0 < s := by rw [← hc]; positivity
  have h := card_translate_grid X _ p hs ht hc i hp he hy
  have hr := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hr
  exact hr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (card_gridIndex_nsmul_sub_le X ht hx hk 3 2) (by positivity)) (by positivity))

end Finset
