module

public import Reusable.Combinatorics.TranslateFiber
public import Reusable.Combinatorics.TranslateApproximation
public import Reusable.Analysis.EmpiricalApproximation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite additive almost-period lemma

Use a common empirical sample to approximate translates of a convolution.
The small support hypothesis is used only in producing good samples.
Their differences admit a linear error bound for a sum of any prescribed
number of terms. This is a Croot–Sisask type argument with counting measure.
-/

public section
open scoped Pointwise
open Real
namespace Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private theorem many_sums_of_approx (X : Finset G) (hx : X.Nonempty) {s : ℕ}
    {ε : ℝ} (m : ℕ) (he : 4 * m * ε < 1) (A : Finset (Fin s → X))
    (hA : Fintype.card (Fin s → X) ≤ 2 * A.card)
    (ha : ∀ a ∈ A, ∀ b : G, (∑ x ∈ X,
        |((∑ u : X, if x + b - (u : G) ∈ X-X then (1 : ℝ) else 0) / (X.card : ℝ)) -
          ((∑ i, if x + b - (a i : G) ∈ X-X then (1 : ℝ) else 0) / (s : ℝ))|) ≤
            2 * ε * X.card) :
    ∃ U : Finset G, U.Nonempty ∧ U ⊆ X ∧ X.card^s * X.card ≤ 2 * (X-X).card^s * U.card ∧
      m • (U-U) ⊆ (2 : ℕ) • (X-X) := by
  let _ : Nonempty X := hx.coe_sort
  have hpos := Fintype.card_pos (α := Fin s → X)
  obtain ⟨v,U,hU,hu,hc,hv⟩ := exists_large_shift_fiber X A hx
    (card_pos.mp (Nat.pos_of_mul_pos_left (hpos.trans_le hA)))
  refine ⟨U,hU,hu,?_,?_⟩
  · rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hA
    calc
      _ ≤ 2 * A.card * X.card := Nat.mul_le_mul_right _ hA
      _ = 2 * (A.card * X.card) := Nat.mul_assoc _ _ _
      _ ≤ 2 * ((X-X).card^s * U.card) := Nat.mul_le_mul_left _ hc
      _ = _ := (Nat.mul_assoc _ _ _).symm
  let g := fun t => (∑ u : X, if t - (u : G) ∈ X-X then (1 : ℝ) else 0) / (X.card : ℝ)
  let h := fun t => (∑ i, if t - v i ∈ X-X then (1 : ℝ) else 0) / (s : ℝ)
  have hX : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hx)
  have hg (x) (hh : x ∈ X) : g x = 1 := by
    have hf (u : X) : x - (u:G) ∈ X-X := sub_mem_sub hh u.property
    simp [g,hf,hX.ne']
  have hs (t) (ht : t ∉ X + (X-X)) : g t = 0 := by
    have hf (u : X) : t - (u:G) ∉ X-X :=
      fun h' => ht (mem_add.mpr ⟨_,u.property,_,h',by abel⟩)
    simp [g,hf]
  have hb (u) (h' : u ∈ U) (b : G) :
      ∑ x ∈ X, |g (x+b+u) - h (x+b)| ≤ 2 * ε * X.card := by
    obtain ⟨a,ha',heq⟩ := hv u h'
    have hrewrite (x : G) (i : Fin s) : x + b + u - (a i : G) = x + b - v i := by
      rw [heq]; abel
    simpa only [g,h,hrewrite,← add_assoc] using ha a ha' (b+u)
  have hm : 2 * m * (2 * ε * X.card) < (X.card : ℝ) := by
    linarith only [mul_lt_mul_of_pos_right he hX]
  have H := nsmul_sub_subset_of_translate_approx X U _ g h hg hs hb m hm
  rw [two_nsmul]
  refine H.trans fun w hw => ?_
  obtain ⟨z,hz,x,hx',rfl⟩ := mem_sub.mp hw
  obtain ⟨y,hy,t,ht,rfl⟩ := mem_add.mp hz
  exact mem_add.mpr ⟨_,sub_mem_sub hy hx',_,ht,by abel⟩

/-- Finite almost periods from a sample of size s. It suffices to control
the support of the convolution on X + (X − X). The size bound counts
all input tuples with multiplicity. -/
theorem exists_many_sums_subset (X : Finset G) (hx : X.Nonempty)
    (m s : ℕ) (hs : 0 < s) {ε K : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hm : 4 * m * ε < 1)
    (hk : ((X-X).card : ℝ) ≤ K * X.card)
    (hsize : 4 * exp (-((s : ℝ) * ε^2 / 8)) * (X + (X-X)).card ≤ ε * X.card) :
    ∃ U : Finset G, U.Nonempty ∧ U ⊆ X ∧ (X.card : ℝ) ≤ 2 * K^s * U.card ∧
      m • (U-U) ⊆ (2 : ℕ) • (X-X) := by
  obtain ⟨A,hA,ha⟩ := exists_many_empirical_approximations X (X-X) hx hs he he' hsize
  obtain ⟨U,hU,hu,hc,hv⟩ := many_sums_of_approx X hx m hm A hA ha
  refine ⟨U,hU,hu,?_,hv⟩
  have hX : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hx)
  apply le_of_mul_le_mul_left _ (pow_pos hX s)
  calc
    _ ≤ 2 * ((X-X).card : ℝ)^s * U.card := by exact_mod_cast hc
    _ ≤ 2 * (K * X.card)^s * U.card := by
      gcongr
    _ = _ := by rw [mul_pow]; ring

end Finset
