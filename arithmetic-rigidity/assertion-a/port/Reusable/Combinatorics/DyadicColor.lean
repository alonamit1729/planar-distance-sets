module

public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Data.Rat.Cast.Order

/-!
# Signed progressions from a common family of almost periods

A single cover suffices to record the successive doublings of bounded
remainders. Equal codes yield differences admitting all binary multiples
at a cost linear in the number of digits, measured in repeated sums.
-/

public section
open scoped Pointwise
namespace Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private theorem dyadic_mem {A : Finset G} (h0 : (0 : G) ∈ A)
    (b : ℕ) {x : G}
    (hd : ∀ j < b, (2 ^ j : ℕ) • x ∈ (2 : ℕ) • A)
    (m : ℕ) (hm : m < 2 ^ b) :
    m • x ∈ (2 * b) • A := by
  induction b generalizing x m with
  | zero =>
    rw [pow_zero] at hm
    rw [show m = 0 by omega, zero_smul, Nat.mul_zero, zero_smul,mem_zero]
  | succ b ih =>
    have h2 : ∀ j < b, (2 ^ j : ℕ) • ((2 : ℕ) • x) ∈ (2 : ℕ) • A := by
      intro j hj
      rw [← mul_nsmul, ← pow_succ']
      exact hd (j+1) (Nat.succ_lt_succ hj)
    have hm' : m / 2 < 2 ^ b := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by rwa [← pow_succ])
    have h1 : (m % 2) • x ∈ (2 : ℕ) • A := by
      rcases Nat.mod_two_eq_zero_or_one m with h | h
      · rw [h,zero_smul,two_nsmul]
        simpa only [add_zero] using add_mem_add h0 h0
      · rw [h]
        simpa only [pow_zero] using hd 0 (Nat.succ_pos _)
    have h := add_mem_add h1 (ih h2 _ hm')
    rw [← mul_nsmul,← add_nsmul x,Nat.mod_add_div,← add_nsmul A,
      show 2 + 2 * b = 2 * (b + 1) by omega] at h
    exact h

private theorem sum_mem_repeat {ι : Type*} {A : Finset G} (s : Finset ι)
    {n : ℕ} (f : ι → G) (h : ∀ i, f i ∈ n • A) :
    ∑ i ∈ s, f i ∈ (s.card * n) • A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul, add_nsmul,add_comm (f i)]
    exact add_mem_add ih (h i)

private theorem cover_colors {X A F : Finset G} (hc : X ⊆ F + A)
    (hs : ∀ x ∈ A, (2 : ℕ) • x ∈ X) (hn : ∀ x ∈ A, -x ∈ A)
    (b : ℕ) :
    ∃ c : G → Fin b → G, (∀ x ∈ X, ∀ i, c x i ∈ F) ∧
    ∀ x ∈ X, ∀ y ∈ X, c x = c y →
      ∀ j < b, (2^j : ℕ) • (x - y) ∈ (2 : ℕ) • A := by
  classical
  have ex : ∀ x : G, ∃ u : G, x ∈ X → u ∈ F ∧ x-u ∈ A := by
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp (hc hx)
      exact ⟨u,fun _ => ⟨hu,by simpa only [add_sub_cancel_left] using hv⟩⟩
    · exact ⟨0,fun h => False.elim (hx h)⟩
  choose f hf using ex
  let g := fun x => (2 : ℕ) • (x - f x)
  have hg (x) (hx : x ∈ X) (j : ℕ) : g^[j] x ∈ X := by
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hs _ (hf _ ih).2
  refine ⟨fun x i => f (g^[i.val] x),fun x hx i => (hf _ (hg x hx i.val)).1,?_⟩
  intro x hx y hy h
  have he (j : ℕ) (hj : j < b) : f (g^[j] x) = f (g^[j] y) := congrFun h ⟨j,hj⟩
  have hd (j : ℕ) (hj : j ≤ b) : g^[j] x - g^[j] y = (2^j : ℕ) • (x-y) := by
    induction j with
    | zero => simp [one_nsmul]
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
        pow_succ,mul_nsmul,← ih (by omega)]
      change (2 : ℕ) • (g^[j] x - f (g^[j] x)) - (2 : ℕ) • (g^[j] y - f (g^[j] y)) = _
      rw [he j hj,← nsmul_sub,sub_sub_sub_cancel_right]
  intro j hj
  have ha := (hf _ (hg x hx j)).2
  rw [he j hj] at ha
  have hd' := add_mem_add ha (hn _ (hf _ (hg y hy j)).2)
  rw [← sub_eq_add_neg,sub_sub_sub_cancel_right] at hd'
  rw [two_nsmul,← hd j hj.le]
  exact hd'

private theorem cover_sources (X U : Finset G) {K J : ℝ}
    (hU : U.Nonempty) (hu : U ⊆ X) (hk : ((X-X).card : ℝ) ≤ K * X.card)
    (hj : (X.card : ℝ) ≤ J * U.card) :
    ∃ F : Finset G, (F.card : ℝ) ≤ K^5 * J ∧ (2 : ℕ) • (X-X) ⊆ F + (U-U) := by
  have hp : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hU.mono hu))
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hk) hp
  have ha : (((2 : ℕ) • (X-X) + X).card : ℝ) ≤ K ^ 5 * X.card := by
    rw [nsmul_sub,sub_add_eq_add_sub,← succ_nsmul]
    have hpr := NNRat.cast_mono (K := ℝ)
      (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub (hU.mono hu) X 3 2)
    have hpow (t : ℚ≥0) (n : ℕ) : ((t ^ n : ℚ≥0) : ℝ) = (t : ℝ) ^ n :=
      map_pow (NNRat.castHom ℝ) t n
    simp only [NNRat.cast_natCast, NNRat.cast_mul, hpow, NNRat.cast_div] at hpr
    refine hpr.trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hp.le)
      ((div_le_iff₀ hp).mpr hk) _) hp.le
  have h : (((2 : ℕ) • (X-X) + U).card : ℝ) ≤ K ^ 5 * J * U.card := by
    rw [mul_assoc]
    refine (Nat.cast_le.mpr (card_le_card (add_subset_add_left hu))).trans (ha.trans ?_)
    exact mul_le_mul_of_nonneg_left hj (pow_nonneg hK _)
  obtain ⟨F,_,hF,hcov⟩ := ruzsa_covering_add hU h
  exact ⟨F,hF,hcov⟩

/-- A family of almost periods controls a signed box for all monochromatic
pairs at once. The colors of different pairs need not agree. The number
of possible codes is bounded using the reciprocal density of the almost
periods and the difference constant of the original set. -/
theorem exists_color_signed_sum (X U : Finset G) {K J : ℝ} (r b : ℕ)
    (hU : U.Nonempty) (hu : U ⊆ X) (hk : ((X-X).card : ℝ) ≤ K * X.card)
    (hj : (X.card : ℝ) ≤ J * U.card) (hm : (2*r*b) • (U-U) ⊆ (2 : ℕ) • (X-X)) :
    ∃ c : G → Fin b → G, ((X.image c).card : ℝ) ≤ (K^5 * J)^b ∧
    ∀ (x y : Fin r → G) (n : Fin r → ℤ), (∀ i, x i ∈ X) → (∀ i, y i ∈ X) →
      (∀ i, c (x i) = c (y i)) → (∀ i, |n i| < (2 : ℤ)^b) →
      ∑ i, n i • (x i - y i) ∈ (2 : ℕ) • (X-X) := by
  obtain ⟨F,hF,hcov⟩ := cover_sources X U hU hu hk hj
  have hsub := sub_subset_sub hu hu
  have hs (a) (ha : a ∈ U-U) : (2 : ℕ) • a ∈ (2 : ℕ) • (X-X) := by
    rw [two_nsmul,two_nsmul]
    exact add_mem_add (hsub ha) (hsub ha)
  have hn (a) (ha : a ∈ U-U) : -a ∈ U-U := by
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_sub.mp ha
    rw [neg_sub]
    exact sub_mem_sub hq hp
  obtain ⟨c,hc,hmono⟩ := cover_colors hcov hs hn b
  obtain ⟨z,hz⟩ := hU
  have h0 : (0 : G) ∈ U-U := by simpa only [sub_self] using sub_mem_sub hz hz
  have ht (x) (hx : x ∈ X) : x-z ∈ (2 : ℕ) • (X-X) := by
    rw [two_nsmul]
    simpa only [add_zero] using add_mem_add (sub_mem_sub hx (hu hz)) (hsub h0)
  refine ⟨fun x => c (x-z),?_,?_⟩
  · have he : X.image (fun x => c (x-z)) ⊆ Fintype.piFinset (fun _ : Fin b => F) :=
      image_subset_iff.mpr (fun x hx => Fintype.mem_piFinset.mpr (hc _ (ht x hx)))
    refine (Nat.cast_le.mpr (card_le_card he)).trans ?_
    rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hF b
  intro x y n hx hy he hmag
  have hpos (a d : G) (ha : a ∈ X) (hd : d ∈ X) (heq : c (a-z) = c (d-z))
      (m : ℕ) (hm' : m < 2^b) : m • (a-d) ∈ (2*b) • (U-U) := by
    have hw := hmono _ (ht a ha) _ (ht d hd) heq
    rw [sub_sub_sub_cancel_right] at hw
    exact dyadic_mem h0 b hw m hm'
  have hall (i : Fin r) : n i • (x i - y i) ∈ (2*b) • (U-U) := by
    have ha : (n i).natAbs < (2 : ℕ)^b := by
      apply Int.ofNat_lt.mp
      rw [Int.natCast_natAbs,Int.natCast_pow]
      exact hmag i
    rcases le_or_gt 0 (n i) with hi | hi
    · have hw := hpos _ _ (hx i) (hy i) (he i) _ ha
      rw [← natCast_zsmul _ (n i).natAbs,Int.natAbs_of_nonneg hi] at hw
      exact hw
    · have hw := hpos _ _ (hy i) (hx i) (he i).symm _ ha
      rw [← natCast_zsmul _ (n i).natAbs,Int.natCast_natAbs,abs_of_neg hi,neg_zsmul,zsmul_sub,
        neg_sub,← zsmul_sub] at hw
      exact hw
  have hsum := sum_mem_repeat univ (fun i => n i • (x i - y i)) hall
  rw [card_univ,Fintype.card_fin,← Nat.mul_assoc,Nat.mul_comm r 2] at hsum
  exact hm hsum

end Finset
