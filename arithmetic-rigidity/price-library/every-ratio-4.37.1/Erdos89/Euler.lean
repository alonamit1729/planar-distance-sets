module

public import Erdos89.Harmonic

@[expose] public section

/-!
# The reciprocal Euler product up to a finite cutoff

Expand a product over squarefree ideals. Its first logarithmic moment
shows that at least half the total weight lies below a fixed power of
the cutoff. The harmonic estimate then applies.
-/

noncomputable section
open Finset NumberField Erdos89.Sieve
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

theorem weighted_support {α : Type} (w v : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (B : Finset α) :
    ∑ S ∈ B.powerset, (∏ p ∈ S, v p) * (∑ p ∈ S, w p) ≤
      (∏ p ∈ B, (1 + v p)) * (∑ p ∈ B, v p * w p) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert p B hp ih =>
    have hS : ∀ S ∈ B.powerset, p ∉ S := fun S hs hh => hp (mem_powerset.mp hs hh)
    have he : (∑ S ∈ B.powerset, (∏ i ∈ insert p S, v i) * (∑ i ∈ insert p S, w i)) =
        v p*w p*(∏ i ∈ B, (1+v i)) +
        v p*(∑ S ∈ B.powerset, (∏ i ∈ S, v i) * (∑ i ∈ S, w i)) := by
      rw [prod_one_add,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro S hs
      rw [prod_insert (hS S hs),sum_insert (hS S hs)]
      ring
    rw [sum_powerset_insert hp,prod_insert hp,sum_insert hp,he]
    have hB : 0 ≤ ∏ i ∈ B, (1+v i) := prod_nonneg fun i _ => add_nonneg zero_le_one (hv i)
    have hh := mul_nonneg (mul_nonneg (sq_nonneg (v p)) (hw p)) hB
    linarith only [ih,mul_le_mul_of_nonneg_left ih (hv p),hh]

def sf (S : Finset (Place K)) := code (fun _ => 1) S

theorem sf_injective : Function.Injective (@sf K _ _) := code_injective (fun _ => by decide)

theorem sf_weight (S : Finset (Place K)) :
    1 / sizeI (sf S) = ∏ p ∈ S, 1 / primeSize p := by
  simp [sf,sizeI_code,normQ_eq]

theorem sf_log (S : Finset (Place K)) :
    Real.log (sizeI (sf S)) = ∑ p ∈ S, Real.log (primeSize p) := by
  simp [sf,log_sizeI_code,normQ_eq]

theorem sf_moment (B : Finset (Place K)) :
    (∑ S ∈ B.powerset, 1 / sizeI (sf S) * Real.log (sizeI (sf S))) ≤
      (∑ S ∈ B.powerset, 1 / sizeI (sf S)) * (∑ p ∈ B, Real.log (primeSize p) / primeSize p) := by
  simp_rw [sf_weight,sf_log]
  have h := weighted_support (fun p => Real.log (primeSize p)) (fun p => 1 / primeSize p)
    (fun p => Real.log_nonneg (one_lt_primeSize p).le)
    (fun p => (one_div_pos.mpr (primeSize_pos p)).le) B
  simpa only [prod_one_add,one_div,inv_mul_eq_div] using h

theorem sf_light (B : Finset (Place K)) {L : ℝ} (hl : 0 < L)
    (h : ∑ p ∈ B, Real.log (primeSize p) / primeSize p ≤ L) :
    ∏ p ∈ B, (1 + 1 / primeSize p) ≤ 2 * ∑ I ∈ ideals K (Real.exp (2*L)), 1 / sizeI I := by
  let W (S : Finset (Place K)) := 1 / sizeI (sf S)
  have hw (S) : 0 ≤ W S := (one_div_pos.mpr (sizeI_pos _)).le
  let T := B.powerset.filter fun S => sizeI (sf S) ≤ Real.exp (2*L)
  have hT : T.image sf ⊆ ideals K (Real.exp (2*L)) := by
    intro I hi
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hi
    exact mem_ideals.mpr (mem_filter.mp hs).2
  have hshort : ∑ S ∈ T, W S ≤ ∑ I ∈ ideals K (Real.exp (2*L)), 1 / sizeI I := by
    have ha := sum_le_sum_of_subset_of_nonneg (f := fun I => 1 / sizeI I) hT
      (fun I _ _ => (one_div_pos.mpr (sizeI_pos _)).le)
    rw [sum_image sf_injective.injOn] at ha
    exact ha
  have hm := (sf_moment B).trans (mul_le_mul_of_nonneg_left h (sum_nonneg (fun S _ => hw S)))
  have htail : (∑ S ∈ B.powerset, W S) * (2*L) ≤
      (∑ S ∈ T, W S) * (2*L) + (∑ S ∈ B.powerset, W S * Real.log (sizeI (sf S))) := by
    unfold T
    rw [sum_filter,sum_mul,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro S _
    split
    · exact le_add_of_nonneg_right (mul_nonneg (hw S) (Real.log_nonneg (one_le_sizeI _)))
    · rename_i he
      rw [zero_mul,zero_add]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge (fun hlog =>
        he ((Real.log_le_iff_le_exp (sizeI_pos _)).mp hlog))) (hw S)
  rw [prod_one_add]
  simp_rw [← sf_weight]
  apply le_trans _ (mul_le_mul_of_nonneg_left hshort (by norm_num : (0:ℝ) ≤ 2))
  apply (mul_le_mul_iff_left₀ hl).mp
  unfold W at *
  linarith only [htail,hm]

theorem correction {q : ℝ} (hq : 2 ≤ q) :
    1 + 1 / (q-1) ≤ (1 + 1/q) * Real.exp (2*(1/q^2)) := by
  have hq' : 0 < q := by linarith
  have hq'' : 0 < q-1 := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
    (by positivity : 0 ≤ 1 + 1/q))
  field_simp
  nlinarith

theorem euler (K : Type) [Field K] [NumberField K] :
    ∃ D : ℝ, 0 < D ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ B : Finset (Place K),
      (∀ p ∈ B, Real.log (primeSize p) ≤ Y) →
      (∏ p ∈ B, (1 + 1 / (primeSize p - 1))) ≤ D * Y := by
  obtain ⟨C,hC,h⟩ := sum_log_div_primeSize K
  obtain ⟨b,hb,hb'⟩ := harmonic K
  refine ⟨2*b*(1+2*C)*Real.exp (2*b), by positivity,?_⟩
  intro Y hY B hB
  have hy := one_pos.trans_le hY
  have h1 := (sf_light B (mul_pos hC hy) (h Y hy.le B hB)).trans
    (mul_le_mul_of_nonneg_left (hb' (2*(C*Y)) (by positivity)).1 (by norm_num))
  have h2 : (∑ p ∈ B, 1 / primeSize p ^ 2) ≤ b := by
    have hsub : B.image primeNZ ⊆ ideals K (Real.exp Y) := by
      intro I hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact mem_ideals.mpr ((Real.log_le_iff_le_exp (primeSize_pos p)).mp (hB p hp))
    have ha := sum_le_sum_of_subset_of_nonneg (f := fun I => 1 / sizeI I ^ 2) hsub
      (fun I _ _ => by positivity)
    rw [sum_image primeNZ_inj.injOn] at ha
    exact ha.trans (hb' Y hy.le).2
  calc
    _ ≤ ∏ p ∈ B, (1 + 1 / primeSize p) * Real.exp (2 * (1 / primeSize p ^ 2)) := by
      apply prod_le_prod₀ _ (fun p _ => correction (two_le_primeSize p))
      intro p _
      have hp := sub_pos.mpr (one_lt_primeSize p)
      positivity
    _ = (∏ p ∈ B, (1 + 1 / primeSize p)) *
        Real.exp (2 * (∑ p ∈ B, 1 / primeSize p ^ 2)) := by
      rw [prod_mul_distrib,← Real.exp_sum,← mul_sum]
    _ ≤ 2 * (b * (1 + 2 * (C * Y))) * Real.exp (2*b) :=
      mul_le_mul h1 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
    _ ≤ _ := by
      rw [mul_right_comm _ (Real.exp _)]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      nlinarith [mul_le_mul_of_nonneg_left hY hb.le]

theorem half_euler (K : Type) [Field K] [NumberField K] :
    ∃ D : ℝ, 0 < D ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ (B T : Finset (Place K)), Disjoint B T →
      (∀ p ∈ B ∪ T, Real.log (primeSize p) ≤ Y) →
      (∏ p ∈ B, (1 + 1 / (primeSize p - 1))) = (∏ p ∈ T, (1 + 1 / (primeSize p - 1))) →
      ∀ (e : Place K → ℕ), (∀ p, 0 < e p) →
      (∏ p ∈ B, (1 + weight e p)) ≤ D * Real.sqrt Y := by
  obtain ⟨D,hD,h⟩ := euler K
  refine ⟨Real.sqrt D,Real.sqrt_pos.mpr hD,?_⟩
  intro Y hy B T ht hb he e hp
  specialize h Y hy _ hb
  rw [prod_union ht,← he,← sq] at h
  apply le_trans _ ((Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_mul hD.le _))
  rw [Real.sqrt_sq_eq_abs]
  apply le_trans _ (le_abs_self _)
  exact prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (weight_pos hp p).le)
    fun p _ => add_le_add le_rfl (one_div_le_one_div_of_le (sub_pos.mpr (one_lt_primeSize p))
      (sub_le_sub (primeSize_le_normQ p (hp p)) le_rfl))

end Erdos89.Lattice
