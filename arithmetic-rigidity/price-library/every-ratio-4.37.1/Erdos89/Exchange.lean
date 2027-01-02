module

public import Erdos89.CrossCount

@[expose] public section

/-!
# Sieving one side of every exchanged pair of prime ideals

The involution will be induced by complex conjugation. Small primes are
tested to a fixed higher power, so all test weights can be made small.
-/

noncomputable section
open Finset NumberField Erdos89.Sieve
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

structure Exchange (K : Type) [Field K] [NumberField K] where
  act : Place K → Place K
  inv : Function.Involutive act
  size : ∀ p, primeSize (act p) = primeSize p

namespace Exchange

variable (τ : Exchange K)

def side (Y : ℝ) := (places K (Real.exp Y)).filter (fun p => WellOrderingRel p (τ.act p))

theorem mem_side {Y : ℝ} {p : Place K} :
    p ∈ τ.side Y ↔ Real.log (primeSize p) ≤ Y ∧ WellOrderingRel p (τ.act p) := by
  rw [side,mem_filter,mem_places,Real.log_le_iff_le_exp (primeSize_pos _)]

theorem cases {Y : ℝ} {p : Place K} (h : Real.log (primeSize p) ≤ Y) :
    p ∈ τ.side Y ∨ τ.act p = p ∨ τ.act p ∈ τ.side Y := by
  rcases trichotomous_of WellOrderingRel p (τ.act p) with h₁|h₁|h₁
  · exact .inl ((τ.mem_side).mpr ⟨h,h₁⟩)
  · exact .inr (.inl h₁.symm)
  · exact .inr (.inr ((τ.mem_side).mpr ⟨by rwa [τ.size],by rwa [τ.inv p]⟩))

theorem disjoint (Y : ℝ) : Disjoint (τ.side Y) ((τ.side Y).image τ.act) := by
  apply disjoint_left.mpr
  intro p hp hp'
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp'
  have hh := (τ.mem_side.mp hp).2
  rw [τ.inv q] at hh
  exact asymm hh (τ.mem_side.mp hq).2

theorem product :
    ∃ D : ℝ, 0 < D ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ (e : Place K → ℕ), (∀ p, 0 < e p) →
      (∏ p ∈ τ.side Y, (1 + weight e p)) ≤ D * Real.sqrt Y := by
  obtain ⟨D,hD,h⟩ := half_euler K
  refine ⟨D,hD,?_⟩
  intro Y hy
  apply h _ hy _ _ (τ.disjoint Y)
  · intro p hp
    rcases mem_union.mp hp with hp|hp
    · exact (τ.mem_side.mp hp).1
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      rw [τ.size]
      exact (τ.mem_side.mp hq).1
  · rw [prod_image τ.inv.injective.injOn]
    simp only [τ.size]

end Exchange

def powers (E : ℕ) (p : Place K) : ℕ := if primeSize p ≤ 2^E then E else 1

theorem powers_pos {E : ℕ} (he : 0 < E) (p : Place K) : 0 < powers E p := by
  unfold powers
  split <;> omega

theorem powers_ge (E : ℕ) (p : Place K) : (2:ℝ)^E ≤ normQ (powers E) p := by
  rw [normQ_eq,powers]
  split
  · exact pow_le_pow_left₀ (by norm_num) (two_le_primeSize p) E
  · rw [pow_one]
    exact le_of_not_ge (by assumption)

theorem powers_le (E : ℕ) (p : Place K) {Y : ℝ}
    (hy : E * Real.log ((2:ℝ)^E) ≤ Y) (h : Real.log (primeSize p) ≤ Y) :
    Real.log (normQ (powers E) p) ≤ Y := by
  rw [normQ_eq,powers]
  split
  · rename_i hp
    rw [Real.log_pow]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (primeSize_pos p) hp)
      (Nat.cast_nonneg _)).trans hy
  · rwa [pow_one]

theorem small_weights (K : Type) [Field K] [NumberField K] {δ : ℝ} (hd : 0 < δ) :
    ∃ E : ℕ, 0 < E ∧ ∀ p : Place K, 2 * weight (powers E) p ≤ δ := by
  obtain ⟨E,hE⟩ := pow_unbounded_of_one_lt (1+2/δ) (show (1:ℝ)<2 by norm_num)
  have hp : 0 < 2/δ := by positivity
  refine ⟨E, Nat.pos_of_ne_zero ?_,?_⟩
  · intro h
    rw [h,pow_zero] at hE
    linarith
  intro p
  have hh : 2/δ ≤ normQ (powers E) p - 1 := by linarith [powers_ge E p]
  rw [weight,← mul_div_assoc,mul_one,div_le_iff₀ (hp.trans_le hh),mul_comm]
  exact (div_le_iff₀ hd).mp hh

open Filter

def height (L : ℝ) (n : ℕ) : ℝ := Real.log n / L

theorem height_top {L : ℝ} (hL : 0 < L) : Tendsto (height L) atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hL

theorem survivors (τ : Exchange K) {C α : ℝ} (hc : 0 ≤ C) (ha : 0 < α) :
    ∃ (E : ℕ) (L c : ℝ), 0 < E ∧ 1 ≤ L ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ A T : Finset (𝓞 K), Disjoint A T → (A ∪ T).card ≤ n →
    A ∪ T ⊆ box K (C * scale (Module.finrank ℚ K) n) →
    α * n^2 ≤ (A.card:ℝ) * T.card →
    c * n^2 ≤ ((kept (powers E) (τ.side (height L n)) A T).card:ℝ) * Real.sqrt (Real.log n) := by
  obtain ⟨D,L,hD,hL,h⟩ := cross_count K hc
  obtain ⟨b,hb,hb'⟩ := τ.product
  have hd := one_pos.trans_le hD
  have hl := one_pos.trans_le hL
  let δ := min 1 (α/(12*D))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ' : δ ≤ 1 := min_le_left ..
  have hδ'' : δ * (12*D) ≤ α := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  obtain ⟨E,hE,hwe⟩ := small_weights K hδ
  refine ⟨E,L,α/4/b,hE,hL,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ), (height_top hl).eventually_ge_atTop 1,
    (height_top hl).eventually_ge_atTop (E * Real.log ((2:ℝ)^E))]
    with n hn hy hy' A T hat hn' hsub hsize
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hle : L * height L n ≤ Real.log n := (mul_div_cancel₀ _ hl.ne').le
  have hcalc := h hn (one_pos.le.trans hy) hle hδ.le hδ' _ (powers_pos hE) hwe
    (τ.side _) (fun p hp => powers_le E p hy' (τ.mem_side.mp hp).1) A T hat hn' hsub
  have hprod := (hb' _ hy _ (powers_pos hE)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_self hlog hL)) hb.le)
  rw [div_mul_eq_mul_div,div_le_iff₀ hb,mul_assoc,mul_comm _ b]
  apply le_trans _ (hcalc.trans (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)))
  linarith only [hsize,mul_le_mul_of_nonneg_right hδ'' (sq_nonneg (n:ℝ))]

end Erdos89.Lattice
