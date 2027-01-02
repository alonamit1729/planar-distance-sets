module

public import Erdos89.LargeSieve
public import Erdos89.Euler

@[expose] public section

/-!
# Counting displacements which avoid specified prime powers
-/

noncomputable section
open Finset NumberField Erdos89.Sieve
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

def Clean (e : Place K → ℕ) (B : Finset (Place K)) (v : 𝓞 K) : Prop :=
  ∀ p ∈ B, ¬p.asIdeal ^ e p ∣ Ideal.span {v}

def kept (e : Place K → ℕ) (B : Finset (Place K)) (A T : Finset (𝓞 K)) :=
  (A ×ˢ T).filter fun a => Clean e B (a.1 - a.2)

@[simp] theorem mem_kept {e : Place K → ℕ} {B : Finset (Place K)} {A T : Finset (𝓞 K)}
    {a : 𝓞 K × 𝓞 K} : a ∈ kept e B A T ↔ a.1 ∈ A ∧ a.2 ∈ T ∧ Clean e B (a.1-a.2) := by
  simp [kept,and_assoc]

def signal (e : Place K → ℕ) (p : Place K) (a : 𝓞 K × 𝓞 K) :=
  2 * weight e p * kernel (residue e) p a

theorem signal_val {e : Place K → ℕ} (he : ∀ p, 0 < e p)
    (p : Place K) (a : 𝓞 K × 𝓞 K) :
    signal e p a = if p.asIdeal ^ e p ∣ Ideal.span {a.1-a.2} then 2 else -2 * weight e p := by
  have hh : residue e p a.2 = residue e p a.1 ↔ p.asIdeal ^ e p ∣ Ideal.span {a.1-a.2} := by
    rw [eq_comm,Ideal.dvd_span_singleton]
    exact Ideal.Quotient.eq
  unfold signal kernel center
  rw [hh,card_res]
  split
  · have hp := sub_pos.mpr ((one_lt_primeSize p).trans_le (primeSize_le_normQ p (he p)))
    unfold weight
    field_simp
  · ring

theorem pass_val {e : Place K → ℕ} (he : ∀ p, 0 < e p)
    (B : Finset (Place K)) (a : 𝓞 K × 𝓞 K) :
    Sieve.pass B (signal e) a =
      if Clean e B (a.1-a.2) then ∏ p ∈ B, (1 + weight e p) else 0 := by
  unfold Sieve.pass
  split
  · rename_i h
    apply prod_congr rfl
    intro p hp
    rw [signal_val he,if_neg (h p hp)]
    ring
  · rename_i h
    unfold Clean at h
    push Not at h
    obtain ⟨p,hp,hd⟩ := h
    apply prod_eq_zero hp
    rw [signal_val he,if_pos hd]
    norm_num

theorem count_pass {e : Place K → ℕ} (he : ∀ p, 0 < e p)
    (B : Finset (Place K)) (A T : Finset (𝓞 K)) :
    ∑ a ∈ A ×ˢ T, Sieve.pass B (signal e) a =
      ((kept e B A T).card : ℝ) * ∏ p ∈ B, (1 + weight e p) := by
  simp_rw [pass_val he]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem exp_level {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {L : ℝ}
    (h : 6 * d * L ≤ Real.log n) : Real.exp L ^ 6 ≤ scale d n := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (scale_pos d hn).le hd.ne',
    scale_pow hd,← pow_mul,← Real.exp_nat_mul]
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp]
  push_cast
  linarith

theorem cross_count (K : Type) [Field K] [NumberField K] {C : ℝ} (hc : 0 ≤ C) :
    ∃ D L : ℝ, 1 ≤ D ∧ 1 ≤ L ∧
    ∀ {n : ℕ}, 0 < n → ∀ {Y : ℝ}, 0 ≤ Y → L*Y ≤ Real.log n →
    ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 →
    ∀ (e : Place K → ℕ), (∀ p, 0 < e p) → (∀ p, 2 * weight e p ≤ δ) →
    ∀ B : Finset (Place K), (∀ p ∈ B, Real.log (normQ e p) ≤ Y) →
    ∀ A T : Finset (𝓞 K), Disjoint A T → (A ∪ T).card ≤ n →
    A ∪ T ⊆ box K (C * scale (Module.finrank ℚ K) n) →
    (A.card:ℝ) * T.card / 2 - 3 * (δ * (D * n^2)) ≤
      ((kept e B A T).card : ℝ) * ∏ p ∈ B, (1 + weight e p) := by
  obtain ⟨D,hD,hls⟩ := large_sieve K hc
  obtain ⟨M,-,hm⟩ := mass_bound K
  obtain ⟨k,hk,hk'⟩ := choose_cutoff M
  let d := Module.finrank ℚ K
  have hd : 0 < d := Module.finrank_pos
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨D,6*d*(2*((k:ℝ)+1)),hD,?_,?_⟩
  · nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  intro n hn Y hy hl δ hδ hδ' e he hwe B hB A T hat hn' hsub
  let Z := 2*((k:ℝ)+1)*Y
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hq := Real.one_le_exp_iff.mpr hz
  have hs := exp_level hd hn (show 6*d*Z ≤ Real.log n by unfold Z; linarith)
  have hz' : ∀ p ∈ B, ∀ x, signal e p x = 2 ∨ signal e p x = -2*weight e p := by
    intro p _ x
    rw [signal_val he]
    split <;> simp
  have h1 := (sieve_average (fun p => (weight_pos he p).le) hz' (hm e he B)
    hy (fun p hp => ⟨Real.log_pos ((one_lt_primeSize p).trans_le (primeSize_le_normQ p (he p))),
      hB p hp⟩) hk hk' (show Z ≤ Real.log (Real.exp Z) by rw [Real.log_exp]) (A ×ˢ T)).1
  rw [count_pass he,card_product,Nat.cast_mul] at h1
  apply le_trans _ h1
  apply sub_le_sub le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 3)
  exact (moments_scale (t := weight e) (fun p _ =>
    ⟨mul_nonneg (by norm_num) (weight_pos he p).le,hwe p⟩) hδ hδ'
    (kernel (residue e)) _ _ _).trans
    (mul_le_mul_of_nonneg_left (hls hn hq hs e he B A T hat hn' hsub) hδ)

end Erdos89.Lattice
