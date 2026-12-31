module
public import Application.DomainProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From arithmetic product estimates to the whole-square sieve -/
@[expose] public noncomputable section
open Real Finset IsDedekindDomain FractionalIdeal
open scoped ComplexConjugate nonZeroDivisors
open Classical
namespace PriceEntropy

variable {R ι Y : Type*} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]
  {K : Subfield ℂ} [Algebra R K] [IsFractionRing R K]
  {I : FractionalIdeal R⁰ K} {T : ℝ}

namespace PrimePairs
variable (P : PrimePairs I T ι)

open Module
variable [Module.Free ℤ R] [Fintype ι] [Module.Finite ℚ K] [Fintype Y]
variable {x : Y → ℂ} {z : Y → K} {A B : ℂ} {ρ : (K →ₐ[ℚ] ℂ) → ℝ}

open Filter

/-- The two original segment products, sublist estimates on the matched
boxes, and a purely geometric sparse-pair count before weighting. -/
structure Products (x : Y → ℂ) (z : Y → K) (ρ : (K →ₐ[ℚ] ℂ) → ℝ)
    (A : ℂ) (C : ℝ) : Prop where
  lower : log (log (2*(Fintype.card Y:ℝ))) - 1300*log T ≤ P.mass
  upper : P.mass ≤ log (log (2*(Fintype.card Y:ℝ))) + C
  base : (Fintype.card Y:ℝ)^2 * exp (-P.mass/2) ≤
    C * ∑ s ∈ orderedSegments Y, baseProd (P.orders z s)
  tilt : (∑ s ∈ orderedSegments Y, tiltProd (P.orders z s)) ≤
    C * (Fintype.card Y:ℝ)^2 * exp (-tiltLambda * P.mass)
  matched : ∀ b, ∀ a ∈ orientLabels x b, P.DomainProduct x z ρ A b a C
  small : let n : ℝ := Fintype.card Y
          ((univ.filter fun p => pairCount x false p < n^(1/10:ℝ) ∧
             pairCount x true p < n^(1/10:ℝ) ∧ lineGood x p.val.1 ∧ lineGood x p.val.2).card:ℝ) ≤
            C * n^3 * log (2*n)^(17/100:ℝ)

/-- Arithmetic estimates indexed by slopes only. -/
structure Multipliers (x : Y → ℂ) (ρ : (K →ₐ[ℚ] ℂ) → ℝ) (A : ℂ) (C : ℝ) : Prop where
  plain : ∀ b, P.MultiplierBound x ρ A b (C^2) 1 (fun _ => 1)
  weighted : ∀ b, P.MultiplierBound x ρ A b (C^2) (exp (-3*P.mass/4))
    (fun u => P.labelWt A b (u,0))

omit [Module.Free ℤ R] [Module.Finite ℚ K] in
private theorem good_of_pos (p : ↥(wholePairs x))
    (hp : 0 < pairWeight x (P.segmentWt x z) p) : lineGood x p.val.1 ∧ lineGood x p.val.2 := by
  unfold pairWeight segmentWt cutWeight at hp
  constructor
  · by_contra hn
    rw [ite_eq_right hn, zero_mul] at hp
    exact lt_irrefl _ hp
  · by_contra hn
    rw [ite_eq_right hn, mul_zero] at hp
    exact lt_irrefl _ hp

/-- The comparison bounds are derived using the two orientations, with
one common constant and threshold for all fields, lists and box sizes. -/
theorem products_suffice :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C ≥ C₀, ∀ᶠ T : ℝ in atTop,
      ∀ {R ι Y : Type} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R]
        [Module.Finite ℤ R] [Fintype ι] [Fintype Y] {K : Subfield ℂ}
        [Algebra R K] [IsFractionRing R K] [Module.Finite ℚ K]
        {I : FractionalIdeal R⁰ K} (P : PrimePairs I T ι)
        {x : Y → ℂ} {z : Y → K} {ρ : (K →ₐ[ℚ] ℂ) → ℝ} {A B : ℂ},
      let n : ℝ := Fintype.card Y
      let L := log (2*n)
      Placement I T x z A B → (∀ σ, 0 < ρ σ) →
      (∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ) →
      2 ≤ n → T^(100000000:ℕ) ≤ L^(1/1000:ℝ) →
      ((segmentLengths x).card:ℝ) ≤ n / √L →
      P.Products x z ρ A C → P.Multipliers x ρ A C → HasWholeSieve x (3*C^2) T := by
  obtain ⟨D,hD,hlines⟩ := excluded_lines
  refine ⟨max D (exp 10), hD.trans (le_max_left _ _), ?_⟩
  intro C hC
  obtain ⟨hd,hc'⟩ := max_le_iff.mp hC
  have hc := hD.trans hd
  have hsq : C ≤ C^2 := by nlinarith only [hc]
  have hcc : C^2 ≤ 3*C^2 := by linarith only [sq_nonneg C]
  filter_upwards [eventually_cut_mass hc, eventually_ge_atTop (2:ℝ)] with T hcut hT
  intro R ι Y _ _ _ _ _ _ K _ _ _ I P x z ρ A B n L h hρ hpt hn hs hdist hp hm
  have hL : 1 ≤ L := one_le_log_twice hn
  have hln := hlines x h.inj hn hdist
  have hl0 := zero_le_one.trans hL
  have hm' := hcut (orderedSegments Y) (P.orders z) (lineGood x) n L P.mass
    (by linarith only [hn]) hL hs hp.lower hp.upper hp.base hp.tilt
    (hln.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
      (rpow_nonneg hl0 _)))

  have hN : 0 ≤ n^3 * L := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hl0
  have hf := fun b => (P.local_moment h hρ hpt hT hc (hc'.trans hsq) b (hp.matched b)
    (hm.plain b) (hm.weighted b)).exists_fiber h.inj
      (fun _ => markWeight_nonneg _) (hc.trans hsq) hN (exp_pos _).le (exp_pos _).le
  choose u hu using hf
  refine ⟨P.mass, P.segmentWt x z, P.labelWt A, P.loss x ρ A, u, hp.lower,
    hp.upper.trans (add_le_add_right (hsq.trans hcc) _), fun _ => cutWeight_nonneg _ _ _,
    ?_, fun s => (cutWeight_le_rawWeight _ _ _).trans (rawWeight_le _ _),
    P.segment_product_le h, hu, ?_⟩
  · exact hm'.trans (mul_le_mul_of_nonneg_right (by linarith only [hsq,hc])
      (sum_nonneg fun _ _ => cutWeight_nonneg _ _ _))
  · refine le_trans ?_ (le_trans hp.small (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hsq.trans hcc) (pow_nonneg (Nat.cast_nonneg _) _))
      (rpow_nonneg hl0 _)))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p he
    obtain ⟨hmem, h₁,h₂,h₃⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hmem,h₁,h₂,P.good_of_pos p h₃⟩

/-- Version for each fixed distance coefficient G ≥ 1, including 10. -/
theorem products_suffice_fixed {G : ℝ} (hG : 1 ≤ G) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C ≥ C₀, ∀ᶠ T : ℝ in atTop,
      ∀ {R ι Y : Type} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R]
        [Module.Finite ℤ R] [Fintype ι] [Fintype Y] {K : Subfield ℂ}
        [Algebra R K] [IsFractionRing R K] [Module.Finite ℚ K]
        {I : FractionalIdeal R⁰ K} (P : PrimePairs I T ι)
        {x : Y → ℂ} {z : Y → K} {ρ : (K →ₐ[ℚ] ℂ) → ℝ} {A B : ℂ},
      let n : ℝ := Fintype.card Y
      let L := log (2*n)
      Placement I T x z A B → (∀ σ, 0 < ρ σ) →
      (∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ) →
      2 ≤ n → T^(100000000:ℕ) ≤ L^(1/1000:ℝ) →
      ((segmentLengths x).card:ℝ) ≤ G * n / √L →
      P.Products x z ρ A C → P.Multipliers x ρ A C → HasWholeSieve x (3*C^2) T := by
  obtain ⟨D,hD,hlines⟩ := excluded_lines_fixed hG
  refine ⟨max D (exp 10), hD.trans (le_max_left _ _), ?_⟩
  intro C hC
  obtain ⟨hd,hc'⟩ := max_le_iff.mp hC
  have hc := hD.trans hd
  have hsq : C ≤ C^2 := by nlinarith only [hc]
  have hcc : C^2 ≤ 3*C^2 := by linarith only [sq_nonneg C]
  filter_upwards [eventually_cut_mass hc, eventually_ge_atTop (2:ℝ)] with T hcut hT
  intro R ι Y _ _ _ _ _ _ K _ _ _ I P x z ρ A B n L h hρ hpt hn hs hdist hp hm
  have hL : 1 ≤ L := one_le_log_twice hn
  have hln := hlines x h.inj hn hdist
  have hl0 := zero_le_one.trans hL
  have hm' := hcut (orderedSegments Y) (P.orders z) (lineGood x) n L P.mass
    (by linarith only [hn]) hL hs hp.lower hp.upper hp.base hp.tilt
    (hln.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
      (rpow_nonneg hl0 _)))

  have hN : 0 ≤ n^3 * L := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hl0
  have hf := fun b => (P.local_moment h hρ hpt hT hc (hc'.trans hsq) b (hp.matched b)
    (hm.plain b) (hm.weighted b)).exists_fiber h.inj
      (fun _ => markWeight_nonneg _) (hc.trans hsq) hN (exp_pos _).le (exp_pos _).le
  choose u hu using hf
  refine ⟨P.mass, P.segmentWt x z, P.labelWt A, P.loss x ρ A, u, hp.lower,
    hp.upper.trans (add_le_add_right (hsq.trans hcc) _), fun _ => cutWeight_nonneg _ _ _,
    ?_, fun s => (cutWeight_le_rawWeight _ _ _).trans (rawWeight_le _ _),
    P.segment_product_le h, hu, ?_⟩
  · exact hm'.trans (mul_le_mul_of_nonneg_right (by linarith only [hsq,hc])
      (sum_nonneg fun _ _ => cutWeight_nonneg _ _ _))
  · refine le_trans ?_ (le_trans hp.small (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hsq.trans hcc) (pow_nonneg (Nat.cast_nonneg _) _))
      (rpow_nonneg hl0 _)))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p he
    obtain ⟨hmem, h₁,h₂,h₃⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hmem,h₁,h₂,P.good_of_pos p h₃⟩

end PrimePairs
end PriceEntropy
