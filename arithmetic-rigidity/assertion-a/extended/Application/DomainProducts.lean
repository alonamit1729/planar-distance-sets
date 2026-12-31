module
public import Application.DomainSieve
public import Application.MotionExceptional
public import Application.LocalMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Passing from the unmarked domain sieve to the local moments -/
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

variable {C : ℝ}

/-- Reciprocal sum counting both members of the selected pairs. -/
def subMass (S : Finset ι) : ℝ := 2 * ∑ i ∈ S, (1:ℝ) / P.p i

/-- Residual hypotheses concerning one matched box. The sublist may depend
on the label. The product is on distinct ordered pairs of matched points,
with no occurrence of either motion weight in the requested estimate. -/
def DomainProduct (x : Y → ℂ) (z : Y → K) (ρ : (K →ₐ[ℚ] ℂ) → ℝ)
    (A : ℂ) (b : Bool) (a : ℂ × ℂ) (C : ℝ) : Prop :=
  let k : ℝ := orientCount x b a
  let s := domainSlack (P.volume ρ A b a.1) k
  let q := log (2 * (Fintype.card Y:ℝ)) / log (2*k)
  ∃ S : Finset ι, (∀ i ∈ S, P.unmarked A b a i) ∧
    P.mass - P.subMass S ≤ 10*log (1+s/T^100) + log q + 2*P.markMass A b a.1 + log C ∧
    P.domainSum x z A b a S ≤ C * exp (-3*P.subMass S/4) * k^2

/-- Transfer the product estimate from a matched domain back to the fiber,
in the opposite orientation. -/
theorem opposite_sum_le (h : Placement I T x z A B) (hT : 2 ≤ T) (hc : 1 ≤ C)
    (b : Bool) {a : ℂ × ℂ} (ha : a ∈ orientLabels x b)
    (hd : P.DomainProduct x z ρ A b a C) :
    ∑ p with orientMotion x b p = a, P.labelWt A (!b) (orientMotion x (!b) p) ≤
      C^2 * exp (-3*P.mass/4) * (orientLoss x b a * P.loss x ρ A b a) *
        (orientCount x b a:ℝ)^2 := by
  obtain ⟨S,hs,hν,hp⟩ := hd
  obtain ⟨hk,hk',_⟩ := orient_fiber h.inj ha
  have hl := zero_lt_one.trans_le (one_le_log_twice (n := (Fintype.card Y:ℝ))
    (by exact_mod_cast hk.trans hk'))
  have hl' := zero_lt_one.trans_le (one_le_log_twice (n := (orientCount x b a:ℝ))
    (by exact_mod_cast hk))
  have hq := sublist_cost hT (le_max_right _ _) (P.markMass_nonneg A b a.1)
    (div_pos hl hl') hc hν
  have hu : ∀ p ∈ univ.filter (fun p => orientMotion x b p = a),
      P.labelWt A (!b) (orientMotion x (!b) p) ≤ sieveWeight S (P.orders z p.val.1) := by
    intro p he
    exact P.opposite_le_sieve h p b S (by rw [(mem_filter.mp he).2]; exact hs)
  refine (sum_le_sum hu).trans ((P.domain_sieve h b ha S hs).trans (hp.trans ?_))
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hq (zero_le_one.trans hc)).trans ?_
  unfold loss orientLoss domainSlack
  apply le_of_eq
  ring

/-- A local estimate for each domain, plus the two multiplier sums, implies
the three sums on the original comparison labels. -/
theorem local_moment (h : Placement I T x z A B)
    (hρ : ∀ σ, 0 < ρ σ) (hpt : ∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ)
    (hT : 2 ≤ T) (hc : 1 ≤ C) (hc' : exp 10 ≤ C^2) (b : Bool)
    (hd : ∀ a ∈ orientLabels x b, P.DomainProduct x z ρ A b a C)
    (hp : P.MultiplierBound x ρ A b (C^2) 1 (fun _ => 1))
    (hw : P.MultiplierBound x ρ A b (C^2) (exp (-3*P.mass/4))
      (fun u => P.labelWt A b (u,0))) :
    LocalMoment x b (P.labelWt A b) (P.loss x ρ A b)
      (fun p => P.labelWt A (!b) (orientMotion x (!b) p))
      (C^2) ((Fintype.card Y:ℝ)^3 * log (2*(Fintype.card Y:ℝ)))
      (exp (-3*P.mass/4)) (exp (-(T^4))) := by
  refine ⟨fun _ => domain_error_nonneg _ _ _, ?_, ?_, ?_⟩
  · simpa only [mul_one] using P.exceptional_moment h hρ hpt hT hc' b (fun _ => 1)
      (fun _ => zero_le_one) hp
  · exact P.exceptional_moment h hρ hpt hT hc' b (fun u => P.labelWt A b (u,0))
      (fun _ => markWeight_nonneg _) hw
  intro a ha
  refine (P.opposite_sum_le h hT hc b ha (hd a ha)).trans ?_
  have he : 0 ≤ P.loss x ρ A b a := domain_error_nonneg _ _ _
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (mul_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le)
      (mul_nonneg (orientLoss_nonneg x b a) he))

end PrimePairs
end PriceEntropy
