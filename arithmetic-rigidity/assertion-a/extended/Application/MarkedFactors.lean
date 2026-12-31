module

public import Application.MotionVolume

/-!
# Marked factors on the prime support of a denominator in Price §28

The test list contributes both primes of each pair. At a realized label,
opposite signed orders allow only one side to occur in the denominator.
Extra primes contribute a factor of one and reciprocal cost zero.
-/

@[expose] public noncomputable section
open Real Finset IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors
namespace PriceEntropy.PrimePairs

variable {R ι κ Y : Type*} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]
  {K : Subfield ℂ} [Algebra R K] [IsFractionRing R K]
  {I : FractionalIdeal R⁰ K} {T : ℝ} (P : PrimePairs I T ι)

/-- Both sides of each test pair, supplemented by a further list of primes. -/
def pairPrime (v : κ → HeightOneSpectrum R) : (ι × Bool) ⊕ κ → HeightOneSpectrum R :=
  Sum.elim (fun (i, c) => P.side c i) v

/-- Reciprocal weight of a tested prime, zero away from the tests. -/
def pairCost : (ι × Bool) ⊕ κ → ℝ :=
  Sum.elim (fun (i, _) => (1:ℝ) / P.p i) (fun _ => 0)

/-- Prime factor applied once on the support, regardless of the exponent. -/
def pairFactor (α : ℝ) : (ι × Bool) ⊕ κ → ℝ :=
  Sum.elim (fun (i, _) => α * exp (10 * ((1:ℝ) / P.p i))) (fun _ => 1)

/-- Orders of the integral denominator ideal at the extended list of primes. -/
def exponents (v : κ → HeightOneSpectrum R) (A : ℂ) (b : Bool) (u : ℂ) :
    (ι × Bool) ⊕ κ → ℕ :=
  fun j => (count K (P.pairPrime v j) (denominatorPart (P.ratio A b (u, 0)))).toNat

private theorem supported_sides (n : ℤ) (w c : ℝ) :
    let d := fun z : ℤ => (max 0 (-z)).toNat
    (if d (-n) = 0 then 1 else w) * (if d n = 0 then 1 else w) =
      (if n ≠ 0 then w else 1) ∧
    (if d (-n) ≠ 0 then c else 0) + (if d n ≠ 0 then c else 0) =
      (if n ≠ 0 then c else 0) := by
  intro d
  rcases lt_trichotomy n 0 with h | rfl | h
  · have h₁ : d (-n) = 0 := by unfold d; omega
    have h₂ : d n ≠ 0 := by unfold d; omega
    simp [h₁, h₂, h.ne]
  · simp [d]
  · have h₁ : d (-n) ≠ 0 := by unfold d; omega
    have h₂ : d n = 0 := by unfold d; omega
    simp [h₁, h₂, h.ne']

variable [Fintype ι] [Fintype κ] [Fintype Y] {x : Y → ℂ} {z : Y → K} {A B : ℂ}

/-- The marked weight and the extra reciprocal cost in (28.10) are products
and sums on the support of the denominator exponent vector. Each tested
index contributes exactly once when marked. -/
theorem marked_factors (h : Placement I T x z A B) (b : Bool) {a : ℂ × ℂ}
    (ha : a ∈ orientLabels x b) (v : κ → HeightOneSpectrum R) (α : ℝ) :
    let e := P.exponents v A b a.1
    (∏ j, if e j = 0 then 1 else P.pairFactor α j) =
      α ^ (univ.filter fun i => P.shift A b (a.1, 0) i ≠ 0).card *
        exp (10*P.markMass A b a.1) ∧
    (∑ j with e j ≠ 0, P.pairCost j) = P.markMass A b a.1 := by
  intro e
  have hj : P.ratio A b a ≠ 0 :=
    div_ne_zero (mul_ne_zero (spanSingleton_ne_zero_iff.mpr (P.slope_ne h b ha))
      (P.inputIdeal_ne b)) P.nonzero
  have local_factors (i : ι) :
      (∏ c : Bool, if e (.inl (i,c)) = 0 then 1 else P.pairFactor (κ := κ) α (.inl (i,c))) =
        (if P.shift A b (a.1, 0) i ≠ 0 then α * exp (10 * ((1:ℝ) / P.p i)) else 1) ∧
      (∑ c : Bool, if e (.inl (i,c)) ≠ 0 then P.pairCost (κ := κ) (.inl (i,c)) else 0) =
        (if P.shift A b (a.1, 0) i ≠ 0 then (1:ℝ) / P.p i else 0) := by
    have hl : e (.inl (i,false)) = (max 0 (-P.shift A b a i)).toNat := by
      change (count K (P.left i) (denominatorPart (P.ratio A b a))).toNat = _
      rw [count_denominatorPart _ hj]
      rfl
    have hr : e (.inl (i,true)) = (max 0 (-(-P.shift A b a i))).toNat := by
      change (count K (P.right i) (denominatorPart (P.ratio A b a))).toNat = _
      rw [count_denominatorPart _ hj, P.opposite h b ha i]
    rw [Fintype.prod_bool, Fintype.sum_bool, hl, hr]
    exact supported_sides (P.shift A b a i) (α * exp (10 * ((1:ℝ) / P.p i))) ((1:ℝ) / P.p i)
  constructor
  · rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
    have hextra : (∏ j : κ, if e (.inr j) = 0 then 1 else P.pairFactor α (.inr j)) = 1 := by
      simp [pairFactor]
    rw [hextra, mul_one, prod_congr rfl (fun i _ => (local_factors i).1),
      ← prod_filter, prod_mul_distrib, prod_const, ← exp_sum, ← mul_sum]
    rfl
  · rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hextra : (∑ j : κ, if e (.inr j) ≠ 0 then P.pairCost (.inr j) else 0) = 0 := by
      simp [pairCost]
    rw [hextra, add_zero, sum_congr rfl (fun i _ => (local_factors i).2), ← sum_filter]
    rfl

end PriceEntropy.PrimePairs
