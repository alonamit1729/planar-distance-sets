module

public import Application.PrimeWeights

/-!
# The sieve on the matched domain

Each comparison of a fixed label corresponds to an ordered pair of distinct
matches. At unmarked indices the domain ideal and the input ideal have equal
orders. Conjugation can interchange the two orders, which leaves the event of
a single hit unchanged. Translation by any matched input also has no effect.
-/

@[expose] public noncomputable section

open Finset FractionalIdeal
open scoped nonZeroDivisors
open Classical

namespace PriceEntropy

variable {Y : Type*} [Fintype Y]

local notation "flipPairs" => Equiv.prodProdProdComm Y Y Y Y

/-- Sum a function of the source segment over the exact fiber of a motion by
reindexing it with distinct ordered pairs of matches. -/
theorem sum_orient_fiber_source {x : Y → ℂ} (hx : Function.Injective x)
    {b : Bool} {a : ℂ × ℂ} (ha : a ∈ orientLabels x b) (f : Y × Y → ℝ) :
    (∑ p ∈ univ.filter (fun p => orientMotion x b p = a), f p.val.1) =
      ∑ s ∈ orderedSegments ↥(orientMatches x b a), f (s.1.val.1, s.2.val.1) := by
  let m := orientMatches x b a
  let g : ↥m × ↥m → (Y × Y) × (Y × Y) := fun s => (s.1.val, s.2.val)
  have hg : Function.Injective g := by
    intro p q e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  have him : (orderedSegments ↥m).image g = m.offDiag := by
    ext s
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact mem_offDiag.mpr ⟨p.1.property, p.2.property,
        fun e => (mem_offDiag.mp hp).2.2 (Subtype.ext e)⟩
    · intro h
      obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp h
      refine mem_image.mpr ⟨(⟨s.1,h₁⟩, ⟨s.2,h₂⟩), ?_, rfl⟩
      exact mem_offDiag.mpr ⟨mem_univ _, mem_univ _, fun e => hne (congrArg Subtype.val e)⟩
  have hf : Function.Injective (fun p : ↥(wholePairs x) => flipPairs p.val) :=
    (flipPairs).injective.comp Subtype.val_injective
  have he := congrArg (fun r => ∑ s ∈ r, f (s.1.1, s.2.1))
    ((orientMotion_fiber_image (b := b) hx (orientLabel_unit hx ha)).trans him.symm)
  rw [sum_image hf.injOn, sum_image hg.injOn] at he
  exact he

namespace PrimePairs

variable {R ι : Type*} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]
  {K : Subfield ℂ} [Algebra R K] [IsFractionRing R K]
  {I : FractionalIdeal R⁰ K} {T : ℝ} (P : PrimePairs I T ι)

/-- Orders of a difference relative to the ideal of the matched domain. -/
def domainOrders (A : ℂ) (b : Bool) (a : ℂ × ℂ) (t : K) (i : ι) : ℤ × ℤ :=
  let J := P.inputIdeal b * denominatorPart (P.ratio A b a)
  (localOrder (P.left i) t - count K (P.left i) J,
   localOrder (P.right i) t - count K (P.right i) J)

/-- The single-hit product summed over the actual domain of a label. -/
def domainSum (x : Y → ℂ) (z : Y → K) (A : ℂ) (b : Bool) (a : ℂ × ℂ)
    (S : Finset ι) : ℝ :=
  let y := fun p : ↥(orientMatches x b a) => P.input b (z p.val.1)
  ∑ s ∈ orderedSegments ↥(orientMatches x b a), sieveWeight S (P.domainOrders A b a
    (segmentDiff y s))

/-- The domain sum can be evaluated after translating any matched input to zero. -/
theorem domainSum_eq_translated (x : Y → ℂ) (z : Y → K) (A : ℂ) (b : Bool) (a : ℂ × ℂ)
    (S : Finset ι) (j : ↥(orientMatches x b a)) :
    P.domainSum x z A b a S =
      let y := fun p : ↥(orientMatches x b a) => P.input b (z p.val.1) - P.input b (z j.val.1)
      ∑ s ∈ orderedSegments ↥(orientMatches x b a), sieveWeight S (P.domainOrders A b a
        (segmentDiff y s)) := by
  simp only [domainSum, segmentDiff, sub_sub_sub_cancel_right]

variable {x : Y → ℂ} {z : Y → K} {A B : ℂ}

/-- Relative orders in the domain and the original box agree at unmarked
indices, with a swap in the reversing orientation. -/
theorem domainOrders_input (h : Placement I T x z A B) (b : Bool) {a : ℂ × ℂ}
    (ha : a ∈ orientLabels x b) (t : K) {i : ι} (hu : P.unmarked A b a i) :
    P.domainOrders A b a (P.input b t) i = (P.rel b i t, P.rel (!b) i t) := by
  have hn : P.ratio A b a ≠ 0 :=
    div_ne_zero (mul_ne_zero (spanSingleton_ne_zero_iff.mpr (P.slope_ne h b ha))
      (P.inputIdeal_ne b)) P.nonzero
  simp only [domainOrders, count_mul K _ (P.inputIdeal_ne b) (denominatorPart_ne_zero hn),
    hu.1, hu.2, add_zero]
  change (localOrder (P.side false i) (P.input b t) - count K (P.side false i) (P.inputIdeal b),
    localOrder (P.side true i) (P.input b t) - count K (P.side true i) (P.inputIdeal b)) = _
  rw [P.input_order, P.input_order]
  cases b <;> rfl

/-- Exact reindexing of the single-hit sieve from a comparison fiber to the
ordered segments in its matched domain. -/
theorem domain_sieve_eq (h : Placement I T x z A B) (b : Bool) {a : ℂ × ℂ}
    (ha : a ∈ orientLabels x b) (S : Finset ι) (hs : ∀ i ∈ S, P.unmarked A b a i) :
    (∑ p ∈ univ.filter (fun p => orientMotion x b p = a), sieveWeight S (P.orders z p.val.1)) =
      P.domainSum x z A b a S := by
  have he (u v : K) : P.input b u - P.input b v = P.input b (u - v) := by
    cases b
    · rfl
    · exact (map_sub (onField P.stable) u v).symm
  rw [sum_orient_fiber_source h.inj ha (fun s => sieveWeight S (P.orders z s))]
  dsimp only [domainSum]
  refine sum_congr rfl fun s _ => ?_
  unfold sieveWeight
  refine prod_congr rfl fun i hi => ?_
  rw [segmentDiff, he, P.domainOrders_input h b ha _ (hs i hi)]
  cases b
  · rfl
  · refine if_congr ?_ rfl rfl
    simp only [orders, segmentDiff, singleHit, Bool.not_true, and_comm, or_comm]

/-- The product sieve on the unmarked indices of a motion is bounded by the
same product sum in its matched domain. -/
theorem domain_sieve (h : Placement I T x z A B) (b : Bool) {a : ℂ × ℂ}
    (ha : a ∈ orientLabels x b) (S : Finset ι) (hs : ∀ i ∈ S, P.unmarked A b a i) :
    (∑ p ∈ univ.filter (fun p => orientMotion x b p = a), sieveWeight S (P.orders z p.val.1)) ≤
      P.domainSum x z A b a S :=
  (P.domain_sieve_eq h b ha S hs).le

end PrimePairs
end PriceEntropy
