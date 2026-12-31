module

public import Application.MatchedCapacity
public import Application.SplitOrder
public import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Domain bounds for every realized motion label in Price §28

The points are the actual matches of the label. Conjugation for a reversing
motion transports the source ideal and permutes the embedding radii.
-/

@[expose] public noncomputable section
open Real Finset Module FractionalIdeal
open scoped ComplexConjugate nonZeroDivisors
namespace PriceEntropy.PrimePairs

variable {R ι Y : Type*} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]
  {K : Subfield ℂ} [Algebra R K] [IsFractionRing R K]
  {I : FractionalIdeal R⁰ K} {T : ℝ} (P : PrimePairs I T ι)
  {x : Y → ℂ} {z : Y → K} {A B : ℂ}

/-- Embedding used for the source radius. In the reversing orientation the
embedding is precomposed with the field automorphism of conjugation. -/
def inputEmbedding (b : Bool) (σ : K →ₐ[ℚ] ℂ) : K →ₐ[ℚ] ℂ :=
  if b then σ.comp (onField P.stable).toRatAlgEquiv.toAlgHom else σ

private theorem input_difference (h : Placement I T x z A B) (b : Bool) (i j : Y) :
    (↑(P.input b (z i) - P.input b (z j)) : ℂ) =
      orientSource b A * (orientSource b (x i) - orientSource b (x j)) := by
  have hi (k : Y) : (P.input b (z k) : ℂ) = orientSource b (A * x k + B) := by
    rw [← h.coord]
    cases b <;> rfl
  rw [Subfield.coe_sub, hi, hi]
  cases b
  · exact (add_sub_add_right_eq_sub _ _ _).trans (mul_sub _ _ _).symm
  · change conj (A * x i + B) - conj (A * x j + B) = conj A * (conj (x i) - conj (x j))
    rw [map_add, map_add, map_mul, map_mul, add_sub_add_right_eq_sub, mul_sub]

private theorem input_clear (h : Placement I T x z A B) (b : Bool) (i : Y) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp T ∧ (m:K)*P.input b (z i) ∈ P.inputIdeal b := by
  obtain ⟨m, hm, hb, he⟩ := h.clear i
  refine ⟨m, hm, hb, ?_⟩
  cases b
  · exact he
  · have hh := (P.conjugateIdeal_spec.2.1 _).mpr he
    rw [map_mul, map_natCast] at hh
    exact hh

variable [Fintype Y]

private theorem match_inputs (h : Placement I T x z A B)
    (b : Bool) {a : ℂ × ℂ} (ha : a ∈ orientLabels x b) :
    let u := fieldSlope K A b a
    let v := fun i : ↥(orientMatches x b a) => P.input b (z i.val.1)
    u ≠ 0 ∧ Function.Injective v ∧
      ∀ i j : ↥(orientMatches x b a), u * (v i - v j) = z i.val.2 - z j.val.2 := by
  intro u v
  have hA : orientSource b A ≠ 0 := by
    cases b
    · exact h.scale
    · exact (_root_.map_ne_zero (starRingEnd ℂ)).mpr h.scale
  have hco : (u:ℂ) = mappedSlope A b a := by
    unfold u fieldSlope
    rw [dite_eq_left (mappedSlope_mem h.inj h.scale h.coord P.stable b ha)]
  have hm (i : ↥(orientMatches x b a)) :
      x i.val.2 = a.1 * orientSource b (x i.val.1) + a.2 :=
    (mem_filter.mp i.property).2
  refine ⟨?_, ?_, ?_⟩
  · apply (_root_.map_ne_zero K.subtype).mp
    change (u:ℂ) ≠ 0
    rw [hco, mappedSlope]
    have hn : a.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [orientLabel_unit h.inj ha]; exact one_ne_zero)
    exact div_ne_zero (mul_ne_zero h.scale hn) hA
  · intro i j he
    have hd := P.input_difference h b i.val.1 j.val.1
    unfold v at he
    rw [he, sub_self, Subfield.coe_zero] at hd
    have hij : i.val.1 = j.val.1 := h.inj
      (orientSource_injective b (sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left hA)))
    refine Subtype.ext (Prod.ext hij (h.inj ?_))
    rw [hm, hm, hij]
  · intro i j
    apply Subtype.ext
    unfold v
    rw [Subfield.coe_mul, hco, P.input_difference h, mappedSlope, ← mul_assoc,
      div_mul_cancel₀ _ hA, Subfield.coe_sub, h.coord, h.coord, add_sub_add_right_eq_sub,
      ← mul_sub, hm, hm, add_sub_add_right_eq_sub, ← mul_sub, mul_assoc]

/-- Price (28.7) for every realized label, in either orientation. Here `M`
is the product of the smaller radii at all embeddings, divided by the norm
of the input ideal times the denominator of the relative multiplier. -/
theorem domain_estimates [Module.Free ℤ R] [Module.Finite ℚ K]
    (h : Placement I T x z A B) (ρ : (K →ₐ[ℚ] ℂ) → ℝ)
    (hρ : ∀ σ, 0 < ρ σ) (hpt : ∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ)
    (b : Bool) {a : ℂ × ℂ} (ha : a ∈ orientLabels x b) :
    let u := fieldSlope K A b a
    let r := fun σ : K →ₐ[ℚ] ℂ => min (ρ (P.inputEmbedding b σ)) (ρ σ / ‖σ u‖)
    let J := P.inputIdeal b * denominatorPart (spanSingleton R⁰ u * P.inputIdeal b / I)
    let d := (finrank ℚ K:ℝ)
    let M := (∏ σ, r σ) / (J.absNorm:ℝ)
    exp (-(d*(4*T+1))) ≤ M ∧ (orientCount x b a:ℝ) ≤ exp (d*(8*T+4))*M := by
  intro u r J d M
  have hk : 2 ≤ Fintype.card ↥(orientMatches x b a) := by
    rw [Fintype.card_coe]
    exact (orient_fiber h.inj ha).1
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) hk)
  obtain ⟨hu, hv, he⟩ := P.match_inputs h b ha
  have hpt' (i : Y) (σ : K →ₐ[ℚ] ℂ) :
      ‖σ (P.input b (z i))‖ ≤ ρ (P.inputEmbedding b σ) := by
    have ht := hpt i (P.inputEmbedding b σ)
    cases b <;> exact ht
  have hd := PriceEntropy.domain_estimates
    (fun i : ↥(orientMatches x b a) => P.input b (z i.val.1)) (fun i => z i.val.2)
    j u (P.inputIdeal b) I (fun σ => ρ (P.inputEmbedding b σ)) ρ
    hk hv hu (fun i => he i j) (P.inputIdeal_ne b) P.nonzero (fun _ => hρ _) hρ
    (fun i => P.input_clear h b i.val.1) (fun i => h.clear i.val.2)
    (fun i => hpt' i.val.1) (fun i => hpt i.val.2)
  rw [Fintype.card_coe] at hd
  exact hd

end PriceEntropy.PrimePairs
