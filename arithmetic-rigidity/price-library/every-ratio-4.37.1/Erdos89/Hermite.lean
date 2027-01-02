module

public import Erdos89.CompactReduction

@[expose] public section

/-!
# Removing uniformity in the field

For a fixed parameter Hermite's theorem leaves only finitely many embedded
number fields. Thus it is enough to prove a bound with a constant depending
on the field, including for the choice of the embedding into ℂ.
-/

noncomputable section
open Filter Finset NumberField
open scoped Classical

namespace Erdos89

def StableField.toIntermediate (F : StableField) : IntermediateField ℚ ℂ :=
  F.K.toIntermediateField (fun q => by
    change (q : ℂ) ∈ F.K
    rw [← map_ratCast F.K.subtype]
    exact (q : F.K).property)

def StableField.embedded (F : StableField) :
    {E : IntermediateField ℚ ℂ // FiniteDimensional ℚ E} :=
  ⟨F.toIntermediate, show FiniteDimensional ℚ F.K from inferInstance⟩

theorem StableField.embedded_injective : Function.Injective StableField.embedded := by
  rintro ⟨K,h⟩ ⟨K',h'⟩ e
  have : K = K' := congrArg (fun E => E.val.toSubfield) e
  subst K'
  rfl

/-- Hermite's theorem for the precise fields in the box definition. -/
theorem finite_box_fields (T : ℝ) :
    {F : StableField | Real.log |(discr F.K : ℝ)| ≤ T}.Finite := by
  refine Set.Finite.of_finite_image (f := StableField.embedded) ?_
    StableField.embedded_injective.injOn
  apply (finite_of_discr_bdd ℂ ⌈Real.exp T⌉₊).subset
  rintro _ ⟨F,hF,rfl⟩
  have hD : 0 < |(discr F.K : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast discr_ne_zero F.K)
  have h : |(discr F.K : ℝ)| ≤ (⌈Real.exp T⌉₊ : ℝ) :=
    ((Real.log_le_iff_le_exp hD).mp hF).trans (Nat.le_ceil _)
  change |discr F.K| ≤ (⌈Real.exp T⌉₊ : ℤ)
  exact_mod_cast h

def FieldBoxBound (F : StableField) (T : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n →
    Nonempty (BoxData P F T) → c ≤ ratio P

/-- A single constant and threshold suffice on any finite set of fields. -/
theorem uniform_finite_fields {T : ℝ} (h : ∀ F : StableField, FieldBoxBound F T)
    {S : Set StableField} (hs : S.Finite) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n →
      ∀ F ∈ S, Nonempty (BoxData P F T) → c ≤ ratio P := by
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨1,one_pos,Eventually.of_forall fun _ _ _ _ hm => (Set.notMem_empty _ hm).elim⟩
  | @insert F S _ _ ih =>
    obtain ⟨c,hc,hS⟩ := ih
    obtain ⟨b,hb,hF⟩ := h F
    refine ⟨min b c,lt_min hb hc,?_⟩
    filter_upwards [hS,hF] with n hn hfn
    intro P hp E hE hbox
    rcases Set.mem_insert_iff.mp hE with rfl|hE
    · exact (min_le_left ..).trans (hfn P hp hbox)
    · exact (min_le_right ..).trans (hn P hp E hE hbox)

theorem fixed_box_of_fields (h : ∀ (F : StableField) (T : ℝ), 0 < T → FieldBoxBound F T) :
    FixedBoxBound := by
  intro T d hT _
  obtain ⟨c,hc,h'⟩ := uniform_finite_fields (fun F => h F T hT) (finite_box_fields T)
  refine ⟨c,hc,?_⟩
  filter_upwards [h'] with n hn
  rintro P hp ⟨F,_,⟨b⟩⟩
  exact hn P hp F b.discr ⟨b⟩

end Erdos89
