module

public import Erdos89.Basic

@[expose] public section

/-!
# The number fields and boxes in the reduction

All degree bounds in the hypotheses are real-valued. A degree witness is the
actual rational rank of the indicated subfield of ℂ. The volume is a product
over embeddings, so complex conjugate pairs have two factors.
-/

noncomputable section
open Filter Finset Real NumberField
open scoped Classical ComplexConjugate nonZeroDivisors

namespace Erdos89

/-- The functions L and W in the paper. -/
def L (n : ℕ) : ℝ := Real.log (2 * (n : ℝ))
def W (n : ℕ) : ℝ := Real.log (L n)

/-- Dimensionless measure of the distance count. -/
def ratio (P : Finset ℂ) : ℝ :=
  (distinctDistances P : ℝ) * Real.sqrt (L P.card) / P.card

/-- A number field inside ℂ closed under the ordinary complex conjugation. -/
structure StableField where
  K : Subfield ℂ
  [nf : NumberField K]
  stable : ∀ z ∈ K, conj z ∈ K

attribute [instance] StableField.nf

def StableField.degree (F : StableField) : ℕ := Module.finrank ℚ F.K

/-- A direct similarity under which all of P lies in F. -/
structure Realization (P : Finset ℂ) (F : StableField) where
  u : ℂ
  v : ℂ
  hu : u ≠ 0
  image : ∀ z ∈ P, u * z + v ∈ F.K

/-- Membership in a field of degree at most d after a direct similarity. -/
def FieldModel (P : Finset ℂ) (d : ℝ) : Prop :=
  ∃ F : StableField, (F.degree : ℝ) ≤ d ∧ Nonempty (Realization P F)

/-- Lattice, radii, discriminant, denominators and volume in the manuscript's box. -/
structure BoxData (P : Finset ℂ) (F : StableField) (T : ℝ) extends Realization P F where
  lattice : FractionalIdeal (𝓞 F.K)⁰ F.K
  nonzero : lattice ≠ 0
  R : (F.K →+* ℂ) → ℝ
  pos : ∀ σ, 0 < R σ
  paired : ∀ σ τ, (∀ z, τ z = conj (σ z)) → R σ = R τ
  discr : Real.log |(NumberField.discr F.K : ℝ)| ≤ T
  volume : (∏ σ, R σ) ≤ (P.card : ℝ) * Real.exp T * (FractionalIdeal.absNorm lattice : ℝ)
  bounded : ∀ z (hz : z ∈ P) (σ : F.K →+* ℂ), ‖σ ⟨u*z+v, image z hz⟩‖ ≤ R σ
  clears : ∀ z (hz : z ∈ P), ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Real.exp T ∧
    (m : F.K) * (⟨u*z+v, image z hz⟩ : F.K) ∈ lattice

def InBox (P : Finset ℂ) (T d : ℝ) : Prop :=
  ∃ F : StableField, (F.degree : ℝ) ≤ d ∧ Nonempty (BoxData P F T)

theorem InBox.fieldModel {P : Finset ℂ} {T d : ℝ} (h : InBox P T d) : FieldModel P d := by
  obtain ⟨F,hF,⟨b⟩⟩ := h
  exact ⟨F,hF,⟨b.toRealization⟩⟩

theorem InBox.mono {P : Finset ℂ} {T T' d d' : ℝ} (h : InBox P T d)
    (ht : T ≤ T') (hd : d ≤ d') : InBox P T' d' := by
  obtain ⟨F,hF,⟨b⟩⟩ := h
  refine ⟨F,hF.trans hd,⟨{ b with discr := b.discr.trans ht, volume := ?_, clears := ?_ }⟩⟩
  · apply b.volume.trans
    have hn : 0 ≤ (FractionalIdeal.absNorm b.lattice : ℝ) := by
      exact_mod_cast FractionalIdeal.absNorm_nonneg b.lattice
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (Nat.cast_nonneg _)) hn
  · intro z hz
    obtain ⟨m,hm,hmt,hz'⟩ := b.clears z hz
    exact ⟨m,hm,hmt.trans (Real.exp_le_exp.mpr ht),hz'⟩

/-- A potential counterexample sequence. -/
def BadSequence (P : ℕ → Finset ℂ) : Prop :=
  Tendsto (fun i => (P i).card) atTop atTop ∧ Tendsto (fun i => ratio (P i)) atTop (nhds 0)

/-- Assertion A, in the range where the theorem needs it. -/
def Degree : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 →
    FieldModel P (100 * W n ^ 2)

/-- Assertion B. The positive density and the threshold for δ may depend
on the sequence. Only infinitely many successful indices are needed. -/
def FirstBox : Prop :=
  ∀ P : ℕ → Finset ℂ, BadSequence P →
    (∀ᶠ i in atTop, FieldModel (P i) (100 * W (P i).card ^ 2)) →
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ i in atTop, ∃ Q ⊆ P i,
      c * (P i).card ≤ (Q.card : ℝ) ∧ InBox Q (Real.exp (δ * W (P i).card)) (100 * W (P i).card ^ 2)

/-- The conditions shared by Assertions C and D, with t = log T. -/
def Admissible (P : Finset ℂ) (δ₀ t : ℝ) : Prop :=
  2 ≤ P.card ∧ t ≤ δ₀ * W P.card ∧ InBox P (Real.exp t) (t ^ 3)

/-- One step of Assertion C. -/
def Improvement (δ₀ C : ℝ) : Prop :=
  ∀ᶠ t : ℝ in atTop, ∀ P : Finset ℂ, Admissible P δ₀ t → ratio P ≤ 1/2 →
    ∃ Q ⊆ P, (P.card : ℝ) * (1 - C / t ^ 4) ≤ Q.card ∧
      InBox Q (Real.exp (t / 2)) ((t / 2) ^ 3)

/-- The numerical bound of Assertion D. -/
def Terminal (δ₀ : ℝ) : Prop :=
  ∀ᶠ t : ℝ in atTop, ∀ P : Finset ℂ, Admissible P δ₀ t →
    Real.exp (-(Real.exp t) ^ 110) ≤ ratio P

end Erdos89
