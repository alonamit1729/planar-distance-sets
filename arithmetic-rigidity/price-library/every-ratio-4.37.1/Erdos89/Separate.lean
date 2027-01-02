module

public import Erdos89.CoordinateField
public import Erdos89.EmbeddingCount

@[expose] public section

/-!
# Separating complex embeddings

The same family of comparisons separates every pair in a chosen list of
embeddings. The list need not exhaust all embeddings of the field.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

variable {P : Finset ℂ} {C H : ℝ} {K : Subfield ℂ}

theorem many_embeddings (hs : Stable K) (he : Over P K) {d : ℝ}
    (h : ¬FieldModel P d) :
    ∃ S : Finset (K →+* ℂ), S.card = ⌊d⌋₊ + 1 := by
  cases finite_or_infinite (K →+* ℂ) with
  | inr _ => exact Infinite.exists_subset_card_eq _ _
  | inl hfin =>
    have hN := numberField_of_finite_embeddings K
    have hd : d < Module.finrank ℚ K := by
      by_contra! h'
      obtain ⟨u,v,hu,he⟩ := he
      exact h ⟨⟨K,hs⟩,h',⟨⟨u,v,hu,he⟩⟩⟩
    have hh : ⌊d⌋₊ + 1 ≤ (univ : Finset (K →+* ℂ)).card := by
      rw [card_univ, NumberField.Embeddings.card]
      by_cases h₀ : 0 ≤ d
      · exact (Nat.floor_lt h₀).mpr hd
      rw [Nat.floor_of_nonpos (le_of_not_ge h₀)]
      exact Module.finrank_pos
    obtain ⟨s,_,e⟩ := exists_subset_card_eq hh
    exact ⟨s,e⟩

def conflicts (S : Finset (K →+* ℂ)) : Finset (Subfield ℂ) :=
  S.offDiag.image (fun p => equalizer p.1 p.2)

theorem conflicts_card (S : Finset (K →+* ℂ)) : (conflicts S).card ≤ S.card^2 :=
  card_image_le.trans (by rw [offDiag_card,sq]; omega)

def separates (S : Finset (K →+* ℂ)) (u : ℂ) : Prop :=
  ∃ h : u ∈ K, Set.InjOn (fun σ : K →+* ℂ => σ ⟨u,h⟩) (S : Set (K →+* ℂ))

theorem separates_of_avoids (S : Finset (K →+* ℂ)) {u : ℂ} (hu : u ∈ K)
    (hn : ‖u‖ = 1) (ha : ∀ E ∈ conflicts S, u ∉ E) : separates S u := by
  refine ⟨hu,?_⟩
  intro σ hσ τ hτ he
  by_contra h
  have h' : equalizer σ τ ∈ conflicts S :=
    mem_image.mpr ⟨(σ,τ),mem_offDiag.mpr ⟨hσ,hτ,h⟩,rfl⟩
  apply ha (equalizer σ τ) h'
  apply Subfield.subset_closure
  refine ⟨hn,Subfield.mem_map.mpr ⟨⟨u,hu⟩,?_,rfl⟩⟩
  exact he

/-- Incidence data attached to the simultaneous coordinates. -/
structure Separated (P : Finset ℂ) (H : ℝ) (K : Subfield ℂ)
    (S : Finset (K →+* ℂ)) (R : Finset Comparison) : Prop where
  stable : Stable K
  model : Over P K
  subset : R ⊆ all P
  middle : ∀ z ∈ R, Middle P H (ofPair z)
  inj : ∀ z ∈ R, separates S (ofPair z).u
  lower : (P.card:ℝ)^3 * Real.sqrt (L P.card) / 8 ≤ R.card

theorem separated (hn : 4 ≤ P.card) (hp : ratio P ≤ 1)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hh : 1024 * C * Real.log H ≤ Real.sqrt (L P.card))
    {d : ℝ} (hd : ¬FieldModel P d)
    (hf : 1048576 * ((((⌊d⌋₊ : ℝ)+1)^2)+1)^2 ≤ Real.sqrt (L P.card)) :
    ∃ (S : Finset (coord P H →+* ℂ)) (R : Finset Comparison), S.card = ⌊d⌋₊ + 1 ∧
      Separated P H (coord P H) S R := by
  have ho := over_coord hn hp hC hc hH hh (by
    apply le_trans _ hf
    have : 1 ≤ (⌊d⌋₊:ℝ) + 1 := by simp
    nlinarith [pow_le_pow_left₀ (by norm_num) this 2])
  obtain ⟨S,hs⟩ := many_embeddings stable_coord ho hd
  have hF : ∀ E ∈ conflicts S, Stable E ∧ ¬Over P E := by
    intro E he
    obtain ⟨⟨σ,τ⟩,hm,rfl⟩ := mem_image.mp he
    exact ⟨stable_equalizer _ _,not_over_equalizer σ τ (mem_offDiag.mp hm).2.2⟩
  have hf' : 1048576 * (((conflicts S).card:ℝ)+1)^2 ≤ Real.sqrt (L P.card) := by
    apply le_trans _ hf
    gcongr
    exact_mod_cast (conflicts_card S).trans_eq (congrArg (· ^ 2) hs)
  refine ⟨S,avoiding P H (conflicts S),hs,stable_coord,ho,filter_subset _ _,
    fun _ hz => (mem_filter.mp hz).2.1,?_,many_avoiding hn hp hC hc hH hh _ hF hf'⟩
  intro z hz
  obtain ⟨hz,hg,ha⟩ := mem_filter.mp hz
  exact separates_of_avoids S (multiplier_mem ho hz) hg.1 ha

end Erdos89.Motion
