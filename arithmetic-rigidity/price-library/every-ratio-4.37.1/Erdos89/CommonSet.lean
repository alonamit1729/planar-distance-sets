module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.Band

@[expose] public section

/-!
# A common set for the individual normalizations
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}


variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι]

structure Family (P : Finset ℂ) (q : ℝ) (a : ι → Coordinate P)
    (S : Finset ℂ) (G : Motion → Prop) : Prop where
  sub : S ⊆ P
  bounded : ∀ i, ∀ x ∈ S, ‖(a i).val x‖ ≤ exp (400*firstLevel q)
  disk : ∀ i, ∀ y, Range q y → ∀ c : ℂ,
    ((S.filter fun x => exp (400*y)*‖(a i).val x-c‖ ≤ 1).card:ℝ) < exp (-y)*P.card
  slopes : ∀ i, ∀ y, Range q y → SlopeBound (a i) S (middle q) (precision y) (exp (-100*y))
  mid : ∀ g, G g → Middle P (middle q) g
  sep : ∀ g, G g → Function.Injective (fun i => (a i).slope g)
  band : ∀ g, G g → ∀ i, Band q ((a i).slope g)

theorem union_real {α : Type*} [DecidableEq α] (B : ι → Finset α) {x : ℝ}
    (hb : ∀ i, ((B i).card:ℝ) ≤ x) :
    ((univ.biUnion B).card:ℝ) ≤ Fintype.card ι * x := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum,← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => hb i

theorem Large.common (h : Large P.card q C) {a : ι → Coordinate P}
    (hc : Cap (Fintype.card ι) q) {T : ι → Finset ℂ} (ha : ∀ i, Normalized (a i) q (T i)) :
    ∃ S ⊆ P, (∀ i, S ⊆ T i) ∧ ((P \ S).card:ℝ) ≤ exp (-5*q)*P.card ∧
      Supply S (fun g => ∀ i, Band q ((a i).slope g)) (exp (-17*q)*P.card^2) 0 := by
  let B := univ.biUnion (fun i => P \ T i)
  let S := P \ B
  let E := univ.biUnion fun i => tinyEdges (a i) q (T i)
  have ht (i) : S ⊆ T i := by
    intro x hx
    by_contra hh
    obtain ⟨hp,hb⟩ := mem_sdiff.mp hx
    exact hb (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨hp,hh⟩⟩)
  refine ⟨S,sdiff_subset,ht,?_,E,?_,?_⟩
  · have hb : P \ S ⊆ B := by
      intro x hx
      obtain ⟨hp,hn⟩ := mem_sdiff.mp hx
      exact by_contra fun he => hn (mem_sdiff.mpr ⟨hp,he⟩)
    apply (Nat.cast_le.mpr (card_le_card hb)).trans
    apply (union_real _ (fun i => (ha i).loss)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    cap_bound
    linarith
  · apply (union_real _ (fun i => (ha i).tiny_bound h)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    cap_bound
    linarith [h.ge,large_level h.size (le_refl (firstLevel q))]
  intro R hr hh
  suffices R = ∅ by simp [this]
  apply eq_empty_of_forall_notMem
  intro z hz
  apply hh z hz
  intro i
  have hu := comparisons_mono (sdiff_subset.trans (offDiag_mono (ht i))) lengthOf (hr hz)
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp (hr hz)
  exact (ha i).band h hu (fun he => (mem_sdiff.mp h₁).2
    (mem_biUnion.mpr ⟨i,mem_univ _,he⟩)) (fun he => (mem_sdiff.mp h₂).2
    (mem_biUnion.mpr ⟨i,mem_univ _,he⟩))


theorem Large.family (h : Large P.card q C) (hp : ratio P ≤ exp q) (hC : SparseCount C)
    {K : Subfield ℂ} (ho : Over P K) (A : Finset (K →+* ℂ)) (ha : Cap A.card q)
    (he : ∀ E ∈ conflicts A, ¬Over P E) :
    ∃ (a : A → Coordinate P) (S : Finset ℂ) (G : Motion → Prop),
      (∀ i : A, (a i).slope = multiplier i.val) ∧ Family P q a S G ∧
      ((P \ S).card:ℝ) ≤ exp (-5*q)*P.card ∧
      Supply S G (exp (-16*q)*P.card^2) (exp (24*q)*P.card^3) := by
  obtain ⟨f⟩ := lift_of_over ho
  choose a T hb using fun i : A => h.normalize hp hC (f.coordinate i.val)
  have hs (i : A) : (a i).slope = multiplier i.val := (hb i).2.1
  have hw : Cap (Fintype.card A) q := by simpa using ha
  obtain ⟨S,hS,ht,hl,hb'⟩ := h.common hw (fun i => (hb i).1)
  let G₀ := fun g => Middle P (middle q) g ∧ separates A g.u
  have hg : Supply S G₀ _ _ := (h.separation hp hC ho A ha he).mono hS (fun _ hg => hg)
    le_rfl le_rfl
  let G := fun g => G₀ g ∧ ∀ i, Band q ((a i).slope g)
  refine ⟨a,S,G,hs,⟨hS,fun i _ hx => (hb i).1.bounded _ (ht i hx),?_,?_,
    fun _ hh => hh.1.1,?_,fun _ hh => hh.2⟩,hl,?_⟩
  · intro i y hy c
    exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (ht i))))
      ((hb i).1.disk y hy c)
  · exact fun i y hy => ((hb i).1.slopes y hy).mono (ht i) le_rfl
  · intro g hh i j hij
    simp only [hs] at hij
    exact Subtype.ext (multiplier_inj hh.1.2 i.property j.property hij)
  apply (hg.inter hb').mono Subset.rfl (fun _ hh => hh) _ (by simp)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  cap_bound
  rw [max_self];linarith [h.size]

end Erdos89.Scale
