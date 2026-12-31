module

public import Reusable.Analysis.SecantLift
import Reusable.Combinatorics.CubicLinearTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Price §2.5. Counting comparisons on which two embeddings agree -/
public section
open Finset
namespace PriceEntropy
universe u

/-- Complex Szemerédi--Trotter in rich-line form, restricted to graphs
of functions. The coefficients in a line are its slope and intercept.
This incidence theorem is an external input. -/
def ComplexGraphLineBound (C : ℝ) : Prop :=
  ∀ {Y : Type u} [Fintype Y] (z w : Y → ℂ), Function.Injective z →
  ∀ (L : Finset (ℂ × ℂ)) (r : ℝ), 2 ≤ r →
    (∀ a ∈ L, r ≤ ((univ.filter fun y => w y = a.1*z y+a.2).card:ℝ)) →
    (L.card:ℝ) ≤ C*(Fintype.card Y:ℝ)^2/r^3+C*Fintype.card Y/r

set_option maxHeartbeats 800000 in
/-- Count directions over a stable subfield missing a normalized point.
This estimate also holds for pairs of different lengths. -/
theorem subfield_direction_exceptions {C : ℝ} (hc : 0 ≤ C) (hST : ComplexGraphLineBound.{u} C)
    {Y : Type u} [Fintype Y] [DecidableEq Y]
    (E : Subfield ℂ) (hE : ∀ t ∈ E, starRingEnd ℂ t ∈ E) (z : Y → ℂ) (D : Finset ℝ)
    (hout : ∃ y, z y ∉ E) (hz : Function.Injective z)
    (h₀ : 0 ∈ Set.range z) (h₁ : 1 ∈ Set.range z)
    (hd : ∀ i j, i ≠ j → ‖z i - z j‖ ∈ D) {J : ℝ} (hJ : 2 ≤ J) :
    let n := (Fintype.card Y:ℝ)
    ∃ (B : Finset (Y × Y)) (U : Finset ((Y × Y) × (Y × Y))),
      (B.card:ℝ) ≤ 3*C*n^2/J + 4*C*n*D.card ∧ (U.card:ℝ) ≤ n^3*J ∧
      ∀ i j k l, i ≠ j → k ≠ l → (z l-z k)/(z j-z i) ∈ E →
        (k,l) ∉ B → ((i,k),(j,l)) ∈ U := by
  intro n
  obtain ⟨w,_,hsec,hcap⟩ := Complex.exists_secant_lift_of_subfield E hE z D hout hz h₀ h₁ hd
  let I := univ (α := (Y × Y) × Y)
  let line (q : (Y × Y) × Y) : ℂ × ℂ :=
    let m := (w q.1.2-w q.1.1)/(z q.1.2-z q.1.1)
    (m,w q.2-m*z q.2)
  let P (a : ℂ × ℂ) := univ.filter fun y => w y = a.1*z y+a.2
  let H := (I.image line).filter fun a => J ≤ ((P a).card:ℝ)
  let B := H.biUnion fun a => P a ×ˢ P a
  let T (q : (Y × Y) × Y) :=
    if ((P (line q)).card:ℝ) < J then
      (P (line q)).image fun y => ((q.1.1,q.2),(q.1.2,y))
    else ∅
  refine ⟨B,I.biUnion T,?_,?_,?_⟩
  · have ht (r : ℝ) (hr : J ≤ r) :
        (((H.filter fun a => r ≤ ((P a).card:ℝ)).card):ℝ) ≤
          C*n^2/r^3+C*n/r :=
      hST z w hz (H.filter fun a => r ≤ ((P a).card:ℝ)) r
        (hJ.trans hr) (fun _ h => (mem_filter.mp h).2)
    have hx (a) (ha : a ∈ H) : J ≤ ((P a).card:ℝ) ∧ ((P a).card:ℝ) ≤ 2*D.card := by
      refine ⟨(mem_filter.mp ha).2,?_⟩
      exact_mod_cast hcap (P a) a.1 a.2 (fun _ h => (mem_filter.mp h).2)
    have hn := sum_sq_le_of_cubic_linear_tail (s := H) (x:=fun a => ((P a).card:ℝ))
      (by positivity : 0 ≤ C*n^2) (by positivity : 0 ≤ C*n)
      (zero_lt_two.trans_le hJ) (by positivity : (0:ℝ) ≤ 2*D.card) hx ht
    unfold B
    refine (Nat.cast_le.mpr (card_biUnion_le (s:=H) (t:=fun a => P a ×ˢ P a))).trans ?_
    rw [Nat.cast_sum]
    simp only [card_product,Nat.cast_mul]
    simp only [← sq]
    refine hn.trans_eq ?_
    ring
  · refine (Nat.cast_le.mpr (card_biUnion_le (s:=I) (t:=T))).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul I (fun q => ((T q).card:ℝ)) J (fun q _ => ?_)).trans_eq ?_
    · unfold T
      split
      · exact (Nat.cast_le.mpr card_image_le).trans (le_of_lt (by assumption))
      · rw [card_empty,Nat.cast_zero]; exact zero_le_two.trans hJ
    · unfold I n
      rw [nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
      ring
  intro i j k l hij hkl hemb hb
  let q := ((i,j),k)
  have hk : k ∈ P (line q) := mem_filter.mpr ⟨mem_univ _,by
    unfold line q; dsimp; ring⟩
  have hl : l ∈ P (line q) := by
    have h := (div_eq_iff (sub_ne_zero.mpr (hz.ne hkl.symm))).mp
      ((hsec l k j i hkl.symm hij.symm).mpr hemb)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    unfold line q
    dsimp
    rw [sub_eq_iff_eq_add.mp h]
    ring
  have ht : ((P (line q)).card:ℝ) < J := lt_of_not_ge fun hh =>
    hb (mem_biUnion.mpr ⟨line q,mem_filter.mpr
      ⟨mem_image_of_mem line (mem_univ q),hh⟩,mem_product.mpr ⟨hk,hl⟩⟩)
  refine mem_biUnion.mpr ⟨q,mem_univ _,?_⟩
  unfold T
  rw [ite_eq_left ht]
  exact mem_image.mpr ⟨l,hl,rfl⟩

set_option maxHeartbeats 800000 in
/-- Price §2.5 for a pair of embeddings, with explicit losses. The bad
segment need be tested only on the target. The point field may have
arbitrary degree, and the comparison multiplicity is unrestricted. -/
theorem embedding_agreement_exceptions {C : ℝ} (hc : 0 ≤ C) (hST : ComplexGraphLineBound.{u} C)
    {Y : Type u} {F : Type*} [Fintype Y] [DecidableEq Y] [Field F]
    (e σ τ : F →+* ℂ) (p : Y → F) (D : Finset ℝ)
    (hgen : Subfield.closure (Set.range p) = ⊤) (hne : σ ≠ τ)
    (hz : Function.Injective (e ∘ p)) (h₀ : 0 ∈ Set.range (e ∘ p))
    (h₁ : 1 ∈ Set.range (e ∘ p))
    (hd : ∀ i j, i ≠ j → ‖e (p i) - e (p j)‖ ∈ D)
    {J : ℝ} (hJ : 2 ≤ J) :
    let z := e ∘ p
    let n := (Fintype.card Y:ℝ)
    ∃ (B : Finset (Y × Y)) (U : Finset ((Y × Y) × (Y × Y))),
      (B.card:ℝ) ≤ 3*C*n^2/J + 4*C*n*D.card ∧ (U.card:ℝ) ≤ n^3*J ∧
      ∀ i j k l, i ≠ j → k ≠ l → ‖z l-z k‖ = ‖z j-z i‖ →
        σ ((p l-p k)/(p j-p i)) = τ ((p l-p k)/(p j-p i)) →
        (k,l) ∉ B → ((i,k),(j,l)) ∈ U := by
  intro z n
  obtain ⟨E,hE,hout,hu⟩ := Complex.exists_subfield_of_unit_agreement e σ τ p hgen hne
  obtain ⟨B,U,hB,hU,hdir⟩ := subfield_direction_exceptions hc hST E hE z D hout hz h₀ h₁ hd hJ
  refine ⟨B,U,hB,hU,fun i j k l hij hkl heq hemb => hdir i j k l hij hkl ?_⟩
  have ha : e ((p l-p k)/(p j-p i)) = (z l-z k)/(z j-z i) := by
    rw [map_div₀,map_sub,map_sub]; rfl
  rw [← ha]
  exact (hu _ (by rw [ha, norm_div, heq, div_self (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (hz.ne hij.symm)))])).mpr hemb

end PriceEntropy
