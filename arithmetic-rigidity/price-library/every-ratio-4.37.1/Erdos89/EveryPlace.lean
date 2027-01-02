module

public import Erdos89.ExteriorBound

@[expose] public section

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

namespace Axis

def interior (X : Axis P F b) (p : Place F.K) (U : Finset ℂ) :=
  U.filter fun x => val p (X.atPt x) ≤ 1

theorem inside_interior (X : Axis P F b) (p : Place F.K) (U : Finset ℂ) :
    X.inside p (X.interior p U) := fun _ hx => (mem_filter.mp hx).2

theorem outside {X : Axis P F b} (hx : x ∈ U \ X.interior p U) : 1 < val p (X.atPt x) :=
  lt_of_not_ge fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)

theorem inside.unit {X : Axis P F b} (h : X.inside p U) {s : Segment}
    (ha : s.1 ∈ U) (hb : s.2 ∈ U) (he : X.residue p s.1 ≠ X.residue p s.2) :
    val p (X.delta s) = 1 := by
  apply le_antisymm ((Valuation.map_sub _ _ _).trans (max_le (h _ hb) (h _ ha)))
  exact le_of_not_gt fun hc => he (((red_iff (h _ hb) (h _ ha)).mpr hc).symm)

def radius (X : Axis P F b) (p : Place F.K) (s : Segment) := val p (X.delta s)

theorem scale_to (X : Axis P F b) (p : Place F.K) {s : Segment}
    (hs : 0 < X.radius p s) :
    ∃ Z : Axis P F b,
      (∀ x, val p (Z.atPt x) ≤ 1 ↔ X.radius p (s.1,x) ≤ X.radius p s) ∧
      ∀ t, val p (Z.delta t) < 1 ↔ X.radius p t < X.radius p s := by
  have hn := (val p).ne_zero_iff.mp (show val p (X.delta s) ≠ 0 from hs.ne')
  let u := (X.delta s)⁻¹
  let Z := X.adjust u (-(u * X.atPt s.1)) (inv_ne_zero hn)
  refine ⟨Z,?_,?_⟩
  · intro x
    change val p (u * _ + - _) ≤ 1 ↔ _
    rw [← sub_eq_add_neg,← mul_sub,map_mul]
    change (val p (X.delta s)⁻¹ * X.radius p (s.1,x) ≤ 1) ↔ _
    rw [map_inv₀,inv_mul_le_iff₀ (show 0 < val p (X.delta s) from hs),mul_one]
    rfl
  · intro t
    change val p ((u*_ + _) - (u*_ + _)) < 1 ↔ _
    rw [add_sub_add_right_eq_sub,← mul_sub,map_mul]
    change (val p (X.delta s)⁻¹ * X.radius p t < 1) ↔ _
    rw [map_inv₀,inv_mul_lt_iff₀ (show 0 < val p (X.delta s) from hs),mul_one]
    rfl

theorem large_pair {r : ℝ} (X : Axis P F b) (p : Place F.K)
    (hu : U ⊆ P) (hr : 1 < r) (hc : r ≤ U.card) :
    ∃ s ∈ U ×ˢ U, 0 < X.radius p s ∧ ∀ t ∈ U ×ˢ U, X.radius p t ≤ X.radius p s := by
  have hh : 1 < U.card := by exact_mod_cast (hr.trans_le hc)
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hh
  have ht : (x,y) ∈ U ×ˢ U := mem_product.mpr ⟨hx,hy⟩
  obtain ⟨s,hs,hmax⟩ := exists_max_image _ (X.radius p) ⟨_,ht⟩
  refine ⟨s,hs,lt_of_lt_of_le ?_ (hmax _ ht),hmax⟩
  exact lt_of_le_of_ne zero_le ((val p).ne_zero_iff.mpr (X.delta_ne
    (mem_offDiag.mpr ⟨hu hx,hu hy,hne⟩ : (x,y) ∈ P.offDiag))).symm

/-- Minimal local ball with the required population. -/
theorem ball {r : ℝ} (X : Axis P F b) (p : Place F.K)
    (hu : U ⊆ P) (hr : 1 < r) (hc : r ≤ U.card) :
    ∃ Z : Axis P F b, r ≤ (Z.interior p U).card ∧
      ∀ i, Erdos89.freq (Z.interior p U) (Z.residue p) i < r := by
  let good := fun s => 0 < X.radius p s ∧
    r ≤ ((U.filter fun x => X.radius p (s.1,x) ≤ X.radius p s).card : ℝ)
  have hn : ((U ×ˢ U).filter good).Nonempty := by
    obtain ⟨s,hs,hp,hmax⟩ := X.large_pair p hu hr hc
    refine ⟨s,mem_filter.mpr ⟨hs,hp,?_⟩⟩
    rw [filter_true_of_mem (fun x hx => hmax (s.1,x) (mem_product.mpr ⟨(mem_product.mp hs).1,hx⟩))]
    exact hc
  obtain ⟨s,hs,hmin⟩ := exists_min_image _ (X.radius p) hn
  obtain ⟨Z,hz,hz'⟩ := X.scale_to p (mem_filter.mp hs).2.1
  refine ⟨Z,?_,?_⟩
  · simpa only [interior,hz] using (mem_filter.mp hs).2.2
  intro i
  by_contra! hh
  let D := (Z.interior p U).filter fun x => Z.residue p x = i
  have hd : D ⊆ Z.interior p U := filter_subset _ _
  have hd' : D ⊆ U := hd.trans (filter_subset _ _)
  obtain ⟨t,ht,hp,hmax⟩ := X.large_pair p (hd'.trans hu) hr hh
  obtain ⟨h₁,h₂⟩ := mem_product.mp ht
  have he : good t :=
    ⟨hp,le_trans hh (Nat.cast_le.mpr (card_le_card (show D ⊆ _ from
      fun x hx => mem_filter.mpr ⟨hd' hx,hmax _ (mem_product.mpr ⟨h₁,hx⟩)⟩)))⟩
  apply (hmin t (mem_filter.mpr ⟨product_subset_product hd' hd' ht,he⟩)).not_gt
  apply (hz' t).mp
  exact (red_iff (mem_filter.mp (hd h₂)).2 (mem_filter.mp (hd h₁)).2).mp
    ((mem_filter.mp h₂).2.trans (mem_filter.mp h₁).2.symm)

end Axis

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

set_option linter.unusedSectionVars false

variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}

/-- Allocate an overlapping family to disjoint parts. For each pair
one part avoids the other's original set. -/
theorem disjoint_parts (I : Finset α) (G : α → Finset ι) :
    ∃ D : α → Finset ι, (I : Set α).PairwiseDisjoint D ∧
      (∀ i ∈ I, D i ⊆ G i) ∧ (I.biUnion D) = I.biUnion G ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (D i) (G j) ∨ Disjoint (D j) (G i) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨G,by simp,fun _ _ => Subset.rfl,rfl,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨D,ho,hs,he,hp⟩ := ih
    let D' := Function.update D i (G i \ I.biUnion G)
    have h₁ : D' i = G i \ I.biUnion G := Function.update_self ..
    have h₂ {j} (hj : j ∈ I) : D' j = D j :=
      Function.update_of_ne (show j ≠ i from by rintro rfl; exact hi hj) ..
    have h₃ (j) (hj : j ∈ I) : Disjoint (D' i) (G j) := by
      rw [h₁]
      exact disjoint_left.mpr fun _ hx hy =>
        (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨j,hj,hy⟩)
    refine ⟨D',?_,?_,?_,?_⟩
    · rw [coe_insert]
      have hd : (I : Set α).PairwiseDisjoint D' := by
        intro j hj k hk h
        change Disjoint (D' j) (D' k)
        rw [h₂ hj,h₂ hk]
        exact ho hj hk h
      apply hd.insert
      intro j hj _
      rw [h₂ hj]
      exact (h₃ _ hj).mono_right (hs _ hj)
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [h₁]; exact sdiff_subset
      · rw [h₂ hj]; exact hs _ hj
    · have hh : I.biUnion D' = I.biUnion D := biUnion_congr rfl (fun j hj => h₂ hj)
      rw [biUnion_insert,biUnion_insert,hh,he,h₁,sdiff_union_self_eq_union]
    · intro j hj k hk hne
      rcases mem_insert.mp hj with rfl | hj'
      · exact Or.inl (h₃ _ ((mem_insert.mp hk).resolve_left hne.symm))
      rcases mem_insert.mp hk with rfl | hk
      · exact Or.inr (h₃ _ hj')
      rw [h₂ hj',h₂ hk]
      exact hp _ hj' _ hk hne

theorem quarter_cut (G : α → Finset ι) (I : Finset α)
    (hc : ∀ i ∈ I, 4*(G i).card ≤ (I.biUnion G).card) :
    ∃ J ⊆ I, (I.biUnion G).card ≤ 4*(J.biUnion G).card ∧
      2*(J.biUnion G).card ≤ (I.biUnion G).card := by
  let p := fun J : Finset α => (I.biUnion G).card ≤ 4*(J.biUnion G).card
  have hh : (I.powerset.filter p).Nonempty :=
    ⟨I,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,by unfold p; omega⟩⟩
  obtain ⟨J,hj,hmin⟩ := exists_min_image _ Finset.card hh
  obtain ⟨hs,hp⟩ := mem_filter.mp hj
  have he := mem_powerset.mp hs
  refine ⟨J,he,hp,?_⟩
  rcases J.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp
  have hn : ¬p (J.erase i) := fun h => (card_erase_lt_of_mem hi).not_ge
    (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans he),h⟩))
  have ht : (J.biUnion G).card ≤ (G i).card + ((J.erase i).biUnion G).card := by
    simpa only [← biUnion_insert,insert_erase hi] using card_union_le (G i) ((J.erase i).biUnion G)
  unfold p at hn
  have := hc _ (he hi)
  omega

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

set_option linter.unusedSectionVars false

variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}

theorem distinct_labels {D E : Finset ι} (f : ι → α)
    (h : ∀ i, 4*(E.filter (fun x => f x = i)).card ≤ E.card) :
    ∃ S ⊆ D, ∃ T ⊆ E, D.card ≤ 2*S.card ∧ E.card ≤ 4*T.card ∧
      ∀ x ∈ S, ∀ y ∈ T, f x ≠ f y := by
  let G := fun i => E.filter fun x => f x = i
  have he : (E.image f).biUnion G = E := by
    ext x
    exact ⟨fun h => by obtain ⟨_,_,hx⟩ := mem_biUnion.mp h;exact (mem_filter.mp hx).1,
      fun hx => mem_biUnion.mpr ⟨f x,mem_image_of_mem _ hx,mem_filter.mpr ⟨hx,rfl⟩⟩⟩
  obtain ⟨J,hj,h₁,h₂⟩ := quarter_cut G (E.image f) (by
    rw [he];exact fun i _ => h i)
  rw [he] at h₁ h₂
  have h₃ : J.biUnion G ⊆ E := biUnion_subset.mpr fun _ _ => filter_subset _ _
  have ht : ∀ x ∈ J.biUnion G, f x ∈ J := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hx).2.symm ▸ hi
  have hu : ∀ y ∈ E \ J.biUnion G, f y ∉ J := by
    intro y hy hi
    obtain ⟨hy,hh⟩ := mem_sdiff.mp hy
    exact hh (mem_biUnion.mpr ⟨_,hi,mem_filter.mpr ⟨hy,rfl⟩⟩)
  let S := D.filter fun x => f x ∈ J
  have hs : S ⊆ D := filter_subset _ _
  have hd := card_sdiff_add_card_eq_card hs
  have hv := card_sdiff_add_card_eq_card h₃
  by_cases hl : D.card ≤ 2*S.card
  · exact ⟨S,hs,_,sdiff_subset,hl,by omega,fun _ hx _ hy he =>
      hu _ hy (he ▸ (mem_filter.mp hx).2)⟩
  exact ⟨D \ S,sdiff_subset,_,h₃,by omega,h₁,fun _ hx _ hy he =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he.symm ▸ ht _ hy⟩)⟩

theorem large_one {D : Finset ι} (p : ι → Prop) [DecidablePred p] :
    ∃ S ⊆ D, D.card ≤ 2*S.card ∧ ((∀ x ∈ S, p x) ∨ ∀ x ∈ S, ¬ p x) := by
  have h := card_filter_add_card_filter_not (s := D) p
  by_cases hc : D.card ≤ 2*(D.filter p).card
  · exact ⟨_,filter_subset _ _,hc,Or.inl fun _ hx => (mem_filter.mp hx).2⟩
  exact ⟨D.filter (fun x => ¬p x),filter_subset _ _,by omega,
    Or.inr fun _ hx => (mem_filter.mp hx).2⟩

end Erdos89.Local

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

abbrev Pair (P : Finset ℂ) (F : StableField) := (b : Bool) → Axis P F b

namespace Pair

variable (X : Pair P F)

def product (p : Place F.K) (s : Segment) :=
  val p ((X false).delta s) * val p ((X true).delta s)

theorem both (p : Place F.K) (b : Bool) (s : Segment) :
    product X p s = val p ((X b).delta s) * val p ((X (!b)).delta s) := by
  cases b
  · rfl
  · exact mul_comm _ _

theorem product_eq (p : Place F.K) (hz : z ∈ all P) :
    product X p z.1 = product X p z.2 := by
  have hp : (X false).coeff (X false) (ofPair z) * (X true).coeff (X true) (ofPair z) = 1 := by
    apply Subtype.ext
    have hh := (X false).prod_slope (o := false) (X false) (X true) (X true)
      (unit_move _ hz) (freq_two _ hz)
    have hr (b) := div_self (X b).nz
    exact hh.trans (by rw [hr,hr,one_mul];rfl)
  have hs (b) : (X b).delta z.2 = (X b).coeff (X b) (ofPair z) * (X b).delta z.1 :=
    (X b).moved (o := false) (X b) hz
  unfold product
  rw [← map_mul,← map_mul,hs,hs,mul_mul_mul_comm,hp,one_mul]

def common (p : Place F.K) (S : Finset ℂ) :=
  S.filter fun x => ∀ b, val p ((X b).atPt x) ≤ 1

def bad (p : Place F.K) (S : Finset ℂ) := S \ common X p S

variable {X}

theorem common_iff : x ∈ common X p U ↔ x ∈ U ∧ ∀ b, val p ((X b).atPt x) ≤ 1 :=
  mem_filter

theorem bad_iff : x ∈ bad X p U ↔ x ∈ U ∧ ∃ b, 1 < val p ((X b).atPt x) := by
  simp only [bad,mem_sdiff,common_iff,not_and,not_forall,not_le]
  exact ⟨fun h => ⟨h.1,h.2 h.1⟩,fun h => ⟨h.1,fun _ => h.2⟩⟩

theorem within (h : U ⊆ common X p P) (b : Bool) : (X b).inside p U :=
  fun _ hx => (common_iff.mp (h hx)).2 b

theorem bound (h : U ⊆ common X p P) (b : Bool) {s : Segment}
    (hs : s ∈ U ×ˢ U) : val p ((X b).delta s) ≤ 1 :=
  (Valuation.map_sub _ _ _).trans (max_le
    (within h b _ (mem_product.mp hs).2) (within h b _ (mem_product.mp hs).1))

theorem product_le {s : Segment} (hs : s ∈ common X p P ×ˢ common X p P) :
    product X p s ≤ 1 :=
  mul_le_one₀ (bound Subset.rfl _ hs) zero_le (bound Subset.rfl _ hs)

theorem is_unit (b : Bool) (hz : z ∈ all P) (hu : z.2 ∈ common X p P ×ˢ common X p P)
    (hs : product X p z.1 = 1) : val p ((X b).delta z.2) = 1 := by
  have h := bound Subset.rfl b hu
  have ht := bound Subset.rfl (!b) hu
  rw [product_eq X p hz,both X p b] at hs
  exact le_antisymm h (hs.ge.trans (mul_le_of_le_one_right zero_le ht))

/-- A preliminary choice at one place. -/
structure Balanced (X : Pair P F) (p : Place F.K) : Prop where
  near : 16 * (bad X p P).card ≤ P.card
  small : ∀ b i, 16 * (((X b).interior p P).filter (fun x => (X b).residue p x = i)).card ≤ P.card

theorem Balanced.shrink (h : Balanced X p) (hu : U ⊆ common X p P) (b : Bool) (i) :
    16 * (U.filter (fun x => (X b).residue p x = i)).card ≤ P.card := by
  apply le_trans _ (h.small b i)
  gcongr
  exact fun _ hx => mem_filter.mpr ⟨(common_iff.mp (hu hx)).1,within hu b _ hx⟩

end Pair

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

namespace Pair

theorem balance (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hR : 4096 ≤ R) (hn : 16 < (P.card:ℝ))
    (h : Realization P F) (hp : M^50 ≤ (prime p:ℝ)) :
    ∃ X : Pair P F, Balanced X p := by
  have hr : 1 < (P.card:ℝ)/16 := by linarith
  have hc : (P.card:ℝ)/16 ≤ P.card := by linarith
  choose X hm hs using fun b =>
    (Axis.original h b).ball p (Subset.refl P) hr hc
  refine ⟨X,?_,?_⟩
  · let D := fun b => P \ (X b).interior p P
    have ht (b : Bool) : 32 * (D b).card ≤ P.card := by
      have hy := isolated_area (V := (X b).interior p P) a r (X b) hp sdiff_subset (filter_subset _ P)
        (U := D b) (fun _ hx => Axis.outside hx) ((X b).inside_interior p P)
      have hv : (32:ℝ) * (D b).card ≤ P.card := by
        have hu := a.rp
        apply le_of_mul_le_mul_right _ a.np
        have h' := mul_le_mul_of_nonneg_left (hm b)
          (show 0 ≤ R*(D b).card by positivity)
        have h'' := mul_le_mul_of_nonneg_right hR
          (show 0 ≤ (D b).card*(P.card:ℝ) by positivity)
        linarith only [hy,h',h'',sq_nonneg (P.card:ℝ)]
      exact_mod_cast hv
    have he : bad X p P ⊆ D false ∪ D true := by
      intro x hx
      obtain ⟨h₁,b,h₂⟩ := bad_iff.mp hx
      have h₃ : x ∈ D b := mem_sdiff.mpr ⟨h₁,fun h => h₂.not_ge (mem_filter.mp h).2⟩
      cases b
      · exact mem_union_left _ h₃
      · exact mem_union_right _ h₃
    have := (card_le_card he).trans (card_union_le ..)
    have := ht true
    have := ht false
    omega
  · intro b i
    have hh := hs b i
    unfold Erdos89.freq at hh
    have : (16:ℝ)*(((X b).interior p P).filter (fun x => (X b).residue p x = i)).card ≤
        P.card := by linarith only [hh]
    exact_mod_cast this

variable {X : Pair P F}

theorem Balanced.partner (h : Balanced X p) (hv : V ⊆ common X p P)
    (hl : P.card ≤ 4*V.card) (b : Bool) (U : Finset ℂ) :
    ∃ S ⊆ U, ∃ T ⊆ V, U.card ≤ 2*S.card ∧ V.card ≤ 4*T.card ∧
      ∀ x ∈ S, ∀ y ∈ T, 1 ≤ val p ((X b).atPt y - (X b).atPt x) := by
  have ht (i) : 4*(V.filter fun x => (X b).residue p x = i).card ≤ V.card := by
    have := h.shrink hv b i
    omega
  obtain ⟨S,hs,T,ht,ha,hc,he⟩ := distinct_labels (D := U) _ ht
  refine ⟨S,hs,T,ht,ha,hc,?_⟩
  intro x hx y hy
  have hh := within hv b y (ht hy)
  rcases le_or_gt (val p ((X b).atPt x)) 1 with hi|hi
  · exact le_of_not_gt fun h => he _ hx _ hy (((red_iff hh hi).mpr h).symm)
  · rw [(val p).map_sub_eq_of_lt_right (hh.trans_lt hi)]
    exact hi.le

theorem Balanced.out_partner (h : Balanced X p) (hu : U ⊆ bad X p P)
    (hv : V ⊆ common X p P) (hl : P.card ≤ 2*V.card) :
    ∃ S ⊆ U, ∃ T ⊆ V, U.card ≤ 4*S.card ∧ P.card ≤ 8*T.card ∧
      (∀ s ∈ S ×ˢ T, 1 < product X p s) ∧
      ∃ b, (∀ x ∈ S, 1 < val p ((X b).atPt x)) ∧ (X b).inside p T := by
  have hh : ∃ b, ∃ D ⊆ U, U.card ≤ 2*D.card ∧ ∀ x ∈ D, 1 < val p ((X b).atPt x) := by
    obtain ⟨D,hd,hl,hf⟩ := large_one (D := U) fun x => 1 < val p ((X false).atPt x)
    rcases hf with hf|hf
    · exact ⟨false,D,hd,hl,hf⟩
    refine ⟨true,D,hd,hl,?_⟩
    intro x hx
    obtain ⟨b,hb⟩ := (bad_iff.mp (hu (hd hx))).2
    cases b
    · exact (hf x hx hb).elim
    · exact hb
  obtain ⟨b,D,hd,hd',hd''⟩ := hh
  obtain ⟨S,hs,T,ht,ha,hc,he⟩ := h.partner hv (by omega) (!b) D
  refine ⟨S,hs.trans hd,T,ht,by omega,by omega,?_,b,fun _ hx => hd'' _ (hs hx),
    within (ht.trans hv) b⟩
  intro s hst
  obtain ⟨hx,hy⟩ := mem_product.mp hst
  rw [both X p b,(X b).outer (hd'' _ (hs hx)) (within hv b _ (ht hy))]
  exact one_lt_mul_of_lt_of_le (hd'' _ (hs hx)) (he _ hx _ hy)

end Pair

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

variable {ps : α → Place F.K} {axes : α → Pair P F} {D' : α → Finset ℂ}

theorem area_charge (a : Stage P C H R Y J N K Q Z)
    {D U V : α → Finset ℂ} (hc : ∀ i ∈ I, (D i).card ≤ 4*(U i).card)
    (hd : ∀ i ∈ I, P.card ≤ 8*(V i).card)
    (he : R * ∑ i ∈ I, (((U i).card:ℝ)*(V i).card) < 3*(P.card:ℝ)^2) :
    R * ((I.biUnion D).card:ℝ) < 96 * P.card := by
  have hr := a.rp
  have hn := a.np
  apply lt_of_mul_lt_mul_right _ hn.le
  rw [mul_assoc]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr card_biUnion_le) hn.le) hr.le)
  rw [Nat.cast_sum,sum_mul]
  have hh : ∑ i ∈ I, ((D i).card:ℝ)*P.card ≤
      32 * ∑ i ∈ I, (((U i).card:ℝ)*(V i).card) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have h₁ : ((D i).card:ℝ) ≤ 4*(U i).card := by exact_mod_cast hc _ hi
    have h₂ : (P.card:ℝ) ≤ 8*(V i).card := by exact_mod_cast hd _ hi
    exact (mul_le_mul h₁ h₂ hn.le (by positivity)).trans_eq (by ring)
  linarith only [mul_le_mul_of_nonneg_left hh hr.le,he]

namespace Pair

theorem inside_avoid {S : Finset ℂ} {X : Pair P F} (hs : S ⊆ P)
    (h : Disjoint S (bad X p P)) : S ⊆ common X p P := by
  intro x hx
  exact of_not_not fun he => disjoint_left.mp h hx (mem_sdiff.mpr ⟨hs hx,he⟩)

def removed (P : Finset ℂ) (I : Finset α) (ps : α → Place F.K) (axes : α → Pair P F) :=
  I.biUnion fun i => bad (axes i) (ps i) P

theorem integral_loss (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hi : (I.card:ℝ) ≤ N) (hp : ∀ i ∈ I, M^50 ≤ (prime (ps i):ℝ))
    (hh : ∀ i ∈ I, Balanced (axes i) (ps i))
    (hc : P.card ≤ 2*(P \ removed P I ps axes).card) :
    R * ((removed P I ps axes).card:ℝ) < 96 * P.card := by
  let G := fun i => bad (axes i) (ps i) P
  let V := P \ removed P I ps axes
  have ht (i) (hi : i ∈ I) : V ⊆ common (axes i) (ps i) P :=
    inside_avoid sdiff_subset (disjoint_left.mpr (fun _ hx hy =>
      (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,hi,hy⟩)))
  obtain ⟨D,ho,hs,he,hd⟩ := disjoint_parts I G
  choose! U h₁ T h₂ h₃ h₄ ha hb using fun i hi =>
    (hh i hi).out_partner (hs i hi) (ht i hi) hc
  have hu (i) (hi : i ∈ I) : U i ⊆ P := ((h₁ i hi).trans (hs i hi)).trans sdiff_subset
  have hv (i) (hi : i ∈ I) : T i ⊆ P := (h₂ i hi).trans sdiff_subset
  have hl (i) (hi : i ∈ I) (j) (hj : j ∈ I) (hx : Disjoint (D j) (G i))
      {s : Segment} (hs : s ∈ U j ×ˢ T j) : product (axes i) (ps i) s ≤ 1 :=
    product_le (product_subset_product
      (inside_avoid (hu j hj) (hx.mono_left (h₁ j hj))) ((h₂ j hj).trans (ht i hi)) hs)
  have hf : Exterior P F I U T M := by
    refine ⟨⟨hu,hv,ho.mono_on (fun i hi => h₁ i hi),?_⟩,?_⟩
    · intro i hi j hj z hz hx hy
      by_contra hne
      rcases hd i hi j hj hne with ht|ht
      · have he' := hl j hj i hi ht hx
        rw [product_eq _ _ hz] at he'
        exact (ha _ hj _ hy).not_ge he'
      · have he' := hl i hi j hj ht hy
        rw [← product_eq _ _ hz] at he'
        exact (ha _ hi _ hx).not_ge he'
    · intro i hi
      obtain ⟨b,hb⟩ := hb _ hi
      exact ⟨ps i,b,axes i b,hp i hi,hb⟩
  have hy := area_charge a h₃ h₄ (hf.area a r hi)
  rw [he] at hy
  exact hy

end Pair

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

variable {ps : α → Place F.K} {axes : α → Pair P F} {D' : α → Finset ℂ}

namespace Pair

theorem integral_all (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hR : 4096 ≤ R) (hi : (I.card:ℝ) ≤ N) (hp : ∀ i ∈ I, M^50 ≤ (prime (ps i):ℝ))
    (hh : ∀ i ∈ I, Balanced (axes i) (ps i)) :
    R * ((removed P I ps axes).card:ℝ) < 96 * P.card := by
  induction I using Finset.induction_on with
  | empty => simpa [removed] using a.np
  | @insert i I h ih =>
    have hc := ih ((Nat.cast_le.mpr (card_le_card (subset_insert i I))).trans hi)
      (fun _ hj => hp _ (mem_insert_of_mem hj)) (fun _ hj => hh _ (mem_insert_of_mem hj))
    have hl : 16*(removed P I ps axes).card ≤ P.card := by
      have : (16:ℝ)*(removed P I ps axes).card ≤ P.card := by
        linarith only [hc,a.np,mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg
          (removed P I ps axes).card)]
      exact_mod_cast this
    apply integral_loss a r hi hp hh
    have ht := (hh i (mem_insert_self ..)).near
    have he : (removed P (insert i I) ps axes).card ≤
        (bad (axes i) (ps i) P).card + (removed P I ps axes).card := by
      unfold removed;rw [biUnion_insert];exact card_union_le ..
    have := card_le_card_sdiff_add_card (s := P) (t := removed P (insert i I) ps axes)
    omega

theorem integral (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hR : 4096 ≤ R) (hi : (I.card:ℝ) ≤ N) (hp : ∀ i ∈ I, M^50 ≤ (prime (ps i):ℝ))
    (hh : ∀ i ∈ I, Balanced (axes i) (ps i)) :
    ∃ S ⊆ P, R*((P \ S).card:ℝ) < 96 * P.card ∧ P.card ≤ 2*S.card ∧
      ∀ i ∈ I, S ⊆ common (axes i) (ps i) P := by
  have hc := integral_all a r hR hi hp hh
  refine ⟨P \ removed P I ps axes,sdiff_subset,?_,?_,?_⟩
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (card_le_card (show P \ (P \ removed P I ps axes) ⊆ removed P I ps axes by
        intro x hx
        exact of_not_not (fun h => (mem_sdiff.mp hx).2
          (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩))))) a.rp.le) hc
  · have hn : 2*(removed P I ps axes).card ≤ P.card := by
      have : (2:ℝ)*(removed P I ps axes).card ≤ P.card := by
        linarith only [hc,a.np,mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg
          (removed P I ps axes).card)]
      exact_mod_cast this
    have := card_le_card_sdiff_add_card (s := P) (t := removed P I ps axes)
    omega
  · intro i hm
    exact inside_avoid sdiff_subset (disjoint_left.mpr (fun _ hx hy =>
      (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,hm,hy⟩)))

end Pair

end Erdos89.FinitePlace

end
