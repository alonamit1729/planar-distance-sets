module

public import Erdos89.EveryPlace

@[expose] public section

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

/-- Remove a maximal disjoint family of forbidden subsets. This lets
the comparison test run once on the family, with no sequential loss. -/
theorem pack_forbidden (hP : 0 < P.card) (hu : U ⊆ P) (hJ : 0 ≤ J)
    (q : Finset ℂ → Prop) (hc : ∀ D ⊆ U, q D → (P.card:ℝ) ≤ J*D.card) :
    ∃ L : Finset (Finset ℂ), (L.card:ℝ) ≤ J ∧
      (L:Set (Finset ℂ)).PairwiseDisjoint id ∧ (∀ D ∈ L, D ⊆ U ∧ q D) ∧
      ∀ D ⊆ U \ L.biUnion id, ¬ q D := by
  let p := fun L : Finset (Finset ℂ) =>
    (L:Set (Finset ℂ)).PairwiseDisjoint id ∧ ∀ D ∈ L, q D
  have hn : (U.powerset.powerset.filter p).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [p]⟩⟩
  obtain ⟨L,hL,hmax⟩ := exists_max_image _ Finset.card hn
  obtain ⟨hs,ho,hq⟩ := mem_filter.mp hL
  have hd : ∀ D ∈ L, D ⊆ U := fun _ h => mem_powerset.mp (mem_powerset.mp hs h)
  have hp : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hP
  refine ⟨L,?_,ho,fun _ hx => ⟨hd _ hx,hq _ hx⟩,?_⟩
  · apply le_of_mul_le_mul_right _ hp
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (sum_le_sum (fun i (hi : i ∈ L) => hc i (hd _ hi) (hq _ hi)))
    rw [← mul_sum,← Nat.cast_sum]
    apply mul_le_mul_of_nonneg_left _ hJ
    apply Nat.cast_le.mpr
    rw [show (∑ i ∈ L, i.card) = (L.biUnion id).card from (card_biUnion ho).symm]
    exact card_le_card ((biUnion_subset.mpr hd).trans hu)
  · intro D he h
    have he' : D ⊆ U := he.trans sdiff_subset
    have h₁ : ∀ E ∈ L, Disjoint D E := fun _ hx => disjoint_left.mpr fun x hm hy =>
      (mem_sdiff.mp (he hm)).2 (mem_biUnion.mpr ⟨_,hx,hy⟩)
    have h₂ : D ∉ L := by
      intro hh
      have hm := hc _ he' h
      rw [disjoint_self.mp (h₁ _ hh),bot_eq_empty,card_empty,Nat.cast_zero,mul_zero] at hm
      exact hp.not_ge hm
    have h₃ : insert D L ∈ U.powerset.powerset.filter p := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_powerset.mpr he')
        (mem_powerset.mp hs)),?_,?_⟩
      · rw [coe_insert]
        exact ho.insert (fun _ hx _ => h₁ _ hx)
      · intro E hE
        rcases mem_insert.mp hE with rfl|he
        · exact h
        · exact hq _ he
    have hm := hmax _ h₃
    rw [card_insert_of_notMem h₂] at hm
    omega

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

variable {ps : α → Place F.K} {axes : α → Pair P F} {D' : α → Finset ℂ}

namespace Pair

variable {X : Pair P F}

theorem Balanced.fixed_partner (h : Balanced X p) (hu : U ⊆ common X p P)
    (hl : 3*P.card ≤ 4*U.card) (hv : V ⊆ U) (b : Bool) (i : Res p)
    (hc : ∀ x ∈ V, (X b).residue p x = i) :
    ∃ S ⊆ V, ∃ T ⊆ U, V.card ≤ 2*S.card ∧ P.card ≤ 8*T.card ∧
      (X b).Normal p S T ∧ ∀ s ∈ S ×ˢ T, product X p s = 1 := by
  let D := U.filter fun y => ¬ (X b).residue p y = i
  have hd : D ⊆ U := filter_subset _ _
  have hh : P.card ≤ 2*D.card := by
    have := h.shrink hu b i
    have := card_filter_add_card_filter_not (s := U) (fun x => (X b).residue p x = i)
    unfold D
    omega
  obtain ⟨S,hs,T,ht,he,hm,hn⟩ := h.partner (hd.trans hu) (by omega) (!b) V
  have hl' := union_subset (hs.trans hv) (ht.trans hd)
  have hs' : S ×ˢ T ⊆ U ×ˢ U := product_subset_product (hs.trans hv) (ht.trans hd)
  have hu' := within hu b
  have ha : (X b).units p (S ×ˢ T) := by
    intro s hst
    obtain ⟨hx,hy⟩ := mem_product.mp hst
    exact hu'.unit (hv (hs hx)) (hd (ht hy)) (fun h =>
      (mem_filter.mp (ht hy)).2 (h.symm.trans (hc _ (hs hx))))
  refine ⟨S,hs,T,ht.trans hd,he,by omega,⟨within (hl'.trans hu) b,ha⟩,?_⟩
  intro s hst
  rw [both X p b,ha s hst,one_mul]
  exact le_antisymm (bound hu _ (hs' hst))
    (hn _ (mem_product.mp hst).1 _ (mem_product.mp hst).2)

theorem clean (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hp : ∀ i ∈ I, M^50 ≤ (prime (ps i):ℝ))
    (hh : ∀ i ∈ I, Balanced (axes i) (ps i))
    (hu : U ⊆ P) (hl : 3*P.card ≤ 4*U.card)
    (hs : ∀ i ∈ I, U ⊆ common (axes i) (ps i) P) :
    ∃ S ⊆ U, R*((U \ S).card:ℝ) < 96*P.card ∧
      ∀ i ∈ I, ∀ b t, Erdos89.freq S ((axes i b).residue (ps i)) t * J < P.card := by
  let q := fun D : Finset ℂ => (P.card:ℝ) ≤ J*D.card ∧
    ∃ i ∈ I, ∃ b t, ∀ x ∈ D, (axes i b).residue (ps i) x = t
  obtain ⟨L,hL,ho,hd,he⟩ := pack_forbidden a.nonempty hu a.jp.le q (fun _ _ h => h.1)
  have hc : ∀ D ∈ L, ∃ S ⊆ D, ∃ T ⊆ U, D.card ≤ 2*S.card ∧ P.card ≤ 8*T.card ∧
      ∃ (p : Place F.K) (b : Bool) (A : Axis P F b), M^50 ≤ (prime p:ℝ) ∧ A.Normal p S T ∧
      (∀ x ∈ S, ∀ y ∈ S, A.residue p x = A.residue p y) ∧
      ∀ z ∈ all P, z.1 ∈ S ×ˢ T → z.2 ∈ U ×ˢ U → val p (A.delta z.2) = 1 := by
    intro D h
    obtain ⟨hD,_,i,hi,b,t,ht⟩ := hd D h
    obtain ⟨S,hs',T,ht',hx,hy,hn,hp'⟩ :=
      (hh i hi).fixed_partner (hs i hi) hl hD b t ht
    refine ⟨S,hs',T,ht',hx,hy,ps i,b,axes i b,hp i hi,hn,
      fun _ hu _ hv => (ht _ (hs' hu)).trans (ht _ (hs' hv)).symm,?_⟩
    exact fun _ hz h₁ h₂ => is_unit b hz (product_subset_product (hs i hi) (hs i hi) h₂)
      (hp' _ h₁)
  choose! S h₁ T h₂ h₃ h₄ h₅ using hc
  have hu' : ∀ i ∈ L, S i ⊆ U := fun i hi => (h₁ i hi).trans (hd _ hi).1
  have hb : R * ∑ i ∈ L, (((S i).card:ℝ)*(T i).card) < (P.card:ℝ)^2 := by
    apply small_family (F := F) a r hL
    · intro i hi j hj hne
      exact disjoint_product.mpr (Or.inl ((ho hi hj hne).mono (h₁ i hi) (h₁ j hj)))
    · exact fun i hi => (hu' i hi).trans hu
    · exact fun i hi => (h₂ i hi).trans hu
    · intro i hi
      obtain ⟨p,b,A,hp,hn,ht,hg⟩ := h₅ i hi
      exact ⟨p,b,A,hp,hn,ht,fun j hj => ⟨A,fun z hz hsrc htgt =>
        hg z hz hsrc (product_subset_product (hu' j hj) (h₂ j hj) htgt)⟩⟩
  have hc' := area_charge (D := id) (U := S) a
    (fun D h => (h₃ D h).trans (Nat.mul_le_mul_right _ (by decide))) h₄
    (hb.trans_le (by nlinarith [sq_nonneg (P.card:ℝ)]))
  refine ⟨U \ L.biUnion id,sdiff_subset,?_,?_⟩
  · apply lt_of_le_of_lt _ hc'
    apply mul_le_mul_of_nonneg_left _ a.rp.le
    apply Nat.cast_le.mpr
    exact card_le_card (fun _ hx => of_not_not fun h => (mem_sdiff.mp hx).2
      (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩))
  · intro i hi b t
    by_contra! h
    rw [mul_comm] at h
    exact he _ (filter_subset ..) ⟨h,i,hi,b,t,fun _ hx => (mem_filter.mp hx).2⟩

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

/-- One normalization for the entire retained set at every supplied place. -/
structure Normalized (P S : Finset ℂ) (I : Finset α) (ps : α → Place F.K)
    (axes : α → Pair P F) (J : ℝ) : Prop where
  sub : S ⊆ P
  bounded : ∀ i ∈ I, S ⊆ Pair.common (axes i) (ps i) P
  diffuse : ∀ i ∈ I, ∀ b t, Erdos89.freq S ((axes i b).residue (ps i)) t * J < P.card

theorem Normalized.mono {S S' : Finset ℂ} (h : Normalized P S I ps axes J) (hs : S' ⊆ S) :
    Normalized P S' I ps axes J where
  sub := hs.trans h.sub
  bounded i hi := hs.trans (h.bounded i hi)
  diffuse i hi b t := by
    by_cases hj : 0 ≤ J
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))) hj) (h.diffuse i hi b t)
    · have hh := h.diffuse i hi b t
      rcases P.eq_empty_or_nonempty with hp|hp
      · have he : S = ∅ := by simpa [hp] using h.sub
        simp [he,hp,Erdos89.freq] at hh
      · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge hj))
          (Nat.cast_pos.mpr (card_pos.mpr hp))

/-- Proposition 12.1 with explicit dependence on the parameters in the
rectangle bound. The loss and the class bound hold simultaneously. -/
theorem normalize_places (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hR : 4096 ≤ R) (h : Realization P F) (hi : (I.card:ℝ) ≤ N)
    (hp : ∀ i ∈ I, M^50 ≤ (prime (ps i):ℝ)) :
    ∃ (S : Finset ℂ) (axes : α → Pair P F),
      R*((P \ S).card:ℝ) < 192*P.card ∧ Normalized P S I ps axes J := by
  have hn : 16 < (P.card:ℝ) := by linarith [r.ble,r.top,a.cap]
  let _ : Nonempty (Pair P F) := ⟨Axis.original h⟩
  choose! X hx using fun i hi => Pair.balance a r hR hn h (hp i hi)
  obtain ⟨U,hu,h₁,_,h₂⟩ := Pair.integral a r hR hi hp hx
  have hl : 3*P.card ≤ 4*U.card := by
    have ht : 4*(P \ U).card ≤ P.card := by
      have : (4:ℝ)*(P \ U).card ≤ P.card := by
        linarith only [h₁,a.np,mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (P \ U).card)]
      exact_mod_cast this
    have := card_sdiff_add_card_eq_card hu
    omega
  obtain ⟨S,hs,h₃,h₄⟩ := Pair.clean a r hp hx hu hl h₂
  refine ⟨S,X,?_,hs.trans hu,fun _ hm => hs.trans (h₂ _ hm),h₄⟩
  have he : (P \ S).card = (P \ U).card + (U \ S).card := by
    have := card_sdiff_add_card_eq_card hu
    have := card_sdiff_add_card_eq_card hs
    have := card_sdiff_add_card_eq_card (hs.trans hu)
    omega
  rw [he,Nat.cast_add,mul_add]
  linarith only [h₁,h₃]

end Erdos89.FinitePlace

end
