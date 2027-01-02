module

public import Erdos89.LevelLists

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
set_option linter.unusedSectionVars false

variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}

open NumberField IsDedekindDomain
variable {ps : ι → Place F.K}

def Covers (X : Axis P F b) (ps : ι → Place F.K) (I : Finset ι) :=
  ∀ s ∈ P.offDiag, ∀ p ∈ P.offDiag,
    (∀ i ∈ I, val (ps i) (X.delta s) = val (ps i) (X.delta p)) →
    ∃ a : 𝓞 F.K, algebraMap _ F.K a = X.delta s / X.delta p

lemma cover_all (X : Axis P F b) : ∃ I : Finset (Place F.K), Covers X id I := by
  let T (z : Comparison) := HeightOneSpectrum.Support (𝓞 F.K) (X.delta z.1 / X.delta z.2)
  have hf (z : Comparison) : (T z).Finite := HeightOneSpectrum.Support.finite .. 
  let I := (P.offDiag ×ˢ P.offDiag).biUnion fun z => (hf z).toFinset
  refine ⟨I,?_⟩
  intro s hs p hp h
  have he (v : Place F.K) : val v (X.delta s / X.delta p) ≤ 1 := by
    by_contra! h'
    have hv : v ∈ I := mem_biUnion.mpr
      ⟨(s,p),mem_product.mpr ⟨hs,hp⟩,(Set.Finite.mem_toFinset _).mpr h'⟩
    have he : val v (X.delta s) = val v (X.delta p) := h _ hv
    rw [map_div₀,he, div_self (val_ne X v hp)] at h'
    exact lt_irrefl _ h'
  exact HeightOneSpectrum.mem_integers_of_valuation_le_one (R:=𝓞 F.K) F.K _ he

def unitLimit (F : StableField) := (2*exp 1+1)^Module.finrank ℚ F.K

lemma unitLimit_pos (F : StableField) : 0 < unitLimit F := by unfold unitLimit; positivity

lemma ratio_count (h : Covers X ps I) (hd : D ⊆ P.offDiag)
    (hf : ∀ s ∈ D, ∀ p ∈ D, ∀ i ∈ I, val (ps i) (X.delta s) = val (ps i) (X.delta p))
    (he : ∀ s ∈ D, ∀ p ∈ D, archVector X s = archVector X p) :
    ((D.image X.delta).card:ℝ) ≤ unitLimit F := by
  obtain rfl|⟨p,hp⟩ := eq_empty_or_nonempty D
  · rw [image_empty,card_empty,Nat.cast_zero]; exact (unitLimit_pos _).le
  have hs : D.image X.delta ⊆ (Lattice.box F.K (exp 1)).image
      (fun u => algebraMap _ F.K u * X.delta p) := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha⟩ := h _ (hd hs) _ (hd hp) (hf s hs p hp)
    refine mem_image.mpr ⟨a,Lattice.mem_box.mpr ?_,?_⟩
    · intro σ
      change ‖σ (algebraMap _ F.K a)‖ ≤ _
      rw [ha]
      exact embedding_ratio X (hd hs) (hd hp) (he s hs p hp) σ
    · rw [ha,div_mul_cancel₀ _ (X.delta_ne (hd hp))]
  exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans
    (Lattice.card_box _ (by positivity))

lemma vector_count (h : Covers X ps I) (hd : D ⊆ P.offDiag)
    (hf : ∀ s ∈ D, ∀ p ∈ D, ∀ i ∈ I, val (ps i) (X.delta s) = val (ps i) (X.delta p))
    (he : ∀ s ∈ D, ∀ p ∈ D, archVector X s = archVector X p) :
    ((D.image vec).card:ℝ) ≤ unitLimit F := by
  apply le_trans _ (ratio_count h hd hf he)
  apply Nat.cast_le.mpr
  apply Classes.image_refine
  intro s hs p hp he
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp (hd hs)
  obtain ⟨h₃,h₄,_⟩ := mem_offDiag.mp (hd hp)
  have he' := congrArg (fun x : F.K => (x:ℂ)) he
  change (↑(X.atPt s.2 - X.atPt s.1) : ℂ) = (↑(X.atPt p.2 - X.atPt p.1) : ℂ) at he'
  rw [X.sub _ h₂ _ h₁,X.sub _ h₄ _ h₃] at he'
  have hm := mul_left_cancel₀ X.nz he'
  cases b
  · exact hm
  · exact (starRingEnd ℂ).injective hm
end Erdos89.Levels

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
set_option linter.unusedSectionVars false

variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}

open NumberField IsDedekindDomain
variable {ps : ι → Place F.K}

variable {T₀ : Finset ι}

/-- Count displacements using three simultaneous bounds: orders on the
small places, orders per length elsewhere, and Archimedean sizes. -/
theorem vectors (h : Covers X ps T₀) (hi : T₀ ⊆ I ∪ O) (hd : D ⊆ P.offDiag)
    (h₁ : ((D.image (Classes.valuations X ps I)).card:ℝ) ≤ u)
    (h₂ : Classes.PerLength D (Classes.valuations X ps O) v)
    (h₃ : ((D.image (archVector X)).card:ℝ) ≤ d) :
    ((D.image vec).card:ℝ) ≤ distinctDistances P * (v*(u*(d*unitLimit F))) := by
  have hu := (Nat.cast_nonneg _).trans h₁
  have hd' := (Nat.cast_nonneg _).trans h₃
  have hv := (Nat.cast_nonneg _).trans (h₂ ∅ (empty_subset _) 0 (by simp))
  have hL : ((D.image lengthOf).card:ℝ) ≤ distinctDistances P :=
    Nat.cast_le.mpr (card_le_card (image_subset_image hd))
  have hh := unitLimit_pos F
  apply Spatial.image_by _ hL (by positivity)
  intro B hb he
  have hB : ((B.image (Classes.valuations X ps O)).card:ℝ) ≤ v := by
    obtain rfl|⟨s,hs⟩ := eq_empty_or_nonempty B
    · simp [hv]
    exact h₂ B hb _ (fun p hp => he p hp s hs)
  apply Spatial.image_by _ hB (by positivity)
  intro C hc hco
  have hC := (Nat.cast_le.mpr (card_le_card (image_subset_image (hc.trans hb)))).trans h₁
  apply Spatial.image_by _ hC (by positivity)
  intro E he hei
  have hE := (Nat.cast_le.mpr (card_le_card (image_subset_image (he.trans (hc.trans hb))))).trans h₃
  apply Spatial.image_by _ hE hh.le
  intro W hw hw'
  apply vector_count h (hw.trans (he.trans (hc.trans (hb.trans hd)))) _ hw'
  intro s hs p hp i hi'
  rcases mem_union.mp (hi hi') with hm|hm
  · exact congrFun (hei _ (hw hs) _ (hw hp)) ⟨i,hm⟩
  exact congrFun (hco _ (he (hw hs)) _ (he (hw hp))) ⟨i,hm⟩

lemma labels_lower {α β : Type*} [DecidableEq β] {A : Finset α} {J : Finset β} {f : α → β}
    (h : ∀ i ∈ J, u ≤ freq A f i) : J.card*u ≤ (A.card:ℝ) := by
  have he : J ⊆ J ∪ A.image f := subset_union_left
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum h).trans ((sum_le_sum_of_subset_of_nonneg he
    (fun _ _ _ => Nat.cast_nonneg _)).trans_eq (freq_sum (fun x hx =>
      mem_union_right _ (mem_image_of_mem _ hx))))

lemma many_steps (hs : ∀ x ∈ V, ∀ y ∈ V,
      P.card/2 ≤ ((P.filter fun z => (x,z) ∈ D ∧ (y,z) ∈ D).card:ℝ)) :
    ((V - V).card:ℝ)*P.card ≤ 2*((D.image vec).card:ℝ)^2 := by
  let S := D.image vec
  have hf (w) (hw : w ∈ V - V) : P.card/2 ≤ freq (S ×ˢ S) vec w := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hw
    apply (hs _ hx _ hy).trans
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun z => (z-x,z-y))
    · intro z hz
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem vec h₁,mem_image_of_mem vec h₂⟩,
        by simp [vec]⟩
    · exact fun _ _ _ _ h => sub_left_inj.mp (congrArg Prod.fst h)
  have he := labels_lower hf
  rw [card_product,Nat.cast_mul] at he
  unfold S at he
  linarith

lemma neighbor_subset (P : Finset ℂ) (D : Finset Segment) :
    ∃ V ⊆ P, ((P \ V).card:ℝ)*P.card ≤ 4*((P ×ˢ P \ D).card:ℝ) ∧
      ((V - V).card:ℝ)*P.card ≤ 2*((D.image vec).card:ℝ)^2 := by
  let B := P ×ˢ P \ D
  let V := P.filter fun x => freq B Prod.fst x ≤ (P.card:ℝ)/4
  have h (x) (hx : x ∈ P \ V) : (P.card:ℝ)/4 ≤ freq B Prod.fst x :=
    le_of_not_ge fun h' => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h'⟩)
  refine ⟨V,filter_subset ..,by change _ ≤ 4*(B.card:ℝ); linarith [labels_lower h],many_steps ?_⟩
  intro x hx y hy
  let W := P.filter fun z => (x,z) ∈ D ∧ (y,z) ∈ D
  have hb (x) (hx : x ∈ V) (A : Finset ℂ) (ha : A ⊆ P \ W)
      (he : ∀ z ∈ A, (x,z) ∉ D) : (A.card:ℝ) ≤ P.card/4 := by
    obtain ⟨hx,hg⟩ := mem_filter.mp hx
    apply le_trans _ hg
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun z => (x,z))
    · exact fun z hz => mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨mem_product.mpr ⟨hx,(mem_sdiff.mp (ha hz)).1⟩,he z hz⟩,rfl⟩
    · exact fun _ _ _ _ h => congrArg Prod.snd h
  have he : ((P \ W).card:ℝ) ≤ P.card/4 + P.card/4 := by
    apply Classes.card_or (fun z => (x,z) ∉ D) (fun z => (y,z) ∉ D) _ (hb _ hx) (hb _ hy)
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    exact not_and_or.mp (fun h => hz' (mem_filter.mpr ⟨hz,h⟩))
  have hv : ((P \ W).card:ℝ) + W.card = P.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show W ⊆ P from filter_subset ..)
  change _ ≤ (W.card:ℝ)
  linarith
end Erdos89.Levels

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
set_option linter.unusedSectionVars false

variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}

open NumberField IsDedekindDomain
variable {ps : ι → Place F.K}

variable {T₀ : Finset ι} {L₁ L₂ L₃ : ℝ}

lemma loss_inter {α : Type} [DecidableEq α] {A B C D : Finset α}
    (ha : ((A \ B).card:ℝ) ≤ u) (hb : B ⊆ C) (hc : ((C \ D).card:ℝ) ≤ v) :
    ((A \ (B ∩ D)).card:ℝ) ≤ u+v := by
  apply Small.loss_trans ha
  rw [sdiff_inter_self_left]
  exact (Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff hb (Subset.refl _)))).trans hc

theorem doubling_step (h : Covers X ps T₀) (hi : T₀ ⊆ I ∪ O)
    (hl : Lists X ps I D B) (hB : 1 ≤ B) (h₁ : ((P.offDiag \ D).card:ℝ) ≤ L₁)
    (hs : Small.MostlyFixed X ps I P.offDiag L₂ d) (hM : 1 ≤ M) (hi' : (I.card:ℝ) ≤ M)
    (ho : Classes.PerLength E (Classes.valuations X ps O) v)
    (he : E ⊆ P.offDiag) (h₃ : ((P ×ˢ P \ E).card:ℝ) ≤ L₃) :
    ∃ V ⊆ P, ((P \ V).card:ℝ)*P.card ≤ 4*(L₃+(L₁+L₂)) ∧
      ((V - V).card:ℝ)*P.card ≤
        2*(distinctDistances P * (v*(Small.patternLimit M d B *
          (B^(Module.finrank ℚ F.K)*unitLimit F))))^2 := by
  obtain ⟨W,hw,h₂,hcount⟩ := hs.patterns hB hM hi' hl.finite
  let A := E ∩ (D ∩ W)
  have hA : A ⊆ E := inter_subset_left
  have hD : A ⊆ D ∩ W := inter_subset_right
  have hm := loss_inter h₃ he (loss_inter h₁ hl.off h₂)
  have ha := vectors h hi (hA.trans he)
    ((Nat.cast_le.mpr (card_le_card (image_subset_image hD))).trans hcount)
    (ho.sub hA) (hl.sub (hD.trans inter_subset_left)).arch
  obtain ⟨V,hv,h₁,h₂⟩ := neighbor_subset P A
  exact ⟨V,hv,h₁.trans (mul_le_mul_of_nonneg_left hm (by norm_num)),
    h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ha _) (by norm_num))⟩

lemma sdiff_prod (hu : U ⊆ P) :
    ((P ×ˢ P \ U ×ˢ U).card:ℝ) ≤ 2*P.card*((P \ U).card:ℝ) := by
  have h₁ : (P ×ˢ P \ U ×ˢ U).card + (U ×ˢ U).card = (P ×ˢ P).card :=
    card_sdiff_add_card_eq_card (product_subset_product hu hu)
  have h₂ := card_sdiff_add_card_eq_card hu
  have h₃ : (P ×ˢ P \ U ×ˢ U).card ≤ 2*P.card*(P \ U).card := by
    rw [card_product,card_product] at h₁
    nlinarith
  exact_mod_cast h₃

lemma sdiff_prod_add (hu : U ⊆ P) (he : ((U ×ˢ U \ E).card:ℝ) ≤ d)
    (hl : ((P \ U).card:ℝ) ≤ u) :
    ((P ×ˢ P \ E).card:ℝ) ≤ 2*P.card*u + d :=
  Small.loss_trans ((sdiff_prod hu).trans (mul_le_mul_of_nonneg_left hl (by positivity))) he
end Erdos89.Levels

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
set_option linter.unusedSectionVars false

variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}

open NumberField IsDedekindDomain
variable {ps : ι → Place F.K}

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]

theorem prime_le_norm (p : Place 𝕜) : prime p ≤ Ideal.absNorm p.asIdeal := by
  let _ : Fact (prime p).Prime := ⟨natPrime p⟩
  let f := ZMod.castHom (dvd_refl (prime p)) (Res p)
  have h := Nat.card_le_card_of_injective f f.injective
  rwa [FinitePlace.card_res, Nat.card_eq_fintype_card, ZMod.card] at h

theorem dvd_char (p : Place 𝕜) :
    p.asIdeal ∣ Ideal.span {(prime p : 𝓞 𝕜)} := by
  let _ : p.asIdeal.IsMaximal := p.isMaximal
  let _ := Ideal.Quotient.field p.asIdeal
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  apply (reduce p).injective
  rw [map_natCast, map_natCast, map_zero, CharP.cast_eq_zero (Res p)]

theorem norm_le_prime_pow (p : Place 𝕜) :
    Ideal.absNorm p.asIdeal ≤ prime p ^ Module.finrank ℚ 𝕜 := by
  have h := map_dvd Ideal.absNorm (dvd_char p)
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank] at h
  exact Nat.le_of_dvd (pow_pos (natPrime p).pos _) h

theorem multiplicity (I : Finset (Place 𝕜)) :
    Classes.Multiplicity I prime (Module.finrank ℚ 𝕜) := by
  intro l
  let O := I.filter fun p => prime p = l
  change (O.card : ℝ) ≤ _
  rw [Nat.cast_le]
  by_cases h : O.Nonempty
  · obtain ⟨p,hp⟩ := h
    have hl : Nat.Prime l := (mem_filter.mp hp).2 ▸ natPrime p
    have hd : (∏ q ∈ O, q.asIdeal) ∣ Ideal.span {(l : 𝓞 𝕜)} :=
      prod_dvd_of_coprime (fun q _ r _ hqr => q.isCoprime_of_ne r hqr)
        (fun q hq => by rw [← (mem_filter.mp hq).2]; exact dvd_char q)
    have he := map_dvd Ideal.absNorm hd
    rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at he
    apply (Nat.pow_le_pow_iff_right hl.one_lt).mp
    apply le_trans _ (Nat.le_of_dvd (pow_pos hl.pos _) he)
    rw [← prod_const]
    exact prod_le_prod fun q hq => (mem_filter.mp hq).2 ▸ prime_le_norm q
  · simp [not_nonempty_iff_eq_empty.mp h]
end Erdos89.Levels

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
set_option linter.unusedSectionVars false

variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}

open NumberField IsDedekindDomain
variable {ps : ι → Place F.K}

variable {G : Finset (Place F.K)} {t w r l : ℝ}

theorem prod_upper (ps : ι → Place F.K) (ht : 1 ≤ t) (hp : ∀ i ∈ I, (prime (ps i) : ℝ) ≤ t)
    {n : ℕ} (ho : O ⊆ I) (hc : O.card ≤ n) : Classes.prodP ps O ≤ t ^ n := by
  apply le_trans _ (pow_le_pow_right₀ ht hc)
  unfold Classes.prodP
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun i h => hp _ (ho h)

theorem prod_lower (ps : ι → Place F.K) (ht : 0 ≤ l) (hp : ∀ i ∈ I, l ≤ (prime (ps i) : ℝ))
    {n : ℕ} (ho : O ⊆ I) (hc : O.card = n) : l ^ n ≤ Classes.prodP ps O := by
  rw [← hc, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => ht) fun i h => hp _ (ho h)

theorem fixed_mono (h : Small.MostlyFixed X ps I E u d) (hu : u ≤ v) (hd : d ≤ t) :
    Small.MostlyFixed X ps I E v t := by
  obtain ⟨D,hD,he,Λ,hΛ⟩ := h
  refine ⟨D,hD,he.trans hu,Λ,fun s hs => ?_⟩
  obtain ⟨O,hO,hc,ho⟩ := hΛ s hs
  exact ⟨O,hO,hc.trans hd,ho⟩

theorem layered (hl : 0 ≤ l)
    (hs : ∀ O ⊆ G, Set.InjOn prime (O : Set (Place F.K)) →
      (∀ i ∈ O, l ≤ (prime i : ℝ)) → Small.MostlyFixed X id O E u d) :
    Small.MostlyFixed X id G E (Module.finrank ℚ F.K * u)
      ((l+1) * Module.finrank ℚ F.K + Module.finrank ℚ F.K * d) := by
  let A := G.filter fun i => (prime i : ℝ) < l
  let B := G.filter fun i => ¬ (prime i : ℝ) < l
  have ha := Small.small_size (multiplicity A) (by positivity)
    (fun i hi => (mem_filter.mp hi).2.le) hl
  have hb : Small.MostlyFixed X id B E (Module.finrank ℚ F.K * u)
      (Module.finrank ℚ F.K * d) :=
    Small.by_layers (multiplicity B) (fun O ho ip => hs O (ho.trans (filter_subset _ _)) ip
      (fun i hi => le_of_not_gt (mem_filter.mp (ho hi)).2))
  have e : A ∪ B = G := filter_union_filter_not_eq _ _
  have hh := (Small.mostly_trivial X id E ha).add hb
  rwa [zero_add,e] at hh

theorem from_schedule {Y J N K Q : ℝ} {k m n a : ℕ}
    (c : Small.Schedule P I ps C H R Y J N K Q Z B M u v T k m n a)
    (h : Realization P F) (p : Small.PairUpper P E w r)
    (hv : v ≤ r) (hr : t ^ n ≤ r) (ht : 1 ≤ t)
    (hp : ∀ i ∈ I, (prime (ps i) : ℝ) ≤ t) (hd : 0 < d)
    (hb : 2 ^ n * (2 * T ^ 66) * (1 + log t) ^ n * v ≤ d ^ n)
    (X : Axis P F b) :
    Small.MostlyFixed X ps I E (7 * w * P.card ^ 2 / v)
      (u ^ 3 + (8*a : ℕ) + (8*a : ℕ) + (d + n)) :=
  c.orders h p hv (fun _ ho he => (prod_upper ps ht hp ho he.le).trans hr) ht hp hd hb X
end Erdos89.Levels

end
