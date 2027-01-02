module

public import Erdos89.RoadArea

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

set_option linter.unusedSectionVars false

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

def records (P U : Finset ℂ) (L : ℂ → Finset ι) (I : Finset ι) (l : ℕ) (Y : ℝ) :=
  (I.powersetCard l).filter fun D => P.card/Y^40 ≤ ((U.filter fun x => D ⊆ L x).card:ℝ)

def noted (T : Finset (Finset ι)) (L : ℂ → Finset ι) (x : ℂ) := ∃ D ∈ T, D ⊆ L x

lemma record_count (hp : 0 < P.card) (hu : U ⊆ P)
    (hl : ∀ x ∈ U, (L x).card ≤ n) (hy : overhead n ≤ Y) (I : Finset ι) (l : ℕ) :
    ((records P U L I l Y).card:ℝ) ≤ Y^41 := by
  let T := records P U L I l Y
  have hy' : 0 < Y := by linarith [overhead_one n]
  have hp' : 0 < (P.card:ℝ) := by exact_mod_cast hp
  have hb : (T.card:ℝ)*(P.card/Y^40) ≤ (P.card:ℝ)*Y := by
    calc
      _ = ∑ _ ∈ T, (P.card:ℝ)/Y^40 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ D ∈ T, ((U.filter fun x => D ⊆ L x).card:ℝ) :=
        sum_le_sum fun _ hd => (mem_filter.mp hd).2
      _ = ∑ x ∈ U, ((T.filter fun D => D ⊆ L x).card:ℝ) := by
        convert Spatial.swap_counts T U (fun D x => D ⊆ L x) using 1 <;> congr!
      _ ≤ ∑ _ ∈ U, Y := by
        refine sum_le_sum fun x hx => ?_
        have hs : (T.filter fun D => D ⊆ L x) ⊆ (L x).powerset :=
          fun _ h => mem_powerset.mpr (mem_filter.mp h).2
        apply (Nat.cast_le.mpr (card_le_card hs)).trans
        rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
        exact (choices_le (hl _ hx)).trans hy
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hu)) hy'.le
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (P.card:ℝ)/Y^40)
  exact hb.trans_eq (by field_simp)

lemma two_overhead (n : ℕ) : (2:ℝ)^n ≤ overhead n :=
  (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show n ≤ 2*n by omega)).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

def shares (L : ℂ → Finset ι) (l : ℕ) (s : Segment) :=
  ∃ D ∈ (L s.1).powersetCard l, D ⊆ L s.2

lemma shares_bound (hu : U ⊆ V) (hv : V ⊆ P)
    (hl : ∀ x ∈ U, L x ⊆ I ∧ (L x).card ≤ n)
    (hn : ∀ x ∈ U, ¬noted (records P V L I l Y) L x) (hy : overhead n ≤ Y) :
    (((U ×ˢ U).filter (shares L l)).card:ℝ)*(Y^2)^8 ≤ (P.card:ℝ)^2 := by
  have hy₁ : 1 ≤ Y := (overhead_one n).trans hy
  have hy' := zero_lt_one.trans_le hy₁
  have hb : (((U ×ˢ U).filter (shares L l)).card:ℝ) ≤ P.card*(Y*(P.card/Y^40)) := by
    apply Spatial.count_by (f:=Prod.fst) (I:=P)
      (fun _ hs => hv (hu (mem_product.mp (mem_filter.mp hs).1).1)) le_rfl (by positivity)
    intro B hb hf
    obtain rfl|⟨s,hs⟩ := eq_empty_or_nonempty B
    · rw [card_empty,Nat.cast_zero]; positivity
    have hx := (mem_product.mp (mem_filter.mp (hb hs)).1).1
    have he := hl _ hx
    apply (Classes.by_options (I:=(L s.1).powersetCard l) (D:=B)
      (X:=P.card/Y^40) (fun t D => D ⊆ L t.2) ?_ ?_).trans
    · exact mul_le_mul_of_nonneg_right ((sublists_card he.2 l).trans
        (two_overhead n |>.trans hy)) (by positivity)
    · intro t ht
      rw [← hf _ ht _ hs]
      exact (mem_filter.mp (hb ht)).2
    intro D hd W hw h
    obtain ⟨hd₁,hd₂⟩ := mem_powersetCard.mp hd
    have hc : ((V.filter fun x => D ⊆ L x).card:ℝ) ≤ P.card/Y^40 :=
      le_of_not_ge fun h' => hn s.1 hx ⟨D,mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨hd₁.trans he.1,hd₂⟩,h'⟩,hd₁⟩
    apply le_trans _ hc
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.snd
    · exact fun t ht => mem_filter.mpr
        ⟨hu (mem_product.mp (mem_filter.mp (hb (hw ht))).1).2,h t ht⟩
    exact fun _ h₁ _ h₂ h => Prod.ext (hf _ (hw h₁) _ (hw h₂)) h
  apply (mul_le_mul_of_nonneg_right hb (by positivity)).trans
  calc
    _ = (P.card:ℝ)^2 * (Y^17/Y^40) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ hy₁ (by decide)))

lemma rare_records (r : Regular P C H) (ha : Both P H A)
    (hl : ∀ x ∈ U, Ranked axes ps I (8*a) x (L x) (f x))
    (ho : ∀ z ∈ A, Ordered L f axes ps M U z)
    (hu : U ⊆ V) (hv : V ⊆ P) (hn : 8*a ≤ n)
    (hf : ∀ x ∈ U, ¬noted (records P V L I (4*a) Y) L x)
    (hl₀ : overhead n ≤ Y) (hy : 1024 ≤ Y) (hh : (Y^2)^4 ≤ H) :
    (A.card:ℝ) ≤ 2*(Local.scale P C/Y^2) := by
  let D := (U ×ˢ U).filter (shares L (4*a))
  have hs : D ⊆ P ×ˢ P :=
    (filter_subset ..).trans (product_subset_product (hu.trans hv) (hu.trans hv))
  have hD := shares_bound hu hv (fun x hx => ⟨(hl x hx).sub,(hl x hx).size.le.trans hn⟩) hf hl₀
  have hY : 1024 ≤ Y^2 := hy.trans (le_self_pow₀ (by linarith) (by decide))
  have he (z) (hz : z ∈ A) : left z ∈ D ∨ left (opposite z) ∈ D := by
    have h := ho _ hz
    have h' : 2*(4*a) ≤ (L z.1.1).card := by rw [(hl _ h.1.1).size]; omega
    obtain ⟨O,hd,hO|hO⟩ := dichotomy h' _ _ (fun i hi => h.overlap hl (ha.direct.all hz) hi)
    · exact Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨h.1.1,h.2.1.1⟩,O,hd,fun i hi => hO i hi⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨h.1.1,h.2.1.2.1⟩,O,hd,fun i hi => hO i hi⟩)
  rw [two_mul]
  apply Classes.card_or _ _ he
  · exact fun _ hb h => single_part r (ha.direct.mono hb) hs h hY hh hD
  intro B hb h
  rw [← card_image_of_injective _ opposite_injective]
  apply single_part r (ha.mono hb).other hs _ hY hh hD
  intro z hz
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  exact h z hz'
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

set_option linter.unusedSectionVars false

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

structure Cutoffs (I : Finset ι) (ps : ι → Place F.K) (M Y H : ℝ) (n a : ℕ) : Prop where
  base : 1024 ≤ Y
  factor : overhead n ≤ Y
  length : 8*a ≤ n
  pos : 0 < a
  height : ((Y^64)^17)^4 ≤ H
  prices : ∀ D ⊆ I, D.card = a → 2*M^9204*((Y^64)^17)^8 ≤ Classes.prodP ps D

namespace Cutoffs

variable (t : Cutoffs I ps M Y H n a)
include t

lemma yp : 0 < Y := by linarith [t.base]

lemma y1 : 1 ≤ Y := by linarith [t.base]

lemma small_height : (Y^2)^4 ≤ H := by
  have hy := t.yp
  have h : Y^2 ≤ Y^64 := pow_le_pow_right₀ t.y1 (by decide)
  exact (pow_le_pow_left₀ (by positivity)
    (h.trans (le_self_pow₀ (one_le_pow₀ t.y1) (by decide))) _).trans t.height

lemma cost (r : Regular P C H) (ha : Both P H A)
    (ho : O ⊆ I) (hn : O.card = 2*a)
    (hs : ∀ z ∈ A, Ends axes ps O M z) (hx : ∀ z ∈ A, Out axes ps O z.1.1) :
    (A.card:ℝ) ≤ Y*(4*(Local.scale P C/Y^64)) := by
  have hp (D) (hd : D ∈ O.powersetCard a) :=
    t.prices D ((mem_powersetCard.mp hd).1.trans ho) (mem_powersetCard.mp hd).2
  have hh : 1024 ≤ Y^64 := t.base.trans (le_self_pow₀ t.y1 (by decide))
  have h := t.length
  have hy := t.yp
  have he := scale_nn P r.pos
  exact (prescribed (n:=n) r ha hh t.height hp hn.ge (by omega) hs hx).trans
    (mul_le_mul_of_nonneg_right t.factor (by positivity))

lemma either (r : Regular P C H) (ha : Both P H A)
    (ho : O ⊆ I) (hn : O.card = 2*a)
    (hs : ∀ z ∈ A, Ends axes ps O M z ∨ Ends axes ps O M (opposite z))
    (hx : ∀ z ∈ A, Out axes ps O z.1.1) :
    (A.card:ℝ) ≤ 2*(Y*(4*(Local.scale P C/Y^64))) := by
  rw [two_mul]
  apply Classes.card_or _ _ hs
  · exact fun _ hb h => t.cost r (ha.mono hb) ho hn h (fun z hz => hx _ (hb hz))
  intro B hb h
  rw [← card_image_of_injective _ opposite_injective]
  apply t.cost r (switch_both (ha.mono hb)) (axes:=axes) ho hn
  · intro z hz
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    exact h z hz'
  intro z hz
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  exact hx z (hb hz')

lemma on_record (r : Regular P C H) (ha : Both P H A)
    (hl : ∀ x ∈ U, Ranked axes ps I (8*a) x (L x) (f x))
    (ho : ∀ z ∈ A, Ordered L f axes ps M U z)
    (hs : O ⊆ I) (hn : O.card = 4*a) (hx : ∀ z ∈ A, O ⊆ L z.1.1) :
    (A.card:ℝ) ≤ Y*(2*(Y*(4*(Local.scale P C/Y^64)))) := by
  apply (Classes.by_options (D:=A) (I:=O.powersetCard (2*a))
    (X:=2*(Y*(4*(Local.scale P C/Y^64))))
    (fun z D => Ends axes ps D M z ∨ Ends axes ps D M (opposite z)) ?_ ?_).trans
  · have h := t.length
    have hy := t.yp
    have he := scale_nn P r.pos
    exact mul_le_mul_of_nonneg_right ((sublists_card (n:=n) (O:=O) (by omega) _).trans
      ((two_overhead n).trans t.factor)) (by positivity)
  · intro z hz
    have h := ho z hz
    have hp : 2*(2*a) ≤ O.card := by omega
    have he (D : Finset ι) (hD : D ∈ O.powersetCard (2*a)) :=
      safe_anti ((mem_powersetCard.mp hD).1.trans (hx z hz)) (partner_safe h.1.2.2.2)
    obtain ⟨D,hd,hD|hD⟩ := dichotomy hp _ _
      (fun i hi => h.one_inside hl (ha.direct.all hz) (hx z hz hi))
    · have hy := (mem_offDiag.mp (mem_comparisons.mp (ha.direct.all hz)).2.1).1
      exact ⟨D,hd,Or.inr ⟨he D hd,mem_filter.mpr ⟨hy,hD⟩⟩⟩
    · have hy := (mem_offDiag.mp (mem_comparisons.mp (ha.direct.all hz)).2.1).2.1
      exact ⟨D,hd,Or.inl ⟨he D hd,mem_filter.mpr ⟨hy,hD⟩⟩⟩
  intro D hd B hb he
  obtain ⟨hd',hn'⟩ := mem_powersetCard.mp hd
  apply t.either r (ha.mono hb) (hd'.trans hs) hn' he
  exact fun z hz => (hl _ (ho z (hb hz)).1.1).out.sub (hd'.trans (hx z (hb hz)))

lemma popular (r : Regular P C H) (ha : Both P H A)
    (hl : ∀ x ∈ U, Ranked axes ps I (8*a) x (L x) (f x))
    (ho : ∀ z ∈ A, Ordered L f axes ps M U z)
    (hs : (T₀.card:ℝ) ≤ Y^41) (hn : T₀ ⊆ I.powersetCard (4*a))
    (hx : ∀ x ∈ U, noted T₀ L x) :
    (A.card:ℝ) ≤ 2*(Local.scale P C/Y^2) := by
  have hy := t.yp
  have he := scale_nn P r.pos
  apply (Classes.by_options (D:=A) (I:=T₀)
    (X:=Y*(2*(Y*(4*(Local.scale P C/Y^64)))))
    (fun z D => D ⊆ L z.1.1) (fun z hz => hx _ (ho z hz).1.1) ?_).trans
  · apply (mul_le_mul_of_nonneg_right hs (by positivity)).trans
    have hh : 4 ≤ Y^19 := (show 4 ≤ Y by linarith [t.base]).trans
      (le_self_pow₀ t.y1 (by decide))
    calc
      _ = 2*(Local.scale P C/Y^2)*(4/Y^19) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hh)
  intro D hd B hb h'
  obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp (hn hd)
  exact t.on_record r (ha.mono hb) hl (fun z hz => ho _ (hb hz)) h₁ h₂ h'

end Cutoffs
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

set_option linter.unusedSectionVars false

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

namespace Budget
variable (q : Budget I n u v R B N) (c : Campaign P I ps C H R Y J N K Q Z B M k m n)
    (d : GoodList I ps axes u n)
include q c d

variable (t : Cutoffs I ps M Y H n a)
include t

lemma few (hu : U ⊆ P)
    (hl : ∀ x ∈ U, Ranked axes ps I (8*a) x (L x) (f x))
    (hc : ∀ A, Both P H A → (∀ z ∈ A, Ordered L f axes ps M U z) →
      (A.card:ℝ) ≤ 2*(Local.scale P C/Y^2)) :
    (U.card:ℝ) ≤ P.card/(2*v) := by
  have hv := q.vp
  have hy := t.yp
  rw [le_div_iff₀ (by positivity),mul_comm]
  by_contra! hh
  obtain ⟨A,hA,he,hgt⟩ := q.ordered c d hu hh.le hl t.length
  have hl' := scale_nn P c.stage.pos
  have hY : 4 ≤ Y := by linarith [t.base]
  apply hgt.not_ge
  calc
    _ ≤ 2*(2*(Local.scale P C/Y^2)) := by gcongr; exact hc A hA he
    _ = (Local.scale P C/Y)*(4/Y) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hy).mpr hY)

lemma few_total (hv : V ⊆ P)
    (hl : ∀ x ∈ V, Ranked axes ps I (8*a) x (L x) (f x)) : (V.card:ℝ) ≤ P.card/v := by
  let T := records P V L I (4*a) Y
  have hc : (T.card:ℝ) ≤ Y^41 := record_count c.stage.nonempty hv
    (fun x hx => (hl x hx).size.le.trans t.length) t.factor I (4*a)
  have hs : T ⊆ I.powersetCard (4*a) := filter_subset ..
  have he : (V.card:ℝ) ≤ P.card/(2*v) + P.card/(2*v) := by
    apply Classes.card_or (fun x => noted T L x) (fun x => ¬noted T L x)
      (fun x _ => Classical.em _)
    · intro U hu h
      have hl' := fun x hx => hl x (hu hx)
      apply q.few c d t (hu.trans hv) hl'
      exact fun A ha ho => t.popular c.stage.toRegular ha hl' ho hc hs h
    intro U hu h
    have hl' := fun x hx => hl x (hu hx)
    apply q.few c d t (hu.trans hv) hl'
    exact fun A ha ho => rare_records c.stage.toRegular ha hl' ho hu hv t.length
      h t.factor t.base t.small_height
  exact he.trans_eq (by ring)

/-- A bounded number of nonintegral places per point, after removing a small set.
This uses initial segments of the prime order in place of a random sample. -/
theorem bounded_outliers :
    ∃ S ⊆ P, ((P \ S).card:ℝ) ≤ P.card/v ∧
      ∀ x ∈ S, (outliers axes ps I x).card ≤ 8*a := by
  let S := P.filter fun x => (outliers axes ps I x).card ≤ 8*a
  refine ⟨S,filter_subset ..,?_,fun _ hx => (mem_filter.mp hx).2⟩
  have hx (x) (h : x ∈ P \ S) : 8*a ≤ (outliers axes ps I x).card := by
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp h
    exact le_of_not_ge fun he => hx' (mem_filter.mpr ⟨hx,he⟩)
  obtain ⟨L,f,hl⟩ := first_lists c.ip (Nat.mul_pos (by decide) t.pos) hx
  exact q.few_total c d t sdiff_subset hl

end Budget
end Erdos89.Small

end
