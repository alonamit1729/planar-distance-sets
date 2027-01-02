module

public import Erdos89.SmallControl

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

/-- A square upper bound, also useful after the sieve in the box case. -/
def SquareLaw (P : Finset ℂ) (E : Finset Segment) (w R : ℝ) :=
  ∀ U ⊆ P, ∀ D ⊆ E, D ⊆ U ×ˢ U →
    (D.card:ℝ) ≤ w*U.card*(U.card+P.card/R)

lemma squares (P : Finset ℂ) (E : Finset Segment) (hR : 0 < R) :
    SquareLaw P E 1 R := by
  intro U _ D _ hd
  apply (Nat.cast_le.mpr (card_le_card hd)).trans
  rw [card_product,Nat.cast_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _)

namespace Controlled
variable (h : Controlled axes ps I U n l T)
include h

lemma one_code (ht : 1 ≤ T) (ho : O ⊆ I) (hn : O.card ≤ n)
    (hw : 0 ≤ w) (hr : Classes.prodP ps O ≤ R) (he : SquareLaw P E w R)
    (hd : D ⊆ E) (hu : D ⊆ U ×ˢ U) (t : O → Bool)
    (hc : ∀ s ∈ D, code axes ps O t s.1 = code axes ps O t s.2) :
    (D.card:ℝ) ≤ w*(P.card:ℝ)^2*(2*T^66)/Classes.prodP ps O := by
  let X := code axes ps O t
  have hp := Classes.prime_product_pos ps O
  have hh : 0 < R := hp.trans_le hr
  have h₀ := zero_lt_one.trans_le ht
  have hq : (P.card:ℝ)/R ≤ P.card*T^66/Classes.prodP ps O :=
    div_le_div₀ (by positivity) (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ ht))
      hp hr
  have ht' (a) : ((Classes.bin U X a).card:ℝ) ≤ P.card*T^66/Classes.prodP ps O := by
    apply (le_div_iff₀ hp).mpr
    apply h.cap O ho hn _ (Classes.bin_sub ..)
    intro i hi
    exact ⟨t ⟨i,hi⟩, fun x hx _ y hy _ => congrFun
      ((Classes.mem_bin.mp hx).2.trans (Classes.mem_bin.mp hy).2.symm) ⟨i,hi⟩⟩
  have he' (a) (_ : a ∈ U.image X) :
      ((D.filter fun s => X s.1 = a).card:ℝ) ≤
        w*(Classes.bin U X a).card*(P.card*T^66/Classes.prodP ps O + P.card*T^66/Classes.prodP ps O) := by
    have hs : (D.filter fun s => X s.1 = a) ⊆ Classes.bin U X a ×ˢ Classes.bin U X a := by
      intro s hs
      obtain ⟨hs',hx⟩ := mem_filter.mp hs
      obtain ⟨ha,hb⟩ := mem_product.mp (hu hs')
      exact mem_product.mpr ⟨Classes.mem_bin.mpr ⟨ha,hx⟩,Classes.mem_bin.mpr
        ⟨hb,(hc s hs').symm.trans hx⟩⟩
    exact (he _ ((Classes.bin_sub ..).trans h.few.1) _ ((filter_subset ..).trans hd) hs).trans
      (mul_le_mul_of_nonneg_left (add_le_add (ht' a) hq) (by positivity))
  have hf : (D.card:ℝ) ≤ ∑ a ∈ U.image X, ((D.filter fun s => X s.1 = a).card:ℝ) :=
    (freq_sum (A:=D) (f:=fun s => X s.1) (B:=U.image X)
      (fun s hs => mem_image_of_mem X (mem_product.mp (hu hs)).1)).ge
  apply hf.trans ((sum_le_sum he').trans ?_)
  rw [← sum_mul,← mul_sum,Classes.bin_sum]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card h.few.1)) hw) (by positivity)).trans_eq
  ring

lemma touches (ht : 1 ≤ T) (ho : O ⊆ I) (hn : O.card ≤ n)
    (hw : 0 ≤ w) (hr : Classes.prodP ps O ≤ R) (he : SquareLaw P E w R)
    (hd : D ⊆ E) (hu : D ⊆ U ×ˢ U) (hc : ∀ s ∈ D, ∀ i ∈ O, Classes.touched axes ps s i) :
    (D.card:ℝ) ≤ 2^O.card*(w*(P.card:ℝ)^2*(2*T^66)/Classes.prodP ps O) := by
  let p (s : Segment) (t : O → Bool) := code axes ps O t s.1 = code axes ps O t s.2
  have hh (s) (hs : s ∈ D) : ∃ t ∈ univ, p s t := by
    choose t ht using fun i : O => hc s hs i i.property
    exact ⟨t,mem_univ _,funext ht⟩
  have hh' (t) (_ : t ∈ univ) (A) (ha : A ⊆ D) (hp : ∀ s ∈ A, p s t) :=
    h.one_code ht ho hn hw hr he (ha.trans hd) (ha.trans hu) t hp
  simpa only [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    Nat.cast_pow,Nat.cast_ofNat] using Classes.by_options p hh hh'

lemma moment (ht : 1 ≤ T) (hi : Set.InjOn (prime ∘ ps) ↑I)
    (hw : 0 ≤ w) (hr : ∀ O ⊆ I, O.card = n → Classes.prodP ps O ≤ R)
    (he : SquareLaw P E w R) (hd : D ⊆ E) (hu : D ⊆ U ×ˢ U)
    (hv : 0 ≤ v) (hs : ∑ i ∈ I, (prime (ps i):ℝ)⁻¹ ≤ u)
    (hg : ∀ s ∈ D, v+n ≤ ((Classes.hitsAt axes ps I s).card:ℝ)) :
    (D.card:ℝ)*v^n ≤ 2^n*(w*(P.card:ℝ)^2*(2*T^66))*u^n := by
  have hm : Classes.Multiplicity I (prime ∘ ps) 1 := by
    intro p
    apply Nat.cast_le_one.mpr
    apply card_le_one.mpr
    intro i hi' j hj
    exact hi (mem_filter.mp hi').1 (mem_filter.mp hj).1
      ((mem_filter.mp hi').2.trans (mem_filter.mp hj).2.symm)
  apply Classes.moment_bound (q:=Classes.touched axes ps) hv (by positivity)
    (by norm_num) hm (fun _ _ => by positivity) hs
  · intro O ho _ hn
    have hb := h.touches ht ho hn.le hw (hr _ ho hn) he
      ((filter_subset _ _).trans hd) ((filter_subset _ _).trans hu)
      (fun s hs => (mem_filter.mp hs).2)
    rw [hn] at hb
    rw [prod_inv_distrib,← div_eq_mul_inv,mul_div_assoc (2^n)]
    exact hb
  · intro s hs
    rw [mul_one]
    exact hg _ hs

end Controlled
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

variable {r d t : ℝ} {Λ : ι → WithZero (Multiplicative ℤ)}

lemma harmonic_cost (hi : Set.InjOn (prime ∘ ps) ↑I) (ht : 1 ≤ t)
    (hp : ∀ i ∈ I, (prime (ps i):ℝ) ≤ t) :
    ∑ i ∈ I, (prime (ps i):ℝ)⁻¹ ≤ 1+log t := by
  have h : I.image (prime ∘ ps) ⊆ Icc 1 ⌊t⌋₊ := by
    intro p hp'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp'
    exact mem_Icc.mpr ⟨(natPrime _).pos,Nat.le_floor (hp _ hi)⟩
  have he := harmonic_floor_le_one_add_log t ht
  rw [harmonic_eq_sum_Icc] at he
  push_cast at he
  apply le_trans _ he
  exact (sum_image (f:=fun p : ℕ => (p:ℝ)⁻¹) hi).ge.trans
    (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity))

structure PairUpper (P : Finset ℂ) (E : Finset Segment) (w r : ℝ) : Prop where
  weight : 0 ≤ w
  positive : 0 < r
  off : E ⊆ P.offDiag
  square : SquareLaw P E w r
  row : ∀ U ⊆ P, ∀ D ⊆ E, (∀ s ∈ D, s.1 ∈ U ∨ s.2 ∈ U) →
    (D.card:ℝ) ≤ 2*w*P.card*(U.card + P.card/r)

lemma plain (P : Finset ℂ) (hr : 0 < r) : PairUpper P P.offDiag 1 r := by
  refine ⟨zero_le_one,hr,Subset.refl _,squares _ _ hr,?_⟩
  intro U hu D he h
  apply (Classes.card_or (x:=(U.card:ℝ)*P.card) (y:=(P.card:ℝ)*U.card) _ _ h ?_ ?_).trans
  · nlinarith [show 0 ≤ (P.card:ℝ)*(P.card/r) by positivity]
  · intro S hs hh
    have h' : S ⊆ U ×ˢ P := fun s h => mem_product.mpr
      ⟨hh _ h,(mem_offDiag.mp (he (hs h))).2.1⟩
    exact (Nat.cast_le.mpr (card_le_card h')).trans_eq (by rw [card_product,Nat.cast_mul])
  · intro S hs hh
    have h' : S ⊆ P ×ˢ U := fun s h => mem_product.mpr
      ⟨(mem_offDiag.mp (he (hs h))).1, hh _ h⟩
    exact (Nat.cast_le.mpr (card_le_card h')).trans_eq (by rw [card_product,Nat.cast_mul])

lemma PairUpper.loss (p : PairUpper P E w r) (hu : ((P \ U).card:ℝ) ≤ 2*(P.card/v))
    (hv : 0 < v) (hr : v ≤ r) :
    ((E \ (U ×ˢ U)).card:ℝ) ≤ 6*w*(P.card:ℝ)^2/v := by
  have hw := p.weight
  have he (s) (hs : s ∈ E \ (U ×ˢ U)) : s.1 ∈ P \ U ∨ s.2 ∈ P \ U := by
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hs
    obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp (p.off hs)
    simp only [mem_sdiff,mem_product] at *
    tauto
  have hh := p.row _ sdiff_subset _ sdiff_subset he
  exact hh.trans ((mul_le_mul_of_nonneg_left
    (add_le_add hu (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hv hr)) (by positivity)).trans_eq
      (by ring))

lemma Controlled.loss (h : Controlled axes ps I U n l T) (ht : 1 ≤ T)
    (hi : Set.InjOn (prime ∘ ps) ↑I) (p : PairUpper P E w r)
    (hr : ∀ O ⊆ I, O.card = n → Classes.prodP ps O ≤ r)
    (hd : D ⊆ E) (hu : D ⊆ U ×ˢ U) (hv : 0 < v) (ht₁ : 1 ≤ t)
    (hp : ∀ i ∈ I, (prime (ps i):ℝ) ≤ t)
    (hd₁ : 0 < d) (hb : 2^n*(2*T^66)*(1+log t)^n * v ≤ d^n)
    (hg : ∀ s ∈ D, d+n ≤ ((Classes.hitsAt axes ps I s).card:ℝ)) :
    (D.card:ℝ) ≤ w*(P.card:ℝ)^2/v := by
  have he := h.moment ht hi p.weight hr p.square hd hu hd₁.le (harmonic_cost hi ht₁ hp) hg
  have hw := p.weight
  rw [le_div_iff₀ hv]
  apply le_of_mul_le_mul_right _ (show 0 < d^n by positivity)
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right he hv.le).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hb (by positivity)))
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

variable {r d t : ℝ} {Λ : ι → WithZero (Multiplicative ℤ)}

def RareAt (X : Axis P F b) (ps : ι → Place F.K) (I : Finset ι)
    (Λ : ι → WithZero (Multiplicative ℤ)) (d : ℝ) (s : Segment) :=
  ∃ J ⊆ I, (J.card:ℝ) ≤ d ∧ ∀ i ∈ I, i ∉ J → val (ps i) (X.delta s) = Λ i

def MostlyFixed (X : Axis P F b) (ps : ι → Place F.K) (I : Finset ι)
    (E : Finset Segment) (u d : ℝ) :=
  ∃ D ⊆ E, ((E \ D).card:ℝ) ≤ u ∧ ∃ Λ, ∀ s ∈ D, RareAt X ps I Λ d s

lemma baseline (axes : ι → Pair P F) (ps : ι → Place F.K) (X : Axis P F b) :
    ∃ Λ : ι → WithZero (Multiplicative ℤ), ∀ i, ∀ s ∈ P.offDiag,
      val (ps i) ((axes i b).delta s) = 1 → val (ps i) (X.delta s) = Λ i := by
  have hh (i : ι) : ∃ x, ∀ s ∈ P.offDiag,
      val (ps i) ((axes i b).delta s) = 1 → val (ps i) (X.delta s) = x := by
    by_cases h : ∃ z ∈ P.offDiag, val (ps i) ((axes i b).delta z) = 1
    · obtain ⟨z,hz,he⟩ := h
      exact ⟨_,fun s hs h => Classes.same_order (axes i b) X hs hz (h.trans he.symm)⟩
    · exact ⟨1,fun s hs h' => (h ⟨s,hs,h'⟩).elim⟩
  exact Classical.axiomOfChoice hh

lemma FewOut.fixed (h : FewOut axes ps O l U) (ho : O ⊆ I)
    (hx : ((I \ O).card:ℝ) ≤ u)
    (he : ∀ i, ∀ s ∈ P.offDiag,
      val (ps i) ((axes i b).delta s) = 1 → val (ps i) (X.delta s) = Λ i)
    (hs : s ∈ P.offDiag) (hu : s ∈ U ×ˢ U)
    (hh : ((Classes.hitsAt axes ps O s).card:ℝ) ≤ d) :
    RareAt X ps I Λ (u + (l:ℝ) + l + d) s := by
  let J := (I \ O) ∪ outliers axes ps O s.1 ∪ outliers axes ps O s.2 ∪ Classes.hitsAt axes ps O s
  have hb {A B : Finset ι} : ((A ∪ B).card:ℝ) ≤ (A.card:ℝ)+B.card :=
    by exact_mod_cast card_union_le A B
  have hc : (J.card:ℝ) ≤ u + (l:ℝ) + l + d := by
    obtain ⟨ha,hb'⟩ := mem_product.mp hu
    exact hb.trans (add_le_add (hb.trans (add_le_add
      (hb.trans (add_le_add hx (Nat.cast_le.mpr (h.2 _ ha))))
      (Nat.cast_le.mpr (h.2 _ hb')))) hh)
  refine ⟨J ∩ I,inter_subset_right,(Nat.cast_le.mpr (card_le_card inter_subset_left)).trans hc,?_⟩
  intro i hi hn
  have hn' : i ∉ J := fun hj => hn (mem_inter.mpr ⟨hj,hi⟩)
  simp only [J,mem_union,not_or] at hn'
  have hm : i ∈ O := Classical.byContradiction fun h' =>
    hn'.1.1.1 (mem_sdiff.mpr ⟨hi,h'⟩)
  have ha (x) (hp : x ∈ P) (h : i ∉ outliers axes ps O x) :
      x ∈ (axes i).common (ps i) P := Classical.byContradiction fun h' =>
    h (mem_filter.mpr ⟨hm,mem_sdiff.mpr ⟨hp,h'⟩⟩)
  have ht : ¬Classes.touched axes ps s i := fun hc => hn'.2 (mem_filter.mpr ⟨hm,hc⟩)
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hs
  apply he i s hs
  exact (Pair.within (X:=axes i) (p:=ps i) (Subset.refl _) b).unit
    (ha _ h₁ hn'.1.1.2) (ha _ h₂ hn'.1.2) (fun h => ht ⟨b,h⟩)

theorem Schedule.orders (c : Schedule P I ps C H R Y J N K Q Z B M u v T k m n a)
    (h : Realization P F) (p : PairUpper P E w r)
    (hv : v ≤ r) (hr : ∀ O ⊆ I, O.card = n → Classes.prodP ps O ≤ r)
    (ht : 1 ≤ t) (hp : ∀ i ∈ I, (prime (ps i):ℝ) ≤ t)
    (hd : 0 < d) (hb : 2^n*(2*T^66)*(1+log t)^n * v ≤ d^n)
    (X : Axis P F b) :
    MostlyFixed X ps I E (7*w*(P.card:ℝ)^2/v) (u^3 + ((8*a:ℕ):ℝ) + (8*a:ℕ) + (d+n)) := by
  obtain ⟨axes,O,ho,h₁,U,hU,h₂,hs⟩ := c.control h
  let S := E ∩ (U ×ˢ U)
  let D := S.filter fun s => ((Classes.hitsAt axes ps O s).card:ℝ) ≤ d+n
  have he : S ⊆ E := inter_subset_left
  have hu : S ⊆ U ×ˢ U := inter_subset_right
  have hd' : D ⊆ S := filter_subset ..
  have h₃ : ((E \ S).card:ℝ) ≤ 6*w*(P.card:ℝ)^2/v := by
    rw [show E \ S = E \ (U ×ˢ U) from sdiff_inter_self_left ..]
    exact p.loss h₂ c.budget.vp hv
  have h₄ : ((S \ D).card:ℝ) ≤ w*(P.card:ℝ)^2/v := by
    apply hs.loss c.grades.toContest.z1 (c.campaign.sub ho).ip p
      (fun _ hO => hr _ (hO.trans ho)) (sdiff_subset.trans he) (sdiff_subset.trans hu)
      c.budget.vp ht (fun _ hi => hp _ (ho hi)) hd hb
    intro s hs
    obtain ⟨hs',hn⟩ := mem_sdiff.mp hs
    exact le_of_not_ge fun h' => hn (mem_filter.mpr ⟨hs',h'⟩)
  obtain ⟨Λ,hΛ⟩ := baseline axes ps X
  refine ⟨D,hd'.trans he,(loss_trans h₃ h₄).trans_eq (by ring),Λ,?_⟩
  intro s hs'
  exact hs.few.fixed ho h₁ hΛ (p.off (he (hd' hs'))) (hu (hd' hs')) (mem_filter.mp hs').2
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

variable {r d t : ℝ} {Λ : ι → WithZero (Multiplicative ℤ)}

lemma RareAt.add {Λ' : ι → WithZero (Multiplicative ℤ)}
    (h : RareAt X ps I Λ d s) (h' : RareAt X ps O Λ' t s) :
    RareAt X ps (I ∪ O) (fun i => if i ∈ I then Λ i else Λ' i) (d+t) s := by
  obtain ⟨J,hJ,hc,he⟩ := h
  obtain ⟨K,hK,hc',he'⟩ := h'
  refine ⟨J ∪ K,union_subset_union hJ hK,?_,?_⟩
  · apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add]; exact add_le_add hc hc'
  intro i hi hn
  dsimp only
  split_ifs with h
  · exact he i h (fun h => hn (mem_union_left _ h))
  · exact he' i ((mem_union.mp hi).resolve_left h) (fun h => hn (mem_union_right _ h))

lemma MostlyFixed.add (h : MostlyFixed X ps I E u d) (h' : MostlyFixed X ps O E v t) :
    MostlyFixed X ps (I ∪ O) E (u+v) (d+t) := by
  obtain ⟨A,ha,h₁,Λ,hΛ⟩ := h
  obtain ⟨B,hb,h₂,Λ',hΛ'⟩ := h'
  refine ⟨A ∩ B,inter_subset_left.trans ha,?_,_,fun s hs =>
    (hΛ s (mem_inter.mp hs).1).add (hΛ' s (mem_inter.mp hs).2)⟩
  rw [sdiff_inter_distrib_right]
  apply (Nat.cast_le.mpr (card_union_le _ _)).trans
  rw [Nat.cast_add]; exact add_le_add h₁ h₂

lemma thin_layer {f : ι → ℕ} (h : Classes.Multiplicity I f ((k+1:ℕ):ℝ)) :
    ∃ O ⊆ I, Set.InjOn f ↑O ∧ Classes.Multiplicity (I \ O) f k := by
  have hs : Set.SurjOn f ↑I ↑(I.image f) := by rw [coe_image]; exact Set.surjOn_image ..
  obtain ⟨O,ho,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  refine ⟨O,coe_subset.mp ho,hi,?_⟩
  intro p
  apply Nat.cast_le.mpr
  have hp := Nat.cast_le.mp (h p)
  by_cases h' : p ∈ I.image f
  · rw [← he] at h'
    obtain ⟨i,hI,rfl⟩ := mem_image.mp h'
    have hh : ((I \ O).filter fun j => f j = f i) ⊂ I.filter fun j => f j = f i :=
      ⟨filter_subset_filter _ sdiff_subset,fun h' => (mem_sdiff.mp (mem_filter.mp
        (h' (mem_filter.mpr ⟨ho hI,rfl⟩))).1).2 hI⟩
    have := card_lt_card hh; omega
  have hz : ((I \ O).filter fun i => f i = p) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact h' (mem_image.mpr ⟨i,(mem_sdiff.mp hi).1,he⟩)
  rw [hz,card_empty]
  exact Nat.zero_le _

lemma by_layers {f : ι → ℕ} (h : Classes.Multiplicity I f k)
    (hc : ∀ O ⊆ I, Set.InjOn f ↑O → MostlyFixed X ps O E u d) :
    MostlyFixed X ps I E (k*u) (k*d) := by
  induction k generalizing I with
  | zero =>
    have hi : I = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have he := h (f i)
      rw [Nat.cast_zero] at he
      exact he.not_gt (Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩))
    rw [hi,Nat.cast_zero,zero_mul,zero_mul]
    exact ⟨E,Subset.refl _,by simp,fun _ => 1,fun s _ => ⟨∅,Subset.refl _,by simp,by simp⟩⟩
  | succ k ih =>
    obtain ⟨O,ho,hf,hm⟩ := thin_layer h
    have he := (ih hm (fun D hd => hc _ (hd.trans sdiff_subset))).add (hc _ ho hf)
    rwa [sdiff_union_of_subset ho,← add_one_mul,← add_one_mul,← Nat.cast_succ] at he

lemma small_size {f : ι → ℕ} (h : Classes.Multiplicity I f d) (hd : 0 ≤ d)
    (hf : ∀ i ∈ I, (f i:ℝ) ≤ t) (ht : 0 ≤ t) :
    (I.card:ℝ) ≤ (t+1)*d := by
  apply Classes.by_options (I:=range (⌊t⌋₊+1)) (X:=d)
    (fun i p => f i = p) (D:=I) ?_ ?_ |>.trans
  · rw [card_range,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.floor_le ht) _) hd
  · exact fun i hi => ⟨f i,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hf i hi))),rfl⟩
  · exact fun p _ A ha hA => (Nat.cast_le.mpr (card_le_card
      (show A ⊆ I.filter (fun x => f x = p) from fun _ hx => mem_filter.mpr
        ⟨ha hx,hA _ hx⟩))).trans (h p)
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

variable {r d t : ℝ} {Λ : ι → WithZero (Multiplicative ℤ)}

lemma tuple_bound {α β : Type*} [DecidableEq β] {A : Finset α} {f : α → ι → β}
    (_hb : 0 ≤ B) (h : ∀ i ∈ I, ((A.image fun x => f x i).card:ℝ) ≤ B) :
    ((A.image fun x => fun i : I => f x i).card:ℝ) ≤ B^I.card := by
  let W (i : I) := A.image (fun x => f x i)
  have he : (A.image fun x => fun i : I => f x i) ⊆ Fintype.piFinset W := by
    intro x hx
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    exact Fintype.mem_piFinset.mpr fun _ => mem_image_of_mem _ hx'
  apply (Nat.cast_le.mpr (card_le_card he)).trans
  rw [Fintype.card_piFinset,Nat.cast_prod]
  apply (prod_le_prod₀ (s:=univ) (f:=fun i : I => ((W i).card:ℝ)) (g:=fun _ => B) (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i i.property)).trans
  rw [prod_const,card_univ,Fintype.card_coe]

def patternLimit (u d B : ℝ) := ((⌊d⌋₊+1:ℕ):ℝ)*u^⌊d⌋₊*B^⌊d⌋₊

lemma sparse_count (hb : 1 ≤ B) (hu : 1 ≤ u) (hi : (I.card:ℝ) ≤ u)
    (hs : ∀ s ∈ D, RareAt X ps I Λ d s)
    (h : ∀ i ∈ I, ((D.image fun s => val (ps i) (X.delta s)).card:ℝ) ≤ B) :
    ((D.image (Classes.valuations X ps I)).card:ℝ) ≤ patternLimit u d B := by
  let f (s : Segment) (i : ι) := val (ps i) (X.delta s)
  let S (s : Segment) := I.filter (fun i => f s i ≠ Λ i)
  have he (s) (h : s ∈ D) : S s ⊆ I ∧ ((S s).card:ℝ) ≤ d := by
    obtain ⟨J,_,hc,hJ⟩ := hs _ h
    have hh : S s ⊆ J := by
      intro i hi
      obtain ⟨hi',hi''⟩ := mem_filter.mp hi
      exact Classical.byContradiction (fun hn => hi'' (hJ i hi' hn))
    exact ⟨filter_subset ..,(Nat.cast_le.mpr (card_le_card hh)).trans hc⟩
  have hh : D.image S ⊆ Classes.shortLists I d := by
    intro J hj
    obtain ⟨s,hs',rfl⟩ := mem_image.mp hj
    exact Classes.mem_shortLists (he s hs').1 (he s hs').2
  have hm := (Nat.cast_le.mpr (card_le_card hh)).trans (Classes.card_shortLists hu hi d)
  have hb₀ := zero_lt_one.trans_le hb
  apply Spatial.image_by _ hm (by positivity : 0 ≤ B^⌊d⌋₊)
  intro W hw he'
  obtain rfl|⟨z,hz⟩ := eq_empty_or_nonempty W
  · rw [image_empty,card_empty,Nat.cast_zero]; positivity
  have h' (i) (hi : i ∈ S z) : ((W.image fun s => f s i).card:ℝ) ≤ B :=
    (Nat.cast_le.mpr (card_le_card (image_subset_image hw))).trans (h _ ((he _ (hw hz)).1 hi))
  have hn := Nat.le_floor (he _ (hw hz)).2
  apply le_trans _ ((tuple_bound (f:=f) hb₀.le h').trans (pow_le_pow_right₀ hb hn))
  apply Nat.cast_le.mpr
  apply Classes.image_refine (f:=fun s => fun i : S z => f s i)
  intro s hs t ht heq
  funext i
  by_cases hi : i.val ∈ S z
  · exact congrFun heq ⟨_,hi⟩
  have hf (s) (hs : s ∈ W) : f s i = Λ i := Classical.byContradiction fun h =>
    hi ((he' s hs z hz) ▸ (show i.val ∈ S s from mem_filter.mpr ⟨i.property,h⟩))
  exact (hf s hs).trans (hf t ht).symm

theorem MostlyFixed.patterns (h : MostlyFixed X ps I E v d) (hb : 1 ≤ B) (hu : 1 ≤ u)
    (hi : (I.card:ℝ) ≤ u)
    (hc : ∀ i ∈ I, ((D.image fun s => val (ps i) (X.delta s)).card:ℝ) ≤ B) :
    ∃ W ⊆ E, ((E \ W).card:ℝ) ≤ v ∧
      (((D ∩ W).image (Classes.valuations X ps I)).card:ℝ) ≤ patternLimit u d B := by
  obtain ⟨W,hw,hl,Λ,hs⟩ := h
  exact ⟨W,hw,hl,sparse_count hb hu hi (fun s h => hs s (mem_inter.mp h).2)
    (fun i hi => (Nat.cast_le.mpr (card_le_card (image_subset_image inter_subset_left))).trans
      (hc i hi))⟩

lemma mostly_trivial (X : Axis P F b) (ps : ι → Place F.K) (E : Finset Segment)
    (hi : (I.card:ℝ) ≤ d) :
    MostlyFixed X ps I E 0 d :=
  ⟨E,Subset.refl _,by simp,fun _ => 1,fun s _ => ⟨I,Subset.refl _,hi,fun _ hi hn => (hn hi).elim⟩⟩
end Erdos89.Small

end
