module

public import Erdos89.HeavyTarget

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

/-- An integral class, possibly restricted to a smaller set of points. -/
structure Uniform (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι)
    (U : Finset ℂ) : Prop where
  inside : U ⊆ Small.inside axes ps O
  fixed : ∃ t : O → Bool, ∀ x ∈ U, ∀ y ∈ U, code axes ps O t x = code axes ps O t y

lemma Uniform.sub (h : Uniform axes ps O U) (ho : O' ⊆ O) : Uniform axes ps O' U := by
  obtain ⟨t,ht⟩ := h.fixed
  refine ⟨h.inside.trans (inside_anti ho),fun i => t ⟨i.val,ho i.property⟩,?_⟩
  exact fun x hx y hy => funext fun i => congrFun (ht x hx y hy) ⟨i.val,ho i.property⟩

lemma uniform_bin (h : U ⊆ inside axes ps O) (t : O → Bool) (a) :
    Uniform axes ps O (Classes.bin U (code axes ps O t) a) := by
  exact ⟨(Classes.bin_sub ..).trans h,t,fun x hx y hy =>
    (Classes.mem_bin.mp hx).2.trans (Classes.mem_bin.mp hy).2.symm⟩

lemma Uniform.diffuse (h : Uniform axes ps O U) (d : GoodList I ps axes u n)
    (ho : O ⊆ I) (hi : O.Nonempty) : (U.card:ℝ) ≤ P.card/u := by
  have hu := d.up
  obtain rfl|⟨x,hx⟩ := eq_empty_or_nonempty U
  · rw [card_empty,Nat.cast_zero]; positivity
  obtain ⟨i,hi⟩ := hi
  obtain ⟨t,ht⟩ := h.fixed
  let b := t ⟨i,hi⟩
  let X := axes i b
  have hs : U ⊆ Classes.bin (X.interior (ps i) P) (X.residue (ps i)) (X.residue (ps i) x) :=
    fun y hy => Classes.mem_bin.mpr
      ⟨inside_interior hi b (h.inside hy),congrFun (ht y hy x hx) ⟨i,hi⟩⟩
  exact (Nat.cast_le.mpr (card_le_card hs)).trans ((d.good i (ho hi) b).diffuse _).le

def Capped (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι)
    (n : ℕ) (W : Finset ℂ) (T : ℝ) :=
  ∀ D ⊆ I, D.card ≤ n → ∀ U ⊆ W, Uniform axes ps D U →
    U.card * Classes.prodP ps D ≤ T

lemma Capped.sub (h : Capped axes ps I n W T) (hV : V ⊆ W) : Capped axes ps I n V T :=
  fun D hd hn U hu => h D hd hn U (hu.trans hV)

structure Highest (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι)
    (n : ℕ) (W S : Finset ℂ) (O : Finset ι) (T : ℝ) : Prop where
  places : O ⊆ I
  length : O.card ≤ n
  sub : S ⊆ W
  constant : Uniform axes ps O S
  heavy : P.card*T^64 < S.card*Classes.prodP ps O
  upper : Capped axes ps I n W (S.card*Classes.prodP ps O)

lemma choose_highest (h : ¬ Capped axes ps I n W (P.card*T^64)) :
    ∃ S O, Highest axes ps I n W S O T := by
  unfold Capped at h
  push Not at h
  obtain ⟨D,hd,hl,U,hu,hf,hb⟩ := h
  let A := (I.powerset ×ˢ W.powerset).filter fun e =>
    e.1.card ≤ n ∧ Uniform axes ps e.1 e.2
  have hm (O : Finset ι) (hO : O ⊆ I) (ho : O.card ≤ n) (S : Finset ℂ) (hs : S ⊆ W)
      (h : Uniform axes ps O S) : (O,S) ∈ A :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hO,mem_powerset.mpr hs⟩,ho,h⟩
  obtain ⟨⟨O,S⟩,he,hmax⟩ := exists_max_image A
    (fun e => e.2.card*Classes.prodP ps e.1) ⟨_,hm D hd hl U hu hf⟩
  obtain ⟨hs,ho,hc⟩ := mem_filter.mp he
  obtain ⟨hO,hS⟩ := mem_product.mp hs
  exact ⟨S,O,mem_powerset.mp hO,ho,mem_powerset.mp hS,hc,
    hb.trans_le (hmax _ (hm D hd hl U hu hf)),
    fun D hd hl U hu hf => hmax _ (hm D hd hl U hu hf)⟩

lemma Highest.nonempty (h : Highest axes ps I n W S O T) : S.Nonempty := by
  have he := h.heavy
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,zero_mul] at he
  exact he.not_ge (by positivity)

lemma Highest.size (h : Highest axes ps I n W S O T) (d : GoodList I ps axes u n)
    (ht : 1 ≤ T) : (S.card:ℝ) ≤ P.card/u := by
  apply h.constant.diffuse d h.places
  by_contra hn
  have he := h.heavy
  rw [not_nonempty_iff_eq_empty.mp hn,Classes.prodP,prod_empty,mul_one] at he
  have hs := (Nat.cast_le (α:=ℝ)).mpr (card_le_card (h.constant.inside.trans inside_sub_P))
  exact he.not_ge (hs.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht)))

structure Grades (P : Finset ℂ) (I : Finset ι) (ps : ι → Place F.K)
    (C H T Y M : ℝ) (n l : ℕ) : Prop extends Contest P C H T where
  omitted : ∀ D ⊆ I, D.card ≤ 2*l → Classes.prodP ps D ≤ T
  large : ∀ D ⊆ I, D.card ≤ n → Classes.prodP ps D*T^8 ≤ H
  source : 2*M^9204 ≤ T^16
  saving : 2*overhead n*Y ≤ T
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

namespace Grades
variable (j : Grades P I ps C H T Y M n l)
include j

lemma omit_bound (ho : O ⊆ I) (he : O' ⊆ O) (hd : (O \ O').card ≤ 2*l) :
    Classes.prodP ps O ≤ T*Classes.prodP ps O' := by
  have h := j.omitted _ (sdiff_subset.trans ho) hd
  apply le_trans _ (mul_le_mul_of_nonneg_right h (Classes.prime_product_pos ps O').le)
  exact (prod_sdiff he).ge

lemma remaining (h : Highest axes ps I n W S O T)
    (he : O' ⊆ O) (hd : (O \ O').card ≤ 2*l)
    (t : O' → Bool) (b) :
    ((Classes.bin (W ∩ inside axes ps O') (code axes ps O' t) b).card:ℝ) ≤ S.card*T^8 := by
  have hf := uniform_bin (axes:=axes) (ps:=ps) (O:=O')
    (inter_subset_right (s₁:=W)) t b
  have hm := h.upper O' (he.trans h.places) ((card_le_card he).trans h.length) _
    ((Classes.bin_sub ..).trans inter_subset_left) hf
  have ht := j.toContest.zp
  have hq := Classes.prime_product_pos ps O'
  apply le_of_mul_le_mul_right _ hq
  apply hm.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((j.omit_bound h.places he hd).trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ j.toContest.z1 (by decide)) hq.le)) (Nat.cast_nonneg _)

lemma still_high (h : Highest axes ps I n W S O T)
    (he : O' ⊆ O) (hd : (O \ O').card ≤ 2*l) :
    (P.card:ℝ)*T^8 ≤ S.card*(Classes.prodP ps O'/T^32) := by
  have ht := j.toContest.zp
  have ht₁ := j.toContest.z1
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < T^32)]
  apply le_of_mul_le_mul_right _ ht
  calc
    _ = (P.card:ℝ)*T^41 := by ring
    _ ≤ (P.card:ℝ)*T^64 := by gcongr; norm_num
    _ ≤ S.card*Classes.prodP ps O := h.heavy.le
    _ ≤ S.card*(T*Classes.prodP ps O') :=
      mul_le_mul_of_nonneg_left (j.omit_bound h.places he hd) (by positivity)
    _ = _ := by ring

lemma safe_cap (O : Finset ι) (t : O → Bool) (b) :
    ((Classes.bin (safe axes ps O M) (code axes ps O t) b).card:ℝ) ≤
      P.card/(Classes.prodP ps O/T^32*T^16) := by
  have ht := j.toContest.zp
  have hp := Classes.prime_product_pos ps O
  apply bin_cap (by positivity) _ safe_inside
  intro x hx
  have hf := safe_thin hx t
  unfold ThinAt at hf
  rw [le_div_iff₀ (by positivity : 0 < Classes.prodP ps O/T^32*T^16)]
  calc
    _ = (freq (inside axes ps O) (code axes ps O t) (code axes ps O t x) *
        Classes.prodP ps O)/T^16 := by field_simp
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr
      (hf.trans (mul_le_mul_of_nonneg_left j.source (Nat.cast_nonneg _)))

lemma trimmed (h : Highest axes ps I n W S O T)
    (he : O' ⊆ O) (hd : (O \ O').card ≤ 2*l)
    (ha : Both P H A)
    (hs : ∀ z ∈ A, z.1.1 ∈ S ∧ z.2.2 ∈ W ∧ Across axes ps O' M z) :
    (A.card:ℝ) ≤ 2*(Classes.pay P C S.card/T) := by
  have ht := j.toContest.zp
  have hp := Classes.prime_product_pos ps O'
  have hc := h.constant.sub he
  obtain ⟨t,ht'⟩ := hc.fixed
  have hh : Classes.prodP ps O'/T^32*T^8 ≤ H :=
    (mul_le_mul_of_nonneg_right (div_le_self hp.le (one_le_pow₀ j.toContest.z1))
      (by positivity)).trans (j.large _ (he.trans h.places) ((card_le_card he).trans h.length))
  apply j.toContest.cell ha hc.inside inside_sub_P inter_subset_right safe_inside ht'
    (j.remaining h he hd t) (by positivity) hh (j.still_high h he hd) (j.safe_cap O' t)
  intro z hz
  obtain ⟨hs',hw,hz'⟩ := hs z hz
  exact ⟨hs',partner_safe hz'.last,hz'.target,mem_inter.mpr ⟨hw,hz'.other⟩,
    hz'.moves (ha.direct.all hz) t,hz'.swapped.moves (opposite_mem (ha.direct.all hz)) t⟩

end Grades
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

def FewOut (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι) (l : ℕ)
    (U : Finset ℂ) :=
  U ⊆ P ∧ ∀ x ∈ U, (outliers axes ps I x).card ≤ l

lemma FewOut.sub (h : FewOut axes ps I l U) (hv : V ⊆ U) : FewOut axes ps I l V :=
  ⟨hv.trans h.1,fun _ hx => h.2 _ (hv hx)⟩

lemma FewOut.trim (h : FewOut axes ps I l U) (ho : O ⊆ I) (ha : x ∈ U) (hb : y ∈ U) :
    ∃ D ⊆ O, (O \ D).card ≤ 2*l ∧ x ∈ inside axes ps D ∧ y ∈ inside axes ps D := by
  let S := outliers axes ps I x ∪ outliers axes ps I y
  have hs : S.card ≤ 2*l := (card_union_le ..).trans
    ((Nat.add_le_add (h.2 x ha) (h.2 y hb)).trans_eq (two_mul l).symm)
  have hm : O \ (O \ S) ⊆ S := by
    intro i hi
    obtain ⟨hi,h'⟩ := mem_sdiff.mp hi
    exact Classical.byContradiction (fun hn => h' (mem_sdiff.mpr ⟨hi,hn⟩))
  have he (w) (hw : w ∈ U) (hh : outliers axes ps I w ⊆ S) :
      w ∈ inside axes ps (O \ S) := by
    refine mem_filter.mpr ⟨h.1 hw,?_⟩
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    exact Classical.byContradiction fun hn =>
      hi' (hh (mem_filter.mpr ⟨ho hi,mem_sdiff.mpr ⟨h.1 hw,hn⟩⟩))
  exact ⟨O \ S,sdiff_subset,(card_le_card hm).trans hs,he x ha subset_union_left,
    he y hb subset_union_right⟩

def price (P : Finset ℂ) (C T : ℝ) (n : ℕ) (S : Finset ℂ) :=
  overhead n*(2*(Classes.pay P C S.card/T))

lemma price_add {S' : Finset ℂ} (h : Disjoint S S') :
    price P C T n (S ∪ S') = price P C T n S + price P C T n S' := by
  unfold price Classes.pay
  rw [card_union_of_disjoint h,Nat.cast_add]
  ring

def Priced (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι)
    (n : ℕ) (C H M T : ℝ) (U S W : Finset ℂ) :=
  ∃ L : ℂ → Finset ι, (∀ x ∈ S, L x ⊆ I ∧ (L x).card ≤ n) ∧
    ∀ A, Both P H A → (∀ z ∈ A, z.1.1 ∈ S ∧ z.1.2 ∈ partner axes ps (L z.1.1) M z.1.1 ∧
      z.2.1 ∈ U ∧ z.2.2 ∈ W) → (A.card:ℝ) ≤ price P C T n S

lemma priced_empty : Priced axes ps I n C H M T U ∅ W := by
  refine ⟨fun _ => ∅,by simp,?_⟩
  intro A ha h
  have he : A = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => notMem_empty _ (h z hz).1
  simp [he,price,Classes.pay]

lemma Priced.sub (h : Priced axes ps I n C H M T U S W) (hv : V ⊆ W) :
    Priced axes ps I n C H M T U S V := by
  obtain ⟨L,hL,he⟩ := h
  exact ⟨L,hL,fun A ha h' => he A ha fun z hz =>
    (h' _ hz).imp_right fun hh => hh.imp_right fun ht => ht.imp_right (fun h => hv h)⟩

lemma Priced.join {S' : Finset ℂ} (h : Priced axes ps I n C H M T U S W)
    (h' : Priced axes ps I n C H M T U S' W) (hd : Disjoint S S') :
    Priced axes ps I n C H M T U (S ∪ S') W := by
  obtain ⟨L,hL,he⟩ := h
  obtain ⟨L',hL',he'⟩ := h'
  let f (x) := if x ∈ S then L x else L' x
  have ha (x) (hx : x ∈ S) : f x = L x := if_pos hx
  have hb (x) (hx : x ∈ S') : f x = L' x := if_neg (disjoint_right.mp hd hx)
  refine ⟨f,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · rw [ha _ hx]; exact hL _ hx
    · rw [hb _ hx]; exact hL' _ hx
  intro A hg h
  rw [price_add hd]
  apply Classes.card_or (fun z => z.1.1 ∈ S) (fun z => z.1.1 ∈ S')
    (fun z hz => mem_union.mp (h z hz).1)
  · intro B hB hm
    apply he _ (hg.mono hB)
    intro z hz
    rw [← ha _ (hm z hz)]
    exact ⟨hm z hz,(h z (hB hz)).2⟩
  intro B hB hm
  apply he' _ (hg.mono hB)
  intro z hz
  rw [← hb _ (hm z hz)]
  exact ⟨hm z hz,(h z (hB hz)).2⟩

lemma Grades.priced (j : Grades P I ps C H T Y M n l)
    (hu : FewOut axes ps I l U) (hw : W ⊆ U) (h : Highest axes ps I n W S O T) :
    Priced axes ps I n C H M T U S W := by
  refine ⟨fun _ => O,fun _ _ => ⟨h.places,h.length⟩,?_⟩
  intro A ha hs
  apply (Classes.by_options (D:=A) (I:=O.powerset) (X:=2*(Classes.pay P C S.card/T))
    (fun z D => (O \ D).card ≤ 2*l ∧ Across axes ps D M z) ?_ ?_).trans
  · have := j.toContest.zp
    have := j.one
    have hL : 0 ≤ Erdos89.L P.card := (log_scale
      (by exact_mod_cast (show 1 ≤ P.card from j.nonempty))).trans' (by norm_num)
    rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (choices_le h.length) (by unfold Classes.pay; positivity)
  · intro z hz
    obtain ⟨hx,hy,hx',hy'⟩ := hs _ hz
    obtain ⟨D,hd,hl,h₁,h₂⟩ := hu.trim h.places hx' (hw hy')
    exact ⟨D,mem_powerset.mpr hd,hl,inside_anti hd (h.constant.inside hx),partner_anti hd hy,h₁,h₂⟩
  intro D hd B hB h'
  obtain rfl|⟨z,hz⟩ := eq_empty_or_nonempty B
  · have := j.toContest.zp
    have := j.one
    have hL : 0 ≤ Erdos89.L P.card := (log_scale
      (by exact_mod_cast (show 1 ≤ P.card from j.nonempty))).trans' (by norm_num)
    rw [card_empty,Nat.cast_zero]
    unfold Classes.pay
    positivity
  apply j.trimmed h (mem_powerset.mp hd) (h' z hz).1 (ha.mono hB)
  intro w hw
  exact ⟨(hs w (hB hw)).1,(hs w (hB hw)).2.2.2,(h' w hw).2⟩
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

variable (j : Grades P I ps C H T Y M n l)
include j

lemma paid (hu : U ⊆ P) (hs : S ⊆ U) (hw : W ⊆ U) (hw' : (P.card:ℝ) ≤ 4*v*W.card)
    (hp : Priced axes ps I n C H M T U S W) : (S.card:ℝ) ≤ P.card/v := by
  have hv := q.vp
  have hy := c.stage.yp
  have ht := j.toContest.zp
  rw [le_div_iff₀ hv,mul_comm]
  by_contra! h
  obtain ⟨L,hL,he⟩ := hp
  have hs' : (P.card:ℝ) ≤ 4*v*S.card := by linarith [mul_nonneg hv.le (Nat.cast_nonneg S.card)]
  obtain ⟨A,ha,h₁,h₂,hgt⟩ := q.many c d (hs.trans hu) (hw.trans hu) hs' hw' hL
  have hf : (A.card:ℝ) ≤ price P C T n S := by
    apply he _ ha
    intro z hz
    obtain ⟨hx,hy⟩ := mem_filter.mp (h₁ z hz)
    obtain ⟨hx',_⟩ := mem_filter.mp (h₂ z hz)
    exact ⟨(mem_product.mp hx).1,hy,hs (mem_product.mp hx').1,(mem_product.mp hx').2⟩
  apply hgt.not_ge
  apply hf.trans
  have hh : 0 ≤ Erdos89.L P.card :=
    (log_scale (by exact_mod_cast (show 1 ≤ P.card from j.nonempty))).trans' (by norm_num)
  have hc := c.stage.pos
  have ho : 0 ≤ overhead n := by linarith [overhead_one n]
  have hm : Classes.pay P C S.card ≤ Local.scale P C := by
    rw [← Classes.pay_id]
    unfold Classes.pay
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (hs.trans hu))) (by positivity)
  unfold price
  rw [le_div_iff₀ hy]
  calc
    _ = Classes.pay P C S.card * (2*overhead n*Y/T) := by ring
    _ ≤ _ := (mul_le_of_le_one_right (by unfold Classes.pay; positivity)
      ((div_le_one ht).mpr j.saving)).trans hm

lemma maintain (hu : FewOut axes ps I l U) (hu' : ((P \ U).card:ℝ) ≤ P.card/v)
    (hw : W ⊆ U) (hw' : (P.card:ℝ) ≤ 4*v*W.card)
    (hp : Priced axes ps I n C H M T U (U \ W) W)
    (h : Highest axes ps I n W S O T) :
    (P.card:ℝ) ≤ 4*v*(W \ S).card := by
  have hs := h.size d j.toContest.z1
  have h₁ := q.paid c d j hu.1 sdiff_subset hw hw' hp
  have h₂ := loss_trans hu' h₁
  have h₃ := q.vp
  have h₄ := q.save
  have h₅ : (S.card:ℝ) ≤ P.card/v :=
    hs.trans (div_le_div_of_nonneg_left (by positivity) h₃ (by linarith [q.ample]))
  have hh : ((P \ W).card:ℝ) + W.card = P.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (hw.trans hu.1)
  have hh' : ((W \ S).card:ℝ) + S.card = W.card := by
    exact_mod_cast card_sdiff_add_card_eq_card h.sub
  have hc : (P.card:ℝ) - (W \ S).card ≤ 3*(P.card/v) := by linarith
  rw [← mul_div_assoc,le_div_iff₀ h₃] at hc
  linarith [mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg P.card : (0:ℝ) ≤ P.card),
    mul_nonneg h₃.le (Nat.cast_nonneg (W \ S).card)]

lemma finish (hu : FewOut axes ps I l U) (hu' : ((P \ U).card:ℝ) ≤ P.card/v)
    (hw : W ⊆ U) (hw' : (P.card:ℝ) ≤ 4*v*W.card)
    (hp : Priced axes ps I n C H M T U (U \ W) W) :
    ∃ V ⊆ U, ((U \ V).card:ℝ) ≤ P.card/v ∧ Capped axes ps I n V (P.card*T^64) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases he : Capped axes ps I n W (P.card*T^64)
    · exact ⟨W,hw,q.paid c d j hu.1 sdiff_subset hw hw' hp,he⟩
    obtain ⟨S,O,h⟩ := choose_highest he
    have hss : W \ S ⊂ W := by
      refine ⟨sdiff_subset,fun h' => ?_⟩
      obtain ⟨x,hx⟩ := h.nonempty
      exact (mem_sdiff.mp (h' (h.sub hx))).2 hx
    apply ih _ hss (sdiff_subset.trans hw) (q.maintain c d j hu hu' hw hw' hp h)
    rw [sdiff_sdiff_eq_sdiff_union (h.sub.trans hw)]
    exact (hp.join (j.priced hu hw h) (disjoint_left.mpr
      (fun x hx hx' => (mem_sdiff.mp hx).2 (h.sub hx')))).sub sdiff_subset

theorem simultaneous (hu : FewOut axes ps I l U) (hu' : ((P \ U).card:ℝ) ≤ P.card/v) :
    ∃ V ⊆ U, ((P \ V).card:ℝ) ≤ 2*(P.card/v) ∧ Capped axes ps I n V (P.card*T^64) := by
  have hv := q.vp
  have hU : (P.card:ℝ) ≤ 4*v*U.card := by
    have hh : ((P \ U).card:ℝ) + U.card = P.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hu.1
    have he : (P.card:ℝ)/v ≤ P.card/2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [q.save])
    nlinarith [q.save,Nat.cast_nonneg (α:=ℝ) U.card]
  have hp : Priced axes ps I n C H M T U (U \ U) U := by rw [sdiff_self]; exact priced_empty
  obtain ⟨V,hV,h₁,h₂⟩ := q.finish c d j hu hu' (Subset.refl U) hU hp
  exact ⟨V,hV,(loss_trans hu' h₁).trans_eq (two_mul _).symm,h₂⟩

end Budget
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

/-- Class control is required even if the missing entries are treated as
wildcards. This includes the common extra symbol convention. -/
def Compatible (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) (S : Finset ℂ) :=
  ∀ i ∈ O, ∃ b, ∀ x ∈ S, x ∈ (axes i).common (ps i) P →
    ∀ y ∈ S, y ∈ (axes i).common (ps i) P →
      (axes i b).residue (ps i) x = (axes i b).residue (ps i) y

lemma Compatible.uniform (h : Compatible axes ps O S) (hd : O' ⊆ O)
    (hs : U ⊆ S) (hi : U ⊆ inside axes ps O') : Uniform axes ps O' U := by
  let t (i : O') := (h i (hd i.property)).choose
  refine ⟨hi,t,?_⟩
  intro x hx y hy
  funext i
  exact (h i (hd i.property)).choose_spec x (hs hx) ((mem_filter.mp (hi hx)).2 i i.property)
    y (hs hy) ((mem_filter.mp (hi hy)).2 i i.property)

lemma FewOut.cover (h : FewOut axes ps I l U) (ho : O ⊆ I) (hx : x ∈ U) :
    ∃ D ∈ O.powerset, (O \ D).card ≤ 2*l ∧ x ∈ inside axes ps D := by
  obtain ⟨D,hd,hl,hx',_⟩ := h.trim ho hx hx
  exact ⟨D,mem_powerset.mpr hd,hl,hx'⟩

structure Controlled (axes : ι → Pair P F) (ps : ι → Place F.K)
    (I : Finset ι) (U : Finset ℂ) (n l : ℕ) (T : ℝ) : Prop where
  few : FewOut axes ps I l U
  cap : ∀ O ⊆ I, O.card ≤ n → ∀ S ⊆ U, Compatible axes ps O S →
    S.card*Classes.prodP ps O ≤ P.card*T^66

lemma Grades.control (j : Grades P I ps C H T Y M n l) (hY : 1 ≤ Y)
    (h : FewOut axes ps I l U) (hc : Capped axes ps I n U (P.card*T^64)) :
    Controlled axes ps I U n l T := by
  refine ⟨h,?_⟩
  intro O ho hn S hs he
  have ht := j.toContest.zp
  have hp := Classes.prime_product_pos ps O
  have hb : (S.card:ℝ) ≤ (O.powerset.card:ℝ) * (P.card*T^65/Classes.prodP ps O) := by
    apply Classes.by_options (fun x D => (O \ D).card ≤ 2*l ∧ x ∈ inside axes ps D)
      (fun x hx => h.cover ho (hs hx))
    intro D hd A ha hD
    obtain rfl|⟨x,hx⟩ := eq_empty_or_nonempty A
    · rw [card_empty,Nat.cast_zero]; positivity
    have hd := mem_powerset.mp hd
    have he' := hc D (hd.trans ho) ((card_le_card hd).trans hn) A (ha.trans hs)
      (he.uniform hd ha (fun _ hx => (hD _ hx).2))
    rw [le_div_iff₀ hp]
    calc
      _ ≤ A.card*(T*Classes.prodP ps D) :=
        mul_le_mul_of_nonneg_left (j.omit_bound ho hd (hD _ hx).1) (Nat.cast_nonneg _)
      _ = A.card*Classes.prodP ps D*T := by ring
      _ ≤ P.card*T^64*T := mul_le_mul_of_nonneg_right he' ht.le
      _ = _ := by ring
  have h₁ : (O.powerset.card:ℝ) ≤ T := by
    rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    exact (choices_le hn).trans (le_trans (by nlinarith [overhead_one n]) j.saving)
  rw [← le_div_iff₀ hp]
  exact hb.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq (by ring))

namespace Controlled

lemma sub (h : Controlled axes ps I U n l T) (hv : V ⊆ U) : Controlled axes ps I V n l T :=
  ⟨h.few.sub hv,fun O ho hn S hs => h.cap O ho hn S (hs.trans hv)⟩

lemma joint (h : Controlled axes ps I U n l T) (ht : 1 ≤ T) (ho : O ⊆ I) (hn : O.card ≤ n)
    (M : ℝ) : Classes.JointCap U axes ps O M T := by
  intro D hd hc
  have hh : Compatible axes ps O D := by
    intro i hi
    obtain ⟨b,hb⟩ := hc i hi
    exact ⟨b,fun x hx _ y hy _ => hb _ hx _ hy⟩
  exact (mul_le_mul_of_nonneg_left (min_le_left ..) (Nat.cast_nonneg _)).trans
    ((h.cap O ho hn D hd hh).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ht (by decide)) (Nat.cast_nonneg _)))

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

structure Schedule (P : Finset ℂ) (I : Finset ι) (ps : ι → Place F.K)
    (C H R Y J N K Q Z B M u v T : ℝ) (k m n a : ℕ) : Prop where
  campaign : Campaign P I ps C H R Y J N K Q Z B M k m n
  budget : Budget I n u v R B N
  cuts : Cutoffs I ps M Y H n a
  grades : Grades P I ps C H T Y M n (8*a)
  size : 16*u < P.card
  area : 3*(4*(256*u^2))^(a+1) ≤ R

namespace Schedule
variable (s₀ : Schedule P I ps C H R Y J N K Q Z B M u v T k m n a)
include s₀

lemma sub (ho : O ⊆ I) : Schedule P O ps C H R Y J N K Q Z B M u v T k m n a where
  campaign := s₀.campaign.sub ho
  budget := {s₀.budget with places :=
    (Nat.cast_le.mpr (card_le_card ho)).trans s₀.budget.places}
  cuts := {s₀.cuts with prices := fun _ hd => s₀.cuts.prices _ (hd.trans ho)}
  grades := {s₀.grades with
    omitted := fun _ hd => s₀.grades.omitted _ (hd.trans ho)
    large := fun _ hd => s₀.grades.large _ (hd.trans ho)}
  size := s₀.size
  area := s₀.area

lemma slack : 1024*overhead n ≤ u :=
  le_trans (by nlinarith [s₀.budget.save,overhead_one n]) s₀.budget.slack

lemma big (ho : O ⊆ I) (hn : O.card = a) : M^9204 < Classes.prodP ps O := by
  have hm := s₀.campaign.mp
  have hy : 1 ≤ ((Y^64)^17)^8 := one_le_pow₀ (one_le_pow₀ (one_le_pow₀ s₀.cuts.y1))
  exact (show M^9204 < 2*M^9204 by linarith [show 0 < M^9204 by positivity]).trans_le
    ((le_mul_of_one_le_right (by positivity) hy).trans (s₀.cuts.prices _ ho hn))

lemma from_axes (h : ∀ i ∈ I, GoodAt (axes i) (ps i) u) :
    ∃ V ⊆ P, ((P \ V).card:ℝ) ≤ 2*(P.card/v) ∧ Controlled axes ps I V n (8*a) T := by
  have d : GoodList I ps axes u n := ⟨h,by linarith [s₀.slack,overhead_one n]⟩
  obtain ⟨U,hU,hc,ho⟩ := s₀.budget.bounded_outliers s₀.campaign d s₀.cuts
  have he : FewOut axes ps I (8*a) U := ⟨hU,ho⟩
  obtain ⟨V,hV,hv,ht⟩ := s₀.budget.simultaneous s₀.campaign d s₀.grades he hc
  exact ⟨V,hV.trans hU,hv,s₀.grades.control s₀.cuts.y1 (he.sub hV) ht⟩

/-- Proposition 16.1. The class estimate uses exponent 66 of the fixed
parameter T, independently of the requested length n of a sublist. -/
theorem control (h : Realization P F) :
    ∃ (axes : ι → Pair P F) (O : Finset ι), O ⊆ I ∧ ((I \ O).card:ℝ) ≤ u^3 ∧
      ∃ V ⊆ P, ((P \ V).card:ℝ) ≤ 2*(P.card/v) ∧ Controlled axes ps O V n (8*a) T := by
  have hn : a ≤ n := by have := s₀.cuts.length; omega
  have hs : 1024*(a:ℝ) ≤ u :=
    (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hn).trans (overhead_card n))
      (by norm_num)).trans s₀.slack
  obtain ⟨axes,O,ho,hc,hf⟩ := s₀.campaign.typical h
    (by linarith [s₀.slack,overhead_one n]) s₀.size s₀.cuts.pos hn hs s₀.area
    (fun D hd hl => s₀.big hd hl)
  exact ⟨axes,O,ho,hc,(s₀.sub ho).from_axes hf⟩

end Schedule
end Erdos89.Small

end
