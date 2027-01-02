module

public import Erdos89.Prescribed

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

lemma traded (hz : z ∈ all P) : z.swap ∈ all P := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_comparisons.mp hz
  exact mem_comparisons.mpr ⟨h₂,h₁,h₃.symm⟩

lemma trade_motion (hz : z ∈ all P) : ofPair z.swap = Classes.back false (ofPair z) := by
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hz
  apply eq_of_agree (mem_offDiag.mp h₂).2.2
  · have he := (first z).symm
    have hh : (ofPair z.swap).act z.2.1 = z.1.1 := first z.swap
    rw [hh,he]
    exact (Classes.back_left false (unit hz) z.1.1).symm
  · have he := (second (z:=z) (vec_ne_zero h₁)).symm
    have hh : (ofPair z.swap).act z.2.2 = z.1.2 := second (z:=z.swap) (vec_ne_zero h₂)
    rw [hh,he]
    exact (Classes.back_left false (unit hz) z.1.2).symm

lemma trade_middle (hz : z ∈ all P) (hm : Middle P H (ofPair z)) :
    Middle P H (ofPair z.swap) := by
  rw [trade_motion hz]
  have h : mass P (Classes.back false (ofPair z)) = mass P (ofPair z) :=
    Classes.back_num false P P (unit hz)
  exact ⟨Classes.back_unit false (unit hz),by rw [h]; exact hm.2⟩

lemma trade_both (h : Both P H A) : Both P H (A.image Prod.swap) := by
  constructor
  · constructor
    · intro z hz
      obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
      exact traded (h.direct.all hz')
    intro z hz
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    exact trade_middle (h.direct.all hz') (h.direct.mid z hz')
  constructor
  · intro z hz
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    obtain ⟨z,hz'',rfl⟩ := mem_image.mp hz'
    exact traded (z:=Cells.flip z) (h.flip.all (mem_image_of_mem Cells.flip hz''))
  intro z hz
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  obtain ⟨z,hz'',rfl⟩ := mem_image.mp hz'
  have he := mem_image_of_mem Cells.flip hz''
  exact trade_middle (z:=Cells.flip z) (h.flip.all he) (h.flip.mid _ he)

lemma switch_both (h : Both P H A) : Both P H (A.image opposite) := by
  refine ⟨h.other,?_⟩
  rw [image_image,show opposite ∘ opposite = id by rfl,image_id]
  exact h.direct

lemma ordered_compare (h : Many P H T D D) (f : ℂ → ℝ) :
    ∃ A, Both P H A ∧ (∀ z ∈ A, z.1 ∈ D ∧ z.2 ∈ D ∧ f z.1.1 ≤ f z.2.1) ∧
      T < 2*(A.card:ℝ) := by
  obtain ⟨A,ha,h₁,h₂,hh⟩ := h
  let q (z : Comparison) := f z.1.1 ≤ f z.2.1
  by_cases hq : T < 2*((A.filter q).card:ℝ)
  · refine ⟨_,ha.mono (filter_subset q A),?_,hq⟩
    intro z hz
    obtain ⟨hz,hq⟩ := mem_filter.mp hz
    exact ⟨h₁ _ hz,h₂ _ hz,hq⟩
  let E := A.filter fun z => ¬q z
  have he : ((A.filter q).card:ℝ) + E.card = A.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=A) q
  refine ⟨_,trade_both (ha.mono (show E ⊆ A from filter_subset ..)),?_,?_⟩
  · intro z hz
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    obtain ⟨hz'',hl⟩ := mem_filter.mp hz'
    exact ⟨h₂ _ hz'',h₁ _ hz'',le_of_not_ge hl⟩
  rw [card_image_of_injective _ Prod.swap_injective]
  linarith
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

/-- The first several exceptional primes, with the last prime retained as a cutoff. -/
def outliers (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι) (x : ℂ) :=
  I.filter fun i => x ∈ (axes i).bad (ps i) P

structure Ranked (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι) (k : ℕ)
    (x : ℂ) (O : Finset ι) (v : ℝ) : Prop where
  size : O.card = k
  sub : O ⊆ I
  out : Out axes ps O x
  low : ∀ i ∈ O, (prime (ps i):ℝ) ≤ v
  fill : ∀ i ∈ I, x ∈ (axes i).bad (ps i) P → (prime (ps i):ℝ) ≤ v → i ∈ O

lemma initial (hp : Set.InjOn (prime ∘ ps) ↑I) (hk : 0 < k)
    (hx : k ≤ (outliers axes ps I x).card) :
    ∃ O v, Ranked axes ps I k x O v := by
  let S := outliers axes ps I x
  let q (i : ι) : ℝ := prime (ps i)
  obtain ⟨O,hO,hmin⟩ := exists_min_image (S.powersetCard k) (fun D => ∑ i ∈ D, q i)
    (powersetCard_nonempty.mpr hx)
  obtain ⟨hs,ho⟩ := mem_powersetCard.mp hO
  obtain ⟨j,hj,hmax⟩ := exists_max_image O q (card_pos.mp (ho.symm ▸ hk))
  have hsub : O ⊆ I := hs.trans (filter_subset ..)
  refine ⟨O,q j,ho,hsub,fun i hi => (mem_filter.mp (hs hi)).2,hmax,?_⟩
  intro i hi he hle
  by_contra hn
  have h' : i ∉ O.erase j := notMem_mono (erase_subset ..) hn
  have ht : insert i (O.erase j) ∈ S.powersetCard k := by
    refine mem_powersetCard.mpr ⟨insert_subset (mem_filter.mpr ⟨hi,he⟩)
      ((erase_subset ..).trans hs),?_⟩
    rw [card_insert_of_notMem h',card_erase_of_mem hj,ho]
    omega
  have hm := hmin _ ht
  rw [sum_insert h'] at hm
  have hl : q i ≤ q j := hle
  have heq : q i = q j := by linarith [sum_erase_add O q hj]
  have heq' : prime (ps i) = prime (ps j) := Nat.cast_injective (R:=ℝ) heq
  exact hn ((hp hi (hsub hj) heq').symm ▸ hj)

lemma first_lists (hp : Set.InjOn (prime ∘ ps) ↑I) (hk : 0 < k)
    (h : ∀ x ∈ U, k ≤ (outliers axes ps I x).card) :
    ∃ (L : ℂ → Finset ι) (f : ℂ → ℝ), ∀ x ∈ U, Ranked axes ps I k x (L x) (f x) := by
  have h' (x) : ∃ O v, x ∈ U → Ranked axes ps I k x O v := by
    by_cases hx : x ∈ U
    · obtain ⟨O,v,hv⟩ := initial hp hk (h x hx)
      exact ⟨O,v,fun _ => hv⟩
    · exact ⟨∅,0,fun hu => (hx hu).elim⟩
  choose L f hf using h'
  exact ⟨L,f,hf⟩

lemma large_product (hx : s.1 ∈ (axes i).bad (ps i) P)
    (hy : s.2 ∈ partner axes ps O M s.1) (hi : i ∈ O) :
    1 < (axes i).product (ps i) s := by
  obtain ⟨_,b,hb⟩ := Pair.bad_iff.mp hx
  have hm (b : Bool) := inside_axis hi b s.2 (safe_inside (partner_safe hy))
  rw [Pair.both (axes i) (ps i) b]
  have hq : 1 ≤ val (ps i) ((axes i (!b)).delta s) := by
    by_cases h : val (ps i) ((axes i (!b)).atPt s.1) ≤ 1
    · exact le_of_not_gt fun he => partner_ne hy hi (!b)
        ((red_iff (hm (!b)) h).mpr he).symm
    exact (far_delta (lt_of_not_ge h) (hm (!b))).le
  have he := mul_le_mul_right hq (val (ps i) ((axes i b).delta s))
  rw [mul_one] at he
  exact lt_of_lt_of_le (far_delta hb (hm b)) he

def SortedPair (L : ℂ → Finset ι) (f : ℂ → ℝ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (M : ℝ) (U : Finset ℂ) (s : Segment) :=
  s.1 ∈ U ∧ s.2 ∈ U ∧ f s.1 ≤ f s.2 ∧ s.2 ∈ partner axes ps (L s.1) M s.1

def Ordered (L : ℂ → Finset ι) (f : ℂ → ℝ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (M : ℝ) (U : Finset ℂ) (z : Comparison) :=
  SortedPair L f axes ps M U z.1 ∧ SortedPair L f axes ps M U z.2 ∧ f z.1.1 ≤ f z.2.1

lemma Ordered.overlap (h : Ordered L f axes ps M U z)
    (hl : ∀ x ∈ U, Ranked axes ps I k x (L x) (f x))
    (hz : z ∈ all P) (hi : i ∈ L z.1.1) :
    i ∈ L z.2.1 ∨ i ∈ L z.2.2 := by
  have h₁ := hl _ h.1.1
  have h₂ := hl _ h.2.1.1
  have h₃ := hl _ h.2.1.2.1
  have he := large_product (s:=z.1) (h₁.out i hi) h.1.2.2.2 hi
  rw [Pair.product_eq _ _ hz] at he
  have hf := (h₁.low _ hi).trans h.2.2
  obtain ⟨ha,hb,-⟩ := mem_offDiag.mp (mem_comparisons.mp hz).2.1
  by_contra! hh
  exact he.not_ge (Pair.product_le (mem_product.mpr
    ⟨Classical.byContradiction fun h' => hh.1 (h₂.fill _ (h₁.sub hi) (mem_sdiff.mpr ⟨ha,h'⟩) hf),
      Classical.byContradiction fun h' => hh.2 (h₃.fill _ (h₁.sub hi) (mem_sdiff.mpr ⟨hb,h'⟩)
        (hf.trans h.2.1.2.2.1))⟩))

lemma Ordered.one_inside (h : Ordered L f axes ps M U z)
    (hl : ∀ x ∈ U, Ranked axes ps I k x (L x) (f x))
    (hz : z ∈ all P) (hi : i ∈ L z.1.1) :
    z.2.1 ∈ (axes i).common (ps i) P ∨ z.2.2 ∈ (axes i).common (ps i) P := by
  refine or_iff_not_imp_left.mpr fun he => ?_
  have hx := (mem_offDiag.mp (mem_comparisons.mp hz).2.1).1
  have h₁ := hl _ h.1.1
  have hi' := (hl _ h.2.1.1).fill i (h₁.sub hi) (mem_sdiff.mpr ⟨hx,he⟩)
    ((h₁.low _ hi).trans h.2.2)
  exact (mem_filter.mp (safe_inside (partner_safe h.2.1.2.2.2))).2 _ hi'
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

structure Budget (I : Finset ι) (n : ℕ) (u v R B N : ℝ) : Prop where
  places : (I.card:ℝ) ≤ B
  list : (n:ℝ)+1 ≤ B
  count : B^(n+1)*B^(2*n) ≤ N
  slack : 1000*overhead n*v ≤ u
  save : 16 ≤ v
  gain : u^4 ≤ R

namespace Budget
variable (q : Budget I n u v R B N)
include q

lemma b1 : 1 ≤ B := by linarith [q.list,Nat.cast_nonneg (α:=ℝ) n]

lemma bp : 0 < B := by linarith [q.b1]

lemma vp : 0 < v := by linarith [q.save]

lemma ample : 1000*v ≤ u :=
  (mul_le_mul_of_nonneg_right (show 1000 ≤ 1000*overhead n by linarith [overhead_one n])
    q.vp.le).trans q.slack

lemma area : 32*v^2 ≤ R := by
  have h : 1 ≤ u := by linarith [q.save,q.ample]
  have := q.vp
  have ht := pow_le_pow_left₀ (by positivity) q.ample 2
  exact (show 32*v^2 ≤ u^2 by nlinarith).trans
    ((pow_le_pow_right₀ h (by decide)).trans q.gain)

lemma range_bound (h : ∀ x ∈ U, L x ⊆ I ∧ (L x).card ≤ n) :
    ((U.image L).card:ℝ) ≤ B^(n+1) := by
  have hs : U.image L ⊆ Classes.shortLists I n := by
    intro D hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact Classes.mem_shortLists (h x hx).1 (Nat.cast_le.mpr (h x hx).2)
  have ht := Classes.card_shortLists q.b1 q.places (n:ℝ)
  rw [Nat.floor_natCast,Nat.cast_add,Nat.cast_one] at ht
  apply (Nat.cast_le.mpr (card_le_card hs)).trans (ht.trans ?_)
  rw [pow_succ',mul_comm B]
  have := q.bp
  exact (mul_le_mul_of_nonneg_right q.list (by positivity)).trans_eq (mul_comm ..)

variable (c : Campaign P I ps C H R Y J N K Q Z B M k m n)
include c

local instance resCount (p : Place F.K) : Fintype (Res p) := Fintype.ofFinite _

lemma label_bound (ho : O ⊆ I) (hn : O.card ≤ n) :
    (Fintype.card (∀ i : O × Bool, Res (ps i.1)):ℝ) ≤ B^(2*n) := by
  have := q.bp
  rw [Fintype.card_pi,Nat.cast_prod]
  apply (Finset.prod_le_prod₀ (g:=fun _ => B) (fun _ _ => Nat.cast_nonneg _) ?_).trans
  · rw [prod_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
    exact pow_le_pow_right₀ q.b1 (by omega)
  intro i hi
  rw [← Nat.card_eq_fintype_card,FinitePlace.card_res]
  exact c.norm _ (ho i.1.property)

lemma partner_count (h : ∀ x ∈ U, L x ⊆ I ∧ (L x).card ≤ n) :
    ((U.image (fun x => partner axes ps (L x) M x)).card:ℝ) ≤ N := by
  have := q.bp
  apply (Spatial.image_by _ (q.range_bound h) (by positivity : 0 ≤ B^(2*n)) ?_).trans q.count
  intro W hw he
  obtain rfl|⟨x,hx⟩ := eq_empty_or_nonempty W
  · rw [image_empty,card_empty,Nat.cast_zero]; positivity
  let O := L x
  let g (x : ℂ) (i : O × Bool) := (axes i.1 (i.2)).residue (ps i.1) x
  have hg := (Nat.cast_le.mpr (card_le_univ (W.image g))).trans
    (q.label_bound c (h _ (hw hx)).1 (h _ (hw hx)).2)
  apply (Spatial.image_by _ hg (by norm_num : (0:ℝ) ≤ 1) ?_).trans_eq (mul_one _)
  intro S hs hf
  apply Nat.cast_le_one.mpr
  apply card_le_one.mpr
  intro p hp p' hp'
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp'
  rw [he y (hs hy) x hx,he z (hs hz) x hx]
  have hm (i) (hi : i ∈ O) (b) :
      (axes i b).residue (ps i) y = (axes i b).residue (ps i) z :=
    congrFun (hf y hy z hz) (⟨i,hi⟩,b)
  ext w
  simp only [partner,mem_filter]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi =>
    forall_congr' fun b => ?_
  rw [hm i hi b]

def roads (axes : ι → Pair P F) (ps : ι → Place F.K) (L : ℂ → Finset ι)
    (M : ℝ) (U V : Finset ℂ) :=
  (U ×ˢ V).filter fun s => s.2 ∈ partner axes ps (L s.1) M s.1

lemma tiles (h : ∀ x ∈ U, L x ⊆ I ∧ (L x).card ≤ n) :
    Tiled (roads axes ps L M U V) N := by
  convert (Tiled.by_first (V:=V) (fun x => partner axes ps (L x) M x) (fun E y => y ∈ E)).mono
    (q.partner_count c h) using 1
  ext
  simp [roads]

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

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

namespace Budget
variable (q : Budget I n u v R B N) (c : Campaign P I ps C H R Y J N K Q Z B M k m n)
    (d : GoodList I ps axes u n)
include q c d

lemma missing (hv : V ⊆ P) (hv' : (P.card:ℝ) ≤ 4*v*V.card)
    (ho : O ⊆ I) (hn : O.card ≤ n) (x : ℂ) :
    ((V \ partner axes ps O M x).card:ℝ) ≤ V.card/2 := by
  have hu := d.up
  have hf := c.partner_loss d ho hn q.gain x
  have hm : V \ partner axes ps O M x ⊆ P \ partner axes ps O M x :=
    sdiff_subset_sdiff hv (Subset.refl _)
  apply (Nat.cast_le.mpr (card_le_card hm)).trans (hf.trans ?_)
  rw [← mul_div_assoc,div_le_iff₀ hu]
  have hh : 0 ≤ overhead n := by linarith [overhead_one n]
  calc
    _ ≤ 5*overhead n*(4*v*V.card) := by gcongr
    _ = V.card/2*(40*overhead n*v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [q.vp,q.slack]) (by positivity)

lemma many (hu : U ⊆ P) (hv : V ⊆ P) (hu' : (P.card:ℝ) ≤ 4*v*U.card)
    (hv' : (P.card:ℝ) ≤ 4*v*V.card) (h : ∀ x ∈ U, L x ⊆ I ∧ (L x).card ≤ n) :
    Many P H (Local.scale P C/Y) (roads axes ps L M U V) (roads axes ps L M U V) := by
  let D := roads axes ps L M U V
  have hd : D ⊆ U ×ˢ V := filter_subset ..
  have he : (((U ×ˢ V) \ D).card:ℝ) ≤ U.card*((V.card:ℝ)/2) := by
    apply Spatial.count_by (f:=Prod.fst) (I:=U) (fun _ hs =>
      (mem_product.mp (mem_sdiff.mp hs).1).1) le_rfl (by positivity)
    intro W hw hf
    obtain rfl|⟨s,hs⟩ := eq_empty_or_nonempty W
    · rw [card_empty,Nat.cast_zero]; positivity
    have hx := (mem_product.mp (mem_sdiff.mp (hw hs)).1).1
    apply le_trans _ (q.missing c d hv hv' (h _ hx).1 (h _ hx).2 s.1)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.snd
    · intro y hy
      obtain ⟨hy',hne⟩ := mem_sdiff.mp (hw hy)
      apply mem_sdiff.mpr
      refine ⟨(mem_product.mp hy').2,?_⟩
      rw [← hf _ hy _ hs]
      exact fun h' => hne (mem_filter.mpr ⟨hy',h'⟩)
    exact fun _ ha _ hb h => Prod.ext (hf _ ha _ hb) h
  have ht : (((U ×ˢ V) \ D).card:ℝ) + D.card = (U.card:ℝ)*V.card := by
    exact_mod_cast (card_sdiff_add_card_eq_card hd).trans (card_product ..)
  have hl : (U.card:ℝ)*V.card ≤ 2*D.card := by linarith
  apply c.stage.compare (q.tiles c h) (hd.trans (product_subset_product hu hv))
  have hv₀ := q.vp
  calc
    _ ≤ 4*v*U.card*(4*v*V.card) := by rw [sq]; gcongr
    _ = 16*v^2*((U.card:ℝ)*V.card) := by ring
    _ ≤ 16*v^2*(2*D.card) := by gcongr
    _ = 32*v^2*D.card := by ring
    _ ≤ R*D.card := mul_le_mul_of_nonneg_right q.area (by positivity)

lemma ordered (hu : U ⊆ P) (hu' : (P.card:ℝ) ≤ 2*v*U.card)
    (hl : ∀ x ∈ U, Ranked axes ps I a x (L x) (f x)) (hn : a ≤ n) :
    ∃ A, Both P H A ∧ (∀ z ∈ A, Ordered L f axes ps M U z) ∧
      Local.scale P C/Y < 2*(A.card:ℝ) := by
  have hv := q.vp
  have hU : U.Nonempty := by
    by_contra h'
    rw [not_nonempty_iff_eq_empty.mp h',card_empty,Nat.cast_zero,mul_zero] at hu'
    exact c.stage.np.not_ge hu'
  obtain ⟨t,ht⟩ := exists_median hU f
  let X := U.filter fun x => f x ≤ t
  let Y₁ := U.filter fun x => t ≤ f x
  have hs : X ⊆ U := filter_subset ..
  have ht' : Y₁ ⊆ U := filter_subset ..
  have hX : (P.card:ℝ) ≤ 4*v*X.card := hu'.trans
    ((mul_le_mul_of_nonneg_left ht.below (by positivity)).trans_eq (by unfold X;ring))
  have hY : (P.card:ℝ) ≤ 4*v*Y₁.card := hu'.trans
    ((mul_le_mul_of_nonneg_left ht.above (by positivity)).trans_eq (by unfold Y₁;ring))
  have h (x) (hx : x ∈ X) : L x ⊆ I ∧ (L x).card ≤ n :=
    ⟨(hl _ (hs hx)).sub, (hl _ (hs hx)).size.le.trans hn⟩
  have he (s) (h : s ∈ roads axes ps L M X Y₁) : SortedPair L f axes ps M U s := by
    obtain ⟨h,h'⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact ⟨hs ha,ht' hb,(mem_filter.mp ha).2.trans (mem_filter.mp hb).2,h'⟩
  obtain ⟨A,ha,hA,hc⟩ := ordered_compare (q.many c d (hs.trans hu) (ht'.trans hu) hX hY h) f
  exact ⟨A,ha,fun z hz => ⟨he _ (hA z hz).1,he _ (hA z hz).2.1,(hA z hz).2.2⟩,hc⟩

end Budget
end Erdos89.Small

end
