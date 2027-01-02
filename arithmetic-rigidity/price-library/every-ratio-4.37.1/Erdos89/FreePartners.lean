module

public import Erdos89.MixedRectangles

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

structure Chosen (X : Axis P F b) (p : Place F.K) (u : ℝ) : Prop where
  lower : P.card/u ≤ (X.interior p P).card
  diffuse : ∀ t, freq (X.interior p P) (X.residue p) t < P.card/u

structure Typical (X : Axis P F b) (p : Place F.K) (u : ℝ) : Prop extends Chosen X p u where
  outside : ((P \ X.interior p P).card:ℝ) < P.card/u

def GoodAt (L : Pair P F) (p : Place F.K) (u : ℝ) := ∀ b, Typical (L b) p u

lemma choose_all (h : Realization P F) (ps : ι → Place F.K) (hu : 1 ≤ u)
    (hp : 16*u < P.card) : ∃ axes : ι → Pair P F, ∀ i b, Chosen (axes i b) (ps i) u := by
  have hu' : 0 < u := by linarith
  have hh (i : ι) (b) : ∃ X : Axis P F b, Chosen X (ps i) u := by
    obtain ⟨X,h1,h2⟩ := (Axis.original h b).ball (ps i) (Subset.refl _)
      (by rw [lt_div_iff₀ hu']; linarith : (1:ℝ) < P.card/u)
      (div_le_self (Nat.cast_nonneg _) hu)
    exact ⟨X,h1,h2⟩
  choose axes hax using hh
  exact ⟨axes,hax⟩

lemma bad_rectangle (h : Realization P F) (hu : 1 ≤ u) (hp : 16*u < P.card)
    (hc : Chosen X p u) (hb : ¬ Typical X p u) :
    ∃ U ⊆ P, ∃ V ⊆ P, (P.card:ℝ)^2 ≤ (256*u^2)*U.card*V.card ∧
      Split (F:=F) P U V p := by
  let Q := X.interior p P
  have h₁ : P.card/u ≤ Q.card := hc.lower
  have h₂ : P.card/u ≤ (P \ Q).card := le_of_not_gt fun h' => hb ⟨hc,h'⟩
  have hu' : 0 < u := by linarith
  have ht : 16 < Q.card := by
    exact_mod_cast (lt_of_lt_of_le ((lt_div_iff₀ hu').mpr hp) h₁)
  obtain ⟨U,hU,V,hV,hu₀,hv₀,Y,hsep⟩ := other_coordinate (Axis.original h (!b))
    p (interior_sub X p P) ht (P \ Q)
  refine ⟨U,hU.trans (interior_sub ..),V,hV.trans sdiff_subset,?_,
    b,X,Y,inside_sub (X.inside_interior p P) hU,fun _ hx => Axis.outside (hV hx),hsep⟩
  have h₃ : (P.card:ℝ)/u ≤ 16*U.card := h₁.trans (by exact_mod_cast hu₀)
  have h₄ : (P.card:ℝ)/u ≤ 16*V.card := h₂.trans (by exact_mod_cast hv₀)
  exact (sq (P.card:ℝ)).le.trans
    ((mul_le_mul ((div_le_iff₀ hu').mp h₃) ((div_le_iff₀ hu').mp h₄)
      (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring))

theorem Campaign.typical (c : Campaign P I ps C H R Y J N K Q Z B M k m n)
    (h : Realization P F) (hu : 1 ≤ u) (hp : 16*u < P.card)
    (ha : 1 ≤ a) (hn : a ≤ n) (h₀ : 1024*(a:ℝ) ≤ u)
    (hR : 3*(4*(256*u^2))^(a+1) ≤ R)
    (hbig : ∀ D ⊆ I, D.card = a → M^9204 < Classes.prodP ps D) :
    ∃ (axes : ι → Pair P F) (O : Finset ι), O ⊆ I ∧ ((I \ O).card:ℝ) ≤ u^3 ∧
      ∀ i ∈ O, GoodAt (axes i) (ps i) u := by
  obtain ⟨axes,ha'⟩ := choose_all h ps hu hp
  let O := I.filter fun i => GoodAt (axes i) (ps i) u
  refine ⟨axes,O,filter_subset ..,?_,fun _ hi => (mem_filter.mp hi).2⟩
  have hh : (I \ O).card < 4*(256*u^2)*a := by
    apply c.no_family sdiff_subset (by positivity) ha hn hR hbig
    intro i hi
    obtain ⟨hi,hb⟩ := mem_sdiff.mp hi
    obtain ⟨b,hb⟩ := not_forall.mp (fun h' => hb (mem_filter.mpr ⟨hi,h'⟩))
    exact bad_rectangle h hu hp (ha' i b) hb
  exact hh.le.trans (by nlinarith [mul_le_mul_of_nonneg_right h₀ (sq_nonneg u)])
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

/-- Separate any fixed number of diffuse colorings. Only the second side
needs a bound on its classes. -/
lemma separate_all {α : Type} {β : α → Type} [∀ j, DecidableEq (β j)]
    (D : Finset α) (f : ∀ j, ℂ → β j)
    (h : ∀ j ∈ D, ∀ t, (4:ℝ)^D.card * freq V (f j) t ≤ V.card) (U : Finset ℂ) :
    ∃ U' ⊆ U, ∃ V' ⊆ V, (U.card:ℝ) ≤ 4^D.card * U'.card ∧
      (V.card:ℝ) ≤ 4^D.card * V'.card ∧
      ∀ j ∈ D, ∀ x ∈ U', ∀ y ∈ V', f j x ≠ f j y := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨U,Subset.refl _,V,Subset.refl _,by simp,by simp,by simp⟩
  | @insert j D hj ih =>
    rw [card_insert_of_notMem hj] at *
    have h' : ∀ i ∈ D, ∀ t, (4:ℝ)^D.card * freq V (f i) t ≤ V.card := by
      intro i hi t
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
        (Nat.le_succ _)) (by unfold freq; positivity)).trans (h i (mem_insert_of_mem hi) t)
    obtain ⟨U₁,hU₁,V₁,hV₁,hu,hv,hf⟩ := ih h'
    have hj' (t) : 4 * (V₁.filter fun y => f j y = t).card ≤ V₁.card := by
      have he : (4:ℝ)^D.card * (4 * freq V₁ (f j) t) ≤ (4:ℝ)^D.card * V₁.card := by
        rw [← mul_assoc, ← pow_succ]
        have hm : freq V₁ (f j) t ≤ freq V (f j) t :=
          Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hV₁))
        exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans
          ((h j (mem_insert_self ..) t).trans hv)
      have he' := le_of_mul_le_mul_left he (by positivity)
      unfold freq at he'
      exact_mod_cast he'
    obtain ⟨S,hS,T,hT,h₁,h₂,h₃⟩ := distinct_labels (D:=U₁) (f j) hj'
    simp only [pow_succ, mul_assoc]
    refine ⟨S,hS.trans hU₁,T,hT.trans hV₁,hu.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)),
      hv.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)),?_⟩
    · exact_mod_cast (show U₁.card ≤ 4*S.card by omega)
    · exact_mod_cast h₂
    intro i hi x hx y hy
    rcases mem_insert.mp hi with rfl|hi
    · exact h₃ x hx y hy
    exact hf i hi x (hS hx) y (hT hy)

def overhead (n : ℕ) : ℝ := 4^(2*n)

lemma overhead_mono (hn : m ≤ n) : overhead m ≤ overhead n :=
  pow_le_pow_right₀ (by norm_num) (by omega)

lemma overhead_one (n : ℕ) : 1 ≤ overhead n := one_le_pow₀ (by norm_num)

lemma overhead_card (n : ℕ) : (n:ℝ) ≤ overhead n := by
  have h : n ≤ (4:ℕ)^(2*n) := (Nat.lt_two_pow_self (n:=n)).le.trans
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) _).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  unfold overhead
  exact_mod_cast h

def inside (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) :=
  P.filter fun x => ∀ i ∈ O, x ∈ (axes i).common (ps i) P

lemma inside_sub_P : inside axes ps O ⊆ P := filter_subset ..

lemma inside_anti (h : O ⊆ O') : inside axes ps O' ⊆ inside axes ps O :=
  fun _ hx => mem_filter.mpr ⟨inside_sub_P hx, fun _ hi => (mem_filter.mp hx).2 _ (h hi)⟩

lemma inside_axis (hi : i ∈ O) (b : Bool) :
    (axes i b).inside (ps i) (inside axes ps O) :=
  fun _ hx => (Pair.common_iff.mp ((mem_filter.mp hx).2 i hi)).2 b

lemma inside_interior (hi : i ∈ O) (b : Bool) :
    inside axes ps O ⊆ (axes i b).interior (ps i) P :=
  fun _ hx => mem_filter.mpr ⟨inside_sub_P hx, inside_axis hi b _ hx⟩

structure GoodList (I : Finset ι) (ps : ι → Place F.K) (axes : ι → Pair P F)
    (u : ℝ) (n : ℕ) : Prop where
  good : ∀ i ∈ I, GoodAt (axes i) (ps i) u
  size : 100 * overhead n ≤ u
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

variable (d : GoodList I ps axes u n)
include d

namespace GoodList

lemma big : 100 ≤ u := by linarith [d.size, overhead_one n]

lemma up : 0 < u := by linarith [d.big]

lemma total (ho : O ⊆ I) (hn : O.card ≤ n)
    (bad : ∀ i : ι, Bool → ℂ → Prop)
    (hb : ∀ x ∈ S, ∃ i ∈ O, ∃ b, bad i b x)
    (hc : ∀ i ∈ O, ∀ b, ∀ A ⊆ S, (∀ x ∈ A, bad i b x) → (A.card:ℝ) ≤ P.card/u) :
    (S.card:ℝ) ≤ 2*overhead n*(P.card/u) := by
  have he : (O.card:ℝ) ≤ overhead n := (Nat.cast_le.mpr hn).trans (overhead_card n)
  have hu := d.up
  apply (Classes.by_options (I:=O ×ˢ (univ : Finset Bool)) (X:=(P.card:ℝ)/u)
    (fun x j => bad j.1 j.2 x) (D:=S) ?_ ?_).trans
  · simp only [card_product, card_univ, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro x hx
    obtain ⟨i,hi,b,h⟩ := hb x hx
    exact ⟨(i,b),mem_product.mpr ⟨hi,mem_univ _⟩,h⟩
  · exact fun j hj => hc _ (mem_product.mp hj).1 _

lemma inside_loss (ho : O ⊆ I) (hn : O.card ≤ n) :
    ((P \ inside axes ps O).card:ℝ) ≤ 2*overhead n*(P.card/u) := by
  apply d.total ho hn (fun i b x => x ∈ P \ (axes i b).interior (ps i) P)
  · intro x hx
    obtain ⟨hx,h⟩ := mem_sdiff.mp hx
    by_contra! he
    refine h (mem_filter.mpr ⟨hx, fun i hi => Pair.common_iff.mpr ⟨hx,fun b => ?_⟩⟩)
    exact le_of_not_gt fun ht =>
      he i hi b (mem_sdiff.mpr ⟨hx,fun hx' => ht.not_ge (mem_filter.mp hx').2⟩)
  · intro i hi b A _ h
    exact (Nat.cast_le.mpr (card_le_card (show A ⊆ _ from fun x hx => h x hx))).trans
      (d.good _ (ho hi) b).outside.le

lemma inside_size (ho : O ⊆ I) (hn : O.card ≤ n) :
    (P.card:ℝ) ≤ 2*(inside axes ps O).card := by
  have h := d.inside_loss ho hn
  have h1 : (((P \ inside axes ps O).card:ℝ) + (inside axes ps O).card) = P.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (s:=inside axes ps O) inside_sub_P
  have he : 2 * overhead n * (P.card/u) ≤ (P.card:ℝ)/2 := by
    rw [← mul_div_assoc, div_le_iff₀ d.up]
    nlinarith [mul_le_mul_of_nonneg_right d.size (Nat.cast_nonneg P.card : (0:ℝ) ≤ P.card),
      mul_nonneg (show 0 ≤ overhead n by linarith [overhead_one n])
        (Nat.cast_nonneg P.card : (0:ℝ) ≤ P.card)]
  linarith

lemma separated (ho : O ⊆ I) (hn : O.card ≤ n)
    (hR : u^4 ≤ R) (hU : U ⊆ inside axes ps O) (hc : (P.card:ℝ)/u ≤ U.card) :
    ∃ S ⊆ U, ∃ V ⊆ inside axes ps O, (P.card:ℝ)^2 ≤ R*S.card*V.card ∧
      ∀ i ∈ O, ∀ b, (axes i b).Normal (ps i) S V := by
  let D := O ×ˢ (univ : Finset Bool)
  let f (j : ι × Bool) := (axes j.1 j.2).residue (ps j.1)
  have hu := d.up
  have hv := d.inside_size ho hn
  have hd : (4:ℝ)^D.card ≤ u/2 := by
    have h : (4:ℝ)^D.card = overhead O.card := by
      simp [D,overhead,mul_comm]
    rw [h]
    linarith [overhead_mono hn,d.size]
  have hh : ∀ j ∈ D, ∀ t, (4:ℝ)^D.card * freq (inside axes ps O) (f j) t ≤
      (inside axes ps O).card := by
    rintro ⟨i,b⟩ hj t
    have hi := (mem_product.mp hj).1
    have h₁ : freq (inside axes ps O) (f (i,b)) t ≤ P.card/u :=
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (inside_interior hi b)))).trans
        ((d.good i (ho hi) b).diffuse t).le
    exact (mul_le_mul hd h₁ (by unfold freq; positivity) (by positivity)).trans
      (by rw [show u/2 * (P.card/u) = (P.card:ℝ)/2 by field_simp]; linarith)
  obtain ⟨S,hS,V,hV,hs,hv',he⟩ := separate_all D f hh U
  refine ⟨S,hS,V,hV,?_,fun i hi b => normal_of_distinct
    (inside_sub (inside_axis hi b) (hS.trans hU)) (inside_sub (inside_axis hi b) hV)
    (he (i,b) (mem_product.mpr ⟨hi, mem_univ _⟩))⟩
  have hs₂ : (P.card:ℝ) ≤ u^2*S.card := ((div_le_iff₀ hu).mp (hc.trans hs)).trans
    (by rw [mul_comm _ u,sq,mul_assoc]; gcongr; linarith)
  have hv₂ : (P.card:ℝ) ≤ u^2*V.card := hv.trans
    ((mul_le_mul_of_nonneg_left hv' (by norm_num)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith [d.big]) (by positivity)))
  calc
    _ ≤ u^2*S.card*(u^2*V.card) := by rw [sq (P.card:ℝ)]; gcongr
    _ = u^4*S.card*V.card := by ring
    _ ≤ _ := by gcongr

end GoodList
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

abbrev code (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) (t : O → Bool) :=
  Classes.vec (fun i : O => axes i.val) (atList ps O) t

def ThinAt (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) (t : O → Bool)
    (M : ℝ) (x : ℂ) :=
  freq (inside axes ps O) (code axes ps O t) (code axes ps O t x) * Classes.prodP ps O ≤
    P.card * (2*M^9204)

def safe (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) (M : ℝ) :=
  (inside axes ps O).filter fun x => ∀ D ⊆ O, ∀ t, ThinAt axes ps D t M x

lemma safe_inside : safe axes ps O M ⊆ inside axes ps O := filter_subset ..

lemma safe_anti (h : O ⊆ O') : safe axes ps O' M ⊆ safe axes ps O M := by
  intro x hx
  obtain ⟨hx,h'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨inside_anti h hx,fun D hd => h' D (hd.trans h)⟩

lemma safe_thin (hx : x ∈ safe axes ps O M) (t : O → Bool) : ThinAt axes ps O t M x :=
  (mem_filter.mp hx).2 O (Subset.refl _) t

namespace Campaign
variable (c : Campaign P I ps C H R Y J N K Q Z B M k m n)
include c

lemma sub (ho : O ⊆ I) : Campaign P O ps C H R Y J N K Q Z B M k m n :=
  ⟨c.stage,c.ip.mono (coe_subset.mpr ho),fun _ hi => c.norm _ (ho hi),
    fun D hd => c.joint D (hd.trans ho)⟩

lemma reserves : Reserves K Z B M k m := by
  have ho : (∅ : Finset ι) ⊆ I := empty_subset _
  exact (c.joint _ ho (by simp) (c.injective ho)).toReserves

lemma mp₁ : 1 ≤ M :=
  (one_le_pow₀ (show 1 ≤ Z by linarith [c.reserves.base])).trans c.reserves.extra

lemma mp : 0 < M := by linarith [c.mp₁]

lemma pattern_lower (ho : O ⊆ I) (hn : O.card ≤ n)
    (hu : U ⊆ P) (hv : V ⊆ P) (hs : (P.card:ℝ)^2 ≤ R*U.card*V.card)
    (h : ∀ i ∈ O, ∀ b, (axes i b).Normal (ps i) U V) (t : O → Bool) :
    Classes.prodP ps O ≤ M^9204*((U.image (code axes ps O t)).card:ℝ) := by
  let X₀ : FinitePlace.Axes P F t := fun j => axes j.1.val _
  have h' : ∀ j : O × Bool, (X₀ j).Normal (atList ps O j.1) U V :=
    fun j => h _ j.1.property _
  have hh := one_pattern c.stage (c.injective ho) (c.joint _ ho hn _)
    (fun i => c.norm _ (ho i.property)) hu hv hs h'
  unfold Classes.prodP
  rw [← prod_attach, ← univ_eq_attach]
  exact hh

variable (d : GoodList I ps axes u n)
include d

lemma heavy (ho : O ⊆ I) (hn : O.card ≤ n) (hR : u^4 ≤ R)
    (t : O → Bool) (hu : U ⊆ inside axes ps O)
    (hb : ∀ x ∈ U, ¬ ThinAt axes ps O t M x) :
    (U.card:ℝ) ≤ P.card/u := by
  by_contra! hh
  obtain ⟨S,hS,V,hV,hs,hf⟩ := d.separated ho hn hR hu hh.le
  have he := c.pattern_lower ho hn (hS.trans (hu.trans inside_sub_P)) (hV.trans inside_sub_P)
    hs hf t
  have hm := c.mp
  have hp := Classes.prime_product_pos ps O
  let A := inside axes ps O
  let f := code axes ps O t
  have hm' : 0 < 2*M^9204 := by positivity
  have hsub : S.image f ⊆ occupied A f (Classes.prodP ps O / (2*M^9204)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨mem_image_of_mem _ (hu (hS hx)),?_⟩
    rw [← mul_div_assoc, le_div_iff₀ hm']
    have ha : (A.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card inside_sub_P)
    exact (mul_le_mul_of_nonneg_right ha hm'.le).trans (le_of_not_ge (hb x (hS hx)))
  have ha : 0 < A.card := by
    have h' : 0 < (A.card:ℝ) := by linarith [c.stage.np,d.inside_size ho hn]
    exact_mod_cast h'
  have ht := (Nat.cast_le.mpr (card_le_card hsub)).trans (occupied_card ha f (by positivity))
  have hf' := he.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [← mul_div_assoc, le_div_iff₀ hm'] at hf'
  nlinarith only [hf', mul_pos hp (show 0 < M^9204 by positivity)]

end Campaign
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

lemma loss_trans {α : Type} [DecidableEq α] {X Y Z : Finset α}
    (hx : ((X \ Y).card:ℝ) ≤ u) (hy : ((Y \ Z).card:ℝ) ≤ v) :
    ((X \ Z).card:ℝ) ≤ u+v := by
  have h : X \ Z ⊆ (X \ Y) ∪ (Y \ Z) := by
    intro x hx
    simp only [mem_union,mem_sdiff] at *
    tauto
  exact (Nat.cast_le.mpr ((card_le_card h).trans (card_union_le _ _))).trans
    (by rw [Nat.cast_add]; exact add_le_add hx hy)

def partner (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) (M : ℝ) (x : ℂ) :=
  (safe axes ps O M).filter fun y => ∀ i ∈ O, ∀ b,
    (axes i b).residue (ps i) x ≠ (axes i b).residue (ps i) y

lemma partner_safe : partner axes ps O M x ⊆ safe axes ps O M := filter_subset ..

lemma partner_ne (hy : y ∈ partner axes ps O M x) (hi : i ∈ O) (b : Bool) :
    (axes i b).residue (ps i) x ≠ (axes i b).residue (ps i) y :=
  (mem_filter.mp hy).2 i hi b

lemma partner_anti (h : O ⊆ O') : partner axes ps O' M x ⊆ partner axes ps O M x := by
  intro y hy
  exact mem_filter.mpr ⟨safe_anti h (partner_safe hy),fun _ hi => partner_ne hy (h hi)⟩

namespace Campaign
variable (c : Campaign P I ps C H R Y J N K Q Z B M k m n)
variable (d : GoodList I ps axes u n)
include c d

lemma safe_loss (ho : O ⊆ I) (hn : O.card ≤ n) (hR : u^4 ≤ R) :
    ((P \ safe axes ps O M).card:ℝ) ≤ 3*overhead n*(P.card/u) := by
  have hu := d.up
  have hb : ((inside axes ps O \ safe axes ps O M).card:ℝ) ≤ overhead n*(P.card/u) := by
    apply (Classes.by_options (I:=O.powerset)
      (fun x D => ∃ t, ¬ ThinAt axes ps D t M x) (X:=2^n*(P.card/u)) ?_ ?_).trans
    · rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc (2:ℝ)^O.card * 2^n
        _ ≤ (2:ℝ)^n * 2^n := by gcongr; norm_num
        _ = (2:ℝ)^(2*n) := by rw [two_mul,pow_add]
        _ ≤ (4:ℝ)^(2*n) := by gcongr; norm_num
    · intro x hx
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      by_contra! h
      exact hx' (mem_filter.mpr ⟨hx, fun D hd => h D (mem_powerset.mpr hd)⟩)
    intro D hd A hA h
    have hd := mem_powerset.mp hd
    have hl := (card_le_card hd).trans hn
    apply (Classes.by_options (I:=(univ : Finset (D → Bool))) (X:=(P.card:ℝ)/u)
      (fun x t => ¬ ThinAt axes ps D t M x) (D:=A) ?_ ?_).trans
    · simp only [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
        Nat.cast_pow,Nat.cast_ofNat]
      gcongr
      norm_num
    · intro x hx
      obtain ⟨t,ht⟩ := h x hx
      exact ⟨t,mem_univ _,ht⟩
    · exact fun t _ S hS => c.heavy d (hd.trans ho) hl hR t
        (hS.trans (hA.trans (sdiff_subset.trans (inside_anti hd))))
  exact (loss_trans (d.inside_loss ho hn) hb).trans_eq (by ring)

lemma partner_loss (ho : O ⊆ I) (hn : O.card ≤ n) (hR : u^4 ≤ R) (x : ℂ) :
    ((P \ partner axes ps O M x).card:ℝ) ≤ 5*overhead n*(P.card/u) := by
  have hb : ((safe axes ps O M \ partner axes ps O M x).card:ℝ) ≤
      2*overhead n*(P.card/u) := by
    apply d.total ho hn (fun i b y => (axes i b).residue (ps i) y = (axes i b).residue (ps i) x)
    · intro y hy
      obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
      by_contra! h
      exact hy' (mem_filter.mpr ⟨hy,fun i hi b => (h i hi b).symm⟩)
    intro i hi b A hA h
    have he : A ⊆ ((axes i b).interior (ps i) P).filter fun y =>
        (axes i b).residue (ps i) y = (axes i b).residue (ps i) x :=
      fun _ hy => mem_filter.mpr ⟨inside_interior hi b (safe_inside (mem_sdiff.mp (hA hy)).1),h _ hy⟩
    exact (Nat.cast_le.mpr (card_le_card he)).trans ((d.good i (ho hi) b).diffuse _).le
  exact (loss_trans (c.safe_loss d ho hn hR) hb).trans_eq (by ring)

end Campaign
end Erdos89.Small

end
