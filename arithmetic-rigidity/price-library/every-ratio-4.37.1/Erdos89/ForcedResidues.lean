module

public import Erdos89.PileTest

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {X Y : ℂ → Space F} {Good : Moves F → Prop}
    {q : Motion → Prop}

variable {τ : Type*} [Fintype τ] {S : τ → ℂ → Space F} {k c : ℝ}

/-- A largest class, with reciprocal mass r. -/
structure Top (E : Finset ℂ) (S : τ → ℂ → Space F) (N r : ℝ) : Prop where
  pos : 0 < r
  full : ∀ i, Limited E (S i) univ r N
  major : ∃ i A, A ⊆ E ∧ Constant (S i) A univ ∧ (A.card:ℝ) = N/r

lemma take_largest (hn : 0 < N) (hc : 0 < c) (hk : 0 ≤ k)
    (h : ¬ ∀ i, Limited E (S i) univ k (N*c)) :
    ∃ r, Top E S N r ∧ r*c < k := by
  unfold Limited at h
  push Not at h
  obtain ⟨j,D,hD,hj,hbad⟩ := h
  let L := E.powerset.filter fun A => ∃ i, Constant (S i) A univ
  have hd : D ∈ L := mem_filter.mpr ⟨mem_powerset.mpr hD,j,hj⟩
  obtain ⟨A,ha,hmax⟩ := exists_max_image L card ⟨D,hd⟩
  obtain ⟨ha',i,hi⟩ := mem_filter.mp ha
  have hh : N*c < (A.card:ℝ)*k :=
    hbad.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmax D hd)) hk)
  have hp : 0 < (A.card:ℝ) := by
    by_contra! h0; exact (not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg h0 hk).trans
      (mul_pos hn hc).le)) hh
  refine ⟨N/A.card,⟨by positivity,?_,i,A,mem_powerset.mp ha',hi,by field_simp⟩,?_⟩
  · intro j B hb heq
    have h1 : (B.card:ℝ) ≤ A.card := Nat.cast_le.mpr
      (hmax B (mem_filter.mpr ⟨mem_powerset.mpr hb,j,heq⟩))
    exact (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ N/A.card)).trans
      (by field_simp; exact le_rfl)
  · rw [div_mul_eq_mul_div,div_lt_iff₀ hp]; rwa [mul_comm k]

def Step (P U E : Finset ℂ) (Z w H : ℝ) :=
  ∃ A, A ⊆ E ∧ A.Nonempty ∧ Light P U E A Z w H

lemma Top.card (h : Top E S N r) (i) (a) :
    ((bin E (S i) a).card:ℝ) ≤ N/r := by
  apply (le_div_iff₀ h.pos).mpr
  refine h.full i _ (bin_sub ..) ?_
  exact fun _ hx _ hy j _ => congrFun ((mem_bin.mp hx).2.trans (mem_bin.mp hy).2.symm) j

lemma Top.step (h : Top E S P.card r) (hn : 0 < (P.card:ℝ))
    (he : E ⊆ U) (hZ : 2048 ≤ Z) (hw : w^50 ≤ H)
    (hH : r*Z^200 ≤ H) (hi : (Fintype.card τ:ℝ) ≤ Z/1024)
    (hl : ∀ i o, Lifted o U E (S i) P.card r Z w)
    (hf : ∀ i A, A ⊆ E → Constant (S i) A univ → (A.card:ℝ) = P.card/r →
      ∀ o, Routes o U E A S P.card Z w) :
    Step P U E Z w H := by
  have hz : 1 ≤ Z := by linarith
  have hr := h.pos
  by_cases hp : ∃ i, (P.card:ℝ)/Z^4 ≤ (pile E (S i) (P.card/r) Z).card
  · obtain ⟨i,hp⟩ := hp
    refine ⟨_,filter_subset ..,?_,pile_light he hZ h.pos hH hw hp (hl i)⟩
    exact card_pos.mp (Nat.cast_pos.mp ((by positivity : 0 < (P.card:ℝ)/Z^4).trans_le hp))
  push Not at hp
  obtain ⟨i,A,ha,hf',heq⟩ := h.major
  have h₀ : 0 < (A.card:ℝ) := heq.symm ▸ div_pos hn hr
  refine ⟨A,ha,card_pos.mp (Nat.cast_pos.mp h₀),bin_light he ha ?_ hi ?_ ?_ (hf i A ha hf' heq)⟩
  · rw [heq]
    calc
      _ ≤ ((P.card:ℝ)/r)*(r*Z^200) := by
        rw [← mul_assoc,div_mul_cancel₀ _ hr.ne']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by decide)) hn.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hH (div_pos hn hr).le
  · rw [heq]; exact h.card
  · rw [heq]; exact fun j => (hp j).le
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

lemma num_cut (hd : D ⊆ E) (A : Finset ℂ) (o : Bool) (g : Motion) :
    num o D D g ≤ num o (D ∩ (E \ A)) (D ∩ (E \ A)) g + num o A E g + num o E A g := by
  have hh : hit o D D g ⊆ (hit o (D ∩ (E \ A)) (D ∩ (E \ A)) g ∪ hit o A E g) ∪ hit o E A g := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    by_cases h : send o g x ∈ A
    · exact mem_union_right _ (mem_filter.mpr ⟨hd hx,h⟩)
    refine mem_union_left _ ?_
    by_cases h' : x ∈ A
    · exact mem_union_right _ (mem_filter.mpr ⟨h',hd hy⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨hd hx,h'⟩⟩,
      mem_inter.mpr ⟨hy,mem_sdiff.mpr ⟨hd hy,h⟩⟩⟩)
  unfold num
  exact_mod_cast (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

lemma num_cut_sq (hd : D ⊆ E) (A : Finset ℂ) (o : Bool) (g : Motion) :
    num o D D g ^ 2 ≤ num o (D ∩ (E \ A)) (D ∩ (E \ A)) g ^ 2 +
      2*(num o A E g * num o E E g + num o E A g * num o E E g) := by
  have hh := num_cut hd A o g
  have hk := num_mono hd hd o g
  have hl := num_mono (inter_subset_left (s₁:=D) (s₂:=E \ A)) (inter_subset_left (s₁:=D) (s₂:=E \ A)) o g
  have hn := num_nn o D D g
  have hm := num_nn o (D ∩ (E \ A)) (D ∩ (E \ A)) g
  nlinarith [mul_le_mul_of_nonneg_right hh (add_nonneg hn hm),
    mul_le_mul_of_nonneg_left (add_le_add hk (hl.trans hk))
      (add_nonneg (num_nn o A E g) (num_nn o E A g))]

def Reduced (P U E B : Finset ℂ) (Z w H : ℝ) :=
  B ⊆ E ∧ ∀ {C o G}, Board P U C Z w H o G → ∀ D ⊆ E,
    ∑ g ∈ G, num o D D g ^ 2 ≤ ∑ g ∈ G, num o (D ∩ B) (D ∩ B) g ^ 2 +
      4 * pay P C (E.card - (B.card:ℝ))/Z

lemma Light.reduce (h : Light P U E A Z w H) (ha : A ⊆ E) :
    Reduced P U E (E \ A) Z w H := by
  refine ⟨sdiff_subset,?_⟩
  intro C o G v D hd
  have h1 := h v
  have h2 := h v.reverse
  rw [sum_image (back_inj _ v.unit)] at h2
  have h3 : ∑ g ∈ G, num o E A g * num o E E g ≤ pay P C A.card/Z := by
    refine le_trans (sum_le_sum fun g hg => ?_) h2
    rw [back_num _ _ _ (v.unit _ hg),back_num _ _ _ (v.unit _ hg)]
  refine (sum_le_sum (fun g (_ : g ∈ G) => num_cut_sq hd A o g)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_add_distrib]
  have he : (E.card:ℝ) - (E \ A).card = A.card := by
    rw [sub_eq_iff_eq_add',← Nat.cast_add,card_sdiff_add_card_eq_card ha]
  rw [he,mul_div_assoc]
  linarith
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

lemma Reduced.refl : Reduced P U E E Z w H := by
  refine ⟨Subset.refl _,?_⟩
  intro C o G v D hd
  simp [inter_eq_left.mpr hd,pay]

lemma Reduced.trans (h : Reduced P U E A Z w H) (h' : Reduced P U A B Z w H) :
    Reduced P U E B Z w H := by
  refine ⟨h'.1.trans h.1,?_⟩
  intro C o G v D hd
  refine (h.2 v D hd).trans ?_
  have hh := h'.2 v (D ∩ A) inter_subset_right
  rw [inter_assoc,inter_eq_right.mpr h'.1] at hh
  exact (add_le_add_left hh _).trans_eq (by unfold pay; ring)

lemma Reduced.raise (h : Reduced P U E A Z w H) (hw : Z^1024 ≤ w) (hR : w ≤ R) :
    Reduced P U E A Z R H := by
  refine ⟨h.1,?_⟩
  intro C o G v D hd
  have hz := v.zp
  have hp : 0 < w := (pow_pos hz _).trans_le hw
  refine h.2 ⟨v.sparse,v.one,v.base,hw,?_,?_,v.sub,v.unit,v.lo,?_⟩ _ hd
  · exact (pow_le_pow_left₀ hp.le hR _).trans v.room
  · exact (pow_le_pow_left₀ hp.le hR _).trans v.start
  · exact fun g hg => (v.hi g hg).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (by positivity) (pow_le_pow_left₀ hp.le hR _))

lemma Reduced.saving (h : Reduced P U E A Z w H) (he : E ⊆ U) (v : Board P U C Z w H o G) :
    ∑ g ∈ G, num o (E \ A) (E \ A) g ^ 2 ≤ 4 * Local.scale P C/Z := by
  have hh := h.2 v (E \ A) sdiff_subset
  rw [sdiff_inter_self] at hh
  have h0 (g : Motion) : num o ∅ ∅ g = 0 := by simp [num,hit]
  simp only [h0,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,zero_add] at hh
  have hz := v.zp
  refine hh.trans ?_
  rw [← pay_id]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (v.pay_mono
    ((sub_le_self _ (Nat.cast_nonneg _)).trans (v.size he))) (by norm_num)) hz.le

theorem finish_tests (Q : Finset ℂ → Prop)
    (h : ∀ D ⊆ E, ¬ Q D → Step P U D Z w H) :
    ∃ B, Reduced P U E B Z w H ∧ Q B := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases he : Q E
    · exact ⟨E,.refl,he⟩
    obtain ⟨A,ha,hne,hl⟩ := h E (Subset.refl _) he
    obtain ⟨B,hb,hQ⟩ := ih (E \ A) (sdiff_ssubset ha hne) fun D hd => h D (hd.trans sdiff_subset)
    exact ⟨B,(hl.reduce ha).trans hb,hQ⟩
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

lemma hit_sub (he : E ⊆ U) (hx : x ∈ hit o E E g) : x ∈ hit o U U g :=
  mem_filter.mpr ⟨he (mem_filter.mp hx).1,he (mem_filter.mp hx).2⟩

lemma Movable.freq (h : Movable o U g) (hu : U ⊆ P) : 2 ≤ Spin.freq o P g := by
  have hh := h.2.trans (num_mono hu hu o g)
  rw [num_self,Spatial.mass] at hh
  exact_mod_cast hh

def mult (T : Pair P F) (o : Bool) (g : Motion) (b : Bool) : F.K :=
  (T b).slope (T (side o b)) g

def tilt (T : Pair P F) (p : Place F.K) (o : Bool) (g : Motion) (b : Bool) :=
  val p (mult T o g b)

def Straight (T : Pair P F) (p : Place F.K) (o : Bool) (g : Motion) :=
  ∀ b, tilt T p o g b = 1

lemma mult_pair (T : Pair P F) (h : Movable o U g) (hu : U ⊆ P) (b : Bool) :
    mult T o g b * mult T o g (!b) = 1 := by
  apply Subtype.ext
  rw [show (↑(1 : F.K) : ℂ) = 1 from rfl]
  unfold mult
  rw [Axis.prod_slope _ _ _ _ h.1 (h.freq hu)]
  have h0 := (T false).nz; have h1 := (T true).nz
  cases o <;> cases b
  · change (T false).ratio / (T false).ratio * ((T true).ratio / (T true).ratio) = 1
    field_simp
  · change (T true).ratio / (T true).ratio * ((T false).ratio / (T false).ratio) = 1
    field_simp
  · change (T true).ratio / (T false).ratio * ((T false).ratio / (T true).ratio) = 1
    field_simp
  · change (T false).ratio / (T true).ratio * ((T true).ratio / (T false).ratio) = 1
    field_simp

lemma tilt_pair (T : Pair P F) (p : Place F.K) (h : Movable o U g) (hu : U ⊆ P) (b : Bool) :
    tilt T p o g b * tilt T p o g (!b) = 1 := by
  unfold tilt
  rw [← map_mul,mult_pair T h hu,map_one]

lemma tilt_scale (T : Pair P F) (p : Place F.K) (h : Movable o U g) (hu : U ⊆ P) (b : Bool)
    (hx : x ∈ hit o U U g) (hy : y ∈ hit o U U g) :
    val p ((T (side o b)).atPt (send o g x) - (T (side o b)).atPt (send o g y)) =
      tilt T p o g b * val p ((T b).atPt x - (T b).atPt y) := by
  rw [Axis.scale _ _ (h.freq hu) (hit_sub hu hx) (hit_sub hu hy),map_mul]
  rfl

lemma tilt_cases (h : Movable o U g) (hu : U ⊆ P) (ht : ¬ Straight T p o g) :
    ∃ b, 1 < tilt T p o g b ∧ tilt T p o g (!b) < 1 := by
  unfold Straight at ht
  push Not at ht
  obtain ⟨b,hb⟩ := ht
  have he := tilt_pair T p h hu b
  rcases lt_or_gt_of_ne hb with hl|hl
  · refine ⟨!b,?_,by simpa using hl⟩
    by_contra! h'
    have := mul_le_mul_right h' (tilt T p o g b)
    rw [he,mul_one] at this
    exact hl.not_ge this
  · refine ⟨b,hl,?_⟩
    by_contra! h'
    have := mul_le_mul_right h' (tilt T p o g b)
    rw [he,mul_one] at this
    exact hl.not_ge this

lemma red_diff {a c : F.K} (ha : val p a ≤ 1) (hc : val p c ≤ 1) :
    red p (a-c) = red p a - red p c := by
  rw [eq_sub_iff_add_eq,← red_add ((val p).map_sub_le ha hc) hc,sub_add_cancel]
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

lemma Movable.point (h : Movable o U g) : (hit o U U g).Nonempty :=
  card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by norm_num) h.2))

lemma tilt_force (h : Movable o U g) (hu : U ⊆ P) (he : E ⊆ U)
    (hi : U ⊆ T.common p P) (ht : ¬ Straight T p o g) :
    ∃ b, FixedInput o E g ((T b).residue p) ∧ Forced o E E g ((T (side o (!b))).residue p) := by
  obtain ⟨b,hb,hb'⟩ := tilt_cases h hu ht
  obtain ⟨y,hy⟩ := h.point
  have hv := Pair.within hi
  refine ⟨b,⟨(T b).residue p y,?_⟩,(T (side o (!b))).residue p (send o g y),?_⟩
  · intro x hx
    have hx' := hit_sub he hx
    refine (red_iff (hv b _ (mem_filter.mp hx').1) (hv b _ (mem_filter.mp hy).1)).mpr ?_
    have hq := (val p).map_sub_le (hv (side o b) _ (mem_filter.mp hx').2)
      (hv (side o b) _ (mem_filter.mp hy).2)
    rw [tilt_scale T p h hu b hx' hy] at hq
    by_contra! h0
    have := mul_le_mul_right h0 (tilt T p o g b)
    rw [mul_one] at this
    exact hb.not_ge (this.trans hq)
  · intro x hx
    have hx' := hit_sub he hx
    refine (red_iff (hv _ _ (mem_filter.mp hx').2) (hv _ _ (mem_filter.mp hy).2)).mpr ?_
    rw [tilt_scale T p h hu (!b) hx' hy]
    have hq := (val p).map_sub_le (hv (!b) _ (mem_filter.mp hx').1)
      (hv (!b) _ (mem_filter.mp hy).1)
    exact (mul_le_mul_right hq (tilt T p o g (!b))).trans_lt (by rw [mul_one]; exact hb')

lemma Straight.affine (ht : Straight T p o g) (h : Movable o U g) (hu : U ⊆ P)
    (hi : U ⊆ T.common p P) (b : Bool) :
    ∃ ρ : Aff1 (Res p), ρ.slope = red p (mult T o g b) ∧
      Aligns o U U ((T b).residue p) ((T (side o b)).residue p) g (ρ • ·) := by
  obtain ⟨y,hy⟩ := h.point
  let X := T b
  let Y := T (side o b)
  let m := mult T o g b
  have hm : val p m = 1 := ht b
  refine ⟨⟨Units.mk0 _ (red_ne hm),Y.residue p (send o g y) - red p m * X.residue p y⟩,rfl,?_⟩
  intro x hx
  have hX := Pair.within hi b
  have hY := Pair.within hi (side o b)
  have hh : Y.atPt (send o g x) - Y.atPt (send o g y) = m * (X.atPt x - X.atPt y) :=
    Axis.scale _ _ (h.freq hu) (hit_sub hu hx) (hit_sub hu hy)
  have hx' := hX _ (mem_filter.mp hx).1; have hy' := hX _ (mem_filter.mp hy).1
  have hr := congrArg (red p) hh
  rw [red_diff (hY _ (mem_filter.mp hx).2) (hY _ (mem_filter.mp hy).2),
    red_mul hm.le ((val p).map_sub_le hx' hy'),red_diff hx' hy'] at hr
  change red p (Y.atPt (send o g x)) = red p m * red p (X.atPt x) +
    (red p (Y.atPt (send o g y)) - red p m * red p (X.atPt y))
  linear_combination hr
end Erdos89.Classes

end
