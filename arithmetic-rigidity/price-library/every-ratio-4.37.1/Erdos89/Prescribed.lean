module

public import Erdos89.FreePartners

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

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {w₀ : Comparison}

/-- A mark on the second pair of corresponding endpoints. -/
lemma last_mark (r : Regular P C H) (h : Good P H A)
    (hs : D ⊆ P ×ˢ P) (hd : ∀ z ∈ A, right z ∈ D) (f : Segment → α)
    (he : ∀ z ∈ A, ∀ w ∈ A, ofPair z = ofPair w → f (right z) = f (right w))
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hc : ∀ i, ((Local.bin D f i).card:ℝ)*Z^8 ≤ (P.card:ℝ)^2) :
    (A.card:ℝ) ≤ Local.scale P C/Z := by
  rw [← card_image_of_injective _ backwards_injective]
  apply one_mark r h.back hs _ f _ hz hh hc
  · intro z hz
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    exact hd z hz'
  intro z hz w hw he'
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  obtain ⟨w,hw',rfl⟩ := mem_image.mp hw
  rw [backwards_motion (h.all hz'), backwards_motion (h.all hw')] at he'
  exact he z hz' w hw' he'

lemma rare_target (r : Regular P C H) (h : Good P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H) (f : ℂ → α)
    (hl : ∀ z ∈ A, ¬weighty P f (Z^8) z.2.1)
    (hf : ∀ z ∈ A, ∀ w ∈ A, ofPair z = ofPair w → f z.2.1 = f w.2.1) :
    (A.card:ℝ) ≤ Local.scale P C/Z := by
  let V := P.filter fun x => ¬weighty P f (Z^8) x
  have hs : ∀ z ∈ A, left z ∈ P ×ˢ V := fun z hz => mem_product.mpr
    ⟨(h.sides.inside z hz).1, mem_filter.mpr ⟨(h.sides.inside z hz).2, hl z hz⟩⟩
  apply one_mark r h (product_subset_product (Subset.refl _) (filter_subset ..))
    hs (fun s => f s.2) hf hz hh
  intro i
  let W := V.filter fun x => f x = i
  have hV : (W.card:ℝ)*Z^8 ≤ P.card := by
    rcases eq_empty_or_nonempty W with he|⟨x,hx⟩
    · simp [he]
    obtain ⟨hx',rfl⟩ := mem_filter.mp hx
    exact (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (show V ⊆ P from filter_subset ..))))
      (by positivity)).trans (le_of_not_ge (mem_filter.mp hx').2)
  have hb : Local.bin (P ×ˢ V) (fun s => f s.2) i ⊆ P ×ˢ W := by
    intro s hs
    obtain ⟨hs,hf⟩ := mem_filter.mp hs
    exact mem_product.mpr ⟨(mem_product.mp hs).1,mem_filter.mpr ⟨(mem_product.mp hs).2,hf⟩⟩
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hb)) (by positivity)).trans
  rw [card_product,Nat.cast_mul,mul_assoc,sq]
  exact mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _)

lemma thin_mark (r : Regular P C H) (h : Good P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (t : O → Bool) (hp : 2*M^9204*Z^8 ≤ Classes.prodP ps O)
    (hs : ∀ z ∈ A, z.1.2 ∈ safe axes ps O M)
    (f : Segment → α)
    (he : ∀ z ∈ A, ∀ w ∈ A, ofPair z = ofPair w → f (right z) = f (right w))
    (hi : ∀ s s' : Segment, s.2 = s'.2 → f s = f s' →
      code axes ps O t s.1 = code axes ps O t s'.1) :
    (A.card:ℝ) ≤ Local.scale P C/Z := by
  let V := safe axes ps O M
  have hV : V ⊆ P := safe_inside.trans inside_sub_P
  have hd : ∀ z ∈ A, right z ∈ V ×ˢ P := by
    intro z hz
    exact mem_product.mpr ⟨hs z hz, (mem_offDiag.mp (mem_comparisons.mp (h.all hz)).2.1).2.1⟩
  apply last_mark r h (product_subset_product hV (Subset.refl _)) hd f he hz hh
  have hz' : 0 < Z := by linarith
  intro i
  rw [← le_div_iff₀ (by positivity : 0 < Z^8),sq,mul_div_assoc]
  apply Spatial.count_by (f:=Prod.snd) (I:=P)
    (fun _ hx => (mem_product.mp (mem_filter.mp hx).1).2) le_rfl (by positivity)
  intro B hb he'
  rcases eq_empty_or_nonempty B with rfl|⟨s,hs⟩
  · rw [card_empty,Nat.cast_zero]; positivity
  have hf := safe_thin (mem_product.mp (mem_filter.mp (hb hs)).1).1 t
  let g := code axes ps O t
  have hc : B.card ≤ ((inside axes ps O).filter fun x => g x = g s.1).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro x hx
      obtain ⟨h',he⟩ := mem_filter.mp (hb hx)
      exact mem_filter.mpr ⟨safe_inside (mem_product.mp h').1,
        hi x s (he' x hx s hs) (he.trans (mem_filter.mp (hb hs)).2.symm)⟩
    exact fun _ hx _ hy hh => Prod.ext hh (he' _ hx _ hy)
  apply (Nat.cast_le.mpr hc).trans
  change freq (inside axes ps O) g (g s.1) ≤ (P.card:ℝ)/Z^8
  rw [le_div_iff₀ (by positivity : 0 < Z^8)]
  have hq := Classes.prime_product_pos ps O
  apply le_of_mul_le_mul_right _ hq
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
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

variable {r : Comparison} {t : O → Bool}


lemma movable (h : z ∈ all P) : Classes.Movable false P (ofPair z) := by
  refine ⟨unit h,?_⟩
  rw [Classes.num_self,Spatial.mass]
  exact_mod_cast (show 2 ≤ Spin.freq false P (ofPair z) from Spin.freq_two false h)

lemma end_diff (X : Axis P F b) (hz : z ∈ all P) (hr : r ∈ all P)
    (he : ofPair z = ofPair r) :
    X.atPt z.2.2 - X.atPt r.2.2 =
      X.coeff X (ofPair z) * (X.atPt z.1.2 - X.atPt r.1.2) := by
  rw [X.last X hz,X.last X hr,he]; ring

lemma forced_residue (hz : z ∈ all P) (hr : r ∈ all P)
    (he : ofPair z = ofPair r) (ht : 1 < val p (X.coeff X (ofPair z)))
    (h₁ : val p (X.atPt z.1.2) ≤ 1) (h₂ : val p (X.atPt r.1.2) ≤ 1)
    (h₃ : val p (X.atPt z.2.2) ≤ 1) (h₄ : val p (X.atPt r.2.2) ≤ 1) :
    X.residue p z.1.2 = X.residue p r.1.2 := by
  apply (red_iff h₁ h₂).mpr
  have hb := (val p).map_sub_le h₃ h₄
  rw [end_diff X hz hr he,map_mul] at hb
  by_contra! h
  have hq := mul_le_mul_right h (val p (X.coeff X (ofPair z)))
  rw [mul_one] at hq
  exact ht.not_ge (hq.trans hb)

lemma end_tag (hz : z ∈ all P) (hr : r ∈ all P)
    (he : ofPair z = ofPair r) (ht : val p (X.coeff X (ofPair z)) = 1)
    (h₁ : val p (X.atPt z.1.2) ≤ 1) (h₂ : val p (X.atPt r.1.2) ≤ 1)
    (h₃ : val p (X.atPt z.2.2) ≤ 1) (h₄ : val p (X.atPt r.2.2) ≤ 1) :
    X.residue p z.2.2 - X.tag X p (ofPair z) * X.residue p z.1.2 =
      X.residue p r.2.2 - X.tag X p (ofPair z) * X.residue p r.1.2 := by
  have hh := congrArg (red p) (end_diff X hz hr he)
  rw [Classes.red_diff h₃ h₄, red_mul ht.le ((val p).map_sub_le h₁ h₂),
    Classes.red_diff h₁ h₂] at hh
  unfold Axis.residue Axis.tag
  linear_combination hh

lemma first_coset (hz : z ∈ all P) (hr : r ∈ all P)
    (he : ofPair (opposite z) = ofPair (opposite r))
    (ht : val p (X.coeff X (ofPair z)) = 1)
    (h₁ : val p (X.atPt z.2.2) ≤ 1) (h₂ : val p (X.atPt r.2.2) ≤ 1) :
    cls p (X.atPt z.1.1) = cls p (X.atPt r.1.1) := by
  have he' : X.atPt z.2.2 - X.atPt r.2.2 =
      X.coeff X (ofPair (opposite z)) * (X.atPt z.1.1 - X.atPt r.1.1) := by
    change X.atPt (opposite z).2.1 - X.atPt (opposite r).2.1 = _
    rw [X.first X (opposite_mem hz),X.first X (opposite_mem hr),he]
    simp only [opposite]; ring
  have hh := (val p).map_sub_le h₁ h₂
  rw [he', map_mul,X.opposite_coeff X hz,Valuation.map_neg,ht,one_mul] at hh
  exact cls_eq.mpr hh

lemma next_coset (hz : z ∈ all P) (hr : r ∈ all P)
    (he : ofPair (opposite z) = ofPair (opposite r))
    (ht : val p (X.coeff X (ofPair z)) = 1)
    (h₁ : val p (X.atPt z.1.2) ≤ 1) (h₂ : val p (X.atPt r.1.2) ≤ 1) :
    cls p (X.atPt z.2.1) = cls p (X.atPt r.2.1) := by
  apply cls_eq.mpr
  have he' : X.atPt z.2.1 - X.atPt r.2.1 =
      X.coeff X (ofPair (opposite z)) * (X.atPt z.1.2 - X.atPt r.1.2) :=
    end_diff X (opposite_mem hz) (opposite_mem hr) he
  rw [he',map_mul,X.opposite_coeff X hz,Valuation.map_neg,ht,one_mul]
  exact (val p).map_sub_le h₁ h₂

lemma far_delta {s : Segment} (h₁ : 1 < val p (X.atPt s.1)) (h₂ : val p (X.atPt s.2) ≤ 1) :
    1 < val p (X.delta s) := by
  by_contra! h
  have := (val p).map_sub_le h₂ h
  rw [Axis.delta,sub_sub_cancel] at this
  exact h₁.not_ge this

lemma same_tag (hz : z ∈ all P) (hr : r ∈ all P)
    (ht : val p (X.coeff X (ofPair z)) = 1) (ht' : val p (X.coeff X (ofPair r)) = 1)
    (h₁ : val p (X.atPt z.1.2) ≤ 1) (h₂ : val p (X.atPt r.1.2) ≤ 1)
    (h₃ : val p (X.atPt z.2.2) ≤ 1) (h₄ : val p (X.atPt r.2.2) ≤ 1)
    (hx : 1 < val p (X.atPt z.1.1))
    (hs : cls p (X.atPt z.1.1) = cls p (X.atPt r.1.1))
    (htg : cls p (X.atPt z.2.1) = cls p (X.atPt r.2.1)) :
    X.tag X p (ofPair z) = X.tag X p (ofPair r) := by
  apply (red_iff ht.le ht'.le).mpr
  have hd {s t : Segment} (h : val p (X.atPt s.2) ≤ 1) (h' : val p (X.atPt t.2) ≤ 1)
      (he : cls p (X.atPt s.1) = cls p (X.atPt t.1)) :
      val p (X.delta s - X.delta t) ≤ 1 := by
    convert (val p).map_sub_le ((val p).map_sub_le h h') (cls_eq.mp he) using 2
    unfold Axis.delta; ring
  have hb : val p (X.coeff X (ofPair r) * (X.delta z.1 - X.delta r.1)) ≤ 1 := by
    rw [map_mul,ht',one_mul]
    exact hd h₁ h₂ hs
  have he := (val p).map_sub_le (hd h₃ h₄ htg) hb
  have he' : X.delta z.2 - X.delta r.2 - X.coeff X (ofPair r) * (X.delta z.1 - X.delta r.1) =
      (X.coeff X (ofPair z) - X.coeff X (ofPair r)) * X.delta z.1 := by
    rw [show X.delta z.2 = X.coeff X (ofPair z) * X.delta z.1 from X.moved (o:=false) X hz,
      show X.delta r.2 = X.coeff X (ofPair r) * X.delta r.1 from X.moved (o:=false) X hr]
    ring
  rw [he', map_mul] at he
  by_contra! h
  have hq := mul_le_mul_left h (val p (X.delta z.1))
  rw [one_mul] at hq
  exact (far_delta hx h₁).not_ge (hq.trans he)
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

variable {r : Comparison} {t : O → Bool}


def Ends (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) (M : ℝ)
    (z : Comparison) := z.1.2 ∈ safe axes ps O M ∧ z.2.2 ∈ inside axes ps O

lemma Ends.sub (h : Ends axes ps O M z) (ho : O' ⊆ O) : Ends axes ps O' M z :=
  ⟨safe_anti ho h.1,inside_anti ho h.2⟩

lemma Ends.left (h : Ends axes ps O M z) (i : O) (b : Bool) :
    val (ps i) ((axes i b).atPt z.1.2) ≤ 1 := inside_axis i.property b _ (safe_inside h.1)

lemma Ends.right (h : Ends axes ps O M z) (i : O) (b : Bool) :
    val (ps i) ((axes i b).atPt z.2.2) ≤ 1 := inside_axis i.property b _ h.2

def Rising (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) (t : O → Bool)
    (z : Comparison) :=
  ∀ i : O, 1 < val (ps i) ((axes i (t i)).coeff (axes i (t i)) (ofPair z))

def Level (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) (t : O → Bool)
    (z : Comparison) :=
  ∀ i : O, val (ps i) ((axes i (t i)).coeff (axes i (t i)) (ofPair z)) = 1 ∧
    1 < val (ps i) ((axes i (t i)).atPt z.1.1)

def cosets (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) (t : O → Bool)
    (x : ℂ) : ∀ i : O, Coset (ps i) := fun i => cls (ps i) ((axes i (t i)).atPt x)

lemma rising_cost (r : Regular P C H) (h : Good P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H) (hp : 2*M^9204*Z^8 ≤ Classes.prodP ps O)
    (hs : ∀ z ∈ A, Ends axes ps O M z) (ht : ∀ z ∈ A, Rising axes ps O t z) :
    (A.card:ℝ) ≤ Local.scale P C/Z := by
  apply thin_mark r h hz hh t hp (fun z hz => (hs z hz).1)
    (fun s => code axes ps O t s.1) _ (fun _ _ _ he => he)
  intro z hz w hw he
  funext i
  exact forced_residue (X:=axes i (t i)) (h.all hz) (h.all hw) he (ht z hz i)
    ((hs z hz).left i _) ((hs w hw).left i _) ((hs z hz).right i _) ((hs w hw).right i _)

lemma tagged_cost (r : Regular P C H) (h : Good P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H) (hp : 2*M^9204*Z^8 ≤ Classes.prodP ps O)
    (hs : ∀ z ∈ A, Ends axes ps O M z) (ht : ∀ z ∈ A, Level axes ps O t z)
    (hf : ∀ z ∈ A, ∀ w ∈ A,
      cosets axes ps O t z.1.1 = cosets axes ps O t w.1.1 ∧
      cosets axes ps O t z.2.1 = cosets axes ps O t w.2.1) :
    (A.card:ℝ) ≤ Local.scale P C/Z := by
  obtain rfl|⟨z₀,h₀⟩ := eq_empty_or_nonempty A
  · rw [card_empty,Nat.cast_zero]; exact div_nonneg (scale_nn _ r.pos) (by linarith)
  let a (i : O) := (axes i (t i)).tag (axes i (t i)) (ps i) (ofPair z₀)
  let f (s : Segment) : ∀ i : O, Res (ps i) := fun i =>
    (axes i (t i)).residue (ps i) s.2 - a i * (axes i (t i)).residue (ps i) s.1
  apply thin_mark r h hz hh t hp (fun z hz => (hs z hz).1) f
  · intro z hz w hw he
    funext i
    have he' : a i = (axes i (t i)).tag (axes i (t i)) (ps i) (ofPair z) :=
      same_tag (X:=axes i (t i)) (h.all h₀) (h.all hz) (ht z₀ h₀ i).1 (ht z hz i).1
        ((hs z₀ h₀).left i _) ((hs z hz).left i _) ((hs z₀ h₀).right i _) ((hs z hz).right i _)
        (ht z₀ h₀ i).2 (congrFun (hf z₀ h₀ z hz).1 i) (congrFun (hf z₀ h₀ z hz).2 i)
    unfold f
    rw [he']
    exact end_tag (X:=axes i (t i)) (h.all hz) (h.all hw) he (ht z hz i).1
      ((hs z hz).left i _) ((hs w hw).left i _) ((hs z hz).right i _) ((hs w hw).right i _)
  intro s s' he he'
  funext i
  have ha : a i ≠ 0 := red_ne (ht z₀ h₀ i).1
  have hm := congrFun he' i
  unfold f at hm
  rw [he] at hm
  exact mul_left_cancel₀ ha (sub_right_inj.mp hm)

lemma first_light (r : Regular P C H) (h : Both P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hs : ∀ z ∈ A, Ends axes ps O M z) (ht : ∀ z ∈ A, Level axes ps O t z)
    (hl : ∀ z ∈ A, ¬weighty P (cosets axes ps O t) (Z^8) z.1.1) :
    (A.card:ℝ) ≤ Local.scale P C/Z := by
  rw [← card_image_of_injective _ opposite_injective]
  apply rare_cost r h.other hz hh (cosets axes ps O t)
  · intro z hz
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    exact hl z hz'
  intro z hz w hw he
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  obtain ⟨w,hw',rfl⟩ := mem_image.mp hw
  funext i
  have hc := first_coset (X:=axes i (t i)) (h.direct.all hz') (h.direct.all hw') he
    (ht z hz' i).1 ((hs z hz').right i _) ((hs w hw').right i _)
  have hc' := cls_eq.mpr ((val (ps i)).map_sub_le
    ((hs z hz').right i (t i)) ((hs w hw').right i (t i)))
  exact congrArg₂ (· - ·) hc' hc

lemma second_light (r : Regular P C H) (h : Both P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hs : ∀ z ∈ A, Ends axes ps O M z) (ht : ∀ z ∈ A, Level axes ps O t z)
    (hl : ∀ z ∈ A, ¬weighty P (cosets axes ps O t) (Z^8) z.2.1) :
    (A.card:ℝ) ≤ Local.scale P C/Z := by
  rw [← card_image_of_injective _ Cells.flip_inj]
  apply rare_target r h.flip hz hh (cosets axes ps O t)
  · intro z hz
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    exact hl z hz'
  intro z hz w hw he
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  obtain ⟨w,hw',rfl⟩ := mem_image.mp hw
  unfold Cells.flip at he
  rw [backwards_motion (opposite_mem (h.direct.all hz')),
    backwards_motion (opposite_mem (h.direct.all hw'))] at he
  funext i
  exact next_coset (z:=z) (r:=w) (X:=axes i (t i)) (h.direct.all hz') (h.direct.all hw') he
    (ht z hz' i).1 ((hs z hz').left i _) ((hs w hw').left i _)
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

variable {r : Comparison} {t : O → Bool}


lemma level_cost (r : Regular P C H) (h : Both P H A)
    (hz : 1024 ≤ Z) (hh : (Z^17)^4 ≤ H) (hp : 2*M^9204*(Z^17)^8 ≤ Classes.prodP ps O)
    (hs : ∀ z ∈ A, Ends axes ps O M z) (ht : ∀ z ∈ A, Level axes ps O t z) :
    (A.card:ℝ) ≤ 3*(Local.scale P C/Z) := by
  have hz₁ : 1 ≤ Z := by linarith
  have hz' : 0 < Z := by linarith
  have hg : Z ≤ Z^17 := le_self_pow₀ hz₁ (by decide)
  have h₄ : Z^4 ≤ H := (pow_le_pow_left₀ hz'.le hg _).trans hh
  let f := cosets axes ps O t
  let p := weighty P f (Z^8)
  let e := Local.scale P C/Z
  have hn := scale_nn P r.pos
  have hh' : (A.card:ℝ) ≤ e + (e + e) := by
    apply Classes.card_or (D:=A) (x:=e) (y:=e+e) (fun z => ¬p z.1.1) (fun z => p z.1.1) (fun z _ => or_comm.mp (Classical.em (p z.1.1)))
    · exact fun _ hB h₁ => first_light r (h.mono hB) hz h₄
        (fun _ hx => hs _ (hB hx)) (fun _ hx => ht _ (hB hx)) h₁
    intro B hB h₁
    apply Classes.card_or (D:=B) (x:=e) (y:=e) (fun z => ¬p z.2.1) (fun z => p z.2.1) (fun z _ => or_comm.mp (Classical.em (p z.2.1)))
    · exact fun _ hE h₂ => second_light r (h.mono (hE.trans hB)) hz h₄
        (fun _ hx => hs _ (hB (hE hx))) (fun _ hx => ht _ (hB (hE hx))) h₂
    intro D hD h₂
    have hc := occupied_card r.nonempty f (by positivity : 0 ≤ Z^8)
    let J := occupied P f (Z^8)
    have hj : ((J ×ˢ J).card:ℝ) ≤ Z^8*Z^8 := by
      rw [card_product,Nat.cast_mul]
      exact mul_le_mul hc hc (Nat.cast_nonneg _) (by positivity)
    apply (Spatial.count_by (I:=J ×ˢ J) (f:=fun z : Comparison => (f z.1.1, f z.2.1))
      (M:=Local.scale P C/(Z^17)) ?_ hj (by positivity) ?_).trans
    · unfold e
      exact le_of_eq (by field_simp)
    · intro z hz
      have hy := h.direct.sides.inside z (hB (hD hz))
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ hy.1,h₁ _ (hD hz)⟩,
        mem_filter.mpr ⟨mem_image_of_mem _ hy.2,h₂ _ hz⟩⟩
    intro E hE he
    have he' := hE.trans (hD.trans hB)
    exact tagged_cost r (h.direct.mono he') (hz.trans hg) hh hp
      (fun _ hx => hs _ (he' hx)) (fun _ hx => ht _ (he' hx))
      (fun z hz w hw => Prod.mk.inj (he z hz w hw))
  exact hh'.trans_eq (by unfold e; ring)

lemma dichotomy (ho : 2*a ≤ O.card) (p q : ι → Prop)
    (hc : ∀ i ∈ O, p i ∨ q i) :
    ∃ D ∈ O.powersetCard a, (∀ i ∈ D, p i) ∨ (∀ i ∈ D, q i) := by
  by_cases h : a ≤ (O.filter p).card
  · obtain ⟨D,hD,hd⟩ := exists_subset_card_eq h
    exact ⟨D,mem_powersetCard.mpr ⟨hD.trans (filter_subset ..),hd⟩,
      Or.inl (fun i hi => (mem_filter.mp (hD hi)).2)⟩
  have h' : a ≤ (O.filter fun i => ¬p i).card := by
    have := card_filter_add_card_filter_not (s:=O) p
    omega
  obtain ⟨D,hD,hd⟩ := exists_subset_card_eq h'
  refine ⟨D,mem_powersetCard.mpr ⟨hD.trans (filter_subset ..),hd⟩,Or.inr ?_⟩
  intro i hi
  obtain ⟨hi,hpi⟩ := mem_filter.mp (hD hi)
  exact (hc i hi).resolve_left hpi

def Out (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) (x : ℂ) :=
  ∀ i ∈ O, x ∈ (axes i).bad (ps i) P

lemma Out.sub (h : Out axes ps O x) (ho : O' ⊆ O) : Out axes ps O' x :=
  fun _ hi => h _ (ho hi)

lemma alternatives (ho : 2*a ≤ O.card) (hz : z ∈ all P) (hx : Out axes ps O z.1.1) :
    ∃ D ∈ O.powersetCard a, ∃ t : D → Bool, Rising axes ps D t z ∨ Level axes ps D t z := by
  let v i b := val (ps i) ((axes i b).coeff (axes i b) (ofPair z))
  have h : ∀ i ∈ O, (∃ b, 1 < v i b) ∨ (∃ b, v i b = 1 ∧
      1 < val (ps i) ((axes i b).atPt z.1.1)) := by
    intro i hi
    by_cases ht : Classes.Straight (axes i) (ps i) false (ofPair z)
    · obtain ⟨b,hb⟩ := (Pair.bad_iff.mp (hx i hi)).2
      exact Or.inr ⟨b, ht b,hb⟩
    obtain ⟨b,hb,_⟩ := Classes.tilt_cases (movable hz) (Subset.refl _) ht
    exact Or.inl ⟨b,hb⟩
  obtain ⟨D,hd,hD|hD⟩ := dichotomy ho _ _ h
  · exact ⟨D,hd,fun i => (hD i i.property).choose,Or.inl fun i => (hD i i.property).choose_spec⟩
  · exact ⟨D,hd,fun i => (hD i i.property).choose,Or.inr fun i => (hD i i.property).choose_spec⟩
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

lemma sublists_card (hn : O.card ≤ n) (a : ℕ) :
    ((O.powersetCard a).card:ℝ) ≤ (2:ℝ)^n := by
  have he : O.powersetCard a ⊆ O.powerset :=
    fun _ hx => mem_powerset.mpr (mem_powersetCard.mp hx).1
  apply (Nat.cast_le.mpr (card_le_card he)).trans
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) hn

lemma choices_le (hn : O.card ≤ n) : (2:ℝ)^O.card ≤ overhead n :=
  (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show O.card ≤ 2*n by omega)).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

lemma choices_prod (n : ℕ) : (2:ℝ)^n * 2^n ≤ overhead n := by
  unfold overhead
  rw [← pow_add,← two_mul]
  gcongr
  norm_num

/-- Comparisons at a prescribed list of outliers, in either target order. -/
theorem prescribed (r : Regular P C H) (h : Both P H A)
    (hz : 1024 ≤ Z) (hh : (Z^17)^4 ≤ H)
    (hp : ∀ D ∈ O.powersetCard a, 2*M^9204*(Z^17)^8 ≤ Classes.prodP ps D)
    (ho : 2*a ≤ O.card) (hn : O.card ≤ n)
    (hs : ∀ z ∈ A, Ends axes ps O M z) (hx : ∀ z ∈ A, Out axes ps O z.1.1) :
    (A.card:ℝ) ≤ overhead n*(4*(Local.scale P C/Z)) := by
  have hz₁ : 1 ≤ Z := by linarith
  have hz' : 0 < Z := by linarith
  have hg : Z ≤ Z^17 := le_self_pow₀ hz₁ (by decide)
  have h₄ : Z^4 ≤ H := (pow_le_pow_left₀ hz'.le hg _).trans hh
  let e := Local.scale P C/Z
  have he : 0 ≤ e := div_nonneg (scale_nn _ r.pos) hz'.le
  apply (Classes.by_options (I:=O.powersetCard a) (D:=A) (X:=2^n*(4*e))
    (fun z D => ∃ t : D → Bool, Rising axes ps D t z ∨ Level axes ps D t z)
    (fun z hz => alternatives ho (h.direct.all hz) (hx z hz)) ?_).trans
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (sublists_card hn a)
      (by positivity)).trans (choices_prod n)) (by positivity)
  intro D hd B hb ha
  have hD := (mem_powersetCard.mp hd).1
  have hm := (card_le_card hD).trans hn
  apply (Classes.by_options (I:=(univ : Finset (D → Bool))) (D:=B) (X:=4*e)
    (fun z t => Rising axes ps D t z ∨ Level axes ps D t z) ?_ ?_).trans
  · simp only [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
      Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) (by positivity)
  · intro z hz
    obtain ⟨t,ht⟩ := ha z hz
    exact ⟨t,mem_univ _,ht⟩
  intro t _ W hW ht
  have hf (z) (hz : z ∈ W) := (hs z (hb (hW hz))).sub hD
  apply (Classes.card_or (x:=e) (y:=3*e) _ _ ht ?_ ?_).trans_eq (by ring)
  · intro E hE he
    have hp' : 2*M^9204*Z^8 ≤ Classes.prodP ps D :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz'.le hg _) (by positivity)).trans (hp D hd)
    exact rising_cost r (h.direct.mono (hE.trans (hW.trans hb))) hz h₄ hp'
      (fun z hz => hf z (hE hz)) he
  · intro E hE he
    exact level_cost r (h.mono (hE.trans (hW.trans hb))) hz hh (hp D hd)
      (fun z hz => hf z (hE hz)) he
end Erdos89.Small

end
