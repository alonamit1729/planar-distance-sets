module

public import Erdos89.ScalarTest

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

theorem set_overlap {I : Finset ι} {J : Finset κ} {F : ι → Finset κ}
    (h : ∀ i ∈ I, F i ⊆ J) :
    (∑ i ∈ I, ((F i).card:ℝ))^2 ≤
      J.card * ∑ i ∈ I, ∑ j ∈ I, ((F i ∩ F j).card:ℝ) := by
  let d (k : κ) : ℝ := ∑ i ∈ I, if k ∈ F i then 1 else 0
  have hc (D : Finset κ) (hD : D ⊆ J) :
      (D.card:ℝ) = ∑ k ∈ J, if k ∈ D then (1:ℝ) else 0 := by
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hD]
  have h₁ : ∑ i ∈ I, ((F i).card:ℝ) = ∑ k ∈ J, d k := by
    unfold d
    rw [sum_comm (s:=J)]
    exact sum_congr rfl fun i hi => hc _ (h i hi)
  have h₂ : ∑ i ∈ I, ∑ j ∈ I, ((F i ∩ F j).card:ℝ) = ∑ k ∈ J, d k^2 := by
    simp only [d,sq,sum_mul_sum]
    rw [sum_comm (s:=J)]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm (s:=J)]
    apply sum_congr rfl
    intro j _
    rw [hc _ (inter_subset_left.trans (h _ hi))]
    simp [ite_and,inter_comm,inter_assoc,inter_left_comm]
  rw [h₁,h₂]
  have hs := sum_mul_sq_le_sq_mul_sq J d (fun _ => (1:ℝ))
  simpa [mul_comm] using hs

theorem many_overlap {I : Finset ι} {J : Finset κ} {F : ι → Finset κ}
    (h : ∀ i ∈ I, F i ⊆ J) (hi : I.Nonempty)
    (hr : 0 < R) (hb : 2 ≤ B)
    (h₁ : ∀ i ∈ I, R ≤ B * (F i).card)
    (h₂ : (J.card:ℝ) ≤ B * R) :
    ∃ i ∈ I, ∃ D ⊆ I, (I.card:ℝ) ≤ B^5*D.card ∧
      ∀ j ∈ D, R ≤ B^4*(F i ∩ F j).card := by
  let v (i j : ι) : ℝ := (F i ∩ F j).card
  let W i := ∑ j ∈ I, v i j
  obtain ⟨i,hi',he⟩ := I.exists_max_image W hi
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hi)
  have hb' : 0 < B := by linarith
  have h₃ : (I.card:ℝ)*R ≤ B^3 * W i := by
    have hh := sum_le_sum h₁
    rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
    have hv := pow_le_pow_left₀ (by positivity) hh 2
    rw [mul_pow B] at hv
    have h₄ := sum_le_card_nsmul I W _ he
    rw [nsmul_eq_mul] at h₄
    have h₅ : (∑ j ∈ I, ((F j).card:ℝ))^2 ≤
        B*R*(I.card * W i) :=
      (set_overlap h).trans (mul_le_mul h₂ h₄
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))
    apply le_of_mul_le_mul_left _ (mul_pos hp hr)
    linarith only [hv,mul_le_mul_of_nonneg_left h₅ (sq_nonneg B)]
  let D := I.filter fun j => R ≤ B^4*v i j
  refine ⟨i,hi',D,filter_subset ..,?_,fun _ hj => (mem_filter.mp hj).2⟩
  have h₄ : B^4*W i ≤ (I.card:ℝ)*R + D.card*(B^5*R) := by
    unfold W
    rw [mul_sum,← nsmul_eq_mul,← sum_const,← nsmul_eq_mul,← sum_const]
    unfold D
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    split
    · have hv : v i j ≤ B*R :=
        (Nat.cast_le.mpr (card_le_card (inter_subset_right.trans (h _ hj)))).trans h₂
      linarith only [hr,mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ B^4)]
    · rw [add_zero]
      exact le_of_not_ge (by assumption)
  apply le_of_mul_le_mul_right _ hr
  linarith only [h₄,mul_le_mul_of_nonneg_left h₃ hb'.le,
    mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ I.card*R)]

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

variable [AddCommGroup ι] {T J : Finset ι} {X Y : ℂ → ι} {M : ℝ} {φ ψ : ι ≃+ ι}
    {x y : ι}

def translated (T : Finset ι) (φ : ι ≃+ ι) (x : ι) := T.image (fun t => φ t + x)

theorem translated_self (h : J ⊆ translated T φ x) :
    (translated T φ x - J).card ≤ (T-T).card := by
  have hs : translated T φ x - J ⊆ (T-T).image φ := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
    obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
    obtain ⟨b',hb',rfl⟩ := mem_image.mp (h hb)
    exact mem_image.mpr ⟨_,sub_mem_sub ha' hb',by rw [map_sub,add_sub_add_right_eq_sub]⟩
  exact (card_le_card hs).trans card_image_le

def relative (φ ψ : ι ≃+ ι) := ψ.trans φ.symm

theorem translated_pair (φ ψ : ι ≃+ ι) (x y : ι) :
    (T-T.image (relative φ ψ)).card ≤ (translated T φ x - translated T ψ y).card := by
  apply card_le_card_of_injOn (fun z => φ z + (x-y))
  · intro t ht
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp ht
    obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
    refine mem_sub.mpr ⟨_,mem_image_of_mem (fun t => φ t+x) ha,
      _,mem_image_of_mem (fun t => ψ t+y) hb',?_⟩
    simp only [relative,AddEquiv.trans_apply,map_sub,AddEquiv.apply_symm_apply]
    abel
  · exact fun _ _ _ _ e => φ.injective (add_right_cancel e)

theorem mixed_of_overlap (hT : T.Nonempty) (hm : 0 ≤ M)
    (hd : ((T-T).card:ℝ) ≤ M*T.card)
    (hx : J ⊆ translated T φ x) (hy : J ⊆ translated T ψ y)
    (hs : (T.card:ℝ) ≤ M*J.card) :
    Mixed T M (relative φ ψ) := by
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hT)
  have h₁ := (Nat.mul_le_mul_right J.card (translated_pair (T:=T) φ ψ x y)).trans
    ((ruzsa_triangle_inequality_sub_sub_sub _ _ _).trans
      (Nat.mul_le_mul (translated_self hx) (translated_self hy)))
  have h₂ : ((T-T.image (relative φ ψ)).card:ℝ) * J.card ≤ ((T-T).card:ℝ)^2 := by
    rw [sq]; exact_mod_cast h₁
  have h₃ := h₂.trans (pow_le_pow_left₀ (by positivity) hd 2)
  unfold Mixed
  apply le_of_mul_le_mul_right _ ht
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ)
    (T-T.image (relative φ ψ)).card),mul_le_mul_of_nonneg_left h₃ hm]

def markedY (A : Finset Comparison) (Y : ℂ → ι) (g : Motion) :=
  (groupAt A g).image fun z => Y z.2.1

theorem aligned.cardY (b : aligned A X Y) (g : Motion) :
    (marked A (table X Y) g).card ≤ (markedY A Y g).card := by
  apply card_le_card_of_injOn _ _ (b.table_inj g).2
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  exact mem_image_of_mem (fun z => Y z.2.1) hz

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

variable [AddCommGroup ι] {T : Finset ι} {X Y : ℂ → ι} {M : ℝ} {φ : Motion → ι ≃+ ι}
    {D : Finset Comparison}

theorem transports.on_source (a : Good P H A) (hs : ∀ z ∈ A, z.1.1 ∈ U)
    (h : transports (A.image ofPair) U P X Y φ)
    {z w} (hz : z ∈ A) (hw : w ∈ A) (he : ofPair z = ofPair w) :
    Y z.2.1 - Y w.2.1 = φ (ofPair z) (X z.1.1 - X w.1.1) := by
  have h₀ := h _ (mem_image_of_mem _ hz) _ (hs _ hz) (by rw [first]; exact (a.sides.inside _ hz).2)
    _ (hs _ hw) (by rw [he,first]; exact (a.sides.inside _ hw).2)
  rwa [first,he,first,← he] at h₀

theorem transports.aligned (a : Good P H A) (hs : ∀ z ∈ A, z.1.1 ∈ U)
    (h : transports (A.image ofPair) U P X Y φ) : Local.aligned A X Y := by
  intro z hz w hw he
  rw [← sub_eq_zero (a:=Y _), h.on_source a hs hz hw he,map_eq_zero_iff _ (φ _).injective,
    sub_eq_zero]

def offset (X Y : ℂ → ι) (φ : Motion → ι ≃+ ι) (z : Comparison) :=
  Y z.2.1 - φ (ofPair z) (X z.1.1)

theorem transports.inside (a : Good P H A) (hs : ∀ z ∈ A, z.1.1 ∈ U)
    (h : transports (A.image ofPair) U P X Y φ) (hu : U.image X ⊆ T)
    (hd : D ⊆ A) (hz : z ∈ A) :
    markedY D Y (ofPair z) ⊆ translated T (φ (ofPair z)) (offset X Y φ z) := by
  intro i hi
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
  obtain ⟨hw',he⟩ := mem_filter.mp hw
  have hx := h.on_source a hs hz (hd hw') he.symm
  rw [map_sub] at hx
  exact mem_image.mpr ⟨_,hu (mem_image_of_mem _ (hs _ (hd hw'))),
    by unfold offset; linear_combination (norm:=abel) hx⟩

theorem Range.samples (r : Regular P C H) (a : Good P H A)
    (h : Range P H R Z)
    (hb : ∀ z ∈ A, balanced R Z P.card (loads P X z.1.1))
    (b : aligned A X Y) :
    ∃ D ⊆ A, ∃ F ⊆ D, (A.card:ℝ) ≤ F.card + 128*Z⁻¹*scale P C ∧
      (∀ z ∈ F, R ≤ Z^5*(markedY D Y (ofPair z)).card) ∧
      (∀ g, markedY D Y g ⊆ occupied P Y (R*Z^5)) := by
  have hz := h.zpos
  obtain ⟨D,hD,h₀,h₁⟩ := trim_fit r a a.sides b h.base (fun _ hx => h.alloc (hb _ hx))
  obtain ⟨F,hF,h₂,h₃⟩ := h.dense r (a.mono hD) (a.sides.mono hD) (b.mono hD)
    (fun _ hx => hb _ (hD hx))
  refine ⟨_,hD,_,hF,by linarith only [h₁,h₃],?_,?_⟩
  · intro z hz'
    rw [mul_comm]
    exact (h₂ z hz').trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((b.mono hD).cardY _))
      (by positivity))
  · intro g i hi
    obtain ⟨z,hx,rfl⟩ := mem_image.mp hi
    have hh := (mem_filter.mp hx).1
    have ht : weighty P Y (R*Z^5) z.2.1 := (h.transfer (hb _ (hD hh)) (h₀ _ hh)).1
    exact ht.mem (a.sides.inside _ (hD hh)).2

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

variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}

variable {U' V' : Finset ℂ} {M N : ℝ} {m k : ℕ} [AddCommGroup ι]
    {X Y : ℂ → ι} {T E : Finset ι} {φ : Motion → ι ≃+ ι}

theorem Chosen.mixing (r : Regular P C H)
    (c : Chosen P U V U' V' K Z M B H k m X T E R)
    (a : Good P H A) (hc : threshold P C Z < A.card)
    (hs : ∀ z ∈ A, z.1.1 ∈ U' ∪ V')
    (h : transports (A.image ofPair) (U' ∪ V') P X Y φ) :
    ∃ z₀ ∈ A, ∃ D ⊆ A, Local.scale P C < M*D.card ∧
      ∀ z ∈ D, Mixed T M (relative (φ (ofPair z₀)) (φ (ofPair z))) := by
  have t := c.scale
  have hz := t.zpos
  have hz' : 1 ≤ Z := by linarith [t.base]
  have hh := c.bound.pos
  have he := scale_nn P r.pos
  have hb (z) (hz : z ∈ A) : balanced R (Z^16) P.card (loads P X z.1.1) :=
    c.patch.heavy _ (c.patch.used (mem_image_of_mem _ (hs _ hz)))
  obtain ⟨D,hD,J,hJ,h₁,h₂,h₃⟩ := c.bound.samples r a hb (h.aligned a hs)
  have hl : Local.scale P C < Z*J.card := by
    have hx : 128*(Z^16)⁻¹*Local.scale P C ≤ 128*Z⁻¹*Local.scale P C := by
      gcongr
      exact le_self_pow₀ hz' (show (16:ℕ) ≠ 0 by decide)
    unfold threshold at hc
    apply lt_of_mul_lt_mul_left (a:=Z⁻¹) _ (by positivity)
    rw [← mul_assoc,inv_mul_cancel₀ hz.ne',one_mul]
    linarith only [h₁,hx,hc,mul_nonneg (inv_nonneg.mpr hz.le) he]
  have hj : J.Nonempty := card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_right (he.trans_lt hl) hz.le))
  obtain ⟨z,hz₀,W,hW,hw,hq⟩ := many_overlap
    (F:=fun z => markedY D Y (ofPair z)) (I:=J)
    (fun _ _ => h₃ _) hj hh (by
      have := c.bound.base
      exact le_trans this (le_self_pow₀ (by linarith) (by decide : (5:ℕ) ≠ 0)))
    h₂ (by
      rw [mul_comm]
      exact occupied_card r.nonempty Y (by positivity))
  have hd := hJ.trans hD
  refine ⟨z,hd hz₀,W,hW.trans hd,hl.trans_le ?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left hw hz.le).trans
    rw [← mul_assoc,← pow_mul,← pow_mul,← pow_succ']
    exact mul_le_mul_of_nonneg_right (t.zle (by decide)) (Nat.cast_nonneg _)
  · intro w h'
    have hh' := hq w h'
    have h₄ := h.inside a hs c.patch.used hD (hd hz₀)
    have h₅ := h.inside a hs c.patch.used hD (hd (hW h'))
    apply mixed_of_overlap c.cloud.nonempty t.mpos.le c.cloud.diff
      (inter_subset_left.trans h₄) (inter_subset_right.trans h₅)
    apply c.patch.upper.trans
    rw [mul_comm R]
    apply (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ (Z^16)^2)).trans
    rw [← mul_assoc,← pow_mul,← pow_mul,← pow_mul,← pow_add]
    exact mul_le_mul_of_nonneg_right (t.zle (by decide)) (Nat.cast_nonneg _)

end Erdos89.Local

end
