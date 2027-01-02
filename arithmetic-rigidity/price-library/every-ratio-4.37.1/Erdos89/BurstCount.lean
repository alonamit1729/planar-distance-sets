module

public import Erdos89.DepthSelection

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

variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}

variable {N M : ℝ} {J : Finset κ} {X : ℂ → ι} {v : ℝ}

theorem Most.all {p : κ → ℂ → Prop} (hq : 0 < Q)
    (h : ∀ i ∈ J, Most U Q M (p i)) :
    Most U Q (J.card*M) (fun x => ∀ i ∈ J, p i x) := by
  intro E he ho
  have h₀ : (E.card:ℝ) ≤ J.card * (M*U.card/Q) := by
    apply cover_cost (fun i x => ¬p i x)
    · intro x hx
      simpa using ho x hx
    · intro i hi T ht hh
      exact (le_div_iff₀' hq).mpr (h _ hi T (ht.trans he) hh)
  rw [← mul_div_assoc,le_div_iff₀' hq,← mul_assoc] at h₀
  exact h₀

theorem Most.inter_many {p : ℂ → Prop} (hq : 0 < Q) (hk : 4*M ≤ Q)
    (h : Most U Q M p) {T : Finset ℂ} (ht : T ⊆ U) (hh : (U.card:ℝ) ≤ 2*T.card) :
    ∃ D ⊆ T, (U.card:ℝ) ≤ 4*D.card ∧ ∀ x ∈ D, p x := by
  refine ⟨T.filter p,filter_subset ..,?_,fun _ hx => (mem_filter.mp hx).2⟩
  have h₀ := h _ ((filter_subset _ T).trans ht) fun _ hx => (mem_filter.mp hx).2
  have h₁ := congrArg (Nat.cast (R:=ℝ)) (card_filter_add_card_filter_not (s:=T) p)
  rw [Nat.cast_add] at h₁
  apply le_of_mul_le_mul_left _ hq
  linarith only [h₀,congrArg (Q * ·) h₁,mul_le_mul_of_nonneg_right hk
    (Nat.cast_nonneg (α:=ℝ) U.card),mul_le_mul_of_nonneg_left hh hq.le]

structure JointInfo (P U : Finset ℂ) (B N : ℝ) (X : ℂ → ι) : Prop where
  support : ∃ D ⊆ U, 4*(U \ D).card ≤ U.card ∧ ((D.image X).card:ℝ) ≤ N
  narrow : ∀ V ⊆ U, U.card ≤ 4*V.card → B ≤ (V.image X).card

theorem Bed.joint_min (a : Bed P U V I F C H K Q Z)
    (hv : Median U (loads P X) v)
    (h : ∃ D ⊆ U, 4*(U \ D).card ≤ U.card ∧ ((D.image X).card:ℝ) ≤ N) :
    (P.card:ℝ) ≤ 2*Z*N*v := by
  obtain ⟨D,hd,he,hh⟩ := h
  let T := U.filter fun i => loads P X i ≤ v
  have ht : T ⊆ U := filter_subset ..
  have hs : T \ D ⊆ U \ D := sdiff_subset_sdiff ht Subset.rfl
  have he' := card_le_card hs
  have hl : (U.card:ℝ) ≤ 4*(T ∩ D).card := by
    have ht' : U.card ≤ 2*T.card := by exact_mod_cast hv.below
    have hc := card_sdiff_add_card_inter T D
    exact_mod_cast (show U.card ≤ 4*(T ∩ D).card by omega)
  have hn : 0 ≤ v := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv.value
    exact freq_nonneg ..
  have hp := a.zpos
  have hc := sum_loads (X:=X) ((inter_subset_left (s₂:=D)).trans (ht.trans a.side₁))
    (N:=1) zero_le_one (B:=v)
    (fun _ hx => by rw [mul_one]; exact (mem_filter.mp (mem_inter.mp hx).1).2)
  have hy := (Nat.cast_le.mpr (card_le_card (image_mono X (inter_subset_right (s₁:=T))))).trans hh
  rw [mul_one] at hc
  have h' := mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right hy hn))
    (by norm_num : (0:ℝ) ≤ 4)
  linarith only [a.big₁,mul_le_mul_of_nonneg_left (hl.trans h') hp.le]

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

variable {β : Type*} [Fintype β] [DecidableEq β] {G : β → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, DecidableEq (G i)] {X : ℂ → ∀ i, G i}

theorem joint_support (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (hq : 8*(Fintype.card β:ℝ) ≤ Q)
    (hx : ∀ i, Most U Q 2 (depthRange P B (fun x => X x i))) :
    ∃ D ⊆ U, 4*(U \ D).card ≤ U.card ∧ ((D.image X).card:ℝ) ≤ (B^257) ^ (Fintype.card β) := by
  let p := fun x => ∀ i ∈ (univ : Finset β), depthRange P B (fun x => X x i) x
  let D := U.filter p
  have hp : Most U Q ((univ : Finset β).card * (2:ℝ)) p :=
    Most.all (by linarith [a.broad]) (fun _ _ => hx _)
  refine ⟨D,filter_subset ..,?_,?_⟩
  · have he := hp (U \ D) sdiff_subset fun x hh hx =>
      (mem_sdiff.mp hh).2 (mem_filter.mpr ⟨(mem_sdiff.mp hh).1,hx⟩)
    rw [card_univ] at he
    suffices (4:ℝ)*(U \ D).card ≤ U.card by exact_mod_cast this
    have ht : 0 < Q := by linarith [a.broad]
    exact le_of_mul_le_mul_left
      (by linarith only [he,mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α:=ℝ) U.card)]) ht
  · let s := fun i => occupied P (fun x => X x i) (B^257)
    have hs : D.image X ⊆ Fintype.piFinset s := by
      intro y hy
      obtain ⟨x,hh,rfl⟩ := mem_image.mp hy
      obtain ⟨hu,h₀⟩ := mem_filter.mp hh
      exact Fintype.mem_piFinset.mpr fun i => (h₀ i (mem_univ _)).1.mem (a.side₁ hu)
    apply (Nat.cast_le.mpr (card_le_card hs)).trans
    rw [Fintype.card_piFinset,Nat.cast_prod,← card_univ,← prod_const]
    have := h.bpos
    exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun _ _ =>
      occupied_card a.nonempty _ (by positivity)

theorem joint_wide (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    {Y : ℂ → ι} (hY : Most U Q 2 (depthRange P B Y))
    {D : Finset ℂ} (hd : D ⊆ U) (he : U.card ≤ 4*D.card) :
    B^125 ≤ (D.image Y).card := by
  let E := D.filter (depthRange P B Y)
  have h₀ := hY (D \ E) (sdiff_subset.trans hd) fun _ hx hp =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hp⟩)
  have h₁ : (U.card:ℝ) ≤ 8*E.card := by
    have h₂ : ((D \ E).card:ℝ)+E.card = D.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (show E ⊆ D from filter_subset ..)
    have h₃ : (U.card:ℝ) ≤ 4*D.card := by exact_mod_cast he
    linarith only [h₀,h₂,h₃,Nat.cast_nonneg (α:=ℝ) U.card,
      mul_le_mul_of_nonneg_right a.broad (Nat.cast_nonneg (α:=ℝ) (D \ E).card)]
  have hz := h.zpos
  have hp := h.bpos
  have h₂ := sum_loads (X:=Y) ((show E ⊆ D from filter_subset ..).trans
    (hd.trans a.side₁)) (B:=P.card) (N:=B^127) (by positivity)
    (fun _ hx => (mem_filter.mp hx).2.2)
  have h₃ : (P.card:ℝ) ≤ E.card*B^2 := by
    have h₄ : 4*Z ≤ B^2 := by nlinarith [h.ge,h.base]
    linarith only [a.big₁,mul_le_mul_of_nonneg_left h₁ hz.le,
      mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α:=ℝ) E.card)]
  have h₅ : ((E.image Y).card:ℝ) ≤ (D.image Y).card :=
    Nat.cast_le.mpr (card_le_card (image_mono _ (filter_subset ..)))
  exact le_of_mul_le_mul_right (by
    linarith only [h₂,mul_le_mul_of_nonneg_right h₅ a.npos.le,
      mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ B^125)]) a.npos

theorem simultaneous_depths (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (X : ∀ i, ℕ → ℂ → G i) (pr : ∀ i, G i →+ G i)
    (hl : ∀ i, Ladder P U V I F H B (X i) (pr i)) :
    ∃ m : β → ℕ, (∀ i, 1 ≤ m i) ∧
      ∀ i, Most U Q 2 (depthRange P B (X i (m i))) := by
  choose m hm he using fun i => (hl i).depth a h
  exact ⟨m,hm,he⟩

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

variable {N v : ℝ} {X : ℂ → ι} {D : Finset ℂ}

theorem Room.median_room (h : Room K Z B) (hn : 0 ≤ N) (hs : B*N ≤ K)
    (hr : R ≤ 2*Z*N) {i : ℕ} (hi : i ≤ 998) :
    Z^i*R ≤ K := by
  have hz := h.zpos
  have he : 2*Z^i*Z ≤ B := by
    calc
      _ ≤ Z*Z^i*Z := by
        have : 2 ≤ Z := by linarith [h.base]
        gcongr
      _ = Z^(i+2) := by rw [pow_add]; ring
      _ ≤ _ := h.pow (by omega)
  exact (mul_le_mul_of_nonneg_left hr (pow_nonneg hz.le i)).trans
    (by linarith only [mul_le_mul_of_nonneg_right he hn,hs])

theorem Room.range (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (hn : 0 ≤ N) (hs : B*N ≤ K) (hp : 0 < R) (hr : R ≤ 2*Z*N) :
    Range P H R (Z^16) := by
  have hz := h.zpos
  have hz' : 2 ≤ Z := by linarith [h.base]
  refine ⟨hz'.trans (le_self_pow₀ (by linarith) (by decide)),hp,?_,a.nonempty⟩
  calc
    _ ≤ Z*R*(Z^16)^3 := by gcongr
    _ = Z^49*R := by ring
    _ ≤ _ := (h.median_room hn hs hr (by decide)).trans (a.large h)

theorem Band.balanced (h : Band (Z^16) v s) (hv : 0 < v) :
    Local.balanced (P.card/v) (Z^16) P.card s := by
  unfold Local.balanced
  rw [div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ hv,div_mul_eq_mul_div,div_le_iff₀ hv]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (α:=ℝ) P.card)],
    by linarith only [mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α:=ℝ) P.card)]⟩

theorem band_side (h : Room K Z B) (hv : 0 < v)
    (hu : D ⊆ P) (hs : 2*(P.card:ℝ) ≤ Z*D.card)
    (he : Most D Q 2 (fun x => Band (Z^16) v (loads P X x))) (hq : 256 ≤ Q) :
    ∃ E ⊆ D, (D.card:ℝ) ≤ 2*E.card ∧ Side P E (P.card/v) (Z^16) X := by
  have hz := h.zpos
  have h₀ := he.half (by linarith) (by linarith)
  refine ⟨_,filter_subset ..,h₀,(filter_subset ..).trans hu,?_,
    fun _ hx => (mem_filter.mp hx).2.balanced hv⟩
  have hh := mul_le_mul_of_nonneg_left h₀ hz.le
  exact le_trans (by linarith only [hs,hh]) (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by linarith [h.base] : 1 ≤ Z) (show (16:ℕ) ≠ 0 by decide)) (Nat.cast_nonneg _))

variable [AddCommGroup ι]

theorem Bed.patch (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (hb : compatible P H (U ×ˢ V) X I F)
    (h₀ : ∃ D ⊆ U, 4*(U \ D).card ≤ U.card ∧ ((D.image X).card:ℝ) ≤ N)
    (hn : 0 ≤ N) (hs : B*N ≤ K) :
    ∃ U' ⊆ U, ∃ V' ⊆ V, ∃ R : ℝ, U.card ≤ 4*U'.card ∧ V.card ≤ 4*V'.card ∧
      R ≤ 2*Z*N ∧ Range P H R (Z^16) ∧
      Patch P U' V' R (Z^16) X ((U' ∪ V').image X) := by
  obtain ⟨v,hv⟩ := exists_median a.first (loads P X)
  have hz := h.zpos
  have hx := a.joint_min hv h₀
  have hp : 0 < v := pos_of_mul_pos_right (a.npos.trans_le hx) (by positivity)
  have hr := (div_le_iff₀ hp).mpr hx
  have hR := h.range a hn hs (div_pos a.npos hp) hr
  have hm : (P.card:ℝ)*Z^16 ≤ K*v := by
    have he := h.median_room hn hs hr (show 16 ≤ 998 by decide)
    rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm (Z^16)] at he
    exact he
  obtain ⟨hU,hV⟩ := a.mass h hb.aligned hv hm
  obtain ⟨U₀,hu,hu',cu⟩ := band_side h hp a.side₁ a.big₁ hU a.broad
  obtain ⟨V₀,hv,hv',cv⟩ := band_side h hp a.side₂ a.big₂ hV a.broad
  have hcost : 352*(Z^16)⁻¹*scale P C ≤ threshold P C Z := by
    apply le_trans _ (a.lowCost (M:=352) (by norm_num))
    have := scale_nn P a.pos
    gcongr
    exact le_self_pow₀ (by linarith [a.base]) (by decide)
  obtain ⟨D,hd,E,he,hl,ht,hp'⟩ := a.tests.patch a.toRegular hR hb (by rw [mul_comm]; exact h.median_room hn hs hr (by decide)) (by linarith [a.broad]) hcost hu hv hu' hv' cu cv
  have hh : U.card ≤ 2*U₀.card := by exact_mod_cast hu'
  have hh' : V.card ≤ 2*V₀.card := by exact_mod_cast hv'
  exact ⟨D,hd.trans hu,E,he.trans hv,_,by omega,by omega,hr,hR,hp'⟩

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

variable [AddCommGroup ι] {X : ℂ → ι} {T : Finset ι} {M N : ℝ}

structure Cloud (P U : Finset ℂ) (X : ℂ → ι) (T : Finset ι) (K D : ℝ) : Prop where
  large : 2 ≤ D
  nonempty : T.Nonempty
  size : (T.card:ℝ) ≤ K
  sub : U ⊆ P
  cover : U.image X ⊆ T
  diff : ((T-T).card:ℝ) ≤ D*T.card
  cap : ∀ i ∈ T, freq P X i * T.card ≤ D*P.card

theorem Patch.cloud (h : Room K Z B) (r : Range P H R (Z^16))
    (a : Patch P U V R (Z^16) X T)
    (hn : 0 ≤ N) (hs : B*N ≤ K) (hr : R ≤ 2*Z*N) :
    Cloud P (U ∪ V) X T K (Z^5000) := by
  have hd := h.zpos
  have hz : 1 ≤ Z := by linarith [h.base]
  have h₀ := a.lower
  have h₁ := a.upper
  rw [← pow_mul] at h₀ h₁
  have ht : (0:ℝ) < T.card := pos_of_mul_pos_right (r.pos.trans_le h₀) (by positivity)
  refine ⟨le_trans (by linarith [h.base] : 2 ≤ Z) (le_self_pow₀ hz (by decide)),
    card_pos.mp (Nat.cast_pos.mp ht),h₁.trans ?_,a.sub,a.used,?_,?_⟩
  · rw [mul_comm]
    exact h.median_room hn hs hr (by decide)
  · apply a.diff.trans
    rw [← pow_mul]
    apply (mul_le_mul_of_nonneg_right h₀ (by positivity)).trans
    rw [mul_right_comm,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz (by decide)) ht.le
  · intro i hi
    apply (mul_le_mul_of_nonneg_left h₁ (freq_nonneg P X i)).trans
    rw [← mul_assoc,mul_comm _ R]
    apply (mul_le_mul_of_nonneg_right (a.heavy i hi).2 (by positivity)).trans
    rw [mul_assoc,← pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz (by decide)) (Nat.cast_nonneg _)

theorem Cloud.small (c : Cloud P U X T K M) {k : ℕ}
    (hk : 0 < k) (hm : M ≤ exp k) : Additive.Small T k :=
  ⟨hk,c.nonempty,c.diff.trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))⟩

theorem Cloud.scalar (c : Cloud P U X T K M) (i : ι) :
    freq U X i * T.card ≤ M*P.card := by
  by_cases hi : i ∈ T
  · exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ c.sub))) (Nat.cast_nonneg _)) (c.cap _ hi)
  have he : U.filter (fun x => X x = i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact hi (c.cover (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩))
  have hm : 0 ≤ M := by linarith [c.large]
  simp only [freq,he,card_empty,Nat.cast_zero,zero_mul]
  positivity

theorem Cloud.condense (c : Cloud P U X T K M) {W : Finset ℂ} (hw : W ⊆ U)
    {J : Finset ι} (ha : W.image X ⊆ J) :
    (W.card:ℝ)*T.card ≤ J.card*(M*P.card) := by
  rw [← freq_sum (show ∀ x ∈ W, X x ∈ J from fun _ hx => ha (mem_image_of_mem _ hx)),
    sum_mul,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ hw))) (Nat.cast_nonneg _)).trans (c.scalar _)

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

variable [AddCommGroup ι] {X : ℂ → ι} {T : Finset ι} {M N : ℝ} {φ : ι ≃+ ι}

def Mixed (T : Finset ι) (M : ℝ) (φ : ι ≃+ ι) :=
  ((T-T.image φ).card:ℝ) ≤ M^3*T.card

def block (T : Finset ι) := (T+T)-(T+T)

def spanTwo (T : Finset ι) (φ : ι ≃+ ι) := block T + (block T).image φ

theorem Cloud.mixed_one (c : Cloud P U X T K M) : Mixed T M (AddEquiv.refl ι) := by
  have he : T.image (AddEquiv.refl ι) = T := image_id
  unfold Mixed
  rw [he]
  exact c.diff.trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by linarith [c.large]) (by decide)) (Nat.cast_nonneg _))

theorem block.subset (h : T.Nonempty) (φ : ι ≃+ ι) :
    block T ⊆ spanTwo T φ := by
  obtain ⟨x,hx⟩ := h
  have he : (0:ι) ∈ block T := mem_sub.mpr
    ⟨_,add_mem_add hx hx,_,add_mem_add hx hx,sub_self _⟩
  intro y hy
  exact mem_add.mpr ⟨y,hy,φ 0,mem_image_of_mem _ he,by rw [map_zero,add_zero]⟩

theorem spanTwo.subset (T : Finset ι) (φ : ι ≃+ ι) :
    let W := T ∪ T.image φ
    T + spanTwo T φ - T ⊆ 5 • W - 5 • W := by
  intro W z hz
  obtain ⟨w,hw,b,hb,rfl⟩ := mem_sub.mp hz
  obtain ⟨a,ha,v,hv,rfl⟩ := mem_add.mp hw
  obtain ⟨u,hu,s,hs,rfl⟩ := mem_add.mp hv
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hu
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_sub.mp ht
  have h₀ : ∀ d ∈ T, ∀ e ∈ T+T, ∀ f ∈ T+T, d + (e + φ f) ∈ 5 • W := by
    intro d hd e he f hf
    have he' : e ∈ W+W := add_subset_add subset_union_left subset_union_left he
    have hf' : φ f ∈ W+W := by
      have hh := mem_image_of_mem φ hf
      rw [Finset.image_add] at hh
      exact add_subset_add subset_union_right subset_union_right hh
    rw [show (5:ℕ) = 1+(2+2) by rfl,add_smul,add_smul,one_smul,two_nsmul]
    exact add_mem_add (mem_union_left _ hd) (add_mem_add he' hf')
  exact mem_sub.mpr ⟨_,h₀ a ha x hx i hi,_,h₀ b hb y hy j hj,by rw [map_sub]; abel⟩

theorem Cloud.growth (c : Cloud P U X T K M) (h : Mixed T M φ) :
    ((T + spanTwo T φ - T).card:ℝ) ≤ M^40*T.card := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr c.nonempty)
  have hm : 1 ≤ M := by linarith [c.large]
  let W := T ∪ T.image φ
  have hb : ((T-W).card:ℝ) ≤ M^4*T.card := by
    unfold W
    rw [sub_union]
    apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add]
    have h₀ := mul_le_mul_of_nonneg_right (le_self_pow₀ hm (show (3:ℕ) ≠ 0 by decide)) hp.le
    unfold Mixed at h
    linarith only [h₀,h,c.diff,mul_le_mul_of_nonneg_right c.large
      (mul_nonneg (pow_nonneg (zero_le_one.trans hm) 3) hp.le)]
  have hh := (NNRat.cast_le (K:=ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub c.nonempty W 5 5)
  push_cast at hh
  apply (Nat.cast_le.mpr (card_le_card (spanTwo.subset T φ))).trans
  apply hh.trans
  rw [show M^40 = (M^4)^(5+5) by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    ((div_le_iff₀ hp).mpr hb) _) hp.le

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

variable [AddCommGroup ι] [AddCommGroup κ] {X : ℂ → ι} {T J : Finset ι} {M N : ℝ}
    {pr q : ι →+ κ}

def refines (q pr : ι →+ κ) := ∀ x y, q x = q y → pr x = pr y

/-- At least N distinct images at the child level, all with zero parent. -/
structure Burst (T : Finset ι) (M : ℝ) (pr q : ι →+ κ) (N : ℝ) : Prop where
  ref : refines q pr
  dirs : ∃ φ : ι ≃+ ι, Mixed T M φ ∧ ∃ D ⊆ spanTwo T φ, N ≤ D.card ∧
    (∀ x ∈ D, pr x = 0) ∧ Set.InjOn q (D:Set ι)

theorem additive_inj (h : refines q pr) {D E : Finset ι}
    (hd : ∀ x ∈ D, pr x = 0) (hi : Set.InjOn q (D:Set ι))
    (he : Set.InjOn pr (E:Set ι)) (hj : ∀ x ∈ J, ∀ y ∈ J, q x = q y) :
    Set.InjOn (fun z => z.1+z.2.1-z.2.2)
      (E ×ˢ D ×ˢ J : Set (ι × ι × ι)) := by
  rintro ⟨u,x,a⟩ hu ⟨v,y,b⟩ hv e
  obtain ⟨hu,hx,ha⟩ := hu
  obtain ⟨hv,hy,hb⟩ := hv
  dsimp only at hu hx ha hv hy hb
  change u+x-a = v+y-b at e
  have hh := hj _ ha _ hb
  have hv' := congrArg pr e
  rw [map_sub,map_sub,map_add,map_add,hd _ hx,hd _ hy,h _ _ hh,add_zero,add_zero,sub_left_inj] at hv'
  have huv := he hu hv hv'
  subst v
  have he' := congrArg q e
  rw [map_sub,map_sub,map_add,map_add,hh,sub_left_inj,add_right_inj] at he'
  have hxy := hi hx hy he'
  subst y
  rw [sub_right_inj] at e
  rw [e]

theorem Burst.fiber (c : Cloud P U X T K M) (b : Burst T M pr q N)
    (hJ : J ⊆ T) (hj : ∀ x ∈ J, ∀ y ∈ J, q x = q y) :
    ((T.image pr).card:ℝ)*N*J.card ≤ M^40*T.card := by
  obtain ⟨φ,hφ,D,hd,hN,hx,hi⟩ := b.dirs
  obtain ⟨E,he,hh,hr⟩ := Additive.reps T pr
  have h₀ : (E ×ˢ D ×ˢ J).card ≤ (T + spanTwo T φ - T).card := by
    apply card_le_card_of_injOn (fun z => z.1+z.2.1-z.2.2)
    · intro z hz
      obtain ⟨u,s⟩ := mem_product.mp hz
      obtain ⟨v,w⟩ := mem_product.mp s
      exact sub_mem_sub (add_mem_add (he u) (hd v)) (hJ w)
    · simpa only [coe_product] using additive_inj b.ref hx hi hr hj
  rw [card_product,card_product,hh,← mul_assoc] at h₀
  apply le_trans _ (c.growth hφ)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans ?_
  exact_mod_cast h₀

theorem Burst.points (c : Cloud P U X T K M) (b : Burst T M pr q N)
    (hN : 0 ≤ N) (x : ℂ) :
    ((U.image (pr ∘ X)).card:ℝ) * freq U (q ∘ X) (q (X x)) * N ≤ M^41*P.card := by
  let J := T.filter fun z => q z = q (X x)
  have hh := b.fiber c (show J ⊆ T from filter_subset ..)
    fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  let D := U.filter fun y => (q ∘ X) y = q (X x)
  have hs : D.image X ⊆ J := by
    apply image_subset_iff.mpr
    intro y hy
    exact mem_filter.mpr ⟨c.cover (mem_image_of_mem _ (mem_filter.mp hy).1),(mem_filter.mp hy).2⟩
  have h₁ := c.condense (show D ⊆ U from filter_subset ..) hs
  have ht : (0:ℝ) < T.card := Nat.cast_pos.mpr (card_pos.mpr c.nonempty)
  have hm : 0 < M := by linarith [c.large]
  have h₂ : U.image (pr ∘ X) ⊆ T.image pr := by rw [← image_image]; exact image_mono _ c.cover
  change _ * (D.card:ℝ) * N ≤ _
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card h₂)) (Nat.cast_nonneg _)) hN)
  apply le_of_mul_le_mul_right _ ht
  linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ M*P.card),
    mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (T.image pr).card*N)]

theorem Burst.window (c : Cloud P U X T K M) (b : Burst T M pr q (N^2))
    (hN : 0 < N) (hH : 2*K*N ≤ H) :
    TestWindow P U H (M^21/N) X pr q := by
  have hm : 1 ≤ M := by linarith [c.large]
  have hk : 0 ≤ K := (Nat.cast_nonneg _).trans c.size
  have hp : 0 ≤ H := (by positivity : 0 ≤ 2*K*N).trans hH
  constructor
  · have h₁ : ((U.image (pr ∘ X)).card:ℝ) ≤ K := by
      rw [← image_image]
      exact (Nat.cast_le.mpr (card_image_le.trans (card_le_card c.cover))).trans c.size
    rw [div_mul_eq_mul_div,le_div_iff₀ hN]
    exact le_trans (by gcongr : _ ≤ 2*K*N) (hH.trans (le_mul_of_one_le_left hp (one_le_pow₀ hm)))
  · intro x hx
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),← pow_mul]
    apply (b.points c (sq_nonneg _) x).trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (by decide)) (Nat.cast_nonneg _)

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

variable [AddCommGroup ι] [AddCommGroup κ] {X Y : ℂ → ι} {T : Finset ι} {M N : ℝ}
    {pr q : ι →+ κ} {φ : Motion → ι ≃+ ι}

theorem Good.trivial (r : Regular P C H) (a : Good P H A) :
    (A.card:ℝ) ≤ 128*scale P C := by
  simpa using cost_first r a (δ:=1) (by
    rw [one_pow]
    exact a.full_cost r a.sides.left_mem) zero_le_one

structure Permitted (G : Finset Motion) (φ : Motion → ι ≃+ ι)
    (pr q : ι →+ κ) : Prop where
  parent : ∀ g ∈ G, keeps (φ g) pr
  child : ∀ g ∈ G, keeps (φ g) q

theorem Permitted.mono (h : Permitted G φ pr q) {D} (hd : D ⊆ G) : Permitted D φ pr q :=
  ⟨fun _ hx => h.parent _ (hd hx),fun _ hx => h.child _ (hd hx)⟩

def sameDigit (A : Finset Comparison) (φ : Motion → ι ≃+ ι) (pr q : ι →+ κ) :=
  ∀ z ∈ A, ∀ w ∈ A, agrees pr q (φ (ofPair z)) (φ (ofPair w))

theorem TestWindow.both (r : Regular P C H) (a : Good P H A)
    (w : TestWindow P U H δ X pr q)
    (hu : U ⊆ P) (hf : ∀ z ∈ A, z.1 ∈ U ×ˢ U)
    (h : transports (A.image ofPair) U P X Y φ)
    (hk : Permitted (A.image ofPair) φ pr q)
    (ha : sameDigit A φ pr q) (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1) :
    (A.card:ℝ) ≤ 128*δ*scale P C := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
  · have := scale_nn P r.pos
    simp only [card_empty,Nat.cast_zero]; positivity
  have he : ∀ g ∈ A.image ofPair, agrees pr q (φ g) (φ (ofPair y)) := by
    intro g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact ha _ hz _ hy
  have hs := hk.child _ (mem_image_of_mem ofPair hy)
  apply cost_both r a _ _ hd
  · exact w.cost (f:=left) r a hu Subset.rfl (fun _ hz => mem_product.mpr
      ⟨(mem_product.mp (hf _ hz)).1,(a.sides.inside _ hz).2⟩) h hs hk.parent he hd hd'
  · exact w.cost (f:=right) r a hu Subset.rfl (fun _ hz => mem_product.mpr
      ⟨(mem_product.mp (hf _ hz)).2,(mem_offDiag.mp (mem_comparisons.mp (a.all hz)).2.1).2.1⟩)
      h hs hk.parent he hd hd'

theorem Burst.cost (r : Regular P C H) (a : Good P H A)
    (c : Cloud P U X T K M) (hf : ∀ z ∈ A, z.1 ∈ U ×ˢ U)
    (h : transports (A.image ofPair) U P X Y φ)
    (hk : Permitted (A.image ofPair) φ pr q)
    (b : Burst T M pr q (N^2)) (hN : 0 < N) (hH : 2*K*N ≤ H)
    (ha : sameDigit A φ pr q) :
    (A.card:ℝ)*N ≤ 256*M^21*scale P C := by
  have hs := scale_nn P r.pos
  have hm : 0 < M := by linarith [c.large]
  by_cases hd : 2*(M^21/N) ≤ 1
  · have he := (b.window c hN hH).both r a c.sub hf h hk ha (by positivity) hd
    rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hN] at he
    linarith only [he,show 0 ≤ M^21*scale P C by positivity]
  · rw [← mul_div_assoc,div_le_iff₀ hN,one_mul] at hd
    exact (mul_le_mul (a.trivial r) (le_of_not_ge hd) hN.le (by positivity)).trans_eq (by ring)

theorem Burst.fraction (r : Regular P C H) (a : Good P H A)
    (c : Cloud P U X T K M) (hf : ∀ z ∈ A, z.1 ∈ U ×ˢ U)
    (h : transports (A.image ofPair) U P X Y φ)
    (hk : Permitted (A.image ofPair) φ pr q)
    (b : Burst T M pr q (N^2)) (hN : 0 < N) (hH : 2*K*N ≤ H)
    (ha : sameDigit A φ pr q) :
    (A.card:ℝ) ≤ 256*M^21*scale P C/N :=
  (le_div_iff₀ hN).mpr (b.cost r a c hf h hk hN hH ha)

end Erdos89.Local

end
