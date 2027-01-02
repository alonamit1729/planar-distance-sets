module

public import Erdos89.WideSteps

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

variable {U' V' : Finset ℂ} {X : ℂ → ι} {f : ℂ → ℂ → Prop} {J : Finset ι}

def miss (U V : Finset ℂ) (f : ℂ → ℂ → Prop) :=
  (U ×ˢ V).filter fun t => ¬f t.1 t.2

def keep (U V : Finset ℂ) (f : ℂ → ℂ → Prop) :=
  U.filter fun x => 3*V.card ≤ 4 * (V.filter (f x)).card

theorem miss_symm (U V : Finset ℂ) (f : ℂ → ℂ → Prop) :
    (miss V U (fun y x => f x y)).card = (miss U V f).card := by
  apply card_bij' (fun p _ => p.swap) (fun p _ => p.swap) <;> simp [miss,and_comm]

/-- Pruning vertices with at least one quarter of their edges missing. -/
theorem keep_size (h : 16*(miss U V f).card < U.card*V.card) :
    3*U.card ≤ 4*(keep U V f).card := by
  let bad := U \ keep U V f
  have hb : bad.card * V.card ≤ 4*(miss U V f).card := by
    have h₀ : ∀ x ∈ bad, V.card ≤ 4*(V.filter fun y => ¬f x y).card := by
      intro x hx
      obtain ⟨hx₁,hx₂⟩ := mem_sdiff.mp hx
      have h₁ : ¬ 3*V.card ≤ 4 * (V.filter (f x)).card :=
        fun hh => hx₂ (mem_filter.mpr ⟨hx₁,hh⟩)
      have := card_filter_add_card_filter_not (s:=V) (f x)
      omega
    have h₁ : (∑ x ∈ U, (V.filter fun y => ¬f x y).card) = (miss U V f).card := by
      unfold miss
      simp_rw [card_filter]
      rw [sum_product]
    have he := sum_le_sum h₀
    rw [sum_const,smul_eq_mul,← mul_sum] at he
    rw [← h₁]
    exact he.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (sdiff_subset)))
  have hc : bad.card+(keep U V f).card = U.card :=
    card_sdiff_add_card_eq_card (filter_subset ..)
  have hd : 4*bad.card < U.card := lt_of_mul_lt_mul_right
    (by linarith only [hb,h] : 4*bad.card*V.card < U.card*V.card) (Nat.zero_le _)
  omega

theorem kept_many {x : ℂ} (h : x ∈ keep U V f) :
    3*V.card ≤ 4*(V.filter (f x)).card := by
  have he := (mem_filter.mp h).2
  omega

theorem overlap {B D E : Finset ℂ} (hb : B ⊆ E) (hd : D ⊆ E)
    (h : 3*E.card ≤ 4*B.card) (h' : 3*E.card ≤ 4*D.card) :
    E.card ≤ 2*(B ∩ D).card := by
  have := card_union_add_card_inter B D
  have := card_le_card (union_subset hb hd)
  omega

theorem many_partners (h : 16*(miss U V f).card < U.card*V.card) :
    ∃ U' ⊆ U, ∃ V' ⊆ V, U.card ≤ 2*U'.card ∧ V.card ≤ 2*V'.card ∧
      (∀ x ∈ U', ∀ y ∈ U', ∃ J ⊆ V, V.card ≤ 2*J.card ∧ ∀ z ∈ J, f x z ∧ f y z) ∧
      (∀ z ∈ V', ∃ J ⊆ U', U.card ≤ 2*J.card ∧ ∀ x ∈ J, f x z) := by
  have he := keep_size h
  have h' : 16*(miss V U (fun y x => f x y)).card < V.card*U.card := by
    rw [miss_symm, mul_comm V.card]; exact h
  have he' := keep_size h'
  refine ⟨keep U V f,filter_subset ..,keep V U (fun y x => f x y),filter_subset ..,by omega,
    by omega,?_,?_⟩
  · intro x hx y hy
    exact ⟨_,inter_subset_left.trans (filter_subset ..),
      overlap (filter_subset ..) (filter_subset ..) (kept_many hx) (kept_many hy),
      fun _ hz => ⟨(mem_filter.mp (mem_inter.mp hz).1).2,(mem_filter.mp (mem_inter.mp hz).2).2⟩⟩
  · intro z hz
    exact ⟨_,inter_subset_left,overlap (filter_subset ..) (filter_subset ..) he (kept_many hz),
      fun _ hx => (mem_filter.mp (mem_inter.mp hx).2).2⟩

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

structure Side (P U : Finset ℂ) (R Z : ℝ) (X : ℂ → ι) : Prop where
  sub : U ⊆ P
  mass : (P.card:ℝ) ≤ Z*U.card
  bal : ∀ x ∈ U, balanced R Z P.card (loads P X x)

variable {X : ℂ → ι} {U' : Finset ℂ}

theorem Side.support (r : Range P H R Z) (a : Side P U R Z X) :
    ((U.image X).card:ℝ) ≤ R*Z := by
  have := r.pos
  have := r.zpos
  apply supported_card (f:=X) (Nat.cast_pos.mpr r.card)
    (le_refl (P.card:ℝ)) (mul_nonneg r.pos.le r.zpos.le)
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact (a.bal _ hx).1

theorem Side.fiber (a : Side P U R Z X) {i : ι} (hi : i ∈ U.image X)
    (hs : U' ⊆ P) (hr : 0 ≤ R) : R*freq U' X i ≤ P.card*Z := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
    (filter_subset_filter _ hs))) hr) (a.bal _ hx).2

theorem Side.many (r : Range P H R Z) (a : Side P U R Z X)
    (hs : U' ⊆ U) (hm : U.card ≤ 2*U'.card) :
    R ≤ Z^3*(U'.image X).card := by
  have hp := r.pos
  have hz := r.zpos
  have hb : R*U'.card ≤ ((U'.image X).card:ℝ) * (P.card*Z) := by
    rw [← freq_sum (show ∀ x ∈ U', X x ∈ U'.image X from fun _ hx => mem_image_of_mem _ hx),
      mul_sum,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ h => a.fiber (image_mono _ hs h) (hs.trans a.sub) hp.le
  have hm' : (U.card:ℝ) ≤ 2*U'.card := by exact_mod_cast hm
  have ha : (P.card:ℝ) ≤ Z^2*U'.card := a.mass.trans (by
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hm'.trans (mul_le_mul_of_nonneg_right r.base
      (Nat.cast_nonneg _))) hz.le)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr r.card : (0:ℝ) < P.card)
  linarith only [mul_le_mul_of_nonneg_left ha hp.le,mul_le_mul_of_nonneg_left hb (sq_nonneg Z)]

variable [AddCommGroup ι] {A B T D : Finset ι} {M : ℝ}

theorem reps_bound {β : Type*} {E : Finset β} {f : β → ι} (h : ∀ x ∈ A, M ≤ freq E f x) :
    (A.card:ℝ)*M ≤ E.card := by
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum h).trans (freq_sum_le _ (u:=id) (Set.injOn_id _))

theorem popular_small (r : Range P H R Z) (hs : ((A.card:ℝ)) ≤ R*Z)
    (ht : (B.card:ℝ) ≤ R*Z) :
    ((popular A B (R/Z^23)).card:ℝ) ≤ R * Z^25 := by
  have hp := r.pos
  have hz := r.zpos
  have he := reps_bound (A:=popular A B (R/Z^23)) (E:=A ×ˢ B)
    (f:=fun p => p.1+p.2) (M:=R/Z^23) fun _ h => (mem_filter.mp h).2
  rw [card_product,Nat.cast_mul,← mul_div_assoc,div_le_iff₀ (by positivity)] at he
  have hv := mul_le_mul hs ht (Nat.cast_nonneg _) (by positivity)
  exact le_of_mul_le_mul_right
    (by linarith only [he,mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ Z^23)]) hp

def linked (X : ℂ → ι) (T : Finset ι) (x y : ℂ) := X x + X y ∈ T

structure Links (A B T : Finset ι) (M : ℝ) : Prop where
  pair : ∀ a ∈ A, ∀ b ∈ A, ∃ J : Finset ι, M ≤ J.card ∧
    ∀ y ∈ J, a+y ∈ T ∧ b+y ∈ T
  cross : ∀ b ∈ B, ∃ J ⊆ A, M ≤ J.card ∧ ∀ x ∈ J, x+b ∈ T

theorem obtain_links (r : Range P H R Z) (a : Side P U R Z X) (b : Side P V R Z X)
    (h : 16*(miss U V (linked X T)).card < U.card*V.card) :
    ∃ U' ⊆ U, ∃ V' ⊆ V, U.card ≤ 2*U'.card ∧ V.card ≤ 2*V'.card ∧
      Links (U'.image X) (V'.image X) T (R/Z^3) := by
  have hz := r.zpos
  obtain ⟨U',hu,V',hv,h₀,h₁,h₂,h₃⟩ := many_partners h
  refine ⟨_,hu,_,hv,h₀,h₁,⟨?_,?_⟩⟩
  · intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    obtain ⟨J,hJ,hs,he⟩ := h₂ x hx y hy
    refine ⟨J.image X,(div_le_iff₀' (by positivity)).mpr (b.many r hJ hs),?_⟩
    intro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    exact he _ hz
  · intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨J,hJ,hs,he⟩ := h₃ y hy
    refine ⟨J.image X,image_mono _ hJ,
      (div_le_iff₀' (by positivity)).mpr (a.many r (hJ.trans hu) hs),?_⟩
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    exact he _ hx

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

variable [AddCommGroup ι] {D E T : Finset ι} {M : ℝ}

theorem Links.differences (h : Links D E T M) :
    ((D-D).card:ℝ) * M ≤ (T.card:ℝ) * T.card := by
  rw [← Nat.cast_mul,← card_product]
  apply reps_bound (f:=fun p => p.1-p.2)
  intro i hi
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hi
  obtain ⟨J,hJ,he⟩ := h.pair _ ha _ hb
  apply hJ.trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun y => (a+y,b+y))
  · exact fun y hy => mem_filter.mpr ⟨mem_product.mpr (he _ hy),add_sub_add_right_eq_sub ..⟩
  · exact fun _ _ _ _ e => add_left_cancel (congrArg Prod.fst e)

theorem Links.sums (h : Links D E T M) :
    ((E+D).card:ℝ) * M ≤ (T.card:ℝ) * (D-D).card := by
  rw [← Nat.cast_mul,← card_product]
  apply reps_bound (f:=fun p => p.1+p.2)
  intro i hi
  obtain ⟨b,hb,a,ha,rfl⟩ := mem_add.mp hi
  obtain ⟨J,hJ,hJ',he⟩ := h.cross _ hb
  apply hJ'.trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun x => (x+b,a-x))
  · exact fun x hx => mem_filter.mpr
      ⟨mem_product.mpr ⟨he x hx,sub_mem_sub ha (hJ hx)⟩,show x+b+(a-x) = b+a by abel⟩
  · exact fun _ _ _ _ e => add_right_cancel (congrArg Prod.fst e)

theorem combine_loss {c d a b : ℝ} {i j : ℕ}
    (hr : 0 < R) (hz : 0 < Z) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hd : R ≤ Z^3*d) (ha : a ≤ R*Z^i) (hb' : b ≤ R*Z^j) (he : c*d ≤ a*b) :
    c ≤ R*Z^(i+j+3) := by
  have hh := he.trans (mul_le_mul ha hb' hb (by positivity))
  rw [pow_add,pow_add]
  exact le_of_mul_le_mul_right
    (by linarith only [mul_le_mul_of_nonneg_left hd hc,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ Z^3)]) hr

theorem Links.union_diff (h : Links D E T (R/Z^3))
    (hr : 0 < R) (hz : 2 ≤ Z) (ht : (T.card:ℝ) ≤ R*Z^25) (hd : R ≤ Z^3*D.card) :
    (((D ∪ E)-(D ∪ E)).card:ℝ) ≤ R*Z^279 := by
  have hp : 0 < Z := by linarith
  have hl : R ≤ Z^3*(R/Z^3) := (mul_div_cancel₀ R (by positivity : Z^3 ≠ 0)).symm.le
  have h₀ : ((D-D).card:ℝ) ≤ R*Z^53 :=
    combine_loss hr hp (Nat.cast_nonneg _) (Nat.cast_nonneg _) hl ht ht h.differences
  have h₁ : ((E+D).card:ℝ) ≤ R*Z^81 :=
    combine_loss hr hp (Nat.cast_nonneg _) (Nat.cast_nonneg _) hl ht h₀ h.sums
  have h₂ : ((E-D).card:ℝ) ≤ R*Z^137 := by
    apply combine_loss (i:=81) (j:=53) hr hp (Nat.cast_nonneg _) (Nat.cast_nonneg _) hd h₁ h₀
    exact_mod_cast ruzsa_triangle_inequality_sub_add_sub E D D
  have h₃ : (((D ∪ E)-D).card:ℝ) ≤ R*Z^138 := by
    rw [union_sub]
    apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add,pow_succ Z 137]
    have hx := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ Z)
      (show (53:ℕ) ≤ 137 by decide)) hr.le
    linarith only [h₀,h₂,hx,mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ R*Z^137)]
  apply combine_loss (i:=138) (j:=138) hr hp (Nat.cast_nonneg _) (Nat.cast_nonneg _) hd h₃ h₃
  exact_mod_cast ruzsa_triangle_inequality_sub_sub_sub (D ∪ E) D (D ∪ E)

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

variable {I : Finset α} {F : α → Finset Segment} {K Q d : ℝ} [AddCommGroup ι]
    {X : ℂ → ι} {U₀ V₀ : Finset ℂ} {T : Finset ι}

def compatible (P : Finset ℂ) (H : ℝ) (D : Finset Segment) (X : ℂ → ι)
    (I : Finset α) (F : α → Finset Segment) :=
  ∀ i ∈ I, ∀ A : Finset Comparison, Both P H A → (∀ z ∈ A, z.1 ∈ D) →
    (∀ z ∈ A, z.2 ∈ F i) → ∃ Y : ℂ → ι, Nonempty (Affine A X Y)

theorem compatible.aligned (h : compatible P H D X I F) : AlignedOn P H D X I F := by
  intro i hi A a hs ht
  obtain ⟨Y,⟨b⟩⟩ := h i hi A a hs ht
  exact ⟨Y,b.link a.direct.all⟩

theorem Tests.popular (r : Regular P C H) (h : Range P H R Z)
    (test : Tests P H K (Q^2) d (U ×ˢ V) I F)
    (hb : compatible P H (U ×ˢ V) X I F)
    (hk : R*Z ≤ K) (hq : 8 ≤ Q) (hc : 352*Z⁻¹*scale P C ≤ d)
    (u : U₀ ⊆ U) (v : V₀ ⊆ V)
    (hu : (U.card:ℝ) ≤ 2*U₀.card) (hv : (V.card:ℝ) ≤ 2*V₀.card)
    (a : Side P U₀ R Z X) (b : Side P V₀ R Z X) :
    16*(miss U₀ V₀ (linked X (Local.popular (U₀.image X) (V₀.image X) (R/Z^23)))).card <
      U₀.card*V₀.card := by
  let T := Local.popular (U₀.image X) (V₀.image X) (R/Z^23)
  let E := miss U₀ V₀ (linked X T)
  have hs : E ⊆ U ×ˢ V := (filter_subset ..).trans (product_subset_product u v)
  have ht : Tiled E K := by
    convert (Tiled.by_first (U:=U₀) (V:=V₀) X
      (fun i y => ¬ (i + X y ∈ T))).mono ((a.support h).trans hk) using 1
    ext t
    simp only [E,miss,mem_filter,linked]
    refine @mem_filter _ (fun t : Segment => X t.1 + X t.2 ∉ T) ?_ (U₀ ×ˢ V₀) t
  by_contra! hn
  have he : (U₀.card:ℝ)*V₀.card ≤ 16*E.card := by exact_mod_cast hn
  have ha : ((U ×ˢ V).card:ℝ) ≤ Q^2*E.card := by
    rw [card_product,Nat.cast_mul]
    have hh := mul_le_mul hu hv (Nat.cast_nonneg _) (by positivity)
    linarith only [hh,he,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hq 2) (Nat.cast_nonneg (α:=ℝ) E.card)]
  obtain ⟨i,hi,A,ha,hl,hr,hd⟩ := test _ hs ht ha
  obtain ⟨Y,⟨c⟩⟩ := hb i hi A ha (fun _ hz => hs (hl _ hz)) hr
  have hz := h.zpos
  have hR := h.pos
  have hv (z) (hz : z ∈ A) := mem_product.mp (mem_filter.mp (hl z hz)).1
  apply hd.not_ge
  apply le_trans _ hc
  exact h.rare_cost r ha (c.link ha.direct.all)
    (fun _ hx => a.bal _ (hv _ hx).1) (fun _ hx => b.bal _ (hv _ hx).2) c.assigned
    (rare_of_avoids (fun _ hx => mem_image_of_mem _ (hv _ hx).1)
      (fun _ hx => mem_image_of_mem _ (hv _ hx).2)
      (fun _ hx => (mem_filter.mp (hl _ hx)).2) (by positivity))

structure Patch (P U V : Finset ℂ) (R Z : ℝ) (X : ℂ → ι) (T : Finset ι) : Prop where
  sub : U ∪ V ⊆ P
  used : (U ∪ V).image X ⊆ T
  lower : R ≤ Z^3*T.card
  upper : (T.card:ℝ) ≤ R*Z^2
  diff : ((T-T).card:ℝ) ≤ R*Z^279
  heavy : ∀ i ∈ T, balanced R Z P.card (freq P X i)

theorem Tests.patch (r : Regular P C H) (h : Range P H R Z)
    (test : Tests P H K (Q^2) d (U ×ˢ V) I F)
    (hb : compatible P H (U ×ˢ V) X I F)
    (hk : R*Z ≤ K) (hq : 8 ≤ Q) (hc : 352*Z⁻¹*scale P C ≤ d)
    (u : U₀ ⊆ U) (v : V₀ ⊆ V)
    (hu : (U.card:ℝ) ≤ 2*U₀.card) (hv : (V.card:ℝ) ≤ 2*V₀.card)
    (a : Side P U₀ R Z X) (b : Side P V₀ R Z X) :
    ∃ U' ⊆ U₀, ∃ V' ⊆ V₀, U₀.card ≤ 2*U'.card ∧ V₀.card ≤ 2*V'.card ∧
      Patch P U' V' R Z X ((U' ∪ V').image X) := by
  obtain ⟨D,hD,E,hE,hl,hr,hL⟩ := obtain_links h a b (test.popular r h hb hk hq hc u v hu hv a b)
  have h₀ := a.many h hD hl
  have hp := h.pos
  have hz := h.zpos
  refine ⟨D,hD,E,hE,hl,hr,union_subset (hD.trans a.sub) (hE.trans b.sub),Subset.rfl,?_,?_,?_,?_⟩
  · apply h₀.trans
    gcongr
    exact subset_union_left
  · rw [image_union]
    have h₁ := (Nat.cast_le.mpr (card_le_card (image_mono X hD))).trans (a.support h)
    have h₂ := (Nat.cast_le.mpr (card_le_card (image_mono X hE))).trans (b.support h)
    apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h.base (by positivity : 0 ≤ R*Z)]
  · rw [image_union]
    exact hL.union_diff hp h.base (popular_small h (a.support h) (b.support h)) h₀
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_union.mp hx).elim (fun he => a.bal x (hD he)) (fun he => b.bal x (hE he))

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

variable {X : ℂ → ι} {Y : ℂ → κ} {k : Segment → α}

def capAt (U V : Finset ℂ) (X : ℂ → ι) (k : Segment → α) (B : ℝ) :=
  ∀ x ∈ U, ∀ y ∈ V, freq U (fun a => (X a,k (a,y))) (X x,k (x,y)) ≤ B

theorem capAt.of_child {γ : Type*} [DecidableEq γ] {child : ℂ → γ}
    (hd : ∀ x ∈ U, freq U child (child x) ≤ B)
    (hf : ∀ x ∈ U, ∀ z ∈ U, ∀ y ∈ V, X x = X z → k (x,y) = k (z,y) → child x = child z) :
    capAt U V X k B := by
  intro x hx y hy
  apply le_trans _ (hd x hx)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨hz',he⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz',hf _ hz' _ hx _ hy (congrArg Prod.fst he) (congrArg Prod.snd he)⟩

theorem capAt.small (h : capAt U V X k B) (hd : 0 ≤ B) (Y : ℂ → κ) (i : (ι × κ) × α) :
    freq (U ×ˢ V) (joint X Y k) i ≤ B * freq V Y i.1.2 := by
  have hpos := freq_nonneg U X i.1.1
  rw [mul_comm]
  apply Spatial.count_by (f:=Prod.snd) (I:=V.filter fun y => Y y = i.1.2)
    _ le_rfl (by positivity)
  · intro T ht e
    rcases T.eq_empty_or_nonempty with rfl|⟨p,hp⟩
    · simp only [card_empty,Nat.cast_zero]
      positivity
    obtain ⟨hm,hp'⟩ := mem_filter.mp (ht hp)
    subst i
    apply le_trans _ (h _ (mem_product.mp hm).1 _ (mem_product.mp hm).2)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · intro q hq
      obtain ⟨ha,hb⟩ := mem_filter.mp (ht hq)
      have hy := e q hq p hp
      refine mem_filter.mpr ⟨(mem_product.mp ha).1,Prod.ext (congrArg (fun u => u.1.1) hb) ?_⟩
      dsimp only
      rw [show (q.1,p.2) = q from Prod.ext rfl hy.symm]
      exact congrArg Prod.snd hb
    · intro x hx y hy he
      exact Prod.ext he (e x hx y hy)
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    subst i
    exact mem_filter.mpr ⟨(mem_product.mp ha).2,rfl⟩


theorem Route.light (b : Route G U V X Y k) (hg : g ∈ G)
    (hv : V ⊆ P) (d : capAt U V X k B)
    (hd : 0 ≤ δ) (hb : 0 ≤ B) (hc : ((U.image X).card:ℝ)*B ≤ δ^2*P.card) :
    let f := joint X Y k
    ∑ i ∈ used U V f g, √(freq (U ×ˢ V) f i) ≤ δ*P.card := by
  let I := used U V (joint X Y k) g
  have ht : ∑ _ ∈ I, B ≤ δ^2*P.card := by
    rw [sum_const,nsmul_eq_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (b.rows hg)) hb) hc
  have hs := sqrt_sum_le (T:=I) (x:=fun _ => B)
    (y:=fun i => freq V Y i.1.2) (fun _ => hb) (fun _ => freq_nonneg ..)
    ht ((freq_sum_le I (b.injections hg).2).trans (Nat.cast_le.mpr (card_le_card hv)))
  rw [Real.sqrt_mul (sq_nonneg δ),Real.sqrt_sq hd,mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)] at hs
  exact le_trans (sum_le_sum fun _ _ => Real.sqrt_le_sqrt (d.small hb Y _)) hs

theorem Route.absolute (r : Regular P C H) (hG : ∀ g ∈ G, Middle P H g)
    (hu : U ⊆ P) (hv : V ⊆ P) (b : Route G U V X Y k) (d : capAt U V X k B)
    (hb : 0 ≤ B) (hc : ((U.image X).card:ℝ)*B ≤ δ^2*P.card)
    (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1)
    (hl : 2*((U.image X).card:ℝ) ≤ δ*H) :
    ∑ g ∈ G, pop (U ×ˢ V) g ^2 ≤ 128*δ*scale P C := by
  let f := joint X Y k
  have hi (g) (_ : g ∈ G) : used U V f g ⊆ (U ×ˢ V).image f :=
    image_mono _ (filter_subset ..)
  have he (g) : pop (part (U ×ˢ V) f (used U V f g)) g = pop (U ×ˢ V) g := by
    unfold pop
    congr 2
    ext p
    simp only [mem_matchesOf, part, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,mem_image_of_mem f (mem_matchesOf.mpr h)⟩,h.2⟩⟩
  simp_rw [← he]
  rw [show 128*δ = 64*(2*δ) by ring]
  apply part_cost r.sparse r.pos r.nonempty r.size hG (product_subset_product hu hv)
    _ _ hi _ (by positivity) hd'
  intro g hg
  exact weights_add r (b.light hg hv d hd hb hc)
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (b.rows hg)) (by norm_num : (0:ℝ) ≤ 2)).trans hl)

theorem Route.endpoint {f : Comparison → Segment}
    (r : Regular P C H) (a : Good P H A)
    (hu : U ⊆ P) (hv : V ⊆ P) (hf : ∀ z ∈ A, f z ∈ U ×ˢ V)
    (b : Route (A.image ofPair) U V X Y k) (d : capAt U V X k B)
    (hb : 0 ≤ B) (hc : ((U.image X).card:ℝ)*B ≤ δ^2*P.card)
    (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1)
    (hl : 2*((U.image X).card:ℝ) ≤ δ*H) :
    EndCost P C A f δ :=
  ⟨_,hf, b.absolute r a.mid_image hu hv d hb hc hd hd' hl⟩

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

variable [AddCommGroup ι] {X Y : ℂ → ι} {φ : Motion → ι ≃+ ι}
    [AddCommGroup κ] [AddCommGroup α] {pr : ι →+ κ} {q : ι →+ α}

def transports (G : Finset Motion) (U V : Finset ℂ) (X Y : ℂ → ι) (φ : Motion → ι ≃+ ι) :=
  ∀ g ∈ G, ∀ x ∈ U, g.act x ∈ V → ∀ y ∈ U, g.act y ∈ V →
    Y (g.act x) - Y (g.act y) = φ g (X x-X y)

def keeps (s : ι ≃+ ι) (pr : ι →+ κ) :=
  ∀ x, pr (s x) = 0 ↔ pr x = 0

def agrees (pr : ι →+ κ) (q : ι →+ α) (s t : ι ≃+ ι) :=
  ∀ x, pr x = 0 → q (s x) = q (t x)

def digit (X Y : ℂ → ι) (q : ι →+ α) (s : ι ≃+ ι) (p : Segment) :=
  q (Y p.2) - q (s (X p.1))

theorem transports.route (h : transports G U V X Y φ) (s : ι ≃+ ι)
    (hk : ∀ g ∈ G, keeps (φ g) pr) (hd : ∀ g ∈ G, agrees pr q (φ g) s) :
    Route G U V (pr ∘ X) (pr ∘ Y) (digit X Y q s) := by
  constructor
  · intro g hg x hx hx' y hy hy'
    simp only [Function.comp_apply]
    rw [← sub_eq_zero (a:=pr (Y _)),← map_sub, h _ hg _ hx hx' _ hy hy',hk _ hg,map_sub,sub_eq_zero]
  · intro g hg x hx hx' y hy hy' he
    have ht := hd _ hg (X x-X y) (by rw [map_sub,sub_eq_zero]; exact he)
    rw [← h _ hg _ hx hx' _ hy hy',map_sub,map_sub s,map_sub] at ht
    unfold digit
    dsimp only
    linear_combination (norm:=abel) ht

theorem capAt.digit_cap {s : ι ≃+ ι} (hs : keeps s q)
    (hd : ∀ x ∈ U, freq U (q ∘ X) (q (X x)) ≤ B) :
    capAt U V (pr ∘ X) (digit X Y q s) B := by
  apply capAt.of_child (child:=q ∘ X) hd
  intro x hx z hz y hy _ he
  unfold digit at he
  dsimp only at he ⊢
  rw [sub_right_inj,← sub_eq_zero,← map_sub,← map_sub,hs] at he
  exact sub_eq_zero.mp ((map_sub q _ _).symm.trans he)

structure TestWindow (P U : Finset ℂ) (H δ : ℝ) (X : ℂ → ι) (pr : ι →+ κ)
    (q : ι →+ α) : Prop where
  small : 2*((U.image (pr ∘ X)).card:ℝ) ≤ δ*H
  thin : ∀ x ∈ U, ((U.image (pr ∘ X)).card:ℝ)*freq U (q ∘ X) (q (X x)) ≤ δ^2*P.card

theorem TestWindow.cost {f : Comparison → Segment}
    (r : Regular P C H) (a : Good P H A)
    (hu : U ⊆ P) (hv : V ⊆ P) (hf : ∀ z ∈ A, f z ∈ U ×ˢ V)
    (h : transports (A.image ofPair) U V X Y φ)
    {s : ι ≃+ ι} (hs : keeps s q)
    (hk : ∀ g ∈ A.image ofPair, keeps (φ g) pr)
    (ha : ∀ g ∈ A.image ofPair, agrees pr q (φ g) s)
    (w : TestWindow P U H δ X pr q) (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1) :
    EndCost P C A f δ := by
  rcases U.eq_empty_or_nonempty with hu'|hu'
  · have he : A = ∅ := eq_empty_of_forall_notMem fun z hz => by
      have hh := hf z hz
      simp [hu'] at hh
    refine ⟨∅,by simp [he],?_⟩
    have := scale_nn P r.pos
    simp only [he,image_empty,sum_empty]; positivity
  obtain ⟨x,hx,he⟩ := U.exists_max_image (fun x => freq U (q ∘ X) (q (X x))) hu'
  exact (h.route s hk ha).endpoint r a hu hv hf (capAt.digit_cap hs he)
    (freq_nonneg ..) (w.thin _ hx) hd hd' w.small

end Erdos89.Local

end
