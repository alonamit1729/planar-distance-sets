module

public import Erdos89.MixedMotions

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

variable [AddCommGroup ι] [AddCommGroup κ] {T : Finset ι} {M K : ℝ} {X : ℂ → ι}
    {φ : ι ≃+ ι}

def ties (T : Finset ι) (f : ι → κ) := (T ×ˢ T).filter fun p => f p.1 = f p.2

theorem Cloud.ties (c : Cloud P U X T K M) (p : ι →+ κ) :
    ((Local.ties T p).card:ℝ)*(T.image p).card ≤ M*(T.card:ℝ)^2 := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr (c.nonempty.image p))
  have hm : 0 < M := by linarith [c.large]
  rw [mul_comm M,sq,mul_assoc,← le_div_iff₀ hp,mul_div_assoc]
  apply Spatial.count_by (f:=Prod.fst) (I:=T) _ le_rfl (by positivity)
  · intro E he hh
    rw [le_div_iff₀ hp,mul_comm (E.card:ℝ),mul_comm (T.card:ℝ)]
    apply le_trans _ c.diff
    have h₀ : E.image Prod.snd ⊆ T :=
      image_subset_iff.mpr fun _ hx => (mem_product.mp (mem_filter.mp (he hx)).1).2
    have h₁ : Set.InjOn Prod.snd (E:Set (ι × ι)) :=
      fun _ hx _ hy e => Prod.ext (hh _ hx _ hy) e
    have h₂ : ∀ a ∈ E.image Prod.snd, ∀ b ∈ E.image Prod.snd, p a = p b := by
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      rw [← (mem_filter.mp (he hx)).2,← (mem_filter.mp (he hy)).2,hh _ hx _ hy]
    rw [← card_image_of_injOn h₁,← Nat.cast_mul]
    exact Nat.cast_le.mpr ((Additive.diff_fiber p h₂).trans
      (card_le_card (sub_subset_sub Subset.rfl h₀)))
  · exact fun _ hx => (mem_product.mp (mem_filter.mp hx).1).1

theorem Cloud.project (c : Cloud P U X T K M) (h : Mixed T M φ)
    (p : ι →+ κ) :
    (((T-T.image φ).image p).card:ℝ) ≤ M^40*(T.image p).card := by
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr c.nonempty)
  have hm : 0 < M := by linarith [c.large]
  obtain ⟨J,hj,h₀,h₁⟩ := Additive.pool p (c.nonempty.image p)
    (D:=T) (fun _ hx => mem_image_of_mem _ hx)
  have h₂ := Additive.diff_fiber (A:=T-T.image φ) p h₁
  obtain ⟨x,hx⟩ := c.nonempty
  have hh : ((T-T.image φ)-J).card ≤ (T + spanTwo T φ - T).card := by
    apply card_le_card_of_injOn (fun z => z + φ x)
    · intro z hz
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
      obtain ⟨u,hu,s,hs,rfl⟩ := mem_sub.mp ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
      have he : 0 ∈ block T := mem_sub.mpr ⟨_,add_mem_add hx hx,_,add_mem_add hx hx,sub_self _⟩
      have hf : x-v ∈ block T := mem_sub.mpr ⟨_,add_mem_add hx hx,_,add_mem_add hv hx,
        add_sub_add_right_eq_sub ..⟩
      exact mem_sub.mpr ⟨_,add_mem_add hu (add_mem_add he (mem_image_of_mem φ hf)),
        b,hj hb,by rw [map_sub]; abel⟩
    · exact fun _ _ _ _ e => add_right_cancel e
  have h₃ : (((T-T.image φ).image p).card:ℝ)*J.card ≤ M^40*T.card := by
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr (h₂.trans hh)).trans (c.growth h)
  have h₄ : (T.card:ℝ) ≤ J.card*(T.image p).card := by exact_mod_cast h₀
  apply le_of_mul_le_mul_right _ ht
  linarith only [mul_le_mul_of_nonneg_right h₄
    (Nat.cast_nonneg (α:=ℝ) ((T-T.image φ).image p).card),
    mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) (T.image p).card)]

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

variable [AddCommGroup ι] [AddCommGroup κ] {T : Finset ι} {M : ℝ}
    {S : Finset α} {φ : α → ι ≃+ ι}

def tuples (S : Finset α) (T : Finset ι) (p : ι →+ κ) (φ : α → ι ≃+ ι) :=
  (S ×ˢ (T ×ˢ T) ×ˢ T ×ˢ T).filter fun x =>
    p (x.2.1.1-φ x.1 x.2.2.1) = p (x.2.1.2-φ x.1 x.2.2.2)

theorem tuples_min (p : ι →+ κ) (hm : 0 ≤ M)
    (h : ∀ s ∈ S, (((T-T.image (φ s)).image p).card:ℝ) ≤ M) :
    (S.card:ℝ)*T.card^4 ≤ M*(tuples S T p φ).card := by
  rw [card_eq_sum_card_fiberwise (s:=tuples S T p φ) (f:=Prod.fst) (t:=S)
    (fun _ hx => (mem_product.mp (mem_filter.mp hx).1).1),Nat.cast_sum,
    mul_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro s hs
  let f := fun x : ι × ι => p (x.1 - φ s x.2)
  have hc := comparisons_cs (S:=T ×ˢ T) (f:=f) (B:=(T-T.image (φ s)).image p)
    (fun x hx => mem_image_of_mem p (sub_mem_sub (mem_product.mp hx).1
      (mem_image_of_mem _ (mem_product.mp hx).2)))
  rw [card_product,← sq,← pow_mul,show (2:ℕ)*2=4 by decide] at hc
  apply le_trans (b:=(((T-T.image (φ s)).image p).card:ℝ) * (comparisons (T ×ˢ T) f).card)
    (by exact_mod_cast hc)
  apply mul_le_mul (h _ hs) _ (Nat.cast_nonneg _) hm
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z => (s,(z.1.1,z.2.1),(z.1.2,z.2.2)))
  · intro z hz
    obtain ⟨h₀,h₁,h₂⟩ := mem_comparisons.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp h₀
    obtain ⟨hc,hd⟩ := mem_product.mp h₁
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hs,mem_product.mpr
      ⟨mem_product.mpr ⟨ha,hc⟩,mem_product.mpr ⟨hb,hd⟩⟩⟩,h₂⟩,rfl⟩
  · intro x _ y _ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (Prod.ext e.2.1.1 e.2.2.1) (Prod.ext e.2.1.2 e.2.2.2)

theorem tuples_max {D : Finset (α × (ι × ι) × ι × ι)} (p : ι →+ κ)
    (h₁ : ∀ x ∈ D, x.2.1 ∈ ties T p ∧ x.2.2 ∈ ties T p)
    (hm : 0 ≤ M)
    (he : ∀ F ⊆ D, (∀ x ∈ F, ∀ y ∈ F, x.2 = y.2) → (F.card:ℝ) ≤ M) :
    (D.card:ℝ) ≤ ((ties T p).card:ℝ)^2 * M := by
  apply Spatial.count_by (I:=ties T p ×ˢ ties T p) (f:=Prod.snd)
    (fun _ hx => mem_product.mpr (h₁ _ hx)) _ hm he
  rw [card_product,Nat.cast_mul,sq]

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

variable {r q t a b z d N M : ℝ}

theorem collision_arith
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hq : 0 < q) (hz : 0 < z)
    (hm : 0 ≤ M) (hd : 0 ≤ d)
    (h₁ : s*t^4 ≤ M*r*a)
    (h₂ : a ≤ b*M)
    (h₃ : b ≤ d^2 * (M*s/q))
    (h₄ : d*z ≤ M*t^2) :
    z^2*q ≤ M^5*r := by
  have hx : s*t^4 ≤ M*r*(d^2*(M*s/q)*M) :=
    h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans
      (mul_le_mul_of_nonneg_right h₃ hm)) (by positivity))
  rw [← mul_div_assoc,div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ hq] at hx
  have hy := pow_le_pow_left₀ (by positivity) h₄ 2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < s*t^4)
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg z),
    mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ M^3*r*s)]

theorem ratio_arith (hm : 1 ≤ M) (hq : 0 < q)
    (hz : 1 ≤ z) (h₁ : z^2*q ≤ M^5*r) (h₂ : r ≤ q*z)
    (h₃ : a ≤ M*z^8) : q*a ≤ M^46*r := by
  have hp : 0 < z := by linarith
  have hb : 0 < M := by linarith
  have h₄ : z ≤ M^5 :=
    le_of_mul_le_mul_left (by linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ M^5)]) (mul_pos hp hq)
  have h₅ : a ≤ M^41 := h₃.trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h₄ 8) hb.le).trans_eq (by ring))
  have h₆ : q ≤ M^5*r := le_trans (le_mul_of_one_le_left hq.le (one_le_pow₀ hz)) h₁
  exact (mul_le_mul_of_nonneg_left h₅ hq.le).trans
    ((mul_le_mul_of_nonneg_right h₆ (by positivity : 0 ≤ M^41)).trans_eq (by ring))

variable {β : Type*} [DecidableEq β] {L : Finset β}
    {value size : Finset β → ℝ}

theorem ratio_max (hm : 1 ≤ M) (h₀ : ∀ I ⊆ L, 0 < value I)
    (h₁ : ∀ I ⊆ L, 1 ≤ size I)
    (h₂ : ∀ J ⊆ L, ∀ I ⊆ J, value (J \ I)*value I = value J)
    (h₃ : ∀ I ⊆ L, value I ≤ M*(size I)^8)
    (h₄ : ∀ J ⊆ L, ∃ I ⊆ J, (size I)^2*value (J \ I) ≤ M^5*size J) :
    value L ≤ M^46*size L := by
  obtain ⟨J,hJ,he⟩ := L.powerset.exists_max_image (fun I => value I / size I) (powerset_nonempty _)
  have hj := mem_powerset.mp hJ
  obtain ⟨I,hi,hh⟩ := h₄ _ hj
  have hs (D) (hd : D ⊆ L) : 0 < size D := zero_lt_one.trans_le (h₁ D hd)
  have ht := he I (mem_powerset.mpr (hi.trans hj))
  rw [div_le_div_iff₀ (hs _ (hi.trans hj)) (hs _ hj),← h₂ _ hj _ hi] at ht
  have hu := le_of_mul_le_mul_left
    (by linarith only [ht] : value I * size J ≤ value I * (value (J \ I)*size I))
    (h₀ _ (hi.trans hj))
  apply (div_le_iff₀ (hs _ Subset.rfl)).mp
  apply (he L (mem_powerset.mpr Subset.rfl)).trans
  rw [div_le_iff₀ (hs _ hj),← h₂ _ hj _ hi]
  exact ratio_arith hm (h₀ _ (sdiff_subset.trans hj)) (h₁ _ (hi.trans hj))
    hh hu (h₃ _ (hi.trans hj))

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

variable [AddCommGroup ι] [AddCommGroup κ] {T : Finset ι} {M : ℝ}
    {S : Finset α} {φ : α → ι ≃+ ι}
    {β : Type*} [DecidableEq β] {L : Finset β} {p : Finset β → ι →+ κ}
    {same : Finset β → α → α → Prop} {value : Finset β → ℝ}

/-- Conditioning a collision on the set of entries at which
the second pair of arguments coincide. -/
structure SplitCollision (S : Finset α) (T : Finset ι)
    (φ : α → ι ≃+ ι) (p : Finset β → ι →+ κ)
    (same : Finset β → α → α → Prop) (J : Finset β) where
  color : (ι × ι) → Finset β
  sub : ∀ w, color w ⊆ J
  ties : ∀ z ∈ tuples S T (p J) φ, z.2.1 ∈ Local.ties T (p (color z.2.2)) ∧
    z.2.2 ∈ Local.ties T (p (color z.2.2))
  code : ∀ z ∈ tuples S T (p J) φ, ∀ w ∈ tuples S T (p J) φ,
    z.2 = w.2 → same (J \ color z.2.2) z.1 w.1

structure CollisionLaw (S : Finset α) (T : Finset ι) (M : ℝ) (L : Finset β)
    (φ : α → ι ≃+ ι) (p : Finset β → ι →+ κ)
    (same : Finset β → α → α → Prop) (value : Finset β → ℝ) : Prop where
  pos : 1 ≤ M
  cost : ((2:ℝ)^L.card) ≤ M
  src : S.Nonempty
  tgt : T.Nonempty
  weight : ∀ I ⊆ L, 0 < value I
  mult : ∀ J ⊆ L, ∀ I ⊆ J, value (J \ I)*value I = value J
  freq : ∀ I ⊆ L, ((ties T (p I)).card:ℝ)*(T.image (p I)).card ≤ M*T.card^2
  mix : ∀ I ⊆ L, ∀ s ∈ S,
    (((T-T.image (φ s)).image (p I)).card:ℝ) ≤ M*(T.image (p I)).card
  atom : ∀ I ⊆ L, ∀ F ⊆ S, (∀ x ∈ F, ∀ y ∈ F, same I x y) →
    (F.card:ℝ)*value I ≤ M*S.card
  split : ∀ I ⊆ L, Nonempty (SplitCollision S T φ p same I)

theorem CollisionLaw.part (c : CollisionLaw S T M L φ p same value)
    (J) (hj : J ⊆ L) :
    ∃ I ⊆ J, ((T.image (p I)).card:ℝ)^2*value (J \ I) ≤ M^5*(T.image (p J)).card := by
  obtain ⟨sp⟩ := c.split J hj
  let D := tuples S T (p J) φ
  obtain ⟨W,hw,hc,he⟩ := Additive.pool (fun z => sp.color z.2.2) (powerset_nonempty J)
    (D:=D) (fun _ _ => mem_powerset.mpr (sp.sub _))
  have hm : 0 < M := zero_lt_one.trans_le c.pos
  have h₀ := tuples_min (p J) (by positivity) (c.mix J hj)
  have h₁ : (D.card:ℝ) ≤ W.card * M := by
    apply (Nat.cast_le.mpr hc).trans
    rw [Nat.cast_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (card_le_card hj)).trans c.cost
  have hs := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr c.src)
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr c.tgt)
  have hp := (by positivity : 0 < (S.card:ℝ)*T.card^4).trans_le h₀
  have hd : (0:ℝ) < D.card := pos_of_mul_pos_right hp (by positivity)
  have hh := pos_of_mul_pos_left (hd.trans_le h₁) hm.le
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.cast_pos.mp hh)
  let I := sp.color z.2.2
  have hi : I ⊆ J := sp.sub _
  have hi' := hi.trans hj
  have hj' : J \ I ⊆ L := sdiff_subset.trans hj
  have hq := c.weight _ hj'
  have h₂ : (W.card:ℝ) ≤ ((ties T (p I)).card:ℝ)^2*(M*S.card/value (J \ I)) := by
    apply tuples_max _ _ (by positivity)
    · intro F hf hg
      rw [le_div_iff₀ hq]
      have hu : F.image Prod.fst ⊆ S := image_subset_iff.mpr fun _ hx =>
        (mem_product.mp (mem_filter.mp (hw (hf hx))).1).1
      have hin : Set.InjOn Prod.fst (F : Set (α × (ι × ι) × ι × ι)) :=
        fun _ hx _ hy h => Prod.ext h (hg _ hx _ hy)
      rw [← card_image_of_injOn hin]
      apply c.atom _ hj' _ hu
      intro s hs t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      have h' := sp.code _ (hw (hf hx)) _ (hw (hf hy)) (hg _ hx _ hy)
      rw [he _ (hf hx) _ hz] at h'
      exact h'
    · intro x hx
      have h' := sp.ties _ (hw hx)
      rw [he _ hx _ hz] at h'
      exact h'
  exact ⟨I,hi,collision_arith hs ht
    (Nat.cast_pos.mpr (card_pos.mpr (c.tgt.image _))) hq
    (Nat.cast_pos.mpr (card_pos.mpr (c.tgt.image _))) hm.le (Nat.cast_nonneg _)
    h₀ h₁ h₂ (c.freq I hi')⟩

theorem CollisionLaw.bound (c : CollisionLaw S T M L φ p same value)
    (h : ∀ I ⊆ L, value I ≤ M*((T.image (p I)).card:ℝ)^8) :
    value L ≤ M^46*(T.image (p L)).card :=
  ratio_max (size:=fun I => (T.image (p I)).card) c.pos c.weight
    (fun _ _ => by exact_mod_cast card_pos.mpr (c.tgt.image _)) c.mult h c.part

end Erdos89.Local

end
