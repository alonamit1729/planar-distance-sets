module

public import Erdos89.BurstCount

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

open Additive

structure Reserves (K Z B M : ℝ) (k m : ℕ) : Prop extends Room K Z B where
  extra : Z^5000 ≤ M
  head : M ≤ exp k
  start : 0 < k
  span : 3*k ≤ m
  spanLarge : M^50 ≤ (2:ℝ)^m
  spanSmall : (2:ℝ)^m ≤ B
  slack : exp (binaryLoss m + k) ≤ B

variable {k m : ℕ} {M N : ℝ}
    {X : ℂ → ι} [AddCommGroup ι] {T E : Finset ι} {U' V' : Finset ℂ}

theorem Reserves.zle (h : Reserves K Z B M k m) {i : ℕ} (hi : i ≤ 5000) : Z^i ≤ M :=
  (pow_le_pow_right₀ (by linarith [h.base] : 1 ≤ Z) hi).trans h.extra

theorem Reserves.medium (h : Reserves K Z B M k m) : Z ≤ M := by
  simpa using h.zle (i:=1) (by decide)

theorem Reserves.huge (h : Reserves K Z B M k m) : 1024 ≤ M := h.base.trans h.medium

theorem Reserves.mpos (h : Reserves K Z B M k m) : 0 < M := h.zpos.trans_le h.medium

theorem Reserves.admits (h : Reserves K Z B M k m) {i : ℕ} (hi : i ≤ 50) : M^i ≤ B :=
  (pow_le_pow_right₀ (by linarith [h.huge] : 1 ≤ M) hi).trans (h.spanLarge.trans h.spanSmall)

theorem Reserves.cutoff (a : Bed P U V I F C H K Q Z)
    (h : Reserves K Z B M k m) (hn : N ≤ B) : 2*K*N ≤ H := by
  have ht := h.kpos
  have hp := h.bpos
  have hh : 2*B ≤ K := by
    apply le_trans _ (h.out (show 2 ≤ 512 by decide))
    nlinarith [h.ble]
  linarith only [a.room,mul_le_mul_of_nonneg_right hn ht.le,mul_le_mul_of_nonneg_left hh ht.le]

theorem Reserves.pos (h : Reserves K Z B M k m) : 1 ≤ m := by
  have := h.span
  have := h.start
  omega

structure Chosen (P U V U' V' : Finset ℂ) (K Z M B H : ℝ) (k m : ℕ)
    (X : ℂ → ι) (T E : Finset ι) (R : ℝ) : Prop where
  sub₁ : U' ⊆ U
  sub₂ : V' ⊆ V
  large₁ : U.card ≤ 4*U'.card
  large₂ : V.card ≤ 4*V'.card
  whole : T = (U' ∪ V').image X
  bound : Range P H R (Z^16)
  patch : Patch P U' V' R (Z^16) X T
  scale : Reserves K Z B M k m
  cloud : Cloud P (U' ∪ V') X T K M
  small : Small T k
  subset : E ⊆ T
  loss : (T.card:ℝ) ≤ exp (binaryLoss m)*E.card
  long : steps T (halo T) E (tolerance m) m

theorem Bed.choose_labels (a : Bed P U V I F C H K Q Z)
    (h : Reserves K Z B M k m)
    (hb : compatible P H (U ×ˢ V) X I F)
    (h₀ : ∃ D ⊆ U, 4*(U \ D).card ≤ U.card ∧ ((D.image X).card:ℝ) ≤ N)
    (hn : 0 ≤ N) (hs : B*N ≤ K) :
    ∃ U' V' T E R, Chosen P U V U' V' K Z M B H k m X T E R := by
  obtain ⟨U',hu,V',hv,R,hl,hr,he,hR,hP⟩ := a.patch h.toRoom hb h₀ hn hs
  let T := (U' ∪ V').image X
  have c := hP.cloud h.toRoom hR hn hs he
  have hd : Cloud P (U' ∪ V') X T K M := ⟨c.large.trans h.extra,c.nonempty,c.size,c.sub,c.cover,
    c.diff.trans (mul_le_mul_of_nonneg_right h.extra (Nat.cast_nonneg _)),
    fun _ hi => (c.cap _ hi).trans (mul_le_mul_of_nonneg_right h.extra (Nat.cast_nonneg _))⟩
  have hh := hd.small h.start h.head
  obtain ⟨E,hE,hc,hs'⟩ := hh.local_steps h.span
  exact ⟨U',V',T,E,R,hu,hv,hl,hr,rfl,hR,hP,h,hd,hh,hE,hc,hs'⟩

theorem Chosen.visible (c : Chosen P U V U' V' K Z M B H k m X T E R)
    (a : Bed P U V I F C H K Q Z) [AddCommGroup κ] (p : ι →+ κ)
    (hp : Most U Q 2 (depthRange P B (p ∘ X))) :
    ∃ d ∈ E-E, p d ≠ 0 := by
  have h := c.scale
  have hw := joint_wide a h.toRoom hp c.sub₁ c.large₁
  rw [← image_image] at hw
  have ht : U'.image X ⊆ T := by rw [c.whole]; exact image_mono X subset_union_left
  apply c.small.visible p c.subset c.loss
  exact (h.slack.trans_lt (lt_self_pow₀ (by linarith [h.ble] : 1 < B)
    (show 1 < (125:ℕ) by decide))).trans_le
      (hw.trans (Nat.cast_le.mpr (card_le_card (image_mono _ ht))))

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

variable [AddCommGroup ι] {p : ι →+ ι} {φ : ι ≃+ ι} {d : ι} {T E : Finset ι}

/-- Dropping n digits. We use a common quotient group at all depths. -/
def drop (p : ι →+ ι) : ℕ → (ι →+ ι)
  | 0 => AddMonoidHom.id _
  | n+1 => p.comp (drop p n)

@[simp] theorem drop_zero (p : ι →+ ι) (x : ι) : drop p 0 x = x := rfl
theorem drop_succ (p : ι →+ ι) (n : ℕ) (x : ι) :
    drop p (n+1) x = p (drop p n x) := rfl

theorem drop_add (p : ι →+ ι) (m n : ℕ) (x : ι) :
    drop p (m+n) x = drop p m (drop p n x) := by
  induction m with
  | zero => rw [zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,drop_succ,ih,drop_succ]

theorem drop_vanish (h : drop p n d = 0) {m : ℕ} (hm : n ≤ m) :
    drop p m d = 0 := by
  rw [← Nat.sub_add_cancel hm,drop_add,h,map_zero]

def commutes (p : ι →+ ι) (φ : ι ≃+ ι) := ∀ x, p (φ x) = φ (p x)

theorem commutes.iter (h : commutes p φ) (j : ℕ) : commutes (drop p j) φ := by
  intro x
  induction j with
  | zero => rfl
  | succ j ih => rw [drop_succ,drop_succ,ih,h]

theorem commutes.keeps (h : commutes p φ) : keeps φ p := by
  intro x
  rw [h,map_eq_zero_iff φ φ.injective]

theorem commutes.digit (h : commutes p φ) {ψ : ι ≃+ ι} (h' : commutes p ψ)
    (ha : agrees p (AddMonoidHom.id _) φ ψ) (j : ℕ) :
    agrees (drop p (j+1)) (drop p j) φ ψ := by
  intro x hx
  rw [h.iter,h'.iter]
  exact ha _ hx

theorem depth_vanish {X : ℕ → ℂ → ι} (step : ∀ i, p ∘ X (i+1) = X i)
    (x : ℂ) (h : X 0 x = 0) (j : ℕ) :
    drop p j (X j x) = 0 := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have hh : p (X (j+1) x) = X j x := congrFun (step j) x
    rw [drop_add,show drop p 1 (X (j+1) x) = X j x from hh,ih]

theorem active_layer (p : ι →+ ι)
    (ht : ∀ x ∈ E, drop p n x = 0) (hv : ∃ d ∈ E-E, d ≠ 0) :
    ∃ j : ℕ, (∀ x ∈ E-E, drop p (j+1) x = 0) ∧ ∃ d ∈ E-E, drop p j d ≠ 0 := by
  let Q := fun j => ∃ d ∈ E-E, drop p j d ≠ 0
  have hh : Q 0 := hv
  let j := Nat.findGreatest Q n
  have hj : Q j := Nat.findGreatest_spec (Nat.zero_le _) hh
  refine ⟨j,?_,hj⟩
  intro x hx
  by_cases h : j+1 ≤ n
  · exact of_not_not fun h' =>
      Nat.findGreatest_is_greatest (Nat.lt_succ_self j) h ⟨x,hx,h'⟩
  · obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
    exact drop_vanish (n:=n) (by rw [map_sub,ht a ha,ht b hb,sub_self]) (by omega)

def primeOrder (p : ι →+ ι) (l : ℕ) :=
  ∀ d, p d = 0 → d ≠ 0 → ∀ a b : ℕ, a < l → b < l → a • d = b • d → a = b

theorem digits_many {m l j : ℕ} (hp : primeOrder p l)
    (ht : drop p (j+1) d = 0) (hn : drop p j d ≠ 0) :
    let A := (range (min l (2^m))).image (fun i => i • d)
    A.card = min l (2^m) ∧ (∀ x ∈ A, drop p (j+1) x = 0) ∧ Set.InjOn (drop p j) (A:Set ι) := by
  have h₀ : ∀ a ∈ range (min l (2^m)), ∀ b ∈ range (min l (2^m)),
      drop p j (a • d) = drop p j (b • d) → a = b := by
    intro a ha b hb h
    rw [map_nsmul,map_nsmul] at h
    exact hp _ ht hn _ _ (lt_of_lt_of_le (mem_range.mp ha) (min_le_left _ _))
      (lt_of_lt_of_le (mem_range.mp hb) (min_le_left _ _)) h
  dsimp only
  refine ⟨?_,?_,?_⟩
  · exact (card_image_iff.mpr (fun _ ha _ hb e => h₀ _ ha _ hb (congrArg _ e))).trans (card_range _)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [map_nsmul,ht,smul_zero]
  · intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [h₀ a ha b hb he]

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

variable [AddCommGroup ι] {p : ι →+ ι} {X : ℕ → ℂ → ι}
    {m l k : ℕ} {T E : Finset ι} {U' V' : Finset ℂ} {M : ℝ}

structure ScalarData (P U V : Finset ℂ) (I : Finset α) (F : α → Finset Segment)
    (H B : ℝ) (X : ℕ → ℂ → ι) (p : ι →+ ι) : Prop where
  step : ∀ j, p ∘ X (j+1) = X j
  deep : ∀ᶠ j : ℕ in Filter.atTop, Set.InjOn (X j) (P : Set ℂ)
  base : ∀ x ∈ U ∪ V, X 0 x = 0
  first : ((U.image (X 1)).card:ℝ) ≤ B
  affine : ∀ j, compatible P H (U ×ˢ V) (X j) I F
  action : ∀ i ∈ I, ∀ A : Finset Comparison, Both P H A → (∀ z ∈ A, z.1 ∈ U ×ˢ V) →
    (∀ z ∈ A, z.2 ∈ F i) → ∃ (Y : ℕ → ℂ → ι) (φ : Motion → ι ≃+ ι) (tag : Motion → ι → ι),
      Link A (X 1) (Y 1) ∧ determined A (X 1) (Y 1) tag ∧
      (∀ j, transports (A.image ofPair) (U ∪ V) P (X j) (Y j) φ) ∧
      (∀ g ∈ A.image ofPair, commutes p (φ g)) ∧
      ∀ z ∈ A, ∀ w ∈ A, tag (ofPair z) = tag (ofPair w) →
        agrees p (AddMonoidHom.id ι) (φ (ofPair z)) (φ (ofPair w))

theorem ScalarData.ladder (s : ScalarData P U V I F H B X p) :
    Ladder P U V I F H B X p := by
  refine ⟨s.step,s.first,s.deep,fun j => (s.affine j).aligned,?_⟩
  intro i hi A a hs ht m
  obtain ⟨Y,φ,t,h₁,h₂,h₃,h₄,h₅⟩ := s.action _ hi _ a hs ht
  exact ⟨Y 1,Y (m+1),φ,t,h₁,h₂,(h₃ _).mono Subset.rfl subset_union_left Subset.rfl,
    fun _ hg => (h₄ _ hg).keeps,h₅⟩

theorem ScalarData.extract (a : Bed P U V I F C H K Q Z) (h : Reserves K Z B M k m)
    (s : ScalarData P U V I F H B X p) :
    ∃ j : ℕ, 1 ≤ j ∧ ∃ U' V' T E R,
      Chosen P U V U' V' K Z M B H k m (X j) T E R ∧ ∃ d ∈ E-E, d ≠ 0 := by
  obtain ⟨j,hj,he⟩ := s.ladder.depth a h.toRoom
  let D := U.filter (depthRange P B (X j))
  have h₀ : 4*(U \ D).card ≤ U.card := by
    have hh := he (U \ D) sdiff_subset fun _ hx hp =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hp⟩)
    suffices (4:ℝ)*(U \ D).card ≤ U.card by exact_mod_cast this
    linarith only [hh,mul_le_mul_of_nonneg_right a.broad (Nat.cast_nonneg (α:=ℝ) (U \ D).card),
      Nat.cast_nonneg (α:=ℝ) (U \ D).card]
  have hp := h.bpos
  have hh : ((D.image (X j)).card:ℝ) ≤ B^257 := by
    apply supported_card (f:=X j) a.npos le_rfl (by positivity)
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hx).2.1
  have hs : B*B^257 ≤ K := by rw [← pow_succ']; exact h.out (by decide)
  obtain ⟨U',V',T,E,R,c⟩ := a.choose_labels h (s.affine j) ⟨D,filter_subset ..,h₀,hh⟩
    (by positivity) hs
  exact ⟨_,hj,U',V',T,E,R,c,c.visible a (AddMonoidHom.id ι) he⟩

theorem ScalarData.burst (h : Reserves K Z B M k m)
    (s : ScalarData P U V I F H B X p)
    (c : Chosen P U V U' V' K Z M B H k m (X n) T E R) (hv : ∃ d ∈ E-E, d ≠ 0)
    (hp : primeOrder p l) (hl : M^50 ≤ l) :
    ∃ j, Burst T M (drop p (j+1)) (drop p j) ((M^25)^2) := by
  have ht : ∀ x ∈ E, drop p n x = 0 := by
    intro x hx
    have hh := c.subset hx
    rw [c.whole] at hh
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hh
    exact depth_vanish s.step u (s.base _ (union_subset_union c.sub₁ c.sub₂ hu)) n
  obtain ⟨j,hj,d,hd,he⟩ := active_layer p ht hv
  obtain ⟨h₁,h₂,h₃⟩ := digits_many (m:=m) hp (hj d hd) he
  refine ⟨j,⟨?_,AddEquiv.refl ι,c.cloud.mixed_one,_,?_,?_,h₂,h₃⟩⟩
  · intro x y h
    rw [drop_succ,drop_succ,h]
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact block.subset c.small.nonempty _ (c.long.single c.small.nonempty h.pos hd i
      (lt_of_lt_of_le (mem_range.mp hi) (min_le_right _ _)))
  · rw [h₁,Nat.cast_min,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
    exact le_min hl h.spanLarge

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

variable [AddCommGroup ι] {p : ι →+ ι} {X : ℕ → ℂ → ι}
    {m l k : ℕ} {T E : Finset ι} {U' V' : Finset ℂ} {M N : ℝ}

theorem Reserves.tag_room (a : Bed P U V I F C H K Q Z)
    (h : Reserves K Z B M k m) (hn : N ≤ K) :
    2*N*Z^6 ≤ H := by
  have ht := h.bpos
  have hm : 0 < K := h.kpos
  have he : 2*Z^6 ≤ K := by
    apply le_trans _ h.top
    apply le_trans _ (h.pow (show (7:ℕ) ≤ 1000 by decide))
    rw [pow_succ' Z 6]
    exact mul_le_mul_of_nonneg_right (by linarith [h.base]) (pow_nonneg h.zpos.le _)
  linarith only [a.room,mul_le_mul_of_nonneg_left he hm.le,mul_le_mul_of_nonneg_right hn
    (pow_nonneg h.zpos.le 6)]

theorem Reserves.scalar_cost (h : Reserves K Z B M k m) (hs : 0 ≤ s) :
    (Z*Z^8)^4 * (256*M^21*s/M^25) + 192*Z⁻¹*s ≤ 1024*Z⁻¹*s := by
  have hp := h.mpos
  have hz := h.zpos
  have hm : 1 ≤ M := by linarith [h.huge]
  have ht : (Z*Z^8)^4 * M^21*Z ≤ M^25 := by
    rw [← pow_succ',← pow_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (h.zle (by decide)) (by positivity))
      h.medium hz.le (by positivity)).trans ((by ring : M*M^21*M = M^23).le.trans
        (pow_le_pow_right₀ hm (by decide)))
  have he : (Z*Z^8)^4 * (256*M^21*s/M^25) ≤ 256*Z⁻¹*s := by
    rw [← mul_div_assoc,← div_eq_mul_inv,div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) hz]
    linarith only [mul_le_mul_of_nonneg_right ht hs]
  linarith only [he,mul_nonneg (inv_nonneg.mpr hz.le) hs]

/-- Chapter 11, single-coordinate test, phrased for an additive
residue tower on the source rectangle. -/
theorem ScalarData.characteristic (a : Bed P U V I F C H K Q Z) (h : Reserves K Z B M k m)
    (s : ScalarData P U V I F H B X p) (hp : primeOrder p l)
    (hx : ∀ x ∈ U, ∀ y ∈ U, X 1 x = X 1 y) :
    (l:ℝ) < M^50 := by
  by_contra! hl
  obtain ⟨n,hn,U',V',T,E,R,c,hv⟩ := s.extract a h
  obtain ⟨j,b⟩ := s.burst h c hv hp hl
  have hm := h.mpos
  have hz := h.zpos
  have he := scale_nn P a.pos
  obtain ⟨i,hi,A,ha,hs,ht,hA⟩ := a.fire h.toRoom c.sub₁ c.sub₂
    (by have := c.large₁; omega) (by have := c.large₂; omega)
  obtain ⟨Y,φ,t,h₁,h₂,h₃,h₄,h₅⟩ := s.action _ hi _ ha
    (fun _ hx => product_subset_product c.sub₁ c.sub₂ (hs _ hx)) ht
  have hh : ∀ z ∈ A, weighty P (X 1) Z z.1.1 := by
    intro z hz'
    have hu := c.sub₁ (mem_product.mp (hs _ hz')).1
    have hl : U ⊆ P.filter fun x => X 1 x = X 1 z.1.1 := fun x hx' =>
      mem_filter.mpr ⟨a.side₁ hx',hx x hx' _ hu⟩
    unfold weighty loads freq
    rw [mul_comm]
    exact le_trans (by linarith [a.big₁,a.npos] : (P.card:ℝ) ≤ Z*U.card)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hl)) hz.le)
  apply hA.not_ge
  apply le_trans _ (h.scalar_cost he)
  apply tag_cost a.toRegular ha h₁ h₂ (by linarith [a.base]) hz.le
    (h.tag_room a (h.ge.trans h.top)) hh (by positivity)
  intro D hd he'
  have hg := image_mono ofPair hd
  have hk (g) (h' : g ∈ D.image ofPair) := h₄ g (hg h')
  have ht' : Permitted (D.image ofPair) φ (drop p (j+1)) (drop p j) :=
    ⟨fun _ hx => ((hk _ hx).iter _).keeps,fun _ hx => ((hk _ hx).iter _).keeps⟩
  have hs' : ∀ z ∈ D, z.1 ∈ (U' ∪ V') ×ˢ (U' ∪ V') :=
    fun _ hx => product_subset_product subset_union_left subset_union_right (hs _ (hd hx))
  exact b.fraction a.toRegular (ha.direct.mono hd) c.cloud hs'
    ((h₃ n).mono hg (union_subset_union c.sub₁ c.sub₂) Subset.rfl) ht'
    (by positivity) (h.cutoff a (h.admits (by decide)))
    (fun z hz w hw => (hk _ (mem_image_of_mem _ hz)).digit (hk _ (mem_image_of_mem _ hw))
      (h₅ _ (hd hz) _ (hd hw) (he' _ hz _ hw)) _)

end Erdos89.Local

end
