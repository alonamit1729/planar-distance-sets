module

public import Erdos89.UnitRoute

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

variable {X : ℂ → ι} {Y : ℂ → κ} {tag : Motion → α} {N : ℝ}

def determined (A : Finset Comparison) (X : ℂ → ι) (Y : ℂ → κ) (tag : Motion → α) :=
  ∀ z ∈ A, ∀ w ∈ A, X z.1.1 = X w.1.1 → X z.1.2 = X w.1.2 →
    Y z.2.1 = Y w.2.1 → Y z.2.2 = Y w.2.2 → tag (ofPair z) = tag (ofPair w)

def weighty (P : Finset ℂ) (X : ℂ → ι) (N : ℝ) (x : ℂ) :=
  (P.card:ℝ) ≤ loads P X x * N

def occupied (P : Finset ℂ) (X : ℂ → ι) (N : ℝ) :=
  (P.image X).filter fun i => (P.card:ℝ) ≤ freq P X i * N

theorem occupied_card (hn : 0 < P.card) (X : ℂ → ι) (hN : 0 ≤ N) :
    ((occupied P X N).card:ℝ) ≤ N :=
  supported_card (Nat.cast_pos.mpr hn) le_rfl hN (fun _ hi => (mem_filter.mp hi).2)

theorem weighty.mem {x : ℂ} (h : weighty P X N x) (hx : x ∈ P) :
    X x ∈ occupied P X N := mem_filter.mpr ⟨mem_image_of_mem _ hx,h⟩

theorem weighty.mono {x : ℂ} (h : weighty P X N x) (he : N ≤ B) :
    weighty P X B x :=
  le_trans h (mul_le_mul_of_nonneg_left he (freq_nonneg ..))

theorem codes (hn : 0 < P.card) (a : A ⊆ Motion.all P)
    (t : determined A X Y tag) (hN : 0 ≤ N)
    (hf : ∀ z ∈ A, weighty P X N z.1.1 ∧ weighty P X N z.1.2 ∧
      weighty P Y N z.2.1 ∧ weighty P Y N z.2.2) :
    ((A.image fun z => tag (ofPair z)).card:ℝ) ≤ N^4 := by
  let f := fun z : Comparison => ((X z.1.1,X z.1.2),(Y z.2.1,Y z.2.2))
  let U := occupied P X N
  let V := occupied P Y N
  have hh : A.image f ⊆ (U ×ˢ U) ×ˢ (V ×ˢ V) := by
    apply image_subset_iff.mpr
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hf z hz
    obtain ⟨hs,ht,_⟩ := mem_comparisons.mp (a hz)
    obtain ⟨hs₁,hs₂,-⟩ := mem_offDiag.mp hs
    obtain ⟨ht₁,ht₂,-⟩ := mem_offDiag.mp ht
    exact mem_product.mpr ⟨mem_product.mpr ⟨h₁.mem hs₁,h₂.mem hs₂⟩,
      mem_product.mpr ⟨h₃.mem ht₁,h₄.mem ht₂⟩⟩
  have hx : ((A.image f).card:ℝ) ≤ N^4 := by
    apply (Nat.cast_le.mpr (card_le_card hh)).trans
    simp only [card_product,Nat.cast_mul]
    rw [show N^4=N*N*(N*N) by ring]
    have := occupied_card hn X hN
    have := occupied_card hn Y hN
    exact mul_le_mul (mul_le_mul (occupied_card hn X hN) (occupied_card hn X hN)
      (Nat.cast_nonneg _) hN) (mul_le_mul (occupied_card hn Y hN) (occupied_card hn Y hN)
      (Nat.cast_nonneg _) hN) (by positivity) (by positivity)
  rw [← mul_one (N^4)]
  apply Spatial.image_by _ hx zero_le_one
  intro T ht he
  suffices (T.image fun z => tag (ofPair z)).card ≤ 1 by exact_mod_cast this
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
  have e := he z hz w hw
  simp only [f,Prod.mk.injEq] at e
  exact t _ (ht hz) _ (ht hw) e.1.1 e.1.2 e.2.1 e.2.2

theorem weighty.alloc {x : ℂ} (h : weighty P X N x) (h₀ : 2*N*Z^2 ≤ H) :
    2*P.card*Z^2 ≤ H*loads P X x := by
  linarith only [mul_le_mul_of_nonneg_right (show (P.card:ℝ) ≤ loads P X x * N from h)
    (sq_nonneg Z),mul_le_mul_of_nonneg_right h₀ (show 0 ≤ loads P X x from freq_nonneg ..)]

theorem weighty.fit {x y : ℂ} (h : weighty P X N x) (hN : 0 ≤ N)
    (e : comparable Z (loads P X x) (loads P Y y)) :
    weighty P Y (N*Z^4) y := by
  unfold weighty at *
  linarith only [h,mul_le_mul_of_nonneg_right e.1 hN]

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

variable {X : ℂ → ι} {Y : ℂ → κ} {tag : Motion → α} {N : ℝ}

theorem weighty.move {x y : ℂ} (r : Regular P C H)
    (h : weighty P X N x) (hN : 0 ≤ N) (h₀ : 2*N*Z^2 ≤ H)
    (e : shield P H Z (loads P X x) (loads P Y y)) :
    weighty P Y (N*Z^4) y :=
  h.fit hN (e ((h.alloc h₀).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (freq_nonneg ..)) (by linarith [r.size] : 0 ≤ H))))

theorem shield.symm {a b : ℝ} (h : shield P H Z a b) : shield P H Z b a := by
  intro he
  rw [add_comm] at he
  exact ⟨(h he).2,(h he).1⟩

theorem tag_bound (r : Regular P C H) (a : Both P H A) (b : Link A X Y)
    (t : determined A X Y tag) (hz : 2 ≤ Z) (hN : 0 ≤ N)
    (h₀ : 2*N*Z^6 ≤ H) (hs : ∀ z ∈ A, weighty P X N z.1.1) :
    ∃ F ⊆ A, (A.card:ℝ) ≤ F.card + 192*Z⁻¹*scale P C ∧
      ((F.image fun z => tag (ofPair z)).card:ℝ) ≤ (N*Z^8)^4 := by
  have hp : 0 < Z := by linarith
  have h₁ : 2*N*Z^2 ≤ H := le_trans (by gcongr; linarith; norm_num) h₀
  have h₂ : 2*(N*Z^4)*Z^2 ≤ H := by linarith only [h₀]
  have h₃ : N ≤ N*Z^8 := le_mul_of_one_le_right hN (one_le_pow₀ (by linarith))
  have h₄ : N*Z^4 ≤ N*Z^8 := by gcongr; linarith; norm_num
  obtain ⟨D,hd,he,he'⟩ := retain (protect P H Z X Y) (F:=A)
    (d:=64*Z⁻¹*scale P C) fun _ hs =>
      protection_cost r (a.direct.mono hs) (b.direct.mono hs) hz
  obtain ⟨E,ht,hf,hf'⟩ := retain_image (F:=D) opposite_injective (protect P H Z X Y)
    (d:=64*Z⁻¹*scale P C) fun _ hs => protection_cost r
      (a.other.mono (hs.trans (image_mono _ hd))) (b.other.mono (hs.trans (image_mono _ hd))) hz
  obtain ⟨F,hu,hg,hg'⟩ := retain_image (F:=E) Cells.flip_inj (protect P H Z X Y)
    (d:=64*Z⁻¹*scale P C) fun _ hs => protection_cost r
      (a.flip.mono (hs.trans (image_mono _ (ht.trans hd))))
      (b.flip.mono (hs.trans (image_mono _ (ht.trans hd)))) hz
  have hv := hu.trans (ht.trans hd)
  refine ⟨F,hv,by linarith only [he',hf',hg'],?_⟩
  apply codes r.nonempty (hv.trans a.direct.all)
    (show determined F X Y tag from fun _ h _ h' => t _ (hv h) _ (hv h')) (by positivity)
  intro z hz
  have hx := hs _ (hv hz)
  have hh : weighty P Y (N*Z^4) z.2.1 := hx.move r hN h₁ (he _ (ht (hu hz)))
  have hi : weighty P Y (N*Z^4) z.2.2 := hx.move r hN h₁ (hf _ (hu hz))
  refine ⟨hx.mono h₃,?_,hh.mono h₄,hi.mono h₄⟩
  rw [show N*Z^8 = N*Z^4*Z^4 by ring]
  exact hh.move r (by positivity) h₂ (shield.symm (hg _ hz))

theorem tag_cost (r : Regular P C H) (a : Both P H A) (b : Link A X Y)
    (t : determined A X Y tag) (hz : 2 ≤ Z) (hN : 0 ≤ N)
    (h₀ : 2*N*Z^6 ≤ H) (hs : ∀ z ∈ A, weighty P X N z.1.1)
    (hd : 0 ≤ δ)
    (hm : ∀ F ⊆ A, (∀ z ∈ F, ∀ w ∈ F, tag (ofPair z) = tag (ofPair w)) →
      (F.card:ℝ) ≤ δ) :
    (A.card:ℝ) ≤ (N*Z^8)^4 * δ + 192*Z⁻¹*scale P C := by
  obtain ⟨F,hF,h₁,h₂⟩ := tag_bound r a b t hz hN h₀ hs
  exact h₁.trans (add_le_add (Spatial.count_by (f:=fun z => tag (ofPair z))
    (fun _ hx => mem_image_of_mem (fun z => tag (ofPair z)) hx) h₂ hd (fun _ he => hm _ (he.trans hF))) le_rfl)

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

def threshold (P : Finset ℂ) (C Z : ℝ) := 1024*Z⁻¹*scale P C

/-- One source rectangle with a supply of comparisons into a fixed
family of possible targets. The complexity limit K is chosen much
smaller than the motion cutoff H. -/
structure Bed (P U V : Finset ℂ) (I : Finset α) (F : α → Finset Segment)
    (C H K Q Z : ℝ) : Prop extends Regular P C H where
  side₁ : U ⊆ P
  side₂ : V ⊆ P
  base : 1024 ≤ Z
  broad : 256 ≤ Q
  big₁ : 2*(P.card:ℝ) ≤ Z*U.card
  big₂ : 2*(P.card:ℝ) ≤ Z*V.card
  room : K^2 ≤ H
  cap : K ≤ P.card
  tests : Tests P H K (Q^2) (threshold P C Z) (U ×ˢ V) I F

structure Room (K Z B : ℝ) : Prop where
  base : 1024 ≤ Z
  large : Z^1000 ≤ B
  space : B^512 ≤ K

theorem Room.zpos (h : Room K Z B) : 0 < Z := by linarith [h.base]

theorem Room.pow (h : Room K Z B) {i : ℕ} (hi : i ≤ 1000) : Z^i ≤ B :=
  (pow_le_pow_right₀ (by linarith [h.base] : 1 ≤ Z) hi).trans h.large

theorem Room.ge (h : Room K Z B) : Z ≤ B := by simpa using h.pow (i:=1) (by decide)

theorem Room.bpos (h : Room K Z B) : 0 < B := h.zpos.trans_le h.ge

theorem Room.ble (h : Room K Z B) : 1024 ≤ B := h.base.trans h.ge

theorem Room.out (h : Room K Z B) {i : ℕ} (hi : i ≤ 512) : B^i ≤ K :=
  (pow_le_pow_right₀ (by linarith [h.ble] : 1 ≤ B) hi).trans h.space

theorem Room.top (h : Room K Z B) : B ≤ K := by simpa using h.out (i:=1) (by decide)

theorem Room.kpos (h : Room K Z B) : 0 < K := h.bpos.trans_le h.top

variable (a : Bed P U V I F C H K Q Z)

theorem Bed.zpos (a : Bed P U V I F C H K Q Z) : 0 < Z := by linarith [a.base]

theorem Bed.npos (a : Bed P U V I F C H K Q Z) : (0:ℝ) < P.card :=
  Nat.cast_pos.mpr a.nonempty

theorem Bed.first (a : Bed P U V I F C H K Q Z) : U.Nonempty := by
  apply card_pos.mp
  exact Nat.cast_pos.mp (pos_of_mul_pos_right
    ((by linarith [a.npos] : (0:ℝ) < 2*P.card).trans_le a.big₁) a.zpos.le)

theorem Bed.large (a : Bed P U V I F C H K Q Z) (h : Room K Z B) :
    K ≤ H := (le_self_pow₀ (by linarith [h.ble,h.top] : 1 ≤ K) (by decide)).trans a.room

theorem Bed.lowCost (a : Bed P U V I F C H K Q Z) {M : ℝ} (hm : M ≤ 1024) :
    M*Z⁻¹*scale P C ≤ threshold P C Z :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (inv_nonneg.mpr a.zpos.le)) (scale_nn P a.pos)

theorem Bed.mass (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    {X : ℂ → ι} {v : ℝ} (hb : AlignedOn P H (U ×ˢ V) X I F)
    (hv : Median U (loads P X) v) (hm : (P.card:ℝ)*Z^16 ≤ K*v) :
    Most U Q 2 (fun x => Band (Z^16) v (loads P X x)) ∧
    Most V Q 2 (fun x => Band (Z^16) v (loads P X x)) := by
  have hz := h.zpos
  have hp : 0 < v := pos_of_mul_pos_right
    ((mul_pos a.npos (pow_pos hz 16)).trans_le hm) h.kpos.le
  have hh := a.tests.hits a.toRegular hb (by linarith [a.base]) (a.lowCost (by norm_num))
    (by linarith [h.ble,h.top]) (by linarith [a.broad])
  apply hh.bands (by linarith [a.size]) (by linarith [a.base]) (by linarith [a.broad]) hv
  apply le_trans _ (hm.trans (mul_le_mul_of_nonneg_right (a.large h) hp.le))
  rw [show (16:ℕ) = 2+14 by decide,pow_add,← mul_assoc]
  have : 2 ≤ Z^2 := by nlinarith [a.base]
  linarith only [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ P.card*Z^14)]

theorem Bed.fire (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    {U' V' : Finset ℂ} (hu : U' ⊆ U) (hv : V' ⊆ V)
    (hs : U.card ≤ 256*U'.card) (ht : V.card ≤ 256*V'.card) :
    ∃ i ∈ I, Many P H (threshold P C Z) (U' ×ˢ V') (F i) := by
  apply a.tests _ (product_subset_product hu hv) ((Tiled.rect _ _).mono (by linarith [h.ble,h.top]))
  have h₁ : (U.card:ℝ) ≤ 256*U'.card := by exact_mod_cast hs
  have h₂ : (V.card:ℝ) ≤ 256*V'.card := by exact_mod_cast ht
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul,sq,mul_mul_mul_comm]
  exact mul_le_mul (h₁.trans (mul_le_mul_of_nonneg_right a.broad (Nat.cast_nonneg _)))
    (h₂.trans (mul_le_mul_of_nonneg_right a.broad (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
    (mul_nonneg (by linarith [a.broad]) (Nat.cast_nonneg _))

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

variable [AddCommGroup ι] [AddCommGroup κ] {X Y : ℂ → ι}
    {pr q : ι →+ κ} {φ : Motion → ι ≃+ ι} {N : ℝ}

theorem transports.mono (h : transports G U V X Y φ) {G' : Finset Motion} {U' V' : Finset ℂ}
    (hg : G' ⊆ G) (hu : U' ⊆ U) (hv : V' ⊆ V) : transports G' U' V' X Y φ :=
  fun _ g _ x h₁ _ y h₂ => h _ (hg g) _ (hu x) (hv h₁) _ (hu y) (hv h₂)

theorem TestWindow.fixed (r : Regular P C H) (a : Good P H A) (w : TestWindow P U H (δ^2) X pr q)
    (hu : U ⊆ P) (hf : ∀ z ∈ A, z.1.1 ∈ U)
    (h : transports (A.image ofPair) U P X Y φ)
    (hk : ∀ g ∈ A.image ofPair, keeps (φ g) pr)
    (hk' : ∀ g ∈ A.image ofPair, keeps (φ g) q)
    (ha : ∀ z ∈ A, ∀ y ∈ A, agrees pr q (φ (ofPair z)) (φ (ofPair y)))
    (hd : 0 ≤ δ) (hd' : 2*δ^2 ≤ 1) :
    (A.card:ℝ) ≤ 128*δ*scale P C := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
  · have := scale_nn P r.pos
    simp only [card_empty,Nat.cast_zero]; positivity
  apply cost_first r a _ hd
  apply w.cost (f:=left) r a hu Subset.rfl
    (fun _ hz => mem_product.mpr ⟨hf _ hz,(a.sides.inside _ hz).2⟩)
    h (hk' _ (mem_image_of_mem _ hy)) hk _ (sq_nonneg _) hd'
  intro g hg
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  exact ha _ hz _ hy

variable {X₀ Y₀ : ℂ → κ} {tag : Motion → α}

theorem TestWindow.tagged (r : Regular P C H) (a : Both P H A) (w : TestWindow P U H (δ^2) X pr q)
    (hu : U ⊆ P) (hf : ∀ z ∈ A, z.1.1 ∈ U)
    (h : transports (A.image ofPair) U P X Y φ)
    (hk : ∀ g ∈ A.image ofPair, keeps (φ g) pr)
    (hk' : ∀ g ∈ A.image ofPair, keeps (φ g) q)
    (b : Link A X₀ Y₀) (t : determined A X₀ Y₀ tag)
    (ha : ∀ z ∈ A, ∀ y ∈ A, tag (ofPair z) = tag (ofPair y) →
      agrees pr q (φ (ofPair z)) (φ (ofPair y)))
    (hz : 2 ≤ Z) (hN : 0 ≤ N) (h₀ : 2*N*Z^6 ≤ H)
    (hs : ∀ z ∈ A, weighty P X₀ N z.1.1)
    (hd : 0 ≤ δ) (hd' : 2*δ^2 ≤ 1) :
    (A.card:ℝ) ≤ (N*Z^8)^4 * (128*δ*scale P C) + 192*Z⁻¹*scale P C := by
  have := scale_nn P r.pos
  apply tag_cost r a b t hz hN h₀ hs (by positivity)
  intro F hF he
  have hh := image_mono ofPair hF
  exact w.fixed r (a.direct.mono hF) hu (fun _ hz => hf _ (hF hz))
    (h.mono hh Subset.rfl Subset.rfl) (fun _ hg => hk _ (hh hg))
    (fun _ hg => hk' _ (hh hg)) (fun _ hx _ hy => ha _ (hF hx) _ (hF hy) (he _ hx _ hy)) hd hd'

/-- Coherent labeling at all depths. A single residue multiplier
determines the induced homomorphism on each successive kernel. -/
structure Ladder (P U V : Finset ℂ) (I : Finset α) (F : α → Finset Segment)
    (H B : ℝ) (X : ℕ → ℂ → ι) (pr : ι →+ ι) : Prop where
  step : ∀ m, pr ∘ X (m+1) = X m
  first : ((U.image (X 1)).card:ℝ) ≤ B
  deep : ∀ᶠ m : ℕ in Filter.atTop, Set.InjOn (X m) (P : Set ℂ)
  align : ∀ m, AlignedOn P H (U ×ˢ V) (X m) I F
  angles : ∀ i ∈ I, ∀ A : Finset Comparison, Both P H A → (∀ z ∈ A, z.1 ∈ U ×ˢ V) →
    (∀ z ∈ A, z.2 ∈ F i) → ∀ m : ℕ, ∃ (Y W : ℂ → ι) (φ : Motion → ι ≃+ ι)
      (tag : Motion → ι → ι), Link A (X 1) Y ∧ determined A (X 1) Y tag ∧
      transports (A.image ofPair) U P (X (m+1)) W φ ∧
      (∀ g ∈ A.image ofPair, keeps (φ g) pr) ∧
      ∀ z ∈ A, ∀ y ∈ A, tag (ofPair z) = tag (ofPair y) →
        agrees pr (AddMonoidHom.id ι) (φ (ofPair z)) (φ (ofPair y))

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

variable {N : ℝ} {U' : Finset ℂ} {X : ℂ → ι}

theorem sum_loads (hu : U ⊆ P) (hn : 0 ≤ N)
    (he : ∀ x ∈ U, loads P X x*N ≤ B) :
    (U.card:ℝ)*N ≤ (U.image X).card * B := by
  rw [← freq_sum (show ∀ x ∈ U, X x ∈ U.image X from fun _ h => mem_image_of_mem _ h),
    sum_mul,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu))) hn) (he _ hx)

theorem Bed.many_heavy (a : Bed P U V I F C H K Q Z) (hn : 0 < N)
    (he : 8*Z*(U.image X).card ≤ N) : Most U 16 1 (weighty P X N) := by
  intro E hE hh
  have hz := a.zpos
  have hc := sum_loads (X:=X) (hE.trans a.side₁) hn.le
    (B:=P.card) (fun _ h => le_of_not_ge (hh _ h))
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (image_mono X hE))
  rw [one_mul]
  apply le_of_mul_le_mul_right _ hn
  linarith only [hc,mul_le_mul_of_nonneg_right a.big₁ (Nat.cast_nonneg (α:=ℝ) (U.image X).card),
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) U.card),
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) P.card)]

theorem last_index (p : ℕ → Prop) (h : p 1) (he : ∀ᶠ m : ℕ in Filter.atTop, ¬p m) :
    ∃ m : ℕ, 1 ≤ m ∧ p m ∧ ¬p (m+1) := by
  obtain ⟨b,hb⟩ := Filter.eventually_atTop.mp he
  let n := b+1
  have hn : 1 ≤ n := by omega
  refine ⟨Nat.findGreatest p n,Nat.le_findGreatest hn h,Nat.findGreatest_spec hn h,?_⟩
  by_cases hc : Nat.findGreatest p n+1 ≤ n
  · exact Nat.findGreatest_is_greatest (by omega) hc
  · exact hb _ (by omega)

theorem Bed.median_min (a : Bed P U V I F C H K Q Z) {v : ℝ}
    (he : Most U 16 1 (weighty P X N)) (hn : 0 ≤ N)
    (hv : Median U (loads P X) v) : (P.card:ℝ) ≤ v*N := by
  by_contra! hs
  have hh := he _ (filter_subset (fun i => loads P X i ≤ v) U)
    (fun _ hx => not_le.mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mem_filter.mp hx).2 hn) hs))
  have := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr a.first)
  linarith only [hv.below,hh,this]

variable [AddCommGroup ι] {X : ℕ → ℂ → ι} {pr : ι →+ ι}

theorem Ladder.light (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (l : Ladder P U V I F H B X pr) : Most U 16 1 (weighty P (X 1) (B^2)) := by
  have hp := h.bpos
  apply a.many_heavy (by positivity)
  rw [sq B]
  exact mul_le_mul ((by linarith [h.base,mul_le_mul_of_nonneg_left h.base h.zpos.le] : 8*Z ≤ Z^2).trans
    (h.pow (by decide))) l.first (Nat.cast_nonneg _) hp.le

theorem Ladder.last (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (l : Ladder P U V I F H B X pr) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ v w : ℝ, Median U (loads P (X m)) v ∧
      Median U (loads P (X (m+1))) w ∧ (P.card:ℝ) ≤ v*B^256 ∧ w*B^256 < P.card := by
  have hp := h.bpos
  let p := fun m => ∃ v, Median U (loads P (X m)) v ∧ (P.card:ℝ) ≤ v*B^256
  have h₁ : p 1 := by
    obtain ⟨v,hv⟩ := exists_median a.first (loads P (X 1))
    have hh := a.median_min (l.light a h) (sq_nonneg _) hv
    have hv' : 0 ≤ v := nonneg_of_mul_nonneg_left (a.npos.le.trans hh) (by positivity)
    exact ⟨_,hv,hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by linarith [h.ble] : 1 ≤ B) (by decide)) hv')⟩
  have he : ∀ᶠ m : ℕ in Filter.atTop, ¬p m := by
    filter_upwards [l.deep] with m hm
    rintro ⟨v,hv,hv'⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv.value
    have ht : loads P (X m) x ≤ 1 := by
      unfold loads freq
      rw [Nat.cast_le_one]
      exact card_le_one.mpr fun y hy z hz => hm (mem_filter.mp hy).1 (mem_filter.mp hz).1
        ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
    have hh : B^256 < B^512 :=
      pow_lt_pow_right₀ (by linarith [h.ble]) (by decide)
    linarith only [hv',hh,h.space,a.cap,mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ B^256)]
  obtain ⟨m,hm,⟨v,hv,hv'⟩,hh⟩ := last_index p h₁ he
  obtain ⟨w,hw⟩ := exists_median a.first (loads P (X (m+1)))
  exact ⟨m,hm,v,w,hv,hw,hv',lt_of_not_ge fun ht => hh ⟨_,hw,ht⟩⟩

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

variable {v w : ℝ} {m : ℕ} {U' : Finset ℂ} {X : ℕ → ℂ → ι}
    [AddCommGroup ι] {pr : ι →+ ι}

theorem Bed.margin (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (hv : (P.card:ℝ) ≤ v*B^256) : (P.card:ℝ)*Z^16 ≤ K*v := by
  have hp := h.bpos
  have h₀ : 0 ≤ v := nonneg_of_mul_nonneg_left (a.npos.le.trans hv) (by positivity)
  calc
    _ ≤ v*B^256*B := mul_le_mul hv (h.pow (by decide)) (by positivity) (by positivity)
    _ = B^257*v := by rw [show (257:ℕ)=256+1 by decide,pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.out (by decide)) h₀

theorem Ladder.jump_set (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (l : Ladder P U V I F H B X pr) (hv : Median U (loads P (X m)) v)
    (hw : Median U (loads P (X (m+1))) w) (hx : (P.card:ℝ) ≤ v*B^256)
    (hy : w*B^256 < P.card) (hz : (P.card:ℝ) ≤ v*B^128) :
    ∃ D ⊆ U, U.card ≤ 4*D.card ∧ (∀ x ∈ D, weighty P (X 1) (B^2) x) ∧
      (∀ x ∈ D, weighty P (X m) (B^129) x) ∧
      (∀ x ∈ D, loads P (X (m+1)) x * B^256 ≤ P.card) := by
  have hp := h.bpos
  have hm := (a.mass h (l.align _) hv (a.margin h hx)).1
  have ht : Most U 16 1 (weighty P (X m) (B^129)) := by
    intro D hd he
    have h₀ := hm D hd (by
      intro x hx' hb
      apply he _ hx'
      apply le_trans hz
      have h₁ := hb.1.trans (mul_le_mul_of_nonneg_right (h.pow (by decide))
        (show 0 ≤ loads P (X m) x from freq_nonneg ..))
      rw [show (129:ℕ)=128+1 by decide,pow_succ]
      exact (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ B^128)).trans_eq (by ring))
    linarith only [h₀,mul_le_mul_of_nonneg_right a.broad (Nat.cast_nonneg (α:=ℝ) D.card),
      Nat.cast_nonneg (α:=ℝ) D.card]
  let E := U.filter fun x => loads P (X (m+1)) x ≤ w
  let good := fun x => weighty P (X 1) (B^2) x ∧ weighty P (X m) (B^129) x
  let D := E.filter good
  have h₁ : D ⊆ U := (filter_subset ..).trans (filter_subset ..)
  have h₂ (x) (hx : x ∈ D) : good x := (mem_filter.mp hx).2
  refine ⟨D,h₁,?_,fun _ hx => (h₂ _ hx).1,fun _ hx => (h₂ _ hx).2,?_⟩
  · have hh := ((l.light a h).inter ht) _ (sdiff_subset.trans (filter_subset _ U) : E \ D ⊆ U)
      fun x hx hg => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hg⟩)
    have he : (U.card:ℝ) ≤ 2*E.card := hw.below
    have hd := card_sdiff_add_card_eq_card (filter_subset good E)
    have h₃ : ((E \ D).card:ℝ) + D.card = E.card := by exact_mod_cast hd
    suffices (U.card:ℝ) ≤ 4*D.card by exact_mod_cast this
    linarith only [hh,he,h₃,Nat.cast_nonneg (α:=ℝ) U.card]
  · intro x hx
    exact (mul_le_mul_of_nonneg_right (mem_filter.mp (mem_filter.mp hx).1).2
      (by positivity : 0 ≤ B^256)).trans hy.le

theorem Ladder.window (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (l : Ladder P U V I F H B X pr) (hs : U' ⊆ U)
    (hx : ∀ x ∈ U', weighty P (X m) (B^129) x)
    (hy : ∀ x ∈ U', loads P (X (m+1)) x * B^256 ≤ P.card) :
    TestWindow P U' H ((B^16)⁻¹^2) (X (m+1)) pr (AddMonoidHom.id ι) := by
  have hp := h.bpos
  have hb : 1 ≤ B := by linarith [h.ble]
  have h₁ : ((U'.image (X m)).card:ℝ) ≤ B^129 := by
    apply supported_card (f:=X m) a.npos le_rfl (by positivity)
    intro i hi
    obtain ⟨x,hh,rfl⟩ := mem_image.mp hi
    exact hx _ hh
  constructor <;> rw [l.step]
  · rw [inv_pow,← pow_mul,le_inv_mul_iff₀ (by positivity)]
    calc
      _ ≤ B^32*(B*B^129) := by gcongr <;> norm_num <;> linarith [h.ble]
      _ = B^162 := by ring
      _ ≤ H := (h.out (by decide)).trans (a.large h)
  · intro x h'
    have hv : freq U' ((AddMonoidHom.id ι) ∘ X (m+1)) ((AddMonoidHom.id ι) (X (m+1) x)) ≤
        loads P (X (m+1)) x := by
      change freq U' (X (m+1)) _ ≤ _
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (hs.trans a.side₁)))
    rw [← pow_mul,inv_pow,← pow_mul,le_inv_mul_iff₀ (by positivity)]
    apply le_trans _ (hy x h')
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul h₁ hv (freq_nonneg ..)
      (by positivity)) (by positivity : 0 ≤ B^(16*(2*2))))
    rw [← mul_assoc,← pow_add,mul_comm _ (loads _ _ _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by decide)) (freq_nonneg ..)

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

theorem Room.cost (h : Room K Z B) (hs : 0 ≤ s) :
    (B^2*Z^8)^4 * (128*(B^16)⁻¹*s) + 192*Z⁻¹*s ≤ 1024*Z⁻¹*s := by
  have hp := h.bpos
  have hz := h.zpos
  have he : (B^2*Z^8)^4 * (B^16)⁻¹ ≤ Z⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) hz,one_mul]
    calc
      _ ≤ (B^2*B)^4*B := by
        have : Z^8 ≤ B := h.pow (by decide)
        have := h.ge
        gcongr
      _ = B^13 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith [h.ble]) (by decide)
  linarith only [mul_le_mul_of_nonneg_right he hs,mul_nonneg (inv_nonneg.mpr hz.le) hs]

variable {m : ℕ} {v w : ℝ} {X : ℕ → ℂ → ι}
    [AddCommGroup ι] {pr : ι →+ ι}

theorem Ladder.smooth (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (l : Ladder P U V I F H B X pr) (hv : Median U (loads P (X m)) v)
    (hw : Median U (loads P (X (m+1))) w) (hx : (P.card:ℝ) ≤ v*B^256)
    (hy : w*B^256 < P.card) : v*B^128 < P.card := by
  by_contra! hz
  obtain ⟨D,hd,h₁,h₂,h₃,h₄⟩ := l.jump_set a h hv hw hx hy hz
  have hp := h.bpos
  obtain ⟨i,hi,A,b,hs,ht,hA⟩ := a.fire h hd (show V ⊆ V from Subset.rfl) (by omega) (by omega)
  obtain ⟨Y,W,φ,t,hl,he,hf,hk,hh⟩ := l.angles _ hi A b
    (fun _ hz => product_subset_product hd Subset.rfl (hs _ hz)) ht m
  have hf' (z) (hz : z ∈ A) := (mem_product.mp (hs z hz)).1
  have h₀ : 2*B^2*Z^6 ≤ H := calc
    _ ≤ B*B^2*B := by
      have : Z^6 ≤ B := h.pow (by decide)
      have : 2 ≤ B := by linarith [h.ble]
      gcongr
    _ = B^4 := by ring
    _ ≤ _ := (h.out (by decide)).trans (a.large h)
  have hv' : 2*((B^16)⁻¹)^2 ≤ 1 := by
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul,← pow_mul]
    exact le_trans (by linarith [h.ble] : 2 ≤ B)
      (le_self_pow₀ (by linarith [h.ble]) (by decide))
  have ht' := (l.window a h hd h₃ h₄).tagged a.toRegular b (hd.trans a.side₁) hf'
    (hf.mono Subset.rfl hd Subset.rfl) hk
    (fun g _ x => (map_eq_zero_iff (φ g) (φ g).injective)) hl he hh
    (by linarith [a.base]) (sq_nonneg B) h₀ (fun _ hz => h₂ _ (hf' _ hz)) (by positivity) hv'
  exact hA.not_ge (ht'.trans (h.cost (scale_nn P a.pos)))

def depthRange (P : Finset ℂ) (B : ℝ) (X : ℂ → ι) (x : ℂ) :=
  weighty P X (B^257) x ∧ loads P X x * B^127 ≤ P.card

theorem Ladder.depth (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (l : Ladder P U V I F H B X pr) :
    ∃ m : ℕ, 1 ≤ m ∧ Most U Q 2 (depthRange P B (X m)) := by
  obtain ⟨m,hm,v,w,hv,hw,hx,hy⟩ := l.last a h
  have h₀ := l.smooth a h hv hw hx hy
  have hp := h.bpos
  have hz := h.zpos
  have hv' : 0 ≤ v := nonneg_of_mul_nonneg_left (a.npos.le.trans hx) (by positivity)
  refine ⟨_,hm,((a.mass h (l.align _) hv (a.margin h hx)).1).mono ?_⟩
  intro x _ hh
  have hn : 0 ≤ loads P (X m) x := freq_nonneg ..
  constructor
  · have ht := hh.1.trans (mul_le_mul_of_nonneg_right (h.pow (by decide)) hn)
    apply le_trans hx
    exact (mul_le_mul_of_nonneg_right ht
      (by positivity : 0 ≤ B^256)).trans_eq (by ring)
  · have ht := hh.2.trans (mul_le_mul_of_nonneg_right (h.pow (by decide)) hv')
    exact (mul_le_mul_of_nonneg_right ht
      (by positivity : 0 ≤ B^127)).trans ((by ring : B*v*B^127 = v*B^128).le.trans h₀.le)

end Erdos89.Local

end
