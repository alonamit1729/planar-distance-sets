module

public import Erdos89.CloseLengths

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

section Image
variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {T : Finset α} {f : α → β} {b c : ℝ}

theorem occupancy (hf : ((T.image f).card:ℝ) ≤ b) (hc : 0 ≤ c)
    (h : ∀ x ∈ T, ((T.filter fun y => f y = f x).card:ℝ) ≤ c) :
    (T.card:ℝ) ≤ b*c := by
  have he := card_eq_sum_card_fiberwise (s:=T) (t:=T.image f) (f:=f)
    (fun x hx => mem_image_of_mem _ hx)
  rw [he,Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right hf hc)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun y hy => by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact h x hx

theorem two_images (f : α → β) (g : α → γ)
    (hf : ((T.image f).card:ℝ) ≤ b) (hc : 0 ≤ c)
    (hin : Set.InjOn (fun x => (f x,g x)) T)
    (h : ∀ S ⊆ T, (∀ x ∈ S, ∀ y ∈ S, f x = f y) → ((S.image g).card:ℝ) ≤ c) :
    (T.card:ℝ) ≤ b*c := by
  refine occupancy hf hc fun x hx => ?_
  let S := T.filter fun y => f y = f x
  have hh : ∀ a ∈ S, ∀ b ∈ S, f a = f b :=
    fun a ha b hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  have hS : S ⊆ T := filter_subset ..
  have hg : Set.InjOn g S := fun a ha b hb e =>
    hin (hS ha) (hS hb) (Prod.ext (hh a ha b hb) e)
  exact (Nat.cast_le.mpr (card_image_iff.mpr hg).symm.le).trans (h S hS hh)

theorem index_card {S : Finset ℤ} (hb : 0 ≤ b)
    (h : ∀ x ∈ S, ∀ y ∈ S, |((x-y:ℤ):ℝ)| ≤ b) : (S.card:ℝ) ≤ 2*b+1 := by
  obtain he|⟨y,hy⟩ := S.eq_empty_or_nonempty
  · simp only [he,card_empty,Nat.cast_zero]; positivity
  have hh : S ⊆ Icc (y-⌊b⌋) (y+⌊b⌋) := by
    intro x hx
    have ht : |x-y| ≤ ⌊b⌋ := Int.le_floor.mpr (by rw [Int.cast_abs]; exact h x hx y hy)
    rw [abs_le] at ht
    exact mem_Icc.mpr (by omega)
  have h₀ := Int.floor_nonneg.mpr hb
  have hl : (S.card:ℤ) ≤ 2*⌊b⌋+1 := by
    have := card_le_card hh
    rw [Int.card_Icc] at this
    omega
  have hc' : (S.card:ℝ) ≤ 2*(⌊b⌋:ℝ)+1 := by exact_mod_cast hl
  linarith [Int.floor_le b]

theorem cells_few (f : α → ℂ) {m : ℕ} (hu : 0 < u)
    (h : ∀ x ∈ T, ∀ y ∈ T, ‖f x - f y‖ ≤ m*u) :
    ((T.image fun x => label u (f x)).card:ℝ) ≤ (2*((m:ℝ)+1)+1)^2 := by
  suffices hh : ((T.image fun x => label u (f x)).card:ℝ) ≤ gridCount Bool (m+1) by
    simpa [gridCount] using hh
  apply grid_card
  intro a ha b hb i
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  apply (Axes.plane.gap ..).trans
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hu,Nat.cast_succ]
  gcongr
  rw [inv_mul_le_iff₀ hu,mul_comm]
  exact h x hx y hy

end Image

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

abbrev Arc := ℤ × (Bool × Bool)
def arcIdx (v : ℝ) (x : ℂ) := ⌊(|x.re|-|x.im|)/v⌋
def arc (v : ℝ) (x : ℂ) : Arc :=
  (arcIdx v x,decide (0 ≤ x.re),decide (0 ≤ x.im))

theorem abs_same {a b : ℝ} (h : decide (0 ≤ a) = decide (0 ≤ b)) :
    |a-b| = |(|a| - |b|)| := by
  have he : 0 ≤ a ↔ 0 ≤ b := by simpa using congrArg (· = true) h
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha,abs_of_nonneg (he.mp ha)]
  rw [abs_of_neg (lt_of_not_ge ha),abs_of_neg (lt_of_not_ge (mt he.mpr ha)),
    neg_sub_neg,abs_sub_comm]

theorem arc_diam (hv : 0 < v) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : arc v x = arc v y) : ‖x-y‖ ≤ v := by
  have hi : arcIdx v x = arcIdx v y := congrArg Prod.fst he
  have hs := Int.lt_floor_add_one ((|x.re|-|x.im|)/v)
  have ht := Int.floor_le ((|x.re|-|x.im|)/v)
  unfold arcIdx at hi
  rw [hi] at hs ht
  have h : |(|x.re|-|x.im|)-(|y.re|-|y.im|)| ≤ v := by
    rw [abs_le]
    have hh := Int.lt_floor_add_one ((|y.re|-|y.im|)/v)
    have hu := Int.floor_le ((|y.re|-|y.im|)/v)
    constructor <;> linarith [(div_lt_iff₀ hv).mp hs,(le_div_iff₀ hv).mp ht,
      (div_lt_iff₀ hv).mp hh,(le_div_iff₀ hv).mp hu]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,abs_same (congrArg (fun a : Arc => a.2.1) he),
    abs_same (congrArg (fun a : Arc => a.2.2) he)]
  have hs' (z : ℂ) (hz : ‖z‖ = 1) : |z.re|^2 + |z.im|^2 = 1 := by
    rw [sq_abs,sq_abs,sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz,one_pow]
  rw [abs_le] at h
  rcases le_total |x.re| |y.re| with hle | hle
  · have h' : |y.im| ≤ |x.im| :=
      le_of_sq_le_sq (by linarith [hs' x hx,hs' y hy,pow_le_pow_left₀ (abs_nonneg _) hle 2])
        (abs_nonneg _)
    rw [abs_of_nonpos (sub_nonpos.mpr hle),abs_of_nonneg (sub_nonneg.mpr h')]
    linarith
  have h' : |x.im| ≤ |y.im| :=
    le_of_sq_le_sq (by linarith [hs' x hx,hs' y hy,pow_le_pow_left₀ (abs_nonneg _) hle 2])
      (abs_nonneg _)
  rw [abs_of_nonneg (sub_nonneg.mpr hle),abs_of_nonpos (sub_nonpos.mpr h')]
  linarith

theorem arc_gap (hv : 0 < v) (h : ‖x-y‖ ≤ r*v) :
    |((arcIdx v x - arcIdx v y:ℤ):ℝ)| ≤ 2*r+1 := by
  have hr := (abs_sub_abs_le_abs_sub x.re y.re).trans
    ((Complex.sub_re x y ▸ Complex.abs_re_le_norm (x-y)).trans h)
  have hi := (abs_sub_abs_le_abs_sub x.im y.im).trans
    ((Complex.sub_im x y ▸ Complex.abs_im_le_norm (x-y)).trans h)
  have hr' := (abs_sub_abs_le_abs_sub y.re x.re).trans
    ((Complex.sub_re y x ▸ Complex.abs_re_le_norm (y-x)).trans ((norm_sub_rev y x).le.trans h))
  have hi' := (abs_sub_abs_le_abs_sub y.im x.im).trans
    ((Complex.sub_im y x ▸ Complex.abs_im_le_norm (y-x)).trans ((norm_sub_rev y x).le.trans h))
  let f (z : ℂ) := (|z.re|-|z.im|)/v
  have hh : |f x - f y| ≤ 2*r := by
    unfold f
    rw [← sub_div,abs_div,abs_of_pos hv,div_le_iff₀ hv,abs_le]
    constructor <;> linarith
  change |((⌊f x⌋ - ⌊f y⌋:ℤ):ℝ)| ≤ _
  rw [Int.cast_sub,abs_le]
  rw [abs_le] at hh
  constructor <;> linarith [Int.floor_le (f x),Int.lt_floor_add_one (f x),
    Int.floor_le (f y),Int.lt_floor_add_one (f y)]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

theorem arc_size {α : Type*} {T : Finset α} (f : α → ℂ)
    (hv : 0 < v) (hr : 0 ≤ r)
    (h : ∀ x ∈ T, ∀ y ∈ T, ‖f x - f y‖ ≤ r*v) :
    ((T.image fun x => arc v (f x)).card:ℝ) ≤ 16*r+12 := by
  have he : T.image (fun x => arc v (f x)) ⊆
      (T.image (fun x => arcIdx v (f x))) ×ˢ (univ : Finset (Bool × Bool)) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_image_of_mem (fun x => arcIdx v (f x)) hx,mem_univ _⟩
  have ht : ((T.image (fun x => arcIdx v (f x))).card:ℝ) ≤ 2*(2*r+1)+1 := by
    apply index_card (by positivity)
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact arc_gap hv (h x hx y hy)
  apply (Nat.cast_le.mpr (card_le_card he)).trans
  rw [card_product,Nat.cast_mul,card_univ]
  norm_num
  linarith

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ}

def tag (v : ℝ) (g : Motion) := (arc v g.u,label v g.v)
def fuzzy (i : Bool) (v : ℝ) (g : Motion) (x y : ℂ) := ‖send i g x - y‖ ≤ 8*v
def reach (i : Bool) (P : Finset ℂ) (v : ℝ) (g : Motion) :=
  (P ×ˢ P).filter fun a => fuzzy i v g a.1 a.2

structure Separated (v : ℝ) (G : Finset Motion) : Prop where
  pos : 0 < v
  unit : ∀ g ∈ G, ‖g.u‖ = 1
  sep : Set.InjOn (tag v) G

theorem Separated.mono {T : Finset Motion} (hG : Separated v G) (ht : T ⊆ G) :
    Separated v T := ⟨hG.pos,fun _ hg => hG.unit _ (ht hg),hG.sep.mono ht⟩

theorem send_close (i : Bool) (hx : ‖x‖ ≤ 1) (hu : ‖g.u-h.u‖ ≤ v) :
    ‖send i g x - send i h x‖ ≤ v + ‖g.v-h.v‖ := by
  rw [show send i g x - send i h x = (g.u-h.u)*twist i x+(g.v-h.v) by
      unfold send Motion.act; ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,twist_norm]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hu) le_rfl

theorem tag_near (i : Bool) (hv : 0 < v) (hg : ‖g.u‖ = 1) (hh : ‖h.u‖ = 1)
    (hx : ‖x‖ ≤ 1) (he : tag v g = tag v h) :
    ‖send i g x - send i h x‖ ≤ 3*v := by
  have ha := arc_diam hv hg hh (congrArg Prod.fst he)
  have hb := label_diam hv (congrArg Prod.snd he)
  exact (send_close i hx ha).trans (by linarith)

theorem fuzzy_v (hx : ‖x‖ ≤ 1) (ha : ‖g.u-h.u‖ ≤ v)
    (hg : fuzzy i v g x y) (hh : fuzzy i v h x y) :
    ‖g.v-h.v‖ ≤ 17*v := by
  unfold fuzzy at hg hh
  have hu : ‖(g.u-h.u)*twist i x‖ ≤ v := by
    rw [norm_mul,twist_norm]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans ha
  rw [show g.v-h.v = (send i g x-y)-(send i h x-y)-(g.u-h.u)*twist i x by
    unfold send Motion.act; ring]
  exact (norm_sub_le ..).trans (by linarith [norm_sub_le (send i g x-y) (send i h x-y)])

theorem Separated.angles (hG : Separated v G) (hv : v ≤ 1) :
    ((G.image fun g => arc v g.u).card:ℝ) ≤ 44/v := by
  have hp := hG.pos
  apply (arc_size _ hp (by positivity : 0 ≤ 2/v) ?_).trans
  · field_simp; linarith
  intro g hg h hh
  rw [div_mul_cancel₀ _ hp.ne']
  exact (norm_sub_le ..).trans (by rw [hG.unit _ hg,hG.unit _ hh]; norm_num)

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

theorem Separated.translations (hG : Separated v G) (hx : ‖x‖ ≤ 1)
    (he : ∀ g ∈ G, ∀ h ∈ G, arc v g.u = arc v h.u) (ht : ∀ g ∈ G, fuzzy i v g x y) :
    ((G.image fun g => label v g.v).card:ℝ) ≤ 1369 := by
  apply (cells_few (T:=G) (m:=17) Motion.v hG.pos ?_).trans (by norm_num)
  intro g hg h hh
  norm_num
  exact fuzzy_v hx (arc_diam hG.pos (hG.unit _ hg) (hG.unit _ hh) (he _ hg _ hh))
    (ht _ hg) (ht _ hh)

theorem Separated.one (hG : Separated v G) (hv : v ≤ 1) (hx : ‖x‖ ≤ 1)
    (ht : ∀ g ∈ G, fuzzy i v g x y) : (G.card:ℝ) ≤ 61000/v := by
  apply (two_images (T:=G) (fun g : Motion => arc v g.u) (fun g => label v g.v)
    (hG.angles hv) (by norm_num : (0:ℝ) ≤ 1369) hG.sep
    (fun S hS he => (hG.mono hS).translations (i:=i) (y:=y) hx he (fun g hg => ht _ (hS hg)))).trans
  have := hG.pos
  field_simp; norm_num

def fits (i : Bool) (v : ℝ) (g : Motion) (z : Comparison) :=
  fuzzy i v g z.1.1 z.2.1 ∧ fuzzy i v g z.1.2 z.2.2

def bill (i : Bool) (v : ℝ) (G : Finset Motion) (z : Comparison) : ℝ :=
  (G.filter fun g => fits i v g z).card

theorem fit_vec (h : fits i v g z) : ‖g.u * twist i (vec z.1) - vec z.2‖ ≤ 16*v := by
  rw [show g.u * twist i (vec z.1) - vec z.2 =
      (send i g z.1.2-z.2.2)-(send i g z.1.1-z.2.1) by
      unfold send Motion.act vec; rw [twist_sub]; ring]
  exact (norm_sub_le ..).trans ((add_le_add h.2 h.1).trans_eq (by ring))

theorem fit_gap (hg : ‖g.u‖ = 1) (hf : fits i v g z) :
    |lengthOf z.1-lengthOf z.2| ≤ 16*v := by
  have h := (abs_norm_sub_norm_le ..).trans (fit_vec hf)
  rwa [norm_mul,twist_norm,hg,one_mul,norm_vec,norm_vec] at h

theorem fit_arc (hf : fits i v g z) (hh : fits i v h z) :
    ‖g.u-h.u‖*lengthOf z.1 ≤ 32*v := by
  have he := norm_sub_le_norm_sub_add_norm_sub (g.u*twist i (vec z.1)) (vec z.2)
    (h.u*twist i (vec z.1))
  rw [← sub_mul,norm_mul,twist_norm,norm_vec,norm_sub_rev (vec z.2)] at he
  exact he.trans ((add_le_add (fit_vec hf) (fit_vec hh)).trans_eq (by ring))

theorem seg_short (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hz : p ∈ P ×ˢ P) : lengthOf p ≤ 2 := by
  rw [lengthOf,dist_eq_norm]
  exact (norm_sub_le ..).trans (by linarith [hp _ (mem_product.mp hz).1,hp _ (mem_product.mp hz).2])

theorem Separated.two (hG : Separated v G) (hp : ∀ x ∈ P, ‖x‖ ≤ 1)
    (hz : z ∈ (P ×ˢ P) ×ˢ (P ×ˢ P)) (hr : 0 < r) (hd : r ≤ lengthOf z.1) :
    bill i v G z ≤ 800000/r := by
  let T := G.filter fun g => fits i v g z
  have hT := hG.mono (show T ⊆ G from filter_subset ..)
  have hf (g) (hg : g ∈ T) : fits i v g z := (mem_filter.mp hg).2
  have h₁ := (mem_product.mp hz).1
  have ha : ((T.image fun g => arc v g.u).card:ℝ) ≤ 16*(32/r)+12 := by
    apply arc_size _ hG.pos (by positivity)
    intro g hg h hh
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    exact (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans (fit_arc (hf _ hg) (hf _ hh))
  apply (two_images (T:=T) (fun g : Motion => arc v g.u) (fun g => label v g.v) ha
    (by norm_num : (0:ℝ) ≤ 1369) hT.sep (fun S hS he => (hT.mono hS).translations (i:=i) (y:=z.2.1)
      (hp z.1.1 (mem_product.mp h₁).1) he (fun g hg => (hf _ (hS hg)).1))).trans
  have h₂ := hd.trans (seg_short hp h₁)
  field_simp
  linarith

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

theorem sq_close {a b : ℝ} (hv : 0 < v) (hr : v ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : |a-b| ≤ 16*v) (ht : a ≤ r*2) :
    |a^2-b^2| ≤ 320*r*v := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg ha hb)]
  have h₁ : a+b ≤ 20*r := by linarith [abs_le.mp hd]
  exact (mul_le_mul h₁ hd (abs_nonneg _) (by linarith)).trans_eq (by ring)

def credit := 5000000000*Beat.score
theorem credit_big : 5000000000 ≤ credit := by
  unfold credit
  linarith [Beat.score_pos]
theorem credit_pos : 0 < credit := lt_of_lt_of_le (by norm_num) credit_big

theorem long_fit (hG : Separated (Z^100)⁻¹ G)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn : P.card ≤ n) (hF : 1 ≤ F) (hZ : 1 ≤ Z)
    (h : Spread P (n*F) (Z^100)⁻¹ 1.75) (hr : (Z^15)⁻¹ ≤ r) :
    ∑ z ∈ ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun z => r < lengthOf z.1 ∧ lengthOf z.1 ≤ r*2),
      bill i (Z^100)⁻¹ G z ≤ credit*(n:ℝ)^4*F^2*(Z^100)⁻¹ := by
  let T := ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun z => r < lengthOf z.1 ∧ lengthOf z.1 ≤ r*2)
  let S := T.filter fun z => ∃ g ∈ G, fits i (Z^100)⁻¹ g z
  have hS : S ⊆ T := filter_subset ..
  have ha : T ⊆ (P ×ˢ P) ×ˢ (P ×ˢ P) := filter_subset ..
  have hz := one_pos.trans_le hZ
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hv : (Z^100)⁻¹ ≤ r :=
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ hZ (by decide : 15 ≤ 100))).trans hr
  have ht : (Z^115)⁻¹ ≤ 320*r*(Z^100)⁻¹ := by
    rw [show (115:ℕ)=15+100 by decide,pow_add,mul_inv]
    gcongr; linarith
  have he (z) (hz : z ∈ S) : |lengthOf z.1^2-lengthOf z.2^2| ≤ 320*r*(Z^100)⁻¹ := by
    obtain ⟨ht,g,hg,hf⟩ := mem_filter.mp hz
    exact sq_close hG.pos hv dist_nonneg dist_nonneg (fit_gap (hG.unit _ hg) hf)
      (mem_filter.mp ht).2.2
  have hh := Beat.proximity hp hn hF hZ h ht (hS.trans ha) he
  rw [← sum_subset hS (f:=bill i (Z^100)⁻¹ G) (by
    intro z hz hn
    have h₀ : (G.filter fun g => fits i (Z^100)⁻¹ g z) = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun g hg => hn (mem_filter.mpr ⟨hz,g,mem_filter.mp hg⟩))
    simp [bill,h₀])]
  apply (sum_le_card_nsmul _ _ (800000/r) (fun z hz =>
    hG.two hp (ha (hS hz)) hr' (mem_filter.mp (hS hz)).2.1.le)).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans
  calc
    _ = 4096000000*Beat.score*(n:ℝ)^4*F^2*(Z^100)⁻¹ := by field_simp; ring
    _ ≤ _ := by have := Beat.score_pos; unfold credit; gcongr; norm_num

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

theorem swap_counts {α β : Type*} (A : Finset α) (B : Finset β) (f : α → β → Prop) :
    (∑ x ∈ A, ((B.filter fun y => f x y).card:ℝ)) =
    ∑ y ∈ B, ((A.filter fun x => f x y).card:ℝ) := by
  simp only [card_filter,Nat.cast_sum]
  rw [sum_comm]

theorem bill_sum (i : Bool) (v : ℝ) (G : Finset Motion) (P : Finset ℂ) :
    ∑ z ∈ (P ×ˢ P) ×ˢ (P ×ˢ P), bill i v G z =
    ∑ g ∈ G, ((reach i P v g).card:ℝ)^2 := by
  unfold bill
  rw [swap_counts]
  refine sum_congr rfl fun g hg => ?_
  let swap (z : Comparison) : Comparison := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  rw [sq,← Nat.cast_mul,← card_product]
  apply congrArg Nat.cast
  apply card_bij' (fun z _ => swap z) (fun z _ => swap z)
  · intro z hz
    simp only [swap,reach,mem_filter,mem_product] at hz ⊢
    unfold fits at *
    tauto
  · intro z hz
    simp only [swap,reach,mem_filter,mem_product] at hz ⊢
    unfold fits at *
    tauto
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

theorem short_first (hG : Separated v G) (hv : v ≤ 1)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hx : x ∈ P) (hn : P.card ≤ n)
    (hH : 0 ≤ H) (hd : ∀ x, ((disk P x (8*v)).card:ℝ) ≤ H) (y : ℂ) :
    ∑ p ∈ P ×ˢ P, bill i v G ((x,y),p) ≤ n * (61000/v*H) := by
  rw [sum_product]
  apply (sum_le_card_nsmul _ _ (61000/v*H) ?_).trans
  · rw [nsmul_eq_mul]
    have := hG.pos
    gcongr
  intro a ha
  let T := G.filter fun g => fuzzy i v g x a
  have ht : T ⊆ G := filter_subset ..
  have he : (T.card:ℝ) ≤ 61000/v :=
    (hG.mono ht).one hv (hp _ hx) (i:=i) (y:=a) (fun _ h => (mem_filter.mp h).2)
  have hs (b : ℂ) : bill i v G ((x,y),(a,b)) = ((T.filter fun g => fuzzy i v g y b).card:ℝ) :=
    by
      unfold bill
      congr 2
      ext g
      simp only [T,mem_filter]
      unfold fits
      tauto
  simp_rw [hs]
  rw [swap_counts]
  refine (sum_le_card_nsmul T _ H ?_).trans ?_
  · intro g hg
    apply le_trans _ (hd (send i g y))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro b hb
    obtain ⟨hb,he⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hb,(norm_sub_rev ..).le.trans he⟩
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right he hH

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

theorem short_bill (hG : Separated v G) (hv : v ≤ 1)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn : P.card ≤ n)
    (hH : 0 ≤ H) (hd : ∀ x, ((disk P x (8*v)).card:ℝ) ≤ H)
    (hr : 0 ≤ r) (he : ∀ x, ((disk P x u).card:ℝ) ≤ r) :
    ∑ z ∈ ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun z => lengthOf z.1 ≤ u), bill i v G z ≤
      n*(r*(n*(61000/v*H))) := by
  have hp' := hG.pos
  rw [sum_filter,sum_product,sum_product]
  refine (sum_le_card_nsmul _ _ (r*(n*(61000/v*H))) ?_).trans ?_
  · intro x hx
    have hs (y : ℂ) : lengthOf (x,y) ≤ u ↔ ‖y-x‖ ≤ u := by
      rw [lengthOf,dist_comm,dist_eq_norm]
    simp only [hs,← ite_sum_zero]
    rw [← sum_filter]
    refine (sum_le_card_nsmul _ _ (n*(61000/v*H)) (fun y _ =>
      short_first hG hv hp hx hn hH hd y)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (he x) (by positivity)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)

theorem spread_inv (hZ : 1 ≤ Z) (hF : 0 ≤ F) (h : Spread P (n*F) (Z^100)⁻¹ 1.75)
    (x : ℂ) (a b : ℕ) (ha : a ≤ 100) (hb : (b:ℝ) ≤ a*1.75) :
    ((disk P x (Z^a)⁻¹).card:ℝ) ≤ n*F*(Z^b)⁻¹ := by
  have hz := one_pos.trans_le hZ
  apply (h x _ (inv_anti₀ (by positivity) (pow_le_pow_right₀ hZ ha))).trans
  rw [inv_rpow (by positivity),← rpow_natCast_mul hz.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact inv_anti₀ (by positivity)
    ((rpow_natCast Z b).symm.le.trans (rpow_le_rpow_of_exponent_le hZ hb))

theorem short_fit (hG : Separated (Z^100)⁻¹ G)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn : P.card ≤ n) (hF : 1 ≤ F) (hZ : 1 ≤ Z)
    (h : Spread P (n*F) (Z^100)⁻¹ 1.75) :
    ∑ z ∈ ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun z => lengthOf z.1 ≤ (Z^15)⁻¹),
      bill i (Z^100)⁻¹ G z ≤ credit*(n:ℝ)^4*F^2*(Z^100)⁻¹ := by
  have hz := one_pos.trans_le hZ
  have hf := one_pos.trans_le hF
  have hd (x) : ((disk P x (8*(Z^100)⁻¹)).card:ℝ) ≤ 64*(n*F*(Z^175)⁻¹) := by
    apply (h x _ (by linarith [hG.pos])).trans
    rw [mul_rpow (by norm_num) hG.pos.le,inv_rpow (by positivity),← rpow_natCast_mul hz.le,
      show (↑(100:ℕ):ℝ)*1.75 = ↑(175:ℕ) by norm_num,rpow_natCast]
    have hh : (8:ℝ)^(1.75:ℝ) ≤ 64 :=
      (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1.75:ℝ) ≤ 2)).trans
        (by norm_num)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity :
      0 ≤ (Z^175)⁻¹)) (by positivity : 0 ≤ (n:ℝ)*F)).trans_eq (by ring)
  have hv := inv_le_one_of_one_le₀ (one_le_pow₀ (n:=100) hZ)
  apply (short_bill hG hv hp hn (by positivity) hd (by positivity)
    (fun x => spread_inv hZ hf.le h x 15 25 (by decide) (by norm_num))).trans
  calc
    _ = 3904000*(n:ℝ)^4*F^2*(Z^100)⁻¹ := by field_simp; ring
    _ ≤ _ := by have := credit_big; gcongr; linarith

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

/-- Approximate matches in motion cells of width 1/R, where R = Z^100. -/
theorem reach_mean (hG : Separated (Z^100)⁻¹ G)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn : P.card ≤ n) (hF : 1 ≤ F) (hZ : 1 ≤ Z)
    (h : Spread P (n*F) (Z^100)⁻¹ 1.75) (hs : Z^15 ≤ n) (i : Bool) :
    ∑ g ∈ G, ((reach i P (Z^100)⁻¹ g).card:ℝ)^2 ≤
      8*L n*(credit*(n:ℝ)^4*F^2*(Z^100)⁻¹) := by
  have hz := one_pos.trans_le hZ
  have hc := credit_pos
  have hn' : 1 ≤ n := by exact_mod_cast (one_le_pow₀ hZ).trans hs
  have ht : 1 ≤ (Z^15)⁻¹*n := (le_inv_mul_iff₀ (by positivity)).mpr (by simpa)
  rw [← bill_sum]
  apply whole_sum (f:=fun z : Comparison => lengthOf z.1) hn' (by positivity) ht (by positivity)
  · exact fun z hz => seg_short hp (mem_product.mp hz).1
  · exact fun _ _ => Nat.cast_nonneg _
  · exact short_fit hG hp hn hF hZ h
  · exact fun r hr => long_fit hG hp hn hF hZ h hr

theorem reach_exact {b : ℂ} (hv : 0 < v) (hg : ‖g.u‖ = 1) (hh : ‖h.u‖ = 1)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (he : tag v g = tag v h)
    (ha : y ∈ P) (hb : b ∈ P)
    (h₁ : label v x = label v y) (h₂ : label v (send i g x) = label v b) :
    (y,b) ∈ reach i P v h := by
  refine mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,?_⟩
  have hc := tag_near i hv hg hh (hp _ ha) he
  have hd := send_dist i hg x y
  rw [dist_eq_norm,dist_eq_norm] at hd
  have h₃ := norm_sub_le_norm_sub_add_norm_sub (send i h y) (send i g y) b
  rw [norm_sub_rev (send i h y) (send i g y)] at h₃
  have h₄ := norm_sub_le_norm_sub_add_norm_sub (send i g y) (send i g x) b
  rw [norm_sub_rev (send i g y) (send i g x),hd] at h₄
  change ‖send i h y - b‖ ≤ 8*v
  linarith [label_diam hv h₁,label_diam hv h₂]

end Erdos89.Spatial

end
