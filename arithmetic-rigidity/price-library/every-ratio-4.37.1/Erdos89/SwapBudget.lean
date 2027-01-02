module

public import Erdos89.PairedCells

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}

def inverse (i : Bool) (g : Motion) (y : ℂ) := twist i (g.u⁻¹ * (y - g.v))
def compose (i : Bool) (g h : Motion) : Motion :=
  ⟨twist i (g.u⁻¹ * h.u),twist i (g.u⁻¹ * (h.v-g.v))⟩

theorem undo (i : Bool) (hg : ‖g.u‖ = 1) (y : ℂ) : inverse i g (send i g y) = y := by
  have hu : g.u ≠ 0 := norm_ne_zero_iff.mp (hg.trans_ne one_ne_zero)
  simp [inverse,send,act,hu]

theorem undo_dist (i : Bool) (hg : ‖g.u‖ = 1) (x y : ℂ) :
    ‖inverse i g x - inverse i g y‖ = ‖x-y‖ := by
  rw [inverse,inverse,← twist_sub,twist_norm,← mul_sub,sub_sub_sub_cancel_right,
    norm_mul,norm_inv,hg,inv_one,one_mul]

theorem compose_eval (i j : Bool) (g h : Motion) (y : ℂ) :
    send (i ^^ j) (compose i g h) y = inverse i g (send j h y) := by
  cases i <;> cases j <;> simp [compose,inverse,send,act,twist] <;> ring

theorem compose_unit (i : Bool) (hg : ‖g.u‖ = 1) (hh : ‖h.u‖ = 1) :
    ‖(compose i g h).u‖ = 1 := by simp [compose,hg,hh]

def alt (j : Bool) (z : Comparison) := move j (opposite z)
def switcher (i j : Bool) (g : Motion) (z : Comparison) := compose i g (alt j z)

theorem send_sub (t : Bool) (h : Motion) (x y : ℂ) :
    send t h x - send t h y = h.u*twist t (x-y) := by
  rw [twist_sub,mul_sub]; simp [send,act]

structure SwapAt (t : Bool) (h : Motion) (p : Segment) : Prop where
  unit : ‖h.u‖ = 1
  ne : p.1 ≠ p.2
  left : send t h p.1 = p.2
  right : send t h p.2 = p.1

theorem Sample.swap (H : Sample P n Z F m i j g A) (hz : z ∈ A) :
    SwapAt (i ^^ j) (switcher i j g z) z.1 := by
  have h₁ : send i g z.1.1 = z.2.1 := (H.fixed z hz) ▸ send_fst i z
  have h₂ : send i g z.1.2 = z.2.2 := (H.fixed z hz) ▸ send_snd i (H.good hz)
  have h₃ : send j (alt j z) z.1.1 = z.2.2 := send_fst j (opposite z)
  have h₄ : send j (alt j z) z.1.2 = z.2.1 := send_snd j (opposite_mem (H.good hz))
  refine ⟨compose_unit _ H.unit (unit_move _ (opposite_mem (H.good hz))),
    (mem_offDiag.mp (mem_comparisons.mp (H.good hz)).1).2.2,?_,?_⟩
  · rw [switcher,compose_eval,h₃,← h₂,undo i H.unit]
  rw [switcher,compose_eval,h₄,← h₁,undo i H.unit]

namespace SwapAt
variable (H : SwapAt t h p)
include H

theorem reverse : h.u*twist t (vec p) = -vec p := by
  rw [vec,← send_sub,H.left,H.right,neg_sub]

theorem direct (ht : t = false) : h.u = -1 := by
  have hv : vec p ≠ 0 := sub_ne_zero.mpr H.ne.symm
  have hh := H.reverse
  rw [ht] at hh
  apply mul_right_cancel₀ hv
  exact (show h.u*vec p = -vec p from hh).trans (by ring)

theorem involutive (x : ℂ) : send t h (send t h x) = x := by
  have hu : h.u*twist t h.u = 1 := by
    cases t
    · rw [H.direct rfl]; simp [twist]
    exact unit_eq H.unit
  have he (a b : ℂ) : twist t (a*b) = twist t a * twist t b := by
    cases t <;> simp [twist]
  have hf := send_sub t h (send t h x) (send t h p.1)
  rw [send_sub t h x p.1,he,twist_twice,← mul_assoc,hu,one_mul,H.left,H.right] at hf
  exact sub_left_inj.mp hf

end SwapAt

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}

def err (t : Bool) (g : Motion) (x : ℂ) := g.u * twist t x - x

theorem err_linear (t : Bool) (g : Motion) (x : ℂ) :
    err t g x = x.re*err t g 1 + x.im*err t g Complex.I := by
  have he : x = (x.re:ℂ)+x.im*Complex.I := (Complex.re_add_im x).symm
  cases t
  · simp [err,twist]
    linear_combination (g.u-1)*he
  simp [err,twist]
  have he' := congrArg (starRingEnd ℂ) he
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I] at he'
  linear_combination g.u*he' - he

theorem err_le (hg : ‖g.u‖ = 1) (x : ℂ) :
    ‖err t g x‖ ≤ 2*‖x‖ :=
  (norm_sub_le ..).trans (by rw [norm_mul,twist_norm,hg]; linarith)

theorem err_large (H : SwapAt t g p) :
    1 ≤ ‖err t g 1‖ ∨ 1 ≤ ‖err t g Complex.I‖ := by
  cases t
  · left
    rw [err,H.direct rfl]
    norm_num [twist,show (-1:ℂ)-1 = -2 by ring]
  have e : err true g 1 + err true g Complex.I / Complex.I = -2 := by
    simp [err,twist]
    field_simp; ring_nf; rw [Complex.I_sq]; ring
  have hh := norm_add_le (err true g 1) (err true g Complex.I / Complex.I)
  rw [e,norm_div,Complex.norm_I,div_one,norm_neg] at hh
  norm_num at hh
  by_cases hl : 1 ≤ ‖err true g 1‖
  · exact Or.inl hl
  exact Or.inr (by linarith)

theorem thin_axis (H : SwapAt t g p) (hu : 0 < u) :
    ∃ f : ℂ → ℝ, (∀ x : ℂ, |f x| ≤ ‖x‖) ∧
      ∀ x y, ‖send t g x-x‖ ≤ 2*u → ‖send t g y-y‖ ≤ 2*u →
        |f x-f y| ≤ u → ‖x-y‖ ≤ 7*u := by
  have h₀ (x y : ℂ) (hx : ‖send t g x-x‖ ≤ 2*u) (hy : ‖send t g y-y‖ ≤ 2*u) :
      ‖(x-y).re*err t g 1 + (x-y).im*err t g Complex.I‖ ≤ 4*u := by
    rw [← err_linear,err,← send_sub,show send t g x-send t g y-(x-y) =
      (send t g x-x)-(send t g y-y) by ring]
    exact (norm_sub_le ..).trans (by linarith)
  have h₁ : ‖err t g 1‖ ≤ 2 := by simpa using err_le (t:=t) H.unit 1
  have h₂ : ‖err t g Complex.I‖ ≤ 2 := by simpa using err_le (t:=t) H.unit Complex.I
  have help (a b z : ℂ) (ha : 1 ≤ ‖a‖) (hb : ‖b‖ ≤ 2) (s r : ℝ)
      (hs : |s| ≤ u) (hz : ‖z‖ ≤ |r|+|s|) (he : ‖r*a + s*b‖ ≤ 4*u) :
      ‖z‖ ≤ 7*u := by
    have hh := norm_sub_le (r*a+s*b) (s*b)
    rw [add_sub_cancel_right,norm_mul,norm_mul (s:ℂ),Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs] at hh
    linarith [mul_le_mul hs hb (norm_nonneg _) hu.le,
      le_mul_of_one_le_right (abs_nonneg r) ha]
  rcases err_large H with h|h
  · refine ⟨Complex.im,Complex.abs_im_le_norm,fun x y hx hy hs => ?_⟩
    exact help _ _ _ h h₂ (x-y).im (x-y).re hs
      (Complex.norm_le_abs_re_add_abs_im _) (h₀ x y hx hy)
  refine ⟨Complex.re,Complex.abs_re_le_norm,fun x y hx hy hs => ?_⟩
  apply help _ _ _ h h₁ (x-y).re (x-y).im hs
  · rw [add_comm]; exact Complex.norm_le_abs_re_add_abs_im _
  rw [add_comm]; exact h₀ x y hx hy

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}

def still (P : Finset ℂ) (t : Bool) (g : Motion) (u : ℝ) :=
  P.filter fun x => ‖send t g x-x‖ ≤ u

theorem still_count (H : SwapAt t g p) (hu : 0 < u) (hu' : u ≤ 1)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hd : ∀ x, ((disk P x (7*u)).card:ℝ) ≤ M) (hm : 0 ≤ M) :
    ((still P t g (2*u)).card:ℝ) ≤ 7/u*M := by
  obtain ⟨f,hf,he⟩ := thin_axis H hu
  let T := still P t g (2*u)
  let idx (x) := ⌊f x/u⌋
  have hh (x) (hx : x ∈ T) : -1/u-1 ≤ (idx x:ℝ) ∧ (idx x:ℝ) ≤ 1/u := by
    have ht := abs_le.mp ((hf x).trans (hp _ (mem_filter.mp hx).1))
    have h₁ := div_le_div_of_nonneg_right ht.1 hu.le
    have h₂ := div_le_div_of_nonneg_right ht.2 hu.le
    unfold idx
    constructor <;> linarith [Int.floor_le (f x/u),Int.lt_floor_add_one (f x/u)]
  have hn : 1 ≤ 1/u := (one_le_div hu).mpr hu'
  have ht : ((T.image idx).card:ℝ) ≤ 7/u := by
    apply le_trans (b:=2*(2/u+1)+1)
    · apply index_card (by positivity)
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      rw [Int.cast_sub,abs_le]
      have hh' : 2/u = 1/u+1/u := by ring
      have hx' := hh x hx
      have hy' := hh y hy
      rw [neg_div] at hx' hy'
      rw [hh']
      constructor <;> linarith [hx'.1,hx'.2,hy'.1,hy'.2]
    field_simp; linarith
  apply occupancy ht hm
  intro x hx
  apply le_trans _ (hd x)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  obtain ⟨hy,hi⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨(mem_filter.mp hy).1,he y x (mem_filter.mp hy).2 (mem_filter.mp hx).2 ?_⟩
  have h₁ := Int.floor_le (f y/u)
  have h₂ := Int.lt_floor_add_one (f y/u)
  unfold idx at hi
  rw [hi] at h₁ h₂
  rw [abs_le]
  have h₃ := Int.floor_le (f x/u)
  have h₄ := Int.lt_floor_add_one (f x/u)
  constructor <;> linarith [(le_div_iff₀ hu).mp h₁,(div_lt_iff₀ hu).mp h₂,
    (le_div_iff₀ hu).mp h₃,(div_lt_iff₀ hu).mp h₄]

def loose (F : ℝ) := (F^600)⁻¹

theorem Traffic.loose_bounds (ht : Traffic P n Z F) (hz : F^400 ≤ Z) :
    4*(Z^100)⁻¹ ≤ loose F ∧ loose F ≤ 1 := by
  have hf : 1 ≤ F := by linarith [ht.wide]
  have hp := ht.Fpos
  have h₀ := ht.pos
  refine ⟨?_,inv_le_one_of_one_le₀ (one_le_pow₀ hf)⟩
  unfold loose
  field_simp
  calc
    _ ≤ F*F^600 := by
      have hx : 4 ≤ F := by linarith [ht.wide]
      gcongr
    _ ≤ (F^400)^100 := by rw [← pow_succ',← pow_mul]; exact pow_le_pow_right₀ hf (by decide)
    _ ≤ _ := by gcongr

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}

theorem Cluster.lift_labels (ht : Cluster P n Z F m)
    {S : Finset Label} (hs : S ⊆ labels P (Z^100)⁻¹)
    (hd : ∀ x ∈ P, label (Z^100)⁻¹ x ∈ S → x ∈ E) :
    S.card*(n/(m*F^48):ℝ) ≤ E.card := by
  let v := (Z^100)⁻¹
  rw [← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum fun a ha => (ht.bounds _ (hs ha)).1).trans
  unfold people piece
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  have hf : ∀ x ∈ P.filter (fun x => label v x ∈ S), label v x ∈ S :=
    fun _ h => (mem_filter.mp h).2
  apply le_trans _ (card_le_card (show P.filter (fun x => label v x ∈ S) ⊆ E from
    fun _ h => hd _ (mem_filter.mp h).1 (mem_filter.mp h).2))
  rw [card_eq_sum_card_fiberwise hf]
  exact sum_le_sum fun a ha => card_le_card fun x hx => mem_filter.mpr
    ⟨mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.symm ▸ ha⟩,(mem_filter.mp hx).2⟩

theorem Cluster.still_small (ht : Cluster P n Z F m) (hz : F^400 ≤ Z) (H : SwapAt t g p) :
    ((labels (still P t g (loose F)) (Z^100)⁻¹).card:ℝ) ≤ m/F^63 := by
  have hv := ht.tiny
  have hf := ht.Fpos
  have hn := ht.npos
  have hm := one_pos.trans_le ht.min
  have hu : 0 < loose F := by unfold loose; positivity
  obtain ⟨hle,hu'⟩ := ht.loose_bounds hz
  let T := labels (still P t g (loose F)) (Z^100)⁻¹
  have he : T ⊆ labels P (Z^100)⁻¹ := image_mono _ (filter_subset ..)
  have hd (x) (hx : x ∈ P) (hs : label (Z^100)⁻¹ x ∈ T) : x ∈ still P t g (2*loose F) := by
    obtain ⟨y,hy,e⟩ := mem_image.mp hs
    have hh := label_diam hv e
    have hw := (mem_filter.mp hy).2
    have ht' := send_dist t H.unit x y
    rw [dist_eq_norm,dist_eq_norm,norm_sub_rev x y] at ht'
    exact mem_filter.mpr ⟨hx,by
      linarith [norm_sub_le_norm_sub_add_norm_sub (send t g x) (send t g y) x,
        norm_sub_le_norm_sub_add_norm_sub (send t g y) y x]⟩
  have hs (x) : ((disk P x (7*loose F)).card:ℝ) ≤ n*F*(49*(F^1050)⁻¹) := by
    apply (ht.spread _ _ (by linarith : (Z^100)⁻¹ ≤ 7*loose F)).trans
    unfold loose at hu ⊢
    rw [mul_rpow (by norm_num) hu.le,inv_rpow (by positivity),← rpow_natCast_mul hf.le,
      show (↑(600:ℕ):ℝ)*1.75 = ↑(1050:ℕ) by norm_num,rpow_natCast]
    have h₁ : (7:ℝ)^(1.75:ℝ) ≤ 49 :=
      (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1.75:ℝ) ≤ 2)).trans
        (by norm_num)
    gcongr
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)/(m*F^48) by positivity)
  apply (ht.lift_labels he hd).trans
  apply (still_count H hu hu' ht.unit hs (by positivity)).trans
  unfold loose
  field_simp
  have h₂ : F^2 ≤ F^338 := pow_le_pow_right₀ (by linarith [ht.wide]) (by decide)
  nlinarith [ht.wide]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}

def residual (t : Bool) (a x : ℂ) := a * twist t x + x

theorem residual_gap {a b : ℂ} (t : Bool) (x : ℂ) :
    ‖a-b‖*‖x‖ ≤ ‖residual t a x‖+‖residual t b x‖ := by
  rw [← twist_norm t x,← norm_mul,sub_mul]
  simpa only [residual,add_sub_add_right_eq_sub] using
    norm_sub_le (residual t a x) (residual t b x)

theorem residual_lip {a : ℂ} (ha : ‖a‖ = 1) (t : Bool) (x y : ℂ) :
    ‖residual t a x‖ ≤ ‖residual t a y‖ + 2*‖x-y‖ := by
  have he : residual t a x = residual t a y + (a*twist t (x-y)+(x-y)) := by
    rw [residual,residual,twist_sub]; ring
  rw [he]
  apply (norm_add_le ..).trans
  exact add_le_add le_rfl ((norm_add_le ..).trans (by rw [norm_mul,ha,twist_norm]; linarith))

theorem residual_add (t : Bool) (a x y : ℂ) :
    residual t a (x-y) = residual t a x - residual t a y := by
  rw [residual,residual,residual,twist_sub]; ring

theorem SwapAt.res (H : SwapAt t h p) : residual t h.u (vec p) = 0 := by
  rw [residual,H.reverse,neg_add_cancel]

theorem SwapAt.res_any (H : SwapAt t h p) (x : ℂ) :
    residual t h.u (send t h x-x) = 0 := by
  rw [residual,← send_sub,H.involutive]; ring

theorem common_arc {q : Segment} (H : SwapAt t g p) (H' : SwapAt t h q)
    (hx : ‖send t g x-x‖ ≥ loose F)
    (h₁ : ‖x-y‖ ≤ 2*v) (h₂ : ‖send t g x-send t h y‖ ≤ 2*v) (hf : 0 < F) :
    ‖g.u-h.u‖ ≤ 8*F^600*v := by
  let a := send t g x-x
  let b := send t h y-y
  have hd : ‖a-b‖ ≤ 4*v := by
    rw [show a-b = (send t g x-send t h y)-(x-y) by unfold a b; ring]
    exact (norm_sub_le ..).trans (by linarith)
  have he := residual_gap (a:=g.u) (b:=h.u) t a
  have hh := residual_lip H'.unit t a b
  have ha : residual t g.u a = 0 := H.res_any x
  have hb : residual t h.u b = 0 := H'.res_any y
  rw [ha,norm_zero] at he
  rw [hb,norm_zero] at hh
  have hw : ‖g.u-h.u‖*loose F ≤ 8*v :=
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans (by change ‖g.u-h.u‖*‖a‖ ≤ _; linarith)
  unfold loose at hw
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hw
  exact hw.trans_eq (by ring)

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}

def stamp (i j : Bool) (g : Motion) (v : ℝ) (z : Comparison) := tag v (switcher i j g z)

def witness (i j : Bool) (g : Motion) (F v : ℝ) (P : Finset ℂ)
    (z : Comparison) (l : Link) : Prop :=
  ∃ x ∈ dom j P (alt j z), mark j v (alt j z) x = l ∧
    loose F ≤ ‖send (i ^^ j) (switcher i j g z) x - x‖

theorem Sample.many_witness (H : Sample P n Z F m i j g A) (ht : Cluster P n Z F m)
    (hz : F^400 ≤ Z) (h : z ∈ A) :
    m/F^63 ≤ (((labels P (Z^100)⁻¹ ×ˢ labels P (Z^100)⁻¹).filter
      (witness i j g F (Z^100)⁻¹ P z)).card:ℝ) := by
  let v := (Z^100)⁻¹
  let U := labels (dom j P (alt j z)) v
  let T := labels (still P (i ^^ j) (switcher i j g z) (loose F)) v
  let B := (labels P v ×ˢ labels P v).filter (witness i j g F v P z)
  have hu : U ⊆ T ∪ B.image Prod.fst := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have hm := (mem_filter.mp hx).1
    by_cases he : ‖send (i ^^ j) (switcher i j g z) x - x‖ ≤ loose F
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hm,he⟩))
    refine mem_union_right _ (mem_image.mpr ⟨mark j v (alt j z) x,?_,rfl⟩)
    exact mem_filter.mpr ⟨link_mem (mem_image_of_mem _ hx),x,hx,rfl,(not_le.mp he).le⟩
  have hh : (U.card:ℝ) ≤ (T.card:ℝ)+(B.card:ℝ) := by
    exact_mod_cast (card_le_card hu).trans ((card_union_le ..).trans (Nat.add_le_add_left
      card_image_le _))
  have ha : m/F^62 ≤ U.card :=
    ht.sites (unit_move _ (opposite_mem (H.good h))) (H.other z h)
  have he : (T.card:ℝ) ≤ m/F^63 := ht.still_small hz (H.swap h)
  have hm := one_pos.trans_le ht.min
  have hf := ht.Fpos
  have hb : 2*(m/F^63) ≤ m/F^62 := by field_simp; linarith [ht.wide]
  change _ ≤ (B.card:ℝ)
  linarith

theorem witness_close {l : Link} (hg : ‖g.u‖ = 1) (hv : 0 < v)
    (ha : witness i j g F v P z l) (hb : witness i j g F v P z' l) :
    ∃ x ∈ P, ∃ y ∈ P, ‖x-y‖ ≤ 2*v ∧
      ‖send (i ^^ j) (switcher i j g z) x-send (i ^^ j) (switcher i j g z') y‖ ≤ 2*v ∧
      loose F ≤ ‖send (i ^^ j) (switcher i j g z) x - x‖ := by
  obtain ⟨x,hx,he,hd⟩ := ha
  obtain ⟨y,hy,hf,_⟩ := hb
  have h := he.trans hf.symm
  refine ⟨x,(mem_filter.mp hx).1,y,(mem_filter.mp hy).1,
    label_diam hv (congrArg Prod.fst h),?_,hd⟩
  rw [switcher,switcher,compose_eval,compose_eval,undo_dist i hg]
  exact label_diam hv (congrArg Prod.snd h)

theorem small_v (hx : ‖x‖ ≤ 1) (hh : ‖h.u‖ = 1)
    (h₁ : ‖x-y‖ ≤ 2*v) (h₂ : ‖send t g x-send t h y‖ ≤ 2*v) (hu : ‖g.u-h.u‖ ≤ v) :
    ‖g.v-h.v‖ ≤ 5*v := by
  have ha : ‖(g.u-h.u)*twist t x‖ ≤ v := by
    rw [norm_mul,twist_norm]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans hu
  have hb : ‖h.u*twist t (x-y)‖ ≤ 2*v := by
    rw [norm_mul,twist_norm,hh,one_mul]
    exact h₁
  rw [show g.v-h.v = (send t g x-send t h y)-(g.u-h.u)*twist t x-h.u*twist t (x-y) by
      rw [twist_sub]; unfold send act; ring]
  exact (norm_sub_le ..).trans (by linarith [norm_sub_le (send t g x-send t h y) ((g.u-h.u)*twist t x)])

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}

theorem pay_count {α β γ : Type*} [DecidableEq γ] (A : Finset α) (I : Finset β)
    (f : α → γ) (p : α → β → Prop) (B C : ℝ)
    (hb : ∀ x ∈ A, B ≤ ((I.filter (p x)).card:ℝ))
    (hc : ∀ y ∈ I, ∀ T ⊆ A, Set.InjOn f T → (∀ x ∈ T, p x y) → (T.card:ℝ) ≤ C) :
    (A.image f).card * B ≤ I.card*C := by
  obtain ⟨D,hd,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn (f:=f) (A : Set α) (A.image f)
    (fun _ h => by simpa using h)
  rw [← he,card_image_iff.mpr hi,← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum fun _ h => hb _ (hd h)).trans
  rw [swap_counts,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun y hy => hc y hy _ (fun _ h => hd (mem_filter.mp h).1)
    (hi.mono (filter_subset ..)) (fun _ h => (mem_filter.mp h).2)

theorem Sample.witness_count (H : Sample P n Z F m i j g A) (ht : Cluster P n Z F m)
    {l : Link} (hd : D ⊆ A) (hi : Set.InjOn (stamp i j g (Z^100)⁻¹) D)
    (ha : ∀ z ∈ D, witness i j g F (Z^100)⁻¹ P z l) :
    (D.card:ℝ) ≤ F^605 := by
  let v := (Z^100)⁻¹
  let f := switcher i j g
  let a (z) := arc v (f z).u
  let b (z) := label v (f z).v
  have hv := ht.tiny
  have hf := ht.Fpos
  have hc : ((D.image a).card:ℝ) ≤ 16*(8*F^600)+12 := by
    apply arc_size _ hv (by positivity)
    intro z hz w hw
    obtain ⟨x,_,y,_,hx,hy,hs⟩ := witness_close H.unit hv (ha _ hz) (ha _ hw)
    exact common_arc (H.swap (hd hz)) (H.swap (hd hw)) hs hx hy hf
  apply (two_images (T:=D) a b hc (by norm_num : (0:ℝ) ≤ 169) hi ?_).trans
  · have h₀ : 1 ≤ F^600 := one_le_pow₀ (by linarith [ht.wide])
    have h₁ : 100^5 ≤ F^5 := pow_le_pow_left₀ (by norm_num) ht.wide _
    rw [show (605:ℕ)=600+5 by decide,pow_add]
    linarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ F^600 by positivity)]
  intro T hT he
  apply (cells_few (T:=T) (m:=5) (fun z => (f z).v) hv ?_).trans (by norm_num)
  intro z hz w hw
  obtain ⟨x,hx,y,hy,h₁,h₂,_⟩ := witness_close H.unit hv (ha _ (hT hz)) (ha _ (hT hw))
  have hu := (H.swap (hd (hT hz))).unit
  have hu' := (H.swap (hd (hT hw))).unit
  norm_num
  exact small_v (ht.unit _ hx) hu' h₁ h₂ (arc_diam hv hu hu' (he _ hz _ hw))

theorem Sample.stamps (H : Sample P n Z F m i j g A) (ht : Cluster P n Z F m)
    (hz : F^400 ≤ Z) :
    ((A.image (stamp i j g (Z^100)⁻¹)).card:ℝ) ≤ m*F^800 := by
  let L := labels P (Z^100)⁻¹
  have hf := ht.Fpos
  have hm := one_pos.trans_le ht.min
  have hc := pay_count A (L ×ˢ L) (stamp i j g (Z^100)⁻¹)
    (witness i j g F (Z^100)⁻¹ P) (m/F^63) (F^605)
    (fun _ h => H.many_witness ht hz h) (fun _ _ _ hd hi ha => H.witness_count ht hd hi ha)
  rw [card_product,Nat.cast_mul] at hc
  apply le_of_mul_le_mul_right _ (show 0 < m/F^63 by positivity)
  apply hc.trans
  have h₁ : (L.card:ℝ) ≤ m*F^48 := ht.label_cap
  calc
    _ ≤ m*F^48*(m*F^48)*F^605 := by gcongr
    _ ≤ _ := by
      field_simp
      exact one_le_pow₀ (by linarith [ht.wide])

end Erdos89.Spatial

end
