module

public import Erdos89.OppositeCount
public import Erdos89.Dyadic

@[expose] public section

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

def twist (i : Bool) (x : ℂ) := if i then conj x else x

@[simp] theorem twist_twice (i : Bool) (x : ℂ) : twist i (twist i x) = x := by
  cases i <;> simp [twist]

@[simp] theorem twist_neg (i : Bool) (x : ℂ) : twist (!i) x = conj (twist i x) := by
  cases i <;> simp [twist]

@[simp] theorem twist_norm (i : Bool) (x : ℂ) : ‖twist i x‖ = ‖x‖ := by
  cases i <;> simp [twist]

theorem twist_sub (i : Bool) (x y : ℂ) : twist i (x-y) = twist i x - twist i y := by
  cases i <;> simp [twist]

theorem twist_iso (i : Bool) : Isometry (twist i) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,← twist_sub,twist_norm,dist_eq_norm]

def reflect (i : Bool) (v : Segment) : Segment := (twist i v.1,twist i v.2)
def orient (i : Bool) (r : Comparison) : Comparison := (reflect i r.1,r.2)
def move (i : Bool) (r : Comparison) : Motion := ofPair (orient i r)
def send (i : Bool) (g : Motion) (x : ℂ) := g.act (twist i x)
def pool (i : Bool) (P : Finset ℂ) := P ∪ P.image (twist i)
def dom (i : Bool) (P : Finset ℂ) (g : Motion) := P.filter fun z => send i g z ∈ P
def freq (i : Bool) (P : Finset ℂ) (g : Motion) := (dom i P g).card
abbrev All (P : Finset ℂ) := comparisons P.offDiag lengthOf

@[simp] theorem send_dist (i : Bool) {g : Motion} (h : ‖g.u‖ = 1) (x y : ℂ) :
    dist (send i g x) (send i g y) = dist x y :=
  ((Motion.isometry h).comp (twist_iso i)).dist_eq .. 

theorem orient_inj (i : Bool) : Function.Injective (orient i) :=
  Function.LeftInverse.injective (g := orient i) (fun r => by simp [orient,reflect])

theorem orient_mem (i : Bool) (hr : r ∈ All P) : orient i r ∈ All (pool i P) := by
  obtain ⟨hs,ht,he⟩ := mem_comparisons.mp hr
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hs
  refine mem_comparisons.mpr ⟨mem_offDiag.mpr ⟨mem_union_right _ (mem_image_of_mem _ hx),
    mem_union_right _ (mem_image_of_mem _ hy),(twist_iso i).injective.ne hne⟩,
    offDiag_mono (subset_union_left) ht,((twist_iso i).dist_eq ..).trans he⟩

theorem unit_move (i : Bool) (hr : r ∈ All P) : ‖(move i r).u‖ = 1 :=
  Motion.unit (orient_mem i hr)

theorem send_fst (i : Bool) (r : Comparison) : send i (move i r) r.1.1 = r.2.1 :=
  Motion.first (orient i r)

theorem send_snd (i : Bool) (hr : r ∈ All P) : send i (move i r) r.1.2 = r.2.2 :=
  Motion.second (vec_ne_zero (mem_comparisons.mp (orient_mem i hr)).1)

theorem fst_mem (i : Bool) (hr : r ∈ All P) : r.1.1 ∈ dom i P (move i r) :=
  mem_filter.mpr ⟨(mem_offDiag.mp (mem_comparisons.mp hr).1).1,by
    rw [send_fst]; exact (mem_offDiag.mp (mem_comparisons.mp hr).2.1).1⟩

theorem snd_mem (i : Bool) (hr : r ∈ All P) : r.1.2 ∈ dom i P (move i r) :=
  mem_filter.mpr ⟨(mem_offDiag.mp (mem_comparisons.mp hr).1).2.1,by
    rw [send_snd i hr]; exact (mem_offDiag.mp (mem_comparisons.mp hr).2.1).2.1⟩

theorem freq_two (i : Bool) (hr : r ∈ All P) : 2 ≤ freq i P (move i r) :=
  one_lt_card.mpr ⟨_,fst_mem i hr,_,snd_mem i hr,(mem_offDiag.mp (mem_comparisons.mp hr).1).2.2⟩

theorem freq_le (i : Bool) (P : Finset ℂ) (g : Motion) :
    freq i P g ≤ k (pool i P) g := by
  apply card_le_card_of_injOn (twist i) _ (twist_iso i).injective.injOn
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact mem_domain.mpr ⟨mem_union_right _ (mem_image_of_mem _ a),mem_union_left _ b⟩

theorem pool_size (i : Bool) (P : Finset ℂ) : (pool i P).card ≤ 2*P.card :=
  (card_union_le ..).trans ((Nat.add_le_add_left card_image_le _).trans_eq (two_mul _).symm)

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

def alpha (t : ℝ) : ℂ := 1 + t * Complex.I
@[simp] theorem alpha_re (t : ℝ) : (alpha t).re = 1 := by simp [alpha]
@[simp] theorem alpha_im (t : ℝ) : (alpha t).im = t := by simp [alpha]
def Here (s : ℂ) (g : Motion) : Prop :=
  ∃ t : ℝ, |t| ≤ 1 ∧ alpha t * g.u = s * conj (alpha t)

theorem here_of_pos {u : ℂ} (hu : ‖u‖ = 1) (h : 0 ≤ u.re) :
    ∃ t : ℝ, |t| ≤ 1 ∧ alpha t * u = conj (alpha t) := by
  have hp : 0 < 1+u.re := by linarith
  have he : u.re*u.re + u.im*u.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hu,one_pow]
  refine ⟨-u.im/(1+u.re),?_,?_⟩
  · rw [abs_div,abs_neg,abs_of_pos hp,div_le_iff₀ hp]
    linarith [Complex.abs_im_le_norm u]
  · apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,alpha_re,alpha_im,Complex.conj_re,Complex.conj_im] <;> field_simp <;> nlinarith only [he]

theorem charts (g : Motion) (hu : ‖g.u‖ = 1) : Here 1 g ∨ Here (-1) g := by
  rcases le_total 0 g.u.re with h|h
  · left
    simpa [Here] using here_of_pos hu h
  · obtain ⟨t,ht,he⟩ := here_of_pos (u := -g.u) (by simpa using hu) (by simpa)
    exact .inr ⟨t,ht,by linear_combination -he⟩

def par (s : ℂ) (g : Motion) : ℝ := if h : Here s g then h.choose else 0

theorem par_spec (h : Here s g) :
    |par s g| ≤ 1 ∧ alpha (par s g) * g.u = s * conj (alpha (par s g)) := by
  rw [par,dif_pos h]
  exact h.choose_spec

def pack (t : ℝ) (x : ℂ) : V := ![t,x.re,x.im]
def read (p : V) : ℂ := ⟨p 1,p 2⟩
def loc (s : ℂ) (g : Motion) := pack (par s g) (alpha (par s g)*g.v)
@[simp] theorem read_pack (t : ℝ) (x : ℂ) : read (pack t x) = x := rfl
@[simp] theorem head_pack (t : ℝ) (x : ℂ) : pack t x 0 = t := rfl

theorem unpack (p : V) : pack (p 0) (read p) = p := by
  ext j
  fin_cases j <;> rfl

theorem alpha_one (t : ℝ) : 1 ≤ ‖alpha t‖ :=
  le_trans (by simp [alpha]) (Complex.abs_re_le_norm (alpha t))

theorem alpha_ne (t : ℝ) : alpha t ≠ 0 :=
  norm_ne_zero_iff.mp (zero_lt_one.trans_le (alpha_one _)).ne'

theorem loc_inj (hg : Here s g) (hh : Here s h) (he : loc s g = loc s h) : g = h := by
  have et : par s g = par s h := congrFun he 0
  have ev := congrArg read he
  rw [loc,loc,read_pack,read_pack,et] at ev
  have eu := (par_spec hg).2
  rw [et,← (par_spec hh).2] at eu
  have hu := mul_left_cancel₀ (alpha_ne _) eu
  have hv := mul_left_cancel₀ (alpha_ne _) ev
  cases g; cases h; congr

theorem alpha_send (hg : Here s g) (x : ℂ) :
    alpha (par s g)*g.act x = alpha (par s g)*g.v + s*conj (alpha (par s g))*x := by
  rw [act,mul_add,← mul_assoc,(par_spec hg).2,add_comm]

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

theorem loc_le (hg : Here s g) (hv : ‖g.v‖ ≤ 2) : ‖loc s g‖ ≤ 10 := by
  have ht := (par_spec hg).1
  have hc : ‖alpha (par s g)‖ ≤ 2 := by
    linarith [show ‖alpha (par s g)‖ ≤ 1 + |par s g| by
      simpa using Complex.norm_le_abs_re_add_abs_im (alpha (par s g))]
  have hw : ‖alpha (par s g)*g.v‖ ≤ 4 := by
    rw [norm_mul]
    exact (mul_le_mul hc hv (norm_nonneg _) (by norm_num)).trans (by norm_num)
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro j
  rw [Real.norm_eq_abs]
  fin_cases j
  · exact ht.trans (by norm_num)
  · exact (Complex.abs_re_le_norm _).trans (hw.trans (by norm_num))
  · exact (Complex.abs_im_le_norm _).trans (hw.trans (by norm_num))

theorem shift_le (i : Bool) (hr : r ∈ All P)
    (hp : ∀ y ∈ P, ‖y‖ ≤ 1) : ‖(move i r).v‖ ≤ 2 := by
  change ‖r.2.1 - (move i r).u * twist i r.1.1‖ ≤ 2
  apply (norm_sub_le ..).trans
  rw [norm_mul,unit_move i hr,one_mul,twist_norm]
  linarith [hp _ (mem_offDiag.mp (mem_comparisons.mp hr).1).1,
    hp _ (mem_offDiag.mp (mem_comparisons.mp hr).2.1).1]

theorem norm_read (z : V) : ‖read z‖ ≤ 2*‖z‖ := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [two_mul]
  exact add_le_add (norm_le_pi_norm z 1) (norm_le_pi_norm z 2)

theorem near {a : ℝ} (hg : Here s g) (hh : Here s h)
    (hs : ‖s‖ = 1) (hu : ‖h.u‖ = 1) (hv : ‖h.v‖ ≤ 2)
    (he : ‖loc s g - loc s h‖ ≤ a) (hx : ‖x‖ ≤ 1) :
    ‖g.act x - h.act x‖ ≤ 6*a := by
  have ht : ‖alpha (par s g) - alpha (par s h)‖ ≤ a := by
    rw [alpha,alpha,add_sub_add_left_eq_sub,← sub_mul,norm_mul,Complex.norm_I,mul_one,
      ← Complex.ofReal_sub,Complex.norm_real]
    exact (norm_le_pi_norm (loc s g - loc s h) 0).trans he
  have hr : ‖alpha (par s g)*g.v - alpha (par s h)*h.v‖ ≤ 2*a := by
    have hw := (norm_read _).trans (mul_le_mul_of_nonneg_left he (by norm_num))
    exact hw
  have hy : ‖h.act x‖ ≤ 3 := by
    apply (norm_add_le ..).trans
    rw [norm_mul,hu,one_mul]
    linarith
  have ha := (norm_nonneg _).trans he
  apply (le_mul_of_one_le_left (norm_nonneg _) (alpha_one (par s g))).trans
  rw [← norm_mul,show alpha (par s g) * (g.act x - h.act x) =
      (alpha (par s g)*g.v - alpha (par s h)*h.v) +
      s * conj (alpha (par s g)-alpha (par s h)) * x -
      (alpha (par s g)-alpha (par s h))*h.act x by
    rw [map_sub]
    linear_combination alpha_send hg x - alpha_send hh x]
  apply (norm_sub_le ..).trans
  apply (add_le_add_left (norm_add_le ..) _).trans
  simp only [norm_mul,hs,Complex.norm_conj,one_mul]
  nlinarith [norm_nonneg (alpha (par s g) - alpha (par s h))]

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

def ray (i : Bool) (s : ℂ) (p : Segment) : Ray where
  b := pack 0 (p.2 - s*twist i p.1)
  v := pack 1 (Complex.I * (p.2 + s*twist i p.1))
  zero := rfl
  one := rfl

theorem ray_inj (i : Bool) (hs : ‖s‖ = 1) : Function.Injective (ray i s) := by
  intro p q he
  have h₁ : p.2 - s*twist i p.1 = q.2 - s*twist i q.1 :=
    congrArg (fun r : Ray => read r.b) he
  have h₂ := mul_left_cancel₀ Complex.I_ne_zero
    (show Complex.I * (p.2 + s*twist i p.1) = Complex.I * (q.2 + s*twist i q.1) from
      congrArg (fun r : Ray => read r.v) he)
  refine Prod.ext ((twist_iso i).injective (mul_left_cancel₀
    (norm_ne_zero_iff.mp (hs.trans_ne one_ne_zero)) ?_)) ?_
  · linear_combination h₂ / 2 - h₁ / 2
  · linear_combination h₂ / 2 + h₁ / 2

theorem ray_at (i : Bool) (s : ℂ) (p : Segment) (t : ℝ) :
    read ((ray i s p).atT t) = alpha t * p.2 - s * conj (alpha t) * twist i p.1 := by
  have eq : read ((ray i s p).atT t) = p.2 - s*twist i p.1 +
      t*(Complex.I*(p.2 + s*twist i p.1)) := by
    apply Complex.ext <;>
      simp [Wall.Ray.atT,ray,read,pack,Complex.mul_re,Complex.mul_im]
  rw [eq]
  simp only [alpha,map_add,map_one,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

theorem ray_on {p : Segment} (hg : Here s g) :
    (ray i s p).On (loc s g) ↔ send i g p.1 = p.2 := by
  have h :
      read ((ray i s p).atT (loc s g 0)) = read (loc s g) ↔ send i g p.1 = p.2 := by
    rw [ray_at,loc,head_pack,read_pack,send]
    constructor
    · intro he
      apply mul_left_cancel₀ (alpha_ne (par s g))
      rw [alpha_send hg]
      linear_combination -he
    · intro he
      rw [← he,alpha_send hg]
      ring
  refine ⟨fun e => h.mp (congrArg read e),fun he => ?_⟩
  unfold Ray.On
  conv_lhs => rw [← unpack ((ray i s p).atT (loc s g 0)),Ray.height,h.mpr he]
  exact unpack _

def src (r : Comparison) := (r.1.1,r.2.1)
def dst (r : Comparison) := (r.1.2,r.2.2)

def flags (i : Bool) (s : ℂ) : Flags Comparison Motion where
  a r := ray i s (src r)
  b r := ray i s (dst r)
  x r := loc s (move i r)
  key r := move (!i) r

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

def chord (l m : Ray) : ℂ := read m.v - read l.v

theorem read_linear (u v : V) (a b : ℝ) :
    read (a • u + b • v) = a*read u + b*read v := by
  apply Complex.ext <;> simp [read,Complex.mul_re,Complex.mul_im]

theorem span_iff (l m w : Ray) :
    Span l m w ↔ ∃ t : ℝ, chord l w = t*chord l m := by
  constructor
  · rintro ⟨a,b,e⟩
    have he := congrFun e 0
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,l.one,m.one,w.one,mul_one] at he
    have hr : (a:ℂ)+b = 1 := by exact_mod_cast he
    refine ⟨b,?_⟩
    rw [chord,chord,← e,read_linear]
    linear_combination read l.v * hr
  · rintro ⟨t,h⟩
    refine ⟨1-t,t,?_⟩
    have he : (1-t) • l.v + t • m.v = w.v := by
      let A := (1-t) • l.v + t • m.v
      have h₀ : A 0 = w.v 0 := by simp [A,l.one,m.one,w.one]
      have h₁ : read A = read w.v := by
        dsimp only [A]
        rw [read_linear,Complex.ofReal_sub,Complex.ofReal_one]
        unfold chord at h
        linear_combination -h
      exact (unpack A).symm.trans (by rw [h₀,h₁,unpack])
    exact he

theorem chord_ne {l m : Ray} {p : V} (hl : l.On p) (hm : m.On p)
    (h : l ≠ m) : chord l m ≠ 0 := by
  intro e
  have he := (sub_eq_zero.mp e).symm
  apply h
  apply Ray.eq_of_v hl hm
  exact (unpack l.v).symm.trans (by rw [l.one,← m.one,he,unpack])

theorem real_ratio {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : a = c * conj a) (hd : b = d * conj b) :
    c = d ↔ ∃ t : ℝ, b = t*a := by
  constructor
  · rintro rfl
    have hx : conj (b/a) = b/a := by
      rw [map_div₀,div_eq_div_iff (show conj a ≠ 0 by simpa using ha) ha]
      linear_combination conj b * hc - conj a * hd
    obtain ⟨t,ht⟩ := Complex.conj_eq_iff_real.mp hx
    exact ⟨t,(div_eq_iff ha).mp ht⟩
  · rintro ⟨t,ht⟩
    apply mul_right_cancel₀ (show conj b ≠ 0 by simpa using hb)
    rw [← hd,ht,map_mul,Complex.conj_ofReal]
    linear_combination -(t:ℂ) * hc

theorem unit_eq (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu,one_pow,Complex.ofReal_one]

theorem send_vec (i : Bool) (hr : r ∈ All P) :
    vec r.2 = (move i r).u * twist i (vec r.1) := by
  simp only [vec,twist_sub,mul_sub]
  have h := send_snd i hr
  have h' := send_fst i r
  unfold send Motion.act at h h'
  linear_combination h' - h

theorem paired (i : Bool) (hs : ‖s‖ = 1) (hr : r ∈ All P) :
    chord ((flags i s).a r) ((flags i s).b r) =
      -(s*(move (!i) r).u) * conj (chord ((flags i s).a r) ((flags i s).b r)) := by
  let v := twist i (vec r.1)
  let w := (move (!i) r).u
  have h : vec r.2 = w * conj v := by
    rw [send_vec (!i) hr,twist_neg]
  have he : chord ((flags i s).a r) ((flags i s).b r) =
      Complex.I * (w * conj v + s*v) := by
    rw [← h]
    change Complex.I * (r.2.2+s*twist i r.1.2)-Complex.I*(r.2.1+s*twist i r.1.1) = _
    dsimp only [v,vec]
    rw [twist_sub]
    ring
  rw [he,map_mul,Complex.conj_I,map_add,map_mul,map_mul,starRingEnd_self_apply]
  have hw : ‖w‖ = 1 := unit_move _ hr
  change Complex.I*(w*conj v+s*v) = -(s*w)*(-Complex.I*(conj w*v+conj s*conj v))
  linear_combination -Complex.I*w*conj v * unit_eq hs - Complex.I*s*v * unit_eq hw

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

def HereSet (i : Bool) (s : ℂ) (A : Finset Comparison) :=
  ∀ r ∈ A, Here s (move i r)

theorem flags_left (h : Here s (move i r)) :
    ((flags i s).a r).On ((flags i s).x r) :=
  (ray_on h).mpr (send_fst i r)

theorem flags_right (hr : r ∈ All P) (h : Here s (move i r)) :
    ((flags i s).b r).On ((flags i s).x r) :=
  (ray_on h).mpr (send_snd i hr)

theorem flags_ne (i : Bool) (hs : ‖s‖ = 1) (hr : r ∈ All P) :
    (flags i s).a r ≠ (flags i s).b r := fun e =>
  (mem_offDiag.mp (mem_comparisons.mp hr).1).2.2
    (congrArg Prod.fst (ray_inj i hs e))

theorem flags_plane (hs : ‖s‖ = 1) (hr : r ∈ All P) (hz : z ∈ All P)
    (hu : Here s (move i r)) (hv : Here s (move i z))
    (he : (flags i s).a r = (flags i s).a z) :
    (flags i s).key r = (flags i s).key z ↔
      Span ((flags i s).a r) ((flags i s).b r) ((flags i s).b z) := by
  have h₁ := chord_ne (flags_left hu) (flags_right hr hu) (flags_ne _ hs hr)
  have h₂ := chord_ne (flags_left hv) (flags_right hz hv) (flags_ne _ hs hz)
  rw [span_iff]
  have h := real_ratio h₁ h₂ (paired i hs hr) (paired i hs hz)
  conv_rhs => arg 1; ext; lhs; rw [he]
  rw [← h,neg_inj,mul_right_inj' (norm_ne_zero_iff.mp (hs.trans_ne one_ne_zero))]
  change move (!i) r = move (!i) z ↔ _
  constructor
  · exact fun e => congrArg Motion.u e
  intro e
  have hx := ray_inj i hs he
  have ha : r.1.1 = z.1.1 := (Prod.mk.inj hx).1
  have hb : r.2.1 = z.2.1 := (Prod.mk.inj hx).2
  have hm := send_fst (!i) r
  unfold send act at hm
  rw [e,ha,hb,← send_fst (!i) z] at hm
  have f := add_left_cancel hm
  exact (show ∀ g h : Motion, g.u = h.u → g.v = h.v → g = h by
    rintro ⟨a,b⟩ ⟨c,d⟩ h₁ h₂; exact Motion.mk.injEq .. |>.mpr ⟨h₁,h₂⟩) _ _ e f

def Joined (p : Segment) (x : ℂ) : Prop := ∃ t : ℝ, x - p.1 = t*vec p

def LineCap (P : Finset ℂ) (B : ℕ) (p : Segment) : Prop :=
  (P.filter (Joined p)).card ≤ B

theorem simultaneous (hr : r ∈ All P) {x : ℂ}
    (he : send i (move i r) x = send (!i) (move (!i) r) x) :
    Joined r.1 x := by
  let a := twist i (vec r.1)
  let b := twist i (x - r.1.1)
  let u := (move i r).u
  let v := (move (!i) r).u
  have h₁ : u*a = v*conj a := by
    rw [show u*a = vec r.2 from (send_vec i hr).symm,send_vec (!i) hr,twist_neg]
  have h₂ : u*b = v*conj b := by
    have h := (send_fst i r).trans (send_fst (!i) r).symm
    simp only [send,act,twist_neg] at he h
    dsimp only [b,u,v]
    rw [twist_sub,map_sub]
    linear_combination he - h
  have hu : u ≠ 0 := norm_ne_zero_iff.mp ((unit_move i hr).trans_ne one_ne_zero)
  have ha : a ≠ 0 := norm_ne_zero_iff.mp (by
    dsimp only [a]; rw [twist_norm]
    exact norm_ne_zero_iff.mpr (vec_ne_zero (mem_comparisons.mp hr).1))
  have hc : conj (b/a) = b/a := by
    rw [map_div₀,div_eq_div_iff (show conj a ≠ 0 by simpa using ha) ha]
    apply mul_left_cancel₀ hu
    linear_combination conj b*h₁ - conj a*h₂
  obtain ⟨t,ht⟩ := Complex.conj_eq_iff_real.mp hc
  refine ⟨t,(twist_iso i).injective ?_⟩
  rw [show twist i (x-r.1.1) = t*twist i (vec r.1) from (div_eq_iff ha).mp ht]
  cases i <;> simp [twist]

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

theorem move_ext (i : Bool) (hr : r ∈ All P) (hz : z ∈ All P)
    (hm : move i r = move i z) (hx : r.1.1 = z.1.1) (hy : r.1.2 = z.1.2) : r = z := by
  exact Prod.ext (Prod.ext hx hy) (Prod.ext
    (by rw [← send_fst i r,← send_fst i z,hm,hx])
    (by rw [← send_snd i hr,← send_snd i hz,hm,hy]))

theorem move_tag (hs : ‖s‖ = 1) (hr : Here s (move i r)) (hz : Here s (move i z))
    (he : (flags i s).first r = (flags i s).first z) :
    move i r = move i z ∧ r.1.1 = z.1.1 :=
  ⟨loc_inj hr hz (Prod.mk.inj he).1,(Prod.mk.inj (ray_inj i hs (Prod.mk.inj he).2)).1⟩

theorem flags_cap (ha : A ⊆ All P) (hs : ‖s‖ = 1) (hu : HereSet i s A)
    (hl : ∀ r ∈ A, LineCap P B r.1) : AtMost A (flags i s).flag B := by
  intro T ht e
  rcases T.eq_empty_or_nonempty with h|⟨r,hr⟩
  · simp [h]
  have hm (z) (hz : z ∈ T) : move i z = move i r ∧ z.1.1 = r.1.1 := by
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (e z hz r hr)
    exact move_tag hs (hu _ (ht hz)) (hu _ (ht hr)) (Prod.ext h₁ (Prod.mk.inj h₂).2)
  apply le_trans _ (hl _ (ht hr))
  apply card_le_card_of_injOn (fun z => z.1.2)
  · intro z hz
    have hj := ha (ht hz)
    have eq : move (!i) z = move (!i) r := (Prod.mk.inj (Prod.mk.inj (e z hz r hr)).2).1
    refine mem_filter.mpr ⟨(mem_offDiag.mp (mem_comparisons.mp hj).1).2.1,
      simultaneous (i := i) (ha (ht hr)) ?_⟩
    rw [← (hm z hz).1,← eq,send_snd i hj,send_snd (!i) hj]
  · exact fun z hz w hw h => move_ext i (ha (ht hz)) (ha (ht hw))
      ((hm z hz).1.trans (hm w hw).1.symm) ((hm z hz).2.trans (hm w hw).2.symm) h

def rays (i : Bool) (s : ℂ) (P : Finset ℂ) := (P ×ˢ P).image (ray i s)

theorem rays_le (i : Bool) (s : ℂ) (P : Finset ℂ) : (rays i s P).card ≤ P.card^2 :=
  card_image_le.trans (by rw [card_product,sq])

theorem flags_valid (ha : A ⊆ All P) (hs : ‖s‖ = 1) (hu : HereSet i s A)
    (hl : ∀ r ∈ A, LineCap P B r.1) : (flags i s).Valid A (rays i s P) B where
  left r hr := mem_image_of_mem (ray i s) (mem_product.mpr
    ⟨(mem_offDiag.mp (mem_comparisons.mp (ha hr)).1).1,
      (mem_offDiag.mp (mem_comparisons.mp (ha hr)).2.1).1⟩)
  right r hr := mem_image_of_mem (ray i s) (mem_product.mpr
    ⟨(mem_offDiag.mp (mem_comparisons.mp (ha hr)).1).2.1,
      (mem_offDiag.mp (mem_comparisons.mp (ha hr)).2.1).2.1⟩)
  hit r hr := flags_left (hu _ hr)
  hit' r hr := flags_right (ha hr) (hu _ hr)
  ne r hr := flags_ne i hs (ha hr)
  inj r _ z _ h₁ h₂ := by
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (ray_inj i hs h₁)
    obtain ⟨e₃,e₄⟩ := Prod.mk.inj (ray_inj i hs h₂)
    exact Prod.ext (Prod.ext e₁ e₃) (Prod.ext e₂ e₄)
  plane r hr z hz := flags_plane hs (ha hr) (ha hz) (hu _ hr) (hu _ hz)
  cap := flags_cap ha hs hu hl

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

def End (t : Bool) (r : Comparison) : ℂ := if t then r.1.2 else r.1.1

def tag (i t : Bool) (r : Comparison) := (move i r,End t r)

theorem tag_cost (i t : Bool) (ha : A ⊆ All P) (hk : ∀ r ∈ A, freq i P (move i r) ≤ k') :
    AtMost A (tag i t) k' := by
  apply AtMost.mk
  intro r hr
  apply le_trans _ (hk r hr)
  apply card_le_card_of_injOn (End (!t))
  · intro z hz
    obtain ⟨hz',he⟩ := mem_filter.mp hz
    rw [← (Prod.mk.inj he).1]
    cases t
    · exact snd_mem _ (ha hz')
    · exact fst_mem _ (ha hz')
  · intro z hz w hw he
    obtain ⟨hu,hv⟩ := Prod.mk.inj ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
    apply move_ext i (ha (mem_filter.mp hz).1) (ha (mem_filter.mp hw).1) hu
    · cases t; exact hv; exact he
    · cases t; exact he; exact hv

theorem tag_first (hs : ‖s‖ = 1) (hu : HereSet i s A)
    (r : Comparison) (hr : r ∈ A) (z : Comparison) (hz : z ∈ A)
    (he : (flags i s).first r = (flags i s).first z) : tag i false r = tag i false z :=
  let e := move_tag hs (hu r hr) (hu z hz) he
  Prod.ext e.1 e.2

theorem tag_second (hs : ‖s‖ = 1) (hu : HereSet i s A)
    (r : Comparison) (hr : r ∈ A) (z : Comparison) (hz : z ∈ A)
    (he : (flags i s).second r = (flags i s).second z) : tag i true r = tag i true z :=
  Prod.ext (loc_inj (hu r hr) (hu z hz) (Prod.mk.inj he).1)
    (Prod.mk.inj (ray_inj i hs (Prod.mk.inj he).2)).1

theorem tag_rent (i : Bool) (hs : ‖s‖ = 1) (r z : Comparison)
    (he : (flags (!i) s).rent r = (flags (!i) s).rent z) : tag i false r = tag i false z := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  exact Prod.ext (by simpa only [flags,Bool.not_not,tag] using h₁)
    (Prod.mk.inj (ray_inj (!i) hs h₂)).1

theorem cost_image {γ : Type*} [DecidableEq γ] {f : Comparison → γ} (i : Bool)
    (h : ∀ r ∈ A, ∀ z ∈ A, tag i false r = tag i false z → f r = f z) :
    (A.image f).card ≤ (A.image (tag i false)).card := by
  classical
  rw [← card_attach]
  choose r hr using (fun x : A.image f => mem_image.mp x.2)
  apply card_le_card_of_injOn (fun x => tag i false (r x))
  · exact fun x _ => mem_image_of_mem _ (hr x).1
  · intro x _ y _ he
    exact Subtype.ext ((hr x).2.symm.trans ((h _ (hr x).1 _ (hr y).1 he).trans (hr y).2))

theorem both_cost (i : Bool) (s t : ℂ) (A : Finset Comparison) :
    (A.image (flags i s).first).card ≤ (A.image (tag i false)).card ∧
    (A.image (flags (!i) t).rent).card ≤ (A.image (tag i false)).card := by
  have h (r z : Comparison) (he : tag i false r = tag i false z) :
      move i r = move i z ∧ src r = src z := by
    have hx : r.1.1 = z.1.1 := (Prod.mk.inj he).2
    have hm := (Prod.mk.inj he).1
    exact ⟨hm,Prod.ext hx (by change r.2.1 = z.2.1; rw [← send_fst i r,← send_fst i z,hm,hx])⟩
  constructor <;> apply cost_image <;> intro r _ z _ he <;>
    obtain ⟨hm,hx⟩ := h _ _ he <;>
    simp only [Flags.first,Flags.rent,flags,Bool.not_not,hm,hx]

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

def strip (i : Bool) (P : Finset ℂ) (r : Comparison) (d : ℕ) : Finset ℂ :=
  (dom (!i) P (move (!i) r)).filter fun y =>
    ‖send i (move i r) y - send (!i) (move (!i) r) y‖ ≤ 6/(d:ℝ)

def Within (i : Bool) (s : ℂ) (E : Finset Comparison) (d : ℕ) : Prop :=
  ∀ r ∈ E, ∀ z ∈ E, ‖loc s (move i r) - loc s (move i z)‖ ≤ 1/(d:ℝ)

theorem turn_rays (ha : A ⊆ All P) {t : ℂ} {l : Ray}
    (hf : l ∈ (flags (!i) t).lines A) :
    ∃ z ∈ A, ∃ y ∈ P, send i (move i z) y ∈ P ∧
      l = ray (!i) t (y,send i (move i z) y) := by
  rcases mem_union.mp hf with h|h
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hy'⟩ := mem_filter.mp (fst_mem i (ha hz))
    exact ⟨z,hz,_,hy,hy',by rw [send_fst]; rfl⟩
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hy'⟩ := mem_filter.mp (snd_mem i (ha hz))
    exact ⟨z,hz,_,hy,hy',by rw [send_snd i (ha hz)]; rfl⟩

theorem strip_bound (hp : ∀ y ∈ P, ‖y‖ ≤ 1)
    (ha : A ⊆ All P) (hs : ‖s‖ = 1) (hu : HereSet i s A)
    (hw : Within i s A d) {t : ℂ} (hv : HereSet (!i) t A) (hr : r ∈ A) :
    (Flags.family ((flags (!i) t).lines A) ((flags (!i) t).x r)).card ≤
      (strip i P r d).card := by
  let h := move (!i) r
  let f (x : ℂ) := ray (!i) t (x,send (!i) h x)
  apply le_trans _ (card_image_le (s := strip i P r d) (f := f))
  apply card_le_card
  intro l hl
  obtain ⟨hl,ho⟩ := mem_filter.mp hl
  obtain ⟨z,hz,y,hy,he,rfl⟩ := turn_rays ha hl
  have hit : send (!i) h y = send i (move i z) y := (ray_on (hv _ hr)).mp ho
  apply mem_image.mpr
  refine ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨hy,hit.symm ▸ he⟩,?_⟩,by dsimp [f]; rw [hit]⟩
  change ‖send i (move i r) y - send (!i) h y‖ ≤ _
  rw [hit]
  apply (near (hu _ hr) (hu _ hz) hs (unit_move _ (ha hz)) (shift_le _ (ha hz) hp)
    (hw _ hr _ hz) (show ‖twist i y‖ ≤ 1 by rw [twist_norm]; exact hp y hy)).trans
  exact le_of_eq (by ring)

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

structure CutSet (A : Finset Comparison) (P : Finset ℂ) (i : Bool) (d k' B U : ℕ) :
    Prop where
  sub : A ⊆ All P
  cap : ∀ r ∈ A, LineCap P B r.1
  low : ∀ r ∈ A, freq i P (move i r) ≤ k'
  nearby : ∀ r ∈ A, (strip i P r d).card ≤ U

theorem CutSet.mono (h : CutSet A P i d k' B U) (he : E ⊆ A) :
    CutSet E P i d k' B U := ⟨he.trans h.sub,fun r hr => h.cap r (he hr),
    fun r hr => h.low r (he hr),fun r hr => h.nearby r (he hr)⟩

theorem CutSet.patches (H : CutSet A P i d k' B U)
    (hp : ∀ y ∈ P, ‖y‖ ≤ 1)
    {t : ℂ} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) (hu : HereSet i s A) (hv : HereSet (!i) t A) :
    (flags i s).Opposed (flags (!i) t) A (rays i s P) B d k' U where
  front := flags_valid H.sub hs hu H.cap
  back := (flags_valid H.sub ht hv H.cap).restrict Subset.rfl
    (fun _ hr => mem_union_left _ (mem_image_of_mem _ hr))
    (fun _ hr => mem_union_right _ (mem_image_of_mem _ hr))
  turn := by
    let f := ray i s
    refine ⟨fun l => ray (!i) t (Function.invFun f l),?_⟩
    intro r _
    have he : Function.LeftInverse (Function.invFun f) f := Function.leftInverse_invFun (ray_inj i hs)
    exact ⟨congrArg (ray (!i) t) (he (src r)),congrArg (ray (!i) t) (he (dst r))⟩
  key := by
    intro r _ z _ e
    have e : move i r = move i z := by simpa only [flags,Bool.not_not] using e
    exact congrArg (loc s) e
  bounded := fun r hr => loc_le (hu r hr) (shift_le i (H.sub hr) hp)
  size := (tag_cost i false H.sub H.low).refine (tag_first hs hu) Subset.rfl
  size' := (tag_cost i true H.sub H.low).refine (tag_second hs hu) Subset.rfl
  size'' := (tag_cost i false H.sub H.low).refine
    (fun r _ z _ => tag_rent i ht r z) Subset.rfl
  strip := fun _ he hw _ hr =>
    (strip_bound hp (he.trans H.sub) hs (fun r h => hu r (he h)) hw
      (fun r h => hv r (he h)) hr).trans (H.nearby _ (he hr))

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

theorem first_budget :
    ∃ D : ℕ, ∀ (P : Finset ℂ) (A : Finset Comparison) (i : Bool), A ⊆ All P →
      (A.image (tag i false)).card ≤ D*P.card^3 := by
  obtain ⟨C,hC,hs⟩ := sparse_count
  refine ⟨⌈16*C⌉₊,?_⟩
  intro P A i ha
  rcases A.eq_empty_or_nonempty with e|⟨r,hr⟩
  · simp [e]
  let G := A.image (move i)
  let Y := pool i P
  have hG (g : Motion) (hg : g ∈ G) : ‖g.u‖ = 1 ∧ 2 ≤ mass Y g := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact ⟨unit_move i (ha hz),by
      have := (freq_two i (ha hz)).trans (freq_le i P (move i z))
      change (2:ℝ) ≤ (k (pool i P) (move i z):ℝ)
      exact_mod_cast this⟩
  have hp := (hG _ (mem_image_of_mem _ hr)).2.trans (mass_le ..)
  have hb := (hs.full_band (by linarith) (fun g hg => (hG g hg).1) le_rfl hp
    (fun g hg => ⟨(hG g hg).2,mass_le ..⟩)).2
  have hc : (A.image (tag i false)).card ≤ ∑ g ∈ G, k Y g := by
    have ht : ∀ p ∈ A.image (tag i false), p.1 ∈ G := by
      intro p h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem (move i) hz
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) ht]
    apply sum_le_sum
    intro g _
    apply le_trans _ (freq_le i P g)
    apply card_le_card_of_injOn Prod.snd
    · intro p h
      obtain ⟨h,hg⟩ := mem_filter.mp h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      rw [← hg]
      exact fst_mem i (ha hz)
    · intro p h q hq e
      exact Prod.ext ((mem_filter.mp h).2.trans (mem_filter.mp hq).2.symm) e
  apply hc.trans
  have he : (Y.card:ℝ) ≤ 2*P.card := by exact_mod_cast pool_size i P
  have hc' : (∑ g ∈ G, mass Y g) ≤ (⌈16*C⌉₊:ℝ)*(P.card:ℝ)^3 := by
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 3)
      (show 0 ≤ C by linarith)
    nlinarith only [hb,hm,mul_le_mul_of_nonneg_right (Nat.le_ceil (16*C))
      (show 0 ≤ (P.card:ℝ)^3 by positivity)]
  unfold mass at hc'
  exact_mod_cast hc'

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

theorem by_charts (i : Bool) (ha : A ⊆ All P)
    (h : ∀ E ⊆ A, ∀ s : ℂ, ‖s‖ = 1 → HereSet i s E → E.card ≤ B) :
    A.card ≤ 2*B := by
  let T (s : ℂ) := A.filter fun r => Here s (move i r)
  have hb (s : ℂ) (hs : ‖s‖ = 1) : (T s).card ≤ B :=
    h _ (filter_subset ..) s hs (fun _ hr => (mem_filter.mp hr).2)
  have he : A ⊆ T 1 ∪ T (-1) := by
    intro r hr
    simp only [mem_union,T,mem_filter,hr,true_and]
    exact charts _ (unit_move i (ha hr))
  exact (card_le_card he).trans ((card_union_le ..).trans
    ((Nat.add_le_add (hb _ (by simp)) (hb _ (by simp))).trans_eq (two_mul _).symm))

/-- A version of (8.2) with a harmless product of the two losses.
The strip test uses twice the perpendicular distance. The reference size
is only an upper bound, also when the points used are restricted. -/
theorem strip_cut : ∃ C : ℕ, ∀ {P : Finset ℂ} {A : Finset Comparison}
    {i : Bool} {d k' B U n : ℕ}, P.card ≤ n → (∀ y ∈ P, ‖y‖ ≤ 1) →
    0 < d → k'*d ≤ n → U ≤ k' → CutSet A P i d k' B U →
    A.card ≤ C*(B+1)*(Nat.log 2 U+1)*n^3 := by
  obtain ⟨C,hC,st⟩ := Flags.projected
  obtain ⟨D,hD⟩ := first_budget
  let K := 6000 + (50000000*C+400)*3000000 + 6*D
  refine ⟨4*K,?_⟩
  intro P A i d k' B U n hn hp hd hk hu H
  rw [show 4*K*(B+1)*(Nat.log 2 U+1)*n^3 =
    2*(2*(K*(B+1)*(Nat.log 2 U+1)*n^3)) by ring]
  apply by_charts i H.sub
  intro E hE s hs he
  apply by_charts (!i) (hE.trans H.sub)
  intro T hT t ht hv
  have hj := hT.trans hE
  have hf := (H.mono hj).patches hp hs ht (fun r hr => he r (hT hr)) hv
  have ha := (hD P T i (hj.trans H.sub)).trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_left hn 3))
  have hb := both_cost i s t T
  refine hf.count st hd hk hu ((rays_le ..).trans (Nat.pow_le_pow_left hn 2))
    (hb.1.trans ha) ?_
  convert hb.2.trans ha using 1 <;> try rfl
  apply congrArg Finset.card
  ext z
  simp only [mem_image]

end Erdos89.Spin

end
