module

public import Erdos89.TwoCheap

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

namespace Beat
variable {k j : ℕ} {c : ℂ} {B : ℝ} {g : ℂ → ℂ → ℂ}

/-! A bilinear bound is preserved, up to an absolute factor, on inserting
a phase of the form exp(c · s(x) · t(y)). This allows exact passage
from continuous coordinates to the finite Fourier transform. -/

def Small (P : Finset ℂ) (b : ℂ → ℂ) : Prop := ∀ z ∈ P, ‖b z‖ ≤ 1

def Form (P : Finset ℂ) (g : ℂ → ℂ → ℂ) (B : ℝ) : Prop :=
  ∀ b d : ℂ → ℂ, Small P b → Small P d →
    ‖∑ x ∈ P, ∑ y ∈ P, b x * d y * g x y‖ ≤ B

theorem Small.times {b d : ℂ → ℂ} (hb : Small P b) (hd : Small P d) (m : ℕ) :
    Small P (fun x => b x * (d x)^m) := by
  intro z hz
  rw [norm_mul,norm_pow]
  exact mul_le_one₀ (hb z hz) (by positivity) (pow_le_one₀ (norm_nonneg _) (hd z hz))

theorem Form.damp {t u : ℂ → ℂ} (hg : Form P g B) (c : ℂ)
    (ht : Small P t) (hu : Small P u) :
    Form P (fun x y => g x y * Complex.exp (c*t x*u y)) (exp ‖c‖ * B) := by
  intro b d hb hd
  have e (x y : ℂ) := (NormedSpace.expSeries_div_hasSum_exp (c*t x*u y)).mul_left
    (b x*d y*g x y)
  have h₁ := hasSum_sum (s:=P) (fun x _ => hasSum_sum (s:=P) (fun y _ => e x y))
  have h₂ := (NormedSpace.expSeries_div_hasSum_exp ‖c‖).mul_right B
  simp only [← Complex.exp_eq_exp_ℂ,mul_assoc] at h₁
  simp only [← Real.exp_eq_exp_ℝ] at h₂
  simp only [mul_assoc]
  apply h₁.norm_le_of_bounded h₂
  intro m
  have he (x y : ℂ) :
      b x * (d y * (g x y * ((c*(t x*u y))^m / (m.factorial:ℂ)))) =
      (c^m / (m.factorial:ℂ)) * ((b x * t x ^ m) * (d y * u y ^ m) * g x y) := by
    simp only [mul_pow]; ring
  simp_rw [he]
  rw [← show ((c^m / (m.factorial:ℂ))) *
          (∑ x ∈ P, ∑ y ∈ P, b x * t x ^ m * (d y * u y ^ m) * g x y) =
          ∑ x ∈ P, ∑ y ∈ P,
            (c^m / (m.factorial:ℂ)) * ((b x * t x ^ m) * (d y * u y ^ m) * g x y) by
          simp only [mul_sum],norm_mul,norm_div,norm_pow,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hg _ _ (hb.times ht m) (hd.times hu m)) (by positivity)

end Beat

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

namespace Beat
variable {k j : ℕ} {c : ℂ} {B : ℝ} {g : ℂ → ℂ → ℂ}

def unit : ℂ := -(2*Real.pi*Complex.I)
def tone (r : ℝ) := Complex.exp (unit*r)

@[simp] theorem norm_tone (r : ℝ) : ‖tone r‖ = 1 := by
  unfold tone unit
  rw [show -(2*(Real.pi:ℂ)*Complex.I)*r = ((-2*Real.pi*r:ℝ):ℂ)*Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

@[simp] theorem tone_zero : tone 0 = 1 := by simp [tone]

theorem tone_add (r s : ℝ) : tone (r+s) = tone r * tone s := by
  simp [tone,mul_add,Complex.exp_add]

theorem tone_neg (r : ℝ) : tone (-r) = conj (tone r) := by
  unfold tone unit
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

theorem tone_sub (r s : ℝ) : tone (r-s) = tone r * conj (tone s) := by
  rw [sub_eq_add_neg,tone_add,tone_neg]

theorem tone_nat (k : ℕ) (r : ℝ) : tone (k*r) = tone r ^ k := by
  simp only [tone,Complex.ofReal_mul,Complex.ofReal_natCast,← Complex.exp_nat_mul]
  congr 1; ring

theorem tone_one (r : ℝ) : tone r = 1 ↔ ∃ m : ℤ, r = m := by
  unfold tone unit
  rw [Complex.exp_eq_one_iff]
  have hp : (2:ℂ) * Real.pi * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · rintro ⟨m,he⟩
    refine ⟨-m,Complex.ofReal_injective ?_⟩
    apply mul_right_cancel₀ hp
    push_cast
    linear_combination -he
  · rintro ⟨m,rfl⟩
    exact ⟨-m,by push_cast; ring⟩

theorem ortho1 {a b : ℕ} (ha : a < k) (hb : b < k) :
    ∑ i ∈ range k, tone (i*((a:ℝ)-b)/k) = if a = b then (k:ℂ) else 0 := by
  by_cases h : a = b
  · simp [h]
  let r := ((a:ℝ)-b)/k
  have hk : 0 < (k:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt ha
  have ht : tone r ≠ 1 := by
    intro he
    obtain ⟨m,hm⟩ := (tone_one _).mp he
    have hm₁ : -1 < (m:ℝ) := by
      rw [← hm]
      exact (lt_div_iff₀ hk).mpr (by linarith [show (0:ℝ) ≤ a by positivity,show (b:ℝ) < k by exact_mod_cast hb])
    have hm₂ : (m:ℝ) < 1 := by
      rw [← hm]
      exact (div_lt_iff₀ hk).mpr (by linarith [show (0:ℝ) ≤ b by positivity,show (a:ℝ) < k by exact_mod_cast ha])
    have hm' : m = 0 := by
      have : -1 < m := by exact_mod_cast hm₁
      have : m < 1 := by exact_mod_cast hm₂
      omega
    rw [hm',Int.cast_zero] at hm
    have he' := (div_eq_zero_iff.mp hm).resolve_right hk.ne'
    exact h (Nat.cast_injective (sub_eq_zero.mp he'))
  have hpow : tone r^k = 1 := by
    rw [← tone_nat,tone_one]
    exact ⟨(a:ℤ)-b,by unfold r; push_cast; field_simp⟩
  have he (i : ℕ) : tone (i*((a:ℝ)-b)/k) = tone r ^ i := by
    rw [← tone_nat,mul_div_assoc]
  simp_rw [he]
  rw [geom_sum_eq ht,hpow,if_neg h]
  simp

end Beat

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

namespace Beat
variable {k j : ℕ} {c : ℂ} {B : ℝ} {g : ℂ → ℂ → ℂ}

variable {α β : Type*} {A : Finset α} {T : Finset β}

theorem norm_sum_sq (A : Finset α) (f : α → ℂ) :
    ((‖∑ x ∈ A, f x‖^2:ℝ):ℂ) = ∑ x ∈ A, ∑ y ∈ A, f x * conj (f y) := by
  rw [Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul_sum]

theorem gram_sum (A : Finset α) (T : Finset β) (f : β → α → ℂ) (d : α → ℂ) :
    ((∑ i ∈ T, ‖∑ x ∈ A, d x * f i x‖^2:ℝ):ℂ) =
      ∑ x ∈ A, ∑ y ∈ A, d x * conj (d y) * (∑ i ∈ T, f i x * conj (f i y)) := by
  rw [Complex.ofReal_sum]
  simp_rw [norm_sum_sq]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y hy => by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [map_mul]; ring

abbrev Addr := ℕ × ℕ
def table (k : ℕ) := range k ×ˢ range k
def key (k : ℕ) (i a : Addr) :=
  tone (i.1*(a.1:ℝ)/k + i.2*(a.2:ℝ)/k)

theorem ortho2 {a b : Addr} (ha : a ∈ table k) (hb : b ∈ table k) :
    ∑ i ∈ table k, key k i a * conj (key k i b) = if a = b then (k:ℂ)^2 else 0 := by
  have h (i : Addr) : key k i a * conj (key k i b) =
      tone (i.1*((a.1:ℝ)-b.1)/k) * tone (i.2*((a.2:ℝ)-b.2)/k) := by
    rw [key,key,← tone_sub,← tone_add]
    congr 1; ring
  simp only [table,mem_product,mem_range] at ha hb
  simp_rw [h]
  rw [table,sum_product]
  change (∑ i ∈ range k, ∑ j ∈ range k,
    tone (i*((a.1:ℝ)-b.1)/k)*tone (j*((a.2:ℝ)-b.2)/k)) = _
  rw [← sum_mul_sum,ortho1 ha.1 hb.1,ortho1 ha.2 hb.2]
  simp only [Prod.ext_iff,sq]
  split_ifs <;> simp_all

variable {l : ℂ → Addr}

def Load (P : Finset ℂ) (l : ℂ → Addr) (H : ℝ) :=
  ∀ u, ((P.filter fun x => l x = u).card:ℝ) ≤ H

theorem square_load (hl : ∀ x ∈ P, l x ∈ table k) (hp : Load P l H)
    {d : ℂ → ℂ} (hd : Small P d) :
    ∑ i ∈ table k, ‖∑ x ∈ P, d x * key k i (l x)‖^2 ≤ (P.card:ℝ)*H*k^2 := by
  have he := gram_sum P (table k) (fun i x => key k i (l x)) d
  have hm : 0 ≤ ∑ i ∈ table k, ‖∑ x ∈ P, d x * key k i (l x)‖^2 := by positivity
  rw [← abs_of_nonneg hm,← Real.norm_eq_abs,← Complex.norm_real,he]
  rw [mul_assoc (P.card:ℝ)]
  apply (norm_sum_le ..).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  apply (norm_sum_le ..).trans
  have hf : (∑ y ∈ P, if l y = l x then (k:ℝ)^2 else 0) ≤ H*k^2 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hp _) (by positivity)
  refine le_trans (sum_le_sum fun y hy => ?_) hf
  rw [ortho2 (hl _ hx) (hl _ hy)]
  by_cases h : l y = l x
  · rw [if_pos h.symm,if_pos h,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,
      Complex.norm_conj]
    exact mul_le_of_le_one_left (by positivity)
      (mul_le_one₀ (hd x hx) (norm_nonneg _) (hd y hy))
  simp [h,Ne.symm h]

end Beat

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

namespace Beat
variable {k j : ℕ} {c : ℂ} {B : ℝ} {g : ℂ → ℂ → ℂ}

variable {l : ℂ → Addr}

theorem table_form (hl : ∀ x ∈ P, l x ∈ table k) (hp : Load P l H) (hH : 0 ≤ H) :
    Form P (fun x y => key k (l x) (l y)) ((P.card:ℝ)*H*k) := by
  intro b d hb hd
  let f (i : Addr) := ∑ y ∈ P, d y * key k i (l y)
  have hf : ∑ x ∈ P, ‖f (l x)‖^2 ≤ H*((P.card:ℝ)*H*k^2) := by
    rw [← sum_fiberwise_of_maps_to hl]
    apply le_trans _ (mul_le_mul_of_nonneg_left (square_load hl hp hd) hH)
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    calc
      _ = ∑ _x ∈ P.filter (fun x => l x = i), ‖f i‖^2 := sum_congr rfl fun x hx =>
        by rw [(mem_filter.mp hx).2]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hp _) (sq_nonneg _)
  refine le_trans (b:=∑ x ∈ P, ‖f (l x)‖) ((norm_sum_le ..).trans (sum_le_sum ?_)) ?_
  · intro x hx
    simp_rw [mul_assoc]
    rw [← mul_sum,norm_mul]
    exact mul_le_of_le_one_left (by positivity) (hb x hx)
  apply le_of_sq_le_sq _ (by positivity)
  apply sq_sum_le_card_mul_sum_sq.trans
  apply (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)).trans_eq
  ring

def coord (r : ℝ) := (r+1)/4
def addr (k : ℕ) (x : ℂ) : Addr :=
  (⌊k*coord x.re⌋₊,⌊k*coord x.im⌋₊)

theorem coord_bound {r : ℝ} (hr : |r| ≤ 1) : 0 ≤ coord r ∧ coord r ≤ 1/2 := by
  unfold coord
  rw [abs_le] at hr
  constructor <;> linarith

theorem addr_mem (hk : 0 < k) (hx : ‖x‖ ≤ 1) : addr k x ∈ table k := by
  have ok (r : ℝ) (hr : |r| ≤ 1) : ⌊k*coord r⌋₊ < k := by
    obtain ⟨h,h'⟩ := coord_bound hr
    have hp : 0 < (k:ℝ) := by positivity
    apply (Nat.floor_lt (by positivity)).mpr
    nlinarith
  exact mem_product.mpr ⟨mem_range.mpr (ok _ ((Complex.abs_re_le_norm _).trans hx)),
    mem_range.mpr (ok _ ((Complex.abs_im_le_norm _).trans hx))⟩

theorem addr_close (hk : 0 < k) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (he : addr k x = addr k y) : ‖x-y‖ ≤ 8/k := by
  have hp : 0 < (k:ℝ) := by positivity
  have hh {r t : ℝ} (hr : |r| ≤ 1) (ht : |t| ≤ 1)
      (e : ⌊k*coord r⌋₊ = ⌊k*coord t⌋₊) : |r-t| ≤ 4/k := by
    have h₁ := Nat.floor_le (mul_nonneg hp.le (coord_bound hr).1)
    have h₂ := Nat.floor_le (mul_nonneg hp.le (coord_bound ht).1)
    have h₃ := Nat.lt_floor_add_one (k*coord r)
    have h₄ := Nat.lt_floor_add_one (k*coord t)
    rw [e] at h₁ h₃
    rw [abs_le,← neg_div]
    unfold coord at *
    exact ⟨(div_le_iff₀ hp).mpr (by linarith),(le_div_iff₀ hp).mpr (by linarith)⟩
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im]
  have hr := hh ((Complex.abs_re_le_norm _).trans hx) ((Complex.abs_re_le_norm _).trans hy)
    (congrArg Prod.fst he)
  have hi := hh ((Complex.abs_im_le_norm _).trans hx) ((Complex.abs_im_le_norm _).trans hy)
    (congrArg Prod.snd he)
  exact (add_le_add hr hi).trans_eq (by ring)

end Beat

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

namespace Beat
variable {k j : ℕ} {c : ℂ} {B : ℝ} {g : ℂ → ℂ → ℂ}

theorem Form.restore {q : ℂ → ℝ} {h : ℂ → ℂ → ℝ} (hk : 0 < k)
    (hq : ∀ x ∈ P, 0 ≤ q x ∧ q x ≤ 1/2)
    (hg : Form P (fun x y => tone (h x y + (⌊k*q x⌋₊:ℝ)*⌊k*q y⌋₊/k)) B) :
    Form P (fun x y => tone (h x y + k*q x*q y)) (exp ‖unit‖ * (exp ‖unit‖ * B)) := by
  have hp : 0 < (k:ℝ) := by positivity
  let l (x : ℂ) : ℝ := ⌊k*q x⌋₊
  let r (x : ℂ) := k*q x - l x
  have hq' : Small P (fun x => (q x:ℂ)) := by
    intro x hx
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hq x hx).1]
    exact (hq x hx).2.trans (by norm_num)
  have hl : Small P (fun x => ((l x/k:ℝ):ℂ)) := by
    intro x hx
    obtain ⟨h,h'⟩ := hq x hx
    have hj : l x ≤ k*q x := Nat.floor_le (by positivity)
    have h₀ : 0 ≤ l x := Nat.cast_nonneg _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ hp]
    nlinarith
  have hr : Small P (fun x => (r x:ℂ)) := by
    intro x hx
    have ht : l x ≤ k*q x := Nat.floor_le (mul_nonneg hp.le (hq _ hx).1)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht)]
    unfold l
    linarith [Nat.lt_floor_add_one (k*q x)]
  have he := (hg.damp unit hr hq').damp unit hl hr
  convert he using 1
  funext x y
  change tone (h x y + k*q x*q y) = tone (h x y + l x*l y/k) *
      Complex.exp (unit*(r x)*q y) * Complex.exp (unit*((l x/k:ℝ):ℂ)*r y)
  unfold tone
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  unfold r
  push_cast
  have h' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  ring

def dot2 (x y : ℂ) := coord x.re*coord y.re + coord x.im*coord y.im
def cost := (exp ‖unit‖)^4

theorem cost_pos : 0 < cost := pow_pos (exp_pos _) _

theorem dot_form (hk : 0 < k) (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hl : Load P (addr k) H)
    (hH : 0 ≤ H) :
    Form P (fun x y => tone (k * dot2 x y)) (cost*P.card*H*k) := by
  have ht := table_form (fun x hx => addr_mem hk (hp x hx)) hl hH
  have hq (x) (hx : x ∈ P) := coord_bound ((Complex.abs_im_le_norm _).trans (hp x hx))
  have hr (x) (hx : x ∈ P) := coord_bound ((Complex.abs_re_le_norm _).trans (hp x hx))
  have h₁ := Form.restore (h:=fun x y => (⌊k*coord x.re⌋₊:ℝ)*⌊k*coord y.re⌋₊/k)
    hk hq ht
  have h₂ := Form.restore (h:=fun x y => k*coord x.im*coord y.im) hk hr
    (B:=exp ‖unit‖*(exp ‖unit‖*((P.card:ℝ)*H*k))) (by
      convert h₁ using 1
      funext x y
      rw [add_comm])
  convert h₂ using 1
  · funext x y
    unfold dot2
    congr 1; ring
  · unfold cost; ring

end Beat

end Erdos89.Spatial

end
