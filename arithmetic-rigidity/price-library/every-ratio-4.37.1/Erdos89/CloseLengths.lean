module

public import Erdos89.RoundTone

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

namespace Beat
variable {k j : ℕ} {c : ℂ} {B : ℝ} {g : ℂ → ℂ → ℂ}
variable {Z : ℝ}

def radius (p : ℂ × ℂ) := -(‖p.1-p.2‖^2)/32
def chirp (k : ℕ) (x : ℂ) := tone (-(k:ℝ)*dot2 x x/2)
def pulse (P : Finset ℂ) (k : ℕ) := ∑ p ∈ P ×ˢ P, tone (k*radius p)

theorem polar (k : ℕ) (x y : ℂ) :
    tone (k*radius (x,y)) = chirp k x * chirp k y * tone (k*dot2 x y) := by
  rw [chirp,chirp,← tone_add,← tone_add]
  congr 1
  simp only [radius,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    dot2,coord]
  ring

theorem addr_load (hk : 0 < k) (hp : ∀ x ∈ P, ‖x‖ ≤ 1)
    (hb : ∀ x : ℂ, ((disk P x (8/k)).card:ℝ) ≤ H) (hH : 0 ≤ H) :
    Load P (addr k) H := by
  intro u
  obtain he|⟨y,hy⟩ := (P.filter fun x => addr k x = u).eq_empty_or_nonempty
  · simpa [he] using hH
  obtain ⟨hy',rfl⟩ := mem_filter.mp hy
  apply le_trans _ (hb y)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,addr_close hk (hp _ hx) (hp _ hy') he⟩

theorem pulse_bound (hk : 0 < k) (hp : ∀ x ∈ P, ‖x‖ ≤ 1)
    (hb : ∀ x : ℂ, ((disk P x (8/k)).card:ℝ) ≤ H) (hH : 0 ≤ H) :
    ‖pulse P k‖ ≤ cost*P.card*H*k := by
  have hc : Small P (chirp k) := fun x _ => (norm_tone _).le
  unfold pulse
  rw [sum_product]
  simp_rw [polar]
  exact dot_form hk hp (addr_load hk hp hb hH) hH _ _ hc hc

theorem pulse_spread (hk : 0 < k) (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn : P.card ≤ n)
    (hF : 0 ≤ F) (hZ : 0 < Z) (h : Spread P (n*F) (Z^100)⁻¹ 1.75) :
    ‖pulse P k‖ ≤ 64*cost*n^2*F*k*((Z^175)⁻¹+((k:ℝ)^(1.75:ℝ))⁻¹) := by
  let t := max (Z^100)⁻¹ (k:ℝ)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hb (x : ℂ) : ((disk P x (8/k)).card:ℝ) ≤ n*F*(8*t)^(1.75:ℝ) := by
    apply le_trans _ (h x (8*t) (by linarith [show (Z^100)⁻¹ ≤ t from le_max_left ..]))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro y hy
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h₀,h₁.trans (by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num))⟩
  have h₁ : t^(1.75:ℝ) ≤ (Z^175)⁻¹+((k:ℝ)^(1.75:ℝ))⁻¹ := by
    rcases le_total (Z^100)⁻¹ (k:ℝ)⁻¹ with hle|hle
    · rw [show t = _ from max_eq_right hle,Real.inv_rpow (by positivity)]
      exact le_add_of_nonneg_left (by positivity)
    rw [show t = _ from max_eq_left hle,Real.inv_rpow (by positivity),
      ← Real.rpow_natCast_mul hZ.le,show (↑(100:ℕ):ℝ)*1.75 = ↑(175:ℕ) by norm_num,
      Real.rpow_natCast]
    exact le_add_of_nonneg_right (by positivity)
  have h₂ : (8:ℝ)^(1.75:ℝ) ≤ 64 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1.75:ℝ) ≤ 2)).trans
      (by norm_num)
  have hc := cost_pos
  apply (pulse_bound hk hp hb (by positivity)).trans
  rw [mul_rpow (by norm_num) ht.le]
  calc
    _ ≤ cost*n*(n*F*(64*((Z^175)⁻¹+((k:ℝ)^(1.75:ℝ))⁻¹)))*k := by gcongr
    _ = _ := by ring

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
variable {Z : ℝ}

def coef := 2*(64*cost)^2
def total := ∑' j : ℕ, ((j:ℝ)^(1.5:ℝ))⁻¹
def score := 1 + coef*(1+total)

theorem coef_nonneg : 0 ≤ coef := by unfold coef; positivity
theorem total_nonneg : 0 ≤ total := tsum_nonneg (fun _ => by positivity)
theorem score_pos : 1 ≤ score := by
  have := coef_nonneg
  have := total_nonneg
  unfold score
  exact le_add_of_nonneg_right (by positivity)

theorem power_balance (hk : 0 < k) (hZ : 1 ≤ Z) (hk' : (k:ℝ) ≤ Z^115) :
    ((k:ℝ)*((Z^175)⁻¹+((k:ℝ)^(1.75:ℝ))⁻¹))^2 ≤
      2*((Z^115)⁻¹ + ((k:ℝ)^(1.5:ℝ))⁻¹) := by
  have h0 : 0 < Z := by linarith
  have h₁ : ((k:ℝ)*(Z^175)⁻¹)^2 ≤ (Z^115)⁻¹ := by
    apply le_trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ (Z^175)⁻¹)) 2)
    rw [← div_eq_mul_inv]
    field_simp
    exact one_le_pow₀ hZ
  have h₂ : ((k:ℝ)*((k:ℝ)^(1.75:ℝ))⁻¹)^2 = ((k:ℝ)^(1.5:ℝ))⁻¹ := by
    have hp : 0 < (k:ℝ) := by positivity
    rw [mul_pow,inv_pow,← rpow_mul_natCast hp.le]
    have he : (1.75:ℝ) * (↑(2:ℕ):ℝ) = ↑(2:ℕ)+(1.5:ℝ) := by norm_num
    rw [he,rpow_add hp,rpow_natCast]
    field_simp
  rw [mul_add,← h₂]
  nlinarith [sq_nonneg ((k:ℝ)*(Z^175)⁻¹ - (k:ℝ)*((k:ℝ)^(1.75:ℝ))⁻¹)]

theorem pulse_sq (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn : P.card ≤ n)
    (hF : 1 ≤ F) (hZ : 1 ≤ Z) (h : Spread P (n*F) (Z^100)⁻¹ 1.75)
    (hk : (k:ℝ) ≤ Z^115) :
    ‖pulse P k‖^2 ≤ (n:ℝ)^4*F^2*((if k = 0 then 1 else 0) +
      coef*((Z^115)⁻¹+((k:ℝ)^(1.5:ℝ))⁻¹)) := by
  have hc := coef_nonneg
  have h0 := one_pos.trans_le hZ
  have hf := one_pos.trans_le hF
  rcases eq_zero_or_pos k with rfl|hk'
  · simp only [if_true,pulse,Nat.cast_zero,zero_mul,tone_zero,sum_const,card_product,
      nsmul_eq_mul,mul_one,Complex.norm_natCast]
    apply le_trans _ (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity)))
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hF))
    push_cast
    rw [← sq,← pow_mul]; gcongr
  rw [if_neg hk'.ne',zero_add]
  apply (pow_le_pow_left₀ (norm_nonneg _) (pulse_spread hk' hp hn hf.le h0 h) 2).trans
  rw [mul_assoc _ (k:ℝ),mul_pow]
  apply (mul_le_mul_of_nonneg_left (power_balance hk' hZ hk) (sq_nonneg _)).trans_eq
  unfold coef
  ring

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
variable {Z : ℝ}

theorem pulse_sum (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn : P.card ≤ n)
    (hF : 1 ≤ F) (hZ : 1 ≤ Z) (h : Spread P (n*F) (Z^100)⁻¹ 1.75)
    {Q : ℕ} (hQ : (Q:ℝ) ≤ Z^115) :
    ∑ k ∈ range Q, ‖pulse P k‖^2 ≤ (n:ℝ)^4*F^2*score := by
  apply (sum_le_sum fun k hk => pulse_sq (k:=k) hp hn hF hZ h
    ((Nat.cast_le.mpr (mem_range.mp hk).le).trans hQ)).trans
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,score]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · simp [sum_ite_eq']; split <;> norm_num
  apply mul_le_mul_of_nonneg_left _ coef_nonneg
  apply add_le_add
  · have h0 := one_pos.trans_le hZ
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    simpa using hQ
  · have hs := Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ) < 1.5)
    exact hs.sum_le_tsum _ (fun i _ => by positivity)

theorem gram_swap {α β : Type*} (A : Finset α) (T : Finset β) (f : α → β → ℂ) :
    ∑ p ∈ A ×ˢ A, ‖∑ i ∈ T, f p.1 i * conj (f p.2 i)‖^2 =
    ∑ j ∈ T ×ˢ T, ‖∑ x ∈ A, f x j.1 * conj (f x j.2)‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,norm_sum_sq,← sum_product']
  rw [sum_product_right]
  conv_rhs => rw [sum_product]
  refine sum_congr rfl fun i hi => sum_congr rfl fun x hx => ?_
  simp only [map_mul,starRingEnd_self_apply]; ring

theorem two_lag {Q i : ℕ} (hi : i ∈ range Q) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∑ j ∈ range Q, g (max (i-j) (j-i)) ≤ 2 * ∑ s ∈ range Q, g s := by
  let d (j : ℕ) := max (i-j) (j-i)
  have hd : ∀ j ∈ range Q, d j ∈ range Q := by
    intro j hj
    simp only [mem_range] at hi hj ⊢
    unfold d; omega
  rw [← sum_fiberwise_of_maps_to hd,mul_sum]
  refine sum_le_sum fun s hs => ?_
  have hc : ((range Q).filter fun j => d j = s).card ≤ 2 := by
    have ht : ((range Q).filter fun j => d j = s) ⊆ {i+s,i-s} := by
      intro j hj
      have hh := (mem_filter.mp hj).2
      simp only [mem_insert,mem_singleton]
      unfold d at hh; omega
    exact (card_le_card ht).trans ((card_insert_le ..).trans (by simp))
  apply le_trans (b:=∑ _j ∈ (range Q).filter (fun j => d j = s), g s)
  · exact le_of_eq (sum_congr rfl fun j hj => congrArg g (mem_filter.mp hj).2)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hg s)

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
variable {Z : ℝ}

theorem diff_size (P : Finset ℂ) (i j : ℕ) :
    ‖∑ x ∈ P ×ˢ P, tone (i*radius x) * conj (tone (j*radius x))‖ =
      ‖pulse P (max (i-j) (j-i))‖ := by
  simp_rw [← tone_sub,← sub_mul]
  rcases le_total j i with h|h
  · rw [max_eq_left (by omega)]
    simp [pulse,Nat.cast_sub h]
  rw [max_eq_right (by omega)]
  conv_rhs => rw [← Complex.norm_conj,pulse,map_sum]
  simp_rw [Nat.cast_sub h,← tone_neg,← neg_mul,neg_sub]

def window (Q : ℕ) (p q : Segment) :=
  ‖∑ i ∈ range Q, tone (i*(radius p - radius q))‖^2

theorem window_sum (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn : P.card ≤ n)
    (hF : 1 ≤ F) (hZ : 1 ≤ Z) (h : Spread P (n*F) (Z^100)⁻¹ 1.75)
    {Q : ℕ} (hQ : (Q:ℝ) ≤ Z^115) :
    ∑ p ∈ (P ×ˢ P) ×ˢ (P ×ˢ P), window Q p.1 p.2 ≤
      Q*(2*((n:ℝ)^4*F^2*score)) := by
  unfold window
  simp_rw [mul_sub,tone_sub]
  rw [gram_swap (P ×ˢ P) (range Q) (fun x i => tone (i*radius x)),sum_product]
  simp_rw [diff_size]
  conv_rhs => rw [← card_range Q,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => (two_lag hi (fun j => ‖pulse P j‖^2)
    (fun _ => by positivity)).trans (mul_le_mul_of_nonneg_left (pulse_sum hp hn hF hZ h hQ)
      (by norm_num))

theorem window_lb {Q : ℕ} {p q : Segment} (he : Q*|radius p-radius q| ≤ 1/32) :
    (Q:ℝ)^2/4 ≤ window Q p q := by
  have hunit : ‖unit‖ ≤ 8 := by
    simp [unit,abs_of_pos pi_pos]
    linarith [Real.pi_lt_four]
  have hm (i : ℕ) (hi : i ∈ range Q) :
      (1:ℝ)/2 ≤ (tone (i*(radius p - radius q))).re := by
    let z := unit*((i*(radius p - radius q):ℝ):ℂ)
    have hb : ‖z‖ ≤ 1/4 := by
      have hle : (i:ℝ) ≤ Q := by exact_mod_cast (mem_range.mp hi).le
      rw [show z = _ from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
        Nat.abs_cast]
      have ht := (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans he
      exact (mul_le_mul hunit ht (by positivity) (by norm_num)).trans (by norm_num)
    change (1:ℝ)/2 ≤ (Complex.exp z).re
    have hh := (Complex.abs_re_le_norm _).trans
      (Complex.norm_exp_sub_one_le (show ‖z‖ ≤ 1 by linarith))
    rw [Complex.sub_re,Complex.one_re,abs_le] at hh
    linarith
  have hs := (sum_le_sum hm).trans (le_of_eq (Complex.re_sum ..).symm)
  rw [sum_const,nsmul_eq_mul,card_range] at hs
  have ht := hs.trans (Complex.re_le_norm _)
  rw [window,show (Q:ℝ)^2/4 = (Q*(1/2:ℝ))^2 by ring]
  exact pow_le_pow_left₀ (by positivity) ht _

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
variable {Z : ℝ}

variable {A : Finset Comparison}

theorem window_count (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn : P.card ≤ n)
    (hF : 1 ≤ F) (hZ : 1 ≤ Z) (h : Spread P (n*F) (Z^100)⁻¹ 1.75)
    {Q : ℕ} (hq : 0 < Q) (hQ : (Q:ℝ) ≤ Z^115)
    (hA : A ⊆ (P ×ˢ P) ×ˢ (P ×ˢ P)) (he : ∀ z ∈ A,
      Q*|lengthOf z.1 ^2 - lengthOf z.2 ^2| ≤ 1) :
    (A.card:ℝ)*Q ≤ 8*((n:ℝ)^4*F^2*score) := by
  have hb (z : Comparison) (hz : z ∈ A) : (Q:ℝ)^2/4 ≤ window Q z.1 z.2 := by
    apply window_lb
    rw [radius,radius,← sub_div,neg_sub_neg,abs_div,abs_sub_comm,abs_of_pos (by norm_num :
      (0:ℝ) < 32),← mul_div_assoc]
    have hh := he z hz
    simp only [lengthOf,dist_eq_norm] at hh
    exact div_le_div_of_nonneg_right hh (by norm_num)
  have ht := (sum_le_sum hb).trans ((sum_le_sum_of_subset_of_nonneg hA
    (fun _ _ _ => sq_nonneg _)).trans (window_sum hp hn hF hZ h hQ))
  rw [sum_const,nsmul_eq_mul] at ht
  apply le_of_mul_le_mul_left _ (show 0 < (Q:ℝ) by positivity)
  linarith

theorem proximity (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn : P.card ≤ n)
    (hF : 1 ≤ F) (hZ : 1 ≤ Z) (h : Spread P (n*F) (Z^100)⁻¹ 1.75)
    {t : ℝ} (ht : (Z^115)⁻¹ ≤ t)
    (hA : A ⊆ (P ×ˢ P) ×ˢ (P ×ˢ P))
    (he : ∀ z ∈ A, |lengthOf z.1 ^2 - lengthOf z.2 ^2| ≤ t) :
    (A.card:ℝ) ≤ 16*score*(n:ℝ)^4*F^2*t := by
  have h0 := one_pos.trans_le hZ
  have ht' := lt_of_lt_of_le (by positivity) ht
  rcases le_total 2 t⁻¹ with hq | hq
  · have hh : (⌊t⁻¹⌋₊:ℝ) ≤ t⁻¹ := Nat.floor_le (by positivity)
    have hb := floor_twice hq
    have hq' : 0 < ⌊t⁻¹⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hw := window_count hp hn hF hZ h hq' (hh.trans ((inv_le_iff_one_le_mul₀ ht').mpr
      ((inv_le_iff_one_le_mul₀ (by positivity)).mp ht |>.trans_eq (mul_comm _ _)))) hA
      (fun z hz => (mul_le_mul hh (he z hz) (abs_nonneg _) (by positivity)).trans_eq
        (inv_mul_cancel₀ ht'.ne'))
    rw [← div_le_iff₀ ht',div_eq_mul_inv]
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) A.card)]
  have ht₂ := (inv_le_iff_one_le_mul₀ ht').mp hq
  have ha : (A.card:ℝ) ≤ (n:ℝ)^4 := by
    have h' := card_le_card hA
    simp only [card_product] at h'
    apply le_trans (Nat.cast_le.mpr h')
    push_cast
    rw [← sq,← sq,← pow_mul]
    gcongr
  have hs := score_pos
  have h₁ : 1 ≤ score * F^2 := one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ hF)
  apply ha.trans
  rw [show 16*score*(n:ℝ)^4*F^2*t = (n:ℝ)^4*(score*F^2*(16*t)) by ring]
  exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h₁ (by linarith))

end Beat

end Erdos89.Spatial

end
