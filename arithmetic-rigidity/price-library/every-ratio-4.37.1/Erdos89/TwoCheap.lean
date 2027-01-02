module

public import Erdos89.FullCut
public import Erdos89.GridLabels
public import Erdos89.CrossEnergy

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

def disk (P : Finset ℂ) (x : ℂ) (u : ℝ) := P.filter fun y => ‖y-x‖ ≤ u
def Spread (P : Finset ℂ) (H v s : ℝ) : Prop :=
  ∀ x : ℂ, ∀ u : ℝ, v ≤ u → ((disk P x u).card:ℝ) ≤ H*u^s

theorem Spread.mono (h : Spread P H v s) (he : E ⊆ P) :
    Spread E H v s := fun x u hu =>
  le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ he))) (h x u hu)

abbrev Label := Bool → ℤ

def label (u : ℝ) (x : ℂ) := Axes.plane.cell (u⁻¹ • x)
def labels (P : Finset ℂ) (u : ℝ) := P.image (label u)
def patch (P : Finset ℂ) (u : ℝ) (j : Label) :=
  P.filter fun x => ∃ y ∈ P, label u y = j ∧ ‖x-y‖ ≤ u

theorem label_diam (hu : 0 < u) (he : label u x = label u y) : ‖x-y‖ ≤ 2*u := by
  have h := Axes.plane.near he
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hu,inv_mul_le_iff₀ hu] at h
  linarith

theorem patch_le (hu : 0 < u) (P : Finset ℂ) (y : ℂ) :
    patch P u (label u y) ⊆ disk P y (3*u) := by
  intro x hx
  obtain ⟨hx,z,hz,he,ht⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,by linarith [norm_sub_le_norm_sub_add_norm_sub x z y, label_diam hu he]⟩

theorem patch_load (P : Finset ℂ) (hu : 0 < u) (x : ℂ) :
    ((labels P u).filter (fun j => x ∈ patch P u j)).card ≤ 49 := by
  suffices h : (((labels P u).filter (fun j => x ∈ patch P u j)).card:ℝ) ≤ gridCount Bool 3 by
    norm_num [gridCount] at h
    exact_mod_cast h
  apply grid_card
  intro j hj k hk i
  obtain ⟨y,_,rfl,hy⟩ := (mem_filter.mp (mem_filter.mp hj).2).2
  obtain ⟨z,_,rfl,hz⟩ := (mem_filter.mp (mem_filter.mp hk).2).2
  apply (Axes.plane.gap ..).trans
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hu]
  have hm : u⁻¹ * ‖y-z‖ ≤ 2 := by
    rw [inv_mul_le_iff₀ hu]
    linarith [norm_sub_le_norm_sub_add_norm_sub y x z,norm_sub_rev x y]
  norm_num; linarith

theorem patch_total (P : Finset ℂ) (hu : 0 < u) :
    (∑ j ∈ labels P u, ((patch P u j).card:ℝ)) ≤ 49*P.card := by
  have e : (∑ j ∈ labels P u, (patch P u j).card) =
      ∑ x ∈ P, ((labels P u).filter (fun j => x ∈ patch P u j)).card := by
    unfold patch
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x hx => sum_congr rfl fun j _ => by simp [hx]
  have h := sum_le_sum (s := P) (fun x _ => patch_load P hu x)
  rw [← e,sum_const,smul_eq_mul,mul_comm] at h
  exact_mod_cast h

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

def short (P : Finset ℂ) (u : ℝ) := (Spin.All P).filter (fun r => lengthOf r.1 ≤ u)

theorem short_cover (P : Finset ℂ) (hu : 0 < u) :
    ((short P u).card:ℝ) ≤
    ∑ i ∈ labels P u, ∑ j ∈ labels P u, ((Motion.cross (patch P u i) (patch P u j)).card:ℝ) := by
  let Q (i j : Label) := Motion.cross (patch P u i) (patch P u j)
  have h {p : Segment} (hp : p ∈ P.offDiag) (hl : lengthOf p ≤ u) :
      ∃ i ∈ labels P u, p ∈ (patch P u i).offDiag := by
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hp
    refine ⟨label u p.1,mem_image_of_mem _ hx,mem_offDiag.mpr
      ⟨mem_filter.mpr ⟨hx,p.1,hx,rfl,by simpa using hu.le⟩,
        mem_filter.mpr ⟨hy,p.1,hx,rfl,?_⟩,hn⟩⟩
    rwa [norm_sub_rev,← dist_eq_norm]
  have ht : short P u ⊆ (labels P u).biUnion fun i => (labels P u).biUnion (Q i) := by
    intro r hr
    obtain ⟨hr,hl⟩ := mem_filter.mp hr
    obtain ⟨hx,hy,e⟩ := mem_comparisons.mp hr
    obtain ⟨i,hi,ha⟩ := h hx hl
    obtain ⟨j,hj,hb⟩ := h hy (e ▸ hl)
    exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨j,hj,mem_cross.mpr ⟨ha,hb,e⟩⟩⟩
  have hc : (short P u).card ≤ ∑ i ∈ labels P u, ∑ j ∈ labels P u, (Q i j).card :=
    (card_le_card ht).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
  exact_mod_cast hc

theorem Spread.short_count (h : Spread P H v s) (hs : s ≤ 2) (hH : 0 ≤ H)
    (hc : SparseCount C) (hc' : 0 ≤ C) (hu : 0 < u) (hv : v ≤ u) :
    ((short P u).card:ℝ) ≤ 400000*C*L P.card*(P.card:ℝ)^2*H*u^s := by
  let N (i : Label) : ℝ := (patch P u i).card
  have hN (i) (hi : i ∈ labels P u) : N i ≤ 9*H*u^s := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    apply (Nat.cast_le.mpr (card_le_card (patch_le hu P x))).trans
    apply (h x (3*u) (by linarith)).trans
    rw [mul_rpow (by norm_num) hu.le,← mul_assoc,mul_comm 9]
    have h3 : (3:ℝ)^s ≤ 9 := (rpow_le_rpow_of_exponent_le (by norm_num) hs).trans (by norm_num)
    gcongr
  have hn (i : Label) : 0 ≤ N i := Nat.cast_nonneg _
  have hl := log_scale_nonneg P.card
  apply (short_cover P hu).trans
  calc
    _ ≤ ∑ i ∈ labels P u, ∑ j ∈ labels P u, 16*C*L P.card * (N i*N j) * (9*H*u^s) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj =>
        (hc.cross_bound (A := patch P u i) (B := patch P u j) (P := P) hc' (filter_subset ..) (filter_subset ..)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [sq]
      exact mul_le_mul (hN i hi) (hN j hj) (hn j) (by positivity)
    _ = 16*C*L P.card * (∑ i ∈ labels P u, N i)^2 * (9*H*u^s) := by
      rw [sq,sum_mul]
      simp only [mul_sum,sum_mul]
    _ ≤ 16*C*L P.card * ((49:ℝ)*P.card)^2 * (9*H*u^s) := by
      have ht : 0 ≤ ∑ i ∈ labels P u, N i := sum_nonneg fun _ _ => hn _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht (patch_total P hu) 2) (by positivity))
        (by positivity)
    _ = ( 345744:ℝ)*C*L P.card*(P.card:ℝ)^2*H*u^s := by ring
    _ ≤ _ := by gcongr; norm_num

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

theorem log2_le (hn : 1 ≤ n) : (Nat.log 2 n:ℝ) ≤ 2*Real.log n := by
  have hk : (2:ℝ) ^ Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have he := Real.log_le_log (by positivity) hk
  rw [Real.log_pow] at he
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]

theorem many_scales (hn : 1 ≤ n) (hv : 0 < v) (ht : 1 ≤ v*n) :
    ∃ k : ℕ, (k:ℝ)+1 ≤ 8*L n ∧ 2 ≤ v*2^k := by
  refine ⟨Nat.log 2 n + 2,?_,?_⟩
  · push_cast
    linarith [log2_le hn,log_le_L hn,log_scale (n:=n) (by exact_mod_cast hn)]
  · have hh : (n:ℝ) < 2 ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [show Nat.log 2 n + 2 = Nat.log 2 n + 1 + 1 from rfl,pow_succ]
    nlinarith [mul_lt_mul_of_pos_left hh hv]

variable {α : Type*} {A : Finset α} {f wgt : α → ℝ}

theorem ring_sum {M : ℝ} (hv : 0 < v) (_hM : 0 ≤ M)
    (hw : ∀ i ∈ A, 0 ≤ wgt i)
    (h₀ : ∑ i ∈ A.filter (fun i => f i ≤ v), wgt i ≤ M)
    (h : ∀ r : ℝ, v ≤ r →
      ∑ i ∈ A.filter (fun i => r < f i ∧ f i ≤ r*2), wgt i ≤ M) (k : ℕ) :
    ∑ i ∈ A.filter (fun i => f i ≤ v*2^k), wgt i ≤ (k+1:ℝ)*M := by
  induction k with
  | zero => simpa using h₀
  | succ k ih =>
    rw [pow_succ,← mul_assoc,← sum_filter_add_sum_filter_not _ (fun i => f i ≤ v*2^k)]
    have hle : v ≤ v*2^k := le_mul_of_one_le_right hv.le (one_le_pow₀ (by norm_num))
    push_cast
    rw [add_mul,one_mul]
    apply add_le_add
    · exact (sum_le_sum_of_subset_of_nonneg (fun i hi => by
        obtain ⟨hi,hf⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hf⟩)
        (fun i hi _ => hw i (mem_filter.mp hi).1)).trans ih
    · rw [filter_filter]
      simpa only [not_le,and_comm] using h _ hle

theorem whole_sum {M : ℝ} (hn : 1 ≤ n) (hv : 0 < v) (ht : 1 ≤ v*n) (hM : 0 ≤ M)
    (hb : ∀ i ∈ A, f i ≤ 2) (hw : ∀ i ∈ A, 0 ≤ wgt i)
    (h₀ : ∑ i ∈ A.filter (fun i => f i ≤ v), wgt i ≤ M)
    (h : ∀ r : ℝ, v ≤ r →
      ∑ i ∈ A.filter (fun i => r < f i ∧ f i ≤ r*2), wgt i ≤ M) :
    ∑ i ∈ A, wgt i ≤ 8*L n*M := by
  obtain ⟨k,hk,hv'⟩ := many_scales hn hv ht
  have hs := ring_sum hv hM hw h₀ h k
  rw [filter_eq_self.mpr (fun i hi => (hb i hi).trans hv')] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right hk hM)

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {α : Type*} {A : Finset α} {f wgt : α → ℝ}

theorem decay_sum {M D : ℝ} (hn : 1 ≤ n) (hv : 0 < v) (ht : 1 ≤ v*n) (hM : 0 ≤ M)
    (hD : 0 ≤ D) (hs : 0 ≤ s) (hs' : s ≤ 2)
    (hb : ∀ i ∈ A, f i ≤ 2) (hw : ∀ i ∈ A, 0 ≤ wgt i)
    (hd : ∀ i ∈ A, wgt i * (max v (f i))^s ≤ D)
    (h : ∀ r : ℝ, v ≤ r → ((A.filter fun i => f i ≤ r).card:ℝ) ≤ M*r^s) :
    ∑ i ∈ A, wgt i ≤ 32*L n*M*D := by
  have ht' {T : Finset α} (hT : T ⊆ A) (r : ℝ) (hr : v ≤ r)
      (he : ∀ i ∈ T, r ≤ max v (f i) ∧ f i ≤ r*2) :
      ∑ i ∈ T, wgt i ≤ 4*M*D := by
    have hr' := hv.trans_le hr
    have hc : (T.card:ℝ) ≤ M*(r*2)^s :=
      (Nat.cast_le.mpr (card_le_card (fun i hi => mem_filter.mpr
        ⟨hT hi,(he i hi).2⟩))).trans (h _ (by linarith))
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hr' s)
    rw [sum_mul]
    calc
      _ ≤ ∑ _i ∈ T, D := sum_le_sum fun i hi =>
        (mul_le_mul_of_nonneg_left (rpow_le_rpow hr'.le (he i hi).1 hs) (hw i (hT hi))).trans
          (hd i (hT hi))
      _ ≤ M*(r*2)^s*D := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hc hD
      _ ≤ M*(r^s*4)*D := by
        rw [mul_rpow hr'.le (by norm_num : (0:ℝ) ≤ 2)]
        have hh : (2:ℝ)^s ≤ 4 :=
          (rpow_le_rpow_of_exponent_le (by norm_num) hs').trans (by norm_num)
        gcongr
      _ = _ := by ring
  rw [show 32*L n*M*D = 8*L n*(4*M*D) by ring]
  apply whole_sum hn hv ht (by positivity) hb hw
  · exact ht' (filter_subset ..) v le_rfl fun i hi =>
      ⟨le_max_left ..,by linarith [(mem_filter.mp hi).2]⟩
  intro r hr
  exact ht' (filter_subset ..) r hr fun i hi =>
    ⟨le_max_of_le_right (mem_filter.mp hi).2.1.le,(mem_filter.mp hi).2.2⟩

theorem toll_decay {t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Shade.toll a t * t^(1.05:ℝ) ≤ a^(0.05:ℝ) := by
  rcases le_total t a with h | h
  · apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (rpow_nonneg ht.le (1.05:ℝ))).trans
    apply le_trans _ (rpow_le_rpow ht.le h (by norm_num : (0:ℝ) ≤ 0.05))
    rw [show (1.05:ℝ) = 1+0.05 by norm_num,rpow_add ht,rpow_one]
    apply le_of_eq; field_simp
  · apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (rpow_nonneg ht.le (1.05:ℝ))).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have he : (1:ℝ) = 0.05+0.95 := by norm_num
    have ht' : (2:ℝ) = 0.95+1.05 := by norm_num
    calc
      _ = a^(0.05:ℝ)*a^(0.95:ℝ)*t^(1.05:ℝ) := by rw [← rpow_add ha,← he,rpow_one]
      _ ≤ a^(0.05:ℝ)*t^(0.95:ℝ)*t^(1.05:ℝ) := by gcongr
      _ = _ := by rw [mul_assoc,← rpow_add ht,← ht',rpow_two]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

theorem large_log (h : P.card ≤ n) : L P.card ≤ L n := by
  by_cases he : P.card = 0
  · simpa [he,L] using log_scale_nonneg n
  exact L_mono (by omega) h

theorem Spread.toll_rate (hn : 1 ≤ n) (hP : P.card ≤ n) (hp : ∀ y ∈ P, ‖y‖ ≤ 1)
    (hv : 0 < v) (ht : 1 ≤ v*n) (h : Spread P (n*F) v 1.05)
    (hc : SparseCount C) (hc' : 0 ≤ C) (hF : 0 < F) (ha : 0 < a) :
    tollSum (All P) v a ≤ 12800000*C*(L n)^2*n^3*F*a^(0.05:ℝ) := by
  have hl := log_scale_nonneg P.card
  have hl' := log_scale_nonneg n
  let M := 400000*C*L P.card*(P.card:ℝ)^2*(n*F)
  apply le_trans (b := 32*L n*M*a^(0.05:ℝ))
  · unfold tollSum
    refine decay_sum (f := fun r : Comparison => lengthOf r.1) (s:=1.05) (M:=M) hn hv ht
      (by unfold M; positivity) (by positivity) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (mem_comparisons.mp hi).1
      rw [lengthOf,dist_eq_norm]
      linarith [norm_sub_le i.1.1 i.1.2,hp _ hx,hp _ hy]
    · intro i hi
      unfold Shade.toll
      have hm := hv.trans_le (le_max_left v (lengthOf i.1))
      exact le_min (by positivity) (by positivity)
    · exact fun _ _ => toll_decay ha (hv.trans_le (le_max_left ..))
    · exact fun r hr => h.short_count (by norm_num) (by positivity) hc hc' (hv.trans_le hr) hr
  calc
    _ ≤ 32*L n*(400000*C*L n*(n:ℝ)^2*(n*F))*a^(0.05:ℝ) := by
      unfold M
      have hL := large_log hP
      gcongr
    _ = _ := by ring

theorem power_flip {F : ℝ} (hF : 0 < F) : ((F^100)⁻¹)^(0.05:ℝ) = (F^5)⁻¹ := by
  rw [Real.inv_rpow (pow_nonneg hF.le 100), ← Real.rpow_natCast_mul hF.le]
  norm_num

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {K : ℝ}

theorem floor_twice (ht : 2 ≤ u) : u ≤ 2*⌊u⌋₊ := by
  linarith [Nat.lt_floor_add_one u]

structure LowScale (K F : ℝ) (n : ℕ) : Prop where
  big : 100 ≤ F
  wide : F^400 ≤ K
  small : K^2 ≤ n
  logs : L n ≤ F

namespace LowScale

variable (h : LowScale K F n)
include h

theorem fpos : 0 < F := by linarith [h.big]

theorem fp {i : ℕ} (hi : 1 ≤ i) : 100 ≤ F^i :=
  h.big.trans (le_self_pow₀ (by linarith [h.big]) (by omega))

theorem kbig : 100 ≤ K := (h.fp (by decide)).trans h.wide
theorem kpos : 0 < K := by linarith [h.kbig]
theorem kn : K ≤ n := by nlinarith [h.small,h.kbig]
theorem npos : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by linarith [h.kn,h.kbig])
theorem kv : 1 ≤ K⁻¹*n := (le_inv_mul_iff₀ h.kpos).mpr (by simpa using h.kn)

theorem ulog : (Nat.log 2 ⌊F^400⌋₊:ℝ)+1 ≤ 802*log F := by
  have ht : 1 ≤ ⌊F^400⌋₊ := Nat.le_floor (by simp; linarith [h.fp (i:=400) (by decide)])
  have hf := h.fpos
  have hh := Real.log_le_log (show 0 < (⌊F^400⌋₊:ℝ) by positivity)
    (Nat.floor_le (pow_nonneg hf.le 400))
  rw [Real.log_pow] at hh
  have hhh := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith [h.big] : 2 ≤ F)
  push_cast at hh
  linarith [log2_le ht,log_two_gt_d9]

theorem lU : F^200 ≤ ⌊F^400⌋₊ ∧ 4*F^200 ≤ (F^100)⁻¹*⌊F^400⌋₊ := by
  have hf := h.fpos
  have hp := h.fp (i:=400) (by decide)
  have hu := floor_twice (show 2 ≤ F^400 by linarith)
  constructor
  · have ht : 2*F^200 ≤ F^400 := by
      rw [show (400:ℕ) = 200+200 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right (by linarith [h.fp (i:=200) (by decide)]) (by positivity)
    linarith
  rw [le_inv_mul_iff₀ (by positivity)]
  have ht : 8*F^300 ≤ F^400 := by
    rw [show (400:ℕ) = 100+300 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith [h.fp (i:=100) (by decide)]) (by positivity)
  rw [show F^100*(4*F^200) = 4*F^300 by ring]
  linarith

theorem du : 2 ≤ K/F^50 := by
  have hf := h.fpos
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ h.wide
  rw [show (400:ℕ) = 350+50 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right (by linarith [h.fp (i:=350) (by decide)]) (by positivity)

theorem bd : ⌊K*F^50⌋₊ * ⌊K/F^50⌋₊ ≤ n := by
  have hk := h.kpos
  have hf := h.fpos
  suffices hh : (⌊K*F^50⌋₊:ℝ)*⌊K/F^50⌋₊ ≤ n by exact_mod_cast hh
  apply le_trans _ h.small
  apply (mul_le_mul (Nat.floor_le (by positivity : 0 ≤ K*F^50))
    (Nat.floor_le (by positivity : 0 ≤ K/F^50)) (by positivity) (by positivity)).trans_eq
  field_simp

theorem ub : ⌊F^400⌋₊ ≤ ⌊K*F^50⌋₊ := by
  apply Nat.floor_mono
  exact h.wide.trans (le_mul_of_one_le_right h.kpos.le (by linarith [h.fp (i:=50) (by decide)]))

theorem bv : (⌊K*F^50⌋₊:ℝ)*K⁻¹ ≤ F^200 := by
  have hf := h.fpos
  have hk := h.kpos
  rw [← div_eq_mul_inv,div_le_iff₀ hk,mul_comm _ K]
  exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [h.big]) (by decide : 50 ≤ 200)) hk.le)

theorem bd' : (⌊K*F^50⌋₊:ℝ)*(24/⌊K/F^50⌋₊) ≤ F^200 := by
  have hf := h.fpos
  have hk := h.kpos
  have ht := floor_twice h.du
  have hd : 0 < (⌊K/F^50⌋₊:ℝ) := by linarith [h.du]
  rw [← mul_div_assoc,div_le_iff₀ hd]
  calc
    _ ≤ K*F^50*24 := by gcongr; exact Nat.floor_le (by positivity)
    _ ≤ F^100 * (K*F^50) /2 := by
      linarith [show 0 ≤ K*F^50 by positivity,mul_le_mul_of_nonneg_right (h.fp (i:=100) (by decide))
        (show 0 ≤ K*F^50 by positivity)]
    _ = F^200 * (K/F^50) /2 := by field_simp
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left ht (pow_nonneg hf.le 200)]

end LowScale

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {K : ℝ}

theorem LowScale.bill (h : LowScale K F n) (hP : P.card ≤ n) (hp : ∀ y ∈ P, ‖y‖ ≤ 1)
    (hs : Spread P (n*F) K⁻¹ 1.05) (hc : SparseCount C) (hc' : 0 ≤ C) :
    2*((All P).card:ℝ)/F^200 + tollSum (All P) K⁻¹ (F^100)⁻¹ ≤ 13000000*C*n^3 := by
  have hf := h.fpos
  have hk := h.kpos
  have hl := log_scale_nonneg n
  have hl' := log_scale_nonneg P.card
  have hn := h.npos
  have ht : (L n)^2 ≤ F^4 := (pow_le_pow_left₀ hl h.logs 2).trans
    (pow_le_pow_right₀ (by linarith [h.big]) (by decide))
  have hu : L P.card ≤ F^200 := (large_log hP).trans (h.logs.trans
    (le_self_pow₀ (by linarith [h.big]) (by decide)))
  have he : ((All P).card:ℝ) ≤ 16*C*n^3*F^200 :=
    (hc.energy_le hc' P).trans (by gcongr)
  have hr := hs.toll_rate hn hP hp (inv_pos.mpr hk) h.kv hc hc' hf
      (by positivity : 0 < (F^100)⁻¹)
  rw [power_flip hf] at hr
  calc
    _ ≤ 2*(16*C*n^3*F^200)/F^200 + (12800000*C*F^4*n^3*F*(F^5)⁻¹) := by
      apply add_le_add
      · gcongr
      · exact hr.trans (by gcongr)
    _ = 12800032*C*n^3 := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

def LowCost (M : ℝ) : Prop :=
  ∀ {P : Finset ℂ} {A : Finset Comparison} {B n : ℕ} {K F : ℝ},
    LowScale K F n → P.card ≤ n → (∀ y ∈ P, ‖y‖ ≤ 1) → Spread P (n*F) K⁻¹ 1.05 →
    A ⊆ All P → (∀ r ∈ A, LineCap P B r.1) →
    (∀ r ∈ A, ∀ i, (Spin.freq i P (move i r):ℝ) ≤ K*F^50) →
    (A.card:ℝ) ≤ M*(B+1)*(1+log F)*n^3

theorem low_cost : ∃ M, 1 ≤ M ∧ LowCost M := by
  obtain ⟨D,hD⟩ := cuts
  obtain ⟨C,hC,hc⟩ := sparse_count
  have hc' : 0 ≤ C := by linarith
  refine ⟨(D:ℝ)*802 + 60000000*13000000*C,by linarith [Nat.cast_nonneg (α:=ℝ) D],?_⟩
  intro P A B n K F h hP hp hs ha hh hf
  have hk := h.kpos
  have hp' := h.fpos
  have hd : 0 < ⌊K/F^50⌋₊ := Nat.le_floor (by push_cast; linarith [h.du])
  have hj : 0 ≤ log F := Real.log_nonneg (by linarith [h.big])
  apply (hD.double (i:=false) ha hP hp (inv_pos.mpr hk) (pow_pos hp' 200)
    (by positivity : 0 < (F^100)⁻¹) h.lU.1 h.lU.2 h.bv h.bd' hd h.bd h.ub hh
    (fun z hz => ⟨Nat.le_floor (hf z hz false),Nat.le_floor (hf z hz true)⟩)).trans
  have hj' := h.ulog
  have hb := h.bill hP hp hs hc hc'
  calc
    _ ≤ (D:ℝ)*(B+1)*(802*(1+log F))*n^3 + 60000000*(13000000*C*n^3) := by
      gcongr
      linarith
    _ ≤ (D:ℝ)*(B+1)*(802*(1+log F))*n^3 +
        60000000*(13000000*C*n^3)*((B:ℝ)+1)*(1+log F) := by
      apply add_le_add le_rfl
      apply le_trans (le_mul_of_one_le_right (by positivity)
        (show 1 ≤ (B:ℝ)+1 by simp))
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    _ = _ := by ring


end Erdos89.Spatial

end
