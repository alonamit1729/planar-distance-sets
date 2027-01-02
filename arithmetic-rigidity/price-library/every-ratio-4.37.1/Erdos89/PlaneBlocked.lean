module

public import Erdos89.WidePlane

@[expose] public section

noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical

namespace Erdos89.Scale

variable {q T C : ℝ} {N : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

def spreadDoubling (q : ℝ) := ⌈level q 500⌉₊
def spreadCut (q : ℝ) := ⌈exp (level q 3010)⌉₊
def spreadRepeats (q T : ℝ) := ⌈4*T/level q 2999⌉₊

theorem Large.spread_k (h : Large N q C) : Cap (spreadDoubling q) (501*q/10000) := by
  exact ((Cap.unit _).ceil (show 0 ≤ 500*q/10000 by linarith [h.size])).mono
    (by linarith [h.size])

theorem Large.spread_rank (h : Large N q C) :
    Cap (rankBound (spreadDoubling q)) (2020*q/10000) := by
  have := h.spread_k
  unfold rankBound
  push_cast
  cap_bound
  linarith [h.size]

theorem Large.spread_loss (h : Large N q C) :
    9*(spreadDoubling q:ℝ) + loss (spreadDoubling q) ≤ level q 4050 := by
  have := h.spread_k
  have := h.spread_rank
  unfold loss level
  cap_bound
  rw [max_def]
  split <;> linarith [h.size]

theorem Large.spread_side_budget (h : Large N q C) :
    exp (9*(spreadDoubling q:ℝ) + loss (spreadDoubling q)) *
    ((2*(spreadCut q:ℝ)+1)^rankBound (spreadDoubling q))^2 ≤ exp (level q 5100) := by
  have he : 2*(spreadCut q:ℝ)+1 ≤ exp (level q 3011) := by
    have hh : Cap (spreadCut q:ℝ) (level q 3010+1) := (Cap.unit _).ceil (level_pos ..).le
    cap_bound
    rw [max_def]
    split <;> linarith [h.tall (show (1:ℝ) ≤ 3010 by norm_num),h.step (show (3010:ℝ)+1 ≤ 3011 by norm_num)]
  have hr : Cap ((2*(spreadCut q:ℝ)+1)^rankBound (spreadDoubling q)) (level q 5040) := by
    refine ⟨by positivity,(pow_le_pow_left₀ (by positivity) he _).trans ?_⟩
    rw [← Real.exp_nat_mul,exp_le_exp]
    have := h.spread_rank
    unfold level
    cap_bound
    linarith [h.size]
  cap_bound
  linarith [h.spread_loss,h.level_mono (show (4050:ℝ) ≤ 5040 by norm_num),
    h.step (show (5040:ℝ)+1 ≤ 5100 by norm_num), level_pos q 5040]

theorem Size.spread_side_cut (hs : Size q ι) (h : Large N q C) (I : Finset ι) :
    2*(I.card:ℝ) * (1+exp (level q 3004))^(2*I.card) ≤ spreadCut q := by
  have he : 1+exp (level q 3004) ≤ exp (level q 3005) := by
    cap_bound
    rw [max_eq_right (level_pos ..).le]
    linarith [h.tall (show (1:ℝ) ≤ 3004 by norm_num),h.step (show (3004:ℝ)+1 ≤ 3005 by norm_num)]
  have hi := hs.sub I
  have hr : Cap ((1+exp (level q 3004))^(2*I.card)) (level q 3007) := by
    refine ⟨by positivity,(pow_le_pow_left₀ (by positivity) he _).trans ?_⟩
    rw [← Real.exp_nat_mul,exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
    unfold level
    cap_bound
    linarith [h.size]
  apply le_trans _ (Nat.le_ceil _)
  cap_bound
  linarith [h.level_ge (show (1:ℝ) ≤ 3007 by norm_num),h.size,
    h.step (show (3007:ℝ)+1 ≤ 3010 by norm_num)]

theorem Large.spread_rate_half (h : Large N q C) : exp (-level q 2999) ≤ 1/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),← exp_zero]
  cap_bound
  linarith [h.tall (show (1:ℝ) ≤ 2999 by norm_num)]

theorem Size.spread_final_error (hs : Size q ι) (h : Large N q C) (I : Finset ι)
    (ht : level q 7000 ≤ T) :
    exp (-level q 2999)^spreadRepeats q T *
      ((rankBound (spreadDoubling q):ℝ)*(2*I.card)*exp (3*T)) ≤ exp (level q 2) := by
  have he : 4*T ≤ (spreadRepeats q T:ℝ)*level q 2999 :=
    (div_le_iff₀ (level_pos _ _)).mp (Nat.le_ceil _)
  have := h.spread_rank
  have := hs.sub I
  rw [← Real.exp_nat_mul]
  cap_bound
  linarith [h.level_ge (show (1:ℝ) ≤ 7000 by norm_num),h.size,level_pos q 2]

theorem Large.spread_resolution (h : Large N q C) (T : ℝ) :
    exp (T-level q 6001)*(5*exp (level q 2)) ≤ exp (T-level q 6000) := by
  cap_bound
  linarith [h.tall (show (1:ℝ) ≤ 6000 by norm_num),
    h.level_mono (show (2:ℝ) ≤ 6000 by norm_num),h.step (show (6000:ℝ)+1 ≤ 6001 by norm_num)]

theorem Large.spreadRepeats_bound (h : Large N q C) (ht : level q 7000 ≤ T) :
    (spreadRepeats q T:ℝ)*level q 2999 ≤ 5*T := by
  have hp := (level_pos q 7000).trans_le ht
  have hh := Nat.ceil_lt_add_one (show 0 ≤ 4*T/level q 2999 from
    div_nonneg (by positivity) (level_pos ..).le)
  have he := mul_lt_mul_of_pos_right hh (level_pos q 2999)
  rw [add_mul,div_mul_cancel₀ _ (level_pos q 2999).ne'] at he
  unfold spreadRepeats
  linarith [h.level_mono (show (2999:ℝ) ≤ 7000 by norm_num)]

theorem Size.spread_deficit (hs : Size q κ) (h : Large N q C) (ht : level q 7000 ≤ T) :
    Fintype.card κ * level q 6001 + ((spreadRepeats q T:ℝ) *
      (19*spreadDoubling q + 2*level q 500) + spreadDoubling q) ≤ T / level q 60 := by
  have hc : Fintype.card κ * level q 6001 * level q 60 ≤ level q 6062 := by
    unfold Size at hs
    unfold level
    cap_bound
    linarith [h.size]
  have hu : (19*(spreadDoubling q:ℝ) + 2*level q 500)*level q 60 ≤ level q 570 := by
    have := h.spread_k
    unfold level
    cap_bound
    rw [max_def]
    split <;> linarith [h.size]
  have hb : (spreadDoubling q:ℝ)*level q 60 ≤ level q 570 := by
    have := h.spread_k
    unfold level
    cap_bound
    linarith [h.size]
  have hd : 100*level q 570 ≤ level q 2999 := by
    linarith [h.step (show (570:ℝ)+1 ≤ 2999 by norm_num),level_pos q 570]
  rw [le_div_iff₀ (level_pos _ _),add_mul,add_mul,mul_assoc (spreadRepeats q T:ℝ)]
  apply le_trans (add_le_add hc (add_le_add
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) hb))
  have hh := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (spreadRepeats q T) : (0:ℝ) ≤ _)
  linarith [h.spreadRepeats_bound ht,h.step (show (6062:ℝ)+1 ≤ 7000 by norm_num),
    h.level_mono (show (570:ℝ) ≤ 6062 by norm_num),level_pos q 6062]

end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

def spreadF (q : ℝ) := exp (level q 450)
def arcU (q : ℝ) := exp (level q 3000)

theorem spread_room (h : Large n q C) :
    spreadF q ^ 400000 ≤ exp (level q 500) := by
  unfold spreadF
  rw [← Real.exp_nat_mul,exp_le_exp]
  norm_num
  linarith [h.step (show (450:ℝ)+1 ≤ 500 by norm_num),level_pos q 450]

theorem spread_width (h : Large n q C) :
    exp (level q 5100)*(2800*(spreadF q)^49*exp (-level q 6000)^(0.75:ℝ)) <
      1 / spreadF q^250000 := by
  unfold spreadF
  rw [one_div,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_mul,
    ← exp_neg,← mul_assoc,← mul_assoc,mul_right_comm (exp (level q 5100)) (2800:ℝ),← exp_add]
  have he : (2800:ℝ) ≤ exp (level q 450) := by
    linarith [h.tall (show (1:ℝ) ≤ 450 by norm_num),Real.add_one_le_exp (level q 450)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (exp_pos _).le) (exp_pos _).le)
  rw [← exp_add,← exp_add,exp_lt_exp]
  norm_num
  linarith [h.step (show (5100:ℝ)+1 ≤ 6000 by norm_num),
    h.level_mono (show (450:ℝ) ≤ 5100 by norm_num),level_pos q 5100]

theorem max_occupancy (h : Large n q C) (ht : level q 7000 ≤ T)
    (he : exp T = Z^100) (hZ : 0 < Z) (hx : (X.card:ℝ) ≤ Z^177*(spreadF q)^48)
    (hx' : 0 < (X.card:ℝ)) :
    log X.card < 2*T - T/level q 60 := by
  have h₁ : T = (100:ℝ)*log Z := by
    rw [← log_exp T,he,log_pow]; norm_num
  have h₂ := log_le_log hx' hx
  rw [log_mul (by positivity) (by unfold spreadF; positivity),log_pow,log_pow,spreadF,log_exp] at h₂
  norm_num at h₂
  have h₃ : T/level q 60 ≤ T/10 := by
    exact div_le_div_of_nonneg_left ((level_pos ..).le.trans ht) (by norm_num)
      (by linarith [h.tall (show (1:ℝ) ≤ 60 by norm_num)])
  linarith [h.step (show (450:ℝ)+1 ≤ 7000 by norm_num),level_pos q 450]

theorem plane_digits (h : Large n q C) (ht : level q 7000 ≤ T)
    (he : exp T = Z^100) (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hX : X ⊆ labels P (Z^100)⁻¹)
    (d : Label) (hd : d ∈ 4 • X - 4 • X) : ‖corner Bool d‖ ≤ exp (3*T) := by
  have hb := h.tall (show (1:ℝ) ≤ 7000 by norm_num)
  have hw : 32 ≤ exp T := by linarith [Real.add_one_le_exp T]
  apply le_trans (b:=(↑(4:ℕ):ℝ)*(4*exp T))
  · refine diff_bound (corner Bool) ?_ 4 d hd
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hX ha)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (hX hb)
    rw [← he,← stamp_plane,← stamp_plane]
    have h₁ := corner_diff pack T x y
    rw [norm_sub_rev,dilate,dilate] at h₁
    apply (norm_le_norm_sub_add _ (exp T • pack x - exp T • pack y)).trans
    apply (add_le_add h₁ (norm_sub_le ..)).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    linarith [mul_le_mul_of_nonneg_left ((pack_le x).trans (hp x hx)) (exp_pos T).le,
      mul_le_mul_of_nonneg_left ((pack_le y).trans (hp y hy)) (exp_pos T).le]
  · norm_num
    rw [show 3*T = T+(T+T) by ring,exp_add]
    have h₁ : (16:ℝ) ≤ exp (T+T) := by linarith [Real.add_one_le_exp (T+T)]
    linarith [mul_le_mul_of_nonneg_left h₁ (exp_pos T).le]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

theorem plane_full (hn : Large n q C) (ht : level q 7000 ≤ T)
    (he : exp T = Z^100) (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hX : X ⊆ labels P (Z^100)⁻¹)
    {c : ℂ} (hg : (arcU q ^ 10)⁻¹ ≤ ‖1-c‖ ∧ ‖1-c‖ ≤ (arcU q)⁻¹)
    (hB : Matched X (corner Bool) (turn c) (level q 500) (exp (level q 2)))
    (hs : Additive.Small X (spreadDoubling q))
    (hw : Wide X (corner Bool) (exp (level q 5100)) (2*exp (T-level q 6000))) :
    2*T - T / level q 60 ≤ log X.card := by
  have h₀ : Size q Unit := by
    unfold Size
    simp only [Fintype.card_unit,Nat.cast_one]
    exact ⟨by norm_num,Real.one_le_exp_iff.mpr (by linarith [hn.size])⟩
  have h₁ : Size q Bool := by
    unfold Size
    simp only [Fintype.card_bool,Nat.cast_ofNat]
    exact ⟨by norm_num,by linarith [Real.add_one_le_exp (q/10000),hn.size]⟩
  have hspec := turn_spectrum 1 c
  have hf (_ : Unit) : 1-c ≠ 0 ∧ ‖(1-c)⁻¹‖ ≤ exp (level q 3004) := by
    have hu : 0 < arcU q := exp_pos _
    have h' : 0 < ‖1-c‖ := lt_of_lt_of_le (by positivity) hg.1
    refine ⟨norm_pos_iff.mp h',?_⟩
    rw [norm_inv]
    apply le_trans (inv_anti₀ (by positivity) hg.1)
    rw [inv_inv,arcU,← Real.exp_nat_mul,exp_le_exp]
    norm_num
    linarith [hn.step (show (3000:ℝ)+1 ≤ 3004 by norm_num),level_pos q 3000]
  have hx (x : Board) : ‖(turn 1 - turn c) x‖ ≤ exp (-level q 2999)*‖x‖ := by
    rw [turn_sub]
    apply (turn_le _ _).trans
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hg.2
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_) (norm_nonneg _)
    rw [arcU,← Real.exp_neg]
    cap_bound
    linarith [hn.step (show (2999:ℝ)+1 ≤ 3000 by norm_num),
      hn.size,hn.level_ge (show (1:ℝ) ≤ 2999 by norm_num)]
  have hM : Matched X (corner Bool) (turn 1) (level q 500) (exp (level q 2)) := by
    refine ⟨X,Subset.rfl,le_mul_of_one_le_left (by positivity)
      (Real.one_le_exp_iff.mpr (level_pos ..).le),?_⟩
    intro x hx y hy
    refine ⟨_,sub_mem_sub hx hy,?_⟩
    change ‖pack (1*unpack (corner Bool (x-y))) - corner Bool (x-y)‖ ≤ _
    rw [one_mul,pack_unpack,sub_self,norm_zero]
    positivity
  have hc := h₀.spread_side_cut hn univ
  have hN := h₀.spread_final_error hn univ ht
  rw [card_univ] at hc hN
  have hD := hspec.density (exp_pos _).le hf hx (exp_pos _).le hn.spread_rate_half hc
    (Additive.detects_grid _) hs hM hB hw (exp_pos _).le hn.spread_side_budget
    (plane_digits hn ht he hp hX) (exp_pos _).le (exp_pos _).le hN
    (hn.spread_resolution _) (exp_pos _)
  have hdef := h₁.spread_deficit hn ht
  rw [Fintype.card_bool,Nat.cast_ofNat] at hD hdef
  linarith only [hD,hdef]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

theorem Cluster.block_pair (hc : Cluster P n Z (spreadF q) m)
    (hn : Large n q C) (ht : level q 7000 ≤ T) (he : exp T = Z^100)
    (H : AnglePair P Z (spreadF q) m (arcU q) X Y i g h) : False := by
  let W := X ∩ labels P (Z^100)⁻¹
  have hf := hc.Fpos
  have hf' : 1 ≤ spreadF q := le_trans (by norm_num) hc.wide
  have hm := one_pos.trans_le hc.min
  obtain ⟨A,ha,hl,hd⟩ := H.self_hit hc.tiny hc.wide hm
  have hW : W ⊆ labels P (Z^100)⁻¹ := inter_subset_right
  have h₀ := (Nat.cast_le.mpr (card_le_card hW)).trans hc.label_cap
  have h₁ : m/(spreadF q)^250000 ≤ (W.card:ℝ) := hl.trans (Nat.cast_le.mpr (card_le_card ha))
  have h₂ : 0 < (W.card:ℝ) := lt_of_lt_of_le (by positivity) h₁
  have h₃ := max_occupancy hn ht he hc.pos
    (h₀.trans (mul_le_mul_of_nonneg_right hc.max (by positivity))) h₂
  apply h₃.not_ge
  have hroom (j : ℕ) (hj : j ≤ 150000) :
      m*(spreadF q)^j ≤ exp (level q 500)*(m/(spreadF q)^250000) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc,← pow_add,mul_comm _ m]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hf' (by omega :
      j+250000 ≤ 400000)).trans (spread_room hn)) hm.le
  have hg : (arcU q ^ 10)⁻¹ ≤ ‖1-relative i g h‖ ∧ ‖1-relative i g h‖ ≤ (arcU q)⁻¹ := by
    rw [relative_gap i g H.second]
    exact H.gaps
  apply plane_full hn ht he hc.unit hW hg
  · refine ⟨A,ha,h₀.trans ((hroom 48 (by decide)).trans
      (mul_le_mul_of_nonneg_left hl (exp_pos _).le)),?_⟩
    intro x hx y hy
    obtain ⟨d,hd,hb⟩ := hd x hx y hy
    exact ⟨d,hd,hb.trans (by linarith [Real.add_one_le_exp (level q 2),hn.tall (show (1:ℝ) ≤ 2 by norm_num)])⟩
  · refine ⟨Nat.ceil_pos.mpr (level_pos ..),card_pos.mp (Nat.cast_pos.mp h₂),?_⟩
    have hs : W-W ⊆ X-X := sub_subset_sub inter_subset_left inter_subset_left
    exact (Nat.cast_le.mpr (card_le_card hs)).trans (H.left.2.trans
      ((hroom 140000 (by decide)).trans (mul_le_mul
        (exp_le_exp.mpr (Nat.le_ceil _)) h₁ (by positivity) (exp_pos _).le)))
  · rw [sub_eq_add_neg,exp_add]
    apply hc.broad he (exp_le_exp.mpr (by
      linarith [hn.level_mono (show (6000:ℝ) ≤ 7000 by norm_num)]))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (level_pos ..).le)) hW
    apply lt_of_lt_of_le _ h₁
    have hr := mul_lt_mul_of_pos_right (spread_width hn) hm
    convert hr using 1 <;> ring

theorem ScaleOK.arc_bounds (sc : ScaleOK n Z (spreadF q)) (hn : Large n q C)
    (ht : level q 7000 ≤ T) (he : exp T = Z^100) :
    (spreadF q)^50000 ≤ arcU q ∧ arcU q ≤ Z := by
  constructor
  · unfold spreadF arcU
    rw [← Real.exp_nat_mul,exp_le_exp]
    norm_num
    linarith [hn.step (show (450:ℝ)+1 ≤ 3000 by norm_num),level_pos q 450]
  · rw [arcU,← Real.le_log_iff_exp_le sc.pos]
    have h₁ : T = (100:ℝ)*log Z := by
      rw [← log_exp T,he,log_pow]; norm_num
    linarith [hn.step (show (3000:ℝ)+1 ≤ 7000 by norm_num),level_pos q 3000]

theorem Traffic.impossible (hc : Traffic P n Z (spreadF q)) (hn : Large n q C)
    (hq : Quota n b (spreadF q)) (hlog : level q 3000 ≤ b)
    (ht : level q 7000 ≤ T) (he : exp T = Z^100)
    (hf : Few P n b) (hd : Dense P n b 256) : False := by
  obtain ⟨hu,hZ⟩ := hc.arc_bounds hn ht he
  have hz := (pow_le_pow_right₀ hq.oneF (show 400 ≤ 50000 by decide)).trans (hu.trans hZ)
  obtain ⟨E,-,m,I,hI⟩ := hc.cover hq hz hf hd
  obtain ⟨X,Y,i,g,h,hp⟩ := hI.two_angles hq hu hZ (by rwa [arcU,log_exp])
  exact hI.cluster.block_pair hn ht he hp


end Erdos89.Spatial

end
