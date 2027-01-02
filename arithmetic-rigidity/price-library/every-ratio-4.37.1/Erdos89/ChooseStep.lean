module

public import Erdos89.SampleEntropy

@[expose] public section

/-!
# Entropy at a grid scale

The grids at successive levels may have different shifts. The chain rule
needed to find an efficient step does not require exact nesting.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Scale
open Law Motion

namespace Mesh

variable {Ω α β ι : Type*} [Fintype ι] {p : Law Ω}
    {X : Ω → ι → ℝ} {Y : Ω → α} {V : Ω → β}
    {u v : ι → ℝ} {t s b r ρ w T a q C : ℝ} {n m N : ℕ}


def bin (t a : ℝ) (x : ι → ℝ) (i : ι) := ⌊exp t*x i + a⌋

omit [Fintype ι] in
theorem gap (u v : ι → ℝ) (i : ι) (t a : ℝ) :
    |((bin t a u i - bin t a v i : ℤ):ℝ)| ≤ exp t * |u i - v i| + 1 := by
  simp only [bin,Int.cast_sub]
  have hh : |exp t * u i - exp t * v i| = exp t * |u i - v i| := by
    rw [← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  rw [← hh,abs_le]
  constructor <;> linarith [Int.floor_le (exp t*u i+a),Int.lt_floor_add_one (exp t*u i+a),
    Int.floor_le (exp t*v i+a),Int.lt_floor_add_one (exp t*v i+a),
    le_abs_self (exp t*u i-exp t*v i),neg_le_abs (exp t*u i-exp t*v i)]

omit [Fintype ι] in
theorem same_bin (h : bin t a u = bin t a v) (i : ι) :
    exp t * |u i - v i| ≤ 1 := by
  have he : ⌊exp t*u i+a⌋ = ⌊exp t*v i+a⌋ := congrFun h i
  have h₁ := Int.floor_le (exp t*u i+a)
  have h₂ := Int.lt_floor_add_one (exp t*u i+a)
  rw [he] at h₁ h₂
  rw [← abs_of_pos (exp_pos t),← abs_mul,abs_le]
  constructor <;> linarith [Int.floor_le (exp t*v i+a),Int.lt_floor_add_one (exp t*v i+a)]

theorem cardinal {A : Finset (ι → ℤ)} (hr : 0 ≤ r)
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ i, |((x i-y i:ℤ):ℝ)| ≤ exp r+1) :
    (A.card:ℝ) ≤ exp (Fintype.card ι * (r+10)) := by
  let m := ⌈exp r+1⌉₊
  have hm : 2*(m:ℝ)+1 ≤ exp (r+10) := by
    rw [exp_add]
    have he : 7 ≤ exp 10 := by linarith [add_one_le_exp 10]
    unfold m
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ exp r+1),
      one_le_exp hr,mul_le_mul_of_nonneg_left he (exp_pos r).le]
  rw [exp_nat_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hm (Fintype.card ι))
  exact grid_card (fun x hx y hy i => (h x hx y hy i).trans (Nat.le_ceil _))

theorem bound (hr : 0 ≤ r)
    (hx : ∀ x ∈ p.space, ∀ y ∈ p.space, ∀ i, exp t * |X x i-X y i| ≤ exp r) (a : ℝ) :
    p.ent (bin t a ∘ X) ≤ Fintype.card ι * (r+10) := by
  have hh : ((p.values (bin t a ∘ X)).card:ℝ) ≤ exp (Fintype.card ι * (r+10)) := by
    apply cardinal hr
    intro i hi j hj k
    obtain ⟨x,hx',rfl⟩ := p.mem_values.mp hi
    obtain ⟨y,hy',rfl⟩ := p.mem_values.mp hj
    exact (gap ..).trans (add_le_add (hx x hx' y hy' k) le_rfl)
  obtain ⟨x,hx⟩ := p.nonempty
  exact (p.ent_bound _).trans ((log_le_iff_le_exp
    (Nat.cast_pos.mpr (card_pos.mpr ⟨_,p.val_mem _ hx⟩))).mpr hh)

theorem change (p : Law Ω) (X : Ω → ι → ℝ) (ht : t ≤ s) (a b : ℝ) :
    p.ent (bin t a ∘ X) ≤ p.ent (bin s b ∘ X) + Fintype.card ι * (0+10:ℝ) := by
  apply p.ent_cost
  intro j _
  apply cardinal le_rfl
  intro i hi l hl k
  obtain ⟨x,_,hx,rfl⟩ := p.mem_after.mp hi
  obtain ⟨y,_,hy,rfl⟩ := p.mem_after.mp hl
  have he : bin s b (X x) = bin s b (X y) := hx.trans hy.symm
  rw [exp_zero]
  exact (gap ..).trans (add_le_add ((mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr ht) (abs_nonneg _)).trans (same_bin he k)) le_rfl)

theorem efficient (p : Law Ω) (V : Ω → β) (D : ℕ → Ω → α)
    (hm : 0 < m)
    (hh : m*r ≤ p.ent (D m) - p.ent (D 0) - p.ent V) :
    ∃ i < m, r ≤ p.cond (D (i+1)) (joint (D i) V) := by
  have ht : ∑ _i ∈ range m, r ≤ ∑ i ∈ range m, p.cond (D (i+1)) (joint (D i) V) := by
    rw [sum_const,card_range,nsmul_eq_mul]
    apply hh.trans
    have he : p.ent (D m) ≤ p.ent (joint (D m) V) :=
      p.ent_mono fun _ _ _ _ h => congrArg Prod.fst h
    apply le_trans _ (show ∑ i ∈ range m, (p.ent (joint (D (i+1)) V) -
        p.ent (joint (D i) V)) ≤ _ from ?_)
    · rw [sum_range_sub (fun i => p.ent (joint (D i) V))]
      linarith [p.subadd (D 0) V]
    apply sum_le_sum
    intro i _
    rw [Law.cond]
    apply sub_le_sub_right
    apply p.ent_mono
    exact fun _ _ _ _ e => Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).2
  obtain ⟨i,hi,hv⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hm.ne') ht
  exact ⟨i,mem_range.mp hi,hv⟩

end Mesh
end Erdos89.Scale

end

/-!
# Choosing a shift avoiding coarse boundaries

A finite set of shifts suffices. For each input point and each real
coordinate, at most one of the shifts is bad.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Scale
open Law Motion

namespace Mesh

variable {Ω α β ι : Type*} [Fintype ι] {p : Law Ω}
    {X : Ω → ι → ℝ} {Y : Ω → α} {V : Ω → β}
    {u v : ι → ℝ} {t s b r ρ w T a q C : ℝ} {n m N : ℕ}


def edge (ρ x : ℝ) : Prop := ∃ z : ℤ, |x-z| < ρ

def nearEdge (ρ t a : ℝ) (u : ι → ℝ) : Prop := ∃ i, edge ρ (exp t*u i + a)

theorem edge_unique (hρ : 0 ≤ ρ) (hN : 2*ρ*N ≤ 1) (x : ℝ) :
    ((range N).filter fun i : ℕ => edge ρ (x+2*ρ*i)).card ≤ 1 := by
  have hn {i j : ℕ} (hi : i < j) (hj : j < N) :
      2*ρ ≤ 2*ρ*j - 2*ρ*i ∧ 2*ρ*j - 2*ρ*i ≤ 1 - 2*ρ := by
    have h₁ : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
    have h₂ : (j:ℝ)+1 ≤ N := by exact_mod_cast hj
    constructor <;> nlinarith [mul_nonneg hρ (Nat.cast_nonneg (α:=ℝ) i)]
  have he {i j : ℕ} (hi : i < j) (hj : j < N)
      (he : edge ρ (x+2*ρ*i)) (he' : edge ρ (x+2*ρ*j)) : False := by
    obtain ⟨z,hz⟩ := he
    obtain ⟨w,hw⟩ := he'
    obtain ⟨h₁,h₂⟩ := hn hi hj
    rw [abs_lt] at hz hw
    have h₃ : z < w := Int.cast_lt (R:=ℝ) |>.mp (by linarith)
    have h₄ : w < z+1 := Int.cast_lt (R:=ℝ) |>.mp (by push_cast;linarith)
    omega
  rw [card_le_one]
  intro i hi j hj
  obtain ⟨hi,he₁⟩ := mem_filter.mp hi
  obtain ⟨hj,he₂⟩ := mem_filter.mp hj
  exact le_antisymm (le_of_not_gt fun h => he h (mem_range.mp hi) he₂ he₁)
    (le_of_not_gt fun h => he h (mem_range.mp hj) he₁ he₂)

theorem bad_count (hρ : 0 ≤ ρ) (hN : 2*ρ*N ≤ 1) (t : ℝ) (u : ι → ℝ) :
    ∑ j ∈ range N, (if nearEdge ρ t (2*ρ*j) u then (1:ℝ) else 0) ≤ Fintype.card ι := by
  rw [sum_boole]
  apply Nat.cast_le.mpr
  let B := fun i => (range N).filter fun j : ℕ => edge ρ (exp t*u i + 2*ρ*j)
  apply le_trans (b:= (univ.biUnion B).card)
  · apply card_le_card
    intro j hj
    obtain ⟨hj,i,he⟩ := mem_filter.mp hj
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hj,he⟩⟩
  apply card_biUnion_le.trans
  simpa [B] using (sum_le_sum (s:=univ) (fun i _ => edge_unique hρ hN (exp t*u i)))

theorem shift (p : Law Ω) (X : Ω → ι → ℝ) (hρ : 0 ≤ ρ)
    (hn : 0 < N) (hN : 2*ρ*N ≤ 1) (t : ℝ) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
    p.avg (fun x => if nearEdge ρ t a (X x) then 1 else 0) ≤ Fintype.card ι / (N:ℝ) := by
  have hh := p.avg_le (f:=fun x => ∑ j ∈ range N,
    (if nearEdge ρ t (2*ρ*j) (X x) then (1:ℝ) else 0)) (fun x _ => bad_count hρ hN t (X x))
  rw [p.avg_sum] at hh
  have he : (Fintype.card ι:ℝ) = ∑ _j ∈ range N, (Fintype.card ι:ℝ) / (N:ℝ) := by
    rw [sum_const,nsmul_eq_mul,card_range,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  obtain ⟨j,hj,hj'⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hn.ne') (hh.trans_eq he)
  exact ⟨_,by positivity,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hj).le)
    (by positivity : 0 ≤ 2*ρ)).trans hN,hj'⟩

theorem stable {x y : ℝ} (hx : ¬edge ρ x) (hy : |y-x| < ρ) : ⌊y⌋ = ⌊x⌋ := by
  have h (n : ℤ) : ρ ≤ |x-n| := le_of_not_gt fun e => hx ⟨n,e⟩
  have h₁ := h ⌊x⌋
  have h₂ := h (⌊x⌋ + 1)
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))] at h₁
  rw [Int.cast_add,Int.cast_one,abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one _))] at h₂
  rw [abs_lt] at hy
  exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩

end Mesh
end Erdos89.Scale

end

/-!
# Encoding a motion to fine operator accuracy
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Scale
open Law Motion

namespace Mesh

variable {Ω α β ι : Type*} [Fintype ι] {p : Law Ω}
    {X : Ω → ι → ℝ} {Y : Ω → α} {V : Ω → β}
    {u v : ι → ℝ} {t s b r ρ w T a q C : ℝ} {n m N : ℕ}


def coeff (A : Module.End ℝ (ι → ℝ)) (i : ι × ι) := A (Pi.single i.2 1) i.1

def code (w : ℝ) (A : Module.End ℝ (ι → ℝ)) := bin (2*w) 0 (coeff A)

theorem from_coeff (A : Module.End ℝ (ι → ℝ)) (u : ι → ℝ) (i : ι) :
    A u i = ∑ j, u j * coeff A (i,j) := by
  have he : u = ∑ j, u j • (Pi.single j 1 : ι → ℝ) := by
    simp only [← Pi.single_smul',smul_eq_mul,mul_one,univ_sum_single]
  conv => lhs; rw [he]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,coeff]

theorem code_close {A B : Module.End ℝ (ι → ℝ)}
    (hd : (Fintype.card ι:ℝ) ≤ exp w) (he : code w A = code w B) (u : ι → ℝ) :
    ‖(A-B) u‖ ≤ exp (-w)*‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ exp (-w)*‖u‖)).mpr
  intro i
  rw [LinearMap.sub_apply,Pi.sub_apply,from_coeff,from_coeff,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ (‖u‖ * exp (-(2*w))) ?_).trans
  · rw [card_univ,nsmul_eq_mul,mul_left_comm]
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (exp_pos _).le)
      (norm_nonneg _))
    rw [← exp_add,show w + -(2*w) = -w by ring,mul_comm]
  intro j _
  rw [← mul_sub,norm_mul]
  apply mul_le_mul (norm_le_pi_norm u j) _ (norm_nonneg _) (norm_nonneg _)
  rw [Real.norm_eq_abs,exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  rw [mul_comm]
  exact same_bin he _

theorem code_size {A : Ω → Module.End ℝ (ι → ℝ)} (h : Large N q C)
    (hp : ∀ x ∈ p.space, ∀ u, ‖A x u‖ ≤ distortion q * ‖u‖)
    (hd : Size q ι) :
    p.ent (fun x => code (level q 30) (A x)) ≤ level q 40 := by
  have he (x) (hx : x ∈ p.space) (i : ι × ι) :
      |coeff (A x) i| ≤ distortion q := by
    rw [← Real.norm_eq_abs,coeff]
    apply (norm_le_pi_norm _ _).trans
    apply (hp x hx _).trans
    apply mul_le_of_le_one_right (distortion_pos _).le
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    rw [Pi.single_apply]
    split <;> simp
  have hc (x) (hx : x ∈ p.space) (y) (hy : y ∈ p.space) (i) :
      exp (2*level q 30)*|coeff (A x) i - coeff (A y) i| ≤ exp (level q 31) := by
    apply (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (he _ hx i) (he _ hy i)))
      (exp_pos _).le).trans
    unfold distortion
    cap_bound
    rw [max_self]
    linarith [h.step (show (30:ℝ)+1 ≤ 31 by norm_num),
      h.level_mono (show (1:ℝ) ≤ 30 by norm_num),h.tall (le_refl 1)]
  apply (bound (p:=p) (X:=fun x => coeff (A x)) (t:=2*level q 30)
    (level_pos q 31).le hc 0).trans
  rw [Fintype.card_prod,Nat.cast_mul]
  have hs := Layers.Size_level hd
  apply (mul_le_mul (mul_le_mul hs hs (Nat.cast_nonneg _) (level_pos ..).le)
    (show level q 31 + 10 ≤ level q 32 by
      linarith [h.step (show (31:ℝ)+1 ≤ 32 by norm_num),h.tall (show (1:ℝ) ≤ 31 by norm_num)])
    (by linarith [level_pos q 31]) (by exact mul_nonneg (level_pos ..).le (level_pos ..).le)).trans
  rw [← level_add,← level_add]
  exact h.level_mono (by norm_num)

end Mesh
end Erdos89.Scale

end

/-!
# The cost of coarse cells, rounding, and boundary avoidance
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Scale
open Law Motion

namespace Mesh

variable {Ω α β ι : Type*} [Fintype ι] {p : Law Ω}
    {X : Ω → ι → ℝ} {Y : Ω → α} {V : Ω → β}
    {u v : ι → ℝ} {t s b r ρ w T a q C : ℝ} {n m N : ℕ}


theorem spare (h : Large N q C) (ht : level q 400 ≤ T)
    (hd : r ≤ level q 2) :
    r*(level q 30 + 20 + T/level q 100) + 4*(T/level q 60) + 1001*q +
      level q 40 ≤ T / level q 30 := by
  have hp := (level_pos ..).trans_le ht
  have h₁ : level q 40 ≤ T/level q 60 := by
    rw [le_div_iff₀ (level_pos ..),← level_add]
    exact (h.level_mono (by norm_num)).trans ht
  have h₂ : r * (level q 30 + 20) ≤ T/level q 60 := by
    apply le_trans _ h₁
    apply (mul_le_mul hd (show level q 30+20 ≤ level q 31 by
      linarith [h.step (show (30:ℝ)+1 ≤ 31 by norm_num),h.tall (show (1:ℝ) ≤ 30 by norm_num)])
      (by linarith [level_pos q 30]) (level_pos ..).le).trans
    rw [← level_add]
    exact h.level_mono (by norm_num)
  have h₃ : r*(T/level q 100) ≤ T/level q 60 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (level_pos ..) (level_pos ..)]
    rw [mul_comm r,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply (mul_le_mul_of_nonneg_right hd (level_pos ..).le).trans
    rw [← level_add]
    exact h.level_mono (by norm_num)
  have h₄ : 1001*q ≤ level q 40 := by
    linarith [h.level_ge (show (1:ℝ) ≤ 40 by norm_num),h.ge]
  have h₅ : 8*(T/level q 60) ≤ T/level q 30 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (level_pos ..) (level_pos ..),mul_comm 8,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith [h.step (show (30:ℝ)+1 ≤ 60 by norm_num),level_pos q 30]
  linarith

theorem steps (h : Large N q C) (ht : level q 400 ≤ T)
    (hd : r ≤ level q 2) (hr : 0 ≤ r) :
    (⌈T / level q 30⌉₊:ℝ) * (r*level q 30-1) ≤
      (r*T - 4*(T/level q 60) - 1001*q - r*10) -
        r*(T/level q 100+10) - level q 40 := by
  have hp := (level_pos ..).trans_le ht
  have hh := Nat.ceil_lt_add_one (div_nonneg hp.le (level_pos q 30).le)
  have hv := mul_le_mul_of_nonneg_right hh.le (level_pos q 30).le
  rw [add_mul,div_mul_cancel₀ _ (level_pos ..).ne',one_mul] at hv
  linarith [spare h ht hd,mul_le_mul_of_nonneg_left hv hr,Nat.le_ceil (T/level q 30)]

theorem shifts (p : Law Ω) (X : Ω → ι → ℝ) (h : Large N q C)
    (hd : (Fintype.card ι:ℝ) ≤ level q 2) (t : ℝ) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      p.avg (fun x => if nearEdge (exp (-level q 30/4)) t a (X x) then 1 else 0)
        ≤ exp (-level q 30/8) := by
  let m := ⌈exp (level q 30/6)⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (exp_pos _)
  have hv := h.tall (show (1:ℝ) ≤ 30 by norm_num)
  have hu : 2 * exp (-level q 30/4) * m ≤ 1 := by
    apply le_trans _ exp_zero.le
    have he : Cap (m:ℝ) (level q 30/6+1) :=
      (Cap.unit _).ceil (by linarith)
    cap_bound
    linarith
  obtain ⟨a,ha,ha',ht⟩ := shift p X (exp_pos _).le hm hu t
  refine ⟨a,ha,ha',ht.trans ?_⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
  apply hd.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.le_ceil (exp (level q 30/6))) (exp_pos _).le)
  rw [← exp_add,show level q 2 = exp (2*q/10000) from rfl,exp_le_exp]
  linarith [h.level_ge (show (1:ℝ) ≤ 30 by norm_num),h.ge]

def GoodStep (p : Law Ω) (X : Ω → ι → ℝ) (V : Ω → β)
    (T w t a b : ℝ) : Prop :=
  0 ≤ t ∧ t < T ∧ 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
  p.avg (fun x => if nearEdge (exp (-w/4)) t a (X x) then 1 else 0) ≤ exp (-w/8) ∧
  Fintype.card ι * w - 1 ≤ p.cond (bin (t+w) b ∘ X) (joint (bin t a ∘ X) V)

end Mesh
end Erdos89.Scale

end

/-!
# Finding a coarse grid with a nearly full refinement
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Scale
open Law Motion

namespace Mesh

variable {Ω α β ι : Type*} [Fintype ι] {p : Law Ω}
    {X : Ω → ι → ℝ} {Y : Ω → α} {V : Ω → β}
    {u v : ι → ℝ} {t s b r ρ w T a q C : ℝ} {n m N : ℕ}


theorem choose_step (h : Large N q C) (hT : level q 400 ≤ T)
    (hd : (Fintype.card ι:ℝ) ≤ level q 2)
    (hx : ∀ x ∈ p.space, ∀ y ∈ p.space, ∀ i, |X x i-X y i| ≤ exp (T/level q 100))
    (hv : p.ent V ≤ level q 40)
    (hl : Fintype.card ι * T - 4*(T/level q 60) - 1001*q ≤ p.ent (bin T 0 ∘ X)) :
    ∃ t a b, GoodStep p X V T (level q 30) t a b := by
  let w := level q 30
  have hw : 0 < w := level_pos ..
  have ht := (level_pos ..).trans_le hT
  let m := ⌈T/w⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (div_pos ht hw)
  choose a h₁ h₂ he using fun j : ℕ => shifts p X h hd (j*w)
  let D := fun j : ℕ => bin (j*w) (a j) ∘ X
  have hb : p.ent (D 0) ≤ Fintype.card ι * (T/level q 100 + 10) := by
    apply bound (div_nonneg ht.le (level_pos ..).le)
    intro x hx' y hy' i
    rw [Nat.cast_zero,zero_mul,exp_zero,one_mul]
    exact hx _ hx' _ hy' _
  have hh := change p X (t:=T) (s:=m*w)
    ((div_le_iff₀ hw).mp (Nat.le_ceil _)) 0 (a m)
  have he' : Fintype.card ι * T - 4*(T/level q 60) - 1001*q -
      Fintype.card ι * 10 ≤ p.ent (D m) := by
    rw [zero_add] at hh
    exact sub_le_iff_le_add.mpr (hl.trans hh)
  have hk : (m:ℝ) * (Fintype.card ι * w - 1) ≤ p.ent (D m) - p.ent (D 0) - p.ent V :=
    (steps h hT hd (Nat.cast_nonneg _)).trans (sub_le_sub (sub_le_sub he' hb) hv)
  obtain ⟨i,hi,hi'⟩ := efficient p V D hm hk
  refine ⟨i*w,a i,a (i+1),mul_nonneg (Nat.cast_nonneg _) hw.le,
    (lt_div_iff₀ hw).mp (Nat.lt_ceil.mp hi),h₁ _,h₂ _,h₁ _,h₂ _,he i,?_⟩
  unfold D at hi'
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hi'
  exact hi'

end Mesh

open Mesh

namespace RealGrid

variable {P : Finset ℂ} {q C : ℝ} {R : Finset Comparison} (D : RealGrid P q)

abbrev Space := D.γ × D.β

def point (z : Comparison) : D.Space ⊕ D.Space → ℝ :=
  Sum.elim (D.z (Sample.source z)) (D.z (Sample.target z))

def motionCode (z : Comparison) := Mesh.code (level q 30) (D.M (ofPair z))

theorem terminal_entropy (h : Large P.card q C) (s : Sample P D.E q D.A R) :
    Fintype.card (D.Space ⊕ D.Space) * D.T - 4*(D.T/level q 60) - 1001*q ≤
      s.law.ent (Mesh.bin D.T 0 ∘ D.point) := by
  rw [Fintype.card_sum,Nat.cast_add,← two_mul]
  apply (D.pair_entropy h s).trans
  apply s.law.ent_mono
  intro x _ y _ he
  apply Prod.ext
  · ext1 i
    change ⌊exp D.T * D.z (Sample.source x) i⌋ = ⌊exp D.T * D.z (Sample.source y) i⌋
    simpa only [Function.comp_apply,Mesh.bin,point,Sum.elim_inl,add_zero] using
      congrFun he (Sum.inl i)
  ext1 i
  change ⌊exp D.T * D.z (Sample.target x) i⌋ = ⌊exp D.T * D.z (Sample.target y) i⌋
  simpa only [Function.comp_apply,Mesh.bin,point,Sum.elim_inr,add_zero] using
    congrFun he (Sum.inr i)

theorem grid_step (h : Large P.card q C) (s : Sample P D.E q D.A R) :
    ∃ t a b, GoodStep s.law D.point D.motionCode D.T (level q 30) t a b := by
  have ht : level q 400 ≤ D.T := by
    rw [D.resolution]
    exact h.level_mono (by linarith [D.shape.bounds.1])
  have hd : (Fintype.card (D.Space ⊕ D.Space):ℝ) ≤ level q 2 := by
    rw [Fintype.card_sum,Nat.cast_add]
    have hn : (Fintype.card D.Space:ℝ) ≤ level q 1 := Layers.Size_level D.size
    linarith [h.step (show (1:ℝ)+1 ≤ 2 by norm_num),level_pos q 1]
  refine choose_step h ht hd ?_ ?_ (D.terminal_entropy h s)
  · intro x hx y hy i
    have hx' := mem_product.mp (s.left_mem hx)
    have hy' := mem_product.mp (s.left_mem hy)
    rw [← Real.norm_eq_abs]
    cases i with
    | inl j =>
      exact (norm_le_pi_norm (D.z _ - D.z _) j).trans (D.diameter _ hx'.1 _ hy'.1)
    | inr j =>
      exact (norm_le_pi_norm (D.z _ - D.z _) j).trans (D.diameter _ hx'.2 _ hy'.2)
  exact code_size (A:=fun x => D.M (ofPair x)) h
    (fun x hx => (D.acts _ (s.motions _ hx)).upper) D.size

theorem close (h : Large P.card q C) {x y : Comparison}
    (he : D.motionCode x = D.motionCode y) (u : D.Space → ℝ) :
    ‖(D.M (ofPair x) - D.M (ofPair y)) u‖ ≤ exp (-level q 30)*‖u‖ := by
  apply code_close _ he
  exact D.size.out (by linarith [h.level_ge (show (1:ℝ) ≤ 30 by norm_num),h.ge])

end RealGrid
end Erdos89.Scale

end
