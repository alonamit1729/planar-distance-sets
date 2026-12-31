module

public import Application.CompleteSteps
public import Application.BoxBlocks
public import Application.TerminalOverlap
public import Reusable.Analysis.GridLogCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree inside a box from point and comparison counts
-/

public section
open MeasureTheory Real Finset WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 10000000


private theorem box_initial {Y : Type} [Fintype Y] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (z : Y → E)
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (a : Fin (Module.finrank ℝ E) → ℝ) {J M : ℝ} {r : ℕ}
    (hM : 320 ≤ M) (hJ : 1 ≤ J) (hd : (Module.finrank ℝ E : ℝ) ≤ 4 * r)
    (hz : ∀ x, ‖z x‖ ≤ exp J) :
    log ((univ.image (fun x => gridIndex a (exp (-(2 * (0 : ℕ) * J))) (e (z x)))).card : ℝ) ≤
      M * r * J := by
  have h := log_card_image_gridIndex_le univ (fun x => (e (z x)).ofLp) a
    (B := J) (T := 2 * (0 : ℕ) * J) (by simp; linarith) (fun x _ i => by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (e (z x)) i).trans ((e.norm_map _).le.trans (hz x)))
  rw [Fintype.card_fin,Nat.cast_zero,mul_zero,zero_mul] at h
  rw [Nat.cast_zero,mul_zero,zero_mul]
  refine h.trans ?_
  have hc : log 4 + (J + 0) ≤ 4 * J := by
    linarith only [hJ,log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  refine (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans ?_
  have hu := mul_le_mul_of_nonneg_right hd (show 0 ≤ 4 * J by linarith)
  have h' : 16 * r * J ≤ M * r * J := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [hM]) (Nat.cast_nonneg _)) (by linarith)
  linarith only [hu,h']

private theorem uniform_count {X : Type} [Fintype X] {u v : ℝ} (hu : 0 < u)
    (h : u ≤ Fintype.card X * v) :
    ∃ d : X → ℝ, (∀ a, 0 < d a) ∧ ∑ a, d a = 1 ∧ ∑ a, d a ^ 2 ≤ v / u := by
  have hn : (0 : ℝ) < Fintype.card X := by
    by_contra! hn
    rw [le_antisymm hn (Nat.cast_nonneg _),zero_mul] at h
    exact hu.not_ge h
  refine ⟨fun _ => (Fintype.card X : ℝ)⁻¹,fun _ => inv_pos.mpr hn,?_,?_⟩
  · rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hn.ne']
  · rw [sum_const,card_univ,nsmul_eq_mul,sq,← mul_assoc,mul_inv_cancel₀ hn.ne',one_mul]
    rw [inv_eq_one_div,div_le_div_iff₀ hn hu,one_mul,mul_comm v]
    exact h

/-- Uniform §29 bound using unscaled coordinates and a rich set of
retained comparisons. The arithmetic cell estimate is needed on just
one translated grid. The same shift works throughout the proof. -/
theorem box_affine_le_log {M C : ℝ} {F : Type} [Fintype F] [Nonempty F]
    (K : F → Type) [∀ f, RCLike (K f)] (hM : 320 ≤ M) (hC : 1 ≤ C)
    (spatial : SpatialBound C) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ t : BoxParameters M, H ≤ t.q →
      let : NeZero t.r := ⟨Nat.ne_of_gt t.r_pos⟩
      ∀ (f : Fin t.r → F) {Y : Type} [Fintype Y] [DecidableEq Y]
        (x : Y → ℂ) (s : Finset ((Y × Y) × (Y × Y)))
        (blocks : ∀ u : Fin t.r, PointBlock (K (f u)) Y ↥(motionLabels x s) t.q),
      let k := fun n => K (f (blockIndex t.r n))
      let p := fun n => blocks (blockIndex t.r n)
      let dim := Module.finrank ℝ (TangentSum k t.r)
      ∀ (e : TangentSum k t.r ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)) (a : Fin dim → ℝ)
        (b : ↥(motionLabels x s) → TangentSum k t.r),
      let cell y := gridIndex a (exp (-(t.q^40))) (e (pointPrefix p t.r y))
      0 < t.n → Fintype.card Y = t.n → Function.Injective x →
      (∀ q ∈ s, IsComparison x q) →
      (∀ q ∈ s, let g := directMotion x q
                let k := ((directMatches x g.1 g.2).card : ℝ)
                let k₀ := exp (log (2 * (t.n : ℝ)) ^ (3 / 20 : ℝ))
                k₀ ≤ k ∧ k ≤ (t.n : ℝ) / k₀) →
      (t.n : ℝ) ^ 3 * log (2 * t.n) ≤ s.card * exp t.A →
      (∀ y, ‖pointPrefix p t.r y‖ ≤ exp (t.q ^ 12)) →
      (∀ j, ∀ v ∈ allMatches x j, pointPrefix p t.r v.2 =
        comparisonSlope p t.r j (pointPrefix p t.r v.1) + b j) →
      (∀ u, ((univ.filter fun y => cell y = u).card : ℝ) / Fintype.card Y ≤
        exp (-(dim : ℝ) * t.q ^ 40 + M * t.q ^ 2)) →
      (t.r : ℝ) ≤ H * log t.q := by
  classical
  obtain ⟨H,hH,hb⟩ := box_blocks_le_log K (by linarith only [hM] : 1 ≤ M) hC
    (zero_le_one : (0 : ℝ) ≤ 1) 3 spatial
  refine ⟨max H 4,hH.trans (le_max_left ..),?_⟩
  intro t hq _ f Y _ _ x s blocks k p dim e a b cell hn hcard hx hc hk hrich hz hact hcell
  obtain ⟨hj,hj',hm⟩ := gridScale_bounds t.q_ge
  let J := gridScale t.q
  let m := ⌈exp (t.q ^ 12)⌉₊
  have hJ := (one_le_pow₀ t.q_ge).trans hj
  have hq4 : 4 ≤ t.q := (le_max_right ..).trans hq
  have hjt : 2 * J ≤ t.q ^ 40 := by
    have h := mul_le_mul_of_nonneg_right hq4 (pow_nonneg (zero_le_one.trans t.q_ge) 12)
    rw [mul_comm t.q,← pow_succ] at h
    norm_num at h
    exact le_trans (by unfold J; linarith only [hj',h] : 2 * J ≤ t.q ^ 13)
      (pow_le_pow_right₀ t.q_ge (by decide))
  have hv : 2 * t.q ^ 40 ≤ t.q ^ 41 := by
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [hq4]) (by positivity)
  obtain ⟨steps,_,hT,hT'⟩ := exists_complete_steps hJ hjt
  have hmatch (v : ↥s) : v.val.1 ∈ allMatches x (labelOf x v) ∩ (univ ×ˢ univ) :=
    mem_inter.mpr ⟨(directMotion_spec hx (hc _ v.property)).2.1,by simp⟩
  obtain ⟨Λ,fl,dl,side,group,fine,hside,hcode,P⟩ := exists_lower_tower p
    (labelOf x) (fun v : ↥s => v.val) (allMatches x) univ e a 0 0 b hJ hm hT hv
    (fun y _ => (hz y).trans (exp_le_exp.mpr (by unfold J at hjt; linarith only [hjt,hj,hJ])))
    hmatch (by intro j v h; simpa using hact j v (mem_inter.mp h).1)
    (by intros; simp) (by intro j; simp [le_of_lt (exp_pos _)])
    (by intro j; simp [le_of_lt (exp_pos _)])
  let := fl
  let := dl
  have hn' : (1 : ℝ) ≤ t.n := by exact_mod_cast hn
  have hp : 0 < (t.n : ℝ) ^ 3 * log (2 * t.n) :=
    mul_pos (by positivity) (log_pos (by linarith only [hn']))
  obtain ⟨w,hw,h₁,h₂⟩ := uniform_count (X := ↥s) hp (v := exp t.A)
    (by simpa only [Fintype.card_coe] using hrich)
  let t' : BoxParameters M := {t with J := J, J_ge := hj, J_le := hj'}
  refine le_trans (hb t' ((le_max_left ..).trans hq) ?_)
    (mul_le_mul_of_nonneg_right (le_max_left ..) (log_nonneg t.q_ge))
  refine ⟨f,Y,Fin dim → ℤ,↥(motionLabels x s),fun _ => Fin dim → ℤ,Λ,inferInstance,
    inferInstance,inferInstance,inferInstance,fun _ => inferInstance,fl,dl,
    x,s,w,univ,cell,pointCell p t.r e a J,side,group,m,steps,M * t.q ^ 2,
    16 * t.r * J,(fun j u => (blocks u).rescale (zoom J j)),fine,
    hcard,hx,hc,hk,by simp,hw,h₁,h₂,hT,hT',hcell,?_,fun j _ => hcode j,P,
    box_initial (pointPrefix p t.r) e a hM hJ (point_dimension_le k t.r)
      (fun y => (hz y).trans (exp_le_exp.mpr hj)),?_,le_rfl,?_⟩
  · intro i
    have ht := NestedGrid.terminal_cover_steps
      (fun y => (e (pointPrefix p t.r y)).ofLp) a a (zero_le_one.trans hJ) hT' i
    rw [Fintype.card_fin] at ht
    exact ht.trans (exp_le_exp.mpr (NestedGrid.terminal_cover_cost_le k t.r hJ))
  · exact hside.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _)) (zero_le_one.trans hJ))
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hM]) (Nat.cast_nonneg _))
      (zero_le_one.trans hJ)

end PriceEntropy
