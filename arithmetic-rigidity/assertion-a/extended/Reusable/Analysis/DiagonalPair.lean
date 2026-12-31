module

public import Reusable.Analysis.TwoPlaneSplit
public import Reusable.Analysis.QuarterSimilarity
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common diagonalizing coordinates with explicit bounds

Two real lines need a single witness. Two complex planes may use a
different operator to separate the planes and to control the complex
structures on both planes.
-/

public section
open EuclideanSpace
namespace LinearEquiv
variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [RCLike K]

private theorem real_axis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V ≃ₗ[ℝ] ℝ) :
    ∃ s : V ≃ₗ[ℝ] ℝ, (∀ x, ‖x‖ = ‖s x‖) ∧
      ∀ (M : V →L[ℝ] V) (z : ℝ), (∀ x, f (M x) = z * f x) →
      ∀ x, s (M x) = z * s x := by
  have hp : ‖f.symm 1‖ ≠ 0 := norm_ne_zero_iff.mpr (map_ne_zero_iff f.symm
    |>.mpr one_ne_zero)
  let s := f.trans (smulOfNeZero ℝ ℝ ‖f.symm 1‖ hp)
  refine ⟨s,fun x => ?_,fun M z h x => ?_⟩
  · have hx : f x • f.symm 1 = x := by
      rw [← _root_.map_smul, smul_eq_mul, mul_one, symm_apply_apply]
    change ‖x‖ = ‖‖f.symm 1‖ * f x‖
    rw [norm_mul, Real.norm_of_nonneg (norm_nonneg _), mul_comm, ← norm_smul, hx]
  · change ‖f.symm 1‖ * f (M x) = z * (‖f.symm 1‖ * f x)
    rw [h]; ring

private theorem pair_change (e : E ≃ₗ[ℝ] K × K)
    (M N : E →L[ℝ] E) {z w u v : K}
    (h : ∀ x, e (M x) = (z * (e x).1, w * (e x).2))
    (hn : ∀ x, e (N x) = (u * (e x).1, v * (e x).2))
    {A C : ℝ} (hM : ‖M‖ ≤ A) (hz : ‖z‖ ≤ A) (hw : ‖w‖ ≤ A)
    (hd : 1 ≤ A * |‖z‖ - ‖w‖|) (hc : 0 ≤ C)
    (haxis : ∀ (P : Submodule ℝ E) (f : P ≃ₗ[ℝ] K) (T : P →L[ℝ] P) (t : K),
      ‖T‖ ≤ ‖N‖ → (t = u ∨ t = v) → (∀ x, f (T x) = t * f x) →
      ∃ s : P ≃ₗ[ℝ] K, (∀ x, ‖x‖ ≤ ‖s x‖ ∧ ‖s x‖ ≤ C * ‖x‖) ∧
        ∀ (B : P →L[ℝ] P) (c : K), (∀ x, f (B x) = c * f x) →
        ∀ x, s (B x) = c * s x) :
    ∃ S : E ≃ₗ[ℝ] EuclideanSpace K (Fin 2),
      (∀ x, ‖x‖ ≤ ‖S x‖ ∧ ‖S x‖ ≤ 192*A^8*C*‖x‖) ∧
      ∀ (B : E →L[ℝ] E) (c d : K), (∀ x, e (B x) = (c * (e x).1, d * (e x).2)) →
        ∀ x, S (B x) = !₂[c * S x 0, d * S x 1] := by
  obtain ⟨P,Q,s,f,g,_,hs,hp,act⟩ := e.exists_controlled_prod_decomposition M h hM hz hw hd
  obtain ⟨T,R,hT,hR,hf,hg,_⟩ := act N u v hn
  obtain ⟨a,ha,ha'⟩ := haxis P f T u hT (.inl rfl) hf
  obtain ⟨b,hb,hb'⟩ := haxis Q g R v hR (.inr rfl) hg
  let t := ((finTwoArrow ℝ K).symm.trans (WithLp.linearEquiv 2 ℝ (Fin 2 → K)).symm)
  let S := ((s.trans (a.prodCongr b)).trans t).trans
    (smulOfNeZero ℝ (EuclideanSpace K (Fin 2)) 2 (by norm_num))
  have h₀ (x : E) : S x 0 = (2:ℝ) • a (s x).1 := rfl
  have h₁ (x : E) : S x 1 = (2:ℝ) • b (s x).2 := rfl
  refine ⟨S, ?_, ?_⟩
  · intro x
    have h0 := PiLp.norm_apply_le (S x) 0
    have h1 := PiLp.norm_apply_le (S x) 1
    rw [h₀,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h0
    rw [h₁,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h1
    constructor
    · have hh : ‖x‖ ≤ ‖(s x).1‖ + ‖(s x).2‖ := by
        simpa only [hs, Submodule.norm_coe] using norm_add_le ((s x).1:E) ((s x).2:E)
      linarith only [hh,h0,h1,(ha (s x).1).1,(hb (s x).2).1]
    · have hu : ‖S x‖ ≤ ‖S x 0‖ + ‖S x 1‖ := by
        apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
        rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
        nlinarith [mul_nonneg (norm_nonneg (S x 0)) (norm_nonneg (S x 1))]
      rw [h₀,h₁,norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hu
      obtain ⟨hp₀,hp₁⟩ := norm_prod_le_iff.mp (hp x)
      linarith only [hu,(ha (s x).1).2,(hb (s x).2).2,
        mul_le_mul_of_nonneg_left hp₀ hc,mul_le_mul_of_nonneg_left hp₁ hc]
  · intro B c d hB x
    obtain ⟨F,G,_,_,hF,hG,hFG⟩ := act B c d hB
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change S (B x) 0 = c * S x 0
      rw [h₀,h₀,hFG,ha' F c hF,mul_smul_comm]
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change S (B x) 1 = d * S x 1
      rw [h₁,h₁,hFG,hb' G d hG,mul_smul_comm]

/-- A separated pair of real eigenlines admits one expanding change of
coordinates controlling all diagonal operators. -/
theorem exists_controlled_real_pair (e : E ≃ₗ[ℝ] ℝ × ℝ)
    (M : E →L[ℝ] E) {z w : ℝ}
    (h : ∀ x, e (M x) = (z * (e x).1, w * (e x).2))
    {A : ℝ} (hM : ‖M‖ ≤ A) (hz : ‖z‖ ≤ A) (hw : ‖w‖ ≤ A)
    (hd : 1 ≤ A * |‖z‖ - ‖w‖|) :
    ∃ S : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ x, ‖x‖ ≤ ‖S x‖ ∧ ‖S x‖ ≤ 192*A^8*‖x‖) ∧
      ∀ (B : E →L[ℝ] E) (c d : ℝ), (∀ x, e (B x) = (c * (e x).1, d * (e x).2)) →
        ∀ x, S (B x) = !₂[c * S x 0, d * S x 1] := by
  have aux := pair_change e M M h h hM hz hw hd zero_le_one (by
    intro P f _ _ _ _ _
    obtain ⟨s,hs,hs'⟩ := real_axis f
    exact ⟨s,fun x => ⟨(hs x).le, by rw [one_mul,hs x]⟩,hs'⟩)
  simpa only [mul_one] using aux

/-- A real diagonalization into two complex planes can be conditioned using
one modulus gap and one (possibly different) operator with nonreal entries. -/
theorem exists_controlled_complex_pair [FiniteDimensional ℝ E] (e : E ≃ₗ[ℝ] ℂ × ℂ)
    (M N : E →L[ℝ] E) {z w u v : ℂ}
    (h : ∀ x, e (M x) = (z * (e x).1, w * (e x).2))
    (hn : ∀ x, e (N x) = (u * (e x).1, v * (e x).2))
    {A : ℝ} (hM : ‖M‖ ≤ A) (hz : ‖z‖ ≤ A) (hw : ‖w‖ ≤ A)
    (hd : 1 ≤ A * |‖z‖ - ‖w‖|) (hN : ‖N‖ ≤ A)
    (hu : 1 ≤ A*|u.im|) (hv : 1 ≤ A*|v.im|) :
    ∃ S : E ≃ₗ[ℝ] EuclideanSpace ℂ (Fin 2),
      (∀ x, ‖x‖ ≤ ‖S x‖ ∧ ‖S x‖ ≤ 192*A^10*‖x‖) ∧
      ∀ (B : E →L[ℝ] E) (c d : ℂ), (∀ x, e (B x) = (c * (e x).1, d * (e x).2)) →
        ∀ x, S (B x) = !₂[c * S x 0, d * S x 1] := by
  rw [show 192*A^10 = 192*A^8*A^2 by ring]
  refine pair_change e M N h hn hM hz hw hd (sq_nonneg A) ?_
  intro P f T t hT ht hf
  have hp : 1 ≤ A * |t.im| := by rcases ht with rfl|rfl <;> assumption
  have hnz : t.im ≠ 0 := by
    intro he
    rw [he,abs_zero,mul_zero] at hp
    exact one_pos.not_ge hp
  obtain ⟨S,hS,hact⟩ := f.exists_controlled_complex_coordinates T t hf hnz
  have hA := (norm_nonneg N).trans hN
  have hlim : ‖T‖/|t.im| ≤ A^2 := by
    rw [div_le_iff₀ (abs_pos.mpr hnz),sq,mul_assoc]
    exact (hT.trans hN).trans (le_mul_of_one_le_right hA hp)
  exact ⟨S.toLinearEquiv,fun x => ⟨(hS x).1,
    (hS x).2.trans (mul_le_mul_of_nonneg_right hlim (norm_nonneg _))⟩,hact⟩

end LinearEquiv
