module

public import Reusable.Analysis.TwoPlaneSplit
public import Reusable.Analysis.QuarterSimilarity
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reordered orthogonal coordinates for two complex summands

The first block consists of the two first axes. A simultaneous choice
of axes controls the small upper entries even without a gap within a
conjugate pair. The target uses the Euclidean norm on both levels.
-/

public section
open EuclideanSpace PiLp
namespace LinearEquiv

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "H" => PiLp 2 (fun _ : Fin 2 => V)

private noncomputable def packAxes : (ℂ × ℂ) ≃ₗ[ℝ] H where
  toFun z := !₂[!₂[z.1.re,z.2.re],!₂[z.1.im,z.2.im]]
  invFun x := (⟨x 0 0,x 1 0⟩,⟨x 0 1,x 1 1⟩)
  left_inv _ := rfl
  right_inv x := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_smul' t z := by
    simp only [Prod.smul_fst, Prod.smul_snd, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

private theorem packAxes_sq (z w : ℂ) :
    ‖packAxes (z,w)‖^2 = ‖z‖^2 + ‖w‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
  change ‖z.re‖^2 + ‖w.re‖^2 + (‖z.im‖^2 + ‖w.im‖^2) = _
  simp only [Real.norm_eq_abs,sq_abs,Complex.sq_norm,Complex.normSq_apply]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1200000 in
/-- Split two complex planes, and within each use axes giving small upper
entries for almost-real actions. In the reordered coordinates the two
first axes constitute one block. No nonreal witness is required. -/
theorem exists_skew_pair (e : E ≃ₗ[ℝ] ℂ × ℂ)
    (M : E →L[ℝ] E) {z w : ℂ}
    (h : ∀ x, e (M x) = (z * (e x).1, w * (e x).2))
    {A : ℝ} (hM : ‖M‖ ≤ A) (hz : ‖z‖ ≤ A) (hw : ‖w‖ ≤ A)
    (hd : 1 ≤ A * |‖z‖ - ‖w‖|) :
    ∃ (S : E ≃ₗ[ℝ] H) (a b : ℝ), 1 ≤ a ∧ 1 ≤ b ∧
      (∀ x, ‖x‖ ≤ ‖S x‖ ∧ ‖S x‖ ≤ 192*A^8*‖x‖) ∧
      ∀ (N : E →L[ℝ] E) (u v : ℂ), (∀ x, e (N x) = (u * (e x).1, v * (e x).2)) →
        |u.im * a| ≤ ‖N‖ ∧ |v.im * b| ≤ ‖N‖ ∧
        |u.im / a| ≤ |u.im| ∧ |v.im / b| ≤ |v.im| ∧
        ∀ x, S (N x) 0 = !₂[u.re * S x 0 0 - u.im/a * S x 1 0,
                            v.re * S x 0 1 - v.im/b * S x 1 1] ∧
          S (N x) 1 = !₂[u.im*a * S x 0 0 + u.re * S x 1 0,
                         v.im*b * S x 0 1 + v.re * S x 1 1] := by
  obtain ⟨P,Q,s,f,g,_,hs,hp,act⟩ := e.exists_controlled_prod_decomposition M h hM hz hw hd
  obtain ⟨F,a,ha,hf⟩ := f.exists_orthonormal_complex_coordinates
  obtain ⟨G,b,hb,hg⟩ := g.exists_orthonormal_complex_coordinates
  let t := s.trans (F.toLinearEquiv.prodCongr G.toLinearEquiv)
  let S := (t.trans packAxes).trans (smulOfNeZero ℝ H 2 (by norm_num))
  have h₀ (x : E) : S x 0 = (2:ℝ) • !₂[(F (s x).1).re,(G (s x).2).re] := rfl
  have h₁ (x : E) : S x 1 = (2:ℝ) • !₂[(F (s x).1).im,(G (s x).2).im] := rfl
  refine ⟨S,a,b,ha,hb,?_,?_⟩
  · intro x
    have hsq : ‖S x‖^2 = 4 * (‖(s x).1‖^2 + ‖(s x).2‖^2) := by
      change ‖(2:ℝ) • packAxes (F (s x).1,G (s x).2)‖^2 = _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), mul_pow,
        packAxes_sq, F.norm_map, G.norm_map]
      ring
    constructor
    · have hh : ‖x‖ ≤ ‖(s x).1‖ + ‖(s x).2‖ := by
        simpa only [hs, Submodule.norm_coe] using norm_add_le ((s x).1:E) ((s x).2:E)
      apply hh.trans
      apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
      nlinarith only [hsq,sq_nonneg (‖(s x).1‖-‖(s x).2‖),sq_nonneg ‖(s x).1‖,
        sq_nonneg ‖(s x).2‖]
    · have hu : ‖S x‖ ≤ 4 * ‖s x‖ := by
        apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
        obtain ⟨h1,h2⟩ := norm_prod_le_iff.mp (le_refl ‖s x‖)
        nlinarith only [hsq,pow_le_pow_left₀ (norm_nonneg _) h1 2,
          pow_le_pow_left₀ (norm_nonneg _) h2 2,sq_nonneg ‖s x‖]
      linarith only [hu,hp x]
  · intro N u v hn
    obtain ⟨B,C,hB,hC,hf',hg',he⟩ := act N u v hn
    obtain ⟨h1,h2,h3⟩ := hf B u hf'
    obtain ⟨h4,h5,h6⟩ := hg C v hg'
    refine ⟨h1.trans hB,h4.trans hC,h2,h5,fun x => ?_⟩
    rw [h₀,h₀,h₁,h₁,he]
    simp only [(h3 (s x).1).1,(h3 (s x).1).2,(h6 (s x).2).1,(h6 (s x).2).2]
    constructor <;> ext i <;> fin_cases i <;> simp <;> ring

end LinearEquiv
