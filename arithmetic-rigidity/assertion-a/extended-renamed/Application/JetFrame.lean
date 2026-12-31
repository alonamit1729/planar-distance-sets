module
public import Application.JetFrameMixed
import all Application.JetFrameMixed
import all Application.JetFrameLinear
import all Application.FlatAt
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-! # Coordinates adapted to two lines through a smooth crossing -/

public section
namespace PriceEntropy.Wall
open MvPolynomial MvPolynomial.Surface Module

/-- At a smooth crossing the two line directions together with the
transverse pivot axis span the ambient vector space. -/
theorem span_jet_frame {G : MvPolynomial (Fin 3) ℝ} {a : Fin 3} {p : ℂ × ℝ} {l k : ℂ × ℂ}
    (hne : l ≠ k) (hl : pt l p.2 = p) (hk : pt k p.2 = p)
    (gl : cut l G = 0) (gk : cut k G = 0) (ha : eval (coord p) (pderiv a G) ≠ 0)
    (v : Fin 3 → ℝ) :
    ∃ b c d : ℝ, v = b • dir l + c • dir k + d • Pi.single a 1 := by
  let N (i : Fin 3) := eval (coord p) (pderiv i G)
  let g : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ N
  let e : Fin 3 → ℝ := Pi.single a 1
  have ge : g e ≠ 0 := by
    change N ⬝ᵥ Pi.single a 1 ≠ 0
    rw [dotProduct_single, mul_one]
    exact ha
  have gn : g ≠ 0 := fun h => ge (by rw [h]; rfl)
  have tl : g (dir l) = 0 := by
    have h := tangent G l p.2 gl
    rw [hl] at h
    exact h
  have tk : g (dir k) = 0 := by
    have h := tangent G k p.2 gk
    rw [hk] at h
    exact h
  have hli : LinearIndependent ℝ ![dir l, dir k] := by
    rw [linearIndependent_fin2]
    change dir k ≠ 0 ∧ ∀ c : ℝ, c • dir k ≠ dir l
    have h₁ : dir l 2 = 1 := rfl
    have h₂ : dir k 2 = 1 := rfl
    constructor
    · intro hz
      simp [hz] at h₂
    · intro t ht
      have h := congrFun ht 2
      rw [Pi.smul_apply, h₁, h₂, smul_eq_mul, mul_one] at h
      rw [h, one_smul] at ht
      exact dir_ne (hl.trans hk.symm) hne ht.symm
  have hs : Submodule.span ℝ {dir l, dir k} = LinearMap.ker g := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_le]
      intro z hz
      change z ∈ ({dir l,dir k} : Set (Fin 3 → ℝ)) at hz
      rcases hz with rfl|hz
      · exact LinearMap.mem_ker.mpr tl
      · change z = dir k at hz
        exact LinearMap.mem_ker.mpr (hz.symm ▸ tk)
    · have hd := finrank_span_eq_card hli
      have hr : Set.range ![dir l,dir k] = {dir l,dir k} := by
        ext z
        simp [or_comm]
      rw [hr, Fintype.card_fin] at hd
      have hk' := Dual.finrank_ker_add_one_of_ne_zero gn
      have hdim : finrank ℝ (Fin 3 → ℝ) = 3 := by simp
      omega
  let d := g v / g e
  have hdec : ∃ b c : ℝ, b • dir l + c • dir k = v - d • e := by
    rw [← Submodule.mem_span_pair, hs, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul,
      div_mul_cancel₀ _ ge, sub_self]
  obtain ⟨b,c,h⟩ := hdec
  exact ⟨b,c,d,(eq_sub_iff_add_eq.mp h).symm⟩

private theorem tangent_coordinate {G : MvPolynomial (Fin 3) ℝ} {a : Fin 3} {p : ℂ × ℝ}
    {l k : ℂ × ℂ} (hne : l ≠ k) (hl : pt l p.2 = p) (hk : pt k p.2 = p)
    (gl : cut l G = 0) (gk : cut k G = 0) (ha : eval (coord p) (pderiv a G) ≠ 0) :
    ∃ x : MvPolynomial (Fin 3) ℝ, x.totalDegree ≤ 1 ∧ eval (coord p) x = 0 ∧
      eval (coord p) (jet G a [dir l] x) = 1 ∧
      eval (coord p) (jet G a [dir k] x) = 0 ∧ cut k x = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (dir_ne (hl.trans hk.symm) hne)
  let A := eval (coord p) (pderiv a G)
  let v : Fin 3 → ℝ := Pi.single i 1 - dir k i • Pi.single 2 1
  have hv (m : ℂ × ℂ) : v ⬝ᵥ dir m = dir m i - dir k i := by
    unfold v
    rw [sub_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct,
      one_mul, one_mul, smul_eq_mul, show dir m 2 = 1 from rfl, mul_one]
  have hA : A^2 * (dir l i - dir k i) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ha) (sub_ne_zero.mpr hi)
  let u := (A^2 * (dir l i - dir k i))⁻¹ • v
  have huo : u ⬝ᵥ dir k = 0 := by
    unfold u
    rw [smul_dotProduct, hv, sub_self, smul_zero]
  refine ⟨centered p u, centered_deg _ _, centered_eval _ _, ?_, ?_, centered_cut hk huo⟩
  · rw [centered_first hl gl]
    unfold u
    rw [smul_dotProduct, hv, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ hA]
  · rw [centered_first hk gk, huo, mul_zero]

/-- Choose two affine coordinates detecting the individual line directions
and a third normal one, normalized to have mixed second jet one. They
vanish exactly as required on the individual axes, at every height. -/
theorem exists_jet_frame {G : MvPolynomial (Fin 3) ℝ} {a : Fin 3} {p : ℂ × ℝ}
    {l k : ℂ × ℂ} (hne : l ≠ k) (hl : pt l p.2 = p) (hk : pt k p.2 = p)
    (gl : cut l G = 0) (gk : cut k G = 0) (ha : eval (coord p) (pderiv a G) ≠ 0)
    (hm : mixed G p l k ≠ 0) :
    ∃ x y z : MvPolynomial (Fin 3) ℝ,
      x.totalDegree ≤ 1 ∧ y.totalDegree ≤ 1 ∧ z.totalDegree ≤ 1 ∧
      eval (coord p) x = 0 ∧ eval (coord p) y = 0 ∧ eval (coord p) z = 0 ∧
      eval (coord p) (jet G a [dir l] x) = 1 ∧ eval (coord p) (jet G a [dir k] x) = 0 ∧
      eval (coord p) (jet G a [dir l] y) = 0 ∧ eval (coord p) (jet G a [dir k] y) = 1 ∧
      eval (coord p) (jet G a [dir l] z) = 0 ∧ eval (coord p) (jet G a [dir k] z) = 0 ∧
      eval (coord p) (jet G a [dir l, dir k] z) = 1 ∧
      cut l y = 0 ∧ cut k x = 0 ∧ cut l z = 0 ∧ cut k z = 0 := by
  obtain ⟨x,hx,ex,xl,xk,cx⟩ := tangent_coordinate hne hl hk gl gk ha
  obtain ⟨y,hy,ey,yk,yl,cy⟩ := tangent_coordinate hne.symm hk hl gk gl ha
  let N (i : Fin 3) := eval (coord p) (pderiv i G)
  let t := -(N a)^3 * mixed G p l k * N a
  have ht : t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ha)) hm) ha
  let u := t⁻¹ • N
  have hu (m : ℂ × ℂ) (hp : pt m p.2 = p) (hg : cut m G = 0) :
      u ⬝ᵥ dir m = 0 := by
    have h := tangent G m p.2 hg
    rw [hp] at h
    unfold u
    rw [smul_dotProduct, show N ⬝ᵥ dir m = 0 from h, smul_zero]
  have ul := hu l hl gl
  have uk := hu k hk gk
  refine ⟨x,y,centered p u,hx,hy,centered_deg _ _,ex,ey,centered_eval _ _,xl,xk,yl,yk,
    ?_,?_,?_,cy,cx,centered_cut hl ul,centered_cut hk uk⟩
  · rw [centered_first hl gl, ul, mul_zero]
  · rw [centered_first hk gk, uk, mul_zero]
  · rw [centered_second hl hk gl gk a u uk]
    unfold u
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ ht]

end PriceEntropy.Wall
