module
public import Reusable.Algebra.SurfaceJet
import Mathlib.Tactic.Ring

/-! # Linearity of the cleared tangential jets -/
@[expose] public noncomputable section
namespace MvPolynomial.Surface
open Finset
variable {σ K : Type*} [Fintype σ] [CommRing K]
local notation "P" => MvPolynomial σ K

theorem along_add (v : σ → K) (f g : P) : along v (f + g) = along v f + along v g := by
  simp [along, mul_add, sum_add_distrib]

theorem along_scale (v : σ → K) (c : K) (f : P) :
    along v (C c * f) = C c * along v f := by
  simp only [along, pderiv_mul, pderiv_C, zero_mul, zero_add, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem step_add (G : P) (a : σ) (v : σ → K) (n : ℕ) (f g : P) :
    step G a v n (f+g) = step G a v n f + step G a v n g := by
  simp only [step, tang, map_add, along_add]
  ring

theorem step_scale (G : P) (a : σ) (v : σ → K) (n : ℕ) (c : K) (f : P) :
    step G a v n (C c * f) = C c * step G a v n f := by
  simp only [step, tang, along_scale, pderiv_mul, pderiv_C]
  ring

theorem jet_add (G : P) (a : σ) (s : List (σ → K)) (f g : P) :
    jet G a s (f+g) = jet G a s f + jet G a s g := by
  induction s with
  | nil => rfl
  | cons v s ih => simp only [jet_cons, ih, step_add]

theorem jet_scale (G : P) (a : σ) (s : List (σ → K)) (c : K) (f : P) :
    jet G a s (C c * f) = C c * jet G a s f := by
  induction s with
  | nil => rfl
  | cons v s ih => simp only [jet_cons, ih, step_scale]

/-- Linearity of a cleared tangential derivative in the test polynomial. -/
def jetLinear (G : P) (a : σ) (s : List (σ → K)) : P →ₗ[K] P where
  toFun := jet G a s
  map_add' := jet_add G a s
  map_smul' c f := by simpa only [RingHom.id_apply, smul_eq_C_mul] using jet_scale G a s c f

/-- The cleared jet evaluated at a point as a linear functional. -/
def sample (G : P) (a : σ) (x : σ → K) (s : List (σ → K)) : P →ₗ[K] K :=
  (aeval x).toLinearMap.comp (jetLinear G a s)

theorem sample_apply (G : P) (a : σ) (x : σ → K) (s : List (σ → K)) (f : P) :
    sample G a x s f = eval x (jet G a s f) := by
  change aeval x (jet G a s f) = _
  rw [aeval_eq_eval]

theorem step_vadd (G : P) (a : σ) (u v : σ → K) (n : ℕ) (f : P) :
    step G a (u+v) n f = step G a u n f + step G a v n f := by
  simp only [step, tang, along, Pi.add_apply, map_add, add_mul, sum_add_distrib]
  ring

theorem step_vscale (G : P) (a : σ) (v : σ → K) (n : ℕ) (f : P) (c : K) :
    step G a (c • v) n f = C c * step G a v n f := by
  have h (g : P) : along (c • v) g = C c * along v g := by
    simp only [along, Pi.smul_apply, smul_eq_mul, map_mul, mul_sum, mul_assoc]
  simp only [step, tang, h]
  ring

theorem step_pivot [DecidableEq σ] (G : P) (a : σ) (n : ℕ) (f : P) :
    step G a (Pi.single a 1) n f = 0 := by
  have h (g : P) : along (Pi.single a 1) g = pderiv a g := by
    simp [along, Pi.single_apply, ite_mul]
  simp only [step, tang, h]
  ring

end MvPolynomial.Surface
