module
public import Application.JetContact
import Application.ChainWall
import Application.QuadricBasisRange
import Reusable.Algebra.JetDegree
import Reusable.Algebra.JetSpanning

/-! # Polynomial equations for finite-order contact along a line

The tests use words in the three coordinate directions. The full directional
statement follows by multilinearity, even where the pivot vanishes. -/

@[expose] public noncomputable section
namespace PriceEntropy.Wall
open MvPolynomial MvPolynomial.Surface
local notation "A" => MvPolynomial (Fin 3) ℝ

/-- All words of coordinate directions through length `n`, including the empty word. -/
def tests (n : ℕ) : Finset (List (Fin 3 → ℝ)) :=
  (Finset.range (n + 1)).biUnion fun k =>
    (Finset.univ : Finset (Fin k → Fin 3)).image fun b =>
      List.ofFn fun i => Pi.single (b i) 1

/-- Characterization of the finite test set for extension to arbitrary directions. -/
theorem mem_tests {n : ℕ} {s : List (Fin 3 → ℝ)} :
    s ∈ tests n ↔ s.length ≤ n ∧ ∀ v ∈ s, ∃ i, v = Pi.single i 1 := by
  simp only [tests, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k,hk,b,rfl⟩
    refine ⟨by simpa using hk, fun v hv => ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact ⟨b i,rfl⟩
  · rintro ⟨hs,hv⟩
    choose b hb using fun i : Fin s.length => hv (s.get i) (s.get_mem i)
    refine ⟨s.length,hs,b,?_⟩
    simp_rw [← hb]
    exact List.ofFn_get s

/-- Polynomial row of the contact system, indexed by a word of directions. -/
def system (G : A) (a : Fin 3) (l : ℂ × ℂ) (s : List (Fin 3 → ℝ)) (i : Fin 10) :
    Polynomial ℝ :=
  cut l (jet G a s (quad (Pi.single i 1)))

/-- Evaluation of a polynomial row against ambient quadric coefficients. -/
theorem system_row {G : A} {a : Fin 3} {l : ℂ × ℂ} {p : ℂ × ℝ} (hl : pt l p.2 = p)
    (s : List (Fin 3 → ℝ)) (q : Fin 10 → ℝ) :
    (∑ i, (system G a l s i).eval p.2 * q i) = row G a p s q := by
  have he : (∑ i, q i • (Pi.single i 1 : Fin 10 → ℝ)) = q := by
    funext j
    simp [Pi.single_apply]
  have h := congrArg (row G a p s) he
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul, row_apply] at h
  simpa only [system, cut_eval, hl, row_apply, mul_comm] using h

/-- The finite evaluated kernel is precisely the space of all directional contacts. -/
theorem system_contact {G : A} {a : Fin 3} {l : ℂ × ℂ} {p : ℂ × ℝ} {n : ℕ}
    {q : Fin 10 → ℝ} (hl : pt l p.2 = p) :
    (∀ s ∈ tests n, (∑ i, (system G a l s i).eval p.2 * q i) = 0) ↔ Contact G a p n q := by
  simp only [system_row hl]
  constructor
  · intro h
    apply (slots_sample G a (coord p) (quad q)).of_coordinates n
    exact fun s hs hv => h s (mem_tests.mpr ⟨hs,hv⟩)
  · intro h s hs
    exact h s (mem_tests.mp hs).1

/-- Uniform degree budget for entries of the systems through order four. -/
theorem system_degree {d : ℕ} (hd : 1 ≤ d) {G : A} (hg : G.totalDegree ≤ d)
    (a : Fin 3) (l : ℂ × ℂ) {n : ℕ} (hn : n ≤ 4) :
    ∀ s ∈ tests n, ∀ i, (system G a l s i).natDegree ≤ 10*d := by
  intro s hs i
  refine (cut_degree l _).trans ((totalDegree_jet_le G a s _).trans ?_)
  refine (Nat.add_le_add (quad_degree _) (Nat.mul_le_mul
    (Nat.mul_le_mul_left 2 ((mem_tests.mp hs).1.trans hn)) hg)).trans ?_
  omega

end PriceEntropy.Wall
