module
public import Application.JetContact
public import Application.JetFrame
public import Application.JetAxisPure
public import Reusable.Algebra.JetSpanning

/-! # Testing contact on the two lines of a smooth crossing -/
@[expose] public noncomputable section
namespace PriceEntropy.Wall
open MvPolynomial MvPolynomial.Surface
local notation "A" => MvPolynomial (Fin 3) ℝ
local notation "Q" => Fin 10 → ℝ

variable {G : A} {a : Fin 3} {p : ℂ × ℝ} {l k : ℂ × ℂ} {q r : Q}

private theorem binary_word {α : Type*} {u v : α} (s : List α)
    (h : ∀ x ∈ s, x = u ∨ x = v) :
    ∃ i j : ℕ, s.Perm (List.replicate i u ++ List.replicate j v) := by
  induction s with
  | nil => exact ⟨0,0,List.Perm.nil⟩
  | cons x s ih =>
    obtain ⟨i,j,hp⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rcases h x List.mem_cons_self with rfl | rfl
    · refine ⟨i+1,j,?_⟩
      rw [List.replicate_succ, List.cons_append]
      exact hp.cons _
    · refine ⟨i,j+1,?_⟩
      rw [List.replicate_succ]
      exact (hp.cons _).trans List.perm_middle.symm

/-- Permuting the directions does not change any of the linear tests. -/
theorem row_perm {s t : List (Fin 3 → ℝ)} (h : s.Perm t) :
    row G a p s q = row G a p t q := by
  rw [row_apply, row_apply, jet_perm _ _ h]

/-- It suffices to check the mixed jets in the two tangent line directions,
in one fixed order. The height function normalizes both directions. -/
theorem contact_of_axes {n : ℕ}
    (hne : l ≠ k) (hl : pt l p.2 = p) (hk : pt k p.2 = p)
    (gl : cut l G = 0) (gk : cut k G = 0) (ha : eval (coord p) (pderiv a G) ≠ 0)
    (hv : ∀ i j : ℕ, i+j ≤ n →
      row G a p (List.replicate i (dir l) ++ List.replicate j (dir k)) q = 0) :
    Contact G a p n q := by
  have hs : Slots a (fun s => row G a p s q) := slots_sample G a (coord p) (quad q)
  apply hs.of_directions (S := fun x => x = dir l ∨ x = dir k) _ n
  · intro s hlen hw
    obtain ⟨i,j,h⟩ := binary_word s hw
    exact (row_perm h).trans (hv i j (by simpa [h.length_eq] using hlen))
  · intro L hz h v
    obtain ⟨b,c,d,rfl⟩ := span_jet_frame hne hl hk gl gk ha v
    rw [map_add,map_add,map_smul,map_smul,map_smul,hz,h _ (.inl rfl),h _ (.inr rfl)]
    simp

/-- Full fourth order contact in particular satisfies the nine selected tests. -/
theorem Contact.basic (h : Contact G a p 4 q) (l k : ℂ × ℂ) : BasicJet G a p l k q :=
  ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp),
   h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp)⟩

/-- The nine equations imply contact through order three. Two omitted
pure third derivatives vanish because the quadric contains both lines. -/
theorem BasicJet.third (h : BasicJet G a p l k q)
    (hne : l ≠ k) (hl : pt l p.2 = p) (hk : pt k p.2 = p)
    (gl : cut l G = 0) (gk : cut k G = 0) (ha : eval (coord p) (pderiv a G) ≠ 0) :
    Contact G a p 3 q := by
  obtain ⟨h0,hu,hv,huu,huv,hvv,huuv,huvv,_⟩ := h
  have hlq := pure_cut hl gl ha h0 hu huu
  have hkq := pure_cut hk gk ha h0 hv hvv
  apply contact_of_axes hne hl hk gl gk ha
  rintro (_|i) (_|j) hn
  · exact h0
  · exact pure_row hk gk hkq _
  · rw [List.replicate_zero,List.append_nil]
    exact pure_row hl gl hlq _
  · have hcases : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
    rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact huv
    · exact huuv
    · exact huvv

end PriceEntropy.Wall
