module
public import Application.JetAxes
public import Application.JetRank

/-! # A stationary quadric from two crossing lines

A derivative of the contact equations along one axis transfers a test on
the original quadric to a test of one lower order on its variation. Pure
tests vanish in every order from order two alone. At order five, move
one direction from the other axis to the front to force stationarity.
-/
@[expose] public noncomputable section
namespace PriceEntropy.Wall
open MvPolynomial MvPolynomial.Surface
local notation "A" => MvPolynomial (Fin 3) ℝ
local notation "Q" => Fin 10 → ℝ

variable {G : A} {a : Fin 3} {p : ℂ × ℝ} {l k : ℂ × ℂ} {q r : Q}

/-- Differentiating loses at most one order of contact. -/
theorem Variation.lower {n : ℕ} (v : Variation G a p l (n+1) q r)
    (h : Contact G a p (n+1) q) : Contact G a p n r := by
  intro s hs
  have e := v s (Nat.le_succ_of_le hs)
  rwa [h _ (by simpa using hs), add_zero] at e

/-- The (3,1) test is obtained for free from lifting through order three
in the transverse direction. -/
theorem Contact.mixed_four (h : Contact G a p 3 q) (hl : pt l p.2 = p)
    (gl : cut l G = 0) (ha : eval (coord p) (pderiv a G) ≠ 0)
    (hk : Lifts G a p k 3) :
    row G a p [dir k,dir l,dir l,dir l] q = 0 := by
  obtain ⟨v,hv⟩ := hk q h
  have ht : Contact G a p 2 v := hv.lower h
  have hc := pure_cut hl gl ha (ht [] (by simp)) (ht [dir l] (by simp))
    (ht [dir l,dir l] (by simp))
  have e := hv [dir l,dir l,dir l] (by simp)
  have hz : row G a p [dir l,dir l,dir l] v = 0 := pure_row hl gl hc 3
  rwa [hz, zero_add] at e

/-- The six order at most two tests, two cubic tests and one quartic
test give full fourth-order contact at a crossing with lifts on both lines. -/
theorem BasicJet.fourth (h : BasicJet G a p l k q)
    (hne : l ≠ k) (hl : pt l p.2 = p) (hk : pt k p.2 = p)
    (gl : cut l G = 0) (gk : cut k G = 0) (ha : eval (coord p) (pderiv a G) ≠ 0)
    (ul : Lifts G a p l 3) (uk : Lifts G a p k 3) : Contact G a p 4 q := by
  have h3 := h.third hne hl hk gl gk ha
  apply contact_of_axes hne hl hk gl gk ha
  intro i j hij
  by_cases hlt : i+j ≤ 3
  · exact h3 _ (by simpa using hlt)
  obtain ⟨h0,hu,hv,huu,_,hvv,_,_,huuvv⟩ := h
  have hc : (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 2) ∨
      (i = 3 ∧ j = 1) ∨ (i = 4 ∧ j = 0) := by omega
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pure_row hk gk (pure_cut hk gk ha h0 hv hvv) 4
  · exact h3.mixed_four hk gk ha ul
  · exact huuvv
  · exact (row_perm (List.perm_middle (a := dir k) (l₁ := [dir l,dir l,dir l])
      (l₂ := []))).trans (h3.mixed_four hl gl ha uk)
  · exact pure_row hl gl (pure_cut hl gl ha h0 hu huu) 4

/-- The (3,2) entry vanishes because a fourth-order variation along
the second direction has vanishing (3,1) entry. -/
theorem Contact.mixed_five (h : Contact G a p 4 q) (hl : pt l p.2 = p)
    (gl : cut l G = 0) (ha : eval (coord p) (pderiv a G) ≠ 0)
    (uk : Lifts G a p k 3) (vk : Lifts G a p k 4) :
    row G a p [dir l,dir l,dir l,dir k,dir k] q = 0 := by
  obtain ⟨r,hr⟩ := vk q h
  have ht : Contact G a p 3 r := hr.lower h
  have e := hr [dir k,dir l,dir l,dir l] (by simp)
  rw [ht.mixed_four hl gl ha uk, zero_add] at e
  exact (row_perm (List.perm_append_comm (l₁ := [dir l,dir l,dir l])
    (l₂ := [dir k,dir k]))).trans e

/-- At a nonflat crossing with kernel lifts on both lines there is
exactly one ambient quadric up to scale with fourth-order contact.
Every variation of this quadric along the first line is proportional
to the original quadric. Interchanging the lines gives the other side. -/
theorem stationary_crossing
    (hne : l ≠ k) (hl : pt l p.2 = p) (hk : pt k p.2 = p)
    (gl : cut l G = 0) (gk : cut k G = 0) (ha : eval (coord p) (pderiv a G) ≠ 0)
    (hm : mixed G p l k ≠ 0)
    (ul : Lifts G a p l 3) (uk : Lifts G a p k 3) (vk : Lifts G a p k 4) :
    (∃ q : Q, q ≠ 0 ∧ Contact G a p 4 q ∧
      ∀ r, Contact G a p 4 r → ∃ c : ℝ, r = c • q) ∧ Stationary G a p l := by
  obtain ⟨b,hb,ht,hspan⟩ := jet_rank hne hl hk gl gk ha hm
  refine ⟨⟨b,hb,ht.fourth hne hl hk gl gk ha ul uk,
    fun r hr => hspan r (hr.basic l k)⟩, ?_⟩
  intro q r hq h hvar
  have h3 : Contact G a p 3 r := hvar.lower h
  have e := hvar [dir l,dir l,dir k,dir k] (by simp)
  rw [h.mixed_five hl gl ha uk vk, add_zero] at e
  have hr : BasicJet G a p l k r :=
    ⟨h3 _ (by simp),h3 _ (by simp),h3 _ (by simp),h3 _ (by simp),
     h3 _ (by simp),h3 _ (by simp),h3 _ (by simp),h3 _ (by simp),e⟩
  obtain ⟨x,hx⟩ := hspan q (h.basic l k)
  obtain ⟨y,hy⟩ := hspan r hr
  have hx0 : x ≠ 0 := by intro hz; rw [hz, zero_smul] at hx; exact hq hx
  exact ⟨y/x, by rw [hx,smul_smul, div_mul_cancel₀ _ hx0, hy]⟩

end PriceEntropy.Wall
