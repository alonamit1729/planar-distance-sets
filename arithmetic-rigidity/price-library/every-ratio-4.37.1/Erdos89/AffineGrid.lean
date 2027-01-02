module

public import Erdos89.GridLabels

@[expose] public section

/-!
# Cell valence for a bi-Lipschitz affine action
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

variable {V ι : Type*} [NormedAddCommGroup V] [Fintype ι] [DecidableEq ι]

namespace Axes

variable {e : Axes V ι} {z w : ℂ → V} {U P : Finset ℂ} {g : Motion}
  {M : V →+ V} {K T : ℝ} {m : ℕ}


def data (e : Axes V ι) (U : Finset ℂ) (z w : ℂ → V) :=
  Cells.mk U (e.cell ∘ z) (e.cell ∘ w)

structure Acts (U : Finset ℂ) (z w : ℂ → V) (g : Motion) (M : V →+ V) (K : ℝ) : Prop where
  pos : 0 ≤ K
  upper : ∀ x, ‖M x‖ ≤ K * ‖x‖
  lower : ∀ x, ‖x‖ ≤ K * ‖M x‖
  diff : ∀ a ∈ matchesOf (U ×ˢ U) g, ∀ b ∈ matchesOf (U ×ˢ U) g,
    w a.2 - w b.2 = M (z a.1 - z b.1)

omit [DecidableEq ι] [Fintype ι] in
theorem Acts.close (h : Acts U z w g M K) {a b : Segment}
    (ha : a ∈ matchesOf (U ×ˢ U) g) (hb : b ∈ matchesOf (U ×ˢ U) g) :
    (e.cell (z a.1) = e.cell (z b.1) → ‖w a.2 - w b.2‖ ≤ K * 2) ∧
    (e.cell (w a.2) = e.cell (w b.2) → ‖z a.1 - z b.1‖ ≤ K * 2) := by
  constructor
  · intro he
    rw [h.diff a ha b hb]
    exact (h.upper _).trans (mul_le_mul_of_nonneg_left (e.near he) h.pos)
  intro he
  apply (h.lower _).trans
  rw [← h.diff a ha b hb]
  exact mul_le_mul_of_nonneg_left (e.near he) h.pos

theorem Acts.valence (h : Acts U z w g M K) (e : Axes V ι) (hm : K * 2 + 1 ≤ m) :
    (e.data U z w).Valence (gridCount ι m) g := by
  let d := e.data U z w
  constructor
  · intro i _
    let A := (d.edges g).filter fun c => c.1 = i
    have hi : Set.InjOn Prod.snd (A : Set ((ι → ℤ) × (ι → ℤ))) := by
      intro x hx y hy he
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
    rw [← card_image_iff.mpr hi]
    apply grid_card
    intro x hx y hy j
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    obtain ⟨hq',hf⟩ := mem_filter.mp hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq'
    have hc := (h.close (e:=e) ha hb).1 (he.trans hf.symm)
    exact (e.gap _ _ j).trans ((add_le_add_left hc 1).trans hm)
  intro i _
  let A := (d.edges g).filter fun c => c.2 = i
  have hi : Set.InjOn Prod.fst (A : Set ((ι → ℤ) × (ι → ℤ))) := by
    intro x hx y hy he
    exact Prod.ext he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  rw [← card_image_iff.mpr hi]
  apply grid_card
  intro x hx y hy j
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  obtain ⟨hp',he⟩ := mem_filter.mp hp
  obtain ⟨hq',hf⟩ := mem_filter.mp hq
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp'
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hq'
  have hc := (h.close (e:=e) ha hb).2 (he.trans hf.symm)
  exact (e.gap _ _ j).trans ((add_le_add_left hc 1).trans hm)

end Axes
end Erdos89
