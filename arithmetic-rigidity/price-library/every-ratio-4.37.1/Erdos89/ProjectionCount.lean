module

public import Erdos89.CellError

@[expose] public section

/-!
# Counting the cells hit by a projection
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}


variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {R : Finset Comparison} {g : Motion} {T M b : ℝ}

open scoped Pointwise
variable {α β : Type*} [AddCommGroup α] [DecidableEq α] [DecidableEq β]
    {d : Cells α β} {E : Finset ℂ} {X : ℂ → α}

def squares (z : ℂ → ℂ) := Axes.plane.cell ∘ z
def occupied (S : Finset ℂ) (z : ℂ → ℂ) := ((S.image (squares z)).card:ℝ)

theorem Uniform.project (hh : Uniform P E X T) (h : Accurate X z)
    (hy : S ⊆ E) (F : ℂ → β) (hf : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖z x-z y‖ ≤ 2) :
    occupied E z * (S.image X).card ≤
      64*T^80*(E.image X).card*((S.image F).card:ℝ)*121 := by
  obtain ⟨A,ha,h₁,hi⟩ := representatives E (squares z)
  obtain ⟨B,hb,h₂,hj⟩ := representatives S X
  let p : Segment → α × β := fun r => (X r.1 - X r.2,F r.2)
  let D := (E.image X - E.image X) ×ˢ (S.image F)
  have hu (r) (hr : r ∈ A ×ˢ B) : p r ∈ D := by
    obtain ⟨hx,hy'⟩ := mem_product.mp hr
    exact mem_product.mpr ⟨sub_mem_sub (mem_image_of_mem X (ha hx))
      (mem_image_of_mem X (hy (hb hy'))),mem_image_of_mem F (hb hy')⟩
  unfold occupied
  rw [← h₁,← h₂,← Nat.cast_mul,← card_product]
  apply le_trans (b := (D.card:ℝ)*121)
  · apply fibers hu
    intro d _
    let Z := (A ×ˢ B).filter fun r => p r = d
    have hf' (r) (hr : r ∈ Z) (s) (hs : s ∈ Z) :
        X r.1 - X r.2 = X s.1 - X s.2 ∧ F r.2 = F s.2 :=
      Prod.mk.inj ((mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm : p r = p s)
    have he : Set.InjOn (Axes.plane.cell ∘ (fun r : Segment => z r.1)) ↑Z := by
      intro r hr s hs he
      obtain ⟨hx,hy'⟩ := mem_product.mp (mem_filter.mp hr).1
      obtain ⟨hx',hy''⟩ := mem_product.mp (mem_filter.mp hs).1
      have e := hi hx hx' he
      have hh := (hf' _ hr _ hs).1
      rw [e] at hh
      exact Prod.ext e (hj hy' hy'' (sub_right_injective hh))
    rw [← card_image_iff.mpr he]
    apply planar_fiber
    intro r hr s hs
    obtain ⟨h₁,h₂⟩ := hf' _ hr _ hs
    have h₃ := hf _ (hb (mem_product.mp (mem_filter.mp hr).1).2)
      _ (hb (mem_product.mp (mem_filter.mp hs).1).2) h₂
    have h₄ := h _ _ _ _ h₁
    have ht : z r.1-z s.1 = (z r.1-z r.2-(z s.1-z s.2))+(z r.2-z s.2) := by abel
    rw [ht]
    exact (norm_add_le ..).trans (by linarith)
  unfold D
  rw [card_product,Nat.cast_mul]
  gcongr
  exact hh.growth


theorem Covers.count (hh : Uniform P E X T) (he : E.Nonempty)
    (ht : 1 ≤ T) (h : Accurate X z) (hg : Covers P E X q T g)
    (hy : S ⊆ E) (hm : mass P g ≤ factor q * pop (S ×ˢ E) g)
    (F : ℂ → β) (hf : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖z x-z y‖ ≤ 2) :
    occupied E z ≤ 7744*T^102 * (S.image F).card := by
  have hx : (0:ℝ) < (E.image X).card := Nat.cast_pos.mpr (card_pos.mpr (he.image _))
  have h₁ := hg S hy hm
  have h₂ := hh.project h hy F hf
  have h₃ : 0 ≤ occupied E z := Nat.cast_nonneg _
  apply le_of_mul_le_mul_right _ hx
  linarith only [mul_le_mul_of_nonneg_left h₁ h₃,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ T^22 by positivity)]

theorem Covers.initial (hh : Uniform P E X T) (he : E.Nonempty)
    (ht : 1 ≤ T) (h : Accurate X z) (hg : Covers P E X q T g)
    (hy : S ⊆ E) (hm : mass P g ≤ factor q * pop (S ×ˢ E) g)
    (hf : ∀ x ∈ S, ∀ y ∈ S, ‖z x-z y‖ ≤ 2) :
    occupied E z ≤ 7744*T^102 := by
  apply (hg.count hh he ht h hy hm (fun _ => ()) (fun _ hx _ hy _ => hf _ hx _ hy)).trans
  apply mul_le_of_le_one_right (by positivity)
  exact_mod_cast (card_le_univ (S.image fun _ => ()))

theorem Covers.step {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f : ι → ℂ}
    (hh : Uniform P E X T) (he : E.Nonempty) (hp : E ⊆ P)
    (ht : 1 ≤ T) (h : Accurate X (along a (moved a g f))) (hg : Covers P E X q T g)
    (hv : Visible P E q g) :
    occupied E (along a (moved a g f)) ≤ 7744*T^102 * occupied E (along a f) := by
  let S := domain E g
  have hs : S ⊆ E := filter_subset _ _
  have hx (x) (hx : x ∈ S) : g.act x ∈ E := (mem_filter.mp hx).2
  have hj (x) (hx' : x ∈ S) : (x,g.act x) ∈ matchesOf (P ×ˢ P) g :=
    mem_matchesOf.mpr ⟨mem_product.mpr ⟨hp (hs hx'),hp (hx _ hx')⟩,rfl⟩
  have heq : matchesOf (S ×ˢ E) g = matchesOf (E ×ˢ E) g := by
    ext t
    simp only [mem_matchesOf,mem_product,S,domain,mem_filter]
    grind
  have hm : mass P g ≤ factor q * pop (S ×ˢ E) g := by
    rw [Visible,← pop_full E] at hv
    unfold pop; rw [heq];exact hv
  apply (hg.count hh he ht h hs hm (squares (along a f) ∘ g.act) ?_).trans
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Nat.cast_le.mpr
    rw [← image_image]
    exact card_le_card (image_mono _ (image_subset_iff.mpr hx))
  intro x hx' y hy' hxy
  have hu := along_moved (a:=a) (f:=f) (hj x hx') (hj y hy')
  exact hu ▸ Axes.plane.near hxy

end Erdos89.Scale
