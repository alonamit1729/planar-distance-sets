module

public import Erdos89.Graph

@[expose] public section

/-!
# Transfer from a cyclic model

The inverse on fourfold differences respects every additive triple
within its domain, even when the original set is not closed under addition.
-/
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}


/-- An injective map preserving additive triples on a specified set. -/
structure PartialAdd (f : G → H) (A : Finset G) : Prop where
  zero : f 0 = 0
  inj : Set.InjOn f A
  add : ∀ a ∈ A, ∀ b ∈ A, a+b ∈ A → f (a+b) = f a + f b

theorem PartialAdd.mono {f : G → H} {B : Finset G} (h : PartialAdd f A)
    (hb : B ⊆ A) : PartialAdd f B :=
  ⟨h.zero,h.inj.mono (show (B:Set G) ⊆ A from hb),
    fun a ha b hb' hab => h.add a (hb ha) b (hb hb') (hb hab)⟩

theorem graph_projection {R : Finset (G × H)} (h₀ : 0 ∈ R)
    (h : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a.1 + b.1 = c.1 ↔ a.2 + b.2 = c.2) :
    ∃ f : H → G, PartialAdd f (R.image Prod.snd) ∧ (R.image Prod.snd).image f ⊆ R.image Prod.fst := by
  have hs : ∀ y ∈ R.image Prod.snd, ∃ x, (x,y) ∈ R := by
    intro y hy
    obtain ⟨⟨x,z⟩,hx,rfl⟩ := mem_image.mp hy
    exact ⟨x,hx⟩
  choose! f hf using hs
  have hz : (0:H) ∈ R.image Prod.snd := mem_image_of_mem _ h₀
  refine ⟨f,⟨?_,?_,?_⟩,?_⟩
  · have he : f 0 + 0 = 0 := (h _ (hf _ hz) _ h₀ _ h₀).mpr (add_zero _)
    simpa using he
  · intro x hx y hy e
    have he : x+0 = y := (h _ (hf _ hx) _ h₀ _ (hf _ hy)).mp ((add_zero _).trans e)
    simpa using he
  · intro a ha b hb hab
    exact ((h _ (hf _ ha) _ (hf _ hb) _ (hf _ hab)).mpr rfl).symm
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact mem_image_of_mem _ (hf _ hx)

theorem Detects.model (hg : Detects G) (ha : A.Nonempty)
    (hm : 3*((12 • (A-A)).card+1) ≤ M) :
    ∃ B : Finset (ZMod M), A.card ≤ B.card * 64 ∧
      ∃ f : ZMod M → G, PartialAdd f (4 • B - 4 • B) ∧
        (4 • B - 4 • B).image f ⊆ 4 • A - 4 • A := by
  obtain ⟨C,hc,hs,hk⟩ := hg.round_graph A hm
  have hn : C.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro e
    rw [e] at hs
    simp at hs
    exact ha.ne_empty hs
  let R := 4 • (C-C)
  have hz : (0:G × ZMod M) ∈ R := by simpa [R] using nsmul_mem_nsmul (n:=4) (zero_diff hn)
  have hr : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a.1 + b.1 = c.1 ↔ a.2 + b.2 = c.2 := by
    intro a ha b hb c hc
    simpa only [Prod.fst_sub,Prod.fst_add,Prod.snd_sub,Prod.snd_add,sub_eq_zero] using
      hk _ (diff_comb ha hb hc)
  obtain ⟨f,hf,he⟩ := graph_projection hz hr
  let B := C.image Prod.snd
  have hb : R.image Prod.snd = 4 • B - 4 • B := by
    change R.image (AddMonoidHom.snd G (ZMod M)) = _
    unfold R
    rw [image_nsmul,image_diff,diff_sum]
    rfl
  have ha' : R.image Prod.fst ⊆ 4 • A - 4 • A := by
    change (4 • (C-C)).image (AddMonoidHom.fst G (ZMod M)) ⊆ _
    rw [image_nsmul,image_diff,diff_sum]
    exact sub_subset_sub (nsmul_subset_nsmul_left hc) (nsmul_subset_nsmul_left hc)
  rw [hb] at hf he
  refine ⟨B,?_,f,hf,he.trans ha'⟩
  have hinj : Set.InjOn Prod.snd (C : Set (G × ZMod M)) := by
    intro x hx y hy e
    have hv : x-y ∈ 12 • (C-C) := by
      apply nsmul_subset_nsmul_right (zero_diff hn) (show 1 ≤ 12 by decide)
      rw [one_smul]
      exact sub_mem_sub hx hy
    have hv' := (hk _ hv).mpr (sub_eq_zero.mpr e)
    exact Prod.ext (sub_eq_zero.mp hv') e
  exact hs.trans (Nat.mul_le_mul_right _ (card_image_le.trans_eq (card_image_iff.mpr hinj).symm))

end Erdos89.Additive
