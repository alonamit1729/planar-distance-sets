module

public import Erdos89.Selection

@[expose] public section

/-!
# Words in the commuting diagonal actions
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

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

def words (a : ι → Coordinate P) (A : Finset Motion) (f : ι → ℂ) :
    ℕ → Finset (ι → ℂ)
  | 0 => {f}
  | j+1 => words a A f j ∪ A.biUnion fun g => (words a A f j).image (moved a g)

theorem word_self (a : ι → Coordinate P) (A : Finset Motion) (f : ι → ℂ) (j : ℕ) :
    f ∈ words a A f j := by
  induction j with
  | zero => simp [words]
  | succ j ih => rw [words];exact mem_union_left _ ih

theorem word_step : b ∈ words a A f (j+1) ↔
    b ∈ words a A f j ∨ ∃ g ∈ A, ∃ u ∈ words a A f j, moved a g u = b := by
  simp only [words,mem_union,mem_biUnion,mem_image]

theorem word_support (hf : f ∈ rows I) (hb : b ∈ words a A f j) : b ∈ rows I := by
  induction j generalizing b with
  | zero => simp [words] at hb; exact hb.symm ▸ hf
  | succ j ih =>
    rcases word_step.mp hb with h|⟨g,_,t,ht,rfl⟩
    · exact ih h
    exact rows_moved (ih ht)

omit [Fintype ι] in
theorem moved_residual (a : ι → Coordinate P) (g k : Motion) (i : ι) (f : ι → ℂ) :
    moved a k (residual a g i f) = residual a g i (moved a k f) := by
  ext1 j
  simp only [moved,residual,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem word_residual (hb : b ∈ words a A (residual a g i f) j) :
    ∃ u ∈ words a A f j, residual a g i u = b := by
  induction j generalizing b with
  | zero =>
    simp only [words,mem_singleton] at hb ⊢
    exact ⟨f,rfl,hb.symm⟩
  | succ j ih =>
    rcases word_step.mp hb with h|⟨k,hk,t,ht,rfl⟩
    · obtain ⟨u,hu,rfl⟩ := ih h
      exact ⟨u,word_step.mpr (.inl hu),rfl⟩
    obtain ⟨u,hu,rfl⟩ := ih ht
    exact ⟨moved a k u,word_step.mpr (.inr ⟨k,hk,u,hu,rfl⟩),(moved_residual ..).symm⟩

variable {α : Type*} {F : ℂ → α}

def Tracks (a : ι → Coordinate P) (E : Finset ℂ) (A : Finset Motion) (F : ℂ → α)
    (f : ι → ℂ) (j : ℕ) (D : ℝ) :=
  ∀ b ∈ words a A f j, ∀ x ∈ E, ∀ y ∈ E, F x = F y → ‖along a b x - along a b y‖ ≤ D

theorem Tracks.residual (h : Tracks a E A F f (j+1) D) (hg : g ∈ A)
    (hi : ‖(a i).slope g‖ ≤ B) :
    Tracks a E A F (Scale.residual a g i f) j ((1+B)*D) := by
  intro b hb x hx y hy he
  obtain ⟨u,hu,rfl⟩ := word_residual hb
  have h₁ := h _ (word_step.mpr (.inl hu)) _ hx _ hy he
  have h₂ := h _ (word_step.mpr (.inr ⟨g,hg,u,hu,rfl⟩)) _ hx _ hy he
  rw [Scale.residual,along_sub,along_sub,along_smul,along_smul,sub_sub_sub_comm,← mul_sub,
    add_mul,one_mul]
  exact norm_sub_le_of_le h₂ ((norm_mul ..).le.trans (mul_le_mul hi h₁ (norm_nonneg _)
    ((norm_nonneg _).trans hi)))


theorem track_words (h : Large N q C) (hs : Size q ι) (hf : f ∈ rows I)
    (hh : ∀ b ∈ words a A f I.card, Cap (occupied E (along a b)) (level q 8)) :
    ∃ (B : Finset (ι → ℂ)) (F : ℂ → B → Label), Cap (E.image F).card (level q 9) ∧
      Tracks a E A F f I.card (3^I.card * 2) := by
  obtain ⟨B,hB,hk,ht⟩ := select_along a _ I (fun b hb => word_support hf
    (show b ∈ words a A f I.card from hb))
  let X := fun b : B => squares (along a b.val)
  let F := fun x b => X b x
  refine ⟨B,F,?_,?_⟩
  · have hu : E.image F ⊆ Fintype.piFinset (fun b : B => E.image (X b)) := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hx
    refine ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (card_le_card hu)).trans ?_⟩
    rw [Fintype.card_piFinset,Nat.cast_prod]
    apply le_trans (b := ∏ _b : B, exp (level q 8))
    · exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        (fun b _ => (hh _ (hB b.property)).le)
    rw [prod_const,card_univ,Fintype.card_coe]
    apply (pow_le_pow_right₀ (one_le_exp_iff.mpr (level_pos _ _).le) hk).trans
    exact (hs.power h I 8).out (h.level_mono (by norm_num))
  intro b hb x _ y _ he
  exact ht _ _ 2 (by norm_num) (fun u hu => Axes.plane.near (congrFun he ⟨u,hu⟩)) b hb

end Erdos89.Scale
