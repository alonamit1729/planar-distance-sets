module

public import Erdos89.RowWords

@[expose] public section

/-!
# Width and covering budgets along a word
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

theorem Band.relax {c : ℂ} (hb : Band q c) (h : Large N q C) :
    ‖c‖ ≤ exp (level q 1) ∧ 1 ≤ ‖c‖ * exp (level q 1) := by
  have hu : exp (1000*firstLevel q) ≤ exp (level q 1) := by
    apply exp_le_exp.mpr
    linarith [h.first_small,level_pos q 1]
  exact ⟨hb.1.trans hu,hb.2.trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))⟩

theorem Action.bound (hb : Action a S I G (actionBound q)) (h : Large N q C)
    (hh : ∀ i, Band q ((a i).slope g)) (hg : G g) (hf : f ∈ rows I) :
    osc a S (moved a g f) ≤ exp (level q 17) * osc a S f := by
  rcases eq_empty_or_nonempty I with he|⟨i,_⟩
  · subst I
    obtain rfl := rows_empty hf
    have h₀ : moved a g 0 = 0 := by ext1; simp [moved]
    simp [h₀,osc]
  have hr := hb _ hg _ hf i
  have hl := osc_nonneg a S f
  have he : osc a S (moved a g f) ≤ osc a S (residual a g i f) +
      ‖(a i).slope g‖ * osc a S f := by
    rw [← osc_smul]
    unfold osc residual
    rw [map_sub]
    exact le_trans (by rw [sub_add_cancel]) (norm_add_le
      (onPairs a S (moved a g f)-onPairs a S ((a i).slope g • f)) (onPairs a S ((a i).slope g • f)))
  apply (he.trans (add_le_add hr
    (mul_le_mul_of_nonneg_right ((hh i).relax h).1 hl))).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hl
  unfold actionBound
  cap_bound
  rw [max_eq_left (h.level_mono (by norm_num))]
  linarith [h.step (show (16:ℝ)+1 ≤ 17 by norm_num),h.level_ge (show (1:ℝ) ≤ 16 by norm_num),
    h.size]

theorem word_bound {F : (ι → ℂ) → ℝ} {j : ℕ} (hk : 1 ≤ B)
    (hb : b ∈ words a A f j) (hn : ∀ c, 0 ≤ F c)
    (he : ∀ g ∈ A, ∀ c ∈ words a A f j, F (moved a g c) ≤ B*F c) :
    F b ≤ B^j * F f := by
  induction j generalizing b with
  | zero => simp [words] at hb; simp [hb]
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    have ht (u) (hu : u ∈ words a A f j) :=
      ih hu fun g hg c hc => he g hg c (word_step.mpr (Or.inl hc))
    rcases word_step.mp hb with h|⟨g,hg,c,hc,rfl⟩
    · exact (le_mul_of_one_le_left (hn b) hk).trans
        (mul_le_mul_of_nonneg_left (ht b h) (by linarith))
    exact (he _ hg _ (word_step.mpr (Or.inl hc))).trans
      (mul_le_mul_of_nonneg_left (ht _ hc) (by linarith))

theorem Action.word (hb : Action a S I G (actionBound q)) (h : Large N q C)
    (hs : Size q ι) (hh : ∀ g ∈ A, ∀ i, Band q ((a i).slope g))
    (hg : ∀ g ∈ A, G g) (hf : f ∈ rows I) (hu : osc a S f ≤ exp (level q 19))
    (he : b ∈ words a A f I.card) : osc a S b ≤ exp (level q 20) := by
  have hk : 1 ≤ exp (level q 17) := one_le_exp_iff.mpr (level_pos ..).le
  apply (word_bound hk he (osc_nonneg a S) (fun g ht _ hm =>
    hb.bound h (hh g ht) (hg g ht) (word_support hf hm))).trans
  have ht := hs.power h I 17
  have hv : Cap (osc a S f) (level q 19) := ⟨osc_nonneg ..,hu⟩
  cap_bound
  linarith [h.level_mono (show 17+1 ≤ (19:ℝ) by norm_num),
    h.step (show (19:ℝ)+1 ≤ 20 by norm_num),level_pos q 19]

theorem Large.growth_cost (h : Large N q C) :
    7744*growth q^102 ≤ exp (level q 6) := by
  unfold growth
  cap_bound
  linarith [h.size,h.level_ge (show (1:ℝ) ≤ 5 by norm_num),
    h.step (show (5:ℝ)+1 ≤ 6 by norm_num)]


theorem Frame.tracked (hw : Frame a S I G (actionBound q) (mesh q) w)
    (hb : Action a S I G (actionBound q)) (h : Large N q C) (hs : Size q ι)
    (ha : Family P q a S G)
    (he : E.Nonempty) (hu : E ⊆ S) (hd : Uniform P E (labelsOf a w) (growth q))
    (hg : ∀ g ∈ A, G g ∧ Covers P E (labelsOf a w) q (growth q) g ∧ Visible P E q g)
    (hf : f ∈ rows I) (h₁ : osc a S f ≤ exp (level q 19))
    (h₂ : occupied E (along a f) ≤ exp (level q 6)) :
    ∃ (B : Finset (ι → ℂ)) (F : ℂ → B → Label), Cap (E.image F).card (level q 9) ∧
      Tracks a E A F f I.card (3^I.card * 2) := by
  have hc : 1 ≤ growth q := one_le_exp_iff.mpr (level_pos ..).le
  have hz : 1 ≤ exp (level q 6) := one_le_exp_iff.mpr (level_pos ..).le
  have hn (b) : 0 ≤ occupied E (along a b) := Nat.cast_nonneg _
  apply track_words h hs hf
  intro b ht
  refine ⟨hn _,?_⟩
  apply (word_bound (F:=fun b => occupied E (along a b)) hz ht hn ?_).trans
  · have hp := hs.power h I 6
    have hh : Cap (occupied E (along a f)) (level q 6) := ⟨hn _,h₂⟩
    cap_bound
    linarith [h.level_mono (show (6:ℝ) ≤ 6+1 by norm_num),
      h.step (show (6:ℝ)+1+1 ≤ 8 by norm_num),level_pos q 6]
  intro g hg' c hx
  have hy := (hb.bound h (ha.band _ (hg _ hg').1) (hg _ hg').1 (word_support hf hx))
  have hj : osc a S (moved a g c) ≤ exp (level q 20) := by
    apply hy.trans
    have hk : 1 ≤ exp (level q 17) := one_le_exp_iff.mpr (level_pos ..).le
    have hv := word_bound hk hx (osc_nonneg a S) (fun k ht _ hm =>
      hb.bound h (ha.band _ (hg _ ht).1) (hg _ ht).1 (word_support hf hm))
    apply (mul_le_mul_of_nonneg_left hv (exp_pos _).le).trans
    have hp := hs.power h I 17
    have hu' : Cap (osc a S f) (level q 19) := ⟨osc_nonneg ..,h₁⟩
    cap_bound
    linarith [h.level_mono (show (17:ℝ) ≤ 17+1 by norm_num),
      h.level_mono (show (17:ℝ)+1 ≤ 19 by norm_num),
      h.step (show (19:ℝ)+1 ≤ 20 by norm_num),level_pos q 19]
  have hh := hw.accurate h hs (rows_moved (word_support hf hx)) hj
  exact ((hg _ hg').2.1.step hd he (hu.trans ha.sub) hc hh (hg _ hg').2.2).trans
    (mul_le_mul_of_nonneg_right h.growth_cost (hn _))

end Erdos89.Scale
