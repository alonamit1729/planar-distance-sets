module

public import Erdos89.DenseBox
public import Erdos89.Transfer

@[expose] public section

/-!
# A quasi-polynomial Bogolyubov–Ruzsa estimate

We prove the form used for torsion-free sets by reduction to the finite
cyclic case. There is a loss of a fixed power of the logarithm in the
size estimate compared with the result quoted by the manuscript.
-/
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}

open Real

/-- Small difference sets with log doubling at most k. -/
structure Small (A : Finset G) (k : ℕ) : Prop where
  pos : 0 < k
  nonempty : A.Nonempty
  diff : ((A-A).card:ℝ) ≤ exp k * A.card

variable {k : ℕ}

theorem Small.growth (h : Small A k) (m n : ℕ) :
    ((m • A - n • A).card:ℝ) ≤ exp (((m:ℝ)+n)*k) * A.card := by
  have ha : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr h.nonempty
  have hh := (NNRat.cast_le (K:=ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub h.nonempty A m n)
  push_cast at hh
  apply hh.trans
  rw [← Nat.cast_add,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    ((div_le_iff₀ ha).mpr h.diff) _) ha.le

theorem Small.model (h : Small A k) (hg : Detects G) :
    ∃ M : ℕ, ∃ _ : NeZero M, ∃ B : Finset (ZMod M), Dense B (512*k) ∧
      A.card ≤ B.card * 64 ∧ ∃ f : ZMod M → G, PartialAdd f (4 • B - 4 • B) ∧
        (4 • B - 4 • B).image f ⊆ 4 • A - 4 • A := by
  let D := 12 • (A-A)
  let M := 3*(D.card+1)
  have hM : NeZero M := ⟨by unfold M; omega⟩
  obtain ⟨B,hb,hf⟩ := hg.model h.nonempty (le_refl M)
  refine ⟨M,hM,B,?_,hb,hf⟩
  have hd : (D.card:ℝ) ≤ exp (24*k) * A.card := by
    simpa only [D,diff_sum,Nat.cast_ofNat,show (12:ℝ)+12 = 24 by norm_num]
      using h.growth 12 12
  have hh : (1:ℝ) ≤ D.card := by
    exact_mod_cast card_pos.mpr (show D.Nonempty from (h.nonempty.sub h.nonempty).nsmul)
  have hk : (1:ℝ) ≤ k := by exact_mod_cast h.pos
  have hc : (384:ℝ) ≤ exp (40*k) := by
    have he : (41:ℝ) ≤ exp (20*k) * 2 := by linarith [add_one_le_exp (20*k)]
    rw [show 40*(k:ℝ) = 20*k + 20*k by ring,Real.exp_add]
    nlinarith
  unfold Dense
  rw [ZMod.card]
  calc
    (M:ℝ) ≤ 6 * D.card := by unfold M; push_cast; linarith
    _ ≤ 6 * (exp (24*k) * (B.card*64)) := by
      gcongr
      exact hd.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (exp_pos _).le)
    _ = 384 * exp (24*k) * B.card := by ring
    _ ≤ exp (40*k) * exp (24*k) * B.card := by gcongr
    _ = exp (((512*k:ℕ):ℝ)/8) * B.card := by
      rw [← Real.exp_add]
      push_cast
      ring_nf

def rankBound (k : ℕ) : ℕ := 262144 * (512*k)^4
def loss (k : ℕ) : ℝ := 64 * (rankBound k:ℝ)^2

theorem rankBound_ge (k : ℕ) : k ≤ rankBound k := by
  unfold rankBound
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 512)).trans
    ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by decide)))

theorem Small.progression (h : Small A k) (hg : Detects G) :
    ∃ r ≤ rankBound k, ∃ U ⊆ 4 • A - 4 • A, Boxed r U ∧
      (A.card:ℝ) ≤ exp (loss k) * U.card := by
  obtain ⟨M,i,B,hd,hb,f,hf,he⟩ := h.model hg
  have hp := h.pos
  obtain ⟨r,hr,T,ht,hT,hc⟩ := hd.progression (by omega)
  have h₁ := hf.mono ht
  refine ⟨r,hr,T.image f,(image_mono f ht).trans he,hT.transport h₁,?_⟩
  rw [card_image_iff.mpr h₁.inj]
  have h₂ : (A.card:ℝ) ≤ (Fintype.card (ZMod M):ℝ)*64 := by
    exact_mod_cast hb.trans (Nat.mul_le_mul_right _ (card_le_univ B))
  have h₃ : (64:ℝ) ≤ exp (32 * (rankBound k:ℝ)^2) := by
    have ht : (1:ℝ) ≤ rankBound k := by exact_mod_cast hp.trans_le (rankBound_ge k)
    rw [show 32*(rankBound k:ℝ)^2 = 16*(rankBound k:ℝ)^2 + 16*(rankBound k:ℝ)^2 by ring,
      Real.exp_add]
    have hu := add_one_le_exp (16 * (rankBound k:ℝ)^2)
    have : 8 ≤ exp (16 * (rankBound k:ℝ)^2) := by nlinarith
    nlinarith
  apply h₂.trans
  apply (mul_le_mul hc h₃ (by norm_num) (by positivity)).trans
  rw [mul_right_comm,← Real.exp_add]
  unfold loss rankBound
  push_cast
  ring_nf
  exact le_rfl

end Erdos89.Additive
