module

public import Erdos89.Narrowest

@[expose] public section

/-!
# A triangular basis with controlled coefficients

Each new row is normalized in oscillation. All the previous rows are then
magnified to make the action on grid labels nearly diagonal.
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

def samples (a : ι → Coordinate P) (w : ι → ι → ℂ) (x : ℂ) := fun j => along a (w j) x

def Describes (a : ι → Coordinate P) (w : ι → ι → ℂ) (f c : ι → ℂ) : Prop :=
  ∀ x, along a f x = c ⬝ᵥ samples a w x

def Faithful (a : ι → Coordinate P) (S : Finset ℂ) (I : Finset ι) :=
  ∀ f ∈ rows I, osc a S f = 0 → f = 0

theorem Faithful.mono (h : Faithful a S I) {J : Finset ι} (hj : J ⊆ I) :
    Faithful a S J := fun f hf => h f (rows_mono hj hf)

/-- Uniform control of pullbacks in intrinsic diameter on the point set. -/
def Action (a : ι → Coordinate P) (S : Finset ℂ) (I : Finset ι)
    (G : Motion → Prop) (B : ℝ) :=
  ∀ g, G g → ∀ f ∈ rows I, ∀ i, osc a S (residual a g i f) ≤ B * osc a S f

structure Frame (a : ι → Coordinate P) (S : Finset ℂ) (I : Finset ι)
    (G : Motion → Prop) (B D : ℝ) (w : ι → ι → ℂ) : Prop where
  mem : ∀ j, w j ∈ rows I
  off : ∀ j ∉ I, w j = 0
  size : ∀ j, osc a S (w j) ≤ D^I.card
  expand : ∀ b ∈ rows I, ∃ c ∈ rows I, Describes a w b c ∧
    D * ‖c‖ ≤ 3^I.card * osc a S b
  near : ∀ g, G g → ∀ i, ∃ c ∈ rows I, Describes a w (residual a g i (w i)) c ∧
    D * ‖c‖ ≤ 3^I.card * B

theorem Faithful.pivot (h : Faithful a S (insert i I)) (hi : i ∉ I) :
    ∃ f ∈ rows (insert i I), osc a S f = 1 ∧
      ∀ b ∈ rows (insert i I), ∃ c : ℂ, b - c • f ∈ rows I ∧ ‖c‖ ≤ osc a S b := by
  obtain ⟨t,ht,hm⟩ := narrowest a S hi
  have hp : 0 < osc a S t := by
    apply lt_of_le_of_ne (osc_nonneg ..)
    intro he
    have hh := ht.2
    simp [h t ht.1 he.symm] at hh
  let d := (osc a S t:ℂ)
  have hd : d ≠ 0 := by unfold d;exact_mod_cast hp.ne'
  have hd' : ‖d‖ = osc a S t := by simp [d,abs_of_pos hp]
  refine ⟨d⁻¹ • t,(rows _).smul_mem _ ht.1,?_,?_⟩
  · rw [osc_smul,norm_inv,hd',inv_mul_cancel₀ hp.ne']
  intro b hb
  refine ⟨b i*d,rows_reduce ((rows _).sub_mem hb
    ((rows _).smul_mem _ ((rows _).smul_mem _ ht.1))) ?_,?_⟩
  · simp [smul_smul,ht.2,hd]
  rw [norm_mul,hd']
  exact hm b hb

def extendRows (w : ι → ι → ℂ) (f : ι → ℂ) (i : ι) (D : ℝ) (j : ι) : ι → ℂ :=
  (D:ℂ) • (if j = i then f else w j)

theorem eval_extend (h : w i = 0) (x : ℂ) :
    samples a (extendRows w f i D) x = (D:ℂ) •
      (samples a w x + (Pi.single i (along a f x) : ι → ℂ)) := by
  ext1 j
  by_cases he : j = i
  · subst j
    simp [-Complex.coe_smul,samples,extendRows,along_smul,h,show along a 0 x = 0 from zero_dotProduct _]
  simp [-Complex.coe_smul,samples,extendRows,he,along_smul]

theorem desc_extend {c : ι → ℂ} (h : Describes a w b c)
    (hw : w i = 0) (hc : c i = 0) (x : ℂ) :
    c ⬝ᵥ samples a (extendRows w f i D) x = D * along a b x := by
  rw [eval_extend hw,dotProduct_smul,dotProduct_add,dotProduct_single,hc,h]
  simp

end Erdos89.Scale
