module

public import Erdos89.Diameter

@[expose] public section

/-!
# The diameter estimate on a single scaled row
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

def Probe (P E : Finset ℂ) (G : Motion → Prop) (q : ℝ) (Y : Finset ℂ) :=
  (P.card:ℝ) ≤ growth q^6 * Y.card ∨
    ∃ g, G g ∧ mass P g ≤ factor q * pop (Y ×ˢ E) g

open scoped Pointwise

theorem Probe.initial {α : Type*} [AddCommGroup α] [DecidableEq α] {X : ℂ → α}
    (hp : Probe P E G q U) (hh : Uniform P E X (growth q)) (he : E.Nonempty)
    (ht : 1 ≤ growth q) (hn : 0 < P.card) (h : Accurate X z)
    (hg : ∀ g, G g → Covers P E X q (growth q) g) (hy : U ⊆ E)
    (hf : ∀ x ∈ U, ∀ y ∈ U, ‖z x-z y‖ ≤ 2) :
    occupied E z ≤ 7744*growth q^102 := by
  rcases hp with hm|⟨g,hg',hm⟩
  · have hx : (0:ℝ) < (E.image X).card := Nat.cast_pos.mpr (card_pos.mpr (he.image _))
    have h₁ : ((E.image X).card:ℝ) * U.card ≤
        (U.image X).card * (growth q^16 * P.card) := by
      rw [card_eq_sum_card_fiberwise (s:=U) (t:=U.image X) (f:=X) (fun _ h => mem_image_of_mem _ h),
        Nat.cast_sum,mul_sum,← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro i hi
      apply le_trans _ (hh.flat i (image_mono _ hy hi))
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hy))) (Nat.cast_nonneg _)
    have h₂ : ((E.image X).card:ℝ) ≤ growth q^22 * (U.image X).card := by
      apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : (0:ℝ) < P.card)
      linarith only [mul_le_mul_of_nonneg_left hm hx.le,
        mul_le_mul_of_nonneg_left h₁ (show 0 ≤ growth q^6 by positivity)]
    have h₃ := hh.project h hy (fun _ => ()) (fun _ hx _ hy _ => hf _ hx _ hy)
    have h₄ : ((U.image fun _ => ()).card:ℝ) ≤ 1 := by
      exact_mod_cast (card_le_univ (U.image fun _ => ()))
    have h₅ : 0 ≤ occupied E z := Nat.cast_nonneg _
    apply le_of_mul_le_mul_right _ hx
    have hg : 0 < growth q := exp_pos _
    linarith only [mul_le_mul_of_nonneg_left h₂ h₅,
      mul_le_mul_of_nonneg_left h₃ (show 0 ≤ growth q^22 by positivity),
      mul_le_mul_of_nonneg_left h₄ (show 0 ≤ growth q^102*(E.image X).card by positivity)]
  exact (hg _ hg').initial hh he ht h hy hm hf

structure Calibrated (a : ι → Coordinate P) (I : Finset ι) (q C : ℝ)
    (S E : Finset ℂ) (G G' : Motion → Prop) (v : ℝ) (w : ι → ι → ℂ) : Prop where
  reg : Regime P q C
  dim : Size q ι
  fam : Family P q a S G
  frame : Frame a S I G (actionBound q) (mesh q) w
  act : Action a S I G (actionBound q)
  sub : E ⊆ S
  ne : E.Nonempty
  uniform : Uniform P E (labelsOf a w) (growth q)
  nice : ∀ g, G' g → G g ∧ Covers P E (labelsOf a w) q (growth q) g ∧ Visible P E q g
  occurs : ∀ g, G' g → Occurs E g
  supply : Supply E G' (expense q P) v
  lim : Limit P q v

theorem Calibrated.nearly (h : Calibrated a I q C S E G G' v w) (hf : f ∈ rows I)
    (h₁ : osc a S f ≤ exp (level q 19))
    (ht : U ⊆ E) (hu : Probe P E G' q U) (h₂ : osc a U f ≤ 1) :
    Nearly a E (exp (-4*q)*P.card) (exp (level q 12)) f := by
  have hr := h.reg.toLarge
  have he := h.frame.accurate hr h.dim hf
    (h₁.trans (exp_le_exp.mpr (hr.level_mono (by norm_num))))
  have hh := hu.initial h.uniform h.ne (by linarith [hr.two_factor,hr.growth_ge])
    hr.pos he (fun _ hg => (h.nice _ hg).2.1) ht
    (fun _ hx _ hy => (le_osc a f hx hy).trans (h₂.trans (by norm_num)))
  let A := ((all E).image ofPair).filter G'
  have ha : ∀ g, G' g → g ∈ A := by
    intro g hg
    obtain ⟨z,hz,he⟩ := h.occurs _ hg
    exact mem_filter.mpr ⟨mem_image.mpr ⟨z,hz,he⟩,hg⟩
  obtain ⟨B,F,hF,hb⟩ := h.frame.tracked h.act hr h.dim h.fam h.ne h.sub h.uniform
    (A:=A) (fun _ hg => h.nice _ (mem_filter.mp hg).2) hf h₁ (hh.trans hr.growth_cost)
  have hfam := h.fam.mono h.sub (fun g hg => (h.nice g hg).1)
  obtain ⟨V,hv,hl,hh⟩ := hfam.propagate h.reg h.supply h.lim hF ha (by positivity)
    (h.dim.tracking_cost hr I)
  exact ⟨V,hv,hl.trans (h.dim.crop_cost hr I),(hh f hf hb).trans (h.dim.diameter_cost hr I)⟩

end Erdos89.Scale
