module

public import Erdos89.RichProjection

@[expose] public section

/-!
# One common set detecting all the rows

Use the intrinsic oscillation on S as the reference size of a row. A
single simultaneous cut can be made because the diameter bound on large
subsets keeps this size from dropping too far.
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

def Broad (a : ι → Coordinate P) (I : Finset ι) (q : ℝ) (S : Finset ℂ) :=
  ∀ U ⊆ S, P.card ≤ 2*U.card → ∀ f ∈ rows I, osc a S f ≤ actionBound q * osc a U f

def Detect (a : ι → Coordinate P) (I : Finset ι) (q : ℝ) (S : Finset ℂ)
    (G : Motion → Prop) :=
  ∀ Y ⊆ S, Probe P S G q Y → ∀ f ∈ rows I, osc a S f ≤ detection q * osc a Y f

theorem Probe.mono (h : Probe P U G' q E) (hs : U ⊆ S) (hg : ∀ g, G' g → G g) :
    Probe P S G q E := by
  rcases h with h|⟨g,hh,he⟩
  · exact Or.inl h
  exact Or.inr ⟨g,hg _ hh,he.trans (mul_le_mul_of_nonneg_left
    (pop_mono (product_subset_product Subset.rfl hs) _) (exp_pos _).le)⟩

theorem Detect.mono (h : Detect a I q S G) (hs : U ⊆ S) (hg : ∀ g, G' g → G g) :
    Detect a I q U G' := by
  intro Y hy hp f hf
  exact (osc_mono hs).trans (h Y (hy.trans hs) (hp.mono hs hg) f hf)

theorem Large.buffer (h : Large N q C) : actionBound q * detection q < exp (level q 19) := by
  unfold actionBound detection
  cap_bound
  linarith [h.level_mono (show (14:ℝ) ≤ 16 by norm_num),
    h.step (show (16:ℝ)+1 ≤ 19 by norm_num),level_pos q 16]

theorem Large.save (h : Large N q C) (hs : Size q ι) (I : Finset ι) :
    3^I.card * exp (level q 12) ≤ detection q := by
  unfold detection
  have ht := hs.pow h I (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  cap_bound
  linarith [h.level_mono (show (2:ℝ) ≤ 12 by norm_num),
    h.step (show (12:ℝ)+1 ≤ 14 by norm_num),level_pos q 12]

theorem unscale (h : Large N q C) (hb : Broad a I q S)
    (hu : U ⊆ S) (hv : P.card ≤ 2*U.card) (hf : f ∈ rows I)
    (hh : ∀ c : ℂ, osc a S (c • f) ≤ exp (level q 19) → osc a E (c • f) ≤ 1 →
       osc a U (c • f) ≤ detection q) : osc a U f ≤ detection q * osc a E f := by
  have hn := osc_nonneg a S f
  by_cases hh' : osc a S f = 0
  · exact (osc_mono hu).trans (hh'.le.trans (mul_nonneg (exp_pos _).le (osc_nonneg ..)))
  let L := exp (level q 19)
  have hl : 0 < L := exp_pos _
  have hp : 0 < osc a S f := lt_of_le_of_ne hn (Ne.symm hh')
  let t := max (osc a E f) (osc a S f/L)
  have ht : 0 < t := lt_of_lt_of_le (div_pos hp hl) (le_max_right ..)
  have h₁ : osc a S f ≤ t * L := (div_le_iff₀ hl).mp (le_max_right ..)
  have h₂ : osc a E f ≤ t := le_max_left ..
  have he : ‖(t:ℂ)⁻¹‖ = t⁻¹ := by rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have h₃ : osc a U f ≤ t * detection q := by
    specialize hh (t:ℂ)⁻¹
    simp only [osc_smul,he,inv_mul_le_iff₀ ht,mul_one] at hh
    exact hh h₁ h₂
  rw [mul_comm]
  unfold t at h₃
  rw [max_def] at h₃
  split at h₃
  next =>
    exfalso
    have h₄ := (hb U hu hv f hf).trans (mul_le_mul_of_nonneg_left h₃ (exp_pos _).le)
    rw [div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ hl] at h₄
    have he : actionBound q * detection q < L := h.buffer
    linarith only [h₄,mul_lt_mul_of_pos_left he hp]
  exact h₃


theorem Calibrated.common (h : Calibrated a I q C S E G G' v w) (hb : Broad a I q S)
    (he : 3*P.card ≤ 4*E.card) :
    ∃ U ⊆ E, ((E \ U).card:ℝ) ≤ exp (-3*q)*P.card ∧ Detect a I q U G' := by
  let A := fun f => f ∈ rows I ∧ osc a S f ≤ exp (level q 19) ∧
    ∃ Y ⊆ E, Probe P E G' q Y ∧ osc a Y f ≤ 1
  have hh : ∀ f, A f → f ∈ rows I ∧ Nearly a E (exp (-4*q)*P.card)
      (exp (level q 12)) f := by
    rintro f ⟨hf,hs,Y,hy,hp,hu⟩
    exact ⟨hf,h.nearly hf hs hy hp hu⟩
  obtain ⟨U,hu,hl,hU⟩ := combine A (by positivity) (exp_pos _).le hh
  have h₁ : ((E \ U).card:ℝ) ≤ exp (-3*q)*P.card := by
    apply hl.trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ht := h.dim.sub I
    cap_bound; linarith [h.reg.ge]
  have h₂ : P.card ≤ 2*U.card := by
    have he' : 3*(P.card:ℝ) ≤ 4*E.card := by exact_mod_cast he
    have hk : 4*exp (-3*q) ≤ 1 := by rw [← exp_zero];cap_bound;linarith [h.reg.size]
    have hh' : (P.card:ℝ) ≤ 2*U.card := by
      rw [card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)] at h₁
      linarith only [h₁,he',mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
    exact_mod_cast hh'
  refine ⟨U,hu,h₁,?_⟩
  intro Y hy hp f hf
  apply unscale h.reg.toLarge hb (hu.trans h.sub) h₂ hf
  intro c hc hc'
  exact (hU (c • f) ⟨(rows _).smul_mem c hf,hc,Y,hy.trans hu,hp.mono hu (fun _ h => h),
    hc'⟩).trans (h.reg.save h.dim I)

end Erdos89.Scale
