module

public import Erdos89.SupplementRate

@[expose] public section

noncomputable section
open Finset Real Filter NumberField
open scoped Classical Pointwise nonZeroDivisors

namespace Erdos89.Rotation.Signal.Wide.Terminal.Rebox

open Erdos89.Progress Erdos89.Lattice Erdos89.FinitePlace Growth Descent Initial
open Bonferroni
set_option maxHeartbeats 1000000

variable {P U V : Finset ℂ} {X : ℝ} {F : StableField}
    {χ ψ : Frequency F} {𝒳 : Finset (Frequency F)}

/-! ## Frequencies supported on the additional primes

All moduli in a pair fit in the part of the progression on which the
residue map is onto. Thus two different frequencies can be separated
before averaging on the (untrimmed) progression. -/

namespace WindowData
variable (a₁ : WindowData P F X)

def Eligible (χ : Frequency F) : Prop :=
  ∃ I : NZ F.K, allowed a₁.toSurvey I ∧ logN I.val ≤ exp (1100000*X) ∧
    χ ∈ Wide.spectrum I

def toneAt (χ : Frequency F) (x : ℂ) := wave χ (dil a₁.mult x)

theorem tone_phase (h : a₁.Eligible χ) : Phase (multiples F a₁.mult) (a₁.toneAt χ) := by
  obtain ⟨I,_,_,hi⟩ := h
  have hφ := spectrum_phase hi
  refine ⟨fun _ => hφ.unit _,?_⟩
  intro x hx y hy
  unfold toneAt dil
  rw [mul_add]
  exact hφ.add _ hx _ hy

theorem tones_apart (h : a₁.Eligible χ) (h' : a₁.Eligible ψ) (he : χ ≠ ψ) :
    ∃ z ∈ a₁.shell, 1 ≤ ‖a₁.toneAt χ z - a₁.toneAt ψ z‖ := by
  have hψ := a₁.tone_phase h'
  obtain ⟨I,hi,hi',hm⟩ := h
  obtain ⟨J,hj,hj',hn⟩ := h'
  have hc : χ/ψ ∈ Wide.spectrum (I*J) :=
    mem_spectrum.mpr ((mem_spectrum.mp hm).div (mem_spectrum.mp hn))
  obtain ⟨f,_,hf⟩ := mem_image.mp hc
  have hfn : f ≠ 1 := by
    intro h
    apply he
    apply div_eq_one.mp
    rw [← hf,h]
    exact AddChar.ext _ _ (fun x => rfl)
  obtain ⟨r,hr⟩ := far hfn
  have hs : sizeI (I*J) ≤ big 1400000 X := by
    rw [← log_le_log_iff (sizeI_pos _) (big_pos' ..),big,log_exp]
    change logN (I.val*J.val) ≤ _
    rw [logN_mul (nz I) (nz J)]
    have ht : 2*exp (1100000*X) ≤ exp (1400000*X) := by
      rw [show 1400000*X = 300000*X+1100000*X by ring, exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [a₁.large,add_one_le_exp (300000*X)])
        (exp_pos _).le
    linarith only [hi',hj',ht]
  have hall := a₁.full (I₀:=I*J) (IsCoprime.mul_right hi hj) hs
  obtain ⟨z,hz,hz'⟩ := mem_image.mp (hall.symm ▸ mem_univ r :
    r ∈ a₁.shell.image (readAt a₁.toSurvey (I*J)))
  have ef : a₁.toneAt χ z / a₁.toneAt ψ z = f r := by
    unfold toneAt wave
    rw [← AddChar.div_apply',← hf,ext_apply,← hz']
    rfl
  have hp := hψ.unit z
  have hne : a₁.toneAt ψ z ≠ 0 := norm_ne_zero_iff.mp (hp.symm ▸ one_ne_zero)
  refine ⟨z,hz,?_⟩
  rw [← ef,div_sub_one hne,norm_div,hp,div_one] at hr
  exact hr

theorem tone_cancel (h : a₁.Eligible χ) (h' : a₁.Eligible ψ) (he : χ ≠ ψ) :
    Signal.overlap a₁.chart.U (a₁.toneAt χ) (a₁.toneAt ψ) ≤ 1 / (amp 1500000 X:ℝ) := by
  have r := a₁.control
  have h0 := r.sub r.zero
  rw [le_div_iff₀' (lt_of_lt_of_le zero_lt_one r.large)]
  by_contra! hbig
  obtain ⟨z,hz,hh⟩ := a₁.tones_apart h h' he
  have ht := close_on r.smooth r.large r.inB ⟨_,r.sub' h0⟩ h0
    (fun _ hm => r.inB _ (r.sub' hm)) (a₁.tone_phase h) (a₁.tone_phase h') hbig.le hz
  exact (hh.trans ht).not_gt ((div_lt_one (by linarith [r.large])).mpr (by linarith [r.large]))

end WindowData

/-- The ordinary box bound, applied at a much smaller auxiliary scale only
to the point zero, counts all frequencies under consideration. -/
theorem eligible_card :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {𝒳 : Finset (Frequency F)}, (∀ χ ∈ 𝒳, a₁.Eligible χ) →
      (𝒳.card:ℝ) ≤ amp 1500000 X := by
  have h₁ : ∀ᶠ X : ℝ in atTop, 10000 * exp (30000*X)^4 ≤ exp (1200000*X) := by rate_bound
  have h₂ : ∀ᶠ X : ℝ in atTop, 16*exp (1100000*X) ≤ exp (1200000*X) := by rate_bound
  have h₃ : ∀ᶠ X : ℝ in atTop,
      exp (1200000*X)+4*exp (30000*X)^2 ≤ exp (1500000*X) := by rate_bound
  filter_upwards [h₁,h₂,h₃] with X hl ht hu P F a₁ 𝒳 h
  have e : 3*old X = 30000*X := by unfold old; ring
  let rm := a₁.ctx.room
  have env : Span F (exp (30000*X)) (exp (1200000*X)) :=
    ⟨e ▸ rm.min,e ▸ rm.disc,e ▸ rm.dim,hl⟩
  have hh : ∀ χ ∈ 𝒳, Wide.Short (exp (1200000*X)) χ := by
    intro χ hχ
    obtain ⟨I,_,hi,hI⟩ := h χ hχ
    exact ⟨I,by linarith only [hi,ht],hI⟩
  have hs := env.spectrum_bound hh (singleton_subset_iff.mpr
    (cube_zero F (exp_pos _).le)) (fun _ => 1)
  simp only [sum_singleton,one_mul,norm_one,one_pow,mul_one] at hs
  have he : (∑ χ ∈ 𝒳, ‖wave χ 0‖^2) = (𝒳.card:ℝ) := by
    refine (sum_congr (s₂:=𝒳) rfl (g:=fun _ => (1:ℝ)) ?_).trans (by simp)
    intro χ hχ
    rw [(hh χ hχ).phase.unit,one_pow]
  rw [he] at hs
  exact hs.trans ((exp_le_exp.mpr hu).trans (Nat.le_ceil _))

namespace WindowData
variable (a₁ : WindowData P F X)

theorem tones_tested (h : ∀ χ ∈ 𝒳, a₁.Eligible χ) (hm : (𝒳.card:ℝ) ≤ amp 1500000 X) :
    Tested a₁.chart.U 𝒳 (fun _ => 1) a₁.toneAt 4 2 := by
  intro χ hχ
  let N : ℝ := amp 1500000 X
  have hn : 0 < N := lt_of_lt_of_le zero_lt_one a₁.control.large
  apply le_trans (b := ∑ ψ ∈ 𝒳, ((if χ = ψ then (1:ℝ) else 0) + 1/N))
  · apply sum_le_sum
    intro ψ hψ
    rw [one_mul]
    have hz := Signal.overlap_nonneg a₁.chart.U (a₁.toneAt χ) (a₁.toneAt ψ)
    have hl := Signal.overlap_le (a₁.tone_phase (h χ hχ)) (a₁.tone_phase (h ψ hψ)) a₁.chart.U
    split
    · exact (pow_le_one₀ hz hl).trans (le_add_of_nonneg_right (by positivity))
    · rename_i he
      rw [zero_add]
      exact (pow_le_of_le_one hz hl (by decide : 4 ≠ 0)).trans (a₁.tone_cancel (h χ hχ) (h ψ hψ) he)
  rw [sum_add_distrib,sum_ite_eq_of_mem _ _ (fun _ => (1:ℝ)) hχ,sum_const,nsmul_eq_mul,
    ← mul_div_assoc,mul_one]
  linarith only [show (𝒳.card:ℝ)/N ≤ 1 from (div_le_one hn).mpr hm]

def pointBill (X : ℝ) (P : Finset ℂ) := 2*Initial.budget X*P.card

theorem tone_square (h : ∀ χ ∈ 𝒳, a₁.Eligible χ) (hm : (𝒳.card:ℝ) ≤ amp 1500000 X)
    (hu : U ⊆ P) :
    ∑ χ ∈ 𝒳, ‖massAt U (dil a₁.mult) χ‖^2 ≤ pointBill X P * U.card := by
  have r := a₁.control
  have ht := (a₁.tones_tested h hm).lift (fun _ _ => zero_le_one)
    (fun χ hχ => a₁.tone_phase (h χ hχ)) ⟨_,r.sub' (r.sub r.zero)⟩ r.inB r.inP
  have hh := ht.dual (fun _ _ => zero_le_one) (by positivity) hu (fun _ => 1)
  simp only [one_mul,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold pointBill
  linarith only [r.sumset]

theorem tone_pair (h : ∀ χ ∈ 𝒳, a₁.Eligible χ) (hm : (𝒳.card:ℝ) ≤ amp 1500000 X)
    (hu : U ⊆ P) (hv : V ⊆ P) :
    ∑ χ ∈ 𝒳, billAt U (dil a₁.mult) V (dil a₁.mult) χ ≤ pointBill X P * (U.card+V.card) := by
  refine le_trans (b := ∑ χ ∈ 𝒳, (‖massAt U (dil a₁.mult) χ‖ ^ 2 +
      ‖massAt V (dil a₁.mult) χ‖ ^ 2)) ?_ ?_
  · apply sum_le_sum
    intro χ hχ
    unfold billAt
    nlinarith [sq_nonneg (‖massAt U (dil a₁.mult) χ‖ - ‖massAt V (dil a₁.mult) χ‖)]
  rw [sum_add_distrib,mul_add]
  exact add_le_add (a₁.tone_square h hm hu) (a₁.tone_square h hm hv)
end WindowData

end Erdos89.Rotation.Signal.Wide.Terminal.Rebox
