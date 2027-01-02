module

public import Erdos89.DomainRoom

@[expose] public section

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial
set_option maxHeartbeats 1000000
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : Conditions P F θ}

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

def window (F : StableField) (S₀ : Finset (Place F.K)) (u : ℂ) (X Z : ℝ) :=
  S₀.filter fun p => Z < log (primeSize p) ∧ log (primeSize p) ≤ limit X ∧ step F u p = 0

theorem window_iff :
    p₀ ∈ window F S₀ u X Z ↔
      p₀ ∈ S₀ ∧ Z < log (primeSize p₀) ∧ log (primeSize p₀) ≤ limit X ∧ step F u p₀ = 0 := mem_filter

theorem window_range (F : StableField) (S₀ : Finset (Place F.K)) (u : ℂ) (X Z : ℝ) :
    Range (window F S₀ u X Z) X Z :=
  fun _ h => ⟨(window_iff.mp h).2.1,(window_iff.mp h).2.2.1⟩

theorem window_paired (h : Paired F S₀) (hu : Angle F u) (X Z : ℝ) :
    Paired F (window F S₀ u X Z) := by
  refine ⟨?_,fun _ hp => h.moved _ (window_iff.mp hp).1⟩
  intro p hp
  obtain ⟨hp,h₁,h₂,h₃⟩ := window_iff.mp hp
  rw [window_iff,F.mirror.size,hu.rev,h₃,neg_zero]
  exact ⟨h.stable _ hp,h₁,h₂,rfl⟩

theorem vol_union (S T : Finset (Place F.K)) :
    volume (S ∪ T) ≤ volume S + volume T := by
  have h : volume (S ∪ T) + volume (S ∩ T) = volume S + volume T := sum_union_inter
  linarith [volume_nonneg (S ∩ T)]

def lowEnd (S : Finset (Place F.K)) (Z : ℝ) := S.filter fun p => log (primeSize p) ≤ Z
def highEnd (S : Finset (Place F.K)) (X : ℝ) := S.filter fun p => limit X < log (primeSize p)

theorem low_end (hi : Interval S₀ Λ Y) (hz : Y ≤ Z) :
    volume (lowEnd S₀ Z) ≤ log Z - log Y + 13 := by
  have hy := hi.start
  rw [← log_div (by linarith) (by linarith)]
  apply vol_interval hi.good (by linarith) hz
  exact fun _ h => ⟨(hi.range _ (mem_filter.mp h).1).1.le,(mem_filter.mp h).2⟩

theorem high_end (hi : Interval S₀ Λ Y) (hx : 0 < X) (hl : X ≤ Λ) :
    volume (highEnd S₀ X) ≤ log Λ - log X + 13 := by
  have h₀ := hi.start
  have h₁ : 0 < limit X := by unfold limit; positivity
  have h₂ : limit X ≤ limit Λ := by unfold limit; gcongr
  have h₃ := log_le_log hx hl
  rcases le_total Y (limit Λ) with h|h
  · have hb : PrimeMass.threshold F (delta F.K) ≤ max Y (limit X) := hi.good.trans (le_max_left ..)
    have hm := vol_interval (S₀:=highEnd S₀ X) hb (by exact le_max_of_le_left (by linarith))
      (max_le h h₂) (fun _ hp => ⟨max_le (hi.range _ (mem_filter.mp hp).1).1.le
        (mem_filter.mp hp).2.le,(hi.range _ (mem_filter.mp hp).1).2⟩)
    refine hm.trans (add_le_add_left ?_ _)
    rw [log_div (by linarith) (by positivity)]
    have he : log (limit Λ) - log (limit X) = log Λ - log X := by
      unfold limit
      rw [log_div (by linarith) (by norm_num),log_div hx.ne' (by norm_num)]
      ring
    linarith [log_le_log h₁ (le_max_right Y (limit X))]
  have he : highEnd S₀ X = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    exact (hi.range _ (mem_filter.mp hp).1).1.not_ge
      ((hi.range _ (mem_filter.mp hp).1).2.trans h)
  rw [he,volume,sum_empty]
  linarith


end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial
set_option maxHeartbeats 1000000
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : Conditions P F θ}

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

def markedVol (F : StableField) (S₀ : Finset (Place F.K)) (u : ℂ) :=
  volume (marked F S₀ u)

theorem marked_nn (F : StableField) (S₀ : Finset (Place F.K)) (u : ℂ) :
    0 ≤ markedVol F S₀ u := volume_nonneg _

theorem window_volume (hi : Interval S₀ Λ Y) (h : Paired F S₀) (hu : Angle F u)
    (hx : 0 < X) (hl : X ≤ Λ) (hz : Y ≤ Z) :
    volume S₀ ≤ volume (window F S₀ u X Z) + 2*markedVol F S₀ u +
      (log Z-log Y) + (log Λ-log X) + 26 := by
  let T := window F S₀ u X Z
  let B := marked F S₀ u
  have hs : S₀ ⊆ (T ∪ (B ∪ B.image F.mirror.act)) ∪ (lowEnd S₀ Z ∪ highEnd S₀ X) := by
    intro p hp
    by_cases h₁ : log (primeSize p) ≤ Z
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp,h₁⟩))
    by_cases h₂ : limit X < log (primeSize p)
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp,h₂⟩))
    apply mem_union_left
    rcases lt_trichotomy (step F u p) 0 with ha|ha|ha
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp,ha⟩))
    · exact mem_union_left _ (window_iff.mpr ⟨hp,lt_of_not_ge h₁,le_of_not_gt h₂,ha⟩)
    have hb : F.mirror.act p ∈ B := mem_filter.mpr ⟨h.stable _ hp,by rw [hu.rev]; omega⟩
    exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,hb,F.mirror.inv _⟩))
  refine (volume_mono hs).trans ((vol_union _ _).trans ?_)
  have ht := vol_union B (B.image F.mirror.act)
  rw [volume_mirror] at ht
  unfold markedVol
  linarith only [ht,vol_union T (B ∪ B.image F.mirror.act),
    vol_union (lowEnd S₀ Z) (highEnd S₀ X),low_end hi hz,high_end hi hx hl]

def excess (θ s : ℝ) := max 0 (s - exp (10*θ)) / 100

theorem excess_nn (θ s : ℝ) : 0 ≤ excess θ s :=
  div_nonneg (le_max_left ..) (by norm_num)

def inner (H Y s : ℝ) := Y + 100*(5*H+s)^4

theorem inner_high (H Y s : ℝ) (hy : 0 ≤ Y) : High (5*H+s) (inner H Y s) :=
  le_add_of_nonneg_left hy

theorem inner_large (H Y s : ℝ) : Y ≤ inner H Y s :=
  le_add_of_nonneg_right (by positivity)

theorem inner_growth :
    ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, 0 ≤ s →
    log (inner (exp (3*t)) (exp (1000*t)) s) - log (exp (1000*t)) ≤ 1 + excess t s := by
  have h₀ : ∀ᶠ t : ℝ in atTop, 100*(400*exp (10*t))^4 ≤ exp (1000*t) := by rate_bound
  filter_upwards [h₀,eventually_ge_atTop 1] with t h₀ ht s hs
  have h₁ : exp (3*t) ≤ exp (10*t) := exp_le_exp.mpr (by linarith)
  have h₂ : s ≤ exp (10*t)+100*excess t s := by
    unfold excess; linarith [le_max_right 0 (s-exp (10*t))]
  have h₃ := excess_nn t s
  have h₄ : 1 ≤ exp (10*t) := one_le_exp_iff.mpr (by linarith)
  have he : 5*exp (3*t)+s ≤ 400*exp (10*t)*exp (excess t s/4) := by
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (excess t s/4)) (exp_pos (10*t)).le]
  have hb : 100*(5*exp (3*t)+s)^4 ≤ exp (1000*t)*exp (excess t s) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 4) (by norm_num :
      (0:ℝ) ≤ 100)).trans ?_
    rw [mul_pow,← exp_nat_mul,← mul_assoc,show (↑(4:ℕ):ℝ)*(excess t s/4) = excess t s by push_cast; ring]
    exact mul_le_mul_of_nonneg_right h₀ (exp_pos _).le
  rw [sub_le_iff_le_add',log_le_iff_le_exp (by unfold inner; positivity),exp_add,exp_log
    (exp_pos _),exp_add]
  unfold inner
  nlinarith [one_le_exp_iff.mpr h₃,exp_pos (1000*t),
    mul_le_mul_of_nonneg_right (add_one_le_exp 1)
      (by positivity : 0 ≤ exp (1000*t)*exp (excess t s))]


end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial
set_option maxHeartbeats 1000000
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : Conditions P F θ}

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

def qFactor (n k : ℕ) := exp (0.75*(W n-W k))

def EFactor (F : StableField) (P : Finset ℂ) (θ : ℝ) (u : ℂ) (k : ℕ) :=
  exp (excess θ (gap F P u k) + 2*markedVol F (tests P F θ) u)

def lowerCut (F : StableField) (P : Finset ℂ) (θ : ℝ) (u : ℂ) (k : ℕ) :=
  inner (exp (3*θ)) (exp (1000*θ)) (gap F P u k)

def localTests (F : StableField) (P : Finset ℂ) (θ : ℝ) (u : ℂ) (k : ℕ) :=
  window F (tests P F θ) u (L k) (lowerCut F P θ u k)

theorem qFactor_pos (n k : ℕ) : 0 < qFactor n k := exp_pos _

theorem E_ge (F : StableField) (P : Finset ℂ) (θ : ℝ) (u : ℂ) (k : ℕ) :
    1 ≤ EFactor F P θ u k := one_le_exp_iff.mpr (by
  linarith [excess_nn θ (gap F P u k),marked_nn F (tests P F θ) u])

theorem test_paired (P : Finset ℂ) (F : StableField) (θ : ℝ) : Paired F (tests P F θ) :=
  swap_paired _ _ _

theorem local_paired (hu : Angle F u) (P : Finset ℂ) (θ : ℝ) (k : ℕ) :
    Paired F (localTests F P θ u k) := window_paired (test_paired ..) hu _ _

theorem q_model :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField},
      Conditions P F t → ∀ {u : ℂ}, Angle F u → ∀ {k : ℕ}, 1 ≤ k → k ≤ P.card →
      model 0.75 (localTests F P t u k) ≤
        model 0.75 (tests P F t) * exp 21 * qFactor P.card k * EFactor F P t u k := by
  filter_upwards [inner_growth,abundant] with t hi ha P F ctx u hu k hk hl
  have h := ha ctx
  have h₁ := ctx.room.interval (test_high h) (test_range F P t)
  have hle : L k ≤ L P.card := by
    unfold L
    exact log_le_log (by have h : 0 < k := hk; positivity) (by gcongr)
  have h₂ := window_volume h₁ (test_paired ..) hu (L_pos hk) hle
    (inner_large (exp (3*t)) _ (gap F P u k))
  have h₃ := hi _ (gap_nonneg F P u k)
  unfold localTests lowerCut model qFactor EFactor
  simp only [← exp_add,exp_le_exp]
  unfold W at *
  linarith only [h₂,h₃,excess_nn t (gap F P u k),marked_nn F (tests P F t) u]

theorem small_local (h : limit (L k) ≤ lowerCut F P θ u k) :
    localTests F P θ u k = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  obtain ⟨_,h₁,h₂,_⟩ := window_iff.mp hp
  exact h₁.not_ge (h₂.trans h)

theorem ready_local (h : lowerCut F P θ u k < limit (L k)) :
    10000000*(5*exp (3*θ)+gap F P u k)^4 ≤ L k ∧
    exp (1000*θ)*1000000 ≤ L k := by
  have hi := inner_high (exp (3*θ)) _ (gap F P u k) (exp_pos (1000*θ)).le
  have hl := inner_large (exp (3*θ)) (exp (1000*θ)) (gap F P u k)
  unfold limit lowerCut at h
  unfold High at hi
  constructor <;> linarith [exp_pos (1000*θ)]


end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
