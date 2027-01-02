module

public import Erdos89.IndexedChart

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

theorem scaled_residue (hc : IsCoprime (principal (m:𝓞 F.K)) I₀.val)
    (w : Residues I₀) : ∃ y : 𝓞 F.K, Ideal.Quotient.mk I₀.val ((m:𝓞 F.K)*y) = w := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨v,hv,u,hu,he⟩ := Ideal.isCoprime_iff_exists.mp hc
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hv
  refine ⟨y*x,Ideal.Quotient.eq.mpr ?_⟩
  rw [show (m:𝓞 F.K)*(y*x)-x = -(u*x) by linear_combination x*he]
  exact I₀.val.neg_mem (I₀.val.mul_mem_right x hu)

def readAt (a₀ : Survey P F X) (I₀ : NZ F.K) (x : ℂ) :=
  Signal.residue F I₀ (dil a₀.mult x)

theorem admits_read (a₀ : Survey P F X) (I₀ : NZ F.K) :
    Admits (multiples F a₀.mult) (readAt a₀ I₀) := by
  intro x hx y hy
  unfold readAt dil
  rw [mul_add]
  exact admits_residue I₀ _ hx _ hy

theorem index_span {L : AddSubgroup (𝓞 F.K)} (h : ∀ x ∈ V₀, x ∈ L)
    (y : 𝓞 F.K) : (idx V₀:𝓞 F.K)*y ∈ L := by
  have hs : Packing.generated V₀ ≤ L.toIntSubmodule :=
    Submodule.span_le.mpr fun _ hx => h _ hx
  rw [← nsmul_eq_mul]
  exact hs (AddSubgroup.nsmul_index_mem (Packing.generated V₀).toAddSubgroup y)

theorem read_eq (a₀ : Survey P F X) (I₀ : NZ F.K) (hx : x ∈ a₀.center) :
    readAt a₀ I₀ x = Ideal.Quotient.mk I₀.val
      ((a₀.offsetDen:𝓞 F.K) * reprZ F (dil a₀.baseDen x)) := by
  have hv := multiply_iff.mp (a₀.scaled a₀.base_clear x (a₀.shell_sub (a₀.center_sub hx)))
  rw [readAt,Signal.residue,show dil a₀.mult x = (a₀.offsetDen:ℂ)*dil a₀.baseDen x by
    unfold Survey.mult dil; push_cast; ring]
  rw [reprZ_mul (whole_in (whole_const F _)) hv,reprZ_nat]

def allowed (a₀ : Survey P F X) (I₀ : NZ F.K) :=
  IsCoprime (principal (a₀.barrier:𝓞 F.K)) I₀.val

theorem read_generates (hc : allowed a₀ I₀) :
    AddSubgroup.closure (↑(a₀.center.image (readAt a₀ I₀)) : Set (Residues I₀)) = ⊤ := by
  let H := AddSubgroup.closure (↑(a₀.center.image (readAt a₀ I₀)) : Set (Residues I₀))
  let g := (Ideal.Quotient.mk I₀.val).toAddMonoidHom.comp
    (AddMonoidHom.mulLeft (a₀.offsetDen:𝓞 F.K))
  let V := clearedCore a₀.toBlockData a₀.baseDen
  have hV : ∀ v ∈ V, v ∈ H.comap g := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    change Ideal.Quotient.mk I₀.val ((a₀.offsetDen:𝓞 F.K) * reprZ F (dil a₀.baseDen x)) ∈ H
    rw [← read_eq a₀ I₀ hx]
    exact AddSubgroup.subset_closure (mem_image_of_mem _ hx)
  apply top_unique
  intro w _
  obtain ⟨y,hy⟩ := scaled_residue hc w
  rw [← hy]
  have hi := index_span hV ((a₀.baseDen:𝓞 F.K)*y)
  change Ideal.Quotient.mk I₀.val ((a₀.offsetDen:𝓞 F.K)*((idx V:𝓞 F.K)*(a₀.baseDen*y))) ∈ H at hi
  rw [show (a₀.barrier:𝓞 F.K) * y = (a₀.offsetDen:𝓞 F.K)*((idx V:𝓞 F.K)*(a₀.baseDen*y)) by
    unfold Survey.barrier obstruction V; push_cast; ring]
  exact hi


end Rebox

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

theorem prime_free (hp : p₀ ∉ a₀.exceptSet) :
    IsCoprime (principal (a₀.barrier:𝓞 F.K)) p₀.asIdeal := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra h
  have he := p₀.isMaximal.eq_of_le h le_sup_right
  have hl : principal (a₀.barrier:𝓞 F.K) ≤ p₀.asIdeal := le_sup_left.trans_eq he.symm
  exact hp ((a₀.except_iff _).mpr
    ((natural_mem _ _).mp ((Ideal.span_singleton_le_iff_mem _).mp hl)))

theorem packet_valid (hs : ∀ p ∈ S₀, p ∉ a₀.exceptSet) (m : ℕ) :
    allowed a₀ (packet S₀ m) := by
  unfold allowed
  rw [packet_val]
  exact IsCoprime.prod_right (fun p hp => (prime_free (hs p hp)).pow_right)

theorem reads_all (h : 3*n ≤ guardSize X) (hc : allowed a₀ I₀) (hs : sizeI I₀ < n) :
    a₀.shell.image (readAt a₀ I₀) = univ := by
  by_contra hh
  have h' := missed (admits_read a₀ I₀)
    (fun _ hx => a₀.in_chart _ (a₀.shell_sub (a₀.center_sub hx)))
    a₀.center_zero a₀.center_neg (read_generates hc) (a₀.center_sum h) hh
  have hl : 1 ≤ Signal.pop (readAt a₀ I₀) a₀.center := Nat.one_le_cast.mpr
    (card_pos.mpr ⟨_,mem_image_of_mem _ a₀.center_zero⟩)
  have hu : Signal.pop (readAt a₀ I₀) a₀.shell ≤ sizeI I₀ :=
    (Nat.cast_le.mpr (card_le_univ _)).trans (res_q I₀).le
  exact hs.not_ge ((le_mul_of_one_le_right (by positivity) hl).trans (h'.trans hu))

def Full (a₀ : Survey P F X) :=
  ∀ {I₀ : NZ F.K}, allowed a₀ I₀ → sizeI I₀ ≤ big 1400000 X →
    a₀.shell.image (readAt a₀ I₀) = univ

theorem full_event :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₀ : Survey P F t),
      Full a₀ := by
  have h : ∀ᶠ t : ℝ in atTop, 3*(amp 1500000 t:ℝ) ≤ big 2000000 t := by
    unfold amp
    tower_bound
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t h ht P F a₀ I₀ hc hs
  have hl : 3*amp 1500000 t ≤ guardSize t := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact h.trans (Nat.le_ceil _)
  apply reads_all hl hc
  have hh : big 1400000 t < big 1500000 t := exp_lt_exp.mpr (exp_lt_exp.mpr (by linarith))
  exact hs.trans_lt (hh.trans_le (Nat.le_ceil _))

theorem regime_event :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₀ : Survey P F t),
      Regime (multiples F a₀.mult) P a₀.chart.U a₀.shell a₀.center (amp 1500000 t)
        (Initial.budget t) 0 := by
  have h : ∀ᶠ t : ℝ in atTop, 32 * (amp 1500000 t:ℝ)^2 * exp (0.00001*t) ≤ big 2000000 t := by
    unfold amp
    tower_bound
  have h' : ∀ᶠ t : ℝ in atTop, 3*(amp 1500000 t:ℝ) ≤ big 2000000 t := by
    unfold amp
    tower_bound
  filter_upwards [h,h'] with t h h' P F a₀
  refine trim_regime a₀.chart a₀.small a₀.doubling ?_ a₀.all_pt
    (Nat.ceil_pos.mpr (big_pos' ..)) (amp_one ..) ?_ ?_ ?_
  · rw [Fintype.card_fin]; exact a₀.rank
  · apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact h'.trans (Nat.le_ceil _)
  · rw [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left a₀.rank (by positivity)).trans (h.trans (Nat.le_ceil _))
  · simp


end Rebox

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

structure WindowData (P : Finset ℂ) (F : StableField) (X : ℝ) extends Survey P F X where
  full : Full toSurvey
  control : Regime (multiples F toSurvey.mult) P toSurvey.chart.U toSurvey.shell
    toSurvey.center (amp 1500000 X) (Initial.budget X) 0
  small_set : (toSurvey.exceptSet.card:ℝ) ≤ big 0.002 X

theorem windows :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField},
      BlockData P F t → Nonempty (WindowData P F t) := by
  filter_upwards [survey,full_event,regime_event,Survey.except_small] with t hs hf hr he P F q
  obtain ⟨s⟩ := hs q
  exact ⟨s,hf s,hr s,he s⟩

namespace WindowData
variable (a₁ : WindowData P F X)

include a₁ in
theorem pos : 0 ≤ X := zero_le_one.trans a₁.large

theorem in_diff (hx : x ∈ P-P) : x ∈ multiples F a₁.mult := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hx
  exact (multiples F _).sub_mem (a₁.all_pt _ hu) (a₁.all_pt _ hv)

include a₁ in
theorem diff_field (hx : x ∈ P-P) : x ∈ F.K := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hx
  exact F.K.sub_mem (a₁.ctx.room.field hu) (a₁.ctx.room.field hv)

theorem mult_unit (hp : p₀ ∉ a₁.exceptSet) : Descent.step F (a₁.mult:ℂ) p₀ = 0 := by
  have hh : ¬prime p₀ ∣ a₁.mult :=
    fun h => hp ((a₁.except_iff _).mpr (h.trans a₁.mult_dvd))
  rw [step_nat p₀ a₁.mult_pos]
  have he := mt (natural_order p₀ a₁.mult_pos.ne').mp hh
  omega

theorem diff_step (hx : x ∈ P-P) (hn : x ≠ 0) (hp : p₀ ∉ a₁.exceptSet) :
    Descent.step F (dil a₁.mult x) p₀ = Descent.step F x p₀ := by
  rw [dil,step_mul (natCast_mem F.K _) (a₁.diff_field hx)
    (Nat.cast_ne_zero.mpr a₁.mult_pos.ne') hn,a₁.mult_unit hp,zero_add]

theorem natural (hx : x ∈ P-P) (hn : x ≠ 0) (hp : p₀ ∉ a₁.exceptSet) :
    0 ≤ Descent.step F x p₀ := by
  rw [← a₁.diff_step hx hn hp]
  exact step_ge (multiply_iff.mp (a₁.in_diff hx))
    (mul_ne_zero (Nat.cast_ne_zero.mpr a₁.mult_pos.ne') hn) _

abbrev test (I₀ : NZ F.K) := readAt a₁.toSurvey I₀

theorem test_zero (hs : ∀ p ∈ S₀, p ∉ a₁.exceptSet)
    (hx : x ∈ P-P) (hn : x ≠ 0) :
    a₁.test (packet S₀ m) x = 0 ↔ ∀ p ∈ S₀, (m:ℤ) ≤ Descent.step F x p := by
  change Signal.label F m S₀ (dil a₁.mult x) = 0 ↔ _
  rw [label_zero (multiply_iff.mp (a₁.in_diff hx))
    (mul_ne_zero (Nat.cast_ne_zero.mpr a₁.mult_pos.ne') hn)]
  exact forall_congr' fun p => forall_congr' fun hp => by rw [a₁.diff_step hx hn (hs _ hp)]

theorem test_eq (hs : ∀ p ∈ S₀, p ∉ a₁.exceptSet)
    (ht : s ∈ P ×ˢ P) (hn : vec s ≠ 0) :
    a₁.test (packet S₀ m) s.2 = a₁.test (packet S₀ m) s.1 ↔
      ∀ p ∈ S₀, (m:ℤ) ≤ Descent.step F (vec s) p := by
  obtain ⟨hx,hy⟩ := mem_product.mp ht
  rw [← sub_eq_zero,← (admits_read _ _).sub (a₁.all_pt _ hy) (a₁.all_pt _ hx)]
  exact a₁.test_zero hs (sub_mem_sub hy hx) hn

end WindowData


end Rebox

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

theorem class_estimate {α : Type*} [DecidableEq α] (f : ℂ → α)
    (hu : Small.PairUpper P E w₁ r₁) (he : D ⊆ E)
    (ht : 0 < T) (hr : T ≤ r₁) (hk : 1 ≤ K)
    (hh : ∀ s ∈ D, f s.1 = f s.2)
    (hc : ∀ U ⊆ P, (∀ x ∈ U, ∀ y ∈ U, f x = f y) → U.card*T ≤ K*P.card) :
    (D.card:ℝ) ≤ 2*w₁*K*P.card^2 * T⁻¹ := by
  rw [← div_eq_mul_inv,show 2*w₁*K*P.card^2 / T =
    2*w₁*P.card*(K*P.card/T) by ring]
  refine Orders.same_label f hu (Subset.refl P) he (he.trans (hu.off.trans (off_sub _))) hh
    (fun U hs h => (le_div_iff₀ ht).mpr (hc U hs h)) ?_
  exact (div_le_div_of_nonneg_left (by positivity) ht hr).trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hk) ht.le)

abbrev volumeLoss (X : ℝ) := Initial.budget X ^ 2

theorem loss_one (X : ℝ) : 1 ≤ volumeLoss X :=
  one_le_pow₀ (one_le_exp_iff.mpr (by positivity))

namespace WindowData
variable (a₁ : WindowData P F X)

theorem class_limit (hf : allowed a₁.toSurvey I₀) (hs : sizeI I₀ ≤ big 1400000 X)
    (hu : U ⊆ P) (hh : ∀ x ∈ U, ∀ y ∈ U, a₁.test I₀ x = a₁.test I₀ y) :
    U.card*sizeI I₀ ≤ volumeLoss X*P.card := by
  have h := a₁.control
  have he := h.good_pop (admits_read _ _) (a₁.full hf hs)
  rw [res_q] at he
  have hl := h.classes (admits_read _ _) hu hh
  have hb := h.pos
  calc
    _ ≤ U.card * (Initial.budget X * Signal.pop (a₁.test I₀) P) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = Initial.budget X * (U.card * Signal.pop (a₁.test I₀) P) := by ring
    _ ≤ Initial.budget X * (Initial.budget X * P.card) :=
      mul_le_mul_of_nonneg_left hl hb.le
    _ = _ := by unfold volumeLoss; ring

theorem difference_limit (hs : ∀ p ∈ T₀, p ∉ a₁.exceptSet)
    (ht : price T₀ ≤ exp (1400000*X))
    (hu : U ⊆ P-P) (hh : ∀ x ∈ U, x ≠ 0 ∧ ∀ p ∈ T₀, 1 ≤ Descent.step F x p) :
    (U.card:ℝ) ≤ volumeLoss X*P.card * exp (-price T₀) := by
  have he : sizeI (packet T₀ 1) = exp (price T₀) := by rw [packet_size,Nat.cast_one,one_mul]
  have hf := a₁.full (packet_valid hs 1) (he.le.trans (exp_le_exp.mpr ht))
  have h := a₁.control.displacements (admits_read _ _) hf hu
    (fun x hx => (a₁.test_zero hs (hu hx) (hh x hx).1).mpr (by simpa using (hh x hx).2))
  rw [res_q,he] at h
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  exact h

theorem packet_pairs (hu : Small.PairUpper P E w₁ (big 1100000 X))
    (hs : ∀ p ∈ T₀, p ∉ a₁.exceptSet) (ht : m*price T₀ ≤ exp (1100000*X))
    (he : D ⊆ E) (hh : ∀ s ∈ D, ∀ p ∈ T₀, (m:ℤ) ≤ Descent.step F (vec s) p) :
    (D.card:ℝ) ≤ 2*w₁*volumeLoss X*P.card^2 * exp (-(m*price T₀)) := by
  have hl : sizeI (packet T₀ m) ≤ big 1100000 X := by rw [packet_size]; exact exp_le_exp.mpr ht
  rw [exp_neg,← packet_size]
  refine class_estimate (a₁.test (packet T₀ m)) hu he (sizeI_pos _) hl (loss_one _) ?_
    (fun _ h => a₁.class_limit (packet_valid hs _) (hl.trans (big_mono a₁.pos (by norm_num))) h)
  intro s h
  have ho := hu.off (he h)
  have hn : vec s ≠ 0 := sub_ne_zero.mpr (mem_offDiag.mp ho).2.2.symm
  exact ((a₁.test_eq hs (off_sub _ ho) hn).mpr (hh s h)).symm

end WindowData


end Rebox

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

def strictBall (T : Finset (Place F.K)) (hz : z ∈ F.K) (hn : z ≠ 0) : AddSubgroup ℂ where
  carrier := {v | v ∈ F.K ∧ ∀ p ∈ T, Extra F z v p}
  zero_mem' := by
    refine ⟨F.K.zero_mem,fun p _ => ?_⟩
    change rates F 0 p < rates F z p
    have h0 : rates F 0 p = 0 := by
      rw [rates,show pick F 0 = 0 by simpa using pick_nat F 0,Valuation.map_zero]
    rw [h0]
    exact lt_of_le_of_ne zero_le (rates_ne hz hn _).symm
  add_mem' := by
    rintro x y ⟨hx,h₁⟩ ⟨hy,h₂⟩
    refine ⟨F.K.add_mem hx hy,fun p hp => ?_⟩
    unfold Extra rates
    rw [pick_add hx hy]
    exact ((val p).map_add ..).trans_lt (max_lt (h₁ p hp) (h₂ p hp))
  neg_mem' := by
    rintro x ⟨hx,h₁⟩
    have hh : pick F (-x) = -pick F x := by
      apply Subtype.ext
      rw [pick_spec (F.K.neg_mem hx),Subfield.coe_neg,pick_spec hx]
    refine ⟨F.K.neg_mem hx,fun p hp => ?_⟩
    unfold Extra rates
    rw [hh,Valuation.map_neg]
    exact h₁ _ hp

namespace WindowData
variable (a₁ : WindowData P F X) {o : Fin a₁.r}

theorem field_axis (o : Fin a₁.r) : a₁.chart.β o ∈ F.K := by
  have h := in_K (multiply_iff.mp (a₁.base_clear o))
  have hn : (a₁.baseDen:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr a₁.base_pos.ne'
  simpa [dil,mul_div_cancel_left₀ _ hn] using F.K.div_mem h (natCast_mem F.K a₁.baseDen)

theorem strict_limit (ht : Distinct T₀) (hn : n ≤ baseprod T₀) (hm : n ≤ a₁.chart.M o)
    (hu : U ⊆ P) (hh : ∀ x ∈ U, ∀ y ∈ U,
      x-y ∈ strictBall T₀ (a₁.field_axis o) (a₁.chart.proper.nonzero o)) :
    U.card*(n:ℝ) ≤ volumeLoss X*P.card := by
  have hv : Initial.budget X ≤ volumeLoss X := le_self_pow₀ a₁.control.cost (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _))
  have hb := growth_limit a₁.small a₁.doubling (m:=5) (n:=4) (by norm_num)
  rw [← mul_one (Initial.budget X * _)]
  refine le_trans (road_bound (z:=a₁.chart.β o) ?_ ?_) (mul_le_mul_of_nonneg_right hb zero_le_one)
  · intro x hx j hj
    have hj' := hj.le.trans hm
    have hs : (j:ℂ)*a₁.chart.β o ∈ a₁.chart.U := by
      rw [← a₁.chart.proper.image]
      refine mem_image.mpr ⟨Pi.single o (j:ℤ),mem_sides.mpr fun u => ?_, by simp [form_single]⟩
      rw [interval,mem_Icc,Pi.single_apply]
      split <;> subst_vars <;> omega
    obtain ⟨u,hu',v,hv,he⟩ := mem_sub.mp (a₁.chart.inside hs)
    rw [← he,← add_sub_assoc,show (5:ℕ) = 1 + 4 from rfl,add_nsmul,one_smul]
    exact sub_mem_sub (add_mem_add (hu hx) hu') hv
  intro w hw
  suffices (road U (a₁.chart.β o) w n).card ≤ 1 by exact_mod_cast this
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  have he := hh _ hi' _ hj'
  rw [show w - (i:ℂ)*a₁.chart.β o - (w - (j:ℂ)*a₁.chart.β o) =
    (j:ℂ)*a₁.chart.β o - (i:ℂ)*a₁.chart.β o by ring] at he
  let hz := strictBall T₀ (a₁.field_axis o) (a₁.chart.proper.nonzero o)
  have hj₀ : (j:ℂ)*a₁.chart.β o - (j:ℂ)*a₁.chart.β o ∈
      strictBall T₀ (a₁.field_axis o) (a₁.chart.proper.nonzero o) := by
    rw [sub_self]; exact hz.zero_mem
  exact (common_mod ht (fun p hp => extra_congr (F.K.mul_mem (natCast_mem F.K j)
    (a₁.field_axis o)) (a₁.field_axis o) (he.2 _ hp) (hj₀.2 _ hp))).eq_of_lt_of_lt
      ((mem_range.mp hi).trans_le hn) ((mem_range.mp hj).trans_le hn)

theorem strict_pairs (hu : Small.PairUpper P E w₁ (big 1100000 X))
    (ht : Distinct T₀) (hn : n ≤ baseprod T₀) (hm : n ≤ a₁.chart.M o)
    (hpos : 0 < n) (hr : (n:ℝ) ≤ big 1100000 X)
    (he : D ⊆ E) (hh : ∀ s ∈ D, ∀ p ∈ T₀, Extra F (a₁.chart.β o) (vec s) p) :
    (D.card:ℝ) ≤ 2*w₁*volumeLoss X*P.card^2 * (n:ℝ)⁻¹ := by
  let L := strictBall T₀ (a₁.field_axis o) (a₁.chart.proper.nonzero o)
  refine class_estimate (fun x => (x:ℂ ⧸ L)) hu he (Nat.cast_pos.mpr hpos) hr (loss_one _) ?_ ?_
  · intro s hs
    have h := mem_product.mp (off_sub _ (hu.off (he hs)))
    symm
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact ⟨F.K.sub_mem (a₁.ctx.room.field h.2) (a₁.ctx.room.field h.1),hh s hs⟩
  exact fun U h₁ h₂ => a₁.strict_limit ht hn hm h₁
    fun x hx y hy => QuotientAddGroup.eq_iff_sub_mem.mp (h₂ x hx y hy)

end WindowData

end Rebox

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

abbrev toll (w X : ℝ) (n : ℕ) := 2*w*volumeLoss X*n^2

theorem frequent_places (f : Segment → Place F.K → Prop) [∀ s, DecidablePred (f s)]
    (hz : 0 ≤ Z) (hi : ∀ p ∈ S₀, log (prime p) ≤ Z) (hw : 0 ≤ w₁)
    (he : ∀ s ∈ D, F.degree*k < (S₀.filter (f s)).card)
    (hc : ∀ T ⊆ S₀, T.card = k → Distinct T → ∀ B ⊆ D, (∀ s ∈ B, ∀ p ∈ T, f s p) →
      (B.card:ℝ) ≤ w₁*(baseprod T:ℝ)⁻¹) :
    (D.card:ℝ) ≤ w₁ * exp (exp 1 * ((12 + 8*log (Z+1))*F.degree) - k) := by
  let J := (S₀.powersetCard k).filter Distinct
  let g (p : Place F.K) := (prime p:ℝ)⁻¹
  have hj (T) (ht : T ∈ J) : T ⊆ S₀ ∧ T.card = k ∧ Distinct T := by
    have h := mem_filter.mp ht
    exact ⟨(mem_powersetCard.mp h.1).1,(mem_powersetCard.mp h.1).2,h.2⟩
  have hn := elementary_tail (T := S₀) (D := J) (f := g)
    (fun _ _ => by unfold g; positivity) (fun _ ht => ⟨(hj _ ht).1,(hj _ ht).2.1.ge⟩)
    (show (0:ℝ) ≤ 1 by norm_num)
  have hh : ∑ p ∈ S₀, g p ≤ (12+8*log (Z+1))*F.degree := Counting.prime_sum hz hi
  rw [mul_one] at hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hn.trans (exp_le_exp.mpr
    (sub_le_sub (mul_le_mul_of_nonneg_left hh (exp_pos _).le) le_rfl))) hw)
  rw [Finset.mul_sum]
  refine cover_sum (I := J) (fun s T => ∀ p ∈ T, f s p) ?_ _ ?_
  · intro s hs
    obtain ⟨T,ht,hk,hd⟩ := choose_distinct (he _ hs)
    exact ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ht.trans (filter_subset ..),hk⟩,hd⟩,
      fun p hp => (mem_filter.mp (ht hp)).2⟩
  intro T ht B hb he
  obtain ⟨hu,hk,hd⟩ := hj _ ht
  unfold g
  rw [← baseprod_inv]
  exact hc T hu hk hd B hb he

theorem norm_price (hs : ∀ p ∈ T₀, log (primeSize p) ≤ Z) :
    price T₀ ≤ T₀.card*Z := by
  exact (sum_le_sum hs).trans (by rw [sum_const,nsmul_eq_mul])

theorem by_rational (T₀ : Finset (Place F.K)) :
    exp (-price T₀) ≤ (baseprod T₀:ℝ)⁻¹ := by
  rw [baseprod_inv,exp_neg,price,Real.exp_sum,← prod_inv_distrib]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun p _ => by
    rw [exp_log (primeSize_pos _)]
    exact (inv_le_inv₀ (primeSize_pos _) (rat_pos _)).mpr (rat_size _)

theorem toll_nonneg (hw : 0 ≤ w₁) : 0 ≤ toll w₁ X n := by
  unfold toll volumeLoss
  positivity

abbrev highMark (X : ℝ) := exp (1000000*X)
abbrev lowMark (X : ℝ) := exp (0.025*X)

namespace WindowData
variable (a₁ : WindowData P F X) {o : Fin a₁.r}

def ordinary := (belowLog F.K (highMark X)).filter fun p =>
  p ∉ a₁.exceptSet ∧ log (primeSize p) ≤ highMark X

theorem ordinary_iff : p₀ ∈ a₁.ordinary ↔ p₀ ∉ a₁.exceptSet ∧ log (primeSize p₀) ≤ highMark X := by
  simp only [ordinary,mem_filter,belowLog_iff,and_iff_right_of_imp
    (fun h : p₀ ∉ a₁.exceptSet ∧ log (primeSize p₀) ≤ highMark X =>
      (Real.log_le_log (rat_pos _) (rat_size _)).trans h.2)]

def positive (x : ℂ) := a₁.ordinary.filter fun p => 1 ≤ Descent.step F x p

theorem many_positive (hu : Small.PairUpper P E w₁ (big 1100000 X)) (he : D ⊆ E)
    (hr : (k:ℝ) * highMark X ≤ exp (1100000*X))
    (hh : ∀ s ∈ D, F.degree*k < (a₁.positive (vec s)).card) :
    (D.card:ℝ) ≤ toll w₁ X P.card * exp (exp 1*((12+8*log (highMark X+1))*F.degree) - k) := by
  refine frequent_places (S₀:=a₁.ordinary) (fun s p => 1 ≤ Descent.step F (vec s) p)
    (exp_pos _).le (fun _ h => belowLog_iff.mp (mem_filter.mp h).1)
    (toll_nonneg hu.weight) hh ?_
  intro T ht hk _ B hb h
  have hp : price T ≤ exp (1100000*X) := (norm_price fun _ hm => (a₁.ordinary_iff.mp (ht hm)).2).trans
    (by rw [hk]; exact hr)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (by_rational T) (toll_nonneg hu.weight))
  simpa using a₁.packet_pairs (m:=1) hu (T₀:=T) (fun _ hm => (a₁.ordinary_iff.mp (ht hm)).1)
    (by simpa using hp) (hb.trans he) (by simpa using h)

theorem many_strict (hu : Small.PairUpper P E w₁ (big 1100000 X)) (he : D ⊆ E)
    (hm : big 0.05 X ≤ a₁.chart.M o) (hr : (k:ℝ)*lowMark X ≤ exp (0.05*X))
    (hh : ∀ s ∈ D, F.degree*k < (excesses F (lowMark X) (a₁.chart.β o) (vec s)).card) :
    (D.card:ℝ) ≤ toll w₁ X P.card * exp (exp 1*((12+8*log (highMark X+1))*F.degree) - k) := by
  have hl : lowMark X ≤ highMark X := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by norm_num) a₁.pos)
  refine frequent_places (S₀:=belowLog F.K (lowMark X)) (fun s p => Extra F (a₁.chart.β o) (vec s) p)
    (exp_pos _).le (fun _ h => (belowLog_iff.mp h).trans hl) (toll_nonneg hu.weight) hh ?_
  intro T ht hk hd B hb h
  have hn : (baseprod T:ℝ) ≤ big 0.05 X :=
    (baseprod_le (fun _ h => belowLog_iff.mp (ht h))).trans (by rw [hk]; exact exp_le_exp.mpr hr)
  exact a₁.strict_pairs hu hd le_rfl (Nat.cast_le.mp (hn.trans hm)) (baseprod_pos _)
    (hn.trans (big_mono a₁.pos (by norm_num))) (hb.trans he) h

end WindowData

end Rebox

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
