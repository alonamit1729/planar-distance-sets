module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.SampleEstimate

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

def edge (b X : ℝ) := exp ((b-0.002)*X)

structure Windowed (sh : Scene P F b X) (I : Finset (Place F.K)) : Prop where
  late : ∀ p ∈ I, Late sh p
  upper : ∀ p ∈ I, log (prime p) ≤ edge b X

theorem Windowed.mono (h : Windowed s₀ I) (hs : J ⊆ I) : Windowed s₀ J :=
  ⟨fun _ hp => h.late _ (hs hp),fun _ hp => h.upper _ (hs hp)⟩

theorem Windowed.range (h : Windowed s₀ I) : RangeSet s₀ I :=
  ⟨h.late,fun _ hp => (h.upper _ hp).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) s₀.xp))⟩

theorem price_le (sh : Scene P F b X) (hd : ∀ p ∈ I, Late sh p)
    (hz : ∀ p ∈ I, log (prime p) ≤ Z) : price I ≤ I.card * Z := by
  rw [price,← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun p hp => by rw [primeSize,(hd p hp).degree]; exact hz _ hp

theorem Scene.log_down (sh : Scene P F b X) :
    exp (b*X) = log 2 + log P.card := by
  rw [← sh.log_size,L,log_mul (by norm_num) sh.np.ne']

theorem Scene.cutoff_pos (sh : Scene P F b X) (a : ℝ) : 0 < cutoff a X P.card :=
  mul_pos sh.np (dust_pos ..)

theorem Scene.cutoff_log (sh : Scene P F b X) (a : ℝ) :
    log (cutoff a X P.card) = exp (b*X) - log 2 - exp ((a+0.008)*X) := by
  rw [cutoff,log_mul sh.np.ne' (dust_pos ..).ne',dust,log_exp,sh.log_down]
  ring

theorem window_price (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I : Finset (Place F.K)), Windowed sh I → Samples sh I I (noExtra F.K) := by
  have ht : ∀ᶠ X : ℝ in atTop, exp (0.0002*X)*edge b X + log 2 +
      exp ((0.5+0.008)*X) ≤ exp (b*X) := by
    unfold edge; with_reducible bounded_rate
    constructor <;> first | constructor <;> linarith | linarith
  filter_upwards [ht,depth_bounds] with X hh hd P F sh I hi
  have ha : ∀ A ∈ noExtra F.K, A = ∅ := fun _ h => mem_singleton.mp h
  refine ⟨hi.range,Subset.rfl,fun _ h => by rw [ha _ h]; exact empty_subset _,
    fun _ h => by rw [ha _ h]; simp,fun _ h => by rw [ha _ h]; simp,?_⟩
  intro A hA B hB h
  have he := hi.mono hB
  have hy := (price_le sh he.late he.upper).trans
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr h).trans hd.2) (exp_pos _).le)
  rw [ha _ hA,show price (∅:Finset (Place F.K)) = 0 from sum_empty,
    zero_add,← le_log_iff_exp_le (sh.cutoff_pos _),sh.cutoff_log]
  linarith only [hy,hh]


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

structure Mild (sh : Scene P F b X) : Prop where
  disc : delta F.K ≤ exp (0.8*X)
  low : PrimeMass.threshold F (exp (0.8*X)) ≤ exp X

theorem mild_field :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : Scene P F b X),
      delta F.K ≤ exp (0.8*X) → Mild sh := by
  have ht : ∀ᶠ X in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.00001*X) →
      PrimeMass.threshold F (exp (0.8*X)) ≤ exp (1*X) := by
    apply uniform_field (by norm_num)
    intro F hf
    unfold PrimeMass.threshold PrimeMass.allowance PrimeMass.height
    with_reducible bounded_rate
  filter_upwards [ht] with X h P F b sh hd
  exact ⟨hd,by simpa only [one_mul] using h F sh.deg⟩

theorem Mild.interval (hd : Mild s₀) (h : ∀ p ∈ I, Late s₀ p)
    (ha : 1 ≤ a) (he : a ≤ d)
    (hv : ∀ p ∈ I, exp (a*X) ≤ log (prime p) ∧ log (prime p) ≤ exp (d*X)) :
    volume I ≤ (d-a)*X + 13 := by
  have hx := s₀.xp
  have hl : exp X ≤ exp (a*X) :=
    exp_le_exp.mpr (le_mul_of_one_le_left hx ha)
  have ht : exp (a*X) ≤ exp (d*X) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right he hx)
  have hp : ∀ p ∈ I, exp (a*X) ≤ log (primeSize p) ∧ log (primeSize p) ≤ exp (d*X) := by
    intro p h'
    rw [primeSize,(h p h').degree]; exact hv _ h'
  have hm := PrimeMass.mertens (F := F) hd.disc
    ((one_le_exp_iff.mpr hx).trans hl) (hd.low.trans hl) ht hp
  rw [← exp_sub,log_exp,← sub_mul] at hm
  simpa only [volume,chance,one_div] using hm

theorem Mild.total (hd : Mild s₀) (h : RangeSet s₀ I) :
    volume I ≤ (b-1)*X + 13 := by
  refine hd.interval h.late le_rfl (by linarith [s₀.large]) (fun p hp => ?_)
  rw [one_mul]; exact ⟨(h.late _ hp).lower.le,h.upper _ hp⟩

def passingRate (I : Finset (Place L₀)) := exp (-volume I)

theorem pass_pos (I : Finset (Place L₀)) : 0 < passingRate I := exp_pos _

theorem pass_le (I : Finset (Place L₀)) : passingRate I ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (volume_nonneg _))

theorem pass_mono (h : I ⊆ J) : passingRate J ≤ passingRate I :=
  exp_le_exp.mpr (neg_le_neg (volume_mono h))


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

theorem Late.mirror (h : Late s₀ p₀) : Late s₀ (F.mirror.act p₀) := by
  refine ⟨fun he => h.away ((record_flip _).mp he),?_⟩
  have hh := F.mirror.size p₀
  rw [primeSize,primeSize,Nat.cast_inj] at hh
  rw [hh,mirror_prime,h.degree]

def tests (sh : Scene P F b X) :=
  (belowLog F.K (edge b X)).filter fun p => Late sh p ∧ F.mirror.act p ≠ p

theorem mem_tests :
    p₀ ∈ tests s₀ ↔ log (prime p₀) ≤ edge b X ∧ Late s₀ p₀ ∧ F.mirror.act p₀ ≠ p₀ := by
  rw [tests,mem_filter,belowLog_iff]

theorem tests_fit (sh : Scene P F b X) : Windowed sh (tests sh) :=
  ⟨fun _ h => (mem_tests.mp h).2.1,fun _ h => (mem_tests.mp h).1⟩

structure Paired (F : StableField) (I : Finset (Place F.K)) : Prop where
  stable : ∀ p ∈ I, F.mirror.act p ∈ I
  moved : ∀ p ∈ I, F.mirror.act p ≠ p

theorem tests_paired (sh : Scene P F b X) : Paired F (tests sh) := by
  refine ⟨?_,fun _ h => (mem_tests.mp h).2.2⟩
  intro p hp
  obtain ⟨hl,hh,he⟩ := mem_tests.mp hp
  rw [mem_tests,mirror_prime,F.mirror.inv]
  exact ⟨hl,hh.mirror,Ne.symm he⟩

structure Half (F : StableField) (J I : Finset (Place F.K)) : Prop where
  separate : Disjoint I (I.image F.mirror.act)
  full : J = I ∪ I.image F.mirror.act

theorem Half.sub (h : Half F J I) : I ⊆ J := h.full ▸ subset_union_left

theorem Half.other (h : Half F J I) (hp : p₀ ∈ J) (hn : p₀ ∉ I) : F.mirror.act p₀ ∈ I := by
  rw [h.full] at hp
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ((mem_union.mp hp).resolve_left hn)
  rwa [F.mirror.inv]

theorem volume_mirror (F : StableField) (I : Finset (Place F.K)) :
    volume (I.image F.mirror.act) = volume I := by
  rw [volume,sum_image F.mirror.inv.injective.injOn]
  exact sum_congr rfl fun _ _ => by rw [chance,F.mirror.size];rfl

theorem Half.balance (h : Half F J I) : volume J = 2*volume I := by
  rw [h.full,volume,sum_union h.separate]
  change volume I + volume (I.image F.mirror.act) = _
  rw [volume_mirror,two_mul]

/-- The passing rate with a margin `exp (0.01*X)` over `half_pass`. -/
theorem half_pass_strong (h : Mild s₀) (ht : Half F (tests s₀) I) (hx : 100 ≤ X) :
    exp (0.41*X) ≤ passingRate I * √(L P.card) := by
  have hl := h.total (tests_fit s₀).range
  rw [ht.balance] at hl
  rw [s₀.sqrt_size,passingRate,← exp_add,exp_le_exp]
  linarith

theorem half_pass (h : Mild s₀) (ht : Half F (tests s₀) I) (hx : 100 ≤ X) :
    exp (-(b/2)*X) ≤ passingRate I ∧
    exp (0.4*X) ≤ passingRate I * √(L P.card) := by
  have hl := h.total (tests_fit s₀).range
  rw [ht.balance] at hl
  rw [s₀.sqrt_size,passingRate,← exp_add,exp_le_exp,exp_le_exp]
  constructor <;> linarith


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

def passes (F : StableField) (I : Finset (Place F.K)) (s : Segment) :=
  ∀ p ∈ I, ¬ agrees F s p

def survivors (F : StableField) (I : Finset (Place F.K)) (D : Finset Segment) :=
  D.filter (passes F I)

theorem passes_iff : passes F I s ↔ markedAt F I s = ∅ := by
  rw [passes,markedAt,filter_eq_empty_iff]

theorem passes_mono (h : passes F I s) (hs : J ⊆ I) : passes F J s :=
  fun _ hh => h _ (hs hh)

theorem survives_iff : s ∈ survivors F I D ↔ s ∈ D ∧ passes F I s := mem_filter

theorem pass_indicator (F : StableField) (I : Finset (Place F.K)) (s : Segment) :
    (0:ℝ)^(markedAt F I s).card = if passes F I s then 1 else 0 := by
  by_cases h : passes F I s
  · rw [if_pos h,passes_iff.mp h,card_empty,pow_zero]
  rw [if_neg h,zero_pow (fun he => h (passes_iff.mpr (card_eq_zero.mp he)))]

theorem pass_count (F : StableField) (I : Finset (Place F.K)) (U V : Finset ℂ) :
    totalWeight F I (noExtra F.K) U V 0 = ((survivors F I (U ×ˢ V)).card:ℝ) := by
  simp only [totalWeight,weight_empty,one_mul,pass_indicator,sum_boole,survivors]

theorem weighted_pass (F : StableField) (I J : Finset (Place F.K)) (U V : Finset ℂ) :
    totalWeight F I (J.image fun p => {p}) U V 0 =
      ∑ s ∈ survivors F I (U ×ˢ V), ((markedAt F J s).card:ℝ) := by
  simp only [totalWeight,weight_single,pass_indicator,mul_ite,mul_one,mul_zero,survivors,sum_filter]

theorem pass_estimate (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I : Finset (Place F.K)), Windowed sh I → ∀ U ⊆ P, ∀ V ⊆ P,
      |((survivors F I (U ×ˢ V)).card:ℝ) - (U.card:ℝ)*V.card*passingRate I| ≤
        dust 0.35 X * (P.card:ℝ)^2 + (U.card:ℝ)*V.card*dust 0.00007 X := by
  filter_upwards [sample_estimate b,window_price hb] with X h hh P F sh I hi U hu V hv
  have ht := h _ _ sh _ _ _ (hh _ _ sh I hi) U hu V hv 0 (by simp)
  rw [pass_count,main_empty,mul_one,sub_zero,one_mul] at ht
  exact ht

theorem pass_rect (F : StableField) (I : Finset (Place F.K)) (hu : U ⊆ P) (hv : V ⊆ P) :
    Passing.hits (survivors F I (P ×ˢ P)) (U ×ˢ V) =
      ((survivors F I (U ×ˢ V)).card:ℝ) := by
  have ht := product_subset_product hu hv
  unfold Passing.hits
  congr 2
  ext x
  simp only [mem_inter,survives_iff]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ht h.1,h.2⟩,h.1⟩⟩


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

theorem relative_dust (ha : 0 < a) (b : ℝ) (hc : 0 < C) :
    ∀ᶠ X in atTop, dust a X ≤ C * exp (-b*X) := by
  have hr : ∀ᶠ X : ℝ in atTop, (-log C) + b*X ≤ exp (a*X) := by
    with_reducible bounded_rate
    all_goals exact ha
  filter_upwards [hr] with X h
  rw [← exp_log hc,← exp_add,dust,exp_le_exp]
  linarith

theorem pass_budget (b : ℝ) :
    ∀ᶠ X in atTop, ∀ ω : ℝ, exp (-(b/2)*X) ≤ ω →
      dust 0.35 X ≤ (ω*(Bounds.error X * Bounds.error X))^2 ∧
      dust 0.35 X ≤ ω/20 ∧ dust 0.00007 X ≤ ω/20 ∧ 1 ≤ ω*big 0.11 X := by
  have hh : ∀ᶠ X : ℝ in atTop, b*X + 4*exp (0.27*X) ≤ exp (0.35*X) := by
    with_reducible bounded_rate
  filter_upwards [hh,relative_dust (a := 0.00007) (C := 1/20) (by norm_num)
    (b/2) (by norm_num),eventually_ge_atTop 0] with X hx hs hX ω h
  have ht : dust 0.00007 X ≤ ω/20 := by linarith only [h,hs]
  refine ⟨?_,(dust_anti hX (by norm_num)).trans ht,ht,?_⟩
  · have he : 0 ≤ Bounds.error X := (exp_pos _).le
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right h (mul_self_nonneg (Bounds.error X))) 2)
    unfold Bounds.error dust
    rw [sq,← exp_add,← exp_add,← exp_add,exp_le_exp]
    linarith
  have ha : dust 0.11 X ≤ ω := (dust_anti hX (by norm_num)).trans
    (ht.trans (by linarith [exp_pos (-(b/2)*X)]))
  rw [dust_inv] at ha
  exact (inv_le_iff_one_le_mul₀ (big_pos' ..)).mp ha

theorem upper_rect {A N B R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hω : 0 ≤ ω) (hε : 0 ≤ ε) (hr : R ≤ A*B)
    (hc : R ≤ A*B*ω + ((ω*ε)^2*N^2 + A*B*(ω/20))) :
    R ≤ ω * (2*A*B + ε*N*(A+B)) := by
  by_cases hh : ω*ε*N ≤ A
  · have ht := mul_le_mul_of_nonneg_left hh (mul_nonneg (mul_nonneg hω hε) hN)
    linarith only [hc,ht,mul_nonneg (mul_nonneg hA hB) hω,
      mul_nonneg (mul_nonneg (mul_nonneg hω hε) hN) hB]
  linarith only [hr,mul_le_mul_of_nonneg_right (le_of_not_ge hh) hB,
    mul_nonneg (mul_nonneg hA hB) hω,mul_nonneg (mul_nonneg (mul_nonneg hω hε) hN) hA]


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

def accepted (F : StableField) (I : Finset (Place F.K)) (P : Finset ℂ) :=
  survivors F I (P ×ˢ P)

theorem pass_regular (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I : Finset (Place F.K)), Mild sh → Half F (tests sh) I →
       Bounds.coarse P (accepted F I P) (passingRate I) 2 X ∧
       Bounds.fine P (accepted F I P) (passingRate I) X ∧
       0.9 * passingRate I * (P.card:ℝ)^2 ≤ (accepted F I P).card := by
  filter_upwards [pass_budget b,pass_estimate hb,eventually_ge_atTop 100]
    with X hh hs hx P F sh I hm ht
  have hp := (half_pass hm ht hx).1
  obtain ⟨he,hd,hl,hg⟩ := hh _ hp
  have h := hs P F sh I ((tests_fit sh).mono ht.sub)
  refine ⟨?_,trivial_pass P _ hg (exp_pos _).le (pass_pos _).le,?_⟩
  · intro U hu V hv
    rw [accepted,pass_rect _ _ hu hv]
    have hj : ((survivors F I (U ×ˢ V)).card:ℝ) ≤ (U.card:ℝ)*V.card := by
      rw [← Nat.cast_mul,← card_product]
      exact Nat.cast_le.mpr (card_le_card (filter_subset ..))
    refine upper_rect (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (pass_pos _).le
      (mul_self_nonneg _) hj ?_
    have hc := (le_abs_self _).trans (h U hu V hv)
    linarith only [hc,mul_le_mul_of_nonneg_right he (sq_nonneg (P.card:ℝ)),
      mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (U.card:ℝ)*V.card)]
  have hr := (abs_sub_le_iff.mp (h P Subset.rfl P Subset.rfl)).2
  unfold accepted
  linarith only [hr,mul_le_mul_of_nonneg_right hd (sq_nonneg (P.card:ℝ)),
    mul_le_mul_of_nonneg_right hl (sq_nonneg (P.card:ℝ))]

theorem passing_choices (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I : Finset (Place F.K)), Mild sh → Half F (tests sh) I →
      ∀ E ⊆ accepted F I P, ((accepted F I P \ E).card:ℝ) ≤
        0.7 * passingRate I * (P.card:ℝ)^2 → Choices P (accepted F I P) E b X (passingRate I) := by
  filter_upwards [pass_regular hb,eventually_ge_atTop 100] with X hh hx P F sh I hm ht E he hl
  obtain ⟨ha,hb',hc⟩ := hh P F sh I hm ht
  have hp := half_pass hm ht hx
  refine ⟨le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) sh.xp)) hp.1,
    hp.2,filter_subset ..,he,ha,hb',?_,half_pass_strong hm ht hx⟩
  have hr := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card he)
  rw [Nat.cast_add] at hr
  linarith only [hr,hc,hl]


end Initial

end Signal
end Erdos89.Rotation

end
