module

public import Erdos89.BandInduction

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

theorem far_tally (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I J : Finset (Place F.K)), Mild sh → Half F (tests sh) I → J ⊆ fringe sh →
      (∀ p ∈ J, log (prime p) ≤ frontier b (b-0.001) X) →
      tally F J (accepted F I P) ≤ (0.002*X+14) * passingRate I * (P.card:ℝ)^2 := by
  filter_upwards [mixed_tally b (d := b-0.002) (by linarith),eventually_ge_atTop 100]
    with X h hx P F sh I J hm ht hj hh
  have hi := (tests_fit sh).mono ht.sub
  have hk := (fringe_range sh).mono hj
  have hv := hm.interval (I := J) hk.late (a := b-0.002) (d := b) (by linarith)
    (by linarith) (fun _ hp => ⟨(mem_fringe.mp (hj hp)).2.1.le,hk.upper _ hp⟩)
  rw [show b-(b-0.002) = 0.002 by ring] at hv
  have hf : frontier b (b-0.001) X ≤ frontier b (b-0.002+0.0003) X :=
    frontier_anti sh.xp (by linarith)
  refine (h P F sh I J hi hj hi.upper (fun _ hp => (hh _ hp).trans hf)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  linarith only [(half_pass hm ht hx).1,mul_le_mul_of_nonneg_right hv (pass_pos I).le]

theorem fringe_tally (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I : Finset (Place F.K)), Mild sh → Half F (tests sh) I →
      tally F (fringe sh) (accepted F I P) ≤ 0.005*X * passingRate I * (P.card:ℝ)^2 := by
  obtain ⟨C,hc⟩ := close_tally hb
  unfold NearEstimate at hc
  filter_upwards [hc,far_tally hb,eventually_ge_atTop ((14+C)/0.003)]
    with X hh ht hx P F sh I hm hi
  let r := fun p : Place F.K => log (prime p) ≤ frontier b (b-0.001) X
  have hu := hh P F sh I ((fringe sh).filter (fun p => ¬ r p)) hm hi (filter_subset ..)
    (fun _ hp => le_of_not_ge (mem_filter.mp hp).2)
  have hv := ht P F sh I ((fringe sh).filter r) hm hi (filter_subset ..)
    (fun _ hp => (mem_filter.mp hp).2)
  rw [tally_split F (fringe sh) _ r]
  refine (add_le_add hv hu).trans ?_
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [(div_le_iff₀ (by norm_num : (0:ℝ) < 0.003)).mp hx]) (pass_pos _).le) (sq_nonneg _)

def sparse_tail (sh : Scene P F b X) (s : Segment) :=
  ((markedAt F (fringe sh) s).card:ℝ) ≤ 0.02*X

theorem fringe_discard (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I : Finset (Place F.K)), Mild sh → Half F (tests sh) I →
      ∀ D ⊆ accepted F I P, (∀ s ∈ D, ¬ sparse_tail sh s) →
        (D.card:ℝ) ≤ 0.25 * passingRate I * (P.card:ℝ)^2 := by
  filter_upwards [fringe_tally hb] with X ht P F sh I hm hi D hd he
  have hh := (tally_mono hd).trans (ht P F sh I hm hi)
  apply le_of_mul_le_mul_right _ (mul_pos (by norm_num : (0:ℝ) < 0.02)
    (zero_lt_one.trans_le sh.pos))
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (b := tally F (fringe sh) D) ?_ (hh.trans_eq (by ring))
  exact sum_le_sum (fun _ h => le_of_not_ge (he _ h))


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

structure Retained (sh : Scene P F b X) (I : Finset (Place F.K)) (E : Finset Segment) : Prop where
  side : Half F (tests sh) I
  good : Anchored sh E
  pass : ∀ s ∈ E, passes F I s
  few : ∀ s ∈ E, sparse_tail sh s

theorem retain (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X), Mild sh →
      ∃ (I : Finset (Place F.K)) (E : Finset Segment), Retained sh I E ∧
        Choices P (accepted F I P) E b X (passingRate I) := by
  filter_upwards [chosen_side hb,passing_choices hb,fringe_discard hb]
    with X hc hp hf P F sh h
  obtain ⟨I,D,hi,hd,hm⟩ := hc P F sh h
  let A := accepted F I P
  let E := (A ∩ D).filter (sparse_tail sh)
  have hs : E ⊆ A := (filter_subset ..).trans inter_subset_left
  have ht : E ⊆ D := (filter_subset ..).trans inter_subset_right
  refine ⟨I,E,⟨hi,hd.mono ht,fun _ h => (survives_iff.mp (hs h)).2,
    fun _ h => (mem_filter.mp h).2⟩,hp P F sh I h hi E hs ?_⟩
  have hl : (0.1:ℝ)*passingRate I*(P.card:ℝ)^2 + 0.25*passingRate I*(P.card:ℝ)^2 ≤
      0.7*passingRate I*(P.card:ℝ)^2 := by
    linarith only [mul_nonneg (pass_pos I).le (sq_nonneg (P.card:ℝ))]
  refine le_trans ?_ hl
  refine either_count (fun s => s ∉ D) (fun s => ¬ sparse_tail sh s)
    ?_ (fun B hb => hf P F sh I h hi B (hb.trans sdiff_subset)) ?_
  · intro B hb he
    have hB : B ⊆ A \ D := fun _ ht =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp (hb ht)).1,he _ ht⟩
    exact (Nat.cast_le.mpr (card_le_card hB)).trans hm
  intro s h
  obtain ⟨hu,hv⟩ := mem_sdiff.mp h
  by_contra! h
  exact hv (mem_filter.mpr ⟨mem_inter.mpr ⟨hu,h.1⟩,h.2⟩)

theorem Retained.checked (h : Retained s₀ I E) (hc : c ∈ comparisons E lengthOf) :
    Checked s₀ c := by
  obtain ⟨hl,hr,_⟩ := mem_comparisons.mp hc
  exact ⟨h.good.all hc,(h.good.safe _ hl).clean,(h.good.safe _ hr).clean⟩

theorem Checked.pair_order (h : Checked s₀ c) (p : Place F.K) :
    step F (vec c.1) p + step F (vec c.1) (F.mirror.act p) =
    step F (vec c.2) p + step F (vec c.2) (F.mirror.act p) := by
  have hr := reverse_order s₀.nonreal (rot_in s₀ h.pair) (Motion.unit h.pair) p
  rw [rot_order s₀ h.pair,rot_order s₀ h.pair] at hr
  omega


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

def tint (sh : Scene P F b X) (s : Segment) :=
  (lengthOf s,markedAt F (fringe sh) s)

theorem tint_sub :
    comparisons E (tint s₀) ⊆ comparisons E lengthOf := by
  intro c hc
  obtain ⟨hl,hr,he⟩ := mem_comparisons.mp hc
  exact mem_comparisons.mpr ⟨hl,hr,congrArg Prod.fst he⟩

theorem Checked.down (h : Checked s₀ c)
    (hn : step F (rotation c) p₀ < 0) :
    p₀ ∈ supp F (vec c.1) ∧ F.mirror.act p₀ ∈ supp F (vec c.2) ∧ F.mirror.act p₀ ≠ p₀ := by
  have hh := reverse_order s₀.nonreal (rot_in s₀ h.pair) (Motion.unit h.pair) p₀
  have he : F.mirror.act p₀ ≠ p₀ := by
    intro hp
    rw [hp] at hh
    omega
  rw [rot_order s₀ h.pair] at hn
  rw [rot_order s₀ h.pair,rot_order s₀ h.pair] at hh
  have hx := step_ge h.src.integral h.src.nz (F.mirror.act p₀)
  have hy := step_ge h.dst.integral h.dst.nz p₀
  exact ⟨(mem_supp h.src.integral h.src.nz).mpr (by omega),
    (mem_supp h.dst.integral h.dst.nz).mpr (by omega),he⟩

theorem Retained.nonneg (h : Retained s₀ I E) (hc : c ∈ comparisons E (tint s₀))
    (hp : ¬ Records s₀ (exp X) p₀) : 0 ≤ step F (rotation c) p₀ := by
  have hl := tint_sub hc
  have hh := h.checked hl
  obtain ⟨h₁,h₂,hc'⟩ := mem_comparisons.mp hc
  by_contra! hn
  obtain ⟨hs,ht,he⟩ := hh.down hn
  have ho : Outer s₀ p₀ := fun hr => hp (record_mono s₀
    (exp_le_exp.mpr (mul_le_of_le_one_left s₀.xp (by norm_num))) hr)
  have ha := (agrees_iff s₀ (h.good.off h₁)).mpr hs
  have hb := (agrees_iff s₀ (h.good.off h₂)).mpr ht
  have hh' : Late s₀ p₀ := ⟨hp,(ho.good hh.src hs).degree⟩
  by_cases hq : log (prime p₀) ≤ edge b X
  · have hu := mem_tests.mpr ⟨hq,hh',he⟩
    have hv := h.side.other hu (fun hi => h.pass _ h₁ _ hi ha)
    exact h.pass _ h₂ _ hv hb
  have hu : (prime p₀:ℝ) ≤ cutoff 0.07 X P.card := by
    by_contra! hx
    rw [rot_order s₀ hh.pair,h.good.common _ hl _ ho hx] at hn
    omega
  have hr : p₀ ∈ markedAt F (fringe s₀) c.1 :=
    mem_filter.mpr ⟨mem_fringe.mpr ⟨hh',lt_of_not_ge hq,hu⟩,ha⟩
  have hk : markedAt F (fringe s₀) c.1 = markedAt F (fringe s₀) c.2 := congrArg Prod.snd hc'
  rw [hk] at hr
  have hf := (agrees_iff s₀ (h.good.off h₂)).mp (mem_filter.mp hr).2
  exact he.symm (ho.unique hh.dst hf ht (mirror_prime F p₀).symm)

theorem Retained.fixed (h : Retained s₀ I E) (hc : c ∈ comparisons E (tint s₀))
    (hp : ¬ Records s₀ (exp X) p₀) : step F (rotation c) p₀ = 0 := by
  have h₁ := h.nonneg hc hp
  have h₂ := h.nonneg (p₀ := F.mirror.act p₀) hc (fun he => hp ((record_flip _).mp he))
  have hr := (h.checked (tint_sub hc)).pair
  rw [reverse_order s₀.nonreal (rot_in s₀ hr) (Motion.unit hr)] at h₂
  omega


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

theorem fringe_mirror (h : p₀ ∈ fringe s₀) : F.mirror.act p₀ ∈ fringe s₀ := by
  obtain ⟨hh,hl,hu⟩ := mem_fringe.mp h
  exact mem_fringe.mpr ⟨hh.mirror,by rw [mirror_prime];exact hl,by rw [mirror_prime];exact hu⟩

def possible (sh : Scene P F b X) (s : Segment) :=
  markedAt F (fringe sh) s ∪ (markedAt F (fringe sh) s).image F.mirror.act

theorem possible_card (h : sparse_tail s₀ s) :
    ((possible s₀ s).powerset.card:ℝ) ≤ exp (0.04 * X) := by
  have hs : ((possible s₀ s).card:ℝ) ≤ 0.04 * X := by
    have ht := card_union_le (markedAt F (fringe s₀) s) ((markedAt F (fringe s₀) s).image F.mirror.act)
    refine (Nat.cast_le.mpr (ht.trans (Nat.add_le_add_left card_image_le _))).trans ?_
    rw [Nat.cast_add]
    unfold sparse_tail at h
    linarith only [h]
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith [add_one_le_exp 1] : (2:ℝ) ≤ exp 1) _) ?_
  rw [← exp_nat_mul,mul_one]; exact exp_le_exp.mpr hs

theorem Checked.possible (h : Checked s₀ c) :
    markedAt F (fringe s₀) c.1 ⊆ Initial.possible s₀ c.2 := by
  intro p hp
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  obtain ⟨hl,hr,_⟩ := mem_comparisons.mp h.pair
  have hx := (agrees_iff s₀ hl).mp hb
  have ht := (mem_supp h.src.integral h.src.nz).mp hx
  have hh := h.pair_order p
  have hs := step_ge h.src.integral h.src.nz (F.mirror.act p)
  by_cases hu : 1 ≤ step F (vec c.2) p
  · exact mem_union_left _ (mem_filter.mpr ⟨ha,(agrees_iff s₀ hr).mpr
      ((mem_supp h.dst.integral h.dst.nz).mpr hu)⟩)
  have hv := (mem_supp (p₀ := F.mirror.act p) h.dst.integral h.dst.nz).mpr (by omega)
  exact mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr
    ⟨fringe_mirror ha,(agrees_iff s₀ hr).mpr hv⟩,F.mirror.inv p⟩)

theorem Retained.colors (h : Retained s₀ I E) :
    ((E.image (tint s₀)).card:ℝ) ≤ distinctDistances P * exp (0.04*X) := by
  have ht : ((E.image lengthOf).card:ℝ) ≤ distinctDistances P :=
    Nat.cast_le.mpr (card_le_card (image_mono _ h.good.off))
  refine image_by (tint s₀) ht (exp_pos _).le ?_
  intro D hd he
  rcases D.eq_empty_or_nonempty with hh|⟨s,hs⟩
  · rw [hh,image_empty,card_empty,Nat.cast_zero]; exact (exp_pos _).le
  have hm : D.image (tint s₀) ⊆
      (possible s₀ s).powerset.image (fun T => (lengthOf s,T)) := by
    intro v hv
    obtain ⟨t,hT,rfl⟩ := mem_image.mp hv
    have hc : (t,s) ∈ comparisons E lengthOf := mem_comparisons.mpr ⟨hd hT,hd hs,he _ hT _ hs⟩
    exact mem_image.mpr ⟨_,mem_powerset.mpr (h.checked hc).possible,
      Prod.ext (he _ hs _ hT) rfl⟩
  exact le_trans (Nat.cast_le.mpr ((card_le_card hm).trans card_image_le))
    (possible_card (h.few _ (hd hs)))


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

theorem small_discriminant (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (_ : Scene P F b X),
      delta F.K ≤ exp (0.8*X) → Bounds.Yields P F X (1/20) := by
  filter_upwards [color_box b,retain hb,mild_field,fixed_list] with X hc hr hm hl P F sh hd
  obtain ⟨I,E,h,h'⟩ := hr P F sh (hm P F b sh hd)
  let col := tint sh
  have ht : ∀ c ∈ comparisons E col, Checked sh c :=
    fun _ hh => h.checked (tint_sub hh)
  have ha := hl _ _ _ sh _ ht (fun _ hh _ hp => h.fixed hh hp)
  refine hc P F sh _ _ _ h' _ inferInstance col (comparisons E col)
    ⟨h.colors,ht,ha,?_⟩
  rw [sdiff_self]
  change ((∅ : Finset Comparison).card:ℝ) ≤ _
  rw [card_empty,Nat.cast_zero]
  exact mul_nonneg (mul_nonneg (pass_pos _).le (exp_pos _).le) (by positivity)

/-- The two discriminant ranges give a common fraction of the initial point set. -/
theorem initial_box (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (_ : Scene P F b X),
      Bounds.Yields P F X (1/20) := by
  filter_upwards [small_discriminant hb,large_discriminant b] with X hs hl P F sh
  exact (le_total (delta F.K) (exp (0.8*X))).elim (hs P F sh) (hl P F sh)


end Initial

end Signal
end Erdos89.Rotation

end
