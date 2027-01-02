module

public import Erdos89.DefectCost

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

theorem exp_product {α : Type} {T : Finset α} {f : α → ℝ} (hf : ∀ i ∈ T, 0 ≤ f i) :
    ∏ i ∈ T, (1 + f i) ≤ exp (∑ i ∈ T, f i) := by
  rw [exp_sum]
  refine prod_le_prod₀ (fun _ hi => add_nonneg zero_le_one (hf _ hi)) fun i _ => ?_
  rw [add_comm]
  exact add_one_le_exp _

theorem elementary_tail {α : Type} {T : Finset α} {D : Finset (Finset α)} {f : α → ℝ}
    (hf : ∀ i ∈ T, 0 ≤ f i) (h : ∀ s ∈ D, s ⊆ T ∧ k ≤ s.card) (ha : 0 ≤ a) :
    ∑ s ∈ D, ∏ i ∈ s, f i ≤ exp (exp a * (∑ i ∈ T, f i) - k*a) := by
  let g i := exp a * f i
  have hg : ∀ i ∈ T, 0 ≤ g i := fun _ hi => mul_nonneg (exp_pos _).le (hf _ hi)
  have he := exp_product hg
  rw [prod_one_add] at he
  rw [exp_sub,le_div_iff₀ (exp_pos _),Finset.sum_mul,Finset.mul_sum]
  refine le_trans ?_ he
  have hu : D ⊆ T.powerset := fun _ hs => mem_powerset.mpr (h _ hs).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu (fun s hs _ =>
    prod_nonneg fun i hi => hg _ (mem_powerset.mp hs hi)))
  refine sum_le_sum fun s hs => ?_
  unfold g
  rw [prod_mul_distrib,prod_const,mul_comm,← exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h s hs).2) ha))
    (prod_nonneg fun i hi => hf _ ((h s hs).1 hi))

def baseprod (T : Finset (Place L₀)) := ∏ p ∈ T, prime p

theorem baseprod_pos (T : Finset (Place L₀)) : 0 < baseprod T :=
  prod_pos fun _ _ => (natPrime _).pos

theorem baseprod_inv (T : Finset (Place L₀)) :
    (baseprod T:ℝ)⁻¹ = ∏ p ∈ T, (prime p:ℝ)⁻¹ := by
  rw [baseprod,Nat.cast_prod,prod_inv_distrib]

theorem baseprod_le (h : ∀ p ∈ T₀, log (prime p) ≤ Z) :
    (baseprod T₀:ℝ) ≤ exp (T₀.card*Z) := by
  rw [baseprod,Nat.cast_prod,exp_nat_mul,← prod_const]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun p hp => by
    simpa only [exp_log (Counting.rat_pos p)] using exp_le_exp.mpr (h _ hp)

theorem common_mod (ht : Distinct T₀)
    (h : ∀ p ∈ T₀, i ≡ j [MOD prime p]) : i ≡ j [MOD baseprod T₀] := by
  rw [Nat.modEq_iff_dvd,Int.ofNat_dvd_left]
  apply prod_dvd_of_isRelPrime
  · intro p hp q hq he
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (natPrime _) (natPrime _)).mpr
      (fun hh => he (ht hp hq hh)))
  exact fun p hp => Int.ofNat_dvd_left.mp (Nat.modEq_iff_dvd.mp (h _ hp))

theorem road_unique (s : Scene P F b X) {i : Fin s.r}
    (ha : A ⊆ P-P) (ht : Distinct T₀) (hl : baseprod T₀ ≤ s.chart.M i)
    (he : ∀ v ∈ A, ∀ p ∈ T₀, Extra F (s.chart.β i) v p) :
    (A.card:ℝ) ≤ budget X * P.card * ∏ p ∈ T₀, (prime p:ℝ)⁻¹ := by
  rw [← baseprod_inv,← div_eq_mul_inv,← mul_one (budget X * P.card)]
  refine by_road s ha _ (baseprod_pos _) hl zero_le_one ?_
  intro w hw
  suffices (road A (s.chart.β i) w (baseprod T₀)).card ≤ 1 by exact_mod_cast this
  apply card_le_one.mpr
  intro u hu t ht'
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hv,hv'⟩ := mem_filter.mp ht'
  exact (common_mod ht (fun _ hp => extra_congr (in_K (whole_in (region_whole s hw)))
    (in_K (s.whole_gen _)) (he _ hu' _ hp) (he _ hv' _ hp))).eq_of_lt_of_lt
      (mem_range.mp hu) (mem_range.mp hv)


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

def belowLog (L₀ : Type) [Field L₀] [NumberField L₀] (Z : ℝ) :=
  (places L₀ (exp (Module.finrank ℚ L₀ * Z))).filter fun p => log (prime p) ≤ Z

theorem belowLog_iff : p₀ ∈ belowLog F.K Z ↔ log (prime p₀) ≤ Z := by
  rw [belowLog,mem_filter,mem_places,and_iff_right_of_imp]
  intro h
  rw [exp_nat_mul]
  have h₁ : (prime p₀:ℝ) ≤ exp Z :=
    (exp_log (Counting.rat_pos _)).symm.le.trans (exp_le_exp.mpr h)
  refine le_trans ?_ (pow_le_pow_left₀ (Counting.rat_pos _).le h₁ _)
  unfold primeSize
  exact_mod_cast Levels.norm_le_prime_pow p₀

def excesses (F : StableField) (Z : ℝ) (z x : ℂ) :=
  (belowLog F.K Z).filter fun p => Extra F z x p

theorem mem_excesses : p₀ ∈ excesses F Z z x ↔ log (prime p₀) ≤ Z ∧ Extra F z x p₀ := by
  rw [excesses,mem_filter,belowLog_iff]

theorem choose_distinct (ht : F.degree * k < T₀.card) :
    ∃ S ⊆ T₀, S.card = k ∧ Distinct S := by
  have ht' : T₀.card ≤ F.degree * (T₀.image prime).card := by
    apply card_le_mul_card_image_of_maps_to (fun _ h => mem_image_of_mem _ h)
    exact fun n _ => Nat.cast_le (α := ℝ) |>.mp (Levels.multiplicity T₀ n)
  have hm : k ≤ (T₀.image prime).card :=
    le_of_not_ge fun h => ht.not_ge (ht'.trans (Nat.mul_le_mul_left _ h))
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq hm
  obtain ⟨S,hs,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn (f := prime)
    (T₀ : Set (Place F.K)) U (by rw [Set.SurjOn,← coe_image]; exact hu)
  exact ⟨S,hs,(card_image_of_injOn hi).symm.trans (by rw [he,hc]),hi⟩

theorem many_excesses (s : Scene P F b X) (ha : A ⊆ P-P) {i : Fin s.r}
    (hz : 0 ≤ Z) (hi : exp (k*Z) ≤ s.chart.M i)
    (he : ∀ v ∈ A, F.degree*k < (excesses F Z (s.chart.β i) v).card) :
    (A.card:ℝ) ≤ budget X * P.card *
      exp (exp 1 * ((12 + 8*log (Z+1))*F.degree) - k) := by
  let I := belowLog F.K Z
  let J := (I.powersetCard k).filter Distinct
  let f (p : Place F.K) := (prime p:ℝ)⁻¹
  have hj (T) (ht : T ∈ J) : T ⊆ I ∧ T.card = k ∧ Distinct T := by
    have h := mem_filter.mp ht
    exact ⟨(mem_powersetCard.mp h.1).1,(mem_powersetCard.mp h.1).2,h.2⟩
  have hn := elementary_tail (T := I) (D := J) (f := f)
    (fun _ _ => by unfold f; positivity) (fun _ ht => ⟨(hj _ ht).1,(hj _ ht).2.1.ge⟩)
    (show (0:ℝ) ≤ 1 by norm_num)
  have hh : ∑ p ∈ I, f p ≤ (12+8*log (Z+1))*F.degree :=
    Counting.prime_sum hz fun _ hp => belowLog_iff.mp hp
  rw [mul_one] at hn
  have hp : 0 ≤ budget X := (exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hn.trans (exp_le_exp.mpr
    (sub_le_sub (mul_le_mul_of_nonneg_left hh (exp_pos _).le) le_rfl)))
    (mul_nonneg hp (Nat.cast_nonneg P.card)))
  rw [Finset.mul_sum]
  refine cover_sum (I := J) (fun v T => ∀ p ∈ T, Extra F (s.chart.β i) v p) ?_ _ ?_
  · intro v hv
    obtain ⟨T,ht,hk,hd⟩ := choose_distinct (he _ hv)
    exact ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ht.trans (filter_subset ..),hk⟩,hd⟩,
      fun p hp => (mem_filter.mp (ht hp)).2⟩
  intro T ht B hb he
  obtain ⟨hu,hk,hd⟩ := hj _ ht
  refine road_unique s (hb.trans ha) hd ?_ he
  exact Nat.cast_le.mp ((baseprod_le (fun _ hp => belowLog_iff.mp (hu hp))).trans
    (by rw [hk]; exact hi))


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

theorem mirror_prime (F : StableField) (p : Place F.K) :
    prime (F.mirror.act p) = prime p := by
  symm
  apply (Nat.Prime.dvd_iff_eq (natPrime p) (natPrime _).ne_one).mp
  rw [← natural_order _ (natPrime p).ne_zero,← ord_flip (Nat.cast_ne_zero.mpr (natPrime p).ne_zero),
    map_natCast,natural_order _ (natPrime p).ne_zero]

def excluded (s : Scene P F b X) := barred F
  (supp F s.axis ∪ PrimeCount.pool F.K (NumberField.discr F.K).natAbs)

theorem excluded_flip (s : Scene P F b X) : F.mirror.act p₀ ∈ excluded s ↔ p₀ ∈ excluded s :=
  ⟨fun h => (F.mirror.inv p₀) ▸ barred_inv h,fun h => barred_inv h⟩

theorem outside (s : Scene P F b X) (h : p₀ ∉ excluded s) :
    step F s.axis p₀ = 0 ∧ ¬(prime p₀:ℤ) ∣ NumberField.discr F.K := by
  have hd : p₀ ∉ (supp F s.axis ∪ PrimeCount.pool F.K (NumberField.discr F.K).natAbs) :=
    fun e => h (mem_union_left _ e)
  simp only [mem_union,mem_supp s.axis_in s.axis_ne,many_dvd _ (discr_ne_zero _)] at hd
  exact ⟨by have := step_ge s.axis_in s.axis_ne p₀; omega,fun e => hd (Or.inr e)⟩

theorem excluded_hit (s : Scene P F b X) (h : p₀ ∉ excluded s)
    (hv : v ∈ integral F) (hn : v ≠ 0) :
    p₀ ∈ supp F v ↔ Extra F s.axis v p₀ := by
  rw [extra_iff (in_K s.axis_in) (in_K hv) s.axis_ne hn,(outside s h).1,mem_supp hv hn]
  omega

def excludedCost (F : StableField) (X : ℝ) :=
  2*(2*F.degree*(log 8 + big 0.00001 X) +
    2*F.degree * frameCost F (F.degree * big 0.00001 X))

theorem excluded_card (s : Scene P F b X) :
    ((excluded s).card:ℝ) ≤ excludedCost F X := by
  have hs := supp_bound (s.chart.coeff_whole s.whole s.o) s.axis_ne
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hs
  have hd := prepared_discr s.toPrepared
  have hp := pool_bound F.K (discr_ne_zero F.K)
    (by rw [← Real.log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero _)))]
        exact hd :
      |(NumberField.discr F.K:ℝ)| ≤ exp (frameCost F (F.degree * big 0.00001 X)))
  unfold excluded excludedCost
  refine (Nat.cast_le.mpr (barred_size _)).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_union_le _ _)).trans
    (by rw [Nat.cast_add]; exact add_le_add hs hp)) (by norm_num)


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

def freeze (s : Scene P F b X) (x : ℂ) :=
  (s.chart.label x,s.chart.lowPart (exp (0.05*X)) x)

def wide (s : Scene P F b X) := (univ : Finset (Fin s.r)).filter
  fun i => big 0.05 X ≤ s.chart.M i

theorem wide_iff (s : Scene P F b X) {i : Fin s.r} :
    i ∈ wide s ↔ big 0.05 X ≤ s.chart.M i := by simp [wide]

theorem freeze_diff (s : Scene P F b X) {H : AddSubgroup ℂ}
    (h : ∀ i ∈ wide s, s.chart.β i ∈ H)
    (hx : x ∈ P) (hy : y ∈ P) (he : freeze s x = freeze s y) :
    x-y ∈ H := by
  obtain ⟨hl,hu⟩ := Prod.mk.inj he
  have hd : x-y = form s.chart.β (s.chart.coeff x - s.chart.coeff y) := by
    rw [form_sub]
    exact (congrArg₂ (· - ·) (s.chart.value _ hx) (s.chart.value _ hy)).trans
      (by rw [hl,add_sub_add_left_eq_sub])
  rw [hd,form]
  apply H.sum_mem
  intro i _
  by_cases hi : i ∈ wide s
  · rw [← zsmul_eq_mul]
    exact H.zsmul_mem (h _ hi) _
  have he : (s.chart.M i:ℝ) < big 0.05 X := lt_of_not_ge (mt (wide_iff _).mpr hi)
  have hh := congrFun hu i
  simp only [Chart.lowPart,← show big 0.05 X = exp (exp (0.05*X)) by rfl,he,if_true] at hh
  simp [hh]

def localBall (F : StableField) (p : Place F.K) (v : ℂ) : AddSubgroup ℂ where
  carrier := {z | z ∈ F.K ∧ rates F z p ≤ rates F v p}
  zero_mem' := ⟨F.K.zero_mem,by rw [rates,show pick F 0 = 0 by simpa using pick_nat F 0,Valuation.map_zero]; exact zero_le⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨F.K.add_mem hx hy,?_⟩
    unfold rates
    rw [pick_add hx hy]
    exact ((val p).map_add ..).trans (max_le hx' hy')
  neg_mem' := by
    rintro x ⟨hx,hx'⟩
    have hh : pick F (-x) = -pick F x := by
      apply Subtype.ext
      rw [pick_spec (F.K.neg_mem hx),Subfield.coe_neg,pick_spec hx]
    refine ⟨F.K.neg_mem hx,?_⟩
    unfold rates
    rw [hh,Valuation.map_neg]
    exact hx'

def sameIce (s₀ : Scene P F b X) (s : Segment) := (freeze s₀ s.1,freeze s₀ s.2)

theorem frozen_le (sh : Scene P F b X) {q : Segment} (hs : s ∈ P ×ˢ P) (hq : q ∈ P ×ˢ P)
    (he : sameIce sh s = sameIce sh q)
    (h : ∀ i ∈ wide sh, ¬ Extra F (sh.chart.β i) (vec s) p₀) :
    rates F (vec q) p₀ ≤ rates F (vec s) p₀ := by
  let H := localBall F p₀ (vec s)
  have hb : ∀ i ∈ wide sh, sh.chart.β i ∈ H :=
    fun _ hi => ⟨in_K (sh.whole_gen _),le_of_not_gt (h _ hi)⟩
  obtain ⟨hs₁,hs₂⟩ := mem_product.mp hs
  obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hx := H.sub_mem (freeze_diff sh hb hs₂ hq₂ h₂) (freeze_diff sh hb hs₁ hq₁ h₁)
  have hy : vec s ∈ H := ⟨F.K.sub_mem (in_K (sh.inP _ hs₂)) (in_K (sh.inP _ hs₁)),le_rfl⟩
  have hz := H.sub_mem hy hx
  rw [show vec s - (s.2 - q.2 - (s.1 - q.1)) = vec q by unfold vec; ring] at hz
  exact hz.2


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

def quota (X : ℝ) := ⌈exp (0.01*X)⌉₊

def Extreme (s : Scene P F b X) (i : Fin s.r) (v : ℂ) :=
  ∃ p ∈ excluded s, exp (0.025*X) < log (prime p) ∧ Extra F (s.chart.β i) v p

structure Clean (s : Scene P F b X) (v : ℂ) : Prop where
  used : v ∈ P-P
  nz : v ≠ 0
  few : (excesses F (exp X) s.axis v).card ≤ F.degree * quota X
  special : ∀ i ∈ wide s, (excesses F (exp (0.025*X)) (s.chart.β i) v).card ≤ F.degree * quota X
  low : ∀ i ∈ wide s, ¬ Extreme s i v
  proper : ¬ Trouble s (amp 0.1 X) v

def Records (s : Scene P F b X) (Z : ℝ) (p : Place F.K) :=
  p ∈ excluded s ∨ log (prime p) ≤ Z

def listed (s : Scene P F b X) (Z : ℝ) (v : ℂ) :=
  excesses F Z s.axis v ∪ (wide s).biUnion fun i => excesses F (exp (0.025*X)) (s.chart.β i) v

def marks (s : Scene P F b X) (Z : ℝ) (v : ℂ) :=
  (listed s Z v).image fun p => (p,step F v p)

def digits (s : Scene P F b X) := (s.r+1) * (F.degree * quota X)

theorem listed_le (h : Clean s₀ v) (hz : Z ≤ exp X) : (listed s₀ Z v).card ≤ digits s₀ := by
  have hi : excesses F Z s₀.axis v ⊆ excesses F (exp X) s₀.axis v := by
    intro p hp
    obtain ⟨ht,hh⟩ := mem_excesses.mp hp
    exact mem_excesses.mpr ⟨ht.trans hz,hh⟩
  have hw : (wide s₀).card ≤ s₀.r := by
    simpa using card_le_univ (wide s₀)
  unfold listed digits
  rw [add_mul,one_mul,add_comm (s₀.r * _)]
  refine (card_union_le ..).trans (Nat.add_le_add ((card_le_card hi).trans h.few) ?_)
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum (fun _ hi => h.special _ hi)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hw

theorem listed_log (hz : exp (0.025*X) ≤ Z) (hp : p₀ ∈ listed s₀ Z v) :
    log (prime p₀) ≤ Z := by
  rcases mem_union.mp hp with h|h
  · exact (mem_excesses.mp h).1
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  exact (mem_excesses.mp hi).1.trans hz

theorem listed_extra (h : Clean s₀ v) (hp : p₀ ∈ excluded s₀) (he : p₀ ∉ listed s₀ Z v) :
    ∀ i ∈ wide s₀, ¬ Extra F (s₀.chart.β i) v p₀ := by
  intro i hi ht
  have hz : log (prime p₀) ≤ exp (0.025*X) :=
    le_of_not_gt fun hh => h.low i hi ⟨p₀,hp,hh,ht⟩
  exact he (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_excesses.mpr ⟨hz,ht⟩⟩))

theorem listed_ordinary (h : Clean s₀ v) (hp : p₀ ∉ excluded s₀) (hz : log (prime p₀) ≤ Z)
    (he : p₀ ∉ listed s₀ Z v) : step F v p₀ = 0 := by
  have hv := whole_in (s₀.segment_whole h.used)
  have ht := step_ge hv h.nz p₀
  by_contra hh
  have hs : p₀ ∈ supp F v := (mem_supp hv h.nz).mpr (by omega)
  exact he (mem_union_left _ (mem_excesses.mpr ⟨hz,(excluded_hit _ hp hv h.nz).mp hs⟩))

theorem Clean.integral (h : Clean s₀ v) : v ∈ integral F := whole_in (s₀.segment_whole h.used)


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

def record (s₀ : Scene P F b X) (Z : ℝ) (s : Segment) := (sameIce s₀ s,marks s₀ Z (vec s))

theorem record_eq {q : Segment} (hs : s ∈ P ×ˢ P) (hq : q ∈ P ×ˢ P)
    (h : Clean s₀ (vec s)) (h' : Clean s₀ (vec q))
    (he : record s₀ Z s = record s₀ Z q) (hp : Records s₀ Z p₀) :
    step F (vec s) p₀ = step F (vec q) p₀ := by
  obtain ⟨hi,hm⟩ := Prod.mk.inj he
  have hh {v w : ℂ} (h : marks s₀ Z v = marks s₀ Z w) (hp : p₀ ∈ listed s₀ Z v) :
      step F v p₀ = step F w p₀ := by
    have ht : (p₀,step F v p₀) ∈ marks s₀ Z v := mem_image.mpr ⟨_,hp,rfl⟩
    rw [h] at ht
    obtain ⟨t,_,he⟩ := mem_image.mp ht
    obtain ⟨rfl,hs⟩ := Prod.mk.inj he
    exact hs.symm
  by_cases hu : p₀ ∈ listed s₀ Z (vec s)
  · exact hh hm hu
  by_cases hv : p₀ ∈ listed s₀ Z (vec q)
  · exact (hh hm.symm hv).symm
  by_cases hx : p₀ ∈ excluded s₀
  · rw [step_iff (in_K h.integral) (in_K h'.integral) h.nz h'.nz]
    exact le_antisymm (frozen_le s₀ hq hs hi.symm (listed_extra h' hx hv))
      (frozen_le s₀ hs hq hi (listed_extra h hx hu))
  have hz := Or.resolve_left hp hx
  rw [listed_ordinary h hx hz hu,listed_ordinary h' hx hz hv]

def iceCost (s : Scene P F b X) := big 0.00001 X * (5 * big 0.05 X)^s.r

theorem ice_bound (s : Scene P F b X) : ((P.image (freeze s)).card:ℝ) ≤ iceCost s := by
  have hh : P.image (freeze s) ⊆ s.chart.A ×ˢ sides (s.chart.frozen (exp (0.05*X))) :=
    image_subset_iff.mpr fun x hx => mem_product.mpr ⟨s.chart.mem _ hx,s.chart.low_mem _ hx⟩
  refine (Nat.cast_le.mpr (card_le_card hh)).trans ?_
  rw [card_product,Nat.cast_mul]
  have hs := s.chart.low_size (exp_pos (0.05*X)).le
  rw [Fintype.card_fin] at hs
  exact mul_le_mul s.cover hs (Nat.cast_nonneg _) (exp_pos _).le

def orderLimit' (F : StableField) (X : ℝ) := 2 * F.degree * (log 2 + big 0.00001 X)

theorem Clean.height (h : Clean s₀ v) (p : Place F.K) :
    |(step F v p:ℝ)| ≤ orderLimit' F X := by
  have ht := step_upper (s₀.segment_whole h.used) h.nz p
  rw [← two_mul,log_mul (by norm_num) (exp_pos _).ne',log_exp] at ht
  rw [abs_of_nonneg (by exact_mod_cast step_ge h.integral h.nz p : (0:ℝ) ≤ (step F v p:ℝ))]
  exact ht

def codes (F : StableField) (Z X : ℝ) :=
  belowLog F.K Z ×ˢ Erdos89.Additive.interval ⌈orderLimit' F X⌉₊

theorem marks_sub (h : Clean s₀ v) (hz : exp (0.025*X) ≤ Z) (hz' : Z ≤ exp X) :
    marks s₀ Z v ∈ lists (codes F Z X) (digits s₀) := by
  refine lists_mem (image_subset_iff.mpr fun p hp => mem_product.mpr
    ⟨belowLog_iff.mpr (listed_log hz hp),interval_of_abs (h.height _)⟩)
    (card_image_le.trans (listed_le h hz'))

theorem record_size (h : ∀ t ∈ D, Clean s₀ (vec t)) (hd : D ⊆ P ×ˢ P)
    (hz : exp (0.025*X) ≤ Z) (hz' : Z ≤ exp X) :
    ((D.image (record s₀ Z)).card:ℝ) ≤
      (iceCost s₀)^2 * (((codes F Z X).card:ℝ)+1) ^ digits s₀ := by
  let R := P.image (freeze s₀)
  have hh : D.image (record s₀ Z) ⊆ (R ×ˢ R) ×ˢ lists (codes F Z X) (digits s₀) := by
    refine image_subset_iff.mpr fun p hp => ?_
    obtain ⟨hl,hr⟩ := mem_product.mp (hd hp)
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hl,mem_image_of_mem _ hr⟩,
      marks_sub (h _ hp) hz hz'⟩
  refine (Nat.cast_le.mpr (card_le_card hh)).trans ?_
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul,← sq]
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (ice_bound s₀) _)
    (by exact_mod_cast lists_card _ _) (Nat.cast_nonneg _) (sq_nonneg _)


end Initial

end Signal
end Erdos89.Rotation

end
