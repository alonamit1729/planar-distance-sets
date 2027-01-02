module

public import Erdos89.UnionTests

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

theorem cover_charge {α β : Type*} {A : Finset α} {B : Finset β}
    {f : α → ℝ} {g : β → ℝ} (r : α → β → Prop)
    (hf : ∀ i ∈ A, 0 ≤ f i) (ha : ∀ i ∈ A, ∃ j ∈ B, r i j)
    (hg : ∀ j ∈ B, ∀ D ⊆ A, (∀ i ∈ D, r i j) → ∑ i ∈ D, f i ≤ g j) :
    ∑ i ∈ A, f i ≤ ∑ j ∈ B, g j := by
  have hm : ∀ i ∈ A, f i ≤ ∑ j ∈ B, if r i j then f i else 0 := by
    intro i hi
    obtain ⟨j,hj,h⟩ := ha i hi
    exact (if_pos h).symm.le.trans (single_le_sum (f := fun j => if r i j then f i else 0)
      (fun _ _ => ite_nonneg (hf _ hi) le_rfl) hj)
  refine (sum_le_sum hm).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  rw [← sum_filter]
  exact hg j hj _ (filter_subset ..) (fun _ h => (mem_filter.mp h).2)

theorem fixed_divisors (h : ∀ T ∈ 𝒜, J ⊆ T ∧ T ⊆ I) :
    mainTerm 𝒜 ≤ (∏ p ∈ J, chance p) * exp (volume I) := by
  have hf : Set.InjOn (· \ J) (𝒜 : Set (Finset (Place F.K))) := by
    intro T ht S hs he
    change T \ J = S \ J at he
    rw [← sdiff_union_of_subset (h _ ht).1,← sdiff_union_of_subset (h _ hs).1,he]
  have hd : 𝒜.image (· \ J) ⊆ I.powerset := by
    intro T ht
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr (sdiff_subset.trans (h _ hs).2)
  have hh := exp_product (T := I) (f := chance) (fun _ _ => (chance_pos _).le)
  rw [prod_one_add] at hh
  have he := (sum_le_sum_of_subset_of_nonneg (f := fun T => ∏ p ∈ T, chance p) hd
    (fun _ _ _ => prod_nonneg fun _ _ => (chance_pos _).le)).trans hh
  rw [sum_image hf] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (prod_nonneg fun _ _ => (chance_pos _).le))
  rw [mul_comm,Finset.sum_mul]
  exact le_of_eq (sum_congr rfl fun T ht => (prod_sdiff (h _ ht).1).symm)

theorem non_distinct (h : ¬ Distinct T₀) :
    ∃ p ∈ T₀, ∃ q ∈ T₀, prime p = prime q ∧ p ≠ q := by
  unfold Distinct Set.InjOn at h
  push Not at h
  exact h

theorem repeated_ideal (h : ∀ T ∈ 𝒜, ¬ Distinct T ∧ T ⊆ I)
    (hf : ∀ p ∈ I, chance p ≤ ε) :
    mainTerm 𝒜 ≤ volume I * (F.degree*ε*exp (volume I)) := by
  have he : ∀ T ∈ 𝒜, ∃ p ∈ I, p ∈ T ∧ ∃ q ∈ T, prime q = prime p ∧ p ≠ q := by
    intro T ht
    obtain ⟨p,hp,q,hq,he,hne⟩ := non_distinct (h _ ht).1
    exact ⟨p,(h _ ht).2 hp,hp,q,hq,he.symm,hne⟩
  rw [volume,Finset.sum_mul]
  refine cover_charge (fun T p => p ∈ T ∧ ∃ q ∈ T, prime q = prime p ∧ p ≠ q)
    (fun _ _ => prod_nonneg fun _ _ => (chance_pos _).le) he ?_
  intro p hp A ha hr
  have hh : ∀ T ∈ A, ∃ q ∈ I.filter (fun q => prime q = prime p), p ≠ q ∧ p ∈ T ∧ q ∈ T := by
    intro T ht
    obtain ⟨h₁,q,h₂,h₃,h₄⟩ := hr _ ht
    exact ⟨_,mem_filter.mpr ⟨(h _ (ha ht)).2 h₂,h₃⟩,h₄,h₁,h₂⟩
  let J := I.filter fun q => prime q = prime p
  have ht : (J.card:ℝ) ≤ F.degree := Levels.multiplicity I (prime p)
  have hx := (chance_pos p).le.trans (hf p hp)
  refine le_trans (b := ∑ _q ∈ J, chance p*ε*exp (volume I)) ?_ ?_
  · refine cover_charge (fun T q => p ≠ q ∧ p ∈ T ∧ q ∈ T)
      (fun _ _ => prod_nonneg fun _ _ => (chance_pos _).le) hh ?_
    intro q hq B hb hs
    by_cases he : p = q
    · have : B = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h => (hs _ h).1 he
      rw [this,sum_empty]
      exact mul_nonneg (mul_nonneg (chance_pos _).le hx) (exp_pos _).le
    refine le_trans (fixed_divisors (I := I) (J := {p,q}) ?_) ?_
    · intro T ht
      exact ⟨insert_subset (hs _ ht).2.1 (singleton_subset_iff.mpr (hs _ ht).2.2),(h _ (ha (hb ht))).2⟩
    rw [prod_pair he]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hf _ (mem_filter.mp hq).1) (chance_pos _).le) (exp_pos _).le
  rw [sum_const,nsmul_eq_mul]
  exact le_trans (mul_le_mul_of_nonneg_right ht (mul_nonneg
    (mul_nonneg (chance_pos _).le hx) (exp_pos _).le)) (le_of_eq (by unfold volume;ring))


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

theorem packet_inj (L₀ : Type) [Field L₀] [NumberField L₀] :
    Function.Injective (fun T : Finset (Place L₀) => (packet T 1).val) := by
  intro T S he
  ext p
  have h := congrArg (ord p) he
  change ord p (packet T 1) = ord p (packet S 1) at h
  rw [packet_order,packet_order] at h
  split_ifs at h <;> first | omega | simp_all

theorem Scene.np (sh : Scene P F b X) : (0:ℝ) < P.card := by
  have := sh.card
  exact_mod_cast (by omega : 0 < P.card)

theorem Scene.log_up (sh : Scene P F b X) : log P.card ≤ exp (b*X) := by
  rw [← sh.log_size,L]
  exact log_le_log sh.np (le_mul_of_one_le_left sh.np.le (by norm_num))

theorem Scene.bonus (sh : Scene P F b X) (hy : 0 ≤ Y) (hy' : Y ≤ log P.card) :
    Counting.bonus F.K Y ≤ (24+16*(b*X+1))*exp (0.00001*X) := by
  have hx := mul_nonneg (show 0 ≤ b by linarith [sh.large]) sh.xp
  have hl : log (Y + 1) ≤ b*X+1 := by
    apply (log_le_iff_le_exp (by positivity)).mpr
    rw [exp_add]
    linarith only [one_le_exp_iff.mpr hx,hy'.trans sh.log_up,
      mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (b*X)).le]
  exact mul_le_mul (by linarith) sh.deg (Nat.cast_nonneg _) (by positivity)

theorem packet_diagonal (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (_ : Scene P F b X)
      (𝒯 : Finset (Finset (Place F.K))),
        (∀ T ∈ 𝒯, exp (price T) ≤ cutoff 0.5 X P.card) →
          (𝒯.card:ℝ) ≤ dust 0.46 X * P.card := by
  have hh : ∀ᶠ X : ℝ in atTop,
      (24+16*(b*X+1))*exp (0.00001*X) + exp (0.46*X) ≤ exp ((0.5+0.008)*X) := by
    with_reducible bounded_rate
  filter_upwards [hh] with X hx P F sh 𝒯 h
  let Y := log (cutoff 0.5 X P.card)
  have hp : 0 < cutoff 0.5 X P.card := mul_pos sh.np (dust_pos ..)
  have hl : ∀ T ∈ 𝒯, price T ≤ Y := fun _ ht => (le_log_iff_exp_le hp).mpr (h _ ht)
  rcases 𝒯.eq_empty_or_nonempty with ht|⟨T,ht⟩
  · rw [ht,card_empty,Nat.cast_zero]
    exact mul_nonneg (dust_pos ..).le sh.np.le
  have hy := (price_nonneg _).trans (hl _ ht)
  rw [← card_image_of_injective 𝒯 (packet_inj F.K)]
  refine le_trans (Counting.ideal_count hy ?_) ?_
  · intro I hi
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hi
    exact ⟨nonZeroDivisors.ne_zero (packet S 1).property,(packet_log _).le.trans (hl S hs)⟩
  have hz := sh.bonus hy (log_le_log hp (cutoff_le ..))
  have he : Y = log P.card + -exp ((0.5+0.008)*X) := by
    unfold Y cutoff dust
    rw [log_mul sh.np.ne' (exp_pos _).ne',log_exp]
  rw [dust,← exp_log sh.np,← exp_add,exp_le_exp]
  linarith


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

structure Late (sh : Scene P F b X) (p : Place F.K) : Prop where
  away : ¬ Records sh (exp X) p
  degree : Ideal.absNorm p.asIdeal = prime p

theorem Late.outer (h : Late s₀ p₀) : Outer s₀ p₀ := fun he =>
  h.away (record_mono s₀ (exp_le_exp.mpr (mul_le_of_le_one_left s₀.xp (by norm_num))) he)

theorem Late.lower (h : Late s₀ p₀) : exp X < log (prime p₀) :=
  lt_of_not_ge fun he => h.away (.inr he)

theorem Late.amp (h : Late s₀ p₀) : Initial.amp 1 X ≤ prime p₀ :=
  amp_le (by rw [one_mul]; exact h.lower.le)

theorem Late.ready (h : Late s₀ p₀) (ha : a ≤ 1) :
    Eligible F s₀.axis (Initial.amp a X) p₀ := by
  obtain ⟨h₁,h₂⟩ := outside s₀ h.outer.plain
  exact ⟨h.degree,h₂,h₁,(amp_mono s₀.xp ha).trans h.amp⟩

theorem Late.chance_le (h : Late s₀ p₀) : chance p₀ ≤ dust 1 X := by
  rw [dust_inv,chance,primeSize,h.degree]
  exact inv_anti₀ (big_pos' ..) ((Nat.le_ceil _).trans (Nat.cast_le.mpr h.amp))

theorem Late.chance_eq (h : Late s₀ p₀) : chance p₀ = (prime p₀:ℝ)⁻¹ := by
  rw [chance,primeSize,h.degree]

structure RangeSet (sh : Scene P F b X) (I : Finset (Place F.K)) : Prop where
  late : ∀ p ∈ I, Late sh p
  upper : ∀ p ∈ I, log (prime p) ≤ exp (b*X)

theorem RangeSet.mono (h : RangeSet s₀ I) (hj : J ⊆ I) : RangeSet s₀ J :=
  ⟨fun _ hp => h.late _ (hj hp),fun _ hp => h.upper _ (hj hp)⟩

theorem RangeSet.bound (h : RangeSet s₀ I) :
    volume I ≤ (12+8*(b*X+1))*exp (0.00001*X) :=
  le_trans (le_of_eq (sum_congr rfl fun p hp => (h.late p hp).chance_eq)) (prime_bound s₀ h.upper)

theorem trouble_repeated (h : RangeSet s₀ I) (hs : s ∈ P.offDiag)
    (ht : T₀ ⊆ I) (hd : ¬ Distinct T₀) (ha : ∀ p ∈ T₀, agrees F s p) :
    Trouble s₀ (amp 1 X) (vec s) := by
  obtain ⟨p,hp,q,hq,he,hn⟩ := non_distinct hd
  have hh := h.late p (ht hp)
  have hl := (agrees_iff s₀ hs).mp (ha _ hp)
  have hr := (agrees_iff s₀ hs).mp (ha _ hq)
  exact ⟨p,hh.amp,(excluded_hit _ hh.outer.plain
    (whole_in (s₀.segment_whole (vec_mem' hs))) (vec_ne_zero hs)).mp hl,hl,
    .inr ⟨q,hr,he,hn⟩⟩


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

theorem weight_count (F : StableField) (𝒜 : Finset (Finset (Place F.K))) (s : Segment) :
    weight F 𝒜 s = ((𝒜.filter (fun T => ∀ p ∈ T, agrees F s p)).card:ℝ) := by
  simp only [weight,poly,realization,sum_boole]

theorem weight_max (sh : Scene P F b X) (hs : s ∈ P.offDiag)
    (hm : ∀ T ∈ 𝒜, T.card ≤ expLen X) :
    weight F 𝒜 s ≤ (orderLimit' F X + 1) ^ expLen X := by
  have hb : ((supp F (vec s)).card:ℝ) ≤ orderLimit' F X := by
    have ht := supp_bound (sh.segment_whole (vec_mem' hs)) (vec_ne_zero hs)
    rw [← two_mul,log_mul (by norm_num) (exp_pos _).ne',log_exp] at ht
    exact ht
  rw [weight_count]
  have hc : 𝒜.filter (fun T => ∀ p ∈ T, agrees F s p) ⊆ lists (supp F (vec s)) (expLen X) := by
    intro T ht
    obtain ⟨ha,he⟩ := mem_filter.mp ht
    exact lists_mem (fun _ h => (agrees_iff sh hs).mp (he _ h)) (hm _ ha)
  refine le_trans (Nat.cast_le.mpr ((card_le_card hc).trans (lists_card ..))) ?_
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  exact pow_le_pow_left₀ (by positivity) (add_le_add hb le_rfl) _

theorem weight_zero (h : RangeSet s₀ I) (hs : s ∈ P.offDiag)
    (hd : ∀ T ∈ 𝒜, ¬ Distinct T ∧ T ⊆ I)
    (he : ¬ Trouble s₀ (amp 1 X) (vec s)) :
    weight F 𝒜 s = 0 := by
  rw [weight_count,filter_eq_empty_iff.mpr ?_,card_empty,Nat.cast_zero]
  exact fun T ht ha => he (trouble_repeated h hs (hd _ ht).2 (hd _ ht).1 ha)

theorem weight_price :
    ∀ᶠ X in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.00001*X) →
      (orderLimit' F X + 1) ^ expLen X * dust 0.38 X ≤ dust 0.37 X := by
  have hh : ∀ᶠ X in atTop, ∀ m : ℕ, (m:ℝ) ≤ exp (0.004*X) →
      (big 0.001 X + 1)^m * dust 0.38 X ≤ dust 0.37 X := by
    apply uniform_nat (by norm_num)
    intro m hm
    tower_bound
  filter_upwards [hh,scene_costs] with X h h' F hd
  have he := (h' F hd).2.2.1
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ (add_le_add he le_rfl) _)
    (dust_pos ..).le) (h _ (len_le X))
  unfold orderLimit' big; positivity

theorem off_actual :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : Scene P F b X)
      (I : Finset (Place F.K)), RangeSet sh I →
      ∀ (𝒜 : Finset (Finset (Place F.K))), (∀ T ∈ 𝒜, T.card ≤ expLen X) →
        (∀ T ∈ 𝒜, ¬ Distinct T ∧ T ⊆ I) →
        ∑ s ∈ P.offDiag, weight F 𝒜 s ≤ dust 0.37 X * (P.card:ℝ)^2 := by
  filter_upwards [weight_price,defective_pairs] with X hp hd P F b sh I h 𝒜 hm he
  let E := P.offDiag.filter fun s => Trouble sh (amp 1 X) (vec s)
  have hs : E ⊆ P.offDiag := filter_subset ..
  have hx := hd P F b sh E hs (fun _ h => (mem_filter.mp h).2)
  have hl := hp F sh.deg
  rw [← sum_subset hs (fun s hs' ht => weight_zero h hs' he
    (fun hh => ht (mem_filter.mpr ⟨hs',hh⟩)))]
  refine le_trans (sum_le_card_nsmul _ _ _ (fun _ ha => weight_max sh (hs ha) hm)) ?_
  rw [nsmul_eq_mul,mul_comm]
  have ht : 0 ≤ (orderLimit' F X + 1)^expLen X := by unfold orderLimit' big; positivity
  refine le_trans (mul_le_mul_of_nonneg_left hx ht) ?_
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)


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

theorem tiny_volume (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I : Finset (Place F.K)), RangeSet sh I → volume I ≤ exp (0.00002*X) := by
  have h : ∀ᶠ X : ℝ in atTop, (12+8*(b*X+1))*exp (0.00001*X) ≤ exp (0.00002*X) := by
    with_reducible bounded_rate
  filter_upwards [h] with X hx P F sh I hi
  exact hi.bound.trans hx

theorem bad_model (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I : Finset (Place F.K)), RangeSet sh I →
      ∀ 𝒜 : Finset (Finset (Place F.K)), (∀ T ∈ 𝒜, ¬ Distinct T ∧ T ⊆ I) →
        mainTerm 𝒜 ≤ dust 0.9 X := by
  have h : ∀ᶠ X : ℝ in atTop,
      (exp (0.00002*X) * exp (0.00001*X) * big 0.00002 X) * dust 1 X ≤ dust 0.9 X := by
    tower_bound
  filter_upwards [tiny_volume b,h] with X hx hr P F sh I hi 𝒜 he
  have ht := hx P F sh I hi
  refine (repeated_ideal he (fun _ hp => (hi.late _ hp).chance_le)).trans ?_
  rw [show volume I * (F.degree* dust 1 X * exp (volume I)) =
      (volume I * F.degree * exp (volume I)) * dust 1 X by ring]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (dust_pos ..).le) hr
  exact mul_le_mul (mul_le_mul ht sh.deg (Nat.cast_nonneg _) (exp_pos _).le)
    (exp_le_exp.mpr ht) (exp_pos _).le (by positivity)

theorem split_weight (F : StableField) (P : Finset ℂ) (𝒜 : Finset (Finset (Place F.K))) :
    ∑ s ∈ P ×ˢ P, weight F 𝒜 s ≤
      ∑ s ∈ P.offDiag, weight F 𝒜 s + (P.card:ℝ)*𝒜.card := by
  have hh : P ×ˢ P = P.offDiag ∪ P.diag := by
    ext s
    simp only [mem_product,mem_union,mem_offDiag,mem_diag]
    grind
  have hd : Disjoint P.offDiag P.diag := by
    rw [Finset.disjoint_left]
    exact fun _ h h' => (mem_offDiag.mp h).2.2 (mem_diag.mp h').2
  rw [hh,sum_union hd]
  refine add_le_add le_rfl ?_
  have hg : ∀ s ∈ P.diag, weight F 𝒜 s ≤ (𝒜.card:ℝ) := by
    intro s _
    rw [weight_count]
    exact Nat.cast_le.mpr (card_le_card (filter_subset ..))
  simpa only [diag_card,nsmul_eq_mul] using sum_le_card_nsmul P.diag _ _ hg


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

theorem bound_repeats (sh : Scene P F b X) (hu : U ⊆ P) (hv : V ⊆ P)
    (𝒜 : Finset (Finset (Place F.K))) :
    ∑ T ∈ 𝒜, cost F T U V ≤
      (∑ s ∈ P ×ˢ P, weight F 𝒜 s) + (P.card:ℝ)^2*mainTerm 𝒜 := by
  simp only [weight,mainTerm,poly,Finset.mul_sum]
  rw [sum_comm (s := P ×ˢ P),← sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  rw [cost_eq sh hu hv]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · have hh : ∀ s, 0 ≤ ∏ p ∈ T, outcome F s p :=
      fun _ => prod_nonneg fun _ _ => (outcome_range ..).1
    rw [abs_of_nonneg (sum_nonneg fun _ _ => hh _)]
    exact sum_le_sum_of_subset_of_nonneg (product_subset_product hu hv) (fun _ _ _ => hh _)
  have hp : 0 ≤ ∏ p ∈ T, chance p := prod_nonneg fun _ _ => (chance_pos _).le
  rw [abs_of_nonneg (by positivity),sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr (card_le_card hu))
    (Nat.cast_le.mpr (card_le_card hv)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hp

structure Ensemble (sh : Scene P F b X) (I : Finset (Place F.K))
    (𝒜 : Finset (Finset (Place F.K))) : Prop where
  range : RangeSet sh I
  contained : ∀ T ∈ 𝒜, T ⊆ I
  card : ∀ T ∈ 𝒜, T.card ≤ expLen X
  price : ∀ T ∈ 𝒜, exp (Descent.price T) ≤ cutoff 0.5 X P.card

theorem pooled_error (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I : Finset (Place F.K)) (𝒜 : Finset (Finset (Place F.K))), Ensemble sh I 𝒜 →
      ∀ U ⊆ P, ∀ V ⊆ P, ∑ T ∈ 𝒜, cost F T U V ≤ dust 0.36 X * (P.card:ℝ)^2 := by
  have ht : ∀ᶠ X in atTop, 4 * dust 0.37 X ≤ dust 0.36 X := by tower_bound
  filter_upwards [off_actual,bad_model b,packet_diagonal b, ready_screen (a := 0.5)
    (by norm_num) le_rfl,ht] with X ha hm hd hs hx P F sh I 𝒜 he U hu V hv
  let R := 𝒜.filter (fun T => ¬ Distinct T)
  have hh : ∀ T ∈ R, ¬ Distinct T ∧ T ⊆ I := fun _ h =>
    ⟨(mem_filter.mp h).2,he.contained _ (mem_filter.mp h).1⟩
  have h₁ := ha _ _ b sh I he.range R (fun _ h => he.card _ (mem_filter.mp h).1) hh
  have h₂ := hm _ _ sh I he.range R hh
  have h₃ := hd _ _ sh R (fun _ h => he.price _ (mem_filter.mp h).1)
  have h₄ : ∀ T ∈ 𝒜.filter Distinct, eligible sh 0.5 T := by
    intro T ht
    obtain ⟨hT,hD⟩ := mem_filter.mp ht
    exact ⟨he.card _ hT,hD,fun _ h => (he.range.late _ (he.contained _ hT h)).ready (by norm_num)⟩
  have h₅ := (hs P F b sh).error h₄ (fun _ h => he.price _ (mem_filter.mp h).1) hu hv
  rw [← sum_filter_add_sum_filter_not 𝒜 Distinct]
  refine le_trans (add_le_add h₅ (bound_repeats sh hu hv R)) ?_
  refine le_trans (b := 4*dust 0.37 X*(P.card:ℝ)^2) ?_
    (mul_le_mul_of_nonneg_right hx (sq_nonneg _))
  have h6 := (split_weight F P R).trans (add_le_add h₁ (mul_le_mul_of_nonneg_left h₃ sh.np.le))
  have h7 := mul_le_mul_of_nonneg_left (h₂.trans (dust_anti sh.xp
    (by norm_num : (0.37:ℝ) ≤ 0.9))) (sq_nonneg (P.card:ℝ))
  have h8 (t : ℝ) (h : 0.37 ≤ t) := mul_le_mul_of_nonneg_right (dust_anti sh.xp h)
    (sq_nonneg (P.card:ℝ))
  linarith only [h6,h7,h8 0.46 (by norm_num),h8 (0.5-0.01) (by norm_num)]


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

def depth (X : ℝ) := ⌈exp (0.0001*X)⌉₊

theorem depth_bounds :
    ∀ᶠ X in atTop, depth X+1 ≤ expLen X ∧ (depth X:ℝ) ≤ exp (0.0002*X) := by
  have h₁ : ∀ᶠ X : ℝ in atTop, exp (0.0001*X)+2 ≤ exp (0.004*X) := by
    with_reducible bounded_rate
  have h₂ : ∀ᶠ X : ℝ in atTop, exp (0.0001*X)+1 ≤ exp (0.0002*X) := by
    with_reducible bounded_rate
  filter_upwards [h₁,h₂] with X ht hh
  have hd : (depth X:ℝ) < exp (0.0001*X)+1 := Nat.ceil_lt_add_one (exp_pos _).le
  exact ⟨Nat.le_floor (by push_cast;linarith),hd.le.trans hh⟩

theorem test_terms (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I : Finset (Place F.K)), RangeSet sh I →
      2 * exp (exp 1 * volume I - depth X) + (∑ p ∈ I, (chance p)^2) ≤ dust 0.00007 X := by
  have hr : ∀ᶠ X : ℝ in atTop, exp 1 * exp (0.00002*X) + exp (0.00009*X) ≤
      exp (0.0001*X) := by with_reducible bounded_rate
  have hs : ∀ᶠ X : ℝ in atTop, exp (0.00002*X) * dust 1 X ≤ dust 0.00009 X := by tower_bound
  have ht : ∀ᶠ X : ℝ in atTop, 3*dust 0.00009 X ≤ dust 0.00007 X := by tower_bound
  filter_upwards [tiny_volume b,hr,hs,ht] with X hv hx hy hz P F sh I hi
  have hh := hv _ _ sh I hi
  have h₁ : exp (exp 1 * volume I - depth X) ≤ dust 0.00009 X := by
    apply exp_le_exp.mpr
    have hd : exp (0.0001*X) ≤ (depth X:ℝ) := Nat.le_ceil _
    linarith only [mul_le_mul_of_nonneg_left hh (exp_pos 1).le,hx,hd]
  have h₂ : (∑ p ∈ I, (chance p)^2) ≤ dust 0.00009 X := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right hh (dust_pos ..).le).trans hy)
    rw [volume,Finset.sum_mul]
    exact sum_le_sum fun p hp => by
      rw [sq]; exact mul_le_mul_of_nonneg_left (hi.late p hp).chance_le (chance_pos _).le
  linarith only [h₁,h₂,hz]

structure Samples (sh : Scene P F b X) (I J : Finset (Place F.K))
    (𝒜 : Finset (Finset (Place F.K))) : Prop where
  range : RangeSet sh J
  base : I ⊆ J
  add : ∀ A ∈ 𝒜, A ⊆ J
  single : ∀ A ∈ 𝒜, A.card ≤ 1
  separate : ∀ A ∈ 𝒜, Disjoint A I
  cost : ∀ A ∈ 𝒜, ∀ B ⊆ I, B.card ≤ depth X →
      exp (price A + price B) ≤ cutoff 0.5 X P.card

theorem Samples.data (h : Samples s₀ I J 𝒜) (hl : depth X+1 ≤ expLen X) :
    Ensemble s₀ J (extras 𝒜 (chunks (depth X+1) I)) := by
  refine ⟨h.range,?_,?_,?_⟩
  · intro T ht
    obtain ⟨A,ha,B,hb,rfl⟩ := extras_iff.mp ht
    exact union_subset (h.add _ ha) ((mem_chunks.mp hb).1.trans h.base)
  · intro T ht
    obtain ⟨A,ha,B,hb,rfl⟩ := extras_iff.mp ht
    have hs := h.single A ha
    have ht := (mem_chunks.mp hb).2
    exact (card_union_le ..).trans (by omega)
  intro T ht
  obtain ⟨A,ha,B,hb,rfl⟩ := extras_iff.mp ht
  obtain ⟨hs,ht⟩ := mem_chunks.mp hb
  rw [price,sum_union ((h.separate A ha).mono_right hs)]
  exact h.cost A ha B hs (by omega)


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

def totalWeight (F : StableField) (I : Finset (Place F.K))
    (𝒜 : Finset (Finset (Place F.K))) (U V : Finset ℂ) (a : ℝ) :=
  ∑ s ∈ U ×ˢ V, weight F 𝒜 s * a^(markedAt F I s).card

theorem sample_estimate (b : ℝ) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I J : Finset (Place F.K)) (𝒜 : Finset (Finset (Place F.K))), Samples sh I J 𝒜 →
      ∀ U ⊆ P, ∀ V ⊆ P, ∀ a ∈ Set.Icc (0:ℝ) 1,
        |totalWeight F I 𝒜 U V a -
          (U.card:ℝ)*V.card * mainTerm 𝒜 * exp (-((1-a)*volume I))| ≤
          dust 0.35 X * (P.card:ℝ)^2 + (U.card:ℝ)*V.card * mainTerm 𝒜 * dust 0.00007 X := by
  have hh : ∀ᶠ X in atTop, 2*dust 0.36 X ≤ dust 0.35 X := by tower_bound
  filter_upwards [depth_bounds,pooled_error b,test_terms b,hh] with
    X hd hp hm he P F sh I J 𝒜 h U hu V hv a ha
  have ht := hp P F sh J _ (h.data hd.1) U hu V hv
  have h₁ := (total_error sh hu hv
    (fun A hA B hB => (h.separate _ hA).mono_right (mem_chunks.mp hB).1)).trans ht
  have hn := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) U.card)
    (Nat.cast_nonneg V.card)) (main_nonneg 𝒜)
  have h₂ := Bonferroni.exponential_model (fun p _ => chance_range p)
    (sub_nonneg.mpr ha.2) (sub_le_self _ ha.1) hn (fun _ _ => weight_nonneg ..)
    (fun _ _ _ _ => outcome_range ..) h₁
  simp only [thinning] at h₂
  have h₃ := mul_le_mul_of_nonneg_right he (sq_nonneg (P.card:ℝ))
  rw [mul_assoc] at h₃
  exact h₂.trans (add_le_add h₃ (mul_le_mul_of_nonneg_left (hm P F sh I (h.range.mono h.base)) hn))

def noExtra (K : Type) [Field K] [NumberField K] : Finset (Finset (Place K)) := {∅}

theorem main_empty (K : Type) [Field K] [NumberField K] : mainTerm (noExtra K) = 1 := by
  simp [mainTerm,noExtra,poly]

theorem weight_empty (F : StableField) (s : Segment) : weight F (noExtra F.K) s = 1 := by
  simp [weight,noExtra,poly]

theorem main_single (I : Finset (Place L₀)) :
    mainTerm (I.image fun p => {p}) = volume I := by
  rw [mainTerm,poly,sum_image (by intro i _ j _; simp)]
  simp [volume]

theorem weight_single (F : StableField) (s : Segment) (I : Finset (Place F.K)) :
    weight F (I.image fun p => {p}) s = ((markedAt F I s).card:ℝ) := by
  rw [weight,poly,sum_image (by intro i _ j _; simp)]
  simp [markedAt,outcome,sum_boole]


end Initial

end Signal
end Erdos89.Rotation

end
