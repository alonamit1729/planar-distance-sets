module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio-4.37.1) for Lean 4.37.1 and its Mathlib (2027-01-02).

public import Erdos89.HighSieve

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

/-- Prime ideals up to a logarithmic norm threshold. -/
def below (K : Type) [Field K] [NumberField K] (Y : ℝ) :=
  places K (exp Y)

theorem below_iff {p : Place L₀} : p ∈ below L₀ Y ↔ log (primeSize p) ≤ Y :=
  mem_places.trans (log_le_iff_le_exp (primeSize_pos p)).symm

def smooth (Y : ℝ) (I : Ideal (𝓞 L₀)) := Supported (below L₀ Y) I

def part (Y : ℝ) (I : Ideal (𝓞 L₀)) := prescribed (below L₀ Y) (fun p => ord p I)

theorem part_ord (Y : ℝ) (I : Ideal (𝓞 L₀)) (p : Place L₀) :
    ord p (part Y I).val = if log (primeSize p) ≤ Y then ord p I else 0 := by
  rw [part,prescribed_order]; simp only [below_iff]

theorem part_smooth (Y : ℝ) (I : Ideal (𝓞 L₀)) : smooth Y (part Y I).val := by
  refine ⟨nonZeroDivisors.ne_zero (part Y I).property,?_⟩
  intro p hp
  by_contra h
  have hz : ord p (part Y I).val = 0 := by rw [part_ord,if_neg (mt below_iff.mpr h)]
  have hfin := FiniteMultiplicity.of_prime_left p.prime (nonZeroDivisors.ne_zero (part Y I).property)
  exact (multiplicity_eq_zero hfin).mp hz hp

theorem coprime_places {p q : Place L₀} (hp : p ≠ q) : IsCoprime p.asIdeal q.asIdeal :=
  Ideal.isCoprime_iff_sup_eq.mpr (p.isMaximal.coprime_of_ne q.isMaximal
    (fun he => hp (IsDedekindDomain.HeightOneSpectrum.ext he)))

theorem part_dvd (Y : ℝ) (I : Ideal (𝓞 L₀)) : (part Y I).val ∣ I := by
  rw [← (part_smooth Y I : Supported _ _).fact]
  refine prod_dvd_of_coprime (fun _ _ _ _ he => (coprime_places he).pow) ?_
  intro p hp
  rw [part_ord,if_pos (below_iff.mp hp)]
  exact pow_multiplicity_dvd _ _

theorem smooth.sub (hs : smooth Y I) (hj : J ∣ I) : smooth Y J :=
  ⟨ne_zero_of_dvd_ne_zero hs.1 hj,fun p hp => hs.2 p (hp.trans hj)⟩

theorem smooth.free (hs : smooth Y I₀.val) (hr : Range S₀ Λ Y) : Free I₀ S₀ := by
  intro p hp
  have hh : p ∉ below F.K Y := mt below_iff.mp (not_le.mpr (hr p hp).1)
  rw [← (hs : Supported _ _).fact]
  exact IsCoprime.prod_left fun q hq => (coprime_places (by rintro rfl; contradiction)).pow_left

theorem smooth.divisor (hs : smooth Y I) (hy : 0 ≤ Y) (hz : 0 < Z) (hb : Z ≤ logN I) :
    ∃ J₀ : NZ F.K, J₀.val ∣ I ∧ smooth Y J₀.val ∧ Z ≤ logN J₀.val ∧ logN J₀.val ≤ Z+Y := by
  induction hN : Ideal.absNorm I using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    by_cases ha : logN I ≤ Z+Y
    · exact ⟨⟨I,mem_nonZeroDivisors_of_ne_zero hs.1⟩,dvd_refl I,hs,hb,ha⟩
    have hd : ∃ p ∈ below F.K Y, p.asIdeal ∣ I := by
      by_contra! hu
      have h : logN I = 0 := by
        rw [(hs : Supported _ _).cost]
        exact sum_eq_zero fun p hp => by rw [ord,multiplicity_eq_zero_of_not_dvd (hu p hp)]; simp
      linarith
    obtain ⟨p,hp,J,hj⟩ := hd
    have hdiv : J ∣ I := hj.symm ▸ dvd_mul_left J p.asIdeal
    have ht := hs.sub hdiv
    have hv : logN I = log (primeSize p)+logN J := by
      rw [hj,logN_mul p.prime.ne_zero ht.1]; rfl
    have hu : Ideal.absNorm J < n := by
      rw [← hN]
      apply Nat.cast_lt (α := ℝ) |>.mp
      rw [← exp_logN hs.1,← exp_logN ht.1,exp_lt_exp]; linarith [log_prime p]
    obtain ⟨K',h₁,h₂,h₃,h₄⟩ := ih _ hu ht (by linarith [below_iff.mp hp]) rfl
    exact ⟨K',h₁.trans hdiv,h₂,h₃,h₄⟩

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

theorem rankin_debt {p : Place L₀} (hy : 2 ≤ Y) (hp : p ∈ below L₀ Y) :
    debt (1-1/Y) p ≤ 15*(prime p:ℝ)⁻¹ := by
  let x := (1-1/Y)*log (primeSize p)
  have hy' : 0 < Y := by linarith
  have ha : 1/2 ≤ 1-1/Y := by linarith [one_div_le_one_div_of_le (by norm_num) hy]
  have hx : 1/4 ≤ x := by unfold x; nlinarith [log_prime p]
  have ht : 5/4 ≤ exp x := by linarith [add_one_le_exp x]
  have hx' : log (primeSize p) ≤ 1 + x := by
    unfold x
    rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
    linarith [(div_le_one hy').mpr (below_iff.mp hp)]
  have hq : primeSize p ≤ 3 * exp x := by
    apply le_trans ((log_le_iff_le_exp (primeSize_pos _)).mp hx')
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos _).le
  change 1/(exp x-1) ≤ _
  rw [← div_eq_mul_inv,(div_le_div_iff₀ (by linarith : 0 < exp x - 1) (rat_pos p))]
  linarith [rat_size p]

theorem smooth_sum (hy : 2 ≤ Y) (hs : ∀ I ∈ 𝒜, smooth Y I.val)
    (hz : ∀ I ∈ 𝒜, Z ≤ logN I.val) :
    ∑ I ∈ 𝒜, (sizeI I)⁻¹ ≤ exp (15*((12+8*log (Y+1))*deg F.K) - Z/Y) := by
  have hy' : 0 < Y := by linarith
  have ha : 0 < 1 - 1/Y := by linarith [one_div_le_one_div_of_le (by norm_num) hy]
  have hp : ∀ p ∈ below F.K Y, log (prime p) ≤ Y := fun p hp =>
    (log_le_log (rat_pos _) (rat_size _)).trans (below_iff.mp hp)
  have h1 : ∑ p ∈ below F.K Y, debt (1-1/Y) p ≤ 15*((12+8*log (Y+1))*deg F.K) := by
    apply (sum_le_sum (fun p h => rankin_debt hy h)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (prime_sum hy'.le hp) (by norm_num)
  let A := 𝒜.image Subtype.val
  have hA : ∀ I ∈ A, Supported (below F.K Y) I := by
    intro I h
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp h
    exact hs _ hJ
  have h2 := (harmonic_bound hA ha).trans (exp_le_exp.mpr h1)
  unfold A at h2
  rw [sum_image Subtype.val_injective.injOn] at h2
  rw [exp_sub,le_div_iff₀ (exp_pos _),sum_mul]
  apply le_trans _ h2
  refine sum_le_sum fun I hI => ?_
  have e : exp (logN I.val) = sizeI I := exp_logN (nz I)
  rw [← e,← exp_neg,← exp_add,exp_le_exp]
  rw [neg_mul,sub_mul,one_mul,one_div,inv_mul_eq_div]
  linarith [div_le_div_of_nonneg_right (hz I hI) hy'.le]

theorem smooth_count (hy : 0 ≤ Y) (hs : ∀ I ∈ 𝒜, logN I.val ≤ Y) :
    (𝒜.card:ℝ) ≤ exp (Y+bonus F.K Y) := by
  have hb : ∀ I ∈ 𝒜.image Subtype.val, I ≠ 0 ∧ logN I ≤ Y := by
    intro I hI
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp hI
    exact ⟨nz J,hs J hJ⟩
  simpa only [card_image_of_injective _ Subtype.val_injective] using ideal_count hy hb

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

theorem fixed_test (rm : Room P F H) (hh : Ample P H)
    (hi : logN I₀.val ≤ L P.card/32) {i : ℕ × ℕ} (hn : i ∈ names H ×ˢ names H) :
    ∑ s ∈ P ×ˢ P with rm.tag s = i, rm.test I₀ s ≤
      (sizeI I₀)⁻¹ * (exp (L P.card+4*(4*H)^2)*P.card) := by
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hn
  let n := i.1*i.2
  have hp : 0 < n := Nat.mul_pos (names_prop hi₁).1 (names_prop hi₂).1
  have hl : (n:ℝ) ≤ exp (3*H) := by
    unfold n; rw [Nat.cast_mul]
    apply (mul_le_mul (names_prop hi₁).2 (names_prop hi₂).2 (Nat.cast_nonneg _) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]; linarith [rm.lower]
  have ha₁ : i.1 ∣ n := dvd_mul_right _ _
  have ha₂ : i.2 ∣ n := dvd_mul_left _ _
  have hb := (rm.span hh).pair (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole (Subset.refl P) hx ha₁ hl) (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole (Subset.refl P) hx ha₂ hl)
  have hs := hb.incidence_bound (I₀ := I₀) (by linarith [(rm.span hh).large])
  have ht : ∑ s ∈ P ×ˢ P with rm.tag s = i, rm.test I₀ s =
      incidence I₀ (rm.sheet P i.1) (dil n) (rm.sheet P i.2) (dil n) := by
    rw [incidence,← rm.tag_split]
    refine sum_congr rfl fun s h => rm.test_eq (mem_filter.mp h).1 ?_ _
    exact congrArg (fun t => t.1*t.2) (mem_filter.mp h).2
  rw [ht]
  apply hs.trans
  have := sizeI_pos I₀
  have hh' : (P.card:ℝ) = √(P.card:ℝ)*√(P.card:ℝ) := (Real.mul_self_sqrt (by positivity)).symm
  conv_rhs => rw [hh']
  gcongr <;> exact rm.range_sheet _ _

theorem all_test (rm : Room P F H) (hh : Ample P H)
    (hi : logN I₀.val ≤ L P.card/32) :
    ∑ s ∈ P ×ˢ P, rm.test I₀ s ≤
      exp (70*H^2)*P.card^2*(sizeI I₀)⁻¹ := by
  rw [← sum_fiberwise_of_maps_to (g := rm.tag) (fun _ h => rm.pair_name h)]
  apply (sum_le_sum (fun i hi' => fixed_test rm hh hi hi')).trans
  rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,exp_add,exp_length (rm.populated hh)]
  have h : ((names H).card:ℝ)*(names H).card*exp (4*(4*H)^2)*2 ≤ exp (70*H^2) := by
    apply le_trans (b := exp H * exp H * exp (4*(4*H)^2)*exp 1)
    · gcongr <;> first | exact names_le _ | linarith [add_one_le_exp 1]
    simp only [← exp_add,exp_le_exp]
    nlinarith [rm.min]
  have := sizeI_pos I₀
  linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (P.card:ℝ)^2*(sizeI I₀)⁻¹)]

theorem pass_test (rm : Room P F H) (hh : Ample P H)
    (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hi : logN I₀.val ≤ L P.card/32) (hf : Free I₀ S₀) :
    ∑ s ∈ pass F S₀ P, rm.test I₀ s ≤
      (passingRate S₀*P.card^2) * exp (71*H^2) * (sizeI I₀)⁻¹ := by
  have hs := (rm.extra_sieve hh hy hr zero_le_one le_rfl hf hi
    (Subset.refl _) (Subset.refl _)).upper
  have e : ∑ s ∈ P ×ˢ P, rm.test I₀ s * value F 1 S₀ s =
      ∑ s ∈ pass F S₀ P, rm.test I₀ s := by
    simp only [value_pass,mul_ite,mul_one,mul_zero,pass,kept,sum_filter]
  rw [e,model,one_mul,Real.mul_self_sqrt (Nat.cast_nonneg _)] at hs
  have hp : 0 ≤ passingRate S₀ := (omega_pos _).le
  change _ ≤ passingRate S₀ * _ at hs
  apply hs.trans
  have h : 1.05*exp (70*H^2) + exp (-Y/3) ≤ exp (71*H^2) := by
    rw [show 71*H^2 = H^2+70*H^2 by ring,exp_add]
    have he : 3 ≤ exp (H^2) := by nlinarith [rm.min,add_one_le_exp (H^2)]
    have he' : 1 ≤ exp (70*H^2) := one_le_exp_iff.mpr (by positivity)
    nlinarith [tiny_error (hy.lower rm.min)]
  have := sizeI_pos I₀
  linarith [mul_le_mul_of_nonneg_left (all_test rm hh hi) hp,
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ passingRate S₀*P.card^2*(sizeI I₀)⁻¹)]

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

def low (rm : Room P F H) (Y : ℝ) (s : Segment) := part Y (principal (rm.integer s))

theorem bad_support (rm : Room P F H) (hh : Ample P H)
    (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hz : 0 < Z) (hl : Z+Y ≤ L P.card/32)
    (hs : D ⊆ pass F S₀ P) (hb : ∀ s ∈ D, Z ≤ logN (low rm Y s).val) :
    (D.card:ℝ) ≤ passingRate S₀*P.card^2 *
      exp (71*H^2 + 15*((12+8*log (Y+1))*deg F.K) - Z/Y) := by
  have hy' : 2 ≤ Y := by linarith [hy.lower rm.min]
  have he (s : D) := (part_smooth Y (principal (rm.integer s.val))).divisor
    (by linarith) hz (hb s.val s.property)
  choose f hf using he
  let 𝒜 := D.attach.image f
  have ok (I) (hi : I ∈ 𝒜) : smooth Y I.val ∧ Z ≤ logN I.val ∧ logN I.val ≤ Z+Y := by
    obtain ⟨s,_,rfl⟩ := mem_image.mp hi
    exact (hf s).2
  have all (s) (h : s ∈ D) : ∃ I ∈ 𝒜, rm.test I s = 1 := by
    let x : D := ⟨s,h⟩
    have hi : (f x).val ∣ principal (rm.integer s) := (hf x).1.trans (part_dvd Y _)
    exact ⟨f x,mem_image_of_mem f (mem_attach D x),
      if_pos (Ideal.dvd_span_singleton.mp hi)⟩
  let R := passingRate S₀ * P.card^2
  apply le_trans (b := ∑ I ∈ 𝒜, R * exp (71*H^2) * (sizeI I)⁻¹)
  · apply cover_sum (fun s I => rm.test I s = 1) all
    intro I hI D' hD' hd'
    obtain ⟨hi,_,hk⟩ := ok I hI
    have hd : (D'.card:ℝ) = ∑ s ∈ D', rm.test I s := by
      rw [sum_congr rfl hd',sum_const,nsmul_eq_mul,mul_one]
    rw [hd]
    exact (sum_le_sum_of_subset_of_nonneg (hD'.trans hs)
      (fun s _ _ => rm.test_nonneg I s)).trans (pass_test rm hh hy hr (hk.trans hl) (hi.free hr))
  rw [← mul_sum,sub_eq_add_neg,add_assoc,exp_add (71*H^2),← mul_assoc]
  have h0 : 0 ≤ R := mul_nonneg (omega_pos _).le (by positivity)
  exact mul_le_mul_of_nonneg_left
    (smooth_sum hy' (fun I hi => (ok I hi).1) (fun I hi => (ok I hi).2.1)) (by positivity)

theorem small_orders (rm : Room P F H) (hh : Ample P H)
    (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hz : 0 < Z) (hl : Z+Y ≤ L P.card/32)
    (hgain : 71*H^2 + 15*((12+8*log (Y+1))*deg F.K) + X ≤ Z/Y) :
    ((pass F S₀ P).filter (fun s => Z < logN (low rm Y s).val)).card ≤
      passingRate S₀*P.card^2 * exp (-X) := by
  refine (bad_support rm hh hy hr hz hl (filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2.le)).trans ?_
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith))
    (mul_nonneg (omega_pos _).le (by positivity))

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
