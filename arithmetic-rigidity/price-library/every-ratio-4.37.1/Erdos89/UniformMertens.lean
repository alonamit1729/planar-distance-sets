module

public import Erdos89.RotationBox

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

namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀ : Finset (Place F.K)} {p₀ : Place F.K} {v₀ : 𝓞 F.K}

theorem rank_bound (hn : 0 < n) (hh : log n ≤ H) :
    (rankOfDiscrBdd n:ℝ) ≤ 2*(H+3) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hH := (log_nonneg hn').trans hh
  have hl : (1:ℝ)/2 ≤ log (3*π/4) :=
    (by linarith [log_two_gt_d9] : (1:ℝ)/2 ≤ log 2).trans
      (log_le_log (by norm_num) (by linarith [pi_gt_three]))
  have hp : 0 < log (3*π/4) := by linarith
  have hq : 0 ≤ log (9/4*(n:ℝ)) := log_nonneg (by linarith)
  rw [rankOfDiscrBdd,Nat.cast_max,Nat.cast_one]
  apply max_le (by linarith)
  refine (Nat.floor_le (div_nonneg hq hp.le)).trans ((div_le_iff₀ hp).mpr ?_)
  rw [log_mul (by norm_num) (by positivity)]
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/4)]

theorem hermite_bound (hn : 0 < n) (hh : log n ≤ H) :
    (boundOfDiscBdd n:ℝ)+1 ≤ exp (3*H+10) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hH := (log_nonneg hn').trans hh
  have he : (n:ℝ) ≤ exp H := (log_le_iff_le_exp (by positivity)).mp hh
  have hs : √(n:ℝ) ≤ exp H := le_trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩) he
  have hp : (2:ℝ)^rankOfDiscrBdd n ≤ exp (2*(H+3)) := by
    refine (pow_le_pow_left₀ (by norm_num)
      (by linarith [add_one_le_exp 1] : (2:ℝ) ≤ exp 1) _).trans ?_
    rw [← exp_nat_mul, mul_one,exp_le_exp]
    exact rank_bound hn hh
  have h := mul_le_mul hs hp (by positivity) (exp_pos _).le
  rw [← exp_add] at h
  unfold boundOfDiscBdd
  push_cast
  rw [show 3*H+10=H+2*(H+3)+4 by ring,exp_add]
  nlinarith [add_one_le_exp 4,one_le_exp (by positivity : 0 ≤ H+2*(H+3))]

theorem discr_log_nonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ log |(NumberField.discr K:ℝ)| := by
  apply log_nonneg
  exact_mod_cast (Int.one_le_abs (discr_ne_zero K))


end PrimeMass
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

namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀ : Finset (Place F.K)} {p₀ : Place F.K} {v₀ : 𝓞 F.K}

theorem generator (F : StableField) {B : ℝ≥0} (hB : minkowskiBound F.K 1 < B) :
    ∃ v : 𝓞 F.K, ℚ⟮(v:F.K)⟯ = ⊤ ∧ ∀ σ, ‖emb σ v‖ ≤ (B:ℝ)+1 := by
  rcases (InfinitePlace.mk F.K.subtype).isReal_or_isComplex with hr|hc
  · have hl : (1:ℝ≥0∞) ≤ convexBodyLTFactor F.K :=
      by exact_mod_cast one_le_convexBodyLTFactor F.K
    obtain ⟨v,hv,he⟩ := exists_primitive_element_lt_of_isReal F.K hr (B := B)
      (hB.trans_le (le_mul_of_one_le_left (by simp) hl))
    refine ⟨v,hv,?_⟩
    intro σ
    refine (he (InfinitePlace.mk σ)).le.trans ?_
    push_cast
    exact max_le (by linarith) (by simp)
  have hl : (1:ℝ≥0∞) ≤ convexBodyLT'Factor F.K :=
    by exact_mod_cast one_le_convexBodyLT'Factor F.K
  obtain ⟨v,hv,he⟩ := exists_primitive_element_lt_of_isComplex F.K hc (B := B)
    (hB.trans_le (le_mul_of_one_le_left (by simp) hl))
  refine ⟨v,hv,?_⟩
  intro σ
  exact (he (InfinitePlace.mk σ)).le.trans
    (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [B.coe_nonneg]⟩)

theorem generator_bound (h : log |(NumberField.discr F.K:ℝ)| ≤ H) :
    ∃ v : 𝓞 F.K, ℚ⟮(v:F.K)⟯ = ⊤ ∧ ∀ σ, ‖emb σ v‖ ≤ exp (3*H+10) := by
  let n := (NumberField.discr F.K).natAbs
  have hn : 0 < n := Int.natAbs_pos.mpr (discr_ne_zero _)
  have he : (n:ℝ) = |(NumberField.discr F.K:ℝ)| := by 
    rw [← Int.cast_natCast, show (n:ℤ) = |NumberField.discr F.K| by exact Int.natCast_natAbs _, Int.cast_abs]
  have hh : |NumberField.discr F.K| ≤ (n:ℤ) := by rw [Int.natCast_natAbs]
  obtain ⟨v,hv,hg⟩ := generator F (minkowskiBound_lt_boundOfDiscBdd hh)
  exact ⟨v,hv,fun σ => (hg σ).trans (hermite_bound hn (he.symm ▸ h))⟩


end PrimeMass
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

namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀ : Finset (Place F.K)} {p₀ : Place F.K} {v₀ : 𝓞 F.K}

def height (F : StableField) (H : ℝ) := F.degree*(3*H+10)

theorem frame (h : log |(NumberField.discr F.K:ℝ)| ≤ H) :
    Nonempty (Frame F (height F H)) := by
  obtain ⟨v,hv,hg⟩ := generator_bound h
  have hi : IsIntegral ℚ (v:F.K) := Algebra.IsIntegral.isIntegral _
  have he : Algebra.adjoin ℚ {(v:F.K)} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,
      hv,IntermediateField.top_toSubalgebra]
  let p := PowerBasis.ofAdjoinEqTop hi he
  let e : Fin p.dim ≃ Idx F := finCongr p.finrank.symm
  have hH := (discr_log_nonneg _).trans h
  refine ⟨⟨fun i => v^(e.symm i).val, p.basis.reindex e,?_,?_⟩⟩
  · intro i
    rw [Module.Basis.reindex_apply,p.basis_eq_pow,show p.gen = (v:F.K) from
      PowerBasis.ofAdjoinEqTop_gen hi he]
    simp
  intro i
  apply mem_box.mpr
  intro σ
  rw [map_pow,norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hg σ) _).trans ?_
  rw [← exp_nat_mul,height,exp_le_exp]
  have ht : (e.symm i).val ≤ F.degree := (e.symm i).isLt.le.trans_eq p.finrank.symm
  gcongr

variable (B₀ : Frame F a)

def sumDigit (f : Idx F → Fin m) : 𝓞 F.K :=
  ∑ i, ((f i).val:𝓞 F.K) * B₀.v i

theorem digit_cast (f : Idx F → Fin m) :
    (sumDigit B₀ f:F.K) = ∑ i, ((f i).val:ℚ) • B₀.basis i := by
  have he (i) : (algebraMap (𝓞 F.K) F.K) (B₀.v i) = B₀.basis i := B₀.agrees _
  change algebraMap (𝓞 F.K) F.K (∑ i, _) = _
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_natCast,he, Nat.cast_smul_eq_nsmul,nsmul_eq_mul]

theorem digit_inj (m : ℕ) : Function.Injective (sumDigit B₀ (m := m)) := by
  intro f g h
  have he := congrArg (fun x : 𝓞 F.K => (x:F.K)) h
  change (sumDigit B₀ f:F.K) = sumDigit B₀ g at he
  rw [digit_cast,digit_cast] at he
  have hi := Fintype.linearIndependent_iffₛ.mp B₀.basis.linearIndependent _ _ he
  ext i
  exact_mod_cast hi i


end PrimeMass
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

namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀ : Finset (Place F.K)} {p₀ : Place F.K} {v₀ : 𝓞 F.K}

variable (B₀ : Frame F a)

def cube (m : ℕ) := (univ : Finset (Idx F → Fin m)).image (sumDigit B₀)

theorem card_cube (m : ℕ) : (cube B₀ m).card = m^F.degree := by
  rw [cube,card_image_of_injective _ (digit_inj B₀ m),card_univ,Fintype.card_fun]
  simp [Idx]

theorem cube_mem (hx : v₀ ∈ cube B₀ m) :
    v₀ ∈ Lattice.box F.K (F.degree*m*exp a) := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp hx
  apply mem_box.mpr
  intro σ
  rw [sumDigit,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Idx F, (m:ℝ)*exp a := by
      refine sum_le_sum fun i _ => ?_
      rw [map_mul,map_natCast,norm_mul, Complex.norm_natCast]
      exact mul_le_mul (Nat.cast_le.mpr (f i).isLt.le) (mem_box.mp (B₀.size i) σ)
        (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; simp [Idx,mul_assoc]

def allowance (F : StableField) (a : ℝ) := F.degree*(F.degree+2+a)

theorem cube_diff {x y : 𝓞 F.K} (hx : x ∈ cube B₀ m) (hy : y ∈ cube B₀ m)
    (hm : (m:ℝ) ≤ exp (X/F.degree)+1) (hX : 0 ≤ X) :
    (Ideal.absNorm (principal (x-y)):ℝ) ≤ exp (X + allowance F a) := by
  have he : 1 ≤ exp (X/F.degree) := one_le_exp (by positivity)
  have hf : (F.degree:ℝ) ≤ exp (F.degree:ℝ) := by linarith [add_one_le_exp (F.degree:ℝ)]
  have hn : 2*F.degree*m ≤ exp (F.degree:ℝ) * exp 2 * exp (X/F.degree) := by
    calc
      _ ≤ 2*exp (F.degree:ℝ) * (2*exp (X/F.degree)) := by gcongr; linarith
      _ = exp (F.degree:ℝ)*(2*2)*exp (X/F.degree) := by ring
      _ ≤ _ := by gcongr; rw [show (2:ℝ) = 1+1 by norm_num,exp_add]; nlinarith [add_one_le_exp 1]
  have ht : x-y ∈ Lattice.box F.K (exp (X/F.degree+(F.degree+2+a))) := by
    apply mem_box.mpr
    intro σ
    rw [map_sub]
    have hb := (norm_sub_le (emb σ x) (emb σ y)).trans
      (add_le_add (mem_box.mp (cube_mem B₀ hx) σ) (mem_box.mp (cube_mem B₀ hy) σ))
    simp only [exp_add]
    exact hb.trans (by linarith only [mul_le_mul_of_nonneg_right hn (exp_pos a).le])
  have hp : (F.degree:ℝ) ≠ 0 := by exact_mod_cast F.degree_pos.ne'
  have h := principal_bound ht
  rw [← exp_nat_mul, ← StableField.degree,mul_add,mul_div_cancel₀ _ hp] at h
  exact h


end PrimeMass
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

namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀ : Finset (Place F.K)} {p₀ : Place F.K} {v₀ : 𝓞 F.K}

variable {S₀ : Finset (𝓞 F.K)}

def hits (S₀ : Finset (𝓞 F.K)) (p : Place F.K) :=
  S₀.offDiag.filter fun t => t.1 - t.2 ∈ p.asIdeal

theorem lower_nat (S₀ : Finset (𝓞 F.K)) (p : Place F.K) :
    S₀.card^2 ≤ Ideal.absNorm p.asIdeal * ((hits S₀ p).card + S₀.card) := by
  let := Fintype.ofFinite (𝓞 F.K ⧸ p.asIdeal)
  let f := Ideal.Quotient.mk p.asIdeal
  have h := comparisons_cs (S := S₀) (f := f) (B := univ) (fun x _ => mem_univ _)
  rw [card_univ, ← Nat.card_eq_fintype_card] at h
  rw [Ideal.absNorm_apply]
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  have he : comparisons S₀ f ⊆ hits S₀ p ∪ S₀.diag := by
    intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    obtain ⟨h₁,h₂⟩ := mem_product.mp ht
    by_cases h : t.1 = t.2
    · exact mem_union_right _ (mem_diag.mpr ⟨h₁,h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨h₁,h₂,h⟩,Ideal.Quotient.eq.mp he⟩)
  simpa only [diag_card] using (card_le_card he).trans (card_union_le _ _)

theorem total_log (S₀ : Finset (𝓞 F.K)) (I₀ : Finset (Place F.K))
    (hs : ∀ x ∈ S₀, ∀ y ∈ S₀, (Ideal.absNorm (principal (x-y)):ℝ) ≤ exp X)
    (hp : 0 ≤ X) :
    ∑ p ∈ I₀, log (primeSize p)*(hits S₀ p).card ≤ X*S₀.card^2 := by
  simp only [hits, ← nsmul_eq_mul', ← sum_const, sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ S₀.offDiag, X := by
      refine sum_le_sum fun t ht => ?_
      rw [← sum_filter,← log_prod (fun p _ => (primeSize_pos p).ne')]
      apply (log_le_iff_le_exp (prod_pos fun p _ => primeSize_pos p)).mpr
      obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp ht
      refine le_trans ?_ (hs _ h₁ _ h₂)
      simp only [primeSize, ← Nat.cast_prod]
      apply Nat.cast_le.mpr
      apply Nat.le_of_dvd (norm_pos (sub_ne_zero.mpr hne))
      exact PrimeCount.support_product fun p h =>
        Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (mem_filter.mp h).2)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul,mul_comm X]
      gcongr
      rw [offDiag_card]
      rw [sq]
      exact_mod_cast (Nat.sub_le (S₀.card*S₀.card) S₀.card)


end PrimeMass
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

namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀ : Finset (Place F.K)} {p₀ : Place F.K} {v₀ : 𝓞 F.K}

variable {S₀ : Finset (𝓞 F.K)}

theorem collision_bound (h : primeSize p₀ * (1+T) ≤ S₀.card) (hT : 0 ≤ T) :
    (log (primeSize p₀) / primeSize p₀) * (S₀.card^2*T) ≤
      log (primeSize p₀) * (hits S₀ p₀).card * (1+T) := by
  have hs : (S₀.card:ℝ)^2 ≤ primeSize p₀ * ((hits S₀ p₀).card + S₀.card) := by
    unfold primeSize
    exact_mod_cast lower_nat S₀ p₀
  rw [div_mul_eq_mul_div,div_le_iff₀ (primeSize_pos _)]
  have hl := Real.log_pos (one_lt_primeSize p₀)
  have hd : (S₀.card:ℝ)^2*T ≤ (hits S₀ p₀).card*(1+T)*primeSize p₀ := by
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ 1+T by positivity),
      mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) S₀.card)]
  simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left hd hl.le

def logs (I₀ : Finset (Place F.K)) := ∑ p ∈ I₀, log (primeSize p)/primeSize p

theorem weighted (B₀ : Frame F a) (hY : 1 ≤ Y) (ha : 0 ≤ a)
    (h : ∀ p ∈ I₀, log (primeSize p) ≤ Y) :
    logs I₀ * √Y ≤ (Y+√Y+allowance F a)*(1+√Y) := by
  let X := Y + √Y
  have hX : 0 ≤ X := by unfold X; positivity
  let m := ⌈exp (X/F.degree)⌉₊
  let S₀ := cube B₀ m
  have hn : exp X ≤ S₀.card := by
    dsimp [S₀]
    rw [card_cube,Nat.cast_pow]
    have hd : (F.degree:ℝ) ≠ 0 := by exact_mod_cast F.degree_pos.ne'
    have hb := pow_le_pow_left₀ (exp_pos (X/F.degree)).le
      (Nat.le_ceil (exp (X/F.degree))) F.degree
    rwa [← exp_nat_mul, mul_div_cancel₀ _ hd] at hb
  have hl : 0 < (S₀.card:ℝ) := (exp_pos _).trans_le hn
  have hm : (m:ℝ) ≤ exp (X/F.degree)+1 := (Nat.ceil_lt_add_one (exp_pos _).le).le
  have he := total_log S₀ I₀ (fun x hx y hy => cube_diff B₀ hx hy hm hX)
    (by unfold allowance; positivity)
  apply le_of_mul_le_mul_right _ (pow_pos hl 2)
  rw [mul_right_comm (logs _),mul_assoc (logs _),mul_right_comm _ (1+√Y)]
  unfold logs
  rw [sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1+√Y))
  rw [sum_mul]
  refine sum_le_sum fun p hp => collision_bound (le_trans ?_ hn) (sqrt_nonneg _)
  rw [show X = Y+√Y from rfl,exp_add]
  exact mul_le_mul ((log_le_iff_le_exp (primeSize_pos _)).mp (h _ hp))
    (by linarith [add_one_le_exp (√Y)]) (by positivity) (exp_pos _).le


end PrimeMass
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

namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀ : Finset (Place F.K)} {p₀ : Place F.K} {v₀ : 𝓞 F.K}

theorem logs_bound (B₀ : Frame F a) (ha : 0 ≤ a) (hZ : 1 ≤ Z) (hz : allowance F a ≤ Z)
    (hY : Z ≤ Y) (h : ∀ p ∈ I₀, log (primeSize p) ≤ Y) :
    logs I₀ ≤ Y + 2*√Y + 3*Z := by
  have hy := hZ.trans hY
  have hs := Real.le_sqrt_of_sq_le (show (1:ℝ)^2 ≤ Y by simpa)
  have he := weighted B₀ hy ha h
  apply le_of_mul_le_mul_right _ (show 0 < √Y by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right hz (show 0 ≤ 1+√Y by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ Z by positivity),
    mul_le_mul_of_nonneg_right hZ (Real.sqrt_nonneg Y),Real.sq_sqrt (show 0 ≤ Y by positivity)]

theorem transfer_sqrt (hb : 0 < b) (hy : b ≤ Y) :
    √b*(1/b - 1/Y) ≤ 2*(1/√b - 1/√Y) := by
  have hY := hb.trans_le hy
  have h₁ := Real.sqrt_pos_of_pos hb
  have h₂ := Real.sqrt_pos_of_pos hY
  have hg : ∀ x y : ℝ, 0 < x → 0 < y →
      x*(1/x^2 - 1/y^2) ≤ 2*(1/x - 1/y) := by
    intro x y hx hy
    field_simp
    nlinarith [sq_nonneg (x-y)]
  simpa only [Real.sq_sqrt hb.le,Real.sq_sqrt hY.le] using hg _ _ h₁ h₂

def gain (Z Y : ℝ) :=
  log (Y/Z) + 4*(1/√Z - 1/√Y) + 3*Z*(1/Z - 1/Y)

theorem transfer (hZ : 0 < Z) (hb : Z ≤ b) (hy : b ≤ Y)
    (hK : K ≤ b + 2*√b + 3*Z) : K/b + gain Z b ≤ K/Y + gain Z Y := by
  have hp := hZ.trans_le hb
  have hY := hp.trans_le hy
  have he : b*(1/b - 1/Y) ≤ log Y - log b := by
    have ht := log_le_sub_one_of_pos (div_pos hp hY)
    rw [log_div hp.ne' hY.ne'] at ht
    rw [mul_sub,mul_one_div_cancel hp.ne',mul_one_div]
    linarith only [ht]
  have hg := mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr (one_div_le_one_div_of_le hp hy))
  unfold gain
  rw [log_div hp.ne' hZ.ne', log_div hY.ne' hZ.ne', div_eq_mul_one_div K,
    div_eq_mul_one_div K Y]
  linarith only [hg, transfer_sqrt hp hy, he]


end PrimeMass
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

namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀ : Finset (Place F.K)} {p₀ : Place F.K} {v₀ : 𝓞 F.K}

theorem partial_sum (B₀ : Frame F a) (ha : 0 ≤ a) (hZ : 1 ≤ Z) (hz : allowance F a ≤ Z)
    (hY : Z ≤ Y) (h : ∀ p ∈ I₀, Z ≤ log (primeSize p) ∧ log (primeSize p) ≤ Y) :
    ∑ p ∈ I₀, 1 / primeSize p ≤ logs I₀/Y + gain Z Y := by
  have h₀ : 0 < Z := by positivity
  induction I₀ using Finset.strongInductionOn generalizing Y with
  | _ S ih =>
    by_cases he : S.Nonempty
    · obtain ⟨p,hp,hm⟩ := exists_max_image S (fun p => log (primeSize p)) he
      obtain ⟨hl,hu⟩ := h p hp
      have hi := ih _ (erase_ssubset hp) hl (fun q hq => by
        have hq' := (mem_erase.mp hq).2
        exact ⟨(h _ hq').1,hm _ hq'⟩)
      refine le_trans ?_ (transfer h₀ hl hu (logs_bound B₀ ha hZ hz hl hm))
      have hd : logs S = logs (S.erase p) + log (primeSize p)/primeSize p :=
        (sum_erase_add S (fun q => log (primeSize q)/primeSize q) hp).symm
      rw [← sum_erase_add S _ hp,hd,add_div,div_right_comm _ (primeSize p),
        div_self (h₀.trans_le hl).ne']
      linarith
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty, logs, sum_empty, zero_div,zero_add,
      ← show gain Z Z = 0 by simp [gain,h₀.ne']]
    simpa only [zero_div,zero_add] using
      transfer h₀ (le_refl Z) hY (K := 0) (by positivity)

def threshold (F : StableField) (H : ℝ) := allowance F (height F H)

theorem mertens (hd : log |(NumberField.discr F.K:ℝ)| ≤ H)
    (hZ : 1 ≤ Z) (hz : threshold F H ≤ Z) (hY : Z ≤ Y)
    (h : ∀ p ∈ I₀, Z ≤ log (primeSize p) ∧ log (primeSize p) ≤ Y) :
    ∑ p ∈ I₀, 1 / primeSize p ≤ log (Y/Z) + 13 := by
  obtain ⟨B₀⟩ := frame hd
  have hH := (discr_log_nonneg _).trans hd
  have ha : 0 ≤ height F H := by unfold height; positivity
  refine (partial_sum B₀ ha hZ hz hY h).trans ?_
  have h₁ : 0 < Z := by positivity
  have h₂ := h₁.trans_le hY
  have hs := Real.le_sqrt_of_sq_le (show (1:ℝ)^2 ≤ Z by simpa)
  have he : logs I₀/Y ≤ 6 := by
    rw [div_le_iff₀ h₂]
    have ht := logs_bound B₀ ha hZ hz hY (fun p hp => (h _ hp).2)
    have hg := hs.trans (Real.sqrt_le_sqrt hY)
    nlinarith only [ht,hY,hg,Real.sq_sqrt h₂.le]
  have hf : 1 / √Z ≤ 1 := (div_le_iff₀ (by positivity : 0 < √Z)).mpr (by simpa)
  unfold gain
  rw [mul_sub (3*Z),mul_assoc (3:ℝ),mul_one_div_cancel h₁.ne']
  linarith only [he,hf,show 0 ≤ 3*Z*(1/Y) by positivity,show 0 ≤ 1/√Y by positivity]


end PrimeMass
end Erdos89.Rotation

end
