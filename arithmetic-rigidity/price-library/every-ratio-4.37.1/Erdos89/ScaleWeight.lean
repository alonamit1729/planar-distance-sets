module

public import Erdos89.InvariantIdeal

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

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open NumberField.mixedEmbedding
open scoped NNReal ENNReal
variable {I J' : Ideal (𝓞 L₀)} {v₁ w₁ : 𝓞 L₀}

def logN (I : Ideal (𝓞 L₀)) := log (Ideal.absNorm I)
def delta (K : Type) [Field K] [NumberField K] := log |(NumberField.discr K:ℝ)|
def deg (K : Type) [Field K] [NumberField K] : ℝ := Module.finrank ℚ K

theorem exp_logN (hi : I ≠ 0) : exp (logN I) = Ideal.absNorm I :=
  exp_log (by exact_mod_cast Nat.pos_of_ne_zero (norm_nonzero hi))

theorem logN_nonneg (hi : I ≠ 0) : 0 ≤ logN I :=
  log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (norm_nonzero hi))

theorem logN_mul (hi : I ≠ 0) (hj : J' ≠ 0) : logN (I*J') = logN I + logN J' := by
  apply exp_injective
  rw [exp_logN (mul_ne_zero hi hj),exp_add,exp_logN hi,exp_logN hj,map_mul,Nat.cast_mul]

theorem exp_delta (K : Type) [Field K] [NumberField K] : exp (delta K) = |(NumberField.discr K:ℝ)| :=
  exp_log (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero _)))

theorem deg_pos (K : Type) [Field K] [NumberField K] : 0 < deg K := by
  unfold deg
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)

def frac (hi : I ≠ 0) : (FractionalIdeal (𝓞 L₀)⁰ L₀)ˣ :=
  Units.mk0 I (FractionalIdeal.coeIdeal_ne_zero.mpr hi)

theorem minkowski_log (hi : I ≠ 0) :
    (minkowskiBound L₀ (frac hi)).toReal < exp (logN I + delta L₀ / 2 + 2*deg L₀) := by
  have hv := covolume_idealLattice L₀ (frac hi)
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice _ _),
    MeasureTheory.measureReal_def] at hv
  have hf : FractionalIdeal.absNorm (frac hi).val = (Ideal.absNorm I:ℚ) :=
    FractionalIdeal.coeIdeal_absNorm _
  rw [hf,Rat.cast_natCast] at hv
  rw [minkowskiBound, ENNReal.toReal_mul, ENNReal.toReal_pow, mixedEmbedding.finrank,
    ENNReal.toReal_ofNat,hv,exp_add,exp_add,exp_logN hi,exp_half,exp_delta]
  have h1 := Nat.pos_of_ne_zero (norm_nonzero hi)
  have h2 := abs_pos.mpr (Int.cast_ne_zero (α := ℝ) |>.mpr (discr_ne_zero L₀))
  refine mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ?_ ?_ (by positivity) (by positivity)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hp := deg_pos L₀
  have he : (2:ℝ)^Module.finrank ℚ L₀ ≤ exp (deg L₀) := by
    refine (pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1] :
      (2:ℝ) ≤ exp 1) _).trans_eq ?_
    rw [← exp_nat_mul,mul_one]; rfl
  exact he.trans_lt (exp_lt_exp.mpr (by linarith))


end Descent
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

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open NumberField.mixedEmbedding
open scoped NNReal ENNReal
variable {I J' : Ideal (𝓞 L₀)} {v₁ w₁ : 𝓞 L₀}

theorem small_point (hi : I ≠ 0) (f : InfinitePlace L₀ → ℝ)
    (hs : logN I + delta L₀/2 + 2*deg L₀ ≤ ∑ w, (w.mult:ℝ) * f w) :
    ∃ y ∈ I, y ≠ 0 ∧ ∀ w : InfinitePlace L₀, w (y:L₀) ≤ exp (f w) := by
  let g (w : InfinitePlace L₀) : ℝ≥0 := ⟨exp (f w),(exp_pos _).le⟩
  have hv : minkowskiBound L₀ (frac hi) < MeasureTheory.volume (convexBodyLT L₀ g) := by
    rw [convexBodyLT_volume]
    have he : (1:ℝ≥0∞) ≤ convexBodyLTFactor L₀ := by
      exact_mod_cast one_le_convexBodyLTFactor L₀
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_left (by simp) he)
    rw [← ENNReal.toReal_lt_toReal (minkowskiBound_lt_top _ _).ne ENNReal.coe_ne_top,
      ENNReal.coe_toReal,NNReal.coe_prod]
    refine (minkowski_log hi).trans_le ((exp_le_exp.mpr hs).trans_eq ?_)
    rw [exp_sum]
    exact prod_congr rfl fun w _ => by rw [exp_nat_mul,NNReal.coe_pow]; rfl
  obtain ⟨u,hu,h₀,h⟩ := exists_ne_zero_mem_ideal_lt L₀ (frac hi) hv
  obtain ⟨y,hy,rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 L₀)⁰ (I := I)).mp hu
  exact ⟨y,hy,fun e => h₀ (by rw [e,map_zero]),fun w => (h w).le⟩


end Descent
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

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open NumberField.mixedEmbedding
open scoped NNReal ENNReal
variable {I J' : Ideal (𝓞 L₀)} {v₁ w₁ : 𝓞 L₀}

def ell (σ : L₀ →+* ℂ) (x : 𝓞 L₀) := log ‖emb σ x‖

theorem ell_pos (σ : L₀ →+* ℂ) (hv : v₁ ≠ 0) : 0 < ‖emb σ v₁‖ :=
  norm_pos_iff.mpr (fun e => hv ((σ.injective.comp (IsFractionRing.injective (𝓞 L₀) L₀))
    (e.trans (map_zero (emb σ)).symm)))

theorem ell_mul (σ : L₀ →+* ℂ) (hv : v₁ ≠ 0) (hw : w₁ ≠ 0) :
    ell σ (v₁*w₁) = ell σ v₁ + ell σ w₁ := by
  rw [ell, map_mul,norm_mul,log_mul (ell_pos σ hv).ne' (ell_pos σ hw).ne']
  rfl

theorem ell_sum (hv : v₁ ≠ 0) : ∑ σ : L₀ →+* ℂ, ell σ v₁ = logN (principal v₁) := by
  rw [logN,integral_norm,log_prod (fun σ _ => (ell_pos σ hv).ne')]
  rfl

theorem norm_log (x : L₀) (hx : x ≠ 0) :
    ∑ w : InfinitePlace L₀, (w.mult:ℝ)*log (w x) = log (↑|(Algebra.norm ℚ) x|:ℝ) := by
  rw [← InfinitePlace.prod_eq_abs_norm,log_prod (fun w _ =>
    pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne')]
  simp only [log_pow]

theorem scale_weight (hi : I ≠ 0) (x : L₀) (hx : x ≠ 0)
    (hX : log (↑|(Algebra.norm ℚ) x|:ℝ) = X) :
    ∃ y ∈ I, y ≠ 0 ∧ ∀ σ : L₀ →+* ℂ,
      (2*ell σ y + log ‖σ x‖)*deg L₀ ≤ 2*logN I + delta L₀ + 4*deg L₀ + X := by
  let R := 2*logN I + delta L₀ + 4*deg L₀ + X
  let f (w : InfinitePlace L₀) := (R/deg L₀ - log (w x))/2
  have hd := deg_pos L₀
  have hsum : ∑ w : InfinitePlace L₀, (w.mult:ℝ) = deg L₀ := by
    rw [← Nat.cast_sum,InfinitePlace.sum_mult_eq]; rfl
  have hs : logN I + delta L₀/2 + 2*deg L₀ ≤ ∑ w, (w.mult:ℝ)*f w := by
    simp only [f,← mul_div_assoc,mul_sub,← sum_div,sum_sub_distrib,
      ← Finset.sum_mul,hsum,norm_log x hx,hX,mul_div_cancel_left₀ _ hd.ne']
    dsimp [R]
    linarith
  obtain ⟨y,hy,h₀,h⟩ := small_point hi f hs
  refine ⟨y,hy,h₀,fun σ => ?_⟩
  have h₁ : ell σ y ≤ (R/deg L₀ - log ‖σ x‖)/2 :=
    (log_le_iff_le_exp (ell_pos σ h₀)).mpr (h (InfinitePlace.mk σ))
  exact (le_div_iff₀ hd).mp (by change _ ≤ R/deg L₀; linarith only [h₁])


end Descent
end Erdos89.Rotation

end
