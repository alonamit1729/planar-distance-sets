module

public import Erdos89.CountRotations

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

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

theorem mul_conjugate (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
  simp

theorem nonfix (h : Nonreal F) : ∃ z ∈ F.K, z ≠ conj z := by
  by_contra! hf
  exact h (AlgEquiv.ext fun z => Subtype.ext (hf z z.property).symm)

theorem hilbert (h : Nonreal F) (hu : u ∈ F.K) (hn : ‖u‖ = 1) :
    ∃ z ∈ F.K, z ≠ 0 ∧ z = u * conj z := by
  by_cases he : u = -1
  · obtain ⟨z,hz,hz'⟩ := nonfix h
    refine ⟨z - conj z,F.K.sub_mem hz (F.stable _ hz),sub_ne_zero.mpr hz',?_⟩
    rw [he,map_sub,Complex.conj_conj]
    ring
  refine ⟨u+1,F.K.add_mem hu F.K.one_mem,fun hz => he (eq_neg_of_add_eq_zero_left hz),?_⟩
  rw [map_add,map_one,mul_add,mul_conjugate hn,mul_one,add_comm]

theorem integer_pair (h : z ∈ F.K) :
    ∃ x y : 𝓞 F.K, y ≠ 0 ∧ F.evalC x = z * F.evalC y := by
  obtain ⟨x,y,hy,he⟩ := IsFractionRing.div_surjective (𝓞 F.K) (pick F z)
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp hy
  refine ⟨x,y,hn,?_⟩
  have hh : F.evalC x / F.evalC y = z := by
    change F.K.subtype ((x:F.K)/(y:F.K)) = _
    rw [show (x:F.K)/(y:F.K) = pick F z from he]
    exact pick_spec h
  exact (div_eq_iff (eval_ne hn)).mp hh

theorem spin_exists (h : Nonreal F) (hu : u ∈ F.K) (hn : ‖u‖ = 1) :
    ∃ z : 𝓞 F.K, z ≠ 0 ∧ Spins z u := by
  obtain ⟨z,hz,hz',he⟩ := hilbert h hu hn
  obtain ⟨x,y,hy,hxy⟩ := integer_pair hz
  have hx : x ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero hz' (eval_ne hy)) (hxy.symm.trans (map_zero _))
  refine ⟨x * F.flip y,mul_ne_zero hx (flip_ne hy),?_⟩
  rw [Spins,map_mul F.flip,F.flip_inv,map_mul,map_mul,StableField.eval_flip,
    StableField.eval_flip,hxy,map_mul]
  calc
    _ = u * conj z * F.evalC y * conj (F.evalC y) := by rw [← he]
    _ = _ := by ring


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

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

def step (F : StableField) (u : ℂ) (p : Place F.K) : ℤ := -(rates F u p).log
def plus (F : StableField) (u : ℂ) (p : Place F.K) : ℕ := (step F u p).toNat

theorem step_iff (hu : u ∈ F.K) (hv : v ∈ F.K) (hu' : u ≠ 0) (hv' : v ≠ 0) :
    step F u p₀ = step F v p₀ ↔ rates F u p₀ = rates F v p₀ := by
  rw [step,step,neg_inj]
  exact ⟨fun he => by rw [← WithZero.exp_log (rates_ne hu hu' p₀),he,WithZero.exp_log
    (rates_ne hv hv' p₀)],fun he => by rw [he]⟩

theorem step_mul (hu : u ∈ F.K) (hv : v ∈ F.K) (hu' : u ≠ 0) (hv' : v ≠ 0) (p : Place F.K) :
    step F (u*v) p = step F u p + step F v p := by
  have he : rates F (u*v) p = rates F u p * rates F v p := by
    rw [rates,pick_mul hu hv,map_mul]; rfl
  rw [step,step,step,he,WithZero.log_mul (rates_ne hu hu' p) (rates_ne hv hv' p),neg_add]

theorem log_mul_coord (hu : u ∈ F.K) (hv : v ∈ F.K) (hu' : u ≠ 0) (hv' : v ≠ 0)
    (σ : F.K →+* ℂ) : logs F (u*v) σ = logs F u σ + logs F v σ := by
  rw [logs,pick_mul hu hv,map_mul,norm_mul,log_mul (norm_ne_zero_iff.mpr
    ((map_ne_zero σ).mpr (pick_ne hu hu'))) (norm_ne_zero_iff.mpr
    ((map_ne_zero σ).mpr (pick_ne hv hv')))]
  rfl

theorem step_eval (hz : v₀ ≠ 0) (p : Place F.K) :
    step F (F.evalC v₀) p = (ord p (principal v₀):ℤ) := by
  have he : pick F (F.evalC v₀) = (v₀:F.K) :=
    Subtype.ext (pick_spec (show F.evalC v₀ ∈ F.K from (v₀:F.K).property))
  unfold step rates
  rw [he]
  change -(p.valuation F.K (algebraMap (𝓞 F.K) F.K v₀)).log = _
  rw [p.valuation_of_algebraMap,p.intValuation_eq_exp_neg_multiplicity hz,
    WithZero.log_exp,neg_neg]; rfl

theorem step_eq (hu : u ∈ F.K) (hu' : u ≠ 0) (hx : v₀ ≠ 0)
    (he : F.evalC w₀ = u * F.evalC v₀) (p : Place F.K) :
    step F u p = (ord p (principal w₀):ℤ) - ord p (principal v₀) := by
  have hw : w₀ ≠ 0 := by
    intro h
    exact (mul_ne_zero hu' (eval_ne hx)) (he.symm.trans (by rw [h,map_zero]))
  rw [← step_eval hw,he,step_mul hu (show F.evalC v₀ ∈ F.K from (v₀:F.K).property) hu' (eval_ne hx),step_eval hx,add_sub_cancel_right]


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

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

theorem ord_flip (hz : v₀ ≠ 0) (p : Place F.K) :
    ord p (principal (F.flip v₀)) = ord (F.mirror.act p) (principal v₀) := by
  have ht := ord_span_map F.flip (mapped F.flip p) hz
  rw [mapped_twice F.flip_inv] at ht
  exact ht

theorem spin_eq (hu : u ∈ F.K) (hn : ‖u‖ = 1) (hz : v₀ ≠ 0) (he : Spins v₀ u)
    (p : Place F.K) :
    step F u p = (ord p (principal v₀):ℤ) - ord (F.mirror.act p) (principal v₀) := by
  rw [step_eq hu (nz_of_unit hn) (flip_ne hz) he p,ord_flip hz]

theorem reverse_order (h : Nonreal F) (hu : u ∈ F.K) (hn : ‖u‖ = 1)
    (p : Place F.K) : step F u (F.mirror.act p) = -step F u p := by
  obtain ⟨z,hz,he⟩ := spin_exists h hu hn
  rw [spin_eq hu hn hz he,spin_eq hu hn hz he,F.mirror.inv]
  ring

theorem step_plus (h : Nonreal F) (hu : u ∈ F.K) (hn : ‖u‖ = 1)
    (p : Place F.K) :
    step F u p = (plus F u p:ℤ) - plus F u (F.mirror.act p) := by
  unfold plus
  rw [reverse_order h hu hn]
  omega

theorem ord_overlap (hz : v₀ ≠ 0) (p : Place F.K) :
    ord p (overlap v₀) =
      min (ord p (principal v₀)) (ord (F.mirror.act p) (principal v₀)) := by
  rw [← ord_flip hz]
  have he (m : ℕ) : m ≤ ord p (overlap v₀) ↔
      m ≤ min (ord p (principal v₀)) (ord p (principal (F.flip v₀))) := by
    rw [ord_ge _ (overlap_ne hz),le_min_iff,ord_ge _ (principal_ne.mpr hz),
      ord_ge _ (principal_ne.mpr (flip_ne hz)),Ideal.dvd_iff_le,overlap,sup_le_iff,
      Ideal.dvd_iff_le,Ideal.dvd_iff_le]
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

theorem numerator_ideal (h : Nonreal F) (hu : u ∈ F.K) (hn : ‖u‖ = 1) :
    ∃ (z : 𝓞 F.K) (I : Ideal (𝓞 F.K)), z ≠ 0 ∧ Spins z u ∧
      principal z = overlap z * I ∧ I ≠ 0 ∧ ∀ p, ord p I = plus F u p := by
  obtain ⟨z,hz,he⟩ := spin_exists h hu hn
  have hd : overlap z ∣ principal z := Ideal.dvd_iff_le.mpr le_sup_left
  obtain ⟨I,hI⟩ := hd
  have hi := right_ne_zero_of_mul (hI ▸ principal_ne.mpr hz : overlap z*I ≠ 0)
  refine ⟨z,I,hz,he,hI,hi,fun p => ?_⟩
  have ht := congrArg (ord p) hI
  rw [ord_mul p (overlap_ne hz) hi,ord_overlap hz] at ht
  rw [plus,spin_eq hu hn hz he]
  omega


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

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

theorem ord_prime (p q : Place L₀) :
    ord p q.asIdeal = if p = q then 1 else 0 := by
  by_cases h : p = q
  · rw [if_pos h,h,ord,multiplicity_self (FiniteMultiplicity.of_prime_left q.prime q.prime.ne_zero)]
  rw [if_neg h,ord]
  apply multiplicity_eq_zero_of_not_dvd
  exact fun hd => p.prime.not_isUnit ((p.isCoprime_of_ne q h).isUnit_of_dvd hd)

theorem ord_one (p : Place L₀) : ord p 1 = 0 :=
  multiplicity_eq_zero_of_not_dvd fun h => p.prime.not_isUnit (isUnit_of_dvd_one h)

theorem ord_pow {I : Ideal (𝓞 L₀)} (hi : I ≠ 0) (p : Place L₀) (n : ℕ) :
    ord p (I ^ n) = n * ord p I := by
  induction n with
  | zero => rw [pow_zero,ord_one,zero_mul]
  | succ n ih =>
    rw [pow_succ,ord_mul _ (pow_ne_zero n hi) hi,ih,Nat.succ_mul]

theorem ord_prod {α : Type} {A₀ : Finset α} {f : α → Ideal (𝓞 L₀)}
    (hf : ∀ i ∈ A₀, f i ≠ 0) (p : Place L₀) :
    ord p (∏ i ∈ A₀, f i) = ∑ i ∈ A₀, ord p (f i) := by
  induction A₀ using Finset.induction_on with
  | empty => rw [prod_empty,ord_one,sum_empty]
  | @insert a s ha ih =>
    rw [forall_mem_insert] at hf
    rw [prod_insert ha, sum_insert ha,ord_mul _ hf.1 (prod_ne_zero_iff.mpr hf.2),ih hf.2]

theorem ord_factors (p : Place L₀) (A₀ : Finset (Place L₀)) (f : Place L₀ → ℕ) :
    ord p (∏ q ∈ A₀, q.asIdeal ^ f q) = if p ∈ A₀ then f p else 0 := by
  rw [ord_prod (fun q _ => pow_ne_zero _ q.prime.ne_zero)]
  simp only [ord_pow (IsDedekindDomain.HeightOneSpectrum.prime _).ne_zero,ord_prime,
    mul_ite,mul_one,mul_zero,sum_ite_eq]

def factors (S : Finset (Place L₀)) := ∏ p ∈ S, p.asIdeal
def price (S : Finset (Place L₀)) := ∑ p ∈ S, log (primeSize p)
def bit (S : Finset (Place L₀)) (p : Place L₀) : ℕ := if p ∈ S then 1 else 0

theorem factors_ne (S : Finset (Place L₀)) : factors S ≠ 0 :=
  prod_ne_zero_iff.mpr fun p _ => p.prime.ne_zero

theorem order_factors (p : Place L₀) (S : Finset (Place L₀)) :
    ord p (factors S) = bit S p := by
  simpa [factors,bit] using ord_factors p S (fun _ => 1)

theorem price_log (S : Finset (Place L₀)) : logN (factors S) = price S := by
  rw [logN,factors,map_prod,Nat.cast_prod]
  exact log_prod fun p _ => (primeSize_pos p).ne'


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

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

structure Profile (B : Ideal (𝓞 F.K)) (u : ℂ) (T : Finset (Place F.K)) : Prop where
  field : u ∈ F.K
  unit : ‖u‖ = 1
  base : B ≠ 0
  balance : ∀ p, plus F u p = ord p B + bit T p

namespace Profile
variable (hf₀ : Nonreal F)

theorem nz (q : Profile B₀ u T₀) : u ≠ 0 := nz_of_unit q.unit

include hf₀

theorem toPartial (q : Profile B₀ u T₀) (hl : X-b ≤ price T₀) (hu : price T₀ ≤ X) :
    Partial B₀ X b u := by
  obtain ⟨z,I,hz,hs,he,hi,hf⟩ := numerator_ideal hf₀ q.field q.unit
  have ht : I = B₀ * factors T₀ := by
    refine ord_ext hi (mul_ne_zero q.base (factors_ne _)) fun p => ?_
    rw [hf,q.balance,ord_mul _ q.base (factors_ne _),order_factors]
  exact ⟨q.field,z,factors T₀,hz,hs,by rw [he,ht],by rwa [price_log],by rwa [price_log]⟩

theorem same (q : Profile B₀ u T₀) (q' : Profile B₀ v T₀) :
    rates F u = rates F v := by
  funext p
  apply (step_iff q.field q'.field q.nz q'.nz).mp
  simp only [step_plus hf₀ q.field q.unit,step_plus hf₀ q'.field q'.unit,q.balance,q'.balance]

omit hf₀ in
theorem equal_set (q : Profile B₀ u T₀) (q' : Profile B₀ u S₀) : T₀ = S₀ := by
  ext p
  have he := Nat.add_left_cancel ((q.balance p).symm.trans (q'.balance p))
  by_cases h₁ : p ∈ S₀ <;> by_cases h₂ : p ∈ T₀ <;> simp_all [bit]

omit hf₀ in
theorem take_out (q : Profile B₀ u T₀) (hs : S₀ ⊆ T₀) :
    Profile (B₀ * factors S₀) u (T₀ \ S₀) := by
  refine ⟨q.field,q.unit,mul_ne_zero q.base (factors_ne _),fun p => ?_⟩
  rw [q.balance,ord_mul p q.base (factors_ne _),order_factors]
  by_cases hp : p ∈ S₀
  · simp [bit,hp,hs hp]
  simp [bit,hp]

theorem no_mirror (q : Profile B₀ u T₀) (hp : p₀ ∈ T₀) :
    ord (F.mirror.act p₀) B₀ = 0 ∧ F.mirror.act p₀ ∉ T₀ := by
  have ha := q.balance p₀
  rw [bit,if_pos hp,plus] at ha
  have hb := q.balance (F.mirror.act p₀)
  rw [plus,reverse_order hf₀ q.field q.unit,bit] at hb
  split at hb
  · omega
  exact ⟨by omega,by assumption⟩

end Profile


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

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

def barred (F : StableField) (S : Finset (Place F.K)) := S ∪ S.image F.mirror.act

theorem barred_size (S : Finset (Place F.K)) : (barred F S).card ≤ 2*S.card :=
  (card_union_le ..).trans (by rw [two_mul]; exact Nat.add_le_add le_rfl card_image_le)

theorem barred_inv (h : p₀ ∈ barred F T₀) : F.mirror.act p₀ ∈ barred F T₀ := by
  rcases mem_union.mp h with h|h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  rw [F.mirror.inv]; exact mem_union_left _ hq

theorem banned (h : Nonreal F) (q : Profile (B₀ ^ n) u T₀) (q' : Profile B₀ v S₀)
    (hn : 0 < n) (hd : Disjoint S₀ (barred F T₀))
    (hu : 0 < step F u p₀) (hv : step F v p₀ < 0) : False := by
  have h₁ := q.balance p₀
  have h₂ := q'.balance p₀
  have h₃ := q.balance (F.mirror.act p₀)
  have h₄ := q'.balance (F.mirror.act p₀)
  rw [plus,ord_pow q'.base] at h₁
  rw [plus] at h₂
  rw [plus,reverse_order h q.field q.unit,ord_pow q'.base] at h₃
  rw [plus,reverse_order h q'.field q'.unit] at h₄
  have ha : ord p₀ B₀ = 0 := by omega
  have hb : ord (F.mirror.act p₀) B₀ = 0 := (Nat.mul_eq_zero.mp
    (show n*ord (F.mirror.act p₀) B₀ = 0 by omega)).resolve_left hn.ne'
  rw [ha,mul_zero,bit] at h₁
  rw [hb,bit] at h₄
  have h₅ : p₀ ∈ T₀ := by by_contra he; rw [if_neg he] at h₁; omega
  have h₆ : F.mirror.act p₀ ∈ S₀ := by by_contra he; rw [if_neg he] at h₄; omega
  exact disjoint_left.mp hd h₆ (mem_union_right _ (mem_image_of_mem _ h₅))

theorem Profile.times (h : Nonreal F) (q : Profile (B₀ ^ n) u T₀) (q' : Profile B₀ v S₀)
    (hn : 0 < n) (hd : Disjoint S₀ (barred F T₀)) :
    Profile (B₀ ^ (n+1)) (u*v) (T₀ ∪ S₀) := by
  refine ⟨F.K.mul_mem q.field q'.field,by rw [norm_mul,q.unit,q'.unit,one_mul],
    pow_ne_zero _ q'.base,fun p => ?_⟩
  have he : plus F (u*v) p = plus F u p + plus F v p := by
    have ha := banned (p₀ := p) h q q' hn hd
    have hb := banned (p₀ := F.mirror.act p) h q q' hn hd
    rw [reverse_order h q.field q.unit, reverse_order h q'.field q'.unit] at hb
    unfold plus
    rw [step_mul q.field q'.field q.nz q'.nz]
    rcases le_total 0 (step F u p) with hu|hu <;> rcases le_total 0 (step F v p) with hv|hv
    · omega
    · by_cases hz : step F u p = 0 ∨ step F v p = 0
      · omega
      exact (ha (by omega) (by omega)).elim
    · by_cases hz : step F u p = 0 ∨ step F v p = 0
      · omega
      exact (hb (by omega) (by omega)).elim
    omega
  rw [he,q.balance,q'.balance,pow_succ,ord_mul _ q.base q'.base]
  by_cases hp : p ∈ T₀
  · have hp' : p ∉ S₀ := fun h' => disjoint_left.mp hd h' (mem_union_left _ hp)
    simp [bit,hp,hp']; omega
  simp [bit,hp,add_assoc]


end Descent
end Erdos89.Rotation

end
