module

public import Erdos89.TwoDirections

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

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

theorem clears_iff (h : u ∈ F.K) : Clears F m u ↔ IsIntegral ℤ ((m:ℂ)*u) := by
  have he (x : F.K) : IsIntegral ℤ (x:ℂ) ↔ IsIntegral ℤ x :=
    isIntegral_algHom_iff F.K.subtype.toIntAlgHom F.K.subtype.injective
  have hh : (((m:F.K)*pick F u:F.K):ℂ) = m*u := by rw [Subfield.coe_mul,pick_spec h]; simp
  rw [← hh,he]
  constructor
  · rintro ⟨x,hx⟩
    rw [← hx]
    exact x.property
  exact fun h => ⟨⟨_,h⟩,rfl⟩

def den (u : ℂ) : ℕ :=
  if h : ∃ m : ℕ, 0 < m ∧ IsIntegral ℤ ((m:ℂ)*u) then Nat.find h else 1

theorem den_pos (u : ℂ) : 0 < den u := by
  unfold den
  split
  · rename_i h; exact (Nat.find_spec h).1
  · exact one_pos

theorem den_spec (h : Limited F u H) :
    IsIntegral ℤ ((den u:ℂ)*u) ∧ (den u:ℝ) ≤ exp H := by
  obtain ⟨m,hm,hu,hx,_⟩ := h
  have he : ∃ m : ℕ, 0 < m ∧ IsIntegral ℤ ((m:ℂ)*u) := ⟨m,hm,hx⟩
  rw [den,dif_pos he]
  exact ⟨(Nat.find_spec he).2,(Nat.cast_le.mpr (Nat.find_min' he ⟨hm,hx⟩)).trans hu⟩

theorem den_clear (h : Limited F u H) : Clears F (den u) u :=
  (clears_iff h.mem).mpr (den_spec h).1

theorem den_dvd (h : Limited F u H) (he : IsIntegral ℤ ((n:ℂ)*u)) : den u ∣ n := by
  have hx := (den_spec h).1
  have hr : IsIntegral ℤ (((n % den u:ℕ):ℂ) * u) := by
    have hh := he.sub (hx.nsmul (n / den u))
    rw [nsmul_eq_mul, ← mul_assoc, ← sub_mul] at hh
    rw [Nat.mod_eq_sub_mul_div,
      Nat.cast_sub (Nat.mul_div_le _ _), Nat.cast_mul, mul_comm (den u:ℂ)]
    exact hh
  apply Nat.dvd_of_mod_eq_zero
  by_contra hn
  have h₀ : ∃ m : ℕ, 0 < m ∧ IsIntegral ℤ ((m:ℂ)*u) := ⟨den u,den_pos u,hx⟩
  have hmin : den u ≤ n % den u := by
    conv => lhs; rw [den,dif_pos h₀]
    exact Nat.find_min' h₀ ⟨Nat.pos_of_ne_zero hn,hr⟩
  exact (Nat.mod_lt _ (den_pos u)).not_ge hmin

theorem den_dvd_clear (h : Limited F u H) (hc : Clears F n u) : den u ∣ n :=
  den_dvd h ((clears_iff h.mem).mp hc)


end Project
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

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

/-- The factor of the denominator still required after multiplication by m. -/
def rest (m : ℕ) (u : ℂ) := den u / (den u).gcd m

theorem rest_pos (m : ℕ) (u : ℂ) : 0 < rest m u :=
  Nat.div_pos (Nat.le_of_dvd (den_pos u) (Nat.gcd_dvd_left ..))
    (Nat.gcd_pos_of_pos_left _ (den_pos u))

theorem rest_le (m : ℕ) (u : ℂ) : rest m u ≤ den u := Nat.div_le_self .. 

theorem rest_one (h : den u ∣ m) : rest m u = 1 := by
  rw [rest,Nat.gcd_eq_left h,Nat.div_self (den_pos u)]

theorem den_dvd_rest (m : ℕ) (u : ℂ) : den u ∣ m * rest m u := by
  have hh := (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left (den u) m)
    (Nat.gcd_pos_of_pos_left m (den_pos u))).mp (dvd_refl (rest m u))
  exact hh.trans (mul_dvd_mul (Nat.gcd_dvd_right ..) (dvd_refl _))

theorem rest_dvd (h : den u ∣ m * n) : rest m u ∣ n := by
  have hg := Nat.gcd_pos_of_pos_left m (den_pos u)
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left ..) hg, ← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  exact h

namespace Pivot
variable (p₀ : Project.Model F β M a Z)

def badInteger := Ideal.absNorm (principal p₀.A.det)

theorem bad_pos : 0 < p₀.badInteger := norm_pos p₀.nz

theorem bad_bound (ha : 0 ≤ a) (hZ : 0 ≤ Z) :
    (p₀.badInteger:ℝ) ≤ exp (F.degree*pivotPrice (Fintype.card ι) a Z) := by
  rw [exp_nat_mul]
  exact principal_bound (p₀.det_bound ha hZ)

theorem den_le (hu : Limited F u H) (hn : 0 < n)
    (hc : Detector.ClearsScalar (p₀.factor * pick F u) n) :
    rest p₀.badInteger u ≤ n := by
  obtain ⟨c,hc⟩ := hc
  have h : (p₀.badInteger:𝓞 F.K) ∈ Ideal.span {p₀.A.det} := Ideal.absNorm_mem _
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp h
  apply Nat.le_of_dvd hn
  apply rest_dvd
  apply den_dvd_clear hu
  refine ⟨v*c,?_⟩
  have he : (p₀.badInteger:F.K) = p₀.factor * (v:F.K) := by
    change (p₀.badInteger:F.K) = ((p₀.A.det*v:𝓞 F.K):F.K)
    rw [← hv]; simp
  change (v:F.K) * (c:F.K) = _
  rw [hc,Nat.cast_mul,he]
  ring

end Pivot


end Project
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

open Erdos89.FinitePlace
namespace PrimeCount
variable {p₀ : Place L₀} {I₀ : Finset (Place L₀)} {x₀ : 𝓞 L₀} {e₀ : L₀}

theorem int_le (p : Place L₀) (n : ℕ) : val p (n:L₀) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L₀) L₀)]
  exact FinitePlace.integer p _

theorem int_val (p : Place L₀) (n : ℕ) :
    val p (n:L₀) = p.intValuation (n:𝓞 L₀) := by
  rw [← map_natCast (algebraMap (𝓞 L₀) L₀)]
  exact p.valuation_of_algebraMap _

theorem val_dvd (p : Place L₀) (n : ℕ) :
    val p (n:L₀) < 1 ↔ p.asIdeal ∣ principal (n:𝓞 L₀) := by
  rw [int_val]
  exact p.intValuation_lt_one_iff_dvd _

theorem cast_norm (L₀ : Type) [Field L₀] [NumberField L₀] (n : ℕ) :
    Ideal.absNorm (principal (n:𝓞 L₀)) = n^Module.finrank ℚ L₀ := by
  rw [Lattice.principal,Ideal.absNorm_span_natCast,RingOfIntegers.rank]

theorem support_product {I : Ideal (𝓞 L₀)}
    (h : ∀ p ∈ I₀, p.asIdeal ∣ I) :
    ∏ p ∈ I₀, Ideal.absNorm p.asIdeal ∣ Ideal.absNorm I := by
  rw [← map_prod]
  apply map_dvd
  exact prod_dvd_of_coprime (fun p _ q _ he => p.isCoprime_of_ne q he) h

theorem count_support {I : Ideal (𝓞 L₀)} (hn : 0 < Ideal.absNorm I)
    (h : ∀ p ∈ I₀, p.asIdeal ∣ I) (hb : ∀ p ∈ I₀, exp b ≤ primeSize p) :
    (I₀.card:ℝ)*b ≤ log (Ideal.absNorm I) := by
  have he : ∏ p ∈ I₀, primeSize p ≤ (Ideal.absNorm I:ℝ) := by
    unfold primeSize
    exact_mod_cast Nat.le_of_dvd hn (support_product h)
  rw [← exp_le_exp, exp_nat_mul, exp_log (by exact_mod_cast hn), ← prod_const]
  exact (prod_le_prod₀ (fun _ _ => (exp_pos _).le) hb).trans he

theorem int_count (hn : 0 < n)
    (h : ∀ p ∈ I₀, val p (n:L₀) < 1) (hb : ∀ p ∈ I₀, exp b ≤ primeSize p) :
    (I₀.card:ℝ)*b ≤ (Module.finrank ℚ L₀:ℝ)*log n := by
  have he := count_support (I := principal (n:𝓞 L₀))
    (by rw [cast_norm]; positivity) (fun p hp => (val_dvd ..).mp (h p hp)) hb
  rwa [cast_norm, Nat.cast_pow, log_pow] at he


end PrimeCount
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

open Erdos89.FinitePlace
namespace PrimeCount
variable {p₀ : Place L₀} {I₀ : Finset (Place L₀)} {x₀ : 𝓞 L₀} {e₀ : L₀}

def pool (L₀ : Type) [Field L₀] [NumberField L₀] (n : ℕ) :=
  (places L₀ ((n:ℝ)^Module.finrank ℚ L₀)).filter fun p => val p (n:L₀) < 1

theorem pool_mem (hn : 0 < n) : p₀ ∈ pool L₀ n ↔ val p₀ (n:L₀) < 1 := by
  rw [pool,mem_filter,mem_places, and_iff_right_iff_imp]
  intro h
  have hd := map_dvd Ideal.absNorm ((val_dvd ..).mp h)
  rw [cast_norm] at hd
  unfold primeSize
  exact_mod_cast Nat.le_of_dvd (pow_pos hn _) hd

theorem pool_size (L₀ : Type) [Field L₀] [NumberField L₀] (hn : 0 < n) :
    ((pool L₀ n).card:ℝ) ≤ 2*Module.finrank ℚ L₀*log n := by
  have ht (p : Place L₀) : exp (1/2) ≤ primeSize p :=
    (by rw [← le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]; linarith [log_two_gt_d9] :
      exp (1/2) ≤ 2).trans (two_le_primeSize p)
  have he := int_count (I₀ := pool L₀ n) hn
    (fun _ h => (pool_mem hn).mp h) (fun p _ => ht p)
  linarith

theorem val_down (h : m ∣ n) (p : Place L₀) : val p (n:L₀) ≤ val p (m:L₀) := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.cast_mul,map_mul]
  exact mul_le_of_le_one_right zero_le (int_le p _)

theorem log_lower {I : Ideal (𝓞 L₀)} (hn : 0 < Ideal.absNorm I)
    (h : p₀.asIdeal ^ m ∣ I) :
    (m:ℝ) ≤ 2*log (Ideal.absNorm I) := by
  have hd := map_dvd Ideal.absNorm h
  rw [map_pow] at hd
  have he : primeSize p₀ ^ m ≤ (Ideal.absNorm I:ℝ) := by
    unfold primeSize
    exact_mod_cast Nat.le_of_dvd hn hd
  have hb := log_le_log (pow_pos (primeSize_pos p₀) m) he
  rw [log_pow] at hb
  have hh : 1/2 ≤ log (primeSize p₀) := by
    exact (by linarith [log_two_gt_d9] : (1:ℝ)/2 ≤ log 2).trans
      (log_le_log (by norm_num) (two_le_primeSize p₀))
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) m)]

theorem val_log (hn : 0 < n) (p : Place L₀) :
    -(2*Module.finrank ℚ L₀*log n) ≤ ((val p (n:L₀)).log:ℝ) := by
  have hn' : val p (n:L₀) ≠ 0 := (val p).ne_zero_iff.mpr (by exact_mod_cast hn.ne')
  have h0 : (val p (n:L₀)).log ≤ 0 := by
    rw [← WithZero.log_one, WithZero.log_le_log hn' one_ne_zero]
    exact int_le p n
  set m := (-(val p (n:L₀)).log).toNat
  have hm : -(m:ℤ) = (val p (n:L₀)).log := by dsimp [m]; omega
  have hd : p.asIdeal ^ m ∣ principal (n:𝓞 L₀) := by
    rw [Lattice.principal, ← p.intValuation_le_pow_iff_dvd, ← int_val, hm,
      WithZero.exp_log hn']
  have he := log_lower (by rw [cast_norm]; positivity) hd
  rw [cast_norm, Nat.cast_pow,log_pow] at he
  rw [← hm, Int.cast_neg, Int.cast_natCast]; linarith


end PrimeCount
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

open Project Erdos89.FinitePlace PrimeCount
variable {p₀ : Place F.K}

theorem nz_of_unit (h : ‖u‖ = 1) : u ≠ 0 := fun e => by simp [e] at h

theorem rates_ne (h : u ∈ F.K) (hu : u ≠ 0) (p : Place F.K) :
    rates F u p ≠ 0 := (val p).ne_zero_iff.mpr (pick_ne h hu)

theorem rates_inv (h : u ∈ F.K) (p : Place F.K) :
    rates F u⁻¹ p = (rates F u p)⁻¹ := by
  have he : pick F u⁻¹ = (pick F u)⁻¹ := by
    apply Subtype.ext
    rw [pick_spec (F.K.inv_mem h),Subfield.coe_inv,pick_spec h]
  simp [rates,he]

theorem inv_clear (h : Clears F m u) (hu : u ∈ F.K) (hn : ‖u‖ = 1) :
    Clears F m u⁻¹ := by
  apply (clears_iff (F.K.inv_mem hu)).mpr
  have he := ((clears_iff hu).mp h).map (RingHom.toIntAlgHom (conj : ℂ →+* ℂ))
  rw [Complex.inv_eq_conj hn]
  simpa using he

theorem clearance_le (h : Clears F m u) (p : Place F.K) :
    val p (m:F.K) * rates F u p ≤ 1 := by
  obtain ⟨x,hx⟩ := h
  rw [rates, ← map_mul, ← hx]
  exact FinitePlace.integer p x

theorem clearance_log (h : Clears F m u) (hm : 0 < m) (hu : u ∈ F.K) (hn : u ≠ 0)
    (p : Place F.K) :
    ((rates F u p).log:ℝ) ≤ 2*F.degree*log m := by
  have h1 : val p (m:F.K) ≠ 0 := (val p).ne_zero_iff.mpr (by exact_mod_cast hm.ne')
  have h2 := rates_ne hu hn p
  have he := (WithZero.log_le_log (mul_ne_zero h1 h2) one_ne_zero).mpr (clearance_le h p)
  rw [WithZero.log_mul h1 h2,WithZero.log_one] at he
  have he' : ((val p (m:F.K)).log:ℝ) + ((rates F u p).log:ℝ) ≤ 0 := by exact_mod_cast he
  unfold StableField.degree
  linarith [val_log hm p]

theorem clearance_abs (h : Clears F m u) (hm : 0 < m) (hu : u ∈ F.K) (hn : ‖u‖ = 1)
    (p : Place F.K) :
    |((rates F u p).log:ℝ)| ≤ 2*F.degree*log m := by
  have he := clearance_log (inv_clear h hu hn) hm (F.K.inv_mem hu) (inv_ne_zero (nz_of_unit hn)) p
  rw [rates_inv hu, WithZero.log_inv,Int.cast_neg] at he
  exact abs_le.mpr ⟨neg_le.mp he,clearance_log h hm hu (nz_of_unit hn) p⟩

theorem rate_support (h : Clears F m u) (hu : u ∈ F.K) (hn : ‖u‖ = 1)
    (hp : rates F u p₀ ≠ 1) : val p₀ (m:F.K) < 1 := by
  have he := clearance_le h p₀
  have hi := clearance_le (inv_clear h hu hn) p₀
  rw [rates_inv hu] at hi
  refine lt_of_le_of_ne (int_le _ _) ?_
  intro hh
  rw [hh,one_mul] at he hi
  exact hp (le_antisymm he ((inv_le_one₀
    (lt_of_le_of_ne zero_le (rates_ne hu (nz_of_unit hn) p₀).symm)).mp hi))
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

/-- Families of sets with a bounded number of entries. -/
def lists {α : Type} (A : Finset α) (k : ℕ) :=
  (range (k+1)).biUnion fun i => A.powersetCard i

theorem lists_mem {α : Type} {A X : Finset α} (h : X ⊆ A) (h' : X.card ≤ k) :
    X ∈ lists A k :=
  mem_biUnion.mpr ⟨X.card,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨h,rfl⟩⟩

theorem geom_le (n k : ℕ) : ∑ i ∈ range (k+1), n^i ≤ (n+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ',pow_succ,mul_add]
    simp only [pow_succ,pow_zero,← sum_mul]
    nlinarith [show 0 < (n+1)^k by positivity]

theorem lists_card {α : Type} (A : Finset α) (k : ℕ) :
    (lists A k).card ≤ (A.card+1)^k := by
  refine card_biUnion_le.trans (le_trans (sum_le_sum ?_) (geom_le _ k))
  intro i _
  rw [card_powersetCard]; exact Nat.choose_le_pow .. 

theorem lists_bound {α : Type} (A : Finset α) (h : (A.card:ℝ)+1 ≤ exp a)
    (hx : 0 ≤ X) (ha : 0 ≤ a) :
    ((lists A ⌊X⌋₊).card:ℝ) ≤ exp (X*a) := by
  calc
    _ ≤ ((A.card:ℝ)+1)^⌊X⌋₊ := by exact_mod_cast lists_card A ⌊X⌋₊
    _ ≤ (exp a)^⌊X⌋₊ := by gcongr
    _ ≤ _ := by rw [← exp_nat_mul]; gcongr; exact Nat.floor_le hx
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

open Project Erdos89.FinitePlace PrimeCount
variable {p₀ : Place F.K}

def early (F : StableField) (J : ℝ) (u : ℂ) (p : Place F.K) :=
  if (Erdos89.FinitePlace.prime p:ℝ) ≤ exp J then rates F u p else 1

def support (F : StableField) (J : ℝ) (m : ℕ) (u : ℂ) :=
  (pool F.K m).filter fun p => exp J < (Erdos89.FinitePlace.prime p:ℝ) ∧ rates F u p ≠ 1

def late (F : StableField) (J : ℝ) (m : ℕ) (u : ℂ) :=
  (support F J m u).image fun p => (p,(rates F u p).log)

theorem support_mem (hu : Limited F u H) (hn : ‖u‖ = 1) (hm : 0 < m)
    (hd : den u ∣ m) :
    p₀ ∈ support F J m u ↔ exp J < (Erdos89.FinitePlace.prime p₀:ℝ) ∧ rates F u p₀ ≠ 1 := by
  rw [support,mem_filter, and_iff_right_iff_imp]
  intro h
  exact (pool_mem hm).mpr ((val_down hd p₀).trans_lt
    (rate_support (den_clear hu) hu.mem hn h.2))

theorem late_eq (he : late F J m u = late F J m v) (hp : p₀ ∈ support F J m u)
    (hu : u ∈ F.K) (hv : v ∈ F.K) (hn : u ≠ 0) (hn' : v ≠ 0) :
    rates F u p₀ = rates F v p₀ := by
  have hh : (p₀,(rates F u p₀).log) ∈ late F J m v := he ▸ mem_image_of_mem _ hp
  obtain ⟨p,_,he⟩ := mem_image.mp hh
  obtain ⟨rfl,he⟩ := Prod.mk.inj he
  exact (WithZero.exp_log (rates_ne hu hn _)).symm.trans
    ((congrArg WithZero.exp he.symm).trans (WithZero.exp_log (rates_ne hv hn' _)))

theorem recorded (hu : Limited F u H) (hv : Limited F v H) (hn : ‖u‖ = 1) (hn' : ‖v‖ = 1)
    (hm : 0 < m) (hd : den u ∣ m) (hd' : den v ∣ m)
    (he : early F J u = early F J v) (hl : late F J m u = late F J m v) :
    rates F u = rates F v := by
  funext p
  by_cases hp : (Erdos89.FinitePlace.prime p:ℝ) ≤ exp J
  · simpa [early,hp] using congrFun he p
  by_cases hi : rates F u p = 1
  · by_cases hi' : rates F v p = 1
    · exact hi.trans hi'.symm
    exact (late_eq hl.symm ((support_mem hv hn' hm hd').mpr ⟨not_le.mp hp,hi'⟩)
      hv.mem hu.mem (nz_of_unit hn') (nz_of_unit hn)).symm
  exact late_eq hl ((support_mem hu hn hm hd).mpr ⟨not_le.mp hp,hi⟩)
    hu.mem hv.mem (nz_of_unit hn) (nz_of_unit hn')

theorem support_bound (hu : Limited F u H) (hn : ‖u‖ = 1) (hJ : 0 < J)
    (m : ℕ) :
    ((late F J m u).card:ℝ) ≤ (F.degree:ℝ)*log (den u) / J := by
  refine (Nat.cast_le.mpr (card_image_le ..)).trans ((le_div_iff₀ hJ).mpr ?_)
  apply int_count (den_pos u)
  · intro p hp
    exact rate_support (den_clear hu) hu.mem hn (mem_filter.mp hp).2.2
  · intro p hp
    exact (mem_filter.mp hp).2.1.le.trans (by
      unfold primeSize
      exact_mod_cast Levels.prime_le_norm p)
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

open Project Erdos89.FinitePlace PrimeCount
variable {p₀ : Place F.K}

def alphabet (F : StableField) (m : ℕ) (H : ℝ) :=
  (pool F.K m) ×ˢ interval ⌈2*F.degree*H⌉₊

def alphLimit (F : StableField) (Y H : ℝ) :=
  2*F.degree*Y * (2*(2*F.degree*H+1)+1) + 1

theorem interval_count (k : ℕ) : (interval k).card = 2*k+1 := by
  rw [interval,Int.card_Icc]; omega

theorem interval_of_abs {z : ℤ} (h : |(z:ℝ)| ≤ H) : z ∈ interval ⌈H⌉₊ := by
  rw [interval,mem_Icc,← abs_le]
  exact_mod_cast h.trans (Nat.le_ceil _)

theorem late_sub (hu : Limited F u H) (hn : ‖u‖ = 1) :
    late F J m u ⊆ alphabet F m H := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  refine mem_product.mpr ⟨(mem_filter.mp hp).1,interval_of_abs ?_⟩
  have ht : log (den u) ≤ H :=
    (log_le_iff_le_exp (by exact_mod_cast den_pos u)).mpr (den_spec hu).2
  exact (clearance_abs (den_clear hu) (den_pos u) hu.mem hn p).trans (by gcongr)

theorem alphabet_bound (F : StableField) (hm : 0 < m) (hy : log m ≤ Y) (hH : 0 ≤ H) :
    ((alphabet F m H).card:ℝ)+1 ≤ alphLimit F Y H := by
  rw [alphabet, card_product, interval_count, alphLimit]
  push_cast
  have he := pool_size F.K hm
  change ((pool F.K m).card:ℝ) ≤ 2*F.degree*log m at he
  have hy' := he.trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have hce := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*(F.degree:ℝ)*H)
  gcongr
  exact (Nat.cast_nonneg _).trans hy'

theorem late_count (hU : ∀ u ∈ U, Limited F u H ∧ ‖u‖ = 1 ∧ log (den u) ≤ X)
    (hm : 0 < m) (hy : log m ≤ Y) (hH : 0 ≤ H) (hX : 0 ≤ X)
    (hJ : 0 < J) (hh : 0 ≤ h) (hl : alphLimit F Y H ≤ exp h)
    (hc : (F.degree:ℝ)*h*128 ≤ J) :
    ((U.image (late F J m)).card:ℝ) ≤ exp (X/128) := by
  have hs : U.image (late F J m) ⊆ lists (alphabet F m H) ⌊(F.degree:ℝ)*X/J⌋₊ := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨hu,hn,hx⟩ := hU _ hu
    refine lists_mem (late_sub hu hn) (Nat.le_floor ?_)
    exact (support_bound hu hn hJ _).trans (by gcongr)
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ((lists_bound _
    ((alphabet_bound F hm hy hH).trans hl) (by positivity) hh).trans (exp_le_exp.mpr ?_))
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hJ (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_right hc hX]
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

open Project Erdos89.FinitePlace PrimeCount
variable {p₀ : Place F.K}

def weight (n : ℕ) := (n:ℝ)^(-(3/2):ℝ)
def totalWeight := ∑' n, weight n

theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by unfold weight; positivity

theorem weight_sum (I : Finset ℕ) : ∑ n ∈ I, weight n ≤ totalWeight :=
  Summable.sum_le_tsum I (fun n _ => weight_nonneg n)
    (summable_nat_rpow.mpr (by norm_num))

theorem weight_pos : 0 < totalWeight := by
  have h := weight_sum {1}
  simp [weight] at h
  exact zero_lt_one.trans_le h

structure Roster (F : StableField) (U : Finset ℂ) (H J K Y : ℝ) : Prop where
  height : ∀ u ∈ U, Limited F u H
  unit : ∀ u ∈ U, ‖u‖ = 1
  Hpos : 0 ≤ H
  Jpos : 0 < J
  Kpos : 0 ≤ K
  first : ((U.image (early F J)).card:ℝ) ≤ exp K
  last : ∃ h, 0 ≤ h ∧ alphLimit F (Y+H) H ≤ exp h ∧ (F.degree:ℝ)*h*128 ≤ J
  orders : orderLimit F H ≤ exp K
  series : (H+1)*totalWeight ≤ exp K

def bin (u : ℂ) := ⌊log (den u)⌋₊

theorem log_den_nonneg (u : ℂ) : 0 ≤ log (den u) :=
  log_nonneg (by exact_mod_cast den_pos u)

theorem log_den_le (h : Limited F u H) : log (den u) ≤ H :=
  (log_le_iff_le_exp (by exact_mod_cast den_pos u)).mpr (den_spec h).2

theorem bin_le (u : ℂ) : (bin u:ℝ) ≤ log (den u) := Nat.floor_le (log_den_nonneg u)

namespace Roster

variable (r₀ : Roster F U H J K Y)

include r₀

theorem counted (hv : V ⊆ U) (hm : 0 < m) (hy : log m ≤ Y)
    (hr : ∀ u ∈ V, rest m u = l) (hb : ∀ u ∈ V, bin u = i) :
    (V.card:ℝ) ≤ exp (2*K+((i:ℝ)+1)/128) := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨v,hv'⟩
  · simp; positivity
  have hl := hr v hv'
  have hp : 0 < l := hl ▸ rest_pos m v
  have hd : ∀ u ∈ V, den u ∣ m*l := fun u h => (hr u h) ▸ den_dvd_rest m u
  have he : log ((m*l:ℕ):ℝ) ≤ Y+H := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    refine add_le_add hy (le_trans ?_ (log_den_le (r₀.height v (hv hv'))))
    exact log_le_log (by positivity) (by exact_mod_cast hl ▸ rest_le m v)
  obtain ⟨h,hh,ha,hj⟩ := r₀.last
  have ht : ((V.image (late F J (m*l))).card:ℝ) ≤ exp (((i:ℝ)+1)/128) := by
    refine late_count ?_ (mul_pos hm hp) he r₀.Hpos (by positivity) r₀.Jpos hh ha hj
    intro u hu
    refine ⟨r₀.height _ (hv hu),r₀.unit _ (hv hu),?_⟩
    rw [← hb _ hu]
    exact (Nat.lt_floor_add_one _).le
  have hm' : (V.card:ℝ) ≤ exp K * (exp (((i:ℝ)+1)/128)*exp K) := by
    refine Spatial.count_by (f := early F J) (fun u hu => mem_image_of_mem _ (hv hu))
      r₀.first (by positivity) ?_
    intro B hB hf
    refine Spatial.count_by (f := late F J (m*l)) (fun u hu => mem_image_of_mem _ (hB hu))
      ht (exp_pos _).le ?_
    intro A hA hg
    have hu := Subset.trans hA (Subset.trans hB hv)
    apply le_trans _ r₀.orders
    apply order_size r₀.Hpos (fun u h => ⟨nz_of_unit (r₀.unit u (hu h)), r₀.height u (hu h)⟩)
    intro u h₁ w h₂
    exact recorded (r₀.height _ (hu h₁)) (r₀.height _ (hu h₂))
      (r₀.unit _ (hu h₁)) (r₀.unit _ (hu h₂)) (mul_pos hm hp)
      (hd _ (hB (hA h₁))) (hd _ (hB (hA h₂))) (hf u (hA h₁) w (hA h₂)) (hg u h₁ w h₂)
  exact hm'.trans (by rw [← exp_add, ← exp_add]; exact le_of_eq (congrArg exp (by ring)))

end Roster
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

open Project Erdos89.FinitePlace PrimeCount
variable {p₀ : Place F.K}

def fee (m : ℕ) (u : ℂ) := exp (-(bin u:ℝ)/64) * weight (rest m u)

theorem fee_nonneg (m : ℕ) (u : ℂ) : 0 ≤ fee m u :=
  mul_nonneg (exp_pos _).le (weight_nonneg _)

namespace Roster
variable (r₀ : Roster F U H J K Y)
include r₀

theorem bin_sum (hv : V ⊆ U) (hm : 0 < m) (hy : log m ≤ Y)
    (hr : ∀ u ∈ V, rest m u = l) (hb : ∀ u ∈ V, bin u = i) :
    ∑ u ∈ V, fee m u ≤ exp (2*K+1)*weight l := by
  calc
    _ = ∑ _ ∈ V, exp (-(i:ℝ)/64)*weight l :=
      sum_congr rfl fun u hu => by rw [fee,hr u hu,hb u hu]
    _ = V.card * exp (-(i:ℝ)/64)*weight l := by rw [sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (weight_nonneg _)
      refine (mul_le_mul_of_nonneg_right (r₀.counted hv hm hy hr hb) (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]
      linarith [Nat.cast_nonneg (α := ℝ) i]

theorem rest_sum (hv : V ⊆ U) (hm : 0 < m) (hy : log m ≤ Y)
    (hr : ∀ u ∈ V, rest m u = l) :
    ∑ u ∈ V, fee m u ≤ (H+1)*exp (2*K+1)*weight l := by
  have hg : ∀ u ∈ V, bin u ∈ range (⌊H⌋₊+1) :=
    fun u hu => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
      ((bin_le u).trans (log_den_le (r₀.height _ (hv hu))))))
  rw [← sum_fiberwise_of_maps_to hg]
  refine (sum_le_sum (g := fun _ => exp (2*K+1)*weight l) ?_).trans ?_
  · intro i _
    exact r₀.bin_sum ((filter_subset _ V).trans hv) hm hy
      (fun u h => hr u (mem_filter.mp h).1) (fun u h => (mem_filter.mp h).2)
  rw [sum_const,card_range,nsmul_eq_mul, ← mul_assoc,Nat.cast_add,Nat.cast_one]
  have := weight_nonneg l
  gcongr
  exact Nat.floor_le r₀.Hpos

theorem fee_sum (hm : 0 < m) (hy : log m ≤ Y) :
    ∑ u ∈ U, fee m u ≤ exp (3*K+1) := by
  have hg : ∀ u ∈ U, rest m u ∈ U.image (rest m) := fun u h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hg]
  refine (sum_le_sum (g := fun l => (H+1)*exp (2*K+1)*weight l) ?_).trans ?_
  · intro l _
    exact r₀.rest_sum (filter_subset _ U) hm hy fun u h => (mem_filter.mp h).2
  rw [← mul_sum]
  have := r₀.Hpos
  refine (mul_le_mul_of_nonneg_left (weight_sum _) (by positivity)).trans ?_
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right r₀.series (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

end Roster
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

open Project Erdos89.FinitePlace PrimeCount
variable {p₀ : Place F.K}

theorem Roster.pay (r₀ : Roster F U H J K Y)
    (hm : 0 < m) (hy : log m ≤ Y) (hd : 0 ≤ d)
    {A₀ : Finset (ℂ × ℂ)} (ha : ∀ x ∈ A₀, x.1 ∈ U)
    (h : ∀ u ∈ U, ∀ V : Finset ℂ, V.Nonempty → (∀ v ∈ V, (u,v) ∈ A₀) →
      (V.card:ℝ) ≤ d * fee m u) :
    (A₀.card:ℝ) ≤ d * exp (3*K+1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (r₀.fee_sum hm hy) hd)
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := U) (show Set.MapsTo Prod.fst ↑A₀ ↑U from
    fun ⦃x⦄ hx => ha x hx),Nat.cast_sum,mul_sum]
  refine sum_le_sum fun u hu => ?_
  let G := A₀.filter fun x => x.1 = u
  have hi : Set.InjOn Prod.snd (G : Set (ℂ × ℂ)) := by
    intro x hx y hy he
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  change (G.card:ℝ) ≤ _
  rw [← card_image_of_injOn hi]
  rcases (G.image Prod.snd).eq_empty_or_nonempty with h0|hp
  · rw [h0,card_empty,Nat.cast_zero]; exact mul_nonneg hd (fee_nonneg ..)
  apply h u hu _ hp
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  rwa [← he, Prod.mk.eta]

#print axioms Roster.pay
end Erdos89.Rotation

end
