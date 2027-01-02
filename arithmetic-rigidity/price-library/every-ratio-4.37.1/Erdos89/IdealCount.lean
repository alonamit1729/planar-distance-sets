module

public import Erdos89.SmallReps
public import Erdos89.SieveAverage

@[expose] public section

/-!
# Ideal counting in a fixed field

The fixed-field ideal asymptotic in Mathlib supplies linear upper and
lower bounds, also for small positive scales by adjustment of constants.
Products of positive powers of distinct prime ideals remember the support.
-/

noncomputable section
open Finset NumberField IsDedekindDomain Filter
open scoped Classical nonZeroDivisors Topology

namespace Erdos89.Lattice

abbrev NZ (K : Type) [Field K] [NumberField K] := ↥(Ideal (𝓞 K))⁰

variable {K : Type} [Field K] [NumberField K]

def sizeI (I : NZ K) : ℝ := Ideal.absNorm (I : Ideal (𝓞 K))

theorem one_le_sizeI (I : NZ K) : 1 ≤ sizeI I := by
  unfold sizeI
  exact_mod_cast (show 1 ≤ Ideal.absNorm I.val from Ideal.absNorm_pos_of_nonZeroDivisors I)

theorem sizeI_pos (I : NZ K) : 0 < sizeI I := one_pos.trans_le (one_le_sizeI I)

@[simp] theorem sizeI_one (K : Type) [Field K] [NumberField K] :
    sizeI (1 : NZ K) = 1 := by simp [sizeI]

theorem sizeI_mul (I J : NZ K) : sizeI (I*J) = sizeI I * sizeI J := by
  simp only [sizeI,Submonoid.coe_mul,map_mul,Nat.cast_mul]

theorem finite_ideals (K : Type) [Field K] [NumberField K] (X : ℝ) :
    {I : NZ K | sizeI I ≤ X}.Finite := by
  apply (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) ⌈X⌉₊).subset
  intro I hI
  exact Nat.cast_le (α := ℝ) |>.mp ((show sizeI I ≤ X from hI).trans (Nat.le_ceil _))

def ideals (K : Type) [Field K] [NumberField K] (X : ℝ) := (finite_ideals K X).toFinset

@[simp] theorem mem_ideals {X : ℝ} {I : NZ K} : I ∈ ideals K X ↔ sizeI I ≤ X :=
  Set.Finite.mem_toFinset _

theorem ideals_mono (K : Type) [Field K] [NumberField K] {X Y : ℝ} (h : X ≤ Y) :
    ideals K X ⊆ ideals K Y := fun _ hi => mem_ideals.mpr ((mem_ideals.mp hi).trans h)

theorem ideals_limit (K : Type) [Field K] [NumberField K] :
    Tendsto (fun x : ℝ => ((ideals K x).card : ℝ) / x) atTop (𝓝 (dedekindZeta_residue K)) := by
  have hc (x : ℝ) : (ideals K x).card = Nat.card {I : NZ K // sizeI I ≤ x} := by
    exact ((Nat.card_coe_set_eq _).trans (Set.ncard_eq_toFinset_card _ (finite_ideals K x))).symm
  simp_rw [hc]
  exact NumberField.Ideal.tendsto_norm_le_div_atTop₀ K

/-- One choice of upper and lower constants for all real X ≥ 1. -/
theorem ideal_bounds (K : Type) [Field K] [NumberField K] :
    ∃ a b : ℝ, 0 < a ∧ 1 ≤ b ∧ ∀ X : ℝ, 1 ≤ X →
      a*X ≤ ((ideals K X).card : ℝ) ∧ ((ideals K X).card : ℝ) ≤ b*X := by
  let c := dedekindZeta_residue K
  have hc : 0 < c := dedekindZeta_residue_pos _
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp ((ideals_limit K).eventually
    (Ioo_mem_nhds (show c/2 < c by linarith) (show c < c+1 by linarith)))
  let D := max X₀ 1
  have hd : 1 ≤ D := le_max_right ..
  have hd' : 0 < D := one_pos.trans_le hd
  refine ⟨min (c/2) D⁻¹, max (c+1) ((ideals K D).card : ℝ),
    lt_min (half_pos hc) (by positivity), (show 1 ≤ c+1 by linarith).trans (le_max_left ..),?_⟩
  intro X hX
  have hp := one_pos.trans_le hX
  by_cases hh : D ≤ X
  · obtain ⟨h₁,h₂⟩ := hX₀ X ((le_max_left ..).trans hh)
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left ..) hp.le).trans ((lt_div_iff₀ hp).mp h₁).le,
      ((div_lt_iff₀ hp).mp h₂).le.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp.le)⟩
  · have h1 : 1 ≤ ((ideals K X).card : ℝ) := by
      exact_mod_cast (show 1 ≤ (ideals K X).card from card_pos.mpr
        ⟨1,mem_ideals.mpr (by simpa using hX)⟩)
    constructor
    · refine le_trans ?_ h1
      apply (mul_le_mul_of_nonneg_right (min_le_right ..) hp.le).trans
      rw [inv_mul_le_iff₀ hd',mul_one]
      exact le_of_not_ge hh
    · apply (Nat.cast_le.mpr (card_le_card (ideals_mono K (le_of_not_ge hh)))).trans
      exact (le_max_right ..).trans (le_mul_of_one_le_right
        (le_trans (Nat.cast_nonneg _) (le_max_right ..)) hX)

def primeSize (p : Place K) : ℝ := Ideal.absNorm p.asIdeal

theorem one_lt_primeSize (p : Place K) : 1 < primeSize p := by
  unfold primeSize
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p

theorem two_le_primeSize (p : Place K) : 2 ≤ primeSize p := by
  unfold primeSize
  exact_mod_cast (show 2 ≤ Ideal.absNorm p.asIdeal from
    NumberField.HeightOneSpectrum.one_lt_absNorm p)

theorem primeSize_pos (p : Place K) : 0 < primeSize p := one_pos.trans (one_lt_primeSize p)

def primeNZ (p : Place K) : NZ K := ⟨p.asIdeal,mem_nonZeroDivisors_iff_ne_zero.mpr p.prime.ne_zero⟩

@[simp] theorem sizeI_primeNZ (p : Place K) : sizeI (primeNZ p) = primeSize p := rfl

theorem normQ_eq (e : Place K → ℕ) (p : Place K) : normQ e p = primeSize p ^ e p := by
  simp only [normQ,modulus,primeSize,map_pow,Nat.cast_pow]

/-- Nonzero integral ideal corresponding to a squarefree set of coordinates,
allowing powers at the coordinates. -/
def code (e : Place K → ℕ) (S : Finset (Place K)) : NZ K :=
  ⟨∏ p ∈ S, modulus e p,mem_nonZeroDivisors_iff_ne_zero.mpr
    (prod_ne_zero_iff.mpr fun p _ => modulus_ne_zero e p)⟩

theorem sizeI_code (e : Place K → ℕ) (S : Finset (Place K)) :
    sizeI (code e S) = ∏ p ∈ S, normQ e p := (prod_normQ e S).symm

theorem dvd_code {e : Place K → ℕ} (he : ∀ p, 0 < e p) (S : Finset (Place K))
    (p : Place K) : p.asIdeal ∣ (code e S).val ↔ p ∈ S := by
  change p.asIdeal ∣ ∏ i ∈ S, modulus e i ↔ _
  rw [p.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,hdiv⟩
    have h : p = q := by
      by_contra hne
      exact p.prime.not_isUnit ((p.isCoprime_of_ne q hne).isUnit_of_dvd (p.prime.dvd_of_dvd_pow hdiv))
    exact h.symm ▸ hq
  · exact fun hp => ⟨p,hp,dvd_pow_self _ (he p).ne'⟩

theorem code_injective {e : Place K → ℕ} (he : ∀ p, 0 < e p) : Function.Injective (code e) := by
  intro S T h
  ext p
  rw [← dvd_code he,← dvd_code he,h]

theorem log_sizeI_code (e : Place K → ℕ) (S : Finset (Place K)) :
    Real.log (sizeI (code e S)) = ∑ p ∈ S, Real.log (normQ e p) := by
  rw [sizeI_code,Real.log_prod (fun p _ => (normQ_pos e p).ne')]

theorem short_size {e : Place K → ℕ} {B S : Finset (Place K)} {Q : ℝ}
    (hq : 0 < Q) (h : S ∈ Sieve.short B (fun p => Real.log (normQ e p)) (Real.log Q)) :
    sizeI (code e S) ≤ Q := by
  rw [← Real.log_le_log_iff (sizeI_pos _) hq,log_sizeI_code]
  exact (Sieve.mem_short.mp h).2

theorem card_short {e : Place K → ℕ} (he : ∀ p, 0 < e p) (B : Finset (Place K))
    {Q : ℝ} (hq : 0 < Q) :
    (Sieve.short B (fun p => Real.log (normQ e p)) (Real.log Q)).card ≤ (ideals K Q).card :=
  card_le_card_of_injOn (code e) (fun _ h => mem_ideals.mpr (short_size hq h))
    (code_injective he).injOn

end Erdos89.Lattice
