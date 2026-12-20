/-
# Part IV, Proposition `nc:prop:F`, Step 6: `PFW.OrbitsOccur` from "every pattern occurs"

Paper: `hexagon/part4.tex`, proof of Proposition `nc:prop:F`, Step 5 ("In particular every
pattern occurs", line 2715) and Step 6 (lines 2749-2752: "the patterns correspond bijectively to
the choices of one orbit at each split `v ∣ M`; at inert and ramified `v` there is one orbit
(Lemma `cm:lem:local`(e))"); `part3.tex`, Lemma `cm:lem:local`(e).

## Main result (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* **`orbitsOccur_of_patternsOccur : PFC.PatternsOccur K 𝔞 → PFW.OrbitsOccur K 𝔞`**.
* `orbitsOccur_of_thickChar : PFC.ThickChar K → PFW.OrbitsOccur K 𝔞` and
  `patternAverage_of_thickChar : PFC.ThickChar K → PF.PatternAverage K 𝔞`: of the hypothesis
  `OrbitsOccur` of `PFW.patternAverage_of` only (L) `PFC.ThickChar` remains.

Proof. Let `ν` be typical, `d₀ ∈ Φ_ν`, and `x_p ∈ 𝔞_p` with `N(x_p) = ν` for `p ∣ M`. By
`PFO.exists_approx` there are `d_p ∈ 𝔞` and units `g_p ∈ 𝒪_{F,p}` with `N(d_p) = g_p² ν` and
`g_p⁻¹ d_p ∈ x_p 𝒪¹_{K,p}`. Let `π_𝔓 = v_𝔓(d_p)` for `𝔓 ∣ p ∣ M` (`p` is determined by `𝔓`:
`rat_prime_unique`). Then `π` lies in the box `PFC.patBox 𝔞 M d₀` (`PFO.count_add_tau`), so
`π` is the pattern of some `d ∈ Φ_ν` (`PatternsOccur`), and the diagonal image of `d` lies in the
orbit of `x_p` for every `p ∣ M` (`PFO.mem_orbitP_of_approx`).

## Hypotheses

None besides the argument `PFC.PatternsOccur K 𝔞`, which `PFC.patternsOccur_of_thickChar` proves
from (L) `PFC.ThickChar K`.

## ISSUES

1. `PFW.OrbitsOccur` is correct as stated and is what `PFW.patternAverage_of` should consume;
   nothing had to be changed.
2. No error found in the paper at this point.
-/
import ArithmeticRigidity.PartIV.PFOLocal

open MeasureTheory NumberField FractionalIdeal
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace PFO

open PartIII PF Loc FibAd FibP

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- A prime of `K` contains only one rational prime. -/
theorem rat_prime_unique (𝔓 : PrimeK K) {q q' : ℕ} (hq : q.Prime) (hq' : q'.Prime)
    (h : ((q : ℕ) : 𝓞 K.K) ∈ 𝔓.asIdeal) (h' : ((q' : ℕ) : 𝓞 K.K) ∈ 𝔓.asIdeal) : q = q' := by
  by_contra hne
  have hcop : Nat.Coprime q q' := (Nat.coprime_primes hq hq').2 hne
  obtain ⟨a, b, hab⟩ := Nat.Coprime.isCoprime hcop
  have e : ((a : ℤ) : 𝓞 K.K) * ((q : ℕ) : 𝓞 K.K) + ((b : ℤ) : 𝓞 K.K) * ((q' : ℕ) : 𝓞 K.K) = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 K.K) hab
    push_cast at this
    exact this
  have h1 : (1 : 𝓞 K.K) ∈ 𝔓.asIdeal := by
    rw [← e]
    exact add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ h')
  exact 𝔓.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

/-- **Step 6: every family of local orbits in the fibres over a typical `ν` occurs**, from
"every pattern of the box occurs". -/
theorem orbitsOccur_of_patternsOccur (hP : PFC.PatternsOccur K 𝔞) : PFW.OrbitsOccur K 𝔞 := by
  intro M hM
  obtain ⟨Ps, k₁, hthick, hocc⟩ := hP M hM
  refine ⟨Ps, k₁, hthick, fun ν hν htyp x hx => ?_⟩
  obtain ⟨d₀, hd₀mem, hd₀0, hd₀N⟩ := id hν
  have hν0 : (ν : K.F) ≠ 0 := by
    rw [← hd₀N]
    exact fun h => hd₀0 ((relNorm_eq_zero K).1 h)
  have h𝔞 : 𝔞 ≠ 0 := fun h => hd₀0 (by rwa [h, FractionalIdeal.mem_zero_iff] at hd₀mem)
  have hd₀ : d₀ ∈ fibre K 𝔞 ν := ⟨hd₀mem, hd₀N⟩
  have hpat := hocc ν hν htyp d₀ hd₀
  have hA : ∀ q : primesDvd M hM, ∃ (d : (𝔞 : Submodule (𝓞 K.K) K.K))
      (g h : RF K ((q : Nat.Primes) : ℕ)),
      mulF K ((q : Nat.Primes) : ℕ) h g = oneF K ((q : Nat.Primes) : ℕ) ∧
      actA K 𝔞 ((q : Nat.Primes) : ℕ) h (dg ((q : Nat.Primes) : ℕ) (basisA K 𝔞) d)
        ∈ orbitP K 𝔞 ((q : Nat.Primes) : ℕ) (x q) ∧
      normHatP K 𝔞 ((q : Nat.Primes) : ℕ) (dg ((q : Nat.Primes) : ℕ) (basisA K 𝔞) d)
        = actN K 𝔞 ((q : Nat.Primes) : ℕ) (mulF K ((q : Nat.Primes) : ℕ) g g)
          (dg ((q : Nat.Primes) : ℕ) (basisN K 𝔞) ν) :=
    fun q => exists_approx (PFW.isRegularP_dg K 𝔞 _ ν hν0) (x q) (hx q)
  choose dq g h hh hy hNd using hA
  have hq : ∀ 𝔓 : PrimeK K, PFC.aboveM K M 𝔓 →
      ∃ q : primesDvd M hM, ((((q : Nat.Primes) : ℕ) : ℕ) : 𝓞 K.K) ∈ 𝔓.asIdeal := by
    intro 𝔓 h𝔓
    obtain ⟨q, hqM, hq𝔓⟩ := (PFW.natCast_mem_iff K 𝔓 M hM).1 h𝔓
    exact ⟨⟨q, (mem_primesDvd hM q).2 hqM⟩, hq𝔓⟩
  have habove : ∀ (𝔓 : PrimeK K) (q : primesDvd M hM),
      ((((q : Nat.Primes) : ℕ) : ℕ) : 𝓞 K.K) ∈ 𝔓.asIdeal → PFC.aboveM K M 𝔓 := fun 𝔓 q hq𝔓 =>
    (PFW.natCast_mem_iff K 𝔓 M hM).2 ⟨q, (mem_primesDvd hM q).1 q.2, hq𝔓⟩
  let π : PrimeK K → ℤ := fun 𝔓 =>
    if h𝔓 : PFC.aboveM K M 𝔓 then
      count K.K 𝔓 (spanSingleton (𝓞 K.K)⁰ ((dq (hq 𝔓 h𝔓).choose : K.K))) else 0
  have hπ : ∀ (𝔓 : PrimeK K) (q : primesDvd M hM),
      ((((q : Nat.Primes) : ℕ) : ℕ) : 𝓞 K.K) ∈ 𝔓.asIdeal →
      π 𝔓 = count K.K 𝔓 (spanSingleton (𝓞 K.K)⁰ ((dq q : K.K))) := by
    intro 𝔓 q hq𝔓
    have h𝔓 := habove 𝔓 q hq𝔓
    have e : (hq 𝔓 h𝔓).choose = q := Subtype.ext (Subtype.ext
      (rat_prime_unique K 𝔓 (hq 𝔓 h𝔓).choose.1.2 q.1.2 (hq 𝔓 h𝔓).choose_spec hq𝔓))
    show dite _ _ _ = _
    rw [dite_eq_left h𝔓, e]
  have hbox : π ∈ PFC.patBox 𝔞 M d₀ := by
    refine ⟨fun 𝔓 h => dite_eq_right h, fun 𝔓 h => ?_, fun 𝔓 h => ?_⟩
    · obtain ⟨q, hq𝔓⟩ := hq 𝔓 h
      have hqτ : ((((q : Nat.Primes) : ℕ) : ℕ) : 𝓞 K.K) ∈ (tauPrime K 𝔓).asIdeal :=
        (PFC.aboveM_tau (K := K) (M := ((q : Nat.Primes) : ℕ)) (𝔓 := 𝔓)).2 hq𝔓
      rw [hπ 𝔓 q hq𝔓, hπ (tauPrime K 𝔓) q hqτ, PFC.pat_above h,
        PFC.pat_above (PFC.aboveM_tau.2 h)]
      have : Fact ((q : Nat.Primes) : ℕ).Prime := ⟨q.1.2⟩
      have c1 := count_add_tau h𝔞 ν hν0 (dq q) (hh q) (hNd q) 𝔓 hq𝔓
      have hτ0 : tau K d₀ ≠ 0 := fun h0 => hd₀0 (by simpa using congrArg (tau K) h0)
      have c2 : count K.K 𝔓 (spanSingleton (𝓞 K.K)⁰ (incl K (ν : K.F)))
          = count K.K 𝔓 (spanSingleton (𝓞 K.K)⁰ d₀)
            + count K.K (tauPrime K 𝔓) (spanSingleton (𝓞 K.K)⁰ d₀) := by
        rw [← hd₀N, incl_relNorm, PFC.count_span_mul hd₀0 hτ0, PFC.count_tau_span 𝔓 hd₀0]
      omega
    · obtain ⟨q, hq𝔓⟩ := hq 𝔓 h
      rw [hπ 𝔓 q hq𝔓]
      have : Fact ((q : Nat.Primes) : ℕ).Prime := ⟨q.1.2⟩
      exact (mem_iff_count 𝔞 (approx_ne_zero ν hν0 (dq q) (hh q) (hNd q)) h𝔞).1 (dq q).2 𝔓
  rw [← hpat] at hbox
  obtain ⟨dstar, hds, hdsπ⟩ := hbox
  refine ⟨⟨dstar, hds.1⟩, hds, fun q => ?_⟩
  have : Fact ((q : Nat.Primes) : ℕ).Prime := ⟨q.1.2⟩
  refine mem_orbitP_of_approx h𝔞 ν hν0 (x q) (hx q) (dq q) (hh q) (hy q) (hNd q)
    ⟨dstar, hds.1⟩ hds.2 fun v hv => ?_
  rw [← hπ v q hv, ← hdsπ, PFC.pat_above (habove v q hv)]

/-- `OrbitsOccur` from the literature statement (L) `PFC.ThickChar`. -/
theorem orbitsOccur_of_thickChar (hT : PFC.ThickChar K) : PFW.OrbitsOccur K 𝔞 :=
  orbitsOccur_of_patternsOccur K 𝔞 (PFC.patternsOccur_of_thickChar K 𝔞 hT)

/-- **Step 6, second half** (`PF.PatternAverage`) from (L) `PFC.ThickChar` alone. -/
theorem patternAverage_of_thickChar (hT : PFC.ThickChar K) : PatternAverage K 𝔞 :=
  PFW.patternAverage_of K 𝔞 (orbitsOccur_of_thickChar K 𝔞 hT)

end
end PFO
end PartIV
end ArithmeticRigidity
