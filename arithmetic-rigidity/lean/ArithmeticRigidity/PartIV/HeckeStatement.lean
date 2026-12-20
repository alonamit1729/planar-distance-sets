import ArithmeticRigidity.PartIV.EQClassical
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# The single Hecke-type literature statement of Part IV

(L) `HeckeMertens k`: Mertens' theorem for `k` and `∑ υ(𝔓)/N𝔓 = O(1)` for a Grössencharacter
`υ ≠ N^{it}` (Landau 1903; Hecke 1918/1920). `HeckeMertensWeak k`: the same with
`≤ ε log log y + C_ε`, which is all that is used. `HeckeMertens.weak`.
Tools: a finite-order character that is a norm power is trivial (`eq_one_of_normPower_of_pow`);
the multiplicative extension `wChar w` of weights on primes and `isIdealChar_wChar`.
Audit and ISSUES: see `HeckeMain.lean`.
-/

open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace Hecke

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable (k : Type) [Field k] [NumberField k]

/-! ## The statement -/

theorem finite_primes_le (y : ℝ) :
    {𝔓 : HeightOneSpectrum (𝓞 k) | (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ y}.Finite := by
  have h := Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 k) ⌊y⌋₊
  refine (h.preimage (f := fun 𝔓 : HeightOneSpectrum (𝓞 k) => 𝔓.asIdeal) ?_).subset ?_
  · intro a _ b _ hab
    exact HeightOneSpectrum.ext hab
  · intro 𝔓 h𝔓
    exact Nat.le_floor h𝔓

/-- The primes of `k` of norm at most `y`. -/
def primesUpTo (y : ℝ) : Finset (HeightOneSpectrum (𝓞 k)) := (finite_primes_le k y).toFinset

theorem mem_primesUpTo {y : ℝ} {𝔓 : HeightOneSpectrum (𝓞 k)} :
    𝔓 ∈ primesUpTo k y ↔ (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ y := by
  unfold primesUpTo
  rw [Set.Finite.mem_toFinset]
  rfl

/-- **(L) Mertens' theorem for the number field `k`, with Grössencharacters.**

(i) `∑_{N𝔓 ≤ y} 1/N𝔓 = log log y + O_k(1)` for `y ≥ 3`;
(ii) for every Grössencharacter `υ` modulo `𝔪` (`EQ.IsGrossen`) that is not of the form `N^{it}`
on the ideals prime to `𝔪`, the partial sums `∑_{N𝔓 ≤ y, 𝔓 ∤ 𝔪} υ(𝔓)/N𝔓` are bounded (they
converge as `y → ∞`; only boundedness is stated). -/
def HeckeMertens : Prop :=
  (∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
    |∑ 𝔓 ∈ primesUpTo k y, 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) - Real.log (Real.log y)| ≤ C) ∧
  ∀ (𝔪 : Ideal (𝓞 k)) (υ : Ideal (𝓞 k) → ℂ), 𝔪 ≠ ⊥ → EQ.IsGrossen k 𝔪 υ →
    ¬ EQ.IsNormPower k 𝔪 υ →
    ∃ C : ℝ, ∀ y : ℝ,
      ‖∑ 𝔓 ∈ (primesUpTo k y).filter (fun 𝔓 => ¬ 𝔪 ≤ 𝔓.asIdeal),
        υ 𝔓.asIdeal / ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℂ)‖ ≤ C

/-- **The weak form of `HeckeMertens`**, which is all that the applications use: in (ii) the
partial sums are only `o(log log y)`: for every `ε > 0` they are `≤ ε log log y + C_ε` for
`y ≥ 3`. (This form follows from `EQ.HeckePIT`, i.e. `nc:eq:PIT`, by partial summation.) -/
def HeckeMertensWeak : Prop :=
  (∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
    |∑ 𝔓 ∈ primesUpTo k y, 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) - Real.log (Real.log y)| ≤ C) ∧
  ∀ (𝔪 : Ideal (𝓞 k)) (υ : Ideal (𝓞 k) → ℂ), 𝔪 ≠ ⊥ → EQ.IsGrossen k 𝔪 υ →
    ¬ EQ.IsNormPower k 𝔪 υ → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
      ‖∑ 𝔓 ∈ (primesUpTo k y).filter (fun 𝔓 => ¬ 𝔪 ≤ 𝔓.asIdeal),
        υ 𝔓.asIdeal / ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℂ)‖ ≤ ε * Real.log (Real.log y) + C

theorem zero_le_loglog {y : ℝ} (hy : 3 ≤ y) : 0 ≤ Real.log (Real.log y) := by
  apply Real.log_nonneg
  have h3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_three
  have := Real.log_le_log (by norm_num) hy
  linarith

variable {k} in
theorem HeckeMertens.weak (h : HeckeMertens k) : HeckeMertensWeak k :=
  ⟨h.1, fun 𝔪 υ h𝔪 hG hN ε hε => by
    obtain ⟨C, hC⟩ := h.2 𝔪 υ h𝔪 hG hN
    refine ⟨C, fun y hy => (hC y).trans ?_⟩
    have := mul_nonneg hε.le (zero_le_loglog hy)
    linarith⟩

/-! ## A character of finite order is not `N^{it}` unless it is trivial -/

theorem cpow_eq_one {A : ℕ} (hA : 0 < A) {T : ℝ}
    (h : ((A : ℕ) : ℂ) ^ ((T : ℂ) * Complex.I) = 1) :
    ∃ z : ℤ, T * Real.log A = z * (2 * Real.pi) := by
  have hA0 : ((A : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  rw [Complex.cpow_def_of_ne_zero hA0, Complex.exp_eq_one_iff] at h
  obtain ⟨z, hz⟩ := h
  refine ⟨z, ?_⟩
  rw [← Complex.natCast_log] at hz
  have e1 : (((T * Real.log A : ℝ) : ℂ)) * Complex.I
      = (((z : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    have e0 : (((z : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = (z : ℂ) * (2 * (Real.pi : ℂ)) := by
      push_cast; ring
    rw [Complex.ofReal_mul, e0]
    linear_combination hz
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero e1

theorem indep {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hab : Nat.Coprime a b) {T : ℝ} {x y : ℤ}
    (hx : T * Real.log a = x * (2 * Real.pi)) (hy : T * Real.log b = y * (2 * Real.pi)) :
    T = 0 := by
  by_contra hT
  have hla : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha)
  have hlb : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
    rcases hx with h | h
    · exact hT h
    · rcases h with h | h | h
      · omega
      · omega
      · have : (0 : ℝ) ≤ a := Nat.cast_nonneg _
        linarith
  have h1 : (y : ℝ) * Real.log a = x * Real.log b := by
    have : T * ((y : ℝ) * Real.log a - x * Real.log b) = 0 := by
      have e1 : T * ((y : ℝ) * Real.log a - x * Real.log b)
          = y * (T * Real.log a) - x * (T * Real.log b) := by ring
      rw [e1, hx, hy]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hT
    · linarith
  have h2 : ((y.natAbs : ℕ) : ℝ) * Real.log a = ((x.natAbs : ℕ) : ℝ) * Real.log b := by
    have := congrArg abs h1
    rw [abs_mul, abs_mul, abs_of_pos hla, abs_of_pos hlb] at this
    rw [Nat.cast_natAbs, Nat.cast_natAbs]
    push_cast
    exact this
  have h3 : Real.log ((a : ℝ) ^ y.natAbs) = Real.log ((b : ℝ) ^ x.natAbs) := by
    rw [Real.log_pow, Real.log_pow]; exact h2
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have h4 : (a : ℝ) ^ y.natAbs = (b : ℝ) ^ x.natAbs :=
    Real.log_injOn_pos (Set.mem_Ioi.2 (pow_pos ha0 _)) (Set.mem_Ioi.2 (pow_pos hb0 _)) h3
  have h5 : a ^ y.natAbs = b ^ x.natAbs := by exact_mod_cast h4
  have h6 : Nat.Coprime (a ^ y.natAbs) (b ^ x.natAbs) := Nat.Coprime.pow _ _ hab
  rw [h5, Nat.coprime_self] at h6
  have h7 : 1 < b ^ x.natAbs := Nat.one_lt_pow (Int.natAbs_ne_zero.2 hx0) hb
  omega

variable {k}

/-- The ideal generated by a natural number prime to `N𝔪` is prime to `𝔪`. -/
theorem coprime_span_nat {𝔪 : Ideal (𝓞 k)} {a : ℕ}
    (h : Nat.Coprime a (Ideal.absNorm 𝔪)) : IsCoprime (Ideal.span {((a : ℕ) : 𝓞 k)}) 𝔪 := by
  rw [Ideal.isCoprime_iff_exists]
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 h
  refine ⟨(u : 𝓞 k) * (a : 𝓞 k), Ideal.mul_mem_left _ _ (Ideal.subset_span rfl),
    (v : 𝓞 k) * ((Ideal.absNorm 𝔪 : ℕ) : 𝓞 k), Ideal.mul_mem_left _ _ (Ideal.absNorm_mem 𝔪), ?_⟩
  have := congrArg (Int.cast : ℤ → 𝓞 k) huv
  push_cast at this
  exact this

theorem absNorm_span_nat (a : ℕ) :
    Ideal.absNorm (Ideal.span {((a : ℕ) : 𝓞 k)}) = a ^ Module.finrank ℤ (𝓞 k) := by
  rw [Ideal.absNorm_span_singleton]
  have : ((a : ℕ) : 𝓞 k) = algebraMap ℤ (𝓞 k) (a : ℤ) := by simp
  rw [this, Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast]

/-- If `υ((a))^n = 1` (`n ≥ 1`) for the rational integers `a > 1` prime to `N𝔪`, and `υ = N^{it}`
on the ideals prime to `𝔪 ≠ 0`, then `υ = 1` there. -/
theorem eq_one_of_normPower_of_nat {𝔪 : Ideal (𝓞 k)} (h𝔪 : 𝔪 ≠ ⊥) {υ : Ideal (𝓞 k) → ℂ}
    {n : ℕ} (hn : 0 < n)
    (hpow : ∀ a : ℕ, 1 < a → Nat.Coprime a (Ideal.absNorm 𝔪) →
      υ (Ideal.span {((a : ℕ) : 𝓞 k)}) ^ n = 1)
    (hN : EQ.IsNormPower k 𝔪 υ) :
    ∀ 𝔠 : Ideal (𝓞 k), 𝔠 ≠ ⊥ → IsCoprime 𝔠 𝔪 → υ 𝔠 = 1 := by
  obtain ⟨t, ht⟩ := hN
  set m := Ideal.absNorm 𝔪 with hm
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => h𝔪 (Ideal.absNorm_eq_zero_iff.1 h))
  set d := Module.finrank ℤ (𝓞 k) with hd
  have hd0 : 0 < d := Module.finrank_pos
  have key : ∀ a : ℕ, 1 < a → Nat.Coprime a m →
      ∃ z : ℤ, ((n : ℝ) * t * d) * Real.log a = z * (2 * Real.pi) := by
    intro a ha hc
    have hne : Ideal.span {((a : ℕ) : 𝓞 k)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact_mod_cast (by omega : a ≠ 0)
    have h1 := hpow a ha hc
    rw [ht _ hne (coprime_span_nat hc), absNorm_span_nat, ← Complex.cpow_nat_mul] at h1
    have h2 : ((n : ℂ)) * ((t : ℂ) * Complex.I) = (((n : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h2] at h1
    obtain ⟨z, hz⟩ := cpow_eq_one (pow_pos (by omega : 0 < a) d) h1
    refine ⟨z, ?_⟩
    rw [← hz]
    push_cast
    rw [Real.log_pow]
    ring
  have ha : Nat.Coprime (m + 1) m := by simp
  have hb : Nat.Coprime (m * (m + 1) + 1) m := by simp
  have hab : Nat.Coprime (m + 1) (m * (m + 1) + 1) := by simp
  obtain ⟨x, hx⟩ := key (m + 1) (by omega) ha
  obtain ⟨y, hy⟩ := key (m * (m + 1) + 1) (by nlinarith) hb
  have hT := indep (by omega) (by nlinarith) hab hx hy
  have ht0 : t = 0 := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
    rcases mul_eq_zero.1 hT with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hn'
      · exact h
    · exact absurd h hd'
  intro 𝔠 h𝔠 hc
  rw [ht 𝔠 h𝔠 hc, ht0]
  simp

/-- If `υ^n = 1` (`n ≥ 1`) and `υ = N^{it}` on the ideals prime to `𝔪 ≠ 0`, then `υ = 1` there. -/
theorem eq_one_of_normPower_of_pow {𝔪 : Ideal (𝓞 k)} (h𝔪 : 𝔪 ≠ ⊥) {υ : Ideal (𝓞 k) → ℂ}
    {n : ℕ} (hn : 0 < n)
    (hpow : ∀ 𝔠 : Ideal (𝓞 k), 𝔠 ≠ ⊥ → IsCoprime 𝔠 𝔪 → υ 𝔠 ^ n = 1)
    (hN : EQ.IsNormPower k 𝔪 υ) :
    ∀ 𝔠 : Ideal (𝓞 k), 𝔠 ≠ ⊥ → IsCoprime 𝔠 𝔪 → υ 𝔠 = 1 :=
  eq_one_of_normPower_of_nat h𝔪 hn (fun a ha hc => hpow _ (by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast (by omega : a ≠ 0)) (coprime_span_nat hc)) hN

/-! ## Characters of the ideal group given by their values on the primes -/

local notation "FIk" => FractionalIdeal (𝓞 k)⁰ k

/-- The character of the ideal group with value `w 𝔓` at the prime `𝔓`:
`𝔠 ↦ ∏_𝔓 w(𝔓)^{v_𝔓(𝔠)}`. -/
def wChar (w : HeightOneSpectrum (𝓞 k) → ℂˣ) (𝔠 : Ideal (𝓞 k)) : ℂ :=
  ((∏ᶠ 𝔓 : HeightOneSpectrum (𝓞 k), w 𝔓 ^ FractionalIdeal.count k 𝔓 (𝔠 : FIk) : ℂˣ) : ℂ)

theorem finite_supp (w : HeightOneSpectrum (𝓞 k) → ℂˣ) (I : FIk) :
    (Function.mulSupport fun 𝔓 : HeightOneSpectrum (𝓞 k) =>
      w 𝔓 ^ FractionalIdeal.count k 𝔓 I).Finite := by
  have h := FractionalIdeal.finite_factors (K := k) I
  rw [Filter.eventually_cofinite] at h
  refine h.subset fun 𝔓 h𝔓 => ?_
  rw [Function.mem_mulSupport] at h𝔓
  intro h0
  apply h𝔓
  rw [h0, zpow_zero]

theorem wChar_mul (w : HeightOneSpectrum (𝓞 k) → ℂˣ) {𝔠 𝔡 : Ideal (𝓞 k)} (h𝔠 : 𝔠 ≠ ⊥)
    (h𝔡 : 𝔡 ≠ ⊥) : wChar w (𝔠 * 𝔡) = wChar w 𝔠 * wChar w 𝔡 := by
  unfold wChar
  rw [← Units.val_mul, ← finprod_mul_distrib (finite_supp w _) (finite_supp w _)]
  congr 2
  funext 𝔓
  rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul k 𝔓
    (FractionalIdeal.coeIdeal_ne_zero.2 h𝔠) (FractionalIdeal.coeIdeal_ne_zero.2 h𝔡), zpow_add]

theorem wChar_norm {w : HeightOneSpectrum (𝓞 k) → ℂˣ} (hw : ∀ 𝔓, ‖((w 𝔓 : ℂˣ) : ℂ)‖ = 1)
    (𝔠 : Ideal (𝓞 k)) : ‖wChar w 𝔠‖ = 1 := by
  unfold wChar
  refine finprod_induction (p := fun u : ℂˣ => ‖(u : ℂ)‖ = 1) (by simp) ?_ ?_
  · intro a b ha hb
    rw [Units.val_mul, norm_mul, ha, hb, mul_one]
  · intro 𝔓
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, hw, one_zpow]

theorem wChar_prime (w : HeightOneSpectrum (𝓞 k) → ℂˣ) (𝔓 : HeightOneSpectrum (𝓞 k)) :
    wChar w 𝔓.asIdeal = w 𝔓 := by
  unfold wChar
  rw [finprod_eq_single _ 𝔓, FractionalIdeal.count_self, zpow_one]
  intro 𝔔 h𝔔
  rw [FractionalIdeal.count_maximal, if_neg (fun h => h𝔔 h.symm), zpow_zero]

/-- `wChar` as a finite product. -/
theorem wChar_eq_prod (w : HeightOneSpectrum (𝓞 k) → ℂˣ) (𝔠 : Ideal (𝓞 k))
    (S : Finset (HeightOneSpectrum (𝓞 k)))
    (hS : ∀ 𝔓, FractionalIdeal.count k 𝔓 (𝔠 : FIk) ≠ 0 → 𝔓 ∈ S) :
    wChar w 𝔠 = ((∏ 𝔓 ∈ S, w 𝔓 ^ FractionalIdeal.count k 𝔓 (𝔠 : FIk) : ℂˣ) : ℂ) := by
  unfold wChar
  rw [finprod_eq_prod_of_mulSupport_subset]
  intro 𝔓 h𝔓
  rw [Function.mem_mulSupport] at h𝔓
  refine hS 𝔓 fun h0 => h𝔓 ?_
  rw [h0, zpow_zero]

theorem isIdealChar_wChar {w : HeightOneSpectrum (𝓞 k) → ℂˣ}
    (hw : ∀ 𝔓, ‖((w 𝔓 : ℂˣ) : ℂ)‖ = 1) : EQ.IsIdealChar k (wChar w) :=
  ⟨fun _ _ h𝔠 h𝔡 => wChar_mul w h𝔠 h𝔡, fun 𝔠 _ => wChar_norm hw 𝔠⟩

/-- The trivial character at infinity. -/
theorem isInfChar_one : EQ.IsInfChar k (fun _ => 1) :=
  ⟨continuousOn_const, fun _ _ _ _ => (one_mul 1).symm, fun _ _ => norm_one⟩

end

end Hecke
end PartIV
end ArithmeticRigidity
