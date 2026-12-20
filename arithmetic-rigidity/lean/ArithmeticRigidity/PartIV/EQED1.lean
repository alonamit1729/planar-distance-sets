/-
# Part IV, Section `nc:sec:EQ`: `𝒟₁(s) = (s-1)^{-1/2} g₁(s)` (`EQI.D1Form`, proved from (H))

See the header of `EQEFinal.lean`. Here **`d1Form : HeckeZeta K.K → EQI.D1Form K`** (proof of Lemma
`nc:lem:dirichlet`(a), the function `𝒟₁`):

* `D1_eq_exp`: `𝒟₁(s) = exp(-∑_𝔭 log(1 - N𝔭^{-m_𝔭 s}))`, `m_𝔭 = 2` at inert primes, else `1`;
* `two_d1Log`: `2 log 𝒟₁ = log ζ_K + h` on `Re s > 1`, with
  `h = ∑_{𝔭 not split} (log(1 - N𝔓^{-s}) - 2 log(1 - N𝔭^{-m_𝔭 s}))` holomorphic on `Re s > 3/4`
  (finitely many ramified primes; `N𝔓 ≥ N𝔭²` at inert primes);
* `(s-1) 𝒟₁(s)² = (ρ_K + (s-1) g(s)) e^{h(s)}` is analytic without zeros on `Re s ≥ 1`
  (`HeckeZeta K.K`; no zero in `Re s > 1` because it is an exponential there), and `log_extend`
  gives the square root.
-/
import ArithmeticRigidity.PartIV.EQEPrimes

open Filter Topology NumberField IsDedekindDomain
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace EQE

open PartIII EQ EQS EQI

noncomputable section

attribute [local instance] numberField_K numberField_F

theorem cast_pow_cpow (n m : ℕ) (z : ℂ) : (((n ^ m : ℕ) : ℂ)) ^ z = ((n : ℂ) ^ z) ^ m := by
  induction m with
  | zero => simp
  | succ j ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_cpow, ih, pow_succ]

section General

variable (k : Type) [Field k] [NumberField k]

theorem norm_neg_nP_pow_le (𝔭 : HeightOneSpectrum (𝓞 k)) {m : ℕ} (hm : m ≠ 0) (s : ℂ)
    (hs : 0 ≤ s.re) :
    ‖-(nP k 𝔭 s) ^ m‖ ≤ (((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-s.re)) ^ m ∧
    ‖-(nP k 𝔭 s) ^ m‖ ≤ ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-s.re) := by
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℕ) := by exact_mod_cast two_le_absNorm k 𝔭
  have h1 : ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-s.re) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  rw [norm_neg, norm_pow, norm_nP]
  exact ⟨le_refl _, pow_le_of_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1 hm⟩

theorem differentiableOn_log_nP (𝔭 : HeightOneSpectrum (𝓞 k)) {m : ℕ} (hm : m ≠ 0) :
    DifferentiableOn ℂ (fun s => Complex.log (1 + -(nP k 𝔭 s) ^ m)) {s : ℂ | 3 / 4 < s.re} := by
  intro s hs
  have hs' : 3 / 4 < s.re := hs
  have hmem : 1 + -(nP k 𝔭 s) ^ m ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one (lt_of_le_of_lt
      ((norm_neg_nP_pow_le k 𝔭 hm s (by linarith)).2.trans
        (rpow_le_three_quarters k 𝔭 hs'.le)) (by norm_num))
  exact (((differentiableAt_const _).add
    (((differentiable_nP k 𝔭 s).pow m).neg)).clog hmem).differentiableWithinAt

end General

variable (K : CField)

/-! ## The Euler product of `𝒟₁` -/

/-- The term of `𝒟₁` at an ideal. -/
def d1Term (s : ℂ) (I : Ideal (𝓞 K.F)) : ℂ :=
  if I ∈ SNorm K then ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) else 0

theorem norm_d1Term_le (s : ℂ) (I : Ideal (𝓞 K.F)) :
    ‖d1Term K s I‖ ≤ ((Ideal.absNorm I : ℕ) : ℝ) ^ (-s.re) := by
  unfold d1Term
  split_ifs with h
  · have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero fun h0 =>
      h.1 (Ideal.absNorm_eq_zero_iff.1 h0)
    rw [Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re]
  · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem summable_d1Term {s : ℂ} (hs : 1 < s.re) : Summable (fun I => ‖d1Term K s I‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_d1Term_le K s)
    (EQI.summable_absNorm_rpow K.F hs)

theorem D1_eq_tsum {s : ℂ} (hs : 1 < s.re) : D1 K s = ∑' I, d1Term K s I := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs; linarith
  set a : Ideal (𝓞 K.F) → ℂ := fun I => if I ∈ SNorm K then 1 else 0 with ha
  have e : ∀ I : Ideal (𝓞 K.F), d1Term K s I = a I * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) := by
    intro I; unfold d1Term; simp only [ha]; split_ifs <;> simp
  have hsum : Summable (fun I : Ideal (𝓞 K.F) => a I * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s)) :=
    (summable_d1Term K hs).of_norm.congr e
  rw [tsum_congr e, ← EQI.LSeries_eq_tsum_ideals K.F a hs0 hsum]
  unfold D1
  congr 1
  funext n
  simp only [ha, coeffS]
  rw [Finset.sum_boole]
  simp only [Complex.ofReal_natCast]
  rfl

/-- `log 𝒟₁(s) = -∑_𝔭 log(1 - N𝔭^{-m_𝔭 s})`. -/
def d1Log (s : ℂ) : ℂ := -∑' 𝔭 : PrimeF K, Complex.log (1 + -(nP K.F 𝔭 s) ^ mD K 𝔭)

/-- **The Euler product of `𝒟₁`**, exponential form. -/
theorem D1_eq_exp {s : ℂ} (hs : 1 < s.re) :
    Summable (fun 𝔭 : PrimeF K => Complex.log (1 + -(nP K.F 𝔭 s) ^ mD K 𝔭)) ∧
    D1 K s = Complex.exp (d1Log K s) := by
  rw [D1_eq_tsum K hs]
  refine ideal_euler_exp (d1Term K s) (summable_d1Term K hs) (mD K) (mD_ne_zero K)
    (fun 𝔭 => (nP K.F 𝔭 s) ^ mD K 𝔭) (fun 𝔭 I => ?_) ?_ (fun I hI hF => ?_) ?_ (fun 𝔭 => ?_)
  · unfold d1Term
    by_cases hI : I ∈ SNorm K
    · rw [if_pos hI, if_pos ((pow_mul_mem_SNorm_iff K 𝔭 I).2 hI), map_mul, map_pow, Nat.cast_mul,
        Complex.natCast_mul_cpow, cast_pow_cpow]
      rfl
    · rw [if_neg hI, if_neg (fun h => hI ((pow_mul_mem_SNorm_iff K 𝔭 I).1 h)), mul_zero]
  · unfold d1Term
    rw [if_pos (by rw [← Ideal.one_eq_top]; exact one_mem_SNorm K), Ideal.absNorm_top]; simp
  · have hS : I ∈ SNorm K := by
      by_contra h; apply hF; unfold d1Term; rw [if_neg h]
    exact exists_pow_dvd_of_mem_SNorm K hS hI
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun 𝔭 => ?_)
      (summable_prime_rpow K.F hs)
    have := (norm_neg_nP_pow_le K.F 𝔭 (mD_ne_zero K 𝔭) s (by linarith)).2
    rwa [norm_neg] at this
  · have := (norm_neg_nP_pow_le K.F 𝔭 (mD_ne_zero K 𝔭) s (by linarith)).2
    rw [norm_neg] at this
    exact lt_of_le_of_lt (this.trans (rpow_le_three_quarters K.F 𝔭 (by linarith))) (by norm_num)

theorem differentiableOn_d1Log : DifferentiableOn ℂ (d1Log K) {s : ℂ | 1 < s.re} := by
  refine differentiableOn_re_gt fun x hx => ?_
  unfold d1Log
  refine (differentiableOn_tsum_log
    (fun (𝔭 : PrimeF K) s => -(nP K.F 𝔭 s) ^ mD K 𝔭) (isOpen_re_gt x)
    (fun 𝔭 => ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-x)) (summable_prime_rpow K.F hx)
    (fun 𝔭 => (((differentiable_nP K.F 𝔭).pow _).neg).differentiableOn) ?_ ?_).neg
  all_goals
    intro 𝔭 s hs
    have hs' : x < s.re := hs
    have h1 := ((norm_neg_nP_pow_le K.F 𝔭 (mD_ne_zero K 𝔭) s (by linarith)).2).trans
      (rpow_mono_exp K.F 𝔭 hs'.le)
    first
      | exact h1
      | exact h1.trans (rpow_le_three_quarters K.F 𝔭 (by linarith))

/-! ## Comparison with `ζ_K` -/

/-- The term at `𝔭` of `2 log 𝒟₁ - log ζ_K`. -/
def tTerm (𝔭 : PrimeF K) (s : ℂ) : ℂ :=
  if IsSplitPrime K 𝔭 then 0 else
    Complex.log (1 + -(nP K.K (Pov K 𝔭) s) ^ 1) -
      2 * Complex.log (1 + -(nP K.F 𝔭 s) ^ mD K 𝔭)

theorem fibre_log (𝔭 : PrimeF K) (s : ℂ) :
    ∑' y : {𝔓 : PrimeK K // EQO.belowP K 𝔓 = 𝔭}, Complex.log (1 + -(nP K.K y.1 s)) =
      2 * Complex.log (1 + -(nP K.F 𝔭 s) ^ mD K 𝔭) + tTerm K 𝔭 s := by
  rw [fibre_sum K (fun 𝔓 => Complex.log (1 + -(nP K.K 𝔓 s))) 𝔭]
  unfold tTerm
  split_ifs with hsp
  · obtain ⟨-, -, h1, h2⟩ := pi_spec K hsp
    have hm : mD K 𝔭 = 1 := by unfold mD; rw [if_neg (not_prime_of_split K hsp)]
    have e1 : nP K.K (pi1 K 𝔭) s = nP K.F 𝔭 s := by unfold nP; rw [h1]
    have e2 : nP K.K (pi2 K 𝔭) s = nP K.F 𝔭 s := by unfold nP; rw [h2]
    rw [e1, e2, hm, pow_one]; ring
  · rw [pow_one]; ring

/-- The majorant of `tTerm` on `Re s > 3/4`. -/
def uB (𝔭 : PrimeF K) : ℝ :=
  9 * ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) + if IsRamPrime K 𝔭 then 9 else 0

theorem summable_uB : Summable (uB K) := by
  refine ((summable_prime_rpow K.F (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 9).add ?_
  refine summable_of_hasFiniteSupport ((EQO.ramCount K).1.subset fun 𝔭 h𝔭 => ?_)
  by_contra h
  exact h𝔭 (if_neg h)

theorem norm_tTerm_le (𝔭 : PrimeF K) {s : ℂ} (hs : 3 / 4 < s.re) : ‖tTerm K 𝔭 s‖ ≤ uB K 𝔭 := by
  have hN2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℕ) := by exact_mod_cast two_le_absNorm K.F 𝔭
  have h32 : 0 ≤ ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_nonneg (by linarith) _
  unfold tTerm uB
  split_ifs with hsp hram hram
  · rw [norm_zero]; positivity
  · rw [norm_zero]; positivity
  · -- ramified
    have hF := norm_neg_nP_pow_le K.F 𝔭 (mD_ne_zero K 𝔭) s (by linarith)
    have hK := norm_neg_nP_pow_le K.K (Pov K 𝔭) one_ne_zero s (by linarith)
    have hF' := hF.2.trans (rpow_le_three_quarters K.F 𝔭 hs.le)
    have hK' := hK.2.trans (rpow_le_three_quarters K.K (Pov K 𝔭) hs.le)
    have h1 := norm_log_one_add_le hF'
    have h2 := norm_log_one_add_le hK'
    calc ‖Complex.log (1 + -(nP K.K (Pov K 𝔭) s) ^ 1) -
          2 * Complex.log (1 + -(nP K.F 𝔭 s) ^ mD K 𝔭)‖
        ≤ ‖Complex.log (1 + -(nP K.K (Pov K 𝔭) s) ^ 1)‖ +
          2 * ‖Complex.log (1 + -(nP K.F 𝔭 s) ^ mD K 𝔭)‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]; simp
      _ ≤ 9 := by linarith
      _ ≤ _ := by linarith
  · -- inert
    have hin : IsInert K 𝔭 := by
      by_contra hin; exact hram (isRam_of_not_prime K hsp hin)
    have hm : mD K 𝔭 = 2 := by unfold mD; rw [if_pos hin]
    have hF := norm_neg_nP_pow_le K.F 𝔭 (mD_ne_zero K 𝔭) s (by linarith)
    have hK := norm_neg_nP_pow_le K.K (Pov K 𝔭) one_ne_zero s (by linarith)
    have hF' := hF.2.trans (rpow_le_three_quarters K.F 𝔭 hs.le)
    have hK' := hK.2.trans (rpow_le_three_quarters K.K (Pov K 𝔭) hs.le)
    have h1 := norm_log_one_add_le hF'
    have h2 := norm_log_one_add_le hK'
    -- `N𝔭^{-2σ} ≤ N𝔭^{-3/2}`
    have e1 : (((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-s.re)) ^ 2 ≤
        ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have e2 : ((Ideal.absNorm (Pov K 𝔭).asIdeal : ℕ) : ℝ) ^ (-s.re) ≤
        ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hsq : (((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ)) ^ 2 ≤
          ((Ideal.absNorm (Pov K 𝔭).asIdeal : ℕ) : ℝ) := by
        exact_mod_cast sq_le_absNorm_of_inert K hin
      calc ((Ideal.absNorm (Pov K 𝔭).asIdeal : ℕ) : ℝ) ^ (-s.re)
          ≤ ((((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ)) ^ 2) ^ (-s.re) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
        _ = (((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-s.re)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
              ← Real.rpow_mul (by linarith), mul_comm]
        _ ≤ _ := e1
    have hF2 : ‖-(nP K.F 𝔭 s) ^ mD K 𝔭‖ ≤
        ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have := hF.1; rw [hm] at this ⊢; exact this.trans e1
    have hK2 := hK.2.trans e2
    calc ‖Complex.log (1 + -(nP K.K (Pov K 𝔭) s) ^ 1) -
          2 * Complex.log (1 + -(nP K.F 𝔭 s) ^ mD K 𝔭)‖
        ≤ ‖Complex.log (1 + -(nP K.K (Pov K 𝔭) s) ^ 1)‖ +
          2 * ‖Complex.log (1 + -(nP K.F 𝔭 s) ^ mD K 𝔭)‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]; simp
      _ ≤ 9 * ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by linarith
      _ ≤ _ := by linarith

theorem differentiableOn_tTerm (𝔭 : PrimeF K) :
    DifferentiableOn ℂ (tTerm K 𝔭) {s : ℂ | 3 / 4 < s.re} := by
  unfold tTerm
  split_ifs with hsp
  · exact differentiableOn_const _
  · exact (differentiableOn_log_nP K.K (Pov K 𝔭) one_ne_zero).sub
      ((differentiableOn_log_nP K.F 𝔭 (mD_ne_zero K 𝔭)).const_mul _)

/-- `h = 2 log 𝒟₁ - log ζ_K`, holomorphic on `Re s > 3/4`. -/
def hD (s : ℂ) : ℂ := ∑' 𝔭 : PrimeF K, tTerm K 𝔭 s

theorem differentiableOn_hD : DifferentiableOn ℂ (hD K) {s : ℂ | 3 / 4 < s.re} :=
  Complex.differentiableOn_tsum_of_summable_norm (summable_uB K) (differentiableOn_tTerm K)
    (isOpen_re_gt _) (fun 𝔭 _ hs => norm_tTerm_le K 𝔭 hs)

/-- **`2 log 𝒟₁ = log ζ_K + h`** on `Re s > 1`. -/
theorem two_d1Log {s : ℂ} (hs : 1 < s.re) :
    2 * d1Log K s = heckeLog K.K (fun _ => 1) s + hD K s := by
  have hK : Summable (fun 𝔓 : PrimeK K => Complex.log (1 + -(nP K.K 𝔓 s))) := by
    have := (hecke_euler (k := K.K) (υ := fun _ => (1 : ℂ)) (fun _ _ _ _ => by simp) rfl
      (fun _ _ => by simp) hs).1
    simpa using this
  have hF := (D1_eq_exp K hs).1
  have ht : Summable (fun 𝔭 : PrimeF K => tTerm K 𝔭 s) :=
    Summable.of_norm_bounded (summable_uB K) (fun 𝔭 => norm_tTerm_le K 𝔭 (by linarith))
  have h1 := (tsum_primeK K _ hK).2
  rw [tsum_congr (fibre_log K · s), (hF.mul_left 2).tsum_add ht, tsum_mul_left] at h1
  have h2 : heckeLog K.K (fun _ => 1) s =
      -∑' 𝔓 : PrimeK K, Complex.log (1 + -(nP K.K 𝔓 s)) := by
    unfold heckeLog; simp
  rw [h2, h1]
  unfold d1Log hD
  ring

/-! ## The form of `𝒟₁` -/

/-- **`𝒟₁(s) = (s-1)^{-1/2} g₁(s)`**, `g₁` analytic at every point of `Re s ≥ 1`, `g₁(1) ≠ 0`, from
Hecke's theorem for `ζ_K`. -/
theorem d1Form (hZ : HeckeZeta K.K) : D1Form K := by
  obtain ⟨g0, hg0, hzeta, hne⟩ := hZ
  set ρ : ℂ := (dedekindZeta_residue K.K : ℂ) with hρ
  have hρ0 : ρ ≠ 0 := by rw [hρ]; exact_mod_cast dedekindZeta_residue_ne_zero K.K
  have hha : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ (hD K) s := fun s hs =>
    (differentiableOn_hD K).analyticAt ((isOpen_re_gt _).mem_nhds (by show 3 / 4 < s.re; linarith))
  set Φ : ℂ → ℂ := fun s => (ρ + (s - 1) * g0 s) * Complex.exp (hD K s) with hΦ
  set Λ : ℂ → ℂ := fun s => Complex.log (s - 1) + 2 * d1Log K s with hΛ
  have hsub : ∀ s : ℂ, 1 < s.re → s - 1 ≠ 0 := by
    intro s hs h0
    have : s.re = 1 := by rw [sub_eq_zero.1 h0]; simp
    linarith
  obtain ⟨L, hLa, hLΛ⟩ := log_extend Φ Λ
    (fun s hs => (analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul
      (hg0.analyticAt s))).mul (hha s hs).cexp)
    (fun s hs => by
      simp only [hΦ]
      refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
      by_cases h1 : s = 1
      · rw [h1]; simpa using hρ0
      · have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
        have := hne s hs h1
        intro h0
        apply this
        have e : ρ / (s - 1) + g0 s = (ρ + (s - 1) * g0 s) / (s - 1) := by field_simp
        rw [e, h0, zero_div])
    (fun s hs => by
      have hs' : 1 < s.re := hs
      refine DifferentiableWithinAt.add ?_ (((differentiableOn_d1Log K) s hs).const_mul _)
      refine (DifferentiableAt.clog ((differentiableAt_id).sub (differentiableAt_const _)) ?_
        ).differentiableWithinAt
      rw [Complex.mem_slitPlane_iff]; left; simp; linarith)
    (fun s hs => by
      simp only [hΛ, hΦ]
      rw [Complex.exp_add, Complex.exp_log (hsub s hs), two_d1Log K hs, Complex.exp_add,
        ← dedekindZeta_eq_exp hs, hzeta s hs]
      have := hsub s hs
      field_simp)
  refine ⟨fun s => Complex.exp (L s / 2), fun s hs => ((hLa s hs).div_const).cexp,
    Complex.exp_ne_zero _, fun s hs => ?_⟩
  show D1 K s = (s - 1) ^ (-(1 / 2 : ℂ)) * Complex.exp (L s / 2)
  rw [(D1_eq_exp K hs).2, hLΛ s hs, Complex.cpow_def_of_ne_zero (hsub s hs), ← Complex.exp_add]
  congr 1
  simp only [hΛ]
  ring

end
end EQE
end PartIV
end ArithmeticRigidity
