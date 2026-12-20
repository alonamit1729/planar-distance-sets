/-
# Part IV, Section `nc:sec:EQ`: Euler products of Hecke series, logarithms of Euler products

See the header of `EQEFinal.lean`. Here, for a number field `k`:

* `nP 𝔭 s = N𝔭^{-s}` and its elementary bounds;
* `norm_log_one_add_le`, `differentiableOn_tsum_log`: `∑_i log(1 + w_i(s))` is holomorphic on an
  open set where `|w_i| ≤ u_i`, `∑ u_i < ∞`, `|w_i| ≤ 3/4`;
* **`hecke_euler`**: for a multiplicative `υ` on the nonzero ideals with `|υ| ≤ 1`, and
  `Re s > 1`, `∑_{I ≠ 0} υ(I) N(I)^{-s} = exp(-∑_𝔭 log(1 - υ(𝔭) N𝔭^{-s}))`; in particular the
  series has no zero in `Re s > 1` (`hecke_ne_zero`);
* `dedekindZeta_eq_exp`: the case `υ = 1`, for Mathlib's `dedekindZeta`;
* `heckeLog`, `differentiableOn_heckeLog`: the logarithm `-∑_𝔭 log(1 - υ(𝔭) N𝔭^{-s})` is
  holomorphic on `Re s > 1`.
-/
import ArithmeticRigidity.PartIV.EQEEuler
import ArithmeticRigidity.PartIV.EQELog

open Filter Topology NumberField IsDedekindDomain
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace EQE

noncomputable section

/-! ## Logarithms -/

theorem norm_log_one_add_le {w : ℂ} (h : ‖w‖ ≤ 3 / 4) : ‖Complex.log (1 + w)‖ ≤ 3 * ‖w‖ := by
  have h1 := Complex.norm_log_one_add_sub_self_le (z := w) (by linarith)
  have h3 : (1 - ‖w‖)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h4 : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 ≤ 2 * ‖w‖ := by
    have h0 := norm_nonneg w
    have : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ ≤ ‖w‖ ^ 2 * 4 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  calc ‖Complex.log (1 + w)‖ = ‖(Complex.log (1 + w) - w) + w‖ := by ring_nf
    _ ≤ ‖Complex.log (1 + w) - w‖ + ‖w‖ := norm_add_le _ _
    _ ≤ 2 * ‖w‖ + ‖w‖ := by linarith
    _ = 3 * ‖w‖ := by ring

theorem differentiableOn_tsum_log {ι : Type*} (w : ι → ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (u : ι → ℝ) (hu : Summable u) (hw : ∀ i, DifferentiableOn ℂ (w i) U)
    (hb : ∀ i s, s ∈ U → ‖w i s‖ ≤ u i) (hb' : ∀ i s, s ∈ U → ‖w i s‖ ≤ 3 / 4) :
    DifferentiableOn ℂ (fun s => ∑' i, Complex.log (1 + w i s)) U := by
  refine Complex.differentiableOn_tsum_of_summable_norm (hu.mul_left 3) (fun i s hs => ?_) hU
    (fun i s hs => (norm_log_one_add_le (hb' i s hs)).trans
      (mul_le_mul_of_nonneg_left (hb i s hs) (by norm_num)))
  have hmem : 1 + w i s ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one (lt_of_le_of_lt (hb' i s hs) (by norm_num))
  exact (((differentiableAt_const _).add ((hw i s hs).differentiableAt (hU.mem_nhds hs))).clog
    hmem).differentiableWithinAt

theorem isOpen_re_gt (x : ℝ) : IsOpen {s : ℂ | x < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- Holomorphic on every `Re s > x`, `x > x₀`, hence on `Re s > x₀`. -/
theorem differentiableOn_re_gt {f : ℂ → ℂ} {x₀ : ℝ}
    (h : ∀ x : ℝ, x₀ < x → DifferentiableOn ℂ f {s : ℂ | x < s.re}) :
    DifferentiableOn ℂ f {s : ℂ | x₀ < s.re} := by
  intro s hs
  have hs' : x₀ < s.re := hs
  have h1 : s ∈ {s : ℂ | (x₀ + s.re) / 2 < s.re} := by
    show (x₀ + s.re) / 2 < s.re
    linarith
  exact ((h _ (by linarith) s h1).differentiableAt
    ((isOpen_re_gt _).mem_nhds h1)).differentiableWithinAt

/-! ## Primes of a number field -/

section Field

variable (k : Type) [Field k] [NumberField k]

/-- `N𝔭^{-s}`. -/
def nP (𝔭 : HeightOneSpectrum (𝓞 k)) (s : ℂ) : ℂ := ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℂ) ^ (-s)

theorem two_le_absNorm (𝔭 : HeightOneSpectrum (𝓞 k)) : 2 ≤ Ideal.absNorm 𝔭.asIdeal := by
  have h0 : Ideal.absNorm 𝔭.asIdeal ≠ 0 := fun h => 𝔭.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm 𝔭.asIdeal ≠ 1 := fun h =>
    𝔭.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem norm_nP (𝔭 : HeightOneSpectrum (𝓞 k)) (s : ℂ) :
    ‖nP k 𝔭 s‖ = ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-s.re) := by
  unfold nP
  rw [Complex.norm_natCast_cpow_of_pos (by have := two_le_absNorm k 𝔭; omega)]
  simp

theorem differentiable_nP (𝔭 : HeightOneSpectrum (𝓞 k)) : Differentiable ℂ (nP k 𝔭) := by
  have hN : ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℂ) ≠ 0 := by
    have := two_le_absNorm k 𝔭
    exact_mod_cast (by omega : Ideal.absNorm 𝔭.asIdeal ≠ 0)
  intro s
  unfold nP
  exact (differentiableAt_id.neg).const_cpow (Or.inl hN)

/-- `∑_𝔭 N𝔭^{-x} < ∞` for `x > 1`. -/
theorem summable_prime_rpow {x : ℝ} (hx : 1 < x) :
    Summable (fun 𝔭 : HeightOneSpectrum (𝓞 k) => ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-x)) :=
  (EQI.summable_absNorm_rpow k hx).comp_injective
    (i := fun 𝔭 : HeightOneSpectrum (𝓞 k) => 𝔭.asIdeal) (fun _ _ h => HeightOneSpectrum.ext h)

theorem rpow_mono_exp (𝔭 : HeightOneSpectrum (𝓞 k)) {x y : ℝ} (h : x ≤ y) :
    ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-y) ≤ ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-x) := by
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℕ) := by exact_mod_cast two_le_absNorm k 𝔭
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

theorem rpow_le_three_quarters (𝔭 : HeightOneSpectrum (𝓞 k)) {σ : ℝ} (hσ : 3 / 4 ≤ σ) :
    ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-σ) ≤ 3 / 4 := by
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℕ) := by exact_mod_cast two_le_absNorm k 𝔭
  have h1 : ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by linarith)
      _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine h1.trans ?_
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_le_comm₀ (by positivity) (by norm_num)]
  exact Real.le_sqrt_of_sq_le (by norm_num)

/-- A nonzero proper ideal is divisible by a prime. -/
theorem exists_prime_dvd {I : Ideal (𝓞 k)} (h0 : I ≠ ⊥) (h1 : I ≠ ⊤) :
    ∃ 𝔭 : HeightOneSpectrum (𝓞 k), 𝔭.asIdeal ∣ I := by
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I h1
  refine ⟨⟨M, hM.isPrime, fun h => h0 (le_bot_iff.1 (h ▸ hIM))⟩, Ideal.dvd_iff_le.2 hIM⟩

/-- The term of a Hecke series. -/
def heckeTerm (υ : Ideal (𝓞 k) → ℂ) (s : ℂ) (I : Ideal (𝓞 k)) : ℂ :=
  if I ≠ ⊥ then υ I * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) else 0

variable {k}

theorem norm_heckeTerm_le {υ : Ideal (𝓞 k) → ℂ} (hle : ∀ I, I ≠ ⊥ → ‖υ I‖ ≤ 1) (s : ℂ)
    (I : Ideal (𝓞 k)) : ‖heckeTerm k υ s I‖ ≤ ((Ideal.absNorm I : ℕ) : ℝ) ^ (-s.re) := by
  unfold heckeTerm
  split_ifs with h
  · have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero fun h0 =>
      h (Ideal.absNorm_eq_zero_iff.1 h0)
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hle I h)
  · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem summable_heckeTerm {υ : Ideal (𝓞 k) → ℂ} (hle : ∀ I, I ≠ ⊥ → ‖υ I‖ ≤ 1) {s : ℂ}
    (hs : 1 < s.re) : Summable (fun I => ‖heckeTerm k υ s I‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_heckeTerm_le hle s)
    (EQI.summable_absNorm_rpow k hs)

/-- **Euler product of a Hecke series**, exponential form, `Re s > 1`. -/
theorem hecke_euler {υ : Ideal (𝓞 k) → ℂ}
    (hmul : ∀ I J : Ideal (𝓞 k), I ≠ ⊥ → J ≠ ⊥ → υ (I * J) = υ I * υ J) (h1 : υ ⊤ = 1)
    (hle : ∀ I, I ≠ ⊥ → ‖υ I‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun 𝔭 : HeightOneSpectrum (𝓞 k) =>
      Complex.log (1 + -(υ 𝔭.asIdeal * nP k 𝔭 s))) ∧
    ∑' I, heckeTerm k υ s I = Complex.exp (-∑' 𝔭 : HeightOneSpectrum (𝓞 k),
      Complex.log (1 + -(υ 𝔭.asIdeal * nP k 𝔭 s))) := by
  have hna : ∀ 𝔭 : HeightOneSpectrum (𝓞 k), ‖υ 𝔭.asIdeal * nP k 𝔭 s‖ ≤
      ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-s.re) := fun 𝔭 => by
    rw [norm_mul, norm_nP]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hle _ 𝔭.ne_bot)
  refine ideal_euler_exp (heckeTerm k υ s) (summable_heckeTerm hle hs) (fun _ => 1)
    (fun _ => one_ne_zero) (fun 𝔭 => υ 𝔭.asIdeal * nP k 𝔭 s) (fun 𝔭 I => ?_) ?_
    (fun I hI hF => ?_) ?_ (fun 𝔭 => ?_)
  · rw [pow_one]
    unfold heckeTerm
    by_cases hI : I = ⊥
    · subst hI; simp
    · rw [if_pos hI, if_pos (show 𝔭.asIdeal * I ≠ ⊥ from mul_ne_zero 𝔭.ne_bot hI), hmul _ _ 𝔭.ne_bot hI, map_mul,
        Nat.cast_mul, Complex.natCast_mul_cpow]
      unfold nP; ring
  · unfold heckeTerm
    rw [if_pos (by simp), h1, Ideal.absNorm_top]; simp
  · have h0 : I ≠ ⊥ := by
      intro h0; apply hF; unfold heckeTerm; rw [if_neg (not_not.2 h0)]
    obtain ⟨𝔭, h𝔭⟩ := exists_prime_dvd k h0 hI
    exact ⟨𝔭, by rwa [pow_one]⟩
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hna (summable_prime_rpow k hs)
  · exact lt_of_le_of_lt ((hna 𝔭).trans (rpow_le_three_quarters k 𝔭 (by linarith))) (by norm_num)

theorem hecke_ne_zero {υ : Ideal (𝓞 k) → ℂ}
    (hmul : ∀ I J : Ideal (𝓞 k), I ≠ ⊥ → J ≠ ⊥ → υ (I * J) = υ I * υ J) (h1 : υ ⊤ = 1)
    (hle : ∀ I, I ≠ ⊥ → ‖υ I‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) : ∑' I, heckeTerm k υ s I ≠ 0 := by
  rw [(hecke_euler hmul h1 hle hs).2]; exact Complex.exp_ne_zero _

variable (k) in
/-- `log L(s, υ) = -∑_𝔭 log(1 - υ(𝔭) N𝔭^{-s})`. -/
def heckeLog (υ : Ideal (𝓞 k) → ℂ) (s : ℂ) : ℂ :=
  -∑' 𝔭 : HeightOneSpectrum (𝓞 k), Complex.log (1 + -(υ 𝔭.asIdeal * nP k 𝔭 s))

theorem differentiableOn_heckeLog {υ : Ideal (𝓞 k) → ℂ} (hle : ∀ I, I ≠ ⊥ → ‖υ I‖ ≤ 1) :
    DifferentiableOn ℂ (heckeLog k υ) {s : ℂ | 1 < s.re} := by
  refine differentiableOn_re_gt fun x hx => ?_
  unfold heckeLog
  refine (differentiableOn_tsum_log
    (fun (𝔭 : HeightOneSpectrum (𝓞 k)) s => -(υ 𝔭.asIdeal * nP k 𝔭 s)) (isOpen_re_gt x)
    (fun 𝔭 => ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-x)) (summable_prime_rpow k hx)
    (fun 𝔭 => (((differentiable_nP k 𝔭).const_mul _).neg).differentiableOn) ?_ ?_).neg
  all_goals
    intro 𝔭 s hs
    have hs' : x < s.re := hs
    have h1 : ‖-(υ 𝔭.asIdeal * nP k 𝔭 s)‖ ≤ ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-x) := by
      rw [norm_neg, norm_mul, norm_nP]
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (hle _ 𝔭.ne_bot)).trans (rpow_mono_exp k 𝔭 hs'.le)
    first
      | exact h1
      | exact h1.trans (rpow_le_three_quarters k 𝔭 (by linarith))

/-- A Dirichlet series over the nonzero ideals as an `LSeries`. -/
theorem tsum_heckeTerm_one {s : ℂ} (hs : 1 < s.re) :
    ∑' I, heckeTerm k (fun _ => 1) s I = dedekindZeta k s := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs; linarith
  have e : ∀ I : Ideal (𝓞 k), heckeTerm k (fun _ => 1) s I =
      (1 : ℂ) * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) := by
    intro I
    unfold heckeTerm
    split_ifs with h
    · rfl
    · rw [not_not.1 h]; simp [Complex.zero_cpow (neg_ne_zero.2 hs0)]
  have hsum : Summable (fun I : Ideal (𝓞 k) => (1 : ℂ) * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s)) := by
    have := (summable_heckeTerm (k := k) (υ := fun _ => 1) (fun _ _ => by simp) hs).of_norm
    exact this.congr e
  rw [tsum_congr e, ← EQI.LSeries_eq_tsum_ideals k (fun _ => (1 : ℂ)) hs0 hsum]
  unfold dedekindZeta
  congr 1
  funext n
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun I => (EQI.mem_idEq k).symm) |>.symm

/-- **`ζ_k(s) = exp(-∑_𝔭 log(1 - N𝔭^{-s}))`** for `Re s > 1`; in particular `ζ_k(s) ≠ 0`. -/
theorem dedekindZeta_eq_exp {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta k s = Complex.exp (heckeLog k (fun _ => 1) s) := by
  rw [← tsum_heckeTerm_one hs]
  exact (hecke_euler (υ := fun _ : Ideal (𝓞 k) => (1 : ℂ)) (fun _ _ _ _ => by simp) rfl
    (fun _ _ => by simp) hs).2

end Field

end
end EQE
end PartIV
end ArithmeticRigidity
