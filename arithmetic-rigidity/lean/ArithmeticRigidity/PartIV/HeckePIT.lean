import ArithmeticRigidity.PartIV.HeckeStatement

/-!
# `HeckeMertensWeak k` from Mertens' theorem and `EQ.HeckePIT k`

Partial summation (`abel_loglog`): `∑_{N𝔓 ≤ y} υ(𝔓) = o(y/log y)` gives
`|∑_{N𝔓 ≤ y} υ(𝔓)/N𝔓| ≤ ε log log y + C_ε`. `heckeMertensWeak_of_PIT`.
ISSUE: `o(y/log y)` alone does not give `O(1)`; see `HeckeMain.lean`.
-/

open NumberField IsDedekindDomain Filter
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace Hecke

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## Partial summation, for sequences -/

/-- `1/((N+1) log N) ≤ 2 (log log (N+1) - log log N)` for `N ≥ 2`. -/
theorem loglog_step {N : ℕ} (hN : 2 ≤ N) :
    1 / (((N : ℝ) + 1) * Real.log N)
      ≤ 2 * (Real.log (Real.log ((N : ℝ) + 1)) - Real.log (Real.log N)) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < Real.log N := Real.log_pos (by linarith)
  have hb : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos (by linarith)
  have hba : Real.log ((N : ℝ) + 1) - Real.log N ≥ 1 / ((N : ℝ) + 1) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have h := Real.one_sub_inv_le_log_of_pos (x := ((N : ℝ) + 1) / N) (by positivity)
    have e : 1 - (((N : ℝ) + 1) / N)⁻¹ = 1 / ((N : ℝ) + 1) := by
      field_simp
      ring
    linarith
  have hb2 : Real.log ((N : ℝ) + 1) ≤ 2 * Real.log N := by
    have : Real.log ((N : ℝ) ^ 2) = 2 * Real.log N := by
      rw [Real.log_pow]; norm_num
    rw [← this]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have h1 : Real.log (Real.log ((N : ℝ) + 1)) - Real.log (Real.log N)
      ≥ 1 - Real.log N / Real.log ((N : ℝ) + 1) := by
    rw [← Real.log_div hb.ne' ha.ne']
    have h := Real.one_sub_inv_le_log_of_pos (x := Real.log ((N : ℝ) + 1) / Real.log N)
      (by positivity)
    rw [inv_div] at h
    linarith
  have h2 : 1 - Real.log N / Real.log ((N : ℝ) + 1)
      ≥ 1 / (((N : ℝ) + 1) * Real.log ((N : ℝ) + 1)) := by
    have e : 1 - Real.log N / Real.log ((N : ℝ) + 1)
        = (Real.log ((N : ℝ) + 1) - Real.log N) / Real.log ((N : ℝ) + 1) := by
      field_simp
    rw [e, ge_iff_le, one_div, mul_inv, ← one_div, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hba hb.le
  have h3 : 1 / (((N : ℝ) + 1) * Real.log N)
      ≤ 2 * (1 / (((N : ℝ) + 1) * Real.log ((N : ℝ) + 1))) := by
    rw [div_le_iff₀ (by positivity)]
    have : 2 * (1 / (((N : ℝ) + 1) * Real.log ((N : ℝ) + 1))) * (((N : ℝ) + 1) * Real.log N)
        = 2 * Real.log N / Real.log ((N : ℝ) + 1) := by
      field_simp
    rw [this, le_div_iff₀ hb]
    linarith
  linarith

/-- **Partial summation**: if `|A(N)| ≤ δ N / log N` for `N ≥ N₀ ≥ 3`, where `A(N) = ∑_{n ≤ N} c_n`,
then `S(N) = ∑_{n ≤ N} c_n / n` satisfies
`|S(N)| ≤ |S(N₀) - A(N₀)/N₀| + 2δ (log log N - log log N₀) + δ`. -/
theorem abel_loglog (c A S : ℕ → ℂ) (hA : ∀ N, A (N + 1) = A N + c (N + 1))
    (hS : ∀ N, S (N + 1) = S N + c (N + 1) / ((N : ℂ) + 1)) {δ : ℝ} (hδ : 0 < δ) {N₀ : ℕ}
    (hN₀ : 3 ≤ N₀) (hb : ∀ N, N₀ ≤ N → ‖A N‖ ≤ δ * N / Real.log N) :
    ∀ N, N₀ ≤ N → ‖S N‖ ≤ ‖S N₀ - A N₀ / N₀‖
      + 2 * δ * (Real.log (Real.log N) - Real.log (Real.log N₀)) + δ := by
  have key : ∀ N, N₀ ≤ N → ‖S N - A N / N‖ ≤ ‖S N₀ - A N₀ / N₀‖
      + 2 * δ * (Real.log (Real.log N) - Real.log (Real.log N₀)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      have hN3 : 3 ≤ N := hN₀.trans hN
      have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have hN1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : N + 1 ≠ 0)
      have e : S (N + 1) - A (N + 1) / ((N + 1 : ℕ) : ℂ)
          = (S N - A N / N) + A N / ((N : ℂ) * ((N : ℂ) + 1)) := by
        rw [hS, hA]
        push_cast
        field_simp
        ring
      have hlog : 0 < Real.log N := Real.log_pos (by linarith)
      have h1 : ‖A N / ((N : ℂ) * ((N : ℂ) + 1))‖ ≤ δ / (((N : ℝ) + 1) * Real.log N) := by
        rw [norm_div, norm_mul, Complex.norm_natCast]
        have : ‖(N : ℂ) + 1‖ = (N : ℝ) + 1 := by
          have : (N : ℂ) + 1 = ((N + 1 : ℕ) : ℂ) := by push_cast; rfl
          rw [this, Complex.norm_natCast]; push_cast; rfl
        rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
        have := hb N hN
        rw [le_div_iff₀ hlog] at this
        nlinarith
      have h2 := loglog_step (by omega : 2 ≤ N)
      have h3 : δ / (((N : ℝ) + 1) * Real.log N)
          ≤ 2 * δ * (Real.log (Real.log ((N : ℝ) + 1)) - Real.log (Real.log N)) := by
        have := mul_le_mul_of_nonneg_left h2 hδ.le
        rw [mul_one_div] at this
        linarith
      rw [e]
      refine (norm_add_le _ _).trans ?_
      push_cast
      linarith
  intro N hN
  have hN3 : 3 ≤ N := hN₀.trans hN
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hlog : 1 ≤ Real.log N := by
    have h3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact Real.exp_one_lt_three
    have := Real.log_le_log (by norm_num) hNr
    linarith
  have h1 : ‖A N / N‖ ≤ δ := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by linarith)]
    refine (hb N hN).trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ δ * N := by positivity
    nlinarith
  have e : S N = (S N - A N / N) + A N / N := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith [key N hN]

/-! ## `nc:eq:PIT` implies the weak form of `HeckeMertens` (ii) -/

variable (k : Type) [Field k] [NumberField k]

/-- The primes of norm `≤ y` not dividing `𝔪`. -/
def Fm (𝔪 : Ideal (𝓞 k)) (y : ℝ) : Finset (HeightOneSpectrum (𝓞 k)) :=
  (primesUpTo k y).filter (fun 𝔓 => ¬ 𝔪 ≤ 𝔓.asIdeal)

variable {k}

theorem mem_Fm {𝔪 : Ideal (𝓞 k)} {y : ℝ} {𝔓 : HeightOneSpectrum (𝓞 k)} :
    𝔓 ∈ Fm k 𝔪 y ↔ (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ y ∧ ¬ 𝔪 ≤ 𝔓.asIdeal := by
  unfold Fm
  rw [Finset.mem_filter, mem_primesUpTo]

theorem Fm_floor (𝔪 : Ideal (𝓞 k)) {y : ℝ} (hy : 0 ≤ y) : Fm k 𝔪 y = Fm k 𝔪 (⌊y⌋₊ : ℝ) := by
  ext 𝔓
  rw [mem_Fm, mem_Fm, Nat.cast_le, Nat.le_floor_iff hy]

theorem sum_Fm_succ (𝔪 : Ideal (𝓞 k)) (N : ℕ) (g : HeightOneSpectrum (𝓞 k) → ℂ) :
    ∑ 𝔓 ∈ Fm k 𝔪 ((N + 1 : ℕ) : ℝ), g 𝔓 = ∑ 𝔓 ∈ Fm k 𝔪 (N : ℝ), g 𝔓
      + ∑ 𝔓 ∈ (Fm k 𝔪 ((N + 1 : ℕ) : ℝ)).filter (fun 𝔓 => Ideal.absNorm 𝔓.asIdeal = N + 1),
          g 𝔓 := by
  classical
  have hd : Disjoint (Fm k 𝔪 (N : ℝ))
      ((Fm k 𝔪 ((N + 1 : ℕ) : ℝ)).filter (fun 𝔓 => Ideal.absNorm 𝔓.asIdeal = N + 1)) := by
    rw [Finset.disjoint_left]
    intro 𝔓 h1 h2
    rw [mem_Fm, Nat.cast_le] at h1
    rw [Finset.mem_filter] at h2
    omega
  have e : Fm k 𝔪 ((N + 1 : ℕ) : ℝ) = Fm k 𝔪 (N : ℝ) ∪
      (Fm k 𝔪 ((N + 1 : ℕ) : ℝ)).filter (fun 𝔓 => Ideal.absNorm 𝔓.asIdeal = N + 1) := by
    ext 𝔓
    rw [Finset.mem_union, Finset.mem_filter, mem_Fm, mem_Fm, Nat.cast_le, Nat.cast_le]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : Ideal.absNorm 𝔓.asIdeal = N + 1
      · exact Or.inr ⟨⟨h1, h2⟩, h⟩
      · exact Or.inl ⟨by omega, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h, -⟩)
      · exact ⟨by omega, h2⟩
      · exact h
  rw [← Finset.sum_union hd, ← e]

theorem finsum_eq_sum_Fm (𝔪 : Ideal (𝓞 k)) (υ : Ideal (𝓞 k) → ℂ) (y : ℝ) :
    ∑ᶠ 𝔓 ∈ {𝔓 : HeightOneSpectrum (𝓞 k) | (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ y ∧
        ¬ 𝔪 ≤ 𝔓.asIdeal}, υ 𝔓.asIdeal = ∑ 𝔓 ∈ Fm k 𝔪 y, υ 𝔓.asIdeal := by
  have : {𝔓 : HeightOneSpectrum (𝓞 k) | (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ y ∧
      ¬ 𝔪 ≤ 𝔓.asIdeal} = ((Fm k 𝔪 y : Finset _) : Set (HeightOneSpectrum (𝓞 k))) := by
    ext 𝔓
    rw [Finset.mem_coe, mem_Fm]
    rfl
  rw [this, finsum_mem_coe_finset]

variable (k)

/-- **The weak form of `HeckeMertens` from Mertens' theorem for `k` and `nc:eq:PIT`**
(`EQ.HeckePIT`), by partial summation. -/
theorem heckeMertensWeak_of_PIT
    (hM : ∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
      |∑ 𝔓 ∈ primesUpTo k y, 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) - Real.log (Real.log y)| ≤ C)
    (hP : EQ.HeckePIT k) : HeckeMertensWeak k := by
  refine ⟨hM, fun 𝔪 υ h𝔪 hG hN ε hε => ?_⟩
  have hT := hP.2 𝔪 υ h𝔪 hG hN
  simp_rw [finsum_eq_sum_Fm] at hT
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨Y, hY⟩ := Metric.tendsto_atTop.1 hT δ hδ0
  set N₀ := max ⌈Y⌉₊ 3 with hN₀
  have hN₀3 : 3 ≤ N₀ := le_max_right _ _
  set A : ℕ → ℂ := fun N => ∑ 𝔓 ∈ Fm k 𝔪 (N : ℝ), υ 𝔓.asIdeal with hA
  set S : ℕ → ℂ := fun N =>
    ∑ 𝔓 ∈ Fm k 𝔪 (N : ℝ), υ 𝔓.asIdeal / ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℂ) with hS
  set c : ℕ → ℂ := fun n =>
    ∑ 𝔓 ∈ (Fm k 𝔪 (n : ℝ)).filter (fun 𝔓 => Ideal.absNorm 𝔓.asIdeal = n), υ 𝔓.asIdeal with hc
  have hA1 : ∀ N, A (N + 1) = A N + c (N + 1) := fun N => sum_Fm_succ 𝔪 N _
  have hS1 : ∀ N, S (N + 1) = S N + c (N + 1) / ((N : ℂ) + 1) := by
    intro N
    rw [hS]; simp only
    rw [sum_Fm_succ 𝔪 N, hc]; simp only
    rw [Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun 𝔓 h𝔓 => ?_
    rw [(Finset.mem_filter.1 h𝔓).2]
    push_cast
    rfl
  have hb : ∀ N, N₀ ≤ N → ‖A N‖ ≤ δ * N / Real.log N := by
    intro N hN
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN₀3.trans hN
    have hNY : Y ≤ N := by
      have h1 : ⌈Y⌉₊ ≤ N := (le_max_left _ _).trans hN
      exact (Nat.le_ceil Y).trans (by exact_mod_cast h1)
    have hlog : 0 < Real.log N := Real.log_pos (by linarith)
    have h := hY N hNY
    rw [dist_zero_right, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (by linarith), div_lt_iff₀ (by linarith)]
      at h
    rw [le_div_iff₀ hlog]
    exact h.le
  have hmain := abel_loglog c A S hA1 hS1 hδ0 hN₀3 hb
  set R₀ := ‖S N₀ - A N₀ / N₀‖ with hR₀
  set D₀ := ∑ n ∈ Finset.range N₀, ‖S n‖ with hD₀
  have hD₀0 : 0 ≤ D₀ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨R₀ + δ + D₀, fun y hy => ?_⟩
  have hL0 := zero_le_loglog hy
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have hsum : ∑ 𝔓 ∈ (primesUpTo k y).filter (fun 𝔓 => ¬ 𝔪 ≤ 𝔓.asIdeal),
      υ 𝔓.asIdeal / ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℂ) = S ⌊y⌋₊ := by
    rw [hS]; simp only
    rw [← Fm_floor 𝔪 hy0]
    rfl
  rw [hsum]
  have hεL : 0 ≤ ε * Real.log (Real.log y) := mul_nonneg hε.le hL0
  have hR0 : 0 ≤ R₀ := norm_nonneg _
  rcases lt_or_ge ⌊y⌋₊ N₀ with hlt | hge
  · have : ‖S ⌊y⌋₊‖ ≤ D₀ :=
      Finset.single_le_sum (f := fun n => ‖S n‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.2 hlt)
    linarith
  · have h1 := hmain ⌊y⌋₊ hge
    have hN3 : 3 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
    have hN3r : (3 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hN3
    have h2 : Real.log (Real.log (⌊y⌋₊ : ℝ)) ≤ Real.log (Real.log y) := by
      have hlogpos : 0 < Real.log (⌊y⌋₊ : ℝ) := Real.log_pos (by linarith)
      exact Real.log_le_log hlogpos (Real.log_le_log (by linarith) (Nat.floor_le hy0))
    have h3 : 0 ≤ Real.log (Real.log (N₀ : ℝ)) :=
      zero_le_loglog (by exact_mod_cast hN₀3)
    have h4 : 2 * δ * (Real.log (Real.log (⌊y⌋₊ : ℝ)) - Real.log (Real.log (N₀ : ℝ)))
        ≤ ε * Real.log (Real.log y) := by
      have e : 2 * δ = ε := by rw [hδ]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith

end

end Hecke
end PartIV
end ArithmeticRigidity
