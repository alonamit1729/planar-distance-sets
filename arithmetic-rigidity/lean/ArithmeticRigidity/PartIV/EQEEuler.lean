/-
# Part IV, Section `nc:sec:EQ`: Euler products over the ideals of a number field (package `EQE`)

See the header of `EQEFinal.lean`. Here, for a number field `k`:

* `euler_abstract`: the sieve identity behind every Euler product. For an absolutely summable
  `F : M → ℂ` and injective maps `σ_i : M → M` with `F(σ_i n) = a_i F(n)`,
  `(∑ F) ∏_{i ∈ s} (1 - a_i) = ∑_{n ∉ ⋃_{i ∈ s} range σ_i} F(n) → F(o) = 1`.
* `ideal_euler`: for `F` on the ideals of `𝓞 k` with `F(𝔭^{m_𝔭} I) = a_𝔭 F(I)`, `F(1) = 1`, and
  every `I ≠ 1` in the support divisible by some `𝔭^{m_𝔭}`:
  `(∑_I F(I)) ∏_{𝔭 ∈ s} (1 - a_𝔭) → 1`. (Unique factorisation enters only through: `𝔭^m ∣ 𝔮^n I`
  iff `𝔭^m ∣ I` for `𝔭 ≠ 𝔮`.) Covers completely multiplicative `F` (`m = 1`) and the indicator
  of the set `S` (`m = 2` at inert primes).
* `ideal_euler_ne_zero`, `ideal_euler_exp`: `∑ F ≠ 0`, and `∑ F = exp(-∑_𝔭 log(1 - a_𝔭))` if
  `∑ |a_𝔭| < ∞`, `|a_𝔭| < 1`.
-/
import ArithmeticRigidity.PartIV.EQIEuler

open Filter Topology NumberField IsDedekindDomain
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace EQE

noncomputable section


theorem euler_abstract_step {M ι : Type*} (F : M → ℂ) (hF : Summable (fun n => ‖F n‖))
    (σ : ι → M → M) (hσ : ∀ i, Function.Injective (σ i)) (a : ι → ℂ)
    (hFa : ∀ i n, F (σ i n) = a i * F n)
    (hcomm : ∀ i j, i ≠ j → ∀ n, σ j n ∈ Set.range (σ i) ↔ n ∈ Set.range (σ i))
    (s : Finset ι) :
    (∑' n, F n) * ∏ i ∈ s, (1 - a i) =
      ∑' n, Set.indicator {n | ∀ i ∈ s, n ∉ Set.range (σ i)} F n := by
  have hFs : Summable F := hF.of_norm
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, mul_comm (1 - a j), ← mul_assoc, ih]
    set A : Set M := {n | ∀ i ∈ s, n ∉ Set.range (σ i)} with hA
    have hAσ : ∀ m, σ j m ∈ A ↔ m ∈ A := by
      intro m
      simp only [hA, Set.mem_ofPred_eq]
      refine forall₂_congr fun i hi => ?_
      rw [hcomm i j (fun h => hj (h ▸ hi)) m]
    have e1 : {n | ∀ i ∈ insert j s, n ∉ Set.range (σ i)} = A \ (A ∩ Set.range (σ j)) := by
      ext n
      simp only [Finset.mem_insert, forall_eq_or_imp, Set.mem_ofPred_eq, Set.mem_sdiff,
        Set.mem_inter_iff, hA]
      tauto
    have h2 : ∑' n, Set.indicator (A ∩ Set.range (σ j)) F n = a j * ∑' n, Set.indicator A F n := by
      rw [← tsum_mul_left]
      have hsupp : Function.support (Set.indicator (A ∩ Set.range (σ j)) F) ⊆ Set.range (σ j) :=
        fun n hn => (Set.indicator_apply_ne_zero.1 hn).1.2
      rw [← (hσ j).tsum_eq hsupp]
      refine tsum_congr fun m => ?_
      by_cases hm : m ∈ A
      · rw [Set.indicator_of_mem (show σ j m ∈ A ∩ Set.range (σ j) from
          ⟨(hAσ m).2 hm, Set.mem_range_self m⟩), Set.indicator_of_mem hm, hFa]
      · rw [Set.indicator_of_notMem (fun h : σ j m ∈ A ∩ Set.range (σ j) => hm ((hAσ m).1 h.1)), Set.indicator_of_notMem hm,
          mul_zero]
    have e2 : ∀ n, Set.indicator (A \ (A ∩ Set.range (σ j))) F n =
        Set.indicator A F n - Set.indicator (A ∩ Set.range (σ j)) F n := by
      intro n
      by_cases h1 : n ∈ A <;> by_cases h2 : n ∈ Set.range (σ j) <;>
        simp [h1, h2]
    rw [e1, tsum_congr e2]
    rw [Summable.tsum_sub (hFs.indicator _) (hFs.indicator _), h2]
    ring

theorem euler_abstract {M ι : Type*} (F : M → ℂ) (hF : Summable (fun n => ‖F n‖))
    (σ : ι → M → M) (hσ : ∀ i, Function.Injective (σ i)) (a : ι → ℂ)
    (hFa : ∀ i n, F (σ i n) = a i * F n)
    (hcomm : ∀ i j, i ≠ j → ∀ n, σ j n ∈ Set.range (σ i) ↔ n ∈ Set.range (σ i))
    (o : M) (ho : F o = 1) (ho' : ∀ i, o ∉ Set.range (σ i))
    (hdiv : ∀ n, n ≠ o → F n ≠ 0 → ∃ i, n ∈ Set.range (σ i)) :
    Tendsto (fun s : Finset ι => (∑' n, F n) * ∏ i ∈ s, (1 - a i)) atTop (𝓝 1) := by
  have h1 : (fun s : Finset ι => (∑' n, F n) * ∏ i ∈ s, (1 - a i)) = fun s : Finset ι =>
      ∑' n, Set.indicator {n | ∀ i ∈ s, n ∉ Set.range (σ i)} F n :=
    funext fun s => euler_abstract_step F hF σ hσ a hFa hcomm s
  rw [h1]
  have h2 : (1 : ℂ) = ∑' n, (if n = o then (1 : ℂ) else 0) := by rw [tsum_ite_eq]
  rw [h2]
  refine tendsto_tsum_of_dominated_convergence hF (fun n => ?_)
    (Eventually.of_forall fun s n => ?_)
  · by_cases hn : n = o
    · subst hn
      refine tendsto_const_nhds.congr fun s => ?_
      rw [if_pos rfl, Set.indicator_of_mem (fun i _ => ho' i), ho]
    · rw [if_neg hn]
      by_cases hFn : F n = 0
      · refine tendsto_const_nhds.congr fun s => ?_
        simp [Set.indicator_apply, hFn]
      · obtain ⟨i, hi⟩ := hdiv n hn hFn
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
        rw [Set.indicator_of_notMem]
        exact fun h => h i (hs (Finset.mem_singleton_self i)) hi
  · by_cases h : n ∈ {n | ∀ i ∈ s, n ∉ Set.range (σ i)}
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _

section Ideals

variable {k : Type} [Field k] [NumberField k]

theorem pow_dvd_mul_iff {𝔭 𝔮 : HeightOneSpectrum (𝓞 k)} (h : 𝔭 ≠ 𝔮) (m n : ℕ)
    (I : Ideal (𝓞 k)) : 𝔭.asIdeal ^ m ∣ 𝔮.asIdeal ^ n * I ↔ 𝔭.asIdeal ^ m ∣ I := by
  have hc : IsCoprime 𝔭.asIdeal 𝔮.asIdeal := by
    have := 𝔭.isMaximal; have := 𝔮.isMaximal
    exact Ideal.isCoprime_of_isMaximal (fun h' => h (HeightOneSpectrum.ext h'))
  exact ⟨fun h1 => (hc.pow (m := m) (n := n)).dvd_of_dvd_mul_left h1, fun h1 => h1.mul_left _⟩

/-- **Euler product over the ideals of a number field**, in sieve form. -/
theorem ideal_euler (F : Ideal (𝓞 k) → ℂ) (hF : Summable (fun I => ‖F I‖))
    (m : HeightOneSpectrum (𝓞 k) → ℕ) (hm : ∀ 𝔭, m 𝔭 ≠ 0) (a : HeightOneSpectrum (𝓞 k) → ℂ)
    (hFa : ∀ 𝔭 I, F (𝔭.asIdeal ^ m 𝔭 * I) = a 𝔭 * F I) (h1 : F ⊤ = 1)
    (hdiv : ∀ I, I ≠ ⊤ → F I ≠ 0 → ∃ 𝔭 : HeightOneSpectrum (𝓞 k), 𝔭.asIdeal ^ m 𝔭 ∣ I) :
    Tendsto (fun s : Finset (HeightOneSpectrum (𝓞 k)) => (∑' I, F I) * ∏ 𝔭 ∈ s, (1 - a 𝔭)) atTop
      (𝓝 1) := by
  have hr : ∀ (𝔭 : HeightOneSpectrum (𝓞 k)) (I : Ideal (𝓞 k)),
      I ∈ Set.range (fun J : Ideal (𝓞 k) => 𝔭.asIdeal ^ m 𝔭 * J) ↔ 𝔭.asIdeal ^ m 𝔭 ∣ I := by
    intro 𝔭 I
    constructor
    · rintro ⟨J, rfl⟩; exact dvd_mul_right _ _
    · rintro ⟨J, rfl⟩; exact ⟨J, rfl⟩
  refine euler_abstract F hF (fun 𝔭 J => 𝔭.asIdeal ^ m 𝔭 * J)
    (fun 𝔭 => mul_right_injective₀ (pow_ne_zero _ 𝔭.ne_bot)) a hFa (fun 𝔭 𝔮 h I => ?_) ⊤ h1
    (fun 𝔭 => ?_) (fun I hI hFI => ?_)
  · rw [hr, hr]; exact pow_dvd_mul_iff h _ _ I
  · rw [hr]
    intro h
    have h2 : 𝔭.asIdeal ^ m 𝔭 = ⊤ := by
      rw [← Ideal.one_eq_top] at h
      exact Ideal.isUnit_iff.1 (isUnit_of_dvd_one h)
    rcases Ideal.pow_eq_top_iff.1 h2 with h3 | h3
    · exact 𝔭.isPrime.ne_top h3
    · exact hm 𝔭 h3
  · obtain ⟨𝔭, h𝔭⟩ := hdiv I hI hFI
    exact ⟨𝔭, (hr 𝔭 I).2 h𝔭⟩

theorem ideal_euler_ne_zero (F : Ideal (𝓞 k) → ℂ) (hF : Summable (fun I => ‖F I‖))
    (m : HeightOneSpectrum (𝓞 k) → ℕ) (hm : ∀ 𝔭, m 𝔭 ≠ 0) (a : HeightOneSpectrum (𝓞 k) → ℂ)
    (hFa : ∀ 𝔭 I, F (𝔭.asIdeal ^ m 𝔭 * I) = a 𝔭 * F I) (h1 : F ⊤ = 1)
    (hdiv : ∀ I, I ≠ ⊤ → F I ≠ 0 → ∃ 𝔭 : HeightOneSpectrum (𝓞 k), 𝔭.asIdeal ^ m 𝔭 ∣ I) :
    ∑' I, F I ≠ 0 := by
  intro h0
  have h := ideal_euler F hF m hm a hFa h1 hdiv
  simp only [h0, zero_mul] at h
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

/-- **Euler product, exponential form**: `∑_I F(I) = exp(-∑_𝔭 log(1 - a_𝔭))`. -/
theorem ideal_euler_exp (F : Ideal (𝓞 k) → ℂ) (hF : Summable (fun I => ‖F I‖))
    (m : HeightOneSpectrum (𝓞 k) → ℕ) (hm : ∀ 𝔭, m 𝔭 ≠ 0) (a : HeightOneSpectrum (𝓞 k) → ℂ)
    (hFa : ∀ 𝔭 I, F (𝔭.asIdeal ^ m 𝔭 * I) = a 𝔭 * F I) (h1 : F ⊤ = 1)
    (hdiv : ∀ I, I ≠ ⊤ → F I ≠ 0 → ∃ 𝔭 : HeightOneSpectrum (𝓞 k), 𝔭.asIdeal ^ m 𝔭 ∣ I)
    (ha : Summable (fun 𝔭 => ‖a 𝔭‖)) (ha1 : ∀ 𝔭, ‖a 𝔭‖ < 1) :
    Summable (fun 𝔭 => Complex.log (1 + -a 𝔭)) ∧
    ∑' I, F I = Complex.exp (-∑' 𝔭, Complex.log (1 + -a 𝔭)) := by
  have hlog : Summable (fun 𝔭 => Complex.log (1 + -a 𝔭)) :=
    Complex.summable_log_one_add_of_summable (ha.of_norm.neg)
  have hne : ∀ 𝔭, 1 + -a 𝔭 ≠ 0 := fun 𝔭 => Complex.slitPlane_ne_zero
    (Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; exact ha1 𝔭))
  have hprod : HasProd (fun 𝔭 => 1 + -a 𝔭) (Complex.exp (∑' 𝔭, Complex.log (1 + -a 𝔭))) :=
    Complex.hasProd_of_hasSum_log hne hlog.hasSum
  have h := ideal_euler F hF m hm a hFa h1 hdiv
  have h2 : Tendsto (fun s : Finset (HeightOneSpectrum (𝓞 k)) => (∑' I, F I) * ∏ 𝔭 ∈ s, (1 - a 𝔭))
      atTop (𝓝 ((∑' I, F I) * Complex.exp (∑' 𝔭, Complex.log (1 + -a 𝔭)))) := by
    have : Tendsto (fun s : Finset (HeightOneSpectrum (𝓞 k)) => ∏ 𝔭 ∈ s, (1 + -a 𝔭)) atTop
        (𝓝 (Complex.exp (∑' 𝔭, Complex.log (1 + -a 𝔭)))) := hprod
    simpa only [sub_eq_add_neg] using this.const_mul (∑' I, F I)
  have h3 := tendsto_nhds_unique h h2
  refine ⟨hlog, ?_⟩
  rw [Complex.exp_neg]
  exact eq_inv_of_mul_eq_one_left h3.symm

end Ideals

end
end EQE
end PartIV
end ArithmeticRigidity
