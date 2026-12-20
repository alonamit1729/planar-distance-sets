/-
# Part IV, Section `nc:sec:EQ`: the bridge from the model `𝔫_{0,p} = ℤ_p^g` to the completions `F_v`

See the header of `EQSIdeal.lean` for the files of the package.

Proved (no hypotheses): `localBridge : LocalBridge K 𝔞`, the statement that `EQFinal.lean` left as
a (P) hypothesis: an element of `𝔫₀ ∖ {0}` that is a norm from `𝔞_p` (in the model of
`SettingAdelic.lean`) for every rational prime `p` is a norm from `K ⊗_F F_v` (`IsLocalNorm` of
`EQClassical.lean`) at every prime `v` of `F`. Hence `hasseIntegral_of_hasse`: `HasseIntegral K 𝔞`
from Hasse's norm theorem (L) alone.

The proof does not use the decomposition `𝔞 ⊗ ℤ_p = ∏_{v ∣ p} 𝔞_v` (ISSUES 5 of
`SettingAdelic.lean`): `𝔞` is dense in `𝔞_p` (`denseRange_diagAP`), so `ν` is congruent modulo
`p^n 𝔫₀` to norms of elements of `𝔞` (`exists_approx`); these norms are values `a² + N(δ) b²` of
the norm form at points of a fixed fractional ideal of `F` (`norm_form`), the closure of `𝒪_F` in
`F_v` is compact (`isCompact_OS`), so the set of these values is closed in `F_v` and contains `ν`.
-/
import ArithmeticRigidity.PartIV.EQSMeasure
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQS

open PartIII EQ

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## 1. Approximation of a local norm by norms of elements of `𝔞` -/

theorem diagNP_eq_zero (p : ℕ) [Fact p.Prime] {ν : N0 K 𝔞} (h : diagNP K 𝔞 p ν = 0) : ν = 0 := by
  have h0 : (basisN K 𝔞).repr ν = 0 := by
    ext i
    have := congrFun h i
    simp only [diagNP, Pi.zero_apply] at this
    exact_mod_cast this
  exact (basisN K 𝔞).repr.map_eq_zero_iff.1 h0

/-- `𝔞` is dense in `𝔞_p`. -/
theorem denseRange_diagAP (p : ℕ) [Fact p.Prime] : DenseRange (diagAP K 𝔞 p) := by
  have h1 : DenseRange (Pi.map (fun _ : IdxA K 𝔞 => (Int.cast : ℤ → ℤ_[p]))) :=
    DenseRange.piMap (fun _ => PadicInt.denseRange_intCast)
  have h2 : diagAP K 𝔞 p =
      Pi.map (fun _ : IdxA K 𝔞 => (Int.cast : ℤ → ℤ_[p])) ∘ (basisA K 𝔞).equivFun := by
    funext y i
    rfl
  unfold DenseRange
  rw [h2, (basisA K 𝔞).equivFun.surjective.range_comp]
  exact h1

/-- If `ν ∈ 𝔫₀ ∖ {0}` is a norm from `𝔞_p`, then for every `n` there is `y ∈ 𝔞` with
`N(y) ≡ ν` modulo `p^n 𝔫₀`. -/
theorem exists_approx (p : ℕ) [Fact p.Prime] {ν : N0 K 𝔞} (hν : (ν : K.F) ≠ 0)
    (h : diagNP K 𝔞 p ν ∈ Set.range (normHatP K 𝔞 p)) (n : ℕ) :
    ∃ y : K.K, y ∈ 𝔞 ∧ ∃ w : N0 K 𝔞,
      relNorm K y - (ν : K.F) = ((p ^ n : ℕ) : K.F) * (w : K.F) := by
  unfold normHatP at h
  split_ifs at h with hex
  · obtain ⟨z, hz⟩ := h
    obtain ⟨hcont, hspec⟩ := hex.choose_spec
    set f := hex.choose with hf
    have hU : IsOpen (f ⁻¹' ballP K 𝔞 p n (diagNP K 𝔞 p ν)) :=
      (isClopen_ballP K 𝔞 p n _).2.preimage hcont
    have hzU : z ∈ f ⁻¹' ballP K 𝔞 p n (diagNP K 𝔞 p ν) := by
      show f z ∈ ballP K 𝔞 p n (diagNP K 𝔞 p ν)
      rw [hz]; intro i; rfl
    obtain ⟨y, hy⟩ := (denseRange_diagAP K 𝔞 p).exists_mem_open hU ⟨z, hzU⟩
    set ν' : N0 K 𝔞 := ⟨relNorm K (y : K.K), FibAd.relNorm_mem_n0 K 𝔞 y.2⟩ with hν'
    have hfy : f (diagAP K 𝔞 p y) = diagNP K 𝔞 p ν' := hspec y ν' rfl
    have hy' : diagNP K 𝔞 p ν' ∈ ballP K 𝔞 p n (diagNP K 𝔞 p ν) := by
      rw [← hfy]; exact hy
    have hdvd : ∀ k, ((p ^ n : ℕ) : ℤ) ∣ (basisN K 𝔞).repr (ν' - ν) k := by
      intro k
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h3 : PadicInt.toZModPow n (diagNP K 𝔞 p (ν' - ν) k) = 0 := by
        rw [diagNP_sub]
        simp only [Pi.sub_apply, map_sub]
        rw [hy' k, sub_self]
      have h4 : PadicInt.toZModPow n (diagNP K 𝔞 p (ν' - ν) k) =
          (((basisN K 𝔞).repr (ν' - ν) k : ℤ) : ZMod (p ^ n)) := by
        show PadicInt.toZModPow n ((((basisN K 𝔞).repr (ν' - ν) k : ℤ) : ℤ_[p])) = _
        rw [map_intCast]
      rw [← h4, h3]
    obtain ⟨w, hw⟩ := exists_eq_nsmul_of_dvd K 𝔞 (p ^ n) (ν' - ν) hdvd
    refine ⟨y, y.2, w, ?_⟩
    have := congrArg (fun x : N0 K 𝔞 => (x : K.F)) hw
    simp only [AddSubgroupClass.coe_sub, Submodule.coe_smul_of_tower, nsmul_eq_mul] at this
    exact this
  · exfalso
    obtain ⟨z, hz⟩ := h
    exact hν (by rw [diagNP_eq_zero K 𝔞 p hz.symm]; rfl)

/-! ## 2. The norm form -/

theorem incl_relTrace (z : K.K) : incl K (relTrace K z) = z + tau K z := Subtype.ext rfl

/-- An integer `δ ≠ 0` of `K` with `τδ = -δ`. -/
theorem exists_integral_delta : ∃ δ : 𝓞 K.K, δ ≠ 0 ∧ tauOE K δ = -δ := by
  obtain ⟨z, hz, him⟩ := K.not_real
  obtain ⟨x, s, hs, hxs⟩ := IsFractionRing.div_surjective (A := 𝓞 K.K) (⟨z, hz⟩ : K.K)
  have hs0 : ((s : 𝓞 K.K) : K.K) ≠ 0 := by
    have := nonZeroDivisors.ne_zero hs
    exact_mod_cast this
  set w : 𝓞 K.K := x * tauOE K s with hw
  refine ⟨w - tauOE K w, ?_, by rw [map_sub, tauOE_tauOE]; ring⟩
  intro h
  apply him
  have h1 : tau K (w : K.K) = (w : K.K) := by
    have := congrArg (fun a : 𝓞 K.K => (a : K.K)) (sub_eq_zero.1 h)
    exact this.symm
  have h2 : (w : K.K) = (⟨z, hz⟩ : K.K) * (s * tau K s) := by
    rw [← hxs, hw]
    show (x : K.K) * tau K (s : K.K) = (x : K.K) / (s : K.K) * ((s : K.K) * tau K (s : K.K))
    field_simp
  have h3 : tau K (⟨z, hz⟩ : K.K) = (⟨z, hz⟩ : K.K) := by
    have h4 : tau K (⟨z, hz⟩ : K.K) * (s * tau K s) = (⟨z, hz⟩ : K.K) * (s * tau K s) := by
      have := h1
      rw [h2, map_mul, map_mul, tau_tau] at this
      rw [mul_comm (tau K (s : K.K)) (s : K.K)] at this
      exact this
    exact mul_right_cancel₀ (mul_ne_zero hs0 ((map_ne_zero _).2 hs0)) h4
  have h5 := congrArg (fun a : K.K => (a : ℂ)) h3
  simp only [coe_tau] at h5
  exact Complex.conj_eq_iff_im.1 h5

/-- The norm form: for `y ∈ K` with `d y = w ∈ 𝒪_K`, `N(y) = a² + N(δ) b²` with
`a = Tr(τd · w)/(2 N(d))`, `b = Tr(τd · w · τδ)/(2 N(δ) N(d))`. -/
theorem norm_form {δ : 𝓞 K.K} (hδ : δ ≠ 0) (hτ : tauOE K δ = -δ) {d : 𝓞 K.K} (hd : d ≠ 0)
    (y : K.K) (w : 𝓞 K.K) (hw : (w : K.K) = (d : K.K) * y) :
    relNorm K y = ((2 * relNorm K (d : K.K))⁻¹ * (relTraceO K (tauOE K d * w) : K.F)) ^ 2 +
      relNorm K (δ : K.K) * ((2 * relNorm K (δ : K.K) * relNorm K (d : K.K))⁻¹ *
        (relTraceO K (tauOE K d * w * tauOE K δ) : K.F)) ^ 2 := by
  apply (incl K).injective
  have hδ0 : ((δ : 𝓞 K.K) : K.K) ≠ 0 := by exact_mod_cast hδ
  have hd0 : ((d : 𝓞 K.K) : K.K) ≠ 0 := by exact_mod_cast hd
  have hτd0 : tau K ((d : 𝓞 K.K) : K.K) ≠ 0 := (map_ne_zero _).2 hd0
  have hτ' : tau K ((δ : 𝓞 K.K) : K.K) = -(δ : K.K) := by
    have := congrArg (fun a : 𝓞 K.K => (a : K.K)) hτ
    simpa using this
  simp only [map_add, map_mul, map_pow, map_inv₀, incl_relNorm, coe_relTraceO, incl_relTrace,
    map_ofNat]
  simp only [coe_tauOE, map_mul, tau_tau, hw, hτ', map_neg]
  field_simp
  ring

/-! ## 3. The closure of `𝒪_F` in `F_v` is compact -/

theorem exists_prime_mem (v : PrimeF K) : ∃ p : Nat.Primes, ((p : ℕ) : 𝓞 K.F) ∈ v.asIdeal := by
  have h1 : 1 ≤ Ideal.absNorm v.asIdeal := by
    have : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    omega
  obtain ⟨p, -, hp⟩ := exists_prime_of_divM K h1 (𝔭 := v) (Ideal.absNorm_mem v.asIdeal)
  exact ⟨p, hp⟩

/-- The closure of `𝒪_F` in `F_v`. -/
def OS (v : PrimeF K) : Set (v.adicCompletion K.F) :=
  closure (Set.range fun r : 𝓞 K.F => FinitePlace.embedding v (r : K.F))

theorem norm_emb_le_one (v : PrimeF K) (r : 𝓞 K.F) : ‖FinitePlace.embedding v (r : K.F)‖ ≤ 1 :=
  FinitePlace.norm_le_one K.F v r

theorem norm_emb_prime_lt_one (v : PrimeF K) {p : ℕ} (hp : (p : 𝓞 K.F) ∈ v.asIdeal) :
    ‖FinitePlace.embedding v (p : K.F)‖ < 1 := by
  have := (FinitePlace.norm_lt_one_iff_mem K.F v (p : 𝓞 K.F)).2 hp
  simpa using this

theorem isCompact_OS (v : PrimeF K) : IsCompact (OS K v) := by
  obtain ⟨p, hp⟩ := exists_prime_mem K v
  have hp1 := norm_emb_prime_lt_one K v hp
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp1
  set I : Ideal (𝓞 K.F) := Ideal.span {((p : ℕ) : 𝓞 K.F) ^ n} with hI
  have hI0 : I ≠ ⊥ := by
    rw [hI, Ne, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero _ (by exact_mod_cast p.2.ne_zero)
  have : Finite (𝓞 K.F ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hI0
  refine ⟨Set.range (fun q : 𝓞 K.F ⧸ I =>
    FinitePlace.embedding v ((Quotient.out q : 𝓞 K.F) : K.F)), Set.finite_range _, ?_⟩
  rintro _ ⟨r, rfl⟩
  refine Set.mem_iUnion₂.2 ⟨_, ⟨Ideal.Quotient.mk I r, rfl⟩, ?_⟩
  have hmem : r - Quotient.out (Ideal.Quotient.mk I r) ∈ I := by
    rw [← Ideal.Quotient.eq]
    exact (Ideal.Quotient.mk_out _).symm
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hmem
  rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
  have e1 : ((r : 𝓞 K.F) : K.F) - ((Quotient.out (Ideal.Quotient.mk I r) : 𝓞 K.F) : K.F) =
      (s : K.F) * ((p : ℕ) : K.F) ^ n := by
    have := congrArg (algebraMap (𝓞 K.F) K.F) hs
    simp only [map_mul, map_pow, map_sub, map_natCast] at this
    exact this.symm
  rw [e1, map_mul, map_pow, norm_mul, norm_pow]
  calc ‖FinitePlace.embedding v (s : K.F)‖ * ‖FinitePlace.embedding v ((p : ℕ) : K.F)‖ ^ n
      ≤ 1 * ‖FinitePlace.embedding v ((p : ℕ) : K.F)‖ ^ n :=
        mul_le_mul_of_nonneg_right (norm_emb_le_one K v s) (by positivity)
    _ < ε := by rw [one_mul]; exact hn

/-! ## 4. The bridge -/

/-- `𝔫₀` is bounded in `F_v`. -/
theorem exists_norm_bound (v : PrimeF K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : N0 K 𝔞, ‖FinitePlace.embedding v (w : K.F)‖ ≤ B := by
  set d : 𝓞 K.F := ((n0 K 𝔞).den : 𝓞 K.F) with hd
  have hd0 : ((d : 𝓞 K.F) : K.F) ≠ 0 := by
    have := nonZeroDivisors.coe_ne_zero (n0 K 𝔞).den
    exact_mod_cast this
  have he : FinitePlace.embedding v (d : K.F) ≠ 0 := (map_ne_zero _).2 hd0
  have hpos : 0 < ‖FinitePlace.embedding v (d : K.F)‖ := norm_pos_iff.2 he
  refine ⟨‖FinitePlace.embedding v (d : K.F)‖⁻¹, by positivity, fun w => ?_⟩
  have h1 : (n0 K 𝔞).den • (w : K.F) ∈
      (n0 K 𝔞).den • ((n0 K 𝔞 : FIF K) : Submodule (𝓞 K.F) K.F) :=
    Submodule.smul_mem_pointwise_smul _ _ _ w.2
  rw [FractionalIdeal.den_mul_self_eq_num] at h1
  obtain ⟨r, -, hr⟩ := h1
  have hr' : ((r : 𝓞 K.F) : K.F) = (d : K.F) * (w : K.F) := by
    exact hr.trans (by rw [Submonoid.smul_def, Algebra.smul_def])
  have h2 : ‖FinitePlace.embedding v (d : K.F)‖ * ‖FinitePlace.embedding v (w : K.F)‖ ≤ 1 := by
    rw [← norm_mul, ← map_mul, ← hr']; exact norm_emb_le_one K v r
  calc ‖FinitePlace.embedding v (w : K.F)‖
      = ‖FinitePlace.embedding v (d : K.F)‖⁻¹ *
          (‖FinitePlace.embedding v (d : K.F)‖ * ‖FinitePlace.embedding v (w : K.F)‖) := by
        field_simp
    _ ≤ ‖FinitePlace.embedding v (d : K.F)‖⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := mul_one _

/-- **The bridge between the model `𝔫_{0,p} = ℤ_p^g` and the completions `F_v`** (`LocalBridge`
of `EQFinal.lean`, there a (P) hypothesis): an element of `𝔫₀ ∖ {0}` that is a norm from `𝔞_p`
for every rational prime `p` is a norm from `K ⊗_F F_v` at every prime `v` of `F`.

Proof, without the decomposition `𝔞 ⊗ ℤ_p = ∏_{v ∣ p} 𝔞_v`: `𝔞` is dense in `𝔞_p`, so `ν` is a
limit, modulo `p^n 𝔫₀`, of norms `N(y_n)`, `y_n ∈ 𝔞`; in the coordinates `y = a + bδ` these are
values `a² + N(δ) b²` of the norm form with `a, b` in a fixed fractional ideal of `F`, whose closure
in `F_v` is compact; so the values form a closed set of `F_v`, which contains `ν`. -/
theorem localBridge : LocalBridge K 𝔞 := by
  intro ν hν hloc v
  obtain ⟨δ, hδ, hτ⟩ := exists_integral_delta K
  have hδ0 : ((δ : 𝓞 K.K) : K.K) ≠ 0 := by exact_mod_cast hδ
  have hτ' : tau K ((δ : 𝓞 K.K) : K.K) = -(δ : K.K) := by
    have := congrArg (fun a : 𝓞 K.K => (a : K.K)) hτ
    simpa using this
  obtain ⟨p, hp⟩ := exists_prime_mem K v
  set d : 𝓞 K.K := (𝔞.den : 𝓞 K.K) with hd
  have hd0 : d ≠ 0 := nonZeroDivisors.coe_ne_zero 𝔞.den
  set c₁ : K.F := (2 * relNorm K (d : K.K))⁻¹ with hc₁
  set c₂ : K.F := (2 * relNorm K (δ : K.K) * relNorm K (d : K.K))⁻¹ with hc₂
  set g : v.adicCompletion K.F × v.adicCompletion K.F → v.adicCompletion K.F :=
    fun st => (FinitePlace.embedding v c₁ * st.1) ^ 2 +
      FinitePlace.embedding v (relNorm K (δ : K.K)) * (FinitePlace.embedding v c₂ * st.2) ^ 2
    with hg
  have hgc : Continuous g := by fun_prop
  have hC : IsClosed (g '' (OS K v ×ˢ OS K v)) :=
    (((isCompact_OS K v).prod (isCompact_OS K v)).image hgc).isClosed
  have hnorms : ∀ y ∈ 𝔞, FinitePlace.embedding v (relNorm K y) ∈ g '' (OS K v ×ˢ OS K v) := by
    intro y hy
    obtain ⟨w, hw⟩ : ∃ w : 𝓞 K.K, ((w : 𝓞 K.K) : K.K) = (d : K.K) * y := by
      have h1 : (𝔞.den : 𝓞 K.K) • y ∈ 𝔞.den • (𝔞 : Submodule (𝓞 K.K) K.K) :=
        Submodule.smul_mem_pointwise_smul _ _ _ hy
      rw [FractionalIdeal.den_mul_self_eq_num] at h1
      obtain ⟨x, -, hxa⟩ := h1
      exact ⟨x, by simpa [Algebra.smul_def] using hxa⟩
    refine ⟨(FinitePlace.embedding v (relTraceO K (tauOE K d * w) : K.F),
      FinitePlace.embedding v (relTraceO K (tauOE K d * w * tauOE K δ) : K.F)),
      ⟨subset_closure ⟨_, rfl⟩, subset_closure ⟨_, rfl⟩⟩, ?_⟩
    rw [norm_form K hδ hτ hd0 y w hw]
    simp only [hg, map_add, map_mul, map_pow]
    rfl
  have hmem : FinitePlace.embedding v (ν : K.F) ∈ g '' (OS K v ×ˢ OS K v) := by
    by_contra hνC
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hC.isOpen_compl.mem_nhds hνC)
    obtain ⟨B, hB0, hB⟩ := exists_norm_bound K 𝔞 v
    have hp1 := norm_emb_prime_lt_one K v hp
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (B + 1) by positivity) hp1
    obtain ⟨y, hy, w, hw⟩ := exists_approx K 𝔞 (p : ℕ) hν (hloc p) n
    have hin : FinitePlace.embedding v (relNorm K y) ∈
        Metric.ball (FinitePlace.embedding v (ν : K.F)) ε := by
      rw [Metric.mem_ball, dist_eq_norm, ← map_sub, hw, map_mul, norm_mul, Nat.cast_pow, map_pow,
        norm_pow]
      calc ‖FinitePlace.embedding v ((p : ℕ) : K.F)‖ ^ n * ‖FinitePlace.embedding v (w : K.F)‖
          ≤ ε / (B + 1) * B := mul_le_mul hn.le (hB w) (norm_nonneg _) (by positivity)
        _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
    exact hball hin (hnorms y hy)
  obtain ⟨⟨s, t⟩, -, hst⟩ := hmem
  exact ⟨(δ : K.K), hδ0, hτ', FinitePlace.embedding v c₁ * s, FinitePlace.embedding v c₂ * t, hst⟩

/-- `HasseIntegral` of `SettingStatements.lean` from Hasse's norm theorem (L) alone. -/
theorem hasseIntegral_of_hasse (hN : HasseNormTheorem K) : HasseIntegral K 𝔞 :=
  hasseIntegral_of K 𝔞 hN (localBridge K 𝔞)

end
end EQS
end PartIV
end ArithmeticRigidity
