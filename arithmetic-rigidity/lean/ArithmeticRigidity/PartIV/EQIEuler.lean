/-
# Part IV, Lemma `nc:lem:integral`(b): the Euler product

See the header of `EQIFinal.lean`. Here: `summable_finset_prod`, `LSeries_eq_tsum_ideals`, the
facts on `S` at split primes (`map_of_split`, `mul_mem_SNorm`, `prime_mem_SNorm`,
`of_mul_mem_SNorm`), and `eulerFactor : EulerFactor K γ z` for `0 ≤ z ≤ 1` (no hypotheses).
-/
import ArithmeticRigidity.PartIV.EQISum
import ArithmeticRigidity.PartIV.NKLevelSplit

open MeasureTheory Filter Topology NumberField
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQI

noncomputable section

/-! ## 1. General lemmas on sums -/

/-- `∑_T ∏_{i ∈ T} f(i) < ∞` over the finite subsets `T`, for `f ≥ 0` summable. -/
theorem summable_finset_prod {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : Summable f) :
    Summable (fun T : Finset ι => ∏ i ∈ T, f i) := by
  refine summable_of_sum_le (c := Real.exp (∑' i, f i))
    (fun T => Finset.prod_nonneg fun i _ => hf i) (fun U => ?_)
  set V : Finset ι := U.biUnion id with hV
  have hUV : U ⊆ V.powerset := fun T hT =>
    Finset.mem_powerset.2 (Finset.subset_biUnion_of_mem id hT)
  calc ∑ T ∈ U, ∏ i ∈ T, f i ≤ ∑ T ∈ V.powerset, ∏ i ∈ T, f i :=
        Finset.sum_le_sum_of_subset_of_nonneg hUV
          (fun T _ _ => Finset.prod_nonneg fun i _ => hf i)
    _ = ∏ i ∈ V, (1 + f i) := (Finset.prod_one_add V).symm
    _ ≤ ∏ i ∈ V, Real.exp (f i) :=
        Finset.prod_le_prod₀ (fun i _ => (by linarith [hf i] : (0 : ℝ) ≤ 1 + f i))
          (fun i _ => (by linarith [Real.add_one_le_exp (f i)] : 1 + f i ≤ Real.exp (f i)))
    _ = Real.exp (∑ i ∈ V, f i) := (Real.exp_sum V f).symm
    _ ≤ Real.exp (∑' i, f i) := Real.exp_le_exp.2 (hs.sum_le_tsum V (fun i _ => hf i))

/-- A Dirichlet series whose coefficients are sums over the ideals of given norm is the sum over
the ideals. -/
theorem LSeries_eq_tsum_ideals (k : Type) [Field k] [NumberField k] (a : Ideal (𝓞 k) → ℂ) {s : ℂ}
    (hs : s ≠ 0)
    (hsum : Summable (fun I : Ideal (𝓞 k) => a I * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s))) :
    LSeries (fun n => ∑ I ∈ idEq k n, a I) s =
      ∑' I : Ideal (𝓞 k), a I * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) := by
  set e := Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 k) => Ideal.absNorm I) with he
  have hs' : Summable (fun c : (Σ n : ℕ, {I : Ideal (𝓞 k) // Ideal.absNorm I = n}) =>
      a (e c) * ((Ideal.absNorm (e c) : ℕ) : ℂ) ^ (-s)) := e.summable_iff.2 hsum
  rw [← e.tsum_eq, hs'.tsum_sigma]
  unfold LSeries
  refine tsum_congr fun n => ?_
  have h1 : ∀ y : {I : Ideal (𝓞 k) // Ideal.absNorm I = n},
      a (e ⟨n, y⟩) * ((Ideal.absNorm (e ⟨n, y⟩) : ℕ) : ℂ) ^ (-s) =
        (fun I : Ideal (𝓞 k) => a I * (n : ℂ) ^ (-s)) y.1 := fun y => by
    simp [he, Equiv.sigmaFiberEquiv, y.2]
  have h2 : ∑' y : {I : Ideal (𝓞 k) // Ideal.absNorm I = n},
      (fun I : Ideal (𝓞 k) => a I * (n : ℂ) ^ (-s)) y.1 =
      ∑ I ∈ idEq k n, a I * (n : ℂ) ^ (-s) := by
    rw [← Finset.tsum_subtype (idEq k n) (fun I : Ideal (𝓞 k) => a I * (n : ℂ) ^ (-s))]
    exact ((Equiv.subtypeEquivRight (fun I : Ideal (𝓞 k) => (mem_idEq k (n := n) (I := I)))).tsum_eq
      (fun y : {I : Ideal (𝓞 k) // Ideal.absNorm I = n} =>
        (fun I : Ideal (𝓞 k) => a I * (n : ℂ) ^ (-s)) y.1)).symm
  rw [(tsum_congr h1).trans h2, LSeries.term_def]
  split_ifs with h0
  · subst h0
    simp [Complex.zero_cpow (neg_ne_zero.2 hs)]
  · rw [← Finset.sum_mul, Complex.cpow_neg, div_eq_mul_inv]

/-! ## 2. The set `S` and split primes -/

open PartIII EQ EQS NKLevel

attribute [local instance] numberField_K numberField_F

variable (K : CField)

theorem conjI_eq (P : Ideal (𝓞 K.K)) : conjI K P = conjIdeal K P := by
  ext a
  rw [mem_conjI, mem_conjIdeal]
  rfl

/-- `𝔭 𝒪_K = 𝔓 · τ𝔓` at a split prime. -/
theorem map_of_split {𝔭 : PrimeF K} (𝔓 : PrimeK K) (hover : LiesOver K 𝔓 𝔭)
    (hns : ¬ IsConjStablePrime K 𝔓) :
    𝔭.asIdeal.map (inclO K) = 𝔓.asIdeal * conjI K 𝔓.asIdeal := by
  obtain ⟨t, ht, ht'⟩ : ∃ t ∈ 𝔓.asIdeal, tauO K t ∉ 𝔓.asIdeal := by
    by_contra hcon
    push Not at hcon
    apply hns
    intro x hx
    exact ⟨tauO K x, hcon x hx, rfl⟩
  have h := pow_inf_conj_pow K 𝔓.isMaximal 𝔭.isMaximal hover ht ht' 1
  rw [pow_one, pow_one, pow_one] at h
  rw [conjI_eq, ← h, Ideal.mul_eq_inf_of_isCoprime
    (Ideal.isCoprime_iff_sup_eq.2 (sup_conj_eq_top K 𝔓.isMaximal ht ht'))]

theorem one_mem_SNorm : (1 : Ideal (𝓞 K.F)) ∈ SNorm K := by
  refine ⟨one_ne_zero, 1, ?_⟩
  simp [conjI, Ideal.one_eq_top, Ideal.map_top]

theorem mul_mem_SNorm {𝔪 𝔫 : Ideal (𝓞 K.F)} (h𝔪 : 𝔪 ∈ SNorm K) (h𝔫 : 𝔫 ∈ SNorm K) :
    𝔪 * 𝔫 ∈ SNorm K := by
  obtain ⟨h1, B, hB⟩ := h𝔪
  obtain ⟨h2, B', hB'⟩ := h𝔫
  refine ⟨mul_ne_zero h1 h2, B * B', ?_⟩
  rw [conjI_mul, Ideal.map_mul, ← hB, ← hB']
  ring

theorem prime_mem_SNorm {𝔭 : PrimeF K} (h : IsSplitPrime K 𝔭) : 𝔭.asIdeal ∈ SNorm K := by
  obtain ⟨𝔓, hover, hns⟩ := h
  exact ⟨𝔭.ne_bot, 𝔓.asIdeal, (map_of_split K 𝔓 hover hns).symm⟩

/-- If `𝔭` splits and `𝔭𝔪 ∈ S`, then `𝔪 ∈ S`. -/
theorem of_mul_mem_SNorm {𝔭 : PrimeF K} (h : IsSplitPrime K 𝔭) {𝔪 : Ideal (𝓞 K.F)}
    (hm : 𝔭.asIdeal * 𝔪 ∈ SNorm K) : 𝔪 ∈ SNorm K := by
  obtain ⟨𝔓, hover, hns⟩ := h
  obtain ⟨hne, B, hB⟩ := hm
  rw [Ideal.map_mul, map_of_split K 𝔓 hover hns] at hB
  have h𝔪 : 𝔪 ≠ ⊥ := right_ne_zero_of_mul hne
  have hP0 : 𝔓.asIdeal ≠ ⊥ := 𝔓.ne_bot
  have hPP : 𝔓.asIdeal * conjI K 𝔓.asIdeal ≠ 0 := mul_ne_zero hP0 (conjI_ne_bot K hP0)
  have hle : B * conjI K B ≤ 𝔓.asIdeal := by
    rw [hB]; exact Ideal.mul_le_left.trans Ideal.mul_le_left
  rcases (𝔓.isPrime.mul_le).1 hle with h1 | h1
  · obtain ⟨B', rfl⟩ := Ideal.dvd_iff_le.2 h1
    refine ⟨h𝔪, B', ?_⟩
    rw [conjI_mul] at hB
    refine mul_left_cancel₀ hPP ?_
    rw [← hB]; ring
  · have h2 : B ≤ conjI K 𝔓.asIdeal := by
      have := Ideal.map_mono (f := ((tauOE K : 𝓞 K.K ≃+* 𝓞 K.K) : 𝓞 K.K →+* 𝓞 K.K)) h1
      have e : Ideal.map ((tauOE K : 𝓞 K.K ≃+* 𝓞 K.K) : 𝓞 K.K →+* 𝓞 K.K) (conjI K B) =
          conjI K (conjI K B) := rfl
      rwa [e, conjI_conjI] at this
    obtain ⟨B', rfl⟩ := Ideal.dvd_iff_le.2 h2
    refine ⟨h𝔪, B', ?_⟩
    rw [conjI_mul, conjI_conjI] at hB
    refine mul_left_cancel₀ hPP ?_
    rw [← hB]; ring

theorem isSplit_of_mem_Qset {γ : Ggrp K} {𝔭 : PrimeF K} (h : 𝔭 ∈ Qset K γ) : IsSplitPrime K 𝔭 := by
  obtain ⟨𝔓, h1, h2, -⟩ := h
  exact ⟨𝔓, h1, h2⟩

/-- `𝔡_T = ∏_{𝔭 ∈ T} 𝔭` for a finite set `T ⊆ 𝒬_γ`. -/
def dT (γ : Ggrp K) (T : Finset (Qset K γ)) : Ideal (𝓞 K.F) := ∏ 𝔭 ∈ T, 𝔭.1.asIdeal

theorem dT_ne_bot (γ : Ggrp K) (T : Finset (Qset K γ)) : dT K γ T ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun 𝔭 _ => 𝔭.1.ne_bot

theorem dT_mul_mem_iff (γ : Ggrp K) (T : Finset (Qset K γ)) (𝔪 : Ideal (𝓞 K.F)) :
    dT K γ T * 𝔪 ∈ SNorm K ↔ 𝔪 ∈ SNorm K := by
  unfold dT
  induction T using Finset.induction_on with
  | empty => simp
  | insert q T hq ih =>
    rw [Finset.prod_insert hq, mul_assoc]
    refine ⟨fun h => ih.1 (of_mul_mem_SNorm K (isSplit_of_mem_Qset K q.2) h), fun h => ?_⟩
    exact mul_mem_SNorm K (prime_mem_SNorm K (isSplit_of_mem_Qset K q.2)) (ih.2 h)

theorem dT_dvd_iff (γ : Ggrp K) (T : Finset (Qset K γ)) (𝔪 : Ideal (𝓞 K.F)) :
    dT K γ T ∣ 𝔪 ↔ ∀ q ∈ T, 𝔪 ≤ q.1.asIdeal := by
  constructor
  · intro h q hq
    exact Ideal.le_of_dvd ((Finset.dvd_prod_of_mem (fun 𝔭 : Qset K γ => 𝔭.1.asIdeal) hq).trans h)
  · intro h
    refine Finset.prod_dvd_of_coprime ?_ (fun q hq => Ideal.dvd_iff_le.2 (h q hq))
    intro q _ q' _ hne
    show IsCoprime q.1.asIdeal q'.1.asIdeal
    rw [Ideal.isCoprime_iff_sup_eq]
    refine Ideal.IsMaximal.coprime_of_ne q.1.isMaximal q'.1.isMaximal fun heq => hne ?_
    exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext heq)

/-- `∑_{T : 𝔡_T ∣ 𝔪} c^{|T|} = (1 + c)^{𝗉_γ(𝔪)}`. -/
theorem tsum_T (γ : Ggrp K) {𝔪 : Ideal (𝓞 K.F)} (h𝔪 : 𝔪 ≠ ⊥) (c : ℂ) :
    ∑' T : Finset (Qset K γ), (if dT K γ T ∣ 𝔪 then c ^ T.card else 0) =
      (c + 1) ^ pGammaI K γ 𝔪 := by
  have hfin : {q : Qset K γ | 𝔪 ≤ q.1.asIdeal}.Finite := by
    have h1 : {v : PrimeF K | v.asIdeal ∣ 𝔪}.Finite := Ideal.finite_factors h𝔪
    refine (h1.preimage (Subtype.val_injective.injOn)).subset fun q hq => ?_
    exact Ideal.dvd_iff_le.2 hq
  set P := hfin.toFinset with hP
  have hcard : P.card = pGammaI K γ 𝔪 := by
    unfold pGammaI
    have : pSetI K γ 𝔪 = Subtype.val '' {q : Qset K γ | 𝔪 ≤ q.1.asIdeal} := by
      ext 𝔭
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨𝔭, h2⟩, h1, rfl⟩
      · rintro ⟨q, h1, rfl⟩; exact ⟨h1, q.2⟩
    rw [this, Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_eq_toFinset_card _ hfin]
  have hiff : ∀ T : Finset (Qset K γ), dT K γ T ∣ 𝔪 ↔ T ∈ P.powerset := fun T => by
    rw [dT_dvd_iff, Finset.mem_powerset]
    constructor
    · intro h q hq; exact hfin.mem_toFinset.2 (h q hq)
    · intro h q hq; exact hfin.mem_toFinset.1 (h hq)
  rw [tsum_eq_sum (s := P.powerset) (fun T hT => by rw [ite_eq_right_iff.2 (fun h => absurd h ((hiff T).not.2 hT))]), ← hcard,
    ← Finset.sum_pow_mul_eq_add_pow c 1 P]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [ite_eq_left_iff.2 (fun h => absurd ((hiff T).2 hT) h), one_pow, mul_one]

/-- The sum over the multiples of `𝔡_T` in `S`, for a multiplicative weight. -/
theorem tsum_dvd {R : Type*} [NormedField R] (W : Ideal (𝓞 K.F) → R)
    (hmul : ∀ I J, W (I * J) = W I * W J) (γ : Ggrp K) (T : Finset (Qset K γ)) :
    ∑' 𝔪 : Ideal (𝓞 K.F), (if 𝔪 ∈ SNorm K ∧ dT K γ T ∣ 𝔪 then W 𝔪 else 0) =
      W (dT K γ T) * ∑' 𝔪 : Ideal (𝓞 K.F), (if 𝔪 ∈ SNorm K then W 𝔪 else 0) := by
  have hinj : Function.Injective (fun 𝔪 : Ideal (𝓞 K.F) => dT K γ T * 𝔪) :=
    fun a b h => mul_left_cancel₀ (dT_ne_bot K γ T) h
  rw [← tsum_mul_left, ← hinj.tsum_eq
    (f := fun 𝔪 => if 𝔪 ∈ SNorm K ∧ dT K γ T ∣ 𝔪 then W 𝔪 else 0)]
  · refine tsum_congr fun 𝔪 => ?_
    simp only [dT_mul_mem_iff, dvd_mul_right, and_true, hmul]
    split_ifs <;> simp
  · intro 𝔪 h𝔪
    rw [Function.mem_support] at h𝔪
    by_contra hcon
    apply h𝔪
    refine ite_eq_right_iff.2 fun h => absurd h ?_
    rintro ⟨-, 𝔫, rfl⟩
    exact hcon ⟨𝔫, rfl⟩

/-! ## 3. The Euler product -/

/-- `N𝔪^{-s}`. -/
def Wc (s : ℂ) (I : Ideal (𝓞 K.F)) : ℂ := ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s)

/-- `N𝔪^{-σ}`. -/
def Wr (σ : ℝ) (I : Ideal (𝓞 K.F)) : ℝ := ((Ideal.absNorm I : ℕ) : ℝ) ^ (-σ)

theorem Wc_mul (s : ℂ) (I J : Ideal (𝓞 K.F)) : Wc K s (I * J) = Wc K s I * Wc K s J := by
  unfold Wc; rw [map_mul, Nat.cast_mul, Complex.natCast_mul_cpow]

theorem Wr_mul (σ : ℝ) (I J : Ideal (𝓞 K.F)) : Wr K σ (I * J) = Wr K σ I * Wr K σ J := by
  unfold Wr; rw [map_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

theorem Wr_nonneg (σ : ℝ) (I : Ideal (𝓞 K.F)) : 0 ≤ Wr K σ I :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem norm_Wc {s : ℂ} (hs : s.re ≠ 0) (I : Ideal (𝓞 K.F)) : ‖Wc K s I‖ = Wr K s.re I := by
  unfold Wc Wr
  rcases Nat.eq_zero_or_pos (Ideal.absNorm I) with h | h
  · have hs0 : -s ≠ 0 := by
      intro h0; apply hs; rw [neg_eq_zero.1 h0]; simp
    rw [h, Nat.cast_zero, Nat.cast_zero, Complex.zero_cpow hs0, Real.zero_rpow (neg_ne_zero.2 hs),
      norm_zero]
  · rw [Complex.norm_natCast_cpow_of_pos h]; simp

theorem Wc_dT (s : ℂ) (γ : Ggrp K) (T : Finset (Qset K γ)) :
    Wc K s (dT K γ T) = ∏ q ∈ T, uP K q.1 s := by
  unfold dT
  induction T using Finset.induction_on with
  | empty => simp [Wc]
  | insert q T hq ih => rw [Finset.prod_insert hq, Finset.prod_insert hq, Wc_mul, ih]; rfl

theorem Wr_dT (σ : ℝ) (γ : Ggrp K) (T : Finset (Qset K γ)) :
    Wr K σ (dT K γ T) = ∏ q ∈ T, Wr K σ q.1.asIdeal := by
  unfold dT
  induction T using Finset.induction_on with
  | empty => simp [Wr]
  | insert q T hq ih => rw [Finset.prod_insert hq, Finset.prod_insert hq, Wr_mul, ih]

/-- **The Euler product** (first sentence of the proof of Lemma `nc:lem:integral`(b)), for
`0 ≤ z ≤ 1` and `Re s > 1`:
`∑_{𝔪 ∈ S} z^{𝗉_γ(𝔪)} N𝔪^{-s} = 𝒟₁(s) ∏_{𝔭 ∈ 𝒬_γ} (1 - (1-z) N𝔭^{-s})`. -/
theorem eulerFactor (γ : Ggrp K) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) : EulerFactor K γ z := by
  intro s hs
  have hre : s.re ≠ 0 := by linarith
  have hs0 : s ≠ 0 := fun h => hre (by rw [h]; simp)
  set c : ℂ := (z : ℂ) - 1 with hc
  have hcn : ‖c‖ ≤ 1 := by
    have : c = ((z - 1 : ℝ) : ℂ) := by rw [hc]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hWr : Summable (Wr K s.re) := summable_absNorm_rpow K.F hs
  have hprimes : Summable (fun q : Qset K γ => ‖c‖ * Wr K s.re q.1.asIdeal) :=
    ((summable_prime_rpow K hs).subtype _).mul_left _
  have hfp : Summable (fun T : Finset (Qset K γ) => ∏ q ∈ T, ‖c‖ * Wr K s.re q.1.asIdeal) :=
    summable_finset_prod _ (fun q => mul_nonneg (norm_nonneg _) (Wr_nonneg K _ _)) hprimes
  set G : Finset (Qset K γ) → Ideal (𝓞 K.F) → ℂ := fun T 𝔪 =>
    c ^ T.card * (if 𝔪 ∈ SNorm K ∧ dT K γ T ∣ 𝔪 then Wc K s 𝔪 else 0) with hGdef
  have hnorm : ∀ T 𝔪, ‖G T 𝔪‖ =
      ‖c‖ ^ T.card * (if 𝔪 ∈ SNorm K ∧ dT K γ T ∣ 𝔪 then Wr K s.re 𝔪 else 0) := by
    intro T 𝔪
    simp only [hGdef, norm_mul, norm_pow]
    split_ifs <;> simp [norm_Wc K hre]
  have hG : Summable (Function.uncurry G) := by
    refine Summable.of_norm ?_
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2 ⟨fun T => ?_, ?_⟩
    · simp only [Function.uncurry, hnorm]
      refine Summable.of_nonneg_of_le (fun 𝔪 => ?_) (fun 𝔪 => ?_) (hWr.mul_left (‖c‖ ^ T.card))
      · refine mul_nonneg (pow_nonneg (norm_nonneg _) _) ?_
        split_ifs
        · exact Wr_nonneg K _ _
        · exact le_refl _
      · refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _)
        split_ifs
        · exact le_refl _
        · exact Wr_nonneg K _ _
    · simp only [Function.uncurry, hnorm]
      have h1 : ∀ T : Finset (Qset K γ),
          ∑' 𝔪 : Ideal (𝓞 K.F), ‖c‖ ^ T.card *
            (if 𝔪 ∈ SNorm K ∧ dT K γ T ∣ 𝔪 then Wr K s.re 𝔪 else 0) =
          (∑' 𝔪 : Ideal (𝓞 K.F), if 𝔪 ∈ SNorm K then Wr K s.re 𝔪 else 0) *
            ∏ q ∈ T, ‖c‖ * Wr K s.re q.1.asIdeal := by
        intro T
        rw [tsum_mul_left, tsum_dvd K (Wr K s.re) (Wr_mul K _) γ T, Wr_dT, Finset.prod_mul_distrib,
          Finset.prod_const]
        ring
      simp only [h1]
      exact hfp.mul_left _
  have hswap := hG.tsum_comm
  have hin1 : ∀ 𝔪 : Ideal (𝓞 K.F), ∑' T, G T 𝔪 =
      (if 𝔪 ∈ SNorm K then ((z : ℂ)) ^ pGammaI K γ 𝔪 else 0) * Wc K s 𝔪 := by
    intro 𝔪
    by_cases h𝔪 : 𝔪 ∈ SNorm K
    · have h1 : ∀ T, G T 𝔪 = (if dT K γ T ∣ 𝔪 then c ^ T.card else 0) * Wc K s 𝔪 := by
        intro T
        simp only [hGdef, h𝔪, true_and]
        split_ifs <;> ring
      simp only [h1]
      rw [tsum_mul_right, tsum_T K γ h𝔪.1, ite_eq_left_iff.2 (fun h => absurd h𝔪 h)]
      congr 2
      rw [hc]; ring
    · have h1 : ∀ T, G T 𝔪 = 0 := by
        intro T; simp [hGdef, h𝔪]
      simp [h1, h𝔪]
  have hin2 : ∀ T : Finset (Qset K γ), ∑' 𝔪, G T 𝔪 =
      (∑' 𝔪 : Ideal (𝓞 K.F), if 𝔪 ∈ SNorm K then Wc K s 𝔪 else 0) *
        ∏ q ∈ T, (c * uP K q.1 s) := by
    intro T
    simp only [hGdef]
    rw [tsum_mul_left, tsum_dvd K (Wc K s) (Wc_mul K s) γ T, Wc_dT, Finset.prod_mul_distrib,
      Finset.prod_const]
    ring
  have hbound : ∀ (a : Ideal (𝓞 K.F) → ℂ), (∀ I, ‖a I‖ ≤ 1) →
      Summable (fun I : Ideal (𝓞 K.F) => a I * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s)) := by
    intro a ha
    refine Summable.of_norm_bounded hWr (fun I => ?_)
    rw [norm_mul]
    have := norm_Wc K hre I
    unfold Wc at this
    rw [this]
    exact mul_le_of_le_one_left (Wr_nonneg K _ _) (ha I)
  have hE1 : LSeries (fun n => (coeff K γ z n : ℂ)) s =
      ∑' 𝔪 : Ideal (𝓞 K.F),
        (if 𝔪 ∈ SNorm K then ((z : ℂ)) ^ pGammaI K γ 𝔪 else 0) * Wc K s 𝔪 := by
    have hco : (fun n => (coeff K γ z n : ℂ)) = fun n => ∑ I ∈ idEq K.F n,
        (if I ∈ SNorm K then ((z : ℂ)) ^ pGammaI K γ I else 0) := by
      funext n
      unfold coeff SEq idEq
      rw [Finset.sum_filter]
      push_cast
      refine Finset.sum_congr rfl fun I _ => ?_
      split_ifs <;> simp
    rw [hco]
    refine LSeries_eq_tsum_ideals K.F _ hs0 (hbound _ fun I => ?_)
    split_ifs
    · rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hz]
      exact pow_le_one₀ hz hz1
    · simp
  have hD1 : D1 K s = ∑' 𝔪 : Ideal (𝓞 K.F), if 𝔪 ∈ SNorm K then Wc K s 𝔪 else 0 := by
    unfold D1
    have hco : (fun n => (coeffS K n : ℂ)) = fun n => ∑ I ∈ idEq K.F n,
        (if I ∈ SNorm K then (1 : ℂ) else 0) := by
      funext n
      unfold coeffS SEq idEq
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun I _ => ?_
      split_ifs <;> simp
    rw [hco, LSeries_eq_tsum_ideals K.F _ hs0 (hbound _ fun I => by split_ifs <;> simp)]
    refine tsum_congr fun 𝔪 => ?_
    split_ifs <;> simp [Wc]
  have hfpC : Summable (fun T : Finset (Qset K γ) => ∏ q ∈ T, (c * uP K q.1 s)) := by
    refine Summable.of_norm ?_
    refine hfp.congr fun T => ?_
    rw [norm_prod]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [norm_mul, norm_uP]
    rfl
  have hterm : (fun q : Qset K γ => 1 - ((1 - z : ℝ) : ℂ) * uP K q.1 s) =
      fun q => 1 + c * uP K q.1 s := by
    funext q; rw [hc]; push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [hterm]; exact multipliable_one_add_of_summable_prod hfpC
  · unfold QProd
    rw [hterm, tprod_one_add hfpC, hE1, ← tsum_congr hin1, hswap, tsum_congr hin2, tsum_mul_left,
      hD1]

end
end EQI
end PartIV
end ArithmeticRigidity
