/-
# Part IV, Lemma `nc:lem:char`(ii): the case `υ = N^{it}`

Paper: `hexagon/part4.tex`, Lemma `nc:lem:char` (proof of (ii), second half). See `EQCMain.lean`.

* `infChar_eq_one_of_lattice`: a continuous character of `F_ℝ^×`, trivial on `ℝ_{>0}` and on
  `1 + n𝒪_F`, is trivial (the quotients `(1 + nz)/(1 + nk)` are dense in `F_ℝ`; this replaces the
  paper's appeal to (WA));
* `normPower_case`: Lemma `nc:lem:char`(ii), second statement.

No hypotheses. No issues.
-/
import ArithmeticRigidity.PartIV.EQCLocal
import ArithmeticRigidity.PartIV.HeckeStatement

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQC

open PartIII EQ EQS EQO

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField}

/-! ## Finite order, coprimality -/

theorem exists_order {V' : Finset (PrimeF K)} (α : LocalChar K V') :
    ∃ n : ℕ, 0 < n ∧ ∀ ν : K.Fˣ, α.eval K ν ^ n = 1 := by
  choose! n hn hpow using α.finOrder
  refine ⟨∏ v ∈ V', n v, Finset.prod_pos hn, fun ν => ?_⟩
  rw [eval_eq, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun v hv => ?_
  obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem n hv
  have h1 : ((aF α v ν : ℂˣ) : ℂ) ^ n v = 1 := by
    have := congrArg (fun φ : (v.adicCompletion K.F)ˣ →* ℂˣ => ((φ (embU v ν) : ℂˣ) : ℂ)) (hpow v hv)
    simpa [aF] using this
  rw [hd, pow_mul, h1, one_pow]

theorem prodP_le {V' : Finset (PrimeF K)} {v : PrimeF K} (hv : v ∈ V') :
    prodP K V' ≤ v.asIdeal :=
  Ideal.prod_le_inf.trans (Finset.inf_le hv)

theorem prodP_ne_bot (V' : Finset (PrimeF K)) : prodP K V' ≠ ⊥ := by
  unfold prodP
  rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
  intro v _
  exact v.ne_bot

theorem coprime_prodP {V' : Finset (PrimeF K)} {a : 𝓞 K.F} (h : ∀ v ∈ V', a ∉ v.asIdeal) :
    IsCoprime (Ideal.span {a}) (prodP K V') := by
  unfold prodP
  refine IsCoprime.prod_right fun v hv => ?_
  rw [Ideal.isCoprime_iff_sup_eq]
  refine v.isMaximal.1.2 _ (lt_of_le_of_ne le_sup_right fun heq => h v hv ?_)
  rw [heq]
  exact Ideal.mem_sup_left (Ideal.subset_span rfl)

theorem infChar_one {ω : mixedSpace K.F → ℂ} (hω : IsInfChar K.F ω) : ω 1 = 1 := by
  have h1 : mixedEmbedding.norm (1 : mixedSpace K.F) ≠ 0 := by simp
  have h := hω.2.1 1 1 h1 h1
  rw [mul_one] at h
  have h0 : ω 1 ≠ 0 := by
    intro h0
    have := hω.2.2 1 h1
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  exact (mul_right_cancel₀ h0 (by rw [one_mul]; exact h)).symm

theorem infChar0_nat {ω : mixedSpace K.F → ℂ} (hω : IsInfChar0 K ω) {m : ℕ} (hm : 0 < m) :
    ω (mixedEmbedding K.F ((m : ℕ) : K.F)) = 1 := by
  have e : mixedEmbedding K.F ((m : ℕ) : K.F) = (m : ℝ) • (1 : mixedSpace K.F) := by
    rw [map_natCast, Nat.cast_smul_eq_nsmul, nsmul_one]
  rw [e, hω.2 _ _ (by exact_mod_cast hm) (by simp), infChar_one hω.1]

/-- Every point of `F_ℝ` is within a bounded distance of the lattice `𝒪_F`. -/
theorem exists_lattice_near (y : mixedSpace K.F) :
    ∃ z : 𝓞 K.F, ‖y - mixedEmbedding K.F ((z : 𝓞 K.F) : K.F)‖ ≤
      ∑ i, ‖latticeBasis K.F i‖ := by
  obtain ⟨z, hz⟩ := (mem_span_latticeBasis K.F).1 (ZSpan.floor (latticeBasis K.F) y).2
  refine ⟨z, ?_⟩
  have e : mixedEmbedding K.F ((z : 𝓞 K.F) : K.F) = (ZSpan.floor (latticeBasis K.F) y : mixedSpace K.F) := hz
  rw [e]
  exact ZSpan.norm_fract_le (latticeBasis K.F) y

/-- A continuous character of `F_ℝ^×`, trivial on `ℝ_{>0}` and on the elements of `1 + n𝒪_F`
(`n ≥ 1`), is trivial: the quotients `(1 + nz)/(1 + nk)` are dense in `F_ℝ`. -/
theorem infChar_eq_one_of_lattice {ω : mixedSpace K.F → ℂ} (hω : IsInfChar0 K ω) {n : ℕ}
    (hn : 0 < n)
    (h : ∀ z : 𝓞 K.F, (1 + (n : 𝓞 K.F) * z : 𝓞 K.F) ≠ 0 →
      ω (mixedEmbedding K.F ((1 + (n : 𝓞 K.F) * z : 𝓞 K.F) : K.F)) = 1) :
    ∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = 1 := by
  intro x hx
  set R : ℝ := ∑ i, ‖latticeBasis K.F i‖ with hR
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- the approximating sequence
  have hex : ∀ k : ℕ, ∃ z : 𝓞 K.F,
      ‖(n : ℝ)⁻¹ • (((1 + n * k : ℕ) : ℝ) • x - 1) - mixedEmbedding K.F ((z : 𝓞 K.F) : K.F)‖ ≤ R :=
    fun k => exists_lattice_near _
  choose z hz using hex
  set p : ℕ → mixedSpace K.F := fun k =>
    ((1 + n * k : ℕ) : ℝ)⁻¹ • mixedEmbedding K.F ((1 + (n : 𝓞 K.F) * z k : 𝓞 K.F) : K.F) with hp
  have hM : ∀ k : ℕ, (0 : ℝ) < ((1 + n * k : ℕ) : ℝ) := fun k => by positivity
  have hdist : ∀ k : ℕ, ‖p k - x‖ ≤ n * R / ((1 + n * k : ℕ) : ℝ) := by
    intro k
    have e1 : mixedEmbedding K.F ((1 + (n : 𝓞 K.F) * z k : 𝓞 K.F) : K.F) =
        1 + (n : ℝ) • mixedEmbedding K.F ((z k : 𝓞 K.F) : K.F) := by
      rw [show ((1 + (n : 𝓞 K.F) * z k : 𝓞 K.F) : K.F) = 1 + (n : K.F) * ((z k : 𝓞 K.F) : K.F) by
        push_cast; rfl, map_add, map_one, map_mul, map_natCast, Nat.cast_smul_eq_nsmul,
        nsmul_eq_mul]
    have e2 : p k - x = -(((1 + n * k : ℕ) : ℝ)⁻¹ * n) •
        ((n : ℝ)⁻¹ • (((1 + n * k : ℕ) : ℝ) • x - 1) - mixedEmbedding K.F ((z k : 𝓞 K.F) : K.F)) := by
      rw [hp]
      simp only
      rw [e1]
      have hM0 := (hM k).ne'
      have hn0 := hn'.ne'
      have a1 : (((1 + n * k : ℕ) : ℝ)⁻¹ * n) • ((n : ℝ)⁻¹ • (((1 + n * k : ℕ) : ℝ) • x - 1)) =
          x - ((1 + n * k : ℕ) : ℝ)⁻¹ • (1 : mixedSpace K.F) := by
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hn0, mul_one, smul_sub, smul_smul,
          inv_mul_cancel₀ hM0, one_smul]
      rw [neg_smul, smul_sub, a1, smul_add, smul_smul]
      abel
    rw [e2, _root_.norm_smul, norm_neg, norm_mul, norm_inv, Real.norm_of_nonneg (hM k).le,
      Real.norm_of_nonneg hn'.le]
    calc (((1 + n * k : ℕ) : ℝ))⁻¹ * n * ‖_‖ ≤ (((1 + n * k : ℕ) : ℝ))⁻¹ * n * R :=
          mul_le_mul_of_nonneg_left (hz k) (by have := hM k; positivity)
      _ = n * R / ((1 + n * k : ℕ) : ℝ) := by ring
  have hlim : Tendsto p atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hdist ?_
    have h1 : Tendsto (fun k : ℕ => ((1 + n * k : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_natCast_atTop_atTop.comp ?_
      refine tendsto_atTop_mono (fun k => ?_) tendsto_id
      show k ≤ 1 + n * k
      nlinarith
    exact h1.const_div_atTop _ |>.congr fun _ => rfl
  have hopen : IsOpen {x : mixedSpace K.F | mixedEmbedding.norm x ≠ 0} :=
    isOpen_ne_fun (mixedEmbedding.continuous_norm K.F) continuous_const
  have hev : ∀ᶠ k in atTop, mixedEmbedding.norm (p k) ≠ 0 := hlim (hopen.mem_nhds hx)
  have hone : ∀ᶠ k in atTop, ω (p k) = 1 := by
    filter_upwards [hev] with k hk
    have hne : (1 + (n : 𝓞 K.F) * z k : 𝓞 K.F) ≠ 0 := by
      intro h0
      apply hk
      rw [hp]
      simp only
      rw [h0]
      simp
    have e3 : mixedEmbedding K.F ((1 + (n : 𝓞 K.F) * z k : 𝓞 K.F) : K.F) =
        ((1 + n * k : ℕ) : ℝ) • p k := by
      rw [hp]
      simp only
      rw [smul_smul, mul_inv_cancel₀ (hM k).ne', one_smul]
    rw [← hω.2 _ _ (hM k) hk, ← e3]
    exact h (z k) hne
  have hcont : ContinuousAt ω x := hω.1.1.continuousAt (hopen.mem_nhds hx)
  have h2 : Tendsto (fun k => ω (p k)) atTop (𝓝 (ω x)) := hcont.tendsto.comp hlim
  exact tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (hone.mono fun k hk => hk.symm))


/-! ## Lemma `nc:lem:char`(ii), second statement -/

theorem aF_eq_one_of_sub_mem {V' : Finset (PrimeF K)} (α : LocalChar K V') {v : PrimeF K} {f : ℕ}
    (hf : ∀ u : (v.adicCompletion K.F)ˣ,
      Valued.v ((u : v.adicCompletion K.F) - 1) ≤ WithZero.exp (-(f : ℤ)) → α.comp v u = 1)
    {ν : K.Fˣ} {a : 𝓞 K.F} (ha : ((a : 𝓞 K.F) : K.F) = ν) (h : a - 1 ∈ v.asIdeal ^ f) :
    aF α v ν = 1 := by
  have h1 : (1 : 𝓞 K.F) ∉ v.asIdeal := fun h1 => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  rw [aF_congr_of α hf ha (μ := 1) (b := 1) (by simp) h1 h, map_one]

/-- **Lemma `nc:lem:char`(ii), second statement**: if `υ = N^{it}` on `I^{V'}` then `υ = 1` there,
`ω_∞ = 1` and `α` is unramified. -/
theorem normPower_case {V' : Finset (PrimeF K)} (α : LocalChar K V') {υ : Ideal (𝓞 K.F) → ℂ}
    {ωinf : mixedSpace K.F → ℂ} (hω : IsInfChar0 K ωinf)
    (h : ∀ ν : K.Fˣ, ∀ a : 𝓞 K.F, ((a : 𝓞 K.F) : K.F) = (ν : K.F) → (∀ v ∈ V', a ∉ v.asIdeal) →
        υ (Ideal.span {a}) = α.eval K ν * ωinf (mixedEmbedding K.F (ν : K.F)))
    (hN : IsNormPower K.F (prodP K V') υ) :
    (∀ 𝔠 : Ideal (𝓞 K.F), 𝔠 ≠ ⊥ → IsCoprime 𝔠 (prodP K V') → υ 𝔠 = 1) ∧
    (∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ωinf x = 1) ∧ α.Unramified K := by
  obtain ⟨n, hn, hαn⟩ := exists_order α
  -- `υ = 1` on `I^{V'}`
  have hυ : ∀ 𝔠 : Ideal (𝓞 K.F), 𝔠 ≠ ⊥ → IsCoprime 𝔠 (prodP K V') → υ 𝔠 = 1 := by
    refine Hecke.eq_one_of_normPower_of_nat (prodP_ne_bot V') hn (fun a ha hc => ?_) hN
    have ha0 : ((((a : ℕ) : 𝓞 K.F) : 𝓞 K.F) : K.F) ≠ 0 := by
      have : (a : K.F) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      simpa using this
    have hcop := Hecke.coprime_span_nat (k := K.F) hc
    rw [h (Units.mk0 _ ha0) _ rfl (fun v hv => not_mem_of_coprime (prodP_le hv) hcop)]
    have e : ((Units.mk0 _ ha0 : K.Fˣ) : K.F) = ((a : ℕ) : K.F) := by simp
    rw [e, infChar0_nat hω (by omega), mul_one, hαn]
  -- `ω_∞ = 1`
  set N := Ideal.absNorm (fId α) with hNdef
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h0 => fId_ne_bot α (Ideal.absNorm_eq_zero_iff.1 h0)
  have hα1 : ∀ (ν : K.Fˣ) (a : 𝓞 K.F), ((a : 𝓞 K.F) : K.F) = (ν : K.F) →
      (∀ v ∈ V', a ∉ v.asIdeal) → α.eval K ν * ωinf (mixedEmbedding K.F (ν : K.F)) = 1 := by
    intro ν a ha hav
    rw [← h ν a ha hav]
    refine hυ _ ?_ (coprime_prodP hav)
    rw [Ne, Ideal.span_singleton_eq_bot]
    rintro rfl
    exact ν.ne_zero (by rw [← ha]; simp)
  have hω1 : ∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ωinf x = 1 := by
    refine infChar_eq_one_of_lattice hω hN0 fun z hz => ?_
    set a : 𝓞 K.F := 1 + (N : 𝓞 K.F) * z with ha
    have hsub : a - 1 ∈ fId α := by
      have : a - 1 = (N : 𝓞 K.F) * z := by rw [ha]; ring
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    have hav : ∀ v ∈ V', a ∉ v.asIdeal := by
      intro v hv hmem
      have h1 : (1 : 𝓞 K.F) ∈ v.asIdeal := by
        have : (1 : 𝓞 K.F) = a - (a - 1) := by ring
        rw [this]
        exact Ideal.sub_mem _ hmem (fId_le α hv hsub)
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    have ha0 : ((a : 𝓞 K.F) : K.F) ≠ 0 := by
      intro h0
      exact hz (by exact_mod_cast h0)
    have h1 := hα1 (Units.mk0 _ ha0) a rfl hav
    have h2 : α.eval K (Units.mk0 _ ha0) = 1 := by
      rw [eval_eq]
      refine Finset.prod_eq_one fun v hv => ?_
      rw [aF_eq_one_of_sub_mem α (cond_spec α hv) (ν := Units.mk0 _ ha0) rfl (fId_le_pow α hv hsub)]
      rfl
    rw [h2, one_mul] at h1
    exact h1
  refine ⟨hυ, hω1, ?_⟩
  -- `α` is unramified
  intro v hv u hu
  obtain ⟨a0, ha0⟩ := exists_int_approx v hu.le (cond α v)
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := V')
    (fun w : PrimeF K => w.asIdeal) (fun w => cond α w) (fun w _ => w.prime)
    (fun w _ w' _ hne heq => hne (HeightOneSpectrum.ext heq))
    (fun w => if w.1 = v then a0 else 1)
  have hav' := ha v hv
  simp only [↓reduceIte] at hav'
  have hclose : Valued.v (FinitePlace.embedding v ((a : 𝓞 K.F) : K.F) - (u : v.adicCompletion K.F)) ≤
      WithZero.exp (-(cond α v : ℤ)) := by
    have e : FinitePlace.embedding v ((a : 𝓞 K.F) : K.F) - (u : v.adicCompletion K.F) =
        FinitePlace.embedding v (((a - a0 : 𝓞 K.F) : 𝓞 K.F) : K.F) +
          (FinitePlace.embedding v ((a0 : 𝓞 K.F) : K.F) - (u : v.adicCompletion K.F)) := by
      have : (((a - a0 : 𝓞 K.F) : 𝓞 K.F) : K.F) = (a : K.F) - (a0 : K.F) :=
        map_sub (algebraMap (𝓞 K.F) K.F) a a0
      rw [this, map_sub]
      ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ha0)
    rw [val_emb, show ((((a - a0 : 𝓞 K.F)) : 𝓞 K.F) : K.F) = algebraMap (𝓞 K.F) K.F (a - a0) from rfl,
      v.valuation_of_algebraMap]
    exact (v.intValuation_le_pow_iff_mem _ _).2 hav'
  have hlt1 : WithZero.exp (-(cond α v : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    have := cond_pos α v
    omega
  have hval1 : Valued.v (FinitePlace.embedding v ((a : 𝓞 K.F) : K.F)) = 1 := by
    have e : FinitePlace.embedding v ((a : 𝓞 K.F) : K.F) = (u : v.adicCompletion K.F) +
        (FinitePlace.embedding v ((a : 𝓞 K.F) : K.F) - (u : v.adicCompletion K.F)) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hu]; exact hclose.trans_lt hlt1), hu]
  have hav : ∀ w ∈ V', a ∉ w.asIdeal := by
    intro w hw hmem
    by_cases hwv : w = v
    · subst hwv
      rw [val_emb, show ((a : 𝓞 K.F) : K.F) = algebraMap (𝓞 K.F) K.F a from rfl,
        w.valuation_of_algebraMap] at hval1
      exact (w.intValuation_eq_one_iff_mem_primeCompl a).1 hval1 hmem
    · have h1 := ha w hw
      simp only [hwv, ↓reduceIte] at h1
      have h2 : (1 : 𝓞 K.F) ∈ w.asIdeal := by
        have : (1 : 𝓞 K.F) = a - (a - 1) := by ring
        rw [this]
        exact Ideal.sub_mem _ hmem (Ideal.pow_le_self (by have := cond_pos α w; omega) h1)
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h2)
  have hane : ((a : 𝓞 K.F) : K.F) ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hval1
    exact zero_ne_one hval1
  set ν : K.Fˣ := Units.mk0 _ hane with hν
  have h1 := hα1 ν a rfl hav
  rw [hω1 _ (by
    rw [mixedEmbedding.norm_eq_norm]
    simp), mul_one, eval_eq, Finset.prod_eq_single_of_mem v hv (fun w hw hwv => by
      have h1 := ha w hw
      simp only [hwv, ↓reduceIte] at h1
      rw [aF_eq_one_of_sub_mem α (cond_spec α hw) (ν := ν) rfl h1]
      rfl)] at h1
  have h2 : α.comp v (embU v ν) = 1 := Units.ext h1
  have h3 : α.comp v (u / embU v ν) = 1 := by
    apply cond_spec α hv
    have e : (((u / embU v ν : (v.adicCompletion K.F)ˣ)) : v.adicCompletion K.F) - 1 =
        ((u : v.adicCompletion K.F) - FinitePlace.embedding v ((a : 𝓞 K.F) : K.F)) /
          FinitePlace.embedding v ((a : 𝓞 K.F) : K.F) := by
      have hne : FinitePlace.embedding v ((a : 𝓞 K.F) : K.F) ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hval1
        exact zero_ne_one hval1
      rw [Units.val_div_eq_div_val, sub_div, div_self hne]
      rfl
    rw [e, map_div₀, hval1, div_one, ← Valuation.map_neg, neg_sub]
    exact hclose
  have h4 : u = embU v ν * (u / embU v ν) := by rw [mul_div_cancel]
  rw [h4, map_mul, h2, h3, one_mul]

end
end EQC
end PartIV
end ArithmeticRigidity
