/-
# Part IV, Lemma `nc:lem:X`: the products `E V_𝐐`, the ideals `𝔢`, and counting a set `ℰ` of norms

* `prod_case_one`, `prod_case_two`, `prod_case_three`: the bounds for the three expectations
  `E V` of the proof of Lemma `cm:lem:X` in terms of `avgFactor K 𝒮 = E V_𝐐`
  (factors `exp(-ϰ/2 + ∑_𝒲 N𝔭⁻²)`, `exp(ϰ + ∑_𝒲 N𝔭⁻²)`, `2`).
* `sqSet_props`: the ideal `𝔢 = (a)`, `a ∈ {ϖ², ϖτϖ, τϖ²}`, is nonzero, has norm `N𝔭²`, and is
  prime to the primes above every `𝔮 ≠ 𝔭`.
* `count_le_sum_E`: the first inequality of Lemma `nc:lem:count` for a set `ℰ` of norms
  (`Sieve.count_le_sum` is the case `ℰ = 𝒩_𝔞`).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.LemXAvg
import ArithmeticRigidity.PartIV.LemXTrich

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace LemX

open PartIII Sieve

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-! ## The three products -/

section Products

variable {𝒮 𝒲 : Finset (PrimeF K)}

theorem avgFactor_pos_of (h : ∀ 𝔭 ∈ 𝒲, (1 : ℝ) ≤ qv K 𝔭) : 0 < avgFactor K 𝒲 :=
  Finset.prod_pos fun 𝔭 h𝔭 => lt_of_lt_of_le (by norm_num) (factor_bounds (h 𝔭 h𝔭)).1

/-- Case (i): probabilities `3/4` on `𝒲`, `1/2` elsewhere. -/
theorem prod_case_one (hsub : 𝒲 ⊆ 𝒮) (h : ∀ 𝔭 ∈ 𝒲, (1 : ℝ) ≤ qv K 𝔭) :
    ∏ 𝔭 ∈ 𝒮, (1 - (if 𝔭 ∈ 𝒲 then (3 / 4 : ℝ) else 1 / 2)
        + (if 𝔭 ∈ 𝒲 then (3 / 4 : ℝ) else 1 / 2) * (1 - 1 / (qv K 𝔭 : ℝ)) ^ 2)
      ≤ avgFactor K 𝒮 * Real.exp (-((∑ 𝔭 ∈ 𝒲, 1 / (qv K 𝔭 : ℝ)) / 2)
          + ∑ 𝔭 ∈ 𝒲, 1 / (qv K 𝔭 : ℝ) ^ 2) := by
  have h1 : ∏ 𝔭 ∈ 𝒮, (1 - (if 𝔭 ∈ 𝒲 then (3 / 4 : ℝ) else 1 / 2)
        + (if 𝔭 ∈ 𝒲 then (3 / 4 : ℝ) else 1 / 2) * (1 - 1 / (qv K 𝔭 : ℝ)) ^ 2)
      ≤ ∏ 𝔭 ∈ 𝒮, ((1 - 1 / (qv K 𝔭 : ℝ) + 1 / (2 * (qv K 𝔭 : ℝ) ^ 2)) *
          (if 𝔭 ∈ 𝒲 then Real.exp (-(1 / (2 * (qv K 𝔭 : ℝ))) + 1 / (qv K 𝔭 : ℝ) ^ 2)
            else 1)) := by
    refine Finset.prod_le_prod₀ (fun 𝔭 _ => ?_) fun 𝔭 _ => ?_
    · split_ifs
      · nlinarith [sq_nonneg (1 - 1 / (qv K 𝔭 : ℝ))]
      · nlinarith [sq_nonneg (1 - 1 / (qv K 𝔭 : ℝ))]
    · split_ifs with hw
      · exact (factor_bounds (h 𝔭 hw)).2.2
      · rw [mul_one, half_factor]
  refine h1.trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.inter_eq_right.2 hsub,
    ← Real.exp_sum]
  unfold avgFactor
  congr 2
  rw [Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun 𝔭 _ => ?_
  rw [one_div, one_div, mul_inv]; ring

/-- Case (ii): `E V` over the split primes outside `𝒲`. -/
theorem prod_case_two (hsub : 𝒲 ⊆ 𝒮) (h : ∀ 𝔭 ∈ 𝒲, (1 : ℝ) ≤ qv K 𝔭) :
    avgFactor K (𝒮 \ 𝒲) ≤ avgFactor K 𝒮 * Real.exp ((∑ 𝔭 ∈ 𝒲, 1 / (qv K 𝔭 : ℝ))
          + ∑ 𝔭 ∈ 𝒲, 1 / (qv K 𝔭 : ℝ) ^ 2) := by
  have h1 : avgFactor K 𝒮 = avgFactor K (𝒮 \ 𝒲) * avgFactor K 𝒲 := by
    unfold avgFactor
    exact (Finset.prod_sdiff hsub).symm
  have h2 : Real.exp (-(∑ 𝔭 ∈ 𝒲, 1 / (qv K 𝔭 : ℝ)) - ∑ 𝔭 ∈ 𝒲, 1 / (qv K 𝔭 : ℝ) ^ 2)
      ≤ avgFactor K 𝒲 := by
    have : -(∑ 𝔭 ∈ 𝒲, 1 / (qv K 𝔭 : ℝ)) - ∑ 𝔭 ∈ 𝒲, 1 / (qv K 𝔭 : ℝ) ^ 2
        = ∑ 𝔭 ∈ 𝒲, (-(1 / (qv K 𝔭 : ℝ)) - 1 / (qv K 𝔭 : ℝ) ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [this, Real.exp_sum]
    unfold avgFactor
    exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      fun 𝔭 h𝔭 => (factor_bounds (h 𝔭 h𝔭)).2.1
  have h3 : 1 ≤ avgFactor K 𝒲 * Real.exp ((∑ 𝔭 ∈ 𝒲, 1 / (qv K 𝔭 : ℝ))
          + ∑ 𝔭 ∈ 𝒲, 1 / (qv K 𝔭 : ℝ) ^ 2) := by
    have h4 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos ((∑ 𝔭 ∈ 𝒲, 1 / (qv K 𝔭 : ℝ))
          + ∑ 𝔭 ∈ 𝒲, 1 / (qv K 𝔭 : ℝ) ^ 2)).le
    rw [← Real.exp_add] at h4
    have h5 : -(∑ 𝔭 ∈ 𝒲, 1 / (qv K 𝔭 : ℝ)) - ∑ 𝔭 ∈ 𝒲, 1 / (qv K 𝔭 : ℝ) ^ 2
        + ((∑ 𝔭 ∈ 𝒲, 1 / (qv K 𝔭 : ℝ)) + ∑ 𝔭 ∈ 𝒲, 1 / (qv K 𝔭 : ℝ) ^ 2) = 0 := by ring
    rwa [h5, Real.exp_zero] at h4
  rw [h1, mul_assoc]
  exact le_mul_of_one_le_right (avgFactor_nonneg K _) h3

/-- Case (iii): `E V` over the split primes other than `𝔭`. -/
theorem prod_case_three {𝔭 : PrimeF K} (h𝔭 : 𝔭 ∈ 𝒮) (h : (1 : ℝ) ≤ qv K 𝔭) :
    avgFactor K (𝒮.erase 𝔭) ≤ 2 * avgFactor K 𝒮 := by
  have h1 : avgFactor K 𝒮
      = (1 - 1 / (qv K 𝔭 : ℝ) + 1 / (2 * (qv K 𝔭 : ℝ) ^ 2)) * avgFactor K (𝒮.erase 𝔭) := by
    unfold avgFactor
    exact (Finset.mul_prod_erase 𝒮 _ h𝔭).symm
  have h2 := (factor_bounds h).1
  have h3 := avgFactor_nonneg K (𝒮.erase 𝔭)
  rw [h1]
  nlinarith

end Products

/-! ## The ideals `𝔢 ∈ {𝔓², 𝔓τ𝔓, τ𝔓²}` -/

section Ideals

variable (W : Window K)

theorem isGen_prime {𝔭 : PrimeF K} (h𝔭 : 𝔭 ∈ W.primes) {g : 𝓞 K.K} (hg : IsGen W 𝔭 g) :
    ∃ 𝔓 : PrimeK K, LiesOver K 𝔓 𝔭 ∧ 𝔓.asIdeal = Ideal.span {g} := by
  obtain ⟨𝔓₀, ho, heq⟩ := W.principal 𝔭 h𝔭
  rcases hg with rfl | rfl
  · exact ⟨𝔓₀, ho, heq⟩
  · refine ⟨conjPrime 𝔓₀, conjPrime_liesOver ho, ?_⟩
    show 𝔓₀.asIdeal.comap (tauO K) = _
    rw [heq, comap_span]

theorem isGen_ne_zero {𝔭 : PrimeF K} (h𝔭 : 𝔭 ∈ W.primes) {g : 𝓞 K.K} (hg : IsGen W 𝔭 g) :
    g ≠ 0 := by
  have h0 := (gen_prime W h𝔭).2.2.2
  rcases hg with rfl | rfl
  · exact h0
  · exact fun h => h0 (tauO_injective (by rw [h, map_zero]))

/-- `N(ϖ) = N(τϖ) = N𝔭`. -/
theorem absNorm_isGen {𝔭 : PrimeF K} (h𝔭 : 𝔭 ∈ W.primes) {g : 𝓞 K.K} (hg : IsGen W 𝔭 g) :
    Ideal.absNorm (Ideal.span {g}) = qv K 𝔭 := by
  have hprod : ∏ σ : K.K →+* ℂ, ‖σ ((g : 𝓞 K.K) : K.K)‖ = (qv K 𝔭 : ℝ) := by
    rcases hg with rfl | rfl
    · exact W.norm_gen 𝔭 h𝔭
    · rw [← W.norm_gen 𝔭 h𝔭,
        ← prod_compTau (fun σ => ‖σ ((W.gen 𝔭 : 𝓞 K.K) : K.K)‖)]
      rfl
  rw [prod_norm_embeddings', ← Algebra.coe_norm_int] at hprod
  rw [Ideal.absNorm_span_singleton]
  have h1 : (((Algebra.norm ℤ g).natAbs : ℕ) : ℝ) = (qv K 𝔭 : ℝ) := by
    rw [← hprod, Nat.cast_natAbs]
    push_cast
    rfl
  exact_mod_cast h1

theorem exists_of_mem_sqSet {𝔭 : PrimeF K} {a : 𝓞 K.K} (ha : a ∈ sqSet W 𝔭) :
    ∃ g g' : 𝓞 K.K, IsGen W 𝔭 g ∧ IsGen W 𝔭 g' ∧ a = g * g' := by
  unfold sqSet at ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨_, _, Or.inl rfl, Or.inl rfl, rfl⟩
  · exact ⟨_, _, Or.inl rfl, Or.inr rfl, rfl⟩
  · exact ⟨_, _, Or.inr rfl, Or.inr rfl, rfl⟩

/-- The ideal `𝔢 = (a)`, `a ∈ {ϖ², ϖτϖ, τϖ²}`: nonzero, of norm `N𝔭²`, prime to the primes above
the primes `𝔮 ≠ 𝔭` of `F`. -/
theorem sqSet_props {𝔭 : PrimeF K} (h𝔭 : 𝔭 ∈ W.primes) {a : 𝓞 K.K} (ha : a ∈ sqSet W 𝔭) :
    Ideal.span {a} ≠ ⊥ ∧ Ideal.absNorm (Ideal.span {a}) = qv K 𝔭 ^ 2 ∧
    ∀ (𝔓 : PrimeK K) (𝔮 : PrimeF K), 𝔮 ≠ 𝔭 → LiesOver K 𝔓 𝔮 → ¬ Ideal.span {a} ≤ 𝔓.asIdeal := by
  obtain ⟨g, g', hg, hg', rfl⟩ := exists_of_mem_sqSet W ha
  refine ⟨?_, ?_, ?_⟩
  · rw [Ne, Ideal.span_singleton_eq_bot]
    exact mul_ne_zero (isGen_ne_zero W h𝔭 hg) (isGen_ne_zero W h𝔭 hg')
  · rw [← Ideal.span_singleton_mul_span_singleton, map_mul, absNorm_isGen W h𝔭 hg,
      absNorm_isGen W h𝔭 hg', sq]
  · intro 𝔓 𝔮 hne ho hle
    have hmem : g * g' ∈ 𝔓.asIdeal := hle (Ideal.mem_span_singleton_self _)
    have key : ∀ g₀ : 𝓞 K.K, IsGen W 𝔭 g₀ → g₀ ∉ 𝔓.asIdeal := by
      intro g₀ hg₀ hmem₀
      obtain ⟨𝔓g, hog, heq⟩ := isGen_prime W h𝔭 hg₀
      have h1 : 𝔓g.asIdeal ≤ 𝔓.asIdeal := by
        rw [heq]; exact (Ideal.span_singleton_le_iff_mem _).2 hmem₀
      exact hne (LemG.eq_of_le ho hog h1).symm
    rcases 𝔓.isPrime.mem_or_mem hmem with h1 | h1
    · exact key g hg h1
    · exact key g' hg' h1

end Ideals

/-! ## Counting a set of norms by reduced representatives -/

/-- **Lemma `nc:lem:count`, first inequality, for a set `ℰ` of norms**:
`#{ν ∈ ℰ : t_R(ν) ∈ 𝔗_{c₁}} ≤ ∑_{0 ≠ y ∈ 𝔞 ∩ 𝔅(R')} 1_ℰ(N(y)) / r_*(N(y))`. -/
theorem count_le_sum_E {CΛ : ℝ} (hRed : ReducedRep K CΛ) (hfin : FibreFinite K 𝔞) {c₁ : ℝ}
    {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (E : K.F → Prop) :
    (({ν | ν ∈ normsOfType K 𝔞 R (typeBox K c₁) ∧ E ν}.ncard : ℕ) : ℝ)
      ≤ ∑ y ∈ ((boxPts K 𝔞 (geoRadii K (c₁ * Real.exp (2 * CΛ)) R)).filter
            (fun y => y ≠ 0)).filter (fun y => E (relNorm K y)),
          1 / (rStar K 𝔞 (relNorm K y) : ℝ) := by
  set D := ((boxPts K 𝔞 (geoRadii K (c₁ * Real.exp (2 * CΛ)) R)).filter
            (fun y => y ≠ 0)).filter (fun y => E (relNorm K y)) with hD
  set 𝒩 := {ν | ν ∈ normsOfType K 𝔞 R (typeBox K c₁) ∧ E ν} with h𝒩
  have hmeet : ∀ ν ∈ 𝒩, ∀ d ∈ fibre K 𝔞 ν, ∃ u ∈ U1 K, ((u : 𝓞 K.K) : K.K) * d ∈ D := by
    rintro ν ⟨⟨⟨y, _, hy0, hyν⟩, htype⟩, hE⟩ d ⟨hd𝔞, hdν⟩
    have hν0 : ν ≠ 0 := by rw [← hyν]; exact fun h => hy0 ((relNorm_eq_zero K).1 h)
    have hd0 : d ≠ 0 := fun h => hν0 (by rw [← hdν, h, relNorm_zero])
    obtain ⟨u, hu, hσ⟩ := hRed d hd0
    refine ⟨u, hu, Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨reduced_mem_boxPts hR hd𝔞 ?_ fun σ => (hσ σ).2, ?_⟩, ?_⟩⟩
    · rw [hdν]; exact htype.1
    · exact mul_ne_zero (by exact_mod_cast u.ne_zero) hd0
    · rw [(smul_mem_fibre hu ⟨hd𝔞, hdν⟩).2]; exact hE
  have hsub : 𝒩 ⊆ ↑(D.image (relNorm K)) := by
    intro ν hν
    obtain ⟨y, hy, _, hyν⟩ := hν.1.1
    obtain ⟨u, hu, huD⟩ := hmeet ν hν y ⟨hy, hyν⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, huD, (smul_mem_fibre hu ⟨hy, hyν⟩).2⟩)
  have h𝒩fin : 𝒩.Finite := (Finset.finite_toSet _).subset hsub
  rw [Set.ncard_eq_toFinset_card _ h𝒩fin]
  have hsub' : h𝒩fin.toFinset ⊆ D.image (relNorm K) := fun ν hν =>
    Finset.mem_coe.1 (hsub (h𝒩fin.mem_toFinset.1 hν))
  have hfib := Finset.sum_fiberwise_of_maps_to (s := D) (t := D.image (relNorm K))
    (g := relNorm K) (fun y hy => Finset.mem_image_of_mem _ hy)
    (fun y => 1 / (rStar K 𝔞 (relNorm K y) : ℝ))
  rw [← hfib]
  calc (h𝒩fin.toFinset.card : ℝ) = ∑ _ν ∈ h𝒩fin.toFinset, (1 : ℝ) := by simp
    _ ≤ ∑ ν ∈ h𝒩fin.toFinset, ∑ y ∈ D with relNorm K y = ν,
          1 / (rStar K 𝔞 (relNorm K y) : ℝ) := by
        refine Finset.sum_le_sum fun ν hν => ?_
        have hν' := h𝒩fin.mem_toFinset.1 hν
        have h1 : ∑ y ∈ D with relNorm K y = ν, 1 / (rStar K 𝔞 (relNorm K y) : ℝ)
            = ((D.filter fun y => relNorm K y = ν).card : ℝ) / (rStar K 𝔞 ν : ℝ) := by
          rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2],
            Finset.sum_const, nsmul_eq_mul, mul_one_div]
        rw [h1]
        have h2 : (0 : ℝ) < rStar K 𝔞 ν := by exact_mod_cast one_le_rStar hfin hν'.1.1
        rw [le_div_iff₀ h2, one_mul]
        exact_mod_cast rStar_le_card hfin ν D (hmeet ν hν')
    _ ≤ ∑ ν ∈ D.image (relNorm K), ∑ y ∈ D with relNorm K y = ν,
          1 / (rStar K 𝔞 (relNorm K y) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub' fun ν _ _ =>
          Finset.sum_nonneg fun y _ => by positivity

end

end LemX
end PartIV
end ArithmeticRigidity
