import ArithmeticRigidity.PartII.MainProofAux

/-!
# Part II, Section 7: the index `[Ô : MÔ] = M²` and the box count `ds:eq:boxcount`

Auxiliary file for `MainProof.lean` (Step 0, `λ ≤ m`, and Lemma `ds:lem:transfer`). Everything
here is proved.

* `exists_dg_sub_mem`, `dvd_of_dg_sub_mem`: `ℤ[i]/M → Ô/MÔ` is surjective (approximation in each
  `ℤ_p` and the Chinese remainder theorem) and injective. `haar_MO`: `Haar(MÔ) = M⁻²`.
  `mG_Box`, `mG_Bk`: `m([-a, a]² × MÔ) = (2a)²/M²`, `m(B_k) = η_k²/M_k²`.
* `card_filter_Bk_le`, `card_filter_Bk_ge`: a translate of `B_k` contains at most
  `(η_k R/M_k + 1)²` and at least `⌊η_k R/M_k⌋²` of the points `(z/R, z)`, `z ∈ ℤ[i]`
  (`ds:eq:boxcount`, and its lower counterpart).
* `sum_le_integral`, `lam_le_integral`, `sum_ge_integral`, `riemann_sum`: sums of a function
  `g ≥ 0` over the points `(z/R, z)` against `∫ g dm`, for `g` of small oscillation over
  translates of `B_k`.
* `tentBox`: continuous functions of level `M` between the indicators of two boxes.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ArithmeticRigidity.PartII.MainProof

open ArithmeticRigidity.PartII.Fibres

noncomputable section

instance : Measure.IsAddHaarMeasure mG := by unfold mG haarOhat; infer_instance
instance : Measure.IsNegInvariant mG := inferInstance

/-! ## Arithmetic: `ℤ[i]/M → Ô/MÔ` is a bijection -/

/-- If `M ∣ n` in every `ℤ_p` then `M ∣ n` in `ℤ` (injectivity of `ℤ/M → Ẑ/MẐ`). -/
theorem int_dvd_of_padic_dvd {M : ℕ} {n : ℤ}
    (h : ∀ p : Nat.Primes, ((M : ℕ) : ℤ_[(p : ℕ)]) ∣ ((n : ℤ) : ℤ_[(p : ℕ)])) : (M : ℤ) ∣ n := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  have : Fact p.Prime := ⟨hp⟩
  have h0 := h ⟨p, hp⟩
  have h1 : ((p : ℤ_[p]) ^ k) ∣ ((n : ℤ) : ℤ_[p]) := by
    refine Dvd.dvd.trans ?_ h0
    obtain ⟨c, hc⟩ := hpk
    exact ⟨(c : ℤ_[p]), by rw [hc]; push_cast; ring⟩
  have h2 : ‖((n : ℤ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]; exact h1
  rw [PadicInt.norm_int_le_pow_iff_dvd] at h2
  exact Int.natCast_dvd.mp (by exact_mod_cast h2)

/-- Surjectivity of `ℤ/M → Ẑ/MẐ`. -/
theorem exists_nat_padic_dvd {M : ℕ} (hM : 1 ≤ M) (x : Zhat) :
    ∃ a : ℕ, ∀ p : Nat.Primes, ((M : ℕ) : ℤ_[(p : ℕ)]) ∣ x p - (a : ℤ_[(p : ℕ)]) := by
  classical
  have hM0 : M ≠ 0 := by omega
  set ap : ℕ → ℕ := fun q => if h : q.Prime then
    (haveI : Fact q.Prime := ⟨h⟩; (x ⟨q, h⟩).appr (M.factorization q)) else 0 with hap
  set s : ℕ → ℕ := fun q => q ^ M.factorization q with hs
  have hs0 : ∀ i ∈ M.primeFactors, s i ≠ 0 := fun i hi =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hi).ne_zero
  have hpp : Set.Pairwise (M.primeFactors : Set ℕ) (Function.onFun Nat.Coprime s) := by
    intro i hi j hj hij
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj)).mpr hij)
  obtain ⟨a, ha⟩ := Nat.chineseRemainderOfFinset ap s M.primeFactors hs0 hpp
  refine ⟨a, fun p => ?_⟩
  set v := M.factorization (p : ℕ) with hv
  -- `M = p^v * c` with `c` a unit of `ℤ_p`
  have hc : IsUnit (((M / (p : ℕ) ^ v : ℕ) : ℤ_[(p : ℕ)])) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.coprime_ordCompl p.2 hM0)
  have hMe : ((M : ℕ) : ℤ_[(p : ℕ)]) = (p : ℤ_[(p : ℕ)]) ^ v * ((M / (p : ℕ) ^ v : ℕ) : ℤ_[(p : ℕ)]) := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self M p]
    push_cast; rfl
  rw [hMe, hc.mul_right_dvd]
  have h1 : (p : ℤ_[(p : ℕ)]) ^ v ∣ x p - ((x p).appr v : ℤ_[(p : ℕ)]) := by
    rw [← Ideal.mem_span_singleton]; exact PadicInt.appr_spec v (x p)
  have h2 : (p : ℤ_[(p : ℕ)]) ^ v ∣ (((x p).appr v : ℕ) : ℤ_[(p : ℕ)]) - (a : ℤ_[(p : ℕ)]) := by
    by_cases hp : (p : ℕ) ∣ M
    · have h3 := ha (p : ℕ) (Nat.mem_primeFactors.mpr ⟨p.2, hp, hM0⟩)
      have h4 : ap (p : ℕ) = (x p).appr v := by
        simp only [hap, dite_eq_left p.2]; rfl
      rw [h4] at h3
      have h5 := (Nat.modEq_iff_dvd.mp h3)
      obtain ⟨c, hc⟩ := h5
      refine ⟨(c : ℤ_[(p : ℕ)]), ?_⟩
      have h6 : (((x p).appr v : ℕ) : ℤ_[(p : ℕ)]) - (a : ℤ_[(p : ℕ)])
          = (((((x p).appr v : ℕ) : ℤ) - (a : ℤ) : ℤ) : ℤ_[(p : ℕ)]) := by push_cast; ring
      rw [h6, hc]; simp [hs, hv]
    · have : v = 0 := Nat.factorization_eq_zero_of_not_dvd hp
      rw [this, pow_zero]; exact one_dvd _
  have := dvd_add h1 h2
  simpa using this

/-- The diagonal element `a + bi` of `Ô`, `a, b ∈ ℤ`. -/
def dg (a b : ℤ) : Ohat := fun _ => ((a : ℤ_[_]), (b : ℤ_[_]))

/-- `M Ô`. -/
def MO (M : ℕ) : Set Ohat := Set.range fun y : Ohat => M • y

theorem diag_gauss (a b : ℤ) : diag ((a : ℂ) + b * Complex.I) = dg a b := by
  unfold diag dg
  simp

theorem dg_add (a b a' b' : ℤ) : dg a b + dg a' b' = dg (a + a') (b + b') := by
  funext p
  refine Prod.ext ?_ ?_ <;> simp [dg]

theorem nsmul_dg (M : ℕ) (a b : ℤ) : M • dg a b = dg ((M : ℤ) * a) ((M : ℤ) * b) := by
  funext p
  refine Prod.ext ?_ ?_ <;> simp [dg, nsmul_eq_mul]

/-- The classes of `ℤ[i]` modulo `M` exhaust `Ô / MÔ`. -/
theorem exists_dg_sub_mem {M : ℕ} (hM : 1 ≤ M) (x : Ohat) :
    ∃ a b : ℕ, a < M ∧ b < M ∧ x - dg a b ∈ MO M := by
  obtain ⟨a, ha⟩ := exists_nat_padic_dvd hM fun p => (x p).1
  obtain ⟨b, hb⟩ := exists_nat_padic_dvd hM fun p => (x p).2
  have key : ∀ (c : ℕ) (p : Nat.Primes) (t : ℤ_[(p : ℕ)]), ((M : ℕ) : ℤ_[(p : ℕ)]) ∣ t - (c : ℤ_[(p : ℕ)]) →
      ((M : ℕ) : ℤ_[(p : ℕ)]) ∣ t - (((c % M : ℕ) : ℤ) : ℤ_[(p : ℕ)]) := by
    intro c p t h
    have h1 : t - (((c % M : ℕ) : ℤ) : ℤ_[(p : ℕ)])
        = (t - (c : ℤ_[(p : ℕ)])) + ((M : ℕ) : ℤ_[(p : ℕ)]) * ((c / M : ℕ) : ℤ_[(p : ℕ)]) := by
      have hd : (c : ℤ_[(p : ℕ)]) = ((c % M : ℕ) : ℤ_[(p : ℕ)]) + ((M : ℕ) : ℤ_[(p : ℕ)]) * ((c / M : ℕ) : ℤ_[(p : ℕ)]) := by
        exact_mod_cast congrArg (Nat.cast (R := ℤ_[(p : ℕ)])) (Nat.mod_add_div c M).symm
      rw [Int.cast_natCast]; linear_combination hd
    rw [h1]; exact dvd_add h (dvd_mul_right _ _)
  refine ⟨a % M, b % M, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_⟩
  choose c hc using fun p => key a p _ (ha p)
  choose c' hc' using fun p => key b p _ (hb p)
  refine ⟨fun p => (c p, c' p), ?_⟩
  funext p
  show M • ((c p, c' p) : Op p) = x p - dg _ _ p
  refine Prod.ext ?_ ?_
  · show M • c p = (x p).1 - _
    rw [nsmul_eq_mul, ← hc p]; rfl
  · show M • c' p = (x p).2 - _
    rw [nsmul_eq_mul, ← hc' p]; rfl

/-- Distinct classes of `ℤ[i]` modulo `M` are distinct in `Ô / MÔ`. -/
theorem dvd_of_dg_sub_mem {M : ℕ} {a b a' b' : ℤ} {y : Ohat} (h : y - dg a b ∈ MO M)
    (h' : y - dg a' b' ∈ MO M) : (M : ℤ) ∣ a - a' ∧ (M : ℤ) ∣ b - b' := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨u', hu'⟩ := h'
  have e : ∀ p : Nat.Primes, dg a b p - dg a' b' p = M • (u' p - u p) := by
    intro p
    have h1 := congrFun hu p
    have h2 := congrFun hu' p
    simp only [Pi.sub_apply, Pi.smul_apply] at h1 h2
    rw [smul_sub, h1, h2]; abel
  constructor
  · refine int_dvd_of_padic_dvd fun p => ⟨(u' p - u p).1, ?_⟩
    have := congrArg Prod.fst (e p)
    simp only [dg, Prod.fst_sub, nsmul_eq_mul] at this
    push_cast; exact this
  · refine int_dvd_of_padic_dvd fun p => ⟨(u' p - u p).2, ?_⟩
    have := congrArg Prod.snd (e p)
    simp only [dg, Prod.snd_sub, nsmul_eq_mul] at this
    push_cast; exact this

/-- `Haar(MÔ) ≥ M⁻²`. -/
theorem haar_MO_ge {M : ℕ} (hM : 1 ≤ M) : ((M : ℝ≥0∞) ^ 2)⁻¹ ≤ haarOhat (MO M) := by
  have hcov : (Set.univ : Set Ohat) ⊆ ⋃ i ∈ Finset.range M ×ˢ Finset.range M,
      (fun x : Ohat => -dg (i.1 : ℕ) (i.2 : ℕ) + x) ⁻¹' MO M := by
    intro x _
    obtain ⟨a, b, ha, hb, h⟩ := exists_dg_sub_mem hM x
    simp only [Set.mem_iUnion, Set.mem_preimage, Finset.mem_product, Finset.mem_range]
    refine ⟨(a, b), ⟨ha, hb⟩, ?_⟩
    rw [neg_add_eq_sub]; exact_mod_cast h
  have h1 : (1 : ℝ≥0∞) ≤ ∑ i ∈ Finset.range M ×ˢ Finset.range M, haarOhat (MO M) := by
    calc (1 : ℝ≥0∞) = haarOhat Set.univ := measure_univ.symm
      _ ≤ haarOhat (⋃ i ∈ Finset.range M ×ˢ Finset.range M,
          (fun x : Ohat => -dg (i.1 : ℕ) (i.2 : ℕ) + x) ⁻¹' MO M) := measure_mono hcov
      _ ≤ ∑ i ∈ Finset.range M ×ˢ Finset.range M,
          haarOhat ((fun x : Ohat => -dg (i.1 : ℕ) (i.2 : ℕ) + x) ⁻¹' MO M) :=
        measure_biUnion_finset_le _ _
      _ = _ := Finset.sum_congr rfl fun i _ => by
        unfold haarOhat; exact measure_preimage_add _ _ _
  rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul] at h1
  rw [ENNReal.inv_le_iff_le_mul (by simp) (by simp)]
  convert h1 using 1
  push_cast; ring

/-- `m(B_k) ≥ η_k² / M_k²`. -/
theorem mG_Bk_ge (k : ℕ) : ENNReal.ofReal (eta k ^ 2 / (k.factorial : ℝ) ^ 2) ≤ mG (Bk k) := by
  have e : Bk k = (Complex.measurableEquivRealProd ⁻¹'
      (Set.Icc (-(eta k / 2)) (eta k / 2) ×ˢ Set.Icc (-(eta k / 2)) (eta k / 2))) ×ˢ MO k.factorial := by
    ext x
    simp only [Bk, MO, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_preimage, Set.mem_Icc, Set.mem_range,
      Complex.measurableEquivRealProd_apply, abs_le]
    constructor
    · rintro ⟨a, b, y, hy⟩; exact ⟨⟨a, b⟩, y, hy.symm⟩
    · rintro ⟨⟨a, b⟩, y, hy⟩; exact ⟨a, b, y, hy.symm⟩
  have hη := eta_pos k
  rw [e, mG, Measure.prod_prod,
    Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc]
  have hM : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h1 := haar_MO_ge (Nat.factorial_pos k)
  have h2 : ENNReal.ofReal (eta k ^ 2 / (k.factorial : ℝ) ^ 2)
      = ENNReal.ofReal (eta k / 2 - -(eta k / 2)) * ENNReal.ofReal (eta k / 2 - -(eta k / 2))
        * (((k.factorial : ℕ) : ℝ≥0∞) ^ 2)⁻¹ := by
    rw [← ENNReal.ofReal_mul (by linarith), div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hM.le, ENNReal.ofReal_natCast]
    congr 2; ring
  rw [h2]
  exact mul_le_mul_right h1 _

/-! ## The box count `ds:eq:boxcount` -/

theorem MO_eq (k : ℕ) (x : G) :
    x ∈ Bk k ↔ |x.1.re| ≤ eta k / 2 ∧ |x.1.im| ≤ eta k / 2 ∧ x.2 ∈ MO k.factorial := by
  simp only [Bk, MO, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨a, b, y, hy⟩; exact ⟨a, b, y, hy.symm⟩
  · rintro ⟨a, b, y, hy⟩; exact ⟨a, b, y, hy.symm⟩

/-- `ds:eq:boxcount`: a translate of `B_k` contains at most `(η_k R / M_k + 1)²` of the points
`(z/R, z)`, `z ∈ ℤ[i]`. -/
theorem card_filter_Bk_le {R : ℝ} (hR : 0 < R) (k : ℕ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ gaussLattice) (y : G) [DecidablePred fun z => y - emb R z ∈ Bk k] :
    ((S.filter fun z => y - emb R z ∈ Bk k).card : ℝ) ≤ (eta k * R / k.factorial + 1) ^ 2 := by
  set M : ℕ := k.factorial with hMdef
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.factorial_pos k
  have hη := eta_pos k
  set ℓ : ℝ := eta k * R / M with hℓ
  have hℓ0 : 0 ≤ ℓ := by positivity
  set L1 : ℝ := R * y.1.re - eta k * R / 2 with hL1
  set L2 : ℝ := R * y.1.im - eta k * R / 2 with hL2
  set f : ℂ → ℤ × ℤ := fun z => (⌊(z.re - L1) / M⌋, ⌊(z.im - L2) / M⌋) with hf
  set T := S.filter fun z => y - emb R z ∈ Bk k with hT
  -- the coordinates of a point of `T`
  have hmem : ∀ z ∈ T, ∃ a b : ℤ, z = (a : ℂ) + b * Complex.I ∧ y.2 - dg a b ∈ MO M ∧
      0 ≤ ((a : ℝ) - L1) / M ∧ ((a : ℝ) - L1) / M ≤ ℓ ∧
      0 ≤ ((b : ℝ) - L2) / M ∧ ((b : ℝ) - L2) / M ≤ ℓ := by
    intro z hz
    rw [hT, Finset.mem_filter] at hz
    obtain ⟨a, b, rfl⟩ := hS z hz.1
    obtain ⟨h1, h2, h3⟩ := (MO_eq k _).mp hz.2
    refine ⟨a, b, rfl, ?_, ?_⟩
    · have : (y - emb R ((a : ℂ) + b * Complex.I)).2 = y.2 - dg a b := by
        show y.2 - diag _ = _
        rw [diag_gauss]
      rw [← this]; exact h3
    · have e1 : (y - emb R ((a : ℂ) + b * Complex.I)).1.re = y.1.re - a / R := by
        show (y.1 - ((a : ℂ) + b * Complex.I) / (R : ℂ)).re = _
        simp [Complex.div_ofReal_re]
      have e2 : (y - emb R ((a : ℂ) + b * Complex.I)).1.im = y.1.im - b / R := by
        show (y.1 - ((a : ℂ) + b * Complex.I) / (R : ℂ)).im = _
        simp [Complex.div_ofReal_im]
      rw [e1, abs_le] at h1
      rw [e2, abs_le] at h2
      have ha1 : R * (y.1.re - a / R) = R * y.1.re - a := by field_simp
      have hb1 : R * (y.1.im - b / R) = R * y.1.im - b := by field_simp
      have ha2 : -(eta k * R / 2) ≤ R * y.1.re - a ∧ R * y.1.re - a ≤ eta k * R / 2 := by
        rw [← ha1]; constructor <;> nlinarith [h1.1, h1.2]
      have hb2 : -(eta k * R / 2) ≤ R * y.1.im - b ∧ R * y.1.im - b ≤ eta k * R / 2 := by
        rw [← hb1]; constructor <;> nlinarith [h2.1, h2.2]
      refine ⟨div_nonneg (by rw [hL1]; linarith [ha2.2]) hM.le, ?_,
        div_nonneg (by rw [hL2]; linarith [hb2.2]) hM.le, ?_⟩
      · rw [hℓ]; exact div_le_div_of_nonneg_right (by rw [hL1]; linarith [ha2.1]) hM.le
      · rw [hℓ]; exact div_le_div_of_nonneg_right (by rw [hL2]; linarith [hb2.1]) hM.le
  have hmaps : ∀ z ∈ T, f z ∈ Finset.Icc (0 : ℤ) ⌊ℓ⌋ ×ˢ Finset.Icc (0 : ℤ) ⌊ℓ⌋ := by
    intro z hz
    obtain ⟨a, b, rfl, -, h1, h2, h3, h4⟩ := hmem z hz
    simp only [hf, Finset.mem_product, Finset.mem_Icc]
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.intCast_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    exact ⟨⟨Int.floor_nonneg.mpr h1, Int.floor_le_floor h2⟩,
      ⟨Int.floor_nonneg.mpr h3, Int.floor_le_floor h4⟩⟩
  have hinj : Set.InjOn f (T : Set ℂ) := by
    intro z hz z' hz' hzz
    obtain ⟨a, b, rfl, hm, -⟩ := hmem z hz
    obtain ⟨a', b', rfl, hm', -⟩ := hmem z' hz'
    obtain ⟨⟨c, hc⟩, ⟨c', hc'⟩⟩ := dvd_of_dg_sub_mem hm hm'
    simp only [hf, Prod.mk.injEq] at hzz
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.intCast_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at hzz
    have key : ∀ (a a' c : ℤ) (L : ℝ), a - a' = (M : ℤ) * c →
        ⌊((a : ℝ) - L) / M⌋ = ⌊((a' : ℝ) - L) / M⌋ → a = a' := by
      intro a a' c L hc hfl
      have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hfl
      have h2 : ((a : ℝ) - L) / M - ((a' : ℝ) - L) / M = c := by
        have : ((a : ℝ) - a') = M * c := by exact_mod_cast congrArg (Int.cast (R := ℝ)) hc
        field_simp; linarith
      rw [h2] at h1
      have h3 : |c| < 1 := by exact_mod_cast h1
      have h4 : c = 0 := Int.abs_lt_one_iff.mp h3
      rw [h4, mul_zero] at hc; omega
    rw [key a a' c L1 hc hzz.1, key b b' c' L2 hc' hzz.2]
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_product, Int.card_Icc] at hcard
  have h1 : ((⌊ℓ⌋ + 1 - 0).toNat : ℝ) ≤ ℓ + 1 := by
    have h0 : 0 ≤ ⌊ℓ⌋ := Int.floor_nonneg.mpr hℓ0
    have : (((⌊ℓ⌋ + 1 - 0).toNat : ℤ) : ℝ) = (⌊ℓ⌋ : ℝ) + 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
    have h2 : ((⌊ℓ⌋ + 1 - 0).toNat : ℝ) = (⌊ℓ⌋ : ℝ) + 1 := by exact_mod_cast this
    rw [h2]; linarith [Int.floor_le ℓ]
  calc (T.card : ℝ) ≤ (((⌊ℓ⌋ + 1 - 0).toNat * (⌊ℓ⌋ + 1 - 0).toNat : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = ((⌊ℓ⌋ + 1 - 0).toNat : ℝ) * ((⌊ℓ⌋ + 1 - 0).toNat : ℝ) := by push_cast; ring
    _ ≤ (ℓ + 1) * (ℓ + 1) := mul_le_mul h1 h1 (by positivity) (by positivity)
    _ = (ℓ + 1) ^ 2 := by ring

/-- Summing `g` over the points `(z/R, z)`, `z ∈ S ⊂ ℤ[i]`, against the integral of `g`: the
functional form of `ds:eq:boxcount`. -/
theorem sum_le_integral {R : ℝ} (hR : 0 < R) (k : ℕ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ gaussLattice) {g : G → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g mG)
    {ε : ℝ} (hε : ∀ x, ∀ u ∈ Bk k, g x ≤ g (x + u) + ε) :
    (mG (Bk k)).toReal * ∑ z ∈ S, g (emb R z)
      ≤ (eta k * R / k.factorial + 1) ^ 2 * ∫ x, g x ∂mG + ε * (mG (Bk k)).toReal * S.card := by
  classical
  have hBm : MeasurableSet (Bk k) := (Bk_closed k).measurableSet
  have hBfin := Bk_fin k
  set b : ℝ := (mG (Bk k)).toReal with hb
  set h : ℂ → G → ℝ := fun z v => if v - emb R z ∈ Bk k then g v else 0 with hh
  have hset : ∀ z : ℂ, MeasurableSet {v : G | v - emb R z ∈ Bk k} := fun z =>
    (measurable_id.sub_const _) hBm
  have hhi : ∀ z, Integrable (h z) mG := by
    intro z
    have : h z = Set.indicator {v : G | v - emb R z ∈ Bk k} g := by
      funext v; simp [hh, Set.indicator]
    rw [this]; exact hgi.indicator (hset z)
  -- one point
  have h1 : ∀ z, b * g (emb R z) ≤ ∫ v, h z v ∂mG + ε * b := by
    intro z
    have e1 : ∫ v, h z v ∂mG = ∫ u in Bk k, g (emb R z + u) ∂mG := by
      rw [← integral_add_left_eq_self (h z) (emb R z), ← integral_indicator hBm]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp [hh, Set.indicator]
    have e2 : ∫ u in Bk k, (g (emb R z + u) + ε) ∂mG = ∫ u in Bk k, g (emb R z + u) ∂mG + ε * b := by
      rw [integral_add ((hgi.comp_add_left _).integrableOn) (integrableOn_const hBfin.ne),
        setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    have e3 : ∫ u in Bk k, g (emb R z) ∂mG = b * g (emb R z) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
    rw [e1, ← e2, ← e3]
    refine setIntegral_mono_on (integrableOn_const hBfin.ne)
      (((hgi.comp_add_left _).integrableOn).add (integrableOn_const hBfin.ne)) hBm fun u hu => ?_
    exact hε _ u hu
  have h2 : ∑ z ∈ S, ∫ v, h z v ∂mG ≤ (eta k * R / k.factorial + 1) ^ 2 * ∫ x, g x ∂mG := by
    rw [← integral_finsetSum _ fun z _ => hhi z, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun z _ => hhi z) (hgi.const_mul _) fun v => ?_
    show ∑ z ∈ S, h z v ≤ _
    have : ∑ z ∈ S, h z v = ((S.filter fun z => v - emb R z ∈ Bk k).card : ℝ) * g v := by
      simp only [hh]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [this]
    exact mul_le_mul_of_nonneg_right (card_filter_Bk_le hR k S hS v) (hg0 v)
  calc b * ∑ z ∈ S, g (emb R z) = ∑ z ∈ S, b * g (emb R z) := Finset.mul_sum _ _ _
    _ ≤ ∑ z ∈ S, (∫ v, h z v ∂mG + ε * b) := Finset.sum_le_sum fun z _ => h1 z
    _ = ∑ z ∈ S, ∫ v, h z v ∂mG + ε * b * S.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by linarith [h2]

/-- The normalised form: `R⁻² ∑_{z ∈ S} g(z/R, z) ≤ (1 + M_k/(η_k R))² ∫ g dm + ε |S| / R²`. -/
theorem lam_le_integral {R : ℝ} (hR : 0 < R) (k : ℕ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ gaussLattice) {g : G → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g mG)
    {ε : ℝ} (hε : ∀ x, ∀ u ∈ Bk k, g x ≤ g (x + u) + ε) :
    (R ^ 2)⁻¹ * ∑ z ∈ S, g (emb R z)
      ≤ (1 + k.factorial / (eta k * R)) ^ 2 * ∫ x, g x ∂mG + ε * ((R ^ 2)⁻¹ * S.card) := by
  have hη := eta_pos k
  have hM : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h1 := sum_le_integral hR k S hS hg0 hgi hε
  set b : ℝ := (mG (Bk k)).toReal with hb
  have hb1 : eta k ^ 2 / (k.factorial : ℝ) ^ 2 ≤ b := by
    have := ENNReal.toReal_mono (Bk_fin k).ne (mG_Bk_ge k)
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb1
  have hI : 0 ≤ ∫ x, g x ∂mG := integral_nonneg hg0
  set Sg : ℝ := ∑ z ∈ S, g (emb R z) with hSg
  have h2 : (eta k * R / k.factorial + 1) ^ 2 ≤ b * R ^ 2 * (1 + k.factorial / (eta k * R)) ^ 2 := by
    have e : (eta k * R / k.factorial + 1) ^ 2
        = eta k ^ 2 / (k.factorial : ℝ) ^ 2 * R ^ 2 * (1 + k.factorial / (eta k * R)) ^ 2 := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb1 (by positivity)) (by positivity)
  have h3 : b * Sg ≤ b * R ^ 2 * (1 + k.factorial / (eta k * R)) ^ 2 * ∫ x, g x ∂mG
      + ε * b * S.card := h1.trans (by nlinarith [mul_le_mul_of_nonneg_right h2 hI])
  have h4 : b * R ^ 2 * ((R ^ 2)⁻¹ * Sg) ≤ b * R ^ 2 * ((1 + k.factorial / (eta k * R)) ^ 2 * ∫ x, g x ∂mG
      + ε * ((R ^ 2)⁻¹ * S.card)) := by
    have e1 : b * R ^ 2 * ((R ^ 2)⁻¹ * Sg) = b * Sg := by field_simp
    have e2 : b * R ^ 2 * ((1 + k.factorial / (eta k * R)) ^ 2 * ∫ x, g x ∂mG
        + ε * ((R ^ 2)⁻¹ * S.card)) = b * R ^ 2 * (1 + k.factorial / (eta k * R)) ^ 2 * ∫ x, g x ∂mG
        + ε * b * S.card := by field_simp
    rw [e1, e2]; exact h3
  exact le_of_mul_le_mul_left h4 (by positivity)

/-! ## `[Ô : MÔ] = M²` and the measure of a box -/

theorem MO_isClosed (M : ℕ) : IsClosed (MO M) := (isCompact_range (continuous_nsmul _)).isClosed

theorem MO_isOpen {M : ℕ} (hM : 1 ≤ M) : IsOpen (MO M) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨y, rfl⟩
  have h0 := range_nsmul_mem_nhds hM
  have hc : Tendsto (fun t : Ohat => t - M • y) (𝓝 (M • y)) (𝓝 0) := by
    have : Continuous fun t : Ohat => t - M • y := by fun_prop
    simpa using this.tendsto (M • y)
  refine Filter.mem_of_superset (hc h0) ?_
  rintro t ⟨u, hu⟩
  refine ⟨u + y, ?_⟩
  simp only at hu ⊢
  rw [smul_add, hu]; abel

/-- `Haar(MÔ) ≤ M⁻²`. -/
theorem haar_MO_le (M : ℕ) : haarOhat (MO M) ≤ ((M : ℝ≥0∞) ^ 2)⁻¹ := by
  have hmeas : ∀ i : ℕ × ℕ,
      MeasurableSet ((fun x : Ohat => -dg (i.1 : ℕ) (i.2 : ℕ) + x) ⁻¹' MO M) := fun i =>
    ((MO_isClosed M).preimage (by fun_prop)).measurableSet
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range M ×ˢ Finset.range M))
      (fun i : ℕ × ℕ => (fun x : Ohat => -dg (i.1 : ℕ) (i.2 : ℕ) + x) ⁻¹' MO M) := by
    intro i hi i' hi' hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    simp only [Set.mem_preimage, neg_add_eq_sub] at hx hx'
    obtain ⟨h1, h2⟩ := dvd_of_dg_sub_mem hx hx'
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hi hi'
    apply hne
    have e1 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> omega)
    have e2 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; constructor <;> omega)
    exact Prod.ext (by omega) (by omega)
  have h := measure_biUnion_finset hdisj (fun i _ => hmeas i) (μ := haarOhat)
  have h1 : ∑ i ∈ Finset.range M ×ˢ Finset.range M,
      haarOhat ((fun x : Ohat => -dg (i.1 : ℕ) (i.2 : ℕ) + x) ⁻¹' MO M)
      = ∑ i ∈ Finset.range M ×ˢ Finset.range M, haarOhat (MO M) :=
    Finset.sum_congr rfl fun i _ => by unfold haarOhat; exact measure_preimage_add _ _ _
  rw [h1, Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul] at h
  have h2 : ((M * M : ℕ) : ℝ≥0∞) * haarOhat (MO M) ≤ 1 := by rw [← h]; exact prob_le_one
  rw [ENNReal.le_inv_iff_mul_le]
  convert h2 using 1
  push_cast; ring

theorem haar_MO {M : ℕ} (hM : 1 ≤ M) : haarOhat (MO M) = ((M : ℝ≥0∞) ^ 2)⁻¹ :=
  le_antisymm (haar_MO_le M) (haar_MO_ge hM)

/-- `[-a, a]² × MÔ`. -/
def Box (a : ℝ) (M : ℕ) : Set G := {x | |x.1.re| ≤ a ∧ |x.1.im| ≤ a ∧ x.2 ∈ MO M}

theorem Bk_eq_Box (k : ℕ) : Bk k = Box (eta k / 2) k.factorial := Set.ext (MO_eq k)

theorem Box_eq (a : ℝ) (M : ℕ) : Box a M = (Complex.measurableEquivRealProd ⁻¹'
    (Set.Icc (-a) a ×ˢ Set.Icc (-a) a)) ×ˢ MO M := by
  ext x
  simp only [Box, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_preimage, Set.mem_Icc,
    Complex.measurableEquivRealProd_apply, abs_le]
  tauto

theorem Box_measurable (a : ℝ) (M : ℕ) : MeasurableSet (Box a M) := by
  rw [Box_eq]
  exact (Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Icc)).prod
    (MO_isClosed M).measurableSet

/-- `m([-a, a]² × MÔ) = (2a)² / M²`. -/
theorem mG_Box {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 1 ≤ M) :
    mG (Box a M) = ENNReal.ofReal ((2 * a) ^ 2 / (M : ℝ) ^ 2) := by
  rw [Box_eq, mG, Measure.prod_prod,
    Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, haar_MO hM]
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h2 : ENNReal.ofReal ((2 * a) ^ 2 / (M : ℝ) ^ 2)
      = ENNReal.ofReal (a - -a) * ENNReal.ofReal (a - -a) * ((M : ℝ≥0∞) ^ 2)⁻¹ := by
    rw [← ENNReal.ofReal_mul (by linarith), div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hM'.le, ENNReal.ofReal_natCast]
    congr 2; ring
  rw [h2]

theorem mG_Bk (k : ℕ) : mG (Bk k) = ENNReal.ofReal (eta k ^ 2 / (k.factorial : ℝ) ^ 2) := by
  rw [Bk_eq_Box, mG_Box (by have := eta_pos k; positivity) (Nat.factorial_pos k)]
  congr 2; ring

theorem mG_Bk_toReal (k : ℕ) : (mG (Bk k)).toReal = eta k ^ 2 / (k.factorial : ℝ) ^ 2 := by
  rw [mG_Bk, ENNReal.toReal_ofReal (by positivity)]

/-! ## The lower box count and Riemann sums -/

/-- A translate of `B_k` contains at least `⌊η_k R / M_k⌋²` of the points `(z/R, z)`,
`z ∈ ℤ[i]`. -/
theorem card_filter_Bk_ge {R : ℝ} (hR : 0 < R) (k : ℕ) (S : Finset ℂ) (y : G)
    (hS : ∀ a b : ℤ, y - emb R ((a : ℂ) + b * Complex.I) ∈ Bk k → (a : ℂ) + b * Complex.I ∈ S)
    [DecidablePred fun z => y - emb R z ∈ Bk k] :
    ((⌊eta k * R / k.factorial⌋.toNat : ℝ)) ^ 2
      ≤ ((S.filter fun z => y - emb R z ∈ Bk k).card : ℝ) := by
  set M : ℕ := k.factorial with hMdef
  have hM1 : 1 ≤ M := Nat.factorial_pos k
  have hM : (0 : ℝ) < M := by exact_mod_cast hM1
  have hη := eta_pos k
  set ℓ : ℝ := eta k * R / M with hℓ
  have hℓ0 : 0 ≤ ℓ := by positivity
  set n : ℕ := ⌊ℓ⌋.toNat with hn
  have hnℓ : (n : ℝ) ≤ ℓ := by
    have h0 : 0 ≤ ⌊ℓ⌋ := Int.floor_nonneg.mpr hℓ0
    have : ((n : ℤ) : ℝ) = (⌊ℓ⌋ : ℝ) := by rw [hn, Int.toNat_of_nonneg h0]
    have h2 : (n : ℝ) = (⌊ℓ⌋ : ℝ) := by exact_mod_cast this
    rw [h2]; exact Int.floor_le ℓ
  obtain ⟨a0, b0, -, -, hab⟩ := exists_dg_sub_mem hM1 y.2
  set L1 : ℝ := R * y.1.re - eta k * R / 2 with hL1
  set L2 : ℝ := R * y.1.im - eta k * R / 2 with hL2
  set c1 : ℤ := ⌈(L1 - a0) / M⌉ with hc1
  set c2 : ℤ := ⌈(L2 - b0) / M⌉ with hc2
  set φ : ℕ × ℕ → ℂ := fun p => (((a0 : ℤ) + M * (c1 + p.1) : ℤ) : ℂ)
    + (((b0 : ℤ) + M * (c2 + p.2) : ℤ) : ℂ) * Complex.I with hφ
  -- the one-dimensional estimate
  have key : ∀ (L t : ℝ) (a0 : ℕ) (i : ℕ), i < n → t = R * 1 * t / R →
      |(L + eta k * R / 2) / R - (((a0 : ℤ) + M * (⌈(L - a0) / M⌉ + i) : ℤ) : ℝ) / R| ≤ eta k / 2 := by
    intro L t a0 i hi _
    have h1 : (L - a0) / M ≤ (⌈(L - a0) / M⌉ : ℝ) := Int.le_ceil _
    have h2 : (⌈(L - a0) / M⌉ : ℝ) < (L - a0) / M + 1 := Int.ceil_lt_add_one _
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have h3 : L - a0 ≤ M * (⌈(L - a0) / M⌉ : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 hM.le
      rwa [mul_div_cancel₀ _ hM.ne'] at this
    have h4 : M * (⌈(L - a0) / M⌉ : ℝ) < L - a0 + M := by
      have := mul_lt_mul_of_pos_left h2 hM
      rwa [mul_add, mul_div_cancel₀ _ hM.ne', mul_one] at this
    have h5 : (M : ℝ) * ((i : ℝ) + 1) ≤ eta k * R := by
      have : (M : ℝ) * ℓ = eta k * R := by rw [hℓ]; field_simp
      rw [← this]; exact mul_le_mul_of_nonneg_left (hi'.trans hnℓ) hM.le
    have h6 : (0 : ℝ) ≤ M * (i : ℝ) := by positivity
    push_cast
    rw [← sub_div, abs_div, abs_of_pos hR, div_le_iff₀ hR, abs_le]
    constructor <;> nlinarith
  have hmaps : ∀ p ∈ Finset.range n ×ˢ Finset.range n,
      φ p ∈ S.filter fun z => y - emb R z ∈ Bk k := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have hmem : y - emb R (φ p) ∈ Bk k := by
      rw [MO_eq]
      refine ⟨?_, ?_, ?_⟩
      · have e1 : (y - emb R (φ p)).1.re
            = (L1 + eta k * R / 2) / R - (((a0 : ℤ) + M * (c1 + p.1) : ℤ) : ℝ) / R := by
          show (y.1 - (φ p) / (R : ℂ)).re = _
          simp only [hφ, hL1, Complex.sub_re, Complex.div_ofReal_re, Complex.add_re,
            Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.intCast_im,
            Complex.I_im, mul_one, sub_self, add_zero]
          field_simp; ring
        rw [e1]; exact key L1 0 a0 p.1 hp.1 (by simp)
      · have e1 : (y - emb R (φ p)).1.im
            = (L2 + eta k * R / 2) / R - (((b0 : ℤ) + M * (c2 + p.2) : ℤ) : ℝ) / R := by
          show (y.1 - (φ p) / (R : ℂ)).im = _
          simp only [hφ, hL2, Complex.sub_im, Complex.div_ofReal_im, Complex.add_im,
            Complex.intCast_re, Complex.mul_im, Complex.I_re, mul_zero, Complex.intCast_im,
            Complex.I_im, mul_one, zero_add, add_zero]
          field_simp; ring
        rw [e1]; exact key L2 0 b0 p.2 hp.2 (by simp)
      · obtain ⟨u, hu⟩ := hab
        refine ⟨u - dg (c1 + p.1) (c2 + p.2), ?_⟩
        show M • (u - dg (c1 + p.1) (c2 + p.2)) = y.2 - diag (φ p)
        simp only [hφ]
        rw [diag_gauss, smul_sub]
        simp only at hu
        rw [hu, nsmul_dg, ← dg_add]; abel
    rw [Finset.mem_filter]
    exact ⟨hS _ _ hmem, hmem⟩
  have hinj : Set.InjOn φ (↑(Finset.range n ×ˢ Finset.range n) : Set (ℕ × ℕ)) := by
    intro p _ q _ hpq
    have h1 := congrArg Complex.re hpq
    have h2 := congrArg Complex.im hpq
    simp only [hφ, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.intCast_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at h1 h2
    have h1' : (a0 : ℤ) + M * (c1 + p.1) = (a0 : ℤ) + M * (c1 + q.1) := by exact_mod_cast h1
    have h2' : (b0 : ℤ) + M * (c2 + p.2) = (b0 : ℤ) + M * (c2 + q.2) := by exact_mod_cast h2
    have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    have e1 : (p.1 : ℤ) = q.1 := by
      have := mul_left_cancel₀ hMz (add_left_cancel h1'); linarith
    have e2 : (p.2 : ℤ) = q.2 := by
      have := mul_left_cancel₀ hMz (add_left_cancel h2'); linarith
    exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)
  have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Finset.card_product, Finset.card_range] at hcard
  calc (n : ℝ) ^ 2 = ((n * n : ℕ) : ℝ) := by push_cast; ring
    _ ≤ _ := by exact_mod_cast hcard

/-- The lower bound corresponding to `sum_le_integral`. -/
theorem sum_ge_integral {R : ℝ} (hR : 0 < R) (k : ℕ) (S : Finset ℂ) {g : G → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g mG)
    {ε : ℝ} (hε : ∀ x, ∀ u ∈ Bk k, g (x + u) - ε ≤ g x)
    (hS : ∀ v, g v ≠ 0 → ∀ a b : ℤ, v - emb R ((a : ℂ) + b * Complex.I) ∈ Bk k →
      (a : ℂ) + b * Complex.I ∈ S) :
    ((⌊eta k * R / k.factorial⌋.toNat : ℝ)) ^ 2 * ∫ x, g x ∂mG - ε * (mG (Bk k)).toReal * S.card
      ≤ (mG (Bk k)).toReal * ∑ z ∈ S, g (emb R z) := by
  classical
  have hBm : MeasurableSet (Bk k) := (Bk_closed k).measurableSet
  have hBfin := Bk_fin k
  set b : ℝ := (mG (Bk k)).toReal with hb
  set h : ℂ → G → ℝ := fun z v => if v - emb R z ∈ Bk k then g v else 0 with hh
  have hset : ∀ z : ℂ, MeasurableSet {v : G | v - emb R z ∈ Bk k} := fun z =>
    (measurable_id.sub_const _) hBm
  have hhi : ∀ z, Integrable (h z) mG := by
    intro z
    have : h z = Set.indicator {v : G | v - emb R z ∈ Bk k} g := by
      funext v; simp [hh, Set.indicator]
    rw [this]; exact hgi.indicator (hset z)
  have h1 : ∀ z, ∫ v, h z v ∂mG - ε * b ≤ b * g (emb R z) := by
    intro z
    have e1 : ∫ v, h z v ∂mG = ∫ u in Bk k, g (emb R z + u) ∂mG := by
      rw [← integral_add_left_eq_self (h z) (emb R z), ← integral_indicator hBm]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp [hh, Set.indicator]
    have e2 : ∫ u in Bk k, (g (emb R z + u) - ε) ∂mG = ∫ u in Bk k, g (emb R z + u) ∂mG - ε * b := by
      rw [integral_sub ((hgi.comp_add_left _).integrableOn) (integrableOn_const hBfin.ne),
        setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    have e3 : ∫ u in Bk k, g (emb R z) ∂mG = b * g (emb R z) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
    rw [e1, ← e2, ← e3]
    refine setIntegral_mono_on
      (((hgi.comp_add_left _).integrableOn).sub (integrableOn_const hBfin.ne))
      (integrableOn_const hBfin.ne) hBm fun u hu => ?_
    exact hε _ u hu
  have h2 : ((⌊eta k * R / k.factorial⌋.toNat : ℝ)) ^ 2 * ∫ x, g x ∂mG ≤ ∑ z ∈ S, ∫ v, h z v ∂mG := by
    rw [← integral_finsetSum _ fun z _ => hhi z, ← integral_const_mul]
    refine integral_mono (hgi.const_mul _) (integrable_finsetSum _ fun z _ => hhi z) fun v => ?_
    show _ ≤ ∑ z ∈ S, h z v
    have : ∑ z ∈ S, h z v = ((S.filter fun z => v - emb R z ∈ Bk k).card : ℝ) * g v := by
      simp only [hh]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [this]
    by_cases hv : g v = 0
    · simp [hv]
    · exact mul_le_mul_of_nonneg_right (card_filter_Bk_ge hR k S v (hS v hv)) (hg0 v)
  calc _ ≤ ∑ z ∈ S, ∫ v, h z v ∂mG - ε * b * S.card := by linarith [h2]
    _ = ∑ z ∈ S, (∫ v, h z v ∂mG - ε * b) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ z ∈ S, b * g (emb R z) := Finset.sum_le_sum fun z _ => h1 z
    _ = b * ∑ z ∈ S, g (emb R z) := (Finset.mul_sum _ _ _).symm

/-- The Gaussian integers `a + bi` with `|a|, |b| ≤ ρR`. -/
def sq (R ρ : ℝ) : Finset ℂ :=
  ((Finset.Icc (-⌊ρ * R⌋) ⌊ρ * R⌋) ×ˢ (Finset.Icc (-⌊ρ * R⌋) ⌊ρ * R⌋)).image
    fun t : ℤ × ℤ => (t.1 : ℂ) + (t.2 : ℂ) * Complex.I

theorem sq_gauss {R ρ : ℝ} : ∀ z ∈ sq R ρ, z ∈ gaussLattice := by
  intro z hz
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨t.1, t.2, rfl⟩

theorem mem_sq {R ρ : ℝ} {a b : ℤ} (ha : |(a : ℝ)| ≤ ρ * R) (hb : |(b : ℝ)| ≤ ρ * R) :
    (a : ℂ) + b * Complex.I ∈ sq R ρ := by
  refine Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩
  rw [abs_le] at ha hb
  simp only [Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨?_, Int.le_floor.mpr ha.2⟩, ⟨?_, Int.le_floor.mpr hb.2⟩⟩
  · have : -a ≤ ⌊ρ * R⌋ := Int.le_floor.mpr (by push_cast; linarith [ha.1])
    omega
  · have : -b ≤ ⌊ρ * R⌋ := Int.le_floor.mpr (by push_cast; linarith [hb.1])
    omega

theorem card_sq_le {R ρ : ℝ} (h : 0 ≤ ρ * R) : ((sq R ρ).card : ℝ) ≤ (2 * (ρ * R) + 1) ^ 2 := by
  have h1 : (sq R ρ).card ≤ ((Finset.Icc (-⌊ρ * R⌋) ⌊ρ * R⌋) ×ˢ (Finset.Icc (-⌊ρ * R⌋) ⌊ρ * R⌋)).card :=
    Finset.card_image_le
  rw [Finset.card_product, Int.card_Icc] at h1
  have h0 : 0 ≤ ⌊ρ * R⌋ := Int.floor_nonneg.mpr h
  have h2 : ((⌊ρ * R⌋ + 1 - -⌊ρ * R⌋).toNat : ℝ) ≤ 2 * (ρ * R) + 1 := by
    have : (((⌊ρ * R⌋ + 1 - -⌊ρ * R⌋).toNat : ℤ) : ℝ) = 2 * (⌊ρ * R⌋ : ℝ) + 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
    have h3 : ((⌊ρ * R⌋ + 1 - -⌊ρ * R⌋).toNat : ℝ) = 2 * (⌊ρ * R⌋ : ℝ) + 1 := by exact_mod_cast this
    rw [h3]; linarith [Int.floor_le (ρ * R)]
  calc ((sq R ρ).card : ℝ)
      ≤ (((⌊ρ * R⌋ + 1 - -⌊ρ * R⌋).toNat * (⌊ρ * R⌋ + 1 - -⌊ρ * R⌋).toNat : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = ((⌊ρ * R⌋ + 1 - -⌊ρ * R⌋).toNat : ℝ) * ((⌊ρ * R⌋ + 1 - -⌊ρ * R⌋).toNat : ℝ) := by
        push_cast; ring
    _ ≤ (2 * (ρ * R) + 1) * (2 * (ρ * R) + 1) := mul_le_mul h2 h2 (by positivity) (by positivity)
    _ = _ := by ring

/-- Riemann sums over `ℤ[i]`, with an explicit error: for `g ≥ 0` supported in
`[-(ρ-1), ρ-1]² × Ô` whose oscillation over translates of `B_k` is at most `ε`,
`|R⁻² ∑_{z ∈ ℤ[i]} g(z/R, z) - ∫ g dm| ≤ 3 (M_k/(η_k R)) ∫ g + ε (2ρ + 1)²`. -/
theorem riemann_sum {R : ℝ} (hR : 1 ≤ R) (k : ℕ) {ρ : ℝ} (hρ : 1 ≤ ρ) {g : G → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g mG) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x, ∀ u ∈ Bk k, |g (x + u) - g x| ≤ ε)
    (hsupp : ∀ v, g v ≠ 0 → |v.1.re| ≤ ρ - 1 ∧ |v.1.im| ≤ ρ - 1)
    (hℓ : k.factorial / (eta k * R) ≤ 1) :
    |(R ^ 2)⁻¹ * ∑ z ∈ sq R ρ, g (emb R z) - ∫ x, g x ∂mG|
      ≤ 3 * (k.factorial / (eta k * R)) * ∫ x, g x ∂mG + ε * (2 * ρ + 1) ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hη := eta_pos k
  have hη1 := eta_le_one k
  have hM : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hI : 0 ≤ ∫ x, g x ∂mG := integral_nonneg hg0
  set t : ℝ := k.factorial / (eta k * R) with ht
  have ht0 : 0 < t := by positivity
  have hcard : (R ^ 2)⁻¹ * ((sq R ρ).card : ℝ) ≤ (2 * ρ + 1) ^ 2 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    refine (card_sq_le (by positivity)).trans ?_
    have : 2 * (ρ * R) + 1 ≤ R * (2 * ρ + 1) := by nlinarith
    calc (2 * (ρ * R) + 1) ^ 2 ≤ (R * (2 * ρ + 1)) ^ 2 := by
          exact pow_le_pow_left₀ (by positivity) this 2
      _ = _ := by ring
  -- upper bound
  have hup := lam_le_integral hR0 k (sq R ρ) sq_gauss hg0 hgi (ε := ε)
    (fun x u hu => by linarith [(abs_le.mp (hε x u hu)).1])
  -- lower bound
  have hlow := sum_ge_integral hR0 k (sq R ρ) hg0 hgi (ε := ε)
    (fun x u hu => by linarith [(abs_le.mp (hε x u hu)).2]) (by
      intro v hv a b hmem
      obtain ⟨h1, h2, -⟩ := (MO_eq k _).mp hmem
      obtain ⟨hv1, hv2⟩ := hsupp v hv
      have e1 : (v - emb R ((a : ℂ) + b * Complex.I)).1.re = v.1.re - a / R := by
        show (v.1 - ((a : ℂ) + b * Complex.I) / (R : ℂ)).re = _
        simp [Complex.div_ofReal_re]
      have e2 : (v - emb R ((a : ℂ) + b * Complex.I)).1.im = v.1.im - b / R := by
        show (v.1 - ((a : ℂ) + b * Complex.I) / (R : ℂ)).im = _
        simp [Complex.div_ofReal_im]
      rw [e1] at h1; rw [e2] at h2
      have key : ∀ (c s : ℝ), |s| ≤ ρ - 1 → |s - c / R| ≤ eta k / 2 → |c| ≤ ρ * R := by
        intro c s hs hc
        have h3 : |c / R| ≤ ρ := by
          have := abs_sub_abs_le_abs_sub (c / R) s
          rw [abs_sub_comm] at this
          linarith
        rw [abs_div, abs_of_pos hR0, div_le_iff₀ hR0] at h3
        exact h3
      exact mem_sq (key _ _ hv1 h1) (key _ _ hv2 h2))
  rw [mG_Bk_toReal] at hlow
  set n : ℝ := (⌊eta k * R / k.factorial⌋.toNat : ℝ) with hn
  set ℓ : ℝ := eta k * R / k.factorial with hℓdef
  have hℓt : ℓ * t = 1 := by rw [hℓdef, ht]; field_simp
  have hℓ1 : 1 ≤ ℓ := by nlinarith
  have hnℓ : ℓ - 1 ≤ n := by
    have h0 : 0 ≤ ⌊ℓ⌋ := Int.floor_nonneg.mpr (by linarith)
    have : ((⌊ℓ⌋.toNat : ℤ) : ℝ) = (⌊ℓ⌋ : ℝ) := by rw [Int.toNat_of_nonneg h0]
    have h2 : n = (⌊ℓ⌋ : ℝ) := by rw [hn]; exact_mod_cast this
    rw [h2]; linarith [Int.lt_floor_add_one ℓ]
  have hb : eta k ^ 2 / (k.factorial : ℝ) ^ 2 * R ^ 2 = ℓ ^ 2 := by rw [hℓdef]; field_simp
  set Sg : ℝ := ∑ z ∈ sq R ρ, g (emb R z) with hSg
  set I : ℝ := ∫ x, g x ∂mG with hIdef
  set c : ℝ := (R ^ 2)⁻¹ * ((sq R ρ).card : ℝ) with hc
  -- `ℓ² (R⁻² Sg) = b Sg`
  have hlow2 : (ℓ - 1) ^ 2 * I - ε * (ℓ ^ 2 * c) ≤ ℓ ^ 2 * ((R ^ 2)⁻¹ * Sg) := by
    have e1 : ℓ ^ 2 * ((R ^ 2)⁻¹ * Sg) = eta k ^ 2 / (k.factorial : ℝ) ^ 2 * Sg := by
      rw [← hb]; field_simp
    have e2 : ε * (ℓ ^ 2 * c) = ε * (eta k ^ 2 / (k.factorial : ℝ) ^ 2) * (sq R ρ).card := by
      rw [← hb, hc]; field_simp
    rw [e1, e2]
    have : (ℓ - 1) ^ 2 * I ≤ n ^ 2 * I :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hnℓ 2) hI
    linarith
  have hlow3 : (1 - t) ^ 2 * I - ε * c ≤ (R ^ 2)⁻¹ * Sg := by
    have hℓ2 : 0 < ℓ ^ 2 := by positivity
    have e : ℓ ^ 2 * ((1 - t) ^ 2 * I - ε * c) = (ℓ - 1) ^ 2 * I - ε * (ℓ ^ 2 * c) := by
      have : ℓ * (1 - t) = ℓ - 1 := by rw [mul_sub, hℓt, mul_one]
      rw [← this]; ring
    exact le_of_mul_le_mul_left (by rw [e]; exact hlow2) hℓ2
  have hup2 : (R ^ 2)⁻¹ * Sg ≤ (1 + t) ^ 2 * I + ε * c := hup
  have hεc : ε * c ≤ ε * (2 * ρ + 1) ^ 2 := mul_le_mul_of_nonneg_left hcard hε0
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg ht0.le hI, mul_nonneg (mul_nonneg ht0.le ht0.le) hI]
  · nlinarith [mul_nonneg ht0.le hI, mul_nonneg (mul_nonneg ht0.le (sub_nonneg.mpr hℓ)) hI]

/-! ## Continuous functions above and below the indicator of a box -/

/-- `1` on `(-∞, 0]`, `0` on `[1, ∞)`, linear in between. -/
def tent (t : ℝ) : ℝ := max 0 (min 1 (1 - t))

theorem tent_nonneg (t : ℝ) : 0 ≤ tent t := le_max_left _ _
theorem tent_le_one (t : ℝ) : tent t ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem tent_eq_one {t : ℝ} (h : t ≤ 0) : tent t = 1 := by
  unfold tent; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
theorem tent_eq_zero {t : ℝ} (h : 1 ≤ t) : tent t = 0 := by
  unfold tent; exact max_eq_left ((min_le_right _ _).trans (by linarith))
theorem tent_continuous : Continuous tent := by unfold tent; fun_prop

/-- A continuous function between the indicators of `Box a M` and `Box (a + δ) M`. -/
def tentBox (a δ : ℝ) (M : ℕ) (x : G) : ℝ :=
  tent ((|x.1.re| - a) / δ) * tent ((|x.1.im| - a) / δ) * (MO M).indicator 1 x.2

theorem tentBox_nonneg (a δ : ℝ) (M : ℕ) (x : G) : 0 ≤ tentBox a δ M x :=
  mul_nonneg (mul_nonneg (tent_nonneg _) (tent_nonneg _)) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

theorem tentBox_le_one (a δ : ℝ) (M : ℕ) (x : G) : tentBox a δ M x ≤ 1 := by
  have h3 : (MO M).indicator (1 : Ohat → ℝ) x.2 ≤ 1 := by
    by_cases h : x.2 ∈ MO M <;> simp [h]
  have h4 : (0 : ℝ) ≤ (MO M).indicator (1 : Ohat → ℝ) x.2 := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  unfold tentBox
  calc _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (tent_le_one _) (tent_le_one _) (tent_nonneg _)
        zero_le_one) h3 h4 (by norm_num)
    _ = 1 := by norm_num

theorem tentBox_of_mem {a δ : ℝ} (hδ : 0 < δ) {M : ℕ} {x : G} (hx : x ∈ Box a M) :
    tentBox a δ M x = 1 := by
  obtain ⟨h1, h2, h3⟩ := hx
  unfold tentBox
  rw [tent_eq_one (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
    tent_eq_one (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), Set.indicator_of_mem h3]
  simp

theorem tentBox_of_notMem {a δ : ℝ} (hδ : 0 < δ) {M : ℕ} {x : G} (hx : x ∉ Box (a + δ) M) :
    tentBox a δ M x = 0 := by
  unfold tentBox
  by_cases h1 : |x.1.re| ≤ a + δ
  · by_cases h2 : |x.1.im| ≤ a + δ
    · have h3 : x.2 ∉ MO M := fun h3 => hx ⟨h1, h2, h3⟩
      rw [Set.indicator_of_notMem h3, mul_zero]
    · rw [tent_eq_zero (t := (|x.1.im| - a) / δ) (by rw [le_div_iff₀ hδ]; push Not at h2; linarith)]
      simp
  · rw [tent_eq_zero (t := (|x.1.re| - a) / δ) (by rw [le_div_iff₀ hδ]; push Not at h1; linarith)]
    simp

theorem tentBox_continuous (a δ : ℝ) {M : ℕ} (hM : 1 ≤ M) : Continuous (tentBox a δ M) := by
  have h1 : Continuous ((MO M).indicator (1 : Ohat → ℝ)) :=
    IsClopen.continuous_indicator ⟨MO_isClosed M, MO_isOpen hM⟩ continuous_const
  unfold tentBox
  exact ((tent_continuous.comp (by fun_prop)).mul (tent_continuous.comp (by fun_prop))).mul
    (h1.comp continuous_snd)

theorem tentBox_compact (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (M : ℕ) : HasCompactSupport (tentBox a δ M) := by
  refine HasCompactSupport.intro (K := Metric.closedBall (0 : ℂ) (2 * (a + δ)) ×ˢ (Set.univ : Set Ohat))
    ((isCompact_closedBall _ _).prod isCompact_univ) fun x hx => ?_
  refine tentBox_of_notMem hδ fun h => hx ⟨?_, trivial⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [h.1, h.2.1])

theorem tentBox_integrable (a : ℝ) {δ : ℝ} (hδ : 0 < δ) {M : ℕ} (hM : 1 ≤ M) :
    Integrable (tentBox a δ M) mG :=
  (tentBox_continuous a δ hM).integrable_of_hasCompactSupport (tentBox_compact a hδ M)

theorem Box_fin (a : ℝ) (M : ℕ) : mG (Box a M) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall (0 : ℂ) (2 * a) ×ˢ (Set.univ : Set Ohat))
    fun x hx => ⟨?_, trivial⟩) (mG_strip_lt_top _)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [hx.1, hx.2.1])

theorem integral_tentBox_le {a δ : ℝ} (hδ : 0 < δ) {M : ℕ} (hM : 1 ≤ M) :
    ∫ x, tentBox a δ M x ∂mG ≤ (mG (Box (a + δ) M)).toReal := by
  rw [← Measure.real, ← integral_indicator_one (Box_measurable _ _)]
  refine integral_mono (tentBox_integrable a hδ hM)
    ((integrable_indicator_iff (Box_measurable _ _)).mpr (integrableOn_const (Box_fin _ _).ne)) fun x => ?_
  by_cases hx : x ∈ Box (a + δ) M
  · rw [Set.indicator_of_mem hx]; exact tentBox_le_one _ _ _ _
  · rw [tentBox_of_notMem hδ hx, Set.indicator_of_notMem hx]

theorem le_integral_tentBox {a δ : ℝ} (hδ : 0 < δ) {M : ℕ} (hM : 1 ≤ M) :
    (mG (Box a M)).toReal ≤ ∫ x, tentBox a δ M x ∂mG := by
  rw [← Measure.real, ← integral_indicator_one (Box_measurable _ _)]
  refine integral_mono
    ((integrable_indicator_iff (Box_measurable _ _)).mpr (integrableOn_const (Box_fin _ _).ne))
    (tentBox_integrable a hδ hM) fun x => ?_
  by_cases hx : x ∈ Box a M
  · rw [Set.indicator_of_mem hx, tentBox_of_mem hδ hx]; rfl
  · rw [Set.indicator_of_notMem hx]; exact tentBox_nonneg _ _ _ _

end

end ArithmeticRigidity.PartII.MainProof
