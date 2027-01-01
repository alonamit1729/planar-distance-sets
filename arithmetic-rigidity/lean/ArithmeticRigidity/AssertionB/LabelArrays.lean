/-
The label arrays of test 2 of Section 15.2 of Price's manuscript (Hexagon 2612.03581v1): the
arrays on products of residue fields to which test 2 applies Lemma 14.1, their correlations and
their bounds.

Section 15.2, test 2: "The fields have distinct characteristics in `[R, R^{1.1}]`. Use `a = 1_D`,
`a′ = 1_E` on their product, indexing the target coordinates according to the input. For each
proper `J ⊊ [m]` the marginal sums satisfy
  `‖a_J‖_∞, ‖a′_J‖_∞ ≤ rS^C/q_J,`                                                      (15.7)
where `q_J` is the prime product on `J`. This follows from (15.1) there and the minimum mass `1/r`
per label. In particular `r ≥ RS^{−C}`. Set `M_I(ρ) = ⟨ρ_I a_I, a′_I⟩` for the marginal
correlation in Section 14, distinct from the line counts in (15.6). ... Use Section 14 on `I` with
arrays `a_I/q_{I^c}`, `a′_I/q_{I^c}` and size parameter `r′ = r/q_{I^c} = q_IR^{o(1)}`. The
supremum bound follows from (15.7) on `I` and the two marginal bounds follow from (15.7) with the
same division. The size parameter lies between `R^{0.8}` and `R^{2|I|}`. All correlations scale
by `q_{I^c}^{−2}`, so the lemma applies. ... Use the lines compatible in that projection. Each
projected map uses at most `n²S^C/q_I` lines by (15.1) on `I`."

THIS FILE (Claude), in the unrestricted range `S = L = log 2n`, `C = 10⁷`, `T = L^C`:
* `finite_resFld`: the residue fields are finite, so Lemma 14.1 (`AffineCorrelations.lean`)
  applies to them.
* `labs`, `labArr`, `rmaps`: the labels of a class at the places of `I` (in the coordinate `e 𝔭`
  at `𝔭`), the array of a family of classes (the number of classes with given labels: `1_D` for
  the classes of a mass range, whose labels are distinct, `labs_injOn`), and the reduced maps of a
  motion at the places of `I`; `sum_filter_labArr`, `corr_labArr`: the marginal sums and the
  correlations of arrays count classes and pairs of classes.
* `pairsAt`, `corr_labArr_eq`: the pairs of a source and a target class whose labels the reduced
  maps match at the places of `I`; their number is the correlation `M_I(ρ)` of the arrays.
  `rangeHits_le_pairsAt`: the count `m` of (15.5) is at most `M_J(ρ)`;
  `card_pairsAt_le_left`, `card_pairsAt_le_right`: `M_J(ρ)` is at most the number of source and
  the number of target classes.
* `projLines_eq_lines`, `card_projLines_le_of_classes`: the lines of the projection to `I` depend
  on the reduced maps on `I` only, and there are at most `|W|t` of them when the target classes
  at `I` have at most `t` points (the manuscript's `n²S^C/q_I`).
* `charProd`: the prime product `q_I`; `charProd_lt_sqrt`, `listThr_of_lt`: on the proper
  sublists, where test 2 holds, `q_I < √n` and the threshold of (15.1) is `nL^C/q_I`.
* `scArr`, `corr_scArr`: the arrays divided by `q_{J∖I}`; their correlations scale by
  `q_{J∖I}^{−2}`.
* `card_mul_prod_le`: **(15.7)** in product form; `charProd_le_of_range`: the minimum mass per
  label, `q_{I'} ≤ rL^C` (so `r ≥ RS^{−C}`); `corrBounds_scArr`: **the bounds (14.1)** for the
  divided arrays with the size parameter `r/q_{J∖I}` and the loss `X`, when `rL^C ≤ Xq_J` and
  `L^C ≤ X`.
* `card_pairsAt_mul_le`: `M_I(ρ)·n ≤ |source|·r₂t` when the target classes at `I` have at most
  `t` points.
* `exists_minimal_subset`, `sum_biUnion_le_of_nonneg`, `sums_le_of_card`: an inclusion-minimal
  sublist with a property, a sum over a union, and the line sums of at most `M` line sets of at
  most `B` lines each.
-/
import ArithmeticRigidity.AssertionB.AffineCorrelations
import ArithmeticRigidity.AssertionB.TestOneCount

open Finset NumberField IsDedekindDomain Filter

namespace ArithmeticRigidity.AssertionB

section Fields

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- A residue field of a valuation subring equal to the localization at `𝔭` is finite: it is
`𝓞 K/𝔭`. -/
theorem finite_residueField_of_eq (𝔭 : HeightOneSpectrum (𝓞 K)) (S : ValuationSubring K)
    (hS : HeightOneSpectrum.valuationSubringAtPrime K 𝔭 = S) :
    Finite (IsLocalRing.ResidueField S) := by
  subst hS
  have h1 : Finite (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ 𝔭.ne_bot
  have : 𝔭.asIdeal.IsMaximal := 𝔭.isPrime.isMaximal 𝔭.ne_bot
  exact Finite.of_equiv _
    (IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔭.asIdeal
      (HeightOneSpectrum.valuationSubringAtPrime K 𝔭)).toEquiv

/-- **The residue fields are finite**. -/
instance finite_resFld (𝔭 : HeightOneSpectrum (𝓞 K)) : Finite (resFld 𝔭) :=
  finite_residueField_of_eq 𝔭 _ (HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring 𝔭)

noncomputable instance (𝔭 : HeightOneSpectrum (𝓞 K)) : Fintype (resFld 𝔭) := Fintype.ofFinite _

end Fields

section Arrays

variable {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K)
  (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)

open scoped Classical in
/-- The labels of a class at the places of `I`, in the coordinate `e 𝔭` at `𝔭`. -/
noncomputable def labs (I : Finset (HeightOneSpectrum (𝓞 K)))
    (e : HeightOneSpectrum (𝓞 K) → Fin 2) (C : Finset K) : ∀ 𝔭 : I, resFld 𝔭.1 :=
  fun 𝔭 => clsLab hK a z₀ 𝔭.1 (e 𝔭.1) C

open scoped Classical in
/-- The array of a family of classes at the places of `I`: the number of classes with given
labels. -/
noncomputable def labArr (I : Finset (HeightOneSpectrum (𝓞 K)))
    (e : HeightOneSpectrum (𝓞 K) → Fin 2) (𝒞 : Finset (Finset K)) (w : ∀ 𝔭 : I, resFld 𝔭.1) :
    ℝ :=
  #(𝒞.filter fun C => labs hK a z₀ I e C = w)

/-- The reduced maps of a motion at the places of `I`, from the coordinate `e 𝔭`. -/
noncomputable def rmaps (I : Finset (HeightOneSpectrum (𝓞 K)))
    (e : HeightOneSpectrum (𝓞 K) → Fin 2) (ε : Fin 2) (g : K × K) :
    ∀ 𝔭 : I, resFld 𝔭.1 × resFld 𝔭.1 :=
  fun 𝔭 => rmap hK a z₀ 𝔭.1 (e 𝔭.1) ε g

variable {hK a z₀}

open scoped Classical in
/-- Sums against the array are sums over the classes. -/
theorem sum_labArr_mul (I : Finset (HeightOneSpectrum (𝓞 K)))
    (e : HeightOneSpectrum (𝓞 K) → Fin 2) (𝒞 : Finset (Finset K))
    (f : (∀ 𝔭 : I, resFld 𝔭.1) → ℝ) :
    ∑ w, labArr hK a z₀ I e 𝒞 w * f w = ∑ C ∈ 𝒞, f (labs hK a z₀ I e C) := by
  rw [← sum_fiberwise' 𝒞 (labs hK a z₀ I e) f]
  refine sum_congr rfl fun w _ => ?_
  unfold labArr
  rw [sum_const, nsmul_eq_mul]

open scoped Classical in
/-- **The marginal sums of the array** count the classes whose labels satisfy the condition. -/
theorem sum_filter_labArr (I : Finset (HeightOneSpectrum (𝓞 K)))
    (e : HeightOneSpectrum (𝓞 K) → Fin 2) (𝒞 : Finset (Finset K))
    (P : (∀ 𝔭 : I, resFld 𝔭.1) → Prop) [DecidablePred P] :
    ∑ w ∈ univ.filter P, labArr hK a z₀ I e 𝒞 w = #(𝒞.filter fun C => P (labs hK a z₀ I e C)) := by
  rw [sum_filter]
  have h := sum_labArr_mul (hK := hK) (a := a) (z₀ := z₀) I e 𝒞 fun w => if P w then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h, card_filter]
  push_cast
  rfl

open scoped Classical in
/-- The total mass of the array is the number of classes. -/
theorem sum_labArr (I : Finset (HeightOneSpectrum (𝓞 K))) (e : HeightOneSpectrum (𝓞 K) → Fin 2)
    (𝒞 : Finset (Finset K)) : ∑ w, labArr hK a z₀ I e 𝒞 w = #𝒞 := by
  have h := sum_labArr_mul (hK := hK) (a := a) (z₀ := z₀) I e 𝒞 fun _ => 1
  simp only [mul_one, sum_const, nsmul_eq_mul, mul_one] at h
  exact h

open scoped Classical in
/-- **The correlations of the arrays** count the pairs of classes whose labels correspond. -/
theorem corr_labArr (I : Finset (HeightOneSpectrum (𝓞 K))) (e e' : HeightOneSpectrum (𝓞 K) → Fin 2)
    (𝒞 𝒯 : Finset (Finset K)) (J : Finset I) (σ : ∀ 𝔭 : I, resFld 𝔭.1 × resFld 𝔭.1) :
    corr J σ (labArr hK a z₀ I e 𝒞) (labArr hK a z₀ I e' 𝒯) =
      #((𝒞 ×ˢ 𝒯).filter fun m => ∀ 𝔭 ∈ J, (σ 𝔭).1 * labs hK a z₀ I e m.1 𝔭 + (σ 𝔭).2 =
        labs hK a z₀ I e' m.2 𝔭) := by
  unfold corr
  have h1 : ∀ x, ∑ y, (if ∀ 𝔭 ∈ J, (σ 𝔭).1 * x 𝔭 + (σ 𝔭).2 = y 𝔭 then
      labArr hK a z₀ I e 𝒞 x * labArr hK a z₀ I e' 𝒯 y else 0) =
      labArr hK a z₀ I e 𝒞 x * #(𝒯.filter fun T => ∀ 𝔭 ∈ J,
        (σ 𝔭).1 * x 𝔭 + (σ 𝔭).2 = labs hK a z₀ I e' T 𝔭) := by
    intro x
    have h := sum_labArr_mul (hK := hK) (a := a) (z₀ := z₀) I e' 𝒯
      fun y => if ∀ 𝔭 ∈ J, (σ 𝔭).1 * x 𝔭 + (σ 𝔭).2 = y 𝔭 then labArr hK a z₀ I e 𝒞 x else 0
    rw [card_filter]
    push_cast
    rw [mul_sum]
    simp only [mul_ite, mul_one, mul_zero] at h ⊢
    rw [← h]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  simp only [h1]
  rw [sum_labArr_mul (hK := hK) (a := a) (z₀ := z₀) I e 𝒞
    fun x => (#(𝒯.filter fun T => ∀ 𝔭 ∈ J, (σ 𝔭).1 * x 𝔭 + (σ 𝔭).2 =
      labs hK a z₀ I e' T 𝔭) : ℝ)]
  rw [card_filter, sum_product]
  push_cast
  refine sum_congr rfl fun C _ => ?_
  rw [card_filter]
  push_cast
  rfl

end Arrays

section Classes

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

omit [NumberField K] in
/-- The target partition of test 2 changes each coordinate by the orientation. -/
theorem zshift_graphZ (ε : Fin 2) (J : Finset (HeightOneSpectrum (𝓞 K)))
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) :
    zshift ε (graphZ J c) = graphZ J (fun 𝔭 => c 𝔭 + ε) := by
  ext q
  rw [mem_zshift, mem_graphZ, mem_graphZ]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have h3 := congrArg (· + ε) h2
    simp only [fin_two_add_add] at h3
    exact h3
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simp only
    rw [h2, fin_two_add_add]

open scoped Classical in
/-- The labels of a class at the places of `I ⊆ J` are those of each of its points. -/
theorem labs_eq {W : Finset K} {J I : Finset (HeightOneSpectrum (𝓞 K))} (hIJ : I ⊆ J)
    {e : HeightOneSpectrum (𝓞 K) → Fin 2} (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0)
    (hW : ∀ x ∈ W, ∀ 𝔭 ∈ J, ∀ c, NInt hK a z₀ 𝔭 c x) {C : Finset K}
    (hC : C ∈ zclasses hK a W (graphZ J e)) {x : K} (hx : x ∈ C) (𝔭 : I) :
    labs hK a z₀ I e C 𝔭 = lab hK a z₀ 𝔭.1 (e 𝔭.1) x :=
  clsLab_eq (mem_graphZ.2 ⟨hIJ 𝔭.2, rfl⟩) (ha _ (hIJ 𝔭.2) _)
    (fun y hy => hW y hy _ (hIJ 𝔭.2) _) hC hx

open scoped Classical in
/-- **Distinct classes of the partition of the whole list have distinct labels.** -/
theorem labs_injOn {W : Finset K} {J : Finset (HeightOneSpectrum (𝓞 K))}
    {e : HeightOneSpectrum (𝓞 K) → Fin 2} (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0)
    (hW : ∀ x ∈ W, ∀ 𝔭 ∈ J, ∀ c, NInt hK a z₀ 𝔭 c x) {C C' : Finset K}
    (hC : C ∈ zclasses hK a W (graphZ J e)) (hC' : C' ∈ zclasses hK a W (graphZ J e))
    (h : labs hK a z₀ J e C = labs hK a z₀ J e C') : C = C' := by
  have haZ : ∀ q ∈ graphZ J e, a q.1 q.2 ≠ 0 := fun q hq => ha _ (mem_graphZ.1 hq).1 _
  obtain ⟨x, hx⟩ := nonempty_of_mem_zclasses haZ hC
  obtain ⟨x', hx'⟩ := nonempty_of_mem_zclasses haZ hC'
  have hxW := mem_of_mem_zclasses hC hx
  have hx'W := mem_of_mem_zclasses hC' hx'
  have hZ : ∀ q ∈ graphZ J e, SameRes hK a q.1 q.2 x x' := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := mem_graphZ.1 hq
    have hl := congrFun h ⟨q.1, hq1⟩
    rw [labs_eq subset_rfl ha hW hC hx, labs_eq subset_rfl ha hW hC' hx'] at hl
    rw [hq2]
    exact (lab_eq_lab_iff (ha _ hq1 _) (hW x hxW _ hq1 _) (hW x' hx'W _ hq1 _)).1 hl
  rw [eq_zcls_of_mem_zclasses hC hx, eq_zcls_of_mem_zclasses hC' hx', zcls_eq_of_sameRes hZ]

/-- **(15.7): the classes of a mass range with the same labels at the places of `I'`** number at
most `rt/n` when the classes of `W` for those coordinates have at most `t` points: they are
disjoint, lie in one such class and have more than `n/r` points each. -/
theorem card_mul_le_of_labs {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {I' : Finset (HeightOneSpectrum (𝓞 K))} {e : HeightOneSpectrum (𝓞 K) → Fin 2}
    (hZ : ∀ 𝔭 ∈ I', (𝔭, e 𝔭) ∈ Z) (ha : ∀ q ∈ Z, a q.1 q.2 ≠ 0)
    (hW : ∀ x ∈ W, ∀ 𝔭 ∈ I', NInt hK a z₀ 𝔭 (e 𝔭) x) {mh : ℝ} {n : ℕ} {r t : ℝ} (hr : 0 ≤ r)
    (ht0 : 0 ≤ t) (ht : ∀ x ∈ W, (#(zcls hK a W (graphZ I' e) x) : ℝ) ≤ t)
    {𝒞 : Finset (Finset K)} (h𝒞 : 𝒞 ⊆ massRange hK a W Z mh n r)
    (hsame : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, ∀ 𝔭 ∈ I',
      clsLab hK a z₀ 𝔭 (e 𝔭) C = clsLab hK a z₀ 𝔭 (e 𝔭) C') :
    (#𝒞 : ℝ) * n ≤ r * t := by
  rcases 𝒞.eq_empty_or_nonempty with h0 | ⟨C₀, hC₀⟩
  · rw [h0, card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg hr ht0
  have hz : 𝒞 ⊆ zclasses hK a W Z := h𝒞.trans (massRange_subset W Z mh n r)
  obtain ⟨x₀, hx₀⟩ := nonempty_of_mem_zclasses ha (hz hC₀)
  have hx₀W : x₀ ∈ W := mem_of_mem_zclasses (hz hC₀) hx₀
  have hsub : 𝒞.biUnion id ⊆ zcls hK a W (graphZ I' e) x₀ := by
    refine biUnion_subset.2 fun C hC => ?_
    intro y hy
    have hyW : y ∈ W := mem_of_mem_zclasses (hz hC) hy
    refine mem_zcls.2 ⟨hyW, fun q hq => ?_⟩
    obtain ⟨hq1, hq2⟩ := mem_graphZ.1 hq
    rw [hq2]
    have hl := hsame C₀ hC₀ C hC q.1 hq1
    rw [clsLab_eq (hZ _ hq1) (ha _ (hZ _ hq1)) (fun x hx => hW x hx _ hq1) (hz hC₀) hx₀,
      clsLab_eq (hZ _ hq1) (ha _ (hZ _ hq1)) (fun x hx => hW x hx _ hq1) (hz hC) hy] at hl
    exact (lab_eq_lab_iff (ha _ (hZ _ hq1)) (hW x₀ hx₀W _ hq1) (hW y hyW _ hq1)).1 hl
  have hdisj : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → Disjoint (id C) (id C') := fun C hC C' hC' hne =>
    pairwiseDisjoint_zclasses W _ (hz hC) (hz hC') hne
  have hcard : ∑ C ∈ 𝒞, #C ≤ #(zcls hK a W (graphZ I' e) x₀) := by
    have h := card_biUnion hdisj
    simp only [id] at h
    rw [← h]
    exact card_le_card hsub
  have hlow : ∀ C ∈ 𝒞, (n : ℝ) ≤ r * #C := fun C hC => (mem_massRange.1 (h𝒞 hC)).2.2.1.le
  calc (#𝒞 : ℝ) * n = ∑ C ∈ 𝒞, (n : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ C ∈ 𝒞, r * #C := sum_le_sum hlow
    _ = r * ∑ C ∈ 𝒞, (#C : ℝ) := by rw [mul_sum]
    _ ≤ r * t := by
        refine mul_le_mul_of_nonneg_left ?_ hr
        calc ∑ C ∈ 𝒞, (#C : ℝ) ≤ #(zcls hK a W (graphZ I' e) x₀) := by exact_mod_cast hcard
          _ ≤ t := ht x₀ hx₀W

end Classes

section Motions

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

variable (hK a z₀) in
/-- **The pairs of classes counted by `M_I` in Section 15.2**: a class of the source range and a
class of the target range whose labels at the places of `I` correspond under the reduced maps of
the motion `g`. -/
noncomputable def pairsAt (W : Finset K) (J I : Finset (HeightOneSpectrum (𝓞 K)))
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) (ε : Fin 2) (mh : ℝ) (n : ℕ) (r₁ r₂ : ℝ)
    (g : K × K) : Finset (Finset K × Finset K) :=
  ((massRange hK a W (graphZ J c) mh n r₁) ×ˢ
      (massRange hK a W (zshift ε (graphZ J c)) mh n r₂)).filter fun m =>
    ∀ 𝔭 ∈ I, (rmap hK a z₀ 𝔭 (c 𝔭) ε g).1 * clsLab hK a z₀ 𝔭 (c 𝔭) m.1 +
      (rmap hK a z₀ 𝔭 (c 𝔭) ε g).2 = clsLab hK a z₀ 𝔭 (c 𝔭 + ε) m.2

theorem pairsAt_subset {W : Finset K} {J I I' : Finset (HeightOneSpectrum (𝓞 K))}
    {c : HeightOneSpectrum (𝓞 K) → Fin 2} {ε : Fin 2} {mh : ℝ} {n : ℕ} {r₁ r₂ : ℝ}
    {g : K × K} (h : I' ⊆ I) :
    pairsAt hK a z₀ W J I c ε mh n r₁ r₂ g ⊆ pairsAt hK a z₀ W J I' c ε mh n r₁ r₂ g :=
  fun m hm => by
    unfold pairsAt at hm ⊢
    rw [mem_filter] at hm ⊢
    exact ⟨hm.1, fun 𝔭 h𝔭 => hm.2 𝔭 (h h𝔭)⟩

open scoped Classical in
/-- **The correlations of the label arrays are the counts `M_I`**: for `J'` a set of places of
`I`, the correlation of the arrays of the two ranges at the places of `I` under the reduced maps
of `g` counts the pairs of classes with corresponding labels at the places of `J'`. -/
theorem corr_labArr_eq (W : Finset K) (J I : Finset (HeightOneSpectrum (𝓞 K)))
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) (ε : Fin 2) (mh : ℝ) (n : ℕ) (r₁ r₂ : ℝ)
    (g : K × K) (J' : Finset I) :
    corr J' (rmaps hK a z₀ I c ε g)
        (labArr hK a z₀ I c (massRange hK a W (graphZ J c) mh n r₁))
        (labArr hK a z₀ I (fun 𝔭 => c 𝔭 + ε) (massRange hK a W (zshift ε (graphZ J c)) mh n r₂)) =
      #(pairsAt hK a z₀ W J (J'.map (Function.Embedding.subtype _)) c ε mh n r₁ r₂ g) := by
  rw [corr_labArr]
  unfold pairsAt
  congr 2
  ext m
  rw [mem_filter, mem_filter]
  simp only [forall_mem_map, Function.Embedding.coe_subtype]
  exact Iff.rfl

/-- **The count `m` of (15.5) is at most `M_J`** (the multi-place form of
`rangeHits_le_incidences`): each class of the source range with a match into the target range
gives a pair of classes whose labels correspond at every place of the list. -/
theorem rangeHits_le_pairsAt {W : Finset K} {J : Finset (HeightOneSpectrum (𝓞 K))}
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) (ε : Fin 2) (mh : ℝ) (n : ℕ) (r₁ r₂ : ℝ)
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) (hW : ∀ x ∈ W, ∀ 𝔭 ∈ J, ∀ c, NInt hK a z₀ 𝔭 c x)
    {g : K × K} (hu : ‖(g.1 : ℂ)‖ = 1) (hun : ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1)
    (hτ : ∀ 𝔭 ∈ J, 𝔭.valuation K (rshift hK a z₀ 𝔭 (c 𝔭) ε g) ≤ 1) :
    rangeHits hK a W (graphZ J c) ε mh n r₁ r₂ g ≤
      #(pairsAt hK a z₀ W J J c ε mh n r₁ r₂ g) := by
  unfold rangeHits
  refine le_trans (card_le_card ?_) (card_image_le (f := Prod.fst))
  intro C hC
  obtain ⟨hCm, h2⟩ := mem_filter.1 hC
  have hCz := massRange_subset W _ mh n r₁ hCm
  obtain ⟨x, hx⟩ := card_pos.1 (lt_of_lt_of_le (by norm_num) h2)
  obtain ⟨hxC, hgx⟩ := mem_ointo.1 hx
  obtain ⟨T, hT, hgxT⟩ := mem_biUnion.1 hgx
  have hTz := massRange_subset W _ mh n r₂ hT
  have hxW : x ∈ W := mem_of_mem_zclasses hCz hxC
  have hgxW : g.1 * coordHom hK ε x + g.2 ∈ W := mem_of_mem_zclasses hTz hgxT
  refine mem_image.2 ⟨(C, T), ?_, rfl⟩
  unfold pairsAt
  refine mem_filter.2 ⟨mem_product.2 ⟨hCm, hT⟩, fun 𝔭 h𝔭 => ?_⟩
  have hq : (𝔭, c 𝔭) ∈ graphZ J c := mem_graphZ.2 ⟨h𝔭, rfl⟩
  have hq' : (𝔭, c 𝔭 + ε) ∈ zshift ε (graphZ J c) := by
    rw [zshift_graphZ]
    exact mem_graphZ.2 ⟨h𝔭, rfl⟩
  have hWe : ∀ y ∈ W, NInt hK a z₀ 𝔭 (c 𝔭) y := fun y hy => hW y hy 𝔭 h𝔭 _
  have hWe' : ∀ y ∈ W, NInt hK a z₀ 𝔭 (c 𝔭 + ε) y := fun y hy => hW y hy 𝔭 h𝔭 _
  have ha𝔭 : ∀ c, a 𝔭 c ≠ 0 := ha 𝔭 h𝔭
  rw [clsLab_eq hq (ha𝔭 _) hWe hCz hxC, clsLab_eq hq' (ha𝔭 _) hWe' hTz hgxT]
  exact (sameRes_iff_rmap ha𝔭 hu (hun 𝔭 h𝔭) (hτ 𝔭 h𝔭) (hWe x hxW) (hWe' _ hgxW)).1
    (sameRes_self (ha𝔭 _) _)

open scoped Classical in
/-- **`M_J` is at most the number of source classes**: at most one target class has given labels
at every place of the list. -/
theorem card_pairsAt_le_left {W : Finset K} {J : Finset (HeightOneSpectrum (𝓞 K))}
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) (ε : Fin 2) (mh : ℝ) (n : ℕ) (r₁ r₂ : ℝ)
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) (hW : ∀ x ∈ W, ∀ 𝔭 ∈ J, ∀ c, NInt hK a z₀ 𝔭 c x)
    (g : K × K) :
    #(pairsAt hK a z₀ W J J c ε mh n r₁ r₂ g) ≤ #(massRange hK a W (graphZ J c) mh n r₁) := by
  refine card_le_card_of_injOn Prod.fst (fun m hm => ?_) ?_
  · unfold pairsAt at hm
    exact (mem_product.1 (mem_filter.1 hm).1).1
  · intro m hm m' hm' h
    unfold pairsAt at hm hm'
    obtain ⟨hp, hc⟩ := mem_filter.1 hm
    obtain ⟨hp', hc'⟩ := mem_filter.1 hm'
    have hT := massRange_subset W _ mh n r₂ (mem_product.1 hp).2
    have hT' := massRange_subset W _ mh n r₂ (mem_product.1 hp').2
    rw [zshift_graphZ] at hT hT'
    have h2 : m.2 = m'.2 := by
      refine labs_injOn (e := fun 𝔭 => c 𝔭 + ε) ha hW hT hT' (funext fun 𝔭 => ?_)
      have e1 := hc 𝔭.1 𝔭.2
      have e2 := hc' 𝔭.1 𝔭.2
      rw [h] at e1
      exact e1.symm.trans e2
    exact Prod.ext h h2

open scoped Classical in
/-- **`M_J` is at most the number of target classes**: the reduced maps are injective (nonzero
slopes), and at most one source class has given labels at every place of the list. -/
theorem card_pairsAt_le_right {W : Finset K} {J : Finset (HeightOneSpectrum (𝓞 K))}
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) (ε : Fin 2) (mh : ℝ) (n : ℕ) (r₁ r₂ : ℝ)
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) (hW : ∀ x ∈ W, ∀ 𝔭 ∈ J, ∀ c, NInt hK a z₀ 𝔭 c x)
    {g : K × K} (hu : ‖(g.1 : ℂ)‖ = 1) (hun : ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1) :
    #(pairsAt hK a z₀ W J J c ε mh n r₁ r₂ g) ≤
      #(massRange hK a W (zshift ε (graphZ J c)) mh n r₂) := by
  refine card_le_card_of_injOn Prod.snd (fun m hm => ?_) ?_
  · unfold pairsAt at hm
    exact (mem_product.1 (mem_filter.1 hm).1).2
  · intro m hm m' hm' h
    unfold pairsAt at hm hm'
    obtain ⟨hp, hc⟩ := mem_filter.1 hm
    obtain ⟨hp', hc'⟩ := mem_filter.1 hm'
    have hC := massRange_subset W _ mh n r₁ (mem_product.1 hp).1
    have hC' := massRange_subset W _ mh n r₁ (mem_product.1 hp').1
    have h1 : m.1 = m'.1 := by
      refine labs_injOn (e := c) ha hW hC hC' (funext fun 𝔭 => ?_)
      have e1 := hc 𝔭.1 𝔭.2
      have e2 := hc' 𝔭.1 𝔭.2
      rw [h] at e1
      have hμ := rmap_fst_ne_zero (hK := hK) (z₀ := z₀) (ha 𝔭.1 𝔭.2) (c 𝔭.1) hu (hun 𝔭.1 𝔭.2)
      have e3 := e1.trans e2.symm
      exact mul_left_cancel₀ hμ (add_right_cancel e3)
    exact Prod.ext h1 h

/-- **The lines of a unit motion in the projection to the places of `I`**: the pairs of points of
the two ranges whose labels at the places of `I` correspond under the reduced maps. So motions with
the same reduced maps at the places of `I` have the same lines. -/
theorem projLines_eq_lines {W : Finset K} {J I : Finset (HeightOneSpectrum (𝓞 K))}
    (hIJ : I ⊆ J) (c : HeightOneSpectrum (𝓞 K) → Fin 2) (ε : Fin 2) (mh : ℝ) (n : ℕ)
    (r₁ r₂ : ℝ) (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0)
    (hW : ∀ x ∈ W, ∀ 𝔭 ∈ J, ∀ c, NInt hK a z₀ 𝔭 c x) {g : K × K} (hu : ‖(g.1 : ℂ)‖ = 1)
    (hun : ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1)
    (hτ : ∀ 𝔭 ∈ J, 𝔭.valuation K (rshift hK a z₀ 𝔭 (c 𝔭) ε g) ≤ 1) :
    projLines hK a W (graphZ J c) ε mh n r₁ r₂ (zshift ε (graphZ I c)) g =
      (((massRange hK a W (graphZ J c) mh n r₁).biUnion id) ×ˢ
        ((massRange hK a W (zshift ε (graphZ J c)) mh n r₂).biUnion id)).filter fun m =>
        ∀ 𝔭 : I, (rmaps hK a z₀ I c ε g 𝔭).1 * lab hK a z₀ 𝔭.1 (c 𝔭.1) m.1 +
          (rmaps hK a z₀ I c ε g 𝔭).2 = lab hK a z₀ 𝔭.1 (c 𝔭.1 + ε) m.2 := by
  unfold projLines
  refine filter_congr fun m hm => ?_
  obtain ⟨h1, h2⟩ := mem_product.1 hm
  have hx := biUnion_massRange_subset W _ mh n r₁ h1
  have hy := biUnion_massRange_subset W _ mh n r₂ h2
  rw [zshift_graphZ]
  constructor
  · intro h 𝔭
    have h𝔭 := hIJ 𝔭.2
    exact (sameRes_iff_rmap (ha _ h𝔭) hu (hun _ h𝔭) (hτ _ h𝔭) (hW _ hx _ h𝔭 _)
      (hW _ hy _ h𝔭 _)).1 (h (𝔭.1, c 𝔭.1 + ε) (mem_graphZ.2 ⟨𝔭.2, rfl⟩))
  · intro h q hq
    obtain ⟨hq1, hq2⟩ := mem_graphZ.1 hq
    have h𝔭 := hIJ hq1
    rw [hq2]
    exact (sameRes_iff_rmap (ha _ h𝔭) hu (hun _ h𝔭) (hτ _ h𝔭) (hW _ hx _ h𝔭 _)
      (hW _ hy _ h𝔭 _)).2 (h ⟨q.1, hq1⟩)

/-- **The lines of a projection are at most `|W|t`** when the target classes of `W` at the places
of `I` have at most `t` points: the partners of each point lie in one such class. -/
theorem card_projLines_le_of_classes {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {I : Finset (HeightOneSpectrum (𝓞 K))} (c : HeightOneSpectrum (𝓞 K) → Fin 2) (ε : Fin 2)
    (mh : ℝ) (n : ℕ) (r₁ r₂ : ℝ) (g : K × K) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ x ∈ W, (#(zcls hK a W (graphZ I (fun 𝔭 => c 𝔭 + ε)) x) : ℝ) ≤ t) :
    (#(projLines hK a W Z ε mh n r₁ r₂ (zshift ε (graphZ I c)) g) : ℝ) ≤ #W * t := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = projLines hK a W Z ε mh n r₁ r₂ (zshift ε (graphZ I c)) g :=
    ⟨_, rfl⟩
  rw [← hΛ]
  have hsub : Λ ⊆ W ×ˢ W := hΛ ▸ projLines_subset W Z ε mh n r₁ r₂ _ g
  have hfib : #Λ = ∑ x ∈ W, #(Λ.filter fun m => m.1 = x) :=
    card_eq_sum_card_fiberwise fun m hm => (mem_product.1 (hsub hm)).1
  have hx : ∀ x ∈ W, (#(Λ.filter fun m => m.1 = x) : ℝ) ≤ t := by
    intro x _
    rcases (Λ.filter fun m => m.1 = x).eq_empty_or_nonempty with h0 | ⟨m₀, hm₀⟩
    · rw [h0, card_empty, Nat.cast_zero]
      exact ht0
    obtain ⟨hm₀Λ, hm₀x⟩ := mem_filter.1 hm₀
    have hm₀' := hm₀Λ
    rw [hΛ, mem_projLines, zshift_graphZ] at hm₀'
    have hy₀W : m₀.2 ∈ W := (mem_product.1 (hsub hm₀Λ)).2
    refine le_trans ?_ (ht m₀.2 hy₀W)
    have hinj : Set.InjOn Prod.snd (Λ.filter fun m => m.1 = x : Set (K × K)) := by
      intro m hm m' hm' h
      exact Prod.ext ((mem_filter.1 hm).2.trans (mem_filter.1 hm').2.symm) h
    rw [← card_image_of_injOn hinj]
    refine Nat.cast_le.2 (card_le_card fun y hy => ?_)
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hy
    obtain ⟨hmΛ, hmx⟩ := mem_filter.1 hm
    have hm' := hmΛ
    rw [hΛ, mem_projLines, zshift_graphZ] at hm'
    refine mem_zcls.2 ⟨(mem_product.1 (hsub hmΛ)).2, fun q hq => ?_⟩
    have e1 := hm₀'.2.2 q hq
    have e2 := hm'.2.2 q hq
    rw [hm₀x] at e1
    rw [hmx] at e2
    exact sameRes_trans (sameRes_symm e1) e2
  calc (#Λ : ℝ) = ∑ x ∈ W, (#(Λ.filter fun m => m.1 = x) : ℝ) := by
        rw [hfib]; push_cast; rfl
    _ ≤ ∑ x ∈ W, t := sum_le_sum hx
    _ = #W * t := by rw [sum_const, nsmul_eq_mul]

end Motions

section Projections

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

omit [NumberField K] in
theorem graphZ_mono {I J : Finset (HeightOneSpectrum (𝓞 K))} (h : I ⊆ J)
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) : graphZ I c ⊆ graphZ J c := fun q hq => by
  rw [mem_graphZ] at hq ⊢
  exact ⟨h hq.1, hq.2⟩

/-- More coordinates give smaller classes. -/
theorem zcls_anti {W : Finset K} {Z Z' : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)} (h : Z ⊆ Z')
    (x : K) : zcls hK a W Z' x ⊆ zcls hK a W Z x := fun y hy => by
  rw [mem_zcls] at hy ⊢
  exact ⟨hy.1, fun q hq => hy.2 q (h hq)⟩

/-- The conclusion of a test on a sublist gives the conclusion on the whole list. -/
theorem ListConcl.mono_list {W : Finset K} {I J : Finset (HeightOneSpectrum (𝓞 K))} (h : I ⊆ J)
    {t : ℝ} (hI : ListConcl hK a W I t) : ListConcl hK a W J t := fun c x hx =>
  le_trans (by exact_mod_cast card_le_card (zcls_anti (graphZ_mono h c) x)) (hI c x hx)

/-- The product of the characteristics of the places of `I`. -/
noncomputable def charProd (I : Finset (HeightOneSpectrum (𝓞 K))) : ℝ :=
  ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ)

omit [NumberField K] in
theorem charProd_pos {I : Finset (HeightOneSpectrum (𝓞 K))}
    (h : ∀ 𝔭 ∈ I, (0 : ℝ) < resChar 𝔭.asIdeal) : 0 < charProd I :=
  prod_pos h

omit [NumberField K] in
theorem charProd_mono {I J : Finset (HeightOneSpectrum (𝓞 K))} (hIJ : I ⊆ J)
    (h : ∀ 𝔭 ∈ J, (1 : ℝ) ≤ resChar 𝔭.asIdeal) : charProd I ≤ charProd J :=
  prod_le_prod_of_subset_of_one_le₀ hIJ (fun _ _ => Nat.cast_nonneg _) fun 𝔭 h𝔭 _ => h 𝔭 h𝔭

omit [NumberField K] in
open scoped Classical in
/-- `q_{J∖I} q_I = q_J`. -/
theorem charProd_sdiff_mul {I J : Finset (HeightOneSpectrum (𝓞 K))} (hIJ : I ⊆ J) :
    charProd (J \ I) * charProd I = charProd J := by
  classical
  unfold charProd
  exact prod_sdiff hIJ

omit [NumberField K] in
/-- A product of at least `R ≥ 1` over a nonempty set is at least `R`. -/
theorem le_charProd {I : Finset (HeightOneSpectrum (𝓞 K))} (hI : I.Nonempty) {R : ℝ} (hR : 1 ≤ R)
    (h : ∀ 𝔭 ∈ I, R ≤ resChar 𝔭.asIdeal) : R ≤ charProd I := by
  obtain ⟨𝔭, h𝔭⟩ := hI
  have h1 : ∀ 𝔮 ∈ I, (1 : ℝ) ≤ resChar 𝔮.asIdeal := fun 𝔮 h𝔮 => hR.trans (h 𝔮 h𝔮)
  calc R ≤ resChar 𝔭.asIdeal := h 𝔭 h𝔭
    _ = charProd {𝔭} := by rw [charProd, prod_singleton]
    _ ≤ charProd I := charProd_mono (singleton_subset_iff.2 h𝔭) h1

omit [NumberField K] in
/-- A product of at most `R^{1.1}` per place is at most `R^{1.1|I|}`. -/
theorem charProd_le {I : Finset (HeightOneSpectrum (𝓞 K))} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ) ≤ R ^ (11 / 10 : ℝ)) :
    charProd I ≤ R ^ (11 / 10 * #I : ℝ) := by
  unfold charProd
  calc ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ) ≤ ∏ 𝔭 ∈ I, R ^ (11 / 10 : ℝ) :=
        prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) h
    _ = R ^ (11 / 10 * #I : ℝ) := by
        rw [prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hR]

/-- **The products of the proper sublists are below `√n`** when test 2 fails on `J` and holds on
every proper sublist: otherwise the thresholds of `I` and `J` agree, and the conclusion on `I`
gives the one on `J`. -/
theorem charProd_lt_sqrt {W : Finset K} {J I : Finset (HeightOneSpectrum (𝓞 K))} {n : ℕ}
    (hJp : ∀ 𝔭 ∈ J, (1 : ℝ) ≤ resChar 𝔭.asIdeal)
    (hsub : ∀ I ⊂ J, ListConcl hK a W I (listThr n I))
    (hfail : ¬ ListConcl hK a W J (listThr n J)) (hI : I ⊂ J) : charProd I < √(n : ℝ) := by
  by_contra h'
  have h := not_lt.1 h'
  have hIJ := charProd_mono hI.subset hJp
  have heq : listThr n I = listThr n J := by
    unfold listThr
    unfold charProd at h hIJ
    rw [min_eq_right h, min_eq_right (h.trans hIJ)]
  apply hfail
  rw [← heq]
  exact (hsub I hI).mono_list hI.subset

omit [NumberField K] in
/-- Below `√n` the threshold of a list is `nL^C/q`. -/
theorem listThr_of_lt {n : ℕ} {I : Finset (HeightOneSpectrum (𝓞 K))} (h : charProd I < √(n : ℝ)) :
    listThr n I = n * Real.log (2 * n) ^ (10000000 : ℕ) / charProd I := by
  unfold listThr
  unfold charProd at h ⊢
  rw [min_eq_left h.le]

omit [NumberField K] in
/-- The threshold of the whole list is at least `nL^C/q_J`. -/
theorem div_le_listThr {n : ℕ} {J : Finset (HeightOneSpectrum (𝓞 K))} (hJ : 0 < charProd J)
    (hn : 0 < n) : n * Real.log (2 * n) ^ (10000000 : ℕ) / charProd J ≤ listThr n J := by
  unfold listThr
  unfold charProd at hJ ⊢
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  exact div_le_div_of_nonneg_left (by positivity) (lt_min hJ hs) (min_le_left _ _)

/-- **An inclusion-minimal sublist with a property** below a list that has it. -/
theorem exists_minimal_subset {α : Type*} (P : Finset α → Prop) (J : Finset α) (hJ : P J) :
    ∃ I ⊆ J, P I ∧ ∀ I' ⊂ I, ¬ P I' := by
  classical
  obtain ⟨I, hI, hmin⟩ := exists_min_image (J.powerset.filter P) card
    ⟨J, mem_filter.2 ⟨mem_powerset_self J, hJ⟩⟩
  obtain ⟨hIJ, hPI⟩ := mem_filter.1 hI
  refine ⟨I, mem_powerset.1 hIJ, hPI, fun I' hI' hP' => ?_⟩
  have h := hmin I' (mem_filter.2 ⟨mem_powerset.2 (hI'.subset.trans (mem_powerset.1 hIJ)), hP'⟩)
  exact absurd (card_lt_card hI') (not_lt.2 h)

/-- A sum over a union is at most the sum of the sums. -/
theorem sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro i s hi ih
    rw [biUnion_insert, sum_insert hi]
    have h1 := sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := sum_nonneg fun x _ => hf x
    linarith

omit [NumberField K] in
/-- **The line sums of one projection**: at most `M` line sets of at most `B` lines each give
`∑|Λ| ≤ MB` and `∑|Λ|^{3/2} ≤ MB√B`. -/
theorem sums_le_of_card {ℒ : Finset (Finset (K × K))} {M B : ℝ} (hM : (#ℒ : ℝ) ≤ M)
    (hB : ∀ Λ ∈ ℒ, (#Λ : ℝ) ≤ B) (hB0 : 0 ≤ B) :
    ∑ Λ ∈ ℒ, (#Λ : ℝ) ≤ M * B ∧ ∑ Λ ∈ ℒ, (#Λ : ℝ) ^ (3 / 2 : ℝ) ≤ M * (B * √B) := by
  have hBB : 0 ≤ B * √B := mul_nonneg hB0 (Real.sqrt_nonneg _)
  constructor
  · calc ∑ Λ ∈ ℒ, (#Λ : ℝ) ≤ ∑ Λ ∈ ℒ, B := sum_le_sum hB
      _ = #ℒ * B := by rw [sum_const, nsmul_eq_mul]
      _ ≤ M * B := mul_le_mul_of_nonneg_right hM hB0
  · calc ∑ Λ ∈ ℒ, (#Λ : ℝ) ^ (3 / 2 : ℝ) ≤ ∑ Λ ∈ ℒ, B * √B := by
          refine sum_le_sum fun Λ hΛ => ?_
          rw [rpow_three_halves (Nat.cast_nonneg _)]
          exact mul_le_mul (hB Λ hΛ) (Real.sqrt_le_sqrt (hB Λ hΛ)) (Real.sqrt_nonneg _) hB0
      _ = #ℒ * (B * √B) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ M * (B * √B) := mul_le_mul_of_nonneg_right hM hBB

end Projections

section Scaled

variable {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K)
  (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)

/-- The array of a family of classes at the places of `I`, divided by `s`. -/
noncomputable def scArr (I : Finset (HeightOneSpectrum (𝓞 K)))
    (e : HeightOneSpectrum (𝓞 K) → Fin 2) (𝒞 : Finset (Finset K)) (s : ℝ)
    (w : ∀ 𝔭 : I, resFld 𝔭.1) : ℝ :=
  labArr hK a z₀ I e 𝒞 w / s

variable {hK a z₀}

omit [NumberField K] in
/-- Correlations of arrays divided by `s` are divided by `s²`. -/
theorem corr_div {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
    [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] (J : Finset ι) (g : ∀ i, F i × F i)
    (f₁ f₂ : (∀ i, F i) → ℝ) (s : ℝ) :
    corr J g (fun x => f₁ x / s) (fun y => f₂ y / s) = corr J g f₁ f₂ / s ^ 2 := by
  unfold corr
  rw [sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

open scoped Classical in
theorem corr_scArr (I : Finset (HeightOneSpectrum (𝓞 K))) (e e' : HeightOneSpectrum (𝓞 K) → Fin 2)
    (𝒞 𝒯 : Finset (Finset K)) (s : ℝ) (J : Finset I) (σ : ∀ 𝔭 : I, resFld 𝔭.1 × resFld 𝔭.1) :
    corr J σ (scArr hK a z₀ I e 𝒞 s) (scArr hK a z₀ I e' 𝒯 s) =
      corr J σ (labArr hK a z₀ I e 𝒞) (labArr hK a z₀ I e' 𝒯) / s ^ 2 :=
  corr_div J σ _ _ s

omit [NumberField K] in
theorem map_univ_subtype (I : Finset (HeightOneSpectrum (𝓞 K))) :
    (univ : Finset I).map (Function.Embedding.subtype _) = I := by
  rw [univ_eq_attach, attach_map_val]

open scoped Classical in
/-- The characteristics of the places of `I` outside a set of them. -/
theorem prod_ringChar_sdiff (I : Finset (HeightOneSpectrum (𝓞 K))) (J' : Finset I) :
    ∏ i ∈ univ \ J', (ringChar (resFld i.1) : ℝ) =
      charProd (I \ J'.map (Function.Embedding.subtype _)) := by
  have h : I \ J'.map (Function.Embedding.subtype _) =
      (univ \ J').map (Function.Embedding.subtype _) := by
    rw [Finset.map_sdiff, map_univ_subtype]
  unfold charProd
  rw [h, prod_map]
  refine prod_congr rfl fun i _ => ?_
  rw [ringChar_resFld]
  rfl

end Scaled

section Bounds

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

/-- **(15.7) in product form**: classes of a mass range with common labels at the places of
`I' ⊆ J`, whose classes of `W` have at most `nT/q_{I'}` points, number at most `r₀T/q_{I'}`. -/
theorem card_mul_prod_le {W : Finset K} {J I' : Finset (HeightOneSpectrum (𝓞 K))} (hI' : I' ⊆ J)
    {e : HeightOneSpectrum (𝓞 K) → Fin 2} (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0)
    (hW : ∀ x ∈ W, ∀ 𝔭 ∈ J, ∀ c, NInt hK a z₀ 𝔭 c x) {mh : ℝ} {n : ℕ} (hn : 0 < n)
    {r₀ T : ℝ} (hr₀ : 0 ≤ r₀) (hT : 0 ≤ T) (hp : ∀ 𝔭 ∈ J, (0 : ℝ) < resChar 𝔭.asIdeal)
    (hcls : ∀ x ∈ W, (#(zcls hK a W (graphZ I' e) x) : ℝ) ≤ n * T / charProd I')
    {𝒞 : Finset (Finset K)} (h𝒞 : 𝒞 ⊆ massRange hK a W (graphZ J e) mh n r₀)
    (hsame : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, ∀ 𝔭 ∈ I',
      clsLab hK a z₀ 𝔭 (e 𝔭) C = clsLab hK a z₀ 𝔭 (e 𝔭) C') :
    (#𝒞 : ℝ) * charProd I' ≤ r₀ * T := by
  have hq : 0 < charProd I' := charProd_pos fun 𝔭 h𝔭 => hp 𝔭 (hI' h𝔭)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := card_mul_le_of_labs (hK := hK) (a := a) (z₀ := z₀) (Z := graphZ J e) (I' := I')
    (e := e) (fun 𝔭 h𝔭 => mem_graphZ.2 ⟨hI' h𝔭, rfl⟩) (fun q hq => ha _ (mem_graphZ.1 hq).1 _)
    (fun x hx 𝔭 h𝔭 => hW x hx 𝔭 (hI' h𝔭) _) hr₀
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hT) hq.le) hcls h𝒞 hsame
  rw [mul_div_assoc', le_div_iff₀ hq] at h
  have h2 : (#𝒞 : ℝ) * charProd I' * n ≤ r₀ * T * n := by
    calc (#𝒞 : ℝ) * charProd I' * n = (#𝒞 : ℝ) * n * charProd I' := by ring
      _ ≤ r₀ * (n * T) := h
      _ = r₀ * T * n := by ring
  exact le_of_mul_le_mul_right h2 hn'

/-- **The minimum mass per label** (Section 15.2): a mass range holding a class has
`q_{I'} ≤ r₀T` for every sublist `I'` whose classes of `W` have at most `nT/q_{I'}` points. -/
theorem charProd_le_of_range {W : Finset K} {J I' : Finset (HeightOneSpectrum (𝓞 K))}
    (hI' : I' ⊆ J) {e : HeightOneSpectrum (𝓞 K) → Fin 2} (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0)
    (hW : ∀ x ∈ W, ∀ 𝔭 ∈ J, ∀ c, NInt hK a z₀ 𝔭 c x) {mh : ℝ} {n : ℕ} (hn : 0 < n)
    {r₀ T : ℝ} (hr₀ : 0 ≤ r₀) (hT : 0 ≤ T) (hp : ∀ 𝔭 ∈ J, (0 : ℝ) < resChar 𝔭.asIdeal)
    (hcls : ∀ x ∈ W, (#(zcls hK a W (graphZ I' e) x) : ℝ) ≤ n * T / charProd I')
    (hne : (massRange hK a W (graphZ J e) mh n r₀).Nonempty) : charProd I' ≤ r₀ * T := by
  obtain ⟨C, hC⟩ := hne
  have h := card_mul_prod_le (𝒞 := {C}) hI' ha hW hn hr₀ hT hp hcls (singleton_subset_iff.2 hC)
    fun C₁ h₁ C₂ h₂ _ _ => by rw [mem_singleton.1 h₁, mem_singleton.1 h₂]
  rwa [card_singleton, Nat.cast_one, one_mul] at h

open scoped Classical in
/-- **The bounds (14.1) for the arrays of a mass range** (Section 15.2, (15.7)): the labels at
the places of `I ⊆ J` of the classes of a mass range, divided by `q_{J∖I}`, with the size
parameter `r/q_{J∖I}`, the loss `X` and `P = R`, when the classes of `W` for every proper
sublist `I'` have at most `nT/q_{I'}` points, `r₀ ≤ r`, `rT ≤ Xq_J` and `T ≤ X`. -/
theorem corrBounds_scArr {W : Finset K} {J I : Finset (HeightOneSpectrum (𝓞 K))} (hIJ : I ⊆ J)
    (hJ2 : 2 ≤ #J) {e : HeightOneSpectrum (𝓞 K) → Fin 2} (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0)
    (hW : ∀ x ∈ W, ∀ 𝔭 ∈ J, ∀ c, NInt hK a z₀ 𝔭 c x) {mh : ℝ} {n : ℕ} (hn : 0 < n)
    (hWn : #W ≤ n) {r₀ r T R X : ℝ} (hr₀ : 0 ≤ r₀) (hr₀r : r₀ ≤ r) (hT : 0 ≤ T)
    (hJp : ∀ 𝔭 ∈ J, R ≤ resChar 𝔭.asIdeal) (hR : 0 < R)
    (hcls : ∀ I' ⊂ J, ∀ x ∈ W, (#(zcls hK a W (graphZ I' e) x) : ℝ) ≤ n * T / charProd I')
    (hrq : r * T ≤ X * charProd J) (hTX : T ≤ X) (hX1 : 1 ≤ X) :
    CorrBounds (scArr hK a z₀ I e (massRange hK a W (graphZ J e) mh n r₀) (charProd (J \ I)))
      (r / charProd (J \ I)) R X := by
  have hp : ∀ 𝔭 ∈ J, (0 : ℝ) < resChar 𝔭.asIdeal := fun 𝔭 h𝔭 => hR.trans_le (hJp 𝔭 h𝔭)
  have hq : 0 < charProd (J \ I) := charProd_pos fun 𝔭 h𝔭 => hp 𝔭 (mem_sdiff.1 h𝔭).1
  have hqI : 0 < charProd I := charProd_pos fun 𝔭 h𝔭 => hp 𝔭 (hIJ h𝔭)
  have hqJ : charProd (J \ I) * charProd I = charProd J := charProd_sdiff_mul hIJ
  have hr : 0 ≤ r := hr₀.trans hr₀r
  obtain ⟨𝒞, h𝒞⟩ : ∃ 𝒞, 𝒞 = massRange hK a W (graphZ J e) mh n r₀ := ⟨_, rfl⟩
  rw [← h𝒞]
  have hc𝒞 : (#𝒞 : ℝ) ≤ r₀ := h𝒞 ▸ card_massRange_le _ _ hn hWn hr₀
  have hz : 𝒞 ⊆ zclasses hK a W (graphZ J e) := h𝒞 ▸ massRange_subset W _ mh n r₀
  -- (15.7): a subfamily with common labels at the places of a proper sublist `I'`
  have key : ∀ I' ⊂ J, ∀ 𝒞' ⊆ 𝒞, (∀ C ∈ 𝒞', ∀ C' ∈ 𝒞', ∀ 𝔭 ∈ I',
      clsLab hK a z₀ 𝔭 (e 𝔭) C = clsLab hK a z₀ 𝔭 (e 𝔭) C') →
      (#𝒞' : ℝ) * charProd I' ≤ r * T := fun I' hI' 𝒞' h𝒞' hsame =>
    (card_mul_prod_le hI'.subset ha hW hn hr₀ hT hp (hcls I' hI') (h𝒞 ▸ h𝒞') hsame).trans
      (mul_le_mul_of_nonneg_right hr₀r hT)
  refine ⟨fun w => div_nonneg (Nat.cast_nonneg _) hq.le, ?_, fun w => ?_, fun i t => ?_,
    fun i v => ?_⟩
  · -- the total mass
    have hs : ∑ w, scArr hK a z₀ I e 𝒞 (charProd (J \ I)) w = #𝒞 / charProd (J \ I) := by
      unfold scArr
      rw [← sum_div, sum_labArr]
    rw [hs]
    calc (#𝒞 : ℝ) / charProd (J \ I) ≤ r / charProd (J \ I) :=
          div_le_div_of_nonneg_right (hc𝒞.trans hr₀r) hq.le
      _ ≤ r / charProd (J \ I) * X := le_mul_of_one_le_right (div_nonneg hr hq.le) hX1
  · -- the largest entry
    unfold scArr labArr
    rcases eq_or_ne I J with hIJ' | hIJ'
    · subst hIJ'
      have h1' : #(𝒞.filter fun C => labs hK a z₀ I e C = w) ≤ 1 := by
        refine card_le_one.2 fun C hC C' hC' => ?_
        exact labs_injOn ha hW (hz (mem_filter.1 hC).1) (hz (mem_filter.1 hC').1)
          ((mem_filter.1 hC).2.trans (mem_filter.1 hC').2.symm)
      have h1 : (#(𝒞.filter fun C => labs hK a z₀ I e C = w) : ℝ) ≤ 1 := by exact_mod_cast h1'
      rw [Finset.sdiff_self, charProd, prod_empty, div_one]
      exact h1.trans hX1
    · have hss : I ⊂ J := Finset.ssubset_iff_subset_ne.2 ⟨hIJ, hIJ'⟩
      have hk := key I hss (𝒞.filter fun C => labs hK a z₀ I e C = w) (filter_subset _ _)
        fun C hC C' hC' 𝔭 h𝔭 => by
        have e1 := congrFun (mem_filter.1 hC).2 ⟨𝔭, h𝔭⟩
        have e2 := congrFun (mem_filter.1 hC').2 ⟨𝔭, h𝔭⟩
        exact e1.trans e2.symm
      rw [div_le_iff₀ hq]
      have h2 : (#(𝒞.filter fun C => labs hK a z₀ I e C = w) : ℝ) * charProd I ≤
          X * charProd (J \ I) * charProd I := by
        calc _ ≤ r * T := hk
          _ ≤ X * charProd J := hrq
          _ = X * charProd (J \ I) * charProd I := by rw [← hqJ]; ring
      exact le_of_mul_le_mul_right h2 hqI
  · -- the marginal sums at one place
    have hsum : ∑ x ∈ univ.filter (fun x : ∀ 𝔭 : I, resFld 𝔭.1 => x i = t),
        scArr hK a z₀ I e 𝒞 (charProd (J \ I)) x =
        #(𝒞.filter fun C => labs hK a z₀ I e C i = t) / charProd (J \ I) := by
      unfold scArr
      rw [← sum_div, sum_filter_labArr]
    rw [hsum]
    have hi : ({i.1} : Finset (HeightOneSpectrum (𝓞 K))) ⊂ J := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨singleton_subset_iff.2 (hIJ i.2), fun h => ?_⟩
      have h' := congrArg card h
      rw [card_singleton] at h'
      omega
    have hk := key {i.1} hi (𝒞.filter fun C => labs hK a z₀ I e C i = t) (filter_subset _ _)
      fun C hC C' hC' 𝔭 h𝔭 => by
      rw [mem_singleton.1 h𝔭]
      exact (mem_filter.1 hC).2.trans (mem_filter.1 hC').2.symm
    have hpi : R ≤ charProd {i.1} := by
      rw [charProd, prod_singleton]
      exact hJp _ (hIJ i.2)
    have h1 : (#(𝒞.filter fun C => labs hK a z₀ I e C i = t) : ℝ) * R ≤ r * X := by
      calc _ ≤ (#(𝒞.filter fun C => labs hK a z₀ I e C i = t) : ℝ) * charProd {i.1} :=
            mul_le_mul_of_nonneg_left hpi (Nat.cast_nonneg _)
        _ ≤ r * T := hk
        _ ≤ r * X := mul_le_mul_of_nonneg_left hTX hr
    have h2 : r / charProd (J \ I) * X / R = r * X / R / charProd (J \ I) := by ring
    rw [h2]
    refine div_le_div_of_nonneg_right ?_ hq.le
    rw [le_div_iff₀ hR]
    exact h1
  · -- the sums over lines in one coordinate
    have hsum : ∑ x ∈ univ.filter (fun x : ∀ 𝔭 : I, resFld 𝔭.1 => ∀ j, j ≠ i → x j = v j),
        scArr hK a z₀ I e 𝒞 (charProd (J \ I)) x =
        #(𝒞.filter fun C => ∀ j, j ≠ i → labs hK a z₀ I e C j = v j) / charProd (J \ I) := by
      unfold scArr
      rw [← sum_div, sum_filter_labArr]
    rw [hsum]
    have hi : I.erase i.1 ⊂ J := Finset.ssubset_of_ssubset_of_subset (erase_ssubset i.2) hIJ
    have hk := key (I.erase i.1) hi
      (𝒞.filter fun C => ∀ j, j ≠ i → labs hK a z₀ I e C j = v j) (filter_subset _ _)
      fun C hC C' hC' 𝔭 h𝔭 => by
      obtain ⟨hne, h𝔭I⟩ := mem_erase.1 h𝔭
      have hj : (⟨𝔭, h𝔭I⟩ : I) ≠ i := fun h => hne (congrArg Subtype.val h)
      exact ((mem_filter.1 hC).2 _ hj).trans ((mem_filter.1 hC').2 _ hj).symm
    have hqe : charProd (I.erase i.1) * (resChar i.1.asIdeal : ℝ) = charProd I := by
      unfold charProd
      exact prod_erase_mul _ _ i.2
    have hqe0 : 0 < charProd (I.erase i.1) :=
      charProd_pos fun 𝔭 h𝔭 => hp 𝔭 (hIJ (mem_of_mem_erase h𝔭))
    have hch : (ringChar (resFld i.1) : ℝ) = resChar i.1.asIdeal := by rw [ringChar_resFld]
    beta_reduce
    rw [hch, div_le_iff₀ hq]
    have h2 : (#(𝒞.filter fun C => ∀ j, j ≠ i → labs hK a z₀ I e C j = v j) : ℝ) *
        charProd (I.erase i.1) ≤
        (resChar i.1.asIdeal : ℝ) * X * charProd (J \ I) * charProd (I.erase i.1) := by
      calc _ ≤ r * T := hk
        _ ≤ X * charProd J := hrq
        _ = _ := by rw [← hqJ, ← hqe]; ring
    exact le_of_mul_le_mul_right h2 hqe0

/-- **`M_I ≤ |source| · r₂t/n`** (Section 15.2): the pairs with first class `C` have target
classes with common labels at the places of `I`, at most `r₂t/n` of them by (15.7). -/
theorem card_pairsAt_mul_le {W : Finset K} {J I : Finset (HeightOneSpectrum (𝓞 K))} (hIJ : I ⊆ J)
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) (ε : Fin 2) (mh : ℝ) (n : ℕ) (r₁ r₂ : ℝ) (g : K × K)
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) (hW : ∀ x ∈ W, ∀ 𝔭 ∈ J, ∀ c, NInt hK a z₀ 𝔭 c x)
    (hr₂ : 0 ≤ r₂) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ x ∈ W, (#(zcls hK a W (graphZ I (fun 𝔭 => c 𝔭 + ε)) x) : ℝ) ≤ t) :
    (#(pairsAt hK a z₀ W J I c ε mh n r₁ r₂ g) : ℝ) * n ≤
      #(massRange hK a W (graphZ J c) mh n r₁) * (r₂ * t) := by
  obtain ⟨N, hN⟩ : ∃ N, N = pairsAt hK a z₀ W J I c ε mh n r₁ r₂ g := ⟨_, rfl⟩
  obtain ⟨src, hsrc⟩ : ∃ src, src = massRange hK a W (graphZ J c) mh n r₁ := ⟨_, rfl⟩
  rw [← hN, ← hsrc]
  have hmem : ∀ m ∈ N, m.1 ∈ src ∧ m.2 ∈ massRange hK a W (zshift ε (graphZ J c)) mh n r₂ ∧
      ∀ 𝔭 ∈ I, (rmap hK a z₀ 𝔭 (c 𝔭) ε g).1 * clsLab hK a z₀ 𝔭 (c 𝔭) m.1 +
        (rmap hK a z₀ 𝔭 (c 𝔭) ε g).2 = clsLab hK a z₀ 𝔭 (c 𝔭 + ε) m.2 := by
    intro m hm
    rw [hN] at hm
    unfold pairsAt at hm
    obtain ⟨hp, hc⟩ := mem_filter.1 hm
    exact ⟨hsrc ▸ (mem_product.1 hp).1, (mem_product.1 hp).2, hc⟩
  have hfib : #N = ∑ C ∈ src, #(N.filter fun m => m.1 = C) :=
    card_eq_sum_card_fiberwise fun m hm => (hmem m hm).1
  have hb : ∀ C ∈ src, (#(N.filter fun m => m.1 = C) : ℝ) * n ≤ r₂ * t := by
    intro C _
    have hinj : Set.InjOn Prod.snd (N.filter fun m => m.1 = C : Set (Finset K × Finset K)) := by
      intro m hm m' hm' h
      exact Prod.ext ((mem_filter.1 hm).2.trans (mem_filter.1 hm').2.symm) h
    rw [← card_image_of_injOn hinj]
    refine card_mul_le_of_labs (hK := hK) (a := a) (z₀ := z₀) (Z := zshift ε (graphZ J c))
      (I' := I) (e := fun 𝔭 => c 𝔭 + ε) (mh := mh) (r := r₂) ?_ ?_ ?_ hr₂ ht0 ht ?_ ?_
    · intro 𝔭 h𝔭
      rw [zshift_graphZ]
      exact mem_graphZ.2 ⟨hIJ h𝔭, rfl⟩
    · intro q hq
      rw [zshift_graphZ] at hq
      exact ha _ (mem_graphZ.1 hq).1 _
    · intro x hx 𝔭 h𝔭
      exact hW x hx 𝔭 (hIJ h𝔭) _
    · intro T hT
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hT
      exact (hmem m (mem_filter.1 hm).1).2.1
    · intro T hT T' hT' 𝔭 h𝔭
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hT
      obtain ⟨m', hm', rfl⟩ := mem_image.1 hT'
      have e1 := (hmem m (mem_filter.1 hm).1).2.2 𝔭 h𝔭
      have e2 := (hmem m' (mem_filter.1 hm').1).2.2 𝔭 h𝔭
      rw [(mem_filter.1 hm).2] at e1
      rw [(mem_filter.1 hm').2] at e2
      exact e1.symm.trans e2
  calc (#N : ℝ) * n = ∑ C ∈ src, (#(N.filter fun m => m.1 = C) : ℝ) * n := by
        rw [hfib]
        push_cast
        rw [sum_mul]
    _ ≤ ∑ C ∈ src, r₂ * t := sum_le_sum hb
    _ = #src * (r₂ * t) := by rw [sum_const, nsmul_eq_mul]

end Bounds

end ArithmeticRigidity.AssertionB
