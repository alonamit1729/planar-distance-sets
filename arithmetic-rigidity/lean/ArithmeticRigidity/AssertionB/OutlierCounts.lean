/-
Section 17.3 of Price's manuscript (Hexagon 2612.03581v1): the first assertion of Proposition
17.1, "outside `O(nS^{−β})` points, each point is an outlier at most `b₀` times", from the outputs
of Sections 17.1 and 17.2.

"Take `β = min(η/10, 10^{−5})`. Suppose at least `nS^{−β}` points have `|O(x)| ≥ 400a`. ...
Retain these points and denote their sampled lists by `O₁(x)`. Whenever a set of `2a` primes
belongs to at least `nS^{−50}` remaining lists, remove those points as a group and give the group
this record. There are at most `S^{50}` records. Take `U` to be the larger of the union of these
groups and the final remainder ... In `U²` use segments from `x` to `y ∈ V_{O₁(x)}`, requiring at
every sampled outlier of `x` different residues in any coordinate in which `x` is integral. This
excludes `O_a(n(S^{−η} + S^{−1/2000})) = o(|U|)` partners per point by (17.2) and the child
masses. ... In every comparison of these segments the target lists `O₁(x′)`, `O₁(y′)` are
disjoint, by the target segment condition. Also `O₁(x) ⊆ O₁(x′) ∪ O₁(y′)`. (17.4) Indeed the
normalized product has negative order at each prime in `O₁(x)` by the source condition. Thus at
least one target point is an outlier there, and these primes are sampled.
If `U` is the union of recorded groups, on the record at `x` one of the target points is integral
at a sublist of at least `a` entries, by disjointness. Take `a` such primes `J`. Condition (17.3)
holds in one of the two target orders since `V_{O₁(x)} ⊆ V_J`. Summing over records and their
`a`-sublists costs `O_a(n³LS^{−50})` in the middle range. If `U` is the final remainder, (17.4)
implies one target point shares at least `2a` sampled outliers with `x`. For each `x`, at most
`(400a choose 2a) nS^{−50}` points of the remainder can do this, by termination. Thus the match is
in a fixed subset of point pairs of area `O_a(S^{−50})`. Use (13.1) with this subset as one part in
either target order. In both cases, adding the ends globally gives a contradiction to the
rectangle bound. This proves the first assertion of Proposition 17.1 with `b₀ = 400a`."
(Section 17.3)

Here `S = L = log(2n)`, `K₀ = exp(L^{3/20})` (the middle range of (13.1)), the rectangle bound
is `|E|² ≤ D(P) · #cmp(E, E)` with `D(P) ≤ Cn/√L` (`sq_card_le_D_mul_cmp`), and the ends of the
middle range cost `O(n³ log K₀) = O(n³ L^{3/20})` (`card_cmp_not_mid_le`).

* `Vset`: the sets `V_J` of Section 17.1, `outs`: the outlier places of a point in a list,
  `segs`: the segments of Section 17.3, `listCmp`: the comparisons of (17.3) for a list `J`,
  `midCmp`: the comparisons in the middle range of both target orders.
* `GoodStart`: the output of Section 17.1 (good places, normalizations, child masses, (17.2));
  `ListComparisons`: the output (17.3) of Section 17.2. Both are statements; `ListComparisons` is
  proved in `PrescribedLists.lean` (`listComparisons`).
* `outlier_of_cmp`, `outs_subset_union`, `disjoint_outs_of_mem_segs`: (17.4) and the
  disjointness of the target lists.
* `card_midCmp_records_le`, `card_shared_le`, `card_midCmp_remainder_le`: the two cases.
* `card_segs_ge`, `false_of_segs`, `false_of_large_U`: the partner count and the rectangle bound.
* `false_of_many_outliers`: Section 17.3 (dyadic range, sample, records, the larger part `U`).
* `eventually_two_terms`, `natLog_add_one_le`, `one_le_mul_rpow_neg`, `small_of_normalized`,
  `main_of_normalized`: the numerics in `L`.
* `classesStart_of_good`: **`ClassesStart` from `GoodStart` and `ListComparisons`**, with Price's
  `β = min(η/10, 10^{−5})` and `b₀ = 400a`.
-/
import ArithmeticRigidity.AssertionB.MiddleRange
import ArithmeticRigidity.AssertionB.SampledPrimes

open Finset NumberField IsDedekindDomain
open scoped WithZero

namespace ArithmeticRigidity.AssertionB

section Lists

variable {K : IntermediateField ℚ ℂ} [NumberField K]

open scoped Classical in
/-- The set `V_J` of Section 17.1: the points of `P` that are non-outliers throughout `J`, and
whose joint classes over every sublist `I ⊆ J`, in every choice of coordinates, measured on
`P_I`, have at most `n L^{C∗}/q_I` points. -/
noncomputable def Vset (hK : ConjStable K) (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (P : Finset K) (Cs : ℝ) (J : Finset (HeightOneSpectrum (𝓞 K))) : Finset K :=
  P.filter fun y => (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 y) ∧
    ∀ I ⊆ J, ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2,
      (#(jcls hK a z₀ P I c y) : ℝ) ≤
        #P * Real.log (2 * #P) ^ Cs / ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ)

/-- The outlier places of `x` in a list `T`. -/
noncomputable def outs (hK : ConjStable K) (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (T : Finset (HeightOneSpectrum (𝓞 K))) (x : K) : Finset (HeightOneSpectrum (𝓞 K)) :=
  T.filter fun 𝔭 => Outlier hK a z₀ 𝔭 x

open scoped Classical in
/-- The segments of Section 17.3 in `U²`: from `x` to `y ∈ V_{O₁(x)}`, `y ≠ x`, with different
residues at every sampled outlier place of `x` in every coordinate in which `x` is integral. -/
noncomputable def segs (hK : ConjStable K) (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (P : Finset K) (Cs : ℝ) (T : Finset (HeightOneSpectrum (𝓞 K))) (U : Finset K) :
    Finset (K × K) :=
  (U ×ˢ U).filter fun s => s.1 ≠ s.2 ∧ s.2 ∈ Vset hK a z₀ P Cs (outs hK a z₀ T s.1) ∧
    ∀ 𝔭 ∈ outs hK a z₀ T s.1, ∀ c : Fin 2, NInt hK a z₀ 𝔭 c s.1 → ¬ SameRes hK a 𝔭 c s.1 s.2

open scoped Classical in
/-- The comparisons `xy, x′y′` of (17.3) for a list `J`: `J ⊆ O(x)`, `y ∈ V_J`, `y′ ∈ P_J`, in
the middle range of both target orders. -/
noncomputable def listCmp (hK : ConjStable K) (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (P : Finset K) (Cs K₀ : ℝ) (J : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset ((K × K) × (K × K)) :=
  (cmpBetween P.offDiag P.offDiag).filter fun q => (∀ 𝔭 ∈ J, Outlier hK a z₀ 𝔭 q.1.1) ∧
    q.1.2 ∈ Vset hK a z₀ P Cs J ∧ (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 q.2.2) ∧
    MidRange P K₀ (motK q) ∧ MidRange P K₀ (motK (q.1, q.2.swap))

end Lists

section Middle

variable {K : IntermediateField ℚ ℂ}

/-- The comparisons of a set of segments in the middle range of both target orders. -/
noncomputable def midCmp (P : Finset K) (K₀ : ℝ) (E : Finset (K × K)) :
    Finset ((K × K) × (K × K)) :=
  (cmpBetween E E).filter fun q => MidRange P K₀ (motK q) ∧ MidRange P K₀ (motK (q.1, q.2.swap))

theorem mem_midCmp {P : Finset K} {K₀ : ℝ} {E : Finset (K × K)} {q : (K × K) × (K × K)} :
    q ∈ midCmp P K₀ E ↔
      q ∈ cmpBetween E E ∧ MidRange P K₀ (motK q) ∧ MidRange P K₀ (motK (q.1, q.2.swap)) :=
  mem_filter

theorem cmpBetween_mono {E E' : Finset (K × K)} (h : E ⊆ E') :
    cmpBetween E E ⊆ cmpBetween E' E' := by
  intro q hq
  obtain ⟨h1, h2, hd⟩ := mem_cmpBetween.1 hq
  exact mem_cmpBetween.2 ⟨h h1, h h2, hd⟩

end Middle

/-- **The output of Section 17.1** at `S = L`, in the setting of `ResidueClasses`: for each bound
`b` on the length of the lists, at most `L^{3η}` places of `Λ` are set aside, the others (`G`) are
good; at each good place the two coordinates are normalized (`z ↦ (z − z₀)/a`) so that the
outliers number at most `2nL^{−η}` and each first residue class of an integral coordinate at most
`nL^{−η}` ("a smallest ball of mass at least `α`. It has mass `> 1 − α` and each child has mass
`< α`", `α = L^{−η}`); and (17.2): for every list `J` of at most `b` good places,
`|P \ V_J| ≤ c_V n(L^{−η} + L^{−1/2000})`. A statement, to be proved from (12.1). -/
def GoodStart : Prop :=
  ∀ C ϵ A : ℝ, 0 < ϵ → ϵ < 1 → 1 < A → ∃ η Cs : ℝ, 0 < η ∧ η < ϵ / 4 ∧
    ∀ b : ℕ, ∃ (cV : ℝ) (n₀ : ℕ),
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P →
      ∀ hK : ConjStable K, FewDistances C (P.image (algebraMap K ℂ)) →
      ∀ Λ : Finset (HeightOneSpectrum (𝓞 K)),
        Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) ↑Λ →
        (∀ 𝔭 ∈ Λ, Real.log (2 * #P) ^ ϵ ≤ resChar 𝔭.asIdeal ∧
          (resChar 𝔭.asIdeal : ℝ) ≤ Real.log (2 * #P) ^ A ∧
          Real.log (Ideal.absNorm 𝔭.asIdeal) ≤ Real.sqrt (Real.log (2 * #P) ^ (1 / 200 : ℝ))) →
        ∃ G ⊆ Λ, (#Λ : ℝ) ≤ #G + Real.log (2 * #P) ^ (3 * η) ∧
          ∃ a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K, (∀ 𝔭 c, a 𝔭 c ≠ 0) ∧
          (∀ 𝔭 ∈ G, (#(P.filter fun x => Outlier hK a z₀ 𝔭 x) : ℝ) ≤
            2 * #P * Real.log (2 * #P) ^ (-η)) ∧
          (∀ 𝔭 ∈ G, ∀ j : Fin 2, ∀ x ∈ P, NInt hK a z₀ 𝔭 j x →
            (#(P.filter fun y => NInt hK a z₀ 𝔭 j y ∧ SameRes hK a 𝔭 j x y) : ℝ) ≤
              #P * Real.log (2 * #P) ^ (-η)) ∧
          ∀ J ⊆ G, #J ≤ b → (#(P \ Vset hK a z₀ P Cs J) : ℝ) ≤
            cV * #P * (Real.log (2 * #P) ^ (-η) + Real.log (2 * #P) ^ (-(1 / 2000 : ℝ)))

/-- **Estimate (17.3) of Section 17.2** at `S = L`, `K₀ = exp(L^{3/20})`: there is a fixed `a`
such that for any `a` places `J` (above primes `p ≥ L^ϵ`, normalized by `a, z₀`), the comparisons
`xy, x′y′` with `J ⊆ O(x)`, `y ∈ V_J`, `y′ ∈ P_J`, in the middle range of both target orders,
number at most `c n³ L^{−99}` (Price: `O_a(n³LS^{−100})`). A statement, proved from (13.1) in
`PrescribedLists.lean` (`listComparisons`). -/
def ListComparisons : Prop :=
  ∀ ϵ Cs : ℝ, 0 < ϵ → ∃ m : ℕ, 1 ≤ m ∧ ∃ (c₁₇ : ℝ) (n₀ : ℕ),
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P →
      ∀ (hK : ConjStable K) (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K), (∀ 𝔭 c, a 𝔭 c ≠ 0) →
      ∀ J : Finset (HeightOneSpectrum (𝓞 K)), #J = m →
        (∀ 𝔭 ∈ J, Real.log (2 * #P) ^ ϵ ≤ resChar 𝔭.asIdeal) →
        (#(listCmp hK a z₀ P Cs (Real.exp (Real.log (2 * #P) ^ (3 / 20 : ℝ))) J) : ℝ) ≤
          c₁₇ * #P ^ 3 * Real.log (2 * #P) ^ (-99 : ℝ)

section Basic

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {P : Finset K} {Cs : ℝ}

theorem mem_Vset {J : Finset (HeightOneSpectrum (𝓞 K))} {y : K} :
    y ∈ Vset hK a z₀ P Cs J ↔ y ∈ P ∧ (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 y) ∧
      ∀ I ⊆ J, ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2, (#(jcls hK a z₀ P I c y) : ℝ) ≤
        #P * Real.log (2 * #P) ^ Cs / ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ) := by
  classical
  unfold Vset
  exact mem_filter

theorem Vset_subset (J : Finset (HeightOneSpectrum (𝓞 K))) : Vset hK a z₀ P Cs J ⊆ P :=
  fun _ hy => (mem_Vset.1 hy).1

/-- `V_J` shrinks as `J` grows: `V_{O₁(x)} ⊆ V_J` for `J ⊆ O₁(x)`. -/
theorem Vset_anti {J J' : Finset (HeightOneSpectrum (𝓞 K))} (h : J ⊆ J') :
    Vset hK a z₀ P Cs J' ⊆ Vset hK a z₀ P Cs J := by
  intro y hy
  obtain ⟨hyP, hy1, hy2⟩ := mem_Vset.1 hy
  exact mem_Vset.2 ⟨hyP, fun 𝔭 h𝔭 => hy1 𝔭 (h h𝔭), fun I hI c => hy2 I (hI.trans h) c⟩

theorem mem_outs {T : Finset (HeightOneSpectrum (𝓞 K))} {x : K} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ outs hK a z₀ T x ↔ 𝔭 ∈ T ∧ Outlier hK a z₀ 𝔭 x :=
  mem_filter

theorem outs_subset (T : Finset (HeightOneSpectrum (𝓞 K))) (x : K) : outs hK a z₀ T x ⊆ T :=
  filter_subset _ _

theorem outs_inter [DecidableEq (HeightOneSpectrum (𝓞 K))] {T G : Finset (HeightOneSpectrum (𝓞 K))}
    (hTG : T ⊆ G) (x : K) : outs hK a z₀ G x ∩ T = outs hK a z₀ T x := by
  ext 𝔭
  simp only [mem_inter, mem_outs]
  constructor
  · rintro ⟨⟨-, h⟩, hT⟩
    exact ⟨hT, h⟩
  · rintro ⟨hT, h⟩
    exact ⟨⟨hTG hT, h⟩, hT⟩

theorem mem_segs {T : Finset (HeightOneSpectrum (𝓞 K))} {U : Finset K} {s : K × K} :
    s ∈ segs hK a z₀ P Cs T U ↔ s.1 ∈ U ∧ s.2 ∈ U ∧ s.1 ≠ s.2 ∧
      s.2 ∈ Vset hK a z₀ P Cs (outs hK a z₀ T s.1) ∧
      ∀ 𝔭 ∈ outs hK a z₀ T s.1, ∀ c : Fin 2, NInt hK a z₀ 𝔭 c s.1 →
        ¬ SameRes hK a 𝔭 c s.1 s.2 := by
  unfold segs
  rw [mem_filter, mem_product, and_assoc]

theorem segs_subset_offDiag {T : Finset (HeightOneSpectrum (𝓞 K))} {U : Finset K} (hUP : U ⊆ P) :
    segs hK a z₀ P Cs T U ⊆ P.offDiag := by
  intro s hs
  obtain ⟨h1, h2, hne, -⟩ := mem_segs.1 hs
  exact mem_offDiag.2 ⟨hUP h1, hUP h2, hne⟩

theorem mem_listCmp {K₀ : ℝ} {J : Finset (HeightOneSpectrum (𝓞 K))} {q : (K × K) × (K × K)} :
    q ∈ listCmp hK a z₀ P Cs K₀ J ↔ q ∈ cmpBetween P.offDiag P.offDiag ∧
      (∀ 𝔭 ∈ J, Outlier hK a z₀ 𝔭 q.1.1) ∧ q.1.2 ∈ Vset hK a z₀ P Cs J ∧
      (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 q.2.2) ∧
      MidRange P K₀ (motK q) ∧ MidRange P K₀ (motK (q.1, q.2.swap)) := by
  unfold listCmp
  exact mem_filter

/-- **(17.4) at one place.** Let `x′ − y′ = u(x − y)` with `|u| = 1`, `x` an outlier at `𝔭`, `y`
not, with different residues in every coordinate in which `x` is integral. Then `x′` or `y′` is an
outlier at `𝔭`: the normalized product of the two coordinates of `x − y` has negative order, and
`u ū = 1`. -/
theorem outlier_of_cmp (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) {𝔭 : HeightOneSpectrum (𝓞 K)} {u x y x' y' : K}
    (hu : ‖(u : ℂ)‖ = 1) (hmul : x' - y' = u * (x - y)) (hx : Outlier hK a z₀ 𝔭 x)
    (hy : ¬ Outlier hK a z₀ 𝔭 y) (hs : ∀ c, NInt hK a z₀ 𝔭 c x → ¬ SameRes hK a 𝔭 c x y) :
    Outlier hK a z₀ 𝔭 x' ∨ Outlier hK a z₀ 𝔭 y' := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hx', hy'⟩ := hcon
  set v := 𝔭.valuation K with hv
  -- in a nonintegral coordinate of `x` the difference is larger than `a`
  have hgt : ∀ c, ¬ NInt hK a z₀ 𝔭 c x →
      v (a 𝔭 c) < v (coordHom hK c x - coordHom hK c y) := by
    intro c hc
    have h1 : v (a 𝔭 c) < v (coordHom hK c x - z₀ 𝔭 c) := by
      unfold NInt orderVector at hc
      exact not_le.1 hc
    have h2 : v (coordHom hK c y - z₀ 𝔭 c) ≤ v (a 𝔭 c) := nInt_of_not_outlier hy c
    have h3 : coordHom hK c x - coordHom hK c y =
        (coordHom hK c x - z₀ 𝔭 c) - (coordHom hK c y - z₀ 𝔭 c) := by ring
    rw [h3, Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt h2 h1)]
    exact h1
  -- in an integral coordinate of `x` the difference is a unit times `a`
  have hge : ∀ c, v (a 𝔭 c) ≤ v (coordHom hK c x - coordHom hK c y) := by
    intro c
    by_cases hc : NInt hK a z₀ 𝔭 c x
    · have h1 := val_sub_eq_of_separated hc (nInt_of_not_outlier hy c) (hs c hc)
      rw [Valuation.map_sub_swap, h1]
    · exact (hgt c hc).le
  -- the target differences are integral
  have hle : ∀ c, v (coordHom hK c x' - coordHom hK c y') ≤ v (a 𝔭 c) := fun c =>
    val_sub_le_of_int (nInt_of_not_outlier hy' c) (nInt_of_not_outlier hx' c)
  -- the product of the two coordinates is the same for source and target
  have hprod : v (coordHom hK 0 x' - coordHom hK 0 y') * v (coordHom hK 1 x' - coordHom hK 1 y') =
      v (coordHom hK 0 x - coordHom hK 0 y) * v (coordHom hK 1 x - coordHom hK 1 y) := by
    have e : ∀ c, coordHom hK c x' - coordHom hK c y' =
        coordHom hK c u * (coordHom hK c x - coordHom hK c y) := by
      intro c
      rw [← map_sub, ← map_sub, ← map_mul, hmul]
    have hu1 : v (coordHom hK 0 u) * v (coordHom hK 1 u) = 1 := by
      rw [← Valuation.map_mul, coordHom_zero, coordHom_one, RingHom.id_apply,
        mul_conj_eq_one hu, Valuation.map_one]
    rw [e 0, e 1, Valuation.map_mul, Valuation.map_mul, mul_mul_mul_comm, hu1, one_mul]
  have ha0 : v (a 𝔭 0) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 𝔭 0)
  have ha1 : v (a 𝔭 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 𝔭 1)
  have hlt : v (a 𝔭 0) * v (a 𝔭 1) <
      v (coordHom hK 0 x - coordHom hK 0 y) * v (coordHom hK 1 x - coordHom hK 1 y) := by
    rcases not_and_or.1 hx with h0 | h1
    · calc v (a 𝔭 0) * v (a 𝔭 1) < v (coordHom hK 0 x - coordHom hK 0 y) * v (a 𝔭 1) :=
            (mul_lt_mul_iff_left₀ (pos_iff_ne_zero.2 ha1)).2 (hgt 0 h0)
        _ ≤ _ := mul_le_mul_right (hge 1) _
    · calc v (a 𝔭 0) * v (a 𝔭 1) < v (a 𝔭 0) * v (coordHom hK 1 x - coordHom hK 1 y) :=
            (mul_lt_mul_iff_right₀ (pos_iff_ne_zero.2 ha0)).2 (hgt 1 h1)
        _ ≤ _ := mul_le_mul_left (hge 0) _
  have hle2 : v (coordHom hK 0 x' - coordHom hK 0 y') * v (coordHom hK 1 x' - coordHom hK 1 y') ≤
      v (a 𝔭 0) * v (a 𝔭 1) :=
    (mul_le_mul_left (hle 0) _).trans (mul_le_mul_right (hle 1) _)
  rw [hprod] at hle2
  exact absurd hlt (not_lt.2 hle2)

/-- **(17.4)**: in a comparison of segments, `O₁(x) ⊆ O₁(x′) ∪ O₁(y′)`. -/
theorem outs_subset_union (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {T : Finset (HeightOneSpectrum (𝓞 K))} {U : Finset K} {q : (K × K) × (K × K)}
    (hq : q ∈ cmpBetween (segs hK a z₀ P Cs T U) (segs hK a z₀ P Cs T U)) :
    outs hK a z₀ T q.1.1 ⊆ outs hK a z₀ T q.2.1 ∪ outs hK a z₀ T q.2.2 := by
  obtain ⟨h1, -, hd⟩ := mem_cmpBetween.1 hq
  obtain ⟨-, -, hne, hV, hs⟩ := mem_segs.1 h1
  intro 𝔭 h𝔭
  obtain ⟨h𝔭T, hout⟩ := mem_outs.1 h𝔭
  have hy : ¬ Outlier hK a z₀ 𝔭 q.1.2 := (mem_Vset.1 hV).2.1 𝔭 h𝔭
  rcases outlier_of_cmp ha (norm_motK hne hd) (motK_sub hne) hout hy (hs 𝔭 h𝔭) with h | h
  · exact mem_union_left _ (mem_outs.2 ⟨h𝔭T, h⟩)
  · exact mem_union_right _ (mem_outs.2 ⟨h𝔭T, h⟩)

/-- The two lists of a segment are disjoint: its second point is in `V_{O₁(x)}`. -/
theorem disjoint_outs_of_mem_segs {T : Finset (HeightOneSpectrum (𝓞 K))} {U : Finset K}
    {s : K × K} (hs : s ∈ segs hK a z₀ P Cs T U) :
    Disjoint (outs hK a z₀ T s.1) (outs hK a z₀ T s.2) := by
  obtain ⟨-, -, -, hV, -⟩ := mem_segs.1 hs
  refine disjoint_left.2 fun 𝔭 h1 h2 => ?_
  exact (mem_Vset.1 hV).2.1 𝔭 h1 (mem_outs.1 h2).2

end Basic

/-- **The pairs that share many places.** If every list `O x`, `x ∈ U`, has at most `M` places
and every set of `r` places lies in fewer than `θ` lists of `U`, the pairs of `U` whose lists
share at least `r` places number at most `|U| (M choose r) θ`. -/
theorem card_shared_le {α ι : Type*} [DecidableEq α] [DecidableEq ι] (U : Finset α)
    (O : α → Finset ι) {r M : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) (hM : ∀ x ∈ U, #(O x) ≤ M)
    (hterm : ∀ R : Finset ι, #R = r → (#(U.filter fun x => R ⊆ O x) : ℝ) < θ) :
    (#((U ×ˢ U).filter fun pr => r ≤ #(O pr.1 ∩ O pr.2)) : ℝ) ≤ #U * (M.choose r * θ) := by
  have hsub : (U ×ˢ U).filter (fun pr => r ≤ #(O pr.1 ∩ O pr.2)) ⊆
      U.biUnion fun x => ((O x).powersetCard r).biUnion fun R =>
        (U.filter fun z => R ⊆ O z).image fun z => (x, z) := by
    intro pr hpr
    obtain ⟨hpr, hr⟩ := mem_filter.1 hpr
    obtain ⟨h1, h2⟩ := mem_product.1 hpr
    obtain ⟨R, hR, hRc⟩ := exists_subset_card_eq hr
    refine mem_biUnion.2 ⟨pr.1, h1, mem_biUnion.2 ⟨R, mem_powersetCard.2
      ⟨hR.trans inter_subset_left, hRc⟩, mem_image.2 ⟨pr.2, mem_filter.2
        ⟨h2, hR.trans inter_subset_right⟩, rfl⟩⟩⟩
  have hcard := (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun x _ =>
    card_biUnion_le.trans (sum_le_sum fun R _ => card_image_le)))
  calc (#((U ×ˢ U).filter fun pr => r ≤ #(O pr.1 ∩ O pr.2)) : ℝ) ≤
        ∑ x ∈ U, ∑ R ∈ (O x).powersetCard r, (#(U.filter fun z => R ⊆ O z) : ℝ) := by
        exact_mod_cast hcard
    _ ≤ ∑ x ∈ U, ∑ _R ∈ (O x).powersetCard r, θ :=
        sum_le_sum fun x _ => sum_le_sum fun R hR => (hterm R (mem_powersetCard.1 hR).2).le
    _ ≤ ∑ _x ∈ U, (M.choose r * θ : ℝ) := by
        refine sum_le_sum fun x hx => ?_
        rw [sum_const, card_powersetCard, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose r (hM x hx)) hθ
    _ = #U * (M.choose r * θ) := by rw [sum_const, nsmul_eq_mul]

section Cases

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {P : Finset K} {Cs : ℝ}

/-- **Case 1 of Section 17.3: the union of the recorded groups.** On the record `R ⊆ O₁(x)` of
`x` (`2m` places), one target point is integral at `m` of them, since `R ⊆ O₁(x′) ∪ O₁(y′)`
(17.4) and the target lists are disjoint; so the comparison, or the one with the other target
order, is one of (17.3) for an `m`-sublist `J` of the record. Only the disjointness is used. -/
theorem card_midCmp_records_le [DecidableEq (HeightOneSpectrum (𝓞 K))] {K₀ c : ℝ} {m : ℕ}
    {T : Finset (HeightOneSpectrum (𝓞 K))} {U Ug : Finset K}
    (hUP : U ⊆ P) (hUUg : U ⊆ Ug) (Rf : K → Finset (HeightOneSpectrum (𝓞 K)))
    (hR : ∀ x ∈ Ug, Rf x ⊆ outs hK a z₀ T x ∧ #(Rf x) = 2 * m)
    (hS : ∀ J ⊆ T, #J = m → (#(listCmp hK a z₀ P Cs K₀ J) : ℝ) ≤ c) :
    (#(midCmp P K₀ (segs hK a z₀ P Cs T U)) : ℝ) ≤
      #(Ug.image Rf) * ((2 * m).choose m * (2 * c)) := by
  set sw : (K × K) × (K × K) → (K × K) × (K × K) := fun q => (q.1, q.2.swap) with hsw
  have hsub : midCmp P K₀ (segs hK a z₀ P Cs T U) ⊆ (Ug.image Rf).biUnion fun R =>
      (R.powersetCard m).biUnion fun J =>
        listCmp hK a z₀ P Cs K₀ J ∪ (listCmp hK a z₀ P Cs K₀ J).image sw := by
    intro q hq
    obtain ⟨hqc, hmid1, hmid2⟩ := mem_midCmp.1 hq
    obtain ⟨h1, h2, -⟩ := mem_cmpBetween.1 hqc
    obtain ⟨hx, -, -, hyV, -⟩ := mem_segs.1 h1
    have hxUg := hUUg hx
    obtain ⟨hRx, hRc⟩ := hR q.1.1 hxUg
    have hdisj := disjoint_outs_of_mem_segs h2
    have hqP : q ∈ cmpBetween P.offDiag P.offDiag :=
      cmpBetween_mono (segs_subset_offDiag hUP) hqc
    have hsplit := card_filter_add_card_filter_not (s := Rf q.1.1)
      (fun 𝔭 => 𝔭 ∈ outs hK a z₀ T q.2.2)
    refine mem_biUnion.2 ⟨Rf q.1.1, mem_image_of_mem _ hxUg, ?_⟩
    by_cases hbig : m ≤ #((Rf q.1.1).filter fun 𝔭 => ¬ 𝔭 ∈ outs hK a z₀ T q.2.2)
    · -- `y′` is integral on `m` places of the record: (17.3) in the direct order
      obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq hbig
      have hJR : J ⊆ Rf q.1.1 := hJ.trans (filter_subset _ _)
      have hJx : J ⊆ outs hK a z₀ T q.1.1 := hJR.trans hRx
      refine mem_biUnion.2 ⟨J, mem_powersetCard.2 ⟨hJR, hJc⟩, mem_union_left _ ?_⟩
      refine mem_listCmp.2 ⟨hqP, fun 𝔭 h𝔭 => (mem_outs.1 (hJx h𝔭)).2, Vset_anti hJx hyV, ?_,
        hmid1, hmid2⟩
      intro 𝔭 h𝔭 hout
      have h𝔭T : 𝔭 ∈ T := (mem_outs.1 (hJx h𝔭)).1
      exact (mem_filter.1 (hJ h𝔭)).2 (mem_outs.2 ⟨h𝔭T, hout⟩)
    · -- `x′` is integral on `m` places of the record: (17.3) in the other target order
      have hbig' : m ≤ #((Rf q.1.1).filter fun 𝔭 => 𝔭 ∈ outs hK a z₀ T q.2.2) := by omega
      obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq hbig'
      have hJR : J ⊆ Rf q.1.1 := hJ.trans (filter_subset _ _)
      have hJx : J ⊆ outs hK a z₀ T q.1.1 := hJR.trans hRx
      refine mem_biUnion.2 ⟨J, mem_powersetCard.2 ⟨hJR, hJc⟩, mem_union_right _ ?_⟩
      refine mem_image.2 ⟨sw q, ?_, rfl⟩
      refine mem_listCmp.2 ⟨swap_mem_cmp hqP, fun 𝔭 h𝔭 => (mem_outs.1 (hJx h𝔭)).2,
        Vset_anti hJx hyV, ?_, hmid2, hmid1⟩
      intro 𝔭 h𝔭 hout
      have hy' : 𝔭 ∈ outs hK a z₀ T q.2.2 := (mem_filter.1 (hJ h𝔭)).2
      have hx' : 𝔭 ∈ outs hK a z₀ T q.2.1 := mem_outs.2 ⟨(mem_outs.1 hy').1, hout⟩
      exact disjoint_left.1 hdisj hx' hy'
  have hcard : #(midCmp P K₀ (segs hK a z₀ P Cs T U)) ≤ ∑ R ∈ Ug.image Rf,
      ∑ J ∈ R.powersetCard m, (#(listCmp hK a z₀ P Cs K₀ J) + #(listCmp hK a z₀ P Cs K₀ J)) :=
    (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun R _ =>
      card_biUnion_le.trans (sum_le_sum fun J _ =>
        (card_union_le _ _).trans (add_le_add le_rfl card_image_le))))
  have hcast : (#(midCmp P K₀ (segs hK a z₀ P Cs T U)) : ℝ) ≤ ∑ R ∈ Ug.image Rf,
      ∑ J ∈ R.powersetCard m,
        ((#(listCmp hK a z₀ P Cs K₀ J) : ℝ) + #(listCmp hK a z₀ P Cs K₀ J)) := by
    exact_mod_cast hcard
  refine hcast.trans ?_
  calc _ ≤ ∑ _R ∈ Ug.image Rf, ((2 * m).choose m * (2 * c) : ℝ) := by
        refine sum_le_sum fun R hRm => ?_
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hRm
        obtain ⟨hRx, hRc⟩ := hR x hx
        calc _ ≤ ∑ _J ∈ (Rf x).powersetCard m, (2 * c) := by
              refine sum_le_sum fun J hJ => ?_
              obtain ⟨hJR, hJc⟩ := mem_powersetCard.1 hJ
              have := hS J (hJR.trans (hRx.trans (outs_subset _ _))) hJc
              linarith
          _ = _ := by rw [sum_const, card_powersetCard, hRc, nsmul_eq_mul]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- **Case 2 of Section 17.3: the final remainder.** By (17.4), `O₁(x)` (at least `4m` places)
lies in `O₁(x′) ∪ O₁(y′)`, so one target point shares at least `2m` places with `x`: the first
match of the comparison, in one of the two target orders, lies in the fixed set `Π` of such pairs.
Then (13.1) with `Π` as a single part, in both orders. -/
theorem card_midCmp_remainder_le (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {K₀ CI CG lam : ℝ} {m : ℕ} {T : Finset (HeightOneSpectrum (𝓞 K))} {U : Finset K}
    (hUP : U ⊆ P) (hPL : PointLineBound CI) (hCI : 0 ≤ CI)
    (hGK : RichMotionTail (P.image (algebraMap K ℂ)) CG) (hCG : 0 ≤ CG) (hl : 0 ≤ lam)
    (hK₀ : 2 ≤ K₀) (h4m : ∀ x ∈ U, 4 * m ≤ #(outs hK a z₀ T x))
    (hSh : (#((U ×ˢ U).filter fun pr =>
      2 * m ≤ #(outs hK a z₀ T pr.1 ∩ outs hK a z₀ T pr.2)) : ℝ) ≤ lam * #P ^ 2) :
    (#(midCmp P K₀ (segs hK a z₀ P Cs T U)) : ℝ) ≤ 2 * (#P ^ 3 * (1 / K₀ + 2 * CI *
      (CG ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) * (2 * Real.log (2 * #P) + 1) +
        10 * CG ^ (2 / 3 : ℝ) * K₀ ^ (-(1 / 3) : ℝ) + 4 * CG / K₀ + 2 / K₀))) := by
  set Sh := (U ×ˢ U).filter fun pr => 2 * m ≤ #(outs hK a z₀ T pr.1 ∩ outs hK a z₀ T pr.2)
    with hShdef
  set 𝒬 := (cmpBetween P.offDiag P.offDiag).filter fun q =>
    (q.1.1, q.2.1) ∈ Sh ∧ MidRange P K₀ (motK q) with h𝒬
  set sw : (K × K) × (K × K) → (K × K) × (K × K) := fun q => (q.1, q.2.swap) with hsw
  have hsub : midCmp P K₀ (segs hK a z₀ P Cs T U) ⊆ 𝒬 ∪ 𝒬.image sw := by
    intro q hq
    obtain ⟨hqc, hmid1, hmid2⟩ := mem_midCmp.1 hq
    obtain ⟨h1, h2, -⟩ := mem_cmpBetween.1 hqc
    obtain ⟨hx, -, -, -, -⟩ := mem_segs.1 h1
    obtain ⟨hx', hy', -, -, -⟩ := mem_segs.1 h2
    have hqP : q ∈ cmpBetween P.offDiag P.offDiag :=
      cmpBetween_mono (segs_subset_offDiag hUP) hqc
    have hcov := outs_subset_union ha hqc
    have hsplit : #(outs hK a z₀ T q.1.1) ≤ #(outs hK a z₀ T q.1.1 ∩ outs hK a z₀ T q.2.1) +
        #(outs hK a z₀ T q.1.1 ∩ outs hK a z₀ T q.2.2) := by
      calc #(outs hK a z₀ T q.1.1) =
            #(outs hK a z₀ T q.1.1 ∩ (outs hK a z₀ T q.2.1 ∪ outs hK a z₀ T q.2.2)) := by
            rw [inter_eq_left.2 hcov]
        _ = #((outs hK a z₀ T q.1.1 ∩ outs hK a z₀ T q.2.1) ∪
            (outs hK a z₀ T q.1.1 ∩ outs hK a z₀ T q.2.2)) := by rw [inter_union_distrib_left]
        _ ≤ _ := card_union_le _ _
    have h4 := h4m q.1.1 hx
    by_cases hc : 2 * m ≤ #(outs hK a z₀ T q.1.1 ∩ outs hK a z₀ T q.2.1)
    · exact mem_union_left _ (mem_filter.2 ⟨hqP, mem_filter.2 ⟨mem_product.2 ⟨hx, hx'⟩, hc⟩,
        hmid1⟩)
    · have hc' : 2 * m ≤ #(outs hK a z₀ T q.1.1 ∩ outs hK a z₀ T q.2.2) := by omega
      exact mem_union_right _ (mem_image.2 ⟨sw q, mem_filter.2 ⟨swap_mem_cmp hqP,
        mem_filter.2 ⟨mem_product.2 ⟨hx, hy'⟩, hc'⟩, hmid2⟩, rfl⟩)
  have hcard : (#(midCmp P K₀ (segs hK a z₀ P Cs T U)) : ℝ) ≤ #𝒬 + #𝒬 := by
    have := (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add le_rfl card_image_le))
    exact_mod_cast this
  -- (13.1) with the single part `Sh`
  have hpart : ∀ j : Unit, (#((P ×ˢ P).filter fun pr =>
      (if pr ∈ Sh then some () else none) = some j) : ℝ) ≤ lam * #P ^ 2 := by
    intro j
    refine le_trans ?_ hSh
    refine Nat.cast_le.2 (card_le_card fun pr hpr => ?_)
    have h := (mem_filter.1 hpr).2
    by_contra hn
    rw [ite_eq_right hn] at h
    exact Option.some_ne_none j h.symm
  have hmid : ∀ q ∈ 𝒬, MidRange P K₀ (motK q) := fun q hq => (mem_filter.1 hq).2.2
  have hmk : ∀ q ∈ 𝒬, (if (q.1.1, q.2.1) ∈ Sh then some () else none) = some () := by
    intro q hq
    rw [ite_eq_left (mem_filter.1 hq).2.1]
  have h131 := card_mid_marked_le (P := P) hPL hCI hGK hCG hl hK₀
    (fun pr => if pr ∈ Sh then some () else none) (fun _ => ()) hpart (filter_subset _ _) hmid
    hmk
  linarith

/-- **The partner count of Section 17.3.** If each `x ∈ U` has `1 + |P \ V_{O₁(x)}| + 2|O₁(x)|ν ≤
e`, where `ν` bounds the child masses, the segments number at least `|U|(|U| − e)`. -/
theorem card_segs_ge {T : Finset (HeightOneSpectrum (𝓞 K))} {U : Finset K} (hUP : U ⊆ P)
    {ν e : ℝ} (hν : 0 ≤ ν)
    (hChild : ∀ 𝔭 ∈ T, ∀ j : Fin 2, ∀ x ∈ P, NInt hK a z₀ 𝔭 j x →
      (#(P.filter fun y => NInt hK a z₀ 𝔭 j y ∧ SameRes hK a 𝔭 j x y) : ℝ) ≤ ν)
    (he : ∀ x ∈ U, 1 + (#(P \ Vset hK a z₀ P Cs (outs hK a z₀ T x)) : ℝ) +
      2 * #(outs hK a z₀ T x) * ν ≤ e) :
    (#U : ℝ) * (#U - e) ≤ #(segs hK a z₀ P Cs T U) := by
  classical
  set S := segs hK a z₀ P Cs T U with hS
  have hSsub : S ⊆ U ×ˢ U := fun s hs => by
    obtain ⟨h1, h2, -⟩ := mem_segs.1 hs
    exact mem_product.2 ⟨h1, h2⟩
  have hcount : (#S : ℝ) = ∑ x ∈ U, (#(U.filter fun y => (x, y) ∈ S) : ℝ) := by
    calc (#S : ℝ) = #((U ×ˢ U).filter fun s => s ∈ S) := by
          rw [filter_mem_eq_inter, inter_eq_right.2 hSsub]
      _ = ∑ s ∈ U ×ˢ U, if s ∈ S then (1 : ℝ) else 0 := natCast_card_filter _ _
      _ = ∑ x ∈ U, ∑ y ∈ U, if (x, y) ∈ S then (1 : ℝ) else 0 := sum_product _ _ _
      _ = ∑ x ∈ U, (#(U.filter fun y => (x, y) ∈ S) : ℝ) :=
          sum_congr rfl fun x _ => (natCast_card_filter _ _).symm
  -- each point loses at most `e` partners
  have hper : ∀ x ∈ U, (#U : ℝ) - e ≤ #(U.filter fun y => (x, y) ∈ S) := by
    intro x hx
    set Ch : HeightOneSpectrum (𝓞 K) → Fin 2 → Finset K := fun 𝔭 j =>
      if NInt hK a z₀ 𝔭 j x then P.filter (fun y => NInt hK a z₀ 𝔭 j y ∧ SameRes hK a 𝔭 j x y)
      else ∅ with hCh
    set Dx := (outs hK a z₀ T x).biUnion fun 𝔭 => (univ : Finset (Fin 2)).biUnion fun j => Ch 𝔭 j
      with hDx
    set B := insert x ((P \ Vset hK a z₀ P Cs (outs hK a z₀ T x)) ∪ Dx) with hB
    have hcover : U ⊆ (U.filter fun y => (x, y) ∈ S) ∪ B := by
      intro y hy
      by_cases hyS : (x, y) ∈ S
      · exact mem_union_left _ (mem_filter.2 ⟨hy, hyS⟩)
      · refine mem_union_right _ ?_
        by_contra hyB
        apply hyS
        rw [hB, mem_insert, not_or, mem_union, not_or] at hyB
        obtain ⟨hne, hyV, hyC⟩ := hyB
        have hyV' : y ∈ Vset hK a z₀ P Cs (outs hK a z₀ T x) := by
          by_contra h
          exact hyV (mem_sdiff.2 ⟨hUP hy, h⟩)
        refine mem_segs.2 ⟨hx, hy, Ne.symm hne, hyV', ?_⟩
        intro 𝔭 h𝔭 j hj hsame
        apply hyC
        refine mem_biUnion.2 ⟨𝔭, h𝔭, mem_biUnion.2 ⟨j, mem_univ _, ?_⟩⟩
        rw [hCh]
        simp only [hj, ↓reduceIte]
        exact mem_filter.2 ⟨hUP hy, nInt_of_not_outlier ((mem_Vset.1 hyV').2.1 𝔭 h𝔭) j, hsame⟩
    have hDcard : (#Dx : ℝ) ≤ 2 * #(outs hK a z₀ T x) * ν := by
      have h1 : #Dx ≤ ∑ 𝔭 ∈ outs hK a z₀ T x, ∑ j : Fin 2, #(Ch 𝔭 j) :=
        card_biUnion_le.trans (sum_le_sum fun 𝔭 _ => card_biUnion_le)
      have h2 : (#Dx : ℝ) ≤ ∑ 𝔭 ∈ outs hK a z₀ T x, ∑ j : Fin 2, (#(Ch 𝔭 j) : ℝ) := by
        exact_mod_cast h1
      refine h2.trans ?_
      calc _ ≤ ∑ _𝔭 ∈ outs hK a z₀ T x, ∑ _j : Fin 2, ν := by
            refine sum_le_sum fun 𝔭 h𝔭 => sum_le_sum fun j _ => ?_
            rw [hCh]
            by_cases hj : NInt hK a z₀ 𝔭 j x
            · simp only [hj, ↓reduceIte]
              exact hChild 𝔭 (outs_subset _ _ h𝔭) j x (hUP hx) hj
            · simp only [hj, ↓reduceIte, card_empty, Nat.cast_zero]
              exact hν
        _ = 2 * #(outs hK a z₀ T x) * ν := by
            rw [sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
            push_cast
            ring
    have hBcard : (#B : ℝ) ≤ 1 + #(P \ Vset hK a z₀ P Cs (outs hK a z₀ T x)) + #Dx := by
      have h1 : #B ≤ #((P \ Vset hK a z₀ P Cs (outs hK a z₀ T x)) ∪ Dx) + 1 := card_insert_le _ _
      have h2 := card_union_le (P \ Vset hK a z₀ P Cs (outs hK a z₀ T x)) Dx
      have h3 : #B ≤ 1 + #(P \ Vset hK a z₀ P Cs (outs hK a z₀ T x)) + #Dx := by omega
      exact_mod_cast h3
    have h1 : (#U : ℝ) ≤ #(U.filter fun y => (x, y) ∈ S) + #B := by
      exact_mod_cast (card_le_card hcover).trans (card_union_le _ _)
    linarith [he x hx]
  rw [hcount]
  calc (#U : ℝ) * (#U - e) = ∑ _x ∈ U, ((#U : ℝ) - e) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum hper

omit [NumberField K] in
/-- **The rectangle bound** for a set `E` of segments of `P` with at least `ν` members, whose
comparisons in the middle range of both target orders number at most `M`: the Cauchy–Schwarz
bound `|E|² ≤ D(P) · #cmp(E, E)` with `D(P) ≤ Cn/√L` and the ends `4C_G n³(4 + 6 log K₀)` fails
when `Cn/√L · (4C_G n³(4 + 6 log K₀) + M) < ν²`. -/
theorem false_of_segs {E : Finset (K × K)} (hE : E ⊆ P.offDiag) {C CG K₀ ν M : ℝ}
    (hFD : FewDistances C (P.image (algebraMap K ℂ))) (hCG : 0 ≤ CG)
    (hGK : RichMotionTail (P.image (algebraMap K ℂ)) CG) (hK₀ : 2 ≤ K₀) (hn : (0 : ℝ) < #P)
    (hL : 0 < Real.log (2 * #P)) (hν : 0 ≤ ν) (hEν : ν ≤ #E)
    (hM : (#(midCmp P K₀ E) : ℝ) ≤ M)
    (hfinal : max C 0 * #P / √(Real.log (2 * #P)) *
      (4 * (CG * #P ^ 3 * (4 + 6 * Real.log K₀)) + M) < ν ^ 2) : False := by
  have hrect := sq_card_le_D_mul_cmp P hE
  have hinj : Function.Injective (algebraMap K ℂ) := (algebraMap K ℂ).injective
  have hcardimg : #(P.image (algebraMap K ℂ)) = #P := card_image_of_injective _ hinj
  set L := Real.log (2 * (#P : ℝ)) with hLdef
  have hs : 0 < √L := Real.sqrt_pos.2 hL
  have hDist : (D (P.image (algebraMap K ℂ)) : ℝ) ≤ max C 0 * #P / √L := by
    have h := hFD
    unfold FewDistances at h
    rw [hcardimg] at h
    refine h.trans ?_
    have : 0 ≤ (#P : ℝ) / √L := div_nonneg hn.le hs.le
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  -- the comparisons of `E`: the ends and the middle range
  have hsplit := card_filter_add_card_filter_not (s := cmpBetween E E)
    (fun q => MidRange P K₀ (motK q) ∧ MidRange P K₀ (motK (q.1, q.2.swap)))
  have hmideq : midCmp P K₀ E = (cmpBetween E E).filter
      (fun q => MidRange P K₀ (motK q) ∧ MidRange P K₀ (motK (q.1, q.2.swap))) := rfl
  have hends : #((cmpBetween E E).filter fun q =>
      ¬ (MidRange P K₀ (motK q) ∧ MidRange P K₀ (motK (q.1, q.2.swap)))) ≤
      #((cmpBetween P.offDiag P.offDiag).filter fun q =>
        ¬ (MidRange P K₀ (motK q) ∧ MidRange P K₀ (motK (q.1, q.2.swap)))) :=
    card_le_card (filter_subset_filter _ (cmpBetween_mono hE))
  have hends' := card_cmp_not_mid_le hCG hGK hK₀ (P := P)
  have hX : (#(cmpBetween E E) : ℝ) ≤ 4 * (CG * #P ^ 3 * (4 + 6 * Real.log K₀)) + M := by
    have h1 : (#(cmpBetween E E) : ℝ) = #(midCmp P K₀ E) + #((cmpBetween E E).filter fun q =>
        ¬ (MidRange P K₀ (motK q) ∧ MidRange P K₀ (motK (q.1, q.2.swap)))) := by
      rw [hmideq]
      exact_mod_cast hsplit.symm
    have h2 : (#((cmpBetween E E).filter fun q =>
        ¬ (MidRange P K₀ (motK q) ∧ MidRange P K₀ (motK (q.1, q.2.swap)))) : ℝ) ≤
        #((cmpBetween P.offDiag P.offDiag).filter fun q =>
          ¬ (MidRange P K₀ (motK q) ∧ MidRange P K₀ (motK (q.1, q.2.swap)))) := by
      exact_mod_cast hends
    linarith
  have hX0 : (0 : ℝ) ≤ #(cmpBetween E E) := Nat.cast_nonneg _
  have hsq : ν ^ 2 ≤ (#E : ℝ) ^ 2 := pow_le_pow_left₀ hν hEν 2
  have hDX : (D (P.image (algebraMap K ℂ)) : ℝ) * #(cmpBetween E E) ≤
      max C 0 * #P / √L * (4 * (CG * #P ^ 3 * (4 + 6 * Real.log K₀)) + M) :=
    mul_le_mul hDist hX hX0 (div_nonneg (mul_nonneg (le_max_right _ _) hn.le) hs.le)
  linarith

/-- **The contradiction of Section 17.3 for one choice of `U`** (the groups or the remainder):
the segments of `U` number at least `ν₀²/2` by the partner count, their comparisons in the middle
range at most `n³ M_c`; the rectangle bound fails. -/
theorem false_of_large_U {T G : Finset (HeightOneSpectrum (𝓞 K))} (hTG : T ⊆ G) {U : Finset K}
    (hUP : U ⊆ P) {η cV C CG K₀ ν₀ Mc : ℝ} {m : ℕ} (hn : (0 : ℝ) < #P)
    (hL : 0 < Real.log (2 * #P)) (hK₀ : 2 ≤ K₀)
    (hUb : ∀ x ∈ U, #(outs hK a z₀ T x) ≤ 400 * m)
    (hChild : ∀ 𝔭 ∈ G, ∀ j : Fin 2, ∀ x ∈ P, NInt hK a z₀ 𝔭 j x →
      (#(P.filter fun y => NInt hK a z₀ 𝔭 j y ∧ SameRes hK a 𝔭 j x y) : ℝ) ≤
        #P * Real.log (2 * #P) ^ (-η))
    (hV : ∀ J ⊆ G, #J ≤ 400 * m → (#(P \ Vset hK a z₀ P Cs J) : ℝ) ≤
      cV * #P * (Real.log (2 * #P) ^ (-η) + Real.log (2 * #P) ^ (-(1 / 2000 : ℝ))))
    (hFD : FewDistances C (P.image (algebraMap K ℂ))) (hCG : 0 ≤ CG)
    (hGK : RichMotionTail (P.image (algebraMap K ℂ)) CG) (hν₀ : 0 ≤ ν₀) (hUν : ν₀ ≤ #U)
    (hsmall : 1 + cV * #P * (Real.log (2 * #P) ^ (-η) + Real.log (2 * #P) ^ (-(1 / 2000 : ℝ))) +
      800 * m * (#P * Real.log (2 * #P) ^ (-η)) ≤ ν₀ / 2)
    (hM : (#(midCmp P K₀ (segs hK a z₀ P Cs T U)) : ℝ) ≤ #P ^ 3 * Mc)
    (hmain : max C 0 * #P / √(Real.log (2 * #P)) *
      (4 * (CG * #P ^ 3 * (4 + 6 * Real.log K₀)) + #P ^ 3 * Mc) < (ν₀ ^ 2 / 2) ^ 2) : False := by
  set L := Real.log (2 * (#P : ℝ)) with hLdef
  set e := 1 + cV * #P * (L ^ (-η) + L ^ (-(1 / 2000 : ℝ))) + 800 * m * (#P * L ^ (-η)) with he
  have hν : 0 ≤ (#P : ℝ) * L ^ (-η) := mul_nonneg hn.le (Real.rpow_nonneg hL.le _)
  have hexcl : ∀ x ∈ U, 1 + (#(P \ Vset hK a z₀ P Cs (outs hK a z₀ T x)) : ℝ) +
      2 * #(outs hK a z₀ T x) * (#P * L ^ (-η)) ≤ e := by
    intro x hx
    have hJ := hV (outs hK a z₀ T x) ((outs_subset _ _).trans hTG) (hUb x hx)
    have hb : (#(outs hK a z₀ T x) : ℝ) ≤ 400 * m := by exact_mod_cast hUb x hx
    have h2 : 2 * (#(outs hK a z₀ T x) : ℝ) * (#P * L ^ (-η)) ≤ 800 * m * (#P * L ^ (-η)) := by
      have := mul_le_mul_of_nonneg_right hb hν
      linarith
    linarith
  have hseg := card_segs_ge (hK := hK) (a := a) (z₀ := z₀) (Cs := Cs) (T := T) hUP hν
    (fun 𝔭 h𝔭 j x hx hj => hChild 𝔭 (hTG h𝔭) j x hx hj) hexcl
  have hE : ν₀ ^ 2 / 2 ≤ #(segs hK a z₀ P Cs T U) := by
    have hU0 : (0 : ℝ) ≤ #U := Nat.cast_nonneg _
    have h1 : (#U : ℝ) / 2 ≤ #U - e := by linarith
    have h2 : (#U : ℝ) * (#U / 2) ≤ #U * (#U - e) := mul_le_mul_of_nonneg_left h1 hU0
    have h3 : ν₀ ^ 2 ≤ (#U : ℝ) ^ 2 := pow_le_pow_left₀ hν₀ hUν 2
    nlinarith
  exact false_of_segs (segs_subset_offDiag hUP) hFD hCG hGK hK₀ hn hL (by positivity) hE hM hmain

open scoped Classical in
set_option maxHeartbeats 4000000 in
/-- **Section 17.3.** Suppose more than `nL^{−β}` points have more than `400m` outlier places in
`G`. A dyadic range `k ≤ |O(x)| < 2k` holds a share `1/N` of them (`exists_dyadic`); sampling with
probability `p = 100m/k` keeps half of these with `4m ≤ |O₁(x)| ≤ 400m` sampled outliers
(`exists_sample`); the records (`exists_records`) split them into groups and a remainder, and the
larger part `U` has at least `ν₀ = nL^{−β}/(4N)` points. Its segments contradict the rectangle
bound, by Case 1 (`card_midCmp_records_le`, with (17.3)) or Case 2 (`card_midCmp_remainder_le`,
with (13.1)). -/
theorem false_of_many_outliers (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) {G : Finset (HeightOneSpectrum (𝓞 K))}
    {η β cV c₁₇ C CI CG Nb K₀ Mc : ℝ} {m : ℕ} (hm : 1 ≤ m) (hn : (0 : ℝ) < #P)
    (hL1 : 1 ≤ Real.log (2 * #P)) (hK₀ : 2 ≤ K₀) (hNb : 0 < Nb)
    (hChild : ∀ 𝔭 ∈ G, ∀ j : Fin 2, ∀ x ∈ P, NInt hK a z₀ 𝔭 j x →
      (#(P.filter fun y => NInt hK a z₀ 𝔭 j y ∧ SameRes hK a 𝔭 j x y) : ℝ) ≤
        #P * Real.log (2 * #P) ^ (-η))
    (hV : ∀ J ⊆ G, #J ≤ 400 * m → (#(P \ Vset hK a z₀ P Cs J) : ℝ) ≤
      cV * #P * (Real.log (2 * #P) ^ (-η) + Real.log (2 * #P) ^ (-(1 / 2000 : ℝ))))
    (hLC : ∀ J ⊆ G, #J = m → (#(listCmp hK a z₀ P Cs K₀ J) : ℝ) ≤
      c₁₇ * #P ^ 3 * Real.log (2 * #P) ^ (-99 : ℝ))
    (hFD : FewDistances C (P.image (algebraMap K ℂ))) (hPL : PointLineBound CI) (hCI : 0 ≤ CI)
    (hCG : 0 ≤ CG) (hGK : RichMotionTail (P.image (algebraMap K ℂ)) CG)
    (hN : (Nat.log 2 #G + 1 : ℝ) ≤ Nb)
    (hsmall : 1 + cV * #P * (Real.log (2 * #P) ^ (-η) + Real.log (2 * #P) ^ (-(1 / 2000 : ℝ))) +
      800 * m * (#P * Real.log (2 * #P) ^ (-η)) ≤ #P * Real.log (2 * #P) ^ (-β) / (4 * Nb) / 2)
    (hbin : ((400 * m).choose (2 * m) : ℝ) * Real.log (2 * #P) ^ (-50 : ℝ) ≤
      Real.log (2 * #P) ^ (-4 : ℝ))
    (hMc1 : 2 * ((2 * m).choose m : ℝ) * max c₁₇ 0 ≤ Mc)
    (hMc2 : 2 * (1 + 2 * CI * (3 * CG ^ (1 / 2 : ℝ) + 10 * CG ^ (2 / 3 : ℝ) + 4 * CG + 2)) ≤ Mc)
    (hmain : max C 0 * #P / √(Real.log (2 * #P)) *
      (4 * (CG * #P ^ 3 * (4 + 6 * Real.log K₀)) + #P ^ 3 * Mc) <
        ((#P * Real.log (2 * #P) ^ (-β) / (4 * Nb)) ^ 2 / 2) ^ 2)
    (hmany : (#P : ℝ) * Real.log (2 * #P) ^ (-β) <
      #(P.filter fun x => 400 * m < #(outs hK a z₀ G x))) : False := by
  set L := Real.log (2 * (#P : ℝ)) with hLdef
  have hL0 : 0 < L := by linarith
  set X := P.filter fun x => 400 * m < #(outs hK a z₀ G x) with hXdef
  -- a dyadic range
  obtain ⟨i, -, hXi⟩ := exists_dyadic X (fun x => #(outs hK a z₀ G x)) (M := #G)
    (fun x _ => card_le_card (outs_subset _ _))
  set Xi := X.filter fun x => Nat.log 2 #(outs hK a z₀ G x) = i with hXidef
  have hXiR : (#X : ℝ) ≤ Nb * #Xi := by
    have h1 : (#X : ℝ) ≤ ((Nat.log 2 #G + 1 : ℕ) : ℝ) * #Xi := by exact_mod_cast hXi
    push_cast at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg _))
  have hXpos : (0 : ℝ) < #X := lt_of_le_of_lt (mul_nonneg hn.le (Real.rpow_nonneg hL0.le _)) hmany
  have hXi0 : 0 < #Xi := by
    by_contra h0
    have h1 : #Xi = 0 := by omega
    rw [h1, Nat.cast_zero, mul_zero] at hXiR
    linarith
  obtain ⟨x₀, hx₀⟩ := card_pos.1 hXi0
  have hrange : ∀ x ∈ Xi, 2 ^ i ≤ #(outs hK a z₀ G x) ∧ #(outs hK a z₀ G x) < 2 * 2 ^ i := by
    intro x hx
    obtain ⟨hxX, hlog⟩ := mem_filter.1 hx
    have hpos : #(outs hK a z₀ G x) ≠ 0 := by
      have := (mem_filter.1 hxX).2
      omega
    have h1 := Nat.pow_log_le_self 2 hpos
    have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) #(outs hK a z₀ G x)
    rw [hlog] at h1 h2
    rw [pow_succ] at h2
    exact ⟨h1, by omega⟩
  have hk : 200 * m < 2 ^ i := by
    have h1 := (hrange x₀ hx₀).2
    have h2 := (mem_filter.1 (mem_filter.1 hx₀).1).2
    omega
  set k : ℝ := ((2 ^ i : ℕ) : ℝ) with hkdef
  have hk' : 200 * (m : ℝ) < k := by
    rw [hkdef]
    exact_mod_cast hk
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hkpos : 0 < k := by linarith
  -- the sample
  set p : ℝ := 100 * m / k with hpdef
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by
    rw [hpdef, div_lt_one hkpos]
    linarith
  have hpk : p * k = 100 * m := by
    rw [hpdef]
    field_simp
  have hμ : ∀ x ∈ Xi, 100 * (m : ℝ) ≤ p * #(outs hK a z₀ G x) ∧
      p * #(outs hK a z₀ G x) < 200 * m := by
    intro x hx
    obtain ⟨h1, h2⟩ := hrange x hx
    have h1' : k ≤ (#(outs hK a z₀ G x) : ℝ) := by
      rw [hkdef]
      exact_mod_cast h1
    have h2' : (#(outs hK a z₀ G x) : ℝ) < 2 * k := by
      rw [hkdef]
      exact_mod_cast h2
    constructor
    · calc 100 * (m : ℝ) = p * k := hpk.symm
        _ ≤ p * #(outs hK a z₀ G x) := mul_le_mul_of_nonneg_left h1' hp0.le
    · calc p * #(outs hK a z₀ G x) < p * (2 * k) := mul_lt_mul_of_pos_left h2' hp0
        _ = 200 * m := by linear_combination 2 * hpk
  have hvar : ∀ x ∈ Xi, 2 * (p * (1 - p) * #(outs hK a z₀ G x)) ≤ (50 * (m : ℝ)) ^ 2 := by
    intro x hx
    have h1 := (hμ x hx).2
    have h3 : 0 ≤ p * #(outs hK a z₀ G x) := by positivity
    have h2 : p * (1 - p) * #(outs hK a z₀ G x) ≤ p * #(outs hK a z₀ G x) := by nlinarith
    nlinarith
  obtain ⟨T, hTG, hT⟩ := exists_sample Xi (outs hK a z₀ G) (fun x _ => outs_subset _ _) hp0 hp1
    (by positivity : (0 : ℝ) < 50 * m) hvar
  set W₀ := Xi.filter fun x =>
    ((#(outs hK a z₀ G x ∩ T) : ℝ) - p * #(outs hK a z₀ G x)) ^ 2 < (50 * (m : ℝ)) ^ 2 with hW₀
  have hW₀b : ∀ x ∈ W₀, 4 * m ≤ #(outs hK a z₀ T x) ∧ #(outs hK a z₀ T x) ≤ 400 * m := by
    intro x hx
    obtain ⟨hxi, hsq⟩ := mem_filter.1 hx
    rw [outs_inter hTG] at hsq
    have habs := abs_lt.1 (abs_lt_of_sq_lt_sq hsq (by positivity))
    obtain ⟨h1, h2⟩ := hμ x hxi
    have hlo : (4 * m : ℝ) ≤ #(outs hK a z₀ T x) := by linarith [habs.1]
    have hhi : (#(outs hK a z₀ T x) : ℝ) ≤ 400 * m := by linarith [habs.2]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hW₀P : W₀ ⊆ P := (filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))
  -- the records
  have hθ : (0 : ℝ) < #P * L ^ (-50 : ℝ) := mul_pos hn (Real.rpow_pos_of_pos hL0 _)
  obtain ⟨Ug, Wf, Rf, hUg, hWf, hcov, hR, himg, hterm⟩ :=
    exists_records (outs hK a z₀ T) (2 * m) hθ W₀
  -- the larger part has at least `ν₀` points
  set ν₀ := (#P : ℝ) * L ^ (-β) / (4 * Nb) with hν₀
  have hν₀0 : 0 ≤ ν₀ := by positivity
  have h4ν : 4 * Nb * ν₀ = #P * L ^ (-β) := by
    rw [hν₀]
    field_simp
  have hXi4 : 4 * ν₀ ≤ #Xi := by
    have h2 : Nb * (4 * ν₀) ≤ Nb * #Xi := by nlinarith
    exact le_of_mul_le_mul_left h2 hNb
  have hW₀2 : 2 * ν₀ ≤ #W₀ := by
    have : (#Xi : ℝ) ≤ 2 * #W₀ := hT
    linarith
  have hcovR : (#W₀ : ℝ) ≤ #Ug + #Wf := by exact_mod_cast hcov
  have hChildG := hChild
  by_cases hcase : #Wf ≤ #Ug
  · -- `U` is the union of the recorded groups
    have hUν : ν₀ ≤ #Ug := by
      have : (#Wf : ℝ) ≤ #Ug := by exact_mod_cast hcase
      linarith
    have hUgP : Ug ⊆ P := hUg.trans hW₀P
    have hS : ∀ J ⊆ T, #J = m → (#(listCmp hK a z₀ P Cs K₀ J) : ℝ) ≤
        max c₁₇ 0 * #P ^ 3 * L ^ (-99 : ℝ) := by
      intro J hJ hJc
      refine (hLC J (hJ.trans hTG) hJc).trans ?_
      have h0 : 0 ≤ (#P : ℝ) ^ 3 * L ^ (-99 : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_right (le_max_left c₁₇ 0) h0
      linarith
    have hrec := card_midCmp_records_le (hK := hK) (a := a) (z₀ := z₀) (P := P) (Cs := Cs)
      (K₀ := K₀) (T := T) hUgP le_rfl Rf hR hS
    have hsplit99 : L ^ (-99 : ℝ) = L ^ (-50 : ℝ) * L ^ (-49 : ℝ) := by
      rw [← Real.rpow_add hL0]
      norm_num
    have h49 : L ^ (-49 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    have h49' : 0 ≤ L ^ (-49 : ℝ) := Real.rpow_nonneg hL0.le _
    have himgR : (#P : ℝ) * L ^ (-50 : ℝ) * #(Ug.image Rf) ≤ #P :=
      himg.trans (by exact_mod_cast card_le_card hUgP)
    have hc0 : 0 ≤ max c₁₇ 0 := le_max_right _ _
    have hch : (0 : ℝ) ≤ (2 * m).choose m := Nat.cast_nonneg _
    have hM : (#(midCmp P K₀ (segs hK a z₀ P Cs T Ug)) : ℝ) ≤ #P ^ 3 * Mc := by
      refine hrec.trans ?_
      have hA0 : 0 ≤ 2 * ((2 * m).choose m : ℝ) * max c₁₇ 0 * #P ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hch) hc0) (by positivity)
      calc (#(Ug.image Rf) : ℝ) * ((2 * m).choose m * (2 * (max c₁₇ 0 * #P ^ 3 * L ^ (-99 : ℝ))))
            = ((#P : ℝ) * L ^ (-50 : ℝ) * #(Ug.image Rf)) *
              (2 * ((2 * m).choose m : ℝ) * max c₁₇ 0 * #P ^ 2 * L ^ (-49 : ℝ)) := by
            rw [hsplit99]
            ring
        _ ≤ #P * (2 * ((2 * m).choose m : ℝ) * max c₁₇ 0 * #P ^ 2 * L ^ (-49 : ℝ)) :=
            mul_le_mul_of_nonneg_right himgR (mul_nonneg hA0 h49')
        _ ≤ #P * (2 * ((2 * m).choose m : ℝ) * max c₁₇ 0 * #P ^ 2 * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h49 hA0) hn.le
        _ = #P ^ 3 * (2 * ((2 * m).choose m : ℝ) * max c₁₇ 0) := by ring
        _ ≤ #P ^ 3 * Mc := mul_le_mul_of_nonneg_left hMc1 (by positivity)
    exact false_of_large_U hTG hUgP hn hL0 hK₀ (fun x hx => (hW₀b x (hUg hx)).2) hChildG hV hFD
      hCG hGK hν₀0 hUν (by rw [hν₀]; linarith) hM hmain
  · -- `U` is the final remainder
    have hUν : ν₀ ≤ #Wf := by
      have : (#Ug : ℝ) < #Wf := by exact_mod_cast not_le.1 hcase
      linarith
    have hWfP : Wf ⊆ P := hWf.trans hW₀P
    have hWb : ∀ x ∈ Wf, #(outs hK a z₀ T x) ≤ 400 * m := fun x hx => (hW₀b x (hWf hx)).2
    have hW4 : ∀ x ∈ Wf, 4 * m ≤ #(outs hK a z₀ T x) := fun x hx => (hW₀b x (hWf hx)).1
    have hsh := card_shared_le Wf (outs hK a z₀ T) hθ.le hWb hterm
    set lam := ((400 * m).choose (2 * m) : ℝ) * L ^ (-50 : ℝ) with hlam
    have hl : 0 ≤ lam := by positivity
    have hSh : (#((Wf ×ˢ Wf).filter fun pr =>
        2 * m ≤ #(outs hK a z₀ T pr.1 ∩ outs hK a z₀ T pr.2)) : ℝ) ≤ lam * #P ^ 2 := by
      refine hsh.trans ?_
      have hWfn : (#Wf : ℝ) ≤ #P := by exact_mod_cast card_le_card hWfP
      calc (#Wf : ℝ) * ((400 * m).choose (2 * m) * (#P * L ^ (-50 : ℝ))) ≤
            #P * ((400 * m).choose (2 * m) * (#P * L ^ (-50 : ℝ))) :=
            mul_le_mul_of_nonneg_right hWfn (by positivity)
        _ = lam * #P ^ 2 := by
            rw [hlam]
            ring
    have hrem := card_midCmp_remainder_le (Cs := Cs) ha hWfP hPL hCI hGK hCG hl hK₀ hW4 hSh
    have hl4 : lam ^ (1 / 4 : ℝ) ≤ L⁻¹ := by
      have h1 : lam ^ (1 / 4 : ℝ) ≤ (L ^ (-4 : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hl hbin (by norm_num)
      rw [← Real.rpow_mul hL0.le] at h1
      norm_num at h1
      rwa [Real.rpow_neg_one] at h1
    have hl4' : lam ^ (1 / 4 : ℝ) * (2 * L + 1) ≤ 3 := by
      have h1 : L⁻¹ * (2 * L + 1) = 2 + L⁻¹ := by
        field_simp
      have h2 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
      have h3 : 0 ≤ 2 * L + 1 := by linarith
      calc _ ≤ L⁻¹ * (2 * L + 1) := mul_le_mul_of_nonneg_right hl4 h3
        _ ≤ 3 := by rw [h1]; linarith
    have hK₀0 : 0 < K₀ := by linarith
    have hK₀1 : 1 / K₀ ≤ 1 := by
      rw [div_le_one hK₀0]
      linarith
    have hK₀3 : K₀ ^ (-(1 / 3) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hK₀c : 4 * CG / K₀ ≤ 4 * CG := div_le_self (by positivity) (by linarith)
    have hK₀2 : 2 / K₀ ≤ 2 := div_le_self (by norm_num) (by linarith)
    have hCG2 : 0 ≤ CG ^ (1 / 2 : ℝ) := Real.rpow_nonneg hCG _
    have hCG3 : 0 ≤ CG ^ (2 / 3 : ℝ) := Real.rpow_nonneg hCG _
    have hinner : CG ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) * (2 * L + 1) +
        10 * CG ^ (2 / 3 : ℝ) * K₀ ^ (-(1 / 3) : ℝ) + 4 * CG / K₀ + 2 / K₀ ≤
        3 * CG ^ (1 / 2 : ℝ) + 10 * CG ^ (2 / 3 : ℝ) + 4 * CG + 2 := by
      have e1 : CG ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) * (2 * L + 1) ≤ CG ^ (1 / 2 : ℝ) * 3 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hl4' hCG2
      have e2 : 10 * CG ^ (2 / 3 : ℝ) * K₀ ^ (-(1 / 3) : ℝ) ≤ 10 * CG ^ (2 / 3 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hK₀3 (by positivity)
      linarith
    have hM : (#(midCmp P K₀ (segs hK a z₀ P Cs T Wf)) : ℝ) ≤ #P ^ 3 * Mc := by
      refine hrem.trans ?_
      have h1 := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ 2 * CI)
      have h2 : (0 : ℝ) ≤ #P ^ 3 := by positivity
      have h3 : 1 / K₀ + 2 * CI * (CG ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) * (2 * L + 1) +
          10 * CG ^ (2 / 3 : ℝ) * K₀ ^ (-(1 / 3) : ℝ) + 4 * CG / K₀ + 2 / K₀) ≤
          1 + 2 * CI * (3 * CG ^ (1 / 2 : ℝ) + 10 * CG ^ (2 / 3 : ℝ) + 4 * CG + 2) := by
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 h2
      have h5 := mul_le_mul_of_nonneg_left hMc2 h2
      linarith
    exact false_of_large_U hTG hWfP hn hL0 hK₀ hWb hChildG hV hFD hCG hGK hν₀0 hUν
      (by rw [hν₀]; linarith) hM hmain

end Cases

section Numerics

/-- Two powers `c₁ L^{−e₁} + c₂ L^{−e₂}` fall below `c L^{−e}` for large `L`, when `e < e₁, e₂`
and `c > 0`. -/
theorem eventually_two_terms {c c₁ c₂ e e₁ e₂ : ℝ} (hc : 0 < c) (h₁ : e < e₁) (h₂ : e < e₂) :
    ∀ᶠ L : ℝ in Filter.atTop, c₁ * L ^ (-e₁) + c₂ * L ^ (-e₂) < c * L ^ (-e) := by
  have t1 := tendsto_rpow_neg_atTop (by linarith : 0 < e₁ - e)
  have t2 := tendsto_rpow_neg_atTop (by linarith : 0 < e₂ - e)
  have h := (t1.const_mul c₁).add (t2.const_mul c₂)
  simp only [mul_zero, add_zero] at h
  filter_upwards [(tendsto_order.1 h).2 c hc, Filter.eventually_gt_atTop 0] with L hL hL0
  have hs1 : L ^ (-e₁) = L ^ (-e) * L ^ (-(e₁ - e)) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  have hs2 : L ^ (-e₂) = L ^ (-e) * L ^ (-(e₂ - e)) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  have hpos : 0 < L ^ (-e) := Real.rpow_pos_of_pos hL0 _
  rw [hs1, hs2]
  calc c₁ * (L ^ (-e) * L ^ (-(e₁ - e))) + c₂ * (L ^ (-e) * L ^ (-(e₂ - e)))
      = L ^ (-e) * (c₁ * L ^ (-(e₁ - e)) + c₂ * L ^ (-(e₂ - e))) := by ring
    _ < L ^ (-e) * c := mul_lt_mul_of_pos_left hL hpos
    _ = c * L ^ (-e) := by ring

/-- The number of dyadic ranges: `log₂ N + 1 ≤ (2 + 2A/β) L^β` when `N ≤ 2L^A` and `L ≥ 1`. -/
theorem natLog_add_one_le {L A β : ℝ} {N : ℕ} (hL : 1 ≤ L) (hA : 0 ≤ A) (hβ : 0 < β)
    (hN : (N : ℝ) ≤ 2 * L ^ A) : (Nat.log 2 N + 1 : ℝ) ≤ (2 + 2 * A / β) * L ^ β := by
  have hL0 : 0 < L := by linarith
  have h1 : 1 ≤ L ^ β := Real.one_le_rpow hL hβ.le
  have hlogL : Real.log L ≤ L ^ β / β := Real.log_le_rpow_div hL0.le hβ
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hkey : (Nat.log 2 N : ℝ) ≤ 1 + 2 * A * Real.log L := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0, Nat.log_zero_right, Nat.cast_zero]
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA) hlogL0
      linarith
    · have hNpos : (0 : ℝ) < N := by exact_mod_cast hpos
      have h2 : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
        have := Real.natLog_le_logb N 2
        rwa [Nat.cast_ofNat, ← Real.log_div_log] at this
      have h4 : Real.log N ≤ Real.log 2 + A * Real.log L := by
        have := Real.log_le_log hNpos hN
        rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hL0 A).ne', Real.log_rpow hL0]
          at this
      have h5 : Real.log N / Real.log 2 ≤ 1 + 2 * A * Real.log L := by
        rw [div_le_iff₀ (by linarith)]
        have := mul_nonneg (mul_nonneg hA hlogL0) (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)
        nlinarith
      linarith
  have hAL : 2 * A * Real.log L ≤ 2 * A * (L ^ β / β) :=
    mul_le_mul_of_nonneg_left hlogL (by positivity)
  have hsplit : 2 * A * (L ^ β / β) = 2 * A / β * L ^ β := by ring
  have hAβ : 0 ≤ 2 * A / β := div_nonneg (by positivity) hβ.le
  nlinarith

/-- `1 ≤ n L^{−η}` for `L = log 2n ≥ 1` and `η ≤ 1`. -/
theorem one_le_mul_rpow_neg {n η : ℝ} (hn : 1 ≤ n) (hL : 1 ≤ Real.log (2 * n)) (hη1 : η ≤ 1) :
    1 ≤ n * Real.log (2 * n) ^ (-η) := by
  set L := Real.log (2 * n) with hLdef
  have hL0 : 0 < L := by linarith
  have h1 : L ^ η ≤ L := by
    calc L ^ η ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hη1
      _ = L := Real.rpow_one L
  have h2 : L ≤ n := by
    have h3 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
    have h4 : L = Real.log 2 + Real.log n :=
      Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < n).ne'
    have h5 := Real.log_two_lt_d9
    norm_num at h5
    linarith
  have hpos : 0 < L ^ η := Real.rpow_pos_of_pos hL0 η
  rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
  linarith

/-- The small terms of Section 17.3 in the form `false_of_many_outliers` takes. -/
theorem small_of_normalized {n L η β cV m cN : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hnL : 1 ≤ n * L ^ (-η)) (hcN : 0 < cN)
    (h : (1 + 800 * m + cV) * L ^ (-η) + cV * L ^ (-(1 / 2000 : ℝ)) <
      1 / (8 * cN) * L ^ (-(2 * β))) :
    1 + cV * n * (L ^ (-η) + L ^ (-(1 / 2000 : ℝ))) + 800 * m * (n * L ^ (-η)) ≤
      n * L ^ (-β) / (4 * (cN * L ^ β)) / 2 := by
  have ht : 0 < L ^ β := Real.rpow_pos_of_pos hL β
  have h2 : L ^ (2 * β) = (L ^ β) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  have hrhs : n * L ^ (-β) / (4 * (cN * L ^ β)) / 2 = n * (1 / (8 * cN) * L ^ (-(2 * β))) := by
    rw [Real.rpow_neg hL.le, Real.rpow_neg hL.le, h2]
    field_simp
    ring
  rw [hrhs]
  have h3 : 1 + cV * n * (L ^ (-η) + L ^ (-(1 / 2000 : ℝ))) + 800 * m * (n * L ^ (-η)) ≤
      n * ((1 + 800 * m + cV) * L ^ (-η) + cV * L ^ (-(1 / 2000 : ℝ))) := by
    linarith
  have h4 := mul_lt_mul_of_pos_left h hn
  linarith

/-- The main inequality of Section 17.3 in the form `false_of_many_outliers` takes, with
`K₀ = exp(L^{3/20})` and `N = c_N L^β` dyadic ranges. -/
theorem main_of_normalized {n L CG Mc Cp cN β : ℝ} (hn : 0 < n) (hL : 0 < L) (hcN : 0 < cN)
    (h : Cp * (16 * CG + Mc) * L ^ (-(1 / 2 : ℝ)) + Cp * (24 * CG) * L ^ (-(7 / 20 : ℝ)) <
      1 / (1024 * cN ^ 4) * L ^ (-(8 * β))) :
    Cp * n / √L * (4 * (CG * n ^ 3 * (4 + 6 * L ^ (3 / 20 : ℝ))) + n ^ 3 * Mc) <
      ((n * L ^ (-β) / (4 * (cN * L ^ β))) ^ 2 / 2) ^ 2 := by
  have hs : 0 < √L := Real.sqrt_pos.2 hL
  have hsq : L ^ (-(1 / 2 : ℝ)) = (√L)⁻¹ := by
    rw [Real.rpow_neg hL.le, Real.sqrt_eq_rpow]
  have h720 : L ^ (-(7 / 20 : ℝ)) = L ^ (3 / 20 : ℝ) * (√L)⁻¹ := by
    rw [← hsq, ← Real.rpow_add hL]
    norm_num
  have ht : 0 < L ^ β := Real.rpow_pos_of_pos hL β
  have h8 : L ^ (8 * β) = (L ^ β) ^ 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  rw [hsq, h720, Real.rpow_neg hL.le, h8] at h
  rw [Real.rpow_neg hL.le]
  have h2 := mul_lt_mul_of_pos_left h (pow_pos hn 4)
  have lhs : Cp * n / √L * (4 * (CG * n ^ 3 * (4 + 6 * L ^ (3 / 20 : ℝ))) + n ^ 3 * Mc) =
      n ^ 4 * (Cp * (16 * CG + Mc) * (√L)⁻¹ +
        Cp * (24 * CG) * (L ^ (3 / 20 : ℝ) * (√L)⁻¹)) := by
    field_simp
    ring
  have rhs : ((n * (L ^ β)⁻¹ / (4 * (cN * L ^ β))) ^ 2 / 2) ^ 2 =
      n ^ 4 * (1 / (1024 * cN ^ 4) * ((L ^ β) ^ 8)⁻¹) := by
    field_simp
    ring
  rw [lhs, rhs]
  exact h2

end Numerics

open scoped Classical in
set_option maxHeartbeats 4000000 in
/-- **Sections 17.1 to 17.3 give `ClassesStart`**, from the outputs of Section 17.1
(`GoodStart`) and Section 17.2 (`ListComparisons`, estimate (17.3)), on the Guth–Katz theorem
(`guthKatz`) and the point-line bound (`pointLineBound`). As in Price, `β = min(η/10, 10^{−5})`
and `b₀ = 400a`; `P₁` is the set of points with at most `400a` outlier places among the good
places (Section 17.3, `false_of_many_outliers`, with `K₀ = exp(L^{3/20})` and `(2 + 2A/β)L^β`
dyadic ranges), and `V_J` is the set of (17.2) (`Vset`). -/
theorem classesStart_of_good (hG : GoodStart) (hLC : ListComparisons) : ClassesStart := by
  intro C ϵ A hϵ hϵ1 hA
  obtain ⟨η, Cs, hη, hηϵ, hgood⟩ := hG C ϵ A hϵ hϵ1 hA
  obtain ⟨m, hm, c₁₇, n₂, hn₂⟩ := hLC ϵ Cs hϵ
  obtain ⟨CI, hCI1, hPL⟩ := pointLineBound
  obtain ⟨CG, hCG, hGK⟩ := guthKatz
  have hCI : 0 ≤ CI := by linarith
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = min (η / 10) (1 / 100000) := ⟨_, rfl⟩
  have hβ : 0 < β := by
    rw [hβdef]
    exact lt_min (by linarith) (by norm_num)
  have hβη : β ≤ η / 10 := by
    rw [hβdef]
    exact min_le_left _ _
  have hβ5 : β ≤ 1 / 100000 := by
    rw [hβdef]
    exact min_le_right _ _
  obtain ⟨cN, hcNdef⟩ : ∃ cN : ℝ, cN = 2 + 2 * A / β := ⟨_, rfl⟩
  have hcN : 0 < cN := by
    have : 0 ≤ 2 * A / β := div_nonneg (by linarith) hβ.le
    rw [hcNdef]
    linarith
  have hCG2 : 0 ≤ CG ^ (1 / 2 : ℝ) := Real.rpow_nonneg hCG _
  have hCG3 : 0 ≤ CG ^ (2 / 3 : ℝ) := Real.rpow_nonneg hCG _
  obtain ⟨Mc, hMcdef⟩ : ∃ Mc : ℝ, Mc = 2 * ((2 * m).choose m : ℝ) * max c₁₇ 0 +
      2 * (1 + 2 * CI * (3 * CG ^ (1 / 2 : ℝ) + 10 * CG ^ (2 / 3 : ℝ) + 4 * CG + 2)) :=
    ⟨_, rfl⟩
  have hX1 : 0 ≤ 2 * ((2 * m).choose m : ℝ) * max c₁₇ 0 :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (le_max_right _ _)
  have hX2 :
      0 ≤ 2 * (1 + 2 * CI * (3 * CG ^ (1 / 2 : ℝ) + 10 * CG ^ (2 / 3 : ℝ) + 4 * CG + 2)) := by
    have : 0 ≤ 2 * CI * (3 * CG ^ (1 / 2 : ℝ) + 10 * CG ^ (2 / 3 : ℝ) + 4 * CG + 2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hMc1 : 2 * ((2 * m).choose m : ℝ) * max c₁₇ 0 ≤ Mc := by
    rw [hMcdef]
    linarith
  have hMc2 : 2 * (1 + 2 * CI * (3 * CG ^ (1 / 2 : ℝ) + 10 * CG ^ (2 / 3 : ℝ) + 4 * CG + 2)) ≤
      Mc := by
    rw [hMcdef]
    linarith
  refine ⟨η, β, Cs, 400 * m, hη, hηϵ, hβ, by linarith, fun b => ?_⟩
  obtain ⟨cV, n₁, hn₁⟩ := hgood (max b (400 * m))
  have hcV : 0 ≤ max cV 0 := le_max_right _ _
  have hc8 : 0 < 1 / (8 * cN) := by positivity
  have hc1024 : 0 < 1 / (1024 * cN ^ 4) := by positivity
  have hev := ((eventually_two_terms (c := 1 / (8 * cN)) (c₁ := 1 + 800 * m + max cV 0)
      (c₂ := max cV 0) (e := 2 * β) (e₁ := η) (e₂ := 1 / 2000) hc8 (by linarith)
      (by linarith)).and
    (eventually_two_terms (c := 1) (c₁ := ((400 * m).choose (2 * m) : ℝ)) (c₂ := 0) (e := 4)
      (e₁ := 50) (e₂ := 50) one_pos (by norm_num) (by norm_num))).and
    ((eventually_two_terms (c := 1 / (1024 * cN ^ 4)) (c₁ := max C 0 * (16 * CG + Mc))
      (c₂ := max C 0 * (24 * CG)) (e := 8 * β) (e₁ := 1 / 2) (e₂ := 7 / 20) hc1024
      (by linarith) (by linarith)).and (Filter.eventually_ge_atTop (1 : ℝ)))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hev
  refine ⟨cV, max (max (max n₁ n₂) 4) ⌈Real.exp X⌉₊, ?_⟩
  intro K _ P hnP hK hFD Λ hinj hΛ
  have hn₁P : n₁ ≤ #P :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hnP
  have hn₂P : n₂ ≤ #P :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hnP
  have hn4 : (4 : ℝ) ≤ #P := by
    have : 4 ≤ #P := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnP
    exact_mod_cast this
  have hn0 : (0 : ℝ) < #P := by linarith
  have hnX : Real.exp X ≤ #P := by
    have h1 : ⌈Real.exp X⌉₊ ≤ #P := le_trans (le_max_right _ _) hnP
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hXL : X ≤ Real.log (2 * #P) := by
    have h1 : X ≤ Real.log #P := by
      rw [← Real.log_exp X]
      exact Real.log_le_log (Real.exp_pos X) hnX
    have h2 := Real.log_le_log hn0 (by linarith : (#P : ℝ) ≤ 2 * #P)
    linarith
  obtain ⟨⟨hsm, hbi⟩, hma, hL1⟩ := hX _ hXL
  obtain ⟨G, hGΛ, hΛG, a, z₀, ha, hOut, hChild, hVJ⟩ := hn₁ K P hn₁P hK hFD Λ hinj hΛ
  refine ⟨G, hGΛ, hΛG, a, z₀, ha, hOut, hChild, ⟨P.filter fun x =>
      #(G.filter fun 𝔭 => Outlier hK a z₀ 𝔭 x) ≤ 400 * m, filter_subset _ _, ?_,
      fun x hx => (mem_filter.1 hx).2⟩,
    fun J hJG hJb => ⟨Vset hK a z₀ P Cs J, Vset_subset J, fun y hy => (mem_Vset.1 hy).2.1,
      hVJ J hJG (hJb.trans (le_max_left _ _)), fun y hy => (mem_Vset.1 hy).2.2⟩⟩
  -- Section 17.3: at most `nL^{−β}` points have more than `400a` outlier places
  set L := Real.log (2 * (#P : ℝ)) with hLdef
  have hL0 : 0 < L := by linarith
  by_contra hcon
  have hlt := not_le.1 hcon
  -- the numerical inputs
  have hK₀ : 2 ≤ Real.exp (L ^ (3 / 20 : ℝ)) := by
    have h1 : 1 ≤ L ^ (3 / 20 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have h2 := Real.add_one_le_exp (L ^ (3 / 20 : ℝ))
    linarith
  have hNb : 0 < cN * L ^ β := mul_pos hcN (Real.rpow_pos_of_pos hL0 _)
  have hΛcard : #Λ ≤ ⌊L ^ A⌋₊ + 1 := by
    have h := card_le_card_of_injOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal)
      (t := range (⌊L ^ A⌋₊ + 1)) (fun 𝔭 h𝔭 => by
        have h1 := (hΛ 𝔭 (mem_coe.1 h𝔭)).2.1
        exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor h1)))) hinj
    rwa [card_range] at h
  have hGcard : (#G : ℝ) ≤ 2 * L ^ A := by
    have h1 : #G ≤ ⌊L ^ A⌋₊ + 1 := (card_le_card hGΛ).trans hΛcard
    have h2 : (#G : ℝ) ≤ (⌊L ^ A⌋₊ : ℝ) + 1 := by exact_mod_cast h1
    have h3 : (⌊L ^ A⌋₊ : ℝ) ≤ L ^ A := Nat.floor_le (Real.rpow_nonneg hL0.le _)
    have h4 : 1 ≤ L ^ A := Real.one_le_rpow hL1 hA0
    linarith
  have hN : (Nat.log 2 #G + 1 : ℝ) ≤ cN * L ^ β := by
    rw [hcNdef]
    exact natLog_add_one_le hL1 hA0 hβ hGcard
  have hnL : 1 ≤ (#P : ℝ) * L ^ (-η) :=
    one_le_mul_rpow_neg (by linarith) hL1 (by linarith)
  have hV' : ∀ J ⊆ G, #J ≤ 400 * m → (#(P \ Vset hK a z₀ P Cs J) : ℝ) ≤
      max cV 0 * #P * (L ^ (-η) + L ^ (-(1 / 2000 : ℝ))) := by
    intro J hJG hJm
    refine (hVJ J hJG (hJm.trans (le_max_right _ _))).trans ?_
    have h0 : 0 ≤ (#P : ℝ) * (L ^ (-η) + L ^ (-(1 / 2000 : ℝ))) :=
      mul_nonneg hn0.le (add_nonneg (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _))
    have := mul_le_mul_of_nonneg_right (le_max_left cV 0) h0
    linarith
  have hLC' : ∀ J ⊆ G, #J = m →
      (#(listCmp hK a z₀ P Cs (Real.exp (L ^ (3 / 20 : ℝ))) J) : ℝ) ≤
        c₁₇ * #P ^ 3 * L ^ (-99 : ℝ) :=
    fun J hJG hJm => hn₂ K P hn₂P hK a z₀ ha J hJm fun 𝔭 h𝔭 => (hΛ 𝔭 (hGΛ (hJG h𝔭))).1
  have hsmall := small_of_normalized (m := (m : ℝ)) hn0 hL0 hnL hcN hsm
  have hbin : ((400 * m).choose (2 * m) : ℝ) * L ^ (-50 : ℝ) ≤ L ^ (-4 : ℝ) := by
    simp only [zero_mul, add_zero, one_mul] at hbi
    exact hbi.le
  have hmain := main_of_normalized hn0 hL0 hcN hma
  rw [← Real.log_exp (L ^ (3 / 20 : ℝ))] at hmain
  refine false_of_many_outliers (Cs := Cs) ha hm hn0 hL1 hK₀ hNb hChild hV' hLC' hFD hPL hCI hCG
    (hGK _) hN hsmall hbin hMc1 hMc2 hmain (hlt.trans_le ?_)
  -- the points outside `P₁` have more than `400a` outlier places
  have key : ∀ S₁ S₂ : Finset K, (∀ x ∈ S₁, x ∈ S₂) → (#S₁ : ℝ) ≤ #S₂ := fun S₁ S₂ h =>
    by exact_mod_cast card_le_card h
  refine key _ _ fun x hx => ?_
  rw [mem_sdiff, mem_filter] at hx
  rw [mem_filter]
  exact ⟨hx.1, not_le.1 fun h => hx.2 ⟨hx.1, h⟩⟩

/-- **Proposition 17.1 at `S = L` from the outputs of Sections 17.1 and 17.2.** -/
theorem residueClasses_of_good (hG : GoodStart) (hLC : ListComparisons) : ResidueClasses :=
  residueClasses_of_start (classesStart_of_good hG hLC)

/-- **Proposition 18.1 from Proposition 16.1 and the outputs of Sections 17.1 and 17.2.** -/
theorem smallDifferenceSets_of_good (h16 : LargeCharacteristics) (hG : GoodStart)
    (hLC : ListComparisons) : SmallDifferenceSets :=
  smallDifferenceSets_of_start h16 (classesStart_of_good hG hLC)

end ArithmeticRigidity.AssertionB
