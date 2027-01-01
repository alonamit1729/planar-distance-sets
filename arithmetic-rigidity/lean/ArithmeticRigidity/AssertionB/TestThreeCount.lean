/-
The count of reduced maps of test 3 of Section 15.2 of Price's manuscript (Hexagon 2612.03581v1),
from the theorem of Murphy, Petridis, Pham, Rudnev and Stevens.

Section 15.2, test 3: "Here `pS^{−C} ≤ r ≤ 2pS^{1100}` by test 1 and (15.5). There are
`O(r^{4/3}S^{16000})` reduced maps satisfying (15.5). In fact the reciprocal slopes preserve the
quadratic form `XY` on differences, after interchanging inputs if needed. In the union of `D`,
interchanged if appropriate, and `E`, the number of comparisons of equal nonzero quadratic
distance is `O(r^{10/3})`. ... Each map counted uses at least `½r²S^{−16000}` ordered pairs of
nonzero distance. Indeed any single coordinate in `D` occurs at most `rS^{−B}` times, by the lower
mass of its labels and individual diffuseness. An ordered pair of nonzero distance and its image
specify the reduced map. This gives the map bound". Section 15.1: "Test 3 uses one eligible place
in an interval, both coordinates together, `D₀ = 1/(pS^{100})`".

THIS FILE (Claude), in the unrestricted range `S = L = log 2n`:
* `lab2`, `clsLab2`: the labels of a point and of a class in both coordinates at `𝔭`, starting
  from the coordinate `e` (interchanged when `e = 1`); `rmap2`: the reduced map of a motion of
  orientation `ε` on both coordinates, a diagonal affine map (`diagMap`, `IsoscelesTriangles.lean`)
  from the labels `lab2 ε` of the source to the labels `lab2 0` of the target.
* `rmap2_slope`: its two slopes are reciprocal, `σ_ε(u)σ_{1+ε}(u) = uū = 1` after the
  normalizations cancel (`rslope_mul_rslope`).
* `sameRes_both_iff`, `projLines_eq_filter2`: a unit motion sends `x` into the class of `y` at both
  coordinates exactly when its reduced map sends the labels of `x` to those of `y`, so motions with
  the same reduced map have the same lines; `rangeHits_le_card_filter2`: the count `m` of (15.5)
  is at most the number of labels of `D` that the reduced map sends into `E`.
* `card_filter_clsLab_mul_le`: a single coordinate label repeats at most `rT/n` times among the
  classes of a mass range, when the classes of that coordinate of `P₀` have at most `T` points.
* `mapCount_test3`: **the count of test 3**, `MapCount` with `N(r) = C₁r^{4/3}L^{16000}` for any
  `C₁ ≥ 32(C + 1)`, from `MPPRSBound C` (`IsoscelesTriangles.lean`), for `L = log 2n ≥ 64` and
  `p > L^A`, `A ≥ 3301` (so that `|D ∪ E| ≤ 2r ≤ 4pL^{1100} < p^{4/3}`).
* `MapTests2`, `MapCounts2`: the count of test 2 alone, quantified as `MapCounts`, the named
  hypothesis left; `mapCounts23_of_mpprs : MurphyEtAl → MapCounts2 → MapCounts23` and
  `mapCounts_of_mpprs`.
* `testIncidences_of_mpprs`, `largeResidueClasses_of_mpprs`, `largeCharacteristics_of_mpprs`,
  `smallDifferenceSets_of_mpprs`: (15.4), Propositions 15.1, 16.1 and 18.1 with tests 1 and 3
  proved.
-/
import ArithmeticRigidity.AssertionB.IsoscelesTriangles
import ArithmeticRigidity.AssertionB.TestOneCount

open Finset NumberField IsDedekindDomain Filter

namespace ArithmeticRigidity.AssertionB

theorem fin_two_cases : ∀ ε : Fin 2, ε = 0 ∨ ε = 1 := by decide

theorem fin_two_add_self : ∀ ε : Fin 2, ε + ε = 0 := by decide

theorem fin_two_eq_or : ∀ ε c : Fin 2, c = ε ∨ c = 1 + ε := by decide

/-- `f(ε)f(1 + ε) = f(0)f(1)` on `Fin 2`. -/
theorem mul_fin_two {M : Type*} [CommMonoid M] (f : Fin 2 → M) (ε : Fin 2) :
    f ε * f (1 + ε) = f 0 * f 1 := by
  rcases fin_two_cases ε with rfl | rfl
  · rfl
  · exact mul_comm _ _

/-- `64M³ < p` gives `4pM < p^{4/3}`. -/
theorem four_mul_lt_rpow {p M : ℝ} (hM : 0 ≤ M) (h : 64 * M ^ 3 < p) :
    4 * p * M < p ^ (4 / 3 : ℝ) := by
  have hp : 0 < p := lt_of_le_of_lt (mul_nonneg (by norm_num) (pow_nonneg hM 3)) h
  obtain ⟨e43, hy3⟩ := rpow_four_thirds hp
  rw [e43]
  have hy : 4 * M < p ^ (1 / 3 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 3 (Real.rpow_nonneg hp.le _) ?_
    rw [hy3]
    calc (4 * M) ^ 3 = 64 * M ^ 3 := by ring
      _ < p := h
  calc 4 * p * M = p * (4 * M) := by ring
    _ < p * p ^ (1 / 3 : ℝ) := mul_lt_mul_of_pos_left hy hp

/-- `|S| ≤ 2r` gives `|S|^{10/3} ≤ 16r²r^{4/3}`. -/
theorem rpow_ten_thirds_le {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (h : s ≤ 2 * r) :
    s ^ (10 / 3 : ℝ) ≤ 16 * r ^ 2 * r ^ (4 / 3 : ℝ) := by
  have e1 : (2 * r) ^ (10 / 3 : ℝ) = 2 ^ (10 / 3 : ℝ) * (r ^ 2 * r ^ (4 / 3 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) hr.le, show (10 / 3 : ℝ) = 2 + 4 / 3 by norm_num,
      Real.rpow_add hr, Real.rpow_two]
  have e2 : (2 : ℝ) ^ (10 / 3 : ℝ) ≤ 16 := by
    calc (2 : ℝ) ^ (10 / 3 : ℝ) ≤ 2 ^ ((4 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 16 := by rw [Real.rpow_natCast]; norm_num
  have h0 : 0 ≤ r ^ 2 * r ^ (4 / 3 : ℝ) := mul_nonneg (sq_nonneg r) (Real.rpow_nonneg hr.le _)
  calc s ^ (10 / 3 : ℝ) ≤ (2 * r) ^ (10 / 3 : ℝ) := Real.rpow_le_rpow hs h (by norm_num)
    _ = 2 ^ (10 / 3 : ℝ) * (r ^ 2 * r ^ (4 / 3 : ℝ)) := e1
    _ ≤ 16 * (r ^ 2 * r ^ (4 / 3 : ℝ)) := mul_le_mul_of_nonneg_right e2 h0
    _ = 16 * r ^ 2 * r ^ (4 / 3 : ℝ) := by ring

section Labels

variable {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K)
  (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)

/-- The labels of a point at `𝔭` in both coordinates, starting from the coordinate `e`:
`(ℓ_e(x), ℓ_{1+e}(x))`, interchanged when `e = 1`. -/
noncomputable def lab2 (𝔭 : HeightOneSpectrum (𝓞 K)) (e : Fin 2) (x : K) :
    resFld 𝔭 × resFld 𝔭 :=
  (lab hK a z₀ 𝔭 e x, lab hK a z₀ 𝔭 (1 + e) x)

/-- The labels of a class in both coordinates, starting from the coordinate `e`. -/
noncomputable def clsLab2 (𝔭 : HeightOneSpectrum (𝓞 K)) (e : Fin 2) (C : Finset K) :
    resFld 𝔭 × resFld 𝔭 :=
  (clsLab hK a z₀ 𝔭 e C, clsLab hK a z₀ 𝔭 (1 + e) C)

/-- **The reduced map of a motion of orientation `ε` on both coordinates**: the diagonal affine
map from the labels `lab2 ε` of the source (interchanged when `ε = 1`) to the labels `lab2 0` of
the target. -/
noncomputable def rmap2 (𝔭 : HeightOneSpectrum (𝓞 K)) (ε : Fin 2) (g : K × K) :
    (resFld 𝔭 × resFld 𝔭) × (resFld 𝔭 × resFld 𝔭) :=
  (rmap hK a z₀ 𝔭 ε ε g, rmap hK a z₀ 𝔭 (1 + ε) ε g)

variable {hK a z₀}

theorem redAt_one (𝔭 : HeightOneSpectrum (𝓞 K)) : redAt 𝔭 (1 : K) = 1 := by
  have h : 𝔭.valuation K (1 : K) ≤ 1 := by rw [map_one]
  rw [redAt_of_le h]
  exact map_one _

omit [NumberField K] in
/-- **The slopes on the two coordinates are reciprocal**: `σ_ε(u)a_ε/a_0 · σ_{1+ε}(u)a_{1+ε}/a_1
= uū = 1`. -/
theorem rslope_mul_rslope {𝔭 : HeightOneSpectrum (𝓞 K)} (ha : ∀ c, a 𝔭 c ≠ 0) (ε : Fin 2)
    {g : K × K} (hu : ‖(g.1 : ℂ)‖ = 1) :
    rslope hK a 𝔭 ε ε g * rslope hK a 𝔭 (1 + ε) ε g = 1 := by
  unfold rslope
  rw [fin_two_add_self ε, fin_two_add_add, coordHom_zero, coordHom_one, RingHom.id_apply]
  have hc := mul_conj_eq_one (hK := hK) hu
  have hprod := mul_fin_two (a 𝔭) ε
  calc g.1 * a 𝔭 ε / a 𝔭 0 * (conjRing K hK g.1 * a 𝔭 (1 + ε) / a 𝔭 1)
      = g.1 * conjRing K hK g.1 * (a 𝔭 ε * a 𝔭 (1 + ε)) / (a 𝔭 0 * a 𝔭 1) := by ring
    _ = 1 := by rw [hc, hprod, one_mul, div_self (mul_ne_zero (ha 0) (ha 1))]

/-- **The reduced map on both coordinates has reciprocal slopes**, so it preserves the form `XY`
on differences (`prodDist_diagMap`). -/
theorem rmap2_slope {𝔭 : HeightOneSpectrum (𝓞 K)} (ha : ∀ c, a 𝔭 c ≠ 0) (ε : Fin 2)
    {g : K × K} (hu : ‖(g.1 : ℂ)‖ = 1) (hun : OUnit a 𝔭 ε g.1) :
    (rmap2 hK a z₀ 𝔭 ε g).1.1 * (rmap2 hK a z₀ 𝔭 ε g).2.1 = 1 := by
  change redAt 𝔭 (rslope hK a 𝔭 ε ε g) * redAt 𝔭 (rslope hK a 𝔭 (1 + ε) ε g) = 1
  rw [← redAt_mul (val_rslope (hK := hK) ha ε hu hun).le
      (val_rslope (hK := hK) ha (1 + ε) hu hun).le, rslope_mul_rslope (hK := hK) ha ε hu,
    redAt_one]

/-- **A unit motion acts on the labels of both coordinates by its reduced map**: `g(x)` has the
first residues of `y` at both coordinates of `𝔭` exactly when the reduced map sends the labels of
`x` to those of `y`. -/
theorem sameRes_both_iff {𝔭 : HeightOneSpectrum (𝓞 K)} (ha : ∀ c, a 𝔭 c ≠ 0) {ε : Fin 2}
    {g : K × K} (hu : ‖(g.1 : ℂ)‖ = 1) (hun : OUnit a 𝔭 ε g.1)
    (hτ : ∀ e, 𝔭.valuation K (rshift hK a z₀ 𝔭 e ε g) ≤ 1) {x y : K}
    (hx : ∀ c, NInt hK a z₀ 𝔭 c x) (hy : ∀ c, NInt hK a z₀ 𝔭 c y) :
    (∀ q ∈ bothZ 𝔭, SameRes hK a q.1 q.2 (g.1 * coordHom hK ε x + g.2) y) ↔
      diagMap (rmap2 hK a z₀ 𝔭 ε g) (lab2 hK a z₀ 𝔭 ε x) = lab2 hK a z₀ 𝔭 0 y := by
  have h0 := sameRes_iff_rmap ha hu hun (hτ ε) (hx ε) (hy (ε + ε))
  have h1 := sameRes_iff_rmap ha hu hun (hτ (1 + ε)) (hx (1 + ε)) (hy (1 + ε + ε))
  rw [fin_two_add_self] at h0
  rw [fin_two_add_add] at h1
  constructor
  · intro h
    exact Prod.ext (h0.1 (h (𝔭, 0) (mem_bothZ.2 rfl))) (h1.1 (h (𝔭, 1) (mem_bothZ.2 rfl)))
  · intro h
    exact (forall_mem_bothZ
      (R := fun 𝔮 c => SameRes hK a 𝔮 c (g.1 * coordHom hK ε x + g.2) y)).2
      ⟨h0.2 (congrArg Prod.fst h), h1.2 (congrArg Prod.snd h)⟩

/-- The labels of a class in both coordinates are those of each of its points. -/
theorem clsLab2_eq {W : Finset K} {𝔭 : HeightOneSpectrum (𝓞 K)} (ha : ∀ c, a 𝔭 c ≠ 0)
    (hW : ∀ x ∈ W, ∀ c, NInt hK a z₀ 𝔭 c x) (e : Fin 2) {C : Finset K}
    (hC : C ∈ zclasses hK a W (bothZ 𝔭)) {x : K} (hx : x ∈ C) :
    clsLab2 hK a z₀ 𝔭 e C = lab2 hK a z₀ 𝔭 e x :=
  Prod.ext (clsLab_eq (mem_bothZ.2 rfl) (ha e) (fun y hy => hW y hy e) hC hx)
    (clsLab_eq (mem_bothZ.2 rfl) (ha (1 + e)) (fun y hy => hW y hy (1 + e)) hC hx)

/-- **The lines of a unit motion** for test 3 at `𝔭`: the pairs of points of the two mass ranges
whose labels in both coordinates lie on the graph of the reduced map. -/
theorem projLines_eq_filter2 {𝔭 : HeightOneSpectrum (𝓞 K)} (ha : ∀ c, a 𝔭 c ≠ 0) {W : Finset K}
    (hW : ∀ x ∈ W, ∀ c, NInt hK a z₀ 𝔭 c x) (ε : Fin 2) (mh : ℝ) (n : ℕ) (r₁ r₂ : ℝ)
    {g : K × K} (hu : ‖(g.1 : ℂ)‖ = 1) (hun : OUnit a 𝔭 ε g.1)
    (hτ : ∀ e, 𝔭.valuation K (rshift hK a z₀ 𝔭 e ε g) ≤ 1) :
    projLines hK a W (bothZ 𝔭) ε mh n r₁ r₂ (zshift ε (bothZ 𝔭)) g =
      (((massRange hK a W (bothZ 𝔭) mh n r₁).biUnion id) ×ˢ
        ((massRange hK a W (bothZ 𝔭) mh n r₂).biUnion id)).filter fun m =>
        diagMap (rmap2 hK a z₀ 𝔭 ε g) (lab2 hK a z₀ 𝔭 ε m.1) = lab2 hK a z₀ 𝔭 0 m.2 := by
  unfold projLines
  rw [zshift_bothZ]
  refine filter_congr fun m hm => ?_
  obtain ⟨h1, h2⟩ := mem_product.1 hm
  exact sameRes_both_iff ha hu hun hτ (hW _ (biUnion_massRange_subset W _ mh n r₁ h1))
    (hW _ (biUnion_massRange_subset W _ mh n r₂ h2))

/-- **The count `m` of (15.5) for test 3 is at most the number of labels of `D` that the reduced
map sends into `E`**, the labels taken in both coordinates: distinct classes have distinct
labels. -/
theorem rangeHits_le_card_filter2 {𝔭 : HeightOneSpectrum (𝓞 K)} (ha : ∀ c, a 𝔭 c ≠ 0)
    {W : Finset K} (hW : ∀ x ∈ W, ∀ c, NInt hK a z₀ 𝔭 c x) (ε : Fin 2) (mh : ℝ) (n : ℕ)
    (r₁ r₂ : ℝ) {g : K × K} (hu : ‖(g.1 : ℂ)‖ = 1) (hun : OUnit a 𝔭 ε g.1)
    (hτ : ∀ e, 𝔭.valuation K (rshift hK a z₀ 𝔭 e ε g) ≤ 1) :
    rangeHits hK a W (bothZ 𝔭) ε mh n r₁ r₂ g ≤
      #(((massRange hK a W (bothZ 𝔭) mh n r₁).image (clsLab2 hK a z₀ 𝔭 ε)).filter fun d =>
        diagMap (rmap2 hK a z₀ 𝔭 ε g) d ∈
          (massRange hK a W (bothZ 𝔭) mh n r₂).image (clsLab2 hK a z₀ 𝔭 0)) := by
  have haZ : ∀ q ∈ bothZ 𝔭, a q.1 q.2 ≠ 0 := fun q hq => by
    rw [mem_bothZ.1 hq]; exact ha _
  unfold rangeHits
  rw [zshift_bothZ]
  refine card_le_card_of_injOn (clsLab2 hK a z₀ 𝔭 ε) ?_ ?_
  · intro C hC
    obtain ⟨hCm, h2⟩ := mem_filter.1 hC
    have hCz := massRange_subset W _ mh n r₁ hCm
    obtain ⟨x, hx⟩ := card_pos.1 (lt_of_lt_of_le (by norm_num) h2)
    obtain ⟨hxC, hgx⟩ := mem_ointo.1 hx
    obtain ⟨C', hC', hgxC'⟩ := mem_biUnion.1 hgx
    have hxW : x ∈ W := mem_of_mem_zclasses hCz hxC
    have hgxW : g.1 * coordHom hK ε x + g.2 ∈ W := biUnion_massRange_subset W _ mh n r₂ hgx
    refine mem_filter.2 ⟨mem_image_of_mem _ hCm, ?_⟩
    rw [clsLab2_eq ha hW ε hCz hxC,
      (sameRes_both_iff ha hu hun hτ (hW x hxW) (hW _ hgxW)).1
        (fun q hq => sameRes_self (haZ q hq) _),
      ← clsLab2_eq ha hW 0 (massRange_subset W _ mh n r₂ hC') hgxC']
    exact mem_image_of_mem _ hC'
  · intro C hC C' hC' h
    have hCz := massRange_subset W _ mh n r₁ (mem_filter.1 hC).1
    have hCz' := massRange_subset W _ mh n r₁ (mem_filter.1 hC').1
    obtain ⟨x, hx⟩ := nonempty_of_mem_zclasses haZ hCz
    obtain ⟨x', hx'⟩ := nonempty_of_mem_zclasses haZ hCz'
    have hxW : x ∈ W := mem_of_mem_zclasses hCz hx
    have hx'W : x' ∈ W := mem_of_mem_zclasses hCz' hx'
    have hl : lab2 hK a z₀ 𝔭 ε x = lab2 hK a z₀ 𝔭 ε x' := by
      rw [← clsLab2_eq ha hW ε hCz hx, ← clsLab2_eq ha hW ε hCz' hx']
      exact h
    have h0 := (lab_eq_lab_iff (ha ε) (hW x hxW ε) (hW x' hx'W ε)).1 (congrArg Prod.fst hl)
    have h1 := (lab_eq_lab_iff (ha (1 + ε)) (hW x hxW _) (hW x' hx'W _)).1
      (congrArg Prod.snd hl)
    have hZ : ∀ q ∈ bothZ 𝔭, SameRes hK a q.1 q.2 x x' := by
      intro q hq
      rw [mem_bothZ.1 hq]
      rcases fin_two_eq_or ε q.2 with e | e
      · rw [e]; exact h0
      · rw [e]; exact h1
    change C = C'
    rw [eq_zcls_of_mem_zclasses hCz hx, eq_zcls_of_mem_zclasses hCz' hx',
      zcls_eq_of_sameRes hZ]

/-- **A single coordinate label repeats at most `rT/n` times in a mass range of test 3**
(Price: "any single coordinate in `D` occurs at most `rS^{−B}` times, by the lower mass of its
labels and individual diffuseness"): the classes with that label are disjoint, have more than
`n/r` points each, and lie in one class of that coordinate of `P₀`, of at most `T` points. -/
theorem card_filter_clsLab_mul_le {P₀ W : Finset K} (hWP₀ : W ⊆ P₀)
    {𝔭 : HeightOneSpectrum (𝓞 K)} (ha : ∀ c, a 𝔭 c ≠ 0)
    (hint : ∀ x ∈ P₀, ∀ c, NInt hK a z₀ 𝔭 c x) {e : Fin 2} {T : ℝ} (hT : 0 ≤ T)
    (hdiff : ∀ x ∈ P₀, (#(P₀.filter fun y => SameRes hK a 𝔭 e x y) : ℝ) ≤ T) (mh : ℝ) (n : ℕ)
    {r : ℝ} (hr : 0 ≤ r) (X : resFld 𝔭) :
    (#((massRange hK a W (bothZ 𝔭) mh n r).filter fun C => clsLab hK a z₀ 𝔭 e C = X) : ℝ) *
      n ≤ r * T := by
  obtain ⟨F, hF⟩ : ∃ F, F = (massRange hK a W (bothZ 𝔭) mh n r).filter
      fun C => clsLab hK a z₀ 𝔭 e C = X := ⟨_, rfl⟩
  rw [← hF]
  rcases F.eq_empty_or_nonempty with h0 | ⟨C₀, hC₀⟩
  · rw [h0, card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg hr hT
  have hq : (𝔭, e) ∈ bothZ 𝔭 := mem_bothZ.2 rfl
  have haZ : ∀ q ∈ bothZ 𝔭, a q.1 q.2 ≠ 0 := fun q hq => by
    rw [mem_bothZ.1 hq]; exact ha _
  have hWe : ∀ x ∈ W, NInt hK a z₀ 𝔭 e x := fun x hx => hint x (hWP₀ hx) e
  have hmem : ∀ C ∈ F, C ∈ massRange hK a W (bothZ 𝔭) mh n r ∧ clsLab hK a z₀ 𝔭 e C = X :=
    fun C hC => by
      rw [hF] at hC
      exact mem_filter.1 hC
  have hFz : F ⊆ zclasses hK a W (bothZ 𝔭) := fun C hC =>
    massRange_subset W _ mh n r (hmem C hC).1
  obtain ⟨x₀, hx₀⟩ := nonempty_of_mem_zclasses haZ (hFz hC₀)
  have hx₀W : x₀ ∈ W := mem_of_mem_zclasses (hFz hC₀) hx₀
  have hX₀ : lab hK a z₀ 𝔭 e x₀ = X := by
    have h := (hmem C₀ hC₀).2
    rwa [clsLab_eq hq (ha e) hWe (hFz hC₀) hx₀] at h
  have hsub : F.biUnion id ⊆ P₀.filter fun y => SameRes hK a 𝔭 e x₀ y := by
    refine biUnion_subset.2 fun C hC => ?_
    intro y hy
    have hyW : y ∈ W := mem_of_mem_zclasses (hFz hC) hy
    have hXC := (hmem C hC).2
    rw [clsLab_eq hq (ha e) hWe (hFz hC) hy] at hXC
    refine mem_filter.2 ⟨hWP₀ hyW, ?_⟩
    exact (lab_eq_lab_iff (ha e) (hWe x₀ hx₀W) (hWe y hyW)).1 (hX₀.trans hXC.symm)
  have hdisj : ∀ C ∈ F, ∀ C' ∈ F, C ≠ C' → Disjoint (id C) (id C') := fun C hC C' hC' hne =>
    pairwiseDisjoint_zclasses W _ (hFz hC) (hFz hC') hne
  have hcard : ∑ C ∈ F, #C ≤ #(P₀.filter fun y => SameRes hK a 𝔭 e x₀ y) := by
    have h := card_biUnion hdisj
    simp only [id] at h
    rw [← h]
    exact card_le_card hsub
  have hlow : ∀ C ∈ F, (n : ℝ) ≤ r * #C := fun C hC =>
    (mem_massRange.1 (hmem C hC).1).2.2.1.le
  calc (#F : ℝ) * n = ∑ C ∈ F, (n : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ C ∈ F, r * #C := sum_le_sum hlow
    _ = r * ∑ C ∈ F, (#C : ℝ) := by rw [mul_sum]
    _ ≤ r * T := by
        refine mul_le_mul_of_nonneg_left ?_ hr
        calc ∑ C ∈ F, (#C : ℝ) ≤ #(P₀.filter fun y => SameRes hK a 𝔭 e x₀ y) := by
              exact_mod_cast hcard
          _ ≤ T := hdiff x₀ (hWP₀ hx₀W)

end Labels

section CountThree

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

/-- The labels in `D` with a given first coordinate come from the classes with that label. -/
theorem card_filter_fst_le {𝔭 : HeightOneSpectrum (𝓞 K)} (𝒞 : Finset (Finset K)) (ε : Fin 2)
    (x : resFld 𝔭) :
    #((𝒞.image (clsLab2 hK a z₀ 𝔭 ε)).filter fun v => v.1 = x) ≤
      #(𝒞.filter fun C => clsLab hK a z₀ 𝔭 ε C = x) := by
  rw [filter_image]
  exact card_image_le

/-- The labels in `D` with a given second coordinate come from the classes with that label. -/
theorem card_filter_snd_le {𝔭 : HeightOneSpectrum (𝓞 K)} (𝒞 : Finset (Finset K)) (ε : Fin 2)
    (y : resFld 𝔭) :
    #((𝒞.image (clsLab2 hK a z₀ 𝔭 ε)).filter fun v => v.2 = y) ≤
      #(𝒞.filter fun C => clsLab hK a z₀ 𝔭 (1 + ε) C = y) := by
  rw [filter_image]
  exact card_image_le

/-- **The count of test 3** (Section 15.2) from the theorem of Murphy, Petridis, Pham, Rudnev
and Stevens: at a place `𝔭` over `p > L^A`, `A ≥ 3301`, `L = log 2n ≥ 64`, with all points of
`P₀` integral and single residue classes of at most `nL^{−10⁸}` points, the reduced maps of the
motions satisfying (15.5) number at most `32(C + 1)r^{4/3}L^{16000}`, so `MapCount` holds with
`N(r) = C₁r^{4/3}L^{16000}` for every `C₁ ≥ 32(C + 1)`. -/
theorem mapCount_test3 {CM : ℝ} (hCM : 0 ≤ CM) (hM : MPPRSBound CM) {n : ℕ} (hn : 0 < n)
    (hL64 : 64 ≤ Real.log (2 * n)) {A : ℝ} (hA : 3301 ≤ A) {P₀ W : Finset K} (hWP₀ : W ⊆ P₀)
    (hP₀ : #P₀ ≤ n) {𝔭 : HeightOneSpectrum (𝓞 K)} (ha : ∀ c, a 𝔭 c ≠ 0)
    (hint : ∀ x ∈ P₀, ∀ c, NInt hK a z₀ 𝔭 c x)
    (hpA : Real.log (2 * n) ^ A < resChar 𝔭.asIdeal)
    (hdiff : ∀ c : Fin 2, ∀ x ∈ P₀, (#(P₀.filter fun y => SameRes hK a 𝔭 c x y) : ℝ) ≤
      n * Real.log (2 * n) ^ (-(10 ^ 8 : ℝ)))
    (up : ℝ) {C₁ : ℝ} (hC₁ : 32 * (CM + 1) ≤ C₁) :
    MapCount hK a P₀ W (bothZ 𝔭) {𝔭} n (kStar n) up
      (dblThr n 𝔭 / Real.log (2 * n) ^ (1000 : ℕ))
      (fun r => C₁ * r ^ (4 / 3 : ℝ) * Real.log (2 * n) ^ (16000 : ℕ)) := by
  intro ε r₁ r₂ G h1 h2 hne1 hne2 hG
  beta_reduce
  have hL1 : 1 ≤ Real.log (2 * n) := by linarith
  have hL0 : 0 < Real.log (2 * n) := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hW : ∀ x ∈ W, ∀ c, NInt hK a z₀ 𝔭 c x := fun x hx => hint x (hWP₀ hx)
  have hWn : #W ≤ n := (card_le_card hWP₀).trans hP₀
  -- the characteristic: `64 L^{3300} ≤ L^A < p`
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = resChar 𝔭.asIdeal := ⟨_, rfl⟩
  rw [← hp] at hpA
  have hp0 : 0 < p := lt_trans (Real.rpow_pos_of_pos hL0 _) hpA
  have hch : (ringChar (resFld 𝔭) : ℝ) = p := by rw [ringChar_resFld, hp]
  obtain ⟨M, hM⟩ : ∃ M, M = Real.log (2 * n) ^ 1100 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hM ▸ one_le_pow₀ hL1
  have hLA : 64 * M ^ 3 ≤ Real.log (2 * n) ^ A := by
    have e : M ^ 3 = Real.log (2 * n) ^ 3300 := by rw [hM, ← pow_mul]
    rw [e]
    calc 64 * Real.log (2 * n) ^ 3300 ≤ Real.log (2 * n) * Real.log (2 * n) ^ 3300 :=
          mul_le_mul_of_nonneg_right hL64 (pow_nonneg hL0.le _)
      _ = Real.log (2 * n) ^ 3301 := by ring
      _ ≤ Real.log (2 * n) ^ A := pow_le_rpow_of_le hL1 (by push_cast; linarith)
  have hpM : 64 * M ^ 3 < p := lt_of_le_of_lt hLA hpA
  have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM1
  have hp64 : 64 < p := by linarith
  -- `2 ≠ 0` in the residue field
  have h2F : (2 : resFld 𝔭) ≠ 0 := by
    intro h
    have hd : ringChar (resFld 𝔭) ∣ 2 := ringChar.dvd (by exact_mod_cast h)
    have hle : (ringChar (resFld 𝔭) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_dvd two_pos hd
    rw [hch] at hle
    linarith
  -- the ranges: `r_i ≤ 2pL^{1100}` (heavy classes: more than `n/(pL^{1100})` points)
  have hdbl : dblThr n 𝔭 / Real.log (2 * n) ^ (1000 : ℕ) = n / (p * M) := by
    unfold dblThr
    rw [div_div, mul_assoc, ← pow_add, hp, hM]
  have hb1 : r₁ ≤ 2 * p * M := by
    have h := mul_le_of_massRange_nonempty (by linarith) hne1
    rw [hdbl] at h
    exact le_of_mul_div_le hn' hp0 (by linarith) h
  have hb2 : r₂ ≤ 2 * p * M := by
    have h := mul_le_of_massRange_nonempty (by linarith) hne2
    rw [hdbl] at h
    exact le_of_mul_div_le hn' hp0 (by linarith) h
  -- the motions: unit slopes, integral intercepts (each has a match on `P₀`)
  have hks : 0 < kStar n := by
    unfold kStar
    exact mul_pos (Real.sqrt_pos.2 hn') (pow_pos (bigF_pos n) _)
  have hu : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 := fun g hg => (hG g hg).1.1
  have hun : ∀ g ∈ G, OUnit a 𝔭 ε g.1 := fun g hg => (hG g hg).2.1 𝔭 (mem_singleton_self 𝔭)
  have hτ : ∀ g ∈ G, ∀ e, 𝔭.valuation K (rshift hK a z₀ 𝔭 e ε g) ≤ 1 := by
    intro g hg e
    have hne : (omatch hK P₀ ε g).Nonempty := by
      rw [← card_pos]
      exact_mod_cast lt_of_lt_of_le hks (hG g hg).1.2.1
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hxP, hgxP⟩ := mem_omatch.1 hx
    exact val_rshift_le ha (hu g hg) (hun g hg) (hint x hxP _) (hint _ hgxP _)
  have hhits : ∀ g ∈ G, Real.log (2 * n) ^ (-4000 : ℝ) * √(r₁ * r₂) ≤
      rangeHits hK a W (bothZ 𝔭) ε (dblThr n 𝔭 / Real.log (2 * n) ^ (1000 : ℕ)) n
        r₁ r₂ g := fun g hg => (hG g hg).2.2
  clear hG
  generalize dblThr n 𝔭 / Real.log (2 * n) ^ (1000 : ℕ) = mh at hne1 hne2 hhits ⊢
  -- single coordinate labels repeat at most `r₁L^{−10⁸}` times in the source range
  have hδ0 : 0 ≤ Real.log (2 * n) ^ (-(10 ^ 8 : ℝ)) := Real.rpow_nonneg hL0.le _
  have hmult : ∀ e : Fin 2, ∀ X : resFld 𝔭,
      (#((massRange hK a W (bothZ 𝔭) mh n r₁).filter fun C => clsLab hK a z₀ 𝔭 e C = X) : ℝ) ≤
        r₁ * Real.log (2 * n) ^ (-(10 ^ 8 : ℝ)) := by
    intro e X
    have h := card_filter_clsLab_mul_le hWP₀ ha hint (mul_nonneg hn'.le hδ0) (hdiff e) mh n
      (r := r₁) (by linarith) X
    rw [show r₁ * (n * Real.log (2 * n) ^ (-(10 ^ 8 : ℝ))) =
      r₁ * Real.log (2 * n) ^ (-(10 ^ 8 : ℝ)) * n by ring] at h
    exact le_of_mul_le_mul_right h hn'
  have hδ : Real.log (2 * n) ^ (-(10 ^ 8 : ℝ)) ≤ (Real.log (2 * n) ^ 10000)⁻¹ := by
    rw [← rpow_neg_natCast' hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  clear hdiff hint hdbl hLA hpA hM
  generalize Real.log (2 * n) ^ (-(10 ^ 8 : ℝ)) = δ at hδ0 hmult hδ
  generalize Real.log (2 * (n : ℝ)) = L at hL64 hL1 hL0 hhits hδ ⊢
  -- `Λ = L^{2000}`
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = L ^ 2000 := ⟨_, rfl⟩
  have hLΛ : L ≤ Λ := by
    rw [hΛ]
    calc L = L ^ 1 := (pow_one _).symm
      _ ≤ L ^ 2000 := pow_le_pow_right₀ hL1 (by norm_num)
  have hΛ4 : 4 ≤ Λ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have e5 : Λ ^ 5 = L ^ 10000 := by rw [hΛ, ← pow_mul]
  have e8 : Λ ^ 8 = L ^ 16000 := by rw [hΛ, ← pow_mul]
  have e4 : (L ^ (-4000 : ℝ)) ^ 2 = (Λ ^ 4)⁻¹ := by
    rw [show (-4000 : ℝ) = -((4000 : ℕ) : ℝ) by norm_num, rpow_neg_natCast' hL0.le, hΛ, inv_pow,
      ← pow_mul, ← pow_mul]
  rw [← e5] at hδ
  rw [← e8]
  clear e5 e8
  -- `r = max(r₁, r₂)`
  obtain ⟨r, hr⟩ : ∃ r, r = max r₁ r₂ := ⟨_, rfl⟩
  rw [← hr]
  have hr1 : r₁ ≤ r := hr ▸ le_max_left _ _
  have hr2 : r₂ ≤ r := hr ▸ le_max_right _ _
  have hr0 : 0 < r := by linarith
  have hrp : r ≤ 2 * p * M := by
    rw [hr]
    exact max_le hb1 hb2
  -- the label sets and the reduced maps
  obtain ⟨D, hD⟩ : ∃ D, D = (massRange hK a W (bothZ 𝔭) mh n r₁).image
      (clsLab2 hK a z₀ 𝔭 ε) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = (massRange hK a W (bothZ 𝔭) mh n r₂).image
      (clsLab2 hK a z₀ 𝔭 0) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = G.image (rmap2 hK a z₀ 𝔭 ε) := ⟨_, rfl⟩
  have hDr : (#D : ℝ) ≤ r₁ := by
    rw [hD]
    exact le_trans (by exact_mod_cast card_image_le) (card_massRange_le _ _ hn hWn (by linarith))
  have hEr : (#E : ℝ) ≤ r₂ := by
    rw [hE]
    exact le_trans (by exact_mod_cast card_image_le) (card_massRange_le _ _ hn hWn (by linarith))
  have hRs : ∀ ρ ∈ R, ρ.1.1 * ρ.2.1 = 1 := by
    intro ρ hρ
    rw [hR] at hρ
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hρ
    exact rmap2_slope ha ε (hu g hg) (hun g hg)
  -- every map sends at least `r/Λ⁴` labels of `D` into `E`
  have hm : ∀ ρ ∈ R, r / Λ ^ 4 ≤ #(D.filter fun d => diagMap ρ d ∈ E) := by
    intro ρ hρ
    have hρ1 := hRs ρ hρ
    rw [hR] at hρ
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hρ
    have hlow := rangeHits_le_card_filter2 ha hW ε mh n r₁ r₂ (hu g hg) (hun g hg) (hτ g hg)
    rw [← hD, ← hE] at hlow
    have h1' : (#(D.filter fun d => diagMap (rmap2 hK a z₀ 𝔭 ε g) d ∈ E) : ℝ) ≤ r₁ :=
      le_trans (by exact_mod_cast card_filter_le _ _) hDr
    have h2' : (#(D.filter fun d => diagMap (rmap2 hK a z₀ 𝔭 ε g) d ∈ E) : ℝ) ≤ r₂ :=
      le_trans (by exact_mod_cast card_filter_diagMap_le hρ1 D E) hEr
    have h3 : L ^ (-4000 : ℝ) * √(r₁ * r₂) ≤
        #(D.filter fun d => diagMap (rmap2 hK a z₀ 𝔭 ε g) d ∈ E) :=
      le_trans (hhits g hg) (by exact_mod_cast hlow)
    have h4 := sq_mul_max_le (Real.rpow_pos_of_pos hL0 _) h1 h2 h1' h2' h3
    rw [e4, ← hr, inv_mul_eq_div] at h4
    exact h4
  -- single coordinates repeat at most `r/Λ⁵` times in `D`
  have hδr : r₁ * δ ≤ r / Λ ^ 5 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hr1 hδ hδ0 hr0.le
  have hM1' : ∀ ρ : (resFld 𝔭 × resFld 𝔭) × (resFld 𝔭 × resFld 𝔭), ∀ x : resFld 𝔭,
      (#((D.filter fun d => diagMap ρ d ∈ E).filter fun v => v.1 = x) : ℝ) ≤ r / Λ ^ 5 := by
    intro ρ x
    have hsub : ((D.filter fun d => diagMap ρ d ∈ E).filter fun v => v.1 = x) ⊆
        D.filter fun v => v.1 = x := filter_subset_filter _ (filter_subset _ _)
    have hc := card_filter_fst_le (hK := hK) (a := a) (z₀ := z₀)
      (massRange hK a W (bothZ 𝔭) mh n r₁) ε x
    rw [← hD] at hc
    calc (#((D.filter fun d => diagMap ρ d ∈ E).filter fun v => v.1 = x) : ℝ)
        ≤ #((massRange hK a W (bothZ 𝔭) mh n r₁).filter fun C => clsLab hK a z₀ 𝔭 ε C = x) := by
          exact_mod_cast (card_le_card hsub).trans hc
      _ ≤ r₁ * δ := hmult ε x
      _ ≤ r / Λ ^ 5 := hδr
  have hM2' : ∀ ρ : (resFld 𝔭 × resFld 𝔭) × (resFld 𝔭 × resFld 𝔭), ∀ y : resFld 𝔭,
      (#((D.filter fun d => diagMap ρ d ∈ E).filter fun v => v.2 = y) : ℝ) ≤ r / Λ ^ 5 := by
    intro ρ y
    have hsub : ((D.filter fun d => diagMap ρ d ∈ E).filter fun v => v.2 = y) ⊆
        D.filter fun v => v.2 = y := filter_subset_filter _ (filter_subset _ _)
    have hc := card_filter_snd_le (hK := hK) (a := a) (z₀ := z₀)
      (massRange hK a W (bothZ 𝔭) mh n r₁) ε y
    rw [← hD] at hc
    calc (#((D.filter fun d => diagMap ρ d ∈ E).filter fun v => v.2 = y) : ℝ)
        ≤ #((massRange hK a W (bothZ 𝔭) mh n r₁).filter
            fun C => clsLab hK a z₀ 𝔭 (1 + ε) C = y) := by
          exact_mod_cast (card_le_card hsub).trans hc
      _ ≤ r₁ * δ := hmult (1 + ε) y
      _ ≤ r / Λ ^ 5 := hδr
  -- every map has at least `r²/(2Λ⁸)` ordered pairs of nonzero distance
  have h45 : 4 * (r / Λ ^ 5) ≤ r / Λ ^ 4 := by
    rw [show r / Λ ^ 5 = r / Λ ^ 4 / Λ by rw [pow_succ, div_div], mul_div_assoc']
    rw [div_le_iff₀ hΛ0, mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left hΛ4 (div_nonneg hr0.le (pow_nonneg hΛ0.le _))
  have hgood : ∀ ρ ∈ R, (r / Λ ^ 4) ^ 2 / 2 ≤ #(goodPairs D E ρ) := by
    intro ρ hρ
    have hT := hm ρ hρ
    have hsq := sq_card_le_goodPairs (hM1' ρ) (hM2' ρ)
    unfold goodPairs
    generalize (#(D.filter fun d => diagMap ρ d ∈ E) : ℝ) = t at hT hsq
    generalize (#(((D.filter fun d => diagMap ρ d ∈ E) ×ˢ
      (D.filter fun d => diagMap ρ d ∈ E)).filter fun m => prodDist m.1 m.2 ≠ 0) : ℝ) = q at hsq ⊢
    have hs0 : 0 ≤ r / Λ ^ 4 := div_nonneg hr0.le (pow_nonneg hΛ0.le _)
    have ht0 : 0 ≤ t := hs0.trans hT
    have hMt : 2 * (r / Λ ^ 5) * t ≤ t ^ 2 / 2 := by
      have h := mul_le_mul_of_nonneg_right (h45.trans hT) ht0
      calc 2 * (r / Λ ^ 5) * t = 4 * (r / Λ ^ 5) * t / 2 := by ring
        _ ≤ t * t / 2 := div_le_div_of_nonneg_right h (by norm_num)
        _ = t ^ 2 / 2 := by ring
    have hst : (r / Λ ^ 4) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs0 hT 2
    calc (r / Λ ^ 4) ^ 2 / 2 ≤ t ^ 2 / 2 := div_le_div_of_nonneg_right hst (by norm_num)
      _ = t ^ 2 - t ^ 2 / 2 := by ring
      _ ≤ t ^ 2 - 2 * (r / Λ ^ 5) * t := sub_le_sub_left hMt _
      _ ≤ q := sub_le_iff_le_add.2 hsq
  -- the comparisons in `D ∪ E`
  have hcmp := card_mul_le_prodComparisons hRs hgood
  have hDE : (#(D ∪ E) : ℝ) ≤ 2 * r := by
    have h' : (#(D ∪ E) : ℝ) ≤ #D + #E := by exact_mod_cast card_union_le D E
    linarith
  have hSp : (#(D ∪ E) : ℝ) < (ringChar (resFld 𝔭) : ℝ) ^ (4 / 3 : ℝ) := by
    rw [hch]
    calc (#(D ∪ E) : ℝ) ≤ 2 * r := hDE
      _ ≤ 4 * p * M := by linarith
      _ < p ^ (4 / 3 : ℝ) := four_mul_lt_rpow (by linarith) hpM
  have hcmp2 := prodComparisons_le_of_mpprs hCM hM h2F (D ∪ E) hSp
  have h103 := rpow_ten_thirds_le (Nat.cast_nonneg _) hr0 hDE
  -- the number of maps
  have hRle : (#R : ℝ) ≤ 32 * (CM + 1) * r ^ (4 / 3 : ℝ) * Λ ^ 8 := by
    have hc : (#R : ℝ) * ((r / Λ ^ 4) ^ 2 / 2) ≤ (CM + 1) * (16 * r ^ 2 * r ^ (4 / 3 : ℝ)) :=
      hcmp.trans (hcmp2.trans (mul_le_mul_of_nonneg_left h103 (by linarith)))
    have e : (r / Λ ^ 4) ^ 2 / 2 * (2 * Λ ^ 8) = r ^ 2 := by
      rw [show (r / Λ ^ 4) ^ 2 / 2 * (2 * Λ ^ 8) = (r / Λ ^ 4 * Λ ^ 4) ^ 2 by ring,
        div_mul_cancel₀ r (pow_ne_zero 4 hΛ0.ne')]
    have hc2 : (#R : ℝ) * r ^ 2 ≤ 32 * (CM + 1) * r ^ (4 / 3 : ℝ) * Λ ^ 8 * r ^ 2 := by
      calc (#R : ℝ) * r ^ 2 = (#R : ℝ) * ((r / Λ ^ 4) ^ 2 / 2) * (2 * Λ ^ 8) := by
            rw [mul_assoc, e]
        _ ≤ (CM + 1) * (16 * r ^ 2 * r ^ (4 / 3 : ℝ)) * (2 * Λ ^ 8) :=
            mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num) (pow_nonneg hΛ0.le _))
        _ = 32 * (CM + 1) * r ^ (4 / 3 : ℝ) * Λ ^ 8 * r ^ 2 := by ring
    exact le_of_mul_le_mul_right hc2 (pow_pos hr0 2)
  -- the line sets of the full projection are determined by the reduced maps
  have himg : G.image (projLines hK a W (bothZ 𝔭) ε mh n r₁ r₂ (zshift ε (bothZ 𝔭))) =
      R.image (fun ρ => (((massRange hK a W (bothZ 𝔭) mh n r₁).biUnion id) ×ˢ
        ((massRange hK a W (bothZ 𝔭) mh n r₂).biUnion id)).filter fun m =>
        diagMap ρ (lab2 hK a z₀ 𝔭 ε m.1) = lab2 hK a z₀ 𝔭 0 m.2) := by
    rw [hR, image_image]
    exact image_congr fun g hg =>
      projLines_eq_filter2 ha hW ε mh n r₁ r₂ (hu g hg) (hun g hg) (hτ g hg)
  rw [himg]
  calc _ ≤ (#R : ℝ) := by exact_mod_cast card_image_le
    _ ≤ 32 * (CM + 1) * r ^ (4 / 3 : ℝ) * Λ ^ 8 := hRle
    _ ≤ C₁ * r ^ (4 / 3 : ℝ) * Λ ^ 8 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ (Real.rpow_nonneg hr0.le _))
          (pow_nonneg hΛ0.le _)

end CountThree

section Statement

variable {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K)
  (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K)

/-- **The map count of test 2 of Section 15.2** on every `W ⊆ P₀` where the test fails: the
second part of `MapTests` (`MapCounts.lean`), from Section 14 in the manuscript. -/
def MapTests2 (P₀ : Finset K) (Λ : Finset (HeightOneSpectrum (𝓞 K))) (n b : ℕ) (A C₁ : ℝ) :
    Prop :=
  ∀ W ⊆ P₀,
    ∀ (i : ℕ) (J : Finset (HeightOneSpectrum (𝓞 K))), J ⊆ Λ →
      (∀ 𝔭 ∈ J, InIv n A i (resChar 𝔭.asIdeal)) → 2 ≤ #J → #J ≤ b →
      Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J →
      (∀ I ⊂ J, ListConcl hK a W I (listThr n I)) → ¬ ListConcl hK a W J (listThr n J) →
      ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2,
        LineSums hK a P₀ W (graphZ J c) J n (kStar n) (n / ivStart n A i ^ (1 / 2 : ℝ))
          (listThr n J / Real.log (2 * n) ^ (1000 : ℕ)) (C₁ * ivStart n A i ^ (1 / 20 : ℝ))
          (C₁ * ivStart n A i ^ (-1 / 5 : ℝ))

end Statement

/-- **The map count of test 2 of Section 15.2** in the unrestricted range, quantified as
`MapCounts` (`MapCounts.lean`), with `MapTests2` in place of `MapTests`: the named hypothesis
left of `MapCounts` once tests 1 and 3 are proved from the theorems of Stevens and de Zeeuw and of
Murphy, Petridis, Pham, Rudnev and Stevens. It is not proved in this library. -/
def MapCounts2 : Prop :=
  ∀ Cd : ℝ, ∀ b : ℕ, 2 ≤ b → ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ (C₁ : ℝ) (n₀ : ℕ),
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P →
    ∀ hK : ConjStable K, FewDistances Cd (P.image (algebraMap K ℂ)) →
    ∀ Λ : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ 𝔭 ∈ Λ, Real.log (2 * #P) ^ A < resChar 𝔭.asIdeal) →
      ∀ (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K) (P₀ : Finset K), P₀ ⊆ P →
      (#P : ℝ) ≤ 2 * #P₀ →
      (∀ 𝔭 ∈ Λ, ∀ c, a 𝔭 c ≠ 0) → (∀ x ∈ P₀, ∀ 𝔭 ∈ Λ, ∀ c, NInt hK a z₀ 𝔭 c x) →
      (∀ 𝔭 ∈ Λ, ∀ c : Fin 2, ∀ x ∈ P₀,
        (#(P₀.filter fun y => SameRes hK a 𝔭 c x y) : ℝ) ≤
          #P * Real.log (2 * #P) ^ (-(10 ^ 8 : ℝ))) →
      MapTests2 hK a P₀ Λ #P b A C₁

/-- **The map counts of tests 2 and 3 with test 3 proved**: the theorem of Murphy, Petridis,
Pham, Rudnev and Stevens and the count of test 2 give `MapCounts23`, with `A ≥ max(A₀, 3301)`,
`C₁` replaced by `max(C₁, 32(C + 1))` and `n` so large that `log 2n ≥ 64`. -/
theorem mapCounts23_of_mpprs (hM : MurphyEtAl) (h2 : MapCounts2) : MapCounts23 := by
  obtain ⟨CM, hCM, hMB⟩ := hM.exists_nonneg
  intro Cd b hb
  obtain ⟨A₀, hA₀⟩ := h2 Cd b hb
  refine ⟨max A₀ 3301, fun A hA => ?_⟩
  obtain ⟨C₁, n₀, hC₁⟩ := hA₀ A (le_trans (le_max_left _ _) hA)
  have hA3 : (3301 : ℝ) ≤ A := le_trans (le_max_right _ _) hA
  have hLt : Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hLt.eventually (eventually_ge_atTop 64))
  refine ⟨max C₁ (32 * (CM + 1)), max (max n₀ n₁) 1, ?_⟩
  intro K _ P hP hK hFD Λ hΛ a z₀ P₀ hP₀P hhalf ha hint hdiff
  have hPn₀ : n₀ ≤ #P := le_trans (le_max_left _ _) (le_of_max_le_left hP)
  have hL : 64 ≤ Real.log (2 * (#P : ℝ)) :=
    hn₁ #P (le_trans (le_max_right _ _) (le_of_max_le_left hP))
  have hn : 0 < #P := lt_of_lt_of_le one_pos (le_of_max_le_right hP)
  have hL0 : 0 < Real.log (2 * (#P : ℝ)) := by linarith
  have hmap := hC₁ K P hPn₀ hK hFD Λ hΛ a z₀ P₀ hP₀P hhalf ha hint hdiff
  intro W hWP₀
  refine ⟨?_, ?_⟩
  · intro i J hJΛ hiv hJ2 hJb hinj hsub hfail c
    have hR : 0 ≤ ivStart #P A i := by
      unfold ivStart
      exact Real.rpow_nonneg hL0.le _
    exact (hmap W hWP₀ i J hJΛ hiv hJ2 hJb hinj hsub hfail c).mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR _))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR _))
  · intro i 𝔭 h𝔭 _ _ _
    exact mapCount_test3 hCM hMB hn hL hA3 hWP₀ (card_le_card hP₀P) (ha 𝔭 h𝔭)
      (fun x hx c => hint x hx 𝔭 h𝔭 c) (hΛ 𝔭 h𝔭) (hdiff 𝔭 h𝔭) _ (le_max_right _ _)

/-- **The map counts of Section 15.2 with tests 1 and 3 proved**, from the theorems of Stevens and
de Zeeuw and of Murphy, Petridis, Pham, Rudnev and Stevens and the count of test 2. -/
theorem mapCounts_of_mpprs (hS : StevensDeZeeuw) (hM : MurphyEtAl) (h2 : MapCounts2) :
    MapCounts :=
  mapCounts_of_sdz hS (mapCounts23_of_mpprs hM h2)

/-- **The incidence bound (15.4) with tests 1 and 3 proved.** -/
theorem testIncidences_of_mpprs (hS : StevensDeZeeuw) (hM : MurphyEtAl) (h2 : MapCounts2) :
    TestIncidences :=
  testIncidences_of_mapCounts (mapCounts_of_mpprs hS hM h2)

/-- **Proposition 15.1 as Section 16 uses it** from Propositions 10.1, 13.1, the theorems of
Stevens and de Zeeuw and of Murphy, Petridis, Pham, Rudnev and Stevens and the count of test 2 of
Section 15.2. -/
theorem largeResidueClasses_of_mpprs (hN : NormalizedSet) (hS : StevensDeZeeuw)
    (hM : MurphyEtAl) (h2 : MapCounts2) : LargeResidueClasses :=
  largeResidueClasses_of_maps hN (mapCounts_of_mpprs hS hM h2)

/-- **Proposition 16.1** from Propositions 10.1, 13.1, the theorems of Stevens and de Zeeuw and of
Murphy, Petridis, Pham, Rudnev and Stevens and the count of test 2 of Section 15.2. -/
theorem largeCharacteristics_of_mpprs (hN : NormalizedSet) (hS : StevensDeZeeuw)
    (hM : MurphyEtAl) (h2 : MapCounts2) : LargeCharacteristics :=
  largeCharacteristics_of_maps hN (mapCounts_of_mpprs hS hM h2)

/-- **Proposition 18.1** from Propositions 10.1, 13.1, the theorems of Stevens and de Zeeuw and of
Murphy, Petridis, Pham, Rudnev and Stevens, the count of test 2 of Section 15.2 and the joint test
(12.1). -/
theorem smallDifferenceSets_of_mpprs (hN : NormalizedSet) (hS : StevensDeZeeuw)
    (hM : MurphyEtAl) (h2 : MapCounts2) (hJT : JointTest) : SmallDifferenceSets :=
  smallDifferenceSets_of_maps hN (mapCounts_of_mpprs hS hM h2) hJT

end ArithmeticRigidity.AssertionB
