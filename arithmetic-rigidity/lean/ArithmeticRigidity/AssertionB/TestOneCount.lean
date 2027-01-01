/-
The count of reduced maps of test 1 of Section 15.2 of Price's manuscript (Hexagon 2612.03581v1),
from the theorem of Stevens and de Zeeuw.

Section 15.2, test 1: "There are at most `2rS^{40000}` reduced affine maps satisfying (15.5).
Otherwise select `N = ⌈rS^{40000}⌉` of their lines against `D × E`, padding the sets to size `⌈r⌉`.
This is possible since `r ≤ 2pS^{1000−C}`, so also `⌈r⌉N ≪ p²` and `⌈r⌉³ ≤ N³`. By Stevens and
de Zeeuw [13, Theorem 4] the incidences are `O(r^{5/4}N^{3/4} + N)`, contradicting `N·rS^{−8000}`
by `r ≥ S^B`." Section 15.1: "Call their label sets `D, E`, with `|D| ≤ r₁`, `|E| ≤ r₂`,
`r = max(r₁, r₂)`. For the reduced map `ρ` let `m_ρ = |ρD ∩ E|`. ...
`m_ρ ≥ S^{−4000}√(r₁r₂)`, `r₁, r₂ ≥ m_ρ ≥ rS^{−8000}`, `S^B ≤ r ≤ 2S^{1000}/D₀` (15.5)."

THIS FILE (Claude), in the unrestricted range `S = L = log 2n`:
* `clsLab`: the label of a class (that of any of its points, `clsLab_eq`); the label sets `D, E`
  are the labels of the classes of the two mass ranges, so `|D| ≤ r₁`, `|E| ≤ r₂`
  (`card_massRange_le`).
* `projLines_eq_filter`: in the full projection the lines of a unit motion are the pairs of points
  of the two ranges whose labels lie on the graph of its reduced map `rmap`
  (`ResidueFields.lean`), so motions with the same reduced map have the same lines.
* `rangeHits_le_incidences`: the count `m` of (15.5) is at most the number of labels of `D` that
  the reduced map sends into `E`; that number is at most `|D|` and `|E|`, so
  `m_ρ ≥ L^{−8000} r` (`sq_mul_max_le`).
* `listThr_single_ge`, `mul_pow_le_of_massRange`: `r L^{22000} ≤ 2p` (Price: `r ≤ 2pS^{1000−C}`).
* `mapCount_test1`: **the count of test 1**, `MapCount` with `N(r) = C₁rL^{40000}` for any
  `C₁ ≥ 1`, from `SdZBound` (`GridIncidences.lean`), for `L ≥ max(6 max(C, 1), 16/c₀, 4)`.
* `MapTests23`, `MapCounts23`: the counts of tests 2 and 3 alone, quantified as `MapCounts`, the
  named hypothesis left; `mapCounts_of_sdz : StevensDeZeeuw → MapCounts23 → MapCounts`.
* `testIncidences_of_sdz`, `largeResidueClasses_of_sdz`, `largeCharacteristics_of_sdz`,
  `smallDifferenceSets_of_sdz`: (15.4), Propositions 15.1, 16.1 and 18.1 with test 1 proved.
-/
import ArithmeticRigidity.AssertionB.GridIncidences
import ArithmeticRigidity.AssertionB.MapCounts

open Finset NumberField IsDedekindDomain Filter

namespace ArithmeticRigidity.AssertionB

section Labels

variable {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K)
  (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)

/-- The label of a class at `𝔭` in the coordinate `e`: the label of one of its points. -/
noncomputable def clsLab (𝔭 : HeightOneSpectrum (𝓞 K)) (e : Fin 2) (C : Finset K) :
    resFld 𝔭 :=
  if h : C.Nonempty then lab hK a z₀ 𝔭 e h.choose else 0

variable {hK a z₀}

omit [NumberField K] in
/-- The pairs of the partition of test 1 at `𝔭`: the single pair `(𝔭, c 𝔭)`. -/
theorem mem_graphZ_single {𝔭 : HeightOneSpectrum (𝓞 K)} {c : HeightOneSpectrum (𝓞 K) → Fin 2}
    {q : HeightOneSpectrum (𝓞 K) × Fin 2} : q ∈ graphZ {𝔭} c ↔ q = (𝔭, c 𝔭) := by
  rw [mem_graphZ, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    exact Prod.ext h1 (h2.trans (by rw [h1]))
  · rintro rfl
    exact ⟨rfl, rfl⟩

omit [NumberField K] in
/-- The target partition of test 1 at `𝔭`: the single pair `(𝔭, c 𝔭 + ε)`. -/
theorem mem_zshift_graphZ_single {𝔭 : HeightOneSpectrum (𝓞 K)}
    {c : HeightOneSpectrum (𝓞 K) → Fin 2} {ε : Fin 2} {q : HeightOneSpectrum (𝓞 K) × Fin 2} :
    q ∈ zshift ε (graphZ {𝔭} c) ↔ q = (𝔭, c 𝔭 + ε) := by
  rw [mem_zshift, mem_graphZ_single]
  constructor
  · intro h
    have h1 : q.1 = 𝔭 := congrArg Prod.fst h
    have h2 : q.2 + ε = c 𝔭 := congrArg Prod.snd h
    refine Prod.ext h1 ?_
    change q.2 = c 𝔭 + ε
    rw [← h2, fin_two_add_add]
  · rintro rfl
    simp only [fin_two_add_add]

/-- A class is nonempty. -/
theorem nonempty_of_mem_zclasses {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    (ha : ∀ q ∈ Z, a q.1 q.2 ≠ 0) {C : Finset K} (hC : C ∈ zclasses hK a W Z) : C.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
  exact ⟨x, self_mem_zcls ha hx⟩

/-- The points of a class lie in `W`. -/
theorem mem_of_mem_zclasses {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {C : Finset K} (hC : C ∈ zclasses hK a W Z) {x : K} (hx : x ∈ C) : x ∈ W := by
  obtain ⟨y, -, rfl⟩ := mem_image.1 hC
  exact zcls_subset W Z y hx

/-- **The label of a class is the label of each of its points**, when the class is one of a
partition containing `(𝔭, e)` and the points of `W` have integral coordinates at `𝔭`. -/
theorem clsLab_eq {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {𝔭 : HeightOneSpectrum (𝓞 K)} {e : Fin 2} (hq : (𝔭, e) ∈ Z) (ha : a 𝔭 e ≠ 0)
    (hW : ∀ x ∈ W, NInt hK a z₀ 𝔭 e x) {C : Finset K} (hC : C ∈ zclasses hK a W Z) {x : K}
    (hx : x ∈ C) : clsLab hK a z₀ 𝔭 e C = lab hK a z₀ 𝔭 e x := by
  have hne : C.Nonempty := ⟨x, hx⟩
  unfold clsLab
  rw [dite_eq_left hne]
  have hy := hne.choose_spec
  obtain ⟨y₀, -, rfl⟩ := mem_image.1 hC
  have h1 := (mem_zcls.1 hy).2 _ hq
  have h2 := (mem_zcls.1 hx).2 _ hq
  exact (lab_eq_lab_iff ha (hW _ (mem_zcls.1 hy).1) (hW _ (mem_zcls.1 hx).1)).2
    (sameRes_trans (sameRes_symm h1) h2)

/-- The classes of a mass range number at most `r|W|/n`: `#range · n ≤ r|W|`. -/
theorem card_massRange_mul_le (W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (mh : ℝ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (#(massRange hK a W Z mh n r) : ℝ) * n ≤ r * #W := by
  have h1 : (∑ C ∈ massRange hK a W Z mh n r, (#C : ℝ)) ≤ #W := by
    exact_mod_cast sum_card_le_of_subset_zclasses (massRange_subset W Z mh n r)
  have h2 : (#(massRange hK a W Z mh n r) : ℝ) * n ≤
      r * ∑ C ∈ massRange hK a W Z mh n r, (#C : ℝ) := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun C hC => (mem_massRange.1 hC).2.2.1.le
  calc (#(massRange hK a W Z mh n r) : ℝ) * n ≤ r * ∑ C ∈ massRange hK a W Z mh n r, (#C : ℝ) :=
        h2
    _ ≤ r * #W := mul_le_mul_of_nonneg_left h1 hr

/-- **A mass range holds at most `r` classes** when `|W| ≤ n`. -/
theorem card_massRange_le {W : Finset K} (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (mh : ℝ) {n : ℕ} (hn : 0 < n) (hW : #W ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    (#(massRange hK a W Z mh n r) : ℝ) ≤ r := by
  have h := card_massRange_mul_le (hK := hK) (a := a) W Z mh n hr
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hW' : (#W : ℝ) ≤ n := by exact_mod_cast hW
  have h' : (#(massRange hK a W Z mh n r) : ℝ) * n ≤ r * n :=
    h.trans (mul_le_mul_of_nonneg_left hW' hr)
  exact le_of_mul_le_mul_right h' hn'

end Labels

section CountOne

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

/-- **The lines of a unit motion in the full projection** of test 1 at `𝔭`: the pairs of points of
the two mass ranges whose labels lie on the graph of the reduced map. -/
theorem projLines_eq_filter {𝔭 : HeightOneSpectrum (𝓞 K)} (ha : ∀ c, a 𝔭 c ≠ 0) {W : Finset K}
    (hW : ∀ x ∈ W, ∀ c, NInt hK a z₀ 𝔭 c x) (c : HeightOneSpectrum (𝓞 K) → Fin 2) (ε : Fin 2)
    (mh : ℝ) (n : ℕ) (r₁ r₂ : ℝ) {g : K × K} (hu : ‖(g.1 : ℂ)‖ = 1) (hun : OUnit a 𝔭 ε g.1)
    (hτ : 𝔭.valuation K (rshift hK a z₀ 𝔭 (c 𝔭) ε g) ≤ 1) :
    projLines hK a W (graphZ {𝔭} c) ε mh n r₁ r₂ (zshift ε (graphZ {𝔭} c)) g =
      (((massRange hK a W (graphZ {𝔭} c) mh n r₁).biUnion id) ×ˢ
        ((massRange hK a W (zshift ε (graphZ {𝔭} c)) mh n r₂).biUnion id)).filter fun m =>
        (rmap hK a z₀ 𝔭 (c 𝔭) ε g).1 * lab hK a z₀ 𝔭 (c 𝔭) m.1 +
          (rmap hK a z₀ 𝔭 (c 𝔭) ε g).2 = lab hK a z₀ 𝔭 (c 𝔭 + ε) m.2 := by
  unfold projLines
  refine filter_congr fun m hm => ?_
  obtain ⟨h1, h2⟩ := mem_product.1 hm
  have hx := hW _ (biUnion_massRange_subset W _ mh n r₁ h1) (c 𝔭)
  have hy := hW _ (biUnion_massRange_subset W _ mh n r₂ h2) (c 𝔭 + ε)
  rw [← sameRes_iff_rmap ha hu hun hτ hx hy]
  constructor
  · intro h
    exact h (𝔭, c 𝔭 + ε) (mem_zshift_graphZ_single.2 rfl)
  · intro h q hq
    rw [mem_zshift_graphZ_single.1 hq]
    exact h

/-- **The count `m` of (15.5) is at most the number of labels of `D` that the reduced map sends
into `E`**: each class of the source range with a match into the target range gives its label,
which the reduced map sends to the label of the target class, and distinct classes have distinct
labels. -/
theorem rangeHits_le_incidences {𝔭 : HeightOneSpectrum (𝓞 K)} (ha : ∀ c, a 𝔭 c ≠ 0)
    {W : Finset K} (hW : ∀ x ∈ W, ∀ c, NInt hK a z₀ 𝔭 c x) (c : HeightOneSpectrum (𝓞 K) → Fin 2)
    (ε : Fin 2) (mh : ℝ) (n : ℕ) (r₁ r₂ : ℝ) {g : K × K} (hu : ‖(g.1 : ℂ)‖ = 1)
    (hun : OUnit a 𝔭 ε g.1) (hτ : 𝔭.valuation K (rshift hK a z₀ 𝔭 (c 𝔭) ε g) ≤ 1) :
    rangeHits hK a W (graphZ {𝔭} c) ε mh n r₁ r₂ g ≤
      #(((massRange hK a W (graphZ {𝔭} c) mh n r₁).image (clsLab hK a z₀ 𝔭 (c 𝔭))).filter
        fun d => (rmap hK a z₀ 𝔭 (c 𝔭) ε g).1 * d + (rmap hK a z₀ 𝔭 (c 𝔭) ε g).2 ∈
          (massRange hK a W (zshift ε (graphZ {𝔭} c)) mh n r₂).image
            (clsLab hK a z₀ 𝔭 (c 𝔭 + ε))) := by
  have hq : (𝔭, c 𝔭) ∈ graphZ {𝔭} c := mem_graphZ_single.2 rfl
  have hq' : (𝔭, c 𝔭 + ε) ∈ zshift ε (graphZ {𝔭} c) := mem_zshift_graphZ_single.2 rfl
  have haZ : ∀ q ∈ graphZ {𝔭} c, a q.1 q.2 ≠ 0 := fun q hq => by
    rw [mem_graphZ_single.1 hq]; exact ha _
  have hWe : ∀ x ∈ W, NInt hK a z₀ 𝔭 (c 𝔭) x := fun x hx => hW x hx _
  have hWe' : ∀ x ∈ W, NInt hK a z₀ 𝔭 (c 𝔭 + ε) x := fun x hx => hW x hx _
  unfold rangeHits
  refine card_le_card_of_injOn (clsLab hK a z₀ 𝔭 (c 𝔭)) ?_ ?_
  · intro C hC
    obtain ⟨hCm, h2⟩ := mem_filter.1 hC
    have hCz := massRange_subset W _ mh n r₁ hCm
    obtain ⟨x, hx⟩ := card_pos.1 (lt_of_lt_of_le (by norm_num) h2)
    obtain ⟨hxC, hgx⟩ := mem_ointo.1 hx
    obtain ⟨C', hC', hgxC'⟩ := mem_biUnion.1 hgx
    have hxW : x ∈ W := mem_of_mem_zclasses hCz hxC
    have hgxW : g.1 * coordHom hK ε x + g.2 ∈ W :=
      biUnion_massRange_subset W _ mh n r₂ hgx
    refine mem_filter.2 ⟨mem_image_of_mem _ hCm, ?_⟩
    rw [clsLab_eq hq (ha _) hWe hCz hxC,
      (sameRes_iff_rmap ha hu hun hτ (hWe x hxW) (hWe' _ hgxW)).1 (sameRes_self (ha _) _),
      ← clsLab_eq hq' (ha _) hWe' (massRange_subset W _ mh n r₂ hC') hgxC']
    exact mem_image_of_mem _ hC'
  · intro C hC C' hC' h
    have hCz := massRange_subset W _ mh n r₁ (mem_filter.1 hC).1
    have hCz' := massRange_subset W _ mh n r₁ (mem_filter.1 hC').1
    obtain ⟨x, hx⟩ := nonempty_of_mem_zclasses haZ hCz
    obtain ⟨x', hx'⟩ := nonempty_of_mem_zclasses haZ hCz'
    have hxW : x ∈ W := mem_of_mem_zclasses hCz hx
    have hx'W : x' ∈ W := mem_of_mem_zclasses hCz' hx'
    have hl : lab hK a z₀ 𝔭 (c 𝔭) x = lab hK a z₀ 𝔭 (c 𝔭) x' := by
      rw [← clsLab_eq hq (ha _) hWe hCz hx, ← clsLab_eq hq (ha _) hWe hCz' hx']
      exact h
    have hs := (lab_eq_lab_iff (ha _) (hWe x hxW) (hWe x' hx'W)).1 hl
    have hZ : ∀ q ∈ graphZ {𝔭} c, SameRes hK a q.1 q.2 x x' := fun q hq => by
      rw [mem_graphZ_single.1 hq]; exact hs
    change C = C'
    rw [eq_zcls_of_mem_zclasses hCz hx, eq_zcls_of_mem_zclasses hCz' hx',
      zcls_eq_of_sameRes hZ]

/-- **The incidences of one reduced map with `D × E`** are at most `|E|`: the map is injective. -/
theorem card_filter_le_of_ne_zero {F : Type*} [Field F] [DecidableEq F] {D E : Finset F}
    {l : F × F} (hl : l.1 ≠ 0) : #(D.filter fun d => l.1 * d + l.2 ∈ E) ≤ #E := by
  refine card_le_card_of_injOn (fun d => l.1 * d + l.2) ?_ ?_
  · intro d hd
    exact (mem_filter.1 hd).2
  · intro d _ d' _ h
    have h' : l.1 * d + l.2 = l.1 * d' + l.2 := h
    exact mul_left_cancel₀ hl (add_right_cancel h')

/-- **From (15.5) to `m ≥ rS^{−8000}`**: `λ√(r₁r₂) ≤ m ≤ min(r₁, r₂)` with `r₁, r₂ ≥ 1` gives
`λ² max(r₁, r₂) ≤ m`. -/
theorem sq_mul_max_le {l r₁ r₂ m : ℝ} (hl : 0 < l) (h1 : 1 ≤ r₁) (h2 : 1 ≤ r₂) (hm1 : m ≤ r₁)
    (hm2 : m ≤ r₂) (h : l * √(r₁ * r₂) ≤ m) : l ^ 2 * max r₁ r₂ ≤ m := by
  have hs : 0 < √(r₁ * r₂) := Real.sqrt_pos.2 (by nlinarith)
  have hm0 : 0 < m := lt_of_lt_of_le (mul_pos hl hs) h
  have hsq : l ^ 2 * (r₁ * r₂) ≤ m * m := by
    have h' := mul_le_mul h h (by positivity) hm0.le
    calc l ^ 2 * (r₁ * r₂) = l * √(r₁ * r₂) * (l * √(r₁ * r₂)) := by
          rw [show l * √(r₁ * r₂) * (l * √(r₁ * r₂)) = l ^ 2 * (√(r₁ * r₂) * √(r₁ * r₂)) by ring,
            Real.mul_self_sqrt (by nlinarith)]
      _ ≤ m * m := h'
  rcases le_total r₁ r₂ with hr | hr
  · rw [max_eq_right hr]
    refine le_of_mul_le_mul_right ?_ hm0
    calc l ^ 2 * r₂ * m ≤ l ^ 2 * r₂ * r₁ := mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ = l ^ 2 * (r₁ * r₂) := by ring
      _ ≤ m * m := hsq
  · rw [max_eq_left hr]
    refine le_of_mul_le_mul_right ?_ hm0
    calc l ^ 2 * r₁ * m ≤ l ^ 2 * r₁ * r₂ := mul_le_mul_of_nonneg_left hm2 (by positivity)
      _ = l ^ 2 * (r₁ * r₂) := by ring
      _ ≤ m * m := hsq

omit [NumberField K] in
/-- The threshold of test 1 at one place: `nL^{23000} ≤ p·t`, `t = nL^{10⁷}/min(p, √n)`. -/
theorem listThr_single_ge {n : ℕ} (hn : 0 < n) (hL1 : 1 ≤ Real.log (2 * n))
    {𝔭 : HeightOneSpectrum (𝓞 K)} (hp : (0 : ℝ) < resChar 𝔭.asIdeal) :
    n * Real.log (2 * n) ^ 23000 ≤ resChar 𝔭.asIdeal * listThr n {𝔭} := by
  have hT : Real.log (2 * n) ^ 23000 ≤ Real.log (2 * n) ^ (10000000 : ℕ) :=
    pow_le_pow_right₀ hL1 (by norm_num)
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hm : 0 < min (resChar 𝔭.asIdeal : ℝ) (√(n : ℝ)) := lt_min hp hs
  have hmin : min (resChar 𝔭.asIdeal : ℝ) (√(n : ℝ)) ≤ resChar 𝔭.asIdeal := min_le_left _ _
  unfold listThr
  rw [prod_singleton]
  generalize Real.log (2 * (n : ℝ)) ^ (10000000 : ℕ) = T at hT ⊢
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  rw [mul_div_assoc', le_div_iff₀ hm]
  calc (n : ℝ) * Real.log (2 * n) ^ 23000 * min (resChar 𝔭.asIdeal : ℝ) (√(n : ℝ))
      ≤ n * T * resChar 𝔭.asIdeal :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg n)) hmin hm.le (by positivity)
    _ = resChar 𝔭.asIdeal * (n * T) := by ring

/-- **The ranges of test 1 are below `2p/L^{22000}`** (Price: `r ≤ 2pS^{1000−C}`): a class of more
than `m_h = t/L^{1000}` points in the range of `r` gives `r m_h ≤ 2n`. -/
theorem mul_pow_le_of_massRange {𝔭 : HeightOneSpectrum (𝓞 K)} {n : ℕ} (hn : 0 < n)
    (hL1 : 1 ≤ Real.log (2 * n)) (hp : (0 : ℝ) < resChar 𝔭.asIdeal) {W : Finset K}
    {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (hne : (massRange hK a W Z (listThr n {𝔭} / Real.log (2 * n) ^ (1000 : ℕ)) n r).Nonempty) :
    r * Real.log (2 * n) ^ 22000 ≤ 2 * resChar 𝔭.asIdeal := by
  have h := mul_le_of_massRange_nonempty hr hne
  have ht := listThr_single_ge hn hL1 hp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < Real.log (2 * n) := by linarith
  generalize listThr n {𝔭} = t at h ht
  rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h
  have key : r * Real.log (2 * n) ^ 22000 * (n * Real.log (2 * n) ^ 1000) ≤
      2 * resChar 𝔭.asIdeal * (n * Real.log (2 * n) ^ 1000) := by
    calc r * Real.log (2 * n) ^ 22000 * (n * Real.log (2 * n) ^ 1000)
        = r * (n * Real.log (2 * n) ^ 23000) := by ring
      _ ≤ r * (resChar 𝔭.asIdeal * t) := mul_le_mul_of_nonneg_left ht hr
      _ = resChar 𝔭.asIdeal * (r * t) := by ring
      _ ≤ resChar 𝔭.asIdeal * (2 * n * Real.log (2 * n) ^ 1000) :=
          mul_le_mul_of_nonneg_left h hp.le
      _ = 2 * resChar 𝔭.asIdeal * (n * Real.log (2 * n) ^ 1000) := by ring
  exact le_of_mul_le_mul_right key (by positivity)

/-- **The count of test 1** (Section 15.2) from the theorem of Stevens and de Zeeuw: at a place
`𝔭` with all points of `P₀` integral and single residue classes of at most `nL^{−10⁸}` points, for
`L = log 2n ≥ max(6 max(C, 1), 16/c₀, 4)`, the reduced maps of the motions satisfying (15.5) number
fewer than `rL^{40000}`, so `MapCount` holds with `N(r) = C₁rL^{40000}` for every `C₁ ≥ 1`. -/
theorem mapCount_test1 {c₀ CS : ℝ} (hc₀ : 0 < c₀) (hS : SdZBound c₀ CS) {n : ℕ} (hn : 0 < n)
    (hLC : 6 * max CS 1 ≤ Real.log (2 * n)) (hLc : 16 / c₀ ≤ Real.log (2 * n))
    (hL4 : 4 ≤ Real.log (2 * n)) {P₀ W : Finset K} (hWP₀ : W ⊆ P₀) (hP₀ : #P₀ ≤ n)
    {𝔭 : HeightOneSpectrum (𝓞 K)} (ha : ∀ c, a 𝔭 c ≠ 0)
    (hint : ∀ x ∈ P₀, ∀ c, NInt hK a z₀ 𝔭 c x) (hp : (0 : ℝ) < resChar 𝔭.asIdeal)
    (hdiff : ∀ c : Fin 2, ∀ x ∈ P₀, (#(P₀.filter fun y => SameRes hK a 𝔭 c x y) : ℝ) ≤
      n * Real.log (2 * n) ^ (-(10 ^ 8 : ℝ)))
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) {C₁ : ℝ} (hC₁ : 1 ≤ C₁) :
    MapCount hK a P₀ W (graphZ {𝔭} c) {𝔭} n (kStar n)
      (n / Real.log (2 * n) ^ (1000000 : ℕ)) (listThr n {𝔭} / Real.log (2 * n) ^ (1000 : ℕ))
      (fun r => C₁ * r * Real.log (2 * n) ^ (40000 : ℕ)) := by
  intro ε r₁ r₂ G h1 h2 hne1 hne2 hG
  beta_reduce
  have hL1 : 1 ≤ Real.log (2 * n) := by linarith
  have hL0 : 0 < Real.log (2 * n) := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hW : ∀ x ∈ W, ∀ c, NInt hK a z₀ 𝔭 c x := fun x hx => hint x (hWP₀ hx)
  have hWn : #W ≤ n := (card_le_card hWP₀).trans hP₀
  have hq : (𝔭, c 𝔭) ∈ graphZ {𝔭} c := mem_graphZ_single.2 rfl
  -- the ranges: `r₁ ≥ L^{10000}` (diffuseness), `r_i L^{22000} ≤ 2p` (heavy classes)
  have h10 : Real.log (2 * n) ^ 10000 ≤ r₁ :=
    pow_le_of_massRange_nonempty hWP₀ hq hn hL1 (hdiff (c 𝔭)) (by norm_num) hne1
  have hp₁ := mul_pow_le_of_massRange hn hL1 hp (by linarith) hne1
  have hp₂ := mul_pow_le_of_massRange hn hL1 hp (by linarith) hne2
  -- the motions: unit slopes, integral intercepts (each has a match on `P₀`)
  have hks : 0 < kStar n := by
    unfold kStar
    exact mul_pos (Real.sqrt_pos.2 hn') (pow_pos (bigF_pos n) _)
  have hu : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 := fun g hg => (hG g hg).1.1
  have hun : ∀ g ∈ G, OUnit a 𝔭 ε g.1 := fun g hg => (hG g hg).2.1 𝔭 (mem_singleton_self 𝔭)
  have hτ : ∀ g ∈ G, 𝔭.valuation K (rshift hK a z₀ 𝔭 (c 𝔭) ε g) ≤ 1 := by
    intro g hg
    have hne : (omatch hK P₀ ε g).Nonempty := by
      rw [← card_pos]
      exact_mod_cast lt_of_lt_of_le hks (hG g hg).1.2.1
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hxP, hgxP⟩ := mem_omatch.1 hx
    exact val_rshift_le ha (hu g hg) (hun g hg) (hint x hxP _) (hint _ hgxP _)
  have hhits : ∀ g ∈ G, Real.log (2 * n) ^ (-4000 : ℝ) * √(r₁ * r₂) ≤
      rangeHits hK a W (graphZ {𝔭} c) ε (listThr n {𝔭} / Real.log (2 * n) ^ (1000 : ℕ)) n
        r₁ r₂ g := fun g hg => (hG g hg).2.2
  clear hdiff hG hint hks
  generalize listThr n {𝔭} / Real.log (2 * n) ^ (1000 : ℕ) = mh at hne1 hne2 hhits ⊢
  generalize Real.log (2 * (n : ℝ)) = L at hL1 hL0 hLC hLc hL4 h10 hp₁ hp₂ hhits ⊢
  -- `Λ = L^{2000}`
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = L ^ 2000 := ⟨_, rfl⟩
  have hLΛ : L ≤ Λ := by
    rw [hΛ]
    calc L = L ^ 1 := (pow_one _).symm
      _ ≤ L ^ 2000 := pow_le_pow_right₀ hL1 (by norm_num)
  have hΛ1 : 1 ≤ Λ := hL1.trans hLΛ
  have hΛ0 : 0 < Λ := by linarith
  have e5 : Λ ^ 5 = L ^ 10000 := by rw [hΛ, ← pow_mul]
  have e11 : Λ ^ 11 = L ^ 22000 := by rw [hΛ, ← pow_mul]
  have e20 : Λ ^ 20 = L ^ 40000 := by rw [hΛ, ← pow_mul]
  have e4 : (L ^ (-4000 : ℝ)) ^ 2 = (Λ ^ 4)⁻¹ := by
    rw [show (-4000 : ℝ) = -((4000 : ℕ) : ℝ) by norm_num, rpow_neg_natCast' hL0.le, hΛ, inv_pow,
      ← pow_mul, ← pow_mul]
  rw [← e5] at h10
  rw [← e11] at hp₁ hp₂
  rw [← e20]
  clear e5 e11 e20
  -- `r = max(r₁, r₂)`
  obtain ⟨r, hr⟩ : ∃ r, r = max r₁ r₂ := ⟨_, rfl⟩
  rw [← hr]
  have hr1 : r₁ ≤ r := hr ▸ le_max_left _ _
  have hr2 : r₂ ≤ r := hr ▸ le_max_right _ _
  have hr1' : 1 ≤ r := h1.trans hr1
  have hr0 : 0 < r := by linarith
  have hrΛ5 : Λ ^ 5 ≤ r := h10.trans hr1
  have hrp : r * Λ ^ 11 ≤ 2 * resChar 𝔭.asIdeal := by
    rcases le_total r₁ r₂ with h12 | h12
    · rw [hr, max_eq_right h12]
      exact hp₂
    · rw [hr, max_eq_left h12]
      exact hp₁
  -- the label sets and the lines
  obtain ⟨D, hD⟩ : ∃ D, D = (massRange hK a W (graphZ {𝔭} c) mh n r₁).image
      (clsLab hK a z₀ 𝔭 (c 𝔭)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = (massRange hK a W (zshift ε (graphZ {𝔭} c)) mh n r₂).image
      (clsLab hK a z₀ 𝔭 (c 𝔭 + ε)) := ⟨_, rfl⟩
  obtain ⟨Ls, hLs⟩ : ∃ Ls, Ls = G.image (rmap hK a z₀ 𝔭 (c 𝔭) ε) := ⟨_, rfl⟩
  have hDr : (#D : ℝ) ≤ r₁ := by
    rw [hD]
    exact le_trans (by exact_mod_cast card_image_le) (card_massRange_le _ _ hn hWn (by linarith))
  have hEr : (#E : ℝ) ≤ r₂ := by
    rw [hE]
    exact le_trans (by exact_mod_cast card_image_le) (card_massRange_le _ _ hn hWn (by linarith))
  -- every line meets `D × E` in at least `r/Λ⁴` points
  have hm : ∀ l ∈ Ls, r / Λ ^ 4 ≤ #(D.filter fun d => l.1 * d + l.2 ∈ E) := by
    intro l hl
    rw [hLs] at hl
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hl
    have hlow := rangeHits_le_incidences ha hW c ε mh n r₁ r₂ (hu g hg) (hun g hg) (hτ g hg)
    rw [← hD, ← hE] at hlow
    have h1' : (#(D.filter fun d => (rmap hK a z₀ 𝔭 (c 𝔭) ε g).1 * d +
        (rmap hK a z₀ 𝔭 (c 𝔭) ε g).2 ∈ E) : ℝ) ≤ r₁ :=
      le_trans (by exact_mod_cast card_filter_le _ _) hDr
    have hEl := card_filter_le_of_ne_zero (D := D) (E := E) (l := rmap hK a z₀ 𝔭 (c 𝔭) ε g)
      (rmap_fst_ne_zero (z₀ := z₀) ha (c 𝔭) (hu g hg) (hun g hg))
    have h2' : (#(D.filter fun d => (rmap hK a z₀ 𝔭 (c 𝔭) ε g).1 * d +
        (rmap hK a z₀ 𝔭 (c 𝔭) ε g).2 ∈ E) : ℝ) ≤ r₂ :=
      le_trans (by exact_mod_cast hEl) hEr
    have h3 : L ^ (-4000 : ℝ) * √(r₁ * r₂) ≤
        #(D.filter fun d => (rmap hK a z₀ 𝔭 (c 𝔭) ε g).1 * d +
          (rmap hK a z₀ 𝔭 (c 𝔭) ε g).2 ∈ E) :=
      le_trans (hhits g hg) (by exact_mod_cast hlow)
    have h4 := sq_mul_max_le (Real.rpow_pos_of_pos hL0 _) h1 h2 h1' h2' h3
    rw [e4, ← hr, inv_mul_eq_div] at h4
    exact h4
  -- the numbers of Stevens and de Zeeuw: `N = ⌈rΛ^{20}⌉`, `M = ⌈r⌉`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈r * Λ ^ 20⌉₊ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈r⌉₊ := ⟨_, rfl⟩
  have hΛ20 : 1 ≤ Λ ^ 20 := one_le_pow₀ hΛ1
  have hrΛ : 1 ≤ r * Λ ^ 20 := one_le_mul_of_one_le_of_one_le hr1' hΛ20
  have hM2 : (M : ℝ) ≤ 2 * r := by
    have := Nat.ceil_lt_add_one hr0.le
    rw [hM]
    linarith
  have hNle : (N : ℝ) ≤ 2 * (r * Λ ^ 20) := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans hrΛ)
    rw [hN]
    linarith
  have hNge : r * Λ ^ 20 ≤ N := hN ▸ Nat.le_ceil _
  have hch := ringChar_resFld 𝔭
  have hΛ11 : 4 ≤ Λ ^ 11 := by
    calc (4 : ℝ) ≤ Λ := hL4.trans hLΛ
      _ = Λ ^ 1 := (pow_one _).symm
      _ ≤ Λ ^ 11 := pow_le_pow_right₀ hΛ1 (by norm_num)
  have hMp : M ≤ ringChar (resFld 𝔭) := by
    rw [hch]
    have h4r : 4 * r ≤ 2 * resChar 𝔭.asIdeal := by
      calc 4 * r ≤ Λ ^ 11 * r := mul_le_mul_of_nonneg_right hΛ11 hr0.le
        _ = r * Λ ^ 11 := by ring
        _ ≤ 2 * resChar 𝔭.asIdeal := hrp
    have : (M : ℝ) ≤ resChar 𝔭.asIdeal := by linarith
    exact_mod_cast this
  have hMN : M ≤ N := by
    rw [hM, hN]
    exact Nat.ceil_mono (le_mul_of_one_le_right hr0.le hΛ20)
  have hDM : #D ≤ M := by
    have : (#D : ℝ) ≤ M := le_trans (hDr.trans hr1) (hM ▸ Nat.le_ceil r)
    exact_mod_cast this
  have hEM : #E ≤ M := by
    have : (#E : ℝ) ≤ M := le_trans (hEr.trans hr2) (hM ▸ Nat.le_ceil r)
    exact_mod_cast this
  have hc : (M : ℝ) * N ≤ c₀ * (ringChar (resFld 𝔭) : ℝ) ^ 2 := by
    rw [hch]
    have h16 : 16 ≤ c₀ * Λ := by
      have := (div_le_iff₀ hc₀).1 (hLc.trans hLΛ)
      linarith
    have hΛ2 : Λ ≤ Λ ^ 2 := le_self_pow₀ hΛ1 (by norm_num)
    have hc16 : 16 ≤ c₀ * Λ ^ 2 := h16.trans (mul_le_mul_of_nonneg_left hΛ2 hc₀.le)
    have hsq : (r * Λ ^ 11) ^ 2 ≤ (2 * resChar 𝔭.asIdeal) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hr0.le (pow_nonneg hΛ0.le 11)) hrp 2
    have hr2Λ : 0 ≤ 4 * r ^ 2 * Λ ^ 20 :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg r)) (pow_nonneg hΛ0.le 20)
    have key : (M : ℝ) * N * 16 ≤ c₀ * (resChar 𝔭.asIdeal : ℝ) ^ 2 * 16 := by
      calc (M : ℝ) * N * 16 ≤ 2 * r * (2 * (r * Λ ^ 20)) * 16 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hM2 hNle (Nat.cast_nonneg _) (by linarith)) (by norm_num)
        _ = 4 * r ^ 2 * Λ ^ 20 * 16 := by ring
        _ ≤ 4 * r ^ 2 * Λ ^ 20 * (c₀ * Λ ^ 2) := mul_le_mul_of_nonneg_left hc16 hr2Λ
        _ = 4 * c₀ * (r * Λ ^ 11) ^ 2 := by ring
        _ ≤ 4 * c₀ * (2 * resChar 𝔭.asIdeal) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num) hc₀.le)
        _ = c₀ * (resChar 𝔭.asIdeal : ℝ) ^ 2 * 16 := by ring
    exact le_of_mul_le_mul_right key (by norm_num)
  have hbig := sdz_arith (C := CS) (m := r / Λ ^ 4) (hLC.trans hLΛ) hrΛ5 hM2 hNge le_rfl
  have hlt := card_lt_of_sdz hS hDM hEM hMp hMN hc hm hbig
  have hlt' : (#Ls : ℝ) < r * Λ ^ 20 := by
    rw [hN] at hlt
    exact Nat.lt_ceil.1 hlt
  -- the line sets of the full projection are determined by the reduced maps
  have himg : G.image (projLines hK a W (graphZ {𝔭} c) ε mh n r₁ r₂
      (zshift ε (graphZ {𝔭} c))) =
      Ls.image (fun l => (((massRange hK a W (graphZ {𝔭} c) mh n r₁).biUnion id) ×ˢ
        ((massRange hK a W (zshift ε (graphZ {𝔭} c)) mh n r₂).biUnion id)).filter fun m =>
        l.1 * lab hK a z₀ 𝔭 (c 𝔭) m.1 + l.2 = lab hK a z₀ 𝔭 (c 𝔭 + ε) m.2) := by
    rw [hLs, image_image]
    exact image_congr fun g hg =>
      projLines_eq_filter ha hW c ε mh n r₁ r₂ (hu g hg) (hun g hg) (hτ g hg)
  rw [himg]
  have hC : r * Λ ^ 20 ≤ C₁ * r * Λ ^ 20 := by
    have h0 : 0 ≤ r * Λ ^ 20 := zero_le_one.trans hrΛ
    calc r * Λ ^ 20 = 1 * (r * Λ ^ 20) := (one_mul _).symm
      _ ≤ C₁ * (r * Λ ^ 20) := mul_le_mul_of_nonneg_right hC₁ h0
      _ = C₁ * r * Λ ^ 20 := by ring
  calc _ ≤ (#Ls : ℝ) := by exact_mod_cast card_image_le
    _ ≤ r * Λ ^ 20 := hlt'.le
    _ ≤ C₁ * r * Λ ^ 20 := hC

end CountOne


section Statement

variable {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K)
  (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K)

/-- **The map counts of tests 2 and 3 of Section 15.2** on every `W ⊆ P₀` where the test fails:
the second and third parts of `MapTests` (`MapCounts.lean`). Test 2 comes from Section 14 in the
manuscript, test 3 from the theorem of Murphy, Petridis, Pham, Rudnev and Stevens. -/
def MapTests23 (P₀ : Finset K) (Λ : Finset (HeightOneSpectrum (𝓞 K))) (n b : ℕ) (A C₁ : ℝ) :
    Prop :=
  ∀ W ⊆ P₀,
    (∀ (i : ℕ) (J : Finset (HeightOneSpectrum (𝓞 K))), J ⊆ Λ →
      (∀ 𝔭 ∈ J, InIv n A i (resChar 𝔭.asIdeal)) → 2 ≤ #J → #J ≤ b →
      Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J →
      (∀ I ⊂ J, ListConcl hK a W I (listThr n I)) → ¬ ListConcl hK a W J (listThr n J) →
      ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2,
        LineSums hK a P₀ W (graphZ J c) J n (kStar n) (n / ivStart n A i ^ (1 / 2 : ℝ))
          (listThr n J / Real.log (2 * n) ^ (1000 : ℕ)) (C₁ * ivStart n A i ^ (1 / 20 : ℝ))
          (C₁ * ivStart n A i ^ (-1 / 5 : ℝ))) ∧
    (∀ (i : ℕ), ∀ 𝔭 ∈ Λ, InIv n A i (resChar 𝔭.asIdeal) →
      ListConcl hK a W {𝔭} (listThr n {𝔭}) → ¬ DblConcl hK a W 𝔭 (dblThr n 𝔭) →
      MapCount hK a P₀ W (bothZ 𝔭) {𝔭} n (kStar n) (n / ivStart n A i ^ (1 / 2 : ℝ))
        (dblThr n 𝔭 / Real.log (2 * n) ^ (1000 : ℕ))
        (fun r => C₁ * r ^ (4 / 3 : ℝ) * Real.log (2 * n) ^ (16000 : ℕ)))

variable {hK a}

/-- Larger counts in `MapCount`. -/
theorem MapCount.mono {P₀ W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {J : Finset (HeightOneSpectrum (𝓞 K))} {n : ℕ} {K₁ up mh : ℝ} {Nm Nm' : ℝ → ℝ}
    (h : MapCount hK a P₀ W Z J n K₁ up mh Nm) (hN : ∀ r, 1 ≤ r → Nm r ≤ Nm' r) :
    MapCount hK a P₀ W Z J n K₁ up mh Nm' := by
  intro ε r₁ r₂ G h1 h2 hne1 hne2 hG
  exact (h ε r₁ r₂ G h1 h2 hne1 hne2 hG).trans (hN _ (h1.trans (le_max_left _ _)))

end Statement

/-- **The map counts of tests 2 and 3 of Section 15.2** in the unrestricted range, quantified as
`MapCounts` (`MapCounts.lean`), with `MapTests23` in place of `MapTests`: the named hypothesis
left of `MapCounts` once test 1 is proved from the theorem of Stevens and de Zeeuw. It is not
proved in this library. -/
def MapCounts23 : Prop :=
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
      MapTests23 hK a P₀ Λ #P b A C₁

/-- **The map counts of Section 15.2 with test 1 proved**: the theorem of Stevens and de Zeeuw and
the counts of tests 2 and 3 give `MapCounts`, with `C₁` replaced by `max(C₁, 1)` and `n` so large
that `L = log 2n ≥ max(6 max(C, 1), 16/c₀, 4)`. -/
theorem mapCounts_of_sdz (hS : StevensDeZeeuw) (h23 : MapCounts23) : MapCounts := by
  obtain ⟨c₀, hc₀, CS, hSB⟩ := hS
  intro Cd b hb
  obtain ⟨A₀, hA₀⟩ := h23 Cd b hb
  refine ⟨A₀, fun A hA => ?_⟩
  obtain ⟨C₁, n₀, hC₁⟩ := hA₀ A hA
  have hLt : Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1
    (hLt.eventually (eventually_ge_atTop (max (max (6 * max CS 1) (16 / c₀)) 4)))
  refine ⟨max C₁ 1, max (max n₀ n₁) 1, ?_⟩
  intro K _ P hP hK hFD Λ hΛ a z₀ P₀ hP₀P hhalf ha hint hdiff
  have hPn₀ : n₀ ≤ #P := le_trans (le_max_left _ _) (le_of_max_le_left hP)
  have hL := hn₁ #P (le_trans (le_max_right _ _) (le_of_max_le_left hP))
  have hn : 0 < #P := lt_of_lt_of_le one_pos (le_of_max_le_right hP)
  have hLC : 6 * max CS 1 ≤ Real.log (2 * (#P : ℝ)) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLc : 16 / c₀ ≤ Real.log (2 * (#P : ℝ)) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL4 : 4 ≤ Real.log (2 * (#P : ℝ)) := le_trans (le_max_right _ _) hL
  have hL0 : 0 < Real.log (2 * (#P : ℝ)) := by linarith
  have hmap := hC₁ K P hPn₀ hK hFD Λ hΛ a z₀ P₀ hP₀P hhalf ha hint hdiff
  have hp : ∀ 𝔭 ∈ Λ, (0 : ℝ) < resChar 𝔭.asIdeal := fun 𝔭 h𝔭 =>
    lt_trans (Real.rpow_pos_of_pos hL0 _) (hΛ 𝔭 h𝔭)
  have hC : C₁ ≤ max C₁ 1 := le_max_left _ _
  intro W hWP₀
  obtain ⟨h2, h3⟩ := hmap W hWP₀
  refine ⟨?_, ?_, ?_⟩
  · intro 𝔭 h𝔭 _ c
    exact mapCount_test1 hc₀ hSB hn hLC hLc hL4 hWP₀ (card_le_card hP₀P) (ha 𝔭 h𝔭)
      (fun x hx c' => hint x hx 𝔭 h𝔭 c') (hp 𝔭 h𝔭) (hdiff 𝔭 h𝔭) c (le_max_right _ _)
  · intro i J hJΛ hiv hJ2 hJb hinj hsub hfail c
    have hR : 0 ≤ ivStart #P A i := by
      unfold ivStart
      exact Real.rpow_nonneg hL0.le _
    exact (h2 i J hJΛ hiv hJ2 hJb hinj hsub hfail c).mono
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hR _))
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hR _))
  · intro i 𝔭 h𝔭 hiv hlist hfail
    refine (h3 i 𝔭 h𝔭 hiv hlist hfail).mono fun r hr => ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _))
      (pow_nonneg hL0.le _)

/-- **The incidence bound (15.4) with test 1 proved** from the theorem of Stevens and de Zeeuw. -/
theorem testIncidences_of_sdz (hS : StevensDeZeeuw) (h23 : MapCounts23) : TestIncidences :=
  testIncidences_of_mapCounts (mapCounts_of_sdz hS h23)

/-- **Proposition 15.1 as Section 16 uses it** from Propositions 10.1, 13.1, the theorem of
Stevens and de Zeeuw and the counts of tests 2 and 3 of Section 15.2. -/
theorem largeResidueClasses_of_sdz (hN : NormalizedSet) (hS : StevensDeZeeuw)
    (h23 : MapCounts23) : LargeResidueClasses :=
  largeResidueClasses_of_maps hN (mapCounts_of_sdz hS h23)

/-- **Proposition 16.1** from Propositions 10.1, 13.1, the theorem of Stevens and de Zeeuw and the
counts of tests 2 and 3 of Section 15.2. -/
theorem largeCharacteristics_of_sdz (hN : NormalizedSet) (hS : StevensDeZeeuw)
    (h23 : MapCounts23) : LargeCharacteristics :=
  largeCharacteristics_of_maps hN (mapCounts_of_sdz hS h23)

/-- **Proposition 18.1** from Propositions 10.1, 13.1, the theorem of Stevens and de Zeeuw, the
counts of tests 2 and 3 of Section 15.2 and the joint test (12.1). -/
theorem smallDifferenceSets_of_sdz (hN : NormalizedSet) (hS : StevensDeZeeuw)
    (h23 : MapCounts23) (hJT : JointTest) : SmallDifferenceSets :=
  smallDifferenceSets_of_maps hN (mapCounts_of_sdz hS h23) hJT

end ArithmeticRigidity.AssertionB
