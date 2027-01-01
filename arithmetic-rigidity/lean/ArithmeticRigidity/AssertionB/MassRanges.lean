/-
Mass ranges and point-pair lines for the incidence bound (15.4) of Section 15.1 of Price's
manuscript (Hexagon 2612.03581v1).

Section 15.1: "Group the heavy classes into dyadic ranges `[1/r_j, 2/r_j)` of mass. ... Call their
label sets `D, E`, with `|D| ≤ r₁`, `|E| ≤ r₂`, `r = max(r₁, r₂)`. For the reduced map `ρ` let
`m_ρ = |ρD ∩ E|`. ... For fixed mass ranges and dyadic `k ≤ k_g < 2k` assign each motion to its
reduced map or a projection thereof specified below. For each assigned map use the real point-pair
lines from those ranges with labels compatible in the specified projection. Write `M_ρ` for their
number, indexing now by assigned maps. In the full projection `M_ρ ≤ 4n²/r` by the partial
bijection and the two mass ranges."

THIS FILE (Claude). Mass is counted in points, in units of `n`:
* `massRange hK a W Z mh n r`: the classes of `W` for the partition `Z` with more than `m_h`
  points and `n < r|C| ≤ 2n` (mass in `(1/r, 2/r]`; the manuscript's `[1/r, 2/r)`).
* `rangeHits`: the count `m_ρ` of (15.5) in the form used here, the classes of the source range
  from which the motion has at least two matches into the classes of the target range (at most
  the manuscript's `|ρD ∩ E|`, which counts the labels that the reduced map sends into `E`).
* `projLines hK a W Z ε mh n r₁ r₂ Y g`: the point-pair lines of the motion `g` for the
  projection to the target coordinates `Y ⊆ zshift ε Z`: the pairs `(x, y)` of a point of the
  source range and a point of the target range with `y` in the residue of `g(x)` at every
  coordinate of `Y`. Residues are compared by valuations, so no residue field is needed: two
  motions with the same reduced map (or the same projection of it) have the same lines.
* `mem_projLines_of_mem_ointo`: every match of `g` from the source range into the target range is
  one of its lines, in every projection.
* `card_projLines_full_le`: in the full projection `max(r₁, r₂)|Λ| ≤ 2n|W|`, so
  `M_ρ ≤ 2n²/r` (the manuscript's `4n²/r`): the lines through a point `x` end in one class of the
  target range, and, the motion being a unit at the places of the test, the lines ending at a
  point `y` start in one class of the source range.
* `zcls_omotion_eq`: the partial bijection of classes, all matches from one class go into one
  class.
-/
import ArithmeticRigidity.AssertionB.TestPhases
import ArithmeticRigidity.AssertionB.PointLineBound

open Finset NumberField IsDedekindDomain

namespace ArithmeticRigidity.AssertionB

section Ranges

variable {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K)
  (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K)

/-- The heavy classes of `W` for `Z` in the mass range of `r`: more than `m_h` points and
`n < r|C| ≤ 2n`. -/
noncomputable def massRange (W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (mh : ℝ) (n : ℕ) (r : ℝ) : Finset (Finset K) :=
  (zclasses hK a W Z).filter fun C => mh < #C ∧ (n : ℝ) < r * #C ∧ r * #C ≤ 2 * n

/-- The count `m_ρ` of (15.5) used here: the classes of the source range of `r₁` from which the
motion `g` of orientation `ε` has at least two matches into the classes of the target range of
`r₂`. -/
noncomputable def rangeHits (W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (ε : Fin 2) (mh : ℝ) (n : ℕ) (r₁ r₂ : ℝ) (g : K × K) : ℕ :=
  #((massRange hK a W Z mh n r₁).filter fun C =>
    2 ≤ #(ointo hK C ((massRange hK a W (zshift ε Z) mh n r₂).biUnion id) ε g))

/-- The point-pair lines of the motion `g` of orientation `ε` for the projection to the target
coordinates `Y`: the pairs `(x, y)` of a point of the source range of `r₁` and a point of the
target range of `r₂` with `y` in the first residue of `g(x)` at every coordinate of `Y`. -/
noncomputable def projLines (W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (ε : Fin 2) (mh : ℝ) (n : ℕ) (r₁ r₂ : ℝ) (Y : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (g : K × K) : Finset (K × K) :=
  (((massRange hK a W Z mh n r₁).biUnion id) ×ˢ
      ((massRange hK a W (zshift ε Z) mh n r₂).biUnion id)).filter
    fun m => ∀ q ∈ Y, SameRes hK a q.1 q.2 (g.1 * coordHom hK ε m.1 + g.2) m.2

variable {hK a}

theorem mem_massRange {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)} {mh : ℝ}
    {n : ℕ} {r : ℝ} {C : Finset K} :
    C ∈ massRange hK a W Z mh n r ↔
      C ∈ zclasses hK a W Z ∧ mh < #C ∧ (n : ℝ) < r * #C ∧ r * #C ≤ 2 * n := mem_filter

theorem massRange_subset (W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (mh : ℝ) (n : ℕ) (r : ℝ) : massRange hK a W Z mh n r ⊆ zclasses hK a W Z :=
  filter_subset _ _

/-- The points of a mass range lie in `W`. -/
theorem biUnion_massRange_subset (W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (mh : ℝ) (n : ℕ) (r : ℝ) : (massRange hK a W Z mh n r).biUnion id ⊆ W := by
  refine biUnion_subset.2 fun C hC => ?_
  obtain ⟨x, -, rfl⟩ := mem_image.1 (massRange_subset W Z mh n r hC)
  exact zcls_subset W Z x

/-- A class is the class of each of its points. -/
theorem eq_zcls_of_mem_zclasses {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {C : Finset K} (hC : C ∈ zclasses hK a W Z) {y : K} (hy : y ∈ C) : C = zcls hK a W Z y := by
  obtain ⟨x, -, rfl⟩ := mem_image.1 hC
  exact (zcls_eq_of_mem hy).symm

theorem mem_projLines {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)} {ε : Fin 2}
    {mh : ℝ} {n : ℕ} {r₁ r₂ : ℝ} {Y : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)} {g : K × K}
    {m : K × K} :
    m ∈ projLines hK a W Z ε mh n r₁ r₂ Y g ↔
      m.1 ∈ (massRange hK a W Z mh n r₁).biUnion id ∧
      m.2 ∈ (massRange hK a W (zshift ε Z) mh n r₂).biUnion id ∧
      ∀ q ∈ Y, SameRes hK a q.1 q.2 (g.1 * coordHom hK ε m.1 + g.2) m.2 := by
  rw [projLines, mem_filter, mem_product, and_assoc]

/-- The lines lie in `W × W`. -/
theorem projLines_subset (W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (ε : Fin 2) (mh : ℝ) (n : ℕ) (r₁ r₂ : ℝ) (Y : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (g : K × K) : projLines hK a W Z ε mh n r₁ r₂ Y g ⊆ W ×ˢ W := fun m hm => by
  rw [mem_projLines] at hm
  exact mem_product.2 ⟨biUnion_massRange_subset W Z mh n r₁ hm.1,
    biUnion_massRange_subset W (zshift ε Z) mh n r₂ hm.2.1⟩

/-- **Every match is a line, in every projection**: a match `x ↦ g(x)` from the source range into
the target range gives the line `(x, g(x))`. -/
theorem mem_projLines_of_mem_ointo {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {ε : Fin 2} {mh : ℝ} {n : ℕ} {r₁ r₂ : ℝ} {Y : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    (hY : ∀ q ∈ Y, a q.1 q.2 ≠ 0) {g : K × K} {x : K}
    (hx : x ∈ ointo hK ((massRange hK a W Z mh n r₁).biUnion id)
      ((massRange hK a W (zshift ε Z) mh n r₂).biUnion id) ε g) :
    (x, g.1 * coordHom hK ε x + g.2) ∈ projLines hK a W Z ε mh n r₁ r₂ Y g := by
  rw [mem_ointo] at hx
  rw [mem_projLines]
  exact ⟨hx.1, hx.2, fun q hq => sameRes_self (hY q hq) _⟩

omit [NumberField K] in
/-- The pairs of `zshift ε Z` are at the places of `Z`. -/
theorem mem_zshift_place {ε : Fin 2} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {J : Finset (HeightOneSpectrum (𝓞 K))} (hZJ : ∀ q ∈ Z, q.1 ∈ J)
    {q : HeightOneSpectrum (𝓞 K) × Fin 2} (hq : q ∈ zshift ε Z) : q.1 ∈ J :=
  hZJ (q.1, q.2 + ε) (mem_zshift.1 hq)

/-- Two points with the same first residues at `Z` have the same class. -/
theorem zcls_eq_of_sameRes {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)} {x y : K}
    (h : ∀ q ∈ Z, SameRes hK a q.1 q.2 x y) : zcls hK a W Z y = zcls hK a W Z x := by
  ext w
  simp only [mem_zcls]
  constructor
  · rintro ⟨hw, h'⟩
    exact ⟨hw, fun q hq => sameRes_trans (h q hq) (h' q hq)⟩
  · rintro ⟨hw, h'⟩
    exact ⟨hw, fun q hq => sameRes_trans (sameRes_symm (h q hq)) (h' q hq)⟩

/-- **The partial bijection of classes**: for a motion of orientation `ε` with `|u| = 1` that is a
unit at the places of `Z`, two points with the same residues at `Z` have images with the same
residues at the target partition `zshift ε Z`, and conversely. -/
theorem sameRes_omotion_zshift_iff {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {J : Finset (HeightOneSpectrum (𝓞 K))} (hZJ : ∀ q ∈ Z, q.1 ∈ J)
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) {ε : Fin 2} {g : K × K} (hu : ‖(g.1 : ℂ)‖ = 1)
    (hun : ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1) (x y : K) :
    (∀ q ∈ zshift ε Z, SameRes hK a q.1 q.2 (g.1 * coordHom hK ε x + g.2)
      (g.1 * coordHom hK ε y + g.2)) ↔ ∀ q ∈ Z, SameRes hK a q.1 q.2 x y := by
  have hZ' : ∀ q ∈ zshift ε Z, ∀ c, a q.1 c ≠ 0 := fun q hq c =>
    ha _ (mem_zshift_place hZJ hq) c
  have hun' : ∀ q ∈ zshift ε Z, OUnit a q.1 ε g.1 := fun q hq =>
    hun _ (mem_zshift_place hZJ hq)
  have h := forall_sameRes_omotion_iff (hK := hK) (Z := zshift ε Z) (t := g.2) hZ' hu hun' x y
  rw [zshift_zshift] at h
  exact h

/-- All matches from one class go into one class: the images of two points with the same residues
at `Z` have the same class for `zshift ε Z`. -/
theorem zcls_omotion_eq {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {J : Finset (HeightOneSpectrum (𝓞 K))} (hZJ : ∀ q ∈ Z, q.1 ∈ J)
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) {ε : Fin 2} {g : K × K} (hu : ‖(g.1 : ℂ)‖ = 1)
    (hun : ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1) {x y : K} (hxy : ∀ q ∈ Z, SameRes hK a q.1 q.2 x y) :
    zcls hK a W (zshift ε Z) (g.1 * coordHom hK ε y + g.2) =
      zcls hK a W (zshift ε Z) (g.1 * coordHom hK ε x + g.2) :=
  zcls_eq_of_sameRes ((sameRes_omotion_zshift_iff hZJ ha hu hun x y).2 hxy)

/-- A set mapped into `t` with fibers of at most `B` elements has at most `|t| B` elements. -/
theorem card_le_mul_of_fibers {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → β} (hf : ∀ x ∈ s, f x ∈ t) {B : ℝ}
    (hB : ∀ y ∈ t, (#(s.filter fun x => f x = y) : ℝ) ≤ B) : (#s : ℝ) ≤ #t * B := by
  rw [card_eq_sum_card_fiberwise hf, Nat.cast_sum]
  calc ∑ y ∈ t, (#(s.filter fun x => f x = y) : ℝ) ≤ ∑ y ∈ t, B := sum_le_sum hB
    _ = #t * B := by rw [sum_const, nsmul_eq_mul]

/-- **The lines through one point end in one class**: `r₂|Λ| ≤ 2n|⋃ D|` for the lines of the full
projection. -/
theorem card_projLines_full_le_left {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {ε : Fin 2} {mh : ℝ} {n : ℕ} {r₁ r₂ : ℝ} (hr₂ : 0 ≤ r₂) (g : K × K) :
    r₂ * #(projLines hK a W Z ε mh n r₁ r₂ (zshift ε Z) g) ≤
      2 * n * #((massRange hK a W Z mh n r₁).biUnion id) := by
  classical
  set Λ := projLines hK a W Z ε mh n r₁ r₂ (zshift ε Z) g with hΛ
  have hmap : ∀ m ∈ Λ, m.1 ∈ (massRange hK a W Z mh n r₁).biUnion id := fun m hm =>
    (mem_projLines.1 hm).1
  have hfib : ∀ x ∈ (massRange hK a W Z mh n r₁).biUnion id,
      (#(Λ.filter fun m => m.1 = x) : ℝ) ≤ 2 * n / r₂ := by
    intro x _
    rcases (Λ.filter fun m => m.1 = x).eq_empty_or_nonempty with h0 | ⟨m₀, hm₀⟩
    · rw [h0, card_empty, Nat.cast_zero]
      positivity
    have hm₀' := mem_filter.1 hm₀
    have hm₀L := mem_projLines.1 hm₀'.1
    obtain ⟨T, hT, hy₀T⟩ := mem_biUnion.1 hm₀L.2.1
    have hTr := mem_massRange.1 hT
    have hTeq := eq_zcls_of_mem_zclasses hTr.1 hy₀T
    have hsub : ∀ m ∈ Λ.filter (fun m => m.1 = x), m.2 ∈ T := by
      intro m hm
      have hm' := mem_filter.1 hm
      have hmL := mem_projLines.1 hm'.1
      rw [hTeq, mem_zcls]
      refine ⟨biUnion_massRange_subset W (zshift ε Z) mh n r₂ hmL.2.1, fun q hq => ?_⟩
      have h1 := hm₀L.2.2 q hq
      have h2 := hmL.2.2 q hq
      rw [hm₀'.2] at h1
      rw [hm'.2] at h2
      exact sameRes_trans (sameRes_symm h1) h2
    have hinj : Set.InjOn (fun m : K × K => m.2) ↑(Λ.filter fun m => m.1 = x) := by
      intro m hm m' hm' h
      have e1 := (mem_filter.1 hm).2
      have e2 := (mem_filter.1 hm').2
      exact Prod.ext (e1.trans e2.symm) h
    have hcard : #(Λ.filter fun m => m.1 = x) ≤ #T :=
      card_le_card_of_injOn (fun m => m.2) (fun m hm => hsub m hm) hinj
    rcases hr₂.lt_or_eq with hr₂p | hr₂0
    · rw [le_div_iff₀ hr₂p]
      have : (#(Λ.filter fun m => m.1 = x) : ℝ) ≤ #T := by exact_mod_cast hcard
      nlinarith [hTr.2.2.2]
    · exfalso
      have := hTr.2.2.1
      rw [← hr₂0, zero_mul] at this
      exact absurd this (not_lt.2 (Nat.cast_nonneg n))
  have h := card_le_mul_of_fibers hmap hfib
  rcases hr₂.lt_or_eq with hr₂p | hr₂0
  · calc r₂ * #Λ ≤ r₂ * (#((massRange hK a W Z mh n r₁).biUnion id) * (2 * n / r₂)) :=
          mul_le_mul_of_nonneg_left h hr₂
      _ = 2 * n * #((massRange hK a W Z mh n r₁).biUnion id) := by
          field_simp
  · rw [← hr₂0, zero_mul]
    positivity

/-- **The lines ending at one point start in one class** (the motion being a unit at the places of
the test): `r₁|Λ| ≤ 2n|⋃ E|` for the lines of the full projection. -/
theorem card_projLines_full_le_right {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {J : Finset (HeightOneSpectrum (𝓞 K))} (hZJ : ∀ q ∈ Z, q.1 ∈ J)
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) {ε : Fin 2} {mh : ℝ} {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    {g : K × K} (hu : ‖(g.1 : ℂ)‖ = 1) (hun : ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1) :
    r₁ * #(projLines hK a W Z ε mh n r₁ r₂ (zshift ε Z) g) ≤
      2 * n * #((massRange hK a W (zshift ε Z) mh n r₂).biUnion id) := by
  classical
  set Λ := projLines hK a W Z ε mh n r₁ r₂ (zshift ε Z) g with hΛ
  have hmap : ∀ m ∈ Λ, m.2 ∈ (massRange hK a W (zshift ε Z) mh n r₂).biUnion id := fun m hm =>
    (mem_projLines.1 hm).2.1
  have hfib : ∀ y ∈ (massRange hK a W (zshift ε Z) mh n r₂).biUnion id,
      (#(Λ.filter fun m => m.2 = y) : ℝ) ≤ 2 * n / r₁ := by
    intro y _
    rcases (Λ.filter fun m => m.2 = y).eq_empty_or_nonempty with h0 | ⟨m₀, hm₀⟩
    · rw [h0, card_empty, Nat.cast_zero]
      positivity
    have hm₀' := mem_filter.1 hm₀
    have hm₀L := mem_projLines.1 hm₀'.1
    obtain ⟨C, hC, hx₀C⟩ := mem_biUnion.1 hm₀L.1
    have hCr := mem_massRange.1 hC
    have hCeq := eq_zcls_of_mem_zclasses hCr.1 hx₀C
    have hsub : ∀ m ∈ Λ.filter (fun m => m.2 = y), m.1 ∈ C := by
      intro m hm
      have hm' := mem_filter.1 hm
      have hmL := mem_projLines.1 hm'.1
      rw [hCeq, mem_zcls]
      refine ⟨biUnion_massRange_subset W Z mh n r₁ hmL.1, ?_⟩
      refine (sameRes_omotion_zshift_iff hZJ ha hu hun m₀.1 m.1).1 fun q hq => ?_
      have h1 := hm₀L.2.2 q hq
      have h2 := hmL.2.2 q hq
      rw [hm₀'.2] at h1
      rw [hm'.2] at h2
      exact sameRes_trans h1 (sameRes_symm h2)
    have hinj : Set.InjOn (fun m : K × K => m.1) ↑(Λ.filter fun m => m.2 = y) := by
      intro m hm m' hm' h
      have e1 := (mem_filter.1 hm).2
      have e2 := (mem_filter.1 hm').2
      exact Prod.ext h (e1.trans e2.symm)
    have hcard : #(Λ.filter fun m => m.2 = y) ≤ #C :=
      card_le_card_of_injOn (fun m => m.1) (fun m hm => hsub m hm) hinj
    rcases hr₁.lt_or_eq with hr₁p | hr₁0
    · rw [le_div_iff₀ hr₁p]
      have : (#(Λ.filter fun m => m.2 = y) : ℝ) ≤ #C := by exact_mod_cast hcard
      nlinarith [hCr.2.2.2]
    · exfalso
      have := hCr.2.2.1
      rw [← hr₁0, zero_mul] at this
      exact absurd this (not_lt.2 (Nat.cast_nonneg n))
  have h := card_le_mul_of_fibers hmap hfib
  rcases hr₁.lt_or_eq with hr₁p | hr₁0
  · calc r₁ * #Λ ≤ r₁ * (#((massRange hK a W (zshift ε Z) mh n r₂).biUnion id) * (2 * n / r₁)) :=
          mul_le_mul_of_nonneg_left h hr₁
      _ = 2 * n * #((massRange hK a W (zshift ε Z) mh n r₂).biUnion id) := by
          field_simp
  · rw [← hr₁0, zero_mul]
    positivity

/-- **`M_ρ ≤ 2n²/r` in the full projection**: `max(r₁, r₂)|Λ| ≤ 2n|W|`. -/
theorem card_projLines_full_le {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {J : Finset (HeightOneSpectrum (𝓞 K))} (hZJ : ∀ q ∈ Z, q.1 ∈ J)
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) {ε : Fin 2} {mh : ℝ} {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) {g : K × K} (hu : ‖(g.1 : ℂ)‖ = 1) (hun : ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1) :
    max r₁ r₂ * #(projLines hK a W Z ε mh n r₁ r₂ (zshift ε Z) g) ≤ 2 * n * #W := by
  have hD : (#((massRange hK a W Z mh n r₁).biUnion id) : ℝ) ≤ #W := by
    exact_mod_cast card_le_card (biUnion_massRange_subset W Z mh n r₁)
  have hE : (#((massRange hK a W (zshift ε Z) mh n r₂).biUnion id) : ℝ) ≤ #W := by
    exact_mod_cast card_le_card (biUnion_massRange_subset W (zshift ε Z) mh n r₂)
  have h1 := card_projLines_full_le_left (hK := hK) (a := a) (W := W) (Z := Z) (ε := ε) (mh := mh)
    (n := n) (r₁ := r₁) hr₂ g
  have h2 := card_projLines_full_le_right (hK := hK) (W := W) (mh := mh) (n := n) (r₂ := r₂) hZJ ha
    hr₁ hu hun
  have hn : (0 : ℝ) ≤ 2 * n := by positivity
  rcases le_total r₁ r₂ with h | h
  · rw [max_eq_right h]
    exact h1.trans (mul_le_mul_of_nonneg_left hD hn)
  · rw [max_eq_left h]
    exact h2.trans (mul_le_mul_of_nonneg_left hE hn)

end Ranges

end ArithmeticRigidity.AssertionB
