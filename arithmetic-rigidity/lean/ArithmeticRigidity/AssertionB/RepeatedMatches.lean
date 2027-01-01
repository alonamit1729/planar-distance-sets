/-
Repeated matches between heavy classes, for the incidence bound (15.4) of Section 15.1 of Price's
manuscript (Hexagon 2612.03581v1).

Section 15.1: "Use `A_g` of §5.2 on these partitions. By (15.3), `∑ k_g² A_g ≪ n³L`. Omit
`A_g > S^{1000}` or `l_g < k_g S^{−1000}` at cost `O(n³LS^{−1000})`. The number of heavy classes
on either side is bounded by `S^{1000}/D₀ ≤ J_*` ... The partial bijection of labels thus bounds
singleton occurrences between heavy classes by `o(k_g S^{−1000})`. Group the heavy classes into
dyadic ranges `[1/r_j, 2/r_j)` of mass. There are `O_b(S)` ranges on each side by the displayed
bounds, so for each remaining `g` some pair of ranges accounts for `≥ k_g S^{−1004}` repeated
point matches. Call their label sets `D, E`, with `|D| ≤ r₁`, `|E| ≤ r₂`, `r = max(r₁, r₂)`. For
the reduced map `ρ` let `m_ρ = |ρD ∩ E|`. Cauchy–Schwarz bounds the square of the repeated count
by `2k_g² A_g m_ρ/√(r₁r₂)`, so `m_ρ ≥ S^{−4000}√(r₁r₂)` ... (15.5)."

Section 5.2: "`A_g = ∑_{l_g(i,j) ≥ 2} l_g(i,j)²/(k_g²√(μ_i ν_j))` ... the sum over motions of
`l_g(i,j)(l_g(i,j) − 1)` counts comparisons of segments internal to the respective cells. It is
`O(n³L(μ_i ν_j)^{3/2})` by Cauchy–Schwarz in length and (2.1) on each cell."

THIS FILE (Claude). For a motion `g` of orientation `ε` and the heavy matches `l_g` on `W` (the
points of `W` in classes of more than `m_h` points whose image is in a class of more than `m_h`
points):
* `heavyCls`, `cellWeight`: the heavy classes, and `A'_g = ∑_{C, T heavy} l(l − 1)/√(|C||T|)`,
  `l` the matches from `C` into `T` (`k_g² A_g/n ≤ 2A'_g` for the manuscript's `A_g`).
  `sum_cellWeight_le`: `∑_g A'_g ≤ C(4 + 6 log 2n)|W|²` by (15.3).
* `repMatches`, `card_heavyMatches_le`: the heavy matches whose class holds at least two heavy
  matches; `l_g` exceeds their number by at most the number of heavy classes (the singletons),
  and `card_heavyCls_mul_le`: that number is at most `|W|/m_h`.
* `massIdx`, `repPart`, `card_repMatches_eq_sum`: the repeated matches split by the mass indices
  `a = ⌊log₂⌊2n/|C|⌋⌋` of their source and target classes, so `r = 2^a` has `n < r|C| ≤ 2n`.
* `sq_card_repPart_le`: **Cauchy–Schwarz**: the square of the repeated matches of one pair of
  ranges is at most `m · 4n A'_g/√(r₁r₂)` with `m = rangeHits`, which gives (15.5).
* `repPart_subset_ointo`: they are matches from the source range into the target range, hence
  incidences with the lines of any projection.
-/
import ArithmeticRigidity.AssertionB.MassRanges

open Finset NumberField IsDedekindDomain

namespace ArithmeticRigidity.AssertionB

section Repeated

variable {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K)
  (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K)

/-- The heavy classes of `W` for `Z`: more than `m_h` points. -/
noncomputable def heavyCls (W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)) (mh : ℝ) :
    Finset (Finset K) :=
  (zclasses hK a W Z).filter fun C => mh < #C

/-- **The quantity `A_g` of Section 5.2** on the heavy classes, in the form
`A'_g = ∑_{C, T} l(l − 1)/√(|C||T|)` over heavy source classes `C` for `Z` and heavy target classes
`T` for `zshift ε Z`, where `l` counts the matches of `g` from `C` into `T`. -/
noncomputable def cellWeight (W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (ε : Fin 2) (mh : ℝ) (g : K × K) : ℝ :=
  ∑ C ∈ heavyCls hK a W Z mh, ∑ T ∈ heavyCls hK a W (zshift ε Z) mh,
    (#((ointo hK C T ε g).offDiag) : ℝ) / √(#C * #T)

/-- The repeated heavy matches: the heavy matches whose class for `Z` holds at least two heavy
matches. -/
noncomputable def repMatches (W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (ε : Fin 2) (mh : ℝ) (g : K × K) : Finset K :=
  (heavyMatches hK a W Z ε mh g).filter fun x =>
    2 ≤ #((heavyMatches hK a W Z ε mh g).filter fun y => y ∈ zcls hK a W Z x)

/-- The mass index of a set of `c` points among `n`: `⌊log₂⌊2n/c⌋⌋`; for `r = 2^a`,
`n < rc ≤ 2n`. -/
def massIdx (n c : ℕ) : ℕ := Nat.log 2 (2 * n / c)

/-- The repeated heavy matches whose class has mass index `ab.1` and whose image's class has mass
index `ab.2`. -/
noncomputable def repPart (W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (ε : Fin 2) (mh : ℝ) (n : ℕ) (g : K × K) (ab : ℕ × ℕ) : Finset K :=
  (repMatches hK a W Z ε mh g).filter fun x => massIdx n #(zcls hK a W Z x) = ab.1 ∧
    massIdx n #(zcls hK a W (zshift ε Z) (g.1 * coordHom hK ε x + g.2)) = ab.2

variable {hK a}

theorem mem_heavyMatches {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {ε : Fin 2} {mh : ℝ} {g : K × K} {x : K} :
    x ∈ heavyMatches hK a W Z ε mh g ↔ (x ∈ W ∧ g.1 * coordHom hK ε x + g.2 ∈ W) ∧
      mh < #(zcls hK a W Z x) ∧ mh < #(zcls hK a W (zshift ε Z) (g.1 * coordHom hK ε x + g.2)) := by
  rw [heavyMatches, mem_filter, mem_omatch]

theorem heavyCls_subset (W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)) (mh : ℝ) :
    heavyCls hK a W Z mh ⊆ zclasses hK a W Z := filter_subset _ _

theorem massRange_subset_heavyCls (W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (mh : ℝ) (n : ℕ) (r : ℝ) : massRange hK a W Z mh n r ⊆ heavyCls hK a W Z mh := fun C hC => by
  rw [mem_massRange] at hC
  exact mem_filter.2 ⟨hC.1, hC.2.1⟩

theorem card_le_of_mem_zclasses {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {C : Finset K} (hC : C ∈ zclasses hK a W Z) : #C ≤ #W := by
  obtain ⟨x, -, rfl⟩ := mem_image.1 hC
  exact card_le_card (zcls_subset W Z x)

/-- **(15.3) summed over the heavy cells**: `∑_g A'_g ≤ C(4 + 6 log 2n)|W|²` for motions with
`|u| = 1` and `|W| ≤ n`. -/
theorem sum_cellWeight_le {C : ℝ} {n : ℕ} (hC : 0 ≤ C) (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C)
    {W : Finset K} (hW : #W ≤ n) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)) (ε : Fin 2)
    (mh : ℝ) (M : Finset (K × K)) (hM : ∀ g ∈ M, ‖(g.1 : ℂ)‖ = 1) :
    ∑ g ∈ M, cellWeight hK a W Z ε mh g ≤ C * (4 + 6 * Real.log (2 * n)) * #W * #W := by
  have hlog : 0 ≤ 4 + 6 * Real.log (2 * n) := by
    have := log_two_mul_nonneg n
    linarith
  set c := C * (4 + 6 * Real.log (2 * n)) with hc
  have hc0 : 0 ≤ c := mul_nonneg hC hlog
  unfold cellWeight
  rw [sum_comm]
  have hcell : ∀ D ∈ heavyCls hK a W Z mh, ∀ E ∈ heavyCls hK a W (zshift ε Z) mh,
      ∑ g ∈ M, (#((ointo hK D E ε g).offDiag) : ℝ) / √(#D * #E) ≤ c * #D * #E := by
    intro D hD E hE
    have hDn : #D ≤ n := (card_le_of_mem_zclasses (heavyCls_subset W Z mh hD)).trans hW
    have hEn : #E ≤ n :=
      (card_le_of_mem_zclasses (heavyCls_subset W (zshift ε Z) mh hE)).trans hW
    have h := sum_offDiag_ointo_le (hK := hK) hC hGK hDn hEn ε M hM
    rw [← sum_div]
    rcases (Real.sqrt_nonneg (#D * #E : ℝ)).lt_or_eq with hpos | hzero
    · rw [div_le_iff₀ hpos]
      calc ∑ g ∈ M, (#((ointo hK D E ε g).offDiag) : ℝ)
          ≤ c * (#D * #E) * √(#D * #E) := h
        _ = c * #D * #E * √(#D * #E) := by ring
    · rw [← hzero, div_zero]
      positivity
  calc ∑ D ∈ heavyCls hK a W Z mh, ∑ g ∈ M, ∑ E ∈ heavyCls hK a W (zshift ε Z) mh,
        (#((ointo hK D E ε g).offDiag) : ℝ) / √(#D * #E)
      = ∑ D ∈ heavyCls hK a W Z mh, ∑ E ∈ heavyCls hK a W (zshift ε Z) mh,
          ∑ g ∈ M, (#((ointo hK D E ε g).offDiag) : ℝ) / √(#D * #E) := by
        refine sum_congr rfl fun D _ => ?_
        rw [sum_comm]
    _ ≤ ∑ D ∈ heavyCls hK a W Z mh, ∑ E ∈ heavyCls hK a W (zshift ε Z) mh, c * #D * #E :=
        sum_le_sum fun D hD => sum_le_sum fun E hE => hcell D hD E hE
    _ = c * (∑ D ∈ heavyCls hK a W Z mh, (#D : ℝ)) *
          ∑ E ∈ heavyCls hK a W (zshift ε Z) mh, (#E : ℝ) := by
        rw [mul_assoc, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun D _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun E _ => ?_
        ring
    _ ≤ c * #W * #W := by
        have h1 : (∑ D ∈ heavyCls hK a W Z mh, (#D : ℝ)) ≤ #W := by
          exact_mod_cast sum_card_le_of_subset_zclasses (heavyCls_subset W Z mh)
        have h2 : (∑ E ∈ heavyCls hK a W (zshift ε Z) mh, (#E : ℝ)) ≤ #W := by
          exact_mod_cast sum_card_le_of_subset_zclasses (heavyCls_subset W (zshift ε Z) mh)
        have h0 : (0 : ℝ) ≤ ∑ D ∈ heavyCls hK a W Z mh, (#D : ℝ) := by positivity
        have h0' : (0 : ℝ) ≤ ∑ E ∈ heavyCls hK a W (zshift ε Z) mh, (#E : ℝ) := by positivity
        calc c * (∑ D ∈ heavyCls hK a W Z mh, (#D : ℝ)) *
              ∑ E ∈ heavyCls hK a W (zshift ε Z) mh, (#E : ℝ)
            ≤ c * #W * ∑ E ∈ heavyCls hK a W (zshift ε Z) mh, (#E : ℝ) := by gcongr
          _ ≤ c * #W * #W := by gcongr

/-- The heavy classes number at most `|W|/m_h`: `#heavy · m_h ≤ |W|`. -/
theorem card_heavyCls_mul_le (W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (mh : ℝ) : (#(heavyCls hK a W Z mh) : ℝ) * mh ≤ #W := by
  have h1 : (∑ C ∈ heavyCls hK a W Z mh, (#C : ℝ)) ≤ #W := by
    exact_mod_cast sum_card_le_of_subset_zclasses (heavyCls_subset W Z mh)
  have h2 : (#(heavyCls hK a W Z mh) : ℝ) * mh ≤ ∑ C ∈ heavyCls hK a W Z mh, (#C : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun C hC => (mem_filter.1 hC).2.le
  linarith

/-- **Singletons**: the heavy matches exceed the repeated ones by at most the number of heavy
classes, since a class with one heavy match contributes one. -/
theorem card_heavyMatches_le {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    (hZ : ∀ q ∈ Z, a q.1 q.2 ≠ 0) (ε : Fin 2) (mh : ℝ) (g : K × K) :
    #(heavyMatches hK a W Z ε mh g) ≤
      #(repMatches hK a W Z ε mh g) + #(heavyCls hK a W Z mh) := by
  classical
  set H := heavyMatches hK a W Z ε mh g with hH
  have hsplit := card_filter_add_card_filter_not (s := H)
    (fun x => 2 ≤ #(H.filter fun y => y ∈ zcls hK a W Z x))
  have hsing : #(H.filter fun x => ¬ 2 ≤ #(H.filter fun y => y ∈ zcls hK a W Z x)) ≤
      #(heavyCls hK a W Z mh) := by
    refine card_le_card_of_injOn (zcls hK a W Z) ?_ ?_
    · intro x hx
      have hxH := (mem_filter.1 hx).1
      have hx' := mem_heavyMatches.1 hxH
      exact mem_filter.2 ⟨zcls_mem_zclasses hx'.1.1, hx'.2.1⟩
    · intro x hx x' hx' h
      have hxf := mem_filter.1 hx
      have hx'f := mem_filter.1 hx'
      have hxW := (mem_heavyMatches.1 hxf.1).1.1
      have hx'W := (mem_heavyMatches.1 hx'f.1).1.1
      have hle : #(H.filter fun y => y ∈ zcls hK a W Z x) ≤ 1 := by
        have := hxf.2
        omega
      have h1 : x ∈ H.filter fun y => y ∈ zcls hK a W Z x :=
        mem_filter.2 ⟨hxf.1, self_mem_zcls hZ hxW⟩
      have h2 : x' ∈ H.filter fun y => y ∈ zcls hK a W Z x := by
        refine mem_filter.2 ⟨hx'f.1, ?_⟩
        have h' : zcls hK a W Z x = zcls hK a W Z x' := h
        rw [h']
        exact self_mem_zcls hZ hx'W
      exact card_le_one.1 hle x h1 x' h2
  change #(H.filter fun x => 2 ≤ #(H.filter fun y => y ∈ zcls hK a W Z x)) +
    #(H.filter fun x => ¬ 2 ≤ #(H.filter fun y => y ∈ zcls hK a W Z x)) = #H at hsplit
  change #H ≤ #(H.filter fun x => 2 ≤ #(H.filter fun y => y ∈ zcls hK a W Z x)) + _
  omega

theorem massIdx_spec {n c : ℕ} (hc : 0 < c) (hcn : c ≤ 2 * n) :
    n < 2 ^ massIdx n c * c ∧ 2 ^ massIdx n c * c ≤ 2 * n := by
  have hm : 2 * n / c ≠ 0 := (Nat.div_pos hcn hc).ne'
  constructor
  · have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (2 * n / c)
    have h2 := (Nat.div_lt_iff_lt_mul hc).1 h
    rw [pow_succ] at h2
    unfold massIdx
    nlinarith
  · exact (Nat.mul_le_mul_right c (Nat.pow_log_le_self 2 hm)).trans (Nat.div_mul_le_self _ _)

theorem massIdx_le (n c : ℕ) : massIdx n c ≤ Nat.log 2 (2 * n) :=
  Nat.log_mono_right (Nat.div_le_self _ _)

/-- A heavy class of at most `2n` points lies in the mass range of its index. -/
theorem mem_massRange_massIdx {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {mh : ℝ} {n : ℕ} {C : Finset K} (hC : C ∈ zclasses hK a W Z) (hmh : mh < #C)
    (hpos : 0 < #C) (hCn : #C ≤ 2 * n) :
    C ∈ massRange hK a W Z mh n ((2 : ℝ) ^ massIdx n #C) := by
  obtain ⟨h1, h2⟩ := massIdx_spec hpos hCn
  refine mem_massRange.2 ⟨hC, hmh, ?_, ?_⟩
  · exact_mod_cast h1
  · exact_mod_cast h2

/-- **The repeated matches split by the pairs of mass ranges**. -/
theorem card_repMatches_eq_sum (W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (ε : Fin 2) (mh : ℝ) (n : ℕ) (g : K × K) :
    #(repMatches hK a W Z ε mh g) = ∑ ab ∈ range (Nat.log 2 (2 * n) + 1) ×ˢ
      range (Nat.log 2 (2 * n) + 1), #(repPart hK a W Z ε mh n g ab) := by
  classical
  have hf : ∀ x ∈ repMatches hK a W Z ε mh g,
      (massIdx n #(zcls hK a W Z x),
        massIdx n #(zcls hK a W (zshift ε Z) (g.1 * coordHom hK ε x + g.2))) ∈
      range (Nat.log 2 (2 * n) + 1) ×ˢ range (Nat.log 2 (2 * n) + 1) := fun x _ =>
    mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (massIdx_le _ _)),
      mem_range.2 (Nat.lt_succ_of_le (massIdx_le _ _))⟩
  rw [card_eq_sum_card_fiberwise hf]
  refine sum_congr rfl fun ab _ => ?_
  unfold repPart
  congr 1

/-- The repeated matches of one pair of ranges are matches from the source range into the target
range, and their classes are classes of the source range with at least two matches into the target
range. -/
theorem repPart_subset_biUnion {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {J : Finset (HeightOneSpectrum (𝓞 K))} (hZJ : ∀ q ∈ Z, q.1 ∈ J)
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) {n : ℕ} (hW : #W ≤ n) {ε : Fin 2} {mh : ℝ} {g : K × K}
    (hu : ‖(g.1 : ℂ)‖ = 1) (hun : ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1) (i j : ℕ) :
    repPart hK a W Z ε mh n g (i, j) ⊆
      ((massRange hK a W Z mh n ((2 : ℝ) ^ i)).filter fun C =>
        2 ≤ #(ointo hK C ((massRange hK a W (zshift ε Z) mh n ((2 : ℝ) ^ j)).biUnion id) ε
          g)).biUnion fun C =>
        ointo hK C ((massRange hK a W (zshift ε Z) mh n ((2 : ℝ) ^ j)).biUnion id) ε g := by
  intro x hx
  have hZ : ∀ q ∈ Z, a q.1 q.2 ≠ 0 := fun q hq => ha _ (hZJ q hq) _
  have hZ' : ∀ q ∈ zshift ε Z, a q.1 q.2 ≠ 0 := fun q hq => ha _ (mem_zshift_place hZJ hq) _
  obtain ⟨hxR, hi, hj⟩ := mem_filter.1 hx
  have hxR' := mem_filter.1 hxR
  have hxH := mem_heavyMatches.1 hxR'.1
  set y := g.1 * coordHom hK ε x + g.2 with hy
  set E := (massRange hK a W (zshift ε Z) mh n ((2 : ℝ) ^ j)).biUnion id with hE
  -- the class of the image lies in the target range
  have hT : zcls hK a W (zshift ε Z) y ∈ massRange hK a W (zshift ε Z) mh n ((2 : ℝ) ^ j) := by
    have hyT := self_mem_zcls (hK := hK) hZ' hxH.1.2
    have hpos : 0 < #(zcls hK a W (zshift ε Z) y) := card_pos.2 ⟨y, hyT⟩
    have hle : #(zcls hK a W (zshift ε Z) y) ≤ 2 * n := by
      have := card_le_card (zcls_subset (hK := hK) (a := a) W (zshift ε Z) y)
      omega
    have h := mem_massRange_massIdx (zcls_mem_zclasses hxH.1.2) hxH.2.2 hpos hle
    simp only at hj
    rwa [hj] at h
  have hC : zcls hK a W Z x ∈ massRange hK a W Z mh n ((2 : ℝ) ^ i) := by
    have hxC := self_mem_zcls (hK := hK) hZ hxH.1.1
    have hpos : 0 < #(zcls hK a W Z x) := card_pos.2 ⟨x, hxC⟩
    have hle : #(zcls hK a W Z x) ≤ 2 * n := by
      have := card_le_card (zcls_subset (hK := hK) (a := a) W Z x)
      omega
    have h := mem_massRange_massIdx (zcls_mem_zclasses hxH.1.1) hxH.2.1 hpos hle
    simp only at hi
    rwa [hi] at h
  -- every heavy match of the class of `x` goes into the class of `y`
  have hinto : ∀ z ∈ heavyMatches hK a W Z ε mh g, z ∈ zcls hK a W Z x →
      z ∈ ointo hK (zcls hK a W Z x) E ε g := by
    intro z hz hzx
    have hzH := mem_heavyMatches.1 hz
    refine mem_ointo.2 ⟨hzx, mem_biUnion.2 ⟨zcls hK a W (zshift ε Z) y, hT, ?_⟩⟩
    have heq := zcls_omotion_eq (W := W) hZJ ha hu hun (mem_zcls.1 hzx).2
    rw [hy, ← heq]
    exact self_mem_zcls hZ' hzH.1.2
  refine mem_biUnion.2 ⟨zcls hK a W Z x, mem_filter.2 ⟨hC, ?_⟩, ?_⟩
  · refine hxR'.2.trans (card_le_card fun z hz => ?_)
    have hz' := mem_filter.1 hz
    exact hinto z hz'.1 hz'.2
  · exact hinto x hxR'.1 (self_mem_zcls hZ hxH.1.1)

/-- The repeated matches of one pair of ranges are matches from the source range into the target
range. -/
theorem repPart_subset_ointo {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {J : Finset (HeightOneSpectrum (𝓞 K))} (hZJ : ∀ q ∈ Z, q.1 ∈ J)
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) {n : ℕ} (hW : #W ≤ n) {ε : Fin 2} {mh : ℝ} {g : K × K}
    (hu : ‖(g.1 : ℂ)‖ = 1) (hun : ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1) (i j : ℕ) :
    repPart hK a W Z ε mh n g (i, j) ⊆
      ointo hK ((massRange hK a W Z mh n ((2 : ℝ) ^ i)).biUnion id)
        ((massRange hK a W (zshift ε Z) mh n ((2 : ℝ) ^ j)).biUnion id) ε g := by
  intro x hx
  obtain ⟨C, hC, hxC⟩ := mem_biUnion.1 (repPart_subset_biUnion hZJ ha hW hu hun i j hx)
  have hx' := mem_ointo.1 hxC
  exact mem_ointo.2 ⟨mem_biUnion.2 ⟨C, (mem_filter.1 hC).1, hx'.1⟩, hx'.2⟩

/-- `l² ≤ 2 l(l − 1)` for a set of at least two elements. -/
theorem sq_card_le_two_mul_offDiag {α : Type*} [DecidableEq α] {s : Finset α} (hs : 2 ≤ #s) :
    (#s : ℝ) ^ 2 ≤ 2 * #s.offDiag := by
  have h : #s.offDiag + #s = #s * #s := by
    rw [offDiag_card]
    have := Nat.le_mul_self #s
    omega
  have h' : (#s.offDiag : ℝ) = #s * #s - #s := by
    have : ((#s.offDiag + #s : ℕ) : ℝ) = ((#s * #s : ℕ) : ℝ) := by rw [h]
    push_cast at this
    linarith
  rw [h']
  have : (2 : ℝ) ≤ #s := by exact_mod_cast hs
  nlinarith

/-- **Cauchy–Schwarz for one pair of mass ranges** (Section 15.1, "Cauchy–Schwarz bounds the square
of the repeated count by `2k_g² A_g m_ρ/√(r₁r₂)`"): the repeated matches of the pair of ranges
`r₁ = 2^i`, `r₂ = 2^j` satisfy `|R|² ≤ m · 4n A'_g/√(r₁r₂)`, `m = rangeHits`. -/
theorem sq_card_repPart_le {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {J : Finset (HeightOneSpectrum (𝓞 K))} (hZJ : ∀ q ∈ Z, q.1 ∈ J)
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) {n : ℕ} (hW : #W ≤ n) {ε : Fin 2} {mh : ℝ} {g : K × K}
    (hu : ‖(g.1 : ℂ)‖ = 1) (hun : ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1) (i j : ℕ) :
    (#(repPart hK a W Z ε mh n g (i, j)) : ℝ) ^ 2 ≤
      rangeHits hK a W Z ε mh n ((2 : ℝ) ^ i) ((2 : ℝ) ^ j) g *
        (4 * n * cellWeight hK a W Z ε mh g / √((2 : ℝ) ^ i * (2 : ℝ) ^ j)) := by
  classical
  have hZ' : ∀ q ∈ zshift ε Z, a q.1 q.2 ≠ 0 := fun q hq => ha _ (mem_zshift_place hZJ hq) _
  set 𝒟 := massRange hK a W Z mh n ((2 : ℝ) ^ i) with h𝒟
  set ℰ := massRange hK a W (zshift ε Z) mh n ((2 : ℝ) ^ j) with hℰ
  set E := ℰ.biUnion id with hE
  set 𝒟' := 𝒟.filter fun C => 2 ≤ #(ointo hK C E ε g) with h𝒟'
  have hsub := repPart_subset_biUnion (hK := hK) (mh := mh) hZJ ha hW hu hun i j
  have h1 : (#(repPart hK a W Z ε mh n g (i, j)) : ℝ) ≤ ∑ C ∈ 𝒟', (#(ointo hK C E ε g) : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.2 ((card_le_card hsub).trans card_biUnion_le)
  have h2 : (∑ C ∈ 𝒟', (#(ointo hK C E ε g) : ℝ)) ^ 2 ≤
      #𝒟' * ∑ C ∈ 𝒟', (#(ointo hK C E ε g) : ℝ) ^ 2 := sq_sum_le_card_mul_sum_sq
  have h3 : ∀ C ∈ 𝒟', (#(ointo hK C E ε g) : ℝ) ^ 2 ≤
      2 * ∑ T ∈ ℰ, (#((ointo hK C T ε g).offDiag) : ℝ) := by
    intro C hC
    have hC' := mem_filter.1 hC
    have hCz : C ∈ zclasses hK a W Z := massRange_subset W Z mh n _ hC'.1
    refine (sq_card_le_two_mul_offDiag hC'.2).trans ?_
    obtain ⟨x₀, hx₀⟩ : (ointo hK C E ε g).Nonempty := card_pos.1 (by omega)
    have hx₀' := mem_ointo.1 hx₀
    obtain ⟨T, hT, hx₀T⟩ := mem_biUnion.1 hx₀'.2
    have hTz : T ∈ zclasses hK a W (zshift ε Z) := massRange_subset W (zshift ε Z) mh n _ hT
    have hTeq := eq_zcls_of_mem_zclasses hTz hx₀T
    have hinto : ointo hK C E ε g ⊆ ointo hK C T ε g := by
      intro y hy
      have hy' := mem_ointo.1 hy
      refine mem_ointo.2 ⟨hy'.1, ?_⟩
      have hCy := eq_zcls_of_mem_zclasses hCz hy'.1
      have hx₀y : x₀ ∈ zcls hK a W Z y := hCy ▸ hx₀'.1
      have heq := zcls_omotion_eq (W := W) hZJ ha hu hun (mem_zcls.1 hx₀y).2
      rw [hTeq, heq]
      exact self_mem_zcls hZ' (biUnion_massRange_subset W (zshift ε Z) mh n _ hy'.2)
    have hle : (#((ointo hK C E ε g).offDiag) : ℝ) ≤ #((ointo hK C T ε g).offDiag) := by
      exact_mod_cast card_le_card (offDiag_mono hinto)
    have hsum : (#((ointo hK C T ε g).offDiag) : ℝ) ≤
        ∑ T' ∈ ℰ, (#((ointo hK C T' ε g).offDiag) : ℝ) :=
      single_le_sum (f := fun T' => (#((ointo hK C T' ε g).offDiag) : ℝ))
        (fun _ _ => Nat.cast_nonneg _) hT
    linarith
  have hr : 0 < √((2 : ℝ) ^ i * (2 : ℝ) ^ j) := Real.sqrt_pos.2 (by positivity)
  have h5 : ∑ C ∈ 𝒟, ∑ T ∈ ℰ, (#((ointo hK C T ε g).offDiag) : ℝ) ≤
      2 * n / √((2 : ℝ) ^ i * (2 : ℝ) ^ j) * cellWeight hK a W Z ε mh g := by
    have hcell : ∀ C ∈ 𝒟, ∀ T ∈ ℰ, (#((ointo hK C T ε g).offDiag) : ℝ) ≤
        2 * n / √((2 : ℝ) ^ i * (2 : ℝ) ^ j) *
          ((#((ointo hK C T ε g).offDiag) : ℝ) / √(#C * #T)) := by
      intro C hC T hT
      have hC' := mem_massRange.1 hC
      have hT' := mem_massRange.1 hT
      have hCpos : (0 : ℝ) < #C := by
        by_contra h0
        have h0' : (#C : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg _)
        have := hC'.2.2.1
        rw [h0', mul_zero] at this
        exact absurd this (not_lt.2 (Nat.cast_nonneg n))
      have hTpos : (0 : ℝ) < #T := by
        by_contra h0
        have h0' : (#T : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg _)
        have := hT'.2.2.1
        rw [h0', mul_zero] at this
        exact absurd this (not_lt.2 (Nat.cast_nonneg n))
      have hCT : 0 < √((#C : ℝ) * #T) := Real.sqrt_pos.2 (mul_pos hCpos hTpos)
      have hprod : √((#C : ℝ) * #T) * √((2 : ℝ) ^ i * (2 : ℝ) ^ j) ≤ 2 * n := by
        rw [← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have e1 := hC'.2.2.2
        have e2 := hT'.2.2.2
        have h2i : (0 : ℝ) ≤ (2 : ℝ) ^ i * #C := by positivity
        have h2j : (0 : ℝ) ≤ (2 : ℝ) ^ j * #T := by positivity
        calc (#C : ℝ) * #T * ((2 : ℝ) ^ i * (2 : ℝ) ^ j) =
              ((2 : ℝ) ^ i * #C) * ((2 : ℝ) ^ j * #T) := by ring
          _ ≤ (2 * n) * (2 * n) := mul_le_mul e1 e2 h2j (by positivity)
          _ = (2 * n) ^ 2 := by ring
      have hx : (0 : ℝ) ≤ #((ointo hK C T ε g).offDiag) := Nat.cast_nonneg _
      rw [div_mul_div_comm, le_div_iff₀ (mul_pos hr hCT)]
      calc (#((ointo hK C T ε g).offDiag) : ℝ) * (√((2 : ℝ) ^ i * (2 : ℝ) ^ j) * √(#C * #T))
          = (#((ointo hK C T ε g).offDiag) : ℝ) *
              (√((#C : ℝ) * #T) * √((2 : ℝ) ^ i * (2 : ℝ) ^ j)) := by ring
        _ ≤ (#((ointo hK C T ε g).offDiag) : ℝ) * (2 * n) := mul_le_mul_of_nonneg_left hprod hx
        _ = 2 * n * #((ointo hK C T ε g).offDiag) := by ring
    calc ∑ C ∈ 𝒟, ∑ T ∈ ℰ, (#((ointo hK C T ε g).offDiag) : ℝ)
        ≤ ∑ C ∈ 𝒟, ∑ T ∈ ℰ, 2 * n / √((2 : ℝ) ^ i * (2 : ℝ) ^ j) *
            ((#((ointo hK C T ε g).offDiag) : ℝ) / √(#C * #T)) :=
          sum_le_sum fun C hC => sum_le_sum fun T hT => hcell C hC T hT
      _ = 2 * n / √((2 : ℝ) ^ i * (2 : ℝ) ^ j) * ∑ C ∈ 𝒟, ∑ T ∈ ℰ,
            (#((ointo hK C T ε g).offDiag) : ℝ) / √(#C * #T) := by
          rw [mul_sum]
          refine sum_congr rfl fun C _ => ?_
          rw [mul_sum]
      _ ≤ 2 * n / √((2 : ℝ) ^ i * (2 : ℝ) ^ j) * cellWeight hK a W Z ε mh g := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          unfold cellWeight
          refine (sum_le_sum fun C _ => sum_le_sum_of_subset_of_nonneg
            (massRange_subset_heavyCls W (zshift ε Z) mh n _) fun T _ _ => by positivity).trans ?_
          exact sum_le_sum_of_subset_of_nonneg (massRange_subset_heavyCls W Z mh n _)
            fun C _ _ => sum_nonneg fun T _ => by positivity
  have h35 : ∑ C ∈ 𝒟', (#(ointo hK C E ε g) : ℝ) ^ 2 ≤
      2 * (2 * n / √((2 : ℝ) ^ i * (2 : ℝ) ^ j) * cellWeight hK a W Z ε mh g) := by
    calc ∑ C ∈ 𝒟', (#(ointo hK C E ε g) : ℝ) ^ 2
        ≤ ∑ C ∈ 𝒟', 2 * ∑ T ∈ ℰ, (#((ointo hK C T ε g).offDiag) : ℝ) := sum_le_sum h3
      _ = 2 * ∑ C ∈ 𝒟', ∑ T ∈ ℰ, (#((ointo hK C T ε g).offDiag) : ℝ) := by rw [mul_sum]
      _ ≤ 2 * ∑ C ∈ 𝒟, ∑ T ∈ ℰ, (#((ointo hK C T ε g).offDiag) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun C _ _ => sum_nonneg fun T _ => by positivity
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by norm_num)
  have hR0 : (0 : ℝ) ≤ #(repPart hK a W Z ε mh n g (i, j)) := Nat.cast_nonneg _
  have hm : (rangeHits hK a W Z ε mh n ((2 : ℝ) ^ i) ((2 : ℝ) ^ j) g : ℝ) = #𝒟' := rfl
  rw [hm]
  calc (#(repPart hK a W Z ε mh n g (i, j)) : ℝ) ^ 2
      ≤ (∑ C ∈ 𝒟', (#(ointo hK C E ε g) : ℝ)) ^ 2 := pow_le_pow_left₀ hR0 h1 2
    _ ≤ #𝒟' * ∑ C ∈ 𝒟', (#(ointo hK C E ε g) : ℝ) ^ 2 := h2
    _ ≤ #𝒟' * (2 * (2 * n / √((2 : ℝ) ^ i * (2 : ℝ) ^ j) * cellWeight hK a W Z ε mh g)) :=
        mul_le_mul_of_nonneg_left h35 (Nat.cast_nonneg _)
    _ = #𝒟' * (4 * n * cellWeight hK a W Z ε mh g / √((2 : ℝ) ^ i * (2 : ℝ) ^ j)) := by ring

end Repeated

end ArithmeticRigidity.AssertionB
