/-
The count of test 2 of Section 15.2 of Price's manuscript (Hexagon 2612.03581v1), from Lemma 14.1
(`AffineCorrelations.lean`; proved from Tao's theorem in `AffineCorrProof.lean`).

Section 15.2, test 2: "We select projections giving `U1 ≤ R^{0.05}`, `U2 ≤ R^{−0.2}` for
sufficiently large `A` and then sufficiently large `S`. ... For each reduced map choose an
inclusion-minimal `I` with
  `M_I(ρ) ≥ rS^{−8000} q_{I^c} (10^{−2m})^{m−|I|}.`
This holds for the whole list by (15.5). It fails for the empty list since `M_∅ ≤ r²` and
`r ≤ 2qS^{1000−C}`. For any proper `J ⊊ I`,
  `M_J(ρ) < 10^{−2m} q_{I∖J} M_I(ρ).`
If `I = [m]`, Section 14 applies to `a, a′` with its parameter `P = R`. ... Thus at most
`rR^{o(1)}` full maps are assigned, with contributions `≤ R^{o(1)}` to `U1` and
`≤ R^{−1/2+o(1)}` to `U2`. If `I` is proper then ... Use Section 14 on `I` with arrays
`a_I/q_{I^c}`, `a′_I/q_{I^c}` and size parameter `r′ = r/q_{I^c} = q_IR^{o(1)}`. ... There are
`≤ q_IR^{o(1)}` assigned maps on `I`. Use the lines compatible in that projection. Each projected
map uses at most `n²S^C/q_I` lines by (15.1) on `I`. This gives the same upper bounds for the
contributions to `U1`, `U2`. Summing over at most `2^b` projections proves the claim."

THIS FILE (Claude), in the unrestricted range `S = L = log 2n`, `C = 10⁷`, `T = L^C`, with the
arrays of `LabelArrays.lean`, `ℓ = 100^{−|J|}` for `10^{−2m}` and
`θ(I) = rL^{−8000}∏_{𝔭∈J∖I} ℓp_𝔭` for the threshold of the minimal list:
* `card_rmaps_lt`: **Lemma 14.1 on one projection** `I`: reduced maps on `I` with
  `M_I ≥ ηrq_{J∖I}` and `M_{J''} ≤ 10^{−2|I|}q_{I∖J''}M_I` for `J'' ⊊ I` number fewer than
  `(r/q_{J∖I})R^δ`; `card_image_projLines_le`: there are at most as many line sets of the
  projection.
* `theta_le`, `le_theta`: `θ(J'') ≤ ℓq_{I∖J''}θ(I)` for `J'' ⊊ I`, and
  `θ(I) ≥ rL^{−8000}ℓ^{|J|}q_{J∖I}`.
* `sums_proj_le`: **the line sums of one projection** `I ≠ ∅`: at most `2L^{1000}R^δn²` and
  `2L^{1000}R^δn²·2n√T/√R`.
* `sums_le_of_parts`: the sum over the at most `2^{|J|}` minimal lists.
* `lineSums_test2`: **the line sums of test 2** (`LineSums`, `IncidenceBound.lean`) when test 2
  fails on `J` and holds on its proper sublists, with the numbers as hypotheses. Each motion gets
  an inclusion-minimal list `I` with `M_I ≥ θ(I)`: `J` qualifies by (15.5) (`M_J ≥ L^{−8000}r`),
  `∅` does not (`M_∅ ≤ r² < θ(∅)` since `rT ≤ 2L^{1000}q_J`), and the projection of the motion is
  the one of `I`.
* `test2_numbers`, `mapCounts2_of_affine`: **the count of test 2**, `MapCounts2`
  (`TestThreeCount.lean`), from `AffineCorrelations`, with `δ = 1/100`, `A ≥ max(6·10⁷, 10⁷/κ)`,
  `C₁ = 4·2^b` and `log 2n ≥ max(4, 100^{b²}, P₀)`.
* `mapCounts23_of_affine`, `mapCounts_of_affine`, `testIncidences_of_affine`,
  `largeResidueClasses_of_affine`, `largeCharacteristics_of_affine`,
  `smallDifferenceSets_of_affine`: the map counts of Section 15.2, (15.4), and Propositions 15.1,
  16.1 and **18.1** from Propositions 10.1, 13.1, the theorems of Stevens and de Zeeuw and of
  Murphy, Petridis, Pham, Rudnev and Stevens, Lemma 14.1 and (12.1).
-/
import ArithmeticRigidity.AssertionB.LabelArrays
import ArithmeticRigidity.AssertionB.TestThreeCount

open Finset NumberField IsDedekindDomain Filter

namespace ArithmeticRigidity.AssertionB

section Count

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

open scoped Classical in
/-- **Lemma 14.1 applied to one projection** (Section 15.2): the reduced maps at the places of
`I ⊆ J` of motions whose counts satisfy `M_I ≥ ηrq_{J∖I}` and (14.2) number fewer than
`r'R^δ`, `r' = r/q_{J∖I}`, for the arrays of the two mass ranges divided by `q_{J∖I}`. -/
theorem card_rmaps_lt {W : Finset K} {J I : Finset (HeightOneSpectrum (𝓞 K))} (hIJ : I ⊆ J)
    {δ κ Pst : ℝ} (hAC : AffCorrAt #I δ κ Pst) {R : ℝ} (hRP : Pst ≤ R)
    (hJp : ∀ 𝔭 ∈ J, R ≤ resChar 𝔭.asIdeal ∧ (resChar 𝔭.asIdeal : ℝ) ≤ R ^ (11 / 10 : ℝ))
    (hinj : Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J)
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) (ε : Fin 2) (mh : ℝ) (n : ℕ) (r₁ r₂ : ℝ)
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) {r η : ℝ} (hq : 0 < charProd (J \ I))
    (hr1 : R ^ (4 / 5 : ℝ) ≤ r / charProd (J \ I))
    (hr2 : r / charProd (J \ I) ≤ R ^ (2 * #I : ℝ))
    (hA : CorrBounds (scArr hK a z₀ I c (massRange hK a W (graphZ J c) mh n r₁)
      (charProd (J \ I))) (r / charProd (J \ I)) R (R ^ κ))
    (hB : CorrBounds (scArr hK a z₀ I (fun 𝔭 => c 𝔭 + ε)
      (massRange hK a W (zshift ε (graphZ J c)) mh n r₂) (charProd (J \ I)))
      (r / charProd (J \ I)) R (R ^ κ))
    (hη1 : R ^ (-κ) ≤ η) (hη2 : η ≤ 1) {G : Finset (K × K)} (hu : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1)
    (hun : ∀ g ∈ G, ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1)
    (hθ : ∀ g ∈ G, η * r * charProd (J \ I) ≤ #(pairsAt hK a z₀ W J I c ε mh n r₁ r₂ g))
    (hmin : ∀ g ∈ G, ∀ J'' ⊂ I, (#(pairsAt hK a z₀ W J J'' c ε mh n r₁ r₂ g) : ℝ) ≤
      (100 : ℝ)⁻¹ ^ #I * charProd (I \ J'') * #(pairsAt hK a z₀ W J I c ε mh n r₁ r₂ g)) :
    (#(G.image (rmaps hK a z₀ I c ε)) : ℝ) < r / charProd (J \ I) * R ^ δ := by
  obtain ⟨q, hqd⟩ : ∃ q, q = charProd (J \ I) := ⟨_, rfl⟩
  rw [← hqd] at hq hr1 hr2 hA hB hθ ⊢
  have hq0 : q ≠ 0 := hq.ne'
  refine hAC R hRP I (Fintype.card_coe I) (fun 𝔭 : I => resFld 𝔭.1) (fun i => ?_)
    (fun i j h => ?_) (r / q) hr1 hr2 _ _ hA hB η hη1 hη2 _ fun σ hσ => ?_
  · show R ≤ (ringChar (resFld i.1) : ℝ) ∧ (ringChar (resFld i.1) : ℝ) ≤ R ^ (11 / 10 : ℝ)
    rw [ringChar_resFld]
    exact hJp i.1 (hIJ i.2)
  · have h' : resChar i.1.asIdeal = resChar j.1.asIdeal := by
      have h'' := h
      simp only [ringChar_resFld] at h''
      exact h''
    exact Subtype.ext (hinj (hIJ i.2) (hIJ j.2) h')
  · obtain ⟨g, hg, rfl⟩ := mem_image.1 hσ
    refine ⟨fun i => rmap_fst_ne_zero (hK := hK) (z₀ := z₀) (ha i.1 (hIJ i.2)) (c i.1) (hu g hg)
      (hun g hg i.1 (hIJ i.2)), ?_, fun J' hJ' => ?_⟩
    · rw [corr_scArr, corr_labArr_eq, map_univ_subtype]
      have h := hθ g hg
      have he : η * r * q / q ^ 2 = η * (r / q) := by
        rw [sq, ← div_div, mul_div_cancel_right₀ _ hq0, mul_div_assoc]
      rw [← he]
      exact div_le_div_of_nonneg_right h (by positivity)
    · rw [corr_scArr, corr_scArr, corr_labArr_eq, corr_labArr_eq, map_univ_subtype,
        prod_ringChar_sdiff]
      have hJ'' : J'.map (Function.Embedding.subtype _) ⊂ I := by
        have h := (map_ssubset_map (f := Function.Embedding.subtype (· ∈ I))).2 hJ'
        rwa [map_univ_subtype] at h
      have h := hmin g hg _ hJ''
      calc (#(pairsAt hK a z₀ W J (J'.map (Function.Embedding.subtype _)) c ε mh n r₁ r₂ g) : ℝ) /
            q ^ 2 ≤ (100 : ℝ)⁻¹ ^ #I * charProd (I \ J'.map (Function.Embedding.subtype _)) *
            #(pairsAt hK a z₀ W J I c ε mh n r₁ r₂ g) / q ^ 2 :=
          div_le_div_of_nonneg_right h (by positivity)
        _ = _ := by ring

/-- **The line sets of one projection are at most the reduced maps**: the lines of a motion in
the projection to the places of `I` depend only on its reduced maps there. -/
theorem card_image_projLines_le {W : Finset K} {J I : Finset (HeightOneSpectrum (𝓞 K))}
    (hIJ : I ⊆ J) (c : HeightOneSpectrum (𝓞 K) → Fin 2) (ε : Fin 2) (mh : ℝ) (n : ℕ)
    (r₁ r₂ : ℝ) (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0)
    (hW : ∀ x ∈ W, ∀ 𝔭 ∈ J, ∀ c, NInt hK a z₀ 𝔭 c x) {G : Finset (K × K)}
    (hu : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1) (hun : ∀ g ∈ G, ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1)
    (hτ : ∀ g ∈ G, ∀ 𝔭 ∈ J, 𝔭.valuation K (rshift hK a z₀ 𝔭 (c 𝔭) ε g) ≤ 1) :
    #(G.image (projLines hK a W (graphZ J c) ε mh n r₁ r₂ (zshift ε (graphZ I c)))) ≤
      #(G.image (rmaps hK a z₀ I c ε)) := by
  have h : G.image (projLines hK a W (graphZ J c) ε mh n r₁ r₂ (zshift ε (graphZ I c))) =
      (G.image (rmaps hK a z₀ I c ε)).image (fun σ =>
        (((massRange hK a W (graphZ J c) mh n r₁).biUnion id) ×ˢ
          ((massRange hK a W (zshift ε (graphZ J c)) mh n r₂).biUnion id)).filter fun m =>
          ∀ 𝔭 : I, (σ 𝔭).1 * lab hK a z₀ 𝔭.1 (c 𝔭.1) m.1 + (σ 𝔭).2 =
            lab hK a z₀ 𝔭.1 (c 𝔭.1 + ε) m.2) := by
    rw [image_image]
    exact image_congr fun g hg =>
      projLines_eq_lines hIJ c ε mh n r₁ r₂ ha hW (hu g hg) (hun g hg) (hτ g hg)
  rw [h]
  exact card_image_le

omit [NumberField K] in
open scoped Classical in
/-- **The thresholds of the minimal projection** (Section 15.2): with
`θ(I) = s ∏_{𝔭 ∈ J∖I} ℓp`, `0 < ℓ ≤ 1`, every `J'' ⊊ I ⊆ J` has
`θ(J'') ≤ ℓ q_{I∖J''} θ(I)`. -/
theorem theta_le {J I J'' : Finset (HeightOneSpectrum (𝓞 K))} (hIJ : I ⊆ J) (hJ'' : J'' ⊂ I)
    {s ℓ : ℝ} (hs : 0 ≤ s) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hp : ∀ 𝔭 ∈ J, (0 : ℝ) < resChar 𝔭.asIdeal) :
    s * ∏ 𝔭 ∈ J \ J'', ℓ * (resChar 𝔭.asIdeal : ℝ) ≤
      ℓ * charProd (I \ J'') * (s * ∏ 𝔭 ∈ J \ I, ℓ * (resChar 𝔭.asIdeal : ℝ)) := by
  obtain ⟨f, hf⟩ : ∃ f : HeightOneSpectrum (𝓞 K) → ℝ, f = fun 𝔭 => ℓ * (resChar 𝔭.asIdeal : ℝ) :=
    ⟨_, rfl⟩
  have hfe : ∀ t : Finset (HeightOneSpectrum (𝓞 K)),
      ∏ 𝔭 ∈ t, ℓ * (resChar 𝔭.asIdeal : ℝ) = ∏ 𝔭 ∈ t, f 𝔭 := fun t => by rw [hf]
  rw [hfe, hfe]
  have hfp : ∀ 𝔭 ∈ J, 0 < f 𝔭 := fun 𝔭 h => by rw [hf]; exact mul_pos hℓ0 (hp 𝔭 h)
  have h1 := prod_sdiff (f := f) (hJ''.subset.trans hIJ)
  have h2 := prod_sdiff (f := f) hIJ
  have h3 := prod_sdiff (f := f) hJ''.subset
  have hpos : 0 < ∏ 𝔭 ∈ J'', f 𝔭 := prod_pos fun 𝔭 h => hfp 𝔭 (hIJ (hJ''.subset h))
  have hsplit : ∏ 𝔭 ∈ J \ J'', f 𝔭 = (∏ 𝔭 ∈ J \ I, f 𝔭) * ∏ 𝔭 ∈ I \ J'', f 𝔭 := by
    have h4 : (∏ 𝔭 ∈ J \ J'', f 𝔭) * ∏ 𝔭 ∈ J'', f 𝔭 =
        ((∏ 𝔭 ∈ J \ I, f 𝔭) * ∏ 𝔭 ∈ I \ J'', f 𝔭) * ∏ 𝔭 ∈ J'', f 𝔭 := by
      rw [h1, mul_assoc, h3, h2]
    exact mul_right_cancel₀ hpos.ne' h4
  have hne : (I \ J'').Nonempty := sdiff_nonempty.2 hJ''.2
  have hcard : 1 ≤ #(I \ J'') := card_pos.2 hne
  have hIJ'' : ∏ 𝔭 ∈ I \ J'', f 𝔭 ≤ ℓ * charProd (I \ J'') := by
    rw [hf, prod_mul_distrib, prod_const, charProd]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => Nat.cast_nonneg _)
    calc ℓ ^ #(I \ J'') ≤ ℓ ^ 1 := pow_le_pow_of_le_one hℓ0.le hℓ1 hcard
      _ = ℓ := pow_one ℓ
  rw [hsplit]
  have hJI : 0 ≤ ∏ 𝔭 ∈ J \ I, f 𝔭 := prod_nonneg fun 𝔭 h => (hfp 𝔭 (mem_sdiff.1 h).1).le
  calc s * ((∏ 𝔭 ∈ J \ I, f 𝔭) * ∏ 𝔭 ∈ I \ J'', f 𝔭) ≤
        s * ((∏ 𝔭 ∈ J \ I, f 𝔭) * (ℓ * charProd (I \ J''))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIJ'' hJI) hs
    _ = ℓ * charProd (I \ J'') * (s * ∏ 𝔭 ∈ J \ I, f 𝔭) := by ring

omit [NumberField K] in
open scoped Classical in
/-- `θ(I) ≥ sℓ^{|J|}q_{J∖I}` for `0 < ℓ ≤ 1`. -/
theorem le_theta (J I : Finset (HeightOneSpectrum (𝓞 K))) {s ℓ : ℝ} (hs : 0 ≤ s)
    (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    s * ℓ ^ #J * charProd (J \ I) ≤ s * ∏ 𝔭 ∈ J \ I, ℓ * (resChar 𝔭.asIdeal : ℝ) := by
  rw [prod_mul_distrib, prod_const, ← charProd, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hs)
    (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  exact pow_le_pow_of_le_one hℓ0.le hℓ1 (card_le_card sdiff_subset)

end Count

section Projection

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

open scoped Classical in
/-- **The line sums of one projection** (Section 15.2, test 2): for motions whose minimal list is
`I ⊆ J`, Lemma 14.1 bounds their reduced maps at `I` by `r'R^δ`, `r' = r/q_{J∖I} ≤ Mq_I/T`, and
each line set has at most `2n²/r` lines (`I = J`) or `n²T/q_I` lines (`I ⊊ J`, classes of `W` at
`I` below `nT/q_I`). So `∑|Λ| ≤ MR^δn²` and `∑|Λ|^{3/2} ≤ MR^δn²·2n√T/√R`. -/
theorem sums_proj_le {W : Finset K} {n : ℕ} (hn : 0 < n) (hWn : #W ≤ n)
    {J I : Finset (HeightOneSpectrum (𝓞 K))} (hIJ : I ⊆ J) (hI : I.Nonempty) (hJ2 : 2 ≤ #J)
    {R : ℝ} (hR1 : 1 ≤ R)
    (hJp : ∀ 𝔭 ∈ J, R ≤ resChar 𝔭.asIdeal ∧ (resChar 𝔭.asIdeal : ℝ) ≤ R ^ (11 / 10 : ℝ))
    (hinj : Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J)
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) (hW : ∀ x ∈ W, ∀ 𝔭 ∈ J, ∀ c, NInt hK a z₀ 𝔭 c x) {T : ℝ}
    (hcls : ∀ I' ⊂ J, ∀ e, ∀ x ∈ W,
      (#(zcls hK a W (graphZ I' e) x) : ℝ) ≤ n * T / charProd I')
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) (ε : Fin 2) (mh : ℝ) {r₁ r₂ : ℝ} (h1 : 1 ≤ r₁)
    (h2 : 1 ≤ r₂) {M : ℝ} (hM2 : 2 ≤ M) (hMT : M ≤ T)
    (hrT : max r₁ r₂ * T ≤ M * charProd J) (hRr : R ≤ max r₁ r₂ * T)
    {δ κ Pst η : ℝ} (hAC : AffCorrAt #I δ κ Pst) (hRP : Pst ≤ R) (hMX : M ≤ R ^ κ)
    (hTX : T ≤ R ^ κ) (hηκ : R ^ (-κ) ≤ η) (hη1 : η ≤ 1)
    (hR45 : R ^ (4 / 5 : ℝ) * T ≤ η * R)
    {G : Finset (K × K)} (hu : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1)
    (hun : ∀ g ∈ G, ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1)
    (hτ : ∀ g ∈ G, ∀ 𝔭 ∈ J, 𝔭.valuation K (rshift hK a z₀ 𝔭 (c 𝔭) ε g) ≤ 1)
    (hθ : ∀ g ∈ G, η * max r₁ r₂ * charProd (J \ I) ≤
      #(pairsAt hK a z₀ W J I c ε mh n r₁ r₂ g))
    (hmin : ∀ g ∈ G, ∀ J'' ⊂ I, (#(pairsAt hK a z₀ W J J'' c ε mh n r₁ r₂ g) : ℝ) ≤
      (100 : ℝ)⁻¹ ^ #I * charProd (I \ J'') * #(pairsAt hK a z₀ W J I c ε mh n r₁ r₂ g)) :
    ∑ Λ ∈ G.image (projLines hK a W (graphZ J c) ε mh n r₁ r₂ (zshift ε (graphZ I c))),
        (#Λ : ℝ) ≤ M * R ^ δ * n ^ 2 ∧
      ∑ Λ ∈ G.image (projLines hK a W (graphZ J c) ε mh n r₁ r₂ (zshift ε (graphZ I c))),
        (#Λ : ℝ) ^ (3 / 2 : ℝ) ≤ M * R ^ δ * n ^ 2 * (2 * n * √T / √R) := by
  obtain ⟨r, hr⟩ : ∃ r, r = max r₁ r₂ := ⟨_, rfl⟩
  rw [← hr] at hrT hRr hθ
  have hr1 : r₁ ≤ r := hr ▸ le_max_left _ _
  have hr2 : r₂ ≤ r := hr ▸ le_max_right _ _
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hT0 : 0 < T := by linarith
  have hM0 : 0 < M := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hWn' : (#W : ℝ) ≤ n := by exact_mod_cast hWn
  have hp : ∀ 𝔭 ∈ J, (0 : ℝ) < resChar 𝔭.asIdeal := fun 𝔭 h => hR0.trans_le (hJp 𝔭 h).1
  have hq : 0 < charProd (J \ I) := charProd_pos fun 𝔭 h => hp 𝔭 (mem_sdiff.1 h).1
  have hqI : 0 < charProd I := charProd_pos fun 𝔭 h => hp 𝔭 (hIJ h)
  have hqJ : charProd (J \ I) * charProd I = charProd J := charProd_sdiff_mul hIJ
  have hRqI : R ≤ charProd I := le_charProd hI hR1 fun 𝔭 h => (hJp 𝔭 (hIJ h)).1
  have hX1 : 1 ≤ R ^ κ := by linarith
  have hRδ : 0 < R ^ δ := Real.rpow_pos_of_pos hR0 _
  have hη0 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hR0 _) hηκ
  have hMRn : 0 ≤ M * R ^ δ * n ^ 2 := mul_nonneg (mul_nonneg hM0.le hRδ.le) (by positivity)
  have hsq0 : 0 ≤ 2 * n * √T / √R := by positivity
  have hsq : (2 * n * √T / √R) ^ 2 = 4 * n ^ 2 * T / R := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hT0.le, Real.sq_sqrt hR0.le]
    ring
  -- no motion: nothing to count
  rcases G.eq_empty_or_nonempty with hG0 | ⟨g₀, hg₀⟩
  · subst hG0
    rw [image_empty, sum_empty, sum_empty]
    exact ⟨hMRn, mul_nonneg hMRn hsq0⟩
  -- `r' = r/q_{J∖I}` lies in `[ηR/T, Mq_I/T]`
  have hr'up : r / charProd (J \ I) ≤ M * charProd I / T := by
    rw [div_le_div_iff₀ hq hT0]
    calc r * T ≤ M * charProd J := hrT
      _ = M * charProd I * charProd (J \ I) := by rw [← hqJ]; ring
  have hr'low : η * R / T ≤ r / charProd (J \ I) := by
    rcases eq_or_ne I J with hIJ' | hIJ'
    · subst hIJ'
      rw [Finset.sdiff_self, charProd, prod_empty, div_one, div_le_iff₀ hT0]
      calc η * R ≤ 1 * R := mul_le_mul_of_nonneg_right hη1 hR0.le
        _ = R := one_mul R
        _ ≤ r * T := hRr
    · have hss : I ⊂ J := Finset.ssubset_iff_subset_ne.2 ⟨hIJ, hIJ'⟩
      have hN := card_pairsAt_mul_le hIJ c ε mh n r₁ r₂ g₀ ha hW (by linarith)
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hT0.le) hqI.le)
        (hcls I hss (fun 𝔭 => c 𝔭 + ε))
      have hsrc : (#(massRange hK a W (graphZ J c) mh n r₁) : ℝ) ≤ r :=
        (card_massRange_le _ _ hn hWn (by linarith)).trans hr1
      have h3 : (#(pairsAt hK a z₀ W J I c ε mh n r₁ r₂ g₀) : ℝ) * n ≤
          r * r * T * n / charProd I := by
        calc _ ≤ _ := hN
          _ ≤ r * (r * (n * T / charProd I)) :=
              mul_le_mul hsrc (mul_le_mul_of_nonneg_right hr2
                (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hT0.le) hqI.le))
                (mul_nonneg (by linarith) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hT0.le)
                  hqI.le)) hr0.le
          _ = r * r * T * n / charProd I := by ring
      rw [le_div_iff₀ hqI] at h3
      have hNle : (#(pairsAt hK a z₀ W J I c ε mh n r₁ r₂ g₀) : ℝ) * charProd I ≤ r * r * T := by
        have h5 : (#(pairsAt hK a z₀ W J I c ε mh n r₁ r₂ g₀) : ℝ) * charProd I * n ≤
            r * r * T * n := by
          calc _ = (#(pairsAt hK a z₀ W J I c ε mh n r₁ r₂ g₀) : ℝ) * n * charProd I := by ring
            _ ≤ r * r * T * n := h3
        exact le_of_mul_le_mul_right h5 hn'
      have h6 : r * (η * charProd J) ≤ r * (r * T) := by
        calc r * (η * charProd J) = η * r * charProd (J \ I) * charProd I := by rw [← hqJ]; ring
          _ ≤ (#(pairsAt hK a z₀ W J I c ε mh n r₁ r₂ g₀) : ℝ) * charProd I :=
              mul_le_mul_of_nonneg_right (hθ g₀ hg₀) hqI.le
          _ ≤ r * r * T := hNle
          _ = r * (r * T) := by ring
      have h7 : η * charProd J ≤ r * T := le_of_mul_le_mul_left h6 hr0
      rw [div_le_div_iff₀ hT0 hq]
      calc η * R * charProd (J \ I) ≤ η * charProd I * charProd (J \ I) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRqI hη0.le) hq.le
        _ = η * charProd J := by rw [← hqJ]; ring
        _ ≤ r * T := h7
  have hr1' : R ^ (4 / 5 : ℝ) ≤ r / charProd (J \ I) := by
    refine le_trans ?_ hr'low
    rw [le_div_iff₀ hT0]
    exact hR45
  have hr2' : r / charProd (J \ I) ≤ R ^ (2 * #I : ℝ) := by
    calc r / charProd (J \ I) ≤ M * charProd I / T := hr'up
      _ ≤ charProd I := by
          rw [div_le_iff₀ hT0]
          calc M * charProd I ≤ T * charProd I := mul_le_mul_of_nonneg_right hMT hqI.le
            _ = charProd I * T := mul_comm _ _
      _ ≤ R ^ (11 / 10 * #I : ℝ) := charProd_le hR0.le fun 𝔭 h => (hJp 𝔭 (hIJ h)).2
      _ ≤ R ^ (2 * #I : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
          have h := Nat.cast_nonneg (α := ℝ) #I
          linarith
  -- the bounds (14.1) for the two arrays
  have hrq : r * T ≤ R ^ κ * charProd J :=
    hrT.trans (mul_le_mul_of_nonneg_right hMX (charProd_pos hp).le)
  have hA := corrBounds_scArr (mh := mh) (r₀ := r₁) (r := r) (e := c) hIJ hJ2 ha hW hn hWn
    (by linarith) hr1 hT0.le (fun 𝔭 h => (hJp 𝔭 h).1) hR0 (fun I' h => hcls I' h c) hrq hTX hX1
  have hB := corrBounds_scArr (mh := mh) (r₀ := r₂) (r := r) (e := fun 𝔭 => c 𝔭 + ε) hIJ hJ2 ha
    hW hn hWn (by linarith) hr2 hT0.le (fun 𝔭 h => (hJp 𝔭 h).1) hR0 (fun I' h => hcls I' h _) hrq
    hTX hX1
  rw [← zshift_graphZ ε J c] at hB
  -- Lemma 14.1: fewer than `r'R^δ` line sets
  have hcount := card_rmaps_lt (W := W) hIJ hAC hRP hJp hinj c ε mh n r₁ r₂ ha hq hr1' hr2' hA hB
    hηκ hη1 hu hun hθ hmin
  have hℒ := card_image_projLines_le (W := W) hIJ c ε mh n r₁ r₂ ha hW hu hun hτ
  have hℒR : (#(G.image (projLines hK a W (graphZ J c) ε mh n r₁ r₂ (zshift ε (graphZ I c)))) :
      ℝ) ≤ r / charProd (J \ I) * R ^ δ :=
    le_trans (by exact_mod_cast hℒ) hcount.le
  -- the lines of each motion
  obtain ⟨B, hB0, hBΛ, hMB, hsqB⟩ : ∃ B : ℝ, 0 ≤ B ∧
      (∀ Λ ∈ G.image (projLines hK a W (graphZ J c) ε mh n r₁ r₂ (zshift ε (graphZ I c))),
        (#Λ : ℝ) ≤ B) ∧ r / charProd (J \ I) * R ^ δ * B ≤ M * R ^ δ * n ^ 2 ∧
      √B ≤ 2 * n * √T / √R := by
    rcases eq_or_ne I J with hIJ' | hIJ'
    · subst hIJ'
      refine ⟨2 * n ^ 2 / r, div_nonneg (by positivity) hr0.le, fun Λ hΛ => ?_, ?_, ?_⟩
      · obtain ⟨g, hg, rfl⟩ := mem_image.1 hΛ
        have h := card_projLines_full_le (hK := hK) (a := a) (W := W) (Z := graphZ I c) (ε := ε)
          (mh := mh) (n := n) (r₁ := r₁) (r₂ := r₂) (fun q hq => (mem_graphZ.1 hq).1) ha
          (by linarith) (by linarith) (hu g hg) (hun g hg)
        rw [← hr] at h
        rw [le_div_iff₀ hr0]
        calc _ = r * (#(projLines hK a W (graphZ I c) ε mh n r₁ r₂ (zshift ε (graphZ I c)) g) :
              ℝ) := mul_comm _ _
          _ ≤ 2 * n * #W := h
          _ ≤ 2 * n * n := mul_le_mul_of_nonneg_left hWn' (by positivity)
          _ = 2 * n ^ 2 := by ring
      · rw [Finset.sdiff_self, charProd, prod_empty, div_one]
        have he : r * R ^ δ * (2 * n ^ 2 / r) = 2 * R ^ δ * n ^ 2 := by
          field_simp
        rw [he]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM2 hRδ.le) (by positivity)
      · rw [Real.sqrt_le_left hsq0, hsq, div_le_div_iff₀ hr0 hR0]
        have h0 : 0 ≤ (n : ℝ) ^ 2 * r * T := mul_nonneg (mul_nonneg (by positivity) hr0.le) hT0.le
        calc 2 * (n : ℝ) ^ 2 * R ≤ 2 * n ^ 2 * (r * T) :=
              mul_le_mul_of_nonneg_left hRr (by positivity)
          _ ≤ 4 * n ^ 2 * T * r := by linarith
    · have hss : I ⊂ J := Finset.ssubset_iff_subset_ne.2 ⟨hIJ, hIJ'⟩
      have hnT : 0 ≤ (n : ℝ) * T := mul_nonneg (Nat.cast_nonneg _) hT0.le
      refine ⟨n * (n * T / charProd I), mul_nonneg (Nat.cast_nonneg _) (div_nonneg hnT hqI.le),
        fun Λ hΛ => ?_, ?_, ?_⟩
      · obtain ⟨g, hg, rfl⟩ := mem_image.1 hΛ
        refine (card_projLines_le_of_classes c ε mh n r₁ r₂ g (div_nonneg hnT hqI.le)
          (hcls I hss _)).trans ?_
        exact mul_le_mul_of_nonneg_right hWn' (div_nonneg hnT hqI.le)
      · calc r / charProd (J \ I) * R ^ δ * (n * (n * T / charProd I)) ≤
            M * charProd I / T * R ^ δ * (n * (n * T / charProd I)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr'up hRδ.le)
                (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hnT hqI.le))
          _ = M * R ^ δ * n ^ 2 := by
              field_simp
      · rw [Real.sqrt_le_left hsq0, hsq]
        have h0 : 0 ≤ (n : ℝ) ^ 2 * T := mul_nonneg (by positivity) hT0.le
        calc (n : ℝ) * (n * T / charProd I) ≤ n * (n * T / R) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hnT hR0 hRqI)
                (Nat.cast_nonneg _)
          _ = n ^ 2 * T / R := by ring
          _ ≤ 4 * n ^ 2 * T / R := div_le_div_of_nonneg_right (by linarith) hR0.le
  obtain ⟨hs1, hs2⟩ := sums_le_of_card hℒR hBΛ hB0
  refine ⟨hs1.trans hMB, ?_⟩
  calc _ ≤ r / charProd (J \ I) * R ^ δ * (B * √B) := hs2
    _ = r / charProd (J \ I) * R ^ δ * B * √B := by ring
    _ ≤ M * R ^ δ * n ^ 2 * (2 * n * √T / √R) :=
        mul_le_mul hMB hsqB (Real.sqrt_nonneg _) hMRn

end Projection

section Assembly

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

omit [NumberField K] in
open scoped Classical in
/-- **Summing over the minimal lists**: when each motion `g` has its list `I(g) ⊆ J` and the line
sets of the motions with a given list have sums at most `B₁`, `B₂`, all line sets have sums at
most `2^{|J|}B₁`, `2^{|J|}B₂`. -/
theorem sums_le_of_parts {G : Finset (K × K)} (J : Finset (HeightOneSpectrum (𝓞 K)))
    (Ig : K × K → Finset (HeightOneSpectrum (𝓞 K))) (hIg : ∀ g ∈ G, Ig g ⊆ J)
    (F : Finset (HeightOneSpectrum (𝓞 K)) → K × K → Finset (K × K)) {B₁ B₂ : ℝ}
    (hpart : ∀ I ⊆ J, ∑ Λ ∈ (G.filter fun g => Ig g = I).image (F I), (#Λ : ℝ) ≤ B₁ ∧
      ∑ Λ ∈ (G.filter fun g => Ig g = I).image (F I), (#Λ : ℝ) ^ (3 / 2 : ℝ) ≤ B₂) :
    ∑ Λ ∈ G.image (fun g => F (Ig g) g), (#Λ : ℝ) ≤ 2 ^ #J * B₁ ∧
      ∑ Λ ∈ G.image (fun g => F (Ig g) g), (#Λ : ℝ) ^ (3 / 2 : ℝ) ≤ 2 ^ #J * B₂ := by
  have hsub : G.image (fun g => F (Ig g) g) ⊆
      J.powerset.biUnion (fun I => (G.filter fun g => Ig g = I).image (F I)) := by
    intro Λ hΛ
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hΛ
    exact mem_biUnion.2 ⟨Ig g, mem_powerset.2 (hIg g hg),
      mem_image.2 ⟨g, mem_filter.2 ⟨hg, rfl⟩, rfl⟩⟩
  have key : ∀ f : Finset (K × K) → ℝ, (∀ Λ, 0 ≤ f Λ) → ∀ B : ℝ,
      (∀ I ⊆ J, ∑ Λ ∈ (G.filter fun g => Ig g = I).image (F I), f Λ ≤ B) →
      ∑ Λ ∈ G.image (fun g => F (Ig g) g), f Λ ≤ 2 ^ #J * B := by
    intro f hf B hB
    calc ∑ Λ ∈ G.image (fun g => F (Ig g) g), f Λ ≤
          ∑ Λ ∈ J.powerset.biUnion (fun I => (G.filter fun g => Ig g = I).image (F I)), f Λ :=
          sum_le_sum_of_subset_of_nonneg hsub fun Λ _ _ => hf Λ
      _ ≤ ∑ I ∈ J.powerset, ∑ Λ ∈ (G.filter fun g => Ig g = I).image (F I), f Λ :=
          sum_biUnion_le_of_nonneg _ _ hf
      _ ≤ ∑ I ∈ J.powerset, B := sum_le_sum fun I hI => hB I (mem_powerset.1 hI)
      _ = 2 ^ #J * B := by rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring
  exact ⟨key (fun Λ => (#Λ : ℝ)) (fun _ => Nat.cast_nonneg _) B₁ fun I hI => (hpart I hI).1,
    key (fun Λ => (#Λ : ℝ) ^ (3 / 2 : ℝ)) (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) B₂
      fun I hI => (hpart I hI).2⟩

omit [NumberField K] in
/-- From the threshold `m_h ≥ nT/(q_J L_k)` and `r m_h ≤ 2n`: `rT ≤ 2L_k q_J`. -/
theorem mul_le_of_thr {r n T q Lk mh : ℝ} (hr : 0 ≤ r) (hn : 0 < n) (hq : 0 < q) (hLk : 0 < Lk)
    (hmh : n * T / q / Lk ≤ mh) (h : r * mh ≤ 2 * n) : r * T ≤ 2 * Lk * q := by
  have h1 : r * (n * T / q / Lk) ≤ 2 * n := (mul_le_mul_of_nonneg_left hmh hr).trans h
  rw [div_div, mul_div_assoc', div_le_iff₀ (mul_pos hq hLk)] at h1
  have h2 : r * T * n ≤ 2 * Lk * q * n := by
    calc r * T * n = r * (n * T) := by ring
      _ ≤ 2 * n * (q * Lk) := h1
      _ = 2 * Lk * q * n := by ring
  exact le_of_mul_le_mul_right h2 hn

open scoped Classical in
/-- **The line sums of test 2** (Section 15.2) from Lemma 14.1, with the numbers as hypotheses:
`L = log 2n`, `T = L^C`, `C = 10⁷`, the primes of `J` in `[R, R^{1.1}]` with distinct
characteristics, test 2 holding on every proper sublist and failing on `J`. Each motion gets an
inclusion-minimal list `I ⊆ J` with `M_I ≥ θ(I) = rL^{−8000}∏_{𝔭∈J∖I} ℓp`, `ℓ = 100^{−|J|}`
(the list `J` qualifies by (15.5)); `I ≠ ∅` since `M_∅ ≤ r² < θ(∅)`; its projection is the one
of `I`; and the line sets of each list are bounded by `sums_proj_le`. -/
theorem lineSums_test2 {P₀ W : Finset K} (hWP₀ : W ⊆ P₀) {n : ℕ} (hn : 0 < n) (hWn : #W ≤ n)
    {J : Finset (HeightOneSpectrum (𝓞 K))} (hJ2 : 2 ≤ #J) {R : ℝ} (hR1 : 1 ≤ R)
    (hJp : ∀ 𝔭 ∈ J, R ≤ resChar 𝔭.asIdeal ∧ (resChar 𝔭.asIdeal : ℝ) ≤ R ^ (11 / 10 : ℝ))
    (hinj : Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J)
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) (hint : ∀ x ∈ P₀, ∀ 𝔭 ∈ J, ∀ c, NInt hK a z₀ 𝔭 c x)
    (hsub : ∀ I ⊂ J, ListConcl hK a W I (listThr n I))
    (hfail : ¬ ListConcl hK a W J (listThr n J)) (c : HeightOneSpectrum (𝓞 K) → Fin 2)
    {δ κ Pst : ℝ} (hAC : ∀ m, 1 ≤ m → m ≤ #J → AffCorrAt m δ κ Pst) (hRP : Pst ≤ R)
    (hL : 1 ≤ Real.log (2 * n))
    (hMX : 2 * Real.log (2 * n) ^ (1000 : ℕ) ≤ R ^ κ)
    (hTX : Real.log (2 * n) ^ (10000000 : ℕ) ≤ R ^ κ)
    (hηκ : R ^ (-κ) ≤ (Real.log (2 * n) ^ (-4000 : ℝ)) ^ 2 * ((100 : ℝ)⁻¹ ^ #J) ^ #J)
    (hR45 : R ^ (4 / 5 : ℝ) * Real.log (2 * n) ^ (10000000 : ℕ) ≤
      (Real.log (2 * n) ^ (-4000 : ℝ)) ^ 2 * ((100 : ℝ)⁻¹ ^ #J) ^ #J * R)
    (hMT : 2 * Real.log (2 * n) ^ (1000 : ℕ) ≤ Real.log (2 * n) ^ (10000000 : ℕ))
    (hMη : 4 * Real.log (2 * n) ^ (1000 : ℕ) ≤
      (Real.log (2 * n) ^ (-4000 : ℝ)) ^ 2 * ((100 : ℝ)⁻¹ ^ #J) ^ #J *
        Real.log (2 * n) ^ (10000000 : ℕ))
    {K₁ up X₁ X₂ : ℝ} (hK₁ : 0 < K₁)
    (hX₁ : 2 ^ #J * (2 * Real.log (2 * n) ^ (1000 : ℕ) * R ^ δ) ≤ X₁)
    (hX₂ : 2 ^ #J * (2 * Real.log (2 * n) ^ (1000 : ℕ) * R ^ δ *
      (2 * √(Real.log (2 * n) ^ (10000000 : ℕ)) / √R)) ≤ X₂) :
    LineSums hK a P₀ W (graphZ J c) J n K₁ up
      (listThr n J / Real.log (2 * n) ^ (1000 : ℕ)) X₁ X₂ := by
  intro ε r₁ r₂ G h1 h2 hne1 hne2 hG
  have hW : ∀ x ∈ W, ∀ 𝔭 ∈ J, ∀ c, NInt hK a z₀ 𝔭 c x := fun x hx => hint x (hWP₀ hx)
  have hR0 : 0 < R := by linarith
  have hp : ∀ 𝔭 ∈ J, (0 : ℝ) < resChar 𝔭.asIdeal := fun 𝔭 h => hR0.trans_le (hJp 𝔭 h).1
  have hp1 : ∀ 𝔭 ∈ J, (1 : ℝ) ≤ resChar 𝔭.asIdeal := fun 𝔭 h => hR1.trans (hJp 𝔭 h).1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hqJ0 : 0 < charProd J := charProd_pos hp
  -- the proper sublists: products below `√n`, classes below `nT/q`
  have hcls : ∀ I' ⊂ J, ∀ e, ∀ x ∈ W, (#(zcls hK a W (graphZ I' e) x) : ℝ) ≤
      n * Real.log (2 * n) ^ (10000000 : ℕ) / charProd I' := fun I' hI' e x hx => by
    have h := hsub I' hI' e x hx
    rwa [listThr_of_lt (charProd_lt_sqrt hp1 hsub hfail hI')] at h
  have hmh : n * Real.log (2 * n) ^ (10000000 : ℕ) / charProd J / Real.log (2 * n) ^ (1000 : ℕ) ≤
      listThr n J / Real.log (2 * n) ^ (1000 : ℕ) :=
    div_le_div_of_nonneg_right (div_le_listThr hqJ0 hn) (by positivity)
  -- the motions: unit slopes, integral intercepts
  have hu : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 := fun g hg => (hG g hg).1.1
  have hun : ∀ g ∈ G, ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1 := fun g hg => (hG g hg).2.1
  have hτ : ∀ g ∈ G, ∀ 𝔭 ∈ J, 𝔭.valuation K (rshift hK a z₀ 𝔭 (c 𝔭) ε g) ≤ 1 := by
    intro g hg 𝔭 h𝔭
    have hne : (omatch hK P₀ ε g).Nonempty := by
      rw [← card_pos]
      exact_mod_cast lt_of_lt_of_le hK₁ (hG g hg).1.2.1
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hxP, hgxP⟩ := mem_omatch.1 hx
    exact val_rshift_le (ha 𝔭 h𝔭) (hu g hg) (hun g hg 𝔭 h𝔭) (hint x hxP 𝔭 h𝔭 _)
      (hint _ hgxP 𝔭 h𝔭 _)
  have hhits : ∀ g ∈ G, Real.log (2 * n) ^ (-4000 : ℝ) * √(r₁ * r₂) ≤
      rangeHits hK a W (graphZ J c) ε (listThr n J / Real.log (2 * n) ^ (1000 : ℕ)) n r₁ r₂ g :=
    fun g hg => (hG g hg).2.2
  have hl0 : 0 < Real.log (2 * n) ^ (-4000 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hl1 : Real.log (2 * n) ^ (-4000 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hLk1 : 1 ≤ Real.log (2 * n) ^ (1000 : ℕ) := one_le_pow₀ hL
  clear hG hint hsub hfail
  generalize listThr n J / Real.log (2 * n) ^ (1000 : ℕ) = mh at hne1 hne2 hhits hmh ⊢
  generalize Real.log (2 * (n : ℝ)) ^ (10000000 : ℕ) = T at hcls hmh hTX hR45 hMT hMη hX₂
  generalize Real.log (2 * (n : ℝ)) ^ (1000 : ℕ) = Lk at hmh hMX hMT hMη hX₁ hX₂ hLk1
  generalize Real.log (2 * (n : ℝ)) ^ (-4000 : ℝ) = l at hhits hηκ hR45 hMη hl0 hl1
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (100 : ℝ)⁻¹ ^ #J := ⟨_, rfl⟩
  rw [← hℓ] at hηκ hR45 hMη
  have hℓ0 : 0 < ℓ := hℓ ▸ by positivity
  have hℓ1 : ℓ ≤ 1 := hℓ ▸ pow_le_one₀ (by norm_num) (by norm_num)
  have hT0 : 0 < T := by linarith
  have hr0 : 0 < max r₁ r₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr1 : r₁ ≤ max r₁ r₂ := le_max_left _ _
  have hr2 : r₂ ≤ max r₁ r₂ := le_max_right _ _
  have hsrc : (#(massRange hK a W (graphZ J c) mh n r₁) : ℝ) ≤ r₁ :=
    card_massRange_le _ _ hn hWn (by linarith)
  have htgt : (#(massRange hK a W (zshift ε (graphZ J c)) mh n r₂) : ℝ) ≤ r₂ :=
    card_massRange_le _ _ hn hWn (by linarith)
  -- `rT ≤ 2L^{1000}q_J` from the heavy classes, `R ≤ rT` from the minimum mass per label
  have hrT : max r₁ r₂ * T ≤ 2 * Lk * charProd J := by
    have e1 := mul_le_of_thr (by linarith) hn' hqJ0 (by linarith) hmh
      (mul_le_of_massRange_nonempty (by linarith) hne1)
    have e2 := mul_le_of_thr (by linarith) hn' hqJ0 (by linarith) hmh
      (mul_le_of_massRange_nonempty (by linarith) hne2)
    rcases le_total r₁ r₂ with h12 | h12
    · rw [max_eq_right h12]
      exact e2
    · rw [max_eq_left h12]
      exact e1
  have hRr : R ≤ max r₁ r₂ * T := by
    obtain ⟨𝔭, h𝔭⟩ : J.Nonempty := card_pos.1 (by omega)
    have hss : ({𝔭} : Finset (HeightOneSpectrum (𝓞 K))) ⊂ J := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨singleton_subset_iff.2 h𝔭, fun h => ?_⟩
      have h' := congrArg card h
      rw [card_singleton] at h'
      omega
    have h := charProd_le_of_range (singleton_subset_iff.2 h𝔭) ha hW hn (by linarith) hT0.le hp
      (hcls _ hss c) hne1
    rw [charProd, prod_singleton] at h
    calc R ≤ resChar 𝔭.asIdeal := (hJp 𝔭 h𝔭).1
      _ ≤ r₁ * T := h
      _ ≤ max r₁ r₂ * T := mul_le_mul_of_nonneg_right hr1 hT0.le
  -- (15.5) gives `M_J ≥ L^{−8000} r`
  have hNJ : ∀ g ∈ G, l ^ 2 * max r₁ r₂ ≤ #(pairsAt hK a z₀ W J J c ε mh n r₁ r₂ g) := by
    intro g hg
    have hlow := rangeHits_le_pairsAt (hK := hK) (a := a) (z₀ := z₀) c ε mh n r₁ r₂ ha hW
      (hu g hg) (hun g hg) (hτ g hg)
    have hm1' := card_pairsAt_le_left (hK := hK) (a := a) (z₀ := z₀) c ε mh n r₁ r₂ ha hW g
    have hm2' := card_pairsAt_le_right (hK := hK) (a := a) (z₀ := z₀) c ε mh n r₁ r₂ ha hW
      (hu g hg) (hun g hg)
    have hm1 : (#(pairsAt hK a z₀ W J J c ε mh n r₁ r₂ g) : ℝ) ≤ r₁ :=
      le_trans (by exact_mod_cast hm1') hsrc
    have hm2 : (#(pairsAt hK a z₀ W J J c ε mh n r₁ r₂ g) : ℝ) ≤ r₂ :=
      le_trans (by exact_mod_cast hm2') htgt
    have hlow' : rangeHits hK a W (graphZ J c) ε mh n r₁ r₂ g ≤
        (#(pairsAt hK a z₀ W J J c ε mh n r₁ r₂ g) : ℝ) := by exact_mod_cast hlow
    exact sq_mul_max_le hl0 h1 h2 hm1 hm2 ((hhits g hg).trans hlow')
  -- the minimal lists
  have hex : ∀ g : K × K, ∃ I ⊆ J,
      (max r₁ r₂ * l ^ 2 * ∏ 𝔭 ∈ J \ J, ℓ * (resChar 𝔭.asIdeal : ℝ) ≤
        #(pairsAt hK a z₀ W J J c ε mh n r₁ r₂ g) →
        max r₁ r₂ * l ^ 2 * ∏ 𝔭 ∈ J \ I, ℓ * (resChar 𝔭.asIdeal : ℝ) ≤
          #(pairsAt hK a z₀ W J I c ε mh n r₁ r₂ g) ∧
        ∀ I' ⊂ I, ¬ max r₁ r₂ * l ^ 2 * ∏ 𝔭 ∈ J \ I', ℓ * (resChar 𝔭.asIdeal : ℝ) ≤
          #(pairsAt hK a z₀ W J I' c ε mh n r₁ r₂ g)) := by
    intro g
    by_cases hJ : max r₁ r₂ * l ^ 2 * ∏ 𝔭 ∈ J \ J, ℓ * (resChar 𝔭.asIdeal : ℝ) ≤
        #(pairsAt hK a z₀ W J J c ε mh n r₁ r₂ g)
    · obtain ⟨I, hIJ, hPI, hmin⟩ := exists_minimal_subset (fun I => max r₁ r₂ * l ^ 2 *
        ∏ 𝔭 ∈ J \ I, ℓ * (resChar 𝔭.asIdeal : ℝ) ≤ #(pairsAt hK a z₀ W J I c ε mh n r₁ r₂ g)) J hJ
      exact ⟨I, hIJ, fun _ => ⟨hPI, hmin⟩⟩
    · exact ⟨J, subset_rfl, fun h => absurd h hJ⟩
  choose Ig hIgJ hIg using hex
  have hPJ : ∀ g ∈ G, max r₁ r₂ * l ^ 2 * ∏ 𝔭 ∈ J \ J, ℓ * (resChar 𝔭.asIdeal : ℝ) ≤
      #(pairsAt hK a z₀ W J J c ε mh n r₁ r₂ g) := by
    intro g hg
    rw [Finset.sdiff_self, prod_empty, mul_one, mul_comm]
    exact hNJ g hg
  have hs0 : 0 ≤ max r₁ r₂ * l ^ 2 := mul_nonneg hr0.le (sq_nonneg l)
  -- the minimal list is not empty: `M_∅ ≤ r² < θ(∅)`
  have hIne : ∀ g ∈ G, (Ig g).Nonempty := by
    intro g hg
    rw [← ne_empty_iff_nonempty]
    intro h0
    have hP := (hIg g (hPJ g hg)).1
    rw [h0, sdiff_empty] at hP
    have hlow := le_theta J ∅ hs0 hℓ0 hℓ1
    rw [sdiff_empty] at hlow
    have hN0 : (#(pairsAt hK a z₀ W J ∅ c ε mh n r₁ r₂ g) : ℝ) ≤ max r₁ r₂ * max r₁ r₂ := by
      have hsub : pairsAt hK a z₀ W J ∅ c ε mh n r₁ r₂ g ⊆
          (massRange hK a W (graphZ J c) mh n r₁) ×ˢ
            (massRange hK a W (zshift ε (graphZ J c)) mh n r₂) := by
        unfold pairsAt
        exact filter_subset _ _
      have h := card_le_card hsub
      rw [card_product] at h
      calc (#(pairsAt hK a z₀ W J ∅ c ε mh n r₁ r₂ g) : ℝ) ≤
            (#(massRange hK a W (graphZ J c) mh n r₁) : ℝ) *
              #(massRange hK a W (zshift ε (graphZ J c)) mh n r₂) := by exact_mod_cast h
        _ ≤ r₁ * r₂ := mul_le_mul hsrc htgt (Nat.cast_nonneg _) (by linarith)
        _ ≤ max r₁ r₂ * max r₁ r₂ := mul_le_mul hr1 hr2 (by linarith) hr0.le
    have e1 : max r₁ r₂ * T ≤ (l ^ 2 * ℓ ^ #J * charProd J / 2) * T := by
      calc max r₁ r₂ * T ≤ 2 * Lk * charProd J := hrT
        _ = 4 * Lk * charProd J / 2 := by ring
        _ ≤ l ^ 2 * ℓ ^ #J * T * charProd J / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hMη hqJ0.le) (by norm_num)
        _ = (l ^ 2 * ℓ ^ #J * charProd J / 2) * T := by ring
    have hη0 : 0 < l ^ 2 * ℓ ^ #J * charProd J :=
      mul_pos (mul_pos (pow_pos hl0 2) (pow_pos hℓ0 _)) hqJ0
    have e2 : max r₁ r₂ < l ^ 2 * ℓ ^ #J * charProd J := by
      have h := le_of_mul_le_mul_right e1 hT0
      linarith
    have e3 : max r₁ r₂ * max r₁ r₂ < max r₁ r₂ * l ^ 2 * ℓ ^ #J * charProd J := by
      calc max r₁ r₂ * max r₁ r₂ < max r₁ r₂ * (l ^ 2 * ℓ ^ #J * charProd J) :=
            mul_lt_mul_of_pos_left e2 hr0
        _ = _ := by ring
    linarith
  -- the projection of each motion is the one of its minimal list
  refine ⟨fun g => zshift ε (graphZ (Ig g) c), fun g hg => ?_, ?_⟩
  · show zshift ε (graphZ (Ig g) c) ⊆ zshift ε (graphZ J c)
    rw [zshift_graphZ, zshift_graphZ]
    exact graphZ_mono (hIgJ g) _
  have hη1 : l ^ 2 * ℓ ^ #J ≤ 1 :=
    calc l ^ 2 * ℓ ^ #J ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ hl0.le hl1) (pow_le_one₀ hℓ0.le hℓ1) (pow_nonneg hℓ0.le _)
            zero_le_one
      _ = 1 := one_mul 1
  have hparts := sums_le_of_parts (G := G) J Ig (fun g _ => hIgJ g)
    (fun I => projLines hK a W (graphZ J c) ε mh n r₁ r₂ (zshift ε (graphZ I c)))
    (B₁ := 2 * Lk * R ^ δ * n ^ 2) (B₂ := 2 * Lk * R ^ δ * n ^ 2 * (2 * n * √T / √R))
    fun I hIJ => by
      rcases I.eq_empty_or_nonempty with hI0 | hI
      · -- no motion has the empty list
        have hG0 : (G.filter fun g => Ig g = I) = ∅ := by
          refine filter_eq_empty_iff.2 fun g hg h => ?_
          have h' := hIne g hg
          rw [h, hI0] at h'
          exact not_nonempty_empty h'
        rw [hG0, image_empty, sum_empty, sum_empty]
        have hb : 0 ≤ 2 * Lk * R ^ δ * n ^ 2 :=
          mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hR0.le _)) (by positivity)
        exact ⟨hb, mul_nonneg hb (by positivity)⟩
      · refine sums_proj_le (T := T) hn hWn hIJ hI hJ2 hR1 hJp hinj ha hW hcls c ε mh h1 h2
          (by linarith) hMT hrT hRr (hAC #I (card_pos.2 hI) (card_le_card hIJ)) hRP hMX hTX
          hηκ hη1 hR45 (fun g hg => hu g (mem_filter.1 hg).1)
          (fun g hg => hun g (mem_filter.1 hg).1) (fun g hg => hτ g (mem_filter.1 hg).1)
          (fun g hg => ?_) (fun g hg J'' hJ'' => ?_)
        · obtain ⟨hgG, hgI⟩ := mem_filter.1 hg
          have hP := (hIg g (hPJ g hgG)).1
          rw [hgI] at hP
          calc l ^ 2 * ℓ ^ #J * max r₁ r₂ * charProd (J \ I) =
                max r₁ r₂ * l ^ 2 * ℓ ^ #J * charProd (J \ I) := by ring
            _ ≤ _ := le_theta J I hs0 hℓ0 hℓ1
            _ ≤ _ := hP
        · obtain ⟨hgG, hgI⟩ := mem_filter.1 hg
          have hmin := (hIg g (hPJ g hgG)).2
          have hP := (hIg g (hPJ g hgG)).1
          rw [hgI] at hmin hP
          have hlt := lt_of_not_ge (hmin J'' hJ'')
          have hth := theta_le hIJ hJ'' hs0 hℓ0 hℓ1 hp
          have hℓI : ℓ ≤ (100 : ℝ)⁻¹ ^ #I := by
            rw [hℓ]
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_card hIJ)
          have hq0 : 0 ≤ charProd (I \ J'') := prod_nonneg fun _ _ => Nat.cast_nonneg _
          calc (#(pairsAt hK a z₀ W J J'' c ε mh n r₁ r₂ g) : ℝ) ≤
                ℓ * charProd (I \ J'') *
                  (max r₁ r₂ * l ^ 2 * ∏ 𝔭 ∈ J \ I, ℓ * (resChar 𝔭.asIdeal : ℝ)) :=
                hlt.le.trans hth
            _ ≤ ℓ * charProd (I \ J'') * #(pairsAt hK a z₀ W J I c ε mh n r₁ r₂ g) :=
                mul_le_mul_of_nonneg_left hP (mul_nonneg hℓ0.le hq0)
            _ ≤ (100 : ℝ)⁻¹ ^ #I * charProd (I \ J'') * #(pairsAt hK a z₀ W J I c ε mh n r₁ r₂ g) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hℓI hq0)
                  (Nat.cast_nonneg _)
  obtain ⟨hs1, hs2⟩ := hparts
  have hn2 : (0 : ℝ) ≤ n ^ 2 := by positivity
  refine ⟨hs1.trans ?_, hs2.trans ?_⟩
  · calc 2 ^ #J * (2 * Lk * R ^ δ * n ^ 2) = 2 ^ #J * (2 * Lk * R ^ δ) * n ^ 2 := by ring
      _ ≤ X₁ * n ^ 2 := mul_le_mul_of_nonneg_right hX₁ hn2
  · calc 2 ^ #J * (2 * Lk * R ^ δ * n ^ 2 * (2 * n * √T / √R)) =
          2 ^ #J * (2 * Lk * R ^ δ * (2 * √T / √R)) * n ^ 3 := by ring
      _ ≤ X₂ * n ^ 3 := mul_le_mul_of_nonneg_right hX₂ (by positivity)

end Assembly

section Numbers

/-- **The numbers of test 2**: with `L ≥ 4`, `L ≥ 100^{b²}`, `|J| = j ≤ b`, `R ≥ 1` and
`L^{10⁷} ≤ R^κ`, `L^{10⁷+8001} ≤ R^{1/5}`, `L^{1000} ≤ R^{1/25}`, `L^{5001000} ≤ R^{29/100}`
(all from `R ≥ L^A`), the numerical hypotheses of `lineSums_test2` hold with `δ = 1/100` and
`C₁ = 4·2^b`. -/
theorem test2_numbers {L R κ : ℝ} {b j : ℕ} (hL4 : 4 ≤ L) (hLb : (100 : ℝ) ^ (b ^ 2) ≤ L)
    (hjb : j ≤ b) (hR1 : 1 ≤ R) (h1 : L ^ (10000000 : ℕ) ≤ R ^ κ)
    (h2 : L ^ (10008001 : ℕ) ≤ R ^ (1 / 5 : ℝ)) (h3 : L ^ (1000 : ℕ) ≤ R ^ (1 / 25 : ℝ))
    (h4 : L ^ (5001000 : ℕ) ≤ R ^ (29 / 100 : ℝ)) :
    2 * L ^ (1000 : ℕ) ≤ R ^ κ ∧ L ^ (10000000 : ℕ) ≤ R ^ κ ∧
      R ^ (-κ) ≤ (L ^ (-4000 : ℝ)) ^ 2 * ((100 : ℝ)⁻¹ ^ j) ^ j ∧
      R ^ (4 / 5 : ℝ) * L ^ (10000000 : ℕ) ≤
        (L ^ (-4000 : ℝ)) ^ 2 * ((100 : ℝ)⁻¹ ^ j) ^ j * R ∧
      2 * L ^ (1000 : ℕ) ≤ L ^ (10000000 : ℕ) ∧
      4 * L ^ (1000 : ℕ) ≤ (L ^ (-4000 : ℝ)) ^ 2 * ((100 : ℝ)⁻¹ ^ j) ^ j * L ^ (10000000 : ℕ) ∧
      2 ^ j * (2 * L ^ (1000 : ℕ) * R ^ (1 / 100 : ℝ)) ≤ 4 * 2 ^ b * R ^ (1 / 20 : ℝ) ∧
      2 ^ j * (2 * L ^ (1000 : ℕ) * R ^ (1 / 100 : ℝ) * (2 * √(L ^ (10000000 : ℕ)) / √R)) ≤
        4 * 2 ^ b * R ^ (-1 / 5 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hR0 : 0 < R := by linarith
  -- `η = L^{−8000}·100^{−j²} ≥ L^{−8001}`
  have hη : (L ^ (8001 : ℕ))⁻¹ ≤ (L ^ (-4000 : ℝ)) ^ 2 * ((100 : ℝ)⁻¹ ^ j) ^ j := by
    have e : L ^ (8001 : ℕ) = (L ^ (4000 : ℕ)) ^ 2 * L := by ring
    have hl : (L ^ (-4000 : ℝ)) ^ 2 = ((L ^ (4000 : ℕ)) ^ 2)⁻¹ := by
      rw [show (-4000 : ℝ) = -((4000 : ℕ) : ℝ) by norm_num, rpow_neg_natCast' hL0.le, inv_pow]
    have hq : ((100 : ℝ)⁻¹ ^ j) ^ j = ((100 : ℝ) ^ (j * j))⁻¹ := by
      rw [← pow_mul, inv_pow]
    have h100 : (100 : ℝ) ^ (j * j) ≤ L :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by rw [sq]; exact Nat.mul_le_mul hjb hjb)) hLb
    rw [hl, hq, e, mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h100)
      (inv_nonneg.2 (by positivity))
  have hRκ : R ^ (-κ) ≤ (L ^ (8001 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hR0.le]
    exact inv_anti₀ (by positivity) (le_trans (pow_le_pow_right₀ hL1 (by norm_num)) h1)
  have hL1001 : L * L ^ (1000 : ℕ) ≤ L ^ (10000000 : ℕ) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL1 (by norm_num)
  have hMT : 2 * L ^ (1000 : ℕ) ≤ L ^ (10000000 : ℕ) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hL1001
  -- `R^{4/5}T ≤ ηR` from `T L^{8001} ≤ R^{1/5}`
  have hR45 : R ^ (4 / 5 : ℝ) * L ^ (10000000 : ℕ) ≤
      (L ^ (-4000 : ℝ)) ^ 2 * ((100 : ℝ)⁻¹ ^ j) ^ j * R := by
    have k1 : R ^ (4 / 5 : ℝ) * L ^ (10000000 : ℕ) * L ^ (8001 : ℕ) ≤ R := by
      calc R ^ (4 / 5 : ℝ) * L ^ (10000000 : ℕ) * L ^ (8001 : ℕ) =
            R ^ (4 / 5 : ℝ) * L ^ (10008001 : ℕ) := by ring
        _ ≤ R ^ (4 / 5 : ℝ) * R ^ (1 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hR0.le _)
        _ = R := by rw [← Real.rpow_add hR0]; norm_num
    calc R ^ (4 / 5 : ℝ) * L ^ (10000000 : ℕ) =
          R ^ (4 / 5 : ℝ) * L ^ (10000000 : ℕ) * L ^ (8001 : ℕ) * (L ^ (8001 : ℕ))⁻¹ := by
          rw [mul_assoc (R ^ (4 / 5 : ℝ) * L ^ (10000000 : ℕ)), mul_inv_cancel₀ (by positivity),
            mul_one]
      _ ≤ R * (L ^ (8001 : ℕ))⁻¹ := mul_le_mul_of_nonneg_right k1 (by positivity)
      _ ≤ R * ((L ^ (-4000 : ℝ)) ^ 2 * ((100 : ℝ)⁻¹ ^ j) ^ j) :=
          mul_le_mul_of_nonneg_left hη hR0.le
      _ = _ := mul_comm _ _
  -- `4L^{1000} ≤ ηT`
  have hMη : 4 * L ^ (1000 : ℕ) ≤
      (L ^ (-4000 : ℝ)) ^ 2 * ((100 : ℝ)⁻¹ ^ j) ^ j * L ^ (10000000 : ℕ) := by
    calc 4 * L ^ (1000 : ℕ) ≤ L * L ^ (1000 : ℕ) :=
          mul_le_mul_of_nonneg_right hL4 (by positivity)
      _ = L ^ (1001 : ℕ) := by ring
      _ ≤ L ^ (9991999 : ℕ) := pow_le_pow_right₀ hL1 (by norm_num)
      _ = (L ^ (8001 : ℕ))⁻¹ * L ^ (10000000 : ℕ) := by
          rw [show L ^ (10000000 : ℕ) = L ^ (9991999 : ℕ) * L ^ (8001 : ℕ) by ring,
            mul_comm (L ^ (9991999 : ℕ)), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hη (by positivity)
  have h2j : (2 : ℝ) ^ j ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hjb
  -- the two sums
  have hX₁ : 2 ^ j * (2 * L ^ (1000 : ℕ) * R ^ (1 / 100 : ℝ)) ≤ 4 * 2 ^ b * R ^ (1 / 20 : ℝ) := by
    have e : R ^ (1 / 25 : ℝ) * R ^ (1 / 100 : ℝ) = R ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_add hR0]; norm_num
    calc 2 ^ j * (2 * L ^ (1000 : ℕ) * R ^ (1 / 100 : ℝ)) ≤
          2 ^ b * (2 * R ^ (1 / 25 : ℝ) * R ^ (1 / 100 : ℝ)) :=
          mul_le_mul h2j (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num))
            (Real.rpow_nonneg hR0.le _)) (by positivity) (by positivity)
      _ = 2 * 2 ^ b * R ^ (1 / 20 : ℝ) := by rw [← e]; ring
      _ ≤ 4 * 2 ^ b * R ^ (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
            (Real.rpow_nonneg hR0.le _)
  have hX₂ : 2 ^ j * (2 * L ^ (1000 : ℕ) * R ^ (1 / 100 : ℝ) *
      (2 * √(L ^ (10000000 : ℕ)) / √R)) ≤ 4 * 2 ^ b * R ^ (-1 / 5 : ℝ) := by
    have hsT : √(L ^ (10000000 : ℕ)) = L ^ (5000000 : ℕ) := by
      rw [show L ^ (10000000 : ℕ) = (L ^ (5000000 : ℕ)) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    have hsR : √R = R ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow R
    have e : R ^ (29 / 100 : ℝ) * R ^ (1 / 100 : ℝ) / R ^ (1 / 2 : ℝ) = R ^ (-1 / 5 : ℝ) := by
      rw [← Real.rpow_add hR0, ← Real.rpow_sub hR0]; norm_num
    rw [hsT, hsR]
    calc 2 ^ j * (2 * L ^ (1000 : ℕ) * R ^ (1 / 100 : ℝ) *
          (2 * L ^ (5000000 : ℕ) / R ^ (1 / 2 : ℝ))) =
          2 ^ j * 4 * L ^ (5001000 : ℕ) * (R ^ (1 / 100 : ℝ) / R ^ (1 / 2 : ℝ)) := by ring
      _ ≤ 2 ^ b * 4 * R ^ (29 / 100 : ℝ) * (R ^ (1 / 100 : ℝ) / R ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right h2j (by norm_num)) h4
            (by positivity) (by positivity)) (by positivity)
      _ = 4 * 2 ^ b * (R ^ (29 / 100 : ℝ) * R ^ (1 / 100 : ℝ) / R ^ (1 / 2 : ℝ)) := by ring
      _ = 4 * 2 ^ b * R ^ (-1 / 5 : ℝ) := by rw [e]
  exact ⟨hMT.trans h1, h1, hRκ.trans hη, hR45, hMT, hMη, hX₁, hX₂⟩

end Numbers

/-- **The map count of test 2 of Section 15.2 from Lemma 14.1** (the statement
`AffineCorrelations`): `δ = 1/100`; `κ` the least of the loss exponents and `P₀` the largest of
the starts of Lemma 14.1 for `m ≤ b` primes; `A ≥ max(6·10⁷, 10⁷/κ)`, `C₁ = 4·2^b`, and `n` so
large that `log 2n ≥ max(4, 100^{b²}, 1, P₀)`. -/
theorem mapCounts2_of_affine (hAC : AffineCorrelations) : MapCounts2 := by
  intro Cd b _
  choose κf hκf P₀f hP₀f using fun m : ℕ => hAC m (1 / 100) (by norm_num)
  obtain ⟨m₀, -, hm₀⟩ := (range (b + 1)).exists_min_image κf ⟨0, mem_range.2 b.succ_pos⟩
  obtain ⟨m₁, -, hm₁⟩ := (range (b + 1)).exists_max_image P₀f ⟨0, mem_range.2 b.succ_pos⟩
  have hκ0 : 0 < κf m₀ := hκf m₀
  refine ⟨max 60000000 (10000000 / κf m₀), fun A hA => ?_⟩
  have hA6 : (60000000 : ℝ) ≤ A := le_trans (le_max_left _ _) hA
  have hAκ : (10000000 : ℝ) ≤ A * κf m₀ := by
    have h := le_trans (le_max_right _ _) hA
    rwa [div_le_iff₀ hκ0] at h
  have hA0 : 0 ≤ A := by linarith
  have hLt : Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hLt.eventually (eventually_ge_atTop
    (max (max 4 ((100 : ℝ) ^ (b ^ 2))) (max 1 (P₀f m₁)))))
  refine ⟨4 * 2 ^ b, max n₁ 1, ?_⟩
  intro K _ P hP hK _ Λ _ a z₀ P₀ hP₀P _ ha hint _ W hWP₀ i J hJΛ hiv hJ2 hJb hinj hsub hfail c
  have hLbig := hn₁ #P (le_trans (le_max_left _ _) hP)
  have hn : 0 < #P := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hP)
  have hL4 : 4 ≤ Real.log (2 * (#P : ℝ)) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLbig
  have hLb : (100 : ℝ) ^ (b ^ 2) ≤ Real.log (2 * (#P : ℝ)) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLbig
  have hLP : max 1 (P₀f m₁) ≤ Real.log (2 * (#P : ℝ)) := le_trans (le_max_right _ _) hLbig
  have hL1 : 1 ≤ Real.log (2 * (#P : ℝ)) := by linarith
  have hRL : Real.log (2 * (#P : ℝ)) ≤ ivStart #P A i := by
    have h := pow_le_ivStart_rpow (k := 1) (s := 1) hA0 hL1 (by norm_num)
      (by push_cast; linarith) i
    rwa [pow_one, Real.rpow_one] at h
  have hR1 : 1 ≤ ivStart #P A i := hL1.trans hRL
  have hJp : ∀ 𝔭 ∈ J, ivStart #P A i ≤ resChar 𝔭.asIdeal ∧
      (resChar 𝔭.asIdeal : ℝ) ≤ ivStart #P A i ^ (11 / 10 : ℝ) := by
    intro 𝔭 h𝔭
    obtain ⟨h1, h2, -⟩ := hiv 𝔭 h𝔭
    rw [ivStart_succ] at h2
    exact ⟨h1, h2.le⟩
  have hAC' : ∀ m, 1 ≤ m → m ≤ #J → AffCorrAt m (1 / 100) (κf m₀) (max 1 (P₀f m₁)) :=
    fun m _ hm => (hP₀f m).mono (hm₀ m (mem_range.2 (by omega)))
      ((hm₁ m (mem_range.2 (by omega))).trans (le_max_right _ _)) (le_max_left _ _)
  have h1 := pow_le_ivStart_rpow (k := 10000000) (s := κf m₀) hA0 hL1 hκ0.le
    (by push_cast; linarith) i
  have h2 := pow_le_ivStart_rpow (k := 10008001) (s := 1 / 5) hA0 hL1 (by norm_num)
    (by push_cast; linarith) i
  have h3 := pow_le_ivStart_rpow (k := 1000) (s := 1 / 25) hA0 hL1 (by norm_num)
    (by push_cast; linarith) i
  have h4 := pow_le_ivStart_rpow (k := 5001000) (s := 29 / 100) hA0 hL1 (by norm_num)
    (by push_cast; linarith) i
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := test2_numbers hL4 hLb hJb hR1 h1 h2 h3 h4
  have hK₁ : 0 < kStar #P :=
    mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hn)) (pow_pos (bigF_pos _) 50)
  exact lineSums_test2 hWP₀ hn ((card_le_card hWP₀).trans (card_le_card hP₀P)) hJ2 hR1 hJp hinj
    (fun 𝔭 h𝔭 => ha 𝔭 (hJΛ h𝔭)) (fun x hx 𝔭 h𝔭 => hint x hx 𝔭 (hJΛ h𝔭)) hsub hfail c hAC'
    (hLP.trans hRL) hL1 e1 e2 e3 e4 e5 e6 hK₁ e7 e8

/-- **The map counts of tests 2 and 3** from Lemma 14.1 and the theorem of Murphy, Petridis,
Pham, Rudnev and Stevens. -/
theorem mapCounts23_of_affine (hM : MurphyEtAl) (hA : AffineCorrelations) : MapCounts23 :=
  mapCounts23_of_mpprs hM (mapCounts2_of_affine hA)

/-- **The map counts of Section 15.2** from the theorems of Stevens and de Zeeuw and of Murphy,
Petridis, Pham, Rudnev and Stevens and Lemma 14.1. -/
theorem mapCounts_of_affine (hS : StevensDeZeeuw) (hM : MurphyEtAl) (hA : AffineCorrelations) :
    MapCounts :=
  mapCounts_of_mpprs hS hM (mapCounts2_of_affine hA)

/-- **The incidence bound (15.4)** from the theorems of Stevens and de Zeeuw and of Murphy,
Petridis, Pham, Rudnev and Stevens and Lemma 14.1. -/
theorem testIncidences_of_affine (hS : StevensDeZeeuw) (hM : MurphyEtAl)
    (hA : AffineCorrelations) : TestIncidences :=
  testIncidences_of_mpprs hS hM (mapCounts2_of_affine hA)

/-- **Proposition 15.1 as Section 16 uses it** from Propositions 10.1, 13.1, the theorems of
Stevens and de Zeeuw and of Murphy, Petridis, Pham, Rudnev and Stevens and Lemma 14.1. -/
theorem largeResidueClasses_of_affine (hN : NormalizedSet) (hS : StevensDeZeeuw)
    (hM : MurphyEtAl) (hA : AffineCorrelations) : LargeResidueClasses :=
  largeResidueClasses_of_mpprs hN hS hM (mapCounts2_of_affine hA)

/-- **Proposition 16.1** from Propositions 10.1, 13.1, the theorems of Stevens and de Zeeuw and of
Murphy, Petridis, Pham, Rudnev and Stevens and Lemma 14.1. -/
theorem largeCharacteristics_of_affine (hN : NormalizedSet) (hS : StevensDeZeeuw)
    (hM : MurphyEtAl) (hA : AffineCorrelations) : LargeCharacteristics :=
  largeCharacteristics_of_mpprs hN hS hM (mapCounts2_of_affine hA)

/-- **Proposition 18.1** from Propositions 10.1, 13.1, the theorems of Stevens and de Zeeuw and of
Murphy, Petridis, Pham, Rudnev and Stevens, Lemma 14.1 and the joint test (12.1). -/
theorem smallDifferenceSets_of_affine (hN : NormalizedSet) (hS : StevensDeZeeuw)
    (hM : MurphyEtAl) (hA : AffineCorrelations) (hJT : JointTest) : SmallDifferenceSets :=
  smallDifferenceSets_of_mpprs hN hS hM (mapCounts2_of_affine hA) hJT

end ArithmeticRigidity.AssertionB
