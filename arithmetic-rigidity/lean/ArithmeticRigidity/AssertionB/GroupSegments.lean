/-
One group of the proof of Proposition 16.1 of Price's manuscript (Hexagon 2612.03581v1).

Section 16, proof of Proposition 16.1: "Work separately for each `j` with segments thus beginning
in `U_j`, so their second points belong to `V = U_{≥j}`. Use the active places for this `j`.
Exclude all double agreements at active places, costing `O(n²L^{−98})` segments by the first
estimate above. The total number of hits at active places, counting places, is
`O(n²L^{C+ζ} log L)` by the single-coordinate bounds. Remove segments with more than `L^{C+10}`
such hits. On intervals with `R ≤ n^{1/(2b)}`, use (16.1) with `s = b/2`, since the products are
at most `n^{1.1/4}`. Exclude `J > L^{2ζ}`, at cost `O_θ(n²L^{−20})` per interval by the choice of
`b`. In these intervals combined at most `O(WL^{3ζ})` active places are hit on each remaining
segment."

"Such a selected motion is unit at all inactive places. ... Also, at active places in any interval
with start `R' > n^{1/(2b)}`, the motion is nonunit over fewer than `b` distinct rational primes in
that interval. ... Choose the reference segment per squared length within group `j` after the
preceding segment restrictions, as in §10.9. ... At every unit place its two normalized orders are
preserved, after one global interchange for a reversing motion. At a nonunit place a hit is
necessary by the forced input residue. The list of active places hit is fixed at each length, of
size at most `L^{C+10}`. By the interval estimates, relative to either global order, changes are
needed in only `O_b(WL^{3ζ})` positions. Each has at most the two allocations indicated above.
Including the choice of positions, the log number of vectors per length is `O_b(W²L^{3ζ})`."

THIS FILE (Claude), for one group, with the numbers of the manuscript left as parameters:
* `remSegs`: the segments that remain after the segment exclusions: no double agreement at an
  active place, at most `T` hits at active places, at most `X` hit primes in each interval of a
  set `sm` (the intervals with `R ≤ n^{1/(2b)}`), not on a rich line.
* `card_sdiff_remSegs_le`: the cost of these exclusions.
* `nonunit_places`: a selected in-order motion from a remaining segment `ρ` is a unit at the
  inactive places; its nonunit places are hit places of `ρ`, and there are at most
  `#intervals · [K : ℚ] · (X + b)` of them.
* `exists_group_good`: the good segments of the group, all but the cost of the exclusions and
  `√(D · (excluded comparisons))` of the segments, have at most `2(2T + 1)^m` order vectors per
  length, `m = #intervals · [K : ℚ] · (X + b)`.
-/
import ArithmeticRigidity.AssertionB.ReferenceSegments

open Finset Module NumberField IsDedekindDomain
open scoped WithZero

namespace ArithmeticRigidity.AssertionB

section Group

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

variable (hK a) in
/-- The remaining segments of a group (Section 16): the segments of `Seg` with no double agreement
at the active places `Act`, at most `T` hits at active places, at most `X` hit primes in each
interval `i ∈ sm` (with the places `Fi i`), and not on a rich line (`Rich`). -/
noncomputable def remSegs {ι : Type*} (Seg : Finset (K × K))
    (Act : Finset (HeightOneSpectrum (𝓞 K))) (T : ℝ) (sm : Finset ι)
    (Fi : ι → Finset (HeightOneSpectrum (𝓞 K))) (X : ℕ) (Rich : K × K → Prop)
    [DecidablePred Rich] : Finset (K × K) :=
  Seg.filter fun q => (∀ 𝔭 ∈ Act, ¬ DblAt hK a 𝔭 q) ∧ (#(hitPlaces hK a Act q) : ℝ) ≤ T ∧
    (∀ i ∈ sm, #(hitPrimes hK a (Fi i) q) ≤ X) ∧ ¬ Rich q

theorem mem_remSegs {ι : Type*} {Seg : Finset (K × K)} {Act : Finset (HeightOneSpectrum (𝓞 K))}
    {T : ℝ} {sm : Finset ι} {Fi : ι → Finset (HeightOneSpectrum (𝓞 K))} {X : ℕ}
    {Rich : K × K → Prop} [DecidablePred Rich] {q : K × K} :
    q ∈ remSegs hK a Seg Act T sm Fi X Rich ↔ q ∈ Seg ∧ (∀ 𝔭 ∈ Act, ¬ DblAt hK a 𝔭 q) ∧
      (#(hitPlaces hK a Act q) : ℝ) ≤ T ∧ (∀ i ∈ sm, #(hitPrimes hK a (Fi i) q) ≤ X) ∧
        ¬ Rich q := by
  rw [remSegs, mem_filter]

/-- **The segment exclusions of a group** (Section 16): with the classes of the points of `G`
in `V` bounded as in Proposition 15.1 (double agreements by `βd`, single coordinates by `βs`,
(15.1) in the intervals of `sm`), the segments of `Seg ⊆ G × V` that do not remain number at most
`|G| ∑ βd + 2|G| ∑ βs/T + ∑_{i ∈ sm} |G| β (2 ∑ 1/p)^s/C(X + 1, s) + #(rich segments)`. -/
theorem card_sdiff_remSegs_le {ι : Type*} {G V : Finset K} {Seg : Finset (K × K)}
    (hSeg : Seg ⊆ G ×ˢ V) {Act : Finset (HeightOneSpectrum (𝓞 K))}
    {βd βs : HeightOneSpectrum (𝓞 K) → ℝ}
    (hdbl : ∀ 𝔭 ∈ Act, ∀ x ∈ G, (#(V.filter fun y => DblAt hK a 𝔭 (x, y)) : ℝ) ≤ βd 𝔭)
    (hsing : ∀ 𝔭 ∈ Act, ∀ c : Fin 2, ∀ x ∈ G,
      (#(V.filter fun y => SameRes hK a 𝔭 c x y) : ℝ) ≤ βs 𝔭)
    {T : ℝ} (hT : 0 < T) {sm : Finset ι} {Fi : ι → Finset (HeightOneSpectrum (𝓞 K))} {s : ℕ}
    {β : ℝ} (hβ : 0 ≤ β)
    (h151 : ∀ i ∈ sm, ∀ J ⊆ Fi i, #J = s →
      Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J →
      ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2, ∀ x ∈ G,
        (#(V.filter fun y => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x y) : ℝ) ≤
          β / ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ))
    {X : ℕ} (hsX : s ≤ X + 1) (Rich : K × K → Prop) [DecidablePred Rich] :
    (#(Seg \ remSegs hK a Seg Act T sm Fi X Rich) : ℝ) ≤
      #G * ∑ 𝔭 ∈ Act, βd 𝔭 + 2 * #G * (∑ 𝔭 ∈ Act, βs 𝔭) / T +
        ∑ i ∈ sm, #G * β * (2 * ∑ 𝔭 ∈ Fi i, (resChar 𝔭.asIdeal : ℝ)⁻¹) ^ s /
          ((X + 1).choose s : ℝ) +
        #(Seg.filter Rich) := by
  classical
  obtain ⟨S₁, hS₁⟩ : ∃ S : Finset (K × K),
      S = (G ×ˢ V).filter fun q => ∃ 𝔭 ∈ Act, DblAt hK a 𝔭 q := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S : Finset (K × K),
      S = Seg.filter fun q => T < #(hitPlaces hK a Act q) := ⟨_, rfl⟩
  obtain ⟨S₃, hS₃⟩ : ∃ S : Finset (K × K),
      S = sm.biUnion fun i => Seg.filter fun q => X < #(hitPrimes hK a (Fi i) q) := ⟨_, rfl⟩
  obtain ⟨S₄, hS₄⟩ : ∃ S : Finset (K × K), S = Seg.filter Rich := ⟨_, rfl⟩
  have hsub : Seg \ remSegs hK a Seg Act T sm Fi X Rich ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
    intro q hq
    obtain ⟨hqS, hqR⟩ := mem_sdiff.1 hq
    rw [mem_remSegs] at hqR
    by_cases h1 : ∃ 𝔭 ∈ Act, DblAt hK a 𝔭 q
    · refine mem_union_left _ (mem_union_left _ (mem_union_left _ ?_))
      rw [hS₁]
      exact mem_filter.2 ⟨hSeg hqS, h1⟩
    by_cases h2 : T < #(hitPlaces hK a Act q)
    · refine mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))
      rw [hS₂]
      exact mem_filter.2 ⟨hqS, h2⟩
    by_cases h3 : ∃ i ∈ sm, X < #(hitPrimes hK a (Fi i) q)
    · refine mem_union_left _ (mem_union_right _ ?_)
      obtain ⟨i, hi, hX⟩ := h3
      rw [hS₃]
      exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨hqS, hX⟩⟩
    · refine mem_union_right _ ?_
      rw [hS₄]
      refine mem_filter.2 ⟨hqS, ?_⟩
      by_contra h4
      push Not at h1 h2 h3
      exact hqR ⟨hqS, h1, h2, h3, h4⟩
  have c1 : (#S₁ : ℝ) ≤ #G * ∑ 𝔭 ∈ Act, βd 𝔭 := by
    rw [hS₁]
    exact card_dbl_le hdbl
  have c2 : (#S₂ : ℝ) ≤ 2 * #G * (∑ 𝔭 ∈ Act, βs 𝔭) / T := by
    rw [hS₂]
    exact card_many_hits_le hSeg hsing hT
  have c3 : (#S₃ : ℝ) ≤ ∑ i ∈ sm, #G * β * (2 * ∑ 𝔭 ∈ Fi i, (resChar 𝔭.asIdeal : ℝ)⁻¹) ^ s /
      ((X + 1).choose s : ℝ) := by
    rw [hS₃]
    have hpos : (0 : ℝ) < ((X + 1).choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsX
    calc (#(sm.biUnion fun i => Seg.filter fun q => X < #(hitPrimes hK a (Fi i) q)) : ℝ)
        ≤ ∑ i ∈ sm, (#(Seg.filter fun q => X < #(hitPrimes hK a (Fi i) q)) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ _ := sum_le_sum fun i hi => by
          rw [le_div_iff₀ hpos]
          exact card_many_primes_le hSeg hβ (h151 i hi) X
  have c4 : (#S₄ : ℝ) = #(Seg.filter Rich) := by rw [hS₄]
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have hcard' : (#(Seg \ remSegs hK a Seg Act T sm Fi X Rich) : ℝ) ≤
      #S₁ + #S₂ + #S₃ + #S₄ := by exact_mod_cast hcard
  linarith

/-- **The nonunit places of a selected motion** (Section 16: "Such a selected motion is unit at
all inactive places ... at active places in any interval with start `R' > n^{1/(2b)}`, the motion
is nonunit over fewer than `b` distinct rational primes in that interval ... At a nonunit place a
hit is necessary by the forced input residue"): let `(ρ, σ)` be a comparison of segments of equal
length with ends in `Q`, `ρ` remaining, whose in-order motion of orientation `ε` is selected, so
that it has more than `max(K₁/φ₁, K₂/φ₂)` matches in `G`. If at each inactive place the single
coordinate classes of the points of `G` in `U'` are smaller than that (`hS1`), and in each
interval not in `sm` the joint classes of (15.1) over `b` places with distinct primes are too
(`hS3`), then the nonunit places of the motion are hit places of `ρ` at active places, and there
are at most `#ivs · [K : ℚ] · (X + b)` of them. -/
theorem nonunit_places {ι : Type*} {Λ : Finset (HeightOneSpectrum (𝓞 K))}
    (ha : ∀ 𝔭 ∈ Λ, ∀ c, a 𝔭 c ≠ 0) {Q G U' V : Finset K} (hGQ : G ⊆ Q) (hGU : G ⊆ U')
    (hGV : G ⊆ V) (hQ : ∀ x ∈ Q, ∀ 𝔭 ∈ Λ, ∀ c, NInt hK a z₀ 𝔭 c x) {Seg : Finset (K × K)}
    {Act : Finset (HeightOneSpectrum (𝓞 K))} (hAct : Act ⊆ Λ) {T : ℝ} {ivs sm : Finset ι}
    {Fi : ι → Finset (HeightOneSpectrum (𝓞 K))} (hFi : ∀ i ∈ ivs, Fi i ⊆ Act)
    (hActiv : ∀ 𝔭 ∈ Act, ∃ i ∈ ivs, 𝔭 ∈ Fi i) {X : ℕ} {Rich : K × K → Prop}
    [DecidablePred Rich] {K₁ K₂ φ₁ φ₂ : ℝ} (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) {b : ℕ}
    (hS1 : ∀ 𝔭 ∈ Λ, 𝔭 ∉ Act → ∃ B : ℝ, 0 ≤ B ∧ B < max (K₁ / φ₁) (K₂ / φ₂) ∧
      ∀ c : Fin 2, ∀ x ∈ G, (#(U'.filter fun y => SameRes hK a 𝔭 c x y) : ℝ) ≤ B)
    (hS3 : ∀ i ∈ ivs, i ∉ sm → ∃ B : ℝ, 0 ≤ B ∧ B < max (K₁ / φ₁) (K₂ / φ₂) ∧
      ∀ J ⊆ Fi i, #J = b → Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J →
        ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2, ∀ x ∈ G,
          (#(V.filter fun y => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x y) : ℝ) ≤ B)
    {ρ σ : K × K} (hρ : ρ ∈ remSegs hK a Seg Act T sm Fi X Rich) (hρ12 : ρ.1 ≠ ρ.2)
    (hlen : ‖(ρ.1 : ℂ) - ρ.2‖ = ‖(σ.1 : ℂ) - σ.2‖) (hρQ : ρ.1 ∈ Q ∧ ρ.2 ∈ Q)
    (hσQ : σ.1 ∈ Q ∧ σ.2 ∈ Q) {ε : Fin 2}
    (hsel : SelMot hK Q G K₁ K₂ φ₁ φ₂ ε (omotion hK ε (ρ, σ))) :
    (∀ 𝔭 ∈ Λ, ¬ OUnit a 𝔭 ε (omotion hK ε (ρ, σ)).1 → 𝔭 ∈ hitPlaces hK a Act ρ) ∧
      #(Λ.filter fun 𝔭 => ¬ OUnit a 𝔭 ε (omotion hK ε (ρ, σ)).1) ≤
        #ivs * (finrank ℚ K * (X + b)) := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : K × K, g = omotion hK ε (ρ, σ) := ⟨_, rfl⟩
  rw [← hg] at hsel ⊢
  have hu : ‖(g.1 : ℂ)‖ = 1 := by
    rw [hg]
    exact norm_omotion (q := (ρ, σ)) ε hρ12 hlen
  have hl : max (K₁ / φ₁) (K₂ / φ₂) < #(omatch hK G ε (g.1, g.2)) := by
    obtain ⟨h1, h2, h3, h4⟩ := hsel
    refine max_lt ((div_lt_div_of_pos_right h1 hφ₁).trans h2)
      ((div_lt_div_of_pos_right h3 hφ₂).trans h4)
  have hQ' : ∀ 𝔭 ∈ Λ, ∀ x ∈ Q, ∀ c, NInt hK a z₀ 𝔭 c x := fun 𝔭 h𝔭 x hx c => hQ x hx 𝔭 h𝔭 c
  -- inactive places are units
  have hunit : ∀ 𝔭 ∈ Λ, 𝔭 ∉ Act → OUnit a 𝔭 ε g.1 := by
    intro 𝔭 h𝔭 hna
    obtain ⟨B, hB0, hBl, hcls⟩ := hS1 𝔭 h𝔭 hna
    exact oUnit_of_small_classes (ha 𝔭 h𝔭) hu hGQ hGU (hQ' 𝔭 h𝔭) hB0 hcls (hBl.trans hl)
  have hhit : ∀ 𝔭 ∈ Λ, ¬ OUnit a 𝔭 ε g.1 → 𝔭 ∈ hitPlaces hK a Act ρ := by
    intro 𝔭 h𝔭 hnu
    have hA : 𝔭 ∈ Act := by
      by_contra hna
      exact hnu (hunit 𝔭 h𝔭 hna)
    have hnu' : ¬ OUnit a 𝔭 ε (omotion hK ε (ρ, σ)).1 := by rw [← hg]; exact hnu
    exact mem_filter.2 ⟨hA, hitAt_of_not_oUnit (ha 𝔭 h𝔭) hρ12 hlen hρQ hσQ (hQ' 𝔭 h𝔭) hnu'⟩
  refine ⟨hhit, ?_⟩
  -- the count, interval by interval
  have hper : ∀ i ∈ ivs,
      #((Fi i).filter fun 𝔭 => ¬ OUnit a 𝔭 ε g.1) ≤ finrank ℚ K * (X + b) := by
    intro i hi
    refine (card_places_le_finrank_mul _).trans (Nat.mul_le_mul_left _ ?_)
    by_cases hsm : i ∈ sm
    · have hsub : ((Fi i).filter fun 𝔭 => ¬ OUnit a 𝔭 ε g.1).image
          (fun 𝔭 => resChar 𝔭.asIdeal) ⊆ hitPrimes hK a (Fi i) ρ := by
        intro p hp
        obtain ⟨𝔭, h𝔭, rfl⟩ := mem_image.1 hp
        obtain ⟨h𝔭F, hnu⟩ := mem_filter.1 h𝔭
        have h𝔭Λ : 𝔭 ∈ Λ := hAct (hFi i hi h𝔭F)
        have hh := (mem_filter.1 (hhit 𝔭 h𝔭Λ hnu)).2
        exact mem_image.2 ⟨𝔭, mem_filter.2 ⟨h𝔭F, hh⟩, rfl⟩
      have hX := (mem_remSegs.1 hρ).2.2.2.1 i hsm
      exact (card_le_card hsub).trans (hX.trans (Nat.le_add_right _ _))
    · obtain ⟨B, hB0, hBl, hcls⟩ := hS3 i hi hsm
      have hlt := card_nonunit_primes_lt (T := (Fi i).filter fun 𝔭 => ¬ OUnit a 𝔭 ε g.1)
        (fun 𝔭 h𝔭 => ha 𝔭 (hAct (hFi i hi (mem_filter.1 h𝔭).1))) hu
        (fun 𝔭 h𝔭 => (mem_filter.1 h𝔭).2) hGQ hGV
        (fun x hx 𝔭 h𝔭 c => hQ x hx 𝔭 (hAct (hFi i hi (mem_filter.1 h𝔭).1)) c) hB0
        (fun J hJ hJb hJinj c x hx => hcls J (hJ.trans (filter_subset _ _)) hJb hJinj c x hx)
        (t := g.2) (hBl.trans hl)
      omega
  have hsub : Λ.filter (fun 𝔭 => ¬ OUnit a 𝔭 ε g.1) ⊆
      ivs.biUnion fun i => (Fi i).filter fun 𝔭 => ¬ OUnit a 𝔭 ε g.1 := by
    intro 𝔭 h𝔭
    obtain ⟨h𝔭Λ, hnu⟩ := mem_filter.1 h𝔭
    have hA : 𝔭 ∈ Act := (mem_filter.1 (hhit 𝔭 h𝔭Λ hnu)).1
    obtain ⟨i, hi, h𝔭i⟩ := hActiv 𝔭 hA
    exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨h𝔭i, hnu⟩⟩
  calc #(Λ.filter fun 𝔭 => ¬ OUnit a 𝔭 ε g.1)
      ≤ #(ivs.biUnion fun i => (Fi i).filter fun 𝔭 => ¬ OUnit a 𝔭 ε g.1) := card_le_card hsub
    _ ≤ ∑ i ∈ ivs, #((Fi i).filter fun 𝔭 => ¬ OUnit a 𝔭 ε g.1) := card_biUnion_le
    _ ≤ ∑ _i ∈ ivs, finrank ℚ K * (X + b) := sum_le_sum hper
    _ = #ivs * (finrank ℚ K * (X + b)) := by rw [sum_const, smul_eq_mul]

/-- **The good segments of a group** (Section 16): under the hypotheses of `nonunit_places`, if
at most `W` segments of `Seg` do not remain, the lengths of the segments of `Q` number at most `D`,
and the comparisons are bounded as in `card_unselected_le` (at most `Z` of the comparisons of
segments of `Q` off rich lines have both in-order multiplicities at most `K₁` (Section 10.9), and
`∑ l_g² ≤ Y` over motions with `K₁ < k_g ≤ K₂` ((15.2))), then all segments of `Seg` but
`W + √(D (Z + 2(Γ/φ₁ + √(YΓ) + Γ/φ₂)))`, `Γ = 8C|Q|³(4 + 6 log |Q|)`, are good, and the order
vectors of the good segments of each length take at most `2(2T + 1)^m` values on `Λ`,
`m = #ivs · [K : ℚ] · (X + b)`. -/
theorem exists_group_good {ι : Type*} {Λ : Finset (HeightOneSpectrum (𝓞 K))}
    (ha : ∀ 𝔭 ∈ Λ, ∀ c, a 𝔭 c ≠ 0) {Q G U' V : Finset K} (hGQ : G ⊆ Q) (hGU : G ⊆ U')
    (hGV : G ⊆ V) (hVQ : V ⊆ Q) (hQ : ∀ x ∈ Q, ∀ 𝔭 ∈ Λ, ∀ c, NInt hK a z₀ 𝔭 c x)
    {Seg : Finset (K × K)} (hSeg : ∀ q ∈ Seg, q.1 ∈ G ∧ q.2 ∈ V ∧ q.1 ≠ q.2)
    {Act : Finset (HeightOneSpectrum (𝓞 K))} (hAct : Act ⊆ Λ) {T : ℝ} (hT : 0 ≤ T)
    {ivs sm : Finset ι} {Fi : ι → Finset (HeightOneSpectrum (𝓞 K))}
    (hFi : ∀ i ∈ ivs, Fi i ⊆ Act) (hActiv : ∀ 𝔭 ∈ Act, ∃ i ∈ ivs, 𝔭 ∈ Fi i) {X : ℕ}
    {Rich : K × K → Prop} [DecidablePred Rich] {W : ℝ}
    (hloss : (#(Seg \ remSegs hK a Seg Act T sm Fi X Rich) : ℝ) ≤ W)
    {C K₁ K₂ φ₁ φ₂ Y Z D : ℝ} (hC : 0 ≤ C) (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C)
    (hK₁ : 2 ≤ K₁) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hY : 0 ≤ Y)
    (h152 : ∀ (ε : Fin 2) (M : Finset (K × K)), (∀ g ∈ M, ‖(g.1 : ℂ)‖ = 1 ∧
      K₁ < #(omatch hK Q ε g) ∧ (#(omatch hK Q ε g) : ℝ) ≤ K₂) →
      ∑ g ∈ M, (#(omatch hK G ε g) : ℝ) ^ 2 ≤ Y)
    (h109 : (#((cmpBetween Q.offDiag Q.offDiag).filter fun q => ¬ Rich q.1 ∧
      (#(omatch hK Q 0 (omotion hK 0 q)) : ℝ) ≤ K₁ ∧
      (#(omatch hK Q 1 (omotion hK 1 q)) : ℝ) ≤ K₁) : ℝ) ≤ Z)
    (hD : (#(Q.offDiag.image fun σ : K × K => ‖(σ.1 : ℂ) - σ.2‖) : ℝ) ≤ D) {b : ℕ}
    (hS1 : ∀ 𝔭 ∈ Λ, 𝔭 ∉ Act → ∃ B : ℝ, 0 ≤ B ∧ B < max (K₁ / φ₁) (K₂ / φ₂) ∧
      ∀ c : Fin 2, ∀ x ∈ G, (#(U'.filter fun y => SameRes hK a 𝔭 c x y) : ℝ) ≤ B)
    (hS3 : ∀ i ∈ ivs, i ∉ sm → ∃ B : ℝ, 0 ≤ B ∧ B < max (K₁ / φ₁) (K₂ / φ₂) ∧
      ∀ J ⊆ Fi i, #J = b → Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J →
        ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2, ∀ x ∈ G,
          (#(V.filter fun y => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x y) : ℝ) ≤ B) :
    ∃ Good ⊆ Seg, (#(Seg \ Good) : ℝ) ≤ W + Real.sqrt (D * (Z +
        2 * (8 * C * (#Q : ℝ) ^ 3 * (4 + 6 * Real.log #Q) / φ₁ +
          Real.sqrt (Y * (8 * C * (#Q : ℝ) ^ 3 * (4 + 6 * Real.log #Q))) +
          8 * C * (#Q : ℝ) ^ 3 * (4 + 6 * Real.log #Q) / φ₂))) ∧
      ∀ r : ℝ, (#((Good.filter fun σ => ‖(σ.1 : ℂ) - σ.2‖ = r).image
          fun σ (𝔭 : Λ) => orderVector K (σ.2 - σ.1) 𝔭) : ℝ) ≤
        2 * (2 * T + 1) ^ (#ivs * (finrank ℚ K * (X + b))) := by
  classical
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ, Γ = 8 * C * (#Q : ℝ) ^ 3 * (4 + 6 * Real.log #Q) := ⟨_, rfl⟩
  rw [← hΓ]
  obtain ⟨Rem, hRem⟩ : ∃ R : Finset (K × K), R = remSegs hK a Seg Act T sm Fi X Rich :=
    ⟨_, rfl⟩
  rw [← hRem] at hloss
  have hmemR : ∀ q ∈ Rem, q ∈ Seg ∧ (∀ 𝔭 ∈ Act, ¬ DblAt hK a 𝔭 q) ∧
      (#(hitPlaces hK a Act q) : ℝ) ≤ T ∧ (∀ i ∈ sm, #(hitPrimes hK a (Fi i) q) ≤ X) ∧
        ¬ Rich q := fun q hq => by rw [hRem] at hq; exact mem_remSegs.1 hq
  have hE : ∀ e ∈ Rem, e.1 ∈ G ∧ e.2 ∈ Q ∧ e.1 ≠ e.2 := fun e he => by
    obtain ⟨h1, h2, h3⟩ := hSeg e (hmemR e he).1
    exact ⟨h1, hVQ h2, h3⟩
  have hoff : ∀ e ∈ Rem, e ∈ Q.offDiag := fun e he => by
    obtain ⟨h1, h2, h3⟩ := hE e he
    exact mem_offDiag.2 ⟨hGQ h1, h2, h3⟩
  -- the excluded comparisons within the remaining segments
  have h109' : (#((cmpBetween Rem Rem).filter fun q =>
      (#(omatch hK Q 0 (omotion hK 0 q)) : ℝ) ≤ K₁ ∧
      (#(omatch hK Q 1 (omotion hK 1 q)) : ℝ) ≤ K₁) : ℝ) ≤ Z := by
    refine le_trans ?_ h109
    have hsub : ((cmpBetween Rem Rem).filter fun q =>
        (#(omatch hK Q 0 (omotion hK 0 q)) : ℝ) ≤ K₁ ∧
        (#(omatch hK Q 1 (omotion hK 1 q)) : ℝ) ≤ K₁) ⊆
        (cmpBetween Q.offDiag Q.offDiag).filter fun q => ¬ Rich q.1 ∧
          (#(omatch hK Q 0 (omotion hK 0 q)) : ℝ) ≤ K₁ ∧
          (#(omatch hK Q 1 (omotion hK 1 q)) : ℝ) ≤ K₁ := by
      intro q hq
      obtain ⟨hq, h0, h1⟩ := mem_filter.1 hq
      obtain ⟨hq1, hq2, hql⟩ := mem_cmpBetween.1 hq
      exact mem_filter.2 ⟨mem_cmpBetween.2 ⟨hoff _ hq1, hoff _ hq2, hql⟩,
        (hmemR _ hq1).2.2.2.2, h0, h1⟩
    exact_mod_cast card_le_card hsub
  have hunsel := card_unselected_le (hK := hK) hE hC hGK hK₁ hφ₁ hφ₂ hY h152 h109'
  rw [← hΓ] at hunsel
  -- the references
  obtain ⟨len, hlen⟩ : ∃ len : K × K → ℝ, len = fun σ => ‖(σ.1 : ℂ) - σ.2‖ := ⟨_, rfl⟩
  obtain ⟨Exc, hExc⟩ : ∃ Exc : K × K → K × K → Prop,
      Exc = fun ρ σ => ¬ ∃ ε, SelMot hK Q G K₁ K₂ φ₁ φ₂ ε (omotion hK ε (ρ, σ)) := ⟨_, rfl⟩
  have : Nonempty (K × K) := ⟨(0, 0)⟩
  obtain ⟨ρ, hρE, hρb⟩ := exists_refs Rem len Exc
  have hexc : (#((Rem ×ˢ Rem).filter fun q => len q.1 = len q.2 ∧ Exc q.1 q.2) : ℝ) ≤
      Z + 2 * (Γ / φ₁ + Real.sqrt (Y * Γ) + Γ / φ₂) := by
    refine le_trans ?_ hunsel
    have hsub : ((Rem ×ˢ Rem).filter fun q => len q.1 = len q.2 ∧ Exc q.1 q.2) ⊆
        (cmpBetween Rem Rem).filter fun q =>
          ¬ ∃ ε, SelMot hK Q G K₁ K₂ φ₁ φ₂ ε (omotion hK ε q) := by
      intro q hq
      obtain ⟨hq, hl, hx⟩ := mem_filter.1 hq
      obtain ⟨hq1, hq2⟩ := mem_product.1 hq
      rw [hlen] at hl
      rw [hExc] at hx
      exact mem_filter.2 ⟨mem_cmpBetween.2 ⟨hq1, hq2, hl⟩, hx⟩
    exact_mod_cast card_le_card hsub
  have hlens : (#(Rem.image len) : ℝ) ≤ D := by
    refine le_trans ?_ hD
    have hsub : Rem.image len ⊆ Q.offDiag.image fun σ : K × K => ‖(σ.1 : ℂ) - σ.2‖ := by
      intro r hr
      obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hr
      rw [hlen]
      exact mem_image.2 ⟨σ, hoff σ hσ, rfl⟩
    exact_mod_cast card_le_card hsub
  have hΓ0 : 0 ≤ Γ := by
    have : 0 ≤ Real.log #Q := Real.log_natCast_nonneg _
    rw [hΓ]
    positivity
  have hbad : (#(Rem.filter fun σ => Exc (ρ (len σ)) σ) : ℝ) ≤
      Real.sqrt (D * (Z + 2 * (Γ / φ₁ + Real.sqrt (Y * Γ) + Γ / φ₂))) := by
    refine hρb.trans (Real.sqrt_le_sqrt ?_)
    have h0 : (0 : ℝ) ≤ #((Rem ×ˢ Rem).filter fun q => len q.1 = len q.2 ∧ Exc q.1 q.2) :=
      Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ D := (Nat.cast_nonneg _).trans hlens
    exact mul_le_mul hlens hexc h0 hD0
  -- the good segments
  refine ⟨Rem.filter fun σ => ¬ Exc (ρ (len σ)) σ,
    fun q hq => (hmemR q (mem_filter.1 hq).1).1, ?_, ?_⟩
  · have hsub : Seg \ Rem.filter (fun σ => ¬ Exc (ρ (len σ)) σ) ⊆
        (Seg \ Rem) ∪ Rem.filter fun σ => Exc (ρ (len σ)) σ := by
      intro q hq
      obtain ⟨hqS, hqG⟩ := mem_sdiff.1 hq
      by_cases hqR : q ∈ Rem
      · refine mem_union_right _ (mem_filter.2 ⟨hqR, ?_⟩)
        by_contra hx
        exact hqG (mem_filter.2 ⟨hqR, hx⟩)
      · exact mem_union_left _ (mem_sdiff.2 ⟨hqS, hqR⟩)
    have hcard := (card_le_card hsub).trans (card_union_le _ _)
    have hcard' : (#(Seg \ Rem.filter fun σ => ¬ Exc (ρ (len σ)) σ) : ℝ) ≤
        #(Seg \ Rem) + #(Rem.filter fun σ => Exc (ρ (len σ)) σ) := by exact_mod_cast hcard
    linarith
  · intro r
    obtain ⟨Xr, hXr⟩ : ∃ Xr : Finset (K × K), Xr = (Rem.filter fun σ => ¬ Exc (ρ (len σ)) σ).filter
        fun σ => ‖(σ.1 : ℂ) - σ.2‖ = r := ⟨_, rfl⟩
    rw [← hXr]
    rcases Xr.eq_empty_or_nonempty with h0 | ⟨σ₀, hσ₀⟩
    · rw [h0, image_empty, card_empty, Nat.cast_zero]
      positivity
    have key : ∀ σ ∈ Xr, σ ∈ Rem ∧ ¬ Exc (ρ r) σ ∧ len σ = r := by
      intro σ hσ
      rw [hXr] at hσ
      obtain ⟨hσ, hσr⟩ := mem_filter.1 hσ
      obtain ⟨hσR, hσx⟩ := mem_filter.1 hσ
      have hl : len σ = r := by rw [hlen]; exact hσr
      rw [hl] at hσx
      exact ⟨hσR, hσx, hl⟩
    obtain ⟨hσ₀R, -, hσ₀l⟩ := key σ₀ hσ₀
    obtain ⟨hρR, hρl⟩ := hρE σ₀ hσ₀R
    rw [hσ₀l] at hρR hρl
    obtain ⟨ρ₀, hρ₀⟩ : ∃ x : K × K, x = ρ r := ⟨_, rfl⟩
    rw [← hρ₀] at hρR hρl
    have hρ₀R : ρ₀ ∈ remSegs hK a Seg Act T sm Fi X Rich := by rw [← hRem]; exact hρR
    obtain ⟨hρ₀1, hρ₀2, hρ₀12⟩ := hE ρ₀ hρR
    have hH : (#(hitPlaces hK a Act ρ₀) : ℝ) ≤ T := (hmemR ρ₀ hρR).2.2.1
    have hX : ∀ σ ∈ Xr, ∃ ε : Fin 2, ∃ u : K,
        σ.2 - σ.1 = u * (coordHom hK ε ρ₀.2 - coordHom hK ε ρ₀.1) ∧
        #(Λ.filter fun 𝔭 => ¬ OUnit a 𝔭 ε u) ≤ #ivs * (finrank ℚ K * (X + b)) ∧
        ∀ 𝔭 ∈ Λ, ¬ OUnit a 𝔭 ε u → 𝔭 ∈ hitPlaces hK a Act ρ₀ ∧
          (𝔭.valuation K (σ.2 - σ.1) = 𝔭.valuation K (a 𝔭 0) ∨
            𝔭.valuation K (σ.2 - σ.1) =
              𝔭.valuation K (sqLen hK ρ₀.1 ρ₀.2) / 𝔭.valuation K (a 𝔭 1)) := by
      intro σ hσ
      obtain ⟨hσR, hσx, hσl⟩ := key σ hσ
      rw [← hρ₀, hExc] at hσx
      obtain ⟨ε, hsel⟩ := not_not.1 hσx
      obtain ⟨hσ1, hσ2, -⟩ := hE σ hσR
      have hlen' : ‖(ρ₀.1 : ℂ) - ρ₀.2‖ = ‖(σ.1 : ℂ) - σ.2‖ := by
        have e1 : len ρ₀ = len σ := hρl.trans hσl.symm
        rw [hlen] at e1
        exact e1
      obtain ⟨hnuH, hcount⟩ := nonunit_places (z₀ := z₀) ha hGQ hGU hGV hQ hAct hFi hActiv
        hφ₁ hφ₂ hS1 hS3 hρ₀R hρ₀12 hlen' ⟨hGQ hρ₀1, hρ₀2⟩ ⟨hGQ hσ1, hσ2⟩ hsel
      refine ⟨ε, (omotion hK ε (ρ₀, σ)).1, omotion_sub (hK := hK) (q := (ρ₀, σ)) ε hρ₀12,
        hcount, fun 𝔭 h𝔭 hnu => ⟨hnuH 𝔭 h𝔭 hnu, ?_⟩⟩
      have hA : 𝔭 ∈ Act := (mem_filter.1 (hnuH 𝔭 h𝔭 hnu)).1
      have hnd : ¬ (SameRes hK a 𝔭 0 σ.1 σ.2 ∧ SameRes hK a 𝔭 1 σ.1 σ.2) :=
        (hmemR σ hσR).2.1 𝔭 hA
      have hv := val_sub_two (ha 𝔭 h𝔭) (fun c => hQ σ.1 (hGQ hσ1) 𝔭 h𝔭 c)
        (fun c => hQ σ.2 hσ2 𝔭 h𝔭 c) hnd
      have hsq : sqLen hK σ.1 σ.2 = sqLen hK ρ₀.1 ρ₀.2 := by
        apply sqLen_eq
        rw [norm_sub_rev, ← hlen', norm_sub_rev]
      rwa [hsq] at hv
    have hcv := card_vectors_le Λ ha ρ₀ (hitPlaces hK a Act ρ₀) _ Xr hX
    calc (#(Xr.image fun σ (𝔭 : Λ) => orderVector K (σ.2 - σ.1) 𝔭) : ℝ)
        ≤ 2 * ((#(hitPlaces hK a Act ρ₀) : ℝ) * 2 + 1) ^ (#ivs * (finrank ℚ K * (X + b))) := by
          exact_mod_cast hcv
      _ ≤ 2 * (2 * T + 1) ^ (#ivs * (finrank ℚ K * (X + b))) := by
          have h0 : (0 : ℝ) ≤ (#(hitPlaces hK a Act ρ₀) : ℝ) * 2 + 1 := by positivity
          have h1 : (#(hitPlaces hK a Act ρ₀) : ℝ) * 2 + 1 ≤ 2 * T + 1 := by linarith
          have := pow_le_pow_left₀ h0 h1 (#ivs * (finrank ℚ K * (X + b)))
          linarith

end Group

end ArithmeticRigidity.AssertionB
