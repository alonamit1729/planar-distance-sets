/-
Proposition 11.1 of Price's manuscript (Hexagon 2612.03581v1), the extraction of additive label
sets, at `S = L` in setting 1 with both coordinates at every place of `J`.

"Proposition 11.1 (Extraction of additive label sets). On rectangles of total area `(1 − o(1))`
times the initial total, each of area `≥ S^{−C−3}`, there are positive depths per coordinate and
subsets of each side retaining `1 − o(1)` of that side. Write `X_ρ`, `Y_ρ` for their two label
sets at those depths and `r_ρ = |X_ρ|`. Then `log r_ρ ≤ O_b(H)`, `|X_ρ − X_ρ|, |X_ρ − Y_ρ|,
|Y_ρ − Y_ρ| ≤ S^{O_C(1)}r_ρ` (11.1), mass of each retained label `∈ [S^{−O_C(1)}/r_ρ,
S^{O_C(1)}/r_ρ]`. Every single-coordinate projection of `X_ρ` has log size `≥ 3H`."
"The unpopular segments are a disjoint union of at most `exp(O_b(H) + O_C(w))` label rectangles.
Comparing them with themselves and using the rectangle bound shows their area is `< S^{−0.02}`.
Apart from rectangles of total area `O(S^{−0.015})`, at most a fraction `S^{−0.005}` in each are
unpopular." (Section 11.4)

THIS FILE (Claude). The rectangles of `depthChoice` (the depths and medians of Section 11.3, the
sides `A⁰ ⊆ ρ.1`, `B⁰ ⊆ ρ.2` of (11.2) at the joint depth), the joint labels `jlab` at those
depths, `T = L^D`, `ε = L^{−1/200}`, `K₀ = e^{L^{3/20}}`.
* `card_image_eq_of_iff`, `jlab_apply_eq_iff`: the coordinate `k` of the joint label is the
  single-coordinate label of `depthChoice`, so the projections of `X` have its sizes.
* `labelPop_filter_eq`, `labelPop_massFilter`: populations on a union of whole labels.
* `card_midCmp_biUnion_le`: the comparisons among a union of sets of segments, by pairs.
* `card_cmp_unpop_jlab_le`: `card_cmp_unpop_pair_le` for the joint labels of two normalized
  rectangles (the partial bijections from `labelBij_jlab` and `val_motK_unit`, the label sum from
  `jlab_add_eq_pairSum`); `card_cmp_unpopSegs_le`: the same for comparisons whose first segment
  is unpopular.
* `card_image_jlab_proj`: the single-coordinate projections of the joint labels.
* `thr_nonneg`, `unpop_bound_le`, `eventually_extract_arith`: the arithmetic.
* `labelExtraction`: **Proposition 11.1**: outside rectangles of total area `2L^{−3/200}n²`, every
  rectangle of area `≥ L^{−C−3}n²` has positive depths `h`, a median `v ≥ e^{−20|J|H}n`, and
  subsets `A ⊆ ρ.1`, `B ⊆ ρ.2` with the conclusions `AddExtraction` of (11.1) at `δ = 24ε`, and
  every single-coordinate projection of `X = ℓ(A)` has at least `e^{3H}` elements. The unpopular
  segments of the rectangles where more than `ε` of the area is unpopular have total area
  `≥ L^{−1/50}n²` unless those rectangles have area `≤ L^{−3/200}n²`, and their comparisons are
  bounded pair by pair by `card_cmp_unpop_jlab_le`; `false_of_segs` (the rectangle bound from
  `D(P) ≤ C_d n/√L`) excludes this. On the other rectangles `addExtraction_keep` applies with
  `2ε` in place of `ε`.
-/
import ArithmeticRigidity.AssertionB.LabelSums
import ArithmeticRigidity.AssertionB.PopularLabels

open Finset NumberField IsDedekindDomain Filter
open scoped WithZero Pointwise

namespace ArithmeticRigidity.AssertionB

/-- Two maps with the same fibers on `A` have images of the same size. -/
theorem card_image_eq_of_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (A : Finset α)
    (f : α → β) (g : α → γ) (h : ∀ x ∈ A, ∀ y ∈ A, f x = f y ↔ g x = g y) :
    #(A.image f) = #(A.image g) := by
  classical
  have hf : (A.image fun x => (f x, g x)).image Prod.fst = A.image f := by
    rw [image_image]
    rfl
  have hg : (A.image fun x => (f x, g x)).image Prod.snd = A.image g := by
    rw [image_image]
    rfl
  have i1 : Set.InjOn Prod.fst (↑(A.image fun x => (f x, g x)) : Set (β × γ)) := by
    intro p hp q hq e
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 hp)
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hq)
    exact Prod.ext e ((h x hx y hy).1 e)
  have i2 : Set.InjOn Prod.snd (↑(A.image fun x => (f x, g x)) : Set (β × γ)) := by
    intro p hp q hq e
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 hp)
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hq)
    exact Prod.ext ((h x hx y hy).2 e) e
  rw [← hf, ← hg, card_image_of_injOn i1, card_image_of_injOn i2]

section Points

variable {K : IntermediateField ℚ ℂ}

/-- The populations on a union of whole labels are those on the whole side. -/
theorem labelPop_filter_eq {Λ : Type*} [DecidableEq Λ] {s : Finset K} {ℓ : K → Λ}
    {p : K → Prop} [DecidablePred p] (hp : ∀ y ∈ s, ∀ y' ∈ s, ℓ y = ℓ y' → (p y ↔ p y'))
    {x : K} (hx : x ∈ s.filter p) :
    labelPop (s.filter p) ℓ x = labelPop s ℓ x := by
  unfold labelPop
  rw [filter_filter]
  congr 1
  refine filter_congr fun y hy => ?_
  obtain ⟨hxs, hpx⟩ := mem_filter.1 hx
  constructor
  · exact fun h => h.2
  · intro he
    exact ⟨(hp x hxs y hy he.symm).1 hpx, he⟩

/-- The populations on the labels of a side whose populations lie in a window are those on the
whole side. -/
theorem labelPop_massFilter {Λ : Type*} [DecidableEq Λ] {s : Finset K} {ℓ : K → Λ} {T v : ℝ}
    {x : K} (hx : x ∈ s.filter fun x => MassIn T v (labelPop s ℓ x)) :
    labelPop (s.filter fun x => MassIn T v (labelPop s ℓ x)) ℓ x = labelPop s ℓ x :=
  labelPop_filter_eq (fun _ _ _ _ e => by rw [labelPop_eq_of_eq e]) hx

/-- **The comparisons among a union of sets of segments**, pair by pair: if each pair `(i, j)`
contributes at most `B` comparisons with the source in `U i` and the target in `U j`, there are at
most `|R|² B` in all. -/
theorem card_midCmp_biUnion_le {ι : Type*} [DecidableEq ι] {P : Finset K} {K₀ : ℝ}
    (R : Finset ι) (U : ι → Finset (K × K)) {B : ℝ}
    (h : ∀ i ∈ R, ∀ j ∈ R,
      (#((midCmp P K₀ (R.biUnion U)).filter fun q => q.1 ∈ U i ∧ q.2 ∈ U j) : ℝ) ≤ B) :
    (#(midCmp P K₀ (R.biUnion U)) : ℝ) ≤ #R ^ 2 * B := by
  classical
  have hsub : midCmp P K₀ (R.biUnion U) ⊆ (R ×ˢ R).biUnion fun r =>
      (midCmp P K₀ (R.biUnion U)).filter fun q => q.1 ∈ U r.1 ∧ q.2 ∈ U r.2 := by
    intro q hq
    obtain ⟨h1, -⟩ := mem_midCmp.1 hq
    obtain ⟨hq1, hq2, -⟩ := mem_cmpBetween.1 h1
    obtain ⟨i, hi, hqi⟩ := mem_biUnion.1 hq1
    obtain ⟨j, hj, hqj⟩ := mem_biUnion.1 hq2
    exact mem_biUnion.2 ⟨(i, j), mem_product.2 ⟨hi, hj⟩, mem_filter.2 ⟨hq, hqi, hqj⟩⟩
  calc (#(midCmp P K₀ (R.biUnion U)) : ℝ)
      ≤ #((R ×ˢ R).biUnion fun r =>
          (midCmp P K₀ (R.biUnion U)).filter fun q => q.1 ∈ U r.1 ∧ q.2 ∈ U r.2) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ r ∈ R ×ˢ R,
          (#((midCmp P K₀ (R.biUnion U)).filter fun q => q.1 ∈ U r.1 ∧ q.2 ∈ U r.2) : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _r ∈ R ×ˢ R, B :=
        sum_le_sum fun r hr => h r.1 (mem_product.1 hr).1 r.2 (mem_product.1 hr).2
    _ = #R ^ 2 * B := by
        rw [sum_const, card_product, nsmul_eq_mul]
        push_cast
        ring

end Points

section Joint

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {J : Finset (HeightOneSpectrum (𝓞 K))}

open scoped Classical in
/-- **The coordinate `k` of a joint label** is the single-coordinate depth label at `k`
(`Pi.single k (h k)`), on points whose normalized coordinates are integral. -/
theorem jlab_apply_eq_iff {P : Finset K} {a z : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
    {h : ↥J × Fin 2 → ℤ} (k : ↥J × Fin 2) {x x' : K} (hx : x ∈ P)
    (hint : ∀ k' : ↥J × Fin 2, k'.1.1.valuation K (ncoord hK a z k'.1.1 k'.2 x) ≤ 1)
    (hint' : ∀ k' : ↥J × Fin 2, k'.1.1.valuation K (ncoord hK a z k'.1.1 k'.2 x') ≤ 1) :
    jlab hK J a z h x k = jlab hK J a z h x' k ↔
      dlab hK P J a z (Pi.single k (h k)) x = dlab hK P J a z (Pi.single k (h k)) x' := by
  rw [dlab_eq_iff hx]
  unfold jlab SameDepth
  rw [QuotientAddGroup.eq, mem_depthSubgroup, neg_add_eq_sub]
  constructor
  · intro hk k'
    by_cases e : k' = k
    · rw [e, Pi.single_eq_same]
      exact hk
    · rw [Pi.single_eq_of_ne e, depthBound_zero]
      exact (Valuation.map_sub _ _ _).trans (max_le (hint' k') (hint k'))
  · intro hs
    have hk := hs k
    rwa [Pi.single_eq_same] at hk

open scoped Classical in
/-- **The comparisons at unpopular sums for two normalized rectangles** (`card_cmp_unpop_pair_le`
for the joint labels): source sides `A`, `B` in the normalization `(a, z)`, target sides `A′`,
`B′` in `(a′, z′)`, read at the source depths `h`; the cross-differences have the valuations of
`a` (of `a′`) at every coordinate of `J`, so the multipliers of the motions are units. -/
theorem card_cmp_unpop_jlab_le (hJ : J.Nonempty) {P A B A' B' : Finset K}
    {a z a' z' : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {h : ↥J × Fin 2 → ℤ}
    {T c Γ K₀ v m₀ : ℝ} (hT : 1 ≤ T) (hc : 0 ≤ c) (hK₀ : 0 < K₀) (hv : 0 < v) (hP : 0 < #P)
    (hm₀0 : 0 ≤ m₀) (hm₀ : m₀ ≤ #P / (T ^ 99 * v))
    (hA : A ⊆ P) (hB : B ⊆ P) (hA' : A' ⊆ P) (hB' : B' ⊆ P)
    (hnA : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0 ∧ ∀ x ∈ A, ∀ y ∈ B,
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a k.1.1 k.2))
    (hnA' : ∀ k : ↥J × Fin 2, a' k.1.1 k.2 ≠ 0 ∧ ∀ x ∈ A', ∀ y ∈ B',
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a' k.1.1 k.2))
    (hpopA : ∀ x ∈ A, MassIn (T ^ 4) v (labelPop A (jlab hK J a z h) x))
    (hpopB : ∀ y ∈ B, MassIn (T ^ 4) v (labelPop B (jlab hK J a z h) y))
    (hcP : ∀ Y ⊆ P, (#(cmpBetween Y.offDiag Y.offDiag) : ℝ) ≤ c * #Y ^ 3)
    (hΓ : ∀ G : Finset (K × K), (∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 ∧ MidRange P K₀ g) →
      ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) ^ 2 ≤ Γ)
    (𝒬 : Finset ((K × K) × (K × K)))
    (h𝒬 : ∀ q ∈ 𝒬, q ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B') ∧
      MidRange P K₀ (motK q) ∧ MidRange P K₀ (motK (q.1, q.2.swap))) :
    (#(𝒬.filter fun q => (repCount (A.image (jlab hK J a z h)) (B.image (jlab hK J a z h))
        (jlab hK J a z h q.1.1 + jlab hK J a z h q.1.2) : ℝ) < m₀) : ℝ)
      ≤ 3 * (2 * c * #P ^ 3 / T + (√((#P + #P) / √T * (2 * c * #P * #P)) * √Γ +
        (#P + #P) / (v / T ^ 4) * (Γ / K₀)) + Γ / T) + Γ / T ^ 35 := by
  obtain ⟨𝔭₀, h𝔭₀⟩ := hJ
  have ha : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0 := fun k => (hnA k).1
  have ha' : ∀ k : ↥J × Fin 2, a' k.1.1 k.2 ≠ 0 := fun k => (hnA' k).1
  have hne : ∀ q ∈ 𝒬, q.1.1 ≠ q.1.2 := by
    intro q hq e
    obtain ⟨h1, -, -⟩ := mem_cmpBetween.1 (h𝒬 q hq).1
    obtain ⟨hx, hy⟩ := mem_product.1 h1
    have hv0 := (hnA (⟨𝔭₀, h𝔭₀⟩, 0)).2 _ hx _ hy
    rw [e, sub_self, Valuation.map_zero] at hv0
    exact ha (⟨𝔭₀, h𝔭₀⟩, 0) ((Valuation.zero_iff _).1 hv0.symm)
  have hunit : ∀ q ∈ 𝒬,
      (∀ k : ↥J × Fin 2, k.1.1.valuation K (motSlope hK a a' (motK q) k) = 1) ∧
      ∀ k : ↥J × Fin 2, k.1.1.valuation K (motSlope hK a a' (motK (q.1, q.2.swap)) k) = 1 := by
    intro q hq
    exact ⟨fun k => (val_motK_unit (ha k) (ha' k) (hnA k).2 (hnA' k).2 (h𝒬 q hq).1).1,
      fun k => (val_motK_unit (ha k) (ha' k) (hnA k).2 (hnA' k).2 (h𝒬 q hq).1).2⟩
  exact card_cmp_unpop_pair_le (ℓ := jlab hK J a z h) (ℓ' := jlab hK J a' z' h)
    (fun g p => pairSum (fun k : ↥J × Fin 2 => k.1.1.valuation K) h (motSlope hK a a' g)
      (motShift hK z a' z' g) p)
    hT hc hK₀ hv hP hm₀0 hm₀ hA hB hA' hB' hpopA hpopB hcP hΓ 𝒬
    (fun q hq => ⟨(h𝒬 q hq).1, hne q hq, (h𝒬 q hq).2⟩)
    (fun q hq => ⟨labelBij_jlab ha ha' (hunit q hq).1, labelBij_jlab ha ha' (hunit q hq).1,
      labelBij_jlab ha ha' (hunit q hq).2⟩)
    (fun q hq w => jlab_add_eq_pairSum (hne q hq) ha ha' (hunit q hq).1 w)

open scoped Classical in
/-- The comparisons whose first segment is unpopular (`unpopSegs`), counted as in
`card_cmp_unpop_jlab_le`. -/
theorem card_cmp_unpopSegs_le (hJ : J.Nonempty) {P A B A' B' : Finset K}
    {a z a' : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {h : ↥J × Fin 2 → ℤ}
    {T c Γ K₀ v m₀ : ℝ} (hT : 1 ≤ T) (hc : 0 ≤ c) (hK₀ : 0 < K₀) (hv : 0 < v) (hP : 0 < #P)
    (hm₀0 : 0 ≤ m₀) (hm₀ : m₀ ≤ #P / (T ^ 99 * v))
    (hA : A ⊆ P) (hB : B ⊆ P) (hA' : A' ⊆ P) (hB' : B' ⊆ P)
    (hnA : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0 ∧ ∀ x ∈ A, ∀ y ∈ B,
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a k.1.1 k.2))
    (hnA' : ∀ k : ↥J × Fin 2, a' k.1.1 k.2 ≠ 0 ∧ ∀ x ∈ A', ∀ y ∈ B',
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a' k.1.1 k.2))
    (hpopA : ∀ x ∈ A, MassIn (T ^ 4) v (labelPop A (jlab hK J a z h) x))
    (hpopB : ∀ y ∈ B, MassIn (T ^ 4) v (labelPop B (jlab hK J a z h) y))
    (hcP : ∀ Y ⊆ P, (#(cmpBetween Y.offDiag Y.offDiag) : ℝ) ≤ c * #Y ^ 3)
    (hΓ : ∀ G : Finset (K × K), (∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 ∧ MidRange P K₀ g) →
      ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) ^ 2 ≤ Γ)
    (𝒬 : Finset ((K × K) × (K × K)))
    (h𝒬 : ∀ q ∈ 𝒬, q ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B') ∧
      MidRange P K₀ (motK q) ∧ MidRange P K₀ (motK (q.1, q.2.swap)))
    (hU : ∀ q ∈ 𝒬, q.1 ∈ unpopSegs A B (jlab hK J a z h) m₀) :
    (#𝒬 : ℝ) ≤ 3 * (2 * c * #P ^ 3 / T + (√((#P + #P) / √T * (2 * c * #P * #P)) * √Γ +
        (#P + #P) / (v / T ^ 4) * (Γ / K₀)) + Γ / T) + Γ / T ^ 35 := by
  have hb := card_cmp_unpop_jlab_le hJ (z' := z) hT hc hK₀ hv hP hm₀0 hm₀ hA hB hA' hB'
    hnA hnA' hpopA hpopB hcP hΓ 𝒬 h𝒬
  have hfil : ∀ q ∈ 𝒬, (repCount (A.image (jlab hK J a z h)) (B.image (jlab hK J a z h))
      (jlab hK J a z h q.1.1 + jlab hK J a z h q.1.2) : ℝ) < m₀ :=
    fun q hq => (mem_filter.1 (hU q hq)).2
  rwa [filter_true_of_mem hfil] at hb

open scoped Classical in
/-- A single-coordinate projection of the joint labels of integral points has as many elements
as the points have depth classes at that coordinate alone. -/
theorem card_image_jlab_proj {P A : Finset K} {a z : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
    {h : ↥J × Fin 2 → ℤ} (k : ↥J × Fin 2) (hA : A ⊆ P)
    (hint : ∀ x ∈ A, ∀ k' : ↥J × Fin 2,
      k'.1.1.valuation K (ncoord hK a z k'.1.1 k'.2 x) ≤ 1) :
    #((A.image (jlab hK J a z h)).image fun s => s k) =
      #(A.image (dlab hK P J a z (Pi.single k (h k)))) := by
  rw [image_image]
  refine card_image_eq_of_iff _ _ _ fun x hx y hy => ?_
  simp only [Function.comp_apply]
  exact jlab_apply_eq_iff k (hA hx) (hint x hx) (hint y hy)

/-- The threshold of the popular sums is nonnegative. -/
theorem thr_nonneg {n T v : ℝ} (hn : 0 ≤ n) (hT : 0 < T) (hv : 0 < v) :
    0 ≤ n / (T ^ 99 * v) := by
  positivity

end Joint

/-- **The bound of `card_cmp_unpop_pair_le` in powers of `L`**: at most
`16cn³(L^{−D/4} + T⁴(n/v₀)/K₀)` when `T = L^D`, `Γ = cn³` and `v ≥ v₀ > 0`. -/
theorem unpop_bound_le {n c Γ T K₀ v v₀ L D : ℝ} (hL1 : 1 ≤ L) (hD : 0 ≤ D) (hT : T = L ^ D)
    (hn : 0 < n) (hc : 0 ≤ c) (hΓ : Γ = c * n ^ 3) (hK₀ : 0 < K₀) (hv₀ : 0 < v₀) (hv : v₀ ≤ v) :
    3 * (2 * c * n ^ 3 / T + (√((n + n) / √T * (2 * c * n * n)) * √Γ +
        (n + n) / (v / T ^ 4) * (Γ / K₀)) + Γ / T) + Γ / T ^ 35 ≤
      16 * c * n ^ 3 * (L ^ (-(D / 4)) + T ^ 4 * (n / v₀) / K₀) := by
  have hL0 : 0 < L := by linarith
  have hT1 : 1 ≤ T := hT ▸ Real.one_le_rpow hL1 hD
  have hT0 : 0 < T := by linarith
  have hsT : √T = L ^ (D / 2) := by
    rw [hT, Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
    congr 1
    ring
  have hinv : 1 / √T = L ^ (-(D / 2)) := by rw [hsT, Real.rpow_neg hL0.le, one_div]
  have hsq2 : √(L ^ (-(D / 2))) = L ^ (-(D / 4)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
    congr 1
    ring
  have hB1 : √((n + n) / √T * (2 * c * n * n)) * √Γ = 2 * c * n ^ 3 * L ^ (-(D / 4)) := by
    rw [← Real.sqrt_mul (by positivity)]
    have e : (n + n) / √T * (2 * c * n * n) * Γ = (2 * c * n ^ 3) ^ 2 * (1 / √T) := by
      rw [hΓ]
      ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), hinv, hsq2]
  have hTq : 1 / T ≤ L ^ (-(D / 4)) := by
    rw [hT, one_div, ← Real.rpow_neg hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hT35 : 1 / T ^ 35 ≤ 1 / T :=
    one_div_le_one_div_of_le hT0 (le_self_pow₀ hT1 (by norm_num))
  have hvpos : 0 < v := lt_of_lt_of_le hv₀ hv
  have hB2 : (n + n) / (v / T ^ 4) * (Γ / K₀) ≤ 2 * c * n ^ 3 * (T ^ 4 * (n / v₀) / K₀) := by
    have e : (n + n) / (v / T ^ 4) * (Γ / K₀) = 2 * c * n ^ 3 * (T ^ 4 * (n / v) / K₀) := by
      rw [hΓ]
      field_simp
      ring
    rw [e]
    have hnv : n / v ≤ n / v₀ := div_le_div_of_nonneg_left hn.le hv₀ hv
    have : T ^ 4 * (n / v) / K₀ ≤ T ^ 4 * (n / v₀) / K₀ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnv (by positivity)) hK₀.le
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hcn : 0 ≤ c * n ^ 3 := by positivity
  have h1 : 2 * c * n ^ 3 / T ≤ 2 * c * n ^ 3 * L ^ (-(D / 4)) := by
    calc 2 * c * n ^ 3 / T = 2 * c * n ^ 3 * (1 / T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hTq (by positivity)
  have h2 : Γ / T ≤ c * n ^ 3 * L ^ (-(D / 4)) := by
    calc Γ / T = c * n ^ 3 * (1 / T) := by rw [hΓ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hTq hcn
  have h3 : Γ / T ^ 35 ≤ c * n ^ 3 * L ^ (-(D / 4)) := by
    calc Γ / T ^ 35 = c * n ^ 3 * (1 / T ^ 35) := by rw [hΓ]; ring
      _ ≤ c * n ^ 3 * (1 / T) := mul_le_mul_of_nonneg_left hT35 hcn
      _ ≤ _ := mul_le_mul_of_nonneg_left hTq hcn
  have hX : 0 ≤ c * n ^ 3 * (T ^ 4 * (n / v₀) / K₀) := by positivity
  rw [hB1]
  linarith

/-- **The numerics of Proposition 11.1** for large `L`, with `H = L^{1/200}`, `T = L^D`,
`K₀ = e^{L^{3/20}}`: `ε = L^{−1/200} ≤ 1/48`, `K₀ ≤ n/K₀`, and the comparisons at unpopular sums
are too few for the rectangle bound. -/
theorem eventually_extract_arith (Cd CG C D : ℝ) (m : ℕ) (hD : 8 * (C + 1) ≤ D) (hCG : 0 ≤ CG) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ L ^ (-(1 / 200 : ℝ)) ≤ 1 / 48 ∧
      2 * Real.exp (2 * L ^ (3 / 20 : ℝ)) ≤ Real.exp L ∧
      max Cd 0 * (4 * (CG * (4 + 6 * L ^ (3 / 20 : ℝ))) + (L ^ C) ^ 2 *
        (16 * (CG * (4 + 6 * L)) * (L ^ (-(D / 4)) + (L ^ D) ^ 4 *
          Real.exp (20 * m * L ^ (1 / 200 : ℝ)) / Real.exp (L ^ (3 / 20 : ℝ))))) <
        √L * L ^ (-(1 / 25 : ℝ)) := by
  set M := max Cd 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  set k := M * (160 * CG) with hk
  have hk0 : 0 ≤ k := by positivity
  have h48 : ∀ᶠ L : ℝ in atTop, L ^ (-(1 / 200 : ℝ)) ≤ 1 / 48 :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 200)).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 48))
  have hA : ∀ᶠ L : ℝ in atTop, 4 * L ^ (3 / 20 : ℝ) ≤ L ^ (1 : ℝ) :=
    eventually_rpow_le 4 (by norm_num)
  have hB : ∀ᶠ L : ℝ in atTop, 2 * Real.log 2 ≤ L ^ (1 : ℝ) :=
    eventually_const_le _ (by norm_num)
  have h1 : ∀ᶠ L : ℝ in atTop, 3 * k * L ^ (3 / 20 : ℝ) ≤ L ^ (23 / 50 : ℝ) :=
    eventually_rpow_le _ (by norm_num)
  have h2 : ∀ᶠ L : ℝ in atTop, 3 * k ≤ L ^ (23 / 50 : ℝ) :=
    eventually_const_le _ (by norm_num)
  have h3 : ∀ᶠ L : ℝ in atTop, L ^ (2 * C + 1 + 4 * D) *
      Real.exp (-(1 / 3) * L ^ (3 / 20 : ℝ)) < 1 / (3 * k + 1) :=
    eventually_rpow_mul_exp_lt _ (by positivity)
  have h4 : ∀ᶠ L : ℝ in atTop, (30 * m) * L ^ (1 / 200 : ℝ) ≤ L ^ (3 / 20 : ℝ) :=
    eventually_rpow_le _ (by norm_num)
  filter_upwards [eventually_ge_atTop 1, h48, hA, hB, h1, h2, h3, h4]
    with L hL1 hL48 hLA hLB hL1' hL2 hL3 hL4
  have hL0 : 0 < L := by linarith
  rw [Real.rpow_one] at hLA hLB
  set a := L ^ (3 / 20 : ℝ) with ha
  set x := 20 * m * L ^ (1 / 200 : ℝ) with hx
  have ha1 : 1 ≤ a := Real.one_le_rpow hL1 (by norm_num)
  refine ⟨hL1, hL48, ?_, ?_⟩
  · have hlog2 : 0 < (2 : ℝ) := by norm_num
    calc 2 * Real.exp (2 * a) = Real.exp (Real.log 2 + 2 * a) := by
          rw [Real.exp_add, Real.exp_log hlog2]
      _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)
  · rw [sqrt_mul_rpow_neg_25 hL0]
    set X := L ^ (23 / 50 : ℝ) with hX
    have hX1 : 1 ≤ X := Real.one_le_rpow hL1 (by norm_num)
    have t1 : M * (4 * (CG * (4 + 6 * a))) ≤ X / 3 := by
      have : 4 * (CG * (4 + 6 * a)) ≤ 160 * CG * a := by nlinarith
      calc M * (4 * (CG * (4 + 6 * a))) ≤ M * (160 * CG * a) :=
            mul_le_mul_of_nonneg_left this hM0
        _ = k * a := by rw [hk]; ring
        _ ≤ X / 3 := by linarith
    have hLC : (L ^ C) ^ 2 = L ^ (2 * C) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      congr 1
      push_cast
      ring
    have hLCp : 0 ≤ L ^ (2 * C) := Real.rpow_nonneg hL0.le _
    have t2 : M * ((L ^ C) ^ 2 * (16 * (CG * (4 + 6 * L)) * L ^ (-(D / 4)))) ≤ X / 3 := by
      have e1 : L ^ (2 * C) * L * L ^ (-(D / 4)) = L ^ (2 * C + 1 - D / 4) := by
        rw [sub_eq_add_neg, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
      have e2 : L ^ (2 * C + 1 - D / 4) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
      have e3 : (L ^ C) ^ 2 * (16 * (CG * (4 + 6 * L)) * L ^ (-(D / 4))) ≤ 160 * CG := by
        rw [hLC]
        have hp : 0 ≤ L ^ (-(D / 4)) := Real.rpow_nonneg hL0.le _
        calc L ^ (2 * C) * (16 * (CG * (4 + 6 * L)) * L ^ (-(D / 4)))
            ≤ L ^ (2 * C) * (16 * (CG * (10 * L)) * L ^ (-(D / 4))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hp) hLCp
              nlinarith
          _ = 160 * CG * (L ^ (2 * C) * L * L ^ (-(D / 4))) := by ring
          _ ≤ 160 * CG * 1 := by rw [e1]; exact mul_le_mul_of_nonneg_left e2 (by positivity)
          _ = 160 * CG := by ring
      calc M * ((L ^ C) ^ 2 * (16 * (CG * (4 + 6 * L)) * L ^ (-(D / 4))))
          ≤ M * (160 * CG) := mul_le_mul_of_nonneg_left e3 hM0
        _ = k := by rw [hk]
        _ ≤ X / 3 := by linarith
    have t3 : M * ((L ^ C) ^ 2 * (16 * (CG * (4 + 6 * L)) *
        ((L ^ D) ^ 4 * Real.exp x / Real.exp a))) < X / 3 := by
      have hLD : (L ^ D) ^ 4 = L ^ (4 * D) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
        congr 1
        push_cast
        ring
      have hexp : Real.exp x / Real.exp a ≤ Real.exp (-(1 / 3) * a) := by
        rw [← Real.exp_sub]
        exact Real.exp_le_exp.2 (by linarith)
      set y := L ^ (2 * C + 1 + 4 * D) * Real.exp (-(1 / 3) * a) with hy
      have hy0 : 0 ≤ y := by positivity
      have e1 : (L ^ C) ^ 2 * (16 * (CG * (4 + 6 * L)) *
          ((L ^ D) ^ 4 * Real.exp x / Real.exp a)) ≤ 160 * CG * y := by
        rw [hLC, hLD, hy]
        have hp4 : 0 ≤ L ^ (4 * D) := Real.rpow_nonneg hL0.le _
        have hq : 0 ≤ Real.exp x / Real.exp a := by positivity
        have eL : L ^ (2 * C + 1 + 4 * D) = L ^ (2 * C) * L * L ^ (4 * D) := by
          rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
        rw [eL]
        calc L ^ (2 * C) * (16 * (CG * (4 + 6 * L)) * (L ^ (4 * D) * Real.exp x / Real.exp a))
            = L ^ (2 * C) * (16 * (CG * (4 + 6 * L))) * L ^ (4 * D) *
                (Real.exp x / Real.exp a) := by ring
          _ ≤ L ^ (2 * C) * (16 * (CG * (10 * L))) * L ^ (4 * D) *
                Real.exp (-(1 / 3) * a) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (by nlinarith) hLCp) hp4) hexp hq (by positivity)
          _ = 160 * CG * (L ^ (2 * C) * L * L ^ (4 * D) * Real.exp (-(1 / 3) * a)) := by ring
      have e2 : k * y < 1 / 3 := by
        have hky : k * y ≤ k * (1 / (3 * k + 1)) := mul_le_mul_of_nonneg_left hL3.le hk0
        have : k * (1 / (3 * k + 1)) < 1 / 3 := by
          rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      calc M * ((L ^ C) ^ 2 * (16 * (CG * (4 + 6 * L)) *
            ((L ^ D) ^ 4 * Real.exp x / Real.exp a)))
          ≤ M * (160 * CG * y) := mul_le_mul_of_nonneg_left e1 hM0
        _ = k * y := by rw [hk]; ring
        _ < 1 / 3 := e2
        _ ≤ X / 3 := by linarith
    calc M * (4 * (CG * (4 + 6 * a)) + (L ^ C) ^ 2 * (16 * (CG * (4 + 6 * L)) *
          (L ^ (-(D / 4)) + (L ^ D) ^ 4 * Real.exp x / Real.exp a)))
        = M * (4 * (CG * (4 + 6 * a))) +
          M * ((L ^ C) ^ 2 * (16 * (CG * (4 + 6 * L)) * L ^ (-(D / 4)))) +
          M * ((L ^ C) ^ 2 * (16 * (CG * (4 + 6 * L)) *
            ((L ^ D) ^ 4 * Real.exp x / Real.exp a))) := by ring
      _ < X / 3 + X / 3 + X / 3 := by linarith
      _ = X := by ring

set_option maxHeartbeats 4000000 in
open scoped Classical in
/-- **Proposition 11.1** (the extraction of additive label sets) at `S = L = log 2n`,
`H = L^{1/200}`, `T = L^D` with `D ≥ 8(C + 1)`, in setting 1 with both coordinates at every place
of `J` (`J` nonempty, at most `m` places, `log N𝔭 ≤ √H`), for `n` large: for at most `L^C`
rectangles of `P` with pairwise disjoint products, normalized at every coordinate of `J` as in
`depthChoice`, there are rectangles `R_b` of total area at most `2L^{−3/200}n²` such that every
other rectangle `ρ` of area at least `L^{−C−3}n²` has positive depths `h`, a median
`v ≥ e^{−20|J|H}n` and subsets `A ⊆ ρ.1`, `B ⊆ ρ.2` with the conclusions of (11.1)
(`AddExtraction`, at `δ = 24L^{−1/200}`) for the joint labels at the depths `h`, and every
single-coordinate projection of the label set `X = ℓ(A)` has at least `e^{3H}` elements. From
the theorem of Guth and Katz and the bound `D(P) ≤ C_d n/√L`. -/
theorem labelExtraction (Cd C D : ℝ) (hC : 1 ≤ C) (hD : 8 * (C + 1) ≤ D) (m : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P →
    ∀ hK : ConjStable K, FewDistances Cd (P.image (algebraMap K ℂ)) →
    ∀ J : Finset (HeightOneSpectrum (𝓞 K)), J.Nonempty → #J ≤ m →
      (∀ 𝔭 ∈ J, Real.log (Ideal.absNorm 𝔭.asIdeal) ≤
        Real.sqrt (Real.log (2 * #P) ^ (1 / 200 : ℝ))) →
    ∀ (R : Finset (Finset K × Finset K))
      (a z : Finset K × Finset K → HeightOneSpectrum (𝓞 K) → Fin 2 → K),
      (#R : ℝ) ≤ Real.log (2 * #P) ^ C →
      (∀ ρ ∈ R, ρ.1 ⊆ P ∧ ρ.2 ⊆ P) →
      (∀ ρ ∈ R, ∀ ρ' ∈ R, ρ ≠ ρ' → Disjoint (ρ.1 ×ˢ ρ.2) (ρ'.1 ×ˢ ρ'.2)) →
      (∀ ρ ∈ R, ∀ 𝔭 ∈ J, ∀ c : Fin 2, a ρ 𝔭 c ≠ 0 ∧
        (∀ x ∈ ρ.1, NInt hK (a ρ) (z ρ) 𝔭 c x) ∧ (∀ y ∈ ρ.2, NInt hK (a ρ) (z ρ) 𝔭 c y) ∧
        ∀ x ∈ ρ.1, ∀ y ∈ ρ.2,
          𝔭.valuation K (coordHom hK c x - coordHom hK c y) = 𝔭.valuation K (a ρ 𝔭 c)) →
    ∃ Rb ⊆ R, ∑ ρ ∈ Rb, (#ρ.1 * #ρ.2 : ℝ) ≤
        2 * Real.log (2 * #P) ^ (-(3 / 200 : ℝ)) * #P ^ 2 ∧
      ∀ ρ ∈ R, ρ ∉ Rb → Real.log (2 * #P) ^ (-C - 3) * #P ^ 2 ≤ (#ρ.1 * #ρ.2 : ℝ) →
      ∃ h : ↥J × Fin 2 → ℕ, (∀ k, 1 ≤ h k) ∧ ∃ (v : ℝ) (A B : Finset K),
        Real.exp (-(20 * #J * Real.log (2 * #P) ^ (1 / 200 : ℝ))) * #P ≤ v ∧
        AddExtraction ρ.1 ρ.2 (jlab hK J (a ρ) (z ρ) fun k => (h k : ℤ))
          (Real.log (2 * #P) ^ D) (24 * Real.log (2 * #P) ^ (-(1 / 200 : ℝ))) v A B ∧
        ∀ k, Real.exp (3 * Real.log (2 * #P) ^ (1 / 200 : ℝ)) ≤
          #((A.image (jlab hK J (a ρ) (z ρ) fun k => (h k : ℤ))).image fun s => s k) := by
  classical
  obtain ⟨n₁, hn₁⟩ := depthChoice Cd C D hC hD m
  obtain ⟨CG, hCG, hGK⟩ := guthKatz
  have hev := eventually_extract_arith Cd CG C D m hD hCG
  have hLt : Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (hLt.eventually hev)
  refine ⟨max (max n₁ n₂) 1, ?_⟩
  intro K _ P hn hK hFD J hJ hJm hJN R a z hR hRP hRd hnorm
  have hn1 : n₁ ≤ #P := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn2 : n₂ ≤ #P := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hP1 : 1 ≤ #P := le_of_max_le_right hn
  obtain ⟨Rb₁, hRb₁R, hRb₁, hgood⟩ := hn₁ K P hn1 hK hFD J hJ hJm hJN R a z hR hRP hRd hnorm
  obtain ⟨hL1, hε48, hK₀n, hnum⟩ := hn₂ #P hn2
  have hn0 : (0 : ℝ) < #P := by exact_mod_cast hP1
  set L := Real.log (2 * (#P : ℝ)) with hLdef
  have hL0 : 0 < L := by linarith
  have hD0 : 0 ≤ D := by linarith
  set H := L ^ (1 / 200 : ℝ) with hHdef
  have hH0 : 0 ≤ H := Real.rpow_nonneg hL0.le _
  set T := L ^ D with hTdef
  have hT : 1 ≤ T := Real.one_le_rpow hL1 hD0
  have hT0 : 0 < T := by linarith
  set ε := L ^ (-(1 / 200 : ℝ)) with hεdef
  have hε0 : 0 ≤ ε := Real.rpow_nonneg hL0.le _
  set e15 := L ^ (3 / 20 : ℝ) with he15
  have he15_1 : 1 ≤ e15 := Real.one_le_rpow hL1 (by norm_num)
  set K₀ := Real.exp e15 with hK₀def
  have hK₀pos : 0 < K₀ := Real.exp_pos _
  have hK₀2 : 2 ≤ K₀ := by
    have h1 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
    have h2 : Real.exp 1 ≤ Real.exp e15 := Real.exp_le_exp.2 he15_1
    linarith
  -- the two sides of a rectangle are disjoint
  obtain ⟨𝔭₀, h𝔭₀⟩ := id hJ
  have hdisj : ∀ ρ ∈ R, ∀ x ∈ ρ.1, ∀ y ∈ ρ.2, x ≠ y := by
    intro ρ hρ x hx y hy e
    have h1 := (hnorm ρ hρ 𝔭₀ h𝔭₀ 0).2.2.2 x hx y hy
    rw [e, sub_self, Valuation.map_zero] at h1
    exact (hnorm ρ hρ 𝔭₀ h𝔭₀ 0).1 ((Valuation.zero_iff _).1 h1.symm)
  -- the rectangles of Section 11.3, their depths and medians
  set R' := R.filter fun ρ => ρ ∉ Rb₁ ∧ L ^ (-C - 3) * #P ^ 2 ≤ (#ρ.1 * #ρ.2 : ℝ) with hR'def
  have hR'R : R' ⊆ R := filter_subset _ _
  have hch : ∀ ρ ∈ R', ∃ (h : ↥J × Fin 2 → ℕ) (vJ : ℝ), (∀ k, 1 ≤ h k) ∧
      Real.exp (-(20 * #J * H)) * #P ≤ vJ ∧
      (#(ρ.1.filter fun x => ¬ MassIn (T ^ 4) vJ
          (labelPop ρ.1 (dlab hK P J (a ρ) (z ρ) fun k => (h k : ℤ)) x)) : ℝ) ≤
        4 * ε * #ρ.1 ∧
      (#(ρ.2.filter fun y => ¬ MassIn (T ^ 4) vJ
          (labelPop ρ.2 (dlab hK P J (a ρ) (z ρ) fun k => (h k : ℤ)) y)) : ℝ) ≤
        4 * ε * #ρ.2 ∧
      ∀ A'' ⊆ ρ.1, (#ρ.1 : ℝ) ≤ 2 * #A'' → ∀ k,
        Real.exp (3 * H) ≤ #(A''.image (dlab hK P J (a ρ) (z ρ) (Pi.single k (h k : ℤ)))) := by
    intro ρ hρ
    obtain ⟨hρR, hρb, hρA⟩ := mem_filter.1 hρ
    obtain ⟨h, hh1, -, vJ, -, hvJ, hbA, hbB, hproj⟩ := hgood ρ hρR hρb hρA
    exact ⟨h, vJ, hh1, hvJ, hbA, hbB, hproj⟩
  choose! hsel vsel hprop using hch
  have hvpos : ∀ ρ ∈ R', 0 < vsel ρ := fun ρ hρ =>
    lt_of_lt_of_le (by positivity) (hprop ρ hρ).2.1
  -- the sides of (11.2) and their unpopular segments
  obtain ⟨A0, hA0⟩ : ∃ A0 : Finset K × Finset K → Finset K, ∀ ρ, A0 ρ = ρ.1.filter fun x =>
      MassIn (T ^ 4) (vsel ρ) (labelPop ρ.1 (dlab hK P J (a ρ) (z ρ) fun k => (hsel ρ k : ℤ)) x) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ B0 : Finset K × Finset K → Finset K, ∀ ρ, B0 ρ = ρ.2.filter fun y =>
      MassIn (T ^ 4) (vsel ρ) (labelPop ρ.2 (dlab hK P J (a ρ) (z ρ) fun k => (hsel ρ k : ℤ)) y) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨m₀, hm₀def⟩ : ∃ m₀ : Finset K × Finset K → ℝ, ∀ ρ,
      m₀ ρ = (#P : ℝ) / (T ^ 99 * vsel ρ) := ⟨_, fun _ => rfl⟩
  have hm0pos : ∀ ρ ∈ R', 0 ≤ m₀ ρ := fun ρ hρ => by
    rw [hm₀def]
    exact thr_nonneg hn0.le hT0 (hvpos ρ hρ)
  obtain ⟨U, hU⟩ : ∃ U : Finset K × Finset K → Finset (K × K), ∀ ρ, U ρ =
      unpopSegs (A0 ρ) (B0 ρ) (jlab hK J (a ρ) (z ρ) fun k => (hsel ρ k : ℤ)) (m₀ ρ) :=
    ⟨_, fun _ => rfl⟩
  have hA0sub : ∀ ρ, A0 ρ ⊆ ρ.1 := fun ρ => by rw [hA0]; exact filter_subset _ _
  have hB0sub : ∀ ρ, B0 ρ ⊆ ρ.2 := fun ρ => by rw [hB0]; exact filter_subset _ _
  have hUsub : ∀ ρ, U ρ ⊆ A0 ρ ×ˢ B0 ρ := fun ρ => by rw [hU]; exact filter_subset _ _
  have hcardA0 : ∀ ρ ∈ R', (1 - 4 * ε) * #ρ.1 ≤ (#(A0 ρ) : ℝ) := by
    intro ρ hρ
    have hb := (hprop ρ hρ).2.2.1
    have hs : (#ρ.1 : ℝ) = #(A0 ρ) + #(ρ.1.filter fun x => ¬ MassIn (T ^ 4) (vsel ρ)
        (labelPop ρ.1 (dlab hK P J (a ρ) (z ρ) fun k => (hsel ρ k : ℤ)) x)) := by
      rw [hA0]
      exact_mod_cast (card_filter_add_card_filter_not (s := ρ.1) _).symm
    linarith
  have hcardB0 : ∀ ρ ∈ R', (1 - 4 * ε) * #ρ.2 ≤ (#(B0 ρ) : ℝ) := by
    intro ρ hρ
    have hb := (hprop ρ hρ).2.2.2.1
    have hs : (#ρ.2 : ℝ) = #(B0 ρ) + #(ρ.2.filter fun y => ¬ MassIn (T ^ 4) (vsel ρ)
        (labelPop ρ.2 (dlab hK P J (a ρ) (z ρ) fun k => (hsel ρ k : ℤ)) y)) := by
      rw [hB0]
      exact_mod_cast (card_filter_add_card_filter_not (s := ρ.2) _).symm
    linarith
  have hpopA : ∀ ρ ∈ R', ∀ x ∈ A0 ρ, MassIn (T ^ 4) (vsel ρ)
      (labelPop (A0 ρ) (jlab hK J (a ρ) (z ρ) fun k => (hsel ρ k : ℤ)) x) := by
    intro ρ hρ x hx
    have hsub : A0 ρ ⊆ P := (hA0sub ρ).trans (hRP ρ (hR'R hρ)).1
    rw [labelPop_jlab hsub x]
    rw [hA0] at hx ⊢
    rw [labelPop_massFilter hx]
    exact (mem_filter.1 hx).2
  have hpopB : ∀ ρ ∈ R', ∀ y ∈ B0 ρ, MassIn (T ^ 4) (vsel ρ)
      (labelPop (B0 ρ) (jlab hK J (a ρ) (z ρ) fun k => (hsel ρ k : ℤ)) y) := by
    intro ρ hρ y hy
    have hsub : B0 ρ ⊆ P := (hB0sub ρ).trans (hRP ρ (hR'R hρ)).2
    rw [labelPop_jlab hsub y]
    rw [hB0] at hy ⊢
    rw [labelPop_massFilter hy]
    exact (mem_filter.1 hy).2
  -- the rectangles with more than `ε` of their area unpopular
  set Rb₂ := R'.filter fun ρ => ε * (#ρ.1 * #ρ.2 : ℝ) < #(U ρ) with hRb₂def
  have hRb₂R' : Rb₂ ⊆ R' := filter_subset _ _
  have hRb₂ : ∑ ρ ∈ Rb₂, (#ρ.1 * #ρ.2 : ℝ) ≤ L ^ (-(3 / 200 : ℝ)) * #P ^ 2 := by
    by_contra hbig
    push Not at hbig
    set E := Rb₂.biUnion U with hEdef
    have hE : E ⊆ P.offDiag := by
      intro σ hσ
      obtain ⟨ρ, hρ, hσ⟩ := mem_biUnion.1 hσ
      have hρR := hR'R (hRb₂R' hρ)
      obtain ⟨h1, h2⟩ := mem_product.1 (hUsub ρ hσ)
      exact mem_offDiag.2 ⟨(hRP ρ hρR).1 (hA0sub ρ h1), (hRP ρ hρR).2 (hB0sub ρ h2),
        hdisj ρ hρR _ (hA0sub ρ h1) _ (hB0sub ρ h2)⟩
    have hcardE : (#E : ℝ) = ∑ ρ ∈ Rb₂, (#(U ρ) : ℝ) := by
      rw [hEdef, card_biUnion]
      · push_cast
        rfl
      intro ρ hρ ρ' hρ' hne
      have hd := hRd ρ (hR'R (hRb₂R' (mem_coe.1 hρ))) ρ' (hR'R (hRb₂R' (mem_coe.1 hρ'))) hne
      exact disjoint_of_subset_left
        ((hUsub ρ).trans (product_subset_product (hA0sub ρ) (hB0sub ρ)))
        (disjoint_of_subset_right
          ((hUsub ρ').trans (product_subset_product (hA0sub ρ') (hB0sub ρ'))) hd)
    obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, ν = L ^ (-(1 / 50 : ℝ)) * #P ^ 2 := ⟨_, rfl⟩
    have hν0 : 0 ≤ ν := by rw [hνdef]; positivity
    have hEν : ν ≤ #E := by
      have e1 : L ^ (-(1 / 50 : ℝ)) = ε * L ^ (-(3 / 200 : ℝ)) := by
        rw [hεdef, ← Real.rpow_add hL0]
        norm_num
      rw [hcardE, hνdef, e1]
      calc ε * L ^ (-(3 / 200 : ℝ)) * (#P : ℝ) ^ 2 = ε * (L ^ (-(3 / 200 : ℝ)) * #P ^ 2) := by
            ring
        _ ≤ ε * ∑ ρ ∈ Rb₂, (#ρ.1 * #ρ.2 : ℝ) := mul_le_mul_of_nonneg_left hbig.le hε0
        _ = ∑ ρ ∈ Rb₂, ε * (#ρ.1 * #ρ.2 : ℝ) := by rw [mul_sum]
        _ ≤ _ := sum_le_sum fun ρ hρ => (mem_filter.1 hρ).2.le
    -- the constants of the comparison counts
    obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = CG * (4 + 6 * L) := ⟨_, rfl⟩
    have hc : 0 ≤ c := by rw [hcdef]; positivity
    obtain ⟨Γ, hΓdef⟩ : ∃ Γ : ℝ, Γ = c * #P ^ 3 := ⟨_, rfl⟩
    have hcP : ∀ Y ⊆ P, (#(cmpBetween Y.offDiag Y.offDiag) : ℝ) ≤ c * #Y ^ 3 := by
      intro Y hY
      rw [hcdef]
      exact card_cmp_self_le_log hCG hGK hY
    have hK₀le : K₀ ≤ #P / K₀ := by
      rw [hLdef, Real.exp_log (by positivity)] at hK₀n
      rw [le_div_iff₀ hK₀pos, hK₀def, ← Real.exp_add]
      have : Real.exp (e15 + e15) = Real.exp (2 * e15) := by ring_nf
      rw [this]
      linarith
    have hΓ : ∀ G : Finset (K × K), (∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 ∧ MidRange P K₀ g) →
        ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) ^ 2 ≤ Γ := by
      intro G hG
      have h := sum_sq_matchSet_le_range hCG (hGK _) hK₀2 hK₀le G
        (fun g hg => ⟨(hG g hg).1, (hG g hg).2.1, (hG g hg).2.2⟩)
      refine h.trans ?_
      rw [hΓdef, hcdef]
      have hlog : Real.log (#P / K₀ / K₀) ≤ L := by
        refine Real.log_le_log (by positivity) ?_
        have : (#P : ℝ) / K₀ / K₀ ≤ #P := by
          rw [div_div]
          exact div_le_self hn0.le (by nlinarith)
        linarith
      have : CG * (#P : ℝ) ^ 3 * (4 + 6 * Real.log (#P / K₀ / K₀)) ≤
          CG * (#P : ℝ) ^ 3 * (4 + 6 * L) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    obtain ⟨v₀, hv₀def⟩ : ∃ v₀ : ℝ, v₀ = Real.exp (-(20 * m * H)) * #P := ⟨_, rfl⟩
    have hv₀ : 0 < v₀ := by rw [hv₀def]; positivity
    have hv₀le : ∀ ρ ∈ R', v₀ ≤ vsel ρ := by
      intro ρ hρ
      refine le_trans ?_ (hprop ρ hρ).2.1
      rw [hv₀def]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hn0.le
      have hJm' : (#J : ℝ) ≤ m := by exact_mod_cast hJm
      have : 20 * (#J : ℝ) * H ≤ 20 * m * H :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJm' (by norm_num)) hH0
      linarith
    -- the comparisons among the unpopular segments, pair by pair
    obtain ⟨Bd, hBddef⟩ : ∃ Bd : ℝ, Bd = 3 * (2 * c * #P ^ 3 / T +
        (√((#P + #P) / √T * (2 * c * #P * #P)) * √Γ + (#P + #P) / (v₀ / T ^ 4) * (Γ / K₀)) +
        Γ / T) + Γ / T ^ 35 := ⟨_, rfl⟩
    have hpair : ∀ ρ ∈ Rb₂, ∀ ρ' ∈ Rb₂,
        (#((midCmp P K₀ (Rb₂.biUnion U)).filter fun q => q.1 ∈ U ρ ∧ q.2 ∈ U ρ') : ℝ) ≤
          Bd := by
      intro ρ hρ ρ' hρ'
      have hρ1 := hRb₂R' hρ
      have hρ'1 := hRb₂R' hρ'
      have hρR := hR'R hρ1
      have hρ'R := hR'R hρ'1
      set 𝒬 := (midCmp P K₀ (Rb₂.biUnion U)).filter fun q => q.1 ∈ U ρ ∧ q.2 ∈ U ρ'
        with h𝒬def
      have h𝒬 : ∀ q ∈ 𝒬, q ∈ cmpBetween (A0 ρ ×ˢ B0 ρ) (A0 ρ' ×ˢ B0 ρ') ∧
          MidRange P K₀ (motK q) ∧ MidRange P K₀ (motK (q.1, q.2.swap)) := by
        intro q hq
        obtain ⟨hqm, hq1, hq2⟩ := mem_filter.1 hq
        obtain ⟨hqc, hmid1, hmid2⟩ := mem_midCmp.1 hqm
        obtain ⟨-, -, hd⟩ := mem_cmpBetween.1 hqc
        exact ⟨mem_cmpBetween.2 ⟨hUsub ρ hq1, hUsub ρ' hq2, hd⟩, hmid1, hmid2⟩
      have hU𝒬 : ∀ q ∈ 𝒬, q.1 ∈ unpopSegs (A0 ρ) (B0 ρ)
          (jlab hK J (a ρ) (z ρ) fun k => (hsel ρ k : ℤ)) (m₀ ρ) := fun q hq => by
        have h1 := (mem_filter.1 hq).2.1
        rwa [hU] at h1
      have hnA : ∀ k : ↥J × Fin 2, a ρ k.1.1 k.2 ≠ 0 ∧ ∀ x ∈ A0 ρ, ∀ y ∈ B0 ρ,
          k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
            k.1.1.valuation K (a ρ k.1.1 k.2) := fun k =>
        ⟨(hnorm ρ hρR k.1.1 k.1.2 k.2).1, fun x hx y hy =>
          (hnorm ρ hρR k.1.1 k.1.2 k.2).2.2.2 x (hA0sub ρ hx) y (hB0sub ρ hy)⟩
      have hnA' : ∀ k : ↥J × Fin 2, a ρ' k.1.1 k.2 ≠ 0 ∧ ∀ x ∈ A0 ρ', ∀ y ∈ B0 ρ',
          k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
            k.1.1.valuation K (a ρ' k.1.1 k.2) := fun k =>
        ⟨(hnorm ρ' hρ'R k.1.1 k.1.2 k.2).1, fun x hx y hy =>
          (hnorm ρ' hρ'R k.1.1 k.1.2 k.2).2.2.2 x (hA0sub ρ' hx) y (hB0sub ρ' hy)⟩
      have hb := card_cmp_unpopSegs_le hJ (h := fun k => (hsel ρ k : ℤ))
        hT hc hK₀pos (hvpos ρ hρ1) (by omega) (hm0pos ρ hρ1) (hm₀def ρ).le
        ((hA0sub ρ).trans (hRP ρ hρR).1) ((hB0sub ρ).trans (hRP ρ hρR).2)
        ((hA0sub ρ').trans (hRP ρ' hρ'R).1) ((hB0sub ρ').trans (hRP ρ' hρ'R).2)
        hnA hnA' (hpopA ρ hρ1) (hpopB ρ hρ1) hcP hΓ 𝒬 h𝒬 hU𝒬
      refine hb.trans ?_
      rw [hBddef]
      have hΓ0 : 0 ≤ Γ / K₀ := by rw [hΓdef]; positivity
      have hmono : ((#P : ℝ) + #P) / (vsel ρ / T ^ 4) * (Γ / K₀) ≤
          ((#P : ℝ) + #P) / (v₀ / T ^ 4) * (Γ / K₀) := by
        refine mul_le_mul_of_nonneg_right ?_ hΓ0
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (div_le_div_of_nonneg_right (hv₀le ρ hρ1) (by positivity))
      linarith
    have hmid : (#(midCmp P K₀ E) : ℝ) ≤ #Rb₂ ^ 2 * Bd := card_midCmp_biUnion_le Rb₂ U hpair
    -- the arithmetic of the bound
    have hBd : Bd ≤ 16 * c * #P ^ 3 * (L ^ (-(D / 4)) + T ^ 4 * (#P / v₀) / K₀) := by
      rw [hBddef]
      exact unpop_bound_le hL1 hD0 hTdef hn0 hc hΓdef hK₀pos hv₀ le_rfl
    have hnv₀ : (#P : ℝ) / v₀ = Real.exp (20 * m * H) := by
      rw [hv₀def, Real.exp_neg]
      field_simp
    have hRb2L : (#Rb₂ : ℝ) ≤ L ^ C :=
      (by exact_mod_cast card_le_card (hRb₂R'.trans hR'R) : (#Rb₂ : ℝ) ≤ #R).trans hR
    have hRb22 : (#Rb₂ : ℝ) ^ 2 ≤ (L ^ C) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hRb2L 2
    have hBd'0 : 0 ≤ 16 * c * #P ^ 3 * (L ^ (-(D / 4)) + T ^ 4 * (#P / v₀) / K₀) := by
      have : 0 ≤ L ^ (-(D / 4)) := Real.rpow_nonneg hL0.le _
      positivity
    have hM : (#(midCmp P K₀ E) : ℝ) ≤ (#P : ℝ) ^ 3 * ((L ^ C) ^ 2 * (16 * c *
        (L ^ (-(D / 4)) + T ^ 4 * Real.exp (20 * m * H) / K₀))) := by
      calc (#(midCmp P K₀ E) : ℝ) ≤ #Rb₂ ^ 2 * Bd := hmid
        _ ≤ #Rb₂ ^ 2 * (16 * c * #P ^ 3 * (L ^ (-(D / 4)) + T ^ 4 * (#P / v₀) / K₀)) :=
            mul_le_mul_of_nonneg_left hBd (by positivity)
        _ ≤ (L ^ C) ^ 2 * (16 * c * #P ^ 3 * (L ^ (-(D / 4)) + T ^ 4 * (#P / v₀) / K₀)) :=
            mul_le_mul_of_nonneg_right hRb22 hBd'0
        _ = _ := by rw [hnv₀]; ring
    have hlogK : Real.log K₀ = e15 := by rw [hK₀def, Real.log_exp]
    have hL25 : (L ^ (-(1 / 50 : ℝ))) ^ 2 = L ^ (-(1 / 25 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      norm_num
    have hfinal : max Cd 0 * #P / √L * (4 * (CG * #P ^ 3 * (4 + 6 * Real.log K₀)) +
        (#P : ℝ) ^ 3 * ((L ^ C) ^ 2 * (16 * c *
          (L ^ (-(D / 4)) + T ^ 4 * Real.exp (20 * m * H) / K₀)))) < ν ^ 2 := by
      rw [hlogK]
      have hsL : 0 < √L := Real.sqrt_pos.2 hL0
      obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 4 * (CG * (4 + 6 * e15)) + (L ^ C) ^ 2 * (16 * c *
          (L ^ (-(D / 4)) + T ^ 4 * Real.exp (20 * m * H) / K₀)) := ⟨_, rfl⟩
      have e1 : max Cd 0 * #P / √L * (4 * (CG * #P ^ 3 * (4 + 6 * e15)) +
          (#P : ℝ) ^ 3 * ((L ^ C) ^ 2 * (16 * c *
            (L ^ (-(D / 4)) + T ^ 4 * Real.exp (20 * m * H) / K₀)))) =
          (#P : ℝ) ^ 4 / √L * (max Cd 0 * Z) := by
        rw [hZ]
        ring
      rw [e1]
      have hnum' : max Cd 0 * Z < √L * L ^ (-(1 / 25 : ℝ)) := by
        rw [hZ, hcdef]
        exact hnum
      calc (#P : ℝ) ^ 4 / √L * (max Cd 0 * Z)
          < (#P : ℝ) ^ 4 / √L * (√L * L ^ (-(1 / 25 : ℝ))) :=
            mul_lt_mul_of_pos_left hnum' (by positivity)
        _ = (#P : ℝ) ^ 4 * L ^ (-(1 / 25 : ℝ)) := by
            field_simp
        _ = ν ^ 2 := by
            rw [hνdef, mul_pow, hL25]
            ring
    exact false_of_segs hE hFD hCG (hGK _) hK₀2 hn0 hL0 hν0 hEν hM hfinal
  -- the extraction on the other rectangles
  refine ⟨Rb₁ ∪ Rb₂, union_subset hRb₁R (hRb₂R'.trans hR'R), ?_, ?_⟩
  · have hu := sum_union_inter (s₁ := Rb₁) (s₂ := Rb₂) (f := fun ρ => (#ρ.1 * #ρ.2 : ℝ))
    have hi : 0 ≤ ∑ ρ ∈ Rb₁ ∩ Rb₂, (#ρ.1 * #ρ.2 : ℝ) := sum_nonneg fun _ _ => by positivity
    linarith
  intro ρ hρR hρb hρA
  have hρ1 : ρ ∉ Rb₁ := fun h => hρb (mem_union_left _ h)
  have hρ2 : ρ ∉ Rb₂ := fun h => hρb (mem_union_right _ h)
  have hρ : ρ ∈ R' := mem_filter.2 ⟨hρR, hρ1, hρA⟩
  have hUρ : (#(U ρ) : ℝ) ≤ ε * (#ρ.1 * #ρ.2) := by
    by_contra hlt
    push Not at hlt
    exact hρ2 (mem_filter.2 ⟨hρ, hlt⟩)
  obtain ⟨hh1, hvJ, -, -, hproj⟩ := hprop ρ hρ
  have hA0c := hcardA0 ρ hρ
  have hB0c := hcardB0 ρ hρ
  have hε4 : (11 / 12 : ℝ) ≤ 1 - 4 * ε := by linarith only [hε48]
  have harea : 0 < (#ρ.1 : ℝ) * #ρ.2 := lt_of_lt_of_le (by positivity) hρA
  have hρ1pos : (0 : ℝ) < #ρ.1 := by
    by_contra h0
    push Not at h0
    have : (#ρ.1 : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
    rw [this, zero_mul] at harea
    exact lt_irrefl _ harea
  have hρ2pos : (0 : ℝ) < #ρ.2 := by
    by_contra h0
    push Not at h0
    have : (#ρ.2 : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
    rw [this, mul_zero] at harea
    exact lt_irrefl _ harea
  have hA0pos : 0 < #(A0 ρ) := by
    have : (0 : ℝ) < #(A0 ρ) := by nlinarith
    exact_mod_cast this
  have hB0pos : 0 < #(B0 ρ) := by
    have : (0 : ℝ) < #(B0 ρ) := by nlinarith
    exact_mod_cast this
  have hprod : (#ρ.1 : ℝ) * #ρ.2 ≤ 2 * (#(A0 ρ) * #(B0 ρ)) := by
    have h1 : (1 - 4 * ε) * #ρ.1 * ((1 - 4 * ε) * #ρ.2) ≤ #(A0 ρ) * #(B0 ρ) :=
      mul_le_mul hA0c hB0c (by positivity) (Nat.cast_nonneg _)
    have h2 : (1 / 2 : ℝ) ≤ (1 - 4 * ε) ^ 2 := by nlinarith
    have h3 : (1 / 2 : ℝ) * (#ρ.1 * #ρ.2) ≤ (1 - 4 * ε) ^ 2 * (#ρ.1 * #ρ.2) :=
      mul_le_mul_of_nonneg_right h2 harea.le
    nlinarith
  have hU2 : (#(unpopSegs (A0 ρ) (B0 ρ) (jlab hK J (a ρ) (z ρ) fun k => (hsel ρ k : ℤ))
      (m₀ ρ)) : ℝ) ≤ 2 * ε * #(A0 ρ) * #(B0 ρ) := by
    rw [← hU ρ]
    calc (#(U ρ) : ℝ) ≤ ε * (#ρ.1 * #ρ.2) := hUρ
      _ ≤ ε * (2 * (#(A0 ρ) * #(B0 ρ))) := mul_le_mul_of_nonneg_left hprod hε0
      _ = 2 * ε * #(A0 ρ) * #(B0 ρ) := by ring
  have hA0n : (#(A0 ρ) : ℝ) ≤ #P := by
    exact_mod_cast card_le_card ((hA0sub ρ).trans (hRP ρ hρR).1)
  have hB0n : (#(B0 ρ) : ℝ) ≤ #P := by
    exact_mod_cast card_le_card ((hB0sub ρ).trans (hRP ρ hρR).2)
  have hE := addExtraction_keep (ℓ := jlab hK J (a ρ) (z ρ) fun k => (hsel ρ k : ℤ))
    hT (hvpos ρ hρ) (by linarith only [hε48] : 2 * ε ≤ 1 / 20) hA0pos hB0pos hA0n hB0n
    (hm₀def ρ)
    (hpopA ρ hρ) (hpopB ρ hρ) hU2
  have hE' := hE.enlarge (δ' := 4 * ε) (by positivity) (by linarith only [hε48]) (by positivity)
    (hA0sub ρ) (hB0sub ρ) hA0c hB0c
  have e24 : 10 * (2 * ε) + 4 * ε = 24 * ε := by ring
  rw [e24] at hE'
  obtain ⟨Ak, Bk, hEk⟩ : ∃ Ak Bk : Finset K, AddExtraction ρ.1 ρ.2
      (jlab hK J (a ρ) (z ρ) fun k => (hsel ρ k : ℤ)) T (24 * ε) (vsel ρ) Ak Bk :=
    ⟨_, _, hE'⟩
  refine ⟨hsel ρ, hh1, vsel ρ, Ak, Bk, hvJ, hEk, fun k => ?_⟩
  -- the projections
  have hAsub := hEk.fst_subset
  have h2A : (#ρ.1 : ℝ) ≤ 2 * #Ak := by
    have h1 := hEk.card_fst
    have h2 : 0 ≤ (1 - 48 * ε) * (#ρ.1 : ℝ) :=
      mul_nonneg (by linarith only [hε48]) (Nat.cast_nonneg _)
    linarith only [h1, h2]
  have hint : ∀ x ∈ Ak, ∀ k' : ↥J × Fin 2,
      k'.1.1.valuation K (ncoord hK (a ρ) (z ρ) k'.1.1 k'.2 x) ≤ 1 := fun x hx k' =>
    (nInt_iff (hnorm ρ hρR k'.1.1 k'.1.2 k'.2).1).1
      ((hnorm ρ hρR k'.1.1 k'.1.2 k'.2).2.1 x (hAsub hx))
  rw [card_image_jlab_proj k (hAsub.trans (hRP ρ hρR).1) hint]
  exact hproj Ak hAsub h2A k

end ArithmeticRigidity.AssertionB
