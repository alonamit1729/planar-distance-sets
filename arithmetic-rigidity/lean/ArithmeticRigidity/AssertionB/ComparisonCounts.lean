/-
Counts of equal-length comparisons for points of a number field `K ⊆ ℂ`, as Section 17 of Price's
manuscript (Hexagon 2612.03581v1) uses them. All of them rest on the bound of Guth and Katz for
rich motions (`RichMotionTail`, a theorem of this library: `guthKatz` in `GuthKatzBound.lean`),
and on Cauchy–Schwarz.

"By Sections 2 and 9 we have in either orientation `#{g : k_g ≥ h} ≪ n³/h²` (`h ≥ 2`),
`∑_{l_g(D,E) ≥ 2} l_g(D, E)² ≪ n³ L (αβ)^{3/2}` (15.3), where `l_g(D, E)` counts matches from a set
of mass `α` to one of mass `β`. The second estimate follows by counting comparisons internal to
the respective sets as in §5.2. In particular this second estimate holds for any two subsets of
the original `P`." (Section 15.1)

* `cmpBetween`, `motK`: the comparisons between two sets of segments of `K` (equal length in
  `ℂ`), and the direct motion `z ↦ uz + t` of a comparison, with `|u| = 1`.
* `card_le_sum_motions`: comparisons counted by motions, through their first and second points.
* `sum_sq_matchSet_le_range`: the second statement of (2.1) on a range of multiplicities.
* `card_cmp_self_le`: the comparisons internal to a set `X` number at most
  `C|X|³(4 + 6 log|X|)` (Guth and Katz).
* `sq_card_cmpBetween_le`: Cauchy–Schwarz in the length.
* `sum_offDiag_matches_le`: the repeated matches of a family of motions from `X` to `W` are
  comparisons between them; with the two preceding items this is (15.3).
* `card_cmp_lt_le`, `card_cmp_swap_lt_le`: comparisons whose motion, in either target order, has
  fewer than `K₀` matches number at most `C n³ (4 + 6 log(K₀/2))` (the ends of the middle range).
* `sq_card_le_D_mul_cmp`: the lower bound by Cauchy–Schwarz on distances, behind the rectangle
  bound of Section 11.1 at `S = L`.
-/
import ArithmeticRigidity.AssertionB.ResidueClasses

open Finset

namespace ArithmeticRigidity.AssertionB

section Counts

variable {K : IntermediateField ℚ ℂ}

/-- The comparisons between two sets of segments of points of `K`: the pairs `(σ, τ)`, `σ ∈ E`,
`τ ∈ E'`, whose segments have equal length in `ℂ`. -/
noncomputable def cmpBetween (E E' : Finset (K × K)) : Finset ((K × K) × (K × K)) :=
  (E ×ˢ E').filter fun q => ‖(q.1.1 : ℂ) - q.1.2‖ = ‖(q.2.1 : ℂ) - q.2.2‖

/-- The direct motion `z ↦ uz + t` of a comparison `((x, y), (x', y'))`, as the pair `(u, t)`:
`u = (x' − y')/(x − y)`, `t = x' − ux`. -/
noncomputable def motK (q : (K × K) × (K × K)) : K × K :=
  ((q.2.1 - q.2.2) / (q.1.1 - q.1.2), q.2.1 - (q.2.1 - q.2.2) / (q.1.1 - q.1.2) * q.1.1)

theorem mem_cmpBetween {E E' : Finset (K × K)} {q : (K × K) × (K × K)} :
    q ∈ cmpBetween E E' ↔ q.1 ∈ E ∧ q.2 ∈ E' ∧ ‖(q.1.1 : ℂ) - q.1.2‖ = ‖(q.2.1 : ℂ) - q.2.2‖ := by
  simp only [cmpBetween, mem_filter, mem_product, and_assoc]

theorem motK_apply_fst (q : (K × K) × (K × K)) : (motK q).1 * q.1.1 + (motK q).2 = q.2.1 := by
  simp only [motK]; ring

theorem motK_apply_snd {q : (K × K) × (K × K)} (h : q.1.1 ≠ q.1.2) :
    (motK q).1 * q.1.2 + (motK q).2 = q.2.2 := by
  have hd : q.1.1 - q.1.2 ≠ 0 := sub_ne_zero.2 h
  simp only [motK]
  field_simp
  ring

theorem motK_sub {q : (K × K) × (K × K)} (h : q.1.1 ≠ q.1.2) :
    q.2.1 - q.2.2 = (motK q).1 * (q.1.1 - q.1.2) := by
  have hd : q.1.1 - q.1.2 ≠ 0 := sub_ne_zero.2 h
  simp only [motK]
  field_simp

/-- The motion of a comparison has a multiplier of modulus one. -/
theorem norm_motK {q : (K × K) × (K × K)} (h : q.1.1 ≠ q.1.2)
    (hd : ‖(q.1.1 : ℂ) - q.1.2‖ = ‖(q.2.1 : ℂ) - q.2.2‖) : ‖((motK q).1 : ℂ)‖ = 1 := by
  have hne : (q.1.1 : ℂ) - q.1.2 ≠ 0 := sub_ne_zero.2 fun e => h (Subtype.ext e)
  simp only [motK, IntermediateField.coe_div, AddSubgroupClass.coe_sub, norm_div]
  rw [← hd]
  exact div_self (norm_ne_zero_iff.2 hne)

/-- **Comparisons counted by motions**: if the first point of each comparison of `𝒬` lies in
`F g` and the second in `S g`, `g` its motion, then `|𝒬| ≤ ∑_g |F g| |S g|`. -/
theorem card_le_sum_motions {𝒬 : Finset ((K × K) × (K × K))} (h𝒬 : ∀ q ∈ 𝒬, q.1.1 ≠ q.1.2)
    (F S : K × K → Finset K) (hF : ∀ q ∈ 𝒬, q.1.1 ∈ F (motK q))
    (hS : ∀ q ∈ 𝒬, q.1.2 ∈ S (motK q)) :
    #𝒬 ≤ ∑ g ∈ 𝒬.image motK, #(F g) * #(S g) := by
  rw [card_eq_sum_card_image motK 𝒬]
  refine sum_le_sum fun g _ => ?_
  rw [← card_product]
  refine card_le_card_of_injOn (fun q => (q.1.1, q.1.2)) ?_ ?_
  · intro q hq
    obtain ⟨hq, hg⟩ := mem_filter.1 hq
    rw [← hg]
    exact mem_product.2 ⟨hF q hq, hS q hq⟩
  · intro q hq q' hq' he
    obtain ⟨hq, hg⟩ := mem_filter.1 hq
    obtain ⟨hq', hg'⟩ := mem_filter.1 hq'
    simp only [Prod.mk.injEq] at he
    have e1 : q.2.1 = q'.2.1 := by
      rw [← motK_apply_fst q, ← motK_apply_fst q', hg, hg', he.1]
    have e2 : q.2.2 = q'.2.2 := by
      rw [← motK_apply_snd (h𝒬 q hq), ← motK_apply_snd (h𝒬 q' hq'), hg, hg', he.2]
    exact Prod.ext (Prod.ext he.1 he.2) (Prod.ext e1 e2)

/-- The comparison is determined by its first segment and its motion. -/
theorem eq_of_motK_eq {q q' : (K × K) × (K × K)} (h : q.1.1 ≠ q.1.2) (hg : motK q = motK q')
    (h1 : q.1 = q'.1) : q = q' := by
  have h' : q'.1.1 ≠ q'.1.2 := h1 ▸ h
  have e1 : q.2.1 = q'.2.1 := by
    rw [← motK_apply_fst q, ← motK_apply_fst q', hg, h1]
  have e2 : q.2.2 = q'.2.2 := by
    rw [← motK_apply_snd h, ← motK_apply_snd h', hg, h1]
  exact Prod.ext h1 (Prod.ext e1 e2)

/-- **Comparisons counted by any motion** that determines the comparison with its first segment:
`|𝒬| ≤ ∑_g |F g| |S g|` if the first point of each comparison lies in `F g` and the second in
`S g`, `g = μ q`. -/
theorem card_le_sum_of_motion {𝒬 : Finset ((K × K) × (K × K))} (μ : (K × K) × (K × K) → K × K)
    (hμ : ∀ q ∈ 𝒬, ∀ q' ∈ 𝒬, μ q = μ q' → q.1 = q'.1 → q = q')
    (F S : K × K → Finset K) (hF : ∀ q ∈ 𝒬, q.1.1 ∈ F (μ q))
    (hS : ∀ q ∈ 𝒬, q.1.2 ∈ S (μ q)) :
    #𝒬 ≤ ∑ g ∈ 𝒬.image μ, #(F g) * #(S g) := by
  rw [card_eq_sum_card_image μ 𝒬]
  refine sum_le_sum fun g _ => ?_
  rw [← card_product]
  refine card_le_card_of_injOn (fun q => (q.1.1, q.1.2)) ?_ ?_
  · intro q hq
    obtain ⟨hq, hg⟩ := mem_filter.1 hq
    rw [← hg]
    exact mem_product.2 ⟨hF q hq, hS q hq⟩
  · intro q hq q' hq' he
    obtain ⟨hq, hg⟩ := mem_filter.1 hq
    obtain ⟨hq', hg'⟩ := mem_filter.1 hq'
    simp only [Prod.mk.injEq] at he
    exact hμ q hq q' hq' (hg.trans hg'.symm) (Prod.ext he.1 he.2)

/-- **The second statement of (2.1) on a range of multiplicities**: over motions `g = (u, t)`
with `|u| = 1` and `l ≤ k_g ≤ u'`, `2 ≤ l`, `∑ k_g² ≤ C n³ (4 + 6 log(u'/l))`. -/
theorem sum_sq_matchSet_le_range {P : Finset K} {C l u : ℝ} (hC : 0 ≤ C)
    (hGK : RichMotionTail (P.image (algebraMap K ℂ)) C) (hl : 2 ≤ l) (hlu : l ≤ u)
    (G : Finset (K × K))
    (hG : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 ∧ l ≤ (#(matchSet P g.1 g.2) : ℝ) ∧
      (#(matchSet P g.1 g.2) : ℝ) ≤ u) :
    ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) ^ 2 ≤ C * (#P : ℝ) ^ 3 * (4 + 6 * Real.log (u / l)) := by
  have hinj : Function.Injective (algebraMap K ℂ) := (algebraMap K ℂ).injective
  have hcardP : #(P.image (algebraMap K ℂ)) = #P := card_image_of_injective _ hinj
  refine sum_sq_le_of_tail (fun g : K × K => (#(matchSet P g.1 g.2) : ℝ))
    (by linarith) (by positivity) G ?_ (fun g hg => (hG g hg).2) hlu
  intro S hS r hr hSr
  have hmap : Function.Injective (Prod.map (algebraMap K ℂ) (algebraMap K ℂ)) :=
    hinj.prodMap hinj
  have h := hGK (S.image (Prod.map (algebraMap K ℂ) (algebraMap K ℂ))) r (hl.trans hr) (by
    intro m hm
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hm
    refine ⟨(hG g (hS hg)).1, ?_⟩
    simp only [Prod.map_fst, Prod.map_snd]
    rw [card_matchSet_image]
    exact hSr g hg)
  rw [card_image_of_injective _ hmap, hcardP] at h
  exact h

/-- The first and second points of a comparison of `X` are matches of its motion. -/
theorem mem_matchSet_of_cmp {X : Finset K} {q : (K × K) × (K × K)}
    (hq : q ∈ cmpBetween X.offDiag X.offDiag) :
    q.1.1 ∈ matchSet X (motK q).1 (motK q).2 ∧ q.1.2 ∈ matchSet X (motK q).1 (motK q).2 := by
  obtain ⟨h1, h2, -⟩ := mem_cmpBetween.1 hq
  obtain ⟨hx, hy, hxy⟩ := mem_offDiag.1 h1
  obtain ⟨hx', hy', -⟩ := mem_offDiag.1 h2
  refine ⟨mem_filter.2 ⟨hx, ?_⟩, mem_filter.2 ⟨hy, ?_⟩⟩
  · rw [motK_apply_fst]; exact hx'
  · rw [motK_apply_snd hxy]; exact hy'

/-- **Guth and Katz for the comparisons internal to a set**: at most `C|X|³(4 + 6 log|X|)`. -/
theorem card_cmp_self_le {X : Finset K} {C : ℝ} (hC : 0 ≤ C)
    (hGK : RichMotionTail (X.image (algebraMap K ℂ)) C) :
    (#(cmpBetween X.offDiag X.offDiag) : ℝ) ≤ C * #X ^ 3 * (4 + 6 * Real.log #X) := by
  rcases lt_or_ge #X 2 with hX | hX
  · have h0 : X.offDiag = ∅ := by
      rw [← card_eq_zero, offDiag_card]
      interval_cases h : #X <;> simp
    rw [h0]
    simp only [cmpBetween, empty_product, filter_empty, card_empty, Nat.cast_zero]
    have : (0 : ℝ) ≤ Real.log #X := Real.log_natCast_nonneg _
    positivity
  have hX2 : (2 : ℝ) ≤ #X := by exact_mod_cast hX
  set 𝒬 := cmpBetween X.offDiag X.offDiag with h𝒬
  have h1 := card_le_sum_motions (𝒬 := 𝒬)
    (fun q hq => (mem_offDiag.1 (mem_cmpBetween.1 hq).1).2.2)
    (fun g => matchSet X g.1 g.2) (fun g => matchSet X g.1 g.2)
    (fun q hq => (mem_matchSet_of_cmp hq).1) (fun q hq => (mem_matchSet_of_cmp hq).2)
  have h2 := sum_sq_matchSet_le_range hC hGK le_rfl hX2 (𝒬.image motK) (by
    intro g hg
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
    obtain ⟨h1, -, hd⟩ := mem_cmpBetween.1 hq
    have hxy := (mem_offDiag.1 h1).2.2
    refine ⟨norm_motK hxy hd, ?_, by exact_mod_cast card_filter_le _ _⟩
    have hsub : ({q.1.1, q.1.2} : Finset K) ⊆ matchSet X (motK q).1 (motK q).2 := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · exact (mem_matchSet_of_cmp hq).1
      · rw [mem_singleton.1 hw]; exact (mem_matchSet_of_cmp hq).2
    have := card_le_card hsub
    rw [card_pair hxy] at this
    exact_mod_cast this)
  have hlog : Real.log ((#X : ℝ) / 2) ≤ Real.log #X :=
    Real.log_le_log (by linarith) (by linarith)
  calc (#𝒬 : ℝ) ≤ ∑ g ∈ 𝒬.image motK, (#(matchSet X g.1 g.2) : ℝ) ^ 2 := by
        have := (Nat.cast_le (α := ℝ)).2 h1
        push_cast at this
        simpa [sq] using this
    _ ≤ C * #X ^ 3 * (4 + 6 * Real.log (#X / 2)) := h2
    _ ≤ C * #X ^ 3 * (4 + 6 * Real.log #X) := by gcongr

/-- **Cauchy–Schwarz in the length**: `|cmp(X, W)|² ≤ |cmp(X, X)| |cmp(W, W)|`. -/
theorem sq_card_cmpBetween_le (X W : Finset (K × K)) :
    (#(cmpBetween X W) : ℝ) ^ 2 ≤ #(cmpBetween X X) * #(cmpBetween W W) := by
  classical
  set len : K × K → ℝ := fun σ => ‖(σ.1 : ℂ) - σ.2‖ with hlen
  set Δ := (X ∪ W).image len with hΔ
  have hsplit : ∀ E E' : Finset (K × K), E ⊆ X ∪ W →
      #(cmpBetween E E') = ∑ d ∈ Δ, #(E.filter fun σ => len σ = d) *
        #(E'.filter fun σ => len σ = d) := by
    intro E E' hE
    have hmaps : Set.MapsTo (fun q : (K × K) × (K × K) => len q.1) (cmpBetween E E') Δ :=
      fun q hq => mem_image_of_mem _ (hE (mem_cmpBetween.1 hq).1)
    rw [card_eq_sum_card_fiberwise hmaps]
    refine sum_congr rfl fun d _ => ?_
    rw [← card_product]
    congr 1
    ext q
    simp only [mem_filter, mem_cmpBetween, mem_product, hlen]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
    · rintro ⟨⟨h1, h4⟩, h2, h5⟩
      exact ⟨⟨h1, h2, h4.trans h5.symm⟩, h4⟩
  have hX := hsplit X W subset_union_left
  have hXX := hsplit X X subset_union_left
  have hWW := hsplit W W subset_union_right
  rw [hX, hXX, hWW]
  push_cast
  simpa [sq] using sum_mul_sq_le_sq_mul_sq Δ (fun d => (#(X.filter fun σ => len σ = d) : ℝ))
    (fun d => (#(W.filter fun σ => len σ = d) : ℝ))

/-- **Repeated matches are comparisons**: for distinct motions `g = (u, t)`, `|u| = 1`, and sets
`F g ⊆ X` whose distinct points `g` takes to segments of `Woff`, the ordered pairs of distinct
points of the `F g` number at most the comparisons between the segments of `X` and `Woff`. -/
theorem sum_offDiag_le_cmp (X : Finset K) (Woff : Finset (K × K)) (Gs : Finset (K × K))
    (hGs : ∀ g ∈ Gs, ‖(g.1 : ℂ)‖ = 1) (F : K × K → Finset K) (hF : ∀ g ∈ Gs, F g ⊆ X)
    (hW : ∀ g ∈ Gs, ∀ z ∈ F g, ∀ z' ∈ F g, z ≠ z' →
      (g.1 * z + g.2, g.1 * z' + g.2) ∈ Woff) :
    ∑ g ∈ Gs, #((F g).offDiag) ≤ #(cmpBetween X.offDiag Woff) := by
  rw [← card_sigma]
  refine card_le_card_of_injOn
    (fun p => ((p.2.1, p.2.2), (p.1.1 * p.2.1 + p.1.2, p.1.1 * p.2.2 + p.1.2))) ?_ ?_
  · intro p hp
    obtain ⟨hg, hp⟩ := mem_sigma.1 hp
    obtain ⟨h1, h2, h12⟩ := mem_offDiag.1 hp
    refine mem_cmpBetween.2 ⟨mem_offDiag.2 ⟨hF _ hg h1, hF _ hg h2, h12⟩,
      hW _ hg _ h1 _ h2 h12, ?_⟩
    have : (p.1.1 * p.2.1 + p.1.2 : K) - (p.1.1 * p.2.2 + p.1.2) = p.1.1 * (p.2.1 - p.2.2) := by
      ring
    simp only
    rw [← AddSubgroupClass.coe_sub (p.fst.1 * p.snd.1 + p.fst.2), this,
      IntermediateField.coe_mul, norm_mul, hGs p.1 hg, one_mul, AddSubgroupClass.coe_sub]
  · intro p hp p' hp' he
    obtain ⟨hg, hp⟩ := mem_sigma.1 hp
    obtain ⟨hg', hp'⟩ := mem_sigma.1 hp'
    obtain ⟨-, -, h12⟩ := mem_offDiag.1 hp
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨e1, e2⟩, e3, e4⟩ := he
    have hd : p.2.1 - p.2.2 ≠ 0 := sub_ne_zero.2 h12
    have hu : p.1.1 = p'.1.1 := by
      have : p.1.1 * (p.2.1 - p.2.2) = p'.1.1 * (p.2.1 - p.2.2) := by
        rw [e1, e2] at *
        linear_combination e3 - e4
      exact mul_right_cancel₀ hd this
    have ht : p.1.2 = p'.1.2 := by
      rw [e1, hu] at e3
      exact add_left_cancel e3
    obtain ⟨⟨u, t⟩, ⟨x, y⟩⟩ := p
    obtain ⟨⟨u', t'⟩, ⟨x', y'⟩⟩ := p'
    simp only at hu ht e1 e2
    subst hu ht e1 e2
    rfl

/-- The case of matches from `X` to `W`. -/
theorem sum_offDiag_matches_le (X W : Finset K) (Gs : Finset (K × K))
    (hGs : ∀ g ∈ Gs, ‖(g.1 : ℂ)‖ = 1) :
    ∑ g ∈ Gs, #((X.filter fun x => g.1 * x + g.2 ∈ W).offDiag) ≤
      #(cmpBetween X.offDiag W.offDiag) := by
  refine sum_offDiag_le_cmp X W.offDiag Gs hGs _ (fun g _ => filter_subset _ _) ?_
  intro g hg z hz z' hz' hzz'
  have hu : g.1 ≠ 0 := by
    intro h0
    have := hGs g hg
    rw [h0] at this
    simp at this
  refine mem_offDiag.2 ⟨(mem_filter.1 hz).2, (mem_filter.1 hz').2, fun e => hzz' ?_⟩
  exact mul_left_cancel₀ hu (add_right_cancel e)

/-- Comparisons with a union of sets of segments. -/
theorem card_cmp_biUnion_le {ι : Type*} [DecidableEq ι] (X : Finset (K × K)) (𝒯 : Finset ι)
    (f : ι → Finset (K × K)) :
    #(cmpBetween X (𝒯.biUnion f)) ≤ ∑ T ∈ 𝒯, #(cmpBetween X (f T)) := by
  refine (card_le_card ?_).trans card_biUnion_le
  intro q hq
  obtain ⟨h1, h2, h3⟩ := mem_cmpBetween.1 hq
  obtain ⟨T, hT, h2⟩ := mem_biUnion.1 h2
  exact mem_biUnion.2 ⟨T, hT, mem_cmpBetween.2 ⟨h1, h2, h3⟩⟩

/-- **Guth and Katz for the comparisons between two sets**, from `card_cmp_self_le` and
Cauchy–Schwarz: if the internal comparisons of `A` and `B` number at most `c|A|³` and `c|B|³`,
those between them number at most `c|A||B|√(|A||B|)`. -/
theorem card_cmp_le_of_energy {A B : Finset K} {c : ℝ} (hc : 0 ≤ c)
    (hA : (#(cmpBetween A.offDiag A.offDiag) : ℝ) ≤ c * #A ^ 3)
    (hB : (#(cmpBetween B.offDiag B.offDiag) : ℝ) ≤ c * #B ^ 3) :
    (#(cmpBetween A.offDiag B.offDiag) : ℝ) ≤ c * (#A * #B) * √(#A * #B) := by
  have h := sq_card_cmpBetween_le A.offDiag B.offDiag
  have hab : (0 : ℝ) ≤ #A * #B := by positivity
  have h2 : (#(cmpBetween A.offDiag B.offDiag) : ℝ) ^ 2 ≤ (c * (#A * #B) * √(#A * #B)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hab]
    calc _ ≤ _ := h
      _ ≤ (c * #A ^ 3) * (c * #B ^ 3) := mul_le_mul hA hB (by positivity) (by positivity)
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h2

/-- The internal comparisons of a subset of `P`: `c = C(4 + 6 log(2|P|))` in the preceding
statement. -/
theorem card_cmp_self_le_log {P X : Finset K} {C : ℝ} (hC : 0 ≤ C)
    (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C) (hX : X ⊆ P) :
    (#(cmpBetween X.offDiag X.offDiag) : ℝ) ≤
      C * (4 + 6 * Real.log (2 * #P)) * #X ^ 3 := by
  have h := card_cmp_self_le hC (hGK (X.image (algebraMap K ℂ)))
  rcases Nat.eq_zero_or_pos #X with h0 | hpos
  · rw [card_eq_zero.1 h0]
    simp [cmpBetween]
  have hle : Real.log #X ≤ Real.log (2 * #P) := by
    refine Real.log_le_log (by exact_mod_cast hpos) ?_
    have := card_le_card hX
    have : (#X : ℝ) ≤ #P := by exact_mod_cast this
    linarith
  calc _ ≤ C * #X ^ 3 * (4 + 6 * Real.log #X) := h
    _ ≤ C * #X ^ 3 * (4 + 6 * Real.log (2 * #P)) := by gcongr
    _ = _ := by ring

/-- **Comparisons by motions, repeated and single matches** (the pattern of Section 17.4). Each
comparison of `𝒬` has its first point in `F g` and its second in `S g`, `g = μ q` in the middle
range (`k_g ≥ K₀`, `∑ k_g² ≤ M`); `|S g| ≤ B g + s₀`. Then
`|𝒬| ≤ √(2 ∑_g |F g|(|F g| − 1)) √(∑ B_g²) + (1 + s₀) M / K₀`. -/
theorem card_le_of_split {P : Finset K} {𝒬 : Finset ((K × K) × (K × K))}
    (μ : (K × K) × (K × K) → K × K)
    (hμ : ∀ q ∈ 𝒬, ∀ q' ∈ 𝒬, μ q = μ q' → q.1 = q'.1 → q = q')
    (F S : K × K → Finset K) (hF : ∀ q ∈ 𝒬, q.1.1 ∈ F (μ q))
    (hS : ∀ q ∈ 𝒬, q.1.2 ∈ S (μ q)) {K₀ M MB EF s₀ : ℝ} (hK₀ : 0 < K₀) (hs₀ : 0 ≤ s₀)
    (hFm : ∀ g ∈ 𝒬.image μ, F g ⊆ matchSet P g.1 g.2)
    (hSm : ∀ g ∈ 𝒬.image μ, S g ⊆ matchSet P g.1 g.2)
    (hk : ∀ g ∈ 𝒬.image μ, K₀ ≤ #(matchSet P g.1 g.2))
    (hM : ∑ g ∈ 𝒬.image μ, (#(matchSet P g.1 g.2) : ℝ) ^ 2 ≤ M)
    (B : K × K → ℝ) (hSB : ∀ g ∈ 𝒬.image μ, (#(S g) : ℝ) ≤ B g + s₀)
    (hMB : ∑ g ∈ 𝒬.image μ, B g ^ 2 ≤ MB)
    (hEF : ∑ g ∈ 𝒬.image μ, (#(F g).offDiag : ℝ) ≤ EF) :
    (#𝒬 : ℝ) ≤ √(2 * EF) * √MB + (1 + s₀) * M / K₀ := by
  set Gs := 𝒬.image μ with hGs
  set k : K × K → ℝ := fun g => (#(matchSet P g.1 g.2) : ℝ) with hk_def
  have h1 : (#𝒬 : ℝ) ≤ ∑ g ∈ Gs, (#(F g) : ℝ) * #(S g) := by
    exact_mod_cast card_le_sum_of_motion μ hμ F S hF hS
  have hkk : ∀ g ∈ Gs, k g ≤ k g ^ 2 / K₀ := by
    intro g hg
    have hkg : K₀ ≤ k g := hk g hg
    rw [le_div_iff₀ hK₀, sq]
    exact mul_le_mul_of_nonneg_left hkg (by linarith)
  have hpt : ∀ g ∈ Gs, (#(F g) : ℝ) * #(S g) ≤
      (if 2 ≤ #(F g) then (#(F g) : ℝ) * B g else 0) + (1 + s₀) * (k g ^ 2 / K₀) := by
    intro g hg
    have hFk : (#(F g) : ℝ) ≤ k g := by
      simp only [hk_def]; exact_mod_cast card_le_card (hFm g hg)
    have hSk : (#(S g) : ℝ) ≤ k g := by
      simp only [hk_def]; exact_mod_cast card_le_card (hSm g hg)
    have hq0 : 0 ≤ k g ^ 2 / K₀ := by positivity
    split_ifs with h2
    · have := hSB g hg
      have hF0 : (0 : ℝ) ≤ #(F g) := by positivity
      calc (#(F g) : ℝ) * #(S g) ≤ #(F g) * (B g + s₀) := mul_le_mul_of_nonneg_left this hF0
        _ = #(F g) * B g + s₀ * #(F g) := by ring
        _ ≤ #(F g) * B g + s₀ * (k g ^ 2 / K₀) := by
          gcongr
          exact hFk.trans (hkk g hg)
        _ ≤ _ := by nlinarith
    · have hF1 : (#(F g) : ℝ) ≤ 1 := by
        have : #(F g) ≤ 1 := by omega
        exact_mod_cast this
      calc (#(F g) : ℝ) * #(S g) ≤ 1 * #(S g) := by gcongr
        _ ≤ k g ^ 2 / K₀ := by rw [one_mul]; exact hSk.trans (hkk g hg)
        _ ≤ _ := by nlinarith
  have h2 : ∑ g ∈ Gs, (#(F g) : ℝ) * #(S g) ≤
      ∑ g ∈ Gs.filter (fun g => 2 ≤ #(F g)), (#(F g) : ℝ) * B g + (1 + s₀) * M / K₀ := by
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib, ← sum_filter, ← mul_sum, ← sum_div, mul_div_assoc]
    gcongr
  have h3 : ∑ g ∈ Gs.filter (fun g => 2 ≤ #(F g)), (#(F g) : ℝ) ^ 2 ≤ 2 * EF := by
    have : ∀ g ∈ Gs.filter (fun g => 2 ≤ #(F g)), (#(F g) : ℝ) ^ 2 ≤
        2 * (#(F g).offDiag : ℝ) := by
      intro g hg
      have h2g : (2 : ℝ) ≤ #(F g) := by exact_mod_cast (mem_filter.1 hg).2
      rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
      nlinarith
    refine (sum_le_sum this).trans ?_
    rw [← mul_sum]
    gcongr
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity)).trans hEF
  have h4 : ∑ g ∈ Gs.filter (fun g => 2 ≤ #(F g)), B g ^ 2 ≤ MB :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans hMB
  have h5 := Real.sum_mul_le_sqrt_mul_sqrt (Gs.filter (fun g => 2 ≤ #(F g)))
    (fun g => (#(F g) : ℝ)) B
  calc (#𝒬 : ℝ) ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ √(2 * EF) * √MB + (1 + s₀) * M / K₀ := by
      gcongr
      refine h5.trans ?_
      gcongr

/-- The comparisons whose motion has fewer than `K₀` matches number at most
`C n³ (4 + 6 log(K₀/2))` (the lower end of the middle range, by Guth and Katz). -/
theorem card_cmp_lt_le {P : Finset K} {C K₀ : ℝ} (hC : 0 ≤ C)
    (hGK : RichMotionTail (P.image (algebraMap K ℂ)) C) (hK₀ : 2 ≤ K₀) :
    (#((cmpBetween P.offDiag P.offDiag).filter fun q =>
      (#(matchSet P (motK q).1 (motK q).2) : ℝ) < K₀) : ℝ) ≤
      C * #P ^ 3 * (4 + 6 * Real.log (K₀ / 2)) := by
  set 𝒬 := (cmpBetween P.offDiag P.offDiag).filter fun q =>
    (#(matchSet P (motK q).1 (motK q).2) : ℝ) < K₀ with h𝒬
  have hmem : ∀ q ∈ 𝒬, q ∈ cmpBetween P.offDiag P.offDiag := fun q hq => (mem_filter.1 hq).1
  have h1 := card_le_sum_motions (𝒬 := 𝒬)
    (fun q hq => (mem_offDiag.1 (mem_cmpBetween.1 (hmem q hq)).1).2.2)
    (fun g => matchSet P g.1 g.2) (fun g => matchSet P g.1 g.2)
    (fun q hq => (mem_matchSet_of_cmp (hmem q hq)).1)
    (fun q hq => (mem_matchSet_of_cmp (hmem q hq)).2)
  have h2 := sum_sq_matchSet_le_range hC hGK le_rfl hK₀ (𝒬.image motK) (by
    intro g hg
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
    obtain ⟨hq, hlt⟩ := mem_filter.1 hq
    obtain ⟨h1, -, hd⟩ := mem_cmpBetween.1 hq
    have hxy := (mem_offDiag.1 h1).2.2
    refine ⟨norm_motK hxy hd, ?_, hlt.le⟩
    have hsub : ({q.1.1, q.1.2} : Finset K) ⊆ matchSet P (motK q).1 (motK q).2 := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · exact (mem_matchSet_of_cmp hq).1
      · rw [mem_singleton.1 hw]; exact (mem_matchSet_of_cmp hq).2
    have := card_le_card hsub
    rw [card_pair hxy] at this
    exact_mod_cast this)
  calc (#𝒬 : ℝ) ≤ ∑ g ∈ 𝒬.image motK, (#(matchSet P g.1 g.2) : ℝ) ^ 2 := by
        have := (Nat.cast_le (α := ℝ)).2 h1
        push_cast at this
        simpa [sq] using this
    _ ≤ _ := h2

/-- The same for the motion of the other target order, `x ↦ y'`, `y ↦ x'`. -/
theorem card_cmp_swap_lt_le {P : Finset K} {C K₀ : ℝ} (hC : 0 ≤ C)
    (hGK : RichMotionTail (P.image (algebraMap K ℂ)) C) (hK₀ : 2 ≤ K₀) :
    (#((cmpBetween P.offDiag P.offDiag).filter fun q =>
      (#(matchSet P (motK (q.1, q.2.swap)).1 (motK (q.1, q.2.swap)).2) : ℝ) < K₀) : ℝ) ≤
      C * #P ^ 3 * (4 + 6 * Real.log (K₀ / 2)) := by
  refine le_trans (le_of_eq (Nat.cast_inj.2 ?_)) (card_cmp_lt_le hC hGK hK₀)
  refine card_bij (fun q _ => (q.1, q.2.swap)) ?_ ?_ ?_
  · intro q hq
    obtain ⟨hq, hlt⟩ := mem_filter.1 hq
    obtain ⟨h1, h2, hd⟩ := mem_cmpBetween.1 hq
    obtain ⟨hx, hy, hxy⟩ := mem_offDiag.1 h2
    refine mem_filter.2 ⟨mem_cmpBetween.2 ⟨h1, mem_offDiag.2 ⟨hy, hx, hxy.symm⟩, ?_⟩, hlt⟩
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hd, norm_sub_rev]
  · intro q _ q' _ he
    simp only [Prod.mk.injEq, Prod.swap_inj] at he
    exact Prod.ext he.1 he.2
  · intro q hq
    obtain ⟨hq, hlt⟩ := mem_filter.1 hq
    obtain ⟨h1, h2, hd⟩ := mem_cmpBetween.1 hq
    obtain ⟨hx, hy, hxy⟩ := mem_offDiag.1 h2
    refine ⟨(q.1, q.2.swap), mem_filter.2 ⟨mem_cmpBetween.2 ⟨h1,
      mem_offDiag.2 ⟨hy, hx, hxy.symm⟩, ?_⟩, ?_⟩, by simp⟩
    · simp only [Prod.fst_swap, Prod.snd_swap]
      rw [hd, norm_sub_rev]
    · simpa using hlt

/-- **The lower bound by Cauchy–Schwarz on distances**: a set `E` of segments of `P` has
`|E|² ≤ D(P) N`, where `N` is the number of comparisons among the segments of `E`. -/
theorem sq_card_le_D_mul_cmp (P : Finset K) {E : Finset (K × K)} (hE : E ⊆ P.offDiag) :
    (#E : ℝ) ^ 2 ≤ D (P.image (algebraMap K ℂ)) * #(cmpBetween E E) := by
  classical
  set ι := algebraMap K ℂ with hι
  have hinj : Function.Injective ι := ι.injective
  have hmap : Function.Injective (Prod.map ι ι) := hinj.prodMap hinj
  set E' := E.image (Prod.map ι ι) with hE'
  have hE'sub : E' ⊆ (P.image ι).offDiag := by
    intro σ hσ
    obtain ⟨τ, hτ, rfl⟩ := mem_image.1 hσ
    obtain ⟨h1, h2, h12⟩ := mem_offDiag.1 (hE hτ)
    exact mem_offDiag.2 ⟨mem_image_of_mem _ h1, mem_image_of_mem _ h2,
      fun e => h12 (hinj e)⟩
  have h := sq_card_le_D_mul (P.image ι) hE'sub
  have hmap2 : Function.Injective (Prod.map (Prod.map ι ι) (Prod.map ι ι)) :=
    hmap.prodMap hmap
  have himg : (E' ×ˢ E').filter (fun q => dist q.1.1 q.1.2 = dist q.2.1 q.2.2) =
      (cmpBetween E E).image (Prod.map (Prod.map ι ι) (Prod.map ι ι)) := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [mem_filter, mem_product, hE', mem_image, Prod.exists, Prod.map_apply,
      Prod.mk.injEq, mem_cmpBetween, dist_eq_norm]
    constructor
    · rintro ⟨⟨⟨x, y, hxy, rfl, rfl⟩, ⟨z, w, hzw, rfl, rfl⟩⟩, hdist⟩
      exact ⟨x, y, z, w, ⟨hxy, hzw, hdist⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
    · rintro ⟨x, y, z, w, ⟨hxy, hzw, hdist⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨⟨⟨x, y, hxy, rfl, rfl⟩, ⟨z, w, hzw, rfl, rfl⟩⟩, hdist⟩
  rw [card_image_of_injective _ hmap, himg, card_image_of_injective _ hmap2] at h
  exact h

end Counts

end ArithmeticRigidity.AssertionB
