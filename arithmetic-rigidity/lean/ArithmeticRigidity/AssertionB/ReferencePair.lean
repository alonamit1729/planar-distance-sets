/-
Section 11.5 of Price's manuscript (Hexagon 2612.03581v1), its second part over all rectangles,
at `S = L`: the rectangle bound after the further removals, the restrictions of Section 11.4 in
both directions, and the pigeonhole of a rectangle pair.

"Second, after any further removal of `o(1)` of each retained side, one can choose two rectangles
`ρ, ρ′`, a family `M` of at least `n³LS^{−O_C(1)}` comparisons between these rectangles after the
removals, and a reference in-order motion `g₀` from this rectangle pair. For the in-order motion
`g` of every comparison in `M` we have the middle range and, with `X = X_ρ`,
`|X − G_{g₀}^{−1}G_g X| ≤ S^{O_C(1)}|X|` (11.7). Moreover for any sublist of coordinates the sizes
of the projections of `X_ρ` and `X_ρ′` at first residues are comparable within `S^{O_C(1)}`. These
statements refer to the label sets in (11.1) before the further removals.
To prove this apply the rectangle bound after the removals. Use §11.4's incidence restrictions on
the first match of `g`, with the first sides from (11.1) on source and target, still reading the
target at source depths. The same proof, enlarging the counted matches to those on these sides,
gives the same costs. Apply also the inverse restrictions reading at target depths. ...
Pigeonhole a rectangle pair with `≥ n³LS^{−O_C(1)}` surviving comparisons." (Section 11.5)

THIS FILE (Claude).
* `motK_rev_apply`, `card_matchSet_rev`, `motK_swap_swap`, `rev_mem_midCmp`: the reversed
  comparison `((x′, y′), (x, y))` has the inverse motion and as many matches, so the comparisons
  in the middle range of both target orders are closed under reversal; the inverse restriction
  of a comparison is the restriction of its reversal.
* `card_le_of_pairs`: comparisons counted by rectangle pairs.
* `card_cmp_unrestricted_jlab_le`: the cost of the restriction of the first match
  (`card_unrestricted_le`) for the joint labels of two normalized rectangles; `cost_le_three`:
  its arithmetic.
* `eventually_ref_arith`: the numerics, from those of Proposition 11.1.
* `refPair`: **the second part of Section 11.5 at `S = L`**: for rectangles with the conclusions
  of (11.1) (`AddExtraction`, with medians `v ≥ e^{−20|J|H}n`) and any subsets `A₁ ⊆ A`,
  `B₁ ⊆ B` of total area at least `L^{−1/250}n²`, there are rectangles `ρ, ρ′`, a reference
  comparison `q₀` between their sides of (11.1), and a family `M` of at least `n³L^{−2C−25D}`
  comparisons between the subsets, all in the middle range of both orders, with (11.7)
  `|X − sX| ≤ 13122T^{2689}|X|` for the diagonal unit `s = μ_g/μ_{g₀}` of each, and the sizes of
  the label sets of `A_ρ` and `A_ρ′` at any common smaller depths (first residues on a sublist
  in particular) comparable within `81T^{1344}`.
-/
import ArithmeticRigidity.AssertionB.ReferenceMotion

open Finset NumberField IsDedekindDomain Filter
open scoped WithZero Pointwise

namespace ArithmeticRigidity.AssertionB

section Reversal

variable {K : IntermediateField ℚ ℂ}

/-- The motion of the reversed comparison `((x′, y′), (x, y))` undoes the motion of
`((x, y), (x′, y′))`. -/
theorem motK_rev_apply {q : (K × K) × (K × K)} (h1 : q.1.1 ≠ q.1.2) (h2 : q.2.1 ≠ q.2.2)
    (w : K) : (motK (q.2, q.1)).1 * ((motK q).1 * w + (motK q).2) + (motK (q.2, q.1)).2 = w := by
  have hd1 : q.1.1 - q.1.2 ≠ 0 := sub_ne_zero.2 h1
  have hd2 : q.2.1 - q.2.2 ≠ 0 := sub_ne_zero.2 h2
  simp only [motK]
  field_simp
  ring

/-- **The reversed comparison has as many matches**: its motion is the inverse motion. -/
theorem card_matchSet_rev (P : Finset K) {q : (K × K) × (K × K)} (h1 : q.1.1 ≠ q.1.2)
    (h2 : q.2.1 ≠ q.2.2) :
    #(matchSet P (motK (q.2, q.1)).1 (motK (q.2, q.1)).2) =
      #(matchSet P (motK q).1 (motK q).2) := by
  have hinv : ∀ w, (motK q).1 * ((motK (q.2, q.1)).1 * w + (motK (q.2, q.1)).2) + (motK q).2 =
      w := fun w => motK_rev_apply (q := (q.2, q.1)) h2 h1 w
  symm
  refine card_bij (fun w _ => (motK q).1 * w + (motK q).2) ?_ ?_ ?_
  · intro w hw
    obtain ⟨hwP, hgw⟩ := mem_filter.1 hw
    exact mem_filter.2 ⟨hgw, by rw [motK_rev_apply h1 h2]; exact hwP⟩
  · intro w₁ _ w₂ _ e
    have := congrArg (fun y => (motK (q.2, q.1)).1 * y + (motK (q.2, q.1)).2) e
    simp only [motK_rev_apply h1 h2] at this
    exact this
  · intro y hy
    obtain ⟨hyP, hgy⟩ := mem_filter.1 hy
    exact ⟨_, mem_filter.2 ⟨hgy, by rw [hinv]; exact hyP⟩, hinv y⟩

/-- Swapping both segments of a comparison keeps its motion. -/
theorem motK_swap_swap {p : (K × K) × (K × K)} (h1 : p.1.1 ≠ p.1.2) :
    motK (p.1.swap, p.2.swap) = motK p := by
  have hd : p.1.1 - p.1.2 ≠ 0 := sub_ne_zero.2 h1
  have hd' : p.1.2 - p.1.1 ≠ 0 := sub_ne_zero.2 h1.symm
  have e : (p.2.2 - p.2.1) / (p.1.2 - p.1.1) = (p.2.1 - p.2.2) / (p.1.1 - p.1.2) := by
    rw [← neg_sub p.2.1, ← neg_sub p.1.1, neg_div_neg_eq]
  simp only [motK, Prod.fst_swap, Prod.snd_swap, e]
  refine Prod.ext rfl ?_
  simp only
  field_simp
  ring

/-- **The comparisons in the middle range of both target orders are closed under reversal.** -/
theorem rev_mem_midCmp {P : Finset K} {K₀ : ℝ} {E : Finset (K × K)} (hE : ∀ σ ∈ E, σ.1 ≠ σ.2)
    {q : (K × K) × (K × K)} (hq : q ∈ midCmp P K₀ E) : (q.2, q.1) ∈ midCmp P K₀ E := by
  obtain ⟨hc, hm1, hm2⟩ := mem_midCmp.1 hq
  obtain ⟨hq1, hq2, hd⟩ := mem_cmpBetween.1 hc
  have h1 := hE _ hq1
  have h2 := hE _ hq2
  refine mem_midCmp.2 ⟨mem_cmpBetween.2 ⟨hq2, hq1, hd.symm⟩, ?_, ?_⟩
  · unfold MidRange at hm1 ⊢
    rw [card_matchSet_rev P h1 h2]
    exact hm1
  · show MidRange P K₀ (motK (q.2, q.1.swap))
    have e : motK (q.2, q.1.swap) = motK (q.2.swap, q.1) :=
      motK_swap_swap (p := (q.2.swap, q.1)) h2.symm
    have e2 : #(matchSet P (motK (q.2.swap, q.1)).1 (motK (q.2.swap, q.1)).2) =
        #(matchSet P (motK (q.1, q.2.swap)).1 (motK (q.1, q.2.swap)).2) :=
      card_matchSet_rev P (q := (q.1, q.2.swap)) h1 h2.symm
    unfold MidRange at hm2 ⊢
    rw [e, e2]
    exact hm2

end Reversal

/-- **Counting by pairs**: if every member of `𝒬` satisfies `p i j` for some pair of `R`, and
each pair has at most `B` members, then `|𝒬| ≤ |R|² B`. -/
theorem card_le_of_pairs {ι α : Type*} [DecidableEq α] (R : Finset ι) (𝒬 : Finset α)
    (p : ι → ι → α → Prop) [∀ i j, DecidablePred (p i j)]
    (h𝒬 : ∀ q ∈ 𝒬, ∃ i ∈ R, ∃ j ∈ R, p i j q) {B : ℝ}
    (hB : ∀ i ∈ R, ∀ j ∈ R, (#(𝒬.filter (p i j)) : ℝ) ≤ B) : (#𝒬 : ℝ) ≤ #R ^ 2 * B := by
  have hsub : 𝒬 ⊆ (R ×ˢ R).biUnion fun r => 𝒬.filter (p r.1 r.2) := by
    intro q hq
    obtain ⟨i, hi, j, hj, hp⟩ := h𝒬 q hq
    exact mem_biUnion.2 ⟨(i, j), mem_product.2 ⟨hi, hj⟩, mem_filter.2 ⟨hq, hp⟩⟩
  calc (#𝒬 : ℝ) ≤ #((R ×ˢ R).biUnion fun r => 𝒬.filter (p r.1 r.2)) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ r ∈ R ×ˢ R, (#(𝒬.filter (p r.1 r.2)) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _r ∈ R ×ˢ R, B :=
        sum_le_sum fun r hr => hB r.1 (mem_product.1 hr).1 r.2 (mem_product.1 hr).2
    _ = #R ^ 2 * B := by
        rw [sum_const, card_product, nsmul_eq_mul]
        push_cast
        ring

/-- The arithmetic of the cost of one restriction: at most the bound used for the unpopular
sums. -/
theorem cost_le_three {n a a' c T Γ K₀ v v₀ s : ℝ} (hn : 0 ≤ n) (ha' : 0 ≤ a')
    (han : a ≤ n) (ha'n : a' ≤ n) (hc : 0 ≤ c) (hT : 0 < T) (hΓ : 0 ≤ Γ) (hK₀ : 0 < K₀)
    (hv₀ : 0 < v₀) (hv : v₀ ≤ v) (hs : 0 ≤ s) :
    2 * c * n * a * a' / T + (s + (n + n) / (v / T ^ 4) * (Γ / K₀)) + Γ / T ≤
      3 * (2 * c * n ^ 3 / T + (s + (n + n) / (v₀ / T ^ 4) * (Γ / K₀)) + Γ / T) +
        Γ / T ^ 35 := by
  have h1 : 2 * c * n * a * a' / T ≤ 2 * c * n ^ 3 / T := by
    refine div_le_div_of_nonneg_right ?_ hT.le
    have haa : a * a' ≤ n * n := mul_le_mul han ha'n ha' hn
    calc 2 * c * n * a * a' = 2 * c * n * (a * a') := by ring
      _ ≤ 2 * c * n * (n * n) := mul_le_mul_of_nonneg_left haa (by positivity)
      _ = 2 * c * n ^ 3 := by ring
  have h2 : (n + n) / (v / T ^ 4) * (Γ / K₀) ≤ (n + n) / (v₀ / T ^ 4) * (Γ / K₀) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (div_le_div_of_nonneg_right hv (by positivity))
  have h3 : 0 ≤ 2 * c * n ^ 3 / T + (s + (n + n) / (v₀ / T ^ 4) * (Γ / K₀)) + Γ / T := by
    positivity
  have h4 : 0 ≤ Γ / T ^ 35 := by positivity
  linarith

section Joint

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {J : Finset (HeightOneSpectrum (𝓞 K))}

open scoped Classical in
/-- **The cost of the restriction of the first match** (Section 11.5: "Use §11.4's incidence
restrictions on the first match of `g`, with the first sides from (11.1) on source and target,
still reading the target at source depths. The same proof ... gives the same costs."): among
comparisons between two normalized rectangles in the middle range, those whose first match is not
restricted number at most the cost of `card_unrestricted_le`. -/
theorem card_cmp_unrestricted_jlab_le (hJ : J.Nonempty) {P A B A' B' : Finset K}
    {a z a' z' : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {h : ↥J × Fin 2 → ℤ}
    {T c Γ K₀ v : ℝ} (hT : 1 ≤ T) (hc : 0 ≤ c) (hK₀ : 0 < K₀) (hv : 0 < v)
    (hA : A ⊆ P) (hB : B ⊆ P) (hA' : A' ⊆ P) (hB' : B' ⊆ P)
    (hnA : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0 ∧ ∀ x ∈ A, ∀ y ∈ B,
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a k.1.1 k.2))
    (hnA' : ∀ k : ↥J × Fin 2, a' k.1.1 k.2 ≠ 0 ∧ ∀ x ∈ A', ∀ y ∈ B',
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a' k.1.1 k.2))
    (hpopA : ∀ x ∈ A, MassIn (T ^ 4) v (labelPop A (jlab hK J a z h) x))
    (hcP : ∀ Y ⊆ P, (#(cmpBetween Y.offDiag Y.offDiag) : ℝ) ≤ c * #Y ^ 3)
    (hΓ : ∀ G : Finset (K × K), (∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 ∧ MidRange P K₀ g) →
      ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) ^ 2 ≤ Γ)
    (𝒬 : Finset ((K × K) × (K × K)))
    (h𝒬 : ∀ q ∈ 𝒬, q ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B') ∧ MidRange P K₀ (motK q)) :
    (#(𝒬.filter fun q => ¬ Restricted P A A' (jlab hK J a z h) (jlab hK J a' z' h) T (motK q)
        q.1.1) : ℝ) ≤
      2 * c * #P * #A * #A' / T +
        (√((#P + #P) / √T * (2 * c * #P * #P)) * √Γ + (#P + #P) / (v / T ^ 4) * (Γ / K₀)) +
          Γ / T := by
  obtain ⟨𝔭₀, h𝔭₀⟩ := hJ
  have ha : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0 := fun k => (hnA k).1
  have ha' : ∀ k : ↥J × Fin 2, a' k.1.1 k.2 ≠ 0 := fun k => (hnA' k).1
  have hpts : ∀ q ∈ 𝒬, q.1.1 ∈ A ∧ q.1.2 ∈ B ∧ q.2.1 ∈ A' ∧ q.2.2 ∈ B' ∧
      ‖(q.1.1 : ℂ) - q.1.2‖ = ‖(q.2.1 : ℂ) - q.2.2‖ := by
    intro q hq
    obtain ⟨h1, h2, hd⟩ := mem_cmpBetween.1 (h𝒬 q hq).1
    obtain ⟨hx, hy⟩ := mem_product.1 h1
    obtain ⟨hx', hy'⟩ := mem_product.1 h2
    exact ⟨hx, hy, hx', hy', hd⟩
  have hne : ∀ q ∈ 𝒬, q.1.1 ≠ q.1.2 := by
    intro q hq e
    have hv0 := (hnA (⟨𝔭₀, h𝔭₀⟩, 0)).2 _ (hpts q hq).1 _ (hpts q hq).2.1
    rw [e, sub_self, Valuation.map_zero] at hv0
    exact ha (⟨𝔭₀, h𝔭₀⟩, 0) ((Valuation.zero_iff _).1 hv0.symm)
  have hunit : ∀ q ∈ 𝒬, ∀ k : ↥J × Fin 2,
      k.1.1.valuation K (motSlope hK a a' (motK q) k) = 1 :=
    fun q hq k => (val_motK_unit (ha k) (ha' k) (hnA k).2 (hnA' k).2 (h𝒬 q hq).1).1
  have hnorm : ∀ q ∈ 𝒬, ‖((motK q).1 : ℂ)‖ = 1 :=
    fun q hq => norm_motK (hne q hq) (hpts q hq).2.2.2.2
  have hT0 : 0 < T := by linarith
  have hw : 0 < v / T ^ 4 := by positivity
  have hpop : ∀ x ∈ A, v / T ^ 4 ≤ labelPop A (jlab hK J a z h) x := fun x hx => by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (hpopA x hx).1
  have hμ : ∀ q ∈ 𝒬, ∀ q' ∈ 𝒬, motK q = motK q' → q.1 = q'.1 → q = q' :=
    fun q hq _ _ hg h1 => eq_of_motK_eq (hne q hq) hg h1
  exact card_unrestricted_le (X := A) (W := A') (ℓ := jlab hK J a z h) (ℓ' := jlab hK J a' z' h)
    hT hc hK₀ hw hA hA' hpop hcP hΓ 𝒬 motK (fun q => q.1.1)
    (fun q hq => ⟨(hpts q hq).1, by rw [motK_apply_fst]; exact (hpts q hq).2.2.1⟩)
    (fun q hq => ⟨hnorm q hq, (h𝒬 q hq).2, labelBij_jlab ha ha' (hunit q hq)⟩)
    (card_fiber_fst_le motK hμ fun q hq => mem_filter.2 ⟨hB (hpts q hq).2.1, by
      rw [motK_apply_snd (hne q hq)]; exact hB' (hpts q hq).2.2.2.1⟩)

end Joint

/-- **The numerics of Section 11.5** for large `L`, from those of Proposition 11.1
(`eventually_extract_arith`): `K₀ ≤ n/K₀`, and at most `2n³` surviving comparisons plus the
restriction costs are too few for the rectangle bound at the area `L^{−1/250}n²`. -/
theorem eventually_ref_arith (Cd CG C D : ℝ) (m : ℕ) (hD : 8 * (C + 1) ≤ D) (hCG : 0 ≤ CG) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 2 * Real.exp (2 * L ^ (3 / 20 : ℝ)) ≤ Real.exp L ∧
      max Cd 0 * (2 + 4 * (CG * (4 + 6 * L ^ (3 / 20 : ℝ))) + 2 * ((L ^ C) ^ 2 *
        (16 * (CG * (4 + 6 * L)) * (L ^ (-(D / 4)) + (L ^ D) ^ 4 *
          Real.exp (20 * m * L ^ (1 / 200 : ℝ)) / Real.exp (L ^ (3 / 20 : ℝ)))))) <
        √L * L ^ (-(1 / 125 : ℝ)) := by
  have h1 := eventually_extract_arith Cd CG C D m hD hCG
  have h2 : ∀ᶠ L : ℝ in atTop, 4 * max Cd 0 ≤ L ^ (123 / 250 : ℝ) :=
    eventually_const_le _ (by norm_num)
  have h3 : ∀ᶠ L : ℝ in atTop, 4 * L ^ (23 / 50 : ℝ) ≤ L ^ (123 / 250 : ℝ) :=
    eventually_rpow_le _ (by norm_num)
  filter_upwards [h1, h2, h3] with L ⟨hL1, _, hK, hext⟩ hL2 hL3
  have hL0 : 0 < L := by linarith
  refine ⟨hL1, hK, ?_⟩
  rw [sqrt_mul_rpow_neg_25 hL0] at hext
  have e : √L * L ^ (-(1 / 125 : ℝ)) = L ^ (123 / 250 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL0]
    norm_num
  rw [e]
  set M := max Cd 0 with hM
  set Q := (L ^ C) ^ 2 * (16 * (CG * (4 + 6 * L)) * (L ^ (-(D / 4)) + (L ^ D) ^ 4 *
    Real.exp (20 * m * L ^ (1 / 200 : ℝ)) / Real.exp (L ^ (3 / 20 : ℝ)))) with hQ
  set A := 4 * (CG * (4 + 6 * L ^ (3 / 20 : ℝ))) with hA
  have hM0 : 0 ≤ M := le_max_right _ _
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hMA : 0 ≤ M * A := mul_nonneg hM0 hA0
  have e1 : M * (2 + A + 2 * Q) = 2 * M + M * A + 2 * (M * Q) := by ring
  have e2 : M * (A + Q) = M * A + M * Q := by ring
  rw [e1]
  rw [e2] at hext
  linarith

set_option maxHeartbeats 4000000 in
open scoped Classical in
/-- **The second part of Section 11.5** at `S = L = log 2n`, `H = L^{1/200}`, `T = L^D` with
`D ≥ 8(C + 1)`, `K₀ = e^{L^{3/20}}`, in setting 1 with both coordinates at every place of `J`
(`J` nonempty, at most `m` places), for `n` large: for at most `L^C` rectangles of `P` with
pairwise disjoint products, normalized at every coordinate of `J`, each with the conclusions of
(11.1) (`AddExtraction` at the depths `h ρ`, median `v ρ ≥ e^{−20|J|H}n`, sides `A ρ`, `B ρ`),
and for any further subsets `A₁ ρ ⊆ A ρ`, `B₁ ρ ⊆ B ρ` of total area at least `L^{−1/250}n²`,
there are rectangles `ρ, ρ′`, a comparison `q₀` between `A_ρ × B_ρ` and `A_ρ′ × B_ρ′` (the
reference motion `g₀`) and a family `M` of comparisons between `A₁_ρ × B₁_ρ` and
`A₁_ρ′ × B₁_ρ′` with
* `n³ ≤ L^{2C + 25D} |M|`, all in the middle range of both target orders;
* (11.7): `|X − sX| ≤ 13122T^{2689}|X|` for every comparison of `M`, with `X` the label set of
  `A_ρ` and `s = G_{g₀}^{−1}G_g` the diagonal multiplication by `μ_g/μ_{g₀}` (`μ = motSlope`);
* comparability: at any depths `δ` below those of both rectangles (at first residues on any
  sublist of coordinates in particular), the label sets of `A_ρ` and `A_ρ′` have sizes within
  the factor `81T^{1344}`.
From the theorem of Guth and Katz and the bound `D(P) ≤ C_d n/√L` (the rectangle bound). -/
theorem refPair (Cd C D : ℝ) (hC : 1 ≤ C) (hD : 8 * (C + 1) ≤ D) (m : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P →
    ∀ hK : ConjStable K, FewDistances Cd (P.image (algebraMap K ℂ)) →
    ∀ J : Finset (HeightOneSpectrum (𝓞 K)), J.Nonempty → #J ≤ m →
    ∀ (R : Finset (Finset K × Finset K))
      (a z : Finset K × Finset K → HeightOneSpectrum (𝓞 K) → Fin 2 → K),
      (#R : ℝ) ≤ Real.log (2 * #P) ^ C →
      (∀ ρ ∈ R, ρ.1 ⊆ P ∧ ρ.2 ⊆ P) →
      (∀ ρ ∈ R, ∀ ρ' ∈ R, ρ ≠ ρ' → Disjoint (ρ.1 ×ˢ ρ.2) (ρ'.1 ×ˢ ρ'.2)) →
      (∀ ρ ∈ R, ∀ 𝔭 ∈ J, ∀ c : Fin 2, a ρ 𝔭 c ≠ 0 ∧ ∀ x ∈ ρ.1, ∀ y ∈ ρ.2,
        𝔭.valuation K (coordHom hK c x - coordHom hK c y) = 𝔭.valuation K (a ρ 𝔭 c)) →
    ∀ (h : Finset K × Finset K → ↥J × Fin 2 → ℤ) (v : Finset K × Finset K → ℝ) (δ : ℝ)
      (A B A₁ B₁ : Finset K × Finset K → Finset K),
      (∀ ρ ∈ R, Real.exp (-(20 * #J * Real.log (2 * #P) ^ (1 / 200 : ℝ))) * #P ≤ v ρ) →
      (∀ ρ ∈ R, AddExtraction ρ.1 ρ.2 (jlab hK J (a ρ) (z ρ) (h ρ)) (Real.log (2 * #P) ^ D) δ
        (v ρ) (A ρ) (B ρ)) →
      (∀ ρ ∈ R, A₁ ρ ⊆ A ρ ∧ B₁ ρ ⊆ B ρ) →
      Real.log (2 * #P) ^ (-(1 / 250 : ℝ)) * #P ^ 2 ≤ ∑ ρ ∈ R, (#(A₁ ρ) * #(B₁ ρ) : ℝ) →
    ∃ ρ ∈ R, ∃ ρ' ∈ R, ∃ q₀ ∈ cmpBetween (A ρ ×ˢ B ρ) (A ρ' ×ˢ B ρ'),
      ∃ M ⊆ cmpBetween (A₁ ρ ×ˢ B₁ ρ) (A₁ ρ' ×ˢ B₁ ρ'),
      (#P : ℝ) ^ 3 ≤ Real.log (2 * #P) ^ (2 * C + 25 * D) * #M ∧
      (∀ q ∈ M, MidRange P (Real.exp (Real.log (2 * #P) ^ (3 / 20 : ℝ))) (motK q) ∧
        MidRange P (Real.exp (Real.log (2 * #P) ^ (3 / 20 : ℝ))) (motK (q.1, q.2.swap))) ∧
      (∀ q ∈ M, (#((A ρ).image (jlab hK J (a ρ) (z ρ) (h ρ)) -
          ((A ρ).image (jlab hK J (a ρ) (z ρ) (h ρ))).image
            (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) (h ρ) fun k =>
              motSlope hK (a ρ) (a ρ') (motK q) k / motSlope hK (a ρ) (a ρ') (motK q₀) k)) :
            ℝ) ≤
        13122 * (Real.log (2 * #P) ^ D) ^ 2689 * #((A ρ).image (jlab hK J (a ρ) (z ρ) (h ρ)))) ∧
      ∀ δ' : ↥J × Fin 2 → ℤ, (∀ k, δ' k ≤ h ρ k ∧ δ' k ≤ h ρ' k) →
        (#((A ρ).image (jlab hK J (a ρ) (z ρ) δ')) : ℝ) ≤
            81 * (Real.log (2 * #P) ^ D) ^ 1344 * #((A ρ').image (jlab hK J (a ρ') (z ρ') δ')) ∧
          (#((A ρ').image (jlab hK J (a ρ') (z ρ') δ')) : ℝ) ≤
            81 * (Real.log (2 * #P) ^ D) ^ 1344 * #((A ρ).image (jlab hK J (a ρ) (z ρ) δ')) := by
  classical
  obtain ⟨CG, hCG, hGK⟩ := guthKatz
  have hev := eventually_ref_arith Cd CG C D m hD hCG
  have hLt : Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (hLt.eventually hev)
  refine ⟨max n₂ 1, ?_⟩
  intro K _ P hn hK hFD J hJ hJm R a z hR hRP hRd hnorm h v δ A B A₁ B₁ hv hEx hsub hArea
  have hn2 : n₂ ≤ #P := le_of_max_le_left hn
  have hP1 : 1 ≤ #P := le_of_max_le_right hn
  have hPpos : 0 < #P := by omega
  obtain ⟨hL1, hK₀n, hnum⟩ := hn₂ #P hn2
  have hn0 : (0 : ℝ) < #P := by exact_mod_cast hP1
  set L := Real.log (2 * (#P : ℝ)) with hLdef
  have hL0 : 0 < L := by linarith
  have hD0 : 0 ≤ D := by linarith
  set H := L ^ (1 / 200 : ℝ) with hHdef
  have hH0 : 0 ≤ H := Real.rpow_nonneg hL0.le _
  set T := L ^ D with hTdef
  have hT : 1 ≤ T := Real.one_le_rpow hL1 hD0
  have hT0 : 0 < T := by linarith
  set e15 := L ^ (3 / 20 : ℝ) with he15
  have he15_1 : 1 ≤ e15 := Real.one_le_rpow hL1 (by norm_num)
  set K₀ := Real.exp e15 with hK₀def
  have hK₀pos : 0 < K₀ := Real.exp_pos _
  have hK₀2 : 2 ≤ K₀ := by
    have h1 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
    have h2 : Real.exp 1 ≤ Real.exp e15 := Real.exp_le_exp.2 he15_1
    linarith
  -- the two sides of a rectangle are disjoint; the sides of (11.1) are normalized
  obtain ⟨𝔭₀, h𝔭₀⟩ := id hJ
  have hdisj : ∀ ρ ∈ R, ∀ x ∈ ρ.1, ∀ y ∈ ρ.2, x ≠ y := by
    intro ρ hρ x hx y hy e
    have h1 := (hnorm ρ hρ 𝔭₀ h𝔭₀ 0).2 x hx y hy
    rw [e, sub_self, Valuation.map_zero] at h1
    exact (hnorm ρ hρ 𝔭₀ h𝔭₀ 0).1 ((Valuation.zero_iff _).1 h1.symm)
  have hnA : ∀ ρ ∈ R, ∀ k : ↥J × Fin 2, a ρ k.1.1 k.2 ≠ 0 ∧ ∀ x ∈ A ρ, ∀ y ∈ B ρ,
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a ρ k.1.1 k.2) := fun ρ hρ k =>
    ⟨(hnorm ρ hρ k.1.1 k.1.2 k.2).1, fun x hx y hy =>
      (hnorm ρ hρ k.1.1 k.1.2 k.2).2 x ((hEx ρ hρ).fst_subset hx) y
        ((hEx ρ hρ).snd_subset hy)⟩
  have hAP : ∀ ρ ∈ R, A ρ ⊆ P := fun ρ hρ => (hEx ρ hρ).fst_subset.trans (hRP ρ hρ).1
  have hBP : ∀ ρ ∈ R, B ρ ⊆ P := fun ρ hρ => (hEx ρ hρ).snd_subset.trans (hRP ρ hρ).2
  -- the segments of the retained sides
  set E := R.biUnion fun ρ => A₁ ρ ×ˢ B₁ ρ with hEdef
  have hE : E ⊆ P.offDiag := by
    intro σ hσ
    obtain ⟨ρ, hρ, hσ⟩ := mem_biUnion.1 hσ
    obtain ⟨h1, h2⟩ := mem_product.1 hσ
    have hx := (hEx ρ hρ).fst_subset ((hsub ρ hρ).1 h1)
    have hy := (hEx ρ hρ).snd_subset ((hsub ρ hρ).2 h2)
    exact mem_offDiag.2 ⟨(hRP ρ hρ).1 hx, (hRP ρ hρ).2 hy, hdisj ρ hρ _ hx _ hy⟩
  have hEne : ∀ σ ∈ E, σ.1 ≠ σ.2 := fun σ hσ => (mem_offDiag.1 (hE hσ)).2.2
  have hcardE : (#E : ℝ) = ∑ ρ ∈ R, (#(A₁ ρ) * #(B₁ ρ) : ℝ) := by
    rw [hEdef, card_biUnion]
    · rw [Nat.cast_sum]
      refine sum_congr rfl fun ρ _ => ?_
      rw [card_product, Nat.cast_mul]
    intro ρ hρ ρ' hρ' hne
    have hρ1 := mem_coe.1 hρ
    have hρ'1 := mem_coe.1 hρ'
    have hd := hRd ρ hρ1 ρ' hρ'1 hne
    exact disjoint_of_subset_left
      (product_subset_product ((hsub ρ hρ1).1.trans (hEx ρ hρ1).fst_subset)
        ((hsub ρ hρ1).2.trans (hEx ρ hρ1).snd_subset))
      (disjoint_of_subset_right
        (product_subset_product ((hsub ρ' hρ'1).1.trans (hEx ρ' hρ'1).fst_subset)
          ((hsub ρ' hρ'1).2.trans (hEx ρ' hρ'1).snd_subset)) hd)
  have hRne : R.Nonempty := by
    rcases R.eq_empty_or_nonempty with h0 | h0
    · exfalso
      rw [h0, sum_empty] at hArea
      have : 0 < L ^ (-(1 / 250 : ℝ)) * (#P : ℝ) ^ 2 := by positivity
      linarith
    · exact h0
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, ν = L ^ (-(1 / 250 : ℝ)) * #P ^ 2 := ⟨_, rfl⟩
  have hν0 : 0 ≤ ν := by rw [hνdef]; positivity
  have hEν : ν ≤ #E := by rw [hcardE, hνdef]; exact hArea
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
  have hv₀le : ∀ ρ ∈ R, v₀ ≤ v ρ := by
    intro ρ hρ
    refine le_trans ?_ (hv ρ hρ)
    rw [hv₀def]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hn0.le
    have hJm' : (#J : ℝ) ≤ m := by exact_mod_cast hJm
    have : 20 * (#J : ℝ) * H ≤ 20 * m * H :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJm' (by norm_num)) hH0
    linarith
  have hvpos : ∀ ρ ∈ R, 0 < v ρ := fun ρ hρ => lt_of_lt_of_le hv₀ (hv₀le ρ hρ)
  obtain ⟨Bd, hBddef⟩ : ∃ Bd : ℝ, Bd = 3 * (2 * c * #P ^ 3 / T +
      (√((#P + #P) / √T * (2 * c * #P * #P)) * √Γ + (#P + #P) / (v₀ / T ^ 4) * (Γ / K₀)) +
      Γ / T) + Γ / T ^ 35 := ⟨_, rfl⟩
  -- the restriction of the first match, read at the source depths, and the memberships
  obtain ⟨Fwd, hFwd⟩ : ∃ Fwd : Finset K × Finset K → Finset K × Finset K →
      (K × K) × (K × K) → Prop, ∀ ρ ρ' q, Fwd ρ ρ' q ↔
        Restricted P (A ρ) (A ρ') (jlab hK J (a ρ) (z ρ) (h ρ))
          (jlab hK J (a ρ') (z ρ') (h ρ)) T (motK q) q.1.1 := ⟨_, fun _ _ _ => Iff.rfl⟩
  obtain ⟨In, hIn⟩ : ∃ In : Finset K × Finset K → Finset K × Finset K →
      (K × K) × (K × K) → Prop, ∀ ρ ρ' q, In ρ ρ' q ↔
        q.1 ∈ A₁ ρ ×ˢ B₁ ρ ∧ q.2 ∈ A₁ ρ' ×ˢ B₁ ρ' := ⟨_, fun _ _ _ => Iff.rfl⟩
  set Bad := (midCmp P K₀ E).filter fun q => ∃ ρ ∈ R, ∃ ρ' ∈ R, In ρ ρ' q ∧ ¬ Fwd ρ ρ' q
    with hBaddef
  set Good := (midCmp P K₀ E).filter fun q => ∀ ρ ∈ R, ∀ ρ' ∈ R, In ρ ρ' q →
    Fwd ρ ρ' q ∧ Fwd ρ' ρ (q.2, q.1) with hGooddef
  -- the unrestricted comparisons, pair by pair
  have hbadpair : ∀ ρ ∈ R, ∀ ρ' ∈ R,
      (#(Bad.filter fun q => In ρ ρ' q ∧ ¬ Fwd ρ ρ' q) : ℝ) ≤ Bd := by
    intro ρ hρ ρ' hρ'
    set 𝒬 := (midCmp P K₀ E).filter fun q => In ρ ρ' q with h𝒬def
    have h𝒬 : ∀ q ∈ 𝒬, q ∈ cmpBetween (A ρ ×ˢ B ρ) (A ρ' ×ˢ B ρ') ∧
        MidRange P K₀ (motK q) := by
      intro q hq
      obtain ⟨hqm, hqI⟩ := mem_filter.1 hq
      obtain ⟨hqc, hmid1, -⟩ := mem_midCmp.1 hqm
      obtain ⟨-, -, hd⟩ := mem_cmpBetween.1 hqc
      obtain ⟨h1, h2⟩ := (hIn ρ ρ' q).1 hqI
      obtain ⟨h1a, h1b⟩ := mem_product.1 h1
      obtain ⟨h2a, h2b⟩ := mem_product.1 h2
      exact ⟨mem_cmpBetween.2 ⟨mem_product.2 ⟨(hsub ρ hρ).1 h1a, (hsub ρ hρ).2 h1b⟩,
        mem_product.2 ⟨(hsub ρ' hρ').1 h2a, (hsub ρ' hρ').2 h2b⟩, hd⟩, hmid1⟩
    have hb := card_cmp_unrestricted_jlab_le hJ (z := z ρ) (z' := z ρ') (h := h ρ)
      hT hc hK₀pos (hvpos ρ hρ) (hAP ρ hρ) (hBP ρ hρ) (hAP ρ' hρ') (hBP ρ' hρ')
      (hnA ρ hρ) (hnA ρ' hρ') (hEx ρ hρ).mass_fst hcP hΓ 𝒬 h𝒬
    have hsub' : (Bad.filter fun q => In ρ ρ' q ∧ ¬ Fwd ρ ρ' q) ⊆ 𝒬.filter fun q =>
        ¬ Restricted P (A ρ) (A ρ') (jlab hK J (a ρ) (z ρ) (h ρ))
          (jlab hK J (a ρ') (z ρ') (h ρ)) T (motK q) q.1.1 := by
      intro q hq
      obtain ⟨hqB, hqI, hqF⟩ := mem_filter.1 hq
      exact mem_filter.2 ⟨mem_filter.2 ⟨(mem_filter.1 hqB).1, hqI⟩,
        fun hr => hqF ((hFwd ρ ρ' q).2 hr)⟩
    have hcard : (#(Bad.filter fun q => In ρ ρ' q ∧ ¬ Fwd ρ ρ' q) : ℝ) ≤
        #(𝒬.filter fun q => ¬ Restricted P (A ρ) (A ρ') (jlab hK J (a ρ) (z ρ) (h ρ))
          (jlab hK J (a ρ') (z ρ') (h ρ)) T (motK q) q.1.1) := by
      exact_mod_cast card_le_card hsub'
    refine hcard.trans (hb.trans ?_)
    rw [hBddef]
    exact cost_le_three hn0.le (Nat.cast_nonneg _)
      (by exact_mod_cast card_le_card (hAP ρ hρ)) (by exact_mod_cast card_le_card (hAP ρ' hρ'))
      hc hT0 (by rw [hΓdef]; positivity) hK₀pos hv₀ (hv₀le ρ hρ) (by positivity)
  have hBad : (#Bad : ℝ) ≤ #R ^ 2 * Bd :=
    card_le_of_pairs R Bad (fun ρ ρ' q => In ρ ρ' q ∧ ¬ Fwd ρ ρ' q)
      (fun q hq => (mem_filter.1 hq).2) hbadpair
  -- every comparison is good, or bad, or the reversal of a bad one
  have hcover : midCmp P K₀ E ⊆ Good ∪ Bad ∪ Bad.image fun q => (q.2, q.1) := by
    intro q hq
    by_cases hG : q ∈ Good
    · exact mem_union_left _ (mem_union_left _ hG)
    · have hn : ¬ ∀ ρ ∈ R, ∀ ρ' ∈ R, In ρ ρ' q → Fwd ρ ρ' q ∧ Fwd ρ' ρ (q.2, q.1) :=
        fun hall => hG (mem_filter.2 ⟨hq, hall⟩)
      push Not at hn
      obtain ⟨ρ, hρ, ρ', hρ', hI, hF⟩ := hn
      by_cases hF1 : Fwd ρ ρ' q
      · refine mem_union_right _ (mem_image.2 ⟨(q.2, q.1), ?_, rfl⟩)
        refine mem_filter.2 ⟨rev_mem_midCmp hEne hq, ρ', hρ', ρ, hρ, ?_, hF hF1⟩
        obtain ⟨h1, h2⟩ := (hIn ρ ρ' q).1 hI
        exact (hIn ρ' ρ (q.2, q.1)).2 ⟨h2, h1⟩
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hq, ρ, hρ, ρ', hρ', hI, hF1⟩))
  have hmidle : (#(midCmp P K₀ E) : ℝ) ≤ #Good + 2 * #Bad := by
    have h1 := card_le_card hcover
    have h2 := card_union_le (Good ∪ Bad) (Bad.image fun q => (q.2, q.1))
    have h3 := card_union_le Good Bad
    have h4 : #(Bad.image fun q => (q.2, q.1)) ≤ #Bad := card_image_le
    have : #(midCmp P K₀ E) ≤ #Good + 2 * #Bad := by omega
    exact_mod_cast this
  -- the arithmetic of the costs
  have hBd : Bd ≤ 16 * c * #P ^ 3 * (L ^ (-(D / 4)) + T ^ 4 * (#P / v₀) / K₀) := by
    rw [hBddef]
    exact unpop_bound_le hL1 hD0 hTdef hn0 hc hΓdef hK₀pos hv₀ le_rfl
  have hnv₀ : (#P : ℝ) / v₀ = Real.exp (20 * m * H) := by
    rw [hv₀def, Real.exp_neg]
    field_simp
  have hR2 : (#R : ℝ) ^ 2 ≤ (L ^ C) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR 2
  have hBd'0 : 0 ≤ 16 * c * #P ^ 3 * (L ^ (-(D / 4)) + T ^ 4 * (#P / v₀) / K₀) := by
    have : 0 ≤ L ^ (-(D / 4)) := Real.rpow_nonneg hL0.le _
    positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (L ^ C) ^ 2 * (16 * c *
      (L ^ (-(D / 4)) + T ^ 4 * Real.exp (20 * m * H) / K₀)) := ⟨_, rfl⟩
  have hBadQ : (#Bad : ℝ) ≤ #P ^ 3 * Q := by
    calc (#Bad : ℝ) ≤ #R ^ 2 * Bd := hBad
      _ ≤ #R ^ 2 * (16 * c * #P ^ 3 * (L ^ (-(D / 4)) + T ^ 4 * (#P / v₀) / K₀)) :=
          mul_le_mul_of_nonneg_left hBd (by positivity)
      _ ≤ (L ^ C) ^ 2 * (16 * c * #P ^ 3 * (L ^ (-(D / 4)) + T ^ 4 * (#P / v₀) / K₀)) :=
          mul_le_mul_of_nonneg_right hR2 hBd'0
      _ = #P ^ 3 * Q := by rw [hnv₀, hQ]; ring
  -- the rectangle bound: at least `2n³` comparisons survive both restrictions
  have hGood : 2 * (#P : ℝ) ^ 3 ≤ #Good := by
    by_contra hlt
    push Not at hlt
    have hM : (#(midCmp P K₀ E) : ℝ) ≤ (#P : ℝ) ^ 3 * (2 + 2 * Q) := by
      calc (#(midCmp P K₀ E) : ℝ) ≤ #Good + 2 * #Bad := hmidle
        _ ≤ 2 * #P ^ 3 + 2 * (#P ^ 3 * Q) := by linarith
        _ = _ := by ring
    have hlogK : Real.log K₀ = e15 := by rw [hK₀def, Real.log_exp]
    have hL125 : (L ^ (-(1 / 250 : ℝ))) ^ 2 = L ^ (-(1 / 125 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      norm_num
    have hfinal : max Cd 0 * #P / √L * (4 * (CG * #P ^ 3 * (4 + 6 * Real.log K₀)) +
        (#P : ℝ) ^ 3 * (2 + 2 * Q)) < ν ^ 2 := by
      rw [hlogK]
      have hsL : 0 < √L := Real.sqrt_pos.2 hL0
      have e1 : max Cd 0 * #P / √L * (4 * (CG * #P ^ 3 * (4 + 6 * e15)) +
          (#P : ℝ) ^ 3 * (2 + 2 * Q)) =
          (#P : ℝ) ^ 4 / √L * (max Cd 0 * (2 + 4 * (CG * (4 + 6 * e15)) + 2 * Q)) := by
        ring
      rw [e1]
      have hnum' : max Cd 0 * (2 + 4 * (CG * (4 + 6 * e15)) + 2 * Q) <
          √L * L ^ (-(1 / 125 : ℝ)) := by
        rw [hQ, hcdef]
        exact hnum
      calc (#P : ℝ) ^ 4 / √L * (max Cd 0 * (2 + 4 * (CG * (4 + 6 * e15)) + 2 * Q))
          < (#P : ℝ) ^ 4 / √L * (√L * L ^ (-(1 / 125 : ℝ))) :=
            mul_lt_mul_of_pos_left hnum' (by positivity)
        _ = (#P : ℝ) ^ 4 * L ^ (-(1 / 125 : ℝ)) := by
            field_simp
        _ = ν ^ 2 := by
            rw [hνdef, mul_pow, hL125]
            ring
    exact false_of_segs hE hFD hCG (hGK _) hK₀2 hn0 hL0 hν0 hEν hM hfinal
  -- the pair of rectangles with the most surviving comparisons
  obtain ⟨⟨ρ, ρ'⟩, hr₀, hmax⟩ := exists_max_image (R ×ˢ R)
    (fun r => #(Good.filter (In r.1 r.2))) (hRne.product hRne)
  obtain ⟨hρ, hρ'⟩ := mem_product.1 hr₀
  set 𝒮 := Good.filter (In ρ ρ') with h𝒮def
  have hGood𝒮 : (#Good : ℝ) ≤ #R ^ 2 * #𝒮 := by
    refine card_le_of_pairs R Good In ?_ fun i hi j hj => ?_
    · intro q hq
      obtain ⟨hc, -, -⟩ := mem_midCmp.1 (mem_filter.1 hq).1
      obtain ⟨h1, h2, -⟩ := mem_cmpBetween.1 hc
      obtain ⟨i, hi, hi1⟩ := mem_biUnion.1 h1
      obtain ⟨j, hj, hj1⟩ := mem_biUnion.1 h2
      exact ⟨i, hi, j, hj, (hIn i j q).2 ⟨hi1, hj1⟩⟩
    · exact_mod_cast hmax (i, j) (mem_product.2 ⟨hi, hj⟩)
  have h𝒮ne : 𝒮.Nonempty := by
    rcases 𝒮.eq_empty_or_nonempty with h0 | h0
    · exfalso
      rw [h0, card_empty, Nat.cast_zero, mul_zero] at hGood𝒮
      have : 0 < 2 * (#P : ℝ) ^ 3 := by positivity
      linarith
    · exact h0
  have hS : ∀ q ∈ 𝒮, q ∈ cmpBetween (A ρ ×ˢ B ρ) (A ρ' ×ˢ B ρ') ∧
      0 < #(matchSet P (motK q).1 (motK q).2) ∧
      Restricted P (A ρ) (A ρ') (jlab hK J (a ρ) (z ρ) (h ρ)) (jlab hK J (a ρ') (z ρ') (h ρ))
        T (motK q) q.1.1 := by
    intro q hq
    obtain ⟨hqG, hqI⟩ := mem_filter.1 hq
    obtain ⟨hqm, hqall⟩ := mem_filter.1 hqG
    obtain ⟨hqc, hmid1, -⟩ := mem_midCmp.1 hqm
    obtain ⟨-, -, hd⟩ := mem_cmpBetween.1 hqc
    obtain ⟨h1, h2⟩ := (hIn ρ ρ' q).1 hqI
    obtain ⟨h1a, h1b⟩ := mem_product.1 h1
    obtain ⟨h2a, h2b⟩ := mem_product.1 h2
    refine ⟨mem_cmpBetween.2 ⟨mem_product.2 ⟨(hsub ρ hρ).1 h1a, (hsub ρ hρ).2 h1b⟩,
      mem_product.2 ⟨(hsub ρ' hρ').1 h2a, (hsub ρ' hρ').2 h2b⟩, hd⟩, ?_, ?_⟩
    · have hk : (0 : ℝ) < #(matchSet P (motK q).1 (motK q).2) := by
        have := hmid1.1
        linarith
      exact_mod_cast hk
    · exact (hFwd ρ ρ' q).1 (hqall ρ hρ ρ' hρ' hqI).1
  -- the reference motion and the family `M` (the per-pair theorem)
  obtain ⟨q₀, hq₀, M, hM𝒮, hcardM, h117⟩ := exists_refMotion (hK := hK) (J := J)
    (z := z ρ) (z' := z ρ') (h := h ρ) hT (hvpos ρ hρ) hPpos (hAP ρ hρ) (hAP ρ' hρ')
    (hnA ρ hρ) (hnA ρ' hρ') (hEx ρ hρ).mass_fst (hEx ρ hρ).labels_le_fst (hEx ρ hρ).sub_fst
    𝒮 h𝒮ne hS
  have h𝒮cmp : 𝒮 ⊆ cmpBetween (A₁ ρ ×ˢ B₁ ρ) (A₁ ρ' ×ˢ B₁ ρ') := by
    intro q hq
    obtain ⟨hqG, hqI⟩ := mem_filter.1 hq
    obtain ⟨hqc, -, -⟩ := mem_midCmp.1 (mem_filter.1 hqG).1
    obtain ⟨-, -, hd⟩ := mem_cmpBetween.1 hqc
    obtain ⟨h1, h2⟩ := (hIn ρ ρ' q).1 hqI
    exact mem_cmpBetween.2 ⟨h1, h2, hd⟩
  refine ⟨ρ, hρ, ρ', hρ', q₀, (hS q₀ hq₀).1, M, hM𝒮.trans h𝒮cmp, ?_, ?_, h117, ?_⟩
  · -- `n³ ≤ L^{2C + 25D}|M|`
    have e1 : (L ^ C) ^ 2 = L ^ (2 * C) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      congr 1
      push_cast
      ring
    have e2 : T ^ 25 = L ^ (25 * D) := by
      rw [hTdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      congr 1
      push_cast
      ring
    have hG2 : 2 * (#P : ℝ) ^ 3 ≤ (L ^ C) ^ 2 * (2 * T ^ 25 * #M) := by
      calc 2 * (#P : ℝ) ^ 3 ≤ #Good := hGood
        _ ≤ #R ^ 2 * #𝒮 := hGood𝒮
        _ ≤ (L ^ C) ^ 2 * #𝒮 := mul_le_mul_of_nonneg_right hR2 (Nat.cast_nonneg _)
        _ ≤ (L ^ C) ^ 2 * (2 * T ^ 25 * #M) :=
            mul_le_mul_of_nonneg_left hcardM (by positivity)
    rw [Real.rpow_add hL0 (2 * C) (25 * D), ← e1, ← e2]
    linarith
  · intro q hq
    obtain ⟨-, hmid1, hmid2⟩ := mem_midCmp.1 (mem_filter.1 (mem_filter.1 (hM𝒮 hq)).1).1
    exact ⟨hmid1, hmid2⟩
  · -- comparability at smaller depths, by the restriction and the inverse restriction of `q₀`
    intro δ' hδ'
    obtain ⟨hq₀c, hq₀k, hq₀R⟩ := hS q₀ hq₀
    have hf := card_image_jlab_le_of_rst (hK := hK) (J := J) (z := z ρ) (z' := z ρ')
      (h := h ρ) hT (hvpos ρ hρ) hPpos (hAP ρ hρ) (hnA ρ hρ) (hnA ρ' hρ') (hEx ρ hρ).mass_fst
      (hEx ρ hρ).labels_le_fst (hEx ρ hρ).sub_fst hq₀c hq₀k hq₀R (δ := δ')
      fun k => (hδ' k).1
    obtain ⟨hq₀G, hq₀I⟩ := mem_filter.1 hq₀
    have hinv := ((mem_filter.1 hq₀G).2 ρ hρ ρ' hρ' hq₀I).2
    obtain ⟨h1, h2, hd⟩ := mem_cmpBetween.1 hq₀c
    have hrc : (q₀.2, q₀.1) ∈ cmpBetween (A ρ' ×ˢ B ρ') (A ρ ×ˢ B ρ) :=
      mem_cmpBetween.2 ⟨h2, h1, hd.symm⟩
    have hne1 : q₀.1.1 ≠ q₀.1.2 := hdisj ρ hρ _ ((hEx ρ hρ).fst_subset (mem_product.1 h1).1) _
      ((hEx ρ hρ).snd_subset (mem_product.1 h1).2)
    have hne2 : q₀.2.1 ≠ q₀.2.2 := hdisj ρ' hρ' _ ((hEx ρ' hρ').fst_subset (mem_product.1 h2).1)
      _ ((hEx ρ' hρ').snd_subset (mem_product.1 h2).2)
    have hrk : 0 < #(matchSet P (motK (q₀.2, q₀.1)).1 (motK (q₀.2, q₀.1)).2) := by
      rw [card_matchSet_rev P hne1 hne2]
      exact hq₀k
    have hb := card_image_jlab_le_of_rst (hK := hK) (J := J) (z := z ρ') (z' := z ρ)
      (h := h ρ') hT (hvpos ρ' hρ') hPpos (hAP ρ' hρ') (hnA ρ' hρ') (hnA ρ hρ)
      (hEx ρ' hρ').mass_fst (hEx ρ' hρ').labels_le_fst (hEx ρ' hρ').sub_fst hrc hrk
      ((hFwd ρ' ρ _).1 hinv) (δ := δ') fun k => (hδ' k).2
    exact ⟨hf, hb⟩

end ArithmeticRigidity.AssertionB
