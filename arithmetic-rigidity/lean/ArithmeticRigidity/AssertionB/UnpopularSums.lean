/-
Section 11.4 of Price's manuscript (Hexagon 2612.03581v1): the comparisons at unpopular sums.

"Call a sum `s ∈ X⁰ + Y⁰` popular if it has at least `rS^{−100D}` representations there. Fix the
rectangles and the in-order motion `g`. If `s` occurs in a surviving comparison, the swapped
motion has translation equal to the translation of `g` plus `G_g s` at the source depths. For the
swapped order, each of the `≥ rS^{−10D}` label pairs from the first side to the opposite target
side specifies `s`, by invertibility. There are at most `r²S^{13D}` possible pairs. Hence the
candidate sums number at most `rS^{23D}`. The unpopular candidates use at most `r²S^{−77D}` source
pairs. By (11.5) on both sides and Cauchy–Schwarz on this set of pairs, the count of comparisons
here is at most `k_g²S^{−77D/2+8D}`. Sum over `g` and rectangle pairs and add the exclusions. We
obtain `O(n³LS^{−0.85})`." (Section 11.4)

THIS FILE (Claude). One pair of rectangles: source sides `A`, `B` with labels `ℓ` in an abelian
group, target sides `A′`, `B′` with labels `ℓ′` (the target rectangle's normalization at the
source depths), populations of the source labels within the factor `T⁴` of `v`, `n = |P|`,
`r = n/v`. A comparison `q` has the in-order motion `g = motK q` (`x ↦ x′`, `y ↦ y′`) and the
swapped motion `g′` (`x ↦ y′`, `y ↦ x′`); the label sum `s = ℓx + ℓy` is read off any match `w`
of `g′` as `Φ_g(ℓw, ℓ′(g′w))` (`LabelSums.lean`: `Φ_g` is `pairSum` at the slope and the shift
of `g`).
* `repCount X Y s`: the number of representations `s = i + j`, `i ∈ X`, `j ∈ Y`; the sum of a
  comparison is **unpopular** if it has fewer than `m₀ = n/(T⁹⁹v)` representations.
* `card_fiber_fst_le`, `card_fiber_snd_le`: at most `|S| k_g` comparisons at the motion `g` with
  a given point in `S`.
* `card_rstPairs_eq`, `sum_rst_eq_sum_sq`: the pairs of restricted matches counted by label pairs,
  and `∑_x l_x = ∑_i a_i²`.
* `card_unpop_fiber_le`: **the surviving comparisons at one motion `g`** number at most
  `k_g²/T³⁵`: a surviving sum is a candidate (its `Φ_g`-fiber holds the `≥ n/(T⁸v)` label pairs
  of the restricted matches of the swapped motion, among at most `(nT⁴/v)(nT⁵/v)` pairs), so the
  candidates number at most `n T¹⁷/v`, the unpopular ones use fewer than `n² T⁻⁸²/v²` source label
  pairs, and Cauchy–Schwarz with (11.5) on both sides gives the square `≤ k_g⁴/T⁷⁰`.
* `card_cmp_unpop_pair_le`: **the comparisons at unpopular sums** for one pair of rectangles
  number at most three times the cost of the restrictions (`card_unrestricted_le`, once for each
  of the three restricted matches) plus `Γ/T³⁵`.
-/
import ArithmeticRigidity.AssertionB.PopularSums
import ArithmeticRigidity.AssertionB.RestrictedMatches

open Finset

namespace ArithmeticRigidity.AssertionB

/-- The number of representations of `s` as `i + j` with `i ∈ X`, `j ∈ Y`. -/
def repCount {Λ : Type*} [AddCommGroup Λ] [DecidableEq Λ] (X Y : Finset Λ) (s : Λ) : ℕ :=
  #((X ×ˢ Y).filter fun p => p.1 + p.2 = s)

/-- The real form of `card_mul_le_of_fibers`: `|D| m ≤ |T|` if every fiber over `D` has at least
`m` members. -/
theorem card_mul_le_of_fibers_real {τ γ : Type*} [DecidableEq γ] (T : Finset τ) (f : τ → γ)
    (D : Finset γ) {m : ℝ} (h : ∀ d ∈ D, m ≤ #(T.filter fun t => f t = d)) :
    (#D : ℝ) * m ≤ #T := by
  calc (#D : ℝ) * m = ∑ _d ∈ D, m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ D, (#(T.filter fun t => f t = d) : ℝ) := sum_le_sum h
    _ = #(T.filter fun t => f t ∈ D) := by rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    _ ≤ #T := by exact_mod_cast card_filter_le _ _

section Fibers

variable {K : IntermediateField ℚ ℂ}

/-- At most `|S| k_g` comparisons at the motion `g` have their first point in `S`, when the
motion and the first segment determine the comparison and the second point is a match. -/
theorem card_fiber_fst_le {𝒬 : Finset ((K × K) × (K × K))} {P : Finset K}
    (μ : (K × K) × (K × K) → K × K)
    (hμ : ∀ q ∈ 𝒬, ∀ q' ∈ 𝒬, μ q = μ q' → q.1 = q'.1 → q = q')
    (hm : ∀ q ∈ 𝒬, q.1.2 ∈ matchSet P (μ q).1 (μ q).2) (g : K × K) (S : Finset K) :
    #((𝒬.filter fun q => μ q = g).filter fun q => q.1.1 ∈ S) ≤ #S * #(matchSet P g.1 g.2) := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun q => (q.1.1, q.1.2)) ?_ ?_
  · intro q hq
    obtain ⟨hq, hS⟩ := mem_filter.1 hq
    obtain ⟨hq, hg⟩ := mem_filter.1 hq
    refine mem_product.2 ⟨hS, ?_⟩
    rw [← hg]
    exact hm q hq
  · intro q hq q' hq' he
    obtain ⟨hq, -⟩ := mem_filter.1 hq
    obtain ⟨hq, hg⟩ := mem_filter.1 hq
    obtain ⟨hq', -⟩ := mem_filter.1 hq'
    obtain ⟨hq', hg'⟩ := mem_filter.1 hq'
    simp only [Prod.mk.injEq] at he
    exact hμ q hq q' hq' (hg.trans hg'.symm) (Prod.ext he.1 he.2)

/-- At most `|S| k_g` comparisons at the motion `g` have their second point in `S`. -/
theorem card_fiber_snd_le {𝒬 : Finset ((K × K) × (K × K))} {P : Finset K}
    (μ : (K × K) × (K × K) → K × K)
    (hμ : ∀ q ∈ 𝒬, ∀ q' ∈ 𝒬, μ q = μ q' → q.1 = q'.1 → q = q')
    (hm : ∀ q ∈ 𝒬, q.1.1 ∈ matchSet P (μ q).1 (μ q).2) (g : K × K) (S : Finset K) :
    #((𝒬.filter fun q => μ q = g).filter fun q => q.1.2 ∈ S) ≤ #S * #(matchSet P g.1 g.2) := by
  rw [mul_comm, ← card_product]
  refine card_le_card_of_injOn (fun q => (q.1.1, q.1.2)) ?_ ?_
  · intro q hq
    obtain ⟨hq, hS⟩ := mem_filter.1 hq
    obtain ⟨hq, hg⟩ := mem_filter.1 hq
    refine mem_product.2 ⟨?_, hS⟩
    rw [← hg]
    exact hm q hq
  · intro q hq q' hq' he
    obtain ⟨hq, -⟩ := mem_filter.1 hq
    obtain ⟨hq, hg⟩ := mem_filter.1 hq
    obtain ⟨hq', -⟩ := mem_filter.1 hq'
    obtain ⟨hq', hg'⟩ := mem_filter.1 hq'
    simp only [Prod.mk.injEq] at he
    exact hμ q hq q' hq' (hg.trans hg'.symm) (Prod.ext he.1 he.2)

/-- The pairs of points of `RA × RB` whose label pair lies in `Q`, counted by label pairs. -/
theorem card_rstPairs_eq {Λ : Type*} [DecidableEq Λ] (RA RB : Finset K) (ℓ : K → Λ)
    (Q : Finset (Λ × Λ)) :
    #((RA ×ˢ RB).filter fun p => (ℓ p.1, ℓ p.2) ∈ Q) =
      ∑ p ∈ Q, #(RA.filter fun x => ℓ x = p.1) * #(RB.filter fun y => ℓ y = p.2) := by
  rw [card_eq_sum_card_fiberwise (f := fun p => (ℓ p.1, ℓ p.2)) (t := Q)
    (s := (RA ×ˢ RB).filter fun p => (ℓ p.1, ℓ p.2) ∈ Q) fun p hp => (mem_filter.1 hp).2]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨i, j⟩ := p
  rw [← card_product]
  congr 1
  ext ⟨x, y⟩
  simp only [mem_filter, mem_product, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨hx, hy⟩, -⟩, h1, h2⟩
    exact ⟨⟨hx, h1⟩, hy, h2⟩
  · rintro ⟨⟨hx, h1⟩, hy, h2⟩
    refine ⟨⟨⟨hx, hy⟩, ?_⟩, h1, h2⟩
    rw [h1, h2]
    exact hp

/-- `∑_x l_x = ∑_i a_i²` over the restricted matches, `a_i` the number of restricted matches at
the source label `i`. -/
theorem sum_rst_eq_sum_sq {X W : Finset K} {Λ Λ' : Type*} [DecidableEq Λ] [DecidableEq Λ']
    {ℓ : K → Λ} {ℓ' : K → Λ'} {T : ℝ} {g : K × K} (hpb : LabelBij X W ℓ ℓ' g) :
    ∑ x ∈ rstMatch X W ℓ ℓ' T g, (#(labMatches X W ℓ g (ℓ x)) : ℝ) =
      ∑ i ∈ X.image ℓ, (#((rstMatch X W ℓ ℓ' T g).filter fun y => ℓ y = i) : ℝ) ^ 2 := by
  set R := rstMatch X W ℓ ℓ' T g with hR
  rw [← sum_fiberwise_of_maps_to (g := ℓ) (t := X.image ℓ)
    (fun x hx => mem_image_of_mem ℓ (mem_rstMatch.1 hx).1)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl (g := fun _ => (#(R.filter fun y => ℓ y = i) : ℝ)) fun x hx => by
    obtain ⟨hxR, hxl⟩ := mem_filter.1 hx
    rw [← rstMatch_filter_eq hpb hxR, hxl], sum_const, nsmul_eq_mul, sq]

end Fibers

section Unpopular

variable {K : IntermediateField ℚ ℂ} {Λ : Type*} [AddCommGroup Λ] [DecidableEq Λ]

/-- **The surviving comparisons at one motion** (Section 11.4: "The unpopular candidates use at
most `r²S^{−77D}` source pairs. By (11.5) on both sides and Cauchy–Schwarz on this set of pairs,
the count of comparisons here is at most `k_g²S^{−77D/2+8D}`."): comparisons at the motion `g`
whose three matches are restricted, whose sum is unpopular and is read off the matches of the
swapped motion by `Φ_g`, number at most `k_g²/T³⁵`. -/
theorem card_unpop_fiber_le {P A B A' B' : Finset K} {ℓ ℓ' : K → Λ} (Φ : Λ × Λ → Λ)
    {T v m₀ : ℝ} (hT : 1 ≤ T) (hv : 0 < v) (hP : 0 < #P) (hm₀0 : 0 ≤ m₀)
    (hm₀ : m₀ ≤ #P / (T ^ 99 * v))
    (hpopA : ∀ x ∈ A, MassIn (T ^ 4) v (labelPop A ℓ x))
    (hpopB : ∀ y ∈ B, MassIn (T ^ 4) v (labelPop B ℓ y)) (hA : A ⊆ P) (hB' : B' ⊆ P)
    (g : K × K) (𝒮 : Finset ((K × K) × (K × K)))
    (h𝒮 : ∀ q ∈ 𝒮, motK q = g ∧ q.1.1 ≠ q.1.2 ∧ LabelBij A A' ℓ ℓ' g ∧
      LabelBij B B' ℓ ℓ' g ∧ LabelBij A B' ℓ ℓ' (motK (q.1, q.2.swap)) ∧
      (repCount (A.image ℓ) (B.image ℓ) (ℓ q.1.1 + ℓ q.1.2) : ℝ) < m₀ ∧
      Restricted P A A' ℓ ℓ' T g q.1.1 ∧ Restricted P B B' ℓ ℓ' T g q.1.2 ∧
      Restricted P A B' ℓ ℓ' T (motK (q.1, q.2.swap)) q.1.1 ∧
      ∀ w, ℓ q.1.1 + ℓ q.1.2 =
        Φ (ℓ w, ℓ' ((motK (q.1, q.2.swap)).1 * w + (motK (q.1, q.2.swap)).2))) :
    (#𝒮 : ℝ) ≤ (#(matchSet P g.1 g.2) : ℝ) ^ 2 / T ^ 35 := by
  classical
  rcases 𝒮.eq_empty_or_nonempty with h0 | ⟨q₀, hq₀⟩
  · rw [h0, card_empty, Nat.cast_zero]
    positivity
  have hT0 : 0 < T := by linarith
  have hn : (0 : ℝ) < #P := by exact_mod_cast hP
  obtain ⟨-, -, hbA, hbB, -, -, hR1₀, hR2₀, -, -⟩ := h𝒮 q₀ hq₀
  -- the label pairs of the swapped matches
  set Prs : Finset (Λ × Λ) := (A.image ℓ) ×ˢ
    ((B'.image ℓ').filter fun j => v / T ^ 5 ≤ #(B'.filter fun y => ℓ' y = j)) with hPrs
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℝ, m₁ = #P / (T ^ 8 * v) := ⟨_, rfl⟩
  set Cand : Finset Λ := (Prs.image Φ).filter fun s => m₁ ≤ #(Prs.filter fun p => Φ p = s)
    with hCand
  set Q : Finset (Λ × Λ) := ((A.image ℓ) ×ˢ (B.image ℓ)).filter fun p =>
    p.1 + p.2 ∈ Cand ∧ (repCount (A.image ℓ) (B.image ℓ) (p.1 + p.2) : ℝ) < m₀ with hQ
  set RA := rstMatch A A' ℓ ℓ' T g with hRA
  set RB := rstMatch B B' ℓ ℓ' T g with hRB
  have hw₁A : ∀ x ∈ A, (labelPop A ℓ x : ℝ) ≤ T ^ 4 * v := fun x hx => (hpopA x hx).2
  have hw₁B : ∀ y ∈ B, (labelPop B ℓ y : ℝ) ≤ T ^ 4 * v := fun y hy => (hpopB y hy).2
  -- a surviving sum is a candidate
  have hcand : ∀ q ∈ 𝒮, ℓ q.1.1 + ℓ q.1.2 ∈ Cand := by
    intro q hq
    obtain ⟨-, hne, -, -, hb3, -, -, -, hR3, hΦq⟩ := h𝒮 q hq
    set g' := motK (q.1, q.2.swap) with hg'
    set R3 := rstMatch A B' ℓ ℓ' T g' with hR3def
    -- the label pairs of the restricted matches of the swapped motion
    have hmaps : ∀ w ∈ R3, (ℓ w, ℓ' (g'.1 * w + g'.2)) ∈
        Prs.filter fun p => Φ p = ℓ q.1.1 + ℓ q.1.2 := by
      intro w hw
      obtain ⟨hwA, hwB', -, hlop⟩ := mem_rstMatch.1 hw
      refine mem_filter.2 ⟨mem_product.2 ⟨mem_image_of_mem ℓ hwA, mem_filter.2
        ⟨mem_image_of_mem ℓ' hwB', ?_⟩⟩, (hΦq w).symm⟩
      have hb : (labelPop A ℓ w : ℝ) ≤ T * labelPop B' ℓ' (g'.1 * w + g'.2) := by
        unfold Lopsided at hlop
        push Not at hlop
        exact hlop.1
      have ha := (hpopA w hwA).1
      change v / T ^ 5 ≤ (labelPop B' ℓ' (g'.1 * w + g'.2) : ℝ)
      rw [div_le_iff₀ (by positivity)]
      calc v ≤ T ^ 4 * labelPop A ℓ w := ha
        _ ≤ T ^ 4 * (T * labelPop B' ℓ' (g'.1 * w + g'.2)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = labelPop B' ℓ' (g'.1 * w + g'.2) * T ^ 5 := by ring
    have hxR3 : q.1.1 ∈ R3 := hR3.2.2
    have hk' : 0 < #(matchSet P g'.1 g'.2) :=
      lt_of_lt_of_le (card_pos.2 ⟨_, hxR3⟩) (card_rst_le hA hB')
    have himg := card_rst_image_ge hT hb3 hw₁A hP hk' hR3
    -- at least `n/(T⁸v)` label pairs in the fiber
    have hfib : m₁ ≤ #(Prs.filter fun p => Φ p = ℓ q.1.1 + ℓ q.1.2) := by
      have h1 : #(R3.image ℓ) ≤ #(Prs.filter fun p => Φ p = ℓ q.1.1 + ℓ q.1.2) := by
        calc #(R3.image ℓ) = #((R3.image fun w => (ℓ w, ℓ' (g'.1 * w + g'.2))).image
              Prod.fst) := by rw [image_image]; rfl
          _ ≤ #(R3.image fun w => (ℓ w, ℓ' (g'.1 * w + g'.2))) := card_image_le
          _ ≤ _ := card_le_card fun p hp => by
              obtain ⟨w, hw, rfl⟩ := mem_image.1 hp
              exact hmaps w hw
      have h2 : (#(R3.image ℓ) : ℝ) ≤ #(Prs.filter fun p => Φ p = ℓ q.1.1 + ℓ q.1.2) := by
        exact_mod_cast h1
      refine le_trans ?_ h2
      rw [hm₁, div_le_iff₀ (by positivity)]
      calc (#P : ℝ) ≤ T ^ 4 * (T ^ 4 * v) * #(R3.image ℓ) := himg
        _ = #(R3.image ℓ) * (T ^ 8 * v) := by ring
    refine mem_filter.2 ⟨mem_image.2 ⟨_, (mem_filter.1 (hmaps q.1.1 hxR3)).1, ?_⟩, hfib⟩
    exact (mem_filter.1 (hmaps q.1.1 hxR3)).2
  -- 1. the survivors inject into pairs of restricted matches with label pairs in `Q`
  have h1 : #𝒮 ≤ #((RA ×ˢ RB).filter fun p => (ℓ p.1, ℓ p.2) ∈ Q) := by
    refine card_le_card_of_injOn (fun q => q.1) ?_ ?_
    · intro q hq
      obtain ⟨-, -, -, -, -, hunp, hR1, hR2, -, -⟩ := h𝒮 q hq
      have hR1' : q.1.1 ∈ RA := hR1.2.2
      have hR2' : q.1.2 ∈ RB := hR2.2.2
      refine mem_filter.2 ⟨mem_product.2 ⟨hR1', hR2'⟩, mem_filter.2 ⟨mem_product.2
        ⟨mem_image_of_mem ℓ (mem_rstMatch.1 hR1').1, mem_image_of_mem ℓ
          (mem_rstMatch.1 hR2').1⟩, hcand q hq, hunp⟩⟩
    · intro q hq q' hq' he
      exact eq_of_motK_eq (h𝒮 q hq).2.1 ((h𝒮 q hq).1.trans (h𝒮 q' hq').1.symm) he
  -- 2. Cauchy–Schwarz and (11.5)
  have h2 : (#𝒮 : ℝ) ^ 2 ≤ #Q *
      ((∑ i ∈ A.image ℓ, (#(RA.filter fun x => ℓ x = i) : ℝ) ^ 2) *
        ∑ j ∈ B.image ℓ, (#(RB.filter fun y => ℓ y = j) : ℝ) ^ 2) := by
    have e := card_rstPairs_eq RA RB ℓ Q
    have h1' : (#𝒮 : ℝ) ≤ ∑ p ∈ Q, (#(RA.filter fun x => ℓ x = p.1) : ℝ) *
        #(RB.filter fun y => ℓ y = p.2) := by
      have : (#𝒮 : ℝ) ≤ #((RA ×ˢ RB).filter fun p => (ℓ p.1, ℓ p.2) ∈ Q) := by exact_mod_cast h1
      rw [e] at this
      exact_mod_cast this
    calc (#𝒮 : ℝ) ^ 2 ≤ (∑ p ∈ Q, (#(RA.filter fun x => ℓ x = p.1) : ℝ) *
          #(RB.filter fun y => ℓ y = p.2)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1' 2
      _ ≤ _ := sq_sum_pairs_le (s := A.image ℓ) (t := B.image ℓ) (Q := Q) (filter_subset _ _)
          (fun i => (#(RA.filter fun x => ℓ x = i) : ℝ))
          (fun j => (#(RB.filter fun y => ℓ y = j) : ℝ))
  have hSA : ∑ i ∈ A.image ℓ, (#(RA.filter fun x => ℓ x = i) : ℝ) ^ 2 ≤
      T ^ 2 * (T ^ 4 * v) * (#(matchSet P g.1 g.2) : ℝ) ^ 2 / #P := by
    rw [← sum_rst_eq_sum_sq hbA]
    exact sum_rst_le_of_restricted hT hw₁A hP hR1₀
  have hSB : ∑ j ∈ B.image ℓ, (#(RB.filter fun y => ℓ y = j) : ℝ) ^ 2 ≤
      T ^ 2 * (T ^ 4 * v) * (#(matchSet P g.1 g.2) : ℝ) ^ 2 / #P := by
    rw [← sum_rst_eq_sum_sq hbB]
    exact sum_rst_le_of_restricted hT hw₁B hP hR2₀
  -- 3. the unpopular candidates use few source label pairs
  have hQc : (#Q : ℝ) ≤ #Cand * m₀ := by
    have hmaps : ∀ p ∈ Q, p.1 + p.2 ∈ Cand := fun p hp => (mem_filter.1 hp).2.1
    rw [card_eq_sum_card_fiberwise hmaps]
    push_cast
    calc ∑ s ∈ Cand, (#(Q.filter fun p => p.1 + p.2 = s) : ℝ) ≤ ∑ _s ∈ Cand, m₀ :=
          sum_le_sum fun s _ => ?_
      _ = #Cand * m₀ := by rw [sum_const, nsmul_eq_mul]
    rcases (Q.filter fun p => p.1 + p.2 = s).eq_empty_or_nonempty with he | ⟨p, hp⟩
    · rw [he, card_empty, Nat.cast_zero]
      exact hm₀0
    · obtain ⟨hpQ, hps⟩ := mem_filter.1 hp
      have hlt := (mem_filter.1 hpQ).2.2
      rw [hps] at hlt
      refine le_trans ?_ hlt.le
      unfold repCount
      exact_mod_cast card_le_card fun p' hp' => by
        obtain ⟨hp'Q, hp's⟩ := mem_filter.1 hp'
        exact mem_filter.2 ⟨(mem_filter.1 hp'Q).1, hp's⟩
  -- 4. the candidates
  have hCm : (#Cand : ℝ) * m₁ ≤ #Prs :=
    card_mul_le_of_fibers_real Prs Φ Cand fun s hs => (mem_filter.1 hs).2
  -- 5. the label pairs
  have hPrsLe : (#Prs : ℝ) ≤ (#P / (v / T ^ 4)) * (#P / (v / T ^ 5)) := by
    have hA1 : (v / T ^ 4) * #(A.image ℓ) ≤ #P := by
      have h := mul_card_big_labels_le A ℓ (v / T ^ 4)
      rw [filter_true_of_mem] at h
      · exact h.trans (by exact_mod_cast card_le_card hA)
      · intro i hi
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
        change v / T ^ 4 ≤ (labelPop A ℓ x : ℝ)
        rw [div_le_iff₀ (by positivity), mul_comm]
        exact (hpopA x hx).1
    have hB1 : (v / T ^ 5) * #((B'.image ℓ').filter fun j =>
        v / T ^ 5 ≤ #(B'.filter fun y => ℓ' y = j)) ≤ #P :=
      (mul_card_big_labels_le B' ℓ' (v / T ^ 5)).trans (by exact_mod_cast card_le_card hB')
    rw [hPrs, card_product, Nat.cast_mul]
    exact mul_le_mul ((le_div_iff₀ (by positivity)).2 (by linarith))
      ((le_div_iff₀ (by positivity)).2 (by linarith)) (Nat.cast_nonneg _) (by positivity)
  -- 6. the final count
  have hm₁0 : 0 < m₁ := by rw [hm₁]; positivity
  have hQ' : (#Q : ℝ) ≤ (#P / (v / T ^ 4)) * (#P / (v / T ^ 5)) / m₁ * m₀ := by
    have hC : (#Cand : ℝ) ≤ (#P / (v / T ^ 4)) * (#P / (v / T ^ 5)) / m₁ := by
      rw [le_div_iff₀ hm₁0]
      exact hCm.trans hPrsLe
    exact hQc.trans (mul_le_mul_of_nonneg_right hC hm₀0)
  set k : ℝ := ((#(matchSet P g.1 g.2) : ℕ) : ℝ) with hk
  have hfinal : (#𝒮 : ℝ) ^ 2 ≤ (k ^ 2 / T ^ 35) ^ 2 := by
    calc (#𝒮 : ℝ) ^ 2 ≤ #Q *
        ((∑ i ∈ A.image ℓ, (#(RA.filter fun x => ℓ x = i) : ℝ) ^ 2) *
          ∑ j ∈ B.image ℓ, (#(RB.filter fun y => ℓ y = j) : ℝ) ^ 2) := h2
      _ ≤ ((#P / (v / T ^ 4)) * (#P / (v / T ^ 5)) / m₁ * (#P / (T ^ 99 * v))) *
          ((T ^ 2 * (T ^ 4 * v) * k ^ 2 / #P) * (T ^ 2 * (T ^ 4 * v) * k ^ 2 / #P)) :=
          mul_le_mul (hQ'.trans (mul_le_mul_of_nonneg_left hm₀ (by positivity)))
            (mul_le_mul hSA hSB (sum_nonneg fun _ _ => sq_nonneg _)
            (by positivity)) (mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
              (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
      _ = (k ^ 2 / T ^ 35) ^ 2 := by
          rw [hm₁]
          field_simp
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hfinal

/-- **The comparisons at unpopular sums for one pair of rectangles** (Section 11.4: "Sum over
`g` and rectangle pairs and add the exclusions."): among comparisons from `A × B` to `A′ × B′`
in the middle range of both orders, with the partial bijections of labels for the three matches
`x ↦ x′`, `y ↦ y′` (in-order motion) and `x ↦ y′` (swapped motion) and the sum `ℓx + ℓy` read
off the swapped matches by `Φ_g`, those whose sum has fewer than `m₀ ≤ n/(T⁹⁹v)`
representations in `ℓ(A) + ℓ(B)` number at most three times the cost of the restrictions plus
`Γ/T³⁵`. -/
theorem card_cmp_unpop_pair_le {P A B A' B' : Finset K} {ℓ ℓ' : K → Λ}
    (Φ : K × K → Λ × Λ → Λ) {T c Γ K₀ v m₀ : ℝ} (hT : 1 ≤ T) (hc : 0 ≤ c) (hK₀ : 0 < K₀)
    (hv : 0 < v) (hP : 0 < #P) (hm₀0 : 0 ≤ m₀) (hm₀ : m₀ ≤ #P / (T ^ 99 * v))
    (hA : A ⊆ P) (hB : B ⊆ P) (hA' : A' ⊆ P) (hB' : B' ⊆ P)
    (hpopA : ∀ x ∈ A, MassIn (T ^ 4) v (labelPop A ℓ x))
    (hpopB : ∀ y ∈ B, MassIn (T ^ 4) v (labelPop B ℓ y))
    (hcP : ∀ Y ⊆ P, (#(cmpBetween Y.offDiag Y.offDiag) : ℝ) ≤ c * #Y ^ 3)
    (hΓ : ∀ G : Finset (K × K), (∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 ∧ MidRange P K₀ g) →
      ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) ^ 2 ≤ Γ)
    (𝒬 : Finset ((K × K) × (K × K)))
    (h𝒬 : ∀ q ∈ 𝒬, q ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B') ∧ q.1.1 ≠ q.1.2 ∧
      MidRange P K₀ (motK q) ∧ MidRange P K₀ (motK (q.1, q.2.swap)))
    (hbij : ∀ q ∈ 𝒬, LabelBij A A' ℓ ℓ' (motK q) ∧ LabelBij B B' ℓ ℓ' (motK q) ∧
      LabelBij A B' ℓ ℓ' (motK (q.1, q.2.swap)))
    (hΦ : ∀ q ∈ 𝒬, ∀ w, ℓ q.1.1 + ℓ q.1.2 =
      Φ (motK q) (ℓ w, ℓ' ((motK (q.1, q.2.swap)).1 * w + (motK (q.1, q.2.swap)).2))) :
    (#(𝒬.filter fun q => (repCount (A.image ℓ) (B.image ℓ) (ℓ q.1.1 + ℓ q.1.2) : ℝ) < m₀) : ℝ)
      ≤ 3 * (2 * c * #P ^ 3 / T + (√((#P + #P) / √T * (2 * c * #P * #P)) * √Γ +
        (#P + #P) / (v / T ^ 4) * (Γ / K₀)) + Γ / T) + Γ / T ^ 35 := by
  classical
  have hT0 : 0 < T := by linarith
  have hw : 0 < v / T ^ 4 := by positivity
  have hpts : ∀ q ∈ 𝒬, q.1.1 ∈ A ∧ q.1.2 ∈ B ∧ q.2.1 ∈ A' ∧ q.2.2 ∈ B' ∧
      ‖(q.1.1 : ℂ) - q.1.2‖ = ‖(q.2.1 : ℂ) - q.2.2‖ := by
    intro q hq
    obtain ⟨h1, h2, hd⟩ := mem_cmpBetween.1 (h𝒬 q hq).1
    obtain ⟨hx, hy⟩ := mem_product.1 h1
    obtain ⟨hx', hy'⟩ := mem_product.1 h2
    exact ⟨hx, hy, hx', hy', hd⟩
  have hne : ∀ q ∈ 𝒬, q.1.1 ≠ q.1.2 := fun q hq => (h𝒬 q hq).2.1
  have hnorm : ∀ q ∈ 𝒬, ‖((motK q).1 : ℂ)‖ = 1 :=
    fun q hq => norm_motK (hne q hq) (hpts q hq).2.2.2.2
  have hnorm' : ∀ q ∈ 𝒬, ‖((motK (q.1, q.2.swap)).1 : ℂ)‖ = 1 := by
    intro q hq
    refine norm_motK (q := (q.1, q.2.swap)) (hne q hq) ?_
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [(hpts q hq).2.2.2.2, norm_sub_rev]
  have hpop : ∀ x ∈ A, v / T ^ 4 ≤ labelPop A ℓ x := fun x hx => by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (hpopA x hx).1
  have hpop' : ∀ y ∈ B, v / T ^ 4 ≤ labelPop B ℓ y := fun y hy => by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (hpopB y hy).1
  have hμ : ∀ q ∈ 𝒬, ∀ q' ∈ 𝒬, motK q = motK q' → q.1 = q'.1 → q = q' :=
    fun q hq _ _ hg h1 => eq_of_motK_eq (hne q hq) hg h1
  have hμ' : ∀ q ∈ 𝒬, ∀ q' ∈ 𝒬, motK (q.1, q.2.swap) = motK (q'.1, q'.2.swap) →
      q.1 = q'.1 → q = q' := by
    intro q hq q' _ hg h1
    have e := eq_of_motK_eq (q := (q.1, q.2.swap)) (q' := (q'.1, q'.2.swap)) (hne q hq) hg h1
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1 (Prod.swap_injective e.2)
  -- the cost of each restriction
  set cost := 2 * c * #P ^ 3 / T + (√((#P + #P) / √T * (2 * c * #P * #P)) * √Γ +
    (#P + #P) / (v / T ^ 4) * (Γ / K₀)) + Γ / T with hcost
  have hcube : ∀ X W : Finset K, X ⊆ P → W ⊆ P →
      2 * c * #P * #X * #W / T + (√((#P + #P) / √T * (2 * c * #P * #P)) * √Γ +
        (#P + #P) / (v / T ^ 4) * (Γ / K₀)) + Γ / T ≤ cost := by
    intro X W hX hW
    have hX' : (#X : ℝ) ≤ #P := by exact_mod_cast card_le_card hX
    have hW' : (#W : ℝ) ≤ #P := by exact_mod_cast card_le_card hW
    have hXW : (#X : ℝ) * #W ≤ #P * #P :=
      mul_le_mul hX' hW' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h3 : 2 * c * #P * #X * #W / T ≤ 2 * c * #P ^ 3 / T := by
      refine div_le_div_of_nonneg_right ?_ hT0.le
      calc 2 * c * (#P : ℝ) * #X * #W = 2 * c * #P * (#X * #W) := by ring
        _ ≤ 2 * c * #P * (#P * #P) := mul_le_mul_of_nonneg_left hXW (by positivity)
        _ = 2 * c * #P ^ 3 := by ring
    rw [hcost]
    linarith
  set F1 := 𝒬.filter fun q => ¬ Restricted P A A' ℓ ℓ' T (motK q) q.1.1 with hF1
  set F2 := 𝒬.filter fun q => ¬ Restricted P B B' ℓ ℓ' T (motK q) q.1.2 with hF2
  set F3 := 𝒬.filter fun q => ¬ Restricted P A B' ℓ ℓ' T (motK (q.1, q.2.swap)) q.1.1
    with hF3
  have hR1 : (#F1 : ℝ) ≤ cost :=
    (card_unrestricted_le (X := A) (W := A') (ℓ := ℓ) (ℓ' := ℓ') hT hc hK₀ hw hA hA' hpop hcP
      hΓ 𝒬 motK (fun q => q.1.1)
      (fun q hq => ⟨(hpts q hq).1, by rw [motK_apply_fst]; exact (hpts q hq).2.2.1⟩)
      (fun q hq => ⟨hnorm q hq, (h𝒬 q hq).2.2.1, (hbij q hq).1⟩)
      (card_fiber_fst_le motK hμ fun q hq => mem_filter.2 ⟨hB (hpts q hq).2.1, by
        rw [motK_apply_snd (hne q hq)]; exact hB' (hpts q hq).2.2.2.1⟩)).trans
      (hcube A A' hA hA')
  have hR2 : (#F2 : ℝ) ≤ cost :=
    (card_unrestricted_le (X := B) (W := B') (ℓ := ℓ) (ℓ' := ℓ') hT hc hK₀ hw hB hB' hpop' hcP
      hΓ 𝒬 motK (fun q => q.1.2)
      (fun q hq => ⟨(hpts q hq).2.1, by
        rw [motK_apply_snd (hne q hq)]; exact (hpts q hq).2.2.2.1⟩)
      (fun q hq => ⟨hnorm q hq, (h𝒬 q hq).2.2.1, (hbij q hq).2.1⟩)
      (card_fiber_snd_le motK hμ fun q hq => mem_filter.2 ⟨hA (hpts q hq).1, by
        rw [motK_apply_fst]; exact hA' (hpts q hq).2.2.1⟩)).trans
      (hcube B B' hB hB')
  have hR3 : (#F3 : ℝ) ≤ cost :=
    (card_unrestricted_le (X := A) (W := B') (ℓ := ℓ) (ℓ' := ℓ') hT hc hK₀ hw hA hB' hpop hcP
      hΓ 𝒬 (fun q => motK (q.1, q.2.swap)) (fun q => q.1.1)
      (fun q hq => ⟨(hpts q hq).1, by
        rw [motK_apply_fst (q.1, q.2.swap)]; exact (hpts q hq).2.2.2.1⟩)
      (fun q hq => ⟨hnorm' q hq, (h𝒬 q hq).2.2.2, (hbij q hq).2.2⟩)
      (card_fiber_fst_le _ hμ' fun q hq => mem_filter.2 ⟨hB (hpts q hq).2.1, by
        rw [motK_apply_snd (q := (q.1, q.2.swap)) (hne q hq)]
        exact hA' (hpts q hq).2.2.1⟩)).trans
      (hcube A B' hA hB')
  -- the survivors
  set 𝒮 := 𝒬.filter fun q =>
    (repCount (A.image ℓ) (B.image ℓ) (ℓ q.1.1 + ℓ q.1.2) : ℝ) < m₀ ∧
      Restricted P A A' ℓ ℓ' T (motK q) q.1.1 ∧ Restricted P B B' ℓ ℓ' T (motK q) q.1.2 ∧
      Restricted P A B' ℓ ℓ' T (motK (q.1, q.2.swap)) q.1.1 with h𝒮def
  have hS : (#𝒮 : ℝ) ≤ Γ / T ^ 35 := by
    rw [card_eq_sum_card_image motK 𝒮]
    push_cast
    have hfib : ∀ g ∈ 𝒮.image motK, (#(𝒮.filter fun q => motK q = g) : ℝ) ≤
        (#(matchSet P g.1 g.2) : ℝ) ^ 2 / T ^ 35 := by
      intro g _
      refine card_unpop_fiber_le (A' := A') (ℓ' := ℓ') (Φ g) hT hv hP hm₀0 hm₀ hpopA hpopB hA hB'
        g _ ?_
      intro q hq
      obtain ⟨hq, hg⟩ := mem_filter.1 hq
      obtain ⟨hq𝒬, hu, h1, h2, h3⟩ := mem_filter.1 hq
      refine ⟨hg, hne q hq𝒬, ?_, ?_, (hbij q hq𝒬).2.2, hu, ?_, ?_, h3, fun w => ?_⟩
      · rw [← hg]; exact (hbij q hq𝒬).1
      · rw [← hg]; exact (hbij q hq𝒬).2.1
      · rw [← hg]; exact h1
      · rw [← hg]; exact h2
      · rw [← hg]; exact hΦ q hq𝒬 w
    calc ∑ g ∈ 𝒮.image motK, (#(𝒮.filter fun q => motK q = g) : ℝ)
        ≤ ∑ g ∈ 𝒮.image motK, (#(matchSet P g.1 g.2) : ℝ) ^ 2 / T ^ 35 := sum_le_sum hfib
      _ = (∑ g ∈ 𝒮.image motK, (#(matchSet P g.1 g.2) : ℝ) ^ 2) / T ^ 35 := by rw [sum_div]
      _ ≤ Γ / T ^ 35 := by
          refine div_le_div_of_nonneg_right (hΓ _ fun g hg => ?_) (by positivity)
          obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
          have hq𝒬 := (mem_filter.1 hq).1
          exact ⟨hnorm q hq𝒬, (h𝒬 q hq𝒬).2.2.1⟩
  -- the split
  have hsplit : (𝒬.filter fun q =>
      (repCount (A.image ℓ) (B.image ℓ) (ℓ q.1.1 + ℓ q.1.2) : ℝ) < m₀) ⊆ (F1 ∪ F2) ∪ (F3 ∪ 𝒮) := by
    intro q hq
    obtain ⟨hq, hu⟩ := mem_filter.1 hq
    by_cases h1 : Restricted P A A' ℓ ℓ' T (motK q) q.1.1
    · by_cases h2 : Restricted P B B' ℓ ℓ' T (motK q) q.1.2
      · by_cases h3 : Restricted P A B' ℓ ℓ' T (motK (q.1, q.2.swap)) q.1.1
        · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hq, hu, h1, h2, h3⟩))
        · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hq, h3⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hq, h2⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hq, h1⟩))
  have hcard : #(𝒬.filter fun q =>
      (repCount (A.image ℓ) (B.image ℓ) (ℓ q.1.1 + ℓ q.1.2) : ℝ) < m₀) ≤
      #F1 + #F2 + #F3 + #𝒮 := by
    have e0 := card_le_card hsplit
    have e1 := card_union_le (F1 ∪ F2) (F3 ∪ 𝒮)
    have e2 := card_union_le F1 F2
    have e3 := card_union_le F3 𝒮
    omega
  have hcard' : (#(𝒬.filter fun q =>
      (repCount (A.image ℓ) (B.image ℓ) (ℓ q.1.1 + ℓ q.1.2) : ℝ) < m₀) : ℝ) ≤
      #F1 + #F2 + #F3 + #𝒮 := by exact_mod_cast hcard
  linarith

end Unpopular

end ArithmeticRigidity.AssertionB
