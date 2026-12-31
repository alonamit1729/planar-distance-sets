/-
Section 21.3 of Price's manuscript (Hexagon 2612.03581v1): the bad segments are few.

"All these exclusions together cost `o(n²)` segments. Indeed take the union over all ordered
offset pairs `s, t`, conjugation choices and possible `C`’s. The total number is
`exp(O(L^ϵ + (m + 1)²)) = exp(o(L^{ω₀}))`. Use the box cardinality bound after (21.4), and that
each displacement occurs on at most `n` segments. [...] Hence across all comparisons of the
remaining bad segments, one of the two isometry multipliers in each comparison is from a fixed
list overall of size
                                    `≤ exp(O(L^{2τ})).`                                 (21.6)
[...] If `B₀` bad segments remain, Cauchy–Schwarz on lengths yields
                          `B₀² ≪ D(P) n³ (1 + L^{3τ}) = o(n⁴).`
Restoring the excluded segments proves the bad-segment assertion."

Each point `z` of `P` has one representation `z = a(z) + ∑ x(z)_j β_j` with `a(z) ∈ A` and
`|x(z)_j| ≤ M_j`; the segment `(z, z')` has the displacement `z' − z`, with offset
`a(z') − a(z) ∈ A − A` and parameters `x(z') − x(z)` in the box `|x_j| ≤ 2M_j`.

* `sub_eq_of_rep`, `sub_mem_intBox_two`: the representation (21.4) of a displacement.
* `card_seg_fiber_le`: the segments with a given offset and parameters in a set `E` number at
  most `|E| n`.
* `card_bad_le`: **the bad-segment assertion**. If for every ordered pair of offsets the
  comparisons of bad displacements outside sets of at most `η |box|` parameter vectors go through
  at most `Λ_max` multipliers (the conclusion of `exists_pair_multipliers`), then for every
  threshold `2 ≤ T ≤ n` the bad segments number at most
  `2 |A − A|² η |box| n + √(D(P) (2 |A − A|² Λ_max T n² + 16 C n³ (4 + 6 log(2n/T))))`,
  by `sq_card_le_of_compared` of `LengthComparisons.lean`.
-/
import ArithmeticRigidity.AssertionB.PairComparisons
import ArithmeticRigidity.AssertionB.LengthComparisons

open Finset Module NumberField ComplexConjugate
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

open ArithmeticRigidity

section BadSegments

variable {K : IntermediateField ℚ ℂ} {r : ℕ}

/-- The displacement between two represented points `z = a + ∑ x_j β_j`, `z′ = a′ + ∑ x′_j β_j`
is `(a′ − a) + ∑ (x′_j − x_j) β_j`. -/
theorem sub_eq_of_rep {β : Fin r → K} {ra : K → K} {rx : K → Fin r → ℤ} {z z' : K}
    (hz : z = ra z + ∑ j, (rx z j : K) * β j) (hz' : z' = ra z' + ∑ j, (rx z' j : K) * β j) :
    z' - z = (ra z' - ra z) + ∑ j, (((rx z' - rx z) j : ℤ) : K) * β j := by
  have h : ∑ j, (((rx z' - rx z) j : ℤ) : K) * β j =
      ∑ j, (rx z' j : K) * β j - ∑ j, (rx z j : K) * β j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul]
  rw [h]
  linear_combination hz' - hz

/-- The difference of two points of the box `[−M, M]` lies in the box `[−2M, 2M]`. -/
theorem sub_mem_intBox_two {M : Fin r → ℕ} {x y : Fin r → ℤ} (hx : x ∈ intBox M)
    (hy : y ∈ intBox M) : x - y ∈ intBox fun j => 2 * M j := by
  rw [mem_intBox] at hx hy ⊢
  intro i
  have h1 := hx i
  have h2 := hy i
  simp only [Pi.sub_apply]
  push_cast
  calc |x i - y i| ≤ |x i| + |y i| := abs_sub _ _
    _ ≤ M i + M i := add_le_add h1 h2
    _ = 2 * M i := by ring

/-- **Segments with a given offset and displacement.** The segments `(z, z′)` of `P` whose offset
is `s` and whose integer displacement lies in `E` are at most `|E| |P|` in number, since the
displacement `z′ − z` and the point `z` determine the segment. -/
theorem card_seg_fiber_le (β : Fin r → K) {P : Finset K} {ra : K → K} {rx : K → Fin r → ℤ}
    (hrep : ∀ z ∈ P, z = ra z + ∑ j, (rx z j : K) * β j) (s : K) (E : Finset (Fin r → ℤ))
    (F : Finset (K × K))
    (hF : ∀ σ ∈ F, σ ∈ P.offDiag ∧ ra σ.2 - ra σ.1 = s ∧ rx σ.2 - rx σ.1 ∈ E) :
    #F ≤ #E * #P := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun σ => (rx σ.2 - rx σ.1, σ.1)) (fun σ hσ => ?_) ?_
  · have h := hF σ hσ
    exact mem_coe.2 (mem_product.2 ⟨h.2.2, (mem_offDiag.1 h.1).1⟩)
  · intro σ hσ τ hτ hστ
    have h1 := hF σ hσ
    have h2 := hF τ hτ
    simp only [Prod.mk.injEq] at hστ
    have e1 := sub_eq_of_rep (hrep _ (mem_offDiag.1 h1.1).1) (hrep _ (mem_offDiag.1 h1.1).2.1)
    have e2 := sub_eq_of_rep (hrep _ (mem_offDiag.1 h2.1).1) (hrep _ (mem_offDiag.1 h2.1).2.1)
    rw [h1.2.1, hστ.1] at e1
    rw [h2.2.1] at e2
    have h3 := e1.trans e2.symm
    rw [hστ.2] at h3
    exact Prod.ext hστ.2 (sub_left_inj.1 h3)

/-- **The bad segments are few (Section 21.3).** Let every point `z` of `P` be represented as
`z = a(z) + ∑_j x(z)_j β_j` with `a(z) ∈ A` and `x(z)` in the box `[−M, M]`, so that a segment
`(z, z′)` has the offset `a(z′) − a(z) ∈ A − A` and the integer displacement `x(z′) − x(z)` in
the box `[−2M, 2M]`. Suppose that for every ordered pair of offsets `s, t` there are exceptional
displacements `E_s(s, t)`, `E_t(s, t)`, each at most the proportion `η` of the box, and at most
`Λ_max` multipliers, such that two bad displacements of equal length with offsets `s` and `t`
that are not exceptional are compared by one of the multipliers, directly or reversing (this is
`exists_pair_multipliers`). Then, with the bound of Guth and Katz and any `2 ≤ T ≤ |P|`, a set
of bad segments has at most
`2 |A − A|² η |box| |P| + √(D(P) (2 |A − A|² Λ_max T |P|² + 16 C |P|³ (4 + 6 log (2|P|/T))))`
elements: the excluded segments, summed over the ordered offset pairs (each displacement occurs on
at most `|P|` segments), and the rest compared through `sq_card_le_of_compared`. -/
theorem card_bad_le (hK : ConjStable K) (β : Fin r → K) (M : Fin r → ℕ) {P A : Finset K}
    {ra : K → K} {rx : K → Fin r → ℤ}
    (hrep : ∀ z ∈ P, ra z ∈ A ∧ rx z ∈ intBox M ∧ z = ra z + ∑ j, (rx z j : K) * β j)
    (Bad : K → (Fin r → ℤ) → Prop) (Es Et : K → K → Finset (Fin r → ℤ))
    (Λ : K → K → Finset K) {η Λmax : ℝ}
    (hEs : ∀ s ∈ A - A, ∀ t ∈ A - A, (#(Es s t) : ℝ) ≤ η * #(intBox fun j => 2 * M j))
    (hEt : ∀ s ∈ A - A, ∀ t ∈ A - A, (#(Et s t) : ℝ) ≤ η * #(intBox fun j => 2 * M j))
    (hΛ : ∀ s ∈ A - A, ∀ t ∈ A - A, (#(Λ s t) : ℝ) ≤ Λmax)
    (hcmp : ∀ s ∈ A - A, ∀ t ∈ A - A, ∀ x ∈ intBox (fun j => 2 * M j), x ∉ Es s t →
      ∀ y ∈ intBox (fun j => 2 * M j), y ∉ Et s t → Bad s x → Bad t y →
      disp β s t false x * conjRing K hK (disp β s t false x) =
        disp β s t true y * conjRing K hK (disp β s t true y) →
      ∃ u ∈ Λ s t, disp β s t true y = u * disp β s t false x ∨
        disp β s t true y = u * conjRing K hK (disp β s t false x))
    {C : ℝ} (hC : 0 ≤ C) (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C) {T : ℝ} (hT : 2 ≤ T)
    (hTn : T ≤ #P) (Bd : Finset (K × K))
    (hBd : ∀ σ ∈ Bd, σ ∈ P.offDiag ∧ Bad (ra σ.2 - ra σ.1) (rx σ.2 - rx σ.1)) :
    (#Bd : ℝ) ≤ 2 * #(A - A) ^ 2 * η * #(intBox fun j => 2 * M j) * #P +
      √(D (P.image (algebraMap K ℂ)) * (2 * (#(A - A) ^ 2 * Λmax) * T * #P ^ 2 +
        16 * C * #P ^ 3 * (4 + 6 * Real.log (2 * #P / T)))) := by
  classical
  set B2 := intBox fun j => 2 * M j with hB2
  have hdisp : ∀ σ ∈ P.offDiag, σ.2 - σ.1 =
      (ra σ.2 - ra σ.1) + ∑ j, (((rx σ.2 - rx σ.1) j : ℤ) : K) * β j := fun σ hσ =>
    sub_eq_of_rep (hrep _ (mem_offDiag.1 hσ).1).2.2 (hrep _ (mem_offDiag.1 hσ).2.1).2.2
  have hoff : ∀ σ ∈ P.offDiag, ra σ.2 - ra σ.1 ∈ A - A := fun σ hσ =>
    sub_mem_sub (hrep _ (mem_offDiag.1 hσ).2.1).1 (hrep _ (mem_offDiag.1 hσ).1).1
  have hX : ∀ σ ∈ P.offDiag, rx σ.2 - rx σ.1 ∈ B2 := fun σ hσ =>
    sub_mem_intBox_two (hrep _ (mem_offDiag.1 hσ).2.1).2.1 (hrep _ (mem_offDiag.1 hσ).1).2.1
  -- the excluded segments, summed over the ordered offset pairs
  set Ex := Bd.filter (fun σ => ∃ t ∈ A - A, rx σ.2 - rx σ.1 ∈ Es (ra σ.2 - ra σ.1) t ∨
      rx σ.2 - rx σ.1 ∈ Et t (ra σ.2 - ra σ.1)) with hEx
  have hExcard : (#Ex : ℝ) ≤ 2 * #(A - A) ^ 2 * η * #B2 * #P := by
    set F : K → Finset (Fin r → ℤ) → Finset (K × K) := fun s E =>
      P.offDiag.filter (fun σ => ra σ.2 - ra σ.1 = s ∧ rx σ.2 - rx σ.1 ∈ E) with hF
    have hFcard : ∀ s E, #(F s E) ≤ #E * #P := fun s E =>
      card_seg_fiber_le β (fun z hz => (hrep z hz).2.2) s E (F s E) (fun σ hσ => by
        simp only [hF, mem_filter] at hσ
        exact hσ)
    have hsub : Ex ⊆ ((A - A) ×ˢ (A - A)).biUnion
        (fun p => F p.1 (Es p.1 p.2) ∪ F p.1 (Et p.2 p.1)) := by
      intro σ hσ
      simp only [hEx, mem_filter] at hσ
      obtain ⟨hσB, t, ht, hmem⟩ := hσ
      have hσP := (hBd σ hσB).1
      refine mem_biUnion.2 ⟨(ra σ.2 - ra σ.1, t), mem_product.2 ⟨hoff σ hσP, ht⟩, ?_⟩
      rcases hmem with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨hσP, rfl, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hσP, rfl, h⟩)
    have h1 : (#Ex : ℝ) ≤
        ∑ p ∈ (A - A) ×ˢ (A - A), ((#(Es p.1 p.2) : ℝ) + #(Et p.2 p.1)) * #P := by
      calc (#Ex : ℝ) ≤ #(((A - A) ×ˢ (A - A)).biUnion
            (fun p => F p.1 (Es p.1 p.2) ∪ F p.1 (Et p.2 p.1))) := by
            exact_mod_cast card_le_card hsub
        _ ≤ ∑ p ∈ (A - A) ×ˢ (A - A), (#(F p.1 (Es p.1 p.2) ∪ F p.1 (Et p.2 p.1)) : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ ≤ _ := by
            refine sum_le_sum fun p _ => ?_
            have hu := card_union_le (F p.1 (Es p.1 p.2)) (F p.1 (Et p.2 p.1))
            have h2 := hFcard p.1 (Es p.1 p.2)
            have h3 := hFcard p.1 (Et p.2 p.1)
            have h4 : #(F p.1 (Es p.1 p.2) ∪ F p.1 (Et p.2 p.1)) ≤
                (#(Es p.1 p.2) + #(Et p.2 p.1)) * #P := by
              rw [add_mul]
              exact hu.trans (add_le_add h2 h3)
            exact_mod_cast h4
    have h2 : ∀ p ∈ (A - A) ×ˢ (A - A),
        ((#(Es p.1 p.2) : ℝ) + #(Et p.2 p.1)) * #P ≤ 2 * η * #B2 * #P := by
      intro p hp
      have hp' := mem_product.1 hp
      have e1 := hEs p.1 hp'.1 p.2 hp'.2
      have e2 := hEt p.2 hp'.2 p.1 hp'.1
      have hP0 : (0 : ℝ) ≤ #P := Nat.cast_nonneg _
      calc ((#(Es p.1 p.2) : ℝ) + #(Et p.2 p.1)) * #P ≤ (η * #B2 + η * #B2) * #P :=
            mul_le_mul_of_nonneg_right (add_le_add e1 e2) hP0
        _ = 2 * η * #B2 * #P := by ring
    calc (#Ex : ℝ) ≤ _ := h1
      _ ≤ ∑ p ∈ (A - A) ×ˢ (A - A), 2 * η * #B2 * #P := sum_le_sum h2
      _ = _ := by rw [sum_const, card_product, nsmul_eq_mul]; push_cast; ring
  -- the remaining bad segments, in the complex plane
  set S := Bd \ Ex with hSdef
  set ι := algebraMap K ℂ with hι
  set Pc := P.image ι with hPcdef
  set Sc := S.image (fun σ : K × K => (ι σ.1, ι σ.2)) with hSc
  set Λc := ((A - A) ×ˢ (A - A)).biUnion (fun p => (Λ p.1 p.2).image ι) with hΛc
  have hιinj : Function.Injective ι := (algebraMap K ℂ).injective
  have hPc : #Pc = #P := card_image_of_injective _ hιinj
  have hScard : #Sc = #S := card_image_of_injective _ (fun σ τ h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hιinj h.1) (hιinj h.2))
  have hSsub : Sc ⊆ Pc.offDiag := by
    intro w hw
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hw
    have hσP := mem_offDiag.1 (hBd σ (mem_sdiff.1 hσ).1).1
    exact mem_offDiag.2 ⟨mem_image_of_mem _ hσP.1, mem_image_of_mem _ hσP.2.1,
      fun h => hσP.2.2 (hιinj h)⟩
  have hΛcard : (#Λc : ℝ) ≤ #(A - A) ^ 2 * Λmax := by
    calc (#Λc : ℝ) ≤ ∑ p ∈ (A - A) ×ˢ (A - A), (#((Λ p.1 p.2).image ι) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ p ∈ (A - A) ×ˢ (A - A), Λmax := sum_le_sum fun p hp => by
          have hp' := mem_product.1 hp
          exact (Nat.cast_le.2 card_image_le).trans (hΛ p.1 hp'.1 p.2 hp'.2)
      _ = _ := by rw [sum_const, card_product, nsmul_eq_mul]; push_cast; ring
  have hmul : ∀ v : K, ι (v * conjRing K hK v) = ((‖ι v‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    rw [map_mul]
    have h : ι (conjRing K hK v) = conj (ι v) := conjRing_coe K hK v
    rw [h, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcomp : ∀ σ ∈ Sc, ∀ τ ∈ Sc, dist σ.1 σ.2 = dist τ.1 τ.2 → ∃ u ∈ Λc, Compared u σ τ := by
    intro σc hσc τc hτc hd
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hσc
    obtain ⟨τ, hτ, rfl⟩ := mem_image.1 hτc
    have hd' : dist (ι σ.1) (ι σ.2) = dist (ι τ.1) (ι τ.2) := hd
    obtain ⟨hσB, hσEx⟩ := mem_sdiff.1 hσ
    obtain ⟨hτB, hτEx⟩ := mem_sdiff.1 hτ
    obtain ⟨hσP, hσbad⟩ := hBd σ hσB
    obtain ⟨hτP, hτbad⟩ := hBd τ hτB
    set s := ra σ.2 - ra σ.1 with hs_def
    set t := ra τ.2 - ra τ.1 with ht_def
    have hs := hoff σ hσP
    have ht := hoff τ hτP
    have hxs : rx σ.2 - rx σ.1 ∉ Es s t := fun h => hσEx (mem_filter.2 ⟨hσB, t, ht, Or.inl h⟩)
    have hyt : rx τ.2 - rx τ.1 ∉ Et s t := fun h => hτEx (mem_filter.2 ⟨hτB, s, hs, Or.inr h⟩)
    have hdσ : disp β s t false (rx σ.2 - rx σ.1) = σ.2 - σ.1 := by
      rw [hdisp σ hσP]
      rfl
    have hdτ : disp β s t true (rx τ.2 - rx τ.1) = τ.2 - τ.1 := by
      rw [hdisp τ hτP]
      rfl
    have hn : ‖ι (σ.2 - σ.1)‖ = ‖ι (τ.2 - τ.1)‖ := by
      rw [map_sub, map_sub, ← dist_eq_norm, ← dist_eq_norm, dist_comm (ι σ.2),
        dist_comm (ι τ.2)]
      exact hd'
    have heq : disp β s t false (rx σ.2 - rx σ.1) *
        conjRing K hK (disp β s t false (rx σ.2 - rx σ.1)) =
        disp β s t true (rx τ.2 - rx τ.1) * conjRing K hK (disp β s t true (rx τ.2 - rx τ.1)) := by
      rw [hdσ, hdτ]
      apply hιinj
      rw [hmul, hmul, hn]
    obtain ⟨u, hu, hrel⟩ := hcmp s hs t ht _ (hX σ hσP) hxs _ (hX τ hτP) hyt hσbad hτbad heq
    refine ⟨ι u, mem_biUnion.2 ⟨(s, t), mem_product.2 ⟨hs, ht⟩, mem_image_of_mem _ hu⟩, ?_⟩
    rw [hdσ, hdτ] at hrel
    unfold Compared
    rcases hrel with h | h
    · left
      show ι τ.2 - ι τ.1 = ι u * (ι σ.2 - ι σ.1)
      rw [← map_sub, ← map_sub, h, map_mul]
    · right
      show ι τ.2 - ι τ.1 = ι u * conj (ι σ.2 - ι σ.1)
      rw [← map_sub, ← map_sub, h, map_mul]
      exact congrArg _ (conjRing_coe K hK _)
  have hsq := sq_card_le_of_compared hC (hGK _) hSsub Λc hcomp hT (by rw [hPc]; exact hTn)
  rw [hScard, hPc] at hsq
  have hD0 : (0 : ℝ) ≤ D Pc := Nat.cast_nonneg _
  have hT0 : 0 ≤ T := by linarith
  have hsq' : (#S : ℝ) ^ 2 ≤ D Pc * (2 * (#(A - A) ^ 2 * Λmax) * T * #P ^ 2 +
      16 * C * #P ^ 3 * (4 + 6 * Real.log (2 * #P / T))) := by
    refine hsq.trans (mul_le_mul_of_nonneg_left ?_ hD0)
    have hP2 : (0 : ℝ) ≤ T * #P ^ 2 := by positivity
    have h := mul_le_mul_of_nonneg_right hΛcard hP2
    have e1 : 2 * (#Λc : ℝ) * T * #P ^ 2 = 2 * (#Λc * (T * #P ^ 2)) := by ring
    have e2 : 2 * ((#(A - A) : ℝ) ^ 2 * Λmax) * T * #P ^ 2 =
        2 * (#(A - A) ^ 2 * Λmax * (T * #P ^ 2)) := by ring
    rw [e1, e2]
    linarith
  have hSle := Real.abs_le_sqrt hsq'
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at hSle
  have hBdle : #Bd ≤ #Ex + #S := by
    have h : #Bd ≤ #S + #Ex := card_le_card_sdiff_add_card
    omega
  calc (#Bd : ℝ) ≤ #Ex + #S := by exact_mod_cast hBdle
    _ ≤ _ := add_le_add hExcard hSle

end BadSegments

end ArithmeticRigidity.AssertionB
