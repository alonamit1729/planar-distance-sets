/-
The reference segments and the excluded comparisons of Section 16 of Price's manuscript (Hexagon
2612.03581v1).

Section 16: "To compare segments within group `j` use full multiplicities `k_g` on `P₀` and
`l_g = k_g(U_j)`. A comparison in order has a first match internal to `U_j`, so at `g` there are
at most `k_g l_g` such comparisons. Use the line exclusions and multiplicity estimate of §10.9 on
`P₀`. Excepting `O(n³L^{0.1})` comparisons we have some in-order motion, direct or reversing,
with `k_g > K_*`. We may also require `l_g > k_g/F^5 > √n F^{45}`. Indeed the other cases cost
`O(n³L/F^5)` by the comparison bound `∑ k_g l_g` at `g`. For `j ≤ N`, with interval start `R`,
we may require `k_g > n/R^{0.5}`. The excluded cost `∑ k_g l_g` in the range from `K_*` to this
cutoff is `O_b(n³LS^{−15})` by (15.2) and Cauchy–Schwarz. Also require
`l_g > k_g/R^{0.1} > n/R^{0.6}`, costing `O(n³L/R^{0.1})`. Impose the exclusions in either
orientation if that motion has `k_g > K_*` and fails a relevant restriction."

"Choose the reference segment per squared length within group `j` after the preceding segment
restrictions, as in §10.9. The comparison exclusions have total count `O(n³L^{0.1})` for this
group. Except for `O(n²L^{−0.2})` additional segments, each remaining segment admits an in-order
comparison to its reference with such a selected motion."

THIS FILE (Claude):
* `exists_refs`: choosing at each length a segment of `E` with the fewest excluded comparisons
  to the segments of `E` of that length, the segments excluded against their reference number at
  most `√(D · X)`, where `D` is the number of lengths and `X` the number of excluded comparisons
  (by Cauchy–Schwarz, as the minimum at one length is at most the square root of the excluded
  comparisons there).
* `SelMot`: the selected motions, `k_g > K₁`, `l_g > k_g/φ₁`, `k_g > K₂`, `l_g > k_g/φ₂`, with
  `k_g` the matches in `Q` (that is `P₀`) and `l_g` those in `G` (that is `U_j`).
* `sum_sq_omatch_le'`: the bound of Guth and Katz in the form used here.
* `card_cmp_bad_le`: comparisons whose in-order motion has a property cost at most
  `∑ l_g k_g` over motions with that property and `|u| = 1`.
* `card_unselected_le`: the comparisons of segments from `G` to `Q` with no selected in-order
  motion number at most `Z + 2(Γ/φ₁ + √(YΓ) + Γ/φ₂)`, `Γ = 8C|Q|³(4 + 6 log |Q|)`, if at most
  `Z` of them have both in-order multiplicities at most `K₁` (Section 10.9) and `∑ l_g² ≤ Y` over
  motions with `K₁ < k_g ≤ K₂` ((15.2)).
-/
import ArithmeticRigidity.AssertionB.SelectedMotions

open Finset NumberField IsDedekindDomain
open scoped WithZero

namespace ArithmeticRigidity.AssertionB

/-- **The reference segments** (Section 16: "Choose the reference segment per squared length
within group `j` ... Except for `O(n²L^{−0.2})` additional segments, each remaining segment admits
an in-order comparison to its reference with such a selected motion"): there is a choice of a
reference segment `ρ(r) ∈ E` of each length `r` of `E` such that the segments `σ ∈ E` with an
excluded comparison `(ρ(len σ), σ)` number at most `√(D X)`, where `D` is the number of lengths
and `X` the number of excluded comparisons of segments of `E` of equal length. -/
theorem exists_refs {α β : Type*} [Nonempty α] [DecidableEq β] (E : Finset α) (len : α → β)
    (Exc : α → α → Prop) [DecidableRel Exc] :
    ∃ ρ : β → α, (∀ σ ∈ E, ρ (len σ) ∈ E ∧ len (ρ (len σ)) = len σ) ∧
      (#(E.filter fun σ => Exc (ρ (len σ)) σ) : ℝ) ≤
        Real.sqrt (#(E.image len) *
          #((E ×ˢ E).filter fun q => len q.1 = len q.2 ∧ Exc q.1 q.2)) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : β → Finset α, X = fun r => E.filter fun σ => len σ = r := ⟨_, rfl⟩
  have hmin : ∀ r ∈ E.image len, ∃ ρ ∈ X r, ∀ ρ' ∈ X r,
      #((X r).filter fun σ => Exc ρ σ) ≤ #((X r).filter fun σ => Exc ρ' σ) := by
    intro r hr
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hr
    exact exists_min_image _ _ ⟨σ, by rw [hX]; exact mem_filter.2 ⟨hσ, rfl⟩⟩
  choose! ρ hρ hρmin using hmin
  refine ⟨ρ, fun σ hσ => ?_, ?_⟩
  · have h := hρ (len σ) (mem_image_of_mem _ hσ)
    rw [hX] at h
    exact ⟨(mem_filter.1 h).1, (mem_filter.1 h).2⟩
  have hfsq : ∀ r ∈ E.image len, ((#((X r).filter fun σ => Exc (ρ r) σ) : ℕ) : ℝ) ≤
      Real.sqrt (#(((X r) ×ˢ (X r)).filter fun q => Exc q.1 q.2)) := by
    intro r hr
    have h1 : #((X r).filter fun σ => Exc (ρ r) σ) * #(X r) ≤
        #(((X r) ×ˢ (X r)).filter fun q => Exc q.1 q.2) := by
      calc #((X r).filter fun σ => Exc (ρ r) σ) * #(X r)
          = ∑ _ρ' ∈ X r, #((X r).filter fun σ => Exc (ρ r) σ) := by
            rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ ρ' ∈ X r, #((X r).filter fun σ => Exc ρ' σ) :=
            sum_le_sum fun ρ' hρ' => hρmin r hr ρ' hρ'
        _ = #(((X r) ×ˢ (X r)).filter fun q => Exc q.1 q.2) := by
            rw [card_filter, sum_product]
            exact sum_congr rfl fun _ _ => card_filter _ _
    have h2 : #((X r).filter fun σ => Exc (ρ r) σ) ≤ #(X r) := card_filter_le _ _
    apply Real.le_sqrt_of_sq_le
    have h3 : #((X r).filter fun σ => Exc (ρ r) σ) ^ 2 ≤
        #(((X r) ×ˢ (X r)).filter fun q => Exc q.1 q.2) :=
      calc #((X r).filter fun σ => Exc (ρ r) σ) ^ 2
          = #((X r).filter fun σ => Exc (ρ r) σ) * #((X r).filter fun σ => Exc (ρ r) σ) :=
            sq _
        _ ≤ #((X r).filter fun σ => Exc (ρ r) σ) * #(X r) := Nat.mul_le_mul_left _ h2
        _ ≤ _ := h1
    exact_mod_cast h3
  have hsplit : #(E.filter fun σ => Exc (ρ (len σ)) σ) =
      ∑ r ∈ E.image len, #((X r).filter fun σ => Exc (ρ r) σ) := by
    rw [card_eq_sum_card_fiberwise (f := len) (t := E.image len)
      (s := E.filter fun σ => Exc (ρ (len σ)) σ)
      (fun σ hσ => mem_image_of_mem _ (mem_filter.1 hσ).1)]
    refine sum_congr rfl fun r _ => ?_
    congr 1
    ext σ
    simp only [hX, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h3⟩, by rw [← h3]; exact h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨⟨h1, by rw [h3]; exact h2⟩, h3⟩
  have hNsum : ∑ r ∈ E.image len, #(((X r) ×ˢ (X r)).filter fun q => Exc q.1 q.2) =
      #((E ×ˢ E).filter fun q => len q.1 = len q.2 ∧ Exc q.1 q.2) := by
    rw [card_eq_sum_card_fiberwise (f := fun q => len q.1) (t := E.image len)
      (s := (E ×ˢ E).filter fun q => len q.1 = len q.2 ∧ Exc q.1 q.2)
      (fun q hq => mem_image_of_mem _ (mem_product.1 (mem_filter.1 hq).1).1)]
    refine sum_congr rfl fun r _ => ?_
    congr 1
    ext q
    simp only [hX, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      exact ⟨⟨⟨h1, h3⟩, h2.trans h4.symm, h5⟩, h2⟩
    · rintro ⟨⟨⟨h1, h3⟩, h24, h5⟩, h2⟩
      exact ⟨⟨⟨h1, h2⟩, h3, h24.symm.trans h2⟩, h5⟩
  have hnn : ∀ r, (0 : ℝ) ≤ (#(((X r) ×ˢ (X r)).filter fun q => Exc q.1 q.2) : ℝ) :=
    fun r => Nat.cast_nonneg _
  calc (#(E.filter fun σ => Exc (ρ (len σ)) σ) : ℝ)
      = ∑ r ∈ E.image len, ((#((X r).filter fun σ => Exc (ρ r) σ) : ℕ) : ℝ) := by
        rw [hsplit, Nat.cast_sum]
    _ ≤ ∑ r ∈ E.image len, Real.sqrt (#(((X r) ×ˢ (X r)).filter fun q => Exc q.1 q.2)) :=
        sum_le_sum hfsq
    _ ≤ Real.sqrt (#(E.image len) *
          ∑ r ∈ E.image len, ((#(((X r) ×ˢ (X r)).filter fun q => Exc q.1 q.2) : ℕ) : ℝ)) := by
        apply Real.le_sqrt_of_sq_le
        have h := sum_mul_sq_le_sq_mul_sq (E.image len) (fun _ => (1 : ℝ))
          (fun r => Real.sqrt (#(((X r) ×ˢ (X r)).filter fun q => Exc q.1 q.2)))
        simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
        refine h.trans (le_of_eq ?_)
        congr 1
        exact sum_congr rfl fun r _ => Real.sq_sqrt (hnn r)
    _ = Real.sqrt (#(E.image len) *
          #((E ×ˢ E).filter fun q => len q.1 = len q.2 ∧ Exc q.1 q.2)) := by
        rw [← Nat.cast_sum, hNsum]

section Comparisons

variable {K : IntermediateField ℚ ℂ} {hK : ConjStable K}

variable (hK) in
/-- The motion `g` of orientation `ε` is selected (Section 16): its matches `k_g` in `Q` and
`l_g` in `G` satisfy `k_g > K₁`, `l_g > k_g/φ₁`, `k_g > K₂` and `l_g > k_g/φ₂` (in Section 16,
`Q = P₀`, `G = U_j`, `K₁ = K_*`, `φ₁ = F⁵`, and for `j < N` with interval start `R`,
`K₂ = n/R^{0.5}`, `φ₂ = R^{0.1}`). -/
def SelMot (Q G : Finset K) (K₁ K₂ φ₁ φ₂ : ℝ) (ε : Fin 2) (g : K × K) : Prop :=
  K₁ < #(omatch hK Q ε g) ∧ (#(omatch hK Q ε g) : ℝ) / φ₁ < #(omatch hK G ε g) ∧
    K₂ < #(omatch hK Q ε g) ∧ (#(omatch hK Q ε g) : ℝ) / φ₂ < #(omatch hK G ε g)

noncomputable instance (Q G : Finset K) (K₁ K₂ φ₁ φ₂ : ℝ) (ε : Fin 2) (g : K × K) :
    Decidable (SelMot hK Q G K₁ K₂ φ₁ φ₂ ε g) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The bound of Guth and Katz over motions with `|u| = 1` and more than `K₁ ≥ 2` matches in `Q`:
`∑ k_g² ≤ 8C|Q|³(4 + 6 log |Q|)`. -/
theorem sum_sq_omatch_le' {C K₁ : ℝ} (hC : 0 ≤ C) (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C)
    (hK₁ : 2 ≤ K₁) (Q : Finset K) (ε : Fin 2) (M : Finset (K × K))
    (hM : ∀ g ∈ M, ‖(g.1 : ℂ)‖ = 1 ∧ K₁ < #(omatch hK Q ε g)) :
    ∑ g ∈ M, (#(omatch hK Q ε g) : ℝ) ^ 2 ≤ 8 * C * (#Q : ℝ) ^ 3 * (4 + 6 * Real.log #Q) := by
  have hlog : 0 ≤ Real.log #Q := Real.log_natCast_nonneg _
  rcases M.eq_empty_or_nonempty with hM0 | ⟨g₀, hg₀⟩
  · rw [hM0, sum_empty]
    positivity
  have hKQ : K₁ ≤ #Q :=
    (hM g₀ hg₀).2.le.trans (by exact_mod_cast card_le_card (omatch_subset Q ε g₀))
  have hQpos : (0 : ℝ) < #Q := by linarith
  calc ∑ g ∈ M, (#(omatch hK Q ε g) : ℝ) ^ 2
      ≤ 8 * C * (#Q : ℝ) ^ 3 * (4 + 6 * Real.log (#Q / K₁)) :=
        sum_sq_omatch_le hC hGK hK₁ Q hKQ ε M fun g hg => ⟨(hM g hg).1, (hM g hg).2.le⟩
    _ ≤ 8 * C * (#Q : ℝ) ^ 3 * (4 + 6 * Real.log #Q) := by
        have : Real.log (#Q / K₁) ≤ Real.log #Q :=
          Real.log_le_log (by positivity) (div_le_self hQpos.le (by linarith))
        gcongr

/-- Comparisons of segments from `G` to `Q` whose in-order motion of orientation `ε` has the
property `Bad` number at most `∑_{g ∈ B} l_g k_g` for a set `B` of motions with `|u| = 1` and the
property `Bad` ("at `g` there are at most `k_g l_g` such comparisons"). -/
theorem card_cmp_bad_le {E : Finset (K × K)} {G Q : Finset K}
    (hE : ∀ e ∈ E, e.1 ∈ G ∧ e.2 ∈ Q ∧ e.1 ≠ e.2) (ε : Fin 2) (Bad : K × K → Prop)
    [DecidablePred Bad] :
    ∃ B : Finset (K × K), (∀ g ∈ B, ‖(g.1 : ℂ)‖ = 1 ∧ Bad g) ∧
      (#((cmpBetween E E).filter fun q => Bad (omotion hK ε q)) : ℝ) ≤
        ∑ g ∈ B, (#(omatch hK G ε g) : ℝ) * #(omatch hK Q ε g) := by
  classical
  refine ⟨((cmpBetween E E).filter fun q => Bad (omotion hK ε q)).image (omotion hK ε),
    fun g hg => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
    obtain ⟨hq, hbad⟩ := mem_filter.1 hq
    obtain ⟨h1, -, hlen⟩ := mem_cmpBetween.1 hq
    exact ⟨norm_omotion ε (hE _ h1).2.2 hlen, hbad⟩
  · have h := card_cmp_motions_le (hK := hK) hE ε
      (((cmpBetween E E).filter fun q => Bad (omotion hK ε q)).image (omotion hK ε))
    have hsub : (cmpBetween E E).filter (fun q => Bad (omotion hK ε q)) ⊆
        (cmpBetween E E).filter fun q => omotion hK ε q ∈
          ((cmpBetween E E).filter fun q => Bad (omotion hK ε q)).image (omotion hK ε) :=
      fun q hq => mem_filter.2 ⟨(mem_filter.1 hq).1, mem_image_of_mem _ hq⟩
    calc (#((cmpBetween E E).filter fun q => Bad (omotion hK ε q)) : ℝ)
        ≤ #((cmpBetween E E).filter fun q => omotion hK ε q ∈
          ((cmpBetween E E).filter fun q => Bad (omotion hK ε q)).image (omotion hK ε)) := by
          exact_mod_cast card_le_card hsub
      _ ≤ _ := by exact_mod_cast h

/-- **The excluded comparisons** (Section 16): the comparisons of segments from `G` to `Q` with no
selected in-order motion number at most `Z + 2(Γ/φ₁ + √(YΓ) + Γ/φ₂)`,
`Γ = 8C|Q|³(4 + 6 log |Q|)`, if at most `Z` of them have both in-order multiplicities at most
`K₁` (Section 10.9) and `∑ l_g² ≤ Y` over motions with `|u| = 1` and `K₁ < k_g ≤ K₂` ((15.2)). -/
theorem card_unselected_le {E : Finset (K × K)} {G Q : Finset K}
    (hE : ∀ e ∈ E, e.1 ∈ G ∧ e.2 ∈ Q ∧ e.1 ≠ e.2)
    {C K₁ K₂ φ₁ φ₂ Y Z : ℝ} (hC : 0 ≤ C) (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C)
    (hK₁ : 2 ≤ K₁) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hY : 0 ≤ Y)
    (h152 : ∀ (ε : Fin 2) (M : Finset (K × K)), (∀ g ∈ M, ‖(g.1 : ℂ)‖ = 1 ∧
      K₁ < #(omatch hK Q ε g) ∧ (#(omatch hK Q ε g) : ℝ) ≤ K₂) →
      ∑ g ∈ M, (#(omatch hK G ε g) : ℝ) ^ 2 ≤ Y)
    (h109 : (#((cmpBetween E E).filter fun q => (#(omatch hK Q 0 (omotion hK 0 q)) : ℝ) ≤ K₁ ∧
      (#(omatch hK Q 1 (omotion hK 1 q)) : ℝ) ≤ K₁) : ℝ) ≤ Z) :
    (#((cmpBetween E E).filter fun q =>
        ¬ ∃ ε, SelMot hK Q G K₁ K₂ φ₁ φ₂ ε (omotion hK ε q)) : ℝ) ≤
      Z + 2 * (8 * C * (#Q : ℝ) ^ 3 * (4 + 6 * Real.log #Q) / φ₁ +
        Real.sqrt (Y * (8 * C * (#Q : ℝ) ^ 3 * (4 + 6 * Real.log #Q))) +
        8 * C * (#Q : ℝ) ^ 3 * (4 + 6 * Real.log #Q) / φ₂) := by
  classical
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ, Γ = 8 * C * (#Q : ℝ) ^ 3 * (4 + 6 * Real.log #Q) := ⟨_, rfl⟩
  rw [← hΓ]
  have hΓ0 : 0 ≤ Γ := by
    have : 0 ≤ Real.log #Q := Real.log_natCast_nonneg _
    rw [hΓ]; positivity
  have hGKs : ∀ (ε : Fin 2) (M : Finset (K × K)),
      (∀ g ∈ M, ‖(g.1 : ℂ)‖ = 1 ∧ K₁ < #(omatch hK Q ε g)) →
      ∑ g ∈ M, (#(omatch hK Q ε g) : ℝ) ^ 2 ≤ Γ := fun ε M hM => by
    rw [hΓ]; exact sum_sq_omatch_le' hC hGK hK₁ Q ε M hM
  -- the three kinds of failure, for one orientation
  have hbad : ∀ ε : Fin 2,
      (#((cmpBetween E E).filter fun q => K₁ < #(omatch hK Q ε (omotion hK ε q)) ∧
        ¬ SelMot hK Q G K₁ K₂ φ₁ φ₂ ε (omotion hK ε q)) : ℝ) ≤
        Γ / φ₁ + Real.sqrt (Y * Γ) + Γ / φ₂ := by
    intro ε
    obtain ⟨B₁, hB₁, h₁⟩ := card_cmp_bad_le (hK := hK) hE ε fun g =>
      K₁ < #(omatch hK Q ε g) ∧ (#(omatch hK G ε g) : ℝ) ≤ #(omatch hK Q ε g) / φ₁
    obtain ⟨B₂, hB₂, h₂⟩ := card_cmp_bad_le (hK := hK) hE ε fun g =>
      K₁ < #(omatch hK Q ε g) ∧ (#(omatch hK Q ε g) : ℝ) ≤ K₂
    obtain ⟨B₃, hB₃, h₃⟩ := card_cmp_bad_le (hK := hK) hE ε fun g =>
      K₁ < #(omatch hK Q ε g) ∧ (#(omatch hK G ε g) : ℝ) ≤ #(omatch hK Q ε g) / φ₂
    obtain ⟨S₁, hS₁⟩ : ∃ S, S = (cmpBetween E E).filter fun q =>
        K₁ < #(omatch hK Q ε (omotion hK ε q)) ∧
        (#(omatch hK G ε (omotion hK ε q)) : ℝ) ≤ #(omatch hK Q ε (omotion hK ε q)) / φ₁ :=
      ⟨_, rfl⟩
    obtain ⟨S₂, hS₂⟩ : ∃ S, S = (cmpBetween E E).filter fun q =>
        K₁ < #(omatch hK Q ε (omotion hK ε q)) ∧
        (#(omatch hK Q ε (omotion hK ε q)) : ℝ) ≤ K₂ := ⟨_, rfl⟩
    obtain ⟨S₃, hS₃⟩ : ∃ S, S = (cmpBetween E E).filter fun q =>
        K₁ < #(omatch hK Q ε (omotion hK ε q)) ∧
        (#(omatch hK G ε (omotion hK ε q)) : ℝ) ≤ #(omatch hK Q ε (omotion hK ε q)) / φ₂ :=
      ⟨_, rfl⟩
    have hsub : (cmpBetween E E).filter (fun q => K₁ < #(omatch hK Q ε (omotion hK ε q)) ∧
        ¬ SelMot hK Q G K₁ K₂ φ₁ φ₂ ε (omotion hK ε q)) ⊆ S₁ ∪ S₂ ∪ S₃ := by
      intro q hq
      obtain ⟨hq, hk, hns⟩ := mem_filter.1 hq
      unfold SelMot at hns
      by_cases c1 : (#(omatch hK Q ε (omotion hK ε q)) : ℝ) / φ₁ <
          #(omatch hK G ε (omotion hK ε q))
      · by_cases c2 : K₂ < #(omatch hK Q ε (omotion hK ε q))
        · have c3 : ¬ ((#(omatch hK Q ε (omotion hK ε q)) : ℝ) / φ₂ <
              #(omatch hK G ε (omotion hK ε q))) := fun c3 => hns ⟨hk, c1, c2, c3⟩
          rw [hS₃]
          exact mem_union_right _ (mem_filter.2 ⟨hq, hk, le_of_not_gt c3⟩)
        · rw [hS₂]
          exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hq, hk, le_of_not_gt c2⟩))
      · rw [hS₁]
        exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hq, hk, le_of_not_gt c1⟩))
    -- the three costs
    have hc₁ : (#S₁ : ℝ) ≤ Γ / φ₁ := by
      refine (hS₁ ▸ h₁).trans ?_
      calc ∑ g ∈ B₁, (#(omatch hK G ε g) : ℝ) * #(omatch hK Q ε g)
          ≤ ∑ g ∈ B₁, (#(omatch hK Q ε g) : ℝ) / φ₁ * #(omatch hK Q ε g) :=
            sum_le_sum fun g hg => mul_le_mul_of_nonneg_right (hB₁ g hg).2.2 (by positivity)
        _ = (∑ g ∈ B₁, (#(omatch hK Q ε g) : ℝ) ^ 2) / φ₁ := by
            rw [sum_div]; exact sum_congr rfl fun g _ => by ring
        _ ≤ Γ / φ₁ := div_le_div_of_nonneg_right
            (hGKs ε B₁ fun g hg => ⟨(hB₁ g hg).1, (hB₁ g hg).2.1⟩) hφ₁.le
    have hc₃ : (#S₃ : ℝ) ≤ Γ / φ₂ := by
      refine (hS₃ ▸ h₃).trans ?_
      calc ∑ g ∈ B₃, (#(omatch hK G ε g) : ℝ) * #(omatch hK Q ε g)
          ≤ ∑ g ∈ B₃, (#(omatch hK Q ε g) : ℝ) / φ₂ * #(omatch hK Q ε g) :=
            sum_le_sum fun g hg => mul_le_mul_of_nonneg_right (hB₃ g hg).2.2 (by positivity)
        _ = (∑ g ∈ B₃, (#(omatch hK Q ε g) : ℝ) ^ 2) / φ₂ := by
            rw [sum_div]; exact sum_congr rfl fun g _ => by ring
        _ ≤ Γ / φ₂ := div_le_div_of_nonneg_right
            (hGKs ε B₃ fun g hg => ⟨(hB₃ g hg).1, (hB₃ g hg).2.1⟩) hφ₂.le
    have hc₂ : (#S₂ : ℝ) ≤ Real.sqrt (Y * Γ) := by
      refine (hS₂ ▸ h₂).trans ?_
      apply Real.le_sqrt_of_sq_le
      have hl := h152 ε B₂ fun g hg => ⟨(hB₂ g hg).1, (hB₂ g hg).2.1, (hB₂ g hg).2.2⟩
      have hk := hGKs ε B₂ fun g hg => ⟨(hB₂ g hg).1, (hB₂ g hg).2.1⟩
      calc (∑ g ∈ B₂, (#(omatch hK G ε g) : ℝ) * #(omatch hK Q ε g)) ^ 2
          ≤ (∑ g ∈ B₂, (#(omatch hK G ε g) : ℝ) ^ 2) *
              ∑ g ∈ B₂, (#(omatch hK Q ε g) : ℝ) ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ Y * Γ := mul_le_mul hl hk (sum_nonneg fun _ _ => by positivity) hY
    have hcard : #((cmpBetween E E).filter fun q => K₁ < #(omatch hK Q ε (omotion hK ε q)) ∧
        ¬ SelMot hK Q G K₁ K₂ φ₁ φ₂ ε (omotion hK ε q)) ≤ #S₁ + #S₂ + #S₃ :=
      (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
    have hcard' := (Nat.cast_le (α := ℝ)).2 hcard
    push_cast at hcard'
    linarith
  -- the excluded comparisons
  have hsub : (cmpBetween E E).filter (fun q =>
      ¬ ∃ ε, SelMot hK Q G K₁ K₂ φ₁ φ₂ ε (omotion hK ε q)) ⊆
      ((cmpBetween E E).filter fun q => (#(omatch hK Q 0 (omotion hK 0 q)) : ℝ) ≤ K₁ ∧
        (#(omatch hK Q 1 (omotion hK 1 q)) : ℝ) ≤ K₁) ∪
      (((cmpBetween E E).filter fun q => K₁ < #(omatch hK Q 0 (omotion hK 0 q)) ∧
        ¬ SelMot hK Q G K₁ K₂ φ₁ φ₂ 0 (omotion hK 0 q)) ∪
      ((cmpBetween E E).filter fun q => K₁ < #(omatch hK Q 1 (omotion hK 1 q)) ∧
        ¬ SelMot hK Q G K₁ K₂ φ₁ φ₂ 1 (omotion hK 1 q))) := by
    intro q hq
    obtain ⟨hq, hns⟩ := mem_filter.1 hq
    push Not at hns
    by_cases c0 : K₁ < #(omatch hK Q 0 (omotion hK 0 q))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hq, c0, hns 0⟩))
    · by_cases c1 : K₁ < #(omatch hK Q 1 (omotion hK 1 q))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hq, c1, hns 1⟩))
      · exact mem_union_left _ (mem_filter.2 ⟨hq, le_of_not_gt c0, le_of_not_gt c1⟩)
  have hcard := card_le_card hsub
  have hu1 := card_union_le ((cmpBetween E E).filter fun q =>
    (#(omatch hK Q 0 (omotion hK 0 q)) : ℝ) ≤ K₁ ∧ (#(omatch hK Q 1 (omotion hK 1 q)) : ℝ) ≤ K₁)
    (((cmpBetween E E).filter fun q => K₁ < #(omatch hK Q 0 (omotion hK 0 q)) ∧
        ¬ SelMot hK Q G K₁ K₂ φ₁ φ₂ 0 (omotion hK 0 q)) ∪
      ((cmpBetween E E).filter fun q => K₁ < #(omatch hK Q 1 (omotion hK 1 q)) ∧
        ¬ SelMot hK Q G K₁ K₂ φ₁ φ₂ 1 (omotion hK 1 q)))
  have hu2 := card_union_le ((cmpBetween E E).filter fun q =>
    K₁ < #(omatch hK Q 0 (omotion hK 0 q)) ∧ ¬ SelMot hK Q G K₁ K₂ φ₁ φ₂ 0 (omotion hK 0 q))
    ((cmpBetween E E).filter fun q => K₁ < #(omatch hK Q 1 (omotion hK 1 q)) ∧
        ¬ SelMot hK Q G K₁ K₂ φ₁ φ₂ 1 (omotion hK 1 q))
  have h0 := hbad 0
  have h1 := hbad 1
  have hsum : (#((cmpBetween E E).filter fun q =>
      ¬ ∃ ε, SelMot hK Q G K₁ K₂ φ₁ φ₂ ε (omotion hK ε q)) : ℝ) ≤
      #((cmpBetween E E).filter fun q => (#(omatch hK Q 0 (omotion hK 0 q)) : ℝ) ≤ K₁ ∧
        (#(omatch hK Q 1 (omotion hK 1 q)) : ℝ) ≤ K₁) +
      (#((cmpBetween E E).filter fun q => K₁ < #(omatch hK Q 0 (omotion hK 0 q)) ∧
        ¬ SelMot hK Q G K₁ K₂ φ₁ φ₂ 0 (omotion hK 0 q)) : ℝ) +
      #((cmpBetween E E).filter fun q => K₁ < #(omatch hK Q 1 (omotion hK 1 q)) ∧
        ¬ SelMot hK Q G K₁ K₂ φ₁ φ₂ 1 (omotion hK 1 q)) := by
    have := hcard.trans (hu1.trans (Nat.add_le_add_left hu2 _))
    rw [← add_assoc] at this
    exact_mod_cast this
  linarith

end Comparisons

end ArithmeticRigidity.AssertionB
