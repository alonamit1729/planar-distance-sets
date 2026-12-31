/-
Section 22.6 of Price's manuscript (Hexagon 2612.03581v1), from its third paragraph on: the
relation `𝓔` of (22.12), and that it is large.

"Define `𝓔 ⊆ P²` to be empty if `dim_E W₀ ≥ 2`. Otherwise take all pairs `p, q` for which, for
some two-witness offset pair `s, t` of §22.4 with its fixed `c`,

  `s_p − s_q = s`,  `ψ([x_p]) − ψ([x_q]) = −ψ([c])`.  (22.12)

This does not use the passing or color requirements. Among the retained passing segments
outside `𝓔`, all same-color comparisons were counted in the preceding estimates, in §22.2 or
in the exceptions to (22.3). If there are `M` such segments, Cauchy–Schwarz on colors gives
`M² ≪ D(P) R^0.04 ω n³ R^0.21`, `M / (ω n²) ≪ R^−0.075` by `ω √L ≥ R^0.4`. Thus `𝓔` contains
`≫ ω n²` passing pairs, and `dim_E W₀ = 1`. […]

Partition `P` just by `(s_p, ψ([x_p]))`. Each part is paired in (22.12) with at most
`exp(O(R^0.01))` other parts in either role, since `s, t` and the label in one role specify
the label in the other. […] Thus `|𝓔| ≫ n²`."

The points have their representations `p = s_p + α x_p` with `s_p ∈ A`, and the label of `p`
is `ptLabel … p = (s_p, ψ([x_p]))` (`ComparisonCost.lean`). The pairs of offsets are those
of `(A − A) × (A − A)`, and the fixed vector `c` of a pair of offsets `o` is `liftOf … o`.

* `RelLabel`, `relLabels`: the condition (22.12) as a set of pairs of labels, so that the
  relation is `rel P lab (relLabels …)` in the notation of `PairsToPoints.lean`;
  `mem_rel_relLabels` spells it out for two points.
* `card_filter_fst_relLabels_le`, `card_filter_snd_relLabels_le`: a label is the first
  member, and the second member, of at most `#𝒪` pairs of the relation, where `𝒪` is the set
  of the pairs of offsets; `card_offsets_le_exp`: `#𝒪 ≤ e^{4 R^0.01}`.
* `motionSol_of_comparison`, `excComparison_of_not_mem_rel`: **outside the relation, a
  comparison is exceptional.** If `p' − q' = u (p − q)` with `u ∈ 𝒰`, `p ≠ q` and `(p, q)`
  not in the relation, then the comparison is one of those counted in `ComparisonCost.lean`:
  its pair of offsets has the rotation `u` only, or `ψ([c + x_p − x_q]) ≠ 0`, or
  `dim_E W₀ ≥ 2`.
* `Listed K R T u`: the condition (22.3) on a ratio `u`: `h(u) ≤ R²`, and the orders of `u`
  at the primes above the `p ≤ R^J`, `J = (d + 2)^10 ⌈log R⌉`, are those of a member of the
  list `T`.
* `card_monoPairs_outside_le`: **the same-colour comparisons outside the relation are all
  counted.** Let `S` be a set of nonzero passing segments with a colouring that refines
  length. Every ordered pair of segments of `S` of one colour, with the first one outside
  the relation, is of one of 4 kinds: its ratio fails (22.3) (at most `c₂ ω n³ R^0.21` by
  hypothesis); its ratio has height at most `R^0.2` (`small_height_cost_of_tail`, on the
  bound of Guth and Katz); its motion has fewer than `n e^{−R⁴}` point matches
  (`omission_small_matches`); or its ratio is a middle rotation, and then it is exceptional
  (`sum_card_excComparisons_le_rpow`). Together at most `(c₂ + 12 C₁ C + 3) ω n³ R^0.21`.
* `card_sdiff_rel_le`: the Cauchy–Schwarz step: at most `√(c C* R^−0.15) ω n²` segments of
  `S` are outside the relation. `pairs_to_relation`, `pairs_to_relation_explicit`: the count
  of `PairsToPoints.lean` stated for the relation itself,
  `(θ − √(c C* R^−0.15) − e^{−R} − 2 e^{−R^0.01}) n² ≤ C₁ |rel|`.
* `rel_relLabels_large`: **the relation (22.12) is large, and `dim_E W₀ = 1`.** With
  `c = c₂ + 12 C₁ C + 3`: at least `(θ − √(c C* R^−0.15)) ω n²` retained segments are in the
  relation; `(θ − √(c C* R^−0.15) − e^{−R} − 2 e^{−R^0.01}) n² ≤ C₁ |𝓔|`; and if
  `√(c C* R^−0.15) < θ` then `dim_E W₀ = 1`.

What is assumed and not proved here: the bound (22.2) for the passing pairs (`PassBound`);
the bound of Guth and Katz for the points in the complex plane (`RichMotionTail`); the
retained segments, their colouring and the list `T` with the exceptions to (22.3), which
are hypotheses of Proposition 22.1 (Section 25 of the manuscript verifies them where it
applies the proposition); and that the set `𝒰` contains every rotation of height above
`R^0.2` that satisfies (22.3) and occurs in a motion with at least `n e^{−R⁴}` point matches
(the manuscript defines the field `E` and the middle rotations so that this holds). The
sentences of Section 22.6 on the additional hypotheses of the proposition
(`|𝓔| ≥ (1 − O(R^−0.04)) n²`) are not formalized; the proof of Assertion B does not use them.
-/
import ArithmeticRigidity.AssertionB.ComparisonCost
import ArithmeticRigidity.AssertionB.RichMotions

open Finset Module NumberField
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

/-! ### The relation (22.12) -/

section Relation

variable {E K ι : Type*} [Field E] [Field K] [Algebra E K] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A comparison between points with their representations is a solution of (22.6), for the
offsets `(s_p − s_q, s_{p'} − s_{q'})` and the vectors `x_p − x_q`, `x_{p'} − x_{q'}`. -/
theorem motionSol_of_comparison [DecidableEq K] {α : (ι → E) →ₗ[E] K} {M : ι → ℕ}
    {P A : Finset K} {𝒰 : Finset E} {sOf : K → K} {xOf : K → ι → ℤ}
    (hrep : ∀ p ∈ P, sOf p ∈ A ∧ (∀ i, |xOf p i| ≤ 2 * M i) ∧
      p = sOf p + α (intVec E (xOf p)))
    {u : E} (hu : u ∈ 𝒰) {p q p' q' : K} (hp : p ∈ P) (hq : q ∈ P) (hp' : p' ∈ P)
    (hq' : q' ∈ P) (hne : p ≠ q) (hrel : p' - q' = algebraMap E K u * (p - q)) :
    MotionSol α M (P - P) 𝒰 (sOf p - sOf q, sOf p' - sOf q') u (xOf p - xOf q)
        (xOf p' - xOf q') ∧
      sOf p - sOf q + α (intVec E (xOf p - xOf q)) = p - q := by
  obtain ⟨-, hxp, hrp⟩ := hrep p hp
  obtain ⟨-, hxq, hrq⟩ := hrep q hq
  obtain ⟨-, hxp', hrp'⟩ := hrep p' hp'
  obtain ⟨-, hxq', hrq'⟩ := hrep q' hq'
  have hbound : ∀ {a b : K}, (∀ i, |xOf a i| ≤ 2 * M i) → (∀ i, |xOf b i| ≤ 2 * M i) →
      ∀ i, |(xOf a - xOf b) i| ≤ 4 * M i := by
    intro a b ha hb i
    have h1 := abs_sub (xOf a i) (xOf b i)
    have h2 := ha i
    have h3 := hb i
    rw [Pi.sub_apply]
    linarith
  have hv : sOf p - sOf q + α (intVec E (xOf p - xOf q)) = p - q := by
    rw [intVec_sub, map_sub]
    linear_combination hrq - hrp
  have hw : sOf p' - sOf q' + α (intVec E (xOf p' - xOf q')) = p' - q' := by
    rw [intVec_sub, map_sub]
    linear_combination hrq' - hrp'
  refine ⟨⟨hu, hbound hxp hxq, hbound hxp' hxq', ?_, ?_, ?_, ?_⟩, hv⟩
  · show sOf p' - sOf q' + α (intVec E (xOf p' - xOf q'))
      = u • (sOf p - sOf q + α (intVec E (xOf p - xOf q)))
    rw [hv, hw, hrel, Algebra.smul_def]
  · show sOf p - sOf q + α (intVec E (xOf p - xOf q)) ∈ P - P
    rw [hv]
    exact Finset.sub_mem_sub hp hq
  · show sOf p' - sOf q' + α (intVec E (xOf p' - xOf q')) ∈ P - P
    rw [hw]
    exact Finset.sub_mem_sub hp' hq'
  · show sOf p - sOf q + α (intVec E (xOf p - xOf q)) ≠ 0
    rw [hv]
    exact sub_ne_zero.2 hne

/-- The condition (22.12) on a pair of labels `lm = (λ(p), λ(q))`: `dim_E W₀ ≤ 1`, and for
some pair of offsets `o = (s, t)` of `𝒪` with two witnesses and its fixed vector `c`,
`s_p − s_q = s` and `ψ([x_p]) − ψ([x_q]) = −ψ([c])`. -/
def RelLabel (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) (H : ℝ) (Lg : Set ι) (U : Finset K)
    (𝒰 : Finset E) (𝒪 : Finset (K × K))
    (lm : (K × ProjSpace α M H Lg) × (K × ProjSpace α M H Lg)) : Prop :=
  finrank E (longSpan α (fun i => (M i : ℝ)) H Lg) ≤ 1 ∧
    ∃ o ∈ 𝒪, (∃ c, IsLift α M U 𝒰 o c) ∧ lm.1.1 - lm.2.1 = o.1 ∧
      lm.1.2 - lm.2.2 = -projLong α (fun i => (M i : ℝ)) H Lg
        (Submodule.Quotient.mk (liftOf α M U 𝒰 o))

open Classical in
/-- The pairs of labels of the relation (22.12): "Define `𝓔 ⊆ P²` to be empty if
`dim_E W₀ ≥ 2`. Otherwise take all pairs `p, q` for which, for some two-witness offset pair
`s, t` of §22.4 with its fixed `c`, `s_p − s_q = s` and `ψ([x_p]) − ψ([x_q]) = −ψ([c])`."
Here `Ls` is the set of the labels of the points, and `𝒪` the set of the pairs of offsets.
The relation itself is `rel P lab (relLabels …)`. -/
noncomputable def relLabels (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) (H : ℝ) (Lg : Set ι)
    (U : Finset K) (𝒰 : Finset E) (𝒪 : Finset (K × K))
    (Ls : Finset (K × ProjSpace α M H Lg)) :
    Finset ((K × ProjSpace α M H Lg) × (K × ProjSpace α M H Lg)) :=
  (Ls ×ˢ Ls).filter (RelLabel α M H Lg U 𝒰 𝒪)

variable [DecidableEq K]

open Classical in
/-- The relation (22.12) between two points, in terms of their representations. -/
theorem mem_rel_relLabels {α : (ι → E) →ₗ[E] K} {M : ι → ℕ} {H : ℝ} {Lg : Set ι}
    {U : Finset K} {𝒰 : Finset E} {𝒪 : Finset (K × K)} {P : Finset K} {sOf : K → K}
    {xOf : K → ι → ℤ} {p q : K} :
    (p, q) ∈ rel P (ptLabel α M H Lg sOf xOf)
        (relLabels α M H Lg U 𝒰 𝒪 (P.image (ptLabel α M H Lg sOf xOf))) ↔
      p ∈ P ∧ q ∈ P ∧ finrank E (longSpan α (fun i => (M i : ℝ)) H Lg) ≤ 1 ∧
        ∃ o ∈ 𝒪, (∃ c, IsLift α M U 𝒰 o c) ∧ sOf p - sOf q = o.1 ∧
          projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk (intVec E (xOf p)))
            - projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk (intVec E (xOf q)))
            = -projLong α (fun i => (M i : ℝ)) H Lg
              (Submodule.Quotient.mk (liftOf α M U 𝒰 o)) := by
  rw [mem_rel]
  unfold relLabels
  rw [mem_filter, mem_product]
  constructor
  · rintro ⟨⟨hp, hq⟩, -, hdim, h⟩
    exact ⟨hp, hq, hdim, h⟩
  · rintro ⟨hp, hq, hdim, h⟩
    exact ⟨⟨hp, hq⟩, ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hq⟩, hdim, h⟩

/-- "Each part is paired in (22.12) with at most `exp(O(R^0.01))` other parts in either
role, since `s, t` and the label in one role specify the label in the other": a label is
the first member of at most `#𝒪` pairs of the relation. -/
theorem card_filter_fst_relLabels_le (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) (H : ℝ) (Lg : Set ι)
    (U : Finset K) (𝒰 : Finset E) (𝒪 : Finset (K × K))
    (Ls : Finset (K × ProjSpace α M H Lg)) (l : K × ProjSpace α M H Lg)
    [DecidablePred fun e : (K × ProjSpace α M H Lg) × (K × ProjSpace α M H Lg) => e.1 = l] :
    #((relLabels α M H Lg U 𝒰 𝒪 Ls).filter (fun e => e.1 = l)) ≤ #𝒪 := by
  classical
  refine (card_le_card ?_).trans (card_image_le (s := 𝒪)
    (f := fun o => (l, ((l.1 - o.1, l.2 + projLong α (fun i => (M i : ℝ)) H Lg
      (Submodule.Quotient.mk (liftOf α M U 𝒰 o))) : K × ProjSpace α M H Lg))))
  rintro ⟨e₁, e₂⟩ he
  obtain ⟨he1, hl⟩ := mem_filter.1 he
  simp only at hl
  subst hl
  unfold relLabels at he1
  obtain ⟨-, -, o, ho, -, h1, h2⟩ := mem_filter.1 he1
  simp only at h1 h2
  refine mem_image.2 ⟨o, ho, ?_⟩
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show e₁.1 - o.1 = e₂.1
    rw [← h1]
    ring
  · show e₁.2 + projLong α (fun i => (M i : ℝ)) H Lg
      (Submodule.Quotient.mk (liftOf α M U 𝒰 o)) = e₂.2
    calc e₁.2 + projLong α (fun i => (M i : ℝ)) H Lg
          (Submodule.Quotient.mk (liftOf α M U 𝒰 o))
        = e₁.2 - -projLong α (fun i => (M i : ℝ)) H Lg
          (Submodule.Quotient.mk (liftOf α M U 𝒰 o)) := by abel
      _ = e₁.2 - (e₁.2 - e₂.2) := by rw [h2]
      _ = e₂.2 := by abel

/-- A label is the second member of at most `#𝒪` pairs of the relation. -/
theorem card_filter_snd_relLabels_le (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) (H : ℝ) (Lg : Set ι)
    (U : Finset K) (𝒰 : Finset E) (𝒪 : Finset (K × K))
    (Ls : Finset (K × ProjSpace α M H Lg)) (m : K × ProjSpace α M H Lg)
    [DecidablePred fun e : (K × ProjSpace α M H Lg) × (K × ProjSpace α M H Lg) => e.2 = m] :
    #((relLabels α M H Lg U 𝒰 𝒪 Ls).filter (fun e => e.2 = m)) ≤ #𝒪 := by
  classical
  refine (card_le_card ?_).trans (card_image_le (s := 𝒪)
    (f := fun o => (((m.1 + o.1, m.2 - projLong α (fun i => (M i : ℝ)) H Lg
      (Submodule.Quotient.mk (liftOf α M U 𝒰 o))) : K × ProjSpace α M H Lg), m)))
  rintro ⟨e₁, e₂⟩ he
  obtain ⟨he1, hm⟩ := mem_filter.1 he
  simp only at hm
  subst hm
  unfold relLabels at he1
  obtain ⟨-, -, o, ho, -, h1, h2⟩ := mem_filter.1 he1
  simp only at h1 h2
  refine mem_image.2 ⟨o, ho, ?_⟩
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · show e₂.1 + o.1 = e₁.1
    rw [← h1]
    ring
  · show e₂.2 - projLong α (fun i => (M i : ℝ)) H Lg
      (Submodule.Quotient.mk (liftOf α M U 𝒰 o)) = e₁.2
    calc e₂.2 - projLong α (fun i => (M i : ℝ)) H Lg
          (Submodule.Quotient.mk (liftOf α M U 𝒰 o))
        = e₂.2 + -projLong α (fun i => (M i : ℝ)) H Lg
          (Submodule.Quotient.mk (liftOf α M U 𝒰 o)) := by abel
      _ = e₂.2 + (e₁.2 - e₂.2) := by rw [h2]
      _ = e₁.2 := by abel

open Classical in
/-- **Outside the relation, a comparison is exceptional.** Let the comparison
`((p, q), (p', q'))` have its ratio `u` in `𝒰` and `p ≠ q`. If `(p, q)` is not in the
relation (22.12), then for its pair of offsets either `u` is the only rotation, or
`ψ([c + x_p − x_q]) ≠ 0`, or `dim_E W₀ ≥ 2`. -/
theorem excComparison_of_not_mem_rel {α : (ι → E) →ₗ[E] K} {M : ι → ℕ} {H : ℝ}
    {Lg : Set ι} {P A : Finset K} {𝒰 : Finset E} {sOf : K → K} {xOf : K → ι → ℤ}
    (hrep : ∀ p ∈ P, sOf p ∈ A ∧ (∀ i, |xOf p i| ≤ 2 * M i) ∧
      p = sOf p + α (intVec E (xOf p)))
    {u : E} (hu : u ∈ 𝒰) {p q p' q' : K} (hp : p ∈ P) (hq : q ∈ P) (hp' : p' ∈ P)
    (hq' : q' ∈ P) (hne : p ≠ q) (hrel : p' - q' = algebraMap E K u * (p - q))
    (hout : (p, q) ∉ rel P (ptLabel α M H Lg sOf xOf)
      (relLabels α M H Lg (P - P) 𝒰 ((A - A) ×ˢ (A - A))
        (P.image (ptLabel α M H Lg sOf xOf)))) :
    ExcComparison α M H Lg (P - P) 𝒰 (liftOf α M (P - P) 𝒰) sOf xOf u ((p, q), (p', q')) := by
  by_contra hnot
  apply hout
  unfold ExcComparison at hnot
  rw [not_or, not_or] at hnot
  obtain ⟨h1, h2, h3⟩ := hnot
  simp only [not_forall] at h1
  obtain ⟨u', x', y', hsol', hu'⟩ := h1
  have hsol := (motionSol_of_comparison hrep hu hp hq hp' hq' hne hrel).1
  have hlift : ∃ c, IsLift α M (P - P) 𝒰 (sOf p - sOf q, sOf p' - sOf q') c :=
    ⟨_, u', u, x', y', xOf p - xOf q, xOf p' - xOf q', hu', hsol', hsol, rfl⟩
  rw [mem_rel_relLabels]
  refine ⟨hp, hq, by omega, (sOf p - sOf q, sOf p' - sOf q'),
    mem_product.2 ⟨Finset.sub_mem_sub (hrep p hp).1 (hrep q hq).1,
      Finset.sub_mem_sub (hrep p' hp').1 (hrep q' hq').1⟩, hlift, rfl, ?_⟩
  have hz : projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk
      (liftOf α M (P - P) 𝒰 (sOf p - sOf q, sOf p' - sOf q')
        + intVec E (xOf p - xOf q))) = 0 := not_not.1 h2
  rw [intVec_sub, ← add_sub_assoc, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add,
    map_sub, map_add] at hz
  obtain ⟨a, ha⟩ : ∃ a, a = projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk
      (liftOf α M (P - P) 𝒰 (sOf p - sOf q, sOf p' - sOf q'))) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = projLong α (fun i => (M i : ℝ)) H Lg
      (Submodule.Quotient.mk (intVec E (xOf p))) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = projLong α (fun i => (M i : ℝ)) H Lg
      (Submodule.Quotient.mk (intVec E (xOf q))) := ⟨_, rfl⟩
  rw [← ha, ← hb, ← hc] at hz ⊢
  calc b - c = (a + b - c) - a := by abel
    _ = 0 - a := by rw [hz]
    _ = -a := zero_sub a

end Relation

/-! ### The same-colour comparisons outside the relation -/

section Classification

/-- If every element of `W` lies in a set `F u` with `u ∈ Us`, then
`#W ≤ ∑_{u ∈ Us} #(F u)`. -/
theorem card_le_sum_card_of_forall_exists {β κ : Type*} [DecidableEq β] (W : Finset β)
    (Us : Finset κ) (F : κ → Finset β) (h : ∀ c ∈ W, ∃ u ∈ Us, c ∈ F u) :
    #W ≤ ∑ u ∈ Us, #(F u) :=
  (card_le_card fun c hc => by
    obtain ⟨u, hu, hcu⟩ := h c hc
    exact mem_biUnion.2 ⟨u, hu, hcu⟩).trans card_biUnion_le

/-- `x ≤ R^0.01` if `x^100 ≤ R`. -/
theorem le_rpow_of_pow_le {x R : ℝ} (h : x ^ 100 ≤ R) : x ≤ R ^ (0.01 : ℝ) := by
  have hR0 : 0 ≤ R := le_trans (by positivity) h
  have ha100 : (R ^ (0.01 : ℝ)) ^ 100 = R := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hR0 _) (h.trans ha100.ge)

/-- The sum of the 4 bounds for the same-colour comparisons outside the relation. -/
theorem outside_total_le {R Y c₂ C₁ C a b c d : ℝ} (hR : 1 ≤ R) (hY : 0 ≤ Y) (hC₁ : 0 ≤ C₁)
    (hC : 0 ≤ C) (ha : a ≤ c₂ * (Y * R ^ (0.21 : ℝ)))
    (hb : b ≤ (1 + C₁ * (6 * C) * (R ^ (0.21 : ℝ) + 1)) * Y)
    (hc : c ≤ Y * Real.exp (-R ^ 3)) (hd : d ≤ R ^ (-100 : ℝ) * Y) :
    a + b + c + d ≤ (c₂ + 12 * C₁ * C + 3) * (Y * R ^ (0.21 : ℝ)) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = R ^ (0.21 : ℝ) := ⟨_, rfl⟩
  rw [← hρ] at ha hb ⊢
  have hρ1 : 1 ≤ ρ := by
    rw [hρ]
    exact Real.one_le_rpow hR (by norm_num)
  have hR0 : 0 < R := by linarith
  have he : Real.exp (-R ^ 3) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ R ^ 3 := by positivity
    linarith)
  have hp : R ^ (-100 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
  have hYρ : Y ≤ Y * ρ := le_mul_of_one_le_right hY hρ1
  have hCC : 0 ≤ C₁ * C := mul_nonneg hC₁ hC
  have hb' : b ≤ (1 + 12 * (C₁ * C)) * (Y * ρ) := by
    have h1 : (1 + C₁ * (6 * C) * (ρ + 1)) * Y = Y + 6 * (C₁ * C) * (Y * ρ + Y) := by ring
    have h2 : 6 * (C₁ * C) * (Y * ρ + Y) ≤ 6 * (C₁ * C) * (Y * ρ + Y * ρ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : (1 + 12 * (C₁ * C)) * (Y * ρ) = Y * ρ + 6 * (C₁ * C) * (Y * ρ + Y * ρ) := by ring
    linarith
  have hc' : c ≤ Y * ρ := hc.trans ((mul_le_of_le_one_right hY he).trans hYρ)
  have hd' : d ≤ Y * ρ := hd.trans ((mul_le_of_le_one_left hY hp).trans hYρ)
  have hfin : (c₂ + 12 * C₁ * C + 3) * (Y * ρ)
      = c₂ * (Y * ρ) + (1 + 12 * (C₁ * C)) * (Y * ρ) + Y * ρ + Y * ρ := by ring
  rw [hfin]
  linarith

variable {E K ι : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
  [DecidableEq K] [Fintype ι] [DecidableEq ι] {γ : Type*} [DecidableEq γ]

variable (K) in
/-- The condition (22.3) on a ratio `u`, for the parameter `R` and a list `T`: `h(u) ≤ R²`,
and the orders of `u` at the primes above the `p ≤ R^J` are those of a member of `T`, where
`J = (d + 2)^10 ⌈log R⌉`. -/
def Listed (R : ℝ) (T : Finset K) (u : K) : Prop :=
  rotHeight K u ≤ R ^ 2 ∧
    ∃ w ∈ T, SameOrdersUpTo K (R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊)) u w

open Classical in
/-- **The same-colour comparisons outside the relation are all counted.** "Among the
retained passing segments outside `𝓔`, all same-color comparisons were counted in the
preceding estimates, in §22.2 or in the exceptions to (22.3)."

In the setting of `sum_card_excComparisons_le_rpow`, let `S ⊆ pass` be a set of nonzero
segments of `P` with a colouring that refines length (in an embedding `emb` of `K` into the
complex numbers), and let at most `c₂ ω n³ R^0.21` ordered pairs of segments of `S` of one
colour have a ratio that fails (22.3). Assume the bound of Guth and Katz for `emb P` with
the constant `C`, and that every rotation of height above `R^0.2` that satisfies (22.3) and
occurs in a motion with at least `n e^{−R⁴}` point matches is in `𝒰`. Then the ordered pairs
of segments of `S` outside the relation (22.12) that have one colour number at most
`(c₂ + 12 C₁ C + 3) ω n³ R^0.21`. -/
theorem card_monoPairs_outside_le (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) {R H : ℝ}
    (Lg : Set ι) (hR1 : 1 ≤ R) (hdK : 224 * (finrank ℚ K : ℝ) ≤ R ^ (0.02 : ℝ))
    (hr : (Fintype.card ι : ℝ) ≤ R ^ (0.01 : ℝ))
    (hH1 : Real.exp (R ^ 5) ≤ H) (hH2 : H ≤ Real.exp (2 * R ^ 5))
    (hshort : ∀ i, i ∉ Lg → (M i : ℝ) ≤ Real.exp (R ^ 8))
    (hlong : ∀ i, i ∈ Lg → Real.exp (R ^ 8) ≤ M i) {i₀ : ι} (hi₀ : i₀ ∈ Lg)
    (hα : α (Pi.single i₀ 1) ≠ 0) (P : Finset K)
    (hκ : (#(P - P) : ℝ) ≤ Real.exp (R ^ (0.005 : ℝ)) * #P)
    (hB : ∀ x : ι → ℤ, (∀ i, |x i| ≤ M i) → α (intVec E x) ∈ (P - P) + (P - P))
    (hBn : ∏ i, (2 * (M i : ℝ) + 1) ≤ Real.exp (R ^ (0.01 : ℝ)) * #P)
    (τ : E ≃+* E) (T : Finset K) (hT : (#T : ℝ) ≤ Real.exp (R ^ (0.1 : ℝ))) (𝒰 : Finset E)
    (h𝒰 : ∀ u ∈ 𝒰, u * τ u = 1 ∧ R ^ (0.2 : ℝ) ≤ rotHeight K (algebraMap E K u) ∧
      rotHeight K (algebraMap E K u) ≤ R ^ 2 ∧ ∃ w ∈ T,
        SameOrdersUpTo K (R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊)) (algebraMap E K u) w)
    (A : Finset K) (hA : 2 * (#A : ℝ) ≤ Real.exp (R ^ (0.01 : ℝ)))
    (sOf : K → K) (xOf : K → ι → ℤ)
    (hrep : ∀ p ∈ P, sOf p ∈ A ∧ (∀ i, |xOf p i| ≤ 2 * M i) ∧
      p = sOf p + α (intVec E (xOf p)))
    (hn : Real.exp (R ^ 100) ≤ 2 * #P)
    {ω C₁ C₀ : ℝ} (hω : 0 ≤ ω) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀)
    (hRC : (100 * (C₀ + 101)) ^ 100 ≤ R)
    (pass : Finset (K × K))
    (hpass : PassBound P pass ω C₁ (R ^ C₀) 0.95 (Real.exp (-R ^ (0.32 : ℝ)))
      (Real.exp (-R ^ 30)))
    (emb : K →+* ℂ) {C : ℝ} (hC : 0 ≤ C) (hGK : RichMotionTail (P.image emb) C)
    (hsmall : 7 * (finrank ℚ K : ℝ) ^ 2 * (R ^ (0.2 : ℝ) + 1) + C₀ * Real.log R ≤
      0.9 * R ^ (0.21 : ℝ))
    (hsig : ∀ ρ t : K, ‖emb ρ‖ = 1 → R ^ (0.2 : ℝ) < rotHeight K ρ → Listed K R T ρ →
      (#P : ℝ) * Real.exp (-R ^ 4) ≤ #(matchSet P ρ t) → ∃ u ∈ 𝒰, algebraMap E K u = ρ)
    (S : Finset (K × K)) (hSpass : S ⊆ pass) (hSP : S ⊆ P ×ˢ P)
    (hSne : ∀ s ∈ S, s.1 ≠ s.2) (col : K × K → γ)
    (hlen : ∀ s ∈ S, ∀ s' ∈ S, col s = col s' →
      ‖emb (s.1 - s.2)‖ = ‖emb (s'.1 - s'.2)‖)
    {c₂ : ℝ}
    (hexc : (#((S ×ˢ S).filter (fun c => col c.1 = col c.2 ∧
        ¬ Listed K R T ((c.2.1 - c.2.2) / (c.1.1 - c.1.2)))) : ℝ) ≤
      c₂ * (ω * (#P : ℝ) ^ 3 * R ^ (0.21 : ℝ))) :
    (#(monoPairs (S \ rel P (ptLabel α M H Lg sOf xOf)
        (relLabels α M H Lg (P - P) 𝒰 ((A - A) ×ˢ (A - A))
          (P.image (ptLabel α M H Lg sOf xOf)))) col) : ℝ) ≤
      (c₂ + 12 * C₁ * C + 3) * (ω * (#P : ℝ) ^ 3 * R ^ (0.21 : ℝ)) := by
  have hR0 : 0 < R := by linarith
  have hd1 : (1 : ℝ) ≤ finrank ℚ K := by
    exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have hR002 : R ^ (0.02 : ℝ) ≤ R := by
    calc R ^ (0.02 : ℝ) ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
      _ = R := Real.rpow_one R
  have hR224 : (224 : ℝ) ≤ R := by linarith
  have hn0 : (0 : ℝ) < #P := by
    have := Real.exp_pos (R ^ 100)
    linarith
  -- abbreviations
  obtain ⟨𝓔, h𝓔⟩ : ∃ 𝓔 : Finset (K × K), 𝓔 = rel P (ptLabel α M H Lg sOf xOf)
      (relLabels α M H Lg (P - P) 𝒰 ((A - A) ×ˢ (A - A))
        (P.image (ptLabel α M H Lg sOf xOf))) := ⟨_, rfl⟩
  rw [← h𝓔]
  obtain ⟨WA, hWA⟩ : ∃ WA : Finset ((K × K) × (K × K)), WA = (S ×ˢ S).filter (fun c =>
      col c.1 = col c.2 ∧ ¬ Listed K R T ((c.2.1 - c.2.2) / (c.1.1 - c.1.2))) := ⟨_, rfl⟩
  rw [← hWA] at hexc
  obtain ⟨Us₁, hUs₁⟩ : ∃ Us₁ : Finset K, Us₁ =
      (height_finite K (R ^ (0.2 : ℝ))).toFinset.filter (fun u => ‖emb u‖ = 1) := ⟨_, rfl⟩
  obtain ⟨Us₂, hUs₂⟩ : ∃ Us₂ : Finset K, Us₂ = (height_finite K (R ^ 2)).toFinset :=
    ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : K → Finset ((K × K) × (K × K)),
      F₁ = fun u => (ratioPairs P u).filter (fun c => c.1 ∈ pass) := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F₂ : K → Finset ((K × K) × (K × K)),
      F₂ = fun u => smallComparisons P pass u (#P * Real.exp (-R ^ 4)) := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F₃ : E → Finset ((K × K) × (K × K)),
      F₃ = fun u => (ratioPairs P (algebraMap E K u)).filter (fun cmp => cmp.1 ∈ pass ∧
        ExcComparison α M H Lg (P - P) 𝒰 (liftOf α M (P - P) 𝒰) sOf xOf u cmp) := ⟨_, rfl⟩
  -- every comparison in question is of one of the 4 kinds
  have hcover : monoPairs (S \ 𝓔) col ⊆
      WA ∪ Us₁.biUnion F₁ ∪ Us₂.biUnion F₂ ∪ 𝒰.biUnion F₃ := by
    rintro ⟨⟨p, q⟩, ⟨p', q'⟩⟩ hc
    unfold monoPairs at hc
    obtain ⟨hmem, hcol⟩ := mem_filter.1 hc
    obtain ⟨h1, h2⟩ := mem_product.1 hmem
    obtain ⟨hS1, hout⟩ := mem_sdiff.1 h1
    obtain ⟨hS2, -⟩ := mem_sdiff.1 h2
    simp only at hcol hS1 hS2 hout
    obtain ⟨hp, hq⟩ := mem_product.1 (hSP hS1)
    obtain ⟨hp', hq'⟩ := mem_product.1 (hSP hS2)
    simp only at hp hq hp' hq'
    have hne : p ≠ q := hSne _ hS1
    have hpq0 : p - q ≠ 0 := sub_ne_zero.2 hne
    obtain ⟨ρ, hρ⟩ : ∃ ρ : K, ρ = (p' - q') / (p - q) := ⟨_, rfl⟩
    have hrel : p' - q' = ρ * (p - q) := by
      rw [hρ, div_mul_cancel₀ _ hpq0]
    have hnorm : ‖emb ρ‖ = 1 := by
      have h := hlen _ hS1 _ hS2 hcol
      simp only at h
      have h0 : ‖emb (p - q)‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero emb).2 hpq0)
      rw [hρ, map_div₀, norm_div, ← h, div_self h0]
    have hratio : ((p, q), (p', q')) ∈ ratioPairs P ρ := by
      unfold ratioPairs
      exact mem_filter.2 ⟨mem_product.2 ⟨mem_product.2 ⟨hp, hq⟩, mem_product.2 ⟨hp', hq'⟩⟩,
        hrel⟩
    by_cases hL : Listed K R T ρ
    · by_cases hh : rotHeight K ρ ≤ R ^ (0.2 : ℝ)
      · -- small height
        refine mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))
        refine mem_biUnion.2 ⟨ρ, ?_, ?_⟩
        · rw [hUs₁]
          exact mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hh, hnorm⟩
        · rw [hF₁]
          exact mem_filter.2 ⟨hratio, hSpass hS1⟩
      · by_cases hk : (#(matchSet P ρ (p' - ρ * p)) : ℝ) < #P * Real.exp (-R ^ 4)
        · -- few point matches
          refine mem_union_left _ (mem_union_right _ ?_)
          refine mem_biUnion.2 ⟨ρ, ?_, ?_⟩
          · rw [hUs₂]
            exact (Set.Finite.mem_toFinset _).2 hL.1
          · rw [hF₂]
            unfold smallComparisons
            exact mem_filter.2 ⟨hratio, hSpass hS1, hk⟩
        · -- a middle rotation
          obtain ⟨u, hu, hρu⟩ := hsig ρ (p' - ρ * p) hnorm (not_le.1 hh) hL (not_lt.1 hk)
          refine mem_union_right _ (mem_biUnion.2 ⟨u, hu, ?_⟩)
          rw [hF₃]
          rw [← hρu] at hrel hratio
          rw [h𝓔] at hout
          exact mem_filter.2 ⟨hratio, hSpass hS1,
            excComparison_of_not_mem_rel hrep hu hp hq hp' hq' hne hrel hout⟩
    · -- an exception to (22.3)
      refine mem_union_left _ (mem_union_left _ (mem_union_left _ ?_))
      rw [hWA]
      refine mem_filter.2 ⟨mem_product.2 ⟨hS1, hS2⟩, hcol, ?_⟩
      rw [← hρ]
      exact hL
  have hcard : (#(monoPairs (S \ 𝓔) col) : ℝ) ≤
      #WA + ∑ u ∈ Us₁, (#(F₁ u) : ℝ) + ∑ u ∈ Us₂, (#(F₂ u) : ℝ) + ∑ u ∈ 𝒰, (#(F₃ u) : ℝ) := by
    have h1 := card_le_card hcover
    have h2 := card_union_le (WA ∪ Us₁.biUnion F₁ ∪ Us₂.biUnion F₂) (𝒰.biUnion F₃)
    have h3 := card_union_le (WA ∪ Us₁.biUnion F₁) (Us₂.biUnion F₂)
    have h4 := card_union_le WA (Us₁.biUnion F₁)
    have h5 : #(Us₁.biUnion F₁) ≤ ∑ u ∈ Us₁, #(F₁ u) := card_biUnion_le
    have h6 : #(Us₂.biUnion F₂) ≤ ∑ u ∈ Us₂, #(F₂ u) := card_biUnion_le
    have h7 : #(𝒰.biUnion F₃) ≤ ∑ u ∈ 𝒰, #(F₃ u) := card_biUnion_le
    have h8 : #(monoPairs (S \ 𝓔) col) ≤
        #WA + ∑ u ∈ Us₁, #(F₁ u) + ∑ u ∈ Us₂, #(F₂ u) + ∑ u ∈ 𝒰, #(F₃ u) := by omega
    exact_mod_cast h8
  -- the rotations of small height
  have hn2 : 2 * Real.exp (R ^ (0.21 : ℝ)) ≤ #P := by
    have h021 : R ^ (0.21 : ℝ) ≤ R := by
      calc R ^ (0.21 : ℝ) ≤ R ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
        _ = R := Real.rpow_one R
    have h100 : R ^ 2 ≤ R ^ 100 := pow_le_pow_right₀ hR1 (by norm_num)
    have hle : R ^ (0.21 : ℝ) + 2 ≤ R ^ 100 := by nlinarith
    have h4 : (4 : ℝ) ≤ Real.exp 2 := four_le_exp_two
    have h5 : 4 * Real.exp (R ^ (0.21 : ℝ)) ≤ 2 * #P :=
      calc 4 * Real.exp (R ^ (0.21 : ℝ)) ≤ Real.exp 2 * Real.exp (R ^ (0.21 : ℝ)) :=
            mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
        _ = Real.exp (2 + R ^ (0.21 : ℝ)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (R ^ 100) := Real.exp_le_exp.2 (by linarith)
        _ ≤ 2 * #P := hn
    linarith
  have b1 : ∑ u ∈ Us₁, (#(F₁ u) : ℝ) ≤
      (1 + C₁ * (6 * C) * (R ^ (0.21 : ℝ) + 1)) * (ω * (#P : ℝ) ^ 3) := by
    rw [hF₁]
    exact small_height_cost_of_tail emb hR1 hC₁ hω hC hsmall hpass
      (fun u hu => by
        rw [hUs₁] at hu
        exact (Set.Finite.mem_toFinset _).1 (mem_filter.1 hu).1)
      (fun u hu => by
        rw [hUs₁] at hu
        exact (mem_filter.1 hu).2) hn2 hGK
  -- the motions with few point matches
  have hC₀R : C₀ ≤ R := by
    have h1 : (1 : ℝ) ≤ 100 * (C₀ + 101) := by linarith
    have h2 : 100 * (C₀ + 101) ≤ (100 * (C₀ + 101)) ^ 100 := le_self_pow₀ h1 (by norm_num)
    linarith
  have b2 : ∑ u ∈ Us₂, (#(F₂ u) : ℝ) ≤ ω * (#P : ℝ) ^ 3 * Real.exp (-R ^ 3) := by
    rw [hF₂]
    refine omission_small_matches (max_le (by linarith) hC₀R) hC₀ hω ?_ hpass
      (fun u hu => by
        rw [hUs₂] at hu
        exact (Set.Finite.mem_toFinset _).1 hu)
    calc (finrank ℚ K : ℝ) ≤ 224 * (finrank ℚ K : ℝ) := by linarith
      _ ≤ R ^ (0.02 : ℝ) := hdK
      _ ≤ R ^ (0.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
  -- the middle rotations
  have b3 : ∑ u ∈ 𝒰, (#(F₃ u) : ℝ) ≤ R ^ (-100 : ℝ) * (ω * (#P : ℝ) ^ 3) := by
    rw [hF₃]
    exact sum_card_excComparisons_le_rpow α M Lg hR1 hdK hr hH1 hH2 hshort hlong hi₀ hα P hκ
      hB hBn τ T hT 𝒰 h𝒰 A hA sOf xOf hrep hn hω hC₀ hRC pass hpass
  have hY : 0 ≤ ω * (#P : ℝ) ^ 3 := by positivity
  have hfin := outside_total_le hR1 hY hC₁ hC hexc b1 b2 b3
  linarith

end Classification

/-! ### From the retained pairs to the relation -/

section RelationCount

variable {α Λ : Type*} [DecidableEq Λ] [DecidableEq α] {γ : Type*} [DecidableEq γ]

/-- "If there are `M` such segments, Cauchy–Schwarz on colors gives
`M² ≪ D(P) R^0.04 ω n³ R^0.21`, `M / (ω n²) ≪ R^−0.075`": if the segments of `S` have at most
`D R^0.04` colours, `D ≤ C* n / √L`, at most `c₂ ω n³ R^0.21` ordered pairs of segments of
`S` outside the relation have one colour, and `ω √L ≥ R^0.4`, then at most
`√(c₂ C* R^−0.15) ω n²` segments of `S` are outside the relation. -/
theorem card_sdiff_rel_le
    {P : Finset α} {lab : α → Λ} {E : Finset (Λ × Λ)} {S : Finset (α × α)}
    {col : α × α → γ} {ω D L R Cs c₂ : ℝ}
    (hP : 0 < #P) (hω : 0 < ω) (hL : 0 < L) (hR : 0 < R) (hCs : 0 ≤ Cs) (hc₂ : 0 ≤ c₂)
    (hcol : (#(S.image col) : ℝ) ≤ D * R ^ (0.04 : ℝ))
    (hD : D ≤ Cs * #P / Real.sqrt L)
    (hQ : (#(monoPairs (S \ rel P lab E) col) : ℝ)
      ≤ c₂ * (ω * (#P : ℝ) ^ 3 * R ^ (0.21 : ℝ)))
    (hωL : R ^ (0.4 : ℝ) ≤ ω * Real.sqrt L) :
    (#(S \ rel P lab E) : ℝ) ≤ Real.sqrt (c₂ * Cs * R ^ (-0.15 : ℝ)) * (ω * (#P : ℝ) ^ 2) := by
  have hCS : ((#(S \ rel P lab E) : ℝ)) ^ 2
      ≤ (#((S \ rel P lab E).image col) : ℝ) * #(monoPairs (S \ rel P lab E) col) := by
    exact_mod_cast sq_card_le_card_image_mul (S \ rel P lab E) col
  have hK : (#((S \ rel P lab E).image col) : ℝ) ≤ D * R ^ (0.04 : ℝ) :=
    le_trans (by exact_mod_cast card_le_card (image_subset_image sdiff_subset)) hcol
  exact outside_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast hP : (0 : ℝ) < #P) hL hR hω hCs hc₂ hCS hK hD hQ hωL

/-- **From retained pairs to the relation.** Under the hypotheses of `pairs_to_points`, the
relation itself has at least `(θ − η − N Δ B ε₂^s − 2 Δ B ε₁) n² / C₁` pairs:

  `(θ − η − N Δ B ε₂ ^ s − 2 Δ B ε₁) n² ≤ C₁ · |rel|`.

(`pairs_to_points` then takes a point `q` that is the second member of at least `|rel| / n`
pairs.) -/
theorem pairs_to_relation
    {P : Finset α} {lab : α → Λ} {E : Finset (Λ × Λ)} {pass S : Finset (α × α)}
    {ω θ η C₁ B s ε₁ ε₂ Δ N : ℝ}
    (hP : 0 < #P) (hω : 0 < ω) (hC₁ : 0 ≤ C₁) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hΔ : 0 ≤ Δ)
    (hN : (#(P.image lab) : ℝ) ≤ N)
    (hΔ₁ : ∀ l, (#(E.filter (fun e => e.1 = l)) : ℝ) ≤ Δ)
    (hΔ₂ : ∀ m, (#(E.filter (fun e => e.2 = m)) : ℝ) ≤ Δ)
    (h₁ : ∀ e ∈ E, ε₁ ≤ dens P lab e.1 → ε₁ ≤ dens P lab e.2 →
      (#(pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)) : ℝ) ≤
        C₁ * (dens P lab e.1 * dens P lab e.2) * (ω * (#P : ℝ) ^ 2))
    (h₂ : ∀ e ∈ E, ε₂ ≤ dens P lab e.1 → ε₂ ≤ dens P lab e.2 →
      (#(pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)) : ℝ) ≤
        B * (dens P lab e.1 * dens P lab e.2) * (ω * (#P : ℝ) ^ 2))
    (h₃ : ∀ e ∈ E,
      (#(pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)) : ℝ) ≤
        B * (dens P lab e.1 * dens P lab e.2) ^ s * (ω * (#P : ℝ) ^ 2))
    (hS : S ⊆ pass)
    (hθ : θ * (ω * (#P : ℝ) ^ 2) ≤ #S)
    (hη : (#(S \ rel P lab E) : ℝ) ≤ η * (ω * (#P : ℝ) ^ 2)) :
    (θ - η - N * Δ * B * ε₂ ^ s - 2 * Δ * B * ε₁) * (#P : ℝ) ^ 2 ≤ C₁ * #(rel P lab E) := by
  have h3 := card_pass_inter_rel_le hP hω.le hC₁ hB hs hε₁ hε₂ hΔ hN hΔ₁ hΔ₂ h₁ h₂ h₃
  have hsplit : (#S : ℝ) = #(S \ rel P lab E) + #(S ∩ rel P lab E) := by
    exact_mod_cast (card_sdiff_add_card_inter S (rel P lab E)).symm
  have hin : (#(S ∩ rel P lab E) : ℝ) ≤ #(pass ∩ rel P lab E) := by
    exact_mod_cast card_le_card (inter_subset_inter hS (Subset.refl _))
  have h : ω * ((θ - η - N * Δ * B * ε₂ ^ s - 2 * Δ * B * ε₁) * (#P : ℝ) ^ 2)
      ≤ ω * (C₁ * #(rel P lab E)) := by nlinarith
  exact le_of_mul_le_mul_left h hω

/-- **The relation is large, with the parameters of the manuscript.** Under the hypotheses of
`pairs_to_points_explicit`,

  `(θ − √(c₂ C* R^−0.15) − e^{−R} − 2 e^{−R^0.01}) n² ≤ C₁ · |rel|`. -/
theorem pairs_to_relation_explicit
    {P : Finset α} {lab : α → Λ} {E : Finset (Λ × Λ)} {pass S : Finset (α × α)}
    {col : α × α → γ}
    {ω θ C₁ c C₀ D L R Cs c₂ : ℝ}
    (hP : 0 < #P) (hω : 0 < ω) (hC₁ : 0 ≤ C₁) (hc : 0 ≤ c) (hC₀ : 0 ≤ C₀)
    (hL : 0 < L) (hCs : 0 ≤ Cs) (hc₂ : 0 ≤ c₂)
    (hR₁ : 2 * (c + C₀ + 2) ≤ R) (hR₂ : c + 100 * C₀ + 1 ≤ R ^ (0.01 : ℝ))
    (hN : (#(P.image lab) : ℝ) ≤ Real.exp (R ^ 11))
    (hΔ₁ : ∀ l, (#(E.filter (fun e => e.1 = l)) : ℝ) ≤ Real.exp (c * R ^ (0.01 : ℝ)))
    (hΔ₂ : ∀ m, (#(E.filter (fun e => e.2 = m)) : ℝ) ≤ Real.exp (c * R ^ (0.01 : ℝ)))
    (h₁ : ∀ e ∈ E, Real.exp (-R ^ (0.32 : ℝ)) ≤ dens P lab e.1 →
      Real.exp (-R ^ (0.32 : ℝ)) ≤ dens P lab e.2 →
      (#(pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)) : ℝ) ≤
        C₁ * (dens P lab e.1 * dens P lab e.2) * (ω * (#P : ℝ) ^ 2))
    (h₂ : ∀ e ∈ E, Real.exp (-R ^ 30) ≤ dens P lab e.1 →
      Real.exp (-R ^ 30) ≤ dens P lab e.2 →
      (#(pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)) : ℝ) ≤
        R ^ C₀ * (dens P lab e.1 * dens P lab e.2) * (ω * (#P : ℝ) ^ 2))
    (h₃ : ∀ e ∈ E,
      (#(pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)) : ℝ) ≤
        R ^ C₀ * (dens P lab e.1 * dens P lab e.2) ^ (0.95 : ℝ) * (ω * (#P : ℝ) ^ 2))
    (hS : S ⊆ pass)
    (hθ : θ * (ω * (#P : ℝ) ^ 2) ≤ #S)
    (hcol : (#(S.image col) : ℝ) ≤ D * R ^ (0.04 : ℝ))
    (hD : D ≤ Cs * #P / Real.sqrt L)
    (hQ : (#(monoPairs (S \ rel P lab E) col) : ℝ)
      ≤ c₂ * (ω * (#P : ℝ) ^ 3 * R ^ (0.21 : ℝ)))
    (hωL : R ^ (0.4 : ℝ) ≤ ω * Real.sqrt L) :
    (θ - Real.sqrt (c₂ * Cs * R ^ (-0.15 : ℝ)) - Real.exp (-R)
        - 2 * Real.exp (-R ^ (0.01 : ℝ))) * (#P : ℝ) ^ 2 ≤ C₁ * #(rel P lab E) := by
  have hR0 : 0 < R := by linarith
  have hη := card_sdiff_rel_le hP hω hL hR0 hCs hc₂ hcol hD hQ hωL
  have h := pairs_to_relation hP hω hC₁ (Real.rpow_nonneg hR0.le C₀)
    (by norm_num : (0 : ℝ) ≤ 0.95) (Real.exp_nonneg _) (Real.exp_nonneg _) (Real.exp_nonneg _)
    hN hΔ₁ hΔ₂ h₁ h₂ h₃ hS hθ hη
  refine le_trans ?_ h
  have e1 := error_small_classes hc hC₀ hR₁
  have e2 := error_medium_classes hc hC₀ hR0 hR₂
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith

end RelationCount

/-! ### The relation (22.12) is large, and `dim_E W₀ = 1` -/

section Large

/-- At most `e^{4 R^0.01}` pairs of offsets: `|A − A|² ≤ |A|⁴` and `2 |A| ≤ e^{R^0.01}`. -/
theorem card_offsets_le_exp {K : Type*} [Field K] [DecidableEq K] {R : ℝ} (A : Finset K)
    (hA : 2 * (#A : ℝ) ≤ Real.exp (R ^ (0.01 : ℝ))) :
    (#((A - A) ×ˢ (A - A)) : ℝ) ≤ Real.exp (4 * R ^ (0.01 : ℝ)) := by
  have hA' : (#A : ℝ) ≤ Real.exp (R ^ (0.01 : ℝ)) := by
    have h0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
    linarith
  have h1 : (#(A - A) : ℝ) ≤ (#A : ℝ) * #A := by
    exact_mod_cast (Finset.card_sub_le : #(A - A) ≤ #A * #A)
  have h2 : (0 : ℝ) ≤ #(A - A) := Nat.cast_nonneg _
  calc (#((A - A) ×ˢ (A - A)) : ℝ) = (#(A - A) : ℝ) * #(A - A) := by
        rw [card_product]
        push_cast
        rfl
    _ ≤ ((#A : ℝ) * #A) * ((#A : ℝ) * #A) := mul_le_mul h1 h1 h2 (by positivity)
    _ = (#A : ℝ) ^ 4 := by ring
    _ ≤ Real.exp (R ^ (0.01 : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hA' 4
    _ = Real.exp (4 * R ^ (0.01 : ℝ)) := by
        rw [← Real.exp_natCast_mul]
        norm_num

variable {E K ι : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
  [DecidableEq K] [Fintype ι] [DecidableEq ι] {γ : Type*} [DecidableEq γ]

open Classical in
/-- **The relation (22.12) is large, and `dim_E W₀ = 1`.** "Thus `𝓔` contains `≫ ω n²`
passing pairs, and `dim_E W₀ = 1`. … Thus `|𝓔| ≫ n²`."

In the setting of `card_monoPairs_outside_le`, let the retained segments `S` number at least
`θ ω n²` and have at most `D R^0.04` colours, where `D ≤ C* n / √L`, and let
`ω √L ≥ R^0.4`. Put `c = c₂ + 12 C₁ C + 3`. Then

* at least `(θ − √(c C* R^−0.15)) ω n²` retained segments are in the relation (22.12);
* `(θ − √(c C* R^−0.15) − e^{−R} − 2 e^{−R^0.01}) n² ≤ C₁ |𝓔|`;
* if `√(c C* R^−0.15) < θ`, then `dim_E W₀ = 1`. -/
theorem rel_relLabels_large (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) {R H : ℝ}
    (Lg : Set ι) (hR1 : 1 ≤ R) (hdK : 224 * (finrank ℚ K : ℝ) ≤ R ^ (0.02 : ℝ))
    (hr : (Fintype.card ι : ℝ) ≤ R ^ (0.01 : ℝ))
    (hH1 : Real.exp (R ^ 5) ≤ H) (hH2 : H ≤ Real.exp (2 * R ^ 5))
    (hshort : ∀ i, i ∉ Lg → (M i : ℝ) ≤ Real.exp (R ^ 8))
    (hlong : ∀ i, i ∈ Lg → Real.exp (R ^ 8) ≤ M i) {i₀ : ι} (hi₀ : i₀ ∈ Lg)
    (hα : α (Pi.single i₀ 1) ≠ 0) (P : Finset K)
    (hκ : (#(P - P) : ℝ) ≤ Real.exp (R ^ (0.005 : ℝ)) * #P)
    (hB : ∀ x : ι → ℤ, (∀ i, |x i| ≤ M i) → α (intVec E x) ∈ (P - P) + (P - P))
    (hBn : ∏ i, (2 * (M i : ℝ) + 1) ≤ Real.exp (R ^ (0.01 : ℝ)) * #P)
    (τ : E ≃+* E) (T : Finset K) (hT : (#T : ℝ) ≤ Real.exp (R ^ (0.1 : ℝ))) (𝒰 : Finset E)
    (h𝒰 : ∀ u ∈ 𝒰, u * τ u = 1 ∧ R ^ (0.2 : ℝ) ≤ rotHeight K (algebraMap E K u) ∧
      rotHeight K (algebraMap E K u) ≤ R ^ 2 ∧ ∃ w ∈ T,
        SameOrdersUpTo K (R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊)) (algebraMap E K u) w)
    (A : Finset K) (hA : 2 * (#A : ℝ) ≤ Real.exp (R ^ (0.01 : ℝ)))
    (sOf : K → K) (xOf : K → ι → ℤ)
    (hrep : ∀ p ∈ P, sOf p ∈ A ∧ (∀ i, |xOf p i| ≤ 2 * M i) ∧
      p = sOf p + α (intVec E (xOf p)))
    (hn : Real.exp (R ^ 100) ≤ 2 * #P)
    {ω C₁ C₀ : ℝ} (hω : 0 < ω) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀)
    (hRC : (100 * (C₀ + 101)) ^ 100 ≤ R)
    (pass : Finset (K × K))
    (hpass : PassBound P pass ω C₁ (R ^ C₀) 0.95 (Real.exp (-R ^ (0.32 : ℝ)))
      (Real.exp (-R ^ 30)))
    (emb : K →+* ℂ) {C : ℝ} (hC : 0 ≤ C) (hGK : RichMotionTail (P.image emb) C)
    (hsmall : 7 * (finrank ℚ K : ℝ) ^ 2 * (R ^ (0.2 : ℝ) + 1) + C₀ * Real.log R ≤
      0.9 * R ^ (0.21 : ℝ))
    (hsig : ∀ ρ t : K, ‖emb ρ‖ = 1 → R ^ (0.2 : ℝ) < rotHeight K ρ → Listed K R T ρ →
      (#P : ℝ) * Real.exp (-R ^ 4) ≤ #(matchSet P ρ t) → ∃ u ∈ 𝒰, algebraMap E K u = ρ)
    (S : Finset (K × K)) (hSpass : S ⊆ pass) (hSP : S ⊆ P ×ˢ P)
    (hSne : ∀ s ∈ S, s.1 ≠ s.2) (col : K × K → γ)
    (hlen : ∀ s ∈ S, ∀ s' ∈ S, col s = col s' →
      ‖emb (s.1 - s.2)‖ = ‖emb (s'.1 - s'.2)‖)
    {c₂ : ℝ}
    (hexc : (#((S ×ˢ S).filter (fun c => col c.1 = col c.2 ∧
        ¬ Listed K R T ((c.2.1 - c.2.2) / (c.1.1 - c.1.2)))) : ℝ) ≤
      c₂ * (ω * (#P : ℝ) ^ 3 * R ^ (0.21 : ℝ)))
    {θ D L Cs : ℝ} (hL : 0 < L) (hCs : 0 ≤ Cs)
    (hθ : θ * (ω * (#P : ℝ) ^ 2) ≤ #S)
    (hcol : (#(S.image col) : ℝ) ≤ D * R ^ (0.04 : ℝ))
    (hD : D ≤ Cs * #P / Real.sqrt L)
    (hωL : R ^ (0.4 : ℝ) ≤ ω * Real.sqrt L) :
    (θ - Real.sqrt ((c₂ + 12 * C₁ * C + 3) * Cs * R ^ (-0.15 : ℝ))) * (ω * (#P : ℝ) ^ 2) ≤
        #(S ∩ rel P (ptLabel α M H Lg sOf xOf)
          (relLabels α M H Lg (P - P) 𝒰 ((A - A) ×ˢ (A - A))
            (P.image (ptLabel α M H Lg sOf xOf)))) ∧
      (θ - Real.sqrt ((c₂ + 12 * C₁ * C + 3) * Cs * R ^ (-0.15 : ℝ)) - Real.exp (-R)
          - 2 * Real.exp (-R ^ (0.01 : ℝ))) * (#P : ℝ) ^ 2 ≤
        C₁ * #(rel P (ptLabel α M H Lg sOf xOf)
          (relLabels α M H Lg (P - P) 𝒰 ((A - A) ×ˢ (A - A))
            (P.image (ptLabel α M H Lg sOf xOf)))) ∧
      (Real.sqrt ((c₂ + 12 * C₁ * C + 3) * Cs * R ^ (-0.15 : ℝ)) < θ →
        finrank E (longSpan α (fun i => (M i : ℝ)) H Lg) = 1) := by
  have hR0 : 0 < R := by linarith
  have hd1 : (1 : ℝ) ≤ finrank ℚ K := by
    exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have hR002 : R ^ (0.02 : ℝ) ≤ R := by
    calc R ^ (0.02 : ℝ) ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
      _ = R := Real.rpow_one R
  have hR224 : (224 : ℝ) ≤ R := by linarith
  have hn0 : (0 : ℝ) < #P := by
    have := Real.exp_pos (R ^ 100)
    linarith
  have hP : 0 < #P := by exact_mod_cast hn0
  have hQ := card_monoPairs_outside_le α M Lg hR1 hdK hr hH1 hH2 hshort hlong hi₀ hα P hκ hB
    hBn τ T hT 𝒰 h𝒰 A hA sOf xOf hrep hn hω.le hC₁ hC₀ hRC pass hpass emb hC hGK hsmall hsig
    S hSpass hSP hSne col hlen hexc
  -- `c₂ ≥ 0`
  have hc₂ : 0 ≤ c₂ := by
    have hX : 0 < ω * (#P : ℝ) ^ 3 * R ^ (0.21 : ℝ) := by positivity
    have h0 : (0 : ℝ) ≤ c₂ * (ω * (#P : ℝ) ^ 3 * R ^ (0.21 : ℝ)) :=
      le_trans (Nat.cast_nonneg _) hexc
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) hX
    linarith
  have hc₂' : 0 ≤ c₂ + 12 * C₁ * C + 3 := by positivity
  -- the dimension, from a retained segment in the relation
  have hdim : ∀ pq : K × K, pq ∈ rel P (ptLabel α M H Lg sOf xOf)
      (relLabels α M H Lg (P - P) 𝒰 ((A - A) ×ˢ (A - A))
        (P.image (ptLabel α M H Lg sOf xOf))) →
      finrank E (longSpan α (fun i => (M i : ℝ)) H Lg) = 1 := by
    rintro ⟨p, q⟩ hpq
    have h1 := (mem_rel_relLabels.1 hpq).2.2.1
    have h2 : 1 ≤ finrank E (longSpan α (fun i => (M i : ℝ)) H Lg) :=
      Submodule.one_le_finrank_iff.2 (longSpan_ne_bot α _ H hi₀ hα)
    omega
  -- abbreviations
  obtain ⟨lab, hlab⟩ : ∃ lab : K → K × ProjSpace α M H Lg,
      lab = ptLabel α M H Lg sOf xOf := ⟨_, rfl⟩
  rw [← hlab] at hQ hdim ⊢
  have hΔ₁ : ∀ l, (#((relLabels α M H Lg (P - P) 𝒰 ((A - A) ×ˢ (A - A))
      (P.image lab)).filter (fun e => e.1 = l)) : ℝ) ≤ Real.exp (4 * R ^ (0.01 : ℝ)) := by
    intro l
    have h := card_filter_fst_relLabels_le α M H Lg (P - P) 𝒰 ((A - A) ×ˢ (A - A))
      (P.image lab) l
    exact le_trans (by exact_mod_cast h) (card_offsets_le_exp A hA)
  have hΔ₂ : ∀ m, (#((relLabels α M H Lg (P - P) 𝒰 ((A - A) ×ˢ (A - A))
      (P.image lab)).filter (fun e => e.2 = m)) : ℝ) ≤ Real.exp (4 * R ^ (0.01 : ℝ)) := by
    intro m
    have h := card_filter_snd_relLabels_le α M H Lg (P - P) 𝒰 ((A - A) ×ˢ (A - A))
      (P.image lab) m
    exact le_trans (by exact_mod_cast h) (card_offsets_le_exp A hA)
  obtain ⟨Er, hEr⟩ : ∃ Er : Finset ((K × ProjSpace α M H Lg) × (K × ProjSpace α M H Lg)),
      Er = relLabels α M H Lg (P - P) 𝒰 ((A - A) ×ˢ (A - A)) (P.image lab) := ⟨_, rfl⟩
  rw [← hEr] at hQ hdim hΔ₁ hΔ₂ ⊢
  -- the retained segments outside the relation
  have hout := card_sdiff_rel_le hP hω hL hR0 hCs hc₂' hcol hD hQ hωL
  have hsplit : (#S : ℝ) = #(S \ rel P lab Er) + #(S ∩ rel P lab Er) := by
    exact_mod_cast (card_sdiff_add_card_inter S (rel P lab Er)).symm
  have hfirst : (θ - Real.sqrt ((c₂ + 12 * C₁ * C + 3) * Cs * R ^ (-0.15 : ℝ)))
      * (ω * (#P : ℝ) ^ 2) ≤ #(S ∩ rel P lab Er) := by
    rw [sub_mul]
    linarith
  -- the number of labels
  have hN : (#(P.image lab) : ℝ) ≤ Real.exp (R ^ 11) := by
    rw [hlab]
    refine (card_image_ptLabel_le_exp α M H Lg hR1 hr hshort sOf xOf P A hA
      (fun p hp => ⟨(hrep p hp).1, (hrep p hp).2.1⟩)).trans (Real.exp_le_exp.2 ?_)
    have hR9 : 0 ≤ R ^ 9 := by positivity
    have h11 : R ^ 11 = R ^ 2 * R ^ 9 := by ring
    have h2 : (5 : ℝ) ≤ R ^ 2 :=
      calc (5 : ℝ) ≤ 224 ^ 2 := by norm_num
        _ ≤ R ^ 2 := pow_le_pow_left₀ (by norm_num) hR224 2
    rw [h11]
    exact mul_le_mul_of_nonneg_right h2 hR9
  -- the two conditions on `R`
  have hbase : (1 : ℝ) ≤ 100 * (C₀ + 101) := by linarith
  have hRC1 : 100 * (C₀ + 101) ≤ R :=
    (le_self_pow₀ hbase (by norm_num)).trans hRC
  have hR₁ : 2 * (4 + C₀ + 2) ≤ R := by linarith
  have hR₂ : 4 + 100 * C₀ + 1 ≤ R ^ (0.01 : ℝ) := by
    refine le_rpow_of_pow_le (le_trans ?_ hRC)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 100
  refine ⟨hfirst, ?_, ?_⟩
  · exact pairs_to_relation_explicit hP hω hC₁ (by norm_num) hC₀ hL hCs hc₂' hR₁ hR₂ hN
      hΔ₁ hΔ₂ (fun e _ => (hpass.on_classes lab e.1 e.2).1)
      (fun e _ => (hpass.on_classes lab e.1 e.2).2.1)
      (fun e _ => (hpass.on_classes lab e.1 e.2).2.2) hSpass hθ hcol hD hQ hωL
  · intro hθpos
    have hpos : 0 < (θ - Real.sqrt ((c₂ + 12 * C₁ * C + 3) * Cs * R ^ (-0.15 : ℝ)))
        * (ω * (#P : ℝ) ^ 2) := by
      have : 0 < θ - Real.sqrt ((c₂ + 12 * C₁ * C + 3) * Cs * R ^ (-0.15 : ℝ)) := by
        linarith
      positivity
    have hcard : 0 < #(S ∩ rel P lab Er) := by
      have : (0 : ℝ) < #(S ∩ rel P lab Er) := lt_of_lt_of_le hpos hfirst
      exact_mod_cast this
    obtain ⟨pq, hpq⟩ := card_pos.1 hcard
    exact hdim pq (mem_inter.1 hpq).2

end Large

end ArithmeticRigidity.AssertionB
