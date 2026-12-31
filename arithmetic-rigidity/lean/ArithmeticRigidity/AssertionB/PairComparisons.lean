/-
Section 21.3 of Price's manuscript (Hexagon 2612.03581v1) for one ordered pair of offsets: the
comparisons of bad segments of equal length go through few multipliers.

"Exclude on each side such tuples for the lines `ke` and `kC` for all `C ∈ 𝒞` of Section 20.
There are at most `1 + e^{O(m²)}` lines. In particular any remaining bad source expression and
its conjugate have the form `x₁e + a`, `x₁e + b` satisfying the independence conditions of that
section.
   For equal lengths,
                              `M(ŵ, ŵ*) = M(v̂, v̂*).`
The original product relation has integer coefficients of modulus `O((m + 1)² N²)` with `N` from
§19.3, below `e^{h₀}`, so is valid in `F`. With `x₂, …, x_r` fixed, use Lemma 20.1 with `B = 2M₁`
on the parameter `x₁`, skipping fibers excluded completely by failure of independence. The
additional exceptional fraction of the source box is at most
                  `e^{O((m′)⁴)} (1 + h)^{O(1)} B^{−1/2} = o(exp(−L^τ)),`
by (19.5) and `log M₁ ≥ L^{0.9}`. This works for every corresponding target tuple. The
constant-factor alternative has already been excluded for bad targets. Thus in comparisons of
surviving bad segments (20.3) gives
                     `w = λ ev(C) v₀,   M(e, ŵ) = λ M(C, v̂₀),`                    (21.5)
where `v₀` is `v` or its conjugate, with the corresponding projected expression, and `λ ∈ k^×`.
   For each `C` in this finite set, the two linear maps `M(e, ·)` and `M(C, ·)` are injective by
Section 19. The two affine forms in the second equation of (21.5) therefore retain rank at least
two in the long variables for bad segments. At fixed short parameters they can be separately
cleared into integral forms of log sizes `≤ e^{O((m′)⁴)} h` by the bounds of Sections 19–20,
within the hypothesis of §21.1. Apply its exclusions on both sides, separately within each
short-parameter fiber of its own side. [...] For counting the scalars in (21.5) one can also
multiply by the number of choices of short parameters on both sides, `≤ exp(O(rL^τ))`. For each
such choice §21.1 gives `≤ exp(O(L^{2τ}))` scalars."

The main theorem `exists_pair_multipliers` proves this from the two named hypotheses
`SmallSolutions` ((19.2), through Lemma 19.1) and `EliminationEstimate` ((19.1), through
Lemma 20.1 in the model, `exists_moving_factors_model`), with the counts of Section 21.1
(`exists_content_count`, `exists_scalar_count`). For one ordered pair of offsets `s, t` it gives
two sets `E_s`, `E_t` of parameter vectors, each at most the proportion `η` of the box
`|x_j| ≤ 2M_j`, and a set `Λ` of at most `Λ_max` elements of `K`, such that whenever bad
displacements `v = s + ∑ x_j β_j` and `w = t + ∑ y_j β_j` with `x ∉ E_s`, `y ∉ E_t` have equal
lengths, `w = u v` or `w = u v̄` for some `u ∈ Λ`. The hypotheses ask `η` and `Λ_max` to be at
least explicit expressions (the line exclusions, the exceptions of Lemma 20.1 and of Section
21.1; at most `e^{9L^τ}` scalars of Section 21.1 for each `C` and each choice of short parts on
both sides), and collect the numerical conditions of the levels of Section 19.3 in `PairLevel`.
-/
import ArithmeticRigidity.AssertionB.ComparisonModel

open Finset Module NumberField

namespace ArithmeticRigidity.AssertionB

/-- A choice function that falls back on a default (three conjuncts). -/
theorem exists_choice_imp {α β : Type*} {A : α → Prop} {S R P : α → β → Prop}
    (H : ∀ a, A a → ∃ b, S a b ∧ R a b ∧ P a b) (hd : ∀ a, ∃ b, S a b ∧ R a b) :
    ∃ g : α → β, (∀ a, S a (g a) ∧ R a (g a)) ∧ ∀ a, A a → P a (g a) := by
  classical
  refine ⟨fun a => if h : A a then (H a h).choose else (hd a).choose, fun a => ?_,
    fun a ha => ?_⟩
  · by_cases h : A a
    · simp only [h, ↓reduceDIte]
      exact ⟨(H a h).choose_spec.1, (H a h).choose_spec.2.1⟩
    · simp only [h, ↓reduceDIte]; exact (hd a).choose_spec
  · simp only [ha, ↓reduceDIte]; exact (H a ha).choose_spec.2.2

/-- A choice function that falls back on a default (two conjuncts). -/
theorem exists_choice_imp' {α β : Type*} {A : α → Prop} {R P : α → β → Prop}
    (H : ∀ a, A a → ∃ b, R a b ∧ P a b) (hd : ∀ a, ∃ b, R a b) :
    ∃ g : α → β, (∀ a, R a (g a)) ∧ ∀ a, A a → P a (g a) := by
  classical
  refine ⟨fun a => if h : A a then (H a h).choose else (hd a).choose, fun a => ?_,
    fun a ha => ?_⟩
  · by_cases h : A a
    · simp only [h, ↓reduceDIte]; exact (H a h).choose_spec.1
    · simp only [h, ↓reduceDIte]; exact (hd a).choose_spec
  · simp only [ha, ↓reduceDIte]; exact (H a ha).choose_spec.2

/-- **Exceptions along one coordinate.**  If for every point the exceptional values of the
coordinate `j` (depending on the other coordinates) are at most `c` in number, the exceptional
points are at most the proportion `c / (2 W_j + 1)` of the box. -/
theorem card_filter_coord_le {ι : Type*} [Fintype ι] [DecidableEq ι] (W : ι → ℕ) (j : ι)
    (F : (ι → ℤ) → Finset ℤ) {c : ℝ} (hc : 0 ≤ c) (hF : ∀ x, (#(F x) : ℝ) ≤ c) :
    (#((intBox W).filter fun x => x j ∈ F (Function.update x j 0)) : ℝ) * (2 * W j + 1) ≤
      c * #(intBox W) := by
  set X := (intBox W).filter fun x => x j ∈ F (Function.update x j 0) with hX
  have hN : ∀ x ∈ X, #{y ∈ X | ∀ i ≠ j, y i = x i} ≤ ⌊c⌋₊ := by
    intro x _
    have hsub : ({y ∈ X | ∀ i ≠ j, y i = x i} : Finset (ι → ℤ)).image (fun y => y j) ⊆
        F (Function.update x j 0) := by
      intro t ht
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ht
      rw [Finset.mem_filter] at hy
      have hupd : Function.update y j 0 = Function.update x j 0 := by
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · rw [Function.update_of_ne hi, Function.update_of_ne hi, hy.2 i hi]
      have := (Finset.mem_filter.1 hy.1).2
      rwa [hupd] at this
    have hinj : Set.InjOn (fun y : ι → ℤ => y j)
        (({y ∈ X | ∀ i ≠ j, y i = x i} : Finset (ι → ℤ)) : Set (ι → ℤ)) := by
      intro y hy y' hy' h
      rw [Finset.mem_coe, Finset.mem_filter] at hy hy'
      funext i
      by_cases hi : i = j
      · subst hi; exact h
      · rw [hy.2 i hi, hy'.2 i hi]
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans (Nat.le_floor (hF _))
  have h4 := card_mul_width_le W j (Finset.filter_subset _ _) hN
  have h5 : (#X : ℝ) * (2 * W j + 1) ≤ (⌊c⌋₊ : ℝ) * #(intBox W) := by exact_mod_cast h4
  exact h5.trans (mul_le_mul_of_nonneg_right (Nat.floor_le hc) (Nat.cast_nonneg _))

/-- The short parts of the points of the box `|x_j| ≤ 2 M_j` are at most
`∏_{j short} (4 M_j + 1)`. -/
theorem card_image_shortPart_le {r : ℕ} (M : Fin r → ℕ) (Lg : Finset (Fin r)) :
    (#((intBox fun j => 2 * M j).image (shortPart Lg)) : ℝ) ≤
      ∏ j ∈ univ.filter (· ∉ Lg), (4 * M j + 1 : ℝ) := by
  have hsub : (intBox fun j => 2 * M j).image (shortPart Lg) ⊆
      intBox (fun j => if j ∈ Lg then 0 else 2 * M j) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    rw [mem_intBox] at hx ⊢
    intro j
    by_cases hj : j ∈ Lg
    · simp [shortPart, hj]
    · simp only [shortPart, hj, ite_false]; exact hx j
  refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans ?_
  rw [card_intBox, Nat.cast_prod, Finset.prod_filter]
  refine le_of_eq (Finset.prod_congr rfl fun j _ => ?_)
  by_cases hj : j ∈ Lg
  · simp [hj]
  · simp only [hj, ite_false, not_false_eq_true, ite_true]; push_cast; ring

theorem shortPart_shortPart {r : ℕ} (Lg : Finset (Fin r)) (x : Fin r → ℤ) :
    shortPart Lg (shortPart Lg x) = shortPart Lg x := by
  funext j; simp only [shortPart]; split_ifs <;> rfl

theorem mpBound_nonneg {C : ℝ} {N : ℕ} {W : ℝ} (hW : 1 ≤ W) {B : ℕ} (hB : 1 ≤ B) :
    0 ≤ mpBound C N W B := by
  unfold mpBound
  have h1 := Real.log_nonneg hW
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h2 : 0 ≤ Real.log (2 * (B : ℝ)) := Real.log_nonneg (by linarith)
  have h3 : 0 ≤ 1 + Real.log W + Real.log (2 * (B : ℝ)) := by linarith
  positivity

open scoped Classical in
/-- `card_mul_le_of_mem_line` as an exceptional set. -/
theorem exists_line_excl_gen {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ι → ℕ) (Lg : Finset ι) (a₀ : V) (b : ι → V)
    (ℓ : Submodule k V) {T : ℝ} (hT : ∀ j ∈ Lg, T ≤ 2 * M j + 1) :
    ∃ E : Finset (ι → ℤ), (#E : ℝ) * T ≤ #(intBox M) ∧ ∀ x ∈ intBox M,
      a₀ + ∑ j, (x j : k) • b j ∈ ℓ →
      ¬ (a₀ + ∑ j ∈ univ.filter (· ∉ Lg), (x j : k) • b j ∈ ℓ ∧ ∀ j ∈ Lg, b j ∈ ℓ) → x ∈ E :=
  ⟨_, card_mul_le_of_mem_line M Lg a₀ b ℓ hT, fun _ hx h1 h2 => Finset.mem_filter.2 ⟨hx, h1, h2⟩⟩

/-- `card_filter_coord_le` as an exceptional set. -/
theorem exists_coord_excl {ι : Type*} [Fintype ι] [DecidableEq ι] (W : ι → ℕ) (j : ι)
    (F : (ι → ℤ) → Finset ℤ) {c : ℝ} (hc : 0 ≤ c) (hF : ∀ x, (#(F x) : ℝ) ≤ c) :
    ∃ E : Finset (ι → ℤ), (#E : ℝ) * (2 * W j + 1) ≤ c * #(intBox W) ∧
      ∀ x ∈ intBox W, x j ∈ F (Function.update x j 0) → x ∈ E :=
  ⟨_, card_filter_coord_le W j F hc hF, fun _ hx h => Finset.mem_filter.2 ⟨hx, h⟩⟩

/-- `card_fiber_excl_le` as an exceptional set. -/
theorem exists_fiber_excl {r : ℕ} (M : Fin r → ℕ) (Lg : Finset (Fin r))
    (G : (Fin r → ℤ) → Finset (Lg → ℤ)) {η : ℝ} (hη : 0 ≤ η)
    (hG : ∀ z, (#(intBox (fun j : Lg => M j) \ G z) : ℝ) ≤ η * #(intBox (fun j : Lg => M j))) :
    ∃ E : Finset (Fin r → ℤ), (#E : ℝ) ≤ η * #(intBox M) ∧
      ∀ x ∈ intBox M, longPart Lg x ∉ G (shortPart Lg x) → x ∈ E :=
  ⟨_, card_fiber_excl_le M Lg G hη hG, fun _ hx h => Finset.mem_filter.2 ⟨hx, h⟩⟩

section Generic

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {r : ℕ}

/-- **Line exclusions** (Section 21.2): outside a set of at most `|box| / T` points, a
displacement whose short part (with the constant) and long directions do not all lie on the line
`ℓ` is itself off `ℓ`. -/
theorem exists_line_excl [CharZero k] (π : (CmpIdx r → k) →ₗ[k] (CmpIdx r → k)) (M : Fin r → ℕ)
    (Lg : Finset (Fin r)) (b b₀ : Bool) (ℓ : Submodule k (CmpIdx r → k)) {T : ℝ}
    (hT : ∀ j ∈ Lg, T ≤ 2 * M j + 1) :
    ∃ E : Finset (Fin r → ℤ), (#E : ℝ) * T ≤ #(intBox M) ∧ ∀ x ∈ intBox M, x ∉ E →
      ¬ (π (icast (dispInt b b₀ (shortPart Lg x))) ∈ ℓ ∧
        ∀ j ∈ Lg, π (Pi.single (b, Sum.inl j) 1) ∈ ℓ) →
      π (icast (dispInt b b₀ x)) ∉ ℓ := by
  obtain ⟨E, hE, hmem⟩ := exists_line_excl_gen M Lg (π (Pi.single (b, Sum.inr b₀) 1))
    (fun j => π (Pi.single (b, Sum.inl j) 1)) ℓ hT
  refine ⟨E, hE, fun x hx hxE hbad h => hxE (hmem x hx ?_ ?_)⟩
  · rwa [proj_icast_dispInt] at h
  · rwa [proj_icast_dispInt, sum_shortPart_smul] at hbad

/-- Passing from the line `k e` to a line `k C` that contains `e`. -/
theorem not_mem_line_of_not_mem {V ι : Type*} [AddCommGroup V] [Module k V] {e C v : V}
    {Lg : Finset ι} {w : ι → V} {j₁ : ι} (hj₁ : j₁ ∈ Lg) (hwe : w j₁ = e) (he : e ≠ 0)
    (h : ¬ (v ∈ Submodule.span k {e} ∧ ∀ j ∈ Lg, w j ∈ Submodule.span k {e})) :
    ¬ (v ∈ Submodule.span k {C} ∧ ∀ j ∈ Lg, w j ∈ Submodule.span k {C}) := by
  rintro ⟨hv, hw⟩
  have hle := span_le_of_mem_span he (hwe ▸ hw j₁ hj₁)
  exact h ⟨hle hv, fun j hj => hle (hw j hj)⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : CmpIdx r → K} {h B₁ B₂ : ℝ}

/-- The target form of Section 21.3 at `y` is `D M(e, w)`, `w` the class of the displacement. -/
theorem affForm_tgt (c₁ : QuotCoords (relLin k α h) B₁) (c₂ : QuotCoords (relProd k α h) B₂)
    (i₁ : CmpIdx r) (T : CmpIdx r → CmpIdx r × CmpIdx r → k)
    (hTd : ∀ i', T i' = c₂.π (Pi.single (i₁, i') 1))
    (hT : ∀ i a, IsIntegral ℤ ((c₂.D : k) * T i a)) (b b₀ : Bool) (Lg : Finset (Fin r))
    (y : Fin r → ℤ) (a : CmpIdx r × CmpIdx r) :
    ((affForm (formConst T c₂.D hT b b₀ (shortPart Lg y)) (formCoeff T c₂.D hT b Lg)
      (longPart Lg y) a : 𝓞 k) : k) =
      (c₂.D : k) * c₂.π (tens (c₁.π (Pi.single i₁ 1)) (c₁.π (icast (dispInt b b₀ y)))) a := by
  rw [affForm_form, ← proj_tens c₁ c₂, proj_tens_icast, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hTd, Pi.smul_apply, smul_eq_mul, tens_single_single]

/-- The source form of Section 21.3 for `C` at `x` is `D M(C, v)`, `v` the class of the
displacement. -/
theorem affForm_src (c₁ : QuotCoords (relLin k α h) B₁) (c₂ : QuotCoords (relProd k α h) B₂)
    {C : CmpIdx r → k} (hC : ∀ i ∉ c₁.S, C i = 0) (T : CmpIdx r → CmpIdx r × CmpIdx r → k)
    (hTd : ∀ i', T i' = c₂.π (tens C (Pi.single i' 1))) (D : ℕ)
    (hT : ∀ i a, IsIntegral ℤ ((D : k) * T i a)) (b b₀ : Bool) (Lg : Finset (Fin r))
    (x : Fin r → ℤ) (a : CmpIdx r × CmpIdx r) :
    ((affForm (formConst T D hT b b₀ (shortPart Lg x)) (formCoeff T D hT b Lg)
      (longPart Lg x) a : 𝓞 k) : k) =
      (D : k) * c₂.π (tens C (c₁.π (icast (dispInt b b₀ x)))) a := by
  have h1 : c₂.π (tens C (c₁.π (icast (dispInt b b₀ x)))) =
      c₂.π (tens C (icast (dispInt b b₀ x))) := by
    conv_rhs => rw [proj_tens c₁ c₂, c₁.map_of_supp hC]
  rw [affForm_form, h1, proj_tens_icast, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hTd, Pi.smul_apply, smul_eq_mul]

end Generic

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 100000 in
open scoped Classical in
/-- **Section 21.3 for one ordered pair of offsets** `s, t ∈ A − A`, from the elimination
estimates (19.2) (`SmallSolutions`) and (19.1) (`EliminationEstimate`). For a
conjugation-stable number field `K ⊆ ℂ`, a coefficient field `k` of degree at most `200 (log L)²`
with a basis `ω` of integers, and generators `β` with `β_{j₁} = 1`, `j₁` long, at most `L^{τ/10}`
of them, long widths `2M_j ≥ e^{L^τ}` and all `2M_j ≤ e^{2L}`: outside two sets `E_s`, `E_t` of
parameter vectors, each at most the proportion `η` of the box `|x_j| ≤ 2M_j`, every comparison of
bad displacements `v = s + ∑ x_j β_j`, `w = t + ∑ y_j β_j` of equal lengths (`v v̄ = w w̄`) has
`w = u v` or `w = u v̄` with `u` in a set `Λ` of at most `Λ_max` elements. -/
theorem exists_pair_multipliers (hS : SmallSolutions) (hE : EliminationEstimate) {τ : ℝ}
    (hτ : 0 < τ) : ∃ Cz Cm L₀ : ℝ, 0 ≤ Cm ∧ ∀ L ≥ L₀,
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK : ConjStable K)
      (k : IntermediateField ℚ K) {hk : ℝ},
      (∀ z : K, IsIntegral ℤ z → (∀ ρ : K →+* ℂ, ‖ρ z‖ ≤ Real.exp hk) → z ∈ k) →
      (finrank ℚ k : ℝ) ≤ 200 * Real.log L ^ 2 →
      ∀ {J : Type} [Fintype J] [DecidableEq J] (ω : Basis J ℚ k), (∀ j, IsIntegral ℤ (ω j)) →
      ∀ {Gω : ℝ}, 1 ≤ Gω → (∀ j (σ : k →+* ℂ), ‖σ (ω j)‖ ≤ Gω) →
      ∀ {r : ℕ} (β : Fin r → K) (M : Fin r → ℕ) (Lg : Finset (Fin r)) (j₁ : Fin r) (s t : K)
        {hg h₀ G η Λmax : ℝ},
      β j₁ = 1 → j₁ ∈ Lg → (r : ℝ) ≤ L ^ (τ / 10) →
      (∀ j ∈ Lg, Real.exp (L ^ τ) ≤ 2 * M j) → (∀ j, (2 * M j : ℝ) ≤ Real.exp (2 * L)) →
      0 ≤ h₀ → 1 ≤ G →
      (∀ h : ℝ, h₀ ≤ h →
        h ≤ h₀ * G ^ (Fintype.card (CmpIdx r) + Fintype.card (CmpIdx r) ^ 2) →
        PairLevel Cz Cm L τ hk hg η (finrank ℚ k) (Fintype.card (CmpIdx r)) (Fintype.card J) Gω
          (∑ j, (2 * M j : ℝ)) (M j₁) h G) →
      2 * Fintype.card (CmpIdx r) * elimCount Cm (Fintype.card (CmpIdx r) * Fintype.card J) /
          Real.exp (L ^ τ) + Real.exp (-(L ^ (τ / 8)) / 2) ≤ η →
      2 * Fintype.card (CmpIdx r) * elimCount Cm (Fintype.card (CmpIdx r) * Fintype.card J) *
          (∏ j ∈ univ.filter (· ∉ Lg), (4 * M j + 1 : ℝ)) ^ 2 * Real.exp (9 * L ^ τ) ≤ Λmax →
      ∃ Es Et : Finset (Fin r → ℤ),
        (#Es : ℝ) ≤ η * #(intBox fun j => 2 * M j) ∧ (#Et : ℝ) ≤ η * #(intBox fun j => 2 * M j) ∧
        ∃ Λ : Finset K, (#Λ : ℝ) ≤ Λmax ∧
          ∀ x ∈ intBox (fun j => 2 * M j), x ∉ Es → ∀ y ∈ intBox (fun j => 2 * M j), y ∉ Et →
            BadDisp β Lg hg s x → BadDisp β Lg hg t y →
            disp β s t false x * conjRing K hK (disp β s t false x) =
              disp β s t true y * conjRing K hK (disp β s t true y) →
            ∃ u ∈ Λ, disp β s t true y = u * disp β s t false x ∨
              disp β s t true y = u * conjRing K hK (disp β s t false x) := by
  obtain ⟨Cz, hCz⟩ := no_zero_divisors hS
  obtain ⟨Cm, hCm0, hCm⟩ := exists_moving_factors_model hE
  obtain ⟨L₁, hL₁⟩ := exists_content_count.{0, 0, 0} hτ
  obtain ⟨L₂, hL₂⟩ := exists_scalar_count.{0, 0, 0} hτ
  refine ⟨Cz, Cm, max L₁ L₂, hCm0, fun L hL K _ hK k hk hclosed hdk J _ _ ω hωint Gω hGω1 hωG r β
    M Lg j₁ s t hg h₀ G η Λmax hβ hj₁ hr hlong hMle hh₀ hG hnum hηt hΛmax => ?_⟩
  have hL1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : L₂ ≤ L := le_trans (le_max_right _ _) hL
  set cj := conjRing K hK with hcj_def
  have hcj : ∀ z, cj (cj z) = z := conjRing_conjRing K hK
  set α : CmpIdx r → K := cmpList cj β s t with hα_def
  set m := Fintype.card (CmpIdx r) with hm
  set nJ := Fintype.card J with hnJ
  set dk := finrank ℚ k with hdk_def
  set S₁ : ℝ := ∑ j, (2 * M j : ℝ) with hS₁
  -- the level of Section 19.3
  obtain ⟨jl, hjl, hlin, hprod⟩ := exists_stable_pair (k := k) α hh₀ hG
  set h := h₀ * G ^ jl with hh_def
  have hh0 : 0 ≤ h := mul_nonneg hh₀ (pow_nonneg (by linarith) _)
  have hhrange : h₀ ≤ h ∧ h ≤ h₀ * G ^ (m + m ^ 2) := by
    constructor
    · exact le_mul_of_one_le_right hh₀ (one_le_pow₀ hG)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG hjl) hh₀
  obtain ⟨N1a, N1b, N2, N3, N4, N5a, N5b, N6⟩ := hnum h hhrange.1 hhrange.2
  obtain ⟨c₁⟩ := exists_quotCoords_relLin (k := k) α hh0
  obtain ⟨c₂⟩ := exists_quotCoords_relProd (k := k) α hh0
  set B₁ := bLin dk m h with hB₁
  set B₂ := bProd dk m h with hB₂
  have hB₁1 : 1 ≤ B₁ := le_trans (by exact_mod_cast c₁.one_le) c₁.D_le
  have hB₂1 : 1 ≤ B₂ := le_trans (by exact_mod_cast c₂.one_le) c₂.D_le
  have hS₁0 : 0 ≤ S₁ := Finset.sum_nonneg fun j _ => by positivity
  set X := B₁ * B₂ * (1 + S₁) with hX
  have hBX : B₁ * B₂ ≤ X := le_mul_of_one_le_right (by positivity) (by linarith)
  set i₁ : CmpIdx r := (false, Sum.inl j₁) with hi₁
  have hα₁ : α i₁ = 1 := by simp [hα_def, hi₁, cmpList, baseList, hβ]
  set e := c₁.π (Pi.single i₁ 1) with he_def
  have hev : linEval α e = 1 := by rw [he_def, linEval_proj, linEval_single, hα₁]
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hev
    exact zero_ne_one hev
  have he_conj : c₁.π (Pi.single (true, Sum.inl j₁) 1) = e :=
    proj_single_conj_one cj hβ hh0 c₁
  -- Lemma 19.1
  have hzd := hCz K k α c₁ c₂ hlin hclosed N1a N1b
  -- Lemma 20.1
  obtain ⟨𝒞, h𝒞card, h𝒞, hmf⟩ := hCm ω hωint hGω1 hωG α c₁ c₂ i₁ e X hprod hh0 hα₁ rfl hBX
    hzd N2
  set Vs := elimBound Cm (m * nJ) (mfW nJ m Gω X) with hVs
  -- general facts on the box
  set box := intBox fun j => 2 * M j with hbox
  have hxS : ∀ x ∈ box, ∑ j, |(x j : ℝ)| ≤ S₁ := fun x hx =>
    Finset.sum_le_sum fun j _ => by
      have := mem_intBox.1 hx j
      exact_mod_cast this
  have hcardLg : (Fintype.card Lg : ℝ) ≤ L ^ (τ / 10) := by
    rw [Fintype.card_coe]
    have : #Lg ≤ r := by simpa using Finset.card_le_univ Lg
    exact le_trans (by exact_mod_cast this) hr
  have hwlo : ∀ j : Lg, Real.exp (L ^ τ) ≤ ((2 * M j : ℕ) : ℝ) := fun j => by
    push_cast; exact hlong j j.2
  have hwhi : ∀ j : Lg, ((2 * M j : ℕ) : ℝ) ≤ Real.exp (2 * L) := fun j => by
    push_cast; exact hMle j
  have hshort : ∀ x ∈ box, ∑ j, |((shortPart Lg x j : ℤ) : ℝ)| ≤ S₁ := fun x hx =>
    le_trans (Finset.sum_le_sum fun j _ => by
      simp only [shortPart]; split_ifs <;> simp) (hxS x hx)
  -- the target form `c₂.D M(e, ·)`
  set TT : CmpIdx r → CmpIdx r × CmpIdx r → k := fun i' => c₂.π (Pi.single (i₁, i') 1) with hTT
  have hTTint : ∀ i' a, IsIntegral ℤ ((c₂.D : k) * TT i' a) := fun i' a => c₂.int (i₁, i') a
  have hTTbd : ∀ i' a (σ : k →+* ℂ), ‖σ ((c₂.D : k) * TT i' a)‖ ≤ B₂ :=
    fun i' a σ => c₂.bound (i₁, i') a σ
  set ΨT := c₂.π ∘ₗ tensLeft (Pi.single i₁ 1) with hΨT
  have hΨTs : ∀ i', TT i' = ΨT (Pi.single i' 1) := fun i' => by
    simp only [hTT, hΨT, LinearMap.coe_comp, Function.comp_apply, tensLeft_apply,
      tens_single_single]
  have hkerT : ∀ y, ΨT y = 0 → c₁.π y = 0 := by
    intro y hy
    simp only [hΨT, LinearMap.coe_comp, Function.comp_apply, tensLeft_apply] at hy
    rw [proj_tens c₁ c₂] at hy
    rcases eq_zero_of_proj_tens c₁ c₂ hzd (c₁.supp _) (c₁.supp _) hy with h0 | h0
    · exact absurd h0 he0
    · exact h0
  -- the source forms `D_C M(C, ·)`
  choose! DC hDC1 hDCle hDCint using fun C (hC : C ∈ 𝒞) => (h𝒞 C hC).2.2.2.2
  set TS : (CmpIdx r → k) → CmpIdx r → CmpIdx r × CmpIdx r → k :=
    fun C i' => c₂.π (tens C (Pi.single i' 1)) with hTS
  have hTSexp : ∀ C i' a, ((DC C * c₂.D : ℕ) : k) * TS C i' a =
      ∑ i, ((DC C : k) * C i) * ((c₂.D : k) * c₂.π (Pi.single (i, i') 1) a) := by
    intro C i' a
    simp only [hTS]
    rw [proj_tens_single_apply, Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by ring
  have hTSint : ∀ C : 𝒞, ∀ i' a, IsIntegral ℤ (((DC C * c₂.D : ℕ) : k) * TS C i' a) := by
    intro C i' a
    rw [hTSexp]
    exact IsIntegral.sum _ fun i _ => ((hDCint C C.2 i).1).mul (c₂.int (i, i') a)
  have hTSbd : ∀ C : 𝒞, ∀ i' a (σ : k →+* ℂ),
      ‖σ (((DC C * c₂.D : ℕ) : k) * TS C i' a)‖ ≤ m * Vs * B₂ := by
    intro C i' a σ
    rw [hTSexp, map_sum]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ (univ : Finset (CmpIdx r)),
        ‖σ (((DC C : k) * C.1 i) * ((c₂.D : k) * c₂.π (Pi.single (i, i') 1) a))‖ ≤ Vs * B₂ := by
      intro i _
      rw [map_mul, norm_mul]
      exact mul_le_mul ((hDCint C C.2 i).2 σ) (c₂.bound (i, i') a σ) (norm_nonneg _)
        (le_trans (norm_nonneg _) ((hDCint C C.2 i).2 σ))
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm]
    ring_nf
    exact le_rfl
  have hVs0 : 0 ≤ Vs := by rw [hVs, elimBound]; positivity
  have hB₂0 : 0 ≤ B₂ := by linarith
  -- the kernels of the source forms
  have h𝒞ne : ∀ C ∈ 𝒞, C ≠ 0 := fun C hC h0 => (h𝒞 C hC).2.2.1 (by rw [h0, map_zero])
  set ΨS : (CmpIdx r → k) → (CmpIdx r → k) →ₗ[k] (CmpIdx r × CmpIdx r → k) :=
    fun C => c₂.π ∘ₗ tensLeft C with hΨS
  have hΨSs : ∀ (C : CmpIdx r → k) i', TS C i' = ΨS C (Pi.single i' 1) := fun C i' => by
    simp only [hTS, hΨS, LinearMap.coe_comp, Function.comp_apply, tensLeft_apply]
  have hkerS : ∀ C ∈ 𝒞, ∀ y, ΨS C y = 0 → c₁.π y = 0 := by
    intro C hC y hy
    simp only [hΨS, LinearMap.coe_comp, Function.comp_apply, tensLeft_apply] at hy
    rw [proj_tens c₁ c₂, c₁.map_of_supp (h𝒞 C hC).1] at hy
    rcases eq_zero_of_proj_tens c₁ c₂ hzd (h𝒞 C hC).1 (c₁.supp _) hy with h0 | h0
    · exact absurd h0 (h𝒞ne C hC)
    · exact h0
  have heb : ∀ bb : Bool, c₁.π (Pi.single (bb, Sum.inl j₁) 1) ≠ 0 := by
    intro bb; cases bb
    · exact he0
    · rw [he_conj]; exact he0
  -- the short parts
  set lbox := intBox fun j : Lg => 2 * M j with hlbox
  set Zs := box.image (shortPart Lg) with hZs
  have hZs_short : ∀ z ∈ Zs, shortPart Lg z = z ∧ ∑ j, |(z j : ℝ)| ≤ S₁ := by
    intro z hz
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨shortPart_shortPart Lg y₀, hshort y₀ hy₀⟩
  have hZ : ∀ z ∈ Zs, B₁ * (2 + ∑ j, |(z j : ℝ)|) ≤ B₁ * (2 + S₁) := fun z hz =>
    mul_le_mul_of_nonneg_left (by linarith [(hZs_short z hz).2]) (by linarith)
  -- the bad short parts (Section 21.2)
  have hbadT : ∀ bb : Bool, ∀ z ∈ Zs, BadDisp β Lg hg t z →
      ¬ (c₁.π (icast (dispInt bb true z)) ∈
          Submodule.span k {c₁.π (Pi.single (bb, Sum.inl j₁) 1)} ∧
        ∀ j ∈ Lg, c₁.π (Pi.single (bb, Sum.inl j) 1) ∈
          Submodule.span k {c₁.π (Pi.single (bb, Sum.inl j₁) 1)}) := by
    intro bb z hz hbad
    have h1 := not_mem_span_of_bad (k := k) cj hcj hβ c₁ bb true (hZ z hz) N4 hbad
    rwa [(hZs_short z hz).1] at h1
  have hbadS : ∀ bb : Bool, ∀ z ∈ Zs, BadDisp β Lg hg s z →
      ¬ (c₁.π (icast (dispInt bb false z)) ∈
          Submodule.span k {c₁.π (Pi.single (bb, Sum.inl j₁) 1)} ∧
        ∀ j ∈ Lg, c₁.π (Pi.single (bb, Sum.inl j) 1) ∈
          Submodule.span k {c₁.π (Pi.single (bb, Sum.inl j₁) 1)}) := by
    intro bb z hz hbad
    have h1 := not_mem_span_of_bad (k := k) cj hcj hβ c₁ bb false (hZ z hz) N4 hbad
    rwa [(hZs_short z hz).1] at h1
  have hD₂ : c₂.D ≠ 0 := by have := c₂.one_le; omega
  have hDC : ∀ C : 𝒞, DC C * c₂.D ≠ 0 := fun C => by
    have := hDC1 C C.2; have := c₂.one_le; positivity
  -- the coefficient bounds of Section 21.1
  have hbT0 : ∀ z ∈ Zs, ∀ (σ : k →+* ℂ) a,
      ‖σ (formConst TT c₂.D hTTint false true z a)‖ ≤ Real.exp (Real.exp (L ^ (τ / 10))) := by
    intro z hz σ a
    refine (norm_formConst_le TT c₂.D hTTint hTTbd false true z σ a).trans (le_trans ?_ N5b)
    exact mul_le_mul_of_nonneg_left (by linarith [(hZs_short z hz).2]) hB₂0
  have hbT1 : ∀ (σ : k →+* ℂ) (j : Lg) a,
      ‖σ (formCoeff TT c₂.D hTTint false Lg j a)‖ ≤ Real.exp (Real.exp (L ^ (τ / 10))) := by
    intro σ j a
    refine (norm_formCoeff_le TT c₂.D hTTint hTTbd false Lg σ j a).trans (le_trans ?_ N5b)
    exact le_mul_of_one_le_right hB₂0 (by linarith)
  have hmVB : 0 ≤ (m : ℝ) * Vs * B₂ := by positivity
  have hbS0 : ∀ C : 𝒞, ∀ bb, ∀ z ∈ Zs, ∀ (σ : k →+* ℂ) a,
      ‖σ (formConst (TS C) (DC C * c₂.D) (hTSint C) bb false z a)‖ ≤
        Real.exp (Real.exp (L ^ (τ / 10))) := by
    intro C bb z hz σ a
    refine (norm_formConst_le (TS C) (DC C * c₂.D) (hTSint C) (hTSbd C) bb false z σ a).trans
      (le_trans ?_ N5a)
    exact mul_le_mul_of_nonneg_left (by linarith [(hZs_short z hz).2]) hmVB
  have hbS1 : ∀ C : 𝒞, ∀ bb, ∀ (σ : k →+* ℂ) (j : Lg) a,
      ‖σ (formCoeff (TS C) (DC C * c₂.D) (hTSint C) bb Lg j a)‖ ≤
        Real.exp (Real.exp (L ^ (τ / 10))) := by
    intro C bb σ j a
    refine (norm_formCoeff_le (TS C) (DC C * c₂.D) (hTSint C) (hTSbd C) bb Lg σ j a).trans
      (le_trans ?_ N5a)
    exact le_mul_of_one_le_right hmVB (by linarith)
  -- the retained long parts (Section 21.1)
  obtain ⟨GT, hGT1, hGT2⟩ := exists_choice_imp
    (A := fun z : Fin r → ℤ => z ∈ Zs ∧ BadDisp β Lg hg t z)
    (S := fun _ G => G ⊆ lbox)
    (R := fun _ G => (#(lbox \ G) : ℝ) ≤ Real.exp (-(L ^ (τ / 8)) / 2) * #lbox)
    (fun z hz => hL₁ L hL1 k Lg (CmpIdx r × CmpIdx r) (formConst TT c₂.D hTTint false true z)
      (formCoeff TT c₂.D hTTint false Lg) (fun j : Lg => 2 * M j) hdk hcardLg (hbT0 z hz.1)
      hbT1 hwlo hwhi (two_le_finrank_form TT c₂.D hD₂ hTTint ΨT hΨTs c₁.π hkerT false true Lg
        hj₁ he0 z (hbadT false z hz.1 hz.2)))
    (fun _ => ⟨lbox, subset_rfl, by rw [Finset.sdiff_self, card_empty, Nat.cast_zero]; positivity⟩)
  obtain ⟨GS, hGS1, hGS2⟩ := exists_choice_imp
    (A := fun p : 𝒞 × Bool × (Fin r → ℤ) => p.2.2 ∈ Zs ∧ BadDisp β Lg hg s p.2.2)
    (S := fun _ G => G ⊆ lbox)
    (R := fun _ G => (#(lbox \ G) : ℝ) ≤ Real.exp (-(L ^ (τ / 8)) / 2) * #lbox)
    (fun p hp => hL₁ L hL1 k Lg (CmpIdx r × CmpIdx r)
      (formConst (TS p.1) (DC p.1 * c₂.D) (hTSint p.1) p.2.1 false p.2.2)
      (formCoeff (TS p.1) (DC p.1 * c₂.D) (hTSint p.1) p.2.1 Lg) (fun j : Lg => 2 * M j) hdk
      hcardLg (hbS0 p.1 p.2.1 p.2.2 hp.1) (hbS1 p.1 p.2.1) hwlo hwhi
      (two_le_finrank_form (TS p.1) (DC p.1 * c₂.D) (hDC p.1) (hTSint p.1) (ΨS p.1) (hΨSs p.1)
        c₁.π (hkerS p.1 p.1.2) p.2.1 false Lg hj₁ (heb p.2.1) p.2.2 (hbadS p.2.1 p.2.2 hp.1 hp.2)))
    (fun _ => ⟨lbox, subset_rfl, by rw [Finset.sdiff_self, card_empty, Nat.cast_zero]; positivity⟩)
  -- the exceptions of Lemma 20.1 along the coordinate `j₁` (Section 21.3)
  have hcl : ∀ (bb b₀ : Bool) (x' : Fin r → ℤ), x' ∈ box → ∀ i,
      IsIntegral ℤ (((c₁.D * c₂.D : ℕ) : k) * c₁.π (icast (dispInt bb b₀ x')) i) ∧
      ∀ σ : k →+* ℂ, ‖σ (((c₁.D * c₂.D : ℕ) : k) * c₁.π (icast (dispInt bb b₀ x')) i)‖ ≤ X := by
    intro bb b₀ x' hx' i
    obtain ⟨hint, hbd⟩ := c₁.cleared_icast (dispInt bb b₀ x') i
    have heq : ((c₁.D * c₂.D : ℕ) : k) * c₁.π (icast (dispInt bb b₀ x')) i =
        ((c₂.D : ℤ) : k) * ((c₁.D : k) * c₁.π (icast (dispInt bb b₀ x')) i) := by
      push_cast; ring
    have hY : ∑ i, |(dispInt bb b₀ x' i : ℝ)| ≤ 1 + S₁ := by
      rw [sum_abs_dispInt]; linarith [hxS x' hx']
    rw [heq]
    refine ⟨(isIntegral_intCast_of_field _).mul hint, fun σ => ?_⟩
    rw [map_mul, norm_mul, map_intCast, Int.cast_natCast, Complex.norm_natCast]
    calc (c₂.D : ℝ) * ‖σ ((c₁.D : k) * c₁.π (icast (dispInt bb b₀ x')) i)‖
        ≤ B₂ * (B₁ * (1 + S₁)) := mul_le_mul c₂.D_le ((hbd σ).trans
          (mul_le_mul_of_nonneg_left hY (le_trans zero_le_one hB₁1))) (norm_nonneg _) hB₂0
      _ = X := by rw [hX]; ring
  have hupd : ∀ x ∈ box, Function.update x j₁ 0 ∈ box := by
    intro x hx
    rw [mem_intBox] at hx ⊢
    intro j
    by_cases hj : j = j₁
    · subst hj; simp
    · rw [Function.update_of_ne hj]; exact hx j
  have hM₁ : 1 ≤ 2 * M j₁ := by
    have h1 : (0 : ℝ) < 2 * M j₁ := lt_of_lt_of_le (Real.exp_pos _) (hlong j₁ hj₁)
    have h2 : (0 : ℝ) < M j₁ := by linarith
    have h3 : 0 < M j₁ := by exact_mod_cast h2
    omega
  have hJ : 1 ≤ nJ := by
    rw [hnJ, ← Module.finrank_eq_card_basis ω]; exact Module.finrank_pos
  have hm1 : 1 ≤ m := Fintype.card_pos_iff.2 ⟨(false, Sum.inr false)⟩
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB₁1 hB₂1)
    (by linarith)
  have hW1 : 1 ≤ mfW nJ m Gω X := by
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    exact one_le_weilBound hJ hGω1 (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hm1')) (one_le_pow₀ hX1))
  have hmp0 : 0 ≤ (m : ℝ) * mpBound Cm (m * nJ) (mfW nJ m Gω X) (2 * M j₁ : ℕ) :=
    mul_nonneg (Nat.cast_nonneg _) (mpBound_nonneg hW1 hM₁)
  obtain ⟨XcF, hXcF1, hXcF2⟩ := exists_choice_imp'
    (A := fun x' : Fin r → ℤ => x' ∈ box ∧
      (∀ ρ : k, ρ • e + c₁.π (icast (dispInt false false x')) ≠ 0) ∧
      (∀ ρ : k, ρ • e + c₁.π (icast (dispInt true false x')) ≠ 0))
    (R := fun _ Xc => (#Xc : ℝ) ≤ m * mpBound Cm (m * nJ) (mfW nJ m Gω X) (2 * M j₁ : ℕ))
    (fun x' hx' => hmf _ _ (hcl false false x' hx'.1) (hcl true false x' hx'.1) (c₁.supp _)
      (c₁.supp _) hx'.2.1 hx'.2.2 (2 * M j₁) hM₁)
    (fun _ => ⟨∅, by rw [card_empty, Nat.cast_zero]; exact hmp0⟩)
  have hebb : ∀ bb : Bool, c₁.π (Pi.single (bb, Sum.inl j₁) 1) = e := fun bb => by
    cases bb
    · rfl
    · exact he_conj
  have hE0 : 0 < Real.exp (L ^ τ) := Real.exp_pos _
  have hbx : (0 : ℝ) ≤ #box := Nat.cast_nonneg _
  have h𝒞2 : (Fintype.card (𝒞 × Bool) : ℝ) ≤ 2 * (m * elimCount Cm (m * nJ)) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
    push_cast
    linarith
  have hT : ∀ j ∈ Lg, Real.exp (L ^ τ) ≤ 2 * ((2 * M j : ℕ) : ℝ) + 1 := by
    intro j hj; have := hlong j hj; push_cast; linarith
  -- the excluded sources: the lines `k e`, the exceptions of Lemma 20.1, Section 21.1
  have hEs : ∃ Es : Finset (Fin r → ℤ), (#Es : ℝ) ≤ η * #box ∧ ∀ x ∈ box, x ∉ Es →
      BadDisp β Lg hg s x →
      (∀ bb : Bool, c₁.π (icast (dispInt bb false x)) ∉ Submodule.span k {e}) ∧
      x j₁ ∉ XcF (Function.update x j₁ 0) ∧
      ∀ C : 𝒞, ∀ bb : Bool, longPart Lg x ∈ GS (C, bb, shortPart Lg x) := by
    obtain ⟨LS0, hLS0c, hLS0⟩ := exists_line_excl c₁.π (fun j => 2 * M j) Lg false false
      (Submodule.span k {e}) hT
    obtain ⟨LS1, hLS1c, hLS1⟩ := exists_line_excl c₁.π (fun j => 2 * M j) Lg true false
      (Submodule.span k {e}) hT
    obtain ⟨XS, hXSc, hXS⟩ := exists_coord_excl (fun j => 2 * M j) j₁ XcF hmp0 hXcF1
    have hCSp := fun p : 𝒞 × Bool => exists_fiber_excl (fun j => 2 * M j) Lg
      (fun z => GS (p.1, p.2, z)) (Real.exp_pos _).le (fun z => (hGS1 (p.1, p.2, z)).2)
    choose CSp hCSpc hCSp using hCSp
    refine ⟨LS0 ∪ LS1 ∪ XS ∪ univ.biUnion CSp, ?_, ?_⟩
    · have e1 : (#LS0 : ℝ) ≤ #box / Real.exp (L ^ τ) := by rw [le_div_iff₀ hE0]; exact hLS0c
      have e1' : (#LS1 : ℝ) ≤ #box / Real.exp (L ^ τ) := by rw [le_div_iff₀ hE0]; exact hLS1c
      have e2 : (#XS : ℝ) ≤ (m : ℝ) * mpBound Cm (m * nJ) (mfW nJ m Gω X) (2 * M j₁ : ℕ) /
          (4 * M j₁ + 1) * #box := by
        have h2 : (2 * ((2 * M j₁ : ℕ) : ℝ) + 1) = 4 * M j₁ + 1 := by push_cast; ring
        have h3 : (0 : ℝ) < 4 * M j₁ + 1 := by positivity
        have h1 := hXSc
        rw [h2] at h1
        rw [div_mul_eq_mul_div, le_div_iff₀ h3]
        exact h1
      have e3 : (#(univ.biUnion CSp) : ℝ) ≤ 2 * (m * elimCount Cm (m * nJ)) *
          (Real.exp (-(L ^ (τ / 8)) / 2) * #box) := by
        have h1 : #(univ.biUnion CSp) ≤ ∑ p : 𝒞 × Bool, #(CSp p) := card_biUnion_le
        calc (#(univ.biUnion CSp) : ℝ) ≤ ∑ p : 𝒞 × Bool, (#(CSp p) : ℝ) := by
              exact_mod_cast h1
          _ ≤ ∑ p : 𝒞 × Bool, Real.exp (-(L ^ (τ / 8)) / 2) * #box :=
              Finset.sum_le_sum fun p _ => hCSpc p
          _ = Fintype.card (𝒞 × Bool) * (Real.exp (-(L ^ (τ / 8)) / 2) * #box) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right h𝒞2 (mul_nonneg (Real.exp_pos _).le hbx)
      have hu : #(LS0 ∪ LS1 ∪ XS ∪ univ.biUnion CSp) ≤
          #LS0 + #LS1 + #XS + #(univ.biUnion CSp) := by
        exact (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
          (Nat.add_le_add_right (card_union_le _ _) _)) _)
      have hu' : (#(LS0 ∪ LS1 ∪ XS ∪ univ.biUnion CSp) : ℝ) ≤
          #LS0 + #LS1 + #XS + #(univ.biUnion CSp) := by
        have h := (Nat.cast_le (α := ℝ)).2 hu
        simp only [Nat.cast_add] at h
        exact h
      have hcast : ((2 * M j₁ : ℕ) : ℝ) = 2 * (M j₁ : ℝ) := by push_cast; ring
      rw [hcast] at e2
      have h6 : (2 / Real.exp (L ^ τ)) * #box = #box / Real.exp (L ^ τ) +
          #box / Real.exp (L ^ τ) := by ring
      calc (#(LS0 ∪ LS1 ∪ XS ∪ univ.biUnion CSp) : ℝ)
          ≤ (2 / Real.exp (L ^ τ) +
              (m : ℝ) * mpBound Cm (m * nJ) (mfW nJ m Gω X) (2 * (M j₁ : ℝ)) / (4 * M j₁ + 1) +
              2 * m * elimCount Cm (m * nJ) * Real.exp (-(L ^ (τ / 8)) / 2)) * #box := by
            linarith only [hu', e1, e1', e2, e3, h6]
        _ ≤ η * #box := mul_le_mul_of_nonneg_right N6 hbx
    · intro x hx hxE hbad
      have hx0 : x ∉ LS0 := fun h => hxE (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have hx1 : x ∉ LS1 := fun h => hxE (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hxX : x ∉ XS := fun h => hxE (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hzx : shortPart Lg x ∈ Zs := Finset.mem_image_of_mem _ hx
      have hbadz : BadDisp β Lg hg s (shortPart Lg x) := (badDisp_shortPart β Lg hg s x).2 hbad
      refine ⟨fun bb => ?_, fun h => hxX (hXS x hx h), fun C bb => ?_⟩
      · have hG := hbadS bb _ hzx hbadz
        rw [hebb bb] at hG
        cases bb
        · exact hLS0 x hx hx0 hG
        · exact hLS1 x hx hx1 hG
      · by_contra h
        exact hxE (Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨(C, bb), Finset.mem_univ _, hCSp (C, bb) x hx h⟩))
  -- the excluded targets: the lines `k C`, Section 21.1
  have hEt : ∃ Et : Finset (Fin r → ℤ), (#Et : ℝ) ≤ η * #box ∧ ∀ y ∈ box, y ∉ Et →
      BadDisp β Lg hg t y →
      (∀ C : 𝒞, ∀ bb : Bool,
        c₁.π (icast (dispInt bb true y)) ∉ Submodule.span k {(C : CmpIdx r → k)}) ∧
      longPart Lg y ∈ GT (shortPart Lg y) := by
    have hLTp := fun p : 𝒞 × Bool => exists_line_excl c₁.π (fun j => 2 * M j) Lg p.2 true
      (Submodule.span k {(p.1 : CmpIdx r → k)}) hT
    choose LTp hLTpc hLTp using hLTp
    obtain ⟨CT, hCTc, hCT⟩ := exists_fiber_excl (fun j => 2 * M j) Lg GT (Real.exp_pos _).le
      (fun z => (hGT1 z).2)
    refine ⟨univ.biUnion LTp ∪ CT, ?_, ?_⟩
    · have e1 : (#(univ.biUnion LTp) : ℝ) ≤
          2 * (m * elimCount Cm (m * nJ)) * (#box / Real.exp (L ^ τ)) := by
        have h1 : #(univ.biUnion LTp) ≤ ∑ p : 𝒞 × Bool, #(LTp p) := card_biUnion_le
        calc (#(univ.biUnion LTp) : ℝ) ≤ ∑ p : 𝒞 × Bool, (#(LTp p) : ℝ) := by exact_mod_cast h1
          _ ≤ ∑ p : 𝒞 × Bool, #box / Real.exp (L ^ τ) :=
              Finset.sum_le_sum fun p _ => by rw [le_div_iff₀ hE0]; exact hLTpc p
          _ = Fintype.card (𝒞 × Bool) * (#box / Real.exp (L ^ τ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right h𝒞2 (div_nonneg hbx hE0.le)
      have hu : (#(univ.biUnion LTp ∪ CT) : ℝ) ≤ #(univ.biUnion LTp) + #CT := by
        exact_mod_cast card_union_le _ _
      have h7 : 2 * (m * elimCount Cm (m * nJ)) * (#box / Real.exp (L ^ τ)) =
          2 * m * elimCount Cm (m * nJ) / Real.exp (L ^ τ) * #box := by ring
      calc (#(univ.biUnion LTp ∪ CT) : ℝ)
          ≤ (2 * m * elimCount Cm (m * nJ) / Real.exp (L ^ τ) +
              Real.exp (-(L ^ (τ / 8)) / 2)) * #box := by
            linarith only [hu, e1, hCTc, h7]
        _ ≤ η * #box := mul_le_mul_of_nonneg_right hηt hbx
    · intro y hy hyE hbad
      have hyL : ∀ p : 𝒞 × Bool, y ∉ LTp p := fun p h =>
        hyE (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _, h⟩))
      have hzy : shortPart Lg y ∈ Zs := by
        rw [hZs]; exact Finset.mem_image_of_mem (shortPart Lg) hy
      have hbadz := (badDisp_shortPart β Lg hg t y).2 hbad
      refine ⟨fun C bb => ?_, ?_⟩
      · have hG := hbadT bb _ hzy hbadz
        have hG' := not_mem_line_of_not_mem (C := (C : CmpIdx r → k))
          (w := fun j => c₁.π (Pi.single (bb, Sum.inl j) 1)) hj₁ rfl (heb bb) hG
        exact hLTp (C, bb) y hy (hyL (C, bb)) hG'
      · by_contra h
        exact hyE (Finset.mem_union_right _ (hCT y hy h))
  -- the scalars of Section 21.1 and the multipliers of (21.5)
  set cf : 𝒞 → Bool → (Fin r → ℤ) → (Fin r → ℤ) → (Lg → ℤ) → (Lg → ℤ) → k :=
    fun C bb z z' yl xl => Classical.epsilon fun c : k => ∀ a,
      (affForm (formConst TT c₂.D hTTint false true z') (formCoeff TT c₂.D hTTint false Lg) yl a :
          k) =
        c * affForm (formConst (TS C) (DC C * c₂.D) (hTSint C) bb false z)
          (formCoeff (TS C) (DC C * c₂.D) (hTSint C) bb Lg) xl a with hcf
  set Λc : 𝒞 → Bool → (Fin r → ℤ) → (Fin r → ℤ) → Finset k := fun C bb z z' =>
    ((GT z' ×ˢ GS (C, bb, z)).filter fun p => ∃ c : k, ∀ a,
      (affForm (formConst TT c₂.D hTTint false true z') (formCoeff TT c₂.D hTTint false Lg) p.1 a :
          k) =
        c * affForm (formConst (TS C) (DC C * c₂.D) (hTSint C) bb false z)
          (formCoeff (TS C) (DC C * c₂.D) (hTSint C) bb Lg) p.2 a).image
      fun p => cf C bb z z' p.1 p.2 with hΛc
  have hΛcard : ∀ C : 𝒞, ∀ bb, ∀ z ∈ Zs, BadDisp β Lg hg s z → ∀ z' ∈ Zs,
      BadDisp β Lg hg t z' → (#(Λc C bb z z') : ℝ) ≤ Real.exp (9 * L ^ τ) := by
    intro C bb z hz hbz z' hz' hbz'
    obtain ⟨hnv, hct⟩ := hGT2 z' ⟨hz', hbz'⟩
    obtain ⟨-, hcs⟩ := hGS2 (C, bb, z) ⟨hz, hbz⟩
    refine hL₂ L hL2 k Lg Lg (CmpIdx r × CmpIdx r) _ _ (fun j : Lg => 2 * M j) _ _
      (fun j : Lg => 2 * M j) hdk hcardLg hcardLg (hbT0 z' hz') hbT1 (hbS0 C bb z hz) (hbS1 C bb)
      hwhi hwhi (GT z') (hGT1 z').1 (GS (C, bb, z)) (hGS1 (C, bb, z)).1 hnv hct hcs _ ?_
    intro c hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hc
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨p.1, hp.1.1, p.2, hp.1.2, Classical.epsilon_spec hp.2⟩
  set ZS := Zs.filter (BadDisp β Lg hg s) with hZS
  set ZT := Zs.filter (BadDisp β Lg hg t) with hZT
  set Λ : Finset K := ((univ : Finset (𝒞 × Bool)) ×ˢ (ZS ×ˢ ZT)).biUnion fun q =>
    (Λc q.1.1 q.1.2 q.2.1 q.2.2).image fun c =>
      algebraMap k K (c * DC q.1.1) * linEval α (q.1.1 : CmpIdx r → k) with hΛ
  have hΛmax' : (#Λ : ℝ) ≤ Λmax := by
    have h1 : #Λ ≤ ∑ q ∈ (univ : Finset (𝒞 × Bool)) ×ˢ (ZS ×ˢ ZT),
        #((Λc q.1.1 q.1.2 q.2.1 q.2.2).image fun c =>
          algebraMap k K (c * DC q.1.1) * linEval α (q.1.1 : CmpIdx r → k)) := card_biUnion_le
    have h2 : ∀ q ∈ (univ : Finset (𝒞 × Bool)) ×ˢ (ZS ×ˢ ZT),
        (#((Λc q.1.1 q.1.2 q.2.1 q.2.2).image fun c =>
          algebraMap k K (c * DC q.1.1) * linEval α (q.1.1 : CmpIdx r → k)) : ℝ) ≤
          Real.exp (9 * L ^ τ) := by
      intro q hq
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hq
      exact (Nat.cast_le.2 Finset.card_image_le).trans
        (hΛcard q.1.1 q.1.2 q.2.1 hq.2.1.1 hq.2.1.2 q.2.2 hq.2.2.1 hq.2.2.2)
    have hP0 : 0 ≤ ∏ j ∈ univ.filter (· ∉ Lg), (4 * M j + 1 : ℝ) :=
      Finset.prod_nonneg fun j _ => by positivity
    have hZS' : (#ZS : ℝ) ≤ ∏ j ∈ univ.filter (· ∉ Lg), (4 * M j + 1 : ℝ) :=
      (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans (card_image_shortPart_le M Lg)
    have hZT' : (#ZT : ℝ) ≤ ∏ j ∈ univ.filter (· ∉ Lg), (4 * M j + 1 : ℝ) :=
      (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans (card_image_shortPart_le M Lg)
    have h3 : (#((univ : Finset (𝒞 × Bool)) ×ˢ (ZS ×ˢ ZT)) : ℝ) ≤
        2 * (m * elimCount Cm (m * nJ)) * (∏ j ∈ univ.filter (· ∉ Lg), (4 * M j + 1 : ℝ)) ^ 2 := by
      rw [Finset.card_product, Finset.card_product, Finset.card_univ, Nat.cast_mul, Nat.cast_mul]
      rw [sq]
      exact mul_le_mul h𝒞2 (mul_le_mul hZS' hZT' (Nat.cast_nonneg _) hP0)
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by unfold elimCount; positivity)
    calc (#Λ : ℝ) ≤ ∑ q ∈ (univ : Finset (𝒞 × Bool)) ×ˢ (ZS ×ˢ ZT),
          (#((Λc q.1.1 q.1.2 q.2.1 q.2.2).image fun c =>
            algebraMap k K (c * DC q.1.1) * linEval α (q.1.1 : CmpIdx r → k)) : ℝ) := by
          exact_mod_cast h1
      _ ≤ ∑ q ∈ (univ : Finset (𝒞 × Bool)) ×ˢ (ZS ×ˢ ZT), Real.exp (9 * L ^ τ) :=
          Finset.sum_le_sum h2
      _ = #((univ : Finset (𝒞 × Bool)) ×ˢ (ZS ×ˢ ZT)) * Real.exp (9 * L ^ τ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (m * elimCount Cm (m * nJ)) * (∏ j ∈ univ.filter (· ∉ Lg), (4 * M j + 1 : ℝ)) ^ 2 *
            Real.exp (9 * L ^ τ) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ ≤ Λmax := by linarith only [hΛmax]
  -- the assembly for one pair `(x, y)`
  obtain ⟨Es, hEs1, hEs2⟩ := hEs
  obtain ⟨Et, hEt1, hEt2⟩ := hEt
  refine ⟨Es, Et, hEs1, hEt1, Λ, hΛmax', ?_⟩
  intro x hx hxE y hy hyE hbx hby hxy
  obtain ⟨hxl, hxX, hxG⟩ := hEs2 x hx hxE hbx
  obtain ⟨hyl, hyG⟩ := hEt2 y hy hyE hby
  -- the source classes as `x_{j₁} e + a` and `x_{j₁} e + b`
  have hva : c₁.π (icast (dispInt false false x)) =
      (x j₁ : k) • e + c₁.π (icast (dispInt false false (Function.update x j₁ 0))) := by
    conv_lhs => rw [dispInt_update false false x j₁]
    rw [icast_add, icast_smul, map_add, map_smul, icast_single, add_comm]
  have hvb : c₁.π (icast (dispInt true false x)) =
      (x j₁ : k) • e + c₁.π (icast (dispInt true false (Function.update x j₁ 0))) := by
    conv_lhs => rw [dispInt_update true false x j₁]
    rw [icast_add, icast_smul, map_add, map_smul, icast_single, he_conj, add_comm]
  have hA : Function.update x j₁ 0 ∈ box ∧
      (∀ ρ : k, ρ • e + c₁.π (icast (dispInt false false (Function.update x j₁ 0))) ≠ 0) ∧
      (∀ ρ : k, ρ • e + c₁.π (icast (dispInt true false (Function.update x j₁ 0))) ≠ 0) := by
    refine ⟨hupd x hx, fun ρ h0 => hxl false ?_, fun ρ h0 => hxl true ?_⟩
    · rw [hva]
      have ha : c₁.π (icast (dispInt false false (Function.update x j₁ 0))) = (-ρ) • e := by
        rw [neg_smul]; exact (neg_eq_of_add_eq_zero_right h0).symm
      rw [ha, ← add_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)
    · rw [hvb]
      have ha : c₁.π (icast (dispInt true false (Function.update x j₁ 0))) = (-ρ) • e := by
        rw [neg_smul]; exact (neg_eq_of_add_eq_zero_right h0).symm
      rw [ha, ← add_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)
  have hP := hXcF2 _ hA
  -- the product relation (Section 21.3)
  have hev : ∀ (b₀ : Bool) (z : Fin r → ℤ),
      linEval α (icast (dispInt false b₀ z) : CmpIdx r → k) = disp β s t b₀ z :=
    fun b₀ z => linEval_dispInt_false cj β s t b₀ z
  have hevc : ∀ (b₀ : Bool) (z : Fin r → ℤ),
      linEval α (icast (dispInt true b₀ z) : CmpIdx r → k) = cj (disp β s t b₀ z) :=
    fun b₀ z => linEval_dispInt_true cj β s t b₀ z
  have hb1 : ∀ (b b₀ : Bool) (z : Fin r → ℤ), z ∈ box → ∀ i,
      |(dispInt b b₀ z i : ℝ)| ≤ 1 + S₁ := by
    intro b b₀ z hz i
    have h1 := Finset.single_le_sum (f := fun i => |(dispInt b b₀ z i : ℝ)|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    rw [sum_abs_dispInt] at h1
    linarith only [h1, hxS z hz]
  have hrel : c₂.π (tens (c₁.π (icast (dispInt false true y)))
      (c₁.π (icast (dispInt true true y)))) =
      c₂.π (tens ((x j₁ : k) • e + c₁.π (icast (dispInt false false (Function.update x j₁ 0))))
        ((x j₁ : k) • e + c₁.π (icast (dispInt true false (Function.update x j₁ 0))))) := by
    rw [← hva, ← hvb]
    refine proj_tens_icast_eq c₁ c₂ ?_ fun i i' => ?_
    · rw [hev, hevc, hev, hevc]; exact hxy.symm
    · have h1 := hb1 false true y hy i
      have h2 := hb1 true true y hy i'
      have h3 := hb1 false false x hx i
      have h4 := hb1 true false x hx i'
      calc _ ≤ |(dispInt false true y i : ℝ) * dispInt true true y i'| +
            |(dispInt false false x i : ℝ) * dispInt true false x i'| := abs_sub _ _
        _ = |(dispInt false true y i : ℝ)| * |(dispInt true true y i' : ℝ)| +
            |(dispInt false false x i : ℝ)| * |(dispInt true false x i' : ℝ)| := by
          rw [abs_mul, abs_mul]
        _ ≤ (1 + S₁) * (1 + S₁) + (1 + S₁) * (1 + S₁) := by gcongr
        _ = 2 * (1 + S₁) ^ 2 := by ring
        _ ≤ Real.exp h := N3
  -- Lemma 20.1 along the coordinate `j₁`
  have hxj : |x j₁| ≤ ((2 * M j₁ : ℕ) : ℤ) := by
    have := mem_intBox.1 hx j₁
    exact_mod_cast this
  rcases hP (x j₁) hxj hxX _ _ (c₁.supp _) (c₁.supp _) hrel with
    ⟨C, hC, l, hl⟩ | ⟨C, hC, l, hl⟩ | ⟨C, hC, l, hl0, v, hv, hlev, hM⟩
  · exfalso
    apply hyl ⟨C, hC⟩ false
    rw [hl]
    exact Submodule.smul_mem _ l (Submodule.mem_span_singleton_self C)
  · exfalso
    apply hyl ⟨C, hC⟩ true
    rw [hl]
    exact Submodule.smul_mem _ l (Submodule.mem_span_singleton_self C)
  -- the third case: the multiplier of (21.5)
  obtain ⟨bb, hvbb⟩ : ∃ bb : Bool, v = c₁.π (icast (dispInt bb false x)) := by
    rcases hv with hv | hv
    · exact ⟨false, hv.trans hva.symm⟩
    · exact ⟨true, hv.trans hvb.symm⟩
  subst hvbb
  have hzx : shortPart Lg x ∈ Zs := by
    rw [hZs]; exact Finset.mem_image_of_mem (shortPart Lg) hx
  have hzy : shortPart Lg y ∈ Zs := by
    rw [hZs]; exact Finset.mem_image_of_mem (shortPart Lg) hy
  have hbzx := (badDisp_shortPart β Lg hg s x).2 hbx
  have hbzy := (badDisp_shortPart β Lg hg t y).2 hby
  have hDC0 : (DC C : k) ≠ 0 := Nat.cast_ne_zero.2 (by have := hDC1 C hC; omega)
  set FTy := affForm (formConst TT c₂.D hTTint false true (shortPart Lg y))
    (formCoeff TT c₂.D hTTint false Lg) (longPart Lg y) with hFTy
  set FSx := affForm (formConst (TS (⟨C, hC⟩ : 𝒞)) (DC C * c₂.D) (hTSint ⟨C, hC⟩) bb false
    (shortPart Lg x)) (formCoeff (TS (⟨C, hC⟩ : 𝒞)) (DC C * c₂.D) (hTSint ⟨C, hC⟩) bb Lg)
    (longPart Lg x) with hFSx
  have hFT : ∀ a, (FTy a : k) =
      (c₂.D : k) * c₂.π (tens e (c₁.π (icast (dispInt false true y)))) a :=
    fun a => affForm_tgt c₁ c₂ i₁ TT (fun i' => rfl) hTTint false true Lg y a
  have hFS : ∀ a, (FSx a : k) =
      ((DC C * c₂.D : ℕ) : k) * c₂.π (tens C (c₁.π (icast (dispInt bb false x)))) a :=
    fun a => affForm_src c₁ c₂ (h𝒞 C hC).1 (TS (⟨C, hC⟩ : 𝒞)) (fun i' => rfl) (DC C * c₂.D)
      (hTSint ⟨C, hC⟩) bb false Lg x a
  have hscal : ∀ a, (FTy a : k) = (l / (DC C : k)) * FSx a := by
    intro a
    rw [hFT, hFS, hM, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
  obtain ⟨a₀, ha₀⟩ : ∃ a, FTy a ≠ 0 :=
    Function.ne_iff.1 ((hGT2 (shortPart Lg y) ⟨hzy, hbzy⟩).1 (longPart Lg y) hyG)
  have ha₀' : (FTy a₀ : k) ≠ 0 := fun h => ha₀ (RingOfIntegers.coe_eq_zero_iff.1 h)
  set c' := cf ⟨C, hC⟩ bb (shortPart Lg x) (shortPart Lg y) (longPart Lg y) (longPart Lg x)
    with hc'_def
  have hc'mem : c' ∈ Λc ⟨C, hC⟩ bb (shortPart Lg x) (shortPart Lg y) :=
    Finset.mem_image.2 ⟨(longPart Lg y, longPart Lg x), Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨hyG, hxG ⟨C, hC⟩ bb⟩, ⟨_, hscal⟩⟩, rfl⟩
  have hc' : ∀ a, (FTy a : k) = c' * FSx a :=
    Classical.epsilon_spec (p := fun c : k => ∀ a, (FTy a : k) = c * FSx a) ⟨_, hscal⟩
  have hceq : c' = l / (DC C : k) := by
    have h1 := hc' a₀
    have h2 := hscal a₀
    have hS0 : (FSx a₀ : k) ≠ 0 := fun h0 => ha₀' (by rw [h2, h0, mul_zero])
    exact mul_right_cancel₀ hS0 (h1.symm.trans h2)
  have hl' : c' * (DC C : k) = l := by rw [hceq]; field_simp
  refine ⟨algebraMap k K (c' * DC C) * linEval α C, ?_, ?_⟩
  · refine Finset.mem_biUnion.2 ⟨((⟨C, hC⟩, bb), (shortPart Lg x, shortPart Lg y)), ?_,
      Finset.mem_image.2 ⟨c', hc'mem, rfl⟩⟩
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨hzx, hbzx⟩, Finset.mem_filter.2 ⟨hzy, hbzy⟩⟩⟩
  · have hL : disp β s t true y = algebraMap k K l *
        (linEval α C * linEval α (c₁.π (icast (dispInt bb false x)))) := by
      rw [← Algebra.smul_def, ← hlev, linEval_proj, hev]
    rw [linEval_proj] at hL
    rw [hl']
    cases bb
    · left; rw [hL, hev]; ring
    · right; rw [hL, hevc]; ring

end ArithmeticRigidity.AssertionB
