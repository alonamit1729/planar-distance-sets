/-
Section 22.5 of Price's manuscript (Hexagon 2612.03581v1): the sum over the pairs of offsets,
and the bound `n exp(−R^0.18)` for the exceptional pairs.

"For fixed offsets `s, t ∈ A − A`, consider

  `w = t + αy = u(s + αx) = uv`,  `v, w ∈ U ∖ {0}`,   (22.6)

with `|x_i|, |y_i| ≤ 4M_i` integral, for all middle rotations satisfying (22.3). [...] If just
one rotation occurs, the number of possible `v`'s is at most `n exp(O(R^0.01) − cF₀/d)` [...].
If two distinct rotations `u₁, u₂` occur, take one witness `x⁽ʲ⁾, y⁽ʲ⁾` for each."

"For a two-witness offset pair put `z = ψ([c + x])`. We show that the number of distinct
pairs `u, v` in (22.6) for which

  `z ≠ 0` or `dim_E W₀ ≥ 2`   (22.8)

is `≤ n exp(−R^0.18)` for large `R`. The estimates will still give this bound after summing
over all offsets and including the one-rotation case. [...] This gives the required saving
since `d = R^{o(1)}`, even with the `e^{O(R^0.01)}` overhead from (22.1) and offset choices.
[...] The claimed bound follows in both cases and for the one-rotation cases of §22.4."

The counts for one two-witness pair of offsets are in `NonzeroProjection.lean` (`z ≠ 0`) and
`ZeroProjectionSum.lean` (`z = 0`, `dim_E W₀ ≥ 2`), and the count for one rotation is in
`Lifting.lean`. This file puts them together.

* `MotionSol α M U 𝒰 o u x y`: `(u, x, y)` is a solution of (22.6) for the offsets
  `o = (s, t)`, with `u` in the finite set `𝒰` of rotations.
* `IsLift α M U 𝒰 o c`: `c` is the vector of Section 22.4 for two solutions with distinct
  rotations. `liftOf`: one such vector for each pair of offsets that has one ("its fixed
  `c`"); `eval_eq_of_isLift`: `s = αc`.
* `Exceptional α M H Lg U 𝒰 c o p`: the pair `p = (u, v)` comes from a solution for the
  offsets `o`, and `u` is the only rotation that occurs for `o`, or `z = ψ([c + x]) ≠ 0`, or
  `dim_E W₀ ≥ 2`.
* `card_filter_smul_mem_le`: the count for one rotation, in the setting of Section 22.3.
* `card_exceptional_offset_le`: **one pair of offsets.** The exceptional pairs number at most
  the sum of the three bounds.
* `card_exceptional_le`: **the sum over the offsets.** For a finite set `𝒪` of pairs of
  offsets the pairs `(u, v)` that are exceptional for some `o ∈ 𝒪` number at most `#𝒪` times
  that sum.
* `card_exceptional_le_exp`: **the bound of the manuscript.** If `r ≤ R^0.01`,
  `|U| ≤ e^{R^0.005} n`, `∏_i (2M_i + 1) ≤ e^{R^0.01} n`, `#𝒪 ≤ e^{4R^0.01}`, the list of
  (22.3) has at most `e^{R^0.1}` members, `F₀ = R^0.2` and `224 [K:ℚ] ≤ R^0.02`, then the
  exceptional pairs number at most `n exp(−R^0.18)`.

In (22.1), `r + |log(|B|/n)| + log(2|A|) ≤ R^0.01` and `B` is proper, so
`∏_i (2M_i + 1) = |B| ≤ e^{R^0.01} n` and `|A − A|² ≤ e^{4R^0.01}`. "For large `R`" and
"`d = R^{o(1)}`" are here the one hypothesis `224 d ≤ R^0.02`. A pair `(u, v)` that is
exceptional for several pairs of offsets is counted once.
-/
import ArithmeticRigidity.AssertionB.ZeroProjectionSum

open Finset Module NumberField
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

section Solutions

variable {E K ι : Type*} [Field E] [Field K] [Algebra E K] [DecidableEq ι]

/-- A solution of the motion equation (22.6) for the offsets `o = (s, t)`: a rotation `u` of
the set `𝒰` and integer vectors `|x_i|, |y_i| ≤ 4M_i` with `t + αy = u(s + αx)`, where
`v = s + αx` and `w = t + αy` lie in `U` and `v ≠ 0`. -/
def MotionSol (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) (U : Finset K) (𝒰 : Finset E) (o : K × K)
    (u : E) (x y : ι → ℤ) : Prop :=
  u ∈ 𝒰 ∧ (∀ i, |x i| ≤ 4 * M i) ∧ (∀ i, |y i| ≤ 4 * M i) ∧
    o.2 + α (intVec E y) = u • (o.1 + α (intVec E x)) ∧
    o.1 + α (intVec E x) ∈ U ∧ o.2 + α (intVec E y) ∈ U ∧ o.1 + α (intVec E x) ≠ 0

/-- `c` is the vector of Section 22.4 for two solutions of (22.6) with the offsets `o` and
distinct rotations ("take one witness for each"). -/
def IsLift (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) (U : Finset K) (𝒰 : Finset E) (o : K × K)
    (c : ι → E) : Prop :=
  ∃ u₁ u₂ : E, ∃ x₁ y₁ x₂ y₂ : ι → ℤ, u₁ ≠ u₂ ∧ MotionSol α M U 𝒰 o u₁ x₁ y₁ ∧
    MotionSol α M U 𝒰 o u₂ x₂ y₂ ∧
    c = liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂)

/-- The pair `p = (u, v)` of a rotation and a source displacement is *exceptional* for the
offsets `o` and the vector `c`: it comes from a solution `(u, x, y)` of (22.6) with
`v = s + αx`, and either `u` is the only rotation that occurs for these offsets, or the
class `z = ψ([c + x])` is not zero, or `dim_E W₀ ≥ 2`. For a two-witness offset pair with its
vector `c` the last two are condition (22.8). -/
def Exceptional (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) (H : ℝ) (Lg : Set ι) (U : Finset K)
    (𝒰 : Finset E) (c : ι → E) (o : K × K) (p : E × K) : Prop :=
  ∃ x y : ι → ℤ, MotionSol α M U 𝒰 o p.1 x y ∧ o.1 + α (intVec E x) = p.2 ∧
    ((∀ u' : E, ∀ x' y' : ι → ℤ, MotionSol α M U 𝒰 o u' x' y' → u' = p.1) ∨
      projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk (c + intVec E x)) ≠ 0 ∨
      2 ≤ finrank E (longSpan α (fun i => (M i : ℝ)) H Lg))

open Classical in
/-- "Its fixed `c`": for offsets with two witnesses, the vector `c` of Section 22.4 for one
choice of the two witnesses, and `0` for other offsets. -/
noncomputable def liftOf (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) (U : Finset K) (𝒰 : Finset E)
    (o : K × K) : ι → E :=
  if h : ∃ c, IsLift α M U 𝒰 o c then h.choose else 0

omit [DecidableEq ι] in
/-- For offsets with two witnesses, `liftOf` is the vector of two witnesses. -/
theorem isLift_liftOf {α : (ι → E) →ₗ[E] K} {M : ι → ℕ} {U : Finset K} {𝒰 : Finset E}
    {o : K × K} (h : ∃ c, IsLift α M U 𝒰 o c) : IsLift α M U 𝒰 o (liftOf α M U 𝒰 o) := by
  unfold liftOf
  split
  · rename_i h'
    exact h'.choose_spec
  · rename_i h'
    exact absurd h h'

omit [DecidableEq ι] in
/-- "Then `s = αc`": the vector `c` of two witnesses evaluates to the first offset. -/
theorem eval_eq_of_isLift {α : (ι → E) →ₗ[E] K} {M : ι → ℕ} {U : Finset K} {𝒰 : Finset E}
    {o : K × K} {c : ι → E} (h : IsLift α M U 𝒰 o c) : o.1 = α c := by
  obtain ⟨u₁, u₂, x₁, y₁, x₂, y₂, h12, hs₁, hs₂, rfl⟩ := h
  exact (offsets_eq_of_witnesses α h12 hs₁.2.2.2.1 hs₂.2.2.2.1).1

/-- The integer vector `n e_i`, read in `E^r`, is `n` times the standard vector `e_i`. -/
theorem intVec_single_int (i : ι) (n : ℤ) :
    intVec E (Pi.single i n) = (n : E) • (Pi.single i 1 : ι → E) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [intVec]
  · simp [intVec, Pi.single_eq_of_ne hj]

end Solutions

section OneRotation

variable {E K ι : Type*} [Field E] [Field K] [NumberField K] [Algebra E K]
  [DecidableEq K] [DecidableEq ι]

/-- **Section 22.4, one rotation**, in the setting of Section 22.3: the progression lies in
`2U`, and one index `i₀` has `α e_{i₀} ≠ 0` and `M_{i₀} ≥ e^{R⁸}`. For `u ≠ 0` in `E` of
height at least `F₀`, `F₀ ≤ R⁸`, at most `n exp(11κ − F₀/(14d))` elements `v ∈ U` have
`uv ∈ U`. -/
theorem card_filter_smul_mem_le (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) {R F₀ κ : ℝ} {i₀ : ι}
    (hα : α (Pi.single i₀ 1) ≠ 0) (hlong : Real.exp (R ^ 8) ≤ M i₀) (hF : F₀ ≤ R ^ 8)
    (P : Finset K) (hκ1 : 1 ≤ κ) (hκ : (#(P - P) : ℝ) ≤ Real.exp κ * #P)
    (hB : ∀ x : ι → ℤ, (∀ i, |x i| ≤ M i) → α (intVec E x) ∈ (P - P) + (P - P))
    {u : E} (hu : u ≠ 0) (hFu : F₀ ≤ rotHeight K (algebraMap E K u)) :
    (#((P - P).filter (fun v => u • v ∈ P - P)) : ℝ) ≤
      #P * Real.exp (11 * κ - F₀ / (14 * finrank ℚ K)) := by
  have hu' : algebraMap E K u ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact hu
  have hMpos : (0 : ℝ) < M i₀ := lt_of_lt_of_le (Real.exp_pos _) hlong
  have hNF : F₀ ≤ Real.log ((2 * M i₀ + 1 : ℕ) : ℝ) := by
    have h1 : Real.log (Real.exp (R ^ 8)) ≤ Real.log ((2 * M i₀ + 1 : ℕ) : ℝ) := by
      apply Real.log_le_log (Real.exp_pos _)
      push_cast
      linarith
    rw [Real.log_exp] at h1
    linarith
  have hprog : ∀ k < 2 * M i₀ + 1,
      -(M i₀ : K) * α (Pi.single i₀ 1) + (k : K) * α (Pi.single i₀ 1) ∈ (P - P) + (P - P) := by
    intro k hk
    have hx : ∀ j, |(Pi.single i₀ ((k : ℤ) - M i₀) : ι → ℤ) j| ≤ M j := by
      intro j
      by_cases hj : j = i₀
      · subst hj
        rw [Pi.single_eq_same, abs_le]
        constructor <;> omega
      · rw [Pi.single_eq_of_ne hj]
        simp
    have h := hB _ hx
    rw [intVec_single_int, map_smul, Algebra.smul_def] at h
    have e : algebraMap E K (((k : ℤ) - (M i₀ : ℤ) : ℤ) : E) = -(M i₀ : K) + (k : K) := by
      push_cast
      ring
    rw [e] at h
    have e2 : -(M i₀ : K) * α (Pi.single i₀ 1) + (k : K) * α (Pi.single i₀ 1) =
        (-(M i₀ : K) + (k : K)) * α (Pi.single i₀ 1) := by ring
    rw [e2]
    exact h
  have hmain := card_filter_mul_mem_le_of_height (P := P) hu' (N := 2 * M i₀ + 1) hκ1 hκ hα
    (by omega) hprog hFu hNF
  simpa only [Algebra.smul_def] using hmain

end OneRotation

/-! ### One pair of offsets -/

section Count

variable {E K ι : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
  [DecidableEq K] [Fintype ι] [DecidableEq ι]

open Classical in
/-- **Sections 22.4 and 22.5 for one pair of offsets.** The exceptional pairs `(u, v)` for
the offsets `o` number at most the sum of the three bounds: the one for a single rotation
(Section 22.4), the one for a nonzero class `z` and the one for `z = 0`, `dim_E W₀ ≥ 2`
(Section 22.5). Here `c` is the vector of Section 22.4 for two witnesses, if the offsets
have two witnesses. -/
theorem card_exceptional_offset_le (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) {R H F₀ κ : ℝ}
    {d : ℕ} (Lg : Set ι) (hd : finrank ℚ E ≤ d) (hr : 2 * ((Fintype.card ι : ℝ) * d) ≤ R)
    (hR : 8 * (d : ℝ) ≤ R) (hH1 : Real.exp (R ^ 5) ≤ H) (hH2 : H ≤ Real.exp (2 * R ^ 5))
    (hshort : ∀ i, i ∉ Lg → (M i : ℝ) ≤ Real.exp (R ^ 8))
    (hlong : ∀ i, i ∈ Lg → Real.exp (R ^ 8) ≤ M i) {i₀ : ι} (hi₀ : i₀ ∈ Lg)
    (hα : α (Pi.single i₀ 1) ≠ 0) (hF : F₀ ≤ R ^ 8) (P : Finset K) (hκ1 : 1 ≤ κ)
    (hκ : (#(P - P) : ℝ) ≤ Real.exp κ * #P)
    (hB : ∀ x : ι → ℤ, (∀ i, |x i| ≤ M i) → α (intVec E x) ∈ (P - P) + (P - P))
    (τ : E ≃+* E) (T : Finset K) (𝒰 : Finset E)
    (h𝒰 : ∀ u ∈ 𝒰, u * τ u = 1 ∧ F₀ ≤ rotHeight K (algebraMap E K u) ∧
      rotHeight K (algebraMap E K u) ≤ R ^ 2 ∧ ∃ w ∈ T,
        SameOrdersUpTo K (R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊)) (algebraMap E K u) w)
    (o : K × K) (c : ι → E)
    (hc : (∃ c', IsLift α M (P - P) 𝒰 o c') → IsLift α M (P - P) 𝒰 o c)
    (Prs : Finset (E × K)) (hPrs : ∀ p ∈ Prs, Exceptional α M H Lg (P - P) 𝒰 c o p) :
    (#Prs : ℝ) ≤ #P * Real.exp (11 * κ - F₀ / (14 * finrank ℚ K)) +
      (9 ^ Fintype.card ι * #((intBox M).image (evInt α)) *
          Real.exp (18 * Fintype.card ι - F₀ / (28 * finrank ℚ K)) *
          ((2 * R ^ 2 + 2) ^ finrank ℚ E * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) *
            (Real.exp 1 * #T)) +
        8 ^ Fintype.card ι * (∏ i, (2 * (M i : ℝ) + 1)) *
          Real.exp (9 / 2 * Fintype.card ι - F₀ / (112 * finrank ℚ K)) *
          ((2 * R ^ 2 + 2) ^ finrank ℚ E * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) *
            (4 * (Real.exp 1 * #T)))) := by
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℝ, N₀ = #P * Real.exp (11 * κ - F₀ / (14 * finrank ℚ K)) :=
    ⟨_, rfl⟩
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℝ, N₁ = 9 ^ Fintype.card ι * #((intBox M).image (evInt α)) *
      Real.exp (18 * Fintype.card ι - F₀ / (28 * finrank ℚ K)) *
      ((2 * R ^ 2 + 2) ^ finrank ℚ E * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) *
        (Real.exp 1 * #T)) := ⟨_, rfl⟩
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℝ, N₂ = 8 ^ Fintype.card ι * (∏ i, (2 * (M i : ℝ) + 1)) *
      Real.exp (9 / 2 * Fintype.card ι - F₀ / (112 * finrank ℚ K)) *
      ((2 * R ^ 2 + 2) ^ finrank ℚ E * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) *
        (4 * (Real.exp 1 * #T))) := ⟨_, rfl⟩
  rw [← hN₀, ← hN₁, ← hN₂]
  have hN₀0 : 0 ≤ N₀ := by rw [hN₀]; positivity
  have hN₁0 : 0 ≤ N₁ := by rw [hN₁]; positivity
  have hN₂0 : 0 ≤ N₂ := by rw [hN₂]; positivity
  by_cases hex : ∃ c', IsLift α M (P - P) 𝒰 o c'
  · -- two witnesses: the two exceptional counts
    obtain ⟨u₁, u₂, x₁, y₁, x₂, y₂, h12, hs₁, hs₂, rfl⟩ := hc hex
    have hu₁ := (h𝒰 u₁ hs₁.1).2.2.1
    have hu₂ := (h𝒰 u₂ hs₂.1).2.2.1
    have hmem : ∀ p ∈ Prs, ∀ x y : ι → ℤ, MotionSol α M (P - P) 𝒰 o p.1 x y →
        o.1 + α (intVec E x) = p.2 → p.2 ∈ sourcesProj α M H Lg
          (liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂)) o.1 o.2 p.1
          (projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk
            (liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂) +
              intVec E x))) := fun p _ x y hsol hv =>
      mem_sourcesProj.2 ⟨x, y, hsol.2.1, hsol.2.2.1, rfl, hsol.2.2.2.1, hv⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : E × K → Prop, Q = fun p => ∃ z, z ≠ 0 ∧ p.2 ∈ sourcesProj α M H Lg
        (liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂)) o.1 o.2 p.1 z :=
      ⟨_, rfl⟩
    have h1 : (#(Prs.filter Q) : ℝ) ≤ N₁ := by
      rw [hN₁]
      refine card_pairs_nonzero_le α M (F₀ := F₀) hd hr hR hH1 hH2 hshort hi₀ hα
        (hlong i₀ hi₀) h12 hu₁ hu₂ hs₁.2.1 hs₁.2.2.1 hs₂.2.1 hs₂.2.2.1 hs₁.2.2.2.1
        hs₂.2.2.2.1 τ T 𝒰 h𝒰 (Prs.filter Q) ?_
      intro p hp
      obtain ⟨hpP, hpQ⟩ := Finset.mem_filter.1 hp
      obtain ⟨x, y, hsol, -, -⟩ := hPrs p hpP
      rw [hQ] at hpQ
      exact ⟨hsol.1, hpQ⟩
    have h2 : (#(Prs.filter fun p => ¬Q p) : ℝ) ≤ N₂ := by
      have key : ∀ p ∈ Prs.filter fun p => ¬Q p, p.1 ∈ 𝒰 ∧ p.2 ∈ sourcesProj α M H Lg
          (liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂)) o.1 o.2 p.1 0 ∧
          2 ≤ finrank E (longSpan α (fun i => (M i : ℝ)) H Lg) := by
        intro p hp
        obtain ⟨hpP, hpQ⟩ := Finset.mem_filter.1 hp
        obtain ⟨x, y, hsol, hv, hexc⟩ := hPrs p hpP
        have hin := hmem p hpP x y hsol hv
        have hz : projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk
            (liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂) +
              intVec E x)) = 0 := by
          by_contra hz
          apply hpQ
          rw [hQ]
          exact ⟨_, hz, hin⟩
        rw [hz] at hin
        refine ⟨hsol.1, hin, ?_⟩
        rcases hexc with h | h | h
        · exact absurd ((h u₁ x₁ y₁ hs₁).trans (h u₂ x₂ y₂ hs₂).symm) h12
        · exact absurd hz h
        · exact h
      rcases (Prs.filter fun p => ¬Q p).eq_empty_or_nonempty with he | ⟨p₀, hp₀⟩
      · rw [he, Finset.card_empty, Nat.cast_zero]
        exact hN₂0
      · rw [hN₂]
        exact card_pairs_zero_le α M (F₀ := F₀) Lg hd hr hR hH1 hH2 hshort hlong
          (key p₀ hp₀).2.2 h12 hu₁ hu₂ hs₁.2.1 hs₁.2.2.1 hs₂.2.1 hs₂.2.2.1 hs₁.2.2.2.1
          hs₂.2.2.2.1 τ T 𝒰 h𝒰 _ fun p hp => ⟨(key p hp).1, (key p hp).2.1⟩
    have hsplit : #(Prs.filter Q) + #(Prs.filter fun p => ¬Q p) = #Prs :=
      Finset.card_filter_add_card_filter_not (s := Prs) Q
    have hsplit' : (#Prs : ℝ) = #(Prs.filter Q) + #(Prs.filter fun p => ¬Q p) := by
      exact_mod_cast hsplit.symm
    rw [hsplit']
    linarith
  · -- one rotation
    have hone : ∀ p ∈ Prs, ∀ q ∈ Prs, p.1 = q.1 := by
      intro p hp q hq
      obtain ⟨x, y, hsol, -, -⟩ := hPrs p hp
      obtain ⟨x', y', hsol', -, -⟩ := hPrs q hq
      by_contra hne
      exact hex ⟨_, p.1, q.1, x, y, x', y', hne, hsol, hsol', rfl⟩
    rcases Prs.eq_empty_or_nonempty with he | ⟨p₀, hp₀⟩
    · rw [he, Finset.card_empty, Nat.cast_zero]
      positivity
    · obtain ⟨x₀, y₀, hsol₀, -, -⟩ := hPrs p₀ hp₀
      obtain ⟨hτ, hFu, -, -⟩ := h𝒰 p₀.1 hsol₀.1
      have hu0 : p₀.1 ≠ 0 := by
        intro h
        rw [h, zero_mul] at hτ
        exact zero_ne_one hτ
      have hsub : Prs ⊆ ((P - P).filter fun v => p₀.1 • v ∈ P - P).image fun v => (p₀.1, v) := by
        intro p hp
        obtain ⟨x, y, hsol, hv, -⟩ := hPrs p hp
        refine Finset.mem_image.2 ⟨p.2, Finset.mem_filter.2 ⟨?_, ?_⟩, ?_⟩
        · rw [← hv]
          exact hsol.2.2.2.2.1
        · rw [← hv, hone p₀ hp₀ p hp, ← hsol.2.2.2.1]
          exact hsol.2.2.2.2.2.1
        · exact Prod.ext (hone p₀ hp₀ p hp) rfl
      have hcount := card_filter_smul_mem_le α M hα (hlong i₀ hi₀) hF P hκ1 hκ hB hu0 hFu
      have hle : (#Prs : ℝ) ≤ #((P - P).filter fun v => p₀.1 • v ∈ P - P) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [← hN₀] at hcount
      linarith

open Classical in
/-- **Section 22.5 of the manuscript, "summing over all offsets and including the
one-rotation case".** Let `𝒪` be a finite set of pairs of offsets, and for each of them let
`c o` be the vector of Section 22.4 for two witnesses, if there are two. Then the pairs
`(u, v)` that are exceptional for some pair of offsets number at most `#𝒪` times the sum of
the three bounds. -/
theorem card_exceptional_le (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) {R H F₀ κ : ℝ}
    {d : ℕ} (Lg : Set ι) (hd : finrank ℚ E ≤ d) (hr : 2 * ((Fintype.card ι : ℝ) * d) ≤ R)
    (hR : 8 * (d : ℝ) ≤ R) (hH1 : Real.exp (R ^ 5) ≤ H) (hH2 : H ≤ Real.exp (2 * R ^ 5))
    (hshort : ∀ i, i ∉ Lg → (M i : ℝ) ≤ Real.exp (R ^ 8))
    (hlong : ∀ i, i ∈ Lg → Real.exp (R ^ 8) ≤ M i) {i₀ : ι} (hi₀ : i₀ ∈ Lg)
    (hα : α (Pi.single i₀ 1) ≠ 0) (hF : F₀ ≤ R ^ 8) (P : Finset K) (hκ1 : 1 ≤ κ)
    (hκ : (#(P - P) : ℝ) ≤ Real.exp κ * #P)
    (hB : ∀ x : ι → ℤ, (∀ i, |x i| ≤ M i) → α (intVec E x) ∈ (P - P) + (P - P))
    (τ : E ≃+* E) (T : Finset K) (𝒰 : Finset E)
    (h𝒰 : ∀ u ∈ 𝒰, u * τ u = 1 ∧ F₀ ≤ rotHeight K (algebraMap E K u) ∧
      rotHeight K (algebraMap E K u) ≤ R ^ 2 ∧ ∃ w ∈ T,
        SameOrdersUpTo K (R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊)) (algebraMap E K u) w)
    (𝒪 : Finset (K × K)) (c : K × K → ι → E)
    (hc : ∀ o ∈ 𝒪, (∃ c', IsLift α M (P - P) 𝒰 o c') → IsLift α M (P - P) 𝒰 o (c o))
    (Prs : Finset (E × K))
    (hPrs : ∀ p ∈ Prs, ∃ o ∈ 𝒪, Exceptional α M H Lg (P - P) 𝒰 (c o) o p) :
    (#Prs : ℝ) ≤ #𝒪 * (#P * Real.exp (11 * κ - F₀ / (14 * finrank ℚ K)) +
      (9 ^ Fintype.card ι * #((intBox M).image (evInt α)) *
          Real.exp (18 * Fintype.card ι - F₀ / (28 * finrank ℚ K)) *
          ((2 * R ^ 2 + 2) ^ finrank ℚ E * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) *
            (Real.exp 1 * #T)) +
        8 ^ Fintype.card ι * (∏ i, (2 * (M i : ℝ) + 1)) *
          Real.exp (9 / 2 * Fintype.card ι - F₀ / (112 * finrank ℚ K)) *
          ((2 * R ^ 2 + 2) ^ finrank ℚ E * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) *
            (4 * (Real.exp 1 * #T))))) := by
  have hsub : Prs ⊆ 𝒪.biUnion fun o =>
      Prs.filter fun p => Exceptional α M H Lg (P - P) 𝒰 (c o) o p := by
    intro p hp
    obtain ⟨o, ho, hexc⟩ := hPrs p hp
    exact Finset.mem_biUnion.2 ⟨o, ho, Finset.mem_filter.2 ⟨hp, hexc⟩⟩
  have hcard : (#Prs : ℝ) ≤
      ∑ o ∈ 𝒪, (#(Prs.filter fun p => Exceptional α M H Lg (P - P) 𝒰 (c o) o p) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine hcard.trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun o ho => ?_
  exact card_exceptional_offset_le α M Lg hd hr hR hH1 hH2 hshort hlong hi₀ hα hF P hκ1 hκ hB
    τ T 𝒰 h𝒰 o (c o) (hc o ho) _ fun p hp => (Finset.mem_filter.1 hp).2

end Count

/-! ### The bound in the ranges of the manuscript -/

section Arithmetic

theorem nine_le_exp_three : (9 : ℝ) ≤ Real.exp 3 := by
  have he1 := Real.exp_one_gt_d9
  have h : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [h]
  calc (9 : ℝ) ≤ 2.7 ^ 3 := by norm_num
    _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3

theorem four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have he1 := Real.exp_one_gt_d9
  have h : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [h]
  calc (4 : ℝ) ≤ 2.7 ^ 2 := by norm_num
    _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2

/-- `C^r ≤ e^{3a}` for `C ≤ 9` and a natural number `r ≤ a`. -/
theorem pow_le_exp_three_mul {C a : ℝ} {r : ℕ} (hC0 : 0 ≤ C) (hC : C ≤ 9) (hr : (r : ℝ) ≤ a) :
    C ^ r ≤ Real.exp (3 * a) :=
  calc C ^ r ≤ Real.exp 3 ^ r := pow_le_pow_left₀ hC0 (hC.trans nine_le_exp_three) _
    _ = Real.exp ((r : ℝ) * 3) := (Real.exp_natCast_mul _ 3).symm
    _ ≤ Real.exp (3 * a) := Real.exp_le_exp.2 (by linarith)

/-- For `a ≥ 14`, a constant `C ≤ 14^(n−k)` times `a^k` is at most `a^n`. -/
theorem const_mul_pow_le_pow {a C : ℝ} {k n : ℕ} (ha : 14 ≤ a) (hkn : k ≤ n)
    (hC : C ≤ 14 ^ (n - k)) : C * a ^ k ≤ a ^ n := by
  have ha0 : (0 : ℝ) ≤ a := by linarith
  calc C * a ^ k ≤ 14 ^ (n - k) * a ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg ha0 k)
    _ ≤ a ^ (n - k) * a ^ k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha _) (pow_nonneg ha0 k)
    _ = a ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]

/-- The arithmetic of the saving: if `1 ≤ d ≤ a²/224` then
`27a + 300ad + 9d² + 5 + a^10 + a^18 ≤ a^20/(112 d)`. With `a = R^0.01` the right side is
`F₀/(112 d)`, `F₀ = R^0.2`, and `a^18 = R^0.18`. -/
theorem exceptional_saving_le {a d : ℝ} (hd1 : 1 ≤ d) (hda : 224 * d ≤ a ^ 2) (ha : 0 ≤ a) :
    27 * a + 300 * a * d + 9 * d ^ 2 + 5 + a ^ 10 + a ^ 18 ≤ a ^ 20 / (112 * d) := by
  have h14 : 14 ≤ a := by nlinarith
  have hd0 : 0 < d := by linarith
  have hda2 : d ≤ a ^ 2 := by linarith
  have e1 : 27 * a ≤ a ^ 10 := by
    have := const_mul_pow_le_pow (C := 27) (k := 1) (n := 10) h14 (by norm_num) (by norm_num)
    simpa using this
  have e2 : 300 * a * d ≤ a ^ 10 := by
    have h1 : a * d ≤ a * a ^ 2 := mul_le_mul_of_nonneg_left hda2 ha
    have := const_mul_pow_le_pow (C := 300) (k := 3) (n := 10) h14 (by norm_num) (by norm_num)
    linarith
  have e3 : 9 * d ^ 2 ≤ a ^ 10 := by
    have h1 : d ^ 2 ≤ (a ^ 2) ^ 2 := pow_le_pow_left₀ hd0.le hda2 2
    have := const_mul_pow_le_pow (C := 9) (k := 4) (n := 10) h14 (by norm_num) (by norm_num)
    linarith
  have e4 : (5 : ℝ) ≤ a ^ 10 := by
    have := const_mul_pow_le_pow (C := 5) (k := 0) (n := 10) h14 (by norm_num) (by norm_num)
    simpa using this
  have e5 : 5 * a ^ 10 ≤ a ^ 18 :=
    const_mul_pow_le_pow (C := 5) (k := 10) (n := 18) h14 (by norm_num) (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  calc (27 * a + 300 * a * d + 9 * d ^ 2 + 5 + a ^ 10 + a ^ 18) * (112 * d)
      ≤ (2 * a ^ 18) * (112 * d) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
    _ = a ^ 18 * (224 * d) := by ring
    _ ≤ a ^ 18 * a ^ 2 := mul_le_mul_of_nonneg_left hda (pow_nonneg ha 18)
    _ = a ^ 20 := by ring

/-- `log(2R² + 2) ≤ 300 a` for `R = a^100`, `a ≥ 14`. -/
theorem log_two_mul_sq_add_two_le {R a : ℝ} (ha : 14 ≤ a) (hR : R = a ^ 100) :
    Real.log (2 * R ^ 2 + 2) ≤ 300 * a := by
  have h1a : 1 ≤ a := by linarith
  have hR14 : 14 ≤ R := by
    rw [hR]
    exact ha.trans (le_self_pow₀ h1a (by norm_num))
  have hlogR : Real.log R = 100 * Real.log a := by
    rw [hR, Real.log_pow]
    norm_num
  have hloga : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h23 : 2 * R ^ 2 + 2 ≤ R ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_left hR14 (sq_nonneg R)
    have h2 : 196 ≤ R ^ 2 := by
      have := mul_le_mul hR14 hR14 (by norm_num) (by linarith)
      linarith
    linarith
  calc Real.log (2 * R ^ 2 + 2) ≤ Real.log (R ^ 3) := Real.log_le_log (by positivity) h23
    _ = 3 * Real.log R := by
        rw [Real.log_pow]
        norm_num
    _ ≤ 300 * a := by
        rw [hlogR]
        linarith

/-- The bound for one rotation is at most `n e^{E₀}`, with the common exponent
`E₀ = 23a + 300ad + 9d² + 3 + a^10 − a^20/(112 d)`. -/
theorem bound_one_rotation_le {a d n κ : ℝ} (hn : 0 ≤ n) (ha : 0 ≤ a) (hd : 0 < d)
    (hκ : κ ≤ a) :
    n * Real.exp (11 * κ - a ^ 20 / (14 * d)) ≤
      n * Real.exp (23 * a + 300 * a * d + 9 * d ^ 2 + 3 + a ^ 10 - a ^ 20 / (112 * d)) := by
  have hS : a ^ 20 / (112 * d) ≤ a ^ 20 / (14 * d) :=
    div_le_div_of_nonneg_left (pow_nonneg ha 20) (by positivity) (by linarith)
  have hpos : 0 ≤ 300 * a * d + 9 * d ^ 2 + a ^ 10 := by positivity
  apply mul_le_mul_of_nonneg_left _ hn
  apply Real.exp_le_exp.2
  linarith

/-- The bound of the first exceptional count is at most `n e^{E₀}`. -/
theorem bound_nonzero_le {a d n B ρ T : ℝ} {r m : ℕ} (hn : 0 ≤ n) (ha : 0 ≤ a) (hd : 0 < d)
    (hr : (r : ℝ) ≤ a) (hm : (m : ℝ) ≤ d) (hB0 : 0 ≤ B) (hB : B ≤ Real.exp a * n)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ^ m ≤ Real.exp (300 * a * d)) (hT0 : 0 ≤ T)
    (hT : T ≤ Real.exp (a ^ 10)) :
    9 ^ r * B * Real.exp (18 * r - a ^ 20 / (28 * d)) *
        (ρ ^ m * Real.exp (9 * (m : ℝ) ^ 2) * (Real.exp 1 * T)) ≤
      n * Real.exp (23 * a + 300 * a * d + 9 * d ^ 2 + 3 + a ^ 10 - a ^ 20 / (112 * d)) := by
  have hS : a ^ 20 / (112 * d) ≤ a ^ 20 / (28 * d) :=
    div_le_div_of_nonneg_left (pow_nonneg ha 20) (by positivity) (by linarith)
  have f9 : (9 : ℝ) ^ r ≤ Real.exp (3 * a) := pow_le_exp_three_mul (by norm_num) le_rfl hr
  have fe : Real.exp (18 * (r : ℝ) - a ^ 20 / (28 * d)) ≤
      Real.exp (18 * a - a ^ 20 / (112 * d)) := Real.exp_le_exp.2 (by linarith)
  have fm : Real.exp (9 * (m : ℝ) ^ 2) ≤ Real.exp (9 * d ^ 2) := by
    apply Real.exp_le_exp.2
    have := pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2
    linarith
  calc 9 ^ r * B * Real.exp (18 * r - a ^ 20 / (28 * d)) *
        (ρ ^ m * Real.exp (9 * (m : ℝ) ^ 2) * (Real.exp 1 * T))
      ≤ Real.exp (3 * a) * (Real.exp a * n) * Real.exp (18 * a - a ^ 20 / (112 * d)) *
        (Real.exp (300 * a * d) * Real.exp (9 * d ^ 2) *
          (Real.exp 1 * Real.exp (a ^ 10))) := by gcongr
    _ = n * Real.exp (3 * a + a + (18 * a - a ^ 20 / (112 * d)) + 300 * a * d +
          9 * d ^ 2 + 1 + a ^ 10) := by
        simp only [Real.exp_add]
        ring
    _ ≤ n * Real.exp (23 * a + 300 * a * d + 9 * d ^ 2 + 3 + a ^ 10 -
          a ^ 20 / (112 * d)) := by
        apply mul_le_mul_of_nonneg_left _ hn
        apply Real.exp_le_exp.2
        linarith

/-- The bound of the second exceptional count is at most `n e^{E₀}`. -/
theorem bound_zero_le {a d n B ρ T : ℝ} {r m : ℕ} (hn : 0 ≤ n) (ha : 0 ≤ a)
    (hr : (r : ℝ) ≤ a) (hm : (m : ℝ) ≤ d) (hB0 : 0 ≤ B) (hB : B ≤ Real.exp a * n)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ^ m ≤ Real.exp (300 * a * d)) (hT0 : 0 ≤ T)
    (hT : T ≤ Real.exp (a ^ 10)) :
    8 ^ r * B * Real.exp (9 / 2 * r - a ^ 20 / (112 * d)) *
        (ρ ^ m * Real.exp (9 * (m : ℝ) ^ 2) * (4 * (Real.exp 1 * T))) ≤
      n * Real.exp (23 * a + 300 * a * d + 9 * d ^ 2 + 3 + a ^ 10 - a ^ 20 / (112 * d)) := by
  have f8 : (8 : ℝ) ^ r ≤ Real.exp (3 * a) :=
    pow_le_exp_three_mul (by norm_num) (by norm_num) hr
  have fe : Real.exp (9 / 2 * (r : ℝ) - a ^ 20 / (112 * d)) ≤
      Real.exp (9 / 2 * a - a ^ 20 / (112 * d)) := Real.exp_le_exp.2 (by linarith)
  have fm : Real.exp (9 * (m : ℝ) ^ 2) ≤ Real.exp (9 * d ^ 2) := by
    apply Real.exp_le_exp.2
    have := pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2
    linarith
  have f4 := four_le_exp_two
  calc 8 ^ r * B * Real.exp (9 / 2 * r - a ^ 20 / (112 * d)) *
        (ρ ^ m * Real.exp (9 * (m : ℝ) ^ 2) * (4 * (Real.exp 1 * T)))
      ≤ Real.exp (3 * a) * (Real.exp a * n) * Real.exp (9 / 2 * a - a ^ 20 / (112 * d)) *
        (Real.exp (300 * a * d) * Real.exp (9 * d ^ 2) *
          (Real.exp 2 * (Real.exp 1 * Real.exp (a ^ 10)))) := by gcongr
    _ = n * Real.exp (3 * a + a + (9 / 2 * a - a ^ 20 / (112 * d)) + 300 * a * d +
          9 * d ^ 2 + 2 + 1 + a ^ 10) := by
        simp only [Real.exp_add]
        ring
    _ ≤ n * Real.exp (23 * a + 300 * a * d + 9 * d ^ 2 + 3 + a ^ 10 -
          a ^ 20 / (112 * d)) := by
        apply mul_le_mul_of_nonneg_left _ hn
        apply Real.exp_le_exp.2
        linarith

/-- The sum over at most `e^{4a}` pairs of offsets of three bounds `≤ n e^{E₀}` is at most
`n e^{−a^18}`, if `1 ≤ d ≤ a²/224`. -/
theorem exceptional_total_le {a d n O N₀ N₁ N₂ : ℝ} (hn : 0 ≤ n) (ha : 0 ≤ a) (hd1 : 1 ≤ d)
    (hda : 224 * d ≤ a ^ 2) (hO0 : 0 ≤ O) (hO : O ≤ Real.exp (4 * a))
    (h0 : N₀ ≤ n * Real.exp (23 * a + 300 * a * d + 9 * d ^ 2 + 3 + a ^ 10 -
      a ^ 20 / (112 * d)))
    (h1 : N₁ ≤ n * Real.exp (23 * a + 300 * a * d + 9 * d ^ 2 + 3 + a ^ 10 -
      a ^ 20 / (112 * d)))
    (h2 : N₂ ≤ n * Real.exp (23 * a + 300 * a * d + 9 * d ^ 2 + 3 + a ^ 10 -
      a ^ 20 / (112 * d))) :
    O * (N₀ + (N₁ + N₂)) ≤ n * Real.exp (-a ^ 18) := by
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : ℝ, E₀ = 23 * a + 300 * a * d + 9 * d ^ 2 + 3 + a ^ 10 -
      a ^ 20 / (112 * d) := ⟨_, rfl⟩
  rw [← hE₀] at h0 h1 h2
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [four_le_exp_two]
  have hsave := exceptional_saving_le hd1 hda ha
  have hY : 0 ≤ n * Real.exp E₀ := mul_nonneg hn (Real.exp_pos _).le
  calc O * (N₀ + (N₁ + N₂)) ≤ O * (n * Real.exp E₀ + (n * Real.exp E₀ + n * Real.exp E₀)) :=
        mul_le_mul_of_nonneg_left (by linarith) hO0
    _ ≤ Real.exp (4 * a) * (n * Real.exp E₀ + (n * Real.exp E₀ + n * Real.exp E₀)) :=
        mul_le_mul_of_nonneg_right hO (by linarith)
    _ = n * (3 * Real.exp (4 * a + E₀)) := by
        rw [Real.exp_add]
        ring
    _ ≤ n * (Real.exp 2 * Real.exp (4 * a + E₀)) := by gcongr
    _ = n * Real.exp (2 + (4 * a + E₀)) := by rw [← Real.exp_add]
    _ ≤ n * Real.exp (-a ^ 18) := by
        apply mul_le_mul_of_nonneg_left _ hn
        apply Real.exp_le_exp.2
        rw [hE₀]
        linarith

end Arithmetic

section Explicit

variable {E K ι : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
  [DecidableEq K] [Fintype ι] [DecidableEq ι]

open Classical in
/-- **Section 22.5 of the manuscript: the exceptional pairs number at most
`n exp(−R^0.18)`**, "after summing over all offsets and including the one-rotation case".

The ranges are those of the manuscript: `r ≤ R^0.01`, `|U| ≤ e^{R^0.005} n`,
`∏_i (2M_i + 1) ≤ e^{R^0.01} n` (for a proper progression this is `|B| ≤ e^{R^0.01} n`), at
most `e^{4R^0.01}` pairs of offsets, a list of at most `e^{R^0.1}` members, and middle
rotations, of height between `F₀ = R^0.2` and `R²`. For "`d = R^{o(1)}`" the hypothesis is
`224 d ≤ R^0.02`, `d = [K : ℚ]`. -/
theorem card_exceptional_le_exp (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) {R H : ℝ} (Lg : Set ι)
    (hR1 : 1 ≤ R) (hdK : 224 * (finrank ℚ K : ℝ) ≤ R ^ (0.02 : ℝ))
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
    (𝒪 : Finset (K × K)) (h𝒪 : (#𝒪 : ℝ) ≤ Real.exp (4 * R ^ (0.01 : ℝ)))
    (c : K × K → ι → E)
    (hc : ∀ o ∈ 𝒪, (∃ c', IsLift α M (P - P) 𝒰 o c') → IsLift α M (P - P) 𝒰 o (c o))
    (Prs : Finset (E × K))
    (hPrs : ∀ p ∈ Prs, ∃ o ∈ 𝒪, Exceptional α M H Lg (P - P) 𝒰 (c o) o p) :
    (#Prs : ℝ) ≤ #P * Real.exp (-R ^ (0.18 : ℝ)) := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = R ^ (0.01 : ℝ) := ⟨_, rfl⟩
  obtain ⟨dK, hdKdef⟩ : ∃ dK : ℝ, dK = (finrank ℚ K : ℝ) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact Real.rpow_nonneg hR0 _
  have hpow : ∀ k : ℕ, a ^ k = R ^ ((0.01 : ℝ) * k) := by
    intro k
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hR0]
  have ha2 : R ^ (0.02 : ℝ) = a ^ 2 := by
    rw [hpow]
    norm_num
  have ha10 : R ^ (0.1 : ℝ) = a ^ 10 := by
    rw [hpow]
    norm_num
  have ha18 : R ^ (0.18 : ℝ) = a ^ 18 := by
    rw [hpow]
    norm_num
  have ha20 : R ^ (0.2 : ℝ) = a ^ 20 := by
    rw [hpow]
    norm_num
  have ha100 : R = a ^ 100 := by
    rw [hpow]
    norm_num
  have hκa : R ^ (0.005 : ℝ) ≤ a := by
    rw [ha]
    exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
  have hκ1 : 1 ≤ R ^ (0.005 : ℝ) := Real.one_le_rpow hR1 (by norm_num)
  rw [← ha] at hr hBn h𝒪
  rw [ha2, ← hdKdef] at hdK
  rw [ha10] at hT
  rw [ha18]
  have hd1 : 1 ≤ dK := by
    rw [hdKdef]
    exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have h14 : 14 ≤ a := by nlinarith
  have h1a : 1 ≤ a := by linarith
  have hdle : dK ≤ a ^ 2 := by linarith
  have hmd : (finrank ℚ E : ℝ) ≤ dK := by
    rw [hdKdef]
    exact_mod_cast finrank_le_finrank_of_algebra (E := E) (K := K)
  -- the hypotheses of the general statement
  have hr' : 2 * ((Fintype.card ι : ℝ) * (finrank ℚ K : ℕ)) ≤ R := by
    rw [← hdKdef]
    have h1 : (Fintype.card ι : ℝ) * dK ≤ a * a ^ 2 := mul_le_mul hr hdle (by linarith) ha0
    have h2 : 14 * a ^ 3 ≤ a ^ 4 :=
      const_mul_pow_le_pow (C := 14) (k := 3) (n := 4) h14 (by norm_num) (by norm_num)
    have h3 : a ^ 4 ≤ R := by
      rw [ha100]
      exact pow_le_pow_right₀ h1a (by norm_num)
    have h4 : 0 ≤ a ^ 3 := pow_nonneg ha0 3
    linarith
  have hR' : 8 * ((finrank ℚ K : ℕ) : ℝ) ≤ R := by
    rw [← hdKdef]
    have h3 : a ^ 2 ≤ R := by
      rw [ha100]
      exact pow_le_pow_right₀ h1a (by norm_num)
    linarith
  have hF : R ^ (0.2 : ℝ) ≤ R ^ 8 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
  have hmain := card_exceptional_le α M (F₀ := R ^ (0.2 : ℝ)) (κ := R ^ (0.005 : ℝ))
    (d := finrank ℚ K) Lg (finrank_le_finrank_of_algebra (E := E) (K := K)) hr' hR' hH1 hH2
    hshort hlong hi₀ hα hF P hκ1 hκ hB τ T 𝒰 h𝒰 𝒪 c hc Prs hPrs
  rw [ha20, ← hdKdef] at hmain
  refine hmain.trans ?_
  have hn0 : (0 : ℝ) ≤ #P := Nat.cast_nonneg _
  have hd0 : 0 < dK := by linarith
  have fB : (#((intBox M).image (evInt α)) : ℝ) ≤ Real.exp a * #P := by
    have h1 : #((intBox M).image (evInt α)) ≤ #(intBox M) := Finset.card_image_le
    have h2 : (#(intBox M) : ℝ) = ∏ i, (2 * (M i : ℝ) + 1) := by
      rw [card_intBox]
      push_cast
      rfl
    calc (#((intBox M).image (evInt α)) : ℝ) ≤ #(intBox M) := by exact_mod_cast h1
      _ = ∏ i, (2 * (M i : ℝ) + 1) := h2
      _ ≤ Real.exp a * #P := hBn
  have fR : (2 * R ^ 2 + 2) ^ finrank ℚ E ≤ Real.exp (300 * a * dK) := by
    have hx : 2 * R ^ 2 + 2 ≤ Real.exp (300 * a) :=
      (Real.log_le_iff_le_exp (by positivity)).1 (log_two_mul_sq_add_two_le h14 ha100)
    calc (2 * R ^ 2 + 2) ^ finrank ℚ E ≤ Real.exp (300 * a) ^ finrank ℚ E :=
          pow_le_pow_left₀ (by positivity) hx _
      _ ≤ Real.exp (300 * a) ^ finrank ℚ K :=
          pow_le_pow_right₀ (Real.one_le_exp (by positivity))
            (finrank_le_finrank_of_algebra (E := E) (K := K))
      _ = Real.exp (300 * a * dK) := by
          rw [← Real.exp_natCast_mul, hdKdef]
          congr 1
          ring
  exact exceptional_total_le hn0 ha0 hd1 hdK (Nat.cast_nonneg _) h𝒪
    (bound_one_rotation_le hn0 ha0 hd0 hκa)
    (bound_nonzero_le hn0 ha0 hd0 hr hmd (Nat.cast_nonneg _) fB (by positivity) fR
      (Nat.cast_nonneg _) hT)
    (bound_zero_le hn0 ha0 hr hmd (by positivity) hBn (by positivity) fR
      (Nat.cast_nonneg _) hT)

end Explicit

end ArithmeticRigidity.AssertionB
