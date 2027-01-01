/-
Section 14.1 of Price's manuscript (Hexagon 2612.03581v1), the tools: averages over additive lines
at one coordinate of a product of finite fields.

Section 14.1: "A direction at `i` is a one-dimensional `F_{p_i}`-subspace `V` of `F_i`, embedded in
`R` on coordinate `i`. Write `E_V` for averaging translations by this subgroup, an orthogonal
projection. All such projections commute."

THIS FILE (Claude): the averages of Section 14.1 as weighted sums of translates, and the facts about
them that the proofs of (14.3) and (14.4) use.
* `tconv φ K w`: the weighted sum of translates `x ↦ ∑_c K(c) w(x + φ(c))` on a finite abelian
  group. Any two commute (`tconv_comm`); `tconv_sub`, `tconv_finset_sum`: linear in the weights;
  `sum_sq_tconv_le`: the sum of squares grows at most by the factor `(∑_c |K(c)|)²` (Young's
  inequality, from `sq_sum_mul_le`); `sum_tconv_mul`: the adjoint uses the negated translations;
  `sum_abs_tconv_le_of`: bounds for sums of `|tconv φ K w|` over a set, for `w ≥ 0`;
  `sum_tconv`: the total sum; `sum_shift`, `sum_filter_translate`: translating a sum.
* `pcast`: the prime field of a finite field `𝕜`, the ring map `ZMod p → 𝕜`, `p = char 𝕜` (a
  prime, supplied as an instance); `line e`: the multiples of `e` by the prime field; `lines 𝕜`:
  the directions, the lines through nonzero points. `card_of_mem_lines`: a direction has `p`
  points; `sum_line`: a sum over the line through `e ≠ 0` is a sum over `ZMod p`;
  `eq_of_mem_lines`: a nonzero point lies on one direction only; `line_pair_inj`: for two different
  directions through `e` and `e'`, the map `(c, d) ↦ ce + de'` is injective;
  `neg_mem_of_mem_lines`: directions are symmetric.
* `lineK L`: the weights `1/#L` on `L`; `avgL i L w`: the average `E_L` of `w` over the
  translations by `L ⊆ F_i` at coordinate `i`. For a direction `L`: `sum_avgL_mul`: `E_L` is
  self-adjoint; `avgL_avgL`: idempotent; `sum_sq_avgL_le`: a contraction (any nonempty `L`);
  `avgL_avgL_le`: for two different directions at `i` and `a ≥ 0`, `E_LE_{L'}a ≤ S/p²`, where `S`
  bounds the sums of `a` over the lines of coordinate `i` (the sets where all other coordinates are
  fixed); `sum_lineK_le`: the weights of a set of directions at a point `τ` add up to at most
  `#𝒱/p` at `τ = 0` and at most `1/p` elsewhere (a nonzero point lies on one direction only).
-/
import ArithmeticRigidity.AssertionB.AffineMaps

open Finset

namespace ArithmeticRigidity.AssertionB

section Translates

variable {R α : Type*} [AddCommGroup R] [Fintype α]

/-- **Weighted sums of translates**: `(tconv φ K w)(x) = ∑_c K(c) w(x + φ(c))`. -/
noncomputable def tconv (φ : α → R) (K : α → ℝ) (w : R → ℝ) (x : R) : ℝ := ∑ c, K c * w (x + φ c)

/-- Sums over the whole group are invariant under translation. -/
theorem sum_shift [Fintype R] (w : R → ℝ) (t : R) : ∑ x, w (x + t) = ∑ x, w x :=
  Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

/-- Translating a sum over a set. -/
theorem sum_filter_translate [Fintype R] {p : R → Prop} [DecidablePred p] (w : R → ℝ) (t : R) :
    ∑ x ∈ univ.filter p, w (x + t) = ∑ y ∈ univ.filter (fun y => p (y - t)), w y :=
  Finset.sum_nbij' (· + t) (· - t) (by simp) (by simp) (by simp) (by simp) (fun _ _ => rfl)

/-- Two weighted sums of translates commute. -/
theorem tconv_comm {β : Type*} [Fintype β] (φ : α → R) (ψ : β → R) (K : α → ℝ) (L : β → ℝ)
    (w : R → ℝ) : tconv φ K (tconv ψ L w) = tconv ψ L (tconv φ K w) := by
  funext x
  simp only [tconv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun c _ => ?_))
  rw [add_right_comm x (φ c) (ψ d)]
  ring

/-- Linear in the weights: differences. -/
theorem tconv_sub (φ : α → R) (K L : α → ℝ) (w : R → ℝ) :
    tconv φ (K - L) w = tconv φ K w - tconv φ L w := by
  funext x
  simp only [tconv, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Linear in the weights: finite sums. -/
theorem tconv_finset_sum {β : Type*} (s : Finset β) (φ : α → R) (K : β → α → ℝ) (w : R → ℝ) :
    tconv φ (∑ b ∈ s, K b) w = ∑ b ∈ s, tconv φ (K b) w := by
  funext x
  simp only [tconv, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- A weighted Cauchy–Schwarz inequality. -/
theorem sq_sum_mul_le {β : Type*} (s : Finset β) (K w : β → ℝ) :
    (∑ c ∈ s, K c * w c) ^ 2 ≤ (∑ c ∈ s, |K c|) * ∑ c ∈ s, |K c| * w c ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun c => Real.sqrt |K c|)
    (fun c => Real.sqrt |K c| * |w c|)
  have e1 : ∀ c, Real.sqrt |K c| ^ 2 = |K c| := fun c => Real.sq_sqrt (abs_nonneg _)
  have e2 : ∀ c, (Real.sqrt |K c| * |w c|) ^ 2 = |K c| * w c ^ 2 := fun c => by
    rw [mul_pow, e1, sq_abs]
  have e3 : ∀ c, Real.sqrt |K c| * (Real.sqrt |K c| * |w c|) = |K c| * |w c| := fun c => by
    rw [← mul_assoc, ← pow_two, e1]
  simp only [e1, e2, e3] at h
  have habs : |∑ c ∈ s, K c * w c| ≤ ∑ c ∈ s, |K c| * |w c| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (le_of_eq (Finset.sum_congr rfl (fun c _ => abs_mul _ _)))
  calc (∑ c ∈ s, K c * w c) ^ 2 = |∑ c ∈ s, K c * w c| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ c ∈ s, |K c| * |w c|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ _ := h

/-- **Young's inequality**: the sum of squares grows at most by the factor `(∑_c |K(c)|)²`. -/
theorem sum_sq_tconv_le [Fintype R] (φ : α → R) (K : α → ℝ) (w : R → ℝ) :
    ∑ x, tconv φ K w x ^ 2 ≤ (∑ c, |K c|) ^ 2 * ∑ x, w x ^ 2 := by
  have htr : ∀ c, ∑ x, w (x + φ c) ^ 2 = ∑ x, w x ^ 2 :=
    fun c => sum_shift (fun y => w y ^ 2) (φ c)
  calc ∑ x, tconv φ K w x ^ 2 ≤ ∑ x, (∑ c, |K c|) * ∑ c, |K c| * w (x + φ c) ^ 2 :=
        Finset.sum_le_sum (fun x _ => sq_sum_mul_le _ _ _)
    _ = (∑ c, |K c|) * ∑ c, |K c| * ∑ x, w (x + φ c) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = (∑ c, |K c|) ^ 2 * ∑ x, w x ^ 2 := by
        simp only [htr]
        rw [← Finset.sum_mul, pow_two, mul_assoc]

/-- **The adjoint** of a weighted sum of translates uses the negated translations. -/
theorem sum_tconv_mul [Fintype R] (φ : α → R) (K : α → ℝ) (w u : R → ℝ) :
    ∑ x, tconv φ K w x * u x = ∑ y, w y * tconv (fun c => -φ c) K u y := by
  simp only [tconv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  refine Fintype.sum_equiv (Equiv.addRight (φ c)) _ _ (fun x => ?_)
  simp only [Equiv.coe_addRight, add_neg_cancel_right]
  ring

/-- **Bounds for `|tconv φ K w|`** on a set, for `w ≥ 0`: if every translate of `w` has sum at most
`B` over the set, then `|tconv φ K w|` has sum at most `(∑_c |K(c)|) B` there. -/
theorem sum_abs_tconv_le_of (φ : α → R) (K : α → ℝ) {w : R → ℝ} (hw : ∀ x, 0 ≤ w x)
    (s : Finset R) {B : ℝ} (hB : ∀ c, ∑ x ∈ s, w (x + φ c) ≤ B) :
    ∑ x ∈ s, |tconv φ K w x| ≤ (∑ c, |K c|) * B := by
  calc ∑ x ∈ s, |tconv φ K w x| ≤ ∑ x ∈ s, ∑ c, |K c| * w (x + φ c) := by
        refine Finset.sum_le_sum (fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_))
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [abs_mul, abs_of_nonneg (hw _)]
    _ = ∑ c, |K c| * ∑ x ∈ s, w (x + φ c) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ∑ c, |K c| * B :=
        Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (hB c) (abs_nonneg _))
    _ = (∑ c, |K c|) * B := (Finset.sum_mul _ _ _).symm

/-- The total sum of a weighted sum of translates. -/
theorem sum_tconv [Fintype R] (φ : α → R) (K : α → ℝ) (w : R → ℝ) :
    ∑ x, tconv φ K w x = (∑ c, K c) * ∑ x, w x := by
  simp only [tconv]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← Finset.mul_sum, sum_shift w (φ c)]

end Translates

/-- **The weights of an average** over a finite set `L`: `1/#L` on `L`, `0` elsewhere. -/
noncomputable def lineK {𝕜 : Type*} [DecidableEq 𝕜] (L : Finset 𝕜) (τ : 𝕜) : ℝ :=
  if τ ∈ L then (#L : ℝ)⁻¹ else 0

theorem lineK_nonneg {𝕜 : Type*} [DecidableEq 𝕜] (L : Finset 𝕜) (τ : 𝕜) : 0 ≤ lineK L τ := by
  unfold lineK
  split_ifs <;> positivity

theorem sum_lineK {𝕜 : Type*} [DecidableEq 𝕜] [Fintype 𝕜] {L : Finset 𝕜} (hL : L.Nonempty) :
    ∑ τ, lineK L τ = 1 := by
  simp only [lineK]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hL))]

theorem sum_abs_lineK {𝕜 : Type*} [DecidableEq 𝕜] [Fintype 𝕜] {L : Finset 𝕜} (hL : L.Nonempty) :
    ∑ τ, |lineK L τ| = 1 := by
  simp only [abs_of_nonneg (lineK_nonneg L _)]
  exact sum_lineK hL

section Lines

variable {𝕜 : Type*} [Field 𝕜] [Fintype 𝕜] [DecidableEq 𝕜] [Fact (ringChar 𝕜).Prime]

/-- **The prime field** of `𝕜`: the ring map `ZMod p → 𝕜`, `p = char 𝕜`. -/
noncomputable def pcast : ZMod (ringChar 𝕜) →+* 𝕜 := ZMod.castHom (dvd_refl _) 𝕜

omit [Fintype 𝕜] [DecidableEq 𝕜] in
theorem pcast_injective : Function.Injective (pcast : ZMod (ringChar 𝕜) → 𝕜) :=
  ZMod.castHom_injective 𝕜

/-- **The line through `e`**: its multiples by the prime field. -/
noncomputable def line (e : 𝕜) : Finset 𝕜 := univ.image (fun c : ZMod (ringChar 𝕜) => pcast c * e)

variable (𝕜) in
/-- **The directions** of `𝕜`: the lines through nonzero points. -/
noncomputable def lines : Finset (Finset 𝕜) := (univ.filter (fun e : 𝕜 => e ≠ 0)).image line

omit [Fintype 𝕜] in
theorem mem_line {e z : 𝕜} : z ∈ line e ↔ ∃ c : ZMod (ringChar 𝕜), pcast c * e = z := by
  simp [line]

omit [Fintype 𝕜] in
theorem zero_mem_line (e : 𝕜) : (0 : 𝕜) ∈ line e := mem_line.2 ⟨0, by simp⟩

theorem mem_lines {L : Finset 𝕜} : L ∈ lines 𝕜 ↔ ∃ e, e ≠ 0 ∧ line e = L := by
  simp [lines]

omit [Fintype 𝕜] [DecidableEq 𝕜] in
theorem line_mul_inj {e : 𝕜} (he : e ≠ 0) :
    Function.Injective (fun c : ZMod (ringChar 𝕜) => pcast c * e) :=
  fun _ _ h => pcast_injective (mul_right_cancel₀ he h)

omit [Fintype 𝕜] in
/-- A sum over the line through `e ≠ 0` is a sum over the prime field. -/
theorem sum_line {M : Type*} [AddCommMonoid M] {e : 𝕜} (he : e ≠ 0) (g : 𝕜 → M) :
    ∑ z ∈ line e, g z = ∑ c : ZMod (ringChar 𝕜), g (pcast c * e) :=
  Finset.sum_image (fun _ _ _ _ h => line_mul_inj he h)

omit [Fintype 𝕜] in
theorem card_line {e : 𝕜} (he : e ≠ 0) : #(line e) = ringChar 𝕜 := by
  rw [line, Finset.card_image_of_injective _ (line_mul_inj he), Finset.card_univ, ZMod.card]

omit [Fintype 𝕜] in
/-- The line through a nonzero point of a line is that line. -/
theorem line_eq_of_mem {e z : 𝕜} (hz : z ≠ 0) (h : z ∈ line e) : line z = line e := by
  obtain ⟨c, rfl⟩ := mem_line.1 h
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hz
  ext w
  simp only [mem_line]
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d * c, by rw [map_mul, mul_assoc]⟩
  · rintro ⟨d, rfl⟩
    exact ⟨d * c⁻¹, by
      rw [← mul_assoc, ← map_mul, mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩

/-- **A nonzero point lies on one direction only.** -/
theorem eq_of_mem_lines {L L' : Finset 𝕜} (hL : L ∈ lines 𝕜) (hL' : L' ∈ lines 𝕜) {z : 𝕜}
    (hz : z ≠ 0) (h : z ∈ L) (h' : z ∈ L') : L = L' := by
  obtain ⟨e, -, rfl⟩ := mem_lines.1 hL
  obtain ⟨e', -, rfl⟩ := mem_lines.1 hL'
  rw [← line_eq_of_mem hz h, ← line_eq_of_mem hz h']

theorem card_of_mem_lines {L : Finset 𝕜} (hL : L ∈ lines 𝕜) : #L = ringChar 𝕜 := by
  obtain ⟨e, he, rfl⟩ := mem_lines.1 hL
  exact card_line he

theorem nonempty_of_mem_lines {L : Finset 𝕜} (hL : L ∈ lines 𝕜) : L.Nonempty := by
  obtain ⟨e, -, rfl⟩ := mem_lines.1 hL
  exact ⟨0, zero_mem_line e⟩

/-- Directions are symmetric. -/
theorem neg_mem_of_mem_lines {L : Finset 𝕜} (hL : L ∈ lines 𝕜) {z : 𝕜} (hz : z ∈ L) : -z ∈ L := by
  obtain ⟨e, -, rfl⟩ := mem_lines.1 hL
  obtain ⟨c, rfl⟩ := mem_line.1 hz
  exact mem_line.2 ⟨-c, by rw [map_neg, neg_mul]⟩

omit [Fintype 𝕜] in
/-- **Two different directions**: `(c, d) ↦ ce + de'` is injective. -/
theorem line_pair_inj {e e' : 𝕜} (he : e ≠ 0) (he' : e' ≠ 0) (hne : line e ≠ line e') :
    Function.Injective (fun cd : ZMod (ringChar 𝕜) × ZMod (ringChar 𝕜) =>
      pcast cd.1 * e + pcast cd.2 * e') := by
  rintro ⟨c, d⟩ ⟨c', d'⟩ h
  simp only at h
  have h1 : pcast (c - c') * e = pcast (d' - d) * e' := by
    rw [map_sub, map_sub, sub_mul, sub_mul]
    linear_combination h
  by_cases hc : c = c'
  · subst hc
    have h2 : pcast (d' - d) * e' = 0 := by rw [← h1, sub_self, map_zero, zero_mul]
    have hd : d' - d = 0 := by
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact pcast_injective (by rw [h3, map_zero])
      · exact absurd h3 he'
    rw [sub_eq_zero] at hd
    rw [hd]
  · exfalso
    apply hne
    have hmem : e ∈ line e' := mem_line.2 ⟨(c - c')⁻¹ * (d' - d), by
      rw [map_mul, mul_assoc, ← h1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 hc),
        map_one, one_mul]⟩
    exact line_eq_of_mem he hmem

theorem lineK_neg {L : Finset 𝕜} (hL : L ∈ lines 𝕜) (τ : 𝕜) : lineK L (-τ) = lineK L τ := by
  have h : -τ ∈ L ↔ τ ∈ L :=
    ⟨fun h => by simpa using neg_mem_of_mem_lines hL h, neg_mem_of_mem_lines hL⟩
  simp only [lineK, h]

/-- **The weights of a set of directions at a point**: at most `#𝒱/p` at `0` and at most `1/p`
elsewhere. -/
theorem sum_lineK_le {𝒱 : Finset (Finset 𝕜)} (h𝒱 : 𝒱 ⊆ lines 𝕜) (τ : 𝕜) :
    ∑ L ∈ 𝒱, lineK L τ ≤ (if τ = 0 then (#𝒱 : ℝ) else 1) * (ringChar 𝕜 : ℝ)⁻¹ := by
  have hK : ∀ L ∈ 𝒱, lineK L τ = if τ ∈ L then (ringChar 𝕜 : ℝ)⁻¹ else 0 := by
    intro L hL
    simp only [lineK, card_of_mem_lines (h𝒱 hL)]
  rw [Finset.sum_congr rfl hK, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  split_ifs with h
  · exact Nat.cast_le.2 (Finset.card_filter_le _ _)
  · refine Nat.cast_le_one.2 (Finset.card_le_one.2 (fun L hL L' hL' => ?_))
    simp only [mem_filter] at hL hL'
    exact eq_of_mem_lines (h𝒱 hL.1) (h𝒱 hL'.1) h hL.2 hL'.2

end Lines

section Averages

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

/-- **The average `E_L`** of `w` over the translations by `L ⊆ F_i` at coordinate `i`. -/
noncomputable def avgL (i : ι) (L : Finset (F i)) (w : (∀ i, F i) → ℝ) : (∀ i, F i) → ℝ :=
  tconv (Pi.single i) (lineK L) w

omit [Fintype ι] in
theorem avgL_apply (i : ι) (L : Finset (F i)) (w : (∀ i, F i) → ℝ) (x : ∀ i, F i) :
    avgL i L w x = (#L : ℝ)⁻¹ * ∑ z ∈ L, w (x + Pi.single i z) := by
  simp only [avgL, tconv, lineK, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

/-- `E_L` is a contraction for the sum of squares. -/
theorem sum_sq_avgL_le (i : ι) {L : Finset (F i)} (hL : L.Nonempty) (w : (∀ i, F i) → ℝ) :
    ∑ x, avgL i L w x ^ 2 ≤ ∑ x, w x ^ 2 := by
  have h := sum_sq_tconv_le (Pi.single i) (lineK L) w
  rwa [sum_abs_lineK hL, one_pow, one_mul] at h

/-- The sums of `w` over the line of coordinate `i` through `x`. -/
theorem sum_single_eq_fiber (i : ι) (w : (∀ i, F i) → ℝ) (x : ∀ i, F i) :
    ∑ z : F i, w (x + Pi.single i z) =
      ∑ y ∈ univ.filter (fun y : ∀ i, F i => ∀ j, j ≠ i → y j = x j), w y := by
  refine Finset.sum_nbij' (fun z => x + Pi.single i z) (fun y => y i - x i) ?_ ?_ ?_ ?_ ?_
  · intro z _
    simp only [mem_filter, mem_univ, true_and]
    intro j hj
    simp [hj]
  · intro y _
    exact mem_univ _
  · intro z _
    simp
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj, hy j hj]
  · intro z _
    rfl

variable [∀ i, Fact (ringChar (F i)).Prime]

omit [Fintype ι] in
theorem avgL_line {i : ι} {e : F i} (he : e ≠ 0) (w : (∀ i, F i) → ℝ) (x : ∀ i, F i) :
    avgL i (line e) w x = (ringChar (F i) : ℝ)⁻¹ *
      ∑ c : ZMod (ringChar (F i)), w (x + Pi.single i (pcast c * e)) := by
  rw [avgL_apply, card_line he, sum_line he (fun z => w (x + Pi.single i z))]

/-- **`E_L` is self-adjoint.** -/
theorem sum_avgL_mul {i : ι} {L : Finset (F i)} (hL : L ∈ lines (F i))
    (w u : (∀ i, F i) → ℝ) : ∑ x, avgL i L w x * u x = ∑ x, w x * avgL i L u x := by
  unfold avgL
  rw [sum_tconv_mul]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  congr 1
  simp only [tconv]
  refine Fintype.sum_equiv (Equiv.neg (F i)) _ _ (fun τ => ?_)
  simp only [Equiv.neg_apply, lineK_neg hL, Pi.single_neg]

omit [Fintype ι] in
/-- **`E_L` is idempotent.** -/
theorem avgL_avgL {i : ι} {L : Finset (F i)} (hL : L ∈ lines (F i)) (w : (∀ i, F i) → ℝ) :
    avgL i L (avgL i L w) = avgL i L w := by
  obtain ⟨e, he, rfl⟩ := mem_lines.1 hL
  funext x
  have hp : (ringChar (F i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Fact.out : (ringChar (F i)).Prime).ne_zero
  have hshift : ∀ c : ZMod (ringChar (F i)),
      ∑ d : ZMod (ringChar (F i)), w (x + Pi.single i (pcast c * e) + Pi.single i (pcast d * e)) =
        ∑ d : ZMod (ringChar (F i)), w (x + Pi.single i (pcast d * e)) := by
    intro c
    refine Fintype.sum_equiv (Equiv.addLeft c) _ _ (fun d => ?_)
    simp only [Equiv.coe_addLeft, map_add, add_mul, Pi.single_add, add_assoc]
  simp only [avgL_line he, hshift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [← mul_assoc (ringChar (F i) : ℝ), mul_inv_cancel₀ hp, one_mul]

/-- **Two different directions at coordinate `i`**: for `a ≥ 0` whose sums over the lines of
coordinate `i` are at most `B`, `E_LE_{L'}a ≤ B/p²`. -/
theorem avgL_avgL_le {i : ι} {L L' : Finset (F i)} (hL : L ∈ lines (F i))
    (hL' : L' ∈ lines (F i)) (hne : L ≠ L') {a : (∀ i, F i) → ℝ} (ha : ∀ x, 0 ≤ a x) {B : ℝ}
    (hB : ∀ x : ∀ i, F i, ∑ y ∈ univ.filter (fun y : ∀ i, F i => ∀ j, j ≠ i → y j = x j), a y ≤ B)
    (x : ∀ i, F i) : avgL i L (avgL i L' a) x ≤ (ringChar (F i) : ℝ)⁻¹ ^ 2 * B := by
  obtain ⟨e, he, rfl⟩ := mem_lines.1 hL
  obtain ⟨e', he', rfl⟩ := mem_lines.1 hL'
  have key : ∑ c : ZMod (ringChar (F i)), ∑ d : ZMod (ringChar (F i)),
      a (x + Pi.single i (pcast c * e) + Pi.single i (pcast d * e')) ≤ B := by
    rw [← Finset.sum_product']
    have hinj := line_pair_inj he he' hne
    calc ∑ cd ∈ (univ : Finset (ZMod (ringChar (F i)))) ×ˢ univ,
          a (x + Pi.single i (pcast cd.1 * e) + Pi.single i (pcast cd.2 * e'))
        = ∑ cd ∈ (univ : Finset (ZMod (ringChar (F i)))) ×ˢ univ,
            a (x + Pi.single i (pcast cd.1 * e + pcast cd.2 * e')) := by
          refine Finset.sum_congr rfl (fun cd _ => ?_)
          rw [Pi.single_add, add_assoc]
      _ = ∑ z ∈ ((univ : Finset (ZMod (ringChar (F i)))) ×ˢ univ).image
            (fun cd : ZMod (ringChar (F i)) × ZMod (ringChar (F i)) =>
              pcast cd.1 * e + pcast cd.2 * e'), a (x + Pi.single i z) :=
          (Finset.sum_image (f := fun z => a (x + Pi.single i z)) (fun _ _ _ _ h => hinj h)).symm
      _ ≤ ∑ z : F i, a (x + Pi.single i z) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ha _)
      _ = _ := sum_single_eq_fiber i a x
      _ ≤ B := hB x
  simp only [avgL_line he, avgL_line he', ← Finset.mul_sum]
  rw [← mul_assoc, ← pow_two]
  exact mul_le_mul_of_nonneg_left key (by positivity)

end Averages

end ArithmeticRigidity.AssertionB
