/-
Motions of both orientations, for Section 16 of Price's manuscript (Hexagon 2612.03581v1).

Section 9.1: "A comparison `xy, x′y′` determines two motions taking `x, y` to `x′, y′` in order.
They are the direct motion `g` and a unique reversing isometry `h`, obtained by composing `g` with
reflection in the line through `x, y`. Write `P_g = {x ∈ P : gx ∈ P}`, `k_g = |P_g|`, and similarly
for either orientation. The rich-motion estimate (2.1) applies in either orientation by reflecting
the source set if necessary and applying the theorem on its union with the target."

Section 15: "At a direct or reversing motion with at least two matches on `P₀`, write the affine
action on the new coordinates, interchanging the two inputs in the reversing case. The two
multipliers are reciprocal, since their product is the ratio of the squared lengths. Call the
motion a unit at this place if both are units. In that case it acts by affine bijections in the
residues. Otherwise one input residue and one output residue are each constant on the point
matches, by taking differences of matches."

Section 16: "For a nonzero segment let `a_ν, b_ν` be the orders of its two normalized differences
at a place `ν`. On `U` both are nonnegative integers, and `h_ν = a_ν + b_ν` is determined by the
squared length since the product is that length times a fixed factor. Call `h_ν > 0` a hit. This
means agreement in at least one of the two residues. If there is no double agreement, then the
ordered allocation there is `(0, h_ν)` or `(h_ν, 0)`." And: "A comparison in order has a first
match internal to `U_j`, so at `g` there are at most `k_g l_g` such comparisons."

THIS FILE (Claude) proves these facts for points of a conjugation-stable number field `K ⊂ ℂ`.
A motion of orientation `ε` is `w ↦ u σ_ε(w) + t`, with `σ₀` the identity and `σ₁` complex
conjugation (`coordHom`), given as the pair `g = (u, t)`.
* `omatch hK Q ε g`, `omotion hK ε q`: its match set on `Q`, and the in-order motion of
  orientation `ε` of a comparison `((x, y), (x', y'))`; `omotion_fst`, `omotion_snd`,
  `norm_omotion` (`|u| = 1` for segments of equal length).
* `OUnit a 𝔭 ε u`: the motion is a unit at `𝔭` for the normalization `a`, that is, its
  multiplier `u a_ε/a₀` from the normalized input coordinate `ε` to the normalized output
  coordinate `0` has valuation one (the other multiplier is its inverse).
  `exists_forced_coord`: otherwise the points of a set of integral points that the motion maps
  into the set all have the same first residue in one coordinate. `val_sub_of_oUnit`: at a unit
  place the order of `y' − x'` is `v(a₀) v(σ_ε y − σ_ε x)/v(a_ε)`, fixed by the source segment.
* `sqLen`, `sqLen_eq`: the squared length `(y − x)(ȳ − x̄)` as an element of `K`, the same for
  segments of equal length. `val_sub_two`: with integral ends and no double agreement, the order
  of `y − x` is `v(a₀)` or `v(sqLen)/v(a₁)` (the allocations `(0, h)` and `(h, 0)`).
  `val_sqLen_of_no_hit`, `val_pred_of_no_hit`: at a place where a segment has no hit, both values
  and the value at a unit place equal `v(a₀)`.
* `card_omatch_le`, `sum_sq_omatch_le`: the bound of Guth and Katz (`RichMotionTail`) in either
  orientation: `∑ k_g² ≤ 8C|Q|³(4 + 6 log(|Q|/l))` over motions with `|u| = 1` and `k_g ≥ l ≥ 2`.
* `card_cmp_motion_le`, `card_cmp_motions_le`: the comparisons between segments from `G` to `Q`
  with a given in-order motion `g` number at most `|omatch G g| · |omatch Q g|`.
-/
import ArithmeticRigidity.AssertionB.ComparisonCounts
import ArithmeticRigidity.AssertionB.RichMotions

open Finset NumberField IsDedekindDomain
open scoped WithZero

namespace ArithmeticRigidity.AssertionB

section Motions

variable {K : IntermediateField ℚ ℂ} (hK : ConjStable K)

/-- The match set on `Q` of the motion `w ↦ u σ_ε(w) + t`, `g = (u, t)`: the points of `Q` that
it maps into `Q` (`ε = 0`: a direct motion; `ε = 1`: a reversing motion, `σ₁` complex
conjugation). -/
noncomputable def omatch (Q : Finset K) (ε : Fin 2) (g : K × K) : Finset K :=
  Q.filter fun w => g.1 * coordHom hK ε w + g.2 ∈ Q

/-- The in-order motion of orientation `ε` of a comparison `((x, y), (x', y'))`: the pair
`(u, t)`, `u = (x' − y')/(σ_ε x − σ_ε y)`, `t = x' − u σ_ε x`, so that `u σ_ε x + t = x'` and
`u σ_ε y + t = y'`. -/
noncomputable def omotion (ε : Fin 2) (q : (K × K) × (K × K)) : K × K :=
  ((q.2.1 - q.2.2) / (coordHom hK ε q.1.1 - coordHom hK ε q.1.2),
    q.2.1 - (q.2.1 - q.2.2) / (coordHom hK ε q.1.1 - coordHom hK ε q.1.2) *
      coordHom hK ε q.1.1)

variable {hK}

theorem mem_omatch {Q : Finset K} {ε : Fin 2} {g : K × K} {w : K} :
    w ∈ omatch hK Q ε g ↔ w ∈ Q ∧ g.1 * coordHom hK ε w + g.2 ∈ Q := mem_filter

theorem omatch_subset (Q : Finset K) (ε : Fin 2) (g : K × K) : omatch hK Q ε g ⊆ Q :=
  filter_subset _ _

theorem omatch_mono {Q Q' : Finset K} (h : Q ⊆ Q') (ε : Fin 2) (g : K × K) :
    omatch hK Q ε g ⊆ omatch hK Q' ε g := fun w hw => by
  rw [mem_omatch] at hw ⊢
  exact ⟨h hw.1, h hw.2⟩

theorem omotion_fst (ε : Fin 2) (q : (K × K) × (K × K)) :
    (omotion hK ε q).1 * coordHom hK ε q.1.1 + (omotion hK ε q).2 = q.2.1 := by
  simp only [omotion]; ring

theorem omotion_snd (ε : Fin 2) {q : (K × K) × (K × K)} (h : q.1.1 ≠ q.1.2) :
    (omotion hK ε q).1 * coordHom hK ε q.1.2 + (omotion hK ε q).2 = q.2.2 := by
  have hd : coordHom hK ε q.1.1 - coordHom hK ε q.1.2 ≠ 0 :=
    sub_ne_zero.2 fun e => h ((coordHom hK ε).injective e)
  simp only [omotion]
  field_simp
  ring

/-- The in-order motion maps the difference of the source segment to that of the target. -/
theorem omotion_sub (ε : Fin 2) {q : (K × K) × (K × K)} (h : q.1.1 ≠ q.1.2) :
    q.2.2 - q.2.1 = (omotion hK ε q).1 * (coordHom hK ε q.1.2 - coordHom hK ε q.1.1) := by
  rw [← omotion_snd (hK := hK) ε h, ← omotion_fst (hK := hK) ε q]; ring

theorem coordHom_coordHom (c ε : Fin 2) (w : K) :
    coordHom hK c (coordHom hK ε w) = coordHom hK (c + ε) w := by
  fin_cases c <;> fin_cases ε <;>
    simp [coordHom_zero, coordHom_one, conjRing_conjRing]

theorem norm_coordHom (ε : Fin 2) (z : K) : ‖((coordHom hK ε z : K) : ℂ)‖ = ‖(z : ℂ)‖ := by
  fin_cases ε
  · simp [coordHom_zero]
  · simp [coordHom_one, conjRing_coe]

/-- For segments of equal length the in-order motions have `|u| = 1`. -/
theorem norm_omotion (ε : Fin 2) {q : (K × K) × (K × K)} (h : q.1.1 ≠ q.1.2)
    (hlen : ‖(q.1.1 : ℂ) - q.1.2‖ = ‖(q.2.1 : ℂ) - q.2.2‖) : ‖((omotion hK ε q).1 : ℂ)‖ = 1 := by
  have hd : (q.1.1 : ℂ) - q.1.2 ≠ 0 := sub_ne_zero.2 fun e => h (Subtype.ext e)
  have hn : ‖(q.1.1 : ℂ) - q.1.2‖ ≠ 0 := norm_ne_zero_iff.2 hd
  have e1 : ((coordHom hK ε q.1.1 - coordHom hK ε q.1.2 : K) : ℂ) =
      ((coordHom hK ε (q.1.1 - q.1.2) : K) : ℂ) := by rw [map_sub]
  simp only [omotion]
  rw [IntermediateField.coe_div, norm_div, e1, norm_coordHom, AddSubgroupClass.coe_sub,
    AddSubgroupClass.coe_sub, ← hlen, div_self hn]

end Motions

section Places

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {𝔭 : HeightOneSpectrum (𝓞 K)}

/-- The motion `w ↦ u σ_ε(w) + t` is a unit at `𝔭` for the normalization `a`: its multiplier
`u a_ε/a₀`, from the normalized input coordinate `ε` to the normalized output coordinate `0`, has
valuation one. (The multiplier from the input coordinate `1 + ε` to the output coordinate `1`,
`ū a_{1+ε}/a₁`, is its inverse when `|u| = 1`.) -/
def OUnit (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K) (𝔭 : HeightOneSpectrum (𝓞 K)) (ε : Fin 2)
    (u : K) : Prop :=
  𝔭.valuation K (u * a 𝔭 ε / a 𝔭 0) = 1

noncomputable instance (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K) (𝔭 : HeightOneSpectrum (𝓞 K))
    (ε : Fin 2) (u : K) : Decidable (OUnit a 𝔭 ε u) :=
  inferInstanceAs (Decidable (_ = _))

/-- An expanding multiplier forces a residue: if the outputs `o, o'` are integral in the
coordinate `c` at `𝔭`, their difference there is `m` times the difference of the inputs `w, w'`
in the coordinate `c'`, and `v(a_c) < v(m) v(a_{c'})`, then `w, w'` have the same first residue
in the coordinate `c'`. -/
theorem sameRes_of_expanding {c c' : Fin 2} {m w w' o o' : K}
    (ho : NInt hK a z₀ 𝔭 c o) (ho' : NInt hK a z₀ 𝔭 c o')
    (hdiff : coordHom hK c o' - coordHom hK c o = m * (coordHom hK c' w' - coordHom hK c' w))
    (hm : 𝔭.valuation K (a 𝔭 c) < 𝔭.valuation K m * 𝔭.valuation K (a 𝔭 c')) :
    SameRes hK a 𝔭 c' w w' := by
  unfold SameRes orderVector
  by_contra hns
  push Not at hns
  have h1 := val_sub_le_of_int ho ho'
  rw [hdiff, Valuation.map_mul] at h1
  have h2 : 𝔭.valuation K m * 𝔭.valuation K (a 𝔭 c') ≤
      𝔭.valuation K m * 𝔭.valuation K (coordHom hK c' w' - coordHom hK c' w) :=
    mul_le_mul' le_rfl hns
  exact absurd (hm.trans_le (h2.trans h1)) (lt_irrefl _)

omit [NumberField K] in
theorem mul_a_swap (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K) (ε : Fin 2) :
    a 𝔭 ε * a 𝔭 (1 + ε) = a 𝔭 0 * a 𝔭 1 := by
  fin_cases ε
  · simp
  · simp only [Fin.mk_one, Fin.isValue]
    rw [show (1 + 1 : Fin 2) = 0 from rfl, mul_comm]

/-- **A nonunit motion forces an input residue** (Section 15: "Otherwise one input residue ...
[is] constant on the point matches, by taking differences of matches"). For `|u| = 1` and a motion
`w ↦ u σ_ε(w) + t` that is not a unit at `𝔭`, the points of a set `Q` of points integral in both
coordinates at `𝔭` that it maps into `Q` all have the same first residue in one coordinate. -/
theorem exists_forced_coord (ha : ∀ c, a 𝔭 c ≠ 0) {u t : K} (hu : ‖(u : ℂ)‖ = 1) {ε : Fin 2}
    (hnu : ¬ OUnit a 𝔭 ε u) {Q : Finset K} (hQ : ∀ x ∈ Q, ∀ c, NInt hK a z₀ 𝔭 c x) :
    ∃ c : Fin 2, ∀ w ∈ omatch hK Q ε (u, t), ∀ w' ∈ omatch hK Q ε (u, t),
      SameRes hK a 𝔭 c w w' := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hpos : ∀ c, 0 < 𝔭.valuation K (a 𝔭 c) := fun c =>
    (Valuation.pos_iff _).2 (ha c)
  set μ : K := u * a 𝔭 ε / a 𝔭 0 with hμ
  have hμa : μ * a 𝔭 0 = u * a 𝔭 ε := by rw [hμ]; field_simp [ha 0]
  unfold OUnit at hnu
  rw [← hμ] at hnu
  rcases lt_or_gt_of_ne hnu with hlt | hgt
  · -- the multiplier to the output coordinate `1` expands
    refine ⟨1 + ε, fun w hw w' hw' => ?_⟩
    rw [mem_omatch] at hw hw'
    set ν : K := coordHom hK 1 u * a 𝔭 (1 + ε) / a 𝔭 1 with hν
    have hνa : ν * a 𝔭 1 = coordHom hK 1 u * a 𝔭 (1 + ε) := by rw [hν]; field_simp [ha 1]
    have hμν : μ * ν = 1 := by
      have huc : u * coordHom hK 1 u = 1 := by
        rw [coordHom_one]; exact mul_conj_eq_one hu
      have hsw := mul_a_swap (𝔭 := 𝔭) a ε
      rw [hμ, hν, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (ha 0) (ha 1))]
      calc u * a 𝔭 ε * (coordHom hK 1 u * a 𝔭 (1 + ε))
          = (u * coordHom hK 1 u) * (a 𝔭 ε * a 𝔭 (1 + ε)) := by ring
        _ = a 𝔭 0 * a 𝔭 1 := by rw [huc, hsw, one_mul]
    have hvν : 1 < 𝔭.valuation K ν := by
      have h := congrArg (𝔭.valuation K) hμν
      rw [Valuation.map_mul, Valuation.map_one] at h
      by_contra hle
      push Not at hle
      have : 𝔭.valuation K μ * 𝔭.valuation K ν < 1 :=
        calc 𝔭.valuation K μ * 𝔭.valuation K ν ≤ 𝔭.valuation K μ * 1 := mul_le_mul' le_rfl hle
          _ = 𝔭.valuation K μ := mul_one _
          _ < 1 := hlt
      exact absurd h (ne_of_lt this)
    refine sameRes_of_expanding (c := 1) (m := coordHom hK 1 u) (hQ _ hw.2 1) (hQ _ hw'.2 1) ?_ ?_
    · simp only [map_add, map_mul, coordHom_coordHom]; ring
    · have h := congrArg (𝔭.valuation K) hνa
      rw [Valuation.map_mul, Valuation.map_mul] at h
      rw [← h]
      calc 𝔭.valuation K (a 𝔭 1) = 1 * 𝔭.valuation K (a 𝔭 1) := (one_mul _).symm
        _ < 𝔭.valuation K ν * 𝔭.valuation K (a 𝔭 1) :=
          (mul_lt_mul_iff_left₀ (hpos 1)).2 hvν
  · -- the multiplier to the output coordinate `0` expands
    refine ⟨ε, fun w hw w' hw' => ?_⟩
    rw [mem_omatch] at hw hw'
    refine sameRes_of_expanding (c := 0) (m := u) (hQ _ hw.2 0) (hQ _ hw'.2 0) ?_ ?_
    · simp only [map_add, map_mul, coordHom_zero, RingHom.id_apply]; ring
    · have h := congrArg (𝔭.valuation K) hμa
      rw [Valuation.map_mul, Valuation.map_mul] at h
      rw [← h]
      calc 𝔭.valuation K (a 𝔭 0) = 1 * 𝔭.valuation K (a 𝔭 0) := (one_mul _).symm
        _ < 𝔭.valuation K μ * 𝔭.valuation K (a 𝔭 0) :=
          (mul_lt_mul_iff_left₀ (hpos 0)).2 hgt

/-- **Orders at a unit place**: if `y' − x' = u (σ_ε y − σ_ε x)` and the motion is a unit at `𝔭`,
then `v(y' − x') = v(a₀) v(σ_ε y − σ_ε x)/v(a_ε)`. -/
theorem val_sub_of_oUnit (ha : ∀ c, a 𝔭 c ≠ 0) {ε : Fin 2} {u x y x' y' : K}
    (hun : OUnit a 𝔭 ε u) (hmul : y' - x' = u * (coordHom hK ε y - coordHom hK ε x)) :
    𝔭.valuation K (y' - x') = 𝔭.valuation K (a 𝔭 0) *
      𝔭.valuation K (coordHom hK ε y - coordHom hK ε x) / 𝔭.valuation K (a 𝔭 ε) := by
  have hε : 𝔭.valuation K (a 𝔭 ε) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha ε)
  have hu : u = (u * a 𝔭 ε / a 𝔭 0) * a 𝔭 0 / a 𝔭 ε := by field_simp [ha 0, ha ε]
  unfold OUnit at hun
  rw [eq_div_iff hε, hmul, hu, Valuation.map_mul, map_div₀, Valuation.map_mul, hun, one_mul]
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hε]

variable (hK) in
/-- The squared length `(y − x)(ȳ − x̄)` of the segment `(x, y)`, as an element of `K`. -/
noncomputable def sqLen (x y : K) : K := (y - x) * conjRing K hK (y - x)

omit [NumberField K] in
/-- Segments of equal length have the same squared length in `K`. -/
theorem sqLen_eq {x y x' y' : K} (h : ‖(y : ℂ) - x‖ = ‖(y' : ℂ) - x'‖) :
    sqLen hK x y = sqLen hK x' y' := by
  apply Subtype.ext
  simp only [sqLen, IntermediateField.coe_mul, conjRing_coe, AddSubgroupClass.coe_sub,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, h]

/-- **The two allocations** (Section 16): for a segment with ends integral in both coordinates at
`𝔭` and no double agreement there, the order of `y − x` is `v(a₀)` or `v(sqLen)/v(a₁)`. -/
theorem val_sub_two (ha : ∀ c, a 𝔭 c ≠ 0) {x y : K} (hx : ∀ c, NInt hK a z₀ 𝔭 c x)
    (hy : ∀ c, NInt hK a z₀ 𝔭 c y) (hnd : ¬ (SameRes hK a 𝔭 0 x y ∧ SameRes hK a 𝔭 1 x y)) :
    𝔭.valuation K (y - x) = 𝔭.valuation K (a 𝔭 0) ∨
      𝔭.valuation K (y - x) = 𝔭.valuation K (sqLen hK x y) / 𝔭.valuation K (a 𝔭 1) := by
  by_cases h0 : SameRes hK a 𝔭 0 x y
  · right
    have h1 : ¬ SameRes hK a 𝔭 1 x y := fun h1 => hnd ⟨h0, h1⟩
    have e := val_sub_eq_of_separated (hx 1) (hy 1) h1
    have hne : 𝔭.valuation K (a 𝔭 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 1)
    rw [eq_div_iff hne, sqLen, Valuation.map_mul, map_sub (conjRing K hK), ← coordHom_one hK, e]
  · left
    have e := val_sub_eq_of_separated (hx 0) (hy 0) h0
    rwa [coordHom_zero, RingHom.id_apply, RingHom.id_apply] at e

/-- At a place where the segment `(x, y)` has no hit, `v(sqLen)/v(a₁) = v(a₀)`. -/
theorem val_sqLen_of_no_hit (ha : ∀ c, a 𝔭 c ≠ 0) {x y : K} (hx : ∀ c, NInt hK a z₀ 𝔭 c x)
    (hy : ∀ c, NInt hK a z₀ 𝔭 c y) (h0 : ¬ SameRes hK a 𝔭 0 x y)
    (h1 : ¬ SameRes hK a 𝔭 1 x y) :
    𝔭.valuation K (sqLen hK x y) / 𝔭.valuation K (a 𝔭 1) = 𝔭.valuation K (a 𝔭 0) := by
  have e0 := val_sub_eq_of_separated (hx 0) (hy 0) h0
  have e1 := val_sub_eq_of_separated (hx 1) (hy 1) h1
  have hne : 𝔭.valuation K (a 𝔭 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 1)
  rw [div_eq_iff hne, sqLen, Valuation.map_mul, map_sub (conjRing K hK), ← coordHom_one hK, e1]
  rw [coordHom_zero, RingHom.id_apply, RingHom.id_apply] at e0
  rw [e0]

/-- At a place where the segment `(x, y)` has no hit, `v(a₀) v(σ_ε y − σ_ε x)/v(a_ε) = v(a₀)`. -/
theorem val_pred_of_no_hit (ha : ∀ c, a 𝔭 c ≠ 0) {x y : K} (hx : ∀ c, NInt hK a z₀ 𝔭 c x)
    (hy : ∀ c, NInt hK a z₀ 𝔭 c y) (hs : ∀ c, ¬ SameRes hK a 𝔭 c x y) (ε : Fin 2) :
    𝔭.valuation K (a 𝔭 0) * 𝔭.valuation K (coordHom hK ε y - coordHom hK ε x) /
      𝔭.valuation K (a 𝔭 ε) = 𝔭.valuation K (a 𝔭 0) := by
  have e := val_sub_eq_of_separated (hx ε) (hy ε) (hs ε)
  have hne : 𝔭.valuation K (a 𝔭 ε) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha ε)
  rw [e, mul_div_assoc, div_self hne, mul_one]

end Places

section GuthKatz

variable {K : IntermediateField ℚ ℂ} {hK : ConjStable K}

/-- The points of `Q` that `w ↦ u σ_ε(w) + t` maps into `Q` are at most the points of
`ι(Q ∪ σ₁Q)` that the direct motion `z ↦ ιu z + ιt` maps into that set (Section 9.1: "by
reflecting the source set if necessary and applying the theorem on its union with the
target"). -/
theorem card_omatch_le (Q : Finset K) (ε : Fin 2) (g : K × K) :
    #(omatch hK Q ε g) ≤ #(matchSet ((Q ∪ Q.image (conjRing K hK)).image (algebraMap K ℂ))
      (algebraMap K ℂ g.1) (algebraMap K ℂ g.2)) := by
  classical
  refine card_le_card_of_injOn (fun w => algebraMap K ℂ (coordHom hK ε w)) ?_ ?_
  · intro w hw
    rw [mem_coe, mem_omatch] at hw
    simp only [coe_filter, matchSet, Set.mem_ofPred_eq, mem_image, mem_union]
    refine ⟨⟨coordHom hK ε w, ?_, rfl⟩, g.1 * coordHom hK ε w + g.2, Or.inl hw.2, by
      rw [map_add, map_mul]⟩
    fin_cases ε
    · left; simpa [coordHom_zero] using hw.1
    · right; exact ⟨w, hw.1, by simp [coordHom_one]⟩
  · intro w _ w' _ h
    exact (coordHom hK ε).injective ((algebraMap K ℂ).injective h)

/-- **The bound of Guth and Katz in either orientation**: over motions `w ↦ u σ_ε(w) + t` with
`|u| = 1` and at least `l ≥ 2` matches on `Q`, `∑ k_g² ≤ 8C|Q|³(4 + 6 log(|Q|/l))`, where `C` is
the constant of `RichMotionTail`. -/
theorem sum_sq_omatch_le {C l : ℝ} (hC : 0 ≤ C) (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C)
    (hl : 2 ≤ l) (Q : Finset K) (hlQ : l ≤ #Q) (ε : Fin 2) (M : Finset (K × K))
    (hM : ∀ g ∈ M, ‖(g.1 : ℂ)‖ = 1 ∧ l ≤ (#(omatch hK Q ε g) : ℝ)) :
    ∑ g ∈ M, (#(omatch hK Q ε g) : ℝ) ^ 2 ≤
      8 * C * (#Q : ℝ) ^ 3 * (4 + 6 * Real.log (#Q / l)) := by
  classical
  set Q' : Finset ℂ := (Q ∪ Q.image (conjRing K hK)).image (algebraMap K ℂ) with hQ'
  have hQ'card : (#Q' : ℝ) ≤ 2 * #Q := by
    have h1 : #Q' ≤ #(Q ∪ Q.image (conjRing K hK)) := card_image_le
    have h2 : #(Q ∪ Q.image (conjRing K hK)) ≤ #Q + #(Q.image (conjRing K hK)) :=
      card_union_le _ _
    have h3 : #(Q.image (conjRing K hK)) ≤ #Q := card_image_le
    have : #Q' ≤ 2 * #Q := by omega
    exact_mod_cast this
  refine sum_sq_le_of_tail (fun g : K × K => (#(omatch hK Q ε g) : ℝ)) (by linarith)
    (by positivity) M ?_ ?_ hlQ
  · intro S hS r hr hSr
    have hr2 : 2 ≤ r := hl.trans hr
    have hinj : Function.Injective (Prod.map (algebraMap K ℂ) (algebraMap K ℂ)) :=
      (algebraMap K ℂ).injective.prodMap (algebraMap K ℂ).injective
    have h := hGK Q' (S.image (Prod.map (algebraMap K ℂ) (algebraMap K ℂ))) r hr2 (by
      intro m hm
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hm
      refine ⟨(hM g (hS hg)).1, ?_⟩
      exact (hSr g hg).trans (by exact_mod_cast card_omatch_le Q ε g))
    rw [card_image_of_injective _ hinj] at h
    have hr0 : 0 < r ^ 2 := by positivity
    calc (#S : ℝ) ≤ C * (#Q' : ℝ) ^ 3 / r ^ 2 := h
      _ ≤ C * (2 * #Q : ℝ) ^ 3 / r ^ 2 := by
          gcongr
      _ = 8 * C * (#Q : ℝ) ^ 3 / r ^ 2 := by ring
  · intro g hg
    exact ⟨(hM g hg).2, by exact_mod_cast card_le_card (omatch_subset Q ε g)⟩

/-- **Comparisons at a motion** (Section 16: "A comparison in order has a first match internal to
`U_j`, so at `g` there are at most `k_g l_g` such comparisons"): for segments from `G` to `Q`, the
comparisons whose in-order motion of orientation `ε` is `g` number at most
`|omatch G g| · |omatch Q g|`. -/
theorem card_cmp_motion_le {E : Finset (K × K)} {G Q : Finset K}
    (hE : ∀ e ∈ E, e.1 ∈ G ∧ e.2 ∈ Q ∧ e.1 ≠ e.2) (ε : Fin 2) (g : K × K) :
    #((cmpBetween E E).filter fun q => omotion hK ε q = g) ≤
      #(omatch hK G ε g) * #(omatch hK Q ε g) := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun q => (q.1.1, q.1.2)) ?_ ?_
  · intro q hq
    rw [mem_coe, mem_filter, mem_cmpBetween] at hq
    obtain ⟨⟨h1, h2, _⟩, hg⟩ := hq
    obtain ⟨hx, hy, hxy⟩ := hE _ h1
    obtain ⟨hx', hy', _⟩ := hE _ h2
    rw [mem_coe, mem_product, mem_omatch, mem_omatch]
    refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩⟩
    · rw [← hg, omotion_fst]; exact hx'
    · rw [← hg, omotion_snd ε hxy]; exact hy'
  · intro q hq q' hq' h
    rw [mem_coe, mem_filter, mem_cmpBetween] at hq hq'
    simp only [Prod.mk.injEq] at h
    have hxy : q.1.1 ≠ q.1.2 := (hE _ hq.1.1).2.2
    have hxy' : q'.1.1 ≠ q'.1.2 := (hE _ hq'.1.1).2.2
    have e1 : q.2.1 = q'.2.1 := by
      rw [← omotion_fst (hK := hK) ε q, ← omotion_fst (hK := hK) ε q', hq.2, hq'.2, h.1]
    have e2 : q.2.2 = q'.2.2 := by
      rw [← omotion_snd (hK := hK) ε hxy, ← omotion_snd (hK := hK) ε hxy', hq.2, hq'.2, h.2]
    exact Prod.ext (Prod.ext h.1 h.2) (Prod.ext e1 e2)

/-- The comparisons whose in-order motion of orientation `ε` lies in `B` number at most
`∑_{g ∈ B} |omatch G g| · |omatch Q g|`. -/
theorem card_cmp_motions_le {E : Finset (K × K)} {G Q : Finset K}
    (hE : ∀ e ∈ E, e.1 ∈ G ∧ e.2 ∈ Q ∧ e.1 ≠ e.2) (ε : Fin 2) (B : Finset (K × K)) :
    #((cmpBetween E E).filter fun q => omotion hK ε q ∈ B) ≤
      ∑ g ∈ B, #(omatch hK G ε g) * #(omatch hK Q ε g) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := omotion hK ε) (t := B)
    (s := (cmpBetween E E).filter fun q => omotion hK ε q ∈ B) (fun q hq => (mem_filter.1 hq).2)]
  refine sum_le_sum fun g _ => ?_
  refine le_trans (card_le_card ?_) (card_cmp_motion_le hE ε g)
  intro q hq
  rw [mem_filter, mem_filter] at hq
  rw [mem_filter]
  exact ⟨hq.1.1, hq.2⟩

end GuthKatz

end ArithmeticRigidity.AssertionB
