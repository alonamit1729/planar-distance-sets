/-
# Section 22.5 of Price's manuscript: the fibers of the projection and estimate (22.9)

The first half of the paragraph "Nonzero projection" of Section 22.5 of Price, *Distinct
distances in the plane* (Hexagon 2612.03581v1) reads:

> Let `T` count `ψ([x])` over the integer box of `B`, put `m₁ = |B|/T`, and set
> `Z = {αx : x ∈ ℤ^r, |x_i| ≤ 8M_i, ψ([x]) = 0}`.
> The number of values of `z` is at most `O(1)^r T` by covering the larger box by translates.
> Also `T ≤ e^{R¹⁰}` because only short indices matter. We have
> `m₁ ≤ |Z| ≤ |Z − Z| ≤ O(1)^r m₁`.
> For the lower bound use differences in a largest projection fiber of `B`. For the upper
> bound add to `Z − Z` representatives in `B` for all `T` values. These translates are
> disjoint since equal evaluations in these enlarged boxes give equal classes by the short
> relations. The enlarged box has size `O(1)^r |B|` by properness of the original one. Also
> `Z` contains the longest progression.
> Fix `z ≠ 0` and `u`. Subtracting one solution from each other one, both differences belong
> to `Z` by (22.7), and the second is `u` times the first. Thus by (22.4) and the bound on
> `Z − Z`, the number of source displacements for these data is at most
> `m₁ exp(O(r + 1) − c₁ h(u)/d)`. (22.9)

Here `z = ψ([c + x])` for a solution `t + αy = u(s + αx)` of (22.6), with `c` the lifted
offset of Section 22.4.

The first part of the file is combinatorics of two additive maps on `ℤ^r`: an evaluation
`ev : ℤ^r → K` (here `x ↦ αx`) and a projection `π : ℤ^r → G` (here `x ↦ ψ([x])`).

* `image_intBox_mul_subset`, `card_image_intBox_mul_le`: the image of the box of widths
  `T M_i` is covered by `(2T + 1)^r` translates of the image of the box of widths `M_i`.
* `zeroFiber` is the set `Z`. `card_image_le_mul_card_zeroFiber`: `|B| ≤ T |Z|`, which is
  `m₁ ≤ |Z|`. `card_image_mul_card_sub_le`: `T |Z − Z| ≤ 35^r |B|`, which is
  `|Z − Z| ≤ 35^r m₁`, if every integer vector `x` with `|x_i| ≤ 34 M_i` and `ev x = 0` has
  `π x = 0`. Properness of `B` is not used: the box of widths `17 M_i` is covered by `35^r`
  translates of `B`.
* `sources` is the set of the source displacements `v = s + ev x` of the solutions
  `t + ev y = u (s + ev x)`, `|x_i|, |y_i| ≤ 4M_i`, with `π x` and `π y` prescribed.
  `card_sources_le`: it has at most `|Z ∩ uZ|` elements. `card_sources_mul_le`: by (22.4),
  if `π e_i = 0` and `ev e_i ≠ 0` for one index `i` with `h(u) ≤ log(8M_i + 1)`, then
  `T · |sources| ≤ |B| exp(18 r − h(u)/(14 d))`, `d = [K : ℚ]`.

The second part reads this in the module `W_* = E^r / N_H` of the files `ModuleOverE.lean`
and `LongIndices.lean`, with widths `M_i` that are positive integers.

* `evInt`, `projInt`: the two maps `x ↦ αx` and `x ↦ ψ([x])` on integer vectors.
* `projInt_eq_zero_of_evInt_eq_zero`: equal evaluations give equal classes, for `H ≥ 34`.
* `card_image_projInt_le`, `card_image_projInt_le_exp`: `ψ([x])` depends only on the short
  coordinates of `x`, so `T ≤ ∏_{i short} (2M_i + 1) ≤ e^{R¹⁰}` when the short widths are at
  most `e^{R⁸}`, `r ≤ R` and `R ≥ 2`.
* `card_image_projLong_add_le`: the classes `z = ψ([c + x])`, `|x_i| ≤ 4M_i`, take at most
  `9^r T` values.
* `sourcesProj`: the source displacements of the solutions of (22.6) with rotation `u` whose
  class `ψ([c + x])` is `z`. `card_sourcesProj_mul_le` is **estimate (22.9)** with (22.7) as a
  hypothesis, and `card_sourcesProj_mul_le_of_two_witnesses` is (22.9) for the lifted offsets
  of a two-witness offset pair: `T · |sourcesProj| ≤ |B| exp(18 r − h(u)/(14 d))`. So the
  constant `O(r + 1)` is `18 r` and `c₁ = 1/14`.
-/
import ArithmeticRigidity.AssertionB.LongIndices

open Finset Module NumberField
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

/-! ### Covering a box by translates of a smaller one -/

section Covering

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [AddCommGroup A] [DecidableEq A]

/-- "Covering the larger box by translates": under an additive map `f`, the image of the box
of widths `T M_i` lies in the image of the box of widths `M_i` plus the images of the
vectors `(q_i (2M_i + 1))_i`, `|q_i| ≤ T`. -/
theorem image_intBox_mul_subset (f : (ι → ℤ) →+ A) (M : ι → ℕ) (T : ℕ) :
    (intBox fun i => T * M i).image f ⊆
      (intBox M).image f +
        (intBox fun _ : ι => T).image fun q => f fun i => q i * (2 * M i + 1) := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
  have hx' : ∀ i, |x i| ≤ (T : ℤ) * (M i : ℤ) := fun i => by
    have := mem_intBox.1 hx i
    push_cast at this
    exact this
  choose q ρ hqρ hq hρ using fun i => exists_centred_div (hx' i)
  refine Finset.mem_add.2 ⟨f ρ, Finset.mem_image.2 ⟨ρ, mem_intBox.2 hρ, rfl⟩,
    f fun i => q i * (2 * M i + 1), Finset.mem_image.2 ⟨q, mem_intBox.2 hq, rfl⟩, ?_⟩
  rw [← map_add]
  congr 1
  funext i
  rw [Pi.add_apply, hqρ i, add_comm]

/-- The image of the box of widths `T M_i` has at most `(2T + 1)^r` times as many elements as
the image of the box of widths `M_i`. -/
theorem card_image_intBox_mul_le (f : (ι → ℤ) →+ A) (M : ι → ℕ) (T : ℕ) :
    #((intBox fun i => T * M i).image f) ≤
      (2 * T + 1) ^ Fintype.card ι * #((intBox M).image f) := by
  refine (Finset.card_le_card (image_intBox_mul_subset f M T)).trans ?_
  refine Finset.card_add_le.trans ?_
  rw [mul_comm]
  refine Nat.mul_le_mul_right _ (Finset.card_image_le.trans ?_)
  rw [card_intBox, Finset.prod_const, Finset.card_univ]

end Covering

/-! ### The set `Z` and the two bounds `m₁ ≤ |Z|`, `|Z − Z| ≤ 35^r m₁` -/

section Fibers

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K G : Type*} [AddCommGroup K]
  [DecidableEq K] [AddCommGroup G] [DecidableEq G]

/-- The set `Z` of Section 22.5: the evaluations of the integer vectors `x` with
`|x_i| ≤ 8M_i` whose projection is zero. -/
def zeroFiber (ev : (ι → ℤ) →+ K) (π : (ι → ℤ) →+ G) (M : ι → ℕ) : Finset K :=
  ((intBox fun i => 8 * M i).filter fun x => π x = 0).image ev

theorem mem_zeroFiber {ev : (ι → ℤ) →+ K} {π : (ι → ℤ) →+ G} {M : ι → ℕ} {ζ : K} :
    ζ ∈ zeroFiber ev π M ↔ ∃ x : ι → ℤ, (∀ i, |x i| ≤ 8 * M i) ∧ π x = 0 ∧ ev x = ζ := by
  simp only [zeroFiber, Finset.mem_image, Finset.mem_filter, mem_intBox, Nat.cast_mul,
    Nat.cast_ofNat, and_assoc]

theorem zero_mem_zeroFiber (ev : (ι → ℤ) →+ K) (π : (ι → ℤ) →+ G) (M : ι → ℕ) :
    (0 : K) ∈ zeroFiber ev π M :=
  mem_zeroFiber.2 ⟨0, fun i => by rw [Pi.zero_apply, abs_zero]; positivity, map_zero π,
    map_zero ev⟩

/-- `Z ⊆ Z − Z`, since `0 ∈ Z`. -/
theorem zeroFiber_subset_sub (ev : (ι → ℤ) →+ K) (π : (ι → ℤ) →+ G) (M : ι → ℕ) :
    zeroFiber ev π M ⊆ zeroFiber ev π M - zeroFiber ev π M := fun ζ hζ =>
  Finset.mem_sub.2 ⟨ζ, hζ, 0, zero_mem_zeroFiber ev π M, sub_zero ζ⟩

/-- **The lower bound `m₁ ≤ |Z|`**, as `|B| ≤ T |Z|`: the image of the box of widths `M_i`
under `ev` has at most `T |Z|` elements, `T` the number of values of `π` on that box.
"Use differences in a projection fiber of `B`." -/
theorem card_image_le_mul_card_zeroFiber (ev : (ι → ℤ) →+ K) (π : (ι → ℤ) →+ G)
    (M : ι → ℕ) : #((intBox M).image ev) ≤ #((intBox M).image π) * #(zeroFiber ev π M) := by
  have hsub : (intBox M).image ev ⊆ ((intBox M).image π).biUnion fun τ =>
      ((intBox M).filter fun x => π x = τ).image ev := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    exact Finset.mem_biUnion.2 ⟨π x, Finset.mem_image_of_mem π hx,
      Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (#(zeroFiber ev π M)) fun τ _ => ?_).trans ?_
  · rcases ((intBox M).filter fun x => π x = τ).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
    · rw [h, Finset.image_empty, Finset.card_empty]
      exact Nat.zero_le _
    · rw [Finset.mem_filter, mem_intBox] at hx₀
      refine Finset.card_le_card_of_injOn (fun b => b - ev x₀) ?_ ?_
      · intro b hb
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
        rw [Finset.mem_filter, mem_intBox] at hx
        refine mem_zeroFiber.2 ⟨x - x₀, fun i => ?_, ?_, map_sub ev x x₀⟩
        · have h1 := hx.1 i
          have h2 := hx₀.1 i
          rw [Pi.sub_apply]
          rw [abs_le] at h1 h2 ⊢
          constructor <;> linarith
        · rw [map_sub, hx.2, hx₀.2, sub_self]
      · intro b _ b' _ h
        exact sub_left_injective h
  · rw [smul_eq_mul]

/-- **The upper bound, first form**: `T |Z − Z|` is at most the size of the image of the box
of widths `17 M_i`. "Add to `Z − Z` representatives in `B` for all `T` values. These
translates are disjoint since equal evaluations in these enlarged boxes give equal classes by
the short relations." The hypothesis is that an integer vector `x` with `|x_i| ≤ 34 M_i` and
`ev x = 0` has `π x = 0`. -/
theorem card_image_mul_card_sub_le_image (ev : (ι → ℤ) →+ K) (π : (ι → ℤ) →+ G) (M : ι → ℕ)
    (h34 : ∀ x : ι → ℤ, (∀ i, |x i| ≤ 34 * M i) → ev x = 0 → π x = 0) :
    #((intBox M).image π) * #(zeroFiber ev π M - zeroFiber ev π M) ≤
      #((intBox fun i => 17 * M i).image ev) := by
  have hrep : ∀ τ ∈ (intBox M).image π, ∃ x ∈ intBox M, π x = τ := fun τ hτ => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hτ
    exact ⟨x, hx, rfl⟩
  choose! rep hrepmem hrepπ using hrep
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => ev (rep p.1) + p.2) ?_ ?_
  · rintro ⟨τ, ζ⟩ hp
    obtain ⟨hτ, hζ⟩ := Finset.mem_product.1 hp
    obtain ⟨ζ₁, hζ₁, ζ₂, hζ₂, rfl⟩ := Finset.mem_sub.1 hζ
    obtain ⟨a, ha, -, rfl⟩ := mem_zeroFiber.1 hζ₁
    obtain ⟨b, hb, -, rfl⟩ := mem_zeroFiber.1 hζ₂
    refine Finset.mem_image.2 ⟨rep τ + a - b, mem_intBox.2 fun i => ?_, ?_⟩
    · have h1 := mem_intBox.1 (hrepmem τ hτ) i
      have h2 := ha i
      have h3 := hb i
      rw [Pi.sub_apply, Pi.add_apply]
      push_cast
      rw [abs_le] at h1 h2 h3 ⊢
      constructor <;> linarith
    · rw [map_sub, map_add, add_sub_assoc]
  · rintro ⟨τ, ζ⟩ hp ⟨τ', ζ'⟩ hp' h
    obtain ⟨hτ, hζ⟩ := Finset.mem_product.1 hp
    obtain ⟨hτ', hζ'⟩ := Finset.mem_product.1 hp'
    obtain ⟨ζ₁, hζ₁, ζ₂, hζ₂, hζe⟩ := Finset.mem_sub.1 hζ
    obtain ⟨a, ha, haπ, hae⟩ := mem_zeroFiber.1 hζ₁
    obtain ⟨b, hb, hbπ, hbe⟩ := mem_zeroFiber.1 hζ₂
    obtain ⟨ζ₁', hζ₁', ζ₂', hζ₂', hζe'⟩ := Finset.mem_sub.1 hζ'
    obtain ⟨a', ha', haπ', hae'⟩ := mem_zeroFiber.1 hζ₁'
    obtain ⟨b', hb', hbπ', hbe'⟩ := mem_zeroFiber.1 hζ₂'
    have h' : ev (rep τ) + ζ = ev (rep τ') + ζ' := h
    have hτeq : τ = τ' := by
      have hz : ev (rep τ + a - b - (rep τ' + a' - b')) = 0 := by
        rw [map_sub, map_sub, map_add, map_sub, map_add, hae, hbe, hae', hbe', sub_eq_zero,
          add_sub_assoc, add_sub_assoc, hζe, hζe']
        exact h'
      have hbd : ∀ i, |(rep τ + a - b - (rep τ' + a' - b')) i| ≤ 34 * M i := fun i => by
        have h1 := mem_intBox.1 (hrepmem τ hτ) i
        have h1' := mem_intBox.1 (hrepmem τ' hτ') i
        have h2 := ha i
        have h3 := hb i
        have h2' := ha' i
        have h3' := hb' i
        simp only [Pi.sub_apply, Pi.add_apply]
        rw [abs_le] at h1 h1' h2 h3 h2' h3' ⊢
        constructor <;> linarith
      have hπ0 := h34 _ hbd hz
      rw [map_sub, map_sub, map_add, map_sub, map_add, hrepπ τ hτ, hrepπ τ' hτ', haπ, hbπ,
        haπ', hbπ', add_zero, sub_zero, add_zero, sub_zero, sub_eq_zero] at hπ0
      exact hπ0
    subst hτeq
    exact Prod.ext rfl (add_left_cancel h')

/-- **The upper bound `|Z − Z| ≤ 35^r m₁`**, as `T |Z − Z| ≤ 35^r |B|`. -/
theorem card_image_mul_card_sub_le (ev : (ι → ℤ) →+ K) (π : (ι → ℤ) →+ G) (M : ι → ℕ)
    (h34 : ∀ x : ι → ℤ, (∀ i, |x i| ≤ 34 * M i) → ev x = 0 → π x = 0) :
    #((intBox M).image π) * #(zeroFiber ev π M - zeroFiber ev π M) ≤
      35 ^ Fintype.card ι * #((intBox M).image ev) :=
  (card_image_mul_card_sub_le_image ev π M h34).trans (card_image_intBox_mul_le ev M 17)

/-- The box of widths `M_i` is not empty, so `T ≥ 1`. -/
theorem card_image_intBox_pos {A : Type*} [DecidableEq A] (f : (ι → ℤ) → A) (M : ι → ℕ) :
    1 ≤ #((intBox M).image f) :=
  Finset.card_pos.2 ⟨f 0, Finset.mem_image_of_mem f
    (mem_intBox.2 fun i => by rw [Pi.zero_apply, abs_zero]; positivity)⟩

/-- `|Z − Z| ≤ 35^r |Z|`: the set `Z` has small doubling. -/
theorem card_zeroFiber_sub_le (ev : (ι → ℤ) →+ K) (π : (ι → ℤ) →+ G) (M : ι → ℕ)
    (h34 : ∀ x : ι → ℤ, (∀ i, |x i| ≤ 34 * M i) → ev x = 0 → π x = 0) :
    #(zeroFiber ev π M - zeroFiber ev π M) ≤ 35 ^ Fintype.card ι * #(zeroFiber ev π M) := by
  have h1 := card_image_mul_card_sub_le ev π M h34
  have h2 := card_image_le_mul_card_zeroFiber ev π M
  have hT : 0 < #((intBox M).image π) := card_image_intBox_pos π M
  refine Nat.le_of_mul_le_mul_left ?_ hT
  calc #((intBox M).image π) * #(zeroFiber ev π M - zeroFiber ev π M)
      ≤ 35 ^ Fintype.card ι * #((intBox M).image ev) := h1
    _ ≤ 35 ^ Fintype.card ι * (#((intBox M).image π) * #(zeroFiber ev π M)) :=
        Nat.mul_le_mul_left _ h2
    _ = #((intBox M).image π) * (35 ^ Fintype.card ι * #(zeroFiber ev π M)) := by ring

end Fibers

/-! ### Solutions with prescribed projections, and estimate (22.9) -/

section Sources

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K G : Type*} [Field K] [DecidableEq K]
  [AddCommGroup G] [DecidableEq G]

open Classical in
/-- The source displacements `v = s + ev x` of the solutions `t + ev y = u (s + ev x)` in
integer vectors `|x_i|, |y_i| ≤ 4M_i` with `π x = τ` and `π y = τ'`. -/
noncomputable def sources (ev : (ι → ℤ) →+ K) (π : (ι → ℤ) →+ G) (M : ι → ℕ) (u s t : K) (τ τ' : G) :
    Finset K :=
  ((intBox fun i => 4 * M i).filter fun x => π x = τ ∧
    ∃ y ∈ intBox fun i => 4 * M i, π y = τ' ∧ t + ev y = u * (s + ev x)).image
      fun x => s + ev x

theorem mem_sources {ev : (ι → ℤ) →+ K} {π : (ι → ℤ) →+ G} {M : ι → ℕ} {u s t : K}
    {τ τ' : G} {v : K} :
    v ∈ sources ev π M u s t τ τ' ↔ ∃ x y : ι → ℤ, (∀ i, |x i| ≤ 4 * M i) ∧
      (∀ i, |y i| ≤ 4 * M i) ∧ π x = τ ∧ π y = τ' ∧ t + ev y = u * (s + ev x) ∧
      s + ev x = v := by
  simp only [sources, Finset.mem_image, Finset.mem_filter, mem_intBox, Nat.cast_mul,
    Nat.cast_ofNat]
  constructor
  · rintro ⟨x, ⟨hx, hπ, y, hy, hπ', h⟩, rfl⟩
    exact ⟨x, y, hx, hy, hπ, hπ', h, rfl⟩
  · rintro ⟨x, y, hx, hy, hπ, hπ', h, rfl⟩
    exact ⟨x, ⟨hx, hπ, y, hy, hπ', h⟩, rfl⟩

/-- "Subtracting one solution from each other one, both differences belong to `Z`, and the
second is `u` times the first": the set of source displacements has at most `|Z ∩ uZ|`
elements. -/
theorem card_sources_le (ev : (ι → ℤ) →+ K) (π : (ι → ℤ) →+ G) (M : ι → ℕ) {u : K}
    (hu : u ≠ 0) (s t : K) (τ τ' : G) :
    #(sources ev π M u s t τ τ') ≤
      #(zeroFiber ev π M ∩ (zeroFiber ev π M).image fun x => u * x + 0) := by
  rcases (sources ev π M u s t τ τ').eq_empty_or_nonempty with h | ⟨v₀, hv₀⟩
  · rw [h, Finset.card_empty]
    exact Nat.zero_le _
  · obtain ⟨x₀, y₀, hx₀, hy₀, hπ₀, hπ₀', he₀, rfl⟩ := mem_sources.1 hv₀
    refine Finset.card_le_card_of_injOn (fun v => u * (v - (s + ev x₀))) ?_ ?_
    · intro v hv
      obtain ⟨x, y, hx, hy, hπ, hπ', he, rfl⟩ := mem_sources.1 hv
      have hbd : ∀ a b : ι → ℤ, (∀ i, |a i| ≤ 4 * M i) → (∀ i, |b i| ≤ 4 * M i) →
          ∀ i, |(a - b) i| ≤ 8 * M i := fun a b ha hb i => by
        have h1 := ha i
        have h2 := hb i
        rw [Pi.sub_apply]
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith
      refine Finset.mem_inter.2 ⟨?_, ?_⟩
      · refine mem_zeroFiber.2 ⟨y - y₀, hbd y y₀ hy hy₀, ?_, ?_⟩
        · rw [map_sub, hπ', hπ₀', sub_self]
        · show ev (y - y₀) = u * (s + ev x - (s + ev x₀))
          rw [map_sub, mul_sub, ← he, ← he₀]
          ring
      · refine Finset.mem_image.2 ⟨ev (x - x₀), mem_zeroFiber.2 ⟨x - x₀, hbd x x₀ hx hx₀,
          ?_, rfl⟩, ?_⟩
        · rw [map_sub, hπ, hπ₀, sub_self]
        · show u * ev (x - x₀) + 0 = u * (s + ev x - (s + ev x₀))
          rw [map_sub]
          ring
    · intro v _ v' _ h
      exact sub_left_injective (mul_left_cancel₀ hu h)

variable [NumberField K]

/-- `35^5 ≤ e^{18}`. -/
theorem pow_thirtyFive_le_exp : (35 : ℝ) ^ 5 ≤ Real.exp 18 := by
  have h1 : (2.718 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    norm_num at this ⊢
    linarith
  have h2 : (35 : ℝ) ^ 5 ≤ 2.718 ^ 18 := by norm_num
  have h3 : (2.718 : ℝ) ^ 18 ≤ Real.exp 1 ^ 18 := pow_le_pow_left₀ (by norm_num) h1 18
  have h4 : Real.exp 1 ^ 18 = Real.exp 18 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  linarith

/-- **Estimate (22.9), for two additive maps.** Let every integer vector `x` with
`|x_i| ≤ 34 M_i` and `ev x = 0` have `π x = 0`, and let `i₀` be an index with `π e_{i₀} = 0`,
`ev e_{i₀} ≠ 0` and `h(u) ≤ log(8 M_{i₀} + 1)` ("`Z` contains the longest progression").
Then the number of source displacements with prescribed projections is at most
`m₁ exp(18 r − h(u)/(14 d))`, `m₁ = |B|/T` and `d = [K : ℚ]`. -/
theorem card_sources_mul_le (ev : (ι → ℤ) →+ K) (π : (ι → ℤ) →+ G) (M : ι → ℕ)
    (h34 : ∀ x : ι → ℤ, (∀ i, |x i| ≤ 34 * M i) → ev x = 0 → π x = 0) {i₀ : ι}
    (hπ : π (Pi.single i₀ 1) = 0) (hev : ev (Pi.single i₀ 1) ≠ 0) {u : K} (hu : u ≠ 0)
    (hh : rotHeight K u ≤ Real.log (8 * M i₀ + 1)) (s t : K) (τ τ' : G) :
    (#((intBox M).image π) : ℝ) * #(sources ev π M u s t τ τ') ≤
      #((intBox M).image ev) *
        Real.exp (18 * Fintype.card ι - rotHeight K u / (14 * finrank ℚ K)) := by
  set Z := zeroFiber ev π M with hZ
  set r := Fintype.card ι with hr
  have hr1 : 1 ≤ r := Fintype.card_pos_iff.2 ⟨i₀⟩
  -- the doubling of `Z`
  have hlog1 : (1 : ℝ) ≤ Real.log 35 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have hb1 : (1 : ℝ) ≤ r * Real.log 35 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    nlinarith
  have hexpb : Real.exp (r * Real.log 35) = (35 : ℝ) ^ r := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  have hdoub : (#(Z - Z) : ℝ) ≤ Real.exp (r * Real.log 35) * #Z := by
    rw [hexpb]
    exact_mod_cast card_zeroFiber_sub_le ev π M h34
  -- the progression inside `Z`
  have hprog : ∀ k < 8 * M i₀ + 1, (0 : K) + (k : K) * ev (Pi.single i₀ 1) ∈ (Z - Z) + (Z - Z) := by
    intro k hk
    have hkZ : (k : K) * ev (Pi.single i₀ 1) ∈ Z := by
      refine mem_zeroFiber.2 ⟨k • Pi.single i₀ 1, fun i => ?_, ?_, ?_⟩
      · rw [Pi.smul_apply, Pi.single_apply]
        split_ifs with hi
        · subst hi
          rw [nsmul_eq_mul, mul_one, Nat.abs_cast]
          exact_mod_cast Nat.lt_succ_iff.1 hk
        · rw [smul_zero, abs_zero]
          positivity
      · rw [map_nsmul, hπ, smul_zero]
      · rw [map_nsmul, nsmul_eq_mul]
    rw [zero_add]
    have h0 := zero_mem_zeroFiber ev π M
    exact Finset.mem_add.2 ⟨(k : K) * ev (Pi.single i₀ 1) - 0, Finset.sub_mem_sub hkZ h0,
      0 - 0, Finset.sub_mem_sub h0 h0, by rw [sub_zero, sub_zero, add_zero]⟩
  have hN : 1 ≤ 8 * M i₀ + 1 := Nat.le_add_left 1 _
  have hov := overlap_le_of_height' (V := Z) u 0 hb1 hdoub hev hN hprog
  have hmin : min (Real.log ((8 * M i₀ + 1 : ℕ) : ℝ)) (rotHeight K u) = rotHeight K u := by
    refine min_eq_right ?_
    push_cast
    exact hh
  rw [hmin] at hov
  have hS : (#(sources ev π M u s t τ τ') : ℝ) ≤ #(Z ∩ Z.image fun x => u * x + 0) := by
    exact_mod_cast card_sources_le ev π M hu s t τ τ'
  have hTZ : (#((intBox M).image π) : ℝ) * #Z ≤ (35 : ℝ) ^ r * #((intBox M).image ev) := by
    have h1 := card_image_mul_card_sub_le ev π M h34
    have h2 : #Z ≤ #(Z - Z) := Finset.card_le_card (zeroFiber_subset_sub ev π M)
    have h3 : #((intBox M).image π) * #Z ≤ 35 ^ r * #((intBox M).image ev) :=
      (Nat.mul_le_mul_left _ h2).trans h1
    exact_mod_cast h3
  obtain ⟨h, hh'⟩ : ∃ h : ℝ, h = rotHeight K u / (14 * finrank ℚ K) := ⟨_, rfl⟩
  rw [← hh'] at hov ⊢
  have hexp4 : Real.exp (4 * (r * Real.log 35) - h) = ((35 : ℝ) ^ r) ^ 4 * Real.exp (-h) := by
    rw [sub_eq_add_neg, Real.exp_add, ← hexpb, ← Real.exp_natCast_mul]
    norm_num
  have h35 : ((35 : ℝ) ^ r) ^ 5 ≤ Real.exp (18 * r) := by
    have h1 : ((35 : ℝ) ^ r) ^ 5 = ((35 : ℝ) ^ 5) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h2 : Real.exp (18 * r) = Real.exp 18 ^ r := by rw [mul_comm, Real.exp_natCast_mul]
    rw [h1, h2]
    exact pow_le_pow_left₀ (by positivity) pow_thirtyFive_le_exp r
  calc (#((intBox M).image π) : ℝ) * #(sources ev π M u s t τ τ')
      ≤ #((intBox M).image π) * (#Z * Real.exp (4 * (r * Real.log 35) - h)) := by
        gcongr
        exact hS.trans hov
    _ = (#((intBox M).image π) * #Z) * (((35 : ℝ) ^ r) ^ 4 * Real.exp (-h)) := by
        rw [hexp4]
        ring
    _ ≤ ((35 : ℝ) ^ r * #((intBox M).image ev)) * (((35 : ℝ) ^ r) ^ 4 * Real.exp (-h)) := by
        gcongr
    _ = #((intBox M).image ev) * (((35 : ℝ) ^ r) ^ 5 * Real.exp (-h)) := by ring
    _ ≤ #((intBox M).image ev) * (Real.exp (18 * r) * Real.exp (-h)) := by gcongr
    _ = #((intBox M).image ev) * Real.exp (18 * r - h) := by
        rw [← Real.exp_add, sub_eq_add_neg]

end Sources

/-! ### The same in the module `W_* = E^r / N_H` -/

section Concrete

variable {E K ι : Type*} [Field E] [Field K] [Algebra E K]

/-- The evaluation `x ↦ αx` on integer vectors. -/
def evInt (α : (ι → E) →ₗ[E] K) : (ι → ℤ) →+ K :=
  α.toAddMonoidHom.comp ((Int.castAddHom E).compLeft ι)

theorem evInt_apply (α : (ι → E) →ₗ[E] K) (x : ι → ℤ) : evInt α x = α (intVec E x) := rfl

variable [DecidableEq ι]

/-- The projection `x ↦ ψ([x])` on integer vectors. -/
def projInt (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (Lg : Set ι) :
    (ι → ℤ) →+ ((ι → E) ⧸ relSpan α M H) ⧸ longSpan α M H Lg :=
  (projLong α M H Lg).toAddMonoidHom.comp
    ((relSpan α M H).mkQ.toAddMonoidHom.comp ((Int.castAddHom E).compLeft ι))

theorem projInt_apply (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (Lg : Set ι) (x : ι → ℤ) :
    projInt α M H Lg x = projLong α M H Lg (Submodule.Quotient.mk (intVec E x)) := rfl

theorem intVec_single (i : ι) : intVec E (Pi.single i 1) = (Pi.single i 1 : ι → E) := by
  funext j
  by_cases h : j = i <;> simp [intVec, h]

/-- "Equal evaluations in these enlarged boxes give equal classes by the short relations":
an integer vector `x` with `|x_i| ≤ 34 M_i` and `αx = 0` is one of the relations that define
`N_H`, if `H ≥ 34`, so `ψ([x]) = 0`. -/
theorem projInt_eq_zero_of_evInt_eq_zero (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) {H : ℝ}
    (hH : 34 ≤ H) (Lg : Set ι) (x : ι → ℤ) (hx : ∀ i, |x i| ≤ 34 * M i)
    (h : evInt α x = 0) : projInt α (fun i => (M i : ℝ)) H Lg x = 0 := by
  have hmem : intVec E x ∈ relSpan α (fun i => (M i : ℝ)) H := by
    refine Submodule.subset_span ⟨h, intBounded_intVec fun i => ?_⟩
    have h1 : |(x i : ℝ)| ≤ 34 * M i := by exact_mod_cast hx i
    exact h1.trans (mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg _))
  rw [projInt_apply, (Submodule.Quotient.mk_eq_zero _).2 hmem, map_zero]

variable [Fintype ι]

open Classical in
/-- "Only short indices matter": the class `ψ([x])` depends only on the coordinates of `x`
outside `Lg`, so on a box of widths `N_i` it takes at most `∏_{i ∉ Lg} (2N_i + 1)` values. -/
theorem card_image_projInt_le (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (Lg : Set ι)
    (N : ι → ℕ) :
    #((intBox N).image (projInt α M H Lg)) ≤ ∏ i, if i ∈ Lg then 1 else (2 * N i + 1) := by
  have hsub : (intBox N).image (projInt α M H Lg) ⊆
      (intBox fun i => if i ∈ Lg then 0 else N i).image (projInt α M H Lg) := by
    intro τ hτ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hτ
    refine Finset.mem_image.2 ⟨fun i => if i ∈ Lg then 0 else x i, mem_intBox.2 fun i => ?_,
      ?_⟩
    · by_cases hi : i ∈ Lg
      · simp [hi]
      · simpa [hi] using mem_intBox.1 hx i
    · rw [← sub_eq_zero, ← map_sub, projInt_apply, projLong_eq_zero_iff, mk_mem_longSpan_iff]
      refine ⟨0, Submodule.zero_mem _, fun i hi => ?_⟩
      simp [intVec, hi]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [card_intBox]
  refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
  by_cases hi : i ∈ Lg <;> simp [hi]

open Classical in
/-- "Also `T ≤ e^{R¹⁰}` because only short indices matter": if the widths outside `Lg` are at
most `e^{R⁸}`, `r ≤ R` and `R ≥ 2`. -/
theorem card_image_projInt_le_exp (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) (H : ℝ) (Lg : Set ι)
    {R : ℝ} (hR : 2 ≤ R) (hr : (Fintype.card ι : ℝ) ≤ R)
    (hshort : ∀ i, i ∉ Lg → (M i : ℝ) ≤ Real.exp (R ^ 8)) :
    (#((intBox M).image (projInt α (fun i => (M i : ℝ)) H Lg)) : ℝ) ≤ Real.exp (R ^ 10) := by
  have h1 : (#((intBox M).image (projInt α (fun i => (M i : ℝ)) H Lg)) : ℝ) ≤
      ((∏ i, if i ∈ Lg then 1 else (2 * M i + 1) : ℕ) : ℝ) := by
    exact_mod_cast card_image_projInt_le α (fun i => (M i : ℝ)) H Lg M
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  have h2 : ((∏ i, if i ∈ Lg then 1 else (2 * M i + 1) : ℕ) : ℝ) ≤
      ∏ _i : ι, Real.exp (2 + R ^ 8) := by
    push_cast
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    have he : (1 : ℝ) ≤ Real.exp (R ^ 8) := Real.one_le_exp (by positivity)
    rw [Real.exp_add]
    by_cases hi : i ∈ Lg
    · rw [ite_eq_left hi]
      nlinarith
    · rw [ite_eq_right hi]
      have := hshort i hi
      nlinarith
  have h8 : (2 : ℝ) ≤ R ^ 8 := hR.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h4 : (Fintype.card ι : ℝ) * (2 + R ^ 8) ≤ R ^ 10 := by
    calc (Fintype.card ι : ℝ) * (2 + R ^ 8) ≤ R * (R ^ 8 + R ^ 8) :=
          mul_le_mul hr (by linarith) (by positivity) (by positivity)
      _ = 2 * R ^ 9 := by ring
      _ ≤ R * R ^ 9 := by gcongr
      _ = R ^ 10 := by ring
  refine h1.trans (h2.trans ?_)
  rw [Finset.prod_const, Finset.card_univ, ← Real.exp_natCast_mul]
  exact Real.exp_le_exp.2 h4

open Classical in
/-- "The number of values of `z` is at most `O(1)^r T` by covering the larger box by
translates": the classes `ψ([c + x])`, `|x_i| ≤ 4N_i`, take at most `9^r T` values, `T` the
number of values of `ψ([x])` on the box of widths `N_i`. -/
theorem card_image_projLong_add_le (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (Lg : Set ι)
    (N : ι → ℕ) (c : ι → E) :
    #((intBox fun i => 4 * N i).image fun x =>
        projLong α M H Lg (Submodule.Quotient.mk (c + intVec E x))) ≤
      9 ^ Fintype.card ι * #((intBox N).image (projInt α M H Lg)) := by
  have h1 : ((intBox fun i => 4 * N i).image fun x =>
      projLong α M H Lg (Submodule.Quotient.mk (c + intVec E x))) =
      ((intBox fun i => 4 * N i).image (projInt α M H Lg)).image fun τ =>
        projLong α M H Lg (Submodule.Quotient.mk c) + τ := by
    rw [Finset.image_image]
    refine Finset.image_congr fun x _ => ?_
    simp only [Function.comp_apply, projInt_apply, Submodule.Quotient.mk_add, map_add]
  rw [h1]
  exact Finset.card_image_le.trans (card_image_intBox_mul_le (projInt α M H Lg) N 4)

variable [DecidableEq K]

/-- For the evaluation `αx = ∑_i x_i β_i`, the image of the box of widths `M_i` is the
progression `B` of the file `Evaluations.lean`. -/
theorem image_evInt_linearCombination (β : ι → K) (M : ι → ℕ) :
    (intBox M).image (evInt (Fintype.linearCombination E β)) = prog β M := by
  refine Finset.image_congr fun x _ => ?_
  rw [evInt_apply, Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intVec, Algebra.smul_def, map_intCast]

open Classical in
/-- The source displacements `v = s + αx` of the solutions `t + αy = u(s + αx)` of (22.6) in
integer vectors `|x_i|, |y_i| ≤ 4M_i` whose class `ψ([c + x])` is `z`. -/
noncomputable def sourcesProj (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) (H : ℝ) (Lg : Set ι)
    (c : ι → E) (s t : K) (u : E)
    (z : ((ι → E) ⧸ relSpan α (fun i => (M i : ℝ)) H) ⧸
      longSpan α (fun i => (M i : ℝ)) H Lg) : Finset K :=
  ((intBox fun i => 4 * M i).filter fun x =>
      projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk (c + intVec E x)) = z ∧
        ∃ y ∈ intBox fun i => 4 * M i, t + α (intVec E y) = u • (s + α (intVec E x))).image
    fun x => s + α (intVec E x)

theorem mem_sourcesProj {α : (ι → E) →ₗ[E] K} {M : ι → ℕ} {H : ℝ} {Lg : Set ι} {c : ι → E}
    {s t : K} {u : E}
    {z : ((ι → E) ⧸ relSpan α (fun i => (M i : ℝ)) H) ⧸ longSpan α (fun i => (M i : ℝ)) H Lg}
    {v : K} :
    v ∈ sourcesProj α M H Lg c s t u z ↔ ∃ x y : ι → ℤ, (∀ i, |x i| ≤ 4 * M i) ∧
      (∀ i, |y i| ≤ 4 * M i) ∧
      projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk (c + intVec E x)) = z ∧
      t + α (intVec E y) = u • (s + α (intVec E x)) ∧ s + α (intVec E x) = v := by
  simp only [sourcesProj, Finset.mem_image, Finset.mem_filter, mem_intBox, Nat.cast_mul,
    Nat.cast_ofNat]
  constructor
  · rintro ⟨x, ⟨hx, hz, y, hy, h⟩, rfl⟩
    exact ⟨x, y, hx, hy, hz, h, rfl⟩
  · rintro ⟨x, y, hx, hy, hz, h, rfl⟩
    exact ⟨x, ⟨hx, hz, y, hy, h⟩, rfl⟩

open Classical in
/-- By equation (22.7), `[c′ + y] = u[c + x]`, the projection of `y` is prescribed too. -/
theorem sourcesProj_subset_sources (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) (H : ℝ) (Lg : Set ι)
    (c c' : ι → E) (s t : K) (u : E)
    (z : ((ι → E) ⧸ relSpan α (fun i => (M i : ℝ)) H) ⧸ longSpan α (fun i => (M i : ℝ)) H Lg)
    (h227 : ∀ x y : ι → ℤ, (∀ i, |x i| ≤ 4 * M i) → (∀ i, |y i| ≤ 4 * M i) →
      t + α (intVec E y) = u • (s + α (intVec E x)) →
      (Submodule.Quotient.mk (c' + intVec E y) : (ι → E) ⧸ relSpan α (fun i => (M i : ℝ)) H) =
        u • Submodule.Quotient.mk (c + intVec E x)) :
    sourcesProj α M H Lg c s t u z ⊆
      sources (evInt α) (projInt α (fun i => (M i : ℝ)) H Lg) M (algebraMap E K u) s t
        (z - projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk c))
        (u • z - projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk c')) := by
  intro v hv
  obtain ⟨x, y, hx, hy, hz, h, rfl⟩ := mem_sourcesProj.1 hv
  refine mem_sources.2 ⟨x, y, hx, hy, ?_, ?_, ?_, rfl⟩
  · rw [projInt_apply, eq_sub_iff_add_eq', ← map_add, ← Submodule.Quotient.mk_add]
    exact hz
  · rw [projInt_apply, eq_sub_iff_add_eq', ← map_add, ← Submodule.Quotient.mk_add,
      h227 x y hx hy h, map_smul, hz]
  · rw [evInt_apply, evInt_apply, ← Algebra.smul_def]
    exact h

variable [NumberField K]

open Classical in
/-- **Estimate (22.9), with (22.7) as a hypothesis.** Let `H ≥ 34`, let `i₀ ∈ Lg` be an index
with `α e_{i₀} ≠ 0` and `h(u) ≤ log(8 M_{i₀} + 1)`, and let `c, c′ ∈ E^r` be such that every
solution of (22.6) with the rotation `u ≠ 0` has `[c′ + y] = u[c + x]`. Then for every class
`z`, the number of source displacements of the solutions with `ψ([c + x]) = z` is at most
`m₁ exp(18 r − h(u)/(14 d))`, where `m₁ = |B|/T` and `d = [K : ℚ]`. -/
theorem card_sourcesProj_mul_le (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) {H : ℝ} (hH : 34 ≤ H)
    {Lg : Set ι} {i₀ : ι} (hi₀ : i₀ ∈ Lg) (hα : α (Pi.single i₀ 1) ≠ 0) (c c' : ι → E)
    (s t : K) {u : E} (hu : u ≠ 0)
    (hh : rotHeight K (algebraMap E K u) ≤ Real.log (8 * M i₀ + 1))
    (z : ((ι → E) ⧸ relSpan α (fun i => (M i : ℝ)) H) ⧸ longSpan α (fun i => (M i : ℝ)) H Lg)
    (h227 : ∀ x y : ι → ℤ, (∀ i, |x i| ≤ 4 * M i) → (∀ i, |y i| ≤ 4 * M i) →
      t + α (intVec E y) = u • (s + α (intVec E x)) →
      (Submodule.Quotient.mk (c' + intVec E y) : (ι → E) ⧸ relSpan α (fun i => (M i : ℝ)) H) =
        u • Submodule.Quotient.mk (c + intVec E x)) :
    (#((intBox M).image (projInt α (fun i => (M i : ℝ)) H Lg)) : ℝ) *
        #(sourcesProj α M H Lg c s t u z) ≤
      #((intBox M).image (evInt α)) *
        Real.exp (18 * Fintype.card ι -
          rotHeight K (algebraMap E K u) / (14 * finrank ℚ K)) := by
  have hπ : projInt α (fun i => (M i : ℝ)) H Lg (Pi.single i₀ 1) = 0 := by
    rw [projInt_apply, intVec_single, projLong_eq_zero_iff]
    exact wCls_mem_longSpan α _ H hi₀
  have hev : evInt α (Pi.single i₀ 1) ≠ 0 := by
    rw [evInt_apply, intVec_single]
    exact hα
  have hmain := card_sources_mul_le (evInt α) (projInt α (fun i => (M i : ℝ)) H Lg) M
    (projInt_eq_zero_of_evInt_eq_zero α M hH Lg) hπ hev ((map_ne_zero (algebraMap E K)).2 hu)
    hh s t (z - projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk c))
    (u • z - projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk c'))
  refine le_trans ?_ hmain
  gcongr
  exact sourcesProj_subset_sources α M H Lg c c' s t u z h227

open Classical in
/-- **Estimate (22.9) of the manuscript.** Let `(s, t)` be a two-witness offset pair: two
rotations `u₁ ≠ u₂` of height at most `R²` have solutions of (22.6) with these offsets, and
`c` is the lifted offset of Section 22.4. Let `e^{R⁵} ≤ H`, `R ≥ 4[E : ℚ] + 3`, and let `i₀`
be a long index, `M_{i₀} ≥ e^{R⁸}`, with `α e_{i₀} ≠ 0`. Then for every rotation `u ≠ 0` of
height at most `R²` and every class `z`, the number of source displacements `v = s + αx` of
the solutions of (22.6) with `ψ([c + x]) = z` is at most `m₁ exp(18 r − h(u)/(14 d))`, where
`m₁ = |B|/T` and `d = [K : ℚ]`. -/
theorem card_sourcesProj_mul_le_of_two_witnesses [NumberField E] (α : (ι → E) →ₗ[E] K)
    (M : ι → ℕ) {R H : ℝ} (hR : 4 * (finrank ℚ E : ℝ) + 3 ≤ R) (hH : Real.exp (R ^ 5) ≤ H)
    {Lg : Set ι} {i₀ : ι} (hi₀ : i₀ ∈ Lg) (hα : α (Pi.single i₀ 1) ≠ 0)
    (hlong : Real.exp (R ^ 8) ≤ M i₀) {u₁ u₂ u : E} (h12 : u₁ ≠ u₂) (hu0 : u ≠ 0)
    (hu₁ : rotHeight K (algebraMap E K u₁) ≤ R ^ 2)
    (hu₂ : rotHeight K (algebraMap E K u₂) ≤ R ^ 2)
    (hu : rotHeight K (algebraMap E K u) ≤ R ^ 2) {s t : K} {x₁ y₁ x₂ y₂ : ι → ℤ}
    (hx₁ : ∀ i, |x₁ i| ≤ 4 * M i) (hy₁ : ∀ i, |y₁ i| ≤ 4 * M i)
    (hx₂ : ∀ i, |x₂ i| ≤ 4 * M i) (hy₂ : ∀ i, |y₂ i| ≤ 4 * M i)
    (h₁ : t + α (intVec E y₁) = u₁ • (s + α (intVec E x₁)))
    (h₂ : t + α (intVec E y₂) = u₂ • (s + α (intVec E x₂)))
    (z : ((ι → E) ⧸ relSpan α (fun i => (M i : ℝ)) H) ⧸
      longSpan α (fun i => (M i : ℝ)) H Lg) :
    (#((intBox M).image (projInt α (fun i => (M i : ℝ)) H Lg)) : ℝ) *
        #(sourcesProj α M H Lg
          (liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂)) s t u z) ≤
      #((intBox M).image (evInt α)) *
        Real.exp (18 * Fintype.card ι -
          rotHeight K (algebraMap E K u) / (14 * finrank ℚ K)) := by
  have hd0 : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  have hR3 : (3 : ℝ) ≤ R := by linarith
  have hH34 : (34 : ℝ) ≤ H := by
    have h1 : (3 : ℝ) ^ 5 ≤ R ^ 5 := pow_le_pow_left₀ (by norm_num) hR3 5
    have h2 := Real.add_one_le_exp (R ^ 5)
    norm_num at h1
    linarith
  have hcast : ∀ {x : ι → ℤ}, (∀ i, |x i| ≤ 4 * M i) → ∀ i, |(x i : ℝ)| ≤ 4 * (M i : ℝ) :=
    fun hx i => by exact_mod_cast hx i
  have hh : rotHeight K (algebraMap E K u) ≤ Real.log (8 * M i₀ + 1) := by
    refine hu.trans ?_
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h1 : Real.exp (R ^ 2) ≤ Real.exp (R ^ 8) :=
      Real.exp_le_exp.2 (pow_le_pow_right₀ (by linarith) (by norm_num))
    have h2 : (0 : ℝ) ≤ M i₀ := Nat.cast_nonneg _
    linarith
  refine card_sourcesProj_mul_le α M hH34 hi₀ hα _
    (liftC' u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂)) s t hu0 hh z ?_
  intro x y hx hy h
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  exact lifted_motion_equation_of_height α hR hH h12 hu₁ hu₂ hu (hcast hx₁) (hcast hy₁)
    (hcast hx₂) (hcast hy₂) (hcast hx) (hcast hy) h₁ h₂ h

end Concrete

end ArithmeticRigidity.AssertionB
