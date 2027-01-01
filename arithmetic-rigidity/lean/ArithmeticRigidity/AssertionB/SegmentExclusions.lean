/-
The segment exclusions of Section 16 of Price's manuscript (Hexagon 2612.03581v1).

Section 16: "For a nonzero segment let `a_ν, b_ν` be the orders of its two normalized differences
at a place `ν`. ... Call `h_ν > 0` a hit. This means agreement in at least one of the two
residues. ... Suppose there are at most `d` places per rational prime. We use the elementary
reciprocal prime bound `∑_{p≤x} 1/p ≪ log log(3x)` ... Write `I` for one interval and `J` for
the number of distinct rational primes with a hit at an active place in it. Proposition 15.1
gives the following estimates in ordinary pairs of `V`.
* Over all active places, double agreements have total count at most `n²S^{−100} d ∑_p 1/p`,
  with the sum through the eligibility bound.
* For any `1 ≤ s ≤ b` for which every product of `s` distinct active characteristics in `I` is
  at most `√n`, `∑_{x,y∈V, x≠y} C(J(x, y), s) ≤ n²S^C (2d ∑_{p∈I} 1/p)^s` (16.1).
For the second, fix `s` primes and choose one place and one agreeing coordinate per prime. Count
pairs by fixing the first point and using (15.1), then sum over choices."

Proof of Proposition 16.1: "Exclude all double agreements at active places, costing
`O(n²L^{−98})` segments by the first estimate above. The total number of hits at active places,
counting places, is `O(n²L^{C+ζ} log L)` by the single-coordinate bounds. Remove segments with
more than `L^{C+10}` such hits. On intervals with `R ≤ n^{1/(2b)}`, use (16.1) with `s = b/2`,
since the products are at most `n^{1.1/4}`. Exclude `J > L^{2ζ}`, at cost `O_θ(n²L^{−20})` per
interval by the choice of `b`."

THIS FILE (Claude) proves these counts for segments `(x, y)` with `x` in a set `G` and `y` in a
set `V` (in Section 16, the group `U_j` and the set `U_{≥j}`), from the class bounds of
Proposition 15.1 taken as hypotheses:
* `card_filter_prod_le`, `exists_injOn_subset`: counting tools.
* `HitAt`, `DblAt`, `hitPlaces`, `hitPrimes`, `hitPairs`: hits, double agreements, the places and
  the primes of a set of places at which a segment has a hit, and the pairs (place, coordinate)
  at which its ends agree.
* `sum_inv_places_le`: `∑_{𝔭} 1/p ≤ [K : ℚ] · 4(1 + log(2 log 2X))` over places with `p ≤ X`.
* `card_dbl_le`: the double agreements (first estimate); `sum_card_hitPlaces_le`,
  `card_many_hits_le`: the hits, and the segments with more than `T` of them (Markov).
* `IsSel`, `selCoord`, `choose_card_hitPrimes_le`, `card_sel_le`, `sum_choose_hitPrimes_le`:
  the estimate (16.1) as Price proves it, summing over selections of `s` pairs (place,
  coordinate) over distinct primes; `card_many_primes_le`: the segments with `J > X`.
-/
import ArithmeticRigidity.AssertionB.LargeClasses

open Finset Module NumberField IsDedekindDomain
open scoped WithZero

namespace ArithmeticRigidity.AssertionB

/-! ### Counting tools -/

/-- A set of pairs from `G × V` whose fibers over the points of `G` have at most `β` points has
at most `|G| β` elements. -/
theorem card_filter_prod_le {α : Type*} (G V : Finset α) (p : α × α → Prop) [DecidablePred p]
    {β : ℝ} (h : ∀ x ∈ G, (#(V.filter fun y => p (x, y)) : ℝ) ≤ β) :
    (#((G ×ˢ V).filter p) : ℝ) ≤ #G * β := by
  have heq : #((G ×ˢ V).filter p) = ∑ x ∈ G, #(V.filter fun y => p (x, y)) := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun x _ => (card_filter _ _).symm
  rw [heq, Nat.cast_sum]
  calc ∑ x ∈ G, (#(V.filter fun y => p (x, y)) : ℝ) ≤ ∑ _x ∈ G, β := sum_le_sum h
    _ = #G * β := by rw [sum_const, nsmul_eq_mul]

/-- `b` elements of `F` with distinct values under `f`, if `f` takes at least `b` values on
`F`. -/
theorem exists_injOn_subset {α β : Type*} [DecidableEq α] [DecidableEq β] {F : Finset α}
    {f : α → β} {b : ℕ} (h : b ≤ #(F.image f)) : ∃ J ⊆ F, #J = b ∧ Set.InjOn f J := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · exact ⟨∅, empty_subset _, by rw [hb, card_empty], by simp⟩
  obtain ⟨x₀, -⟩ : F.Nonempty := by
    rcases (F.image f).eq_empty_or_nonempty with he | hne
    · rw [he, card_empty] at h; omega
    · exact image_nonempty.1 hne
  have : Nonempty α := ⟨x₀⟩
  obtain ⟨t, ht, htb⟩ := exists_subset_card_eq h
  have hs : ∀ y ∈ t, ∃ x ∈ F, f x = y := fun y hy => mem_image.1 (ht hy)
  choose! g hgF hgf using hs
  have hginj : Set.InjOn g t := fun y hy y' hy' e => by
    rw [← hgf y hy, ← hgf y' hy', e]
  refine ⟨t.image g, fun x hx => ?_, by rw [card_image_of_injOn hginj, htb], ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    exact hgF y hy
  · intro x hx x' hx' e
    rw [coe_image] at hx hx'
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hx'
    have e' : y = y' := by rw [← hgf y hy, ← hgf y' hy']; exact e
    rw [e']

/-- The reciprocals of the primes below the places of `F`, all at most `X`, sum to at most
`[K : ℚ] · 4(1 + log(2 log 2X))` (Section 16: "Suppose there are at most `d` places per rational
prime. We use the elementary reciprocal prime bound"). -/
theorem sum_inv_places_le {K : Type*} [Field K] [NumberField K] (X : ℕ) (hX : 1 ≤ X)
    (F : Finset (HeightOneSpectrum (𝓞 K))) (hF : ∀ 𝔭 ∈ F, resChar 𝔭.asIdeal ≤ X) :
    ∑ 𝔭 ∈ F, (resChar 𝔭.asIdeal : ℝ)⁻¹ ≤
      finrank ℚ K * (4 * (1 + Real.log (2 * Real.log (2 * X)))) := by
  classical
  have hmaps : ∀ 𝔭 ∈ F, resChar 𝔭.asIdeal ∈ (Icc 1 X).filter Nat.Prime := by
    intro 𝔭 h𝔭
    have hp := resChar_place_prime 𝔭
    exact mem_filter.2 ⟨mem_Icc.2 ⟨hp.one_lt.le, hF 𝔭 h𝔭⟩, hp⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc ∑ p ∈ (Icc 1 X).filter Nat.Prime, ∑ 𝔭 ∈ F with resChar 𝔭.asIdeal = p,
        (resChar 𝔭.asIdeal : ℝ)⁻¹
      = ∑ p ∈ (Icc 1 X).filter Nat.Prime,
          (#(F.filter fun 𝔭 => resChar 𝔭.asIdeal = p) : ℝ) * (1 / (p : ℝ)) := by
        refine sum_congr rfl fun p _ => ?_
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun 𝔭 h𝔭 => ?_
        rw [(mem_filter.1 h𝔭).2, one_div]
    _ ≤ ∑ p ∈ (Icc 1 X).filter Nat.Prime, (finrank ℚ K : ℝ) * (1 / (p : ℝ)) := by
        refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_filter_resChar_le F p
    _ = finrank ℚ K * ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 : ℝ) / p := by rw [mul_sum]
    _ ≤ finrank ℚ K * (4 * (1 + Real.log (2 * Real.log (2 * X)))) :=
        mul_le_mul_of_nonneg_left (sum_inv_primes_le X hX) (by positivity)

/-! ### Hits and double agreements -/

section Hits

variable {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K)
  (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K)

/-- The segment `q = (x, y)` has a hit at `𝔭`: `x, y` have the same first residue in at least
one of the two normalized coordinates. -/
def HitAt (𝔭 : HeightOneSpectrum (𝓞 K)) (q : K × K) : Prop :=
  SameRes hK a 𝔭 0 q.1 q.2 ∨ SameRes hK a 𝔭 1 q.1 q.2

noncomputable instance (𝔭 : HeightOneSpectrum (𝓞 K)) (q : K × K) :
    Decidable (HitAt hK a 𝔭 q) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- A double agreement of the segment `q = (x, y)` at `𝔭`: the same first residues in both
normalized coordinates. -/
def DblAt (𝔭 : HeightOneSpectrum (𝓞 K)) (q : K × K) : Prop :=
  SameRes hK a 𝔭 0 q.1 q.2 ∧ SameRes hK a 𝔭 1 q.1 q.2

noncomputable instance (𝔭 : HeightOneSpectrum (𝓞 K)) (q : K × K) :
    Decidable (DblAt hK a 𝔭 q) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The places of `F` at which the segment `q` has a hit. -/
noncomputable def hitPlaces (F : Finset (HeightOneSpectrum (𝓞 K))) (q : K × K) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  F.filter fun 𝔭 => HitAt hK a 𝔭 q

/-- The rational primes below the places of `F` at which the segment `q` has a hit. -/
noncomputable def hitPrimes (F : Finset (HeightOneSpectrum (𝓞 K))) (q : K × K) : Finset ℕ :=
  (hitPlaces hK a F q).image fun 𝔭 => resChar 𝔭.asIdeal

/-- The pairs (place of `F`, coordinate) at which the ends of the segment `q` have the same
first residue. -/
noncomputable def hitPairs (F : Finset (HeightOneSpectrum (𝓞 K))) (q : K × K) :
    Finset (HeightOneSpectrum (𝓞 K) × Fin 2) :=
  (F ×ˢ (univ : Finset (Fin 2))).filter fun w => SameRes hK a w.1 w.2 q.1 q.2

/-- A selection: a set of pairs (place, coordinate) whose places lie over distinct rational
primes. -/
def IsSel (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)) : Prop :=
  Set.InjOn (fun w : HeightOneSpectrum (𝓞 K) × Fin 2 => resChar w.1.asIdeal) Z

noncomputable instance (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)) : Decidable (IsSel Z) :=
  Classical.dec _

open Classical in
/-- The coordinate that a selection `Z` chooses at the place `𝔭` (`1` if `(𝔭, 1) ∈ Z`, else
`0`). -/
noncomputable def selCoord (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (𝔭 : HeightOneSpectrum (𝓞 K)) : Fin 2 :=
  if (𝔭, 1) ∈ Z then 1 else 0

variable {hK a}

/-- **Double agreements** (Section 16, the first estimate): if at each place of `F` each point
of `G` has at most `β(𝔭)` points of `V` in its joint class of both coordinates, the segments of
`G × V` with a double agreement at a place of `F` number at most `|G| ∑_{𝔭 ∈ F} β(𝔭)`. -/
theorem card_dbl_le {G V : Finset K} {F : Finset (HeightOneSpectrum (𝓞 K))}
    {β : HeightOneSpectrum (𝓞 K) → ℝ}
    (h : ∀ 𝔭 ∈ F, ∀ x ∈ G, (#(V.filter fun y => DblAt hK a 𝔭 (x, y)) : ℝ) ≤ β 𝔭) :
    (#((G ×ˢ V).filter fun q => ∃ 𝔭 ∈ F, DblAt hK a 𝔭 q) : ℝ) ≤ #G * ∑ 𝔭 ∈ F, β 𝔭 := by
  classical
  have hsub : (G ×ˢ V).filter (fun q => ∃ 𝔭 ∈ F, DblAt hK a 𝔭 q) ⊆
      F.biUnion fun 𝔭 => (G ×ˢ V).filter fun q => DblAt hK a 𝔭 q := by
    intro q hq
    obtain ⟨hq, 𝔭, h𝔭, hd⟩ := mem_filter.1 hq
    exact mem_biUnion.2 ⟨𝔭, h𝔭, mem_filter.2 ⟨hq, hd⟩⟩
  calc (#((G ×ˢ V).filter fun q => ∃ 𝔭 ∈ F, DblAt hK a 𝔭 q) : ℝ)
      ≤ #(F.biUnion fun 𝔭 => (G ×ˢ V).filter fun q => DblAt hK a 𝔭 q) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ 𝔭 ∈ F, (#((G ×ˢ V).filter fun q => DblAt hK a 𝔭 q) : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ 𝔭 ∈ F, (#G * β 𝔭) := sum_le_sum fun 𝔭 h𝔭 => card_filter_prod_le G V _ (h 𝔭 h𝔭)
    _ = #G * ∑ 𝔭 ∈ F, β 𝔭 := by rw [mul_sum]

/-- **The hits at the places of `F`**, counting places, summed over segments of `G × V`: at most
`2|G| ∑_{𝔭 ∈ F} β(𝔭)` if each single coordinate class at `𝔭` of a point of `G` has at most
`β(𝔭)` points of `V` ("by the single-coordinate bounds"). -/
theorem sum_card_hitPlaces_le {G V : Finset K} {Seg : Finset (K × K)} (hSeg : Seg ⊆ G ×ˢ V)
    {F : Finset (HeightOneSpectrum (𝓞 K))} {β : HeightOneSpectrum (𝓞 K) → ℝ}
    (h : ∀ 𝔭 ∈ F, ∀ c : Fin 2, ∀ x ∈ G,
      (#(V.filter fun y => SameRes hK a 𝔭 c x y) : ℝ) ≤ β 𝔭) :
    ∑ q ∈ Seg, (#(hitPlaces hK a F q) : ℝ) ≤ 2 * #G * ∑ 𝔭 ∈ F, β 𝔭 := by
  classical
  have heq : ∑ q ∈ Seg, #(hitPlaces hK a F q) =
      ∑ 𝔭 ∈ F, #(Seg.filter fun q => HitAt hK a 𝔭 q) :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun q 𝔭 => HitAt hK a 𝔭 q)
  have hone : ∀ 𝔭 ∈ F, (#(Seg.filter fun q => HitAt hK a 𝔭 q) : ℝ) ≤ 2 * #G * β 𝔭 := by
    intro 𝔭 h𝔭
    have hsub : Seg.filter (fun q => HitAt hK a 𝔭 q) ⊆
        ((G ×ˢ V).filter fun q => SameRes hK a 𝔭 0 q.1 q.2) ∪
          ((G ×ˢ V).filter fun q => SameRes hK a 𝔭 1 q.1 q.2) := by
      intro q hq
      obtain ⟨hq, hhit⟩ := mem_filter.1 hq
      rcases hhit with h0 | h1
      · exact mem_union_left _ (mem_filter.2 ⟨hSeg hq, h0⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hSeg hq, h1⟩)
    have h0 := card_filter_prod_le G V (fun q => SameRes hK a 𝔭 0 q.1 q.2) (h 𝔭 h𝔭 0)
    have h1 := card_filter_prod_le G V (fun q => SameRes hK a 𝔭 1 q.1 q.2) (h 𝔭 h𝔭 1)
    calc (#(Seg.filter fun q => HitAt hK a 𝔭 q) : ℝ)
        ≤ #(((G ×ˢ V).filter fun q => SameRes hK a 𝔭 0 q.1 q.2) ∪
          ((G ×ˢ V).filter fun q => SameRes hK a 𝔭 1 q.1 q.2)) := by
          exact_mod_cast card_le_card hsub
      _ ≤ #((G ×ˢ V).filter fun q => SameRes hK a 𝔭 0 q.1 q.2) +
          #((G ×ˢ V).filter fun q => SameRes hK a 𝔭 1 q.1 q.2) := by
          exact_mod_cast card_union_le _ _
      _ ≤ #G * β 𝔭 + #G * β 𝔭 := add_le_add h0 h1
      _ = 2 * #G * β 𝔭 := by ring
  calc ∑ q ∈ Seg, (#(hitPlaces hK a F q) : ℝ)
      = ∑ 𝔭 ∈ F, (#(Seg.filter fun q => HitAt hK a 𝔭 q) : ℝ) := by exact_mod_cast heq
    _ ≤ ∑ 𝔭 ∈ F, 2 * #G * β 𝔭 := sum_le_sum hone
    _ = 2 * #G * ∑ 𝔭 ∈ F, β 𝔭 := by rw [mul_sum]

/-- **Segments with many hits** ("Remove segments with more than `L^{C+10}` such hits"): at most
`2|G| ∑_{𝔭 ∈ F} β(𝔭)/T` segments of `G × V` have more than `T > 0` hits at places of `F`. -/
theorem card_many_hits_le {G V : Finset K} {Seg : Finset (K × K)} (hSeg : Seg ⊆ G ×ˢ V)
    {F : Finset (HeightOneSpectrum (𝓞 K))} {β : HeightOneSpectrum (𝓞 K) → ℝ}
    (h : ∀ 𝔭 ∈ F, ∀ c : Fin 2, ∀ x ∈ G,
      (#(V.filter fun y => SameRes hK a 𝔭 c x y) : ℝ) ≤ β 𝔭) {T : ℝ} (hT : 0 < T) :
    (#(Seg.filter fun q => T < #(hitPlaces hK a F q)) : ℝ) ≤
      2 * #G * (∑ 𝔭 ∈ F, β 𝔭) / T := by
  rw [le_div_iff₀ hT]
  calc (#(Seg.filter fun q => T < #(hitPlaces hK a F q)) : ℝ) * T
      = ∑ _q ∈ Seg.filter (fun q => T < #(hitPlaces hK a F q)), T := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ Seg.filter (fun q => T < #(hitPlaces hK a F q)), (#(hitPlaces hK a F q) : ℝ) :=
        sum_le_sum fun q hq => (mem_filter.1 hq).2.le
    _ ≤ ∑ q ∈ Seg, (#(hitPlaces hK a F q) : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ ≤ 2 * #G * ∑ 𝔭 ∈ F, β 𝔭 := sum_card_hitPlaces_le hSeg h

/-! ### The estimate (16.1) -/

/-- The lower bound of (16.1): `C(J, s)` is at most the number of selections of `s` pairs
(place, coordinate) at which the ends of `q` agree ("choose one place and one agreeing
coordinate per prime"). -/
theorem choose_card_hitPrimes_le (F : Finset (HeightOneSpectrum (𝓞 K))) (q : K × K) (s : ℕ) :
    (#(hitPrimes hK a F q)).choose s ≤
      #(((hitPairs hK a F q).powersetCard s).filter IsSel) := by
  classical
  rw [← card_powersetCard]
  have hs : ∀ p ∈ hitPrimes hK a F q, ∃ w ∈ hitPairs hK a F q, resChar w.1.asIdeal = p := by
    intro p hp
    obtain ⟨𝔭, h𝔭, rfl⟩ := mem_image.1 hp
    obtain ⟨h𝔭F, hhit⟩ := mem_filter.1 h𝔭
    rcases hhit with h0 | h1
    · exact ⟨(𝔭, 0), mem_filter.2 ⟨mem_product.2 ⟨h𝔭F, mem_univ _⟩, h0⟩, rfl⟩
    · exact ⟨(𝔭, 1), mem_filter.2 ⟨mem_product.2 ⟨h𝔭F, mem_univ _⟩, h1⟩, rfl⟩
  choose! sel hsel hselp using hs
  have key : ∀ T ⊆ hitPrimes hK a F q,
      (T.image sel).image (fun w => resChar w.1.asIdeal) = T := by
    intro T hT
    rw [image_image]
    conv_rhs => rw [← image_id (s := T)]
    exact image_congr fun p hp => hselp p (hT hp)
  refine card_le_card_of_injOn (fun T => T.image sel) ?_ ?_
  · intro T hT
    rw [mem_coe, mem_powersetCard] at hT
    have hinj : Set.InjOn sel T := fun p hp p' hp' e => by
      rw [← hselp p (hT.1 hp), ← hselp p' (hT.1 hp'), e]
    rw [mem_coe, mem_filter, mem_powersetCard]
    refine ⟨⟨fun w hw => ?_, by rw [card_image_of_injOn hinj, hT.2]⟩, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hw
      exact hsel p (hT.1 hp)
    · intro w hw w' hw' e
      rw [coe_image] at hw hw'
      obtain ⟨p, hp, rfl⟩ := hw
      obtain ⟨p', hp', rfl⟩ := hw'
      have e' : p = p' := by
        rw [← hselp p (hT.1 hp), ← hselp p' (hT.1 hp')]; exact e
      rw [e']
  · intro T hT T' hT' e
    rw [mem_coe, mem_powersetCard] at hT hT'
    rw [← key T hT.1, ← key T' hT'.1]
    simp only at e
    rw [e]

/-- The upper bound of (16.1) for one selection: for a selection `Z` of `s` pairs over distinct
primes, the segments of `G × V` whose ends agree at all pairs of `Z` number at most
`|G| β ∏_{(𝔭, c) ∈ Z} 1/p`, if the joint classes of (15.1) for lists of `s` places of `F` with
distinct primes have at most `β/∏ p` points of `V` ("Count pairs by fixing the first point and
using (15.1)"). -/
theorem card_sel_le [DecidableEq (HeightOneSpectrum (𝓞 K))] {G V : Finset K}
    {F : Finset (HeightOneSpectrum (𝓞 K))} {s : ℕ} {β : ℝ}
    (h151 : ∀ J ⊆ F, #J = s →
      Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J →
      ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2, ∀ x ∈ G,
        (#(V.filter fun y => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x y) : ℝ) ≤
          β / ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ))
    {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    (hZ : Z ∈ ((F ×ˢ (univ : Finset (Fin 2))).powersetCard s).filter IsSel) :
    (#((G ×ˢ V).filter fun q => Z ⊆ hitPairs hK a F q) : ℝ) ≤
      #G * (β * ∏ w ∈ Z, (resChar w.1.asIdeal : ℝ)⁻¹) := by
  obtain ⟨hZ, hsel⟩ := mem_filter.1 hZ
  obtain ⟨hZF, hZs⟩ := mem_powersetCard.1 hZ
  have hfst : Set.InjOn Prod.fst (Z : Set (HeightOneSpectrum (𝓞 K) × Fin 2)) :=
    fun w hw w' hw' e => hsel hw hw' (by simp only [e])
  have hJF : Z.image Prod.fst ⊆ F := by
    intro 𝔭 h𝔭
    obtain ⟨w, hw, rfl⟩ := mem_image.1 h𝔭
    exact (mem_product.1 (hZF hw)).1
  have hJs : #(Z.image Prod.fst) = s := by rw [card_image_of_injOn hfst, hZs]
  have hJinj : Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal)
      (Z.image Prod.fst : Set (HeightOneSpectrum (𝓞 K))) := by
    intro 𝔭 h𝔭 𝔭' h𝔭' e
    rw [coe_image] at h𝔭 h𝔭'
    obtain ⟨w, hw, rfl⟩ := h𝔭
    obtain ⟨w', hw', rfl⟩ := h𝔭'
    rw [hsel hw hw' e]
  have hprod : ∏ 𝔭 ∈ Z.image Prod.fst, (resChar 𝔭.asIdeal : ℝ) =
      ∏ w ∈ Z, (resChar w.1.asIdeal : ℝ) := prod_image fun w hw w' hw' e => hfst hw hw' e
  have hcoord : ∀ w ∈ Z, selCoord Z w.1 = w.2 := by
    rintro ⟨𝔭, c⟩ hw
    unfold selCoord
    split_ifs with h1
    · have e := hfst h1 hw rfl
      simp only [Prod.mk.injEq] at e
      exact e.2
    · have : c ≠ 1 := fun h2 => h1 (by rw [← h2]; exact hw)
      fin_cases c
      · rfl
      · exact absurd rfl this
  refine card_filter_prod_le G V _ fun x hx => ?_
  have hsub : V.filter (fun y => Z ⊆ hitPairs hK a F (x, y)) ⊆
      V.filter fun y => ∀ 𝔭 ∈ Z.image Prod.fst, SameRes hK a 𝔭 (selCoord Z 𝔭) x y := by
    intro y hy
    obtain ⟨hy, hZy⟩ := mem_filter.1 hy
    refine mem_filter.2 ⟨hy, fun 𝔭 h𝔭 => ?_⟩
    obtain ⟨w, hw, rfl⟩ := mem_image.1 h𝔭
    have := (mem_filter.1 (hZy hw)).2
    rw [hcoord w hw]
    exact this
  calc (#(V.filter fun y => Z ⊆ hitPairs hK a F (x, y)) : ℝ)
      ≤ #(V.filter fun y => ∀ 𝔭 ∈ Z.image Prod.fst, SameRes hK a 𝔭 (selCoord Z 𝔭) x y) := by
        exact_mod_cast card_le_card hsub
    _ ≤ β / ∏ 𝔭 ∈ Z.image Prod.fst, (resChar 𝔭.asIdeal : ℝ) :=
        h151 _ hJF hJs hJinj (selCoord Z) x hx
    _ = β * ∏ w ∈ Z, (resChar w.1.asIdeal : ℝ)⁻¹ := by
        rw [hprod, prod_inv_distrib, div_eq_mul_inv]

/-- **The estimate (16.1)**: under the hypothesis of `card_sel_le` with `β ≥ 0`,
`∑_{(x, y)} C(J(x, y), s) ≤ |G| β (2 ∑_{𝔭 ∈ F} 1/p)^s` over segments of `Seg ⊆ G × V`, where
`J(x, y)` is the number of primes of places of `F` at which `(x, y)` has a hit. -/
theorem sum_choose_hitPrimes_le {G V : Finset K} {Seg : Finset (K × K)} (hSeg : Seg ⊆ G ×ˢ V)
    {F : Finset (HeightOneSpectrum (𝓞 K))} {s : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (h151 : ∀ J ⊆ F, #J = s →
      Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J →
      ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2, ∀ x ∈ G,
        (#(V.filter fun y => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x y) : ℝ) ≤
          β / ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)) :
    ∑ q ∈ Seg, ((#(hitPrimes hK a F q)).choose s : ℝ) ≤
      #G * β * (2 * ∑ 𝔭 ∈ F, (resChar 𝔭.asIdeal : ℝ)⁻¹) ^ s := by
  classical
  obtain ⟨𝒵, h𝒵⟩ : ∃ 𝒵 : Finset (Finset (HeightOneSpectrum (𝓞 K) × Fin 2)),
      𝒵 = ((F ×ˢ (univ : Finset (Fin 2))).powersetCard s).filter IsSel := ⟨_, rfl⟩
  have h1 : ∀ q, (#(hitPrimes hK a F q)).choose s ≤
      #(𝒵.filter fun Z => Z ⊆ hitPairs hK a F q) := by
    intro q
    refine (choose_card_hitPrimes_le F q s).trans (card_le_card ?_)
    intro Z hZ
    obtain ⟨hZ, hsel⟩ := mem_filter.1 hZ
    obtain ⟨hZsub, hZs⟩ := mem_powersetCard.1 hZ
    rw [h𝒵]
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨hZsub.trans (filter_subset _ _), hZs⟩,
      hsel⟩, hZsub⟩
  have h2 : ∑ q ∈ Seg, #(𝒵.filter fun Z => Z ⊆ hitPairs hK a F q) =
      ∑ Z ∈ 𝒵, #(Seg.filter fun q => Z ⊆ hitPairs hK a F q) :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun q Z => Z ⊆ hitPairs hK a F q)
  have hnn : ∀ Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2),
      0 ≤ ∏ w ∈ Z, (resChar w.1.asIdeal : ℝ)⁻¹ := fun Z => prod_nonneg fun _ _ => by positivity
  calc ∑ q ∈ Seg, ((#(hitPrimes hK a F q)).choose s : ℝ)
      ≤ ∑ q ∈ Seg, (#(𝒵.filter fun Z => Z ⊆ hitPairs hK a F q) : ℝ) :=
        sum_le_sum fun q _ => by exact_mod_cast h1 q
    _ = ∑ Z ∈ 𝒵, (#(Seg.filter fun q => Z ⊆ hitPairs hK a F q) : ℝ) := by exact_mod_cast h2
    _ ≤ ∑ Z ∈ 𝒵, #G * (β * ∏ w ∈ Z, (resChar w.1.asIdeal : ℝ)⁻¹) := by
        refine sum_le_sum fun Z hZ => ?_
        refine le_trans ?_ (card_sel_le h151 (h𝒵 ▸ hZ))
        exact_mod_cast card_le_card (filter_subset_filter _ hSeg)
    _ ≤ ∑ Z ∈ (F ×ˢ (univ : Finset (Fin 2))).powersetCard s,
          #G * (β * ∏ w ∈ Z, (resChar w.1.asIdeal : ℝ)⁻¹) := by
        rw [h𝒵]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Z _ _ =>
          mul_nonneg (by positivity) (mul_nonneg hβ (hnn Z))
    _ = #G * β * ∑ Z ∈ (F ×ˢ (univ : Finset (Fin 2))).powersetCard s,
          ∏ w ∈ Z, (resChar w.1.asIdeal : ℝ)⁻¹ := by
        rw [mul_sum]
        exact sum_congr rfl fun Z _ => by ring
    _ ≤ #G * β * (∑ w ∈ F ×ˢ (univ : Finset (Fin 2)), (resChar w.1.asIdeal : ℝ)⁻¹) ^ s :=
        mul_le_mul_of_nonneg_left (sum_powersetCard_prod_le_pow _ _ (fun _ _ => by positivity) s)
          (by positivity)
    _ = #G * β * (2 * ∑ 𝔭 ∈ F, (resChar 𝔭.asIdeal : ℝ)⁻¹) ^ s := by
        congr 2
        rw [sum_product, mul_sum]
        refine sum_congr rfl fun 𝔭 _ => ?_
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

/-- **Segments with many hit primes** ("Exclude `J > L^{2ζ}`"): the segments of `Seg ⊆ G × V`
with more than `X` hit primes, times `C(X + 1, s)`, number at most `|G| β (2 ∑_{𝔭 ∈ F} 1/p)^s`. -/
theorem card_many_primes_le {G V : Finset K} {Seg : Finset (K × K)} (hSeg : Seg ⊆ G ×ˢ V)
    {F : Finset (HeightOneSpectrum (𝓞 K))} {s : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (h151 : ∀ J ⊆ F, #J = s →
      Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J →
      ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2, ∀ x ∈ G,
        (#(V.filter fun y => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x y) : ℝ) ≤
          β / ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)) (X : ℕ) :
    (#(Seg.filter fun q => X < #(hitPrimes hK a F q)) : ℝ) * ((X + 1).choose s : ℝ) ≤
      #G * β * (2 * ∑ 𝔭 ∈ F, (resChar 𝔭.asIdeal : ℝ)⁻¹) ^ s := by
  calc (#(Seg.filter fun q => X < #(hitPrimes hK a F q)) : ℝ) * ((X + 1).choose s : ℝ)
      = ∑ _q ∈ Seg.filter (fun q => X < #(hitPrimes hK a F q)), ((X + 1).choose s : ℝ) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ Seg.filter (fun q => X < #(hitPrimes hK a F q)),
          ((#(hitPrimes hK a F q)).choose s : ℝ) :=
        sum_le_sum fun q hq => by exact_mod_cast Nat.choose_le_choose s (mem_filter.1 hq).2
    _ ≤ ∑ q ∈ Seg, ((#(hitPrimes hK a F q)).choose s : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ ≤ #G * β * (2 * ∑ 𝔭 ∈ F, (resChar 𝔭.asIdeal : ℝ)⁻¹) ^ s :=
        sum_choose_hitPrimes_le hSeg hβ h151

end Hits

end ArithmeticRigidity.AssertionB
