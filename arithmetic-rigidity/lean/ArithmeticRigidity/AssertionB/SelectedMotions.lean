/-
The selected motions and the count of the order vectors, Section 16 of Price's manuscript (Hexagon
2612.03581v1).

Section 16: "Such a selected motion is unit at all inactive places. A nonunit over
`p > √n F^{−20}` would give `l_g ≤ √n F^{20} L^C` by property 1. A nonunit over
`R ≤ p ≤ √n F^{−20}` for `j ≤ N` would give `l_g ≤ nL^C/R ≤ n/R^{0.6}`. Both use the forced input
residue. Also, at active places in any interval with start `R′ > n^{1/(2b)}`, the motion is
nonunit over fewer than `b` distinct rational primes in that interval. Otherwise `b` such primes
give a product exceeding `√n` and `b` forced input residues. By (15.1) on `V`, this gives
`l_g ≤ √n L^C`, impossible."

"At every unit place its two normalized orders are preserved, after one global interchange for a
reversing motion. At a nonunit place a hit is necessary by the forced input residue. The list of
active places hit is fixed at each length, of size at most `L^{C+10}`. By the interval estimates,
relative to either global order, changes are needed in only `O_b(W L^{3ζ})` positions. Each has
at most the two allocations indicated above. Including the choice of positions, the log number of
vectors per length is `O_b(W²L^{3ζ})`."

THIS FILE (Claude) proves these steps for a motion `w ↦ u σ_ε(w) + t` with `|u| = 1` and its
matches `omatch` in a set `G` of points (the group `U_j`):
* `oUnit_of_small_classes`: if the single coordinate classes at `𝔭` of the points of `G` have
  at most `B` points and the motion has more than `B` matches in `G`, it is a unit at `𝔭`.
* `card_nonunit_primes_lt`: if the joint classes of (15.1) over lists of `b` places of a set `T`
  with distinct primes have at most `B` points and the motion has more than `B` matches in `G`,
  the places of `T` where it is not a unit lie over fewer than `b` primes.
* `hitAt_of_not_oUnit`: at a place where the in-order motion of a comparison `(ρ, σ)` is not a
  unit, the source segment `ρ` has a hit.
* `card_places_le_finrank_mul`: at most `[K : ℚ]` places per prime.
* `card_image_near_base_le'`, `card_vectors_le`: the count of the order vectors. If each segment
  `σ` of a set `X` is the image of the reference `ρ` under a motion that is a unit outside at most
  `m` places, all of them in a fixed set `H` (the active places hit by `ρ`), and at those places
  the order of `σ` is one of the two allocations, the order vectors of `X` on any list `Λ` of
  places take at most `2(2|H| + 1)^m` values.
-/
import ArithmeticRigidity.AssertionB.SegmentExclusions

open Finset Module NumberField IsDedekindDomain
open scoped WithZero

namespace ArithmeticRigidity.AssertionB

/-- A variant of `card_image_near_base_le`: functions on `F` that differ from `base` in at most
`m` places, all of them in `F'`, with values there in lists `O i` of at most `N` values, take at
most `(|F'| N + 1)^m` values on `F`. -/
theorem card_image_near_base_le' {α ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (F : Finset ι) (base : ι → β) (O : ι → Finset β) {N m : ℕ} (F' : Finset ι)
    (hO : ∀ i ∈ F', #(O i) ≤ N) (T : Finset α) (g : α → ι → β)
    (hg : ∀ a ∈ T, ∀ i ∈ F, g a i ≠ base i → i ∈ F' ∧ g a i ∈ O i)
    (hE : ∀ a ∈ T, #(F.filter fun i => g a i ≠ base i) ≤ m) :
    #(T.image fun a (i : F) => g a i) ≤ (#F' * N + 1) ^ m := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (ι × β), Q = F'.biUnion fun i => (O i).image fun b => (i, b) :=
    ⟨_, rfl⟩
  have hQc : #Q ≤ #F' * N := by
    rw [hQ]
    calc #(F'.biUnion fun i => (O i).image fun b => (i, b))
        ≤ ∑ i ∈ F', #((O i).image fun b => (i, b)) := card_biUnion_le
      _ ≤ ∑ _i ∈ F', N := sum_le_sum fun i hi => card_image_le.trans (hO i hi)
      _ = #F' * N := by rw [sum_const, smul_eq_mul]
  -- the code of a function on `F`: its pairs (place, value) away from the base
  obtain ⟨enc, henc⟩ : ∃ enc : (F → β) → Finset (ι × β), enc = fun r =>
      (F.attach.filter fun i => r i ≠ base i.1).image fun i => (i.1, r i) := ⟨_, rfl⟩
  have hinj : Function.Injective enc := by
    have key : ∀ (r r' : F → β) (i : F), enc r = enc r' → r i ≠ base i.1 → r' i = r i := by
      intro r r' i h hi
      have h1 : (i.1, r i) ∈ enc r' := by
        rw [← h, henc]
        exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_attach _ _, hi⟩, rfl⟩
      rw [henc] at h1
      obtain ⟨j, -, hji⟩ := mem_image.1 h1
      have hj : j = i := Subtype.ext (congrArg Prod.fst hji)
      rw [← hj]
      rw [← hj] at hji
      exact congrArg Prod.snd hji
    intro r r' h
    funext i
    by_cases h1 : r i = base i.1
    · by_cases h2 : r' i = base i.1
      · rw [h1, h2]
      · exact key r' r i h.symm h2
    · exact (key r r' i h h1).symm
  have hsub : (T.image fun a (i : F) => g a i).image enc ⊆
      (range (m + 1)).biUnion fun k => Q.powersetCard k := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hs
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hr
    have hc : #(enc fun i : F => g a i) ≤ m := by
      rw [henc]
      refine card_image_le.trans (le_trans ?_ (hE a ha))
      refine card_le_card_of_injOn (fun i : F => i.1) (fun i hi => ?_) ?_
      · have hi' := mem_filter.1 hi
        exact mem_filter.2 ⟨i.2, hi'.2⟩
      · intro i _ j _ hij
        exact Subtype.ext hij
    refine mem_biUnion.2 ⟨_, mem_range.2 (Nat.lt_succ_of_le hc), mem_powersetCard.2 ⟨?_, rfl⟩⟩
    intro x hx
    rw [henc] at hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    obtain ⟨hiF', hiO⟩ := hg a ha i.1 i.2 (mem_filter.1 hi).2
    rw [hQ]
    exact mem_biUnion.2 ⟨i.1, hiF', mem_image.2 ⟨g a i, hiO, rfl⟩⟩
  calc #(T.image fun a (i : F) => g a i) = #((T.image fun a (i : F) => g a i).image enc) :=
        (card_image_of_injective _ hinj).symm
    _ ≤ #((range (m + 1)).biUnion fun k => Q.powersetCard k) := card_le_card hsub
    _ ≤ ∑ k ∈ range (m + 1), #(Q.powersetCard k) := card_biUnion_le
    _ = ∑ k ∈ range (m + 1), (#Q).choose k := by simp_rw [card_powersetCard]
    _ ≤ (#Q + 1) ^ m := sum_choose_le_pow _ _
    _ ≤ (#F' * N + 1) ^ m := Nat.pow_le_pow_left (by omega) m

section Places

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

/-- At most `[K : ℚ]` places of `F` per prime below them. -/
theorem card_places_le_finrank_mul (F : Finset (HeightOneSpectrum (𝓞 K))) :
    #F ≤ finrank ℚ K * #(F.image fun 𝔭 => resChar 𝔭.asIdeal) :=
  card_le_mul_card_image _ _ fun p _ => card_filter_resChar_le F p

/-- **A motion with many matches is a unit where the classes are small** (Section 16: "A nonunit
over `p > √n F^{−20}` would give `l_g ≤ √n F^{20} L^C` by property 1 ... Both use the forced input
residue"): if at `𝔭` the single coordinate classes of the points of `G` in `U'` have at most `B`
points, and the motion `w ↦ u σ_ε(w) + t`, `|u| = 1`, has more than `B` matches in `G`, it is a
unit at `𝔭`. Here `G ⊆ Q`, with all points of `Q` integral at `𝔭`. -/
theorem oUnit_of_small_classes {𝔭 : HeightOneSpectrum (𝓞 K)} (ha : ∀ c, a 𝔭 c ≠ 0) {u t : K}
    (hu : ‖(u : ℂ)‖ = 1) {ε : Fin 2} {Q G U' : Finset K} (hGQ : G ⊆ Q) (hGU : G ⊆ U')
    (hQ : ∀ x ∈ Q, ∀ c, NInt hK a z₀ 𝔭 c x) {B : ℝ} (hB : 0 ≤ B)
    (hcls : ∀ c : Fin 2, ∀ x ∈ G, (#(U'.filter fun y => SameRes hK a 𝔭 c x y) : ℝ) ≤ B)
    (hl : B < #(omatch hK G ε (u, t))) : OUnit a 𝔭 ε u := by
  by_contra hnu
  obtain ⟨c, hc⟩ := exists_forced_coord ha hu hnu hQ (t := t)
  have hpos : 0 < #(omatch hK G ε (u, t)) := by exact_mod_cast hB.trans_lt hl
  obtain ⟨x, hx⟩ := card_pos.1 hpos
  have hxQ := omatch_mono hGQ ε (u, t) hx
  have hsub : omatch hK G ε (u, t) ⊆ U'.filter fun y => SameRes hK a 𝔭 c x y := by
    intro w hw
    exact mem_filter.2 ⟨hGU (omatch_subset G ε _ hw), hc x hxQ w (omatch_mono hGQ ε _ hw)⟩
  have h1 := (Nat.cast_le (α := ℝ)).2 (card_le_card hsub)
  linarith [hcls c x (omatch_subset G ε _ hx)]

/-- **Few nonunit primes in a large interval** (Section 16: "the motion is nonunit over fewer
than `b` distinct rational primes in that interval. Otherwise `b` such primes give a product
exceeding `√n` and `b` forced input residues. By (15.1) on `V`, this gives `l_g ≤ √n L^C`,
impossible"): if the motion is not a unit at the places of `T`, the joint classes of one
coordinate per place over lists of `b` places of `T` with distinct primes have at most `B` points
of `V'`, and the motion has more than `B` matches in `G ⊆ V'`, then the places of `T` lie over
fewer than `b` primes. -/
theorem card_nonunit_primes_lt {T : Finset (HeightOneSpectrum (𝓞 K))}
    (ha : ∀ 𝔭 ∈ T, ∀ c, a 𝔭 c ≠ 0) {u t : K} (hu : ‖(u : ℂ)‖ = 1) {ε : Fin 2}
    (hT : ∀ 𝔭 ∈ T, ¬ OUnit a 𝔭 ε u) {Q G V' : Finset K} (hGQ : G ⊆ Q) (hGV : G ⊆ V')
    (hQ : ∀ x ∈ Q, ∀ 𝔭 ∈ T, ∀ c, NInt hK a z₀ 𝔭 c x) {b : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hcls : ∀ J ⊆ T, #J = b →
      Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J →
      ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2, ∀ x ∈ G,
        (#(V'.filter fun y => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x y) : ℝ) ≤ B)
    (hl : B < #(omatch hK G ε (u, t))) :
    #(T.image fun 𝔭 => resChar 𝔭.asIdeal) < b := by
  classical
  by_contra hge
  push Not at hge
  obtain ⟨J, hJT, hJb, hJinj⟩ := exists_injOn_subset hge
  have hforced : ∀ 𝔭 ∈ J, ∃ c : Fin 2, ∀ w ∈ omatch hK Q ε (u, t),
      ∀ w' ∈ omatch hK Q ε (u, t), SameRes hK a 𝔭 c w w' := fun 𝔭 h𝔭 =>
    exists_forced_coord (ha 𝔭 (hJT h𝔭)) hu (hT 𝔭 (hJT h𝔭)) fun x hx c => hQ x hx 𝔭 (hJT h𝔭) c
  choose! c hc using hforced
  have hpos : 0 < #(omatch hK G ε (u, t)) := by exact_mod_cast hB.trans_lt hl
  obtain ⟨x, hx⟩ := card_pos.1 hpos
  have hxQ := omatch_mono hGQ ε (u, t) hx
  have hsub : omatch hK G ε (u, t) ⊆
      V'.filter fun y => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x y := by
    intro w hw
    exact mem_filter.2 ⟨hGV (omatch_subset G ε _ hw),
      fun 𝔭 h𝔭 => hc 𝔭 h𝔭 x hxQ w (omatch_mono hGQ ε _ hw)⟩
  have h1 := (Nat.cast_le (α := ℝ)).2 (card_le_card hsub)
  linarith [hcls J hJT hJb hJinj c x (omatch_subset G ε _ hx)]

/-- **A nonunit place is a hit of the source** (Section 16: "At a nonunit place a hit is necessary
by the forced input residue"): at a place where the in-order motion of orientation `ε` of a
comparison `(ρ, σ)` of segments of equal length with ends in `Q` is not a unit, `ρ` has a hit. -/
theorem hitAt_of_not_oUnit {𝔭 : HeightOneSpectrum (𝓞 K)} (ha : ∀ c, a 𝔭 c ≠ 0) {ε : Fin 2}
    {ρ σ : K × K} (hρ : ρ.1 ≠ ρ.2) (hlen : ‖(ρ.1 : ℂ) - ρ.2‖ = ‖(σ.1 : ℂ) - σ.2‖)
    {Q : Finset K} (hρQ : ρ.1 ∈ Q ∧ ρ.2 ∈ Q) (hσQ : σ.1 ∈ Q ∧ σ.2 ∈ Q)
    (hQ : ∀ x ∈ Q, ∀ c, NInt hK a z₀ 𝔭 c x)
    (hnu : ¬ OUnit a 𝔭 ε (omotion hK ε (ρ, σ)).1) : HitAt hK a 𝔭 ρ := by
  have hu := norm_omotion (hK := hK) ε (q := (ρ, σ)) hρ hlen
  obtain ⟨c, hc⟩ := exists_forced_coord ha hu hnu hQ (t := (omotion hK ε (ρ, σ)).2)
  rw [Prod.mk.eta] at hc
  have e1 := omotion_fst (hK := hK) ε (ρ, σ)
  have e2 := omotion_snd (hK := hK) ε (q := (ρ, σ)) hρ
  simp only at e1 e2
  have h1 : ρ.1 ∈ omatch hK Q ε (omotion hK ε (ρ, σ)) :=
    mem_omatch.2 ⟨hρQ.1, by rw [e1]; exact hσQ.1⟩
  have h2 : ρ.2 ∈ omatch hK Q ε (omotion hK ε (ρ, σ)) :=
    mem_omatch.2 ⟨hρQ.2, by rw [e2]; exact hσQ.2⟩
  have h := hc _ h1 _ h2
  fin_cases c
  · exact Or.inl h
  · exact Or.inr h

/-- **The count of the order vectors** (Section 16: "At every unit place its two normalized
orders are preserved ... At a nonunit place a hit is necessary by the forced input residue. The
list of active places hit is fixed at each length ... changes are needed in only ... positions.
Each has at most the two allocations indicated above. Including the choice of positions ..."): if
each segment `σ` of `X` satisfies `σ₂ − σ₁ = u (σ_ε ρ₂ − σ_ε ρ₁)` for an orientation `ε` and a
multiplier `u` that is a unit at all places of `Λ` but at most `m`, all of them in `H`, and at
those places the order of `σ₂ − σ₁` is `v(a₀)` or `v(sqLen ρ)/v(a₁)`, then the order vectors of
the segments of `X` on `Λ` take at most `2(2|H| + 1)^m` values. -/
theorem card_vectors_le (Λ : Finset (HeightOneSpectrum (𝓞 K)))
    (ha : ∀ 𝔭 ∈ Λ, ∀ c, a 𝔭 c ≠ 0) (ρ : K × K) (H : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ)
    (X : Finset (K × K))
    (hX : ∀ σ ∈ X, ∃ ε : Fin 2, ∃ u : K,
      σ.2 - σ.1 = u * (coordHom hK ε ρ.2 - coordHom hK ε ρ.1) ∧
      #(Λ.filter fun 𝔭 => ¬ OUnit a 𝔭 ε u) ≤ m ∧
      ∀ 𝔭 ∈ Λ, ¬ OUnit a 𝔭 ε u → 𝔭 ∈ H ∧
        (𝔭.valuation K (σ.2 - σ.1) = 𝔭.valuation K (a 𝔭 0) ∨
          𝔭.valuation K (σ.2 - σ.1) =
            𝔭.valuation K (sqLen hK ρ.1 ρ.2) / 𝔭.valuation K (a 𝔭 1))) :
    #(X.image fun σ (𝔭 : Λ) => orderVector K (σ.2 - σ.1) 𝔭) ≤ 2 * (#H * 2 + 1) ^ m := by
  classical
  obtain ⟨Pε, hPε⟩ : ∃ Pε : Fin 2 → K × K → Prop, Pε = fun ε σ => ∃ u : K,
      σ.2 - σ.1 = u * (coordHom hK ε ρ.2 - coordHom hK ε ρ.1) ∧
      #(Λ.filter fun 𝔭 => ¬ OUnit a 𝔭 ε u) ≤ m ∧
      ∀ 𝔭 ∈ Λ, ¬ OUnit a 𝔭 ε u → 𝔭 ∈ H ∧
        (𝔭.valuation K (σ.2 - σ.1) = 𝔭.valuation K (a 𝔭 0) ∨
          𝔭.valuation K (σ.2 - σ.1) =
            𝔭.valuation K (sqLen hK ρ.1 ρ.2) / 𝔭.valuation K (a 𝔭 1)) := ⟨_, rfl⟩
  have key : ∀ ε : Fin 2, #((X.filter fun σ => Pε ε σ).image
      fun σ (𝔭 : Λ) => orderVector K (σ.2 - σ.1) 𝔭) ≤ (#H * 2 + 1) ^ m := by
    intro ε
    obtain ⟨base, hbase⟩ : ∃ base : HeightOneSpectrum (𝓞 K) → ℤᵐ⁰, base = fun 𝔭 =>
        𝔭.valuation K (a 𝔭 0) * 𝔭.valuation K (coordHom hK ε ρ.2 - coordHom hK ε ρ.1) /
          𝔭.valuation K (a 𝔭 ε) := ⟨_, rfl⟩
    obtain ⟨O, hO⟩ : ∃ O : HeightOneSpectrum (𝓞 K) → Finset ℤᵐ⁰, O = fun 𝔭 =>
        {𝔭.valuation K (a 𝔭 0), 𝔭.valuation K (sqLen hK ρ.1 ρ.2) / 𝔭.valuation K (a 𝔭 1)} :=
      ⟨_, rfl⟩
    have hOc : ∀ 𝔭 ∈ H, #(O 𝔭) ≤ 2 := fun 𝔭 _ => by
      rw [hO]
      exact (card_insert_le _ _).trans (by rw [card_singleton])
    have hg : ∀ σ ∈ X.filter (fun σ => Pε ε σ), ∀ 𝔭 ∈ Λ,
        orderVector K (σ.2 - σ.1) 𝔭 ≠ base 𝔭 → 𝔭 ∈ H ∧ orderVector K (σ.2 - σ.1) 𝔭 ∈ O 𝔭 := by
      intro σ hσ 𝔭 h𝔭 hne
      have hσ' := (mem_filter.1 hσ).2
      rw [hPε] at hσ'
      obtain ⟨u, hmul, -, hnu⟩ := hσ'
      by_cases hun : OUnit a 𝔭 ε u
      · refine absurd ?_ hne
        rw [hbase]
        exact val_sub_of_oUnit (ha 𝔭 h𝔭) hun hmul
      · obtain ⟨hH, hv⟩ := hnu 𝔭 h𝔭 hun
        refine ⟨hH, ?_⟩
        rw [hO]
        simp only [orderVector]
        rcases hv with h | h
        · rw [h]; exact mem_insert_self _ _
        · rw [h]; exact mem_insert_of_mem (mem_singleton_self _)
    have hE : ∀ σ ∈ X.filter (fun σ => Pε ε σ),
        #(Λ.filter fun 𝔭 => orderVector K (σ.2 - σ.1) 𝔭 ≠ base 𝔭) ≤ m := by
      intro σ hσ
      have hσ' := (mem_filter.1 hσ).2
      rw [hPε] at hσ'
      obtain ⟨u, hmul, hm, -⟩ := hσ'
      refine le_trans (card_le_card fun 𝔭 h𝔭 => ?_) hm
      obtain ⟨h𝔭, hne⟩ := mem_filter.1 h𝔭
      refine mem_filter.2 ⟨h𝔭, fun hun => hne ?_⟩
      rw [hbase]
      exact val_sub_of_oUnit (ha 𝔭 h𝔭) hun hmul
    exact card_image_near_base_le' Λ base O H hOc (X.filter fun σ => Pε ε σ)
      (fun σ 𝔭 => orderVector K (σ.2 - σ.1) 𝔭) hg hE
  have hsub : (X.image fun σ (𝔭 : Λ) => orderVector K (σ.2 - σ.1) 𝔭) ⊆
      ((X.filter fun σ => Pε 0 σ).image fun σ (𝔭 : Λ) => orderVector K (σ.2 - σ.1) 𝔭) ∪
        ((X.filter fun σ => Pε 1 σ).image fun σ (𝔭 : Λ) => orderVector K (σ.2 - σ.1) 𝔭) := by
    intro v hv
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hv
    obtain ⟨ε, hε⟩ := hX σ hσ
    have hε' : Pε ε σ := by rw [hPε]; exact hε
    fin_cases ε
    · exact mem_union_left _ (mem_image.2 ⟨σ, mem_filter.2 ⟨hσ, hε'⟩, rfl⟩)
    · exact mem_union_right _ (mem_image.2 ⟨σ, mem_filter.2 ⟨hσ, hε'⟩, rfl⟩)
  calc #(X.image fun σ (𝔭 : Λ) => orderVector K (σ.2 - σ.1) 𝔭)
      ≤ #(((X.filter fun σ => Pε 0 σ).image fun σ (𝔭 : Λ) => orderVector K (σ.2 - σ.1) 𝔭) ∪
        ((X.filter fun σ => Pε 1 σ).image fun σ (𝔭 : Λ) => orderVector K (σ.2 - σ.1) 𝔭)) :=
        card_le_card hsub
    _ ≤ #((X.filter fun σ => Pε 0 σ).image fun σ (𝔭 : Λ) => orderVector K (σ.2 - σ.1) 𝔭) +
        #((X.filter fun σ => Pε 1 σ).image fun σ (𝔭 : Λ) => orderVector K (σ.2 - σ.1) 𝔭) :=
        card_union_le _ _
    _ ≤ (#H * 2 + 1) ^ m + (#H * 2 + 1) ^ m := add_le_add (key 0) (key 1)
    _ = 2 * (#H * 2 + 1) ^ m := by ring

end Places

end ArithmeticRigidity.AssertionB
