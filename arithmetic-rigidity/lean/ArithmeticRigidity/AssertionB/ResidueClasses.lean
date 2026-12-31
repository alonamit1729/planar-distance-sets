/-
Section 17 of Price's manuscript (Hexagon 2612.03581v1): Proposition 17.1, small residue
characteristics, with both coordinates at each place, and the form `SmallResidueClasses` of
`AgreementCount.lean` that Section 17.5 uses.

"Use §11.1, with fixed `A > 1`, `0 < ϵ < 1`, and a list of places, one over each of some distinct
primes `S^ϵ ≤ p ≤ S^A`. Assume `f log p ≤ √H` for each. We work with both coordinates at each
place. We will obtain some `η > 0` with `η < ϵ/4`, and `β > 0`. There are at most `S^{3η}` primes
of this list to set aside. At each remaining prime, called good, we normalize the two
coordinates by separate affine changes. A point is called an outlier at the prime if at least
one coordinate is then nonintegral." (Section 17)

The two coordinates at a place of `K` are `z` and `z̄` (`K` is stable under complex conjugation).
A normalization is an affine change `z ↦ (σ_c z − z₀)/a`, `a ≠ 0`, for each place and coordinate.
Orders are Mathlib's multiplicative valuations (`orderVector` of `DisplacementCount.lean`), so a
lower bound on an order is an upper bound on a valuation.

* `coordHom`, `NInt`, `Outlier`, `SameRes`, `SameLabel`: the two coordinates, integrality of a
  normalized coordinate, outliers, first residues, and the labels of a joint class (a residue, or
  one extra symbol at an outlier prime).
* `val_coord_eq_one`, `sameRes_motion_iff`: a motion `z ↦ uz + t`, `|u| = 1`, between two pairs
  of integral points whose source has different first residues in both coordinates acts by units,
  so it preserves and reflects first residues.
* `ResidueClasses`: Proposition 17.1 at `S = L`, `H = L^{0.005}`; a statement, proved in
  `HeavyClasses.lean` (Section 17.4) from `ClassesStart`, the output of Sections 17.1 to 17.3.
* `smallResidueClasses_of_residueClasses`: it gives `SmallResidueClasses`, the one-coordinate form
  that Section 17.5 uses.
-/
import ArithmeticRigidity.AssertionB.AgreementCount

open Finset Module NumberField IsDedekindDomain
open scoped WithZero

namespace ArithmeticRigidity.AssertionB

section Coordinates

variable {K : IntermediateField ℚ ℂ}

/-- The two coordinates at a place, as ring endomorphisms of `K`: `z` (`c = 0`) and `z̄`
(`c = 1`, complex conjugation, which maps `K` to itself). -/
noncomputable def coordHom (hK : ConjStable K) (c : Fin 2) : K →+* K :=
  if c = 0 then RingHom.id K else conjRing K hK

theorem coordHom_zero (hK : ConjStable K) : coordHom hK 0 = RingHom.id K := by
  simp [coordHom]

theorem coordHom_one (hK : ConjStable K) : coordHom hK 1 = conjRing K hK := by
  simp [coordHom]

variable [NumberField K] (hK : ConjStable K) (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)

/-- The normalized coordinate `c` of `x` at `𝔭`, `(σ_c x − z₀)/a`, is integral. -/
def NInt (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (x : K) : Prop :=
  orderVector K (coordHom hK c x - z₀ 𝔭 c) 𝔭 ≤ orderVector K (a 𝔭 c) 𝔭

noncomputable instance (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (x : K) :
    Decidable (NInt hK a z₀ 𝔭 c x) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- `x` is an outlier at `𝔭`: one of its two normalized coordinates is not integral. -/
def Outlier (𝔭 : HeightOneSpectrum (𝓞 K)) (x : K) : Prop :=
  ¬ (NInt hK a z₀ 𝔭 0 x ∧ NInt hK a z₀ 𝔭 1 x)

noncomputable instance (𝔭 : HeightOneSpectrum (𝓞 K)) (x : K) :
    Decidable (Outlier hK a z₀ 𝔭 x) :=
  inferInstanceAs (Decidable (¬ (_ ∧ _)))

/-- `x` and `y` have the same first residue in the normalized coordinate `c` at `𝔭`. -/
def SameRes (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (x y : K) : Prop :=
  orderVector K (coordHom hK c y - coordHom hK c x) 𝔭 < orderVector K (a 𝔭 c) 𝔭

noncomputable instance (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (x y : K) :
    Decidable (SameRes hK a 𝔭 c x y) :=
  inferInstanceAs (Decidable (_ < _))

/-- `x` and `y` have the same label at `𝔭` in the coordinate `c`: both are outliers (the extra
symbol), or neither is and they have the same first residue in that coordinate. -/
def SameLabel (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (x y : K) : Prop :=
  (Outlier hK a z₀ 𝔭 x ∧ Outlier hK a z₀ 𝔭 y) ∨
    (¬ Outlier hK a z₀ 𝔭 x ∧ ¬ Outlier hK a z₀ 𝔭 y ∧ SameRes hK a 𝔭 c x y)

noncomputable instance (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (x y : K) :
    Decidable (SameLabel hK a z₀ 𝔭 c x y) :=
  inferInstanceAs (Decidable (_ ∨ _))

variable {hK a z₀}

theorem sameRes_refl (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (x : K) :
    SameRes hK a 𝔭 c x x := by
  unfold SameRes orderVector
  rw [sub_self, Valuation.map_zero]
  exact (Valuation.pos_iff _).2 (ha 𝔭 c)

theorem sameRes_symm {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {x y : K}
    (h : SameRes hK a 𝔭 c x y) : SameRes hK a 𝔭 c y x := by
  unfold SameRes orderVector at *
  rwa [← Valuation.map_neg, neg_sub]

theorem sameRes_trans {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {x y z : K}
    (h₁ : SameRes hK a 𝔭 c x y) (h₂ : SameRes hK a 𝔭 c y z) : SameRes hK a 𝔭 c x z := by
  unfold SameRes orderVector at *
  have : coordHom hK c z - coordHom hK c x =
      (coordHom hK c z - coordHom hK c y) + (coordHom hK c y - coordHom hK c x) := by ring
  rw [this]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h₂ h₁)

/-- Two integral points with different first residues: the normalized difference is a unit. -/
theorem val_sub_eq_of_separated {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {x y : K}
    (hx : NInt hK a z₀ 𝔭 c x) (hy : NInt hK a z₀ 𝔭 c y) (hs : ¬ SameRes hK a 𝔭 c x y) :
    𝔭.valuation K (coordHom hK c y - coordHom hK c x) = 𝔭.valuation K (a 𝔭 c) :=
  orderVector_sub_eq_of_integral 𝔭 hx hy hs

/-- Two integral points: the normalized difference is integral. -/
theorem val_sub_le_of_int {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {x y : K}
    (hx : NInt hK a z₀ 𝔭 c x) (hy : NInt hK a z₀ 𝔭 c y) :
    𝔭.valuation K (coordHom hK c y - coordHom hK c x) ≤ 𝔭.valuation K (a 𝔭 c) := by
  unfold NInt orderVector at hx hy
  have h : coordHom hK c y - coordHom hK c x =
      (coordHom hK c y - z₀ 𝔭 c) - (coordHom hK c x - z₀ 𝔭 c) := by ring
  rw [h]
  exact (Valuation.map_sub _ _ _).trans (max_le hy hx)

omit [NumberField K] in
/-- A multiplier of modulus one: `u · ū = 1`. -/
theorem mul_conj_eq_one {u : K} (hu : ‖(u : ℂ)‖ = 1) : u * conjRing K hK u = 1 := by
  apply Subtype.ext
  rw [IntermediateField.coe_mul, conjRing_coe, IntermediateField.coe_one, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hu]
  norm_num

/-- **A unit motion.** Let `x ↦ x'`, `y ↦ y'` under `z ↦ uz + t` with `|u| = 1`, with `x, y`
integral and of different first residues in both coordinates at `𝔭`, and `x', y'` integral in
both coordinates there. Then `u` is a unit at `𝔭` in both coordinates. -/
theorem val_coord_eq_one (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) {𝔭 : HeightOneSpectrum (𝓞 K)} {u x y x' y' : K}
    (hu : ‖(u : ℂ)‖ = 1) (hmul : x' - y' = u * (x - y))
    (hx : ∀ c, NInt hK a z₀ 𝔭 c x) (hy : ∀ c, NInt hK a z₀ 𝔭 c y)
    (hs : ∀ c, ¬ SameRes hK a 𝔭 c x y)
    (hx' : ∀ c, NInt hK a z₀ 𝔭 c x') (hy' : ∀ c, NInt hK a z₀ 𝔭 c y') (c : Fin 2) :
    𝔭.valuation K (coordHom hK c u) = 1 := by
  -- each coordinate of `u` is integral
  have hle : ∀ c, 𝔭.valuation K (coordHom hK c u) ≤ 1 := by
    intro c
    have h1 := val_sub_eq_of_separated (hx c) (hy c) (hs c)
    have h2 := val_sub_le_of_int (hy' c) (hx' c)
    have h3 : coordHom hK c x' - coordHom hK c y' =
        coordHom hK c u * (coordHom hK c x - coordHom hK c y) := by
      rw [← map_sub, ← map_sub, ← map_mul, hmul]
    have h4 : coordHom hK c x - coordHom hK c y = -(coordHom hK c y - coordHom hK c x) := by ring
    rw [h3, Valuation.map_mul, h4, Valuation.map_neg, h1] at h2
    have hne : 𝔭.valuation K (a 𝔭 c) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 𝔭 c)
    have h2' : 𝔭.valuation K (coordHom hK c u) * 𝔭.valuation K (a 𝔭 c) ≤
        1 * 𝔭.valuation K (a 𝔭 c) := by rwa [one_mul]
    exact (mul_le_mul_iff_left₀ (pos_iff_ne_zero.2 hne)).1 h2'
  -- the product of the two coordinates is one
  have hprod : 𝔭.valuation K (coordHom hK 0 u) * 𝔭.valuation K (coordHom hK 1 u) = 1 := by
    rw [← Valuation.map_mul, coordHom_zero, coordHom_one, RingHom.id_apply, mul_conj_eq_one hu,
      Valuation.map_one]
  have h0 := hle 0
  have h1 := hle 1
  have e0 : 𝔭.valuation K (coordHom hK 0 u) = 1 := by
    refine le_antisymm h0 ?_
    calc (1 : ℤᵐ⁰) = 𝔭.valuation K (coordHom hK 0 u) * 𝔭.valuation K (coordHom hK 1 u) :=
          hprod.symm
      _ ≤ 𝔭.valuation K (coordHom hK 0 u) := mul_le_of_le_one_right' h1
  have e1 : 𝔭.valuation K (coordHom hK 1 u) = 1 := by
    rw [e0, one_mul] at hprod
    exact hprod
  fin_cases c
  · exact e0
  · exact e1

/-- A motion that is a unit in the coordinate `c` at `𝔭` preserves and reflects first residues
there: `x₁, x₂` agree if and only if `ux₁ + t, ux₂ + t` do. -/
theorem sameRes_motion_iff {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {u t x₁ x₂ : K}
    (hu : 𝔭.valuation K (coordHom hK c u) = 1) :
    SameRes hK a 𝔭 c (u * x₁ + t) (u * x₂ + t) ↔ SameRes hK a 𝔭 c x₁ x₂ := by
  unfold SameRes orderVector
  have h : coordHom hK c (u * x₂ + t) - coordHom hK c (u * x₁ + t) =
      coordHom hK c u * (coordHom hK c x₂ - coordHom hK c x₁) := by
    simp only [map_add, map_mul]; ring
  rw [h, Valuation.map_mul, hu, one_mul]

end Coordinates


/-! ### Proposition 17.1 -/

/-- **Proposition 17.1 of the manuscript** (small residue characteristics) at `S = L`,
`H = L^{0.005}`: "There are constants `b₀`, `D`, independent of the fixed integer `b` in the next
assertion. For large enough `S` depending also on `b`, outside `O(nS^{−β})` points, each point is
an outlier at most `b₀` times. On this retained set, for every sublist of at most `b` good primes
and a choice of one first residue per prime, each joint class has mass `≤ S^D/q`,
`q = ∏ p` (17.1), over the chosen sublist. At an outlier prime put the same extra symbol in place
of both residues, even if one coordinate is integral. In particular, a joint class specifies
exactly which of its primes have both coordinates integral. The constants may depend on `A`, `ϵ`."

The list of places is `Λ`, one place over each of some distinct primes `L^ϵ ≤ p ≤ L^A` with
`log N𝔭 = f log p ≤ √H`; the good places are `G`, at most `L^{3η}` fewer; the normalizations are
`a`, `z₀`; the retained set is `U`, outside at most `2nL^{−β}` points. A joint class is given by a
sublist `J`, a coordinate `c 𝔭` at each of its places and one of its points `x`: the points of `U`
with the label of `x` (`SameLabel`) at every place of `J`. The set `P` lies in a number field
`K ⊆ ℂ` stable under conjugation and has `D(P) ≤ Cn/√L` (Section 11.1 at `S = L`: the rectangle
bound then follows from Cauchy–Schwarz). `residueClasses_of_start` in `HeavyClasses.lean`
proves it (Section 17.4) from `ClassesStart`, the output of Sections 17.1 to 17.3, a statement
not proved in this library. -/
def ResidueClasses : Prop :=
  ∀ C ϵ A : ℝ, 0 < ϵ → ϵ < 1 → 1 < A → ∃ (η β D : ℝ) (b₀ : ℕ), 0 < η ∧ η < ϵ / 4 ∧ 0 < β ∧
    ∀ b : ℕ, ∃ n₀ : ℕ,
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P →
      ∀ hK : ConjStable K, FewDistances C (P.image (algebraMap K ℂ)) →
      ∀ Λ : Finset (HeightOneSpectrum (𝓞 K)),
        Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) ↑Λ →
        (∀ 𝔭 ∈ Λ, Real.log (2 * #P) ^ ϵ ≤ resChar 𝔭.asIdeal ∧
          (resChar 𝔭.asIdeal : ℝ) ≤ Real.log (2 * #P) ^ A ∧
          Real.log (Ideal.absNorm 𝔭.asIdeal) ≤ Real.sqrt (Real.log (2 * #P) ^ (1 / 200 : ℝ))) →
        ∃ G ⊆ Λ, (#Λ : ℝ) ≤ #G + Real.log (2 * #P) ^ (3 * η) ∧
          ∃ a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K, (∀ 𝔭 c, a 𝔭 c ≠ 0) ∧ ∃ U ⊆ P,
            (#(P \ U) : ℝ) ≤ 2 * #P * Real.log (2 * #P) ^ (-β) ∧
            (∀ x ∈ U, #(G.filter fun 𝔭 => Outlier hK a z₀ 𝔭 x) ≤ b₀) ∧
            ∀ J ⊆ G, #J ≤ b → ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2, ∀ x ∈ U,
              (#(U.filter fun y => ∀ 𝔭 ∈ J, SameLabel hK a z₀ 𝔭 (c 𝔭) x y) : ℝ) ≤
                #P * Real.log (2 * #P) ^ D / ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)

/-- From two coordinates to one: the points integral in the coordinate `z` at the places of `J`
with the first residue of `x` there lie in at most `2^{|J'|}` joint classes over the places `J'`
of `J` where `x` is not an outlier (one for each set of places where the point is an outlier);
`J` has at most `b₀` other places. -/
theorem card_class_one_coord_le {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
    {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {U : Finset K}
    {G J : Finset (HeightOneSpectrum (𝓞 K))} {b b₀ : ℕ} {M D A : ℝ} (hJG : J ⊆ G) (hJb : #J ≤ b)
    (hM : 0 ≤ M) (hL1 : 1 ≤ M) (hb : (2 : ℝ) ^ b ≤ M) (hA : 0 ≤ A)
    (hp : ∀ 𝔭 ∈ J, 1 ≤ (resChar 𝔭.asIdeal : ℝ) ∧ (resChar 𝔭.asIdeal : ℝ) ≤ M ^ A)
    (hout : ∀ x ∈ U, #(G.filter fun 𝔭 => Outlier hK a z₀ 𝔭 x) ≤ b₀) (N : ℝ)
    (hcls : ∀ J' ⊆ J, ∀ x ∈ U, (#(U.filter fun y => ∀ 𝔭 ∈ J', SameLabel hK a z₀ 𝔭 0 x y) : ℝ) ≤
      N * M ^ D / ∏ 𝔭 ∈ J', (resChar 𝔭.asIdeal : ℝ))
    (hN : 0 ≤ N) {x : K} (hx : x ∈ U) :
    (#(U.filter fun y => ∀ 𝔭 ∈ J, NInt hK a z₀ 𝔭 0 y ∧ SameRes hK a 𝔭 0 x y) : ℝ) ≤
      N * M ^ (D + A * b₀ + 1) / ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) := by
  classical
  set T := J.filter fun 𝔭 => Outlier hK a z₀ 𝔭 x with hT
  set J' := J \ T with hJ'
  have hTJ : T ⊆ J := filter_subset _ _
  have hJ'J : J' ⊆ J := sdiff_subset
  have hTb : #T ≤ b₀ := (card_le_card (filter_subset_filter _ hJG)).trans (hout x hx)
  set Y := U.filter fun y => ∀ 𝔭 ∈ J, NInt hK a z₀ 𝔭 0 y ∧ SameRes hK a 𝔭 0 x y with hY
  -- the points of `Y` by the set of places of `J'` where they are outliers
  have hmaps : Set.MapsTo (fun y => J'.filter fun 𝔭 => Outlier hK a z₀ 𝔭 y) Y J'.powerset :=
    fun y _ => mem_powerset.2 (filter_subset _ _)
  have hcard := card_eq_sum_card_fiberwise hmaps
  have hq0 : ∀ I ⊆ J, 0 < ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ) := fun I hI =>
    prod_pos fun 𝔭 h𝔭 => by linarith [(hp 𝔭 (hI h𝔭)).1]
  have hfib : ∀ O ∈ J'.powerset,
      (#(Y.filter fun y => (J'.filter fun 𝔭 => Outlier hK a z₀ 𝔭 y) = O) : ℝ) ≤
        N * M ^ D / ∏ 𝔭 ∈ J', (resChar 𝔭.asIdeal : ℝ) := by
    intro O _
    rcases (Y.filter fun y => (J'.filter fun 𝔭 => Outlier hK a z₀ 𝔭 y) = O).eq_empty_or_nonempty
      with h0 | ⟨z, hz⟩
    · rw [h0, card_empty, Nat.cast_zero]
      exact div_nonneg (mul_nonneg hN (Real.rpow_nonneg hM _)) (hq0 J' hJ'J).le
    obtain ⟨hzY, hzO⟩ := mem_filter.1 hz
    obtain ⟨hzU, hzJ⟩ := mem_filter.1 hzY
    have hsub : (Y.filter fun y => (J'.filter fun 𝔭 => Outlier hK a z₀ 𝔭 y) = O) ⊆
        U.filter fun y => ∀ 𝔭 ∈ J', SameLabel hK a z₀ 𝔭 0 z y := by
      intro y hy
      obtain ⟨hyY, hyO⟩ := mem_filter.1 hy
      obtain ⟨hyU, hyJ⟩ := mem_filter.1 hyY
      refine mem_filter.2 ⟨hyU, fun 𝔭 h𝔭 => ?_⟩
      have h𝔭J : 𝔭 ∈ J := hJ'J h𝔭
      by_cases hzo : Outlier hK a z₀ 𝔭 z
      · -- both are outliers
        have hmem : 𝔭 ∈ J'.filter fun 𝔭 => Outlier hK a z₀ 𝔭 z := mem_filter.2 ⟨h𝔭, hzo⟩
        rw [hzO, ← hyO] at hmem
        exact Or.inl ⟨hzo, (mem_filter.1 hmem).2⟩
      · have hyo : ¬ Outlier hK a z₀ 𝔭 y := by
          intro hyo
          have hmem : 𝔭 ∈ J'.filter fun 𝔭 => Outlier hK a z₀ 𝔭 y := mem_filter.2 ⟨h𝔭, hyo⟩
          rw [hyO, ← hzO] at hmem
          exact hzo (mem_filter.1 hmem).2
        exact Or.inr ⟨hzo, hyo, sameRes_trans (sameRes_symm (hzJ 𝔭 h𝔭J).2) (hyJ 𝔭 h𝔭J).2⟩
    exact le_trans (by exact_mod_cast card_le_card hsub) (hcls J' hJ'J z hzU)
  -- the product over `J` against the product over `J'`
  have hsplit : (∏ 𝔭 ∈ J', (resChar 𝔭.asIdeal : ℝ)) * ∏ 𝔭 ∈ T, (resChar 𝔭.asIdeal : ℝ) =
      ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) := prod_sdiff hTJ
  have hMA : 1 ≤ M ^ A := Real.one_le_rpow hL1 hA
  have hTprod : ∏ 𝔭 ∈ T, (resChar 𝔭.asIdeal : ℝ) ≤ M ^ (A * b₀) := by
    calc ∏ 𝔭 ∈ T, (resChar 𝔭.asIdeal : ℝ) ≤ ∏ _𝔭 ∈ T, M ^ A :=
          prod_le_prod₀ (fun 𝔭 h𝔭 => by linarith [(hp 𝔭 (hTJ h𝔭)).1])
            (fun 𝔭 h𝔭 => (hp 𝔭 (hTJ h𝔭)).2)
      _ = (M ^ A) ^ #T := prod_const _
      _ ≤ (M ^ A) ^ b₀ := pow_le_pow_right₀ hMA hTb
      _ = M ^ (A * b₀) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hM]
  have hJ'b : #J' ≤ b := (card_le_card hJ'J).trans hJb
  have hpow : (2 : ℝ) ^ #J' ≤ M := le_trans (pow_le_pow_right₀ (by norm_num) hJ'b) hb
  have hqJ := hq0 J le_rfl
  have hqJ' := hq0 J' hJ'J
  calc (#Y : ℝ) = ∑ O ∈ J'.powerset,
        (#(Y.filter fun y => (J'.filter fun 𝔭 => Outlier hK a z₀ 𝔭 y) = O) : ℝ) := by
        rw [hcard]; push_cast; rfl
    _ ≤ ∑ _O ∈ J'.powerset, N * M ^ D / ∏ 𝔭 ∈ J', (resChar 𝔭.asIdeal : ℝ) := sum_le_sum hfib
    _ = 2 ^ #J' * (N * M ^ D / ∏ 𝔭 ∈ J', (resChar 𝔭.asIdeal : ℝ)) := by
        rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring
    _ ≤ M * (N * M ^ D / ∏ 𝔭 ∈ J', (resChar 𝔭.asIdeal : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow (div_nonneg (mul_nonneg hN (Real.rpow_nonneg hM _))
          hqJ'.le)
    _ = M * (N * M ^ D * (∏ 𝔭 ∈ T, (resChar 𝔭.asIdeal : ℝ)) /
          ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)) := by
        rw [← hsplit, mul_div_mul_right _ _ (hq0 T hTJ).ne']
    _ ≤ M * (N * M ^ D * M ^ (A * b₀) / ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hTprod (mul_nonneg hN (Real.rpow_nonneg hM _))) hqJ.le)
          (by linarith)
    _ = N * M ^ (D + A * b₀ + 1) / ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) := by
        have hM0 : 0 < M := by linarith
        rw [Real.rpow_add hM0, Real.rpow_add hM0, Real.rpow_one]; ring

/-- **Proposition 17.1 gives the form that Section 17.5 uses**: `SmallResidueClasses`, with the
coordinate `z` alone, the same good places, the normalizations of `z`, the same retained set, and
the exponent `D + Ab₀ + 1`. -/
theorem smallResidueClasses_of_residueClasses (h : ResidueClasses) : SmallResidueClasses := by
  intro C ϵ A hϵ hϵ1 hA
  obtain ⟨η, β, D, b₀, hη, hηϵ, hβ, hb⟩ := h C ϵ A hϵ hϵ1 hA
  refine ⟨η, D + A * b₀ + 1, b₀, hη, hηϵ, fun b => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hb b
  set X : ℝ := max ((2 : ℝ) ^ b) 1 with hX
  refine ⟨2, β, max n₀ ⌈Real.exp X⌉₊, hβ, ?_⟩
  intro K _ P hP hK _ hfew Λ hinj hΛ
  have hP₀ : n₀ ≤ #P := (le_max_left _ _).trans hP
  have hPX : Real.exp X ≤ #P := (Nat.ceil_le.1 ((le_max_right _ _).trans hP))
  have hPpos : (0 : ℝ) < #P := lt_of_lt_of_le (Real.exp_pos X) hPX
  set M := Real.log (2 * #P) with hM
  have hXM : X ≤ M := by
    rw [hM, Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hXM
  have hMb : (2 : ℝ) ^ b ≤ M := (le_max_left _ _).trans hXM
  obtain ⟨G, hGΛ, hGcard, a, z₀, ha, U, hUP, hU, hout, hcls⟩ := hn₀ K P hP₀ hK hfew Λ hinj hΛ
  refine ⟨G, hGΛ, hGcard, fun 𝔭 => a 𝔭 0, fun 𝔭 => z₀ 𝔭 0, U, hUP, hU, ?_, ?_⟩
  · intro x hx
    refine le_trans (card_le_card fun 𝔭 h𝔭 => ?_) (hout x hx)
    obtain ⟨h𝔭G, h𝔭x⟩ := mem_filter.1 h𝔭
    refine mem_filter.2 ⟨h𝔭G, fun hboth => h𝔭x ?_⟩
    have := hboth.1
    simpa [NInt, coordHom_zero] using this
  · intro x hx J hJG hJb _
    have hp : ∀ 𝔭 ∈ J, 1 ≤ (resChar 𝔭.asIdeal : ℝ) ∧ (resChar 𝔭.asIdeal : ℝ) ≤ M ^ A := by
      intro 𝔭 h𝔭
      obtain ⟨h1, h2, -⟩ := hΛ 𝔭 (hGΛ (hJG h𝔭))
      exact ⟨le_trans (Real.one_le_rpow hM1 hϵ.le) h1, h2⟩
    have h := card_class_one_coord_le (b := b) (b₀ := b₀) (D := D) (A := A) hJG hJb
      (by linarith) hM1 hMb (by linarith) hp hout (#P : ℝ)
      (fun J' hJ' x hx => hcls J' (hJ'.trans hJG) ((card_le_card hJ').trans hJb) (fun _ => 0) x hx)
      hPpos.le hx
    refine le_trans (le_of_eq ?_) h
    congr 2

end ArithmeticRigidity.AssertionB
