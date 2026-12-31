/-
Section 17.2 of Price's manuscript (Hexagon 2612.03581v1), the local tools: a pole of the
multiplier forces a source residue, joint cosets modulo the valuation rings, the residue of the
multiplier for a pair of cosets, and translation residues.

"If at least `a/2` places are nonunit for the in-order motion, fix their subset and signs. On
`y ↦ y′` one source residue per such place is forced, since both points are integral there. ...
Otherwise fix the unit subset `I ⊆ J`, `|I| > a/2`. Group points by their joint cosets modulo the
two valuation rings throughout `I`, recording the coordinates up to additive integral changes. All
matches `x ↦ y′` in the swapped order for one motion require a single such source coset. ...
Thus there remain at most `S^{2000}` coset pairs. For each, the first-residue multiplier is
prescribed on `I`. At every place there, in a nonintegral coordinate of `x`, the difference from
`y` has fixed negative order and leading residue. The difference from `x′` to `y′` in the same
coordinate has the same order, with leading residue fixed by the other coset. ... For fixed
multipliers on `I` partition potential matches `y ↦ y′` by their translation residues in one
chosen coordinate per prime there. Each part has area at most `S^{C∗−ϵa/2}` by fixing the
target, and the motion uses one part." (Section 17.2)

Cosets and residues are taken after the normalization `z ↦ (σ_c z − z₀)/a` of `ResidueClasses`:
two points lie in one coset when the normalized difference is integral, and have the same first
residue when it lies in the maximal ideal.

* `sameRes_of_pole`: a pole of `σ_c u` forces the source residue of the matches with integral
  targets.
* `SameCos`, `jcos`: cosets in one coordinate, joint cosets over a list (both coordinates);
  `nInt_of_sameCos`: integrality is a coset invariant; `card_heavy_le`: at most `|Z|/μ` joint
  cosets have more than `μ` points.
* `sameCos_of_unit`, `sameCos_image_of_unit`: a unit motion forces the source coset of the matches
  with integral targets, and the target coset of the matches with integral sources.
* `val_sub_lt_one_of_cosets`: the first residue of the multiplier is fixed by the cosets of `x`
  and `x′`.
* `TRes`, `trcls`: translation residues and their classes; `tRes_of_match`: the matches of one
  motion lie in one class; `card_trcls_le`: a class has at most `|P|` times the largest joint
  class of a source.
-/
import ArithmeticRigidity.AssertionB.OutlierCounts

open Finset NumberField IsDedekindDomain
open scoped WithZero

namespace ArithmeticRigidity.AssertionB

section Cosets

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- `x` and `y` lie in one coset modulo the valuation ring in the normalized coordinate `c` at
`𝔭`: `(σ_c y − σ_c x)/a` is integral. -/
def SameCos (hK : ConjStable K) (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (x y : K) : Prop :=
  orderVector K (coordHom hK c y - coordHom hK c x) 𝔭 ≤ orderVector K (a 𝔭 c) 𝔭

noncomputable instance (hK : ConjStable K) (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (x y : K) : Decidable (SameCos hK a 𝔭 c x y) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- The joint coset of `x` in `Z` over a list `I` of places: the points of `Z` in the coset of `x`
in both coordinates at every place of `I`. -/
noncomputable def jcos (hK : ConjStable K) (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (Z : Finset K) (I : Finset (HeightOneSpectrum (𝓞 K))) (x : K) : Finset K :=
  Z.filter fun y => ∀ 𝔭 ∈ I, ∀ c : Fin 2, SameCos hK a 𝔭 c x y

/-- The translation residues of the pairs `m = (z, w)` and `m′ = (z′, w′)` agree at `𝔭` in the
coordinate `c`, for the multiplier `u₀`: `(σ_c w′ − σ_c u₀ σ_c z′) − (σ_c w − σ_c u₀ σ_c z)` lies
in `a` times the maximal ideal. -/
def TRes (hK : ConjStable K) (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (u₀ : K) (m m' : K × K) : Prop :=
  orderVector K ((coordHom hK c m'.2 - coordHom hK c u₀ * coordHom hK c m'.1) -
    (coordHom hK c m.2 - coordHom hK c u₀ * coordHom hK c m.1)) 𝔭 < orderVector K (a 𝔭 c) 𝔭

noncomputable instance (hK : ConjStable K) (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (u₀ : K) (m m' : K × K) :
    Decidable (TRes hK a 𝔭 c u₀ m m') :=
  inferInstanceAs (Decidable (_ < _))

/-- The translation-residue class of a pair `m` in a set `S` of pairs, over the places `I` in the
coordinates `c`, for the multiplier `u₀`. -/
noncomputable def trcls (hK : ConjStable K) (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (I : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → Fin 2) (u₀ : K)
    (S : Finset (K × K)) (m : K × K) : Finset (K × K) :=
  S.filter fun m' => ∀ 𝔭 ∈ I, TRes hK a 𝔭 (c 𝔭) u₀ m m'

variable {hK : ConjStable K} {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

/-- **A pole forces the source residue.** If `σ_c u` has a pole at `𝔭` and `uz₁ + t`, `uz₂ + t`
are integral in the coordinate `c`, then `z₁` and `z₂` have the same first residue there. -/
theorem sameRes_of_pole (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2}
    {u t z₁ z₂ : K} (hu : 1 < 𝔭.valuation K (coordHom hK c u))
    (h₁ : NInt hK a z₀ 𝔭 c (u * z₁ + t)) (h₂ : NInt hK a z₀ 𝔭 c (u * z₂ + t)) :
    SameRes hK a 𝔭 c z₁ z₂ := by
  have hd := val_sub_le_of_int h₁ h₂
  have h : coordHom hK c (u * z₂ + t) - coordHom hK c (u * z₁ + t) =
      coordHom hK c u * (coordHom hK c z₂ - coordHom hK c z₁) := by
    simp only [map_add, map_mul]; ring
  rw [h, Valuation.map_mul] at hd
  unfold SameRes orderVector
  have hapos : 0 < 𝔭.valuation K (a 𝔭 c) := (Valuation.pos_iff _).2 (ha 𝔭 c)
  rcases eq_or_ne (𝔭.valuation K (coordHom hK c z₂ - coordHom hK c z₁)) 0 with h0 | h0
  · rw [h0]
    exact hapos
  · have h1 : 1 * 𝔭.valuation K (coordHom hK c z₂ - coordHom hK c z₁) <
        𝔭.valuation K (coordHom hK c u) * 𝔭.valuation K (coordHom hK c z₂ - coordHom hK c z₁) :=
      (mul_lt_mul_iff_left₀ (pos_iff_ne_zero.2 h0)).2 hu
    rw [one_mul] at h1
    exact lt_of_lt_of_le h1 hd

theorem sameCos_refl (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (x : K) :
    SameCos hK a 𝔭 c x x := by
  unfold SameCos orderVector
  rw [sub_self, Valuation.map_zero]
  exact zero_le

theorem sameCos_symm {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {x y : K}
    (h : SameCos hK a 𝔭 c x y) : SameCos hK a 𝔭 c y x := by
  unfold SameCos orderVector at *
  rwa [← Valuation.map_neg, neg_sub]

theorem sameCos_trans {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {x y z : K}
    (h₁ : SameCos hK a 𝔭 c x y) (h₂ : SameCos hK a 𝔭 c y z) : SameCos hK a 𝔭 c x z := by
  unfold SameCos orderVector at *
  have : coordHom hK c z - coordHom hK c x =
      (coordHom hK c z - coordHom hK c y) + (coordHom hK c y - coordHom hK c x) := by ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le h₂ h₁)

/-- Integrality of a normalized coordinate depends only on the coset. -/
theorem nInt_of_sameCos {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {x y : K}
    (hx : NInt hK a z₀ 𝔭 c x) (h : SameCos hK a 𝔭 c x y) : NInt hK a z₀ 𝔭 c y := by
  unfold NInt SameCos orderVector at *
  have : coordHom hK c y - z₀ 𝔭 c =
      (coordHom hK c y - coordHom hK c x) + (coordHom hK c x - z₀ 𝔭 c) := by ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le h hx)

/-- **A unit motion forces the source coset**: if `σ_c u` is a unit at `𝔭` and `uz₁ + t`,
`uz₂ + t` are integral in the coordinate `c`, then `z₁` and `z₂` lie in one coset there. -/
theorem sameCos_of_unit {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {u t z₁ z₂ : K}
    (hu : 𝔭.valuation K (coordHom hK c u) = 1) (h₁ : NInt hK a z₀ 𝔭 c (u * z₁ + t))
    (h₂ : NInt hK a z₀ 𝔭 c (u * z₂ + t)) : SameCos hK a 𝔭 c z₁ z₂ := by
  have hd := val_sub_le_of_int h₁ h₂
  have h : coordHom hK c (u * z₂ + t) - coordHom hK c (u * z₁ + t) =
      coordHom hK c u * (coordHom hK c z₂ - coordHom hK c z₁) := by
    simp only [map_add, map_mul]; ring
  rw [h, Valuation.map_mul, hu, one_mul] at hd
  exact hd

/-- **A unit motion forces the target coset**: if `σ_c u` is a unit at `𝔭` and `z₁, z₂` are
integral in the coordinate `c`, then `uz₁ + t` and `uz₂ + t` lie in one coset there. -/
theorem sameCos_image_of_unit {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {u t z₁ z₂ : K}
    (hu : 𝔭.valuation K (coordHom hK c u) = 1) (h₁ : NInt hK a z₀ 𝔭 c z₁)
    (h₂ : NInt hK a z₀ 𝔭 c z₂) : SameCos hK a 𝔭 c (u * z₁ + t) (u * z₂ + t) := by
  have hd := val_sub_le_of_int h₁ h₂
  unfold SameCos orderVector
  have h : coordHom hK c (u * z₂ + t) - coordHom hK c (u * z₁ + t) =
      coordHom hK c u * (coordHom hK c z₂ - coordHom hK c z₁) := by
    simp only [map_add, map_mul]; ring
  rw [h, Valuation.map_mul, hu, one_mul]
  exact hd

section JointCosets

variable {Z : Finset K} {I : Finset (HeightOneSpectrum (𝓞 K))}

theorem mem_jcos {x y : K} :
    y ∈ jcos hK a Z I x ↔ y ∈ Z ∧ ∀ 𝔭 ∈ I, ∀ c : Fin 2, SameCos hK a 𝔭 c x y :=
  mem_filter

theorem mem_jcos_self {x : K} (hx : x ∈ Z) : x ∈ jcos hK a Z I x :=
  mem_jcos.2 ⟨hx, fun 𝔭 _ c => sameCos_refl 𝔭 c x⟩

theorem jcos_eq_of_mem {x y : K} (hy : y ∈ jcos hK a Z I x) :
    jcos hK a Z I y = jcos hK a Z I x := by
  have hxy := (mem_jcos.1 hy).2
  ext w
  simp only [mem_jcos]
  constructor
  · rintro ⟨hw, h⟩
    exact ⟨hw, fun 𝔭 h𝔭 c => sameCos_trans (hxy 𝔭 h𝔭 c) (h 𝔭 h𝔭 c)⟩
  · rintro ⟨hw, h⟩
    exact ⟨hw, fun 𝔭 h𝔭 c => sameCos_trans (sameCos_symm (hxy 𝔭 h𝔭 c)) (h 𝔭 h𝔭 c)⟩

/-- **Heavy cosets are few**: at most `|Z|/μ` joint cosets have more than `μ` points. -/
theorem card_heavy_le {μ : ℝ} :
    (#((Z.image (jcos hK a Z I)).filter fun C => μ < (#C : ℝ)) : ℝ) * μ ≤ #Z := by
  classical
  set H := (Z.image (jcos hK a Z I)).filter fun C => μ < (#C : ℝ) with hH
  have hdisj : ∀ C ∈ H, ∀ D ∈ H, C ≠ D → Disjoint (id C) (id D) := by
    intro C hC D hD hne
    obtain ⟨x₁, -, rfl⟩ := mem_image.1 (mem_filter.1 hC).1
    obtain ⟨x₂, -, rfl⟩ := mem_image.1 (mem_filter.1 hD).1
    refine Finset.disjoint_left.2 fun y hy₁ hy₂ => hne ?_
    exact (jcos_eq_of_mem hy₁).symm.trans (jcos_eq_of_mem hy₂)
  have hsum : ∑ C ∈ H, #C ≤ #Z := by
    have h := card_biUnion hdisj
    simp only [id] at h
    rw [← h]
    refine card_le_card (biUnion_subset.2 fun C hC => ?_)
    obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_filter.1 hC).1
    exact filter_subset _ _
  have h1 : ∑ C ∈ H, μ ≤ ∑ C ∈ H, (#C : ℝ) := sum_le_sum fun C hC => (mem_filter.1 hC).2.le
  rw [sum_const, nsmul_eq_mul] at h1
  have h2 : (∑ C ∈ H, (#C : ℝ)) ≤ #Z := by exact_mod_cast hsum
  linarith

end JointCosets

omit [NumberField K] in
/-- The algebra behind `val_sub_lt_one_of_cosets`, for one valuation `v`, normalizing element
`A`, center `Z`: if `X′ − Y′ = U(X − Y)`, `X′₀ − Y′₀ = U₀(X₀ − Y₀)`, `v(U) = 1`, `X₀` is not
integral, `X ≡ X₀`, `X′ ≡ X′₀` modulo integers and `Y, Y₀, Y′, Y′₀` are integral, then
`v(U − U₀) < 1`. -/
theorem val_sub_lt_one_core (v : Valuation K ℤᵐ⁰) {A U U₀ X Y X' Y' X₀ Y₀ X₀' Y₀' Z : K}
    (hmul : X' - Y' = U * (X - Y)) (hmul₀ : X₀' - Y₀' = U₀ * (X₀ - Y₀)) (hU : v U = 1)
    (hX₀ : v A < v (X₀ - Z)) (hX : v (X - X₀) ≤ v A) (hX' : v (X' - X₀') ≤ v A)
    (hY : v (Y - Z) ≤ v A) (hY₀ : v (Y₀ - Z) ≤ v A) (hY' : v (Y' - Z) ≤ v A)
    (hY₀' : v (Y₀' - Z) ≤ v A) : v (U - U₀) < 1 := by
  have hD₀ : v A < v (X₀ - Y₀) := by
    have h1 : X₀ - Y₀ = (X₀ - Z) - (Y₀ - Z) := by ring
    rw [h1, Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt hY₀ hX₀)]
    exact hX₀
  have hYY : v (Y - Y₀) ≤ v A := by
    have h1 : Y - Y₀ = (Y - Z) - (Y₀ - Z) := by ring
    rw [h1]
    exact (Valuation.map_sub _ _ _).trans (max_le hY hY₀)
  have hYY' : v (Y' - Y₀') ≤ v A := by
    have h1 : Y' - Y₀' = (Y' - Z) - (Y₀' - Z) := by ring
    rw [h1]
    exact (Valuation.map_sub _ _ _).trans (max_le hY' hY₀')
  have hDD : v ((X₀ - Y₀) - (X - Y)) ≤ v A := by
    have h1 : (X₀ - Y₀) - (X - Y) = -((X - X₀) - (Y - Y₀)) := by ring
    rw [h1, Valuation.map_neg]
    exact (Valuation.map_sub _ _ _).trans (max_le hX hYY)
  have hDD' : v ((X' - Y') - (X₀' - Y₀')) ≤ v A := by
    have h1 : (X' - Y') - (X₀' - Y₀') = (X' - X₀') - (Y' - Y₀') := by ring
    rw [h1]
    exact (Valuation.map_sub _ _ _).trans (max_le hX' hYY')
  have hkey : (U - U₀) * (X₀ - Y₀) = U * ((X₀ - Y₀) - (X - Y)) + ((X' - Y') - (X₀' - Y₀')) := by
    rw [hmul, hmul₀]; ring
  have hle : v ((U - U₀) * (X₀ - Y₀)) ≤ v A := by
    rw [hkey]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ hDD')
    rw [Valuation.map_mul, hU, one_mul]
    exact hDD
  rw [Valuation.map_mul] at hle
  have hpos : 0 < v (X₀ - Y₀) := lt_of_le_of_lt zero_le hD₀
  have h2 : v (U - U₀) * v (X₀ - Y₀) < 1 * v (X₀ - Y₀) := by
    rw [one_mul]
    exact lt_of_le_of_lt hle hD₀
  exact (mul_lt_mul_iff_left₀ hpos).1 h2

/-- **The first residue of the multiplier is fixed by a pair of cosets.** At `𝔭`, in a
coordinate `c` in which `x₀` is not integral: let `x′ − y′ = u(x − y)` and
`x′₀ − y′₀ = u₀(x₀ − y₀)`, with `x, x₀` in one coset, `x′, x′₀` in one coset, `y, y₀, y′, y′₀`
integral and `σ_c u` a unit. Then `σ_c u ≡ σ_c u₀` modulo `𝔭`. -/
theorem val_sub_lt_one_of_cosets {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2}
    {u u₀ x y x' y' x₀ y₀ x₀' y₀' : K}
    (hmul : x' - y' = u * (x - y)) (hmul₀ : x₀' - y₀' = u₀ * (x₀ - y₀))
    (hu : 𝔭.valuation K (coordHom hK c u) = 1) (hx₀ : ¬ NInt hK a z₀ 𝔭 c x₀)
    (hx : SameCos hK a 𝔭 c x₀ x) (hx' : SameCos hK a 𝔭 c x₀' x')
    (hy : NInt hK a z₀ 𝔭 c y) (hy₀ : NInt hK a z₀ 𝔭 c y₀)
    (hy' : NInt hK a z₀ 𝔭 c y') (hy₀' : NInt hK a z₀ 𝔭 c y₀') :
    𝔭.valuation K (coordHom hK c u - coordHom hK c u₀) < 1 := by
  unfold NInt SameCos orderVector at *
  have hm : coordHom hK c x' - coordHom hK c y' =
      coordHom hK c u * (coordHom hK c x - coordHom hK c y) := by
    rw [← map_sub, ← map_sub, ← map_mul, hmul]
  have hm₀ : coordHom hK c x₀' - coordHom hK c y₀' =
      coordHom hK c u₀ * (coordHom hK c x₀ - coordHom hK c y₀) := by
    rw [← map_sub, ← map_sub, ← map_mul, hmul₀]
  exact val_sub_lt_one_core (𝔭.valuation K) hm hm₀ hu (not_le.1 hx₀) hx hx' hy hy₀ hy' hy₀'

section Translations

variable {I : Finset (HeightOneSpectrum (𝓞 K))} {c : HeightOneSpectrum (𝓞 K) → Fin 2} {u₀ : K}

theorem tRes_refl (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) (𝔭 : HeightOneSpectrum (𝓞 K)) (j : Fin 2)
    (m : K × K) : TRes hK a 𝔭 j u₀ m m := by
  unfold TRes orderVector
  rw [sub_self, Valuation.map_zero]
  exact (Valuation.pos_iff _).2 (ha 𝔭 j)

theorem tRes_symm {𝔭 : HeightOneSpectrum (𝓞 K)} {j : Fin 2} {m m' : K × K}
    (h : TRes hK a 𝔭 j u₀ m m') : TRes hK a 𝔭 j u₀ m' m := by
  unfold TRes orderVector at *
  rwa [← Valuation.map_neg, neg_sub]

theorem tRes_trans {𝔭 : HeightOneSpectrum (𝓞 K)} {j : Fin 2} {m m' m'' : K × K}
    (h₁ : TRes hK a 𝔭 j u₀ m m') (h₂ : TRes hK a 𝔭 j u₀ m' m'') : TRes hK a 𝔭 j u₀ m m'' := by
  unfold TRes orderVector at *
  set e := coordHom hK j u₀
  have : (coordHom hK j m''.2 - e * coordHom hK j m''.1) -
        (coordHom hK j m.2 - e * coordHom hK j m.1) =
      ((coordHom hK j m''.2 - e * coordHom hK j m''.1) -
        (coordHom hK j m'.2 - e * coordHom hK j m'.1)) +
      ((coordHom hK j m'.2 - e * coordHom hK j m'.1) -
        (coordHom hK j m.2 - e * coordHom hK j m.1)) := by ring
  rw [this]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h₂ h₁)

/-- **The matches of one motion have one translation residue**: if `σ_c u ≡ σ_c u₀` modulo `𝔭`
and `z₁, z₂` are integral in the coordinate `c`, the pairs `(z₁, uz₁ + t)`, `(z₂, uz₂ + t)` have
the same translation residue there. -/
theorem tRes_of_match (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) {𝔭 : HeightOneSpectrum (𝓞 K)} {j : Fin 2}
    {u t z₁ z₂ : K} (hu : 𝔭.valuation K (coordHom hK j u - coordHom hK j u₀) < 1)
    (h₁ : NInt hK a z₀ 𝔭 j z₁) (h₂ : NInt hK a z₀ 𝔭 j z₂) :
    TRes hK a 𝔭 j u₀ (z₁, u * z₁ + t) (z₂, u * z₂ + t) := by
  have hd := val_sub_le_of_int h₁ h₂
  unfold TRes orderVector
  have h : (coordHom hK j (u * z₂ + t) - coordHom hK j u₀ * coordHom hK j z₂) -
      (coordHom hK j (u * z₁ + t) - coordHom hK j u₀ * coordHom hK j z₁) =
      (coordHom hK j u - coordHom hK j u₀) * (coordHom hK j z₂ - coordHom hK j z₁) := by
    simp only [map_add, map_mul]; ring
  rw [h, Valuation.map_mul]
  have hapos : 0 < 𝔭.valuation K (a 𝔭 j) := (Valuation.pos_iff _).2 (ha 𝔭 j)
  rcases eq_or_ne (𝔭.valuation K (coordHom hK j z₂ - coordHom hK j z₁)) 0 with h0 | h0
  · rw [h0, mul_zero]
    exact hapos
  · exact lt_of_lt_of_le (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hu) hd

/-- Two pairs with the same target and the same translation residue have the same first
residue of the source, when `σ_c u₀` is a unit. -/
theorem sameRes_of_tRes {𝔭 : HeightOneSpectrum (𝓞 K)} {j : Fin 2} {m m' : K × K}
    (hu₀ : 𝔭.valuation K (coordHom hK j u₀) = 1) (hw : m.2 = m'.2)
    (h : TRes hK a 𝔭 j u₀ m m') : SameRes hK a 𝔭 j m.1 m'.1 := by
  unfold TRes orderVector at h
  unfold SameRes orderVector
  have e : (coordHom hK j m'.2 - coordHom hK j u₀ * coordHom hK j m'.1) -
      (coordHom hK j m.2 - coordHom hK j u₀ * coordHom hK j m.1) =
      -(coordHom hK j u₀ * (coordHom hK j m'.1 - coordHom hK j m.1)) := by
    rw [hw]; ring
  rw [e, Valuation.map_neg, Valuation.map_mul, hu₀, one_mul] at h
  exact h

theorem mem_trcls {S : Finset (K × K)} {m m' : K × K} :
    m' ∈ trcls hK a I c u₀ S m ↔ m' ∈ S ∧ ∀ 𝔭 ∈ I, TRes hK a 𝔭 (c 𝔭) u₀ m m' :=
  mem_filter

theorem mem_trcls_self (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) {S : Finset (K × K)} {m : K × K} (hm : m ∈ S) :
    m ∈ trcls hK a I c u₀ S m :=
  mem_trcls.2 ⟨hm, fun 𝔭 _ => tRes_refl ha 𝔭 _ m⟩

theorem trcls_eq_of_rel {S : Finset (K × K)} {m m' : K × K}
    (h : ∀ 𝔭 ∈ I, TRes hK a 𝔭 (c 𝔭) u₀ m m') :
    trcls hK a I c u₀ S m' = trcls hK a I c u₀ S m := by
  ext w
  simp only [mem_trcls]
  constructor
  · rintro ⟨hw, h'⟩
    exact ⟨hw, fun 𝔭 h𝔭 => tRes_trans (h 𝔭 h𝔭) (h' 𝔭 h𝔭)⟩
  · rintro ⟨hw, h'⟩
    exact ⟨hw, fun 𝔭 h𝔭 => tRes_trans (tRes_symm (h 𝔭 h𝔭)) (h' 𝔭 h𝔭)⟩

/-- **A translation-residue class is small**: with sources in `V` (non-outliers on `I`, each
with joint classes over `I` in the coordinates `c` of at most `B` points of `P`) and targets in
`P`, a class has at most `|P| · B` pairs, because fixing the target fixes the joint class of the
source. -/
theorem card_trcls_le {P V : Finset K} (hu₀ : ∀ 𝔭 ∈ I, 𝔭.valuation K (coordHom hK (c 𝔭) u₀) = 1)
    (hVP : V ⊆ P) (hV : ∀ z ∈ V, ∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 z) {B : ℝ} (hB : 0 ≤ B)
    (hcls : ∀ z ∈ V, (#(jcls hK a z₀ P I c z) : ℝ) ≤ B) (m : K × K) :
    (#(trcls hK a I c u₀ (V ×ˢ P) m) : ℝ) ≤ #P * B := by
  classical
  set T := trcls hK a I c u₀ (V ×ˢ P) m with hT
  have hmaps : (T : Set (K × K)).MapsTo Prod.snd P := fun m' hm' =>
    (mem_product.1 (mem_trcls.1 (mem_coe.1 hm')).1).2
  have hfib : ∀ w ∈ P, (#(T.filter fun m' => m'.2 = w) : ℝ) ≤ B := by
    intro w _
    by_cases hne : (T.filter fun m' => m'.2 = w).Nonempty
    · obtain ⟨m₁, hm₁⟩ := hne
      obtain ⟨hm₁T, hm₁w⟩ := mem_filter.1 hm₁
      obtain ⟨hm₁S, hm₁r⟩ := mem_trcls.1 hm₁T
      have hz₁ : m₁.1 ∈ V := (mem_product.1 hm₁S).1
      refine le_trans ?_ (hcls m₁.1 hz₁)
      refine Nat.cast_le.2 (card_le_card_of_injOn Prod.fst (fun m₂ hm₂ => ?_) ?_)
      · obtain ⟨hm₂T, hm₂w⟩ := mem_filter.1 (mem_coe.1 hm₂)
        obtain ⟨hm₂S, hm₂r⟩ := mem_trcls.1 hm₂T
        have hz₂ : m₂.1 ∈ V := (mem_product.1 hm₂S).1
        refine mem_coe.2 (mem_jcls.2 ⟨hVP hz₂, fun 𝔭 h𝔭 => ⟨hV _ hz₂ 𝔭 h𝔭, ?_⟩⟩)
        exact sameRes_of_tRes (hu₀ 𝔭 h𝔭) (hm₁w.trans hm₂w.symm)
          (tRes_trans (tRes_symm (hm₁r 𝔭 h𝔭)) (hm₂r 𝔭 h𝔭))
      · intro m₂ hm₂ m₃ hm₃ h
        have h2 := (mem_filter.1 (mem_coe.1 hm₂)).2
        have h3 := (mem_filter.1 (mem_coe.1 hm₃)).2
        exact Prod.ext h (h2.trans h3.symm)
    · rw [not_nonempty_iff_eq_empty.1 hne, card_empty, Nat.cast_zero]
      exact hB
  rw [card_eq_sum_card_fiberwise hmaps]
  push_cast
  calc ∑ w ∈ P, (#(T.filter fun m' => m'.2 = w) : ℝ) ≤ ∑ _w ∈ P, B := sum_le_sum hfib
    _ = #P * B := by rw [sum_const, nsmul_eq_mul]

end Translations

end Cosets

end ArithmeticRigidity.AssertionB
