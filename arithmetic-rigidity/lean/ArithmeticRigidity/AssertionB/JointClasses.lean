/-
Joint classes at a list of places, and the motions that act on them by units, as Section 17.4 of
Price's manuscript (Hexagon 2612.03581v1) uses them; with the two estimates on repeated matches
that the section takes from (15.3) and from the mass-ratio estimate of Section 5.2.

"Use the coordinates chosen for `C_i`, on `J`. Throughout `C_i` their `J`-label is constant and
contains no outlier symbols. ... If the `J`-label of `x′` on `P_J` has mass at most `S^{F₁}/q_J`,
use the in-order motion. The matches from `C_i` to these labels have one target label per motion.
For their counts `a_g` when repeated, (15.3) summed over target labels gives
`∑_g a_g² ≪ n³ L α_i^{3/2} (S^{F₁}/q_J)^{1/2}` ... For `y ↦ x′` the source-to-target mass ratio on
`P_J` is at most `S^{C∗−F₁}`. The sum of the squares of the corresponding total repeated counts
is `≪ n³ L S^{(C∗−F₁)/2}`, by Cauchy–Schwarz with `A_g` and the mass-ratio estimate in §5.2. ...
in the second case the `x′` labels of the indicated mass number at most `q_J`, with a partial
bijection." (Section 17.4)

* `jcls`, `jclasses`: the joint class of a point over a list `J` of places in chosen coordinates
  (non-outliers throughout `J`, with fixed residues), and the set of all of them; distinct
  classes are disjoint (`pairwiseDisjoint_jclasses`, `sum_card_le_of_subset_jclasses`).
* `UnitOn`: a multiplier that is a unit in both coordinates at every place of `J`
  (`unitOn_of_cmp`: so is the multiplier of a comparison of separated non-outliers with
  non-outlier targets). Such a motion keeps non-outliers (`not_outlier_motion`) and residues
  (`jrel_motion_iff`).
* `sum_offDiag_first_le`: (15.3) summed over target classes: the repeated matches `a_g` from one
  class `C` into classes of size at most `m` satisfy `∑ a_g(a_g − 1) ≤ c|C|√(|C| m)|Z|`.
* `card_smallToBig_le`, `sum_sq_repeated_le`: the mass-ratio estimate: the matches from classes
  of size at most `m_s` to classes of size more than `m_t`, counted pair of classes by pair of
  classes, are at most the repeated ones `B_h` plus the number of large classes, and
  `∑_h B_h² ≤ 2c|P|³√(m_s/m_t)`.
-/
import ArithmeticRigidity.AssertionB.ComparisonCounts

open Finset NumberField IsDedekindDomain

namespace ArithmeticRigidity.AssertionB

section JointClasses

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- The joint class of `x` in `Z` over a list `J` of places, in the coordinates `c`: the points
of `Z` that are non-outliers throughout `J` with the residue of `x` in coordinate `c 𝔭` at each
`𝔭 ∈ J`. -/
noncomputable def jcls (hK : ConjStable K) (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (Z : Finset K) (J : Finset (HeightOneSpectrum (𝓞 K)))
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) (x : K) : Finset K :=
  Z.filter fun y => ∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 y ∧ SameRes hK a 𝔭 (c 𝔭) x y

/-- The joint classes of `Z` over `J` in the coordinates `c`. -/
noncomputable def jclasses (hK : ConjStable K) (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (Z : Finset K) (J : Finset (HeightOneSpectrum (𝓞 K)))
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) : Finset (Finset K) :=
  (Z.filter fun x => ∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 x).image (jcls hK a z₀ Z J c)

/-- A multiplier that is a unit in both coordinates at every place of `J`. -/
def UnitOn (hK : ConjStable K) (J : Finset (HeightOneSpectrum (𝓞 K))) (u : K) : Prop :=
  ∀ 𝔭 ∈ J, ∀ j : Fin 2, 𝔭.valuation K (coordHom hK j u) = 1

variable {hK : ConjStable K} {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {Z : Finset K}
  {J : Finset (HeightOneSpectrum (𝓞 K))} {c : HeightOneSpectrum (𝓞 K) → Fin 2}

theorem mem_jcls {x y : K} :
    y ∈ jcls hK a z₀ Z J c x ↔
      y ∈ Z ∧ ∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 y ∧ SameRes hK a 𝔭 (c 𝔭) x y :=
  mem_filter

theorem jcls_subset (x : K) : jcls hK a z₀ Z J c x ⊆ Z := filter_subset _ _

theorem mem_jcls_self (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) {x : K} (hx : x ∈ Z)
    (hxJ : ∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 x) : x ∈ jcls hK a z₀ Z J c x :=
  mem_jcls.2 ⟨hx, fun 𝔭 h𝔭 => ⟨hxJ 𝔭 h𝔭, sameRes_refl ha 𝔭 _ x⟩⟩

theorem jcls_eq_of_mem {x y : K} (hy : y ∈ jcls hK a z₀ Z J c x) :
    jcls hK a z₀ Z J c y = jcls hK a z₀ Z J c x := by
  have hxy := (mem_jcls.1 hy).2
  ext w
  simp only [mem_jcls]
  constructor
  · rintro ⟨hw, h⟩
    exact ⟨hw, fun 𝔭 h𝔭 => ⟨(h 𝔭 h𝔭).1, sameRes_trans (hxy 𝔭 h𝔭).2 (h 𝔭 h𝔭).2⟩⟩
  · rintro ⟨hw, h⟩
    exact ⟨hw, fun 𝔭 h𝔭 =>
      ⟨(h 𝔭 h𝔭).1, sameRes_trans (sameRes_symm (hxy 𝔭 h𝔭).2) (h 𝔭 h𝔭).2⟩⟩

theorem jcls_mem_jclasses {x : K} (hx : x ∈ Z) (hxJ : ∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 x) :
    jcls hK a z₀ Z J c x ∈ jclasses hK a z₀ Z J c :=
  mem_image.2 ⟨x, mem_filter.2 ⟨hx, hxJ⟩, rfl⟩

/-- Distinct joint classes are disjoint. -/
theorem pairwiseDisjoint_jclasses :
    (↑(jclasses hK a z₀ Z J c) : Set (Finset K)).PairwiseDisjoint id := by
  intro T₁ h₁ T₂ h₂ hne
  simp only [jclasses, coe_image, Set.mem_image, mem_coe] at h₁ h₂
  obtain ⟨x₁, -, rfl⟩ := h₁
  obtain ⟨x₂, -, rfl⟩ := h₂
  refine Finset.disjoint_left.2 fun y hy₁ hy₂ => hne ?_
  exact (jcls_eq_of_mem hy₁).symm.trans (jcls_eq_of_mem hy₂)

/-- Joint classes have total size at most `|Z|`. -/
theorem sum_card_le_of_subset_jclasses {𝒮 : Finset (Finset K)}
    (h𝒮 : 𝒮 ⊆ jclasses hK a z₀ Z J c) : ∑ S ∈ 𝒮, #S ≤ #Z := by
  have hdisj : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ≠ T → Disjoint (id S) (id T) := fun S hS T hT hne =>
    pairwiseDisjoint_jclasses (h𝒮 hS) (h𝒮 hT) hne
  have h := card_biUnion hdisj
  simp only [id] at h
  rw [← h]
  refine card_le_card (biUnion_subset.2 fun S hS => ?_)
  obtain ⟨x, -, rfl⟩ := mem_image.1 (h𝒮 hS)
  exact jcls_subset x

omit [NumberField K] in
theorem coordHom_ne_zero {u : K} (hu : u ≠ 0) (j : Fin 2) : coordHom hK j u ≠ 0 :=
  (map_ne_zero _).2 hu

theorem nInt_of_not_outlier {𝔭 : HeightOneSpectrum (𝓞 K)} {w : K}
    (h : ¬ Outlier hK a z₀ 𝔭 w) (j : Fin 2) : NInt hK a z₀ 𝔭 j w := by
  simp only [Outlier, not_not] at h
  fin_cases j
  exacts [h.1, h.2]

/-- A unit motion keeps integrality in a coordinate. -/
theorem nInt_motion {𝔭 : HeightOneSpectrum (𝓞 K)} {j : Fin 2} {u t z₁ z₂ : K}
    (hu : 𝔭.valuation K (coordHom hK j u) = 1) (h₁ : NInt hK a z₀ 𝔭 j z₁)
    (h₂ : NInt hK a z₀ 𝔭 j z₂) (h₂' : NInt hK a z₀ 𝔭 j (u * z₂ + t)) :
    NInt hK a z₀ 𝔭 j (u * z₁ + t) := by
  have hd := val_sub_le_of_int h₂ h₁
  unfold NInt orderVector at h₂' ⊢
  have h : coordHom hK j (u * z₁ + t) - z₀ 𝔭 j =
      coordHom hK j u * (coordHom hK j z₁ - coordHom hK j z₂) +
        (coordHom hK j (u * z₂ + t) - z₀ 𝔭 j) := by
    simp only [map_add, map_mul]; ring
  rw [h]
  refine Valuation.map_add_le _ ?_ h₂'
  rw [Valuation.map_mul, hu, one_mul]
  exact hd

/-- A unit motion keeps non-outliers. -/
theorem not_outlier_motion {𝔭 : HeightOneSpectrum (𝓞 K)} {u t z₁ z₂ : K}
    (hu : ∀ j : Fin 2, 𝔭.valuation K (coordHom hK j u) = 1) (h₁ : ¬ Outlier hK a z₀ 𝔭 z₁)
    (h₂ : ¬ Outlier hK a z₀ 𝔭 z₂) (h₂' : ¬ Outlier hK a z₀ 𝔭 (u * z₂ + t)) :
    ¬ Outlier hK a z₀ 𝔭 (u * z₁ + t) := by
  simp only [Outlier, not_not]
  exact ⟨nInt_motion (hu 0) (nInt_of_not_outlier h₁ 0) (nInt_of_not_outlier h₂ 0)
      (nInt_of_not_outlier h₂' 0),
    nInt_motion (hu 1) (nInt_of_not_outlier h₁ 1) (nInt_of_not_outlier h₂ 1)
      (nInt_of_not_outlier h₂' 1)⟩

/-- A unit motion keeps residues. -/
theorem jrel_motion_iff {u t z₁ z₂ : K} (hu : UnitOn hK J u) :
    (∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) (u * z₁ + t) (u * z₂ + t)) ↔
      ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) z₁ z₂ :=
  forall₂_congr fun 𝔭 h𝔭 => sameRes_motion_iff (hu 𝔭 h𝔭 (c 𝔭))

/-- **The multiplier of a comparison is a unit**: source points separated non-outliers, target
points non-outliers, throughout `J`. -/
theorem unitOn_of_cmp (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) {u x y x' y' : K} (hu : ‖(u : ℂ)‖ = 1)
    (hmul : x' - y' = u * (x - y)) (hx : ∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 x)
    (hy : ∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 y) (hs : ∀ 𝔭 ∈ J, ∀ j, ¬ SameRes hK a 𝔭 j x y)
    (hx' : ∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 x') (hy' : ∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 y') :
    UnitOn hK J u := fun 𝔭 h𝔭 j =>
  val_coord_eq_one ha hu hmul (nInt_of_not_outlier (hx 𝔭 h𝔭)) (nInt_of_not_outlier (hy 𝔭 h𝔭))
    (hs 𝔭 h𝔭) (nInt_of_not_outlier (hx' 𝔭 h𝔭)) (nInt_of_not_outlier (hy' 𝔭 h𝔭)) j

omit [NumberField K] in
theorem ne_zero_of_norm_eq_one {u : K} (hu : ‖(u : ℂ)‖ = 1) : u ≠ 0 := by
  rintro rfl
  simp at hu

/-- **(15.3) summed over target classes.** Let `C ⊆ P` be one joint class over `J` (if one of its
points is a non-outlier throughout `J`, all are, with the same residues), and for a motion `g`
acting by units on `J` let `F g` be the non-outliers of `C` that `g` takes to non-outliers of
`Z ⊆ P` whose class in `Z` has at most `m` points. Then
`∑_g |F g|(|F g| − 1) ≤ c |C| √(|C| m) |Z|`, where `c` bounds the internal comparisons of every
subset of `P` by `c` times the cube of its size. -/
theorem sum_offDiag_first_le (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) {P C : Finset K} (hZP : Z ⊆ P)
    (hCP : C ⊆ P)
    (hC : ∀ z ∈ C, ∀ z' ∈ C, (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 z) →
      (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 z') ∧ ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) z z')
    {cE m : ℝ} (hcE : 0 ≤ cE)
    (hE : ∀ X ⊆ P, (#(cmpBetween X.offDiag X.offDiag) : ℝ) ≤ cE * #X ^ 3)
    (Gs : Finset (K × K)) (hGs : ∀ g ∈ Gs, ‖(g.1 : ℂ)‖ = 1 ∧ UnitOn hK J g.1) :
    ∑ g ∈ Gs, (#((C.filter fun z => (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 z) ∧ g.1 * z + g.2 ∈ Z ∧
        (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 (g.1 * z + g.2)) ∧
        (#(jcls hK a z₀ Z J c (g.1 * z + g.2)) : ℝ) ≤ m).offDiag) : ℝ) ≤
      cE * #C * √(#C * m) * #Z := by
  classical
  set 𝒯 := (jclasses hK a z₀ Z J c).filter fun T => (#T : ℝ) ≤ m with h𝒯
  have h1 := sum_offDiag_le_cmp C (𝒯.biUnion fun T => T.offDiag) Gs (fun g hg => (hGs g hg).1)
    (fun g => C.filter fun z => (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 z) ∧ g.1 * z + g.2 ∈ Z ∧
        (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 (g.1 * z + g.2)) ∧
        (#(jcls hK a z₀ Z J c (g.1 * z + g.2)) : ℝ) ≤ m) (fun g _ => filter_subset _ _) (by
    intro g hg z hz z' hz' hzz'
    obtain ⟨hzC, hzJ, hgz, hgzJ, hgzm⟩ := mem_filter.1 hz
    obtain ⟨hz'C, -, hgz', hgz'J, -⟩ := mem_filter.1 hz'
    have hrel := (hC z hzC z' hz'C hzJ).2
    have hrel' : ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) (g.1 * z + g.2) (g.1 * z' + g.2) :=
      (jrel_motion_iff (hGs g hg).2).2 hrel
    have hu0 := ne_zero_of_norm_eq_one (hGs g hg).1
    refine mem_biUnion.2 ⟨jcls hK a z₀ Z J c (g.1 * z + g.2),
      mem_filter.2 ⟨jcls_mem_jclasses hgz hgzJ, hgzm⟩, ?_⟩
    refine mem_offDiag.2 ⟨mem_jcls_self ha hgz hgzJ,
      mem_jcls.2 ⟨hgz', fun 𝔭 h𝔭 => ⟨hgz'J 𝔭 h𝔭, hrel' 𝔭 h𝔭⟩⟩, fun e => ?_⟩
    exact hzz' (mul_left_cancel₀ hu0 (add_right_cancel e)))
  have h2 := card_cmp_biUnion_le C.offDiag 𝒯 fun T => T.offDiag
  have h3 : ∀ T ∈ 𝒯, (#(cmpBetween C.offDiag T.offDiag) : ℝ) ≤ cE * #C * √(#C * m) * #T := by
    intro T hT
    obtain ⟨hT, hTm⟩ := mem_filter.1 hT
    obtain ⟨x, -, rfl⟩ := mem_image.1 hT
    have hTP : jcls hK a z₀ Z J c x ⊆ P := (jcls_subset x).trans hZP
    refine (card_cmp_le_of_energy hcE (hE C hCP) (hE _ hTP)).trans ?_
    have hs : √(#C * #(jcls hK a z₀ Z J c x)) ≤ √(#C * m) := by
      gcongr
    calc cE * (#C * #(jcls hK a z₀ Z J c x)) * √(#C * #(jcls hK a z₀ Z J c x))
        ≤ cE * (#C * #(jcls hK a z₀ Z J c x)) * √(#C * m) := by gcongr
      _ = _ := by ring
  have h4 : ∑ T ∈ 𝒯, (#T : ℝ) ≤ #Z := by
    exact_mod_cast sum_card_le_of_subset_jclasses (filter_subset _ _)
  calc _ ≤ (#(cmpBetween C.offDiag (𝒯.biUnion fun T => T.offDiag)) : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ T ∈ 𝒯, (#(cmpBetween C.offDiag T.offDiag) : ℝ) := by exact_mod_cast h2
    _ ≤ ∑ T ∈ 𝒯, cE * #C * √(#C * m) * #T := sum_le_sum h3
    _ = cE * #C * √(#C * m) * ∑ T ∈ 𝒯, (#T : ℝ) := by rw [mul_sum]
    _ ≤ _ := by gcongr

/-! ### The mass-ratio estimate -/

/-- The classes of `P` over `J` with at most `ms` points. -/
noncomputable def smallCls (hK : ConjStable K) (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (P : Finset K) (J : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → Fin 2)
    (ms : ℝ) : Finset (Finset K) :=
  (jclasses hK a z₀ P J c).filter fun S => (#S : ℝ) ≤ ms

/-- The classes of `P` over `J` with more than `mt` points. -/
noncomputable def bigCls (hK : ConjStable K) (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (P : Finset K) (J : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → Fin 2)
    (mt : ℝ) : Finset (Finset K) :=
  (jclasses hK a z₀ P J c).filter fun T => mt < (#T : ℝ)

/-- The matches of `z ↦ uz + t` from a class `p.1` to a class `p.2`. -/
noncomputable def pairMatches (u t : K) (p : Finset K × Finset K) : Finset K :=
  p.1.filter fun z => u * z + t ∈ p.2

/-- The matches of `z ↦ uz + t` from non-outliers throughout `J` in classes of at most `ms`
points to non-outliers in classes of more than `mt` points. -/
noncomputable def smallToBig (hK : ConjStable K) (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (P : Finset K) (J : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → Fin 2)
    (ms mt : ℝ) (u t : K) : Finset K :=
  P.filter fun z => (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 z) ∧ (#(jcls hK a z₀ P J c z) : ℝ) ≤ ms ∧
    u * z + t ∈ P ∧ (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 (u * z + t)) ∧
    mt < (#(jcls hK a z₀ P J c (u * z + t)) : ℝ)

/-- The repeated matches of `g` between small and large classes, pair of classes by pair of
classes. -/
noncomputable def repeated (hK : ConjStable K) (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (P : Finset K) (J : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → Fin 2)
    (ms mt : ℝ) (g : K × K) : ℝ :=
  ∑ p ∈ (smallCls hK a z₀ P J c ms ×ˢ bigCls hK a z₀ P J c mt).filter
    (fun p => 2 ≤ #(pairMatches g.1 g.2 p)), (#(pairMatches g.1 g.2 p) : ℝ)

/-- **A partial bijection**: under a unit motion, a class receives matches from at most one
class. -/
theorem eq_of_matches_into {P : Finset K} {u t : K} (hu : UnitOn hK J u) {S S' T : Finset K}
    (hS : S ∈ jclasses hK a z₀ P J c) (hS' : S' ∈ jclasses hK a z₀ P J c)
    (hT : T ∈ jclasses hK a z₀ P J c) {z z' : K} (hz : z ∈ S) (hz' : z' ∈ S')
    (hgz : u * z + t ∈ T) (hgz' : u * z' + t ∈ T) : S = S' := by
  obtain ⟨s, -, rfl⟩ := mem_image.1 hS
  obtain ⟨s', -, rfl⟩ := mem_image.1 hS'
  obtain ⟨w, -, rfl⟩ := mem_image.1 hT
  rw [← jcls_eq_of_mem hz, ← jcls_eq_of_mem hz']
  have h1 := (mem_jcls.1 hgz).2
  have h2 := (mem_jcls.1 hgz').2
  have hrel : ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) (u * z + t) (u * z' + t) := fun 𝔭 h𝔭 =>
    sameRes_trans (sameRes_symm (h1 𝔭 h𝔭).2) (h2 𝔭 h𝔭).2
  have hrel' := (jrel_motion_iff hu).1 hrel
  have hmem : z' ∈ jcls hK a z₀ P J c z :=
    mem_jcls.2 ⟨(mem_jcls.1 hz').1, fun 𝔭 h𝔭 => ⟨((mem_jcls.1 hz').2 𝔭 h𝔭).1, hrel' 𝔭 h𝔭⟩⟩
  exact (jcls_eq_of_mem hmem).symm

/-- For a unit motion, the pairs of classes with a match number at most the large classes. -/
theorem card_pairs_le {P : Finset K} {ms mt : ℝ} {u t : K} (hu : UnitOn hK J u) :
    #((smallCls hK a z₀ P J c ms ×ˢ bigCls hK a z₀ P J c mt).filter
      (fun p => 1 ≤ #(pairMatches u t p))) ≤ #(bigCls hK a z₀ P J c mt) := by
  refine card_le_card_of_injOn Prod.snd (fun p hp => (mem_product.1 (mem_filter.1 hp).1).2) ?_
  intro p hp p' hp' he
  obtain ⟨hp, h1⟩ := mem_filter.1 hp
  obtain ⟨hp', h1'⟩ := mem_filter.1 hp'
  obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < #(pairMatches u t p))
  obtain ⟨z', hz'⟩ := card_pos.1 (by omega : 0 < #(pairMatches u t p'))
  obtain ⟨hzS, hgz⟩ := mem_filter.1 hz
  obtain ⟨hzS', hgz'⟩ := mem_filter.1 hz'
  have hS := (mem_filter.1 (mem_product.1 hp).1).1
  have hS' := (mem_filter.1 (mem_product.1 hp').1).1
  have hT := (mem_filter.1 (mem_product.1 hp).2).1
  rw [← he] at hgz'
  exact Prod.ext (eq_of_matches_into hu hS hS' hT hzS hzS' hgz hgz') he

/-- **The matches from small to large classes** are at most the repeated ones plus the number of
large classes. -/
theorem card_smallToBig_le (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) {P : Finset K} {ms mt : ℝ} {u t : K}
    (hu : UnitOn hK J u) :
    (#(smallToBig hK a z₀ P J c ms mt u t) : ℝ) ≤
      repeated hK a z₀ P J c ms mt (u, t) + #(bigCls hK a z₀ P J c mt) := by
  classical
  set Pr := smallCls hK a z₀ P J c ms ×ˢ bigCls hK a z₀ P J c mt with hPr
  have h1 : smallToBig hK a z₀ P J c ms mt u t ⊆ Pr.biUnion (pairMatches u t) := by
    intro z hz
    obtain ⟨hzP, hzJ, hzs, hgz, hgzJ, hgzt⟩ := mem_filter.1 hz
    refine mem_biUnion.2 ⟨(jcls hK a z₀ P J c z, jcls hK a z₀ P J c (u * z + t)),
      mem_product.2 ⟨mem_filter.2 ⟨jcls_mem_jclasses hzP hzJ, hzs⟩,
        mem_filter.2 ⟨jcls_mem_jclasses hgz hgzJ, hgzt⟩⟩, ?_⟩
    exact mem_filter.2 ⟨mem_jcls_self ha hzP hzJ, mem_jcls_self ha hgz hgzJ⟩
  have h2 : #(smallToBig hK a z₀ P J c ms mt u t) ≤ ∑ p ∈ Pr, #(pairMatches u t p) :=
    (card_le_card h1).trans card_biUnion_le
  have h3 : ∑ p ∈ Pr.filter (fun p => ¬ 2 ≤ #(pairMatches u t p)), #(pairMatches u t p) ≤
      #(bigCls hK a z₀ P J c mt) := by
    refine le_trans ?_ (card_pairs_le (ms := ms) (t := t) hu)
    calc ∑ p ∈ Pr.filter (fun p => ¬ 2 ≤ #(pairMatches u t p)), #(pairMatches u t p)
        ≤ ∑ p ∈ Pr.filter (fun p => ¬ 2 ≤ #(pairMatches u t p)),
            (if 1 ≤ #(pairMatches u t p) then 1 else 0) := by
          refine sum_le_sum fun p hp => ?_
          have := (mem_filter.1 hp).2
          split_ifs <;> omega
      _ ≤ ∑ p ∈ Pr, (if 1 ≤ #(pairMatches u t p) then 1 else 0) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := by rw [card_filter]
  rw [← sum_filter_add_sum_filter_not Pr (fun p => 2 ≤ #(pairMatches u t p))] at h2
  have h4 : (#(smallToBig hK a z₀ P J c ms mt u t) : ℝ) ≤
      ((∑ p ∈ Pr.filter (fun p => 2 ≤ #(pairMatches u t p)), #(pairMatches u t p) : ℕ) : ℝ) +
        #(bigCls hK a z₀ P J c mt) := by
    exact_mod_cast h2.trans (Nat.add_le_add_left h3 _)
  refine h4.trans (le_of_eq ?_)
  rw [hPr]
  simp only [repeated, Nat.cast_sum]

/-- **The mass-ratio estimate** (Section 5.2): for motions acting by units on `J`, the repeated
matches from classes of at most `ms` points to classes of more than `mt` points satisfy
`∑_g B_g² ≤ 2c|P|³√(ms/mt)`. -/
theorem sum_sq_repeated_le {P : Finset K} {ms mt cE : ℝ} (hcE : 0 ≤ cE) (hmt : 0 < mt)
    (hE : ∀ X ⊆ P, (#(cmpBetween X.offDiag X.offDiag) : ℝ) ≤ cE * #X ^ 3)
    (Gs : Finset (K × K)) (hGs : ∀ g ∈ Gs, ‖(g.1 : ℂ)‖ = 1 ∧ UnitOn hK J g.1) :
    ∑ g ∈ Gs, repeated hK a z₀ P J c ms mt g ^ 2 ≤ 2 * cE * #P ^ 3 * √(ms / mt) := by
  classical
  set 𝒮 := smallCls hK a z₀ P J c ms with h𝒮
  set 𝒯 := bigCls hK a z₀ P J c mt with h𝒯
  set Pr := 𝒮 ×ˢ 𝒯 with hPr
  set b : K × K → Finset K × Finset K → ℝ := fun g p => (#(pairMatches g.1 g.2 p) : ℝ) with hb
  have hT0 : ∀ p ∈ Pr, 0 < (#p.2 : ℝ) := fun p hp =>
    hmt.trans (mem_filter.1 (mem_product.1 hp).2).2
  have hS : ∑ S ∈ 𝒮, (#S : ℝ) ≤ #P := by
    exact_mod_cast sum_card_le_of_subset_jclasses (filter_subset _ _)
  have hT : ∑ T ∈ 𝒯, (#T : ℝ) ≤ #P := by
    exact_mod_cast sum_card_le_of_subset_jclasses (filter_subset _ _)
  -- (a), (b): one motion
  have hone : ∀ g ∈ Gs, repeated hK a z₀ P J c ms mt g ^ 2 ≤
      #P * ∑ p ∈ Pr.filter (fun p => 2 ≤ #(pairMatches g.1 g.2 p)), b g p ^ 2 / #p.2 := by
    intro g hg
    set Pr₂ := Pr.filter (fun p => 2 ≤ #(pairMatches g.1 g.2 p)) with hPr₂
    have hsumT : ∑ p ∈ Pr₂, (#p.2 : ℝ) ≤ #P := by
      have hinj : Set.InjOn Prod.snd (Pr₂ : Set (Finset K × Finset K)) := by
        intro p hp p' hp' he
        have hp1 : p ∈ Pr.filter (fun p => 1 ≤ #(pairMatches g.1 g.2 p)) :=
          mem_filter.2 ⟨(mem_filter.1 hp).1, by have := (mem_filter.1 hp).2; omega⟩
        have hp1' : p' ∈ Pr.filter (fun p => 1 ≤ #(pairMatches g.1 g.2 p)) :=
          mem_filter.2 ⟨(mem_filter.1 hp').1, by have := (mem_filter.1 hp').2; omega⟩
        obtain ⟨hpP, h1p⟩ := mem_filter.1 hp1
        obtain ⟨hpP', h1p'⟩ := mem_filter.1 hp1'
        obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < #(pairMatches g.1 g.2 p))
        obtain ⟨z', hz'⟩ := card_pos.1 (by omega : 0 < #(pairMatches g.1 g.2 p'))
        obtain ⟨hzS, hgz⟩ := mem_filter.1 hz
        obtain ⟨hzS', hgz'⟩ := mem_filter.1 hz'
        rw [← he] at hgz'
        exact Prod.ext (eq_of_matches_into (hGs g hg).2 (mem_filter.1 (mem_product.1 hpP).1).1
          (mem_filter.1 (mem_product.1 hpP').1).1 (mem_filter.1 (mem_product.1 hpP).2).1
          hzS hzS' hgz hgz') he
      rw [← sum_image (f := fun T : Finset K => (#T : ℝ)) hinj]
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) hT
      intro T hT'
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hT'
      exact (mem_product.1 (mem_filter.1 hp).1).2
    have hrep : repeated hK a z₀ P J c ms mt g = ∑ p ∈ Pr₂, b g p := rfl
    rcases Pr₂.eq_empty_or_nonempty with h0 | hne
    · rw [hrep, h0, sum_empty, sum_empty]
      norm_num
    have hpos : 0 < ∑ p ∈ Pr₂, (#p.2 : ℝ) :=
      sum_pos (fun p hp => hT0 p (mem_filter.1 hp).1) hne
    have hsed := sq_sum_div_le_sum_sq_div Pr₂ (fun p => b g p)
      (g := fun p => (#p.2 : ℝ)) (fun p hp => hT0 p (mem_filter.1 hp).1)
    rw [hrep]
    have hnn : 0 ≤ ∑ p ∈ Pr₂, b g p ^ 2 / (#p.2 : ℝ) :=
      sum_nonneg fun p hp => div_nonneg (sq_nonneg _) (hT0 p (mem_filter.1 hp).1).le
    calc (∑ p ∈ Pr₂, b g p) ^ 2
        = (∑ p ∈ Pr₂, b g p) ^ 2 / (∑ p ∈ Pr₂, (#p.2 : ℝ)) * ∑ p ∈ Pr₂, (#p.2 : ℝ) := by
          field_simp
      _ ≤ (∑ p ∈ Pr₂, b g p ^ 2 / (#p.2 : ℝ)) * ∑ p ∈ Pr₂, (#p.2 : ℝ) := by gcongr
      _ ≤ (∑ p ∈ Pr₂, b g p ^ 2 / (#p.2 : ℝ)) * #P := by gcongr
      _ = _ := by ring
  -- (c): exchange the sums
  have hswap : ∑ g ∈ Gs, ∑ p ∈ Pr.filter (fun p => 2 ≤ #(pairMatches g.1 g.2 p)),
      b g p ^ 2 / #p.2 =
      ∑ p ∈ Pr, ∑ g ∈ Gs.filter (fun g => 2 ≤ #(pairMatches g.1 g.2 p)), b g p ^ 2 / #p.2 := by
    simp only [sum_filter]
    exact sum_comm
  -- (d), (e): one pair of classes
  have hpair : ∀ p ∈ Pr, ∑ g ∈ Gs.filter (fun g => 2 ≤ #(pairMatches g.1 g.2 p)),
      b g p ^ 2 / #p.2 ≤ 2 * cE * (√ms / √mt) * (#p.1 * #p.2) := by
    intro p hp
    have hS1 := mem_filter.1 (mem_product.1 hp).1
    have hT1 := mem_filter.1 (mem_product.1 hp).2
    have hSP : p.1 ⊆ P := by
      obtain ⟨x, -, hx⟩ := mem_image.1 hS1.1; rw [← hx]; exact jcls_subset x
    have hTP : p.2 ⊆ P := by
      obtain ⟨x, -, hx⟩ := mem_image.1 hT1.1; rw [← hx]; exact jcls_subset x
    have hTpos := hT0 p hp
    have hcmp := card_cmp_le_of_energy hcE (hE p.1 hSP) (hE p.2 hTP)
    have hmatch := sum_offDiag_matches_le p.1 p.2 Gs (fun g hg => (hGs g hg).1)
    have hsq : ∑ g ∈ Gs.filter (fun g => 2 ≤ #(pairMatches g.1 g.2 p)), b g p ^ 2 ≤
        2 * (#(cmpBetween p.1.offDiag p.2.offDiag) : ℝ) := by
      have : ∀ g ∈ Gs.filter (fun g => 2 ≤ #(pairMatches g.1 g.2 p)), b g p ^ 2 ≤
          2 * (#(pairMatches g.1 g.2 p).offDiag : ℝ) := by
        intro g hg
        have h2g : (2 : ℝ) ≤ #(pairMatches g.1 g.2 p) := by exact_mod_cast (mem_filter.1 hg).2
        simp only [hb]
        rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
        nlinarith
      refine (sum_le_sum this).trans ?_
      rw [← mul_sum]
      gcongr
      refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => by positivity)) ?_
      exact_mod_cast hmatch
    have hsS : √(#p.1 : ℝ) ≤ √ms := Real.sqrt_le_sqrt hS1.2
    have hsT : √(#p.2 : ℝ) ≤ #p.2 / √mt := by
      rw [le_div_iff₀ (Real.sqrt_pos.2 hmt)]
      calc √(#p.2 : ℝ) * √mt ≤ √(#p.2 : ℝ) * √(#p.2 : ℝ) := by
            gcongr; exact hT1.2.le
        _ = #p.2 := Real.mul_self_sqrt (by positivity)
    rw [← sum_div]
    rw [div_le_iff₀ hTpos]
    calc _ ≤ 2 * (#(cmpBetween p.1.offDiag p.2.offDiag) : ℝ) := hsq
      _ ≤ 2 * (cE * (#p.1 * #p.2) * √(#p.1 * #p.2)) := by gcongr
      _ = 2 * cE * (#p.1 * #p.2) * (√(#p.1 : ℝ) * √(#p.2 : ℝ)) := by
          rw [Real.sqrt_mul (by positivity)]; ring
      _ ≤ 2 * cE * (#p.1 * #p.2) * (√ms * (#p.2 / √mt)) := by
          gcongr
      _ = 2 * cE * (√ms / √mt) * (#p.1 * #p.2) * #p.2 := by ring
  -- (f): sum over the pairs
  have hprod : ∑ p ∈ Pr, ((#p.1 : ℝ) * #p.2) ≤ #P * #P := by
    rw [hPr, sum_product]
    dsimp only
    rw [← sum_mul_sum]
    exact mul_le_mul hS hT (sum_nonneg fun _ _ => by positivity) (by positivity)
  have hsq : √(ms / mt) = √ms / √mt := Real.sqrt_div' ms hmt.le
  calc ∑ g ∈ Gs, repeated hK a z₀ P J c ms mt g ^ 2
      ≤ ∑ g ∈ Gs, #P * ∑ p ∈ Pr.filter (fun p => 2 ≤ #(pairMatches g.1 g.2 p)),
          b g p ^ 2 / #p.2 := sum_le_sum hone
    _ = #P * ∑ p ∈ Pr, ∑ g ∈ Gs.filter (fun g => 2 ≤ #(pairMatches g.1 g.2 p)),
          b g p ^ 2 / #p.2 := by rw [← mul_sum, hswap]
    _ ≤ #P * ∑ p ∈ Pr, 2 * cE * (√ms / √mt) * (#p.1 * #p.2) := by
        gcongr with p hp
        exact hpair p hp
    _ = #P * (2 * cE * (√ms / √mt) * ∑ p ∈ Pr, ((#p.1 : ℝ) * #p.2)) := by
        congr 1; rw [mul_sum]
    _ ≤ #P * (2 * cE * (√ms / √mt) * (#P * #P)) := by gcongr
    _ = 2 * cE * #P ^ 3 * √(ms / mt) := by rw [hsq]; ring

end JointClasses

end ArithmeticRigidity.AssertionB
