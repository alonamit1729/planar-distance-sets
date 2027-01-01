/-
Section 17.1 of Price's manuscript (Hexagon 2612.03581v1), its second half: the sets `V_J` of
(17.2), from the good places and the joint test (12.1) of Proposition 12.1.

"Fix a list `J` of a bounded number of good primes. Let `P_J` be the points integral in both
coordinates throughout `J`. For a prescribed choice of one coordinate per prime, at most
`nS^{−1/2000}` points in `P_J` belong to joint classes on `P_J` of mass `> S^{C∗}/q_J`, with
`C∗ = C₀(1) + 10`, `q_J = ∏_{p∈J} p`. Indeed otherwise use them against `P_J` with different first
residues in both coordinates at each prime. There are `≫ n²S^{−1/2000}` pairs since at most
`2|J|αn` partners per point fail separation there. Color each residue in each coordinate
independently with two colors. ... Some rectangle thus has area `≥ S^{−1/1000}`. Its first side
uses at most `q_J S^{−C∗}` patterns in the chosen coordinates. Applying (12.1) to this single
rectangle gives a subset of half this first side of mass at most `S^{C₀(1)−C∗}`, impossible.
Define `V_J ⊆ P_J` by requiring this upper bound on class masses for all sublists `I ⊆ J` and all
choices of their coordinates, always using classes measured on `P_I`. Thus
`|P \ V_J| ≪_{|J|} n(S^{−η} + S^{−1/2000})` (17.2)." (Section 17.1)

Here `S = L = log(2n)`. Two statements are not proved here:
* `JointTest`: the joint test (12.1) of Proposition 12.1, in the form that Section 17.1 uses (the
  whole list, one chosen coordinate per place, and a joint class counted in the subset that the
  test provides), which Proposition 12.1 implies;
* `GoodPlaces`: the first half of the output of Section 17.1, the good places and their
  normalizations ("This proves the exception bound. For each good prime take in each coordinate
  a smallest ball of mass at least `α`. ... In particular the outliers at any good prime have
  mass `≤ 2α`").
`JointTest` is proved from Sanders's theorem in `JointTestProof.lean` (`jointTest_of_sanders`),
and `GoodPlaces` from `JointTest` in `GoodPlaces.lean` (`goodPlaces_of_jointTest`).

* `Pint` (`P_J`), `card_sdiff_Pint_le`; `card_separated_ge`: at least `n/2` separated partners per
  point of `P_J`; `exists_separated_rect_list`: the colouring of residues in this setting.
* `card_le_of_classes`: a set of points of heavy classes, whose classes within it are small.
* `card_heavyList_le`: at most `nL^{−1/2000}` points of `P_J` lie in joint classes of more than
  `nL^{C∗}/q_J` points.
* `card_sdiff_Vset_le`: (17.2).
* `goodStart_of_goodPlaces`: **`GoodStart`** from `JointTest` and `GoodPlaces`; with it
  `smallDifferenceSets_of_goodPlaces`: Proposition 18.1 from Proposition 16.1, `JointTest` and
  `GoodPlaces`.
-/
import ArithmeticRigidity.AssertionB.PrescribedLists
import ArithmeticRigidity.AssertionB.SeparatedPairs

open Finset NumberField IsDedekindDomain Filter
open scoped WithZero

namespace ArithmeticRigidity.AssertionB

/-- **The joint test (12.1) of Proposition 12.1**, at `S = L`, `H = L^{1/200}`, in the form that
Section 17.1 uses: "Joint test. Use setting 1 with a fixed list of distinct rational primes
`p_i ≤ S^B`, `B` fixed, one place at each, and both coordinates `z, z̄` there. In some rectangle of
area `≥ S^{−C−3}`, on a subset of at least half its first side, every joint class on any sublist
using one first residue per prime has size at most `nS^{C₀(C)}/q`, `q = ∏ p_i` ... The exponent
`C₀(C)` is independent of `B`, list length, residue degrees and ramification. Thresholds for
sufficiently large `S` can depend on the fixed list length and `B, C`." Setting 1 of Section 11.1:
at most `S^C` disjoint rectangles `A_ρ × B_ρ ⊆ P²` of total area at least `S^{−0.002}`, with an
affine change `v ↦ av + c` per rectangle and coordinate making both sides integral and all
cross-differences units, and `f log p ≤ √H`; the rectangle bound holds by Cauchy–Schwarz when
`D(P) ≤ Cn/√L`. Here only the whole list is used, with one chosen coordinate `c 𝔭` per place, and
a joint class is counted in the subset `A′`; Proposition 12.1 gives this. Proved from Sanders's
theorem in `JointTestProof.lean` (`jointTest_of_sanders`). -/
def JointTest : Prop :=
  ∀ Cd C : ℝ, 1 ≤ C → ∃ C₀ : ℝ, ∀ (B : ℝ) (m : ℕ), ∃ n₀ : ℕ,
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P →
    ∀ hK : ConjStable K, FewDistances Cd (P.image (algebraMap K ℂ)) →
    ∀ J : Finset (HeightOneSpectrum (𝓞 K)), #J ≤ m →
      Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) ↑J →
      (∀ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) ≤ Real.log (2 * #P) ^ B ∧
        Real.log (Ideal.absNorm 𝔭.asIdeal) ≤ Real.sqrt (Real.log (2 * #P) ^ (1 / 200 : ℝ))) →
    ∀ (R : Finset (Finset K × Finset K))
      (a z : Finset K × Finset K → HeightOneSpectrum (𝓞 K) → Fin 2 → K),
      (#R : ℝ) ≤ Real.log (2 * #P) ^ C →
      (∀ ρ ∈ R, ρ.1 ⊆ P ∧ ρ.2 ⊆ P) →
      (∀ ρ ∈ R, ∀ ρ' ∈ R, ρ ≠ ρ' → Disjoint (ρ.1 ×ˢ ρ.2) (ρ'.1 ×ˢ ρ'.2)) →
      Real.log (2 * #P) ^ (-(1 / 500 : ℝ)) * #P ^ 2 ≤ ∑ ρ ∈ R, (#ρ.1 * #ρ.2 : ℝ) →
      (∀ ρ ∈ R, ∀ 𝔭 ∈ J, ∀ c : Fin 2, a ρ 𝔭 c ≠ 0 ∧
        (∀ x ∈ ρ.1, NInt hK (a ρ) (z ρ) 𝔭 c x) ∧ (∀ y ∈ ρ.2, NInt hK (a ρ) (z ρ) 𝔭 c y) ∧
        ∀ x ∈ ρ.1, ∀ y ∈ ρ.2,
          𝔭.valuation K (coordHom hK c x - coordHom hK c y) = 𝔭.valuation K (a ρ 𝔭 c)) →
    ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2,
    ∃ ρ ∈ R, Real.log (2 * #P) ^ (-C - 3) * #P ^ 2 ≤ (#ρ.1 * #ρ.2 : ℝ) ∧
      ∃ A' ⊆ ρ.1, (#ρ.1 : ℝ) ≤ 2 * #A' ∧ ∀ x ∈ A',
        (#(A'.filter fun x' => ∀ 𝔭 ∈ J, SameRes hK (a ρ) 𝔭 (c 𝔭) x x') : ℝ) ≤
          #P * Real.log (2 * #P) ^ C₀ / ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)

/-- **The first half of the output of Section 17.1** at `S = L`, in the setting of `GoodStart`: at
most `L^{3η}` places of `Λ` are set aside, and at each of the others (`G`) the two coordinates are
normalized so that the outliers number at most `2nL^{−η}` and each first residue class of an
integral coordinate at most `nL^{−η}`. Proved from (12.1) in `GoodPlaces.lean`
(`goodPlaces_of_jointTest`). -/
def GoodPlaces : Prop :=
  ∀ C ϵ A : ℝ, 0 < ϵ → ϵ < 1 → 1 < A → ∃ η : ℝ, 0 < η ∧ η < ϵ / 4 ∧ ∃ n₀ : ℕ,
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P →
      ∀ hK : ConjStable K, FewDistances C (P.image (algebraMap K ℂ)) →
      ∀ Λ : Finset (HeightOneSpectrum (𝓞 K)),
        Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) ↑Λ →
        (∀ 𝔭 ∈ Λ, Real.log (2 * #P) ^ ϵ ≤ resChar 𝔭.asIdeal ∧
          (resChar 𝔭.asIdeal : ℝ) ≤ Real.log (2 * #P) ^ A ∧
          Real.log (Ideal.absNorm 𝔭.asIdeal) ≤ Real.sqrt (Real.log (2 * #P) ^ (1 / 200 : ℝ))) →
        ∃ G ⊆ Λ, (#Λ : ℝ) ≤ #G + Real.log (2 * #P) ^ (3 * η) ∧
          ∃ a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K, (∀ 𝔭 c, a 𝔭 c ≠ 0) ∧
          (∀ 𝔭 ∈ G, (#(P.filter fun x => Outlier hK a z₀ 𝔭 x) : ℝ) ≤
            2 * #P * Real.log (2 * #P) ^ (-η)) ∧
          (∀ 𝔭 ∈ G, ∀ j : Fin 2, ∀ x ∈ P, NInt hK a z₀ 𝔭 j x →
            (#(P.filter fun y => NInt hK a z₀ 𝔭 j y ∧ SameRes hK a 𝔭 j x y) : ℝ) ≤
              #P * Real.log (2 * #P) ^ (-η))

section ListClasses

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {P : Finset K}

/-- `P_J`: the points of `P` integral in both coordinates throughout `J`. -/
noncomputable def Pint (hK : ConjStable K) (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (P : Finset K) (J : Finset (HeightOneSpectrum (𝓞 K))) : Finset K :=
  P.filter fun y => ∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 y

theorem mem_Pint {J : Finset (HeightOneSpectrum (𝓞 K))} {y : K} :
    y ∈ Pint hK a z₀ P J ↔ y ∈ P ∧ ∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 y :=
  mem_filter

theorem Pint_subset (J : Finset (HeightOneSpectrum (𝓞 K))) : Pint hK a z₀ P J ⊆ P :=
  filter_subset _ _

/-- The points outside `P_J` are outliers at some place of `J`. -/
theorem card_sdiff_Pint_le (J : Finset (HeightOneSpectrum (𝓞 K))) :
    #(P \ Pint hK a z₀ P J) ≤ ∑ 𝔭 ∈ J, #(P.filter fun x => Outlier hK a z₀ 𝔭 x) := by
  classical
  refine (card_le_card ?_).trans card_biUnion_le
  intro y hy
  obtain ⟨hyP, hyn⟩ := mem_sdiff.1 hy
  by_contra hno
  refine hyn (mem_Pint.2 ⟨hyP, fun 𝔭 h𝔭 ho => hno ?_⟩)
  exact mem_biUnion.2 ⟨𝔭, h𝔭, mem_filter.2 ⟨hyP, ho⟩⟩

/-- The class of `x` in the coordinate `t.2` at `t.1`: the label of the colouring. -/
noncomputable def resLabel (hK : ConjStable K) (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (P : Finset K) (t : HeightOneSpectrum (𝓞 K) × Fin 2) (x : K) : Finset K :=
  P.filter fun y => SameRes hK a t.1 t.2 x y

theorem resLabel_eq_of_sameRes {t : HeightOneSpectrum (𝓞 K) × Fin 2} {x y : K}
    (h : SameRes hK a t.1 t.2 x y) : resLabel hK a P t x = resLabel hK a P t y := by
  ext w
  simp only [resLabel, mem_filter]
  exact ⟨fun ⟨hw, hxw⟩ => ⟨hw, sameRes_trans (sameRes_symm h) hxw⟩,
    fun ⟨hw, hyw⟩ => ⟨hw, sameRes_trans h hyw⟩⟩

theorem sameRes_of_resLabel_eq (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) {t : HeightOneSpectrum (𝓞 K) × Fin 2}
    {x y : K} (hy : y ∈ P) (h : resLabel hK a P t x = resLabel hK a P t y) :
    SameRes hK a t.1 t.2 x y := by
  have hyy : y ∈ resLabel hK a P t y := mem_filter.2 ⟨hy, sameRes_refl ha _ _ y⟩
  rw [← h] at hyy
  exact (mem_filter.1 hyy).2

/-- **Separated partners**: if at each place of `J` the outliers number at most `2αn` and each
first residue class of an integral coordinate at most `αn`, each point of `P_J` has at least
`n − 4|J|αn` partners in `P_J` with different first residues in both coordinates at every place of
`J` ("at most `2|J|αn` partners per point fail separation there"). -/
theorem card_separated_ge (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) {J : Finset (HeightOneSpectrum (𝓞 K))}
    {α : ℝ}
    (hout : ∀ 𝔭 ∈ J, (#(P.filter fun x => Outlier hK a z₀ 𝔭 x) : ℝ) ≤ 2 * #P * α)
    (hchild : ∀ 𝔭 ∈ J, ∀ j : Fin 2, ∀ x ∈ P, NInt hK a z₀ 𝔭 j x →
      (#(P.filter fun y => NInt hK a z₀ 𝔭 j y ∧ SameRes hK a 𝔭 j x y) : ℝ) ≤ #P * α)
    {x : K} (hx : x ∈ Pint hK a z₀ P J) :
    (#P : ℝ) - 4 * #J * (#P * α) ≤ #((Pint hK a z₀ P J).filter fun y =>
      ∀ t ∈ J ×ˢ (univ : Finset (Fin 2)), resLabel hK a P t x ≠ resLabel hK a P t y) := by
  classical
  set PJ := Pint hK a z₀ P J with hPJ
  set Sx := PJ.filter fun y =>
    ∀ t ∈ J ×ˢ (univ : Finset (Fin 2)), resLabel hK a P t x ≠ resLabel hK a P t y with hSx
  obtain ⟨hxP, hxJ⟩ := mem_Pint.1 hx
  -- the points of `P_J` that are not separated from `x`
  have hbad : PJ \ Sx ⊆ (J ×ˢ (univ : Finset (Fin 2))).biUnion fun t =>
      P.filter fun y => NInt hK a z₀ t.1 t.2 y ∧ SameRes hK a t.1 t.2 x y := by
    intro y hy
    obtain ⟨hyPJ, hyS⟩ := mem_sdiff.1 hy
    obtain ⟨hyP, hyJ⟩ := mem_Pint.1 hyPJ
    have : ¬ ∀ t ∈ J ×ˢ (univ : Finset (Fin 2)), resLabel hK a P t x ≠ resLabel hK a P t y :=
      fun h => hyS (mem_filter.2 ⟨hyPJ, h⟩)
    rw [not_forall] at this
    obtain ⟨t, ht⟩ := this
    rw [not_imp, not_not] at ht
    obtain ⟨htJ, he⟩ := ht
    refine mem_biUnion.2 ⟨t, htJ, mem_filter.2 ⟨hyP, ?_, sameRes_of_resLabel_eq ha hyP he⟩⟩
    exact nInt_of_not_outlier (hyJ t.1 (mem_product.1 htJ).1) t.2
  have hbadc : (#(PJ \ Sx) : ℝ) ≤ 2 * #J * (#P * α) := by
    have h1 := card_le_card hbad
    have h2 := card_biUnion_le (s := J ×ˢ (univ : Finset (Fin 2))) (t := fun t =>
      P.filter fun y => NInt hK a z₀ t.1 t.2 y ∧ SameRes hK a t.1 t.2 x y)
    have h3 : (#(PJ \ Sx) : ℝ) ≤ ∑ t ∈ J ×ˢ (univ : Finset (Fin 2)),
        (#(P.filter fun y => NInt hK a z₀ t.1 t.2 y ∧ SameRes hK a t.1 t.2 x y) : ℝ) := by
      exact_mod_cast h1.trans h2
    have h4 : ∑ t ∈ J ×ˢ (univ : Finset (Fin 2)),
        (#(P.filter fun y => NInt hK a z₀ t.1 t.2 y ∧ SameRes hK a t.1 t.2 x y) : ℝ) ≤
        ∑ _t ∈ J ×ˢ (univ : Finset (Fin 2)), (#P * α) := by
      refine sum_le_sum fun t ht => ?_
      exact hchild t.1 (mem_product.1 ht).1 t.2 x hxP
        (nInt_of_not_outlier (hxJ t.1 (mem_product.1 ht).1) t.2)
    rw [sum_const, card_product, card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    push_cast at h4
    linarith
  have hPJc : (#P : ℝ) - 2 * #J * (#P * α) ≤ #PJ := by
    have h1 := card_sdiff_Pint_le (hK := hK) (a := a) (z₀ := z₀) (P := P) J
    have h2 : (#(P \ PJ) : ℝ) ≤ ∑ 𝔭 ∈ J, (#(P.filter fun x => Outlier hK a z₀ 𝔭 x) : ℝ) := by
      exact_mod_cast h1
    have h3 : ∑ 𝔭 ∈ J, (#(P.filter fun x => Outlier hK a z₀ 𝔭 x) : ℝ) ≤
        ∑ _𝔭 ∈ J, 2 * #P * α := sum_le_sum hout
    rw [sum_const, nsmul_eq_mul] at h3
    have h4 : (#(P \ PJ) : ℝ) + #PJ = #P := by
      exact_mod_cast card_sdiff_add_card_eq_card (Pint_subset J)
    nlinarith
  have hsplit : (#(PJ \ Sx) : ℝ) + #Sx = #PJ := by
    exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ _)
  linarith

/-- **The colouring of residues** for the points `X ⊆ P_J`: a rectangle `A × B`, `A ⊆ X`,
`B ⊆ P_J`, of pairs with different first residues in both coordinates at every place of `J`, with
`16^{|J|}|A||B|` at least `|X|(n − 4|J|αn)`. -/
theorem exists_separated_rect_list (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) {J : Finset (HeightOneSpectrum (𝓞 K))}
    {α : ℝ}
    (hout : ∀ 𝔭 ∈ J, (#(P.filter fun x => Outlier hK a z₀ 𝔭 x) : ℝ) ≤ 2 * #P * α)
    (hchild : ∀ 𝔭 ∈ J, ∀ j : Fin 2, ∀ x ∈ P, NInt hK a z₀ 𝔭 j x →
      (#(P.filter fun y => NInt hK a z₀ 𝔭 j y ∧ SameRes hK a 𝔭 j x y) : ℝ) ≤ #P * α)
    {X : Finset K} (hX : X ⊆ Pint hK a z₀ P J) :
    ∃ A ⊆ X, ∃ B ⊆ Pint hK a z₀ P J,
      (∀ x ∈ A, ∀ y ∈ B, ∀ 𝔭 ∈ J, ∀ j : Fin 2, ¬ SameRes hK a 𝔭 j x y) ∧
      (#X : ℝ) * (#P - 4 * #J * (#P * α)) ≤ 16 ^ #J * (#A * #B) := by
  classical
  obtain ⟨A, hAX, B, hB, hsep, hcount⟩ := exists_separated_rect (J ×ˢ (univ : Finset (Fin 2)))
    (resLabel hK a P) X (Pint hK a z₀ P J)
  refine ⟨A, hAX, B, hB, ?_, ?_⟩
  · intro x hx y hy 𝔭 h𝔭 j hs
    have h := hsep x hx y hy (𝔭, j) (mem_product.2 ⟨h𝔭, mem_univ _⟩)
    exact h (resLabel_eq_of_sameRes (t := (𝔭, j)) hs)
  · have h4 : (4 : ℕ) ^ #(J ×ˢ (univ : Finset (Fin 2))) = 16 ^ #J := by
      rw [card_product, card_univ, Fintype.card_fin, mul_comm, pow_mul]
      norm_num
    rw [h4, card_sep_eq_sum] at hcount
    have hlow := sum_le_sum fun x (hx : x ∈ X) =>
      card_separated_ge (hK := hK) (a := a) (z₀ := z₀) (P := P) ha hout hchild (hX hx)
    rw [sum_const, nsmul_eq_mul] at hlow
    refine hlow.trans ?_
    exact_mod_cast hcount

/-- **Few classes**: if every point of `A′ ⊆ P_J` lies in a joint class (on `P_J`) of more than
`θ > 0` points, and the points of `A′` with the residues of any one of them number at most `M`,
then `|A′| ≤ (n/θ)M` ("Its first side uses at most `q_J S^{−C∗}` patterns"). -/
theorem card_le_of_classes (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) {J : Finset (HeightOneSpectrum (𝓞 K))}
    {c : HeightOneSpectrum (𝓞 K) → Fin 2} {θ M : ℝ} (hθ : 0 < θ) (hM : 0 ≤ M) {A' : Finset K}
    (hA' : A' ⊆ Pint hK a z₀ P J) (hheavy : ∀ x ∈ A', θ < #(jcls hK a z₀ P J c x))
    (hcls : ∀ x ∈ A', (#(A'.filter fun x' => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x x') : ℝ) ≤ M) :
    (#A' : ℝ) ≤ #P / θ * M := by
  classical
  set 𝒮 := A'.image (jcls hK a z₀ P J c) with h𝒮
  have h𝒮sub : 𝒮 ⊆ jclasses hK a z₀ P J c := by
    intro S hS
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hS
    obtain ⟨hxP, hxJ⟩ := mem_Pint.1 (hA' hx)
    exact jcls_mem_jclasses hxP hxJ
  have hsumS : (∑ S ∈ 𝒮, (#S : ℝ)) ≤ #P := by
    exact_mod_cast sum_card_le_of_subset_jclasses h𝒮sub
  have hnum : (#𝒮 : ℝ) * θ ≤ #P := by
    have h : ∑ _S ∈ 𝒮, θ ≤ ∑ S ∈ 𝒮, (#S : ℝ) := by
      refine sum_le_sum fun S hS => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hS
      exact (hheavy x hx).le
    rw [sum_const, nsmul_eq_mul] at h
    linarith
  have hfib : #A' = ∑ S ∈ 𝒮, #(A'.filter fun x => jcls hK a z₀ P J c x = S) :=
    card_eq_sum_card_fiberwise fun x hx => mem_image_of_mem _ hx
  have hfibM : ∀ S ∈ 𝒮, (#(A'.filter fun x => jcls hK a z₀ P J c x = S) : ℝ) ≤ M := by
    intro S hS
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hS
    refine le_trans ?_ (hcls x₀ hx₀)
    have hsub : (A'.filter fun x => jcls hK a z₀ P J c x = jcls hK a z₀ P J c x₀) ⊆
        A'.filter fun x' => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x₀ x' := by
      intro x hx
      obtain ⟨hxA, hxe⟩ := mem_filter.1 hx
      obtain ⟨hxP, hxJ⟩ := mem_Pint.1 (hA' hxA)
      have hxx : x ∈ jcls hK a z₀ P J c x := mem_jcls_self ha hxP hxJ
      rw [hxe] at hxx
      exact mem_filter.2 ⟨hxA, fun 𝔭 h𝔭 => ((mem_jcls.1 hxx).2 𝔭 h𝔭).2⟩
    exact_mod_cast card_le_card hsub
  have h1 : (#A' : ℝ) ≤ #𝒮 * M := by
    rw [hfib]
    push_cast
    have h := sum_le_sum hfibM
    rw [sum_const, nsmul_eq_mul] at h
    exact h
  have h2 : (#𝒮 : ℝ) ≤ #P / θ := by
    rw [le_div_iff₀ hθ]
    exact hnum
  calc (#A' : ℝ) ≤ #𝒮 * M := h1
    _ ≤ #P / θ * M := mul_le_mul_of_nonneg_right h2 hM

/-- **The heavy joint classes on `P_J`** ("at most `nS^{−1/2000}` points in `P_J` belong to joint
classes on `P_J` of mass `> S^{C∗}/q_J`"): if the joint test (12.1), applied to a rectangle of
separated points of `P_J` of at least `ν` pairs, gives a half `A′` of the first side whose joint
classes within `A′` have at most `M` points, then the points of `P_J` whose joint class over `J`
has more than `θ` points number at most `h₀`, as soon as `2 · 16^{|J|} ν ≤ h₀ n` and
`4 · 16^{|J|} (n/θ) M ≤ h₀`. -/
theorem card_heavyList_le (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) {J : Finset (HeightOneSpectrum (𝓞 K))}
    {c : HeightOneSpectrum (𝓞 K) → Fin 2} {α θ M ν h₀ : ℝ}
    (hout : ∀ 𝔭 ∈ J, (#(P.filter fun x => Outlier hK a z₀ 𝔭 x) : ℝ) ≤ 2 * #P * α)
    (hchild : ∀ 𝔭 ∈ J, ∀ j : Fin 2, ∀ x ∈ P, NInt hK a z₀ 𝔭 j x →
      (#(P.filter fun y => NInt hK a z₀ 𝔭 j y ∧ SameRes hK a 𝔭 j x y) : ℝ) ≤ #P * α)
    (hn : (0 : ℝ) < #P) (hα : 4 * #J * α ≤ 1 / 2) (hθ : 0 < θ) (hM : 0 ≤ M)
    (htest : ∀ A ⊆ Pint hK a z₀ P J, ∀ B ⊆ Pint hK a z₀ P J,
      (∀ x ∈ A, ∀ y ∈ B, ∀ 𝔭 ∈ J, ∀ j : Fin 2, ¬ SameRes hK a 𝔭 j x y) → ν ≤ #A * #B →
      ∃ A' ⊆ A, (#A : ℝ) ≤ 2 * #A' ∧ ∀ x ∈ A',
        (#(A'.filter fun x' => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x x') : ℝ) ≤ M)
    (hν : 2 * 16 ^ #J * ν ≤ h₀ * #P) (hfin : 4 * 16 ^ #J * (#P / θ * M) ≤ h₀) :
    (#((Pint hK a z₀ P J).filter fun x => θ < #(jcls hK a z₀ P J c x)) : ℝ) ≤ h₀ := by
  classical
  set H := (Pint hK a z₀ P J).filter fun x => θ < #(jcls hK a z₀ P J c x) with hH
  by_contra hlt
  rw [not_le] at hlt
  have hHsub : H ⊆ Pint hK a z₀ P J := filter_subset _ _
  obtain ⟨A, hAH, B, hB, hsep, hcount⟩ :=
    exists_separated_rect_list (hK := hK) (a := a) (z₀ := z₀) (P := P) ha hout hchild hHsub
  have h16 : (0 : ℝ) < 16 ^ #J := by positivity
  have hhalf : (#P : ℝ) / 2 ≤ #P - 4 * #J * (#P * α) := by nlinarith
  have hH0 : (0 : ℝ) ≤ #H := Nat.cast_nonneg _
  have hAB : (#H : ℝ) * (#P / 2) ≤ 16 ^ #J * (#A * #B) :=
    le_trans (mul_le_mul_of_nonneg_left hhalf hH0) hcount
  have hνAB : ν ≤ #A * #B := by
    have h1 : h₀ * #P < (#H : ℝ) * #P := mul_lt_mul_of_pos_right hlt hn
    nlinarith
  obtain ⟨A', hA'A, hhalfA, hcls⟩ := htest A (hAH.trans hHsub) B hB hsep hνAB
  have hA'H : A' ⊆ H := hA'A.trans hAH
  have hbound := card_le_of_classes (hK := hK) (a := a) (z₀ := z₀) (P := P) (J := J) (c := c) ha
    hθ hM (hA'H.trans hHsub) (fun x hx => (mem_filter.1 (hA'H hx)).2) hcls
  have hBP : (#B : ℝ) ≤ #P := by
    exact_mod_cast card_le_card (hB.trans (Pint_subset J))
  have hA0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
  have hAlow : (#H : ℝ) * (#P / 2) ≤ 16 ^ #J * (#A * #P) :=
    hAB.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBP hA0) h16.le)
  have hAlow' : (#H : ℝ) ≤ 2 * 16 ^ #J * #A := by
    have h := hAlow
    have : (#H : ℝ) * #P ≤ (2 * 16 ^ #J * #A) * #P := by nlinarith
    exact le_of_mul_le_mul_right this hn
  have hfinal : (#H : ℝ) ≤ 4 * 16 ^ #J * (#P / θ * M) := by nlinarith
  linarith

open scoped Classical in
/-- **(17.2)**: with at most `2αn` outliers at each place of `G`, and at most `h₀` points of
`P_I` in a joint class of more than `nL^{C∗}/q_I` points for every sublist `I ⊆ J ⊆ G` and every
choice `cOf T` of one coordinate per place, `|P \ V_J| ≤ 2|J|αn + 4^{|J|} h₀`. -/
theorem card_sdiff_Vset_le {J : Finset (HeightOneSpectrum (𝓞 K))} {Cs α h₀ : ℝ} (hh₀ : 0 ≤ h₀)
    (hout : ∀ 𝔭 ∈ J, (#(P.filter fun x => Outlier hK a z₀ 𝔭 x) : ℝ) ≤ 2 * #P * α)
    (hheavy : ∀ I ⊆ J, ∀ T ⊆ I, (#((Pint hK a z₀ P I).filter fun x =>
      #P * Real.log (2 * #P) ^ Cs / ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ) <
        #(jcls hK a z₀ P I (cOf T) x)) : ℝ) ≤ h₀) :
    (#(P \ Vset hK a z₀ P Cs J) : ℝ) ≤ 2 * #J * (#P * α) + 4 ^ #J * h₀ := by
  obtain ⟨Hv, hHv⟩ : ∃ Hv : Finset (HeightOneSpectrum (𝓞 K)) →
      Finset (HeightOneSpectrum (𝓞 K)) → Finset K, ∀ I T, Hv I T =
        (Pint hK a z₀ P I).filter fun x =>
          #P * Real.log (2 * #P) ^ Cs / ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ) <
            #(jcls hK a z₀ P I (cOf T) x) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Finset K, U = J.powerset.biUnion fun I => I.powerset.biUnion
      fun T => Hv I T := ⟨_, rfl⟩
  have hcover : P \ Vset hK a z₀ P Cs J ⊆ (P \ Pint hK a z₀ P J) ∪ U := by
    intro y hy
    obtain ⟨hyP, hyV⟩ := mem_sdiff.1 hy
    by_cases hyJ : y ∈ Pint hK a z₀ P J
    · refine mem_union_right _ ?_
      have hyJ' := (mem_Pint.1 hyJ).2
      have : ¬ ∀ I ⊆ J, ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2,
          (#(jcls hK a z₀ P I c y) : ℝ) ≤
            #P * Real.log (2 * #P) ^ Cs / ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ) := fun h =>
        hyV (mem_Vset.2 ⟨hyP, hyJ', h⟩)
      simp only [not_forall, not_le] at this
      obtain ⟨I, hIJ, c, hc⟩ := this
      rw [hU]
      refine mem_biUnion.2 ⟨I, mem_powerset.2 hIJ, mem_biUnion.2 ⟨I.filter fun q => c q = 1,
        mem_powerset.2 (filter_subset _ _), ?_⟩⟩
      have hjeq : jcls hK a z₀ P I (cOf (I.filter fun q => c q = 1)) y = jcls hK a z₀ P I c y := by
        unfold jcls
        refine filter_congr fun w _ => ?_
        refine forall₂_congr fun 𝔭 h𝔭 => ?_
        rw [cOf_filter h𝔭]
      rw [hHv]
      refine mem_filter.2 ⟨mem_Pint.2 ⟨hyP, fun 𝔭 h𝔭 => hyJ' 𝔭 (hIJ h𝔭)⟩, ?_⟩
      rw [hjeq]
      exact hc
    · exact mem_union_left _ (mem_sdiff.2 ⟨hyP, hyJ⟩)
  have h3 : (#(P \ Pint hK a z₀ P J) : ℝ) ≤ 2 * #J * (#P * α) := by
    have e1 := card_sdiff_Pint_le (hK := hK) (a := a) (z₀ := z₀) (P := P) J
    have e2 : (#(P \ Pint hK a z₀ P J) : ℝ) ≤
        ∑ 𝔭 ∈ J, (#(P.filter fun x => Outlier hK a z₀ 𝔭 x) : ℝ) := by exact_mod_cast e1
    have e3 : ∑ 𝔭 ∈ J, (#(P.filter fun x => Outlier hK a z₀ 𝔭 x) : ℝ) ≤
        ∑ _𝔭 ∈ J, 2 * #P * α := sum_le_sum hout
    rw [sum_const, nsmul_eq_mul] at e3
    linarith
  have h4 : (#U : ℝ) ≤ 4 ^ #J * h₀ := by
    have e2 : ∀ I ∈ J.powerset, (#(I.powerset.biUnion fun T => Hv I T) : ℝ) ≤ 2 ^ #J * h₀ := by
      intro I hI
      have hIJ := mem_powerset.1 hI
      have f1 := card_biUnion_le (s := I.powerset) (t := fun T => Hv I T)
      have f2 : ∑ T ∈ I.powerset, (#(Hv I T) : ℝ) ≤ ∑ _T ∈ I.powerset, h₀ := by
        refine sum_le_sum fun T hT => ?_
        rw [hHv]
        exact hheavy I hIJ T (mem_powerset.1 hT)
      rw [sum_const, card_powerset, nsmul_eq_mul] at f2
      have f3 : ((2 : ℝ) ^ #I) ≤ 2 ^ #J := pow_le_pow_right₀ (by norm_num) (card_le_card hIJ)
      have f4 : (#(I.powerset.biUnion fun T => Hv I T) : ℝ) ≤
          ∑ T ∈ I.powerset, (#(Hv I T) : ℝ) := by
        exact_mod_cast f1
      push_cast at f2
      nlinarith
    have e1 := card_biUnion_le (s := J.powerset) (t := fun I => I.powerset.biUnion fun T => Hv I T)
    rw [← hU] at e1
    have e3 : (#U : ℝ) ≤ ∑ I ∈ J.powerset, (#(I.powerset.biUnion fun T => Hv I T) : ℝ) := by
      exact_mod_cast e1
    have e4 := sum_le_sum e2
    rw [sum_const, card_powerset, nsmul_eq_mul] at e4
    push_cast at e4
    have e5 : (2 : ℝ) ^ #J * (2 ^ #J * h₀) = 4 ^ #J * h₀ := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    linarith
  have h5 : (#(P \ Vset hK a z₀ P Cs J) : ℝ) ≤ #(P \ Pint hK a z₀ P J) + #U := by
    exact_mod_cast (card_le_card hcover).trans (card_union_le _ _)
  linarith

end ListClasses

section Numerics

/-- `2 · 16^k L^{−1/500} n² ≤ nL^{−1/2000} n` from `2 · 16^b L^{−1/500} ≤ L^{−1/2000}`, `k ≤ b`. -/
theorem heavy_nu_le {L n : ℝ} {k b : ℕ} (hk : k ≤ b) (hL : 0 < L)
    (h2 : 2 * 16 ^ b * L ^ (-(1 / 500 : ℝ)) ≤ L ^ (-(1 / 2000 : ℝ))) :
    2 * 16 ^ k * (L ^ (-(1 / 500 : ℝ)) * n ^ 2) ≤ n * L ^ (-(1 / 2000 : ℝ)) * n := by
  have h16 : (16 : ℝ) ^ k ≤ 16 ^ b := pow_le_pow_right₀ (by norm_num) hk
  have hp : 0 ≤ L ^ (-(1 / 500 : ℝ)) := (Real.rpow_pos_of_pos hL _).le
  have h3 : 2 * 16 ^ k * L ^ (-(1 / 500 : ℝ)) ≤ 2 * 16 ^ b * L ^ (-(1 / 500 : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hp
  calc 2 * 16 ^ k * (L ^ (-(1 / 500 : ℝ)) * n ^ 2)
      = (2 * 16 ^ k * L ^ (-(1 / 500 : ℝ))) * n ^ 2 := by ring
    _ ≤ L ^ (-(1 / 2000 : ℝ)) * n ^ 2 := mul_le_mul_of_nonneg_right (h3.trans h2) (sq_nonneg n)
    _ = n * L ^ (-(1 / 2000 : ℝ)) * n := by ring

/-- `4 · 16^k (n/θ) M ≤ nL^{−1/2000}` for `θ = nL^{C₀+10}/q` and `M = nL^{C₀}/q`, from
`4 · 16^b L^{−10} ≤ L^{−1/2000}`, `k ≤ b`. -/
theorem heavy_fin_le {L n q C₀ : ℝ} {k b : ℕ} (hk : k ≤ b) (hL : 0 < L) (hn : 0 < n) (hq : 0 < q)
    (h4 : 4 * 16 ^ b * L ^ (-10 : ℝ) ≤ L ^ (-(1 / 2000 : ℝ))) :
    4 * 16 ^ k * (n / (n * L ^ (C₀ + 10) / q) * (n * L ^ C₀ / q)) ≤
      n * L ^ (-(1 / 2000 : ℝ)) := by
  have h16 : (16 : ℝ) ^ k ≤ 16 ^ b := pow_le_pow_right₀ (by norm_num) hk
  have hLC : L ^ C₀ ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  have hL10 : L ^ (10 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  have hn' : n ≠ 0 := hn.ne'
  have hq' : q ≠ 0 := hq.ne'
  have e : n / (n * L ^ (C₀ + 10) / q) * (n * L ^ C₀ / q) = n * L ^ (-10 : ℝ) := by
    rw [Real.rpow_add hL, Real.rpow_neg hL.le]
    field_simp
  have hp : 0 ≤ L ^ (-10 : ℝ) := (Real.rpow_pos_of_pos hL _).le
  rw [e]
  have h3 : 4 * 16 ^ k * L ^ (-10 : ℝ) ≤ 4 * 16 ^ b * L ^ (-10 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hp
  calc 4 * 16 ^ k * (n * L ^ (-10 : ℝ)) = (4 * 16 ^ k * L ^ (-10 : ℝ)) * n := by ring
    _ ≤ L ^ (-(1 / 2000 : ℝ)) * n := mul_le_mul_of_nonneg_right (h3.trans h4) hn.le
    _ = n * L ^ (-(1 / 2000 : ℝ)) := by ring

/-- `4kL^{−η} ≤ 1/2` from `8bL^{−η} < 1`, `k ≤ b`. -/
theorem four_card_le_half {L η : ℝ} {k b : ℕ} (hk : k ≤ b) (hL : 0 < L)
    (h8 : 8 * (b : ℝ) * L ^ (-η) < 1) : 4 * (k : ℝ) * L ^ (-η) ≤ 1 / 2 := by
  have hp : 0 ≤ L ^ (-η) := (Real.rpow_pos_of_pos hL _).le
  have hkb : (k : ℝ) ≤ b := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_right hkb hp]

/-- The count of (17.2): `2kαn + 4^k βn ≤ (2b + 4^b) n (α + β)` for `k ≤ b`. -/
theorem final_le {n α β : ℝ} {k b : ℕ} (hk : k ≤ b) (hn : 0 ≤ n) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    2 * (k : ℝ) * (n * α) + 4 ^ k * (n * β) ≤ (2 * (b : ℝ) + 4 ^ b) * n * (α + β) := by
  have hkb : (k : ℝ) ≤ b := by exact_mod_cast hk
  have h4 : (4 : ℝ) ^ k ≤ 4 ^ b := pow_le_pow_right₀ (by norm_num) hk
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hnα : 0 ≤ n * α := mul_nonneg hn hα
  have hnβ : 0 ≤ n * β := mul_nonneg hn hβ
  nlinarith [mul_le_mul_of_nonneg_right hkb hnα, mul_le_mul_of_nonneg_right h4 hnβ,
    mul_nonneg (by positivity : (0 : ℝ) ≤ 4 ^ b) hnα, mul_nonneg hb hnβ]

end Numerics

open scoped Classical in
/-- **`GoodStart`, the output of Section 17.1, from the joint test (12.1) and the good places.**
For a list `J` of at most `b` good places, (17.2) holds with `C∗ = C₀(1) + 10` and
`c_V = 2b + 4^b`: the points outside `P_J` are outliers at some place of `J` (at most
`2|J|nL^{−η}`), and for each sublist `I ⊆ J` and each choice of one coordinate per place the
points of `P_I` in joint classes of more than `nL^{C∗}/q_I` points number at most `nL^{−1/2000}`:
otherwise the colouring gives a rectangle of separated points of area `≥ L^{−1/500} n²` whose
first side is made of such points, and (12.1) with `C = 1` on this single rectangle (normalized by
the good places' normalization) gives a half of the first side in at most `q_I L^{−C∗}` classes of
at most `nL^{C₀(1)}/q_I` points each, at most `nL^{−10}` points. -/
theorem goodStart_of_goodPlaces (hJT : JointTest) (hGP : GoodPlaces) : GoodStart := by
  intro C ϵ A hϵ hϵ1 hA
  obtain ⟨η, hη, hηϵ, n₁, hn₁⟩ := hGP C ϵ A hϵ hϵ1 hA
  obtain ⟨C₀, hC₀⟩ := hJT C 1 le_rfl
  refine ⟨η, C₀ + 10, hη, hηϵ, fun b => ?_⟩
  obtain ⟨n₂, hn₂⟩ := hC₀ A b
  have hev := (((eventually_two_terms (c := 1) (c₁ := 8 * (b : ℝ)) (c₂ := 0) (e := 0) (e₁ := η)
      (e₂ := 1) one_pos hη one_pos).and
    (eventually_two_terms (c := 1) (c₁ := 2 * 16 ^ b) (c₂ := 0) (e := 1 / 2000) (e₁ := 1 / 500)
      (e₂ := 1 / 500) one_pos (by norm_num) (by norm_num))).and
    (eventually_two_terms (c := 1) (c₁ := 4 * 16 ^ b) (c₂ := 0) (e := 1 / 2000) (e₁ := 10)
      (e₂ := 10) one_pos (by norm_num) (by norm_num))).and (Filter.eventually_ge_atTop (1 : ℝ))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hev
  refine ⟨2 * (b : ℝ) + 4 ^ b, max (max n₁ n₂) (max 1 ⌈Real.exp X⌉₊), ?_⟩
  intro K _ P hnP hK hFD Λ hinj hΛ
  have hn₁P : n₁ ≤ #P := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnP
  have hn₂P : n₂ ≤ #P := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnP
  have hn1 : (1 : ℝ) ≤ #P := by
    have : 1 ≤ #P := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnP
    exact_mod_cast this
  have hn0 : (0 : ℝ) < #P := by linarith
  have hnX : Real.exp X ≤ #P := by
    have h1 : ⌈Real.exp X⌉₊ ≤ #P := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnP
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hXL : X ≤ Real.log (2 * #P) := by
    have h1 : X ≤ Real.log #P := by
      rw [← Real.log_exp X]
      exact Real.log_le_log (Real.exp_pos X) hnX
    have h2 := Real.log_le_log hn0 (by linarith : (#P : ℝ) ≤ 2 * #P)
    linarith
  obtain ⟨⟨⟨h8, h2⟩, h4⟩, hL1⟩ := hX _ hXL
  simp only [zero_mul, add_zero, one_mul, neg_zero, Real.rpow_zero] at h8 h2 h4
  obtain ⟨G, hGΛ, hΛG, a, z₀, ha, hOut, hChild⟩ := hn₁ K P hn₁P hK hFD Λ hinj hΛ
  refine ⟨G, hGΛ, hΛG, a, z₀, ha, hOut, hChild, fun J hJG hJb => ?_⟩
  have hL0 : 0 < Real.log (2 * (#P : ℝ)) := by linarith
  have hout : ∀ 𝔭 ∈ J, (#(P.filter fun x => Outlier hK a z₀ 𝔭 x) : ℝ) ≤
      2 * #P * Real.log (2 * #P) ^ (-η) := fun 𝔭 h𝔭 => hOut 𝔭 (hJG h𝔭)
  have hchild : ∀ 𝔭 ∈ J, ∀ j : Fin 2, ∀ x ∈ P, NInt hK a z₀ 𝔭 j x →
      (#(P.filter fun y => NInt hK a z₀ 𝔭 j y ∧ SameRes hK a 𝔭 j x y) : ℝ) ≤
        #P * Real.log (2 * #P) ^ (-η) := fun 𝔭 h𝔭 => hChild 𝔭 (hJG h𝔭)
  have hh₀ : 0 ≤ (#P : ℝ) * Real.log (2 * #P) ^ (-(1 / 2000 : ℝ)) :=
    mul_nonneg hn0.le (Real.rpow_pos_of_pos hL0 _).le
  refine le_trans (card_sdiff_Vset_le (Cs := C₀ + 10) hh₀ hout ?_) ?_
  · intro I hIJ T _
    have hIG : I ⊆ G := hIJ.trans hJG
    have hIb : #I ≤ b := (card_le_card hIJ).trans hJb
    have hq : 0 < ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ) := prod_pos fun 𝔭 h𝔭 =>
      lt_of_lt_of_le (Real.rpow_pos_of_pos hL0 ϵ) (hΛ 𝔭 (hGΛ (hIG h𝔭))).1
    refine card_heavyList_le (α := Real.log (2 * #P) ^ (-η))
      (M := #P * Real.log (2 * #P) ^ C₀ / ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ))
      (ν := Real.log (2 * #P) ^ (-(1 / 500 : ℝ)) * #P ^ 2) ha
      (fun 𝔭 h𝔭 => hout 𝔭 (hIJ h𝔭)) (fun 𝔭 h𝔭 => hchild 𝔭 (hIJ h𝔭)) hn0
      (four_card_le_half hIb hL0 h8)
      (div_pos (mul_pos hn0 (Real.rpow_pos_of_pos hL0 _)) hq)
      (div_nonneg (mul_nonneg hn0.le (Real.rpow_pos_of_pos hL0 _).le) hq.le) ?_
      (heavy_nu_le hIb hL0 h2.le) (heavy_fin_le hIb hL0 hn0 hq h4.le)
    intro X₁ hX₁ Y₁ hY₁ hsep hν
    have hIinj : Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) ↑I :=
      hinj.mono (coe_subset.2 (hIG.trans hGΛ))
    have hIcond : ∀ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ) ≤ Real.log (2 * #P) ^ A ∧
        Real.log (Ideal.absNorm 𝔭.asIdeal) ≤ Real.sqrt (Real.log (2 * #P) ^ (1 / 200 : ℝ)) :=
      fun 𝔭 h𝔭 => ⟨(hΛ 𝔭 (hGΛ (hIG h𝔭))).2.1, (hΛ 𝔭 (hGΛ (hIG h𝔭))).2.2⟩
    have hR1 : (#({(X₁, Y₁)} : Finset (Finset K × Finset K)) : ℝ) ≤
        Real.log (2 * #P) ^ (1 : ℝ) := by
      rw [card_singleton, Nat.cast_one, Real.rpow_one]
      exact hL1
    obtain ⟨ρ, hρ, -, A', hA'ρ, hhalf, hcls⟩ := hn₂ K P hn₂P hK hFD I hIb hIinj hIcond
      {(X₁, Y₁)} (fun _ => a) (fun _ => z₀) hR1
      (fun ρ hρ => by
        rw [mem_singleton] at hρ
        subst hρ
        exact ⟨hX₁.trans (Pint_subset I), hY₁.trans (Pint_subset I)⟩)
      (fun ρ hρ ρ' hρ' hne => by
        rw [mem_singleton] at hρ hρ'
        exact absurd (hρ.trans hρ'.symm) hne)
      (by rw [sum_singleton]; exact hν)
      (fun ρ hρ 𝔭 h𝔭 c => by
        rw [mem_singleton] at hρ
        subst hρ
        have hxI : ∀ x ∈ X₁, NInt hK a z₀ 𝔭 c x := fun x hx =>
          nInt_of_not_outlier ((mem_Pint.1 (hX₁ hx)).2 𝔭 h𝔭) c
        have hyI : ∀ y ∈ Y₁, NInt hK a z₀ 𝔭 c y := fun y hy =>
          nInt_of_not_outlier ((mem_Pint.1 (hY₁ hy)).2 𝔭 h𝔭) c
        refine ⟨ha 𝔭 c, hxI, hyI, fun x hx y hy => ?_⟩
        rw [Valuation.map_sub_swap]
        exact val_sub_eq_of_separated (hxI x hx) (hyI y hy) (hsep x hx y hy 𝔭 h𝔭 c))
      (cOf T)
    rw [mem_singleton] at hρ
    subst hρ
    exact ⟨A', hA'ρ, hhalf, hcls⟩
  · exact final_le hJb hn0.le (Real.rpow_pos_of_pos hL0 _).le (Real.rpow_pos_of_pos hL0 _).le

/-- **Proposition 17.1 at `S = L` from the joint test (12.1) and the good places.** -/
theorem residueClasses_of_goodPlaces (hJT : JointTest) (hGP : GoodPlaces) : ResidueClasses :=
  residueClasses_of_goodStart (goodStart_of_goodPlaces hJT hGP)

/-- **Proposition 18.1 from Proposition 16.1, the joint test (12.1) and the good places.** -/
theorem smallDifferenceSets_of_goodPlaces (h16 : LargeCharacteristics) (hJT : JointTest)
    (hGP : GoodPlaces) : SmallDifferenceSets :=
  smallDifferenceSets_of_goodStart h16 (goodStart_of_goodPlaces hJT hGP)

end ArithmeticRigidity.AssertionB
