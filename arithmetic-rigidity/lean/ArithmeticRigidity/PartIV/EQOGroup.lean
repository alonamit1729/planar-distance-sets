/-
# Part IV, `nc:eq:group`: from elements of `𝔫₀` to ideals of the class `𝒞`, modulo units

Paper: `hexagon/part4.tex`, `nc:eq:group` (before Lemma `nc:lem:G0`). See the header of
`EQOChain.lean`.

Proved here (axioms `propext`, `Classical.choice`, `Quot.sound`), for `𝔞 ≠ 0`:

* `mIdeal_unique`: the ideal `𝔪_ν` with `𝔪_ν 𝔫₀ = (ν)` is unique;
* `spanSingleton_eq_iff_unit`: `(ν) = (ν')` if and only if `ν' = u ν` for a unit `u ∈ U = 𝒪_F^×`;
* `mem_n0_of_mIdeal`: a generator of `𝔪 𝔫₀` (`𝔪` integral) lies in `𝔫₀`;
* `fibre_eq_orbit`: the generators of `𝔪 𝔫₀` are the orbit `U ν₁` of one of them, and `u ↦ u ν₁`
  is injective;
* `sum_elements_eq_sum_ideals`: **the algebraic form of `nc:eq:group`**: for a finite set `A` of
  elements `ν` with an ideal `𝔪_ν`, every function `Ξ` on ideals and every weight `w`,
  `∑_{ν ∈ A} Ξ(𝔪_ν) w(ν) = ∑_{𝔪} Ξ(𝔪) ∑_{ν ∈ A, (ν) = 𝔪 𝔫₀} w(ν)`, the inner sum being over
  `A ∩ U ν_𝔪` (`filter_eq_orbit`);
* `card_withIdeal`: `#{ν ∈ A : 𝔪_ν ∈ 𝒜} = ∑_{𝔪 ∈ 𝒜} #{ν ∈ A : (ν) = 𝔪 𝔫₀}`;
* `sum_monoidHom_eq`: orthogonality of the characters of a finite abelian group (the class
  characters of Lemma `nc:lem:weak`).

The analytic half of `nc:eq:group` (the generators of `𝔪 𝔫₀` in `λ𝒟` are the points
`t ∈ θ(𝔪)` with `(ζ D₀)^{1/g} t ∈ 𝒟`, `ζ = N𝔪/y`) is not formalized: `𝕋_F` is not constructed.
-/
import ArithmeticRigidity.PartIV.EQOCell
import Mathlib.GroupTheory.FiniteAbelian.Duality

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQO

open PartIII EQ EQS

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-- The ideal `𝔪_ν` is unique. -/
theorem mIdeal_unique (h𝔞 : 𝔞 ≠ 0) {𝔪 𝔪' : Ideal (𝓞 K.F)} {ν : K.F}
    (h : (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν)
    (h' : (𝔪' : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν) : 𝔪 = 𝔪' := by
  have hn := n0_ne_zero K 𝔞 h𝔞
  have : (𝔪 : FIF K) = (𝔪' : FIF K) := mul_right_cancel₀ hn (h.trans h'.symm)
  exact FractionalIdeal.coeIdeal_injective this

/-- `(ν) = (ν')` if and only if `ν' = u ν` for a unit `u` of `𝒪_F`. -/
theorem spanSingleton_eq_iff_unit {ν ν' : K.F} (hν : ν ≠ 0) :
    FractionalIdeal.spanSingleton (𝓞 K.F)⁰ ν = FractionalIdeal.spanSingleton (𝓞 K.F)⁰ ν' ↔
      ∃ u : (𝓞 K.F)ˣ, ν' = ((u : 𝓞 K.F) : K.F) * ν := by
  constructor
  · intro h
    have h1 : ν' ∈ FractionalIdeal.spanSingleton (𝓞 K.F)⁰ ν := by
      rw [h]; exact FractionalIdeal.mem_spanSingleton_self _ _
    have h2 : ν ∈ FractionalIdeal.spanSingleton (𝓞 K.F)⁰ ν' := by
      rw [← h]; exact FractionalIdeal.mem_spanSingleton_self _ _
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_spanSingleton _).1 h1
    obtain ⟨b, hb⟩ := (FractionalIdeal.mem_spanSingleton _).1 h2
    rw [Algebra.smul_def] at ha hb
    have hab : ((a * b : 𝓞 K.F) : K.F) = 1 := by
      have h3 : (algebraMap (𝓞 K.F) K.F a * algebraMap (𝓞 K.F) K.F b) * ν = 1 * ν := by
        have e : algebraMap (𝓞 K.F) K.F b * (algebraMap (𝓞 K.F) K.F a * ν) = ν := by rw [ha, hb]
        rw [one_mul]
        linear_combination e
      have := mul_right_cancel₀ hν h3
      show algebraMap (𝓞 K.F) K.F (a * b) = 1
      rw [map_mul]; exact this
    have hab' : a * b = 1 := by exact_mod_cast hab
    exact ⟨⟨a, b, hab', by rw [mul_comm]; exact hab'⟩, ha.symm⟩
  · rintro ⟨u, rfl⟩
    apply le_antisymm
    · rw [FractionalIdeal.spanSingleton_le_iff_mem]
      refine (FractionalIdeal.mem_spanSingleton _).2 ⟨((u⁻¹ : (𝓞 K.F)ˣ) : 𝓞 K.F), ?_⟩
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul]
      show algebraMap (𝓞 K.F) K.F (((u⁻¹ : (𝓞 K.F)ˣ) : 𝓞 K.F) * (u : 𝓞 K.F)) * ν = ν
      rw [Units.inv_mul, map_one, one_mul]
    · rw [FractionalIdeal.spanSingleton_le_iff_mem]
      exact (FractionalIdeal.mem_spanSingleton _).2 ⟨(u : 𝓞 K.F), by rw [Algebra.smul_def]⟩

/-- A generator of `𝔪 𝔫₀`, `𝔪` integral, lies in `𝔫₀`. -/
theorem mem_n0_of_mIdeal {𝔪 : Ideal (𝓞 K.F)} {ν : K.F}
    (h : (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν) : ν ∈ n0 K 𝔞 := by
  have h1 : ν ∈ FractionalIdeal.spanSingleton (𝓞 K.F)⁰ ν :=
    FractionalIdeal.mem_spanSingleton_self _ ν
  rw [← h] at h1
  have h2 : (𝔪 : FIF K) * n0 K 𝔞 ≤ 1 * n0 K 𝔞 :=
    mul_le_mul_left FractionalIdeal.coeIdeal_le_one (n0 K 𝔞)
  rw [one_mul] at h2
  exact h2 h1

/-- **The generators of `𝔪 𝔫₀` form one orbit of `U`.** -/
theorem fibre_eq_orbit {𝔪 : Ideal (𝓞 K.F)} {ν₁ : K.F} (hν₁ : ν₁ ≠ 0)
    (h : (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν₁) :
    {ν : K.F | (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν} =
      Set.range fun u : (𝓞 K.F)ˣ => ((u : 𝓞 K.F) : K.F) * ν₁ := by
  ext ν
  simp only [Set.mem_setOf_eq, Set.mem_range]
  rw [h, spanSingleton_eq_iff_unit hν₁]
  exact ⟨fun ⟨u, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, hu.symm⟩⟩

/-- `u ↦ u ν₁` is injective on `U` (`ν₁ ≠ 0`): the orbit is a torsor. -/
theorem orbit_injective {ν₁ : K.F} (hν₁ : ν₁ ≠ 0) :
    Function.Injective fun u : (𝓞 K.F)ˣ => ((u : 𝓞 K.F) : K.F) * ν₁ := by
  intro u u' h
  have h1 : ((u : 𝓞 K.F) : K.F) = ((u' : 𝓞 K.F) : K.F) := mul_right_cancel₀ hν₁ h
  exact Units.ext (by exact_mod_cast h1)

/-- `𝔪_ν` for `ν` generating `𝔪 𝔫₀` with `𝔪` integral (and `⊥` otherwise). -/
def mId (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) (ν : K.F) :
    Ideal (𝓞 K.F) :=
  if h : ∃ 𝔪 : Ideal (𝓞 K.F), (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν then
    h.choose else ⊥

theorem mId_eq (h𝔞 : 𝔞 ≠ 0) {𝔪 : Ideal (𝓞 K.F)} {ν : K.F}
    (h : (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν) : mId K 𝔞 ν = 𝔪 := by
  have hex : ∃ 𝔪 : Ideal (𝓞 K.F), (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν :=
    ⟨𝔪, h⟩
  unfold mId
  rw [dif_pos hex]
  exact mIdeal_unique h𝔞 hex.choose_spec h

theorem mId_spec (h𝔞 : 𝔞 ≠ 0) {ν : K.F} (hν : ν ∈ n0 K 𝔞) :
    (mId K 𝔞 ν : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν := by
  obtain ⟨𝔪, h𝔪⟩ := exists_mIdeal K 𝔞 h𝔞 hν
  rw [mId_eq h𝔞 h𝔪]; exact h𝔪

/-- `ν ∈ 𝔫₀` has `𝔪_ν ∈ 𝒜` if and only if `ν ∈ withIdeal 𝒜`. -/
theorem mem_withIdeal_iff (h𝔞 : 𝔞 ≠ 0) {𝒜 : Set (Ideal (𝓞 K.F))} {ν : K.F} (hν : ν ∈ n0 K 𝔞) :
    ν ∈ withIdeal K 𝔞 𝒜 ↔ mId K 𝔞 ν ∈ 𝒜 := by
  constructor
  · rintro ⟨𝔪, h𝔪, h⟩
    rwa [mId_eq h𝔞 h]
  · intro h
    exact ⟨_, h, mId_spec h𝔞 hν⟩

/-- For `ν, ν₁ ∈ 𝔫₀`, `ν₁ ≠ 0`: `𝔪_ν = 𝔪_{ν₁}` if and only if `ν ∈ U ν₁`. -/
theorem mId_eq_iff_unit (h𝔞 : 𝔞 ≠ 0) {ν ν₁ : K.F} (hν : ν ∈ n0 K 𝔞) (hν₁ : ν₁ ∈ n0 K 𝔞)
    (h0 : ν₁ ≠ 0) : mId K 𝔞 ν = mId K 𝔞 ν₁ ↔ ∃ u : (𝓞 K.F)ˣ, ν = ((u : 𝓞 K.F) : K.F) * ν₁ := by
  rw [← spanSingleton_eq_iff_unit h0, ← mId_spec h𝔞 hν, ← mId_spec h𝔞 hν₁]
  constructor
  · intro h; rw [h]
  · intro h
    exact (FractionalIdeal.coeIdeal_injective (mul_right_cancel₀ (n0_ne_zero K 𝔞 h𝔞) h)).symm

/-- **`nc:eq:group`, algebraic form**: a sum over elements of `𝔫₀` is a sum over ideals of sums
over the generators of `𝔪 𝔫₀`. -/
theorem sum_elements_eq_sum_ideals (A : Finset K.F) (Ξ : Ideal (𝓞 K.F) → ℂ) (w : K.F → ℂ) :
    ∑ ν ∈ A, Ξ (mId K 𝔞 ν) * w ν =
      ∑ 𝔪 ∈ A.image (mId K 𝔞), Ξ 𝔪 * ∑ ν ∈ A with mId K 𝔞 ν = 𝔪, w ν := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := mId K 𝔞) (t := A.image (mId K 𝔞))
    (fun ν hν => Finset.mem_image_of_mem _ hν)]
  refine Finset.sum_congr rfl fun 𝔪 _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν hν => by rw [(Finset.mem_filter.1 hν).2]

/-- The inner sum of `sum_elements_eq_sum_ideals` runs over `A ∩ U ν₁`, `ν₁` any generator of
`𝔪 𝔫₀` in `A`. -/
theorem filter_eq_orbit (h𝔞 : 𝔞 ≠ 0) {A : Finset K.F} (hA : ∀ ν ∈ A, ν ∈ n0 K 𝔞) {ν₁ : K.F}
    (hν₁ : ν₁ ∈ n0 K 𝔞) (h0 : ν₁ ≠ 0) :
    (A.filter fun ν => mId K 𝔞 ν = mId K 𝔞 ν₁) =
      A.filter fun ν => ∃ u : (𝓞 K.F)ˣ, ν = ((u : 𝓞 K.F) : K.F) * ν₁ := by
  refine Finset.filter_congr fun ν hν => ?_
  exact mId_eq_iff_unit h𝔞 (hA ν hν) hν₁ h0

/-- `#{ν ∈ A : 𝔪_ν ∈ 𝒜} = ∑_{𝔪 ∈ 𝒜} #{ν ∈ A : (ν) = 𝔪 𝔫₀}`. -/
theorem card_withIdeal (h𝔞 : 𝔞 ≠ 0) {A : Finset K.F} (hA : ∀ ν ∈ A, ν ∈ n0 K 𝔞)
    (𝒜 : Set (Ideal (𝓞 K.F))) :
    (A.filter fun ν => ν ∈ withIdeal K 𝔞 𝒜).card =
      ∑ 𝔪 ∈ (A.image (mId K 𝔞)).filter (· ∈ 𝒜), (A.filter fun ν => mId K 𝔞 ν = 𝔪).card := by
  have h1 : (A.filter fun ν => ν ∈ withIdeal K 𝔞 𝒜) = A.filter fun ν => mId K 𝔞 ν ∈ 𝒜 :=
    Finset.filter_congr fun ν hν => mem_withIdeal_iff h𝔞 (hA ν hν)
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := mId K 𝔞)
    (t := (A.image (mId K 𝔞)).filter (· ∈ 𝒜))]
  · refine Finset.sum_congr rfl fun 𝔪 h𝔪 => ?_
    congr 1
    ext ν
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h2, -⟩, h3⟩; exact ⟨h2, h3⟩
    · rintro ⟨h2, h3⟩; exact ⟨⟨h2, h3 ▸ (Finset.mem_filter.1 h𝔪).2⟩, h3⟩
  · intro ν hν
    have := Finset.mem_filter.1 hν
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ this.1, this.2⟩)

/-! ## Orthogonality of the characters of a finite abelian group (class characters) -/

section GroupChars

variable (G : Type*) [CommGroup G] [Finite G]

/-- **Orthogonality of characters** of a finite abelian group (used for the class characters `ψ`
of `F` in Lemma `nc:lem:weak`: `1[𝔪 ∈ 𝒞] = h⁻¹ ∑_ψ ψ̄(𝒞) ψ(𝔪)`):
`∑_ψ ψ(g) = |G| 1[g = 1]`. -/
theorem sum_monoidHom_eq [Fintype (G →* ℂˣ)] (g : G) :
    ∑ ψ : G →* ℂˣ, ((ψ g : ℂˣ) : ℂ) = if g = 1 then (Nat.card G : ℂ) else 0 := by
  split_ifs with hg
  · subst hg
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ]
  · obtain ⟨ψ₀, hψ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hg
    have hne : ((ψ₀ g : ℂˣ) : ℂ) ≠ 1 := fun h => hψ₀ (Units.ext h)
    refine eq_zero_of_mul_eq_self_left hne ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_bijective _ (Group.mulLeft_bijective ψ₀) _ _ fun ψ => ?_
    simp [MonoidHom.mul_apply]

end GroupChars

end
end EQO
end PartIV
end ArithmeticRigidity
