/-
# Part IV, Step 2 of Proposition `nc:prop:onecell`: `nc:eq:group` for test functions

Paper: `hexagon/part4.tex`, `nc:eq:group`. See `EQVFinal.lean`.

* `InC`, `gen`: the class `𝒞` of the ideals `𝔪` with `𝔪 𝔫₀` principal, and a generator `ν_𝔪` of
  `𝔪 𝔫₀` (the one used by `EQO.thetaChar`: `thetaChar_gen`);
* `pt x ν = ν/λ ∈ F_ℝ` (`λ^g = x`);
* `esum`, `isum`: the sums `∑_{ν ∈ 𝔫₀, 𝔪_ν ∈ S_a} ξ(𝔪_ν) q(ν/λ)` over elements and
  `∑_{𝔪 ∈ S_a ∩ 𝒞} ξ(𝔪) Q(ν_𝔪/λ)` over ideals;
* `esum_eq_isum` (**`nc:eq:group`**): `esum q = isum (sym q)` for a test function `q`.

No hypotheses. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.EQVSym
import ArithmeticRigidity.PartIV.EQXTails

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQV

open PartIII EQ EQS EQO EQW EQT

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- `𝔪 ∈ 𝒞`: `𝔪 𝔫₀` is principal. -/
def InC (𝔪 : Ideal (𝓞 K.F)) : Prop :=
  ∃ ν : K.F, (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν

/-- A generator `ν_𝔪` of `𝔪 𝔫₀` for `𝔪 ∈ 𝒞` (and `0` otherwise). -/
def gen (𝔪 : Ideal (𝓞 K.F)) : K.F := if h : InC K 𝔞 𝔪 then h.choose else 0

/-- `ν/λ ∈ F_ℝ`, `λ^g = x`. -/
def pt (x : ℝ) (ν : K.F) : mixedSpace K.F := dv K (fun _ => EQ.lam K x) (mixedEmbedding K.F ν)

variable {K 𝔞}

theorem gen_spec {𝔪 : Ideal (𝓞 K.F)} (h : InC K 𝔞 𝔪) :
    (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ (gen K 𝔞 𝔪) := by
  unfold gen
  rw [dif_pos h]
  exact h.choose_spec

theorem thetaChar_gen (ω : mixedSpace K.F → ℂ) (𝔪 : Ideal (𝓞 K.F)) :
    thetaChar K 𝔞 ω 𝔪 = if InC K 𝔞 𝔪 then ω (mixedEmbedding K.F (gen K 𝔞 𝔪)) else 0 := by
  unfold thetaChar gen InC
  split_ifs <;> rfl

theorem gen_ne_zero (h𝔞 : 𝔞 ≠ 0) {𝔪 : Ideal (𝓞 K.F)} (h𝔪 : 𝔪 ≠ ⊥) (h : InC K 𝔞 𝔪) :
    gen K 𝔞 𝔪 ≠ 0 := by
  intro h0
  have h1 := gen_spec h
  rw [h0, map_zero] at h1
  exact mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.2 h𝔪) (n0_ne_zero K 𝔞 h𝔞) h1

theorem pt_eq (x : ℝ) (ν : K.F) : pt K x ν = (EQ.lam K x)⁻¹ • mixedEmbedding K.F ν :=
  EQX.dv_const' _ _

theorem um_pt (u : (𝓞 K.F)ˣ) (x : ℝ) (ν : K.F) :
    um K u (pt K x ν) = pt K x (((u : 𝓞 K.F) : K.F) * ν) := by
  rw [pt_eq, pt_eq, um_smul]
  unfold um
  rw [map_mul]

theorem norm_pt {x : ℝ} (hx : 0 < x) {𝔪 : Ideal (𝓞 K.F)} {ν : K.F}
    (h : (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν) :
    mixedEmbedding.norm (pt K x ν) =
      (Ideal.absNorm 𝔪 : ℝ) * ((FractionalIdeal.absNorm (n0 K 𝔞) : ℚ) : ℝ) / x := by
  unfold pt
  rw [EQX.norm_dv_lam hx, EQS.abs_norm_eq K 𝔞 h]

theorem pt_mem_Om {x : ℝ} (hx : 0 < x) {ν : K.F} (hν : ν ≠ 0) : pt K x ν ∈ Om K := by
  rw [pt_eq]
  exact smul_mem_Om (inv_pos.2 (EQ.lam_pos K hx)) (emb_mem_Om hν)

variable (K 𝔞)

/-- `∑_{ν ∈ 𝔫₀, 𝔪_ν ∈ 𝒜} ξ(𝔪_ν) q(ν/λ)`. -/
def esum (𝒜 : Set (Ideal (𝓞 K.F))) (ξ : Ideal (𝓞 K.F) → ℂ) (q : mixedSpace K.F → ℝ) (x : ℝ) : ℂ :=
  ∑ᶠ ν ∈ withIdeal K 𝔞 𝒜, ξ (mId K 𝔞 ν) * (q (pt K x ν) : ℂ)

/-- `∑_{𝔪 ∈ 𝒜 ∩ 𝒞} ξ(𝔪) Q(ν_𝔪/λ)`. -/
def isum (𝒜 : Set (Ideal (𝓞 K.F))) (ξ : Ideal (𝓞 K.F) → ℂ) (Q : mixedSpace K.F → ℝ) (x : ℝ) : ℂ :=
  ∑ᶠ 𝔪 ∈ {𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ 𝒜 ∧ InC K 𝔞 𝔪}, ξ 𝔪 * (Q (pt K x (gen K 𝔞 𝔪)) : ℂ)

variable {K 𝔞}

theorem placeBounded_ball (B : ℝ) : PlaceBounded K {t : mixedSpace K.F | ‖t‖ ≤ B} :=
  ⟨B, fun t ht ρ => (normAtPlace_le_norm ρ t).trans ht⟩

/-- The `ν` with `𝔪_ν ∈ 𝒜` and `q(ν/λ) ≠ 0` are finite in number. -/
theorem finite_supp (𝒜 : Set (Ideal (𝓞 K.F))) {q : mixedSpace K.F → ℝ} {B : ℝ}
    (hq : ∀ t, q t ≠ 0 → ‖t‖ ≤ B) {x : ℝ} (hx : 0 < x) :
    {ν : K.F | ν ∈ withIdeal K 𝔞 𝒜 ∧ q (pt K x ν) ≠ 0}.Finite := by
  refine (dilSet_finite K 𝔞 (withIdeal K 𝔞 𝒜) hx Set.univ (placeBounded_ball B)).subset ?_
  rintro ν ⟨h1, h2⟩
  obtain ⟨𝔪, h𝔪A, h𝔪⟩ := h1
  exact ⟨⟨𝔪, h𝔪A, h𝔪⟩, ⟨ν, mem_n0_of_mIdeal h𝔪⟩, rfl, hq _ h2, trivial⟩

/-- **`nc:eq:group`** for a test function `q`: the sum over the elements `ν ∈ 𝔫₀` with `𝔪_ν ∈ 𝒜`
is the sum over the ideals `𝔪 ∈ 𝒜 ∩ 𝒞` of `sym q` at a generator of `𝔪 𝔫₀`. -/
theorem esum_eq_isum (h𝔞 : 𝔞 ≠ 0) (𝒜 : Set (Ideal (𝓞 K.F))) (h𝒜 : ∀ 𝔪 ∈ 𝒜, 𝔪 ≠ ⊥)
    (ξ : Ideal (𝓞 K.F) → ℂ)
    {q : mixedSpace K.F → ℝ} {B : ℝ} (hq : ∀ t, q t ≠ 0 → ‖t‖ ≤ B) {x : ℝ} (hx : 0 < x) :
    esum K 𝔞 𝒜 ξ q x = isum K 𝔞 𝒜 ξ (sym K q) x := by
  have hfin := finite_supp (𝔞 := 𝔞) 𝒜 hq hx
  set A : Finset K.F := hfin.toFinset with hA
  have hAmem : ∀ ν, ν ∈ A ↔ ν ∈ withIdeal K 𝔞 𝒜 ∧ q (pt K x ν) ≠ 0 := fun ν => by
    rw [hA, Set.Finite.mem_toFinset]; rfl
  have hAn0 : ∀ ν ∈ A, ν ∈ n0 K 𝔞 := fun ν hν => by
    obtain ⟨𝔪, -, h𝔪⟩ := ((hAmem ν).1 hν).1
    exact mem_n0_of_mIdeal h𝔪
  have hAmId : ∀ ν ∈ A, mId K 𝔞 ν ∈ 𝒜 ∧
      (mId K 𝔞 ν : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν := fun ν hν => by
    obtain ⟨𝔪, h𝔪A, h𝔪⟩ := ((hAmem ν).1 hν).1
    rw [mId_eq h𝔞 h𝔪]; exact ⟨h𝔪A, h𝔪⟩
  -- the element sum as a finite sum
  have h1 : esum K 𝔞 𝒜 ξ q x = ∑ ν ∈ A, ξ (mId K 𝔞 ν) * (q (pt K x ν) : ℂ) := by
    unfold esum
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext ν
    simp only [Set.mem_inter_iff, Function.mem_support, Finset.mem_coe, hAmem]
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨⟨h2, fun h0 => h3 ?_⟩, h3⟩
      rw [h0]; simp
    · rintro ⟨⟨h2, -⟩, h3⟩
      exact ⟨h2, h3⟩
  -- the inner sums
  have h2 : ∀ 𝔪 ∈ A.image (mId K 𝔞),
      (∑ ν ∈ A with mId K 𝔞 ν = 𝔪, (q (pt K x ν) : ℂ)) = (sym K q (pt K x (gen K 𝔞 𝔪)) : ℂ) := by
    intro 𝔪 h𝔪
    obtain ⟨ν₁, hν₁, rfl⟩ := Finset.mem_image.1 h𝔪
    obtain ⟨h𝔪A, hspec⟩ := hAmId ν₁ hν₁
    have hC : InC K 𝔞 (mId K 𝔞 ν₁) := ⟨ν₁, hspec⟩
    have hg := gen_spec hC
    have hg0 := gen_ne_zero h𝔞 (h𝒜 _ h𝔪A) hC
    have e1 : sym K q (pt K x (gen K 𝔞 (mId K 𝔞 ν₁))) =
        ∑ᶠ ν ∈ Set.range (fun u : (𝓞 K.F)ˣ => ((u : 𝓞 K.F) : K.F) * gen K 𝔞 (mId K 𝔞 ν₁)),
          q (pt K x ν) := by
      rw [finsum_mem_range (orbit_injective hg0)]
      unfold sym
      exact finsum_congr fun u => by rw [um_pt]
    rw [e1, ← fibre_eq_orbit hg0 hg]
    have e2 : (∑ᶠ ν ∈ {ν : K.F | (mId K 𝔞 ν₁ : FIF K) * n0 K 𝔞 =
        FractionalIdeal.spanSingleton _ ν}, q (pt K x ν)) =
        ∑ ν ∈ A with mId K 𝔞 ν = mId K 𝔞 ν₁, q (pt K x ν) := by
      refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
      ext ν
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.coe_filter,
        hAmem]
      constructor
      · rintro ⟨h3, h4⟩
        exact ⟨⟨⟨⟨_, h𝔪A, h3⟩, h4⟩, mId_eq h𝔞 h3⟩, h4⟩
      · rintro ⟨⟨⟨h3, h4⟩, h5⟩, -⟩
        have h6 := (hAmId ν ((hAmem ν).2 ⟨h3, h4⟩)).2
        rw [h5] at h6
        exact ⟨h6, h4⟩
    rw [e2]
    push_cast
    rfl
  -- the ideal sum as a finite sum
  have h3 : isum K 𝔞 𝒜 ξ (sym K q) x =
      ∑ 𝔪 ∈ A.image (mId K 𝔞), ξ 𝔪 * (sym K q (pt K x (gen K 𝔞 𝔪)) : ℂ) := by
    unfold isum
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext 𝔪
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.coe_image,
      Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨⟨h4, h5⟩, h6⟩
      refine ⟨?_, h6⟩
      have h7 : sym K q (pt K x (gen K 𝔞 𝔪)) ≠ 0 := by
        intro h0; apply h6; rw [h0]; simp
      have h8 : ∃ u : (𝓞 K.F)ˣ, q (um K u (pt K x (gen K 𝔞 𝔪))) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h7 (sym_eq_zero hcon)
      obtain ⟨u, hu⟩ := h8
      rw [um_pt] at hu
      have hg := gen_spec h5
      have hg0 := gen_ne_zero h𝔞 (h𝒜 _ h4) h5
      have h9 : (𝔪 : FIF K) * n0 K 𝔞 =
          FractionalIdeal.spanSingleton _ (((u : 𝓞 K.F) : K.F) * gen K 𝔞 𝔪) := by
        rw [hg]; exact (spanSingleton_eq_iff_unit hg0).2 ⟨u, rfl⟩
      exact ⟨_, (hAmem _).2 ⟨⟨𝔪, h4, h9⟩, hu⟩, mId_eq h𝔞 h9⟩
    · rintro ⟨⟨ν₁, hν₁, rfl⟩, h6⟩
      obtain ⟨h𝔪A, hspec⟩ := hAmId ν₁ hν₁
      exact ⟨⟨h𝔪A, ν₁, hspec⟩, h6⟩
  rw [h1, h3, sum_elements_eq_sum_ideals]
  exact Finset.sum_congr rfl fun 𝔪 h𝔪 => by rw [h2 𝔪 h𝔪]

end
end EQV
end PartIV
end ArithmeticRigidity
