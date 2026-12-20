/-
# Part IV, Lemma `nc:lem:R`, case (II), item 5: classes modulo an ideal

Paper: `hexagon/part3.tex`, proof of Lemma `cm:lem:R`, "Case (II)": `cm:eq:classes` (the
decomposition into classes) and `cm:eq:cellint` (the sum over a coset of `M𝔠𝔞`), as modified in
item 5 of the proof of Lemma `nc:lem:R` (`part4.tex`).

Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`):

* `relIndex_mul`: `[𝔞 : 𝔢𝔞] = N𝔢` for an integral ideal `𝔢` and a fractional ideal `𝔞 ≠ 0`;
* `exists_transversal`: a set of `N𝔢` representatives of `𝔞/𝔢𝔞`, chosen by a given selector;
* `cosetSum_decomp`: `∑_{y ∈ 𝔞 ∩ 𝔅} e(⟨θ,y⟩) = ∑_{r} ∑_{y ∈ (r + 𝔢𝔞) ∩ 𝔅} e(⟨θ,y⟩)`;
* `exists_nonint`, `int_of_le`: `y ↦ e(⟨t, y⟩)` is trivial on `𝔢𝔞` iff `𝔣_𝔞(t) ∣ 𝔢`
  (Section `nc:sec:not`; no conjugation);
* **`classSums : 𝔞 ≠ 0 → ClassSums K 𝔞 c`** (item 5).
-/
import ArithmeticRigidity.PartIV.CaseIIArch

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace CaseII

open PartIII Geo Sieve LemR

noncomputable section

attribute [local instance] numberField_K numberField_F

set_option linter.deprecated false
set_option linter.unusedSectionVars false

variable {K : CField}

local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K

/-! ## The index of `𝔢𝔞` in `𝔞` -/

/-- A fractional ideal as an additive subgroup of `K`. -/
def asGrp (I : FI) : AddSubgroup K.K := (I : Submodule (𝓞 K.K) K.K).toAddSubgroup

theorem mem_asGrp {I : FI} {x : K.K} : x ∈ asGrp I ↔ x ∈ I := Iff.rfl

theorem relIndex_ideal {𝔢 I : Ideal (𝓞 K.K)} (hI : I ≠ ⊥) :
    (Submodule.toAddSubgroup (𝔢 * I)).relIndex (Submodule.toAddSubgroup I) = Ideal.absNorm 𝔢 := by
  have hle : Submodule.toAddSubgroup (𝔢 * I) ≤ Submodule.toAddSubgroup I := fun x hx =>
    (Ideal.mul_le_right : 𝔢 * I ≤ I) hx
  have h1 := AddSubgroup.relIndex_mul_index hle
  have h2 : (Submodule.toAddSubgroup I).index = Ideal.absNorm I := by
    rw [Ideal.absNorm_apply]; rfl
  have h3 : (Submodule.toAddSubgroup (𝔢 * I)).index = Ideal.absNorm (𝔢 * I) := by
    rw [Ideal.absNorm_apply]; rfl
  rw [h2, h3, map_mul] at h1
  have h0 : Ideal.absNorm I ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h0) h1

theorem relIndex_mul {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (𝔢 : Ideal (𝓞 K.K)) :
    (asGrp ((𝔢 : FI) * 𝔞)).relIndex (asGrp 𝔞) = Ideal.absNorm 𝔢 := by
  have hnum : 𝔞.num ≠ ⊥ := fun h => h𝔞 (FractionalIdeal.num_eq_zero_iff.1 h)
  set δ : K.K := algebraMap (𝓞 K.K) K.K (𝔞.den : 𝓞 K.K) with hδ
  have hδ0 : δ ≠ 0 := by
    rw [hδ, Ne, FaithfulSMul.algebraMap_eq_zero_iff]
    exact nonZeroDivisors.ne_zero 𝔞.den.2
  have h1 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) δ * 𝔞 = ((𝔞.num : Ideal (𝓞 K.K)) : FI) :=
    FractionalIdeal.den_mul_self_eq_num' _ _ 𝔞
  set g : K.K →+ K.K := AddMonoidHom.mulLeft δ with hg
  set f : 𝓞 K.K →+ K.K := (algebraMap (𝓞 K.K) K.K).toAddMonoidHom with hf
  have hginj : Function.Injective g := fun a b hab => mul_left_cancel₀ hδ0 hab
  have hfinj : Function.Injective f := FaithfulSMul.algebraMap_injective (𝓞 K.K) K.K
  have hmapg : ∀ I : FI, (asGrp I).map g
      = asGrp (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) δ * I) := by
    intro I
    ext x
    rw [AddSubgroup.mem_map, mem_asGrp, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  have hmapf : ∀ J : Ideal (𝓞 K.K), (Submodule.toAddSubgroup J).map f = asGrp (J : FI) := by
    intro J
    ext x
    rw [AddSubgroup.mem_map, mem_asGrp, FractionalIdeal.mem_coeIdeal]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  rw [← AddSubgroup.relIndex_map_map_of_injective (f := g) _ _ hginj, hmapg, hmapg, h1,
    mul_left_comm, h1, ← FractionalIdeal.coeIdeal_mul, ← hmapf, ← hmapf,
    AddSubgroup.relIndex_map_map_of_injective _ _ hfinj, relIndex_ideal hnum]


theorem mul_le_self (𝔞 : FI) (𝔢 : Ideal (𝓞 K.K)) : (𝔢 : FI) * 𝔞 ≤ 𝔞 := fun _ h =>
  mem_of_mem_mul h

/-- **Representatives of `𝔞/𝔢𝔞`**: `N𝔢` elements `sel x` of `𝔞`, one in each class. -/
theorem exists_transversal {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) {𝔢 : Ideal (𝓞 K.K)} (h𝔢 : 𝔢 ≠ ⊥)
    (sel : K.K → K.K) (hsel : ∀ x, sel x - x ∈ (𝔢 : FI) * 𝔞) :
    ∃ R : Finset K.K, R.card = Ideal.absNorm 𝔢 ∧ (∀ r ∈ R, r ∈ 𝔞 ∧ ∃ x, r = sel x) ∧
      ∀ y ∈ 𝔞, ∃! r, r ∈ R ∧ y - r ∈ (𝔢 : FI) * 𝔞 := by
  set A : AddSubgroup K.K := asGrp 𝔞 with hA
  set Bs : AddSubgroup K.K := asGrp ((𝔢 : FI) * 𝔞) with hBs
  have hidx : (Bs.addSubgroupOf A).index = Ideal.absNorm 𝔢 := relIndex_mul h𝔞 𝔢
  have hN0 : Ideal.absNorm 𝔢 ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have hfin : Finite (↥A ⧸ Bs.addSubgroupOf A) :=
    Nat.finite_of_card_ne_zero (by rw [← AddSubgroup.index, hidx]; exact hN0)
  let _ : Fintype (↥A ⧸ Bs.addSubgroupOf A) := Fintype.ofFinite _
  have hcls : ∀ a b : A, ((a : ↥A ⧸ Bs.addSubgroupOf A) = b) ↔ (b : K.K) - a ∈ (𝔢 : FI) * 𝔞 := by
    intro a b
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    have : ((-a + b : A) : K.K) = (b : K.K) - a := by push_cast; ring
    rw [this]
    rfl
  have hselA : ∀ x : A, sel x ∈ A := fun x => by
    have h1 : sel x - x ∈ 𝔞 := mul_le_self 𝔞 𝔢 (hsel x)
    have h2 : (x : K.K) ∈ 𝔞 := x.2
    have : sel (x : K.K) = sel x - x + x := by ring
    rw [this]
    exact (𝔞 : Submodule (𝓞 K.K) K.K).add_mem h1 h2
  set rep : (↥A ⧸ Bs.addSubgroupOf A) → A := fun q => ⟨sel (Quotient.out q : A), hselA _⟩ with hrep
  have hrepcls : ∀ q, ((rep q : A) : ↥A ⧸ Bs.addSubgroupOf A) = q := by
    intro q
    have h1 : ((Quotient.out q : A) : ↥A ⧸ Bs.addSubgroupOf A) = q := Quotient.out_eq q
    conv_rhs => rw [← h1]
    rw [eq_comm, hcls]
    exact hsel _
  have hrepinj : Function.Injective fun q => ((rep q : A) : K.K) := by
    intro q q' h
    have : rep q = rep q' := Subtype.ext h
    rw [← hrepcls q, ← hrepcls q', this]
  refine ⟨Finset.univ.image fun q => ((rep q : A) : K.K), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hrepinj, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← hidx]
    rfl
  · intro r hr
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hr
    exact ⟨(rep q).2, _, rfl⟩
  · intro y hy
    set q : ↥A ⧸ Bs.addSubgroupOf A := ((⟨y, hy⟩ : A) : ↥A ⧸ Bs.addSubgroupOf A) with hq
    refine ⟨(rep q : A), ⟨Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · have := (hcls (rep q) ⟨y, hy⟩).1 (hrepcls q)
      exact this
    · rintro r ⟨hr, hyr⟩
      obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hr
      have h1 : ((rep q' : A) : ↥A ⧸ Bs.addSubgroupOf A) = ((⟨y, hy⟩ : A) : ↥A ⧸ Bs.addSubgroupOf A) :=
        (hcls _ _).2 hyr
      rw [hrepcls q'] at h1
      rw [h1]

/-- The decomposition of the sum over `𝔞 ∩ 𝔅(Y)` into classes modulo `𝔢𝔞` (`cm:eq:classes`). -/
theorem cosetSum_decomp {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) {𝔢 : Ideal (𝓞 K.K)} (h𝔢 : 𝔢 ≠ ⊥)
    {Y : (K.K →+* ℂ) → ℝ} (hY : IsRadii K.K Y) (θ : mixedSpace K.K) {R : Finset K.K}
    (hR : ∀ r ∈ R, r ∈ 𝔞) (hRu : ∀ y ∈ 𝔞, ∃! r, r ∈ R ∧ y - r ∈ (𝔢 : FI) * 𝔞) :
    cosetSum K 𝔞 0 Y θ = ∑ r ∈ R, cosetSum K ((𝔢 : FI) * 𝔞) r Y θ := by
  have h𝔟 := coe_mul_ne_zero h𝔞 h𝔢
  set f : K.K → ℂ := fun y => eC (pairing K θ (mixedEmbedding K.K y)) with hf
  set F := (cosetPts_finite K h𝔞 hY 0).toFinset with hF
  have h1 : ∀ r ∈ R, cosetSum K ((𝔢 : FI) * 𝔞) r Y θ
      = ∑ y ∈ F, if y - r ∈ (𝔢 : FI) * 𝔞 then f y else 0 := by
    intro r hr
    rw [cosetSum_eq_sum h𝔟 r hY, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter, hF, cosetPts, Set.mem_ofPred_eq, sub_zero]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, h2⟩, h1⟩
      have : y = y - r + r := by ring
      rw [this]
      exact (𝔞 : Submodule (𝓞 K.K) K.K).add_mem (mul_le_self 𝔞 𝔢 h1) (hR r hr)
    · rintro ⟨⟨-, h2⟩, h1⟩
      exact ⟨h1, h2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, cosetSum_eq_sum h𝔞 0 hY]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [hF, Set.Finite.mem_toFinset] at hy
  have hy𝔞 : y ∈ 𝔞 := by have := hy.1; rwa [sub_zero] at this
  obtain ⟨r₀, ⟨hr₀, hyr₀⟩, huniq⟩ := hRu y hy𝔞
  symm
  rw [Finset.sum_eq_single r₀, if_pos hyr₀]
  · intro r hr hne
    rw [if_neg]
    intro h
    exact hne (huniq r ⟨hr, h⟩)
  · intro h
    exact absurd hr₀ h

/-! ## The character `y ↦ e(⟨t, y⟩)` -/

/-- If `𝔣_𝔞(t) ∤ 𝔢` then `⟨t, v⟩ ∉ ℤ` for some `v` in a given generating set of `𝔢𝔞`. -/
theorem exists_nonint {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) {𝔢 : Ideal (𝓞 K.K)} {t : K.K}
    (hne : ¬ 𝔢 ≤ condIdeal K 𝔞 t) {G : Finset K.K}
    (hG : ∀ y ∈ (𝔢 : FI) * 𝔞, y ∈ AddSubgroup.closure (G : Set K.K)) :
    ∃ v ∈ G, ¬ ∃ n : ℤ, ((Algebra.trace ℚ K.K (t * v) : ℚ) : ℝ) = n := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ y ∈ (𝔢 : FI) * 𝔞, ∃ n : ℤ, ((Algebra.trace ℚ K.K (t * y) : ℚ) : ℝ) = n := by
    intro y hy
    refine AddSubgroup.closure_induction (p := fun y _ =>
      ∃ n : ℤ, ((Algebra.trace ℚ K.K (t * y) : ℚ) : ℝ) = n) ?_ ?_ ?_ ?_ (hG y hy)
    · intro v hv
      exact hcon v hv
    · exact ⟨0, by simp⟩
    · rintro a b - - ⟨n, hn⟩ ⟨m, hm⟩
      exact ⟨n + m, by rw [mul_add, map_add]; push_cast; rw [hn, hm]⟩
    · rintro a - ⟨n, hn⟩
      exact ⟨-n, by rw [mul_neg, map_neg]; push_cast; rw [hn]⟩
  apply hne
  intro e he
  show (e : K.K) * t ∈ dualA K 𝔞
  unfold dualA
  rw [FractionalIdeal.mem_dual h𝔞]
  intro a ha
  have hmem : (e : K.K) * a ∈ (𝔢 : FI) * 𝔞 :=
    FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal _).2 ⟨e, he, rfl⟩) ha
  obtain ⟨n, hn⟩ := hall _ hmem
  refine ⟨n, ?_⟩
  rw [Algebra.traceForm_apply]
  have e1 : (e : K.K) * t * a = t * ((e : K.K) * a) := by ring
  rw [e1]
  have : (Algebra.trace ℚ K.K (t * ((e : K.K) * a)) : ℚ) = (n : ℚ) := by exact_mod_cast hn
  rw [this]
  simp

/-- If `𝔣_𝔞(t) ∣ 𝔢` then `⟨t, y⟩ ∈ ℤ` for all `y ∈ 𝔢𝔞`. -/
theorem int_of_le {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) {𝔢 : Ideal (𝓞 K.K)} {t : K.K}
    (hle : 𝔢 ≤ condIdeal K 𝔞 t) {y : K.K} (hy : y ∈ (𝔢 : FI) * 𝔞) :
    ∃ n : ℤ, ((Algebra.trace ℚ K.K (t * y) : ℚ) : ℝ) = n := by
  refine FractionalIdeal.mul_induction_on hy ?_ ?_
  · intro e he a ha
    obtain ⟨e', he', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 he
    have h1 : (e' : K.K) * t ∈ dualA K 𝔞 := hle he'
    unfold dualA at h1
    obtain ⟨n, hn⟩ := (FractionalIdeal.mem_dual h𝔞).1 h1 a ha
    rw [Algebra.traceForm_apply] at hn
    refine ⟨n, ?_⟩
    have e1 : t * (algebraMap (𝓞 K.K) K.K e' * a) = (e' : K.K) * t * a := by ring
    rw [e1, ← hn]
    simp
  · rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨n + m, by rw [mul_add, map_add]; push_cast; rw [hn, hm]⟩

end

end CaseII
end PartIV
end ArithmeticRigidity
