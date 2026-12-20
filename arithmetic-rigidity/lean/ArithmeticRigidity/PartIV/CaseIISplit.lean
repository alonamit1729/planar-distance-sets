/-
# Part IV, Lemma `nc:lem:R`, case (II): the primes of `𝒬` dividing the conductor

Paper: `hexagon/part3.tex`, proof of Lemma `cm:lem:R`, "Case (II): small denominators": the
sets `𝒬' ⊆ 𝒬`, the ideal `𝔔` and the identities
`ρ_𝒬(y) = 1_ℛ(y mod M𝔞) ρ_{𝒬'}(y)`, `V_𝒬 = V_{𝒬'} |ℛ|/M^{2g}`.

Here `𝒬''` is the set of `𝔭 ∈ 𝒬` such that some prime of `K` above `𝔭` divides `𝔣 = 𝔣_𝔞(t)`
(the paper: `𝔭 ∣ M = N𝔣`; see ISSUES in `CaseIIMain.lean`), `𝒬' = 𝒬 ∖ 𝒬''`, and `𝔓𝔓` is the set
of the primes of `K` above `𝒬''` (the prime factors of `𝔔`).

Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`):

* `le_idl`: an ideal contained in distinct primes is contained in their product;
* `exists_split`: the sets `𝒬'`, `𝔓𝔓` with: no prime above `𝒬'` divides `𝔣`; the primes above
  `𝒬` are those above `𝒬'` and those of `𝔓𝔓`; `V_𝒬 = V_{𝒬'} ∏_{𝔓 ∈ 𝔓𝔓} (1 - 1/N𝔓)`; and
  `∏_{𝔓 ∈ 𝔓𝔓} N𝔓 ≤ N𝔣²` (uses (P) `SplitPair`);
* `indR 𝔞 𝔓𝔓 y = ∑_{S ⊆ 𝔓𝔓} (-1)^{|S|} 1_{(∏S)𝔞}(y)` is the indicator of `y ∉ 𝔓𝔞` for all
  `𝔓 ∈ 𝔓𝔓` (`indR_eq`), and `ρ_𝒬 = ρ_{𝒬'} · indR` on `𝔞 ∖ 0` (`sieveInd_eq_mul`).
-/
import ArithmeticRigidity.PartIV.CaseIIRam

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace CaseII

open PartIII Sieve LemR

noncomputable section

attribute [local instance] numberField_K numberField_F

set_option linter.deprecated false
set_option linter.unusedSectionVars false

variable {K : CField}

local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K

theorem le_idl {𝔣 : Ideal (𝓞 K.K)} (S : Finset (PrimeK K)) (h : ∀ 𝔓 ∈ S, 𝔣 ≤ 𝔓.asIdeal) :
    𝔣 ≤ LemR.idl S := by
  induction S using Finset.induction_on with
  | empty => rw [idl_empty]; exact le_top
  | insert 𝔓 S hS ih =>
    rw [idl_insert hS, Ideal.mul_eq_inf_of_isCoprime (isCoprime_idl hS)]
    exact le_inf (h 𝔓 (Finset.mem_insert_self _ _))
      (ih fun 𝔔 h𝔔 => h 𝔔 (Finset.mem_insert_of_mem h𝔔))

/-- The splitting of `𝒬` at the conductor `𝔣`. -/
theorem exists_split (hSP : SplitPair K) {𝒬 : Finset (PrimeF K)}
    (h𝒬 : ∀ 𝔭 ∈ 𝒬, IsSplitPrime K 𝔭) {𝔣 : Ideal (𝓞 K.K)} (h𝔣 : 𝔣 ≠ ⊥) :
    ∃ (𝒬' : Finset (PrimeF K)) (PP : Finset (PrimeK K)), 𝒬' ⊆ 𝒬 ∧
      (∀ 𝔓 : PrimeK K, (∃ 𝔭 ∈ 𝒬', LiesOver K 𝔓 𝔭) → ¬ 𝔣 ≤ 𝔓.asIdeal) ∧
      (∀ 𝔓 : PrimeK K, (∃ 𝔭 ∈ 𝒬, LiesOver K 𝔓 𝔭) ↔ (∃ 𝔭 ∈ 𝒬', LiesOver K 𝔓 𝔭) ∨ 𝔓 ∈ PP) ∧
      (∀ 𝔓 ∈ PP, ¬ ∃ 𝔭 ∈ 𝒬', LiesOver K 𝔓 𝔭) ∧
      sieveV K 𝒬 = sieveV K 𝒬' * ∏ 𝔓 ∈ PP, (1 - 1 / wP 𝔓) ∧
      ∏ 𝔓 ∈ PP, wP 𝔓 ≤ (Ideal.absNorm 𝔣 : ℝ) ^ 2 := by
  obtain ⟨π₁, π₂, hπ⟩ := hSP
  set bad : PrimeF K → Prop := fun 𝔭 => ∃ 𝔓 : PrimeK K, LiesOver K 𝔓 𝔭 ∧ 𝔣 ≤ 𝔓.asIdeal with hbad
  set Q2 := 𝒬.filter bad with hQ2
  set Q1 := 𝒬.filter (fun 𝔭 => ¬ bad 𝔭) with hQ1
  have hQ2split : ∀ 𝔭 ∈ Q2, IsSplitPrime K 𝔭 := fun 𝔭 h => h𝒬 𝔭 (Finset.mem_filter.1 h).1
  set PP := Q2.image π₁ ∪ Q2.image π₂ with hPP
  have hmemPP : ∀ 𝔓 : PrimeK K, 𝔓 ∈ PP ↔ ∃ 𝔭 ∈ Q2, LiesOver K 𝔓 𝔭 := by
    intro 𝔓
    rw [hPP, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro (⟨𝔭, h𝔭, rfl⟩ | ⟨𝔭, h𝔭, rfl⟩)
      · exact ⟨𝔭, h𝔭, ((hπ 𝔭 (hQ2split 𝔭 h𝔭)).2.1 _).2 (Or.inl rfl)⟩
      · exact ⟨𝔭, h𝔭, ((hπ 𝔭 (hQ2split 𝔭 h𝔭)).2.1 _).2 (Or.inr rfl)⟩
    · rintro ⟨𝔭, h𝔭, hov⟩
      rcases ((hπ 𝔭 (hQ2split 𝔭 h𝔭)).2.1 _).1 hov with h | h
      · exact Or.inl ⟨𝔭, h𝔭, h.symm⟩
      · exact Or.inr ⟨𝔭, h𝔭, h.symm⟩
  have hinj : ∀ (π : PrimeF K → PrimeK K), (∀ 𝔭 ∈ Q2, LiesOver K (π 𝔭) 𝔭) →
      Set.InjOn π (Q2 : Set (PrimeF K)) := by
    intro π hov 𝔭 h𝔭 𝔭' h𝔭' h
    exact liesOver_unique (hov 𝔭 h𝔭) (h ▸ hov 𝔭' h𝔭')
  have hov1 : ∀ 𝔭 ∈ Q2, LiesOver K (π₁ 𝔭) 𝔭 := fun 𝔭 h𝔭 =>
    ((hπ 𝔭 (hQ2split 𝔭 h𝔭)).2.1 _).2 (Or.inl rfl)
  have hov2 : ∀ 𝔭 ∈ Q2, LiesOver K (π₂ 𝔭) 𝔭 := fun 𝔭 h𝔭 =>
    ((hπ 𝔭 (hQ2split 𝔭 h𝔭)).2.1 _).2 (Or.inr rfl)
  have hdisj : Disjoint (Q2.image π₁) (Q2.image π₂) := by
    rw [Finset.disjoint_left]
    intro 𝔓 h1 h2
    obtain ⟨𝔭, h𝔭, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨𝔭', h𝔭', h⟩ := Finset.mem_image.1 h2
    have : 𝔭 = 𝔭' := liesOver_unique (hov1 𝔭 h𝔭) (h ▸ hov2 𝔭' h𝔭')
    subst this
    exact (hπ 𝔭 (hQ2split 𝔭 h𝔭)).1 h.symm
  have hw1 : ∀ 𝔭 ∈ Q2, wP (π₁ 𝔭) = (qv K 𝔭 : ℝ) := fun 𝔭 h𝔭 => by
    unfold wP; rw [(hπ 𝔭 (hQ2split 𝔭 h𝔭)).2.2.1]
  have hw2 : ∀ 𝔭 ∈ Q2, wP (π₂ 𝔭) = (qv K 𝔭 : ℝ) := fun 𝔭 h𝔭 => by
    unfold wP; rw [(hπ 𝔭 (hQ2split 𝔭 h𝔭)).2.2.2]
  have hprodPP : ∀ g : ℝ → ℝ, ∏ 𝔓 ∈ PP, g (wP 𝔓) = ∏ 𝔭 ∈ Q2, g (qv K 𝔭 : ℝ) ^ 2 := by
    intro g
    rw [hPP, Finset.prod_union hdisj, Finset.prod_image (hinj π₁ hov1),
      Finset.prod_image (hinj π₂ hov2), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun 𝔭 h𝔭 => ?_
    rw [hw1 𝔭 h𝔭, hw2 𝔭 h𝔭, sq]
  refine ⟨Q1, PP, Finset.filter_subset _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rintro 𝔓 ⟨𝔭, h𝔭, hov⟩ hle
    exact (Finset.mem_filter.1 h𝔭).2 ⟨𝔓, hov, hle⟩
  · intro 𝔓
    constructor
    · rintro ⟨𝔭, h𝔭, hov⟩
      by_cases hb : bad 𝔭
      · exact Or.inr ((hmemPP 𝔓).2 ⟨𝔭, Finset.mem_filter.2 ⟨h𝔭, hb⟩, hov⟩)
      · exact Or.inl ⟨𝔭, Finset.mem_filter.2 ⟨h𝔭, hb⟩, hov⟩
    · rintro (⟨𝔭, h𝔭, hov⟩ | h)
      · exact ⟨𝔭, (Finset.mem_filter.1 h𝔭).1, hov⟩
      · obtain ⟨𝔭, h𝔭, hov⟩ := (hmemPP 𝔓).1 h
        exact ⟨𝔭, (Finset.mem_filter.1 h𝔭).1, hov⟩
  · rintro 𝔓 h ⟨𝔭', h𝔭', hov'⟩
    obtain ⟨𝔭, h𝔭, hov⟩ := (hmemPP 𝔓).1 h
    have : 𝔭 = 𝔭' := liesOver_unique hov hov'
    subst this
    exact (Finset.mem_filter.1 h𝔭').2 (Finset.mem_filter.1 h𝔭).2
  · have : ∏ 𝔓 ∈ PP, (1 - 1 / wP 𝔓) = ∏ 𝔭 ∈ Q2, (1 - 1 / (qv K 𝔭 : ℝ)) ^ 2 :=
      hprodPP fun w => 1 - 1 / w
    rw [this]
    unfold sieveV
    rw [hQ1, hQ2, mul_comm]
    exact (Finset.prod_filter_mul_prod_filter_not 𝒬 bad _).symm
  · -- the norms
    have : ∏ 𝔓 ∈ PP, wP 𝔓 = ∏ 𝔭 ∈ Q2, (qv K 𝔭 : ℝ) ^ 2 := hprodPP fun w => w
    rw [this, Finset.prod_pow]
    have hch : ∀ 𝔭 : PrimeF K, ∃ 𝔓 : PrimeK K, 𝔭 ∈ Q2 → LiesOver K 𝔓 𝔭 ∧ 𝔣 ≤ 𝔓.asIdeal := by
      intro 𝔭
      by_cases h : 𝔭 ∈ Q2
      · obtain ⟨𝔓, h1, h2⟩ := (Finset.mem_filter.1 h).2
        exact ⟨𝔓, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨π₁ 𝔭, fun h' => absurd h' h⟩
    choose Pf hPf using hch
    have hPfw : ∀ 𝔭 ∈ Q2, wP (Pf 𝔭) = (qv K 𝔭 : ℝ) := by
      intro 𝔭 h𝔭
      rcases ((hπ 𝔭 (hQ2split 𝔭 h𝔭)).2.1 _).1 (hPf 𝔭 h𝔭).1 with h | h
      · rw [h, hw1 𝔭 h𝔭]
      · rw [h, hw2 𝔭 h𝔭]
    have h1 : ∏ 𝔭 ∈ Q2, (qv K 𝔭 : ℝ) = (Ideal.absNorm (LemR.idl (Q2.image Pf)) : ℝ) := by
      rw [absNorm_idl', Finset.prod_image (hinj Pf fun 𝔭 h𝔭 => (hPf 𝔭 h𝔭).1)]
      exact Finset.prod_congr rfl fun 𝔭 h𝔭 => (hPfw 𝔭 h𝔭).symm
    have h2 : 𝔣 ≤ LemR.idl (Q2.image Pf) := le_idl _ fun 𝔓 h𝔓 => by
      obtain ⟨𝔭, h𝔭, rfl⟩ := Finset.mem_image.1 h𝔓
      exact (hPf 𝔭 h𝔭).2
    have h3 : Ideal.absNorm (LemR.idl (Q2.image Pf)) ≤ Ideal.absNorm 𝔣 :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => h𝔣 (Ideal.absNorm_eq_zero_iff.1 h0))
        (Ideal.absNorm_dvd_absNorm_of_le h2)
    rw [h1]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h3) 2

/-! ## The indicator of the classes `ℛ` -/

/-- `∑_{S ⊆ 𝔓𝔓} (-1)^{|S|} 1_{(∏S)𝔞}(y)`. -/
def indR (𝔞 : FI) (PP : Finset (PrimeK K)) (y : K.K) : ℝ :=
  ∑ S ∈ PP.powerset, if y ∈ ((LemR.idl S : Ideal (𝓞 K.K)) : FI) * 𝔞 then (-1 : ℝ) ^ S.card else 0

theorem indR_eq {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (PP : Finset (PrimeK K)) {y : K.K} (hy : y ∈ 𝔞) :
    indR 𝔞 PP y = if ∀ 𝔓 ∈ PP, y ∉ ((𝔓.asIdeal : Ideal (𝓞 K.K)) : FI) * 𝔞 then 1 else 0 := by
  have h1 : (if ∀ 𝔓 ∈ PP, y ∉ ((𝔓.asIdeal : Ideal (𝓞 K.K)) : FI) * 𝔞 then (1 : ℝ) else 0)
      = ∏ 𝔓 ∈ PP, (-(if y ∈ ((𝔓.asIdeal : Ideal (𝓞 K.K)) : FI) * 𝔞 then (1 : ℝ) else 0) + 1) := by
    have : ∀ 𝔓 : PrimeK K, (-(if y ∈ ((𝔓.asIdeal : Ideal (𝓞 K.K)) : FI) * 𝔞 then (1 : ℝ) else 0) + 1)
        = if y ∉ ((𝔓.asIdeal : Ideal (𝓞 K.K)) : FI) * 𝔞 then 1 else 0 := by
      intro 𝔓; split_ifs <;> simp_all
    simp only [this]
    rw [Finset.prod_ite_zero, Finset.prod_const_one]
  rw [h1, Finset.prod_add]
  unfold indR
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg, mem_idl_mul h𝔞 hy S]
  have : ∏ 𝔓 ∈ S, (if y ∈ ((𝔓.asIdeal : Ideal (𝓞 K.K)) : FI) * 𝔞 then (1 : ℝ) else 0)
      = if ∀ 𝔓 ∈ S, y ∈ ((𝔓.asIdeal : Ideal (𝓞 K.K)) : FI) * 𝔞 then 1 else 0 := by
    rw [Finset.prod_ite_zero, Finset.prod_const_one]
  rw [this]
  split_ifs <;> simp

theorem indR_mem {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (PP : Finset (PrimeK K)) {y : K.K} (hy : y ∈ 𝔞) :
    0 ≤ indR 𝔞 PP y ∧ indR 𝔞 PP y ≤ 1 := by
  rw [indR_eq h𝔞 PP hy]
  split_ifs <;> simp

/-- `ρ_𝒬(y) = ρ_{𝒬'}(y) 1_ℛ(y)` for `y ∈ 𝔞`. -/
theorem sieveInd_eq_mul {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) {𝒬 𝒬' : Finset (PrimeF K)}
    {PP : Finset (PrimeK K)}
    (h : ∀ 𝔓 : PrimeK K, (∃ 𝔭 ∈ 𝒬, LiesOver K 𝔓 𝔭) ↔ (∃ 𝔭 ∈ 𝒬', LiesOver K 𝔓 𝔭) ∨ 𝔓 ∈ PP)
    {y : K.K} (hy : y ∈ 𝔞) :
    sieveInd K 𝔞 𝒬 y = sieveInd K 𝔞 𝒬' y * indR 𝔞 PP y := by
  rw [indR_eq h𝔞 PP hy]
  unfold sieveInd
  by_cases h1 : y ≠ 0 ∧ ∀ 𝔓 : PrimeK K, (∃ 𝔭 ∈ 𝒬, LiesOver K 𝔓 𝔭) →
      y ∉ ((𝔓.asIdeal : Ideal (𝓞 K.K)) : FI) * 𝔞
  · rw [if_pos h1, if_pos ⟨h1.1, fun 𝔓 h𝔓 => h1.2 𝔓 ((h 𝔓).2 (Or.inl h𝔓))⟩,
      if_pos fun 𝔓 h𝔓 => h1.2 𝔓 ((h 𝔓).2 (Or.inr h𝔓)), mul_one]
  · rw [if_neg h1]
    by_cases h2 : y ≠ 0 ∧ ∀ 𝔓 : PrimeK K, (∃ 𝔭 ∈ 𝒬', LiesOver K 𝔓 𝔭) →
        y ∉ ((𝔓.asIdeal : Ideal (𝓞 K.K)) : FI) * 𝔞
    · rw [if_pos h2, one_mul, if_neg]
      intro h3
      apply h1
      refine ⟨h2.1, fun 𝔓 h𝔓 => ?_⟩
      rcases (h 𝔓).1 h𝔓 with h4 | h4
      · exact h2.2 𝔓 h4
      · exact h3 𝔓 h4
    · rw [if_neg h2, zero_mul]

end

end CaseII
end PartIV
end ArithmeticRigidity
