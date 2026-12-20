/-
# Part IV: the norm Kneser inequality at finite level, local step (Lemma `cm:lem:local`(c))

Paper: `hexagon/part3.tex`, Lemma `cm:lem:local`(c) = Lemma `ds:lem:L` "with the same
substitutions". This file gives the two abstract forms of the two-set inequality for a
`NormFactor` and the local hypotheses to which `LocalTwoSet K` (`NKLevelChain.lean`) reduces:

* `twoSet_of_fibre`: inert and ramified case of `ds:lem:L`, from a bound for the fibres of `N`;
* `twoSet_of_split`: split case, from `split_card` of Part II (any finite ring with total
  divisibility);
* `quot_pow_chain`: `A / P^k` has total divisibility (`A` Dedekind, `P` a nonzero prime);
* `SplitStructure K 𝔭 k`, `FibreBound K 𝔭 k d`: the two local statements;
* `localTwoSet_of`: `LocalTwoSet K` from `SplitStructure` at the split primes and `FibreBound`
  (with `d = localDensity K 𝔭`) at the others.

`SplitStructure` is proved in `NKLevelSplit.lean`; `FibreBound` is reduced to the fibre over `1`
in `NKLevelFibre.lean`. No `sorry`, no axioms beyond the three standard ones.
-/
import ArithmeticRigidity.PartIV.NKLevelChain

open NumberField Finset

namespace ArithmeticRigidity
namespace PartIV
namespace NKLevel

open PartIII PartII.NormKneser

noncomputable section

attribute [local instance] numberField_K numberField_F

/-! ## Two abstract criteria for the two-set inequality -/

/-- Lemma `ds:lem:L`, inert and ramified case, abstractly: if all classes have the same weight
`c` and every fibre of `N` has at most `c · #Λ` elements (the image of Haar measure under `N` is
at most `ν`), then the two-set inequality holds. -/
theorem twoSet_of_fibre (F : NormFactor) (c : ℝ) (hw : ∀ s, F.w s = c)
    (hf : ∀ s, ((univ.filter fun z => F.N z = s).card : ℝ) ≤ c * Fintype.card F.Λ) :
    F.TwoSet := by
  classical
  intro X Y hX hY
  obtain ⟨y0, hy0⟩ := hY
  refine le_trans (min_le_left _ _) ?_
  set E : Finset F.T := X.image fun x => F.N (x - y0) with hE
  have hsub : E ⊆ F.normDiff X Y := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    exact NormFactor.mem_normDiff.mpr ⟨x, hx, y0, hy0, rfl⟩
  refine le_trans ?_ (NormFactor.nu_mono hsub)
  have hΛ : (0 : ℝ) < Fintype.card F.Λ := by exact_mod_cast Fintype.card_pos
  have hcard : (X.card : ℝ) ≤ E.card * (c * Fintype.card F.Λ) := by
    have h1 : X.card = ∑ t ∈ E, (X.filter fun x => F.N (x - y0) = t).card :=
      Finset.card_eq_sum_card_image _ _
    have h2 : ∀ t ∈ E, ((X.filter fun x => F.N (x - y0) = t).card : ℝ) ≤ c * Fintype.card F.Λ := by
      intro t _
      refine le_trans ?_ (hf t)
      norm_cast
      refine Finset.card_le_card_of_injOn (fun x => x - y0) ?_ ?_
      · intro x hx
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
        simp [hx.2]
      · intro a _ b _ h
        exact sub_left_injective h
    rw [h1]
    push_cast
    calc ∑ t ∈ E, ((X.filter fun x => F.N (x - y0) = t).card : ℝ)
        ≤ ∑ _t ∈ E, c * Fintype.card F.Λ := Finset.sum_le_sum h2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  unfold NormFactor.haar NormFactor.nu
  rw [Finset.sum_congr rfl fun s _ => hw s, Finset.sum_const, nsmul_eq_mul, div_le_iff₀ hΛ]
  linarith

/-- Lemma `ds:lem:L`, split case, abstractly: if `Λ ≅ R × R` additively, `T ≅ R`, `R` a finite
ring whose divisibility relation is total, `N(x, y) = xy`, and every class has weight `1 / #R`,
then the two-set inequality holds (`split_card` of Part II). -/
theorem twoSet_of_split (F : NormFactor) {R : Type} [CommRing R] [Fintype R] [DecidableEq R]
    (hchain : ∀ a b : R, a ∣ b ∨ b ∣ a) (e : F.Λ ≃+ R × R) (eT : F.T ≃ R)
    (hN : ∀ z, eT (F.N z) = (e z).1 * (e z).2) (hw : ∀ s, F.w s = 1 / Fintype.card R) :
    F.TwoSet := by
  classical
  intro X Y hX hY
  have key := split_card hchain (X.image e) (Y.image e) (hX.image _) (hY.image _)
  rw [Finset.card_image_of_injective _ e.injective, Finset.card_image_of_injective _ e.injective]
    at key
  have hE : mulDiff (X.image e) (Y.image e) = (F.normDiff X Y).image eT := by
    ext t
    simp only [mulDiff, NormFactor.normDiff, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨x, hx, hxa⟩, ⟨y, hy, hyb⟩⟩, rfl⟩
      refine ⟨F.N (x - y), ⟨(x, y), ⟨hx, hy⟩, rfl⟩, ?_⟩
      rw [hN, map_sub]
      simp only at hxa hyb
      subst hxa; subst hyb; rfl
    · rintro ⟨s, ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, rfl⟩
      refine ⟨(e x, e y), ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, ?_⟩
      rw [hN, map_sub]; rfl
  rw [hE, Finset.card_image_of_injective _ eT.injective] at key
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hΛ : (Fintype.card F.Λ : ℝ) = Fintype.card R * Fintype.card R := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_prod]; push_cast; ring
  have key' : (min X.card Y.card : ℝ) ≤ Fintype.card R * (F.normDiff X Y).card := by
    exact_mod_cast key
  have hmin : min (F.haar X) (F.haar Y)
      = (min X.card Y.card : ℝ) / (Fintype.card R * Fintype.card R) := by
    simp only [NormFactor.haar, hΛ]
    rw [min_div_div_right (by positivity)]
  unfold NormFactor.nu
  rw [hmin, Finset.sum_congr rfl fun s _ => hw s, Finset.sum_const, nsmul_eq_mul,
    div_le_iff₀ (by positivity)]
  have : ((F.normDiff X Y).card : ℝ) * (1 / Fintype.card R) * (Fintype.card R * Fintype.card R)
      = Fintype.card R * (F.normDiff X Y).card := by
    field_simp
  rw [this]
  exact key'


/-! ## The chain ring `𝒪_F / 𝔭^k` -/

/-- Divisibility is total in `A / P^k`, `P` a nonzero prime of a Dedekind domain. -/
theorem quot_pow_chain {A : Type*} [CommRing A] [IsDedekindDomain A]
    (P : IsDedekindDomain.HeightOneSpectrum A) (k : ℕ) (a b : A ⧸ P.asIdeal ^ k) :
    a ∣ b ∨ b ∣ a := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hpow : ∀ z : A, ∃ i ≤ k, Ideal.span {z} ⊔ P.asIdeal ^ k = P.asIdeal ^ i := by
    intro z
    have h1 : Ideal.span {z} ⊔ P.asIdeal ^ k ∣ P.asIdeal ^ k := Ideal.dvd_iff_le.2 le_sup_right
    obtain ⟨i, hi, hass⟩ := (dvd_prime_pow P.prime k).1 h1
    exact ⟨i, hi, associated_iff_eq.1 hass⟩
  have main : ∀ x y : A, ∀ i j : ℕ, i ≤ j → Ideal.span {x} ⊔ P.asIdeal ^ k = P.asIdeal ^ i →
      Ideal.span {y} ⊔ P.asIdeal ^ k = P.asIdeal ^ j →
      (Ideal.Quotient.mk (P.asIdeal ^ k) x) ∣ (Ideal.Quotient.mk (P.asIdeal ^ k) y) := by
    intro x y i j hij hx hy
    have hy' : y ∈ Ideal.span {x} ⊔ P.asIdeal ^ k := by
      rw [hx]
      apply Ideal.pow_le_pow_right hij
      rw [← hy]
      exact Ideal.mem_sup_left (Ideal.subset_span rfl)
    obtain ⟨r, m, hm, hrm⟩ := Ideal.mem_span_singleton_sup.1 hy'
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    rw [← map_mul, Ideal.Quotient.eq, ← hrm]
    have : r * x + m - x * r = m := by ring
    rw [this]; exact hm
  obtain ⟨i, _, hi⟩ := hpow x
  obtain ⟨j, _, hj⟩ := hpow y
  rcases le_total i j with h | h
  · exact Or.inl (main x y i j h hi hj)
  · exact Or.inr (main y x j i h hj hi)

/-! ## The local hypotheses -/

/-- **Split structure** at `𝔭^k`: `𝒪_K / 𝔭^k 𝒪_K ≅ 𝒪_F/𝔭^k × 𝒪_F/𝔭^k` (as additive groups), the
norm being the product of the two coordinates (Definition `cm:def:local`, `v` split). -/
def SplitStructure (K : CField) (𝔭 : PrimeF K) (k : ℕ) : Prop :=
  ∃ e : (𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K)) ≃+ (𝓞 K.F ⧸ 𝔭.asIdeal ^ k) × (𝓞 K.F ⧸ 𝔭.asIdeal ^ k),
    ∀ z, normModI K (𝔭.asIdeal ^ k) z = (e z).1 * (e z).2

/-- **Fibre bound** at `𝔭^k` with density `d` (Lemma `cm:lem:local`(b) at finite level: the image
under `N` of the Haar measure of `𝒪_{K,v}` is at most `𝗇_v`): every fibre of
`N : 𝒪_K / 𝔭^k 𝒪_K → 𝒪_F / 𝔭^k` has at most `#(𝒪_K / 𝔭^k 𝒪_K) / (d · #(𝒪_F / 𝔭^k))` elements. -/
def FibreBound (K : CField) (𝔭 : PrimeF K) (k : ℕ) (d : ℝ) : Prop :=
  ∀ s : 𝓞 K.F ⧸ 𝔭.asIdeal ^ k,
    (Nat.card {z : 𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K) // normModI K (𝔭.asIdeal ^ k) z = s} : ℝ)
      * (d * Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal ^ k))
      ≤ Nat.card (𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K))

theorem twoSet_of_splitStructure (K : CField) (𝔭 : PrimeF K) (k : ℕ)
    (h : SplitStructure K 𝔭 k) :
    (idealFactor K (𝔭.asIdeal ^ k) (pow_ne_zero _ 𝔭.ne_bot) 1).TwoSet := by
  classical
  obtain ⟨e, he⟩ := h
  have hfF := finite_quotF K (pow_ne_zero k 𝔭.ne_bot)
  let _ : Fintype (𝓞 K.F ⧸ 𝔭.asIdeal ^ k) := Fintype.ofFinite _
  refine twoSet_of_split (idealFactor K (𝔭.asIdeal ^ k) (pow_ne_zero _ 𝔭.ne_bot) 1)
    (R := 𝓞 K.F ⧸ 𝔭.asIdeal ^ k) (quot_pow_chain 𝔭 k) e (Equiv.refl _) he ?_
  intro s
  show 1 / (|(1 : ℝ)| * (Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal ^ k) : ℝ)) = _
  rw [abs_one, one_mul, Nat.card_eq_fintype_card]

theorem twoSet_of_fibreBound (K : CField) (𝔭 : PrimeF K) (k : ℕ) (d : ℝ) (hd : 0 < d)
    (h : FibreBound K 𝔭 k d) :
    (idealFactor K (𝔭.asIdeal ^ k) (pow_ne_zero _ 𝔭.ne_bot) d).TwoSet := by
  classical
  have hfF := finite_quotF K (pow_ne_zero k 𝔭.ne_bot)
  have hfK := finite_quotK K (pow_ne_zero k 𝔭.ne_bot)
  let _ : Fintype (𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K)) := Fintype.ofFinite _
  have hT : (0 : ℝ) < Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal ^ k) := by exact_mod_cast Nat.card_pos
  refine twoSet_of_fibre _ (1 / (|d| * Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal ^ k))) (fun s => rfl) ?_
  intro s
  change 𝓞 K.F ⧸ 𝔭.asIdeal ^ k at s
  have h1 := h s
  have h2 : ((univ.filter fun z => (idealFactor K (𝔭.asIdeal ^ k) (pow_ne_zero _ 𝔭.ne_bot) d).N z
      = s).card : ℝ) = (Nat.card {z : 𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K) //
        normModI K (𝔭.asIdeal ^ k) z = s} : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  have h3 : (Fintype.card (idealFactor K (𝔭.asIdeal ^ k) (pow_ne_zero _ 𝔭.ne_bot) d).Λ : ℝ)
      = Nat.card (𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K)) := by
    rw [Nat.card_eq_fintype_card]; rfl
  have goal' : (Nat.card {z : 𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K) //
        normModI K (𝔭.asIdeal ^ k) z = s} : ℝ)
      ≤ 1 / (|d| * Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal ^ k))
        * Nat.card (𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K)) := by
    rw [abs_of_pos hd, one_div, inv_mul_eq_div, le_div_iff₀ (mul_pos hd hT)]
    exact h1
  exact (h2.trans_le goal').trans
    (congrArg (fun t : ℝ => 1 / (|d| * Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal ^ k)) * t) h3).symm.le

theorem localDensity_pos (K : CField) (𝔭 : PrimeF K) : 0 < localDensity K 𝔭 := by
  have hq : (0 : ℝ) < qv K 𝔭 := by
    have : qv K 𝔭 ≠ 0 := by
      rw [qv, Ne, Ideal.absNorm_eq_zero_iff]; exact 𝔭.ne_bot
    exact_mod_cast Nat.pos_of_ne_zero this
  unfold localDensity
  split <;> positivity

/-- **The local step**: Lemma `cm:lem:local`(c) at finite level from the split structure at the
split primes and the fibre bound (Lemma `cm:lem:local`(b)) at the other primes. -/
theorem localTwoSet_of (K : CField)
    (hs : ∀ (𝔭 : PrimeF K) (k : ℕ), 0 < k → kindOf K 𝔭 = .split → SplitStructure K 𝔭 k)
    (hf : ∀ (𝔭 : PrimeF K) (k : ℕ), 0 < k → kindOf K 𝔭 ≠ .split →
      FibreBound K 𝔭 k (localDensity K 𝔭)) : LocalTwoSet K := by
  intro 𝔭 k hk
  by_cases h : kindOf K 𝔭 = .split
  · have hd : localDensity K 𝔭 = 1 := by simp [localDensity, h]
    rw [hd]
    exact twoSet_of_splitStructure K 𝔭 k (hs 𝔭 k hk h)
  · exact twoSet_of_fibreBound K 𝔭 k _ (localDensity_pos K 𝔭) (hf 𝔭 k hk h)

end

end NKLevel
end PartIV
end ArithmeticRigidity
