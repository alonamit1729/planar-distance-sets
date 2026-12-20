/-
# Part IV, Proposition `nc:prop:limit`: preparations for Steps 2 and 3

Paper: `hexagon/part4.tex`, Section `nc:sec:proof`, subsection "The limit theorem"
(lines 2819-2984). This file has the pieces of Steps 0, 2 and 3 that do not involve the
sequence: all of it is proved (no `sorry`, no axiom beyond `propext`, `Classical.choice`,
`Quot.sound`).

* `normAtPlace_normInf_le`: `|𝐍(w)_ρ| ≤ c²` for `w ∈ 𝔅_c`.
* `Psi_eq_zero`: `Ψ_H(t, δ) = 0` if `H` vanishes outside `𝔅_c × 𝔞̂` and `|t_ρ| > c²` at some
  place (Step 0: "`Ψ_H(t, δ) = 0` unless `t ∈ 𝔗_4`").
* `Vset`, `typeMeasure_PsiPos_le`: Step 2, `{Ψ_H > 0}` is, up to a null set, the increasing
  union of the sets `V(c₀, η₀)` (`nc:eq:c0`).
* `Aset`, `isOpen_Aset`: the conditions on `t` in the definition of `V_k^∘` are open.
* `fibre_sum_lower`: Step 3, third item: from `nc:eq:transfer`,
  `∑_{d ∈ Φ_ν} (F * F̃)(d) ≥ W ∑_{d ∈ Φ_ν} H_k(d/R, d) - W ε' #(Φ_ν ∩ 𝔅(3R))`.
* `markov_count`: Step 3, second item (Markov's inequality for `e_ν`), and the inclusion of the
  norms of the right type in the squared distances and the two exceptional sets.
-/
import ArithmeticRigidity.PartIV.GeoStep0
import ArithmeticRigidity.PartIV.FibSection
import ArithmeticRigidity.PartIV.EQLemmaT
import ArithmeticRigidity.PartIV.SieveFirst

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Lim

open PartIII PartII.Fibres

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## Step 0: `Ψ_H` vanishes far out -/

variable {K} in
/-- `|𝐍(w)_ρ| ≤ c²` for `w ∈ 𝔅_c`. -/
theorem normAtPlace_normInf_le {w : mixedSpace K.K} {c : ℝ} (hc : 0 ≤ c) (hw : w ∈ boxC K c)
    (ρ : InfinitePlace K.F) : normAtPlace ρ (normInf K w) ≤ c ^ 2 := by
  have h := FibM.norm_ppE K w (extEmb K ρ.embedding)
  rw [extEmb_comp, mk_embedding] at h
  rw [← h]
  unfold FibM.ppE
  rw [norm_mul, norm_evalAt, norm_evalAt, sq]
  exact mul_le_mul (hw _) (hw _) (normAtPlace_nonneg _ _) hc

variable {K 𝔞} in
/-- `Ψ_H(t, δ) = 0` if `H` vanishes outside `𝔅_c × 𝔞̂` and `|t_ρ| > c²` at some place `ρ`
(the measure `σ_{t,δ}` is carried by the fibre of `𝐍` over `(t, δ)`). -/
theorem Psi_eq_zero {H : G K 𝔞 → ℝ} {c : ℝ} (hc : 0 ≤ c) (hs : SuppInBox K 𝔞 c H)
    {x : mixedSpace K.F × NHat K 𝔞} (hx : x.1 ∈ FRbullet K) {ρ : InfinitePlace K.F}
    (hρ : c ^ 2 < normAtPlace ρ x.1) : Psi K 𝔞 H x = 0 := by
  unfold Psi
  apply integral_eq_zero_of_ae
  have hnull : sigma K 𝔞 x ({w | normInf K w ≠ x.1} ×ˢ (Set.univ : Set (AHat K 𝔞))) = 0 := by
    unfold sigma
    rw [Measure.prod_prod, FibM.sigmaInf_compl hx, zero_mul]
  have hsub : {y : G K 𝔞 | ¬ H y = (0 : G K 𝔞 → ℝ) y}
      ⊆ {w | normInf K w ≠ x.1} ×ˢ (Set.univ : Set (AHat K 𝔞)) := by
    intro y hy
    refine ⟨fun hN => hy (hs y fun hb => ?_), trivial⟩
    have := normAtPlace_normInf_le hc hb ρ
    have hN' : normInf K y.1 = x.1 := hN
    rw [hN'] at this
    linarith
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null hsub hnull

/-! ## Step 2: the sets `V(c₀, η₀)` -/

/-- `V(c₀, η₀) = {(t, δ) ∈ 𝒟_Ψ : Ψ_H > 3c₀, |t_ρ| ≥ 2η₀ at the places that are not Euclidean}`,
with `t ∈ F_ℝ^∘` (this excludes a null set, as in Step 3 of the paper). -/
def Vset (H : G K 𝔞 → ℝ) (c₀ η : ℝ) : Set (mixedSpace K.F × NHat K 𝔞) :=
  {x | x ∈ typeDomain K 𝔞 ∧ x.1 ∈ FRopen K ∧ 3 * c₀ < Psi K 𝔞 H x ∧
    ∀ ρ : InfinitePlace K.F, ¬ IsEuclidean K ρ → 2 * η ≤ normAtPlace ρ x.1}

variable {K 𝔞} in
theorem Vset_mono (H : G K 𝔞 → ℝ) {c₀ c₀' η η' : ℝ} (hc : c₀' ≤ c₀) (hη : η' ≤ η) :
    Vset K 𝔞 H c₀ η ⊆ Vset K 𝔞 H c₀' η' := by
  rintro x ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, by linarith, fun ρ hρ => by linarith [h4 ρ hρ]⟩

variable {K} in
theorem FRopen_of_bullet {t : mixedSpace K.F} (ht : t ∈ FRbullet K)
    (h0 : ∀ ρ : InfinitePlace K.F, normAtPlace ρ t ≠ 0) : t ∈ FRopen K := by
  refine ⟨fun ρ h => lt_of_le_of_ne (ht.1 ρ h) fun h' => ?_, ht.2⟩
  apply h0 ρ
  rw [normAtPlace_apply_of_isReal h.1, ← h', norm_zero]

variable {K} in
theorem FRopen_subset_bullet {t : mixedSpace K.F} (ht : t ∈ FRopen K) : t ∈ FRbullet K :=
  ⟨fun ρ h => (ht.1 ρ h).le, ht.2⟩

/-- **Step 2** (`nc:eq:c0`): `{Ψ_H > 0}` is, up to a null set, the increasing union of the sets
`V(c₀, η₀)`, `c₀ = η₀ = 1/(n+2)`. -/
theorem typeMeasure_PsiPos_le (H : G K 𝔞 → ℝ) :
    typeMeasure K 𝔞 (PsiPos K 𝔞 H 0)
      ≤ ⨆ n : ℕ, typeMeasure K 𝔞 (Vset K 𝔞 H (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2))) := by
  have hmono : Monotone fun n : ℕ => Vset K 𝔞 H (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2)) := by
    intro n m hnm
    have h : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      linarith
    exact Vset_mono H h h
  have hsub : PsiPos K 𝔞 H 0 ⊆
      {x : mixedSpace K.F × NHat K 𝔞 | ∃ ρ : InfinitePlace K.F, normAtPlace ρ x.1 = 0} ∪
        ⋃ n : ℕ, Vset K 𝔞 H (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2)) := by
    rintro x ⟨hxd, hpos⟩
    by_cases h0 : ∃ ρ : InfinitePlace K.F, normAtPlace ρ x.1 = 0
    · exact Or.inl h0
    push Not at h0
    right
    have hpos' : ∀ ρ : InfinitePlace K.F, 0 < normAtPlace ρ x.1 := fun ρ =>
      lt_of_le_of_ne (normAtPlace_nonneg _ _) (Ne.symm (h0 ρ))
    set m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun ρ : InfinitePlace K.F =>
      normAtPlace ρ x.1 with hm
    have hmpos : 0 < m := by
      rw [hm, Finset.lt_inf'_iff]
      exact fun ρ _ => hpos' ρ
    have hmle : ∀ ρ : InfinitePlace K.F, m ≤ normAtPlace ρ x.1 := fun ρ =>
      Finset.inf'_le _ (Finset.mem_univ ρ)
    obtain ⟨n, hn⟩ := exists_nat_gt (max (3 / Psi K 𝔞 H x) (2 / m))
    have hn1 : 3 / Psi K 𝔞 H x < (n : ℝ) + 2 := by
      have := le_max_left (3 / Psi K 𝔞 H x) (2 / m); linarith
    have hn2 : 2 / m < (n : ℝ) + 2 := by
      have := le_max_right (3 / Psi K 𝔞 H x) (2 / m); linarith
    have hnpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine Set.mem_iUnion.2 ⟨n, hxd, FRopen_of_bullet hxd.1 h0, ?_, fun ρ _ => ?_⟩
    · rw [div_lt_iff₀ hpos] at hn1
      rw [mul_one_div, div_lt_iff₀ hnpos]
      linarith
    · rw [div_lt_iff₀ hmpos] at hn2
      rw [mul_one_div, div_le_iff₀ hnpos]
      have := hmle ρ
      nlinarith
  calc typeMeasure K 𝔞 (PsiPos K 𝔞 H 0)
      ≤ typeMeasure K 𝔞 ({x : mixedSpace K.F × NHat K 𝔞 |
          ∃ ρ : InfinitePlace K.F, normAtPlace ρ x.1 = 0} ∪
          ⋃ n : ℕ, Vset K 𝔞 H (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2))) := measure_mono hsub
    _ ≤ typeMeasure K 𝔞 {x : mixedSpace K.F × NHat K 𝔞 |
          ∃ ρ : InfinitePlace K.F, normAtPlace ρ x.1 = 0} +
        typeMeasure K 𝔞 (⋃ n : ℕ, Vset K 𝔞 H (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2))) :=
        measure_union_le _ _
    _ = ⨆ n : ℕ, typeMeasure K 𝔞 (Vset K 𝔞 H (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2))) := by
        rw [FibN.typeMeasure_zero_infinite, zero_add, hmono.measure_iUnion]

/-! ## The open conditions on `t` in `V_k^∘` -/

/-- `{t ∈ F_ℝ^∘ : |t_ρ| < 5 for all ρ, |t_ρ| > η₀ at the places that are not Euclidean}`. -/
def Aset (η₀ : ℝ) : Set (mixedSpace K.F) :=
  {t | t ∈ FRopen K ∧ (∀ ρ : InfinitePlace K.F, normAtPlace ρ t < 5) ∧
    ∀ ρ : InfinitePlace K.F, ¬ IsEuclidean K ρ → η₀ < normAtPlace ρ t}

theorem isOpen_FRopen : IsOpen (FRopen K) := by
  have h1 : IsOpen {t : mixedSpace K.F |
      ∀ (ρ : InfinitePlace K.F) (h : IsEuclidean K ρ), 0 < t.1 ⟨ρ, h.1⟩} := by
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun ρ => isOpen_iInter_of_finite fun h => ?_
    exact isOpen_lt continuous_const ((continuous_apply _).comp continuous_fst)
  have h2 : IsOpen {t : mixedSpace K.F |
      ∀ ρ : InfinitePlace K.F, ¬ IsEuclidean K ρ → normAtPlace ρ t ≠ 0} := by
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun ρ => isOpen_iInter_of_finite fun h => ?_
    exact isOpen_ne_fun (continuous_normAtPlace ρ) continuous_const
  exact h1.inter h2

theorem isOpen_Aset (η₀ : ℝ) : IsOpen (Aset K η₀) := by
  have h1 : IsOpen {t : mixedSpace K.F | ∀ ρ : InfinitePlace K.F, normAtPlace ρ t < 5} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun ρ => isOpen_lt (continuous_normAtPlace ρ) continuous_const
  have h2 : IsOpen {t : mixedSpace K.F |
      ∀ ρ : InfinitePlace K.F, ¬ IsEuclidean K ρ → η₀ < normAtPlace ρ t} := by
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun ρ => isOpen_iInter_of_finite fun h => ?_
    exact isOpen_lt continuous_const (continuous_normAtPlace ρ)
  exact (isOpen_FRopen K).inter (h1.inter h2)

variable {K} in
/-- A type in `Aset η₀` lies in `𝔗_9^{η₀}`. -/
theorem Aset_subset_typeBoxAway {η₀ : ℝ} {t : mixedSpace K.F} (ht : t ∈ Aset K η₀) :
    t ∈ typeBoxAway K 9 η₀ :=
  ⟨⟨fun ρ => by linarith [ht.2.1 ρ], fun ρ h => (ht.1.1 ρ h).le⟩, fun ρ h => (ht.2.2 ρ h).le⟩

/-! ## Step 3: the fibre sums -/

variable {K 𝔞} in
theorem divR_mem_boxC {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) {c : ℝ} {x : mixedSpace K.K} :
    divR K R x ∈ boxC K c ↔ x ∈ box K fun σ => c * R σ := by
  constructor
  · intro h w
    have := h w
    rwa [Geo.normAtPlace_divR hR, div_le_iff₀ (hR.1 _)] at this
  · intro h w
    rw [Geo.normAtPlace_divR hR, div_le_iff₀ (hR.1 _)]
    exact h w

variable {K 𝔞} in
/-- **Step 3, third item**: from `nc:eq:transfer` (accuracy `ε'`),
`∑_{d ∈ Φ_ν} (F_μ * F̃_μ)(d) ≥ W ∑_{d ∈ Φ_ν} H'(d/R, d) - W ε' #(Φ_ν ∩ 𝔅(3R))`.
Both functions vanish for `d ∉ 𝔅(3R)`. -/
theorem fibre_sum_lower {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) {S : Finset K.K}
    {μ : K.K →₀ ℝ} (hS : (S : Set K.K) ⊆ modelSetK K 𝔞 R)
    (hμs : ∀ u ∈ μ.support, u ∈ modelSetK K 𝔞 fun σ => R σ / 2)
    {H' : G K 𝔞 → ℝ} (hsupp : SuppInBox K 𝔞 3 H') {W ε' : ℝ} (hW : 0 < W)
    (htr : ∀ d : 𝔞, |W⁻¹ * smoothConv K S μ d - H' (emb K 𝔞 R d)| ≤ ε') (ν : K.F) :
    W * (∑ᶠ d ∈ {d : 𝔞 | (d : K.K) ∈ fibre K 𝔞 ν}, H' (emb K 𝔞 R d))
        - W * ε' * (fibreIn K 𝔞 R 3 ν).ncard
      ≤ ∑ᶠ d ∈ fibre K 𝔞 ν, smoothConv K S μ d := by
  set g : K.K → ℝ := fun d => if h : d ∈ 𝔞 then H' (emb K 𝔞 R ⟨d, h⟩) else 0 with hg
  have himg : (fun d : 𝔞 => (d : K.K)) '' {d : 𝔞 | (d : K.K) ∈ fibre K 𝔞 ν} = fibre K 𝔞 ν := by
    ext d
    constructor
    · rintro ⟨d', hd', rfl⟩; exact hd'
    · intro hd; exact ⟨⟨d, hd.1⟩, hd, rfl⟩
  have h1 : ∑ᶠ d ∈ {d : 𝔞 | (d : K.K) ∈ fibre K 𝔞 ν}, H' (emb K 𝔞 R d)
      = ∑ᶠ d ∈ fibre K 𝔞 ν, g d := by
    have h0 : ∑ᶠ d ∈ fibre K 𝔞 ν, g d
        = ∑ᶠ d ∈ (fun d : 𝔞 => (d : K.K)) '' {d : 𝔞 | (d : K.K) ∈ fibre K 𝔞 ν}, g d := by
      rw [himg]
    rw [h0, finsum_mem_image (Subtype.val_injective.injOn)]
    refine finsum_congr fun d => finsum_congr fun _ => ?_
    have hd : (d : K.K) ∈ 𝔞 := d.2
    simp only [hg, hd, ↓reduceDIte]
  have hFib : fibreIn K 𝔞 R 3 ν = ↑(Sieve.Fib K 𝔞 R ν) := Sieve.fibreIn_eq ν
  have h2 : ∑ᶠ d ∈ fibre K 𝔞 ν, g d = ∑ d ∈ Sieve.Fib K 𝔞 R ν, g d := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext d
    constructor
    · rintro ⟨hd, hne⟩
      refine ⟨?_, hne⟩
      rw [← hFib]
      refine ⟨hd, ?_⟩
      by_contra hb
      apply hne
      simp only [hg, hd.1, ↓reduceDIte]
      apply hsupp
      show ¬ divR K R (mixedEmbedding K.K d) ∈ boxC K 3
      rwa [divR_mem_boxC hR]
    · rintro ⟨hd, hne⟩
      rw [← hFib] at hd
      exact ⟨hd.1, hne⟩
  have h3 : ∑ᶠ d ∈ fibre K 𝔞 ν, smoothConv K S μ d
      = ∑ d ∈ Sieve.Fib K 𝔞 R ν, smoothConv K S μ d := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext d
    constructor
    · rintro ⟨hd, hne⟩
      refine ⟨?_, hne⟩
      rw [← hFib]
      refine ⟨hd, ?_⟩
      by_contra hb
      apply hne
      apply Sieve.smoothConv_eq_zero
      intro u hu u' hu' huu
      obtain ⟨s, hs, a, ha, rfl⟩ := Sieve.mem_U.1 hu
      obtain ⟨s', hs', a', ha', rfl⟩ := Sieve.mem_U.1 hu'
      have hmem := Sieve.sub_mem_D3' (hS hs) (hS hs') (hμs a ha) (hμs a' ha')
      have hd3 : d = s + a - (s' + a') := by rw [huu]; ring
      rw [← hd3] at hmem
      have := (Finset.mem_filter.1 (show d ∈ Sieve.Fib K 𝔞 R ν from
        Finset.mem_filter.2 ⟨hmem, hd.2⟩)).1
      have hin : d ∈ fibreIn K 𝔞 R 3 ν := by
        rw [hFib]; exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hmem, hd.2⟩)
      exact hb hin.2
    · rintro ⟨hd, hne⟩
      rw [← hFib] at hd
      exact ⟨hd.1, hne⟩
  have h4 : ∀ d ∈ Sieve.Fib K 𝔞 R ν, W * (g d - ε') ≤ smoothConv K S μ d := by
    intro d hd
    have hd' : d ∈ fibreIn K 𝔞 R 3 ν := by rw [hFib]; exact hd
    have hda : d ∈ 𝔞 := hd'.1.1
    have h := htr ⟨d, hda⟩
    rw [abs_le] at h
    simp only [hg, hda, ↓reduceDIte]
    have h5 : H' (emb K 𝔞 R ⟨d, hda⟩) - ε' ≤ W⁻¹ * smoothConv K S μ d := by linarith [h.1]
    have h6 := mul_le_mul_of_nonneg_left h5 hW.le
    rwa [← mul_assoc, mul_inv_cancel₀ hW.ne', one_mul] at h6
  have hcard : ((fibreIn K 𝔞 R 3 ν).ncard : ℝ) = (Sieve.Fib K 𝔞 R ν).card := by
    rw [hFib, Set.ncard_coe_finset]
  rw [h1, h2, h3, hcard]
  calc W * ∑ d ∈ Sieve.Fib K 𝔞 R ν, g d - W * ε' * (Sieve.Fib K 𝔞 R ν).card
      = ∑ d ∈ Sieve.Fib K 𝔞 R ν, W * (g d - ε') := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum h4

/-! ## Step 3: Markov's inequality and the count -/

/-- **Step 3, the count**: if every `ν ∈ A` outside `E` with `e_ν ≤ c₀ W r_*(ν)` is a squared
distance (`∈ Dn`), then `#A ≤ #Dn + (∑ e_ν / r_*(ν)) / (c₀ W) + #(A ∩ E)`. -/
theorem markov_count {α : Type*} {N A Dn E : Set α} (hN : N.Finite) (hAN : A ⊆ N)
    (hDn : Dn.Finite) (r : α → ℕ) (hr : ∀ ν ∈ N, 0 < r ν) (e : α → ℝ) (he : ∀ ν, 0 ≤ e ν)
    {c₀ W : ℝ} (hc₀ : 0 < c₀) (hW : 0 < W)
    (hgood : ∀ ν ∈ A, ν ∉ E → e ν ≤ c₀ * W * r ν → ν ∈ Dn) :
    (A.ncard : ℝ) ≤ Dn.ncard + (∑ᶠ ν ∈ N, e ν / r ν) / (c₀ * W) + ((A ∩ E).ncard : ℝ) := by
  have hA : A.Finite := hN.subset hAN
  set Bad : Set α := {ν | ν ∈ A ∧ c₀ * W * r ν < e ν} with hBad
  have hBadfin : Bad.Finite := hA.subset fun ν h => h.1
  have hsub : A ⊆ (Dn ∪ Bad) ∪ (A ∩ E) := by
    intro ν hν
    by_cases hE : ν ∈ E
    · exact Or.inr ⟨hν, hE⟩
    by_cases hb : c₀ * W * r ν < e ν
    · exact Or.inl (Or.inr ⟨hν, hb⟩)
    · exact Or.inl (Or.inl (hgood ν hν hE (not_lt.1 hb)))
  have hle : A.ncard ≤ Dn.ncard + Bad.ncard + (A ∩ E).ncard := by
    calc A.ncard ≤ ((Dn ∪ Bad) ∪ (A ∩ E)).ncard :=
          Set.ncard_le_ncard hsub ((hDn.union hBadfin).union (hA.subset Set.inter_subset_left))
      _ ≤ (Dn ∪ Bad).ncard + (A ∩ E).ncard := Set.ncard_union_le _ _
      _ ≤ Dn.ncard + Bad.ncard + (A ∩ E).ncard :=
          Nat.add_le_add_right (Set.ncard_union_le _ _) _
  have hmarkov : (Bad.ncard : ℝ) * (c₀ * W) ≤ ∑ᶠ ν ∈ N, e ν / r ν := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hN, Set.ncard_eq_toFinset_card _ hBadfin]
    calc ((hBadfin.toFinset.card : ℕ) : ℝ) * (c₀ * W)
        = ∑ ν ∈ hBadfin.toFinset, c₀ * W := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ν ∈ hBadfin.toFinset, e ν / r ν := by
          refine Finset.sum_le_sum fun ν hν => ?_
          have hν' : ν ∈ Bad := hBadfin.mem_toFinset.1 hν
          have hrpos : (0 : ℝ) < r ν := by exact_mod_cast hr ν (hAN hν'.1)
          rw [le_div_iff₀ hrpos]
          exact hν'.2.le
      _ ≤ ∑ ν ∈ hN.toFinset, e ν / r ν := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun ν _ _ => div_nonneg (he ν) (Nat.cast_nonneg _))
          intro ν hν
          exact hN.mem_toFinset.2 (hAN (hBadfin.mem_toFinset.1 hν).1)
  have hbad : (Bad.ncard : ℝ) ≤ (∑ᶠ ν ∈ N, e ν / r ν) / (c₀ * W) := by
    rw [le_div_iff₀ (mul_pos hc₀ hW)]
    exact hmarkov
  have hle' : (A.ncard : ℝ) ≤ (Dn.ncard : ℝ) + Bad.ncard + ((A ∩ E).ncard : ℝ) := by
    exact_mod_cast hle
  linarith

/-- A squared distance: `T_ν > 0` and `ν ≠ 0` give `ν ∈ {N(z - z') : z ≠ z' ∈ S}`
(Lemma `nc:lem:identity`(a)). -/
theorem mem_normsOf_of_pairCount_pos {S : Finset K.K} {ν : K.F} (hν : ν ≠ 0)
    (h : 0 < pairCount K S ν) : ν ∈ normsOf K (S : Set K.K) := by
  unfold pairCount at h
  obtain ⟨⟨z, z'⟩, hzz⟩ := Finset.card_pos.1 h
  rw [Finset.mem_filter, Finset.mem_product] at hzz
  refine ⟨z, hzz.1.1, z', hzz.1.2, fun heq => hν ?_, hzz.2⟩
  rw [← hzz.2]
  have heq' : z = z' := heq
  rw [heq', sub_self, relNorm_zero]

/-- `D(S)` for a finite subset of `𝔞`, as a number of relative norms. -/
theorem D_toPlane (S : Finset 𝔞) :
    D (toPlane K 𝔞 S)
      = (normsOf K ((S.image fun z : 𝔞 => (z : K.K) : Finset K.K) : Set K.K)).ncard := by
  rw [← D_eq_ncard_normsOf, Finset.image_image]
  rfl

theorem normsOf_finite (S : Finset K.K) : (normsOf K (S : Set K.K)).Finite := by
  refine ((S ×ˢ S).image fun p => relNorm K (p.1 - p.2)).finite_toSet.subset ?_
  rintro ν ⟨z, hz, z', hz', -, rfl⟩
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(z, z'), Finset.mem_product.2 ⟨hz, hz'⟩, rfl⟩)

end

end Lim
end PartIV
end ArithmeticRigidity
