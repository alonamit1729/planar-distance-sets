/-
# Part IV, Section `nc:sec:setup`: the identity and the reduction lemma, for every `K : CField`

Main result: `Sieve.reductionLemma K 𝔞 : ReductionLemma K 𝔞` (Lemma `nc:lem:red`), in full, with
no hypothesis. Also the parts of Lemma `nc:lem:identity` that the proof uses:
`pairCount_eq` ((a): `T_ν = ∑_{d ∈ Φ_ν ∩ 𝔅(3R)} #{(z,z') : z - z' = d}`), `norm_fibreSum_le`
((b), first inequality), and `fibreIn_finite`, `finite_support_fibreSum`.

The proof is the paper's (which is the proof of `ds:lem:red`, `PartII/ReductionProofs.lean`),
with two changes of presentation that do not change the argument:

* The integral over the torus `𝕋_𝔞 = K_ℝ/𝔞*` is replaced by a finite mean
  `f ↦ |ι|⁻¹ ∑_i f(θ_i)` that is orthogonal on the finitely many frequencies that occur
  (`SieveMean.exists_mean`). So neither `𝔞*` nor a measure on `𝕋_𝔞` is used.
* As in Part II, `e_ν = mean(|\hat 1_S|² h_ν)` with
  `h_ν = max(0, (1 - |\hat μ|²)|S_ν| - ε L r_*(ν))`, which is `0` on the major arcs and at most
  `|S_ν|` off them. (It is at most the paper's `e_ν`.) `e_ν = 0` unless
  `Φ_ν ∩ 𝔅(3R) ≠ ∅`.

## ISSUES

1. (Statement, `SettingStatements.ReductionLemma`.) Faithful to `nc:lem:red`, except for the
   two points recorded there (ISSUES 7): `L_3(η₀)` is any constant with `nc:eq:Lc`, and
   `0 ≤ F_μ ≤ 1` is not asserted. The latter is `smooth_bounds` below.
2. (Paper, line 1708, proof of `nc:lem:red`.) "`∑_{d ∈ Φ_ν} (F_μ * F̃_μ)(d)` … a finite sum over
   `Φ_ν ∩ 𝔅(3R)`": correct; in Lean the sums over `ν` are `finsum`s, and their supports are
   finite because `𝔞 ∩ 𝔅(3R)` is finite (`finite_modelSetK`), for arbitrary radii.
3. (Paper.) The proof uses `L_3(η₀) r_*(ν) ≥ #(Φ_ν ∩ 𝔅(3R)) ≥ 0` only; no further property of
   `r_*` (in particular not `FibreFinite`).
4. The hypotheses `1 ≤ Q`, `1 ≤ 𝒦`, `0 < η₀` and "`R` are radii" are not used; only
   `0 < R_σ` enters, through `sa (x(R)) ≥ 0`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.SieveMean

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Sieve

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-! ## Trigonometric polynomials and the finite mean -/

/-- `\hat f(ϑ) = ∑_{z ∈ A} c(z) e(-⟨ϑ, z⟩)`. -/
def P (A : Finset K.K) (c : K.K → ℝ) (ϑ : mixedSpace K.K) : ℂ :=
  ∑ z ∈ A, (c z : ℂ) * eC (-ip K ϑ z)

theorem normSq_P (A : Finset K.K) (c : K.K → ℝ) (ϑ : mixedSpace K.K) :
    ((‖P K A c ϑ‖ ^ 2 : ℝ) : ℂ)
      = ∑ z ∈ A, ∑ z' ∈ A, ((c z : ℂ) * c z') * eC (ip K ϑ (z' - z)) := by
  have h : ((‖P K A c ϑ‖ ^ 2 : ℝ) : ℂ) = P K A c ϑ * (starRingEnd ℂ) (P K A c ϑ) := by
    rw [Complex.mul_conj']; push_cast; rfl
  rw [h]
  unfold P
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [map_mul, conj_eC, Complex.conj_ofReal, neg_neg, ip_sub, sub_eq_add_neg, eC_add]
  ring

variable {ι : Type} [Fintype ι] (θ : ι → mixedSpace K.K)

/-- The family `θ` is orthogonal at the frequency `w`. -/
def Orth (w : K.K) : Prop := w ≠ 0 → ∑ i, eC (ip K (θ i) w) = 0

variable {K θ}

theorem Orth.sum_eq {w : K.K} (h : Orth K θ w) :
    ∑ i, eC (ip K (θ i) w) = if w = 0 then (Fintype.card ι : ℂ) else 0 := by
  by_cases hw : w = 0
  · simp [hw]
  · rw [if_neg hw]; exact h hw

/-- `∑_i |\hat f(θ_i)|² e(⟨θ_i, d⟩) = |ι| ∑_{z, z'} c(z) c(z') [z = z' + d]`. -/
theorem mean_normSq_P_mul_e (A : Finset K.K) (c : K.K → ℝ) (d : K.K)
    (hO : ∀ z ∈ A, ∀ z' ∈ A, Orth K θ (z' - z + d)) :
    ∑ i, ((‖P K A c (θ i)‖ ^ 2 : ℝ) : ℂ) * eC (ip K (θ i) d)
      = (Fintype.card ι : ℂ) *
        ∑ z ∈ A, ∑ z' ∈ A, if z = z' + d then ((c z : ℂ) * c z') else 0 := by
  have h : ∀ i, ((‖P K A c (θ i)‖ ^ 2 : ℝ) : ℂ) * eC (ip K (θ i) d)
      = ∑ z ∈ A, ∑ z' ∈ A, ((c z : ℂ) * c z') * eC (ip K (θ i) (z' - z + d)) := by
    intro i
    rw [normSq_P, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [ip_add K (θ i) (z' - z) d, eC_add]; ring
  simp_rw [h]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z' hz' => ?_
  rw [← Finset.mul_sum, (hO z hz z' hz').sum_eq]
  have hiff : (z' - z + d = 0) ↔ (z = z' + d) :=
    ⟨fun h0 => by linear_combination -h0, fun h0 => by rw [h0]; ring⟩
  by_cases hzz : z = z' + d
  · rw [if_pos hzz, if_pos (hiff.2 hzz)]; ring
  · rw [if_neg hzz, if_neg (fun h' => hzz (hiff.1 h'))]; ring

variable (K)

/-! ## `μ`, `1_S` and `F = 1_S * μ` -/

theorem muHat_eq_P (μ : K.K →₀ ℝ) (ϑ : mixedSpace K.K) : muHat K μ ϑ = P K μ.support μ ϑ := rfl

theorem norm_muHat_le_one {μ : K.K →₀ ℝ} (hμ0 : ∀ z, 0 ≤ μ z) (hμ1 : (μ.sum fun _ w => w) = 1)
    (ϑ : mixedSpace K.K) : ‖muHat K μ ϑ‖ ≤ 1 := by
  rw [muHat_eq_P]; unfold P
  calc ‖∑ z ∈ μ.support, (μ z : ℂ) * eC (-ip K ϑ z)‖
      ≤ ∑ z ∈ μ.support, ‖(μ z : ℂ) * eC (-ip K ϑ z)‖ := norm_sum_le _ _
    _ = ∑ z ∈ μ.support, μ z := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_of_nonneg (hμ0 z)]
    _ = 1 := hμ1

/-- A finite set that contains the support of `F = 1_S * μ`. -/
def U (S : Finset K.K) (μ : K.K →₀ ℝ) : Finset K.K :=
  (S ×ˢ μ.support).image fun p => p.1 + p.2

variable {K}

theorem mem_U {S : Finset K.K} {μ : K.K →₀ ℝ} {u : K.K} :
    u ∈ U K S μ ↔ ∃ s ∈ S, ∃ w ∈ μ.support, s + w = u := by
  unfold U
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨s, w, ⟨hs, hw⟩, rfl⟩; exact ⟨s, hs, w, hw, rfl⟩
  · rintro ⟨s, hs, w, hw, rfl⟩; exact ⟨s, w, ⟨hs, hw⟩, rfl⟩

theorem smooth_eq (S : Finset K.K) (μ : K.K →₀ ℝ) (z : K.K) :
    smooth K S μ z = ∑ w ∈ μ.support, if z - w ∈ S then μ w else 0 := rfl

theorem smooth_eq_zero {S : Finset K.K} {μ : K.K →₀ ℝ} {z : K.K} (h : z ∉ U K S μ) :
    smooth K S μ z = 0 := by
  rw [smooth_eq]
  refine Finset.sum_eq_zero fun w hw => ?_
  have : z - w ∉ S := fun hz => h (mem_U.mpr ⟨z - w, hz, w, hw, by ring⟩)
  simp [this]

/-- `0 ≤ F_μ ≤ 1` (first assertion of Lemma `nc:lem:red`). -/
theorem smooth_bounds {S : Finset K.K} {μ : K.K →₀ ℝ} (hμ0 : ∀ z, 0 ≤ μ z)
    (hμ1 : (μ.sum fun _ w => w) = 1) (z : K.K) : 0 ≤ smooth K S μ z ∧ smooth K S μ z ≤ 1 := by
  rw [smooth_eq]
  constructor
  · refine Finset.sum_nonneg fun w _ => ?_
    split_ifs
    · exact hμ0 w
    · exact le_rfl
  · calc (∑ w ∈ μ.support, if z - w ∈ S then μ w else 0)
        ≤ ∑ w ∈ μ.support, μ w := by
          refine Finset.sum_le_sum fun w _ => ?_
          split_ifs
          · exact le_rfl
          · exact hμ0 w
      _ = 1 := hμ1

/-- `\hat F = \hat 1_S · \hat μ`. -/
theorem P_smooth (S : Finset K.K) (μ : K.K →₀ ℝ) (ϑ : mixedSpace K.K) :
    P K (U K S μ) (smooth K S μ) ϑ = P K S (fun _ => 1) ϑ * muHat K μ ϑ := by
  rw [muHat_eq_P]; unfold P
  have h1 : ∀ u ∈ U K S μ, ((smooth K S μ u : ℝ) : ℂ) * eC (-ip K ϑ u)
      = ∑ w ∈ μ.support, if u - w ∈ S then (μ w : ℂ) * eC (-ip K ϑ u) else 0 := by
    intro u _
    rw [smooth_eq]; push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_mul_sum, Finset.sum_comm, Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [← Finset.sum_filter]
  have hfil : (U K S μ).filter (fun u => u - w ∈ S) = S.image (fun s => s + w) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, h⟩; exact ⟨u - w, h, by ring⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨mem_U.mpr ⟨s, hs, w, hw, rfl⟩, by simpa using hs⟩
  rw [hfil, Finset.sum_image (fun x _ y _ h => by simpa using h)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ip_add, neg_add, eC_add]; push_cast; ring

theorem smoothConv_eq (S : Finset K.K) (μ : K.K →₀ ℝ) (d : K.K) :
    smoothConv K S μ d
      = ∑ u ∈ U K S μ, ∑ u' ∈ U K S μ,
          if u = u' + d then smooth K S μ u * smooth K S μ u' else 0 := by
  unfold smoothConv
  rw [finsum_eq_sum_of_support_subset (s := U K S μ)]
  · refine Finset.sum_congr rfl fun u _ => ?_
    have h : ∀ u', (if u = u' + d then smooth K S μ u * smooth K S μ u' else 0)
        = if u' = u - d then smooth K S μ u * smooth K S μ u' else 0 := by
      intro u'
      have hiff : (u = u' + d) ↔ (u' = u - d) :=
        ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
      by_cases hu : u = u' + d
      · rw [if_pos hu, if_pos (hiff.mp hu)]
      · rw [if_neg hu, if_neg (fun h' => hu (hiff.mpr h'))]
    rw [Finset.sum_congr rfl fun u' _ => h u', Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [smooth_eq_zero hmem, mul_zero]
  · intro u hu
    by_contra hmem
    apply hu
    show smooth K S μ u * smooth K S μ (u - d) = 0
    rw [smooth_eq_zero (by simpa using hmem), zero_mul]

/-- `(F * F̃)(d) ≠ 0` only for `d ∈ U - U`. -/
theorem smoothConv_eq_zero {S : Finset K.K} {μ : K.K →₀ ℝ} {d : K.K}
    (h : ∀ u ∈ U K S μ, ∀ u' ∈ U K S μ, u ≠ u' + d) : smoothConv K S μ d = 0 := by
  rw [smoothConv_eq]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun u' hu' => ?_
  rw [if_neg (h u hu u' hu')]

/-! ## Truncated fibres -/

variable (K) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) (R : (K.K →+* ℂ) → ℝ)

/-- `𝔞 ∩ 𝔅(3R)` as a finite set. -/
def D3 : Finset K.K := (finite_modelSetK K 𝔞 fun σ => 3 * R σ).toFinset

/-- `Φ_ν ∩ 𝔅(3R)` as a finite set. -/
def Fib (ν : K.F) : Finset K.K := (D3 K 𝔞 R).filter fun d => relNorm K d = ν

variable {K 𝔞 R}

theorem mem_D3 {d : K.K} :
    d ∈ D3 K 𝔞 R ↔ d ∈ 𝔞 ∧ ∀ w : InfinitePlace K.K, w d ≤ 3 * R w.embedding := by
  unfold D3
  rw [Set.Finite.mem_toFinset, modelSetK, Set.mem_ofPred_eq, mem_box_iff]

theorem fibreIn_eq (ν : K.F) : fibreIn K 𝔞 R 3 ν = ↑(Fib K 𝔞 R ν) := by
  ext d
  simp only [fibreIn, fibre, Fib, Finset.coe_filter, Set.mem_ofPred_eq, mem_D3, mem_box_iff]
  tauto

/-- `Φ_ν ∩ 𝔅(3R)` is finite, for every `ν` and all radii. -/
theorem fibreIn_finite (ν : K.F) : (fibreIn K 𝔞 R 3 ν).Finite := by
  rw [fibreIn_eq]; exact Finset.finite_toSet _

theorem fibreSum_eq (ν : K.F) (ϑ : mixedSpace K.K) :
    fibreSum K 𝔞 R ν ϑ = ∑ d ∈ Fib K 𝔞 R ν, eC (ip K ϑ d) := by
  unfold fibreSum
  rw [fibreIn_eq, finsum_mem_coe_finset]
  rfl

/-- **Lemma `nc:lem:identity`(b)**, first inequality: `|S_ν^R(θ)| ≤ #(Φ_ν ∩ 𝔅(3R))`. -/
theorem norm_fibreSum_le (ν : K.F) (ϑ : mixedSpace K.K) :
    ‖fibreSum K 𝔞 R ν ϑ‖ ≤ ((fibreIn K 𝔞 R 3 ν).ncard : ℝ) := by
  rw [fibreSum_eq, fibreIn_eq, Set.ncard_coe_finset]
  calc ‖∑ d ∈ Fib K 𝔞 R ν, eC (ip K ϑ d)‖
      ≤ ∑ d ∈ Fib K 𝔞 R ν, ‖eC (ip K ϑ d)‖ := norm_sum_le _ _
    _ = (Fib K 𝔞 R ν).card := by simp

/-- The norms `ν` with `Φ_ν ∩ 𝔅(3R) ≠ ∅` form a finite set. -/
theorem fib_eq_empty {ν : K.F} (h : ν ∉ (D3 K 𝔞 R).image (relNorm K)) : Fib K 𝔞 R ν = ∅ := by
  rw [Fib, Finset.filter_eq_empty_iff]
  intro d hd hν
  exact h (Finset.mem_image.2 ⟨d, hd, hν⟩)

theorem finite_support_fibreSum (ϑ : mixedSpace K.K) :
    {ν : K.F | fibreSum K 𝔞 R ν ϑ ≠ 0}.Finite := by
  refine ((D3 K 𝔞 R).image (relNorm K)).finite_toSet.subset fun ν hν => ?_
  by_contra h
  exact hν (by rw [fibreSum_eq, fib_eq_empty h, Finset.sum_empty])

theorem sub_mem_D3 {z z' : K.K} (hz : z ∈ modelSetK K 𝔞 R) (hz' : z' ∈ modelSetK K 𝔞 R) :
    z - z' ∈ D3 K 𝔞 R := by
  obtain ⟨h1, h2⟩ := hz
  obtain ⟨h1', h2'⟩ := hz'
  rw [mem_box_iff] at h2 h2'
  refine mem_D3.2 ⟨(𝔞 : Submodule (𝓞 K.K) K.K).sub_mem h1 h1', fun w => ?_⟩
  have a1 := h2 w
  have a2 := h2' w
  rw [← norm_embedding_eq] at a1 a2 ⊢
  rw [map_sub]
  have := norm_sub_le (w.embedding z) (w.embedding z')
  have := norm_nonneg (w.embedding z)
  linarith

theorem sub_mem_D3' {s s' a a' : K.K} (hs : s ∈ modelSetK K 𝔞 R) (hs' : s' ∈ modelSetK K 𝔞 R)
    (ha : a ∈ modelSetK K 𝔞 fun σ => R σ / 2) (ha' : a' ∈ modelSetK K 𝔞 fun σ => R σ / 2) :
    (s + a) - (s' + a') ∈ D3 K 𝔞 R := by
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨h1', h2'⟩ := hs'
  obtain ⟨g1, g2⟩ := ha
  obtain ⟨g1', g2'⟩ := ha'
  rw [mem_box_iff] at h2 h2' g2 g2'
  refine mem_D3.2 ⟨(𝔞 : Submodule (𝓞 K.K) K.K).sub_mem
    ((𝔞 : Submodule (𝓞 K.K) K.K).add_mem h1 g1) ((𝔞 : Submodule (𝓞 K.K) K.K).add_mem h1' g1'),
    fun w => ?_⟩
  have a1 := h2 w
  have a2 := h2' w
  have a3 := g2 w
  have a4 := g2' w
  rw [← norm_embedding_eq] at a1 a2 a3 a4 ⊢
  rw [map_sub, map_add, map_add]
  have b1 := norm_sub_le (w.embedding s + w.embedding a) (w.embedding s' + w.embedding a')
  have b2 := norm_add_le (w.embedding s) (w.embedding a)
  have b3 := norm_add_le (w.embedding s') (w.embedding a')
  linarith

/-- **Lemma `nc:lem:identity`(a)**, combinatorial form:
`T_ν = ∑_{d ∈ Φ_ν ∩ 𝔅(3R)} #{(z, z') ∈ S² : z = z' + d}` for `S ⊆ M(𝔞, R)`. -/
theorem pairCount_eq {S : Finset K.K} (hS : (S : Set K.K) ⊆ modelSetK K 𝔞 R) (ν : K.F) :
    ((pairCount K S ν : ℕ) : ℂ)
      = ∑ d ∈ Fib K 𝔞 R ν, ∑ z ∈ S, ∑ z' ∈ S, if z = z' + d then (1 : ℂ) else 0 := by
  rw [Finset.sum_comm]
  have h : ∀ z ∈ S, (∑ d ∈ Fib K 𝔞 R ν, ∑ z' ∈ S, if z = z' + d then (1 : ℂ) else 0)
      = ∑ z' ∈ S, if relNorm K (z - z') = ν then (1 : ℂ) else 0 := by
    intro z hz
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' hz' => ?_
    have h1 : ∀ d, (if z = z' + d then (1 : ℂ) else 0) = if d = z - z' then (1 : ℂ) else 0 := by
      intro d
      have hiff : (z = z' + d) ↔ (d = z - z') :=
        ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
      by_cases hd : z = z' + d
      · rw [if_pos hd, if_pos (hiff.mp hd)]
      · rw [if_neg hd, if_neg (fun h' => hd (hiff.mpr h'))]
    rw [Finset.sum_congr rfl fun d _ => h1 d, Finset.sum_ite_eq']
    have h2 : (z - z' ∈ Fib K 𝔞 R ν) ↔ relNorm K (z - z') = ν := by
      rw [Fib, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨sub_mem_D3 (hS hz) (hS hz'), h⟩⟩
    by_cases hN : relNorm K (z - z') = ν
    · rw [if_pos hN, if_pos (h2.mpr hN)]
    · rw [if_neg hN, if_neg (fun h' => hN (h2.mp h'))]
  rw [Finset.sum_congr rfl h]
  unfold pairCount
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  split_ifs <;> simp

/-! ## The weights -/

variable (K)

/-- `|\hat 1_S(ϑ)|²`. -/
def Wf (S : Finset K.K) (ϑ : mixedSpace K.K) : ℝ := ‖P K S (fun _ => 1) ϑ‖ ^ 2

/-- `|\hat μ(ϑ)|²`. -/
def mf (μ : K.K →₀ ℝ) (ϑ : mixedSpace K.K) : ℝ := ‖muHat K μ ϑ‖ ^ 2

variable {K}

theorem Wf_nonneg (S : Finset K.K) (ϑ : mixedSpace K.K) : 0 ≤ Wf K S ϑ := by
  unfold Wf; positivity

theorem mf_bounds {μ : K.K →₀ ℝ} (hμ0 : ∀ z, 0 ≤ μ z) (hμ1 : (μ.sum fun _ w => w) = 1)
    (ϑ : mixedSpace K.K) : 0 ≤ mf K μ ϑ ∧ mf K μ ϑ ≤ 1 := by
  unfold mf
  have := norm_muHat_le_one K hμ0 hμ1 ϑ
  have h0 := norm_nonneg (muHat K μ ϑ)
  exact ⟨by positivity, by nlinarith⟩

section Mean

variable {ι : Type} [Fintype ι] {θ : ι → mixedSpace K.K}

/-- `∑_i |\hat 1_S(θ_i)|² e(⟨θ_i, d⟩) = |ι| #{(z, z') ∈ S² : z = z' + d}`. -/
theorem mean_Wf_mul_e (S : Finset K.K) (d : K.K)
    (hO : ∀ z ∈ S, ∀ z' ∈ S, Orth K θ (z' - z + d)) :
    ∑ i, ((Wf K S (θ i) : ℝ) : ℂ) * eC (ip K (θ i) d)
      = (Fintype.card ι : ℂ) * ∑ z ∈ S, ∑ z' ∈ S, if z = z' + d then (1 : ℂ) else 0 := by
  unfold Wf
  rw [mean_normSq_P_mul_e S _ d hO]
  simp

/-- Parseval: `∑_i |\hat 1_S(θ_i)|² = |ι| |S|`. -/
theorem mean_Wf (S : Finset K.K) (hO : ∀ z ∈ S, ∀ z' ∈ S, Orth K θ (z' - z + 0)) :
    ∑ i, Wf K S (θ i) = (Fintype.card ι : ℝ) * S.card := by
  have h := mean_Wf_mul_e S 0 hO
  simp only [ip_zero, eC_zero, mul_one, add_zero] at h
  have h2 : ∀ z ∈ S, (∑ z' ∈ S, if z = z' then (1 : ℂ) else 0) = 1 := by
    intro z hz
    rw [Finset.sum_ite_eq, if_pos hz]
  rw [Finset.sum_congr rfl h2] at h
  have h3 := congrArg Complex.re h
  simpa using h3

/-- `∑_i |\hat F(θ_i)|² e(⟨θ_i, d⟩) = |ι| (F * F̃)(d)`, with
`|\hat F|² = |\hat 1_S|² |\hat μ|²`. -/
theorem mean_Wf_mf_mul_e (S : Finset K.K) (μ : K.K →₀ ℝ) (d : K.K)
    (hO : ∀ z ∈ U K S μ, ∀ z' ∈ U K S μ, Orth K θ (z' - z + d)) :
    ∑ i, ((Wf K S (θ i) * mf K μ (θ i) : ℝ) : ℂ) * eC (ip K (θ i) d)
      = (Fintype.card ι : ℂ) * ((smoothConv K S μ d : ℝ) : ℂ) := by
  have h1 : ∀ ϑ, Wf K S ϑ * mf K μ ϑ = ‖P K (U K S μ) (smooth K S μ) ϑ‖ ^ 2 := by
    intro ϑ; unfold Wf mf; rw [P_smooth, norm_mul]; ring
  simp_rw [h1]
  rw [mean_normSq_P_mul_e _ _ d hO, smoothConv_eq]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
  split_ifs <;> simp

/-- The identity of the proof of `nc:lem:red`:
`T_ν - ∑_{d ∈ Φ_ν ∩ 𝔅(3R)} (F * F̃)(d) = mean(|\hat 1_S|² (1 - |\hat μ|²) Re S_ν)`. -/
theorem T_sub_eq {S : Finset K.K} {μ : K.K →₀ ℝ} (hS : (S : Set K.K) ⊆ modelSetK K 𝔞 R)
    (ν : K.F)
    (hO1 : ∀ d ∈ Fib K 𝔞 R ν, ∀ z ∈ S, ∀ z' ∈ S, Orth K θ (z' - z + d))
    (hO2 : ∀ d ∈ Fib K 𝔞 R ν, ∀ z ∈ U K S μ, ∀ z' ∈ U K S μ, Orth K θ (z' - z + d)) :
    (Fintype.card ι : ℝ) * ((pairCount K S ν : ℝ) - ∑ d ∈ Fib K 𝔞 R ν, smoothConv K S μ d)
      = ∑ i, Wf K S (θ i) * (1 - mf K μ (θ i)) * (fibreSum K 𝔞 R ν (θ i)).re := by
  have hC : (((Fintype.card ι : ℝ) *
      ((pairCount K S ν : ℝ) - ∑ d ∈ Fib K 𝔞 R ν, smoothConv K S μ d) : ℝ) : ℂ)
      = ∑ i, ((Wf K S (θ i) * (1 - mf K μ (θ i)) : ℝ) : ℂ) * fibreSum K 𝔞 R ν (θ i) := by
    have hG : ∀ i, ((Wf K S (θ i) * (1 - mf K μ (θ i)) : ℝ) : ℂ) * fibreSum K 𝔞 R ν (θ i)
        = ∑ d ∈ Fib K 𝔞 R ν, (((Wf K S (θ i) : ℝ) : ℂ) * eC (ip K (θ i) d)
          - ((Wf K S (θ i) * mf K μ (θ i) : ℝ) : ℂ) * eC (ip K (θ i) d)) := by
      intro i
      rw [fibreSum_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      push_cast; ring
    rw [Finset.sum_congr rfl fun i _ => hG i, Finset.sum_comm]
    have hd' : ∀ d ∈ Fib K 𝔞 R ν, ∑ i, (((Wf K S (θ i) : ℝ) : ℂ) * eC (ip K (θ i) d)
          - ((Wf K S (θ i) * mf K μ (θ i) : ℝ) : ℂ) * eC (ip K (θ i) d))
        = (Fintype.card ι : ℂ) * ((∑ z ∈ S, ∑ z' ∈ S, if z = z' + d then (1 : ℂ) else 0)
          - ((smoothConv K S μ d : ℝ) : ℂ)) := by
      intro d hd
      rw [Finset.sum_sub_distrib, mean_Wf_mul_e S d (hO1 d hd),
        mean_Wf_mf_mul_e S μ d (hO2 d hd)]
      ring
    rw [Finset.sum_congr rfl hd', ← Finset.mul_sum, Finset.sum_sub_distrib, ← pairCount_eq hS]
    push_cast
    ring
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_ofReal_mul]

end Mean

/-! ## The reduction lemma -/

theorem sa_nonneg_of_pos {x : ℝ} (hx : 0 < x) : 0 ≤ sa x :=
  div_nonneg hx.le (Real.sqrt_nonneg _)

theorem xR_pos {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) : 0 < xR K R :=
  Finset.prod_pos fun σ _ => hR.1 σ

variable (K 𝔞)

/-- **Lemma `nc:lem:red` (Reduction)**, for every field `K` and every fractional ideal `𝔞`. -/
theorem reductionLemma : ReductionLemma K 𝔞 := by
  intro R S μ η₀ ε Q 𝒦 L hR hS hμ0 hμ1 hμsupp _ hε _ _ hOrb hmaj hmin
  -- notation
  set 𝒯 : Set K.F := normsOfType K 𝔞 R (typeBoxAway K 9 η₀) with h𝒯
  set 𝒱 : Finset K.F := ((D3 K 𝔞 R).image (relNorm K)).filter fun ν => ν ∈ 𝒯 with h𝒱
  have hx0 : 0 ≤ sa (xR K R) := sa_nonneg_of_pos (xR_pos hR)
  have hr0 : ∀ ν, (0 : ℝ) ≤ rStar K 𝔞 ν := fun ν => Nat.cast_nonneg _
  have hfib : ∀ ν, ((fibreIn K 𝔞 R 3 ν).ncard : ℝ) = (Fib K 𝔞 R ν).card := fun ν => by
    rw [fibreIn_eq, Set.ncard_coe_finset]
  -- `L r_*(ν) ≥ #(Φ_ν ∩ 𝔅(3R)) ≥ 0`
  have hLr : ∀ ν ∈ 𝒯, ((Fib K 𝔞 R ν).card : ℝ) ≤ L * rStar K 𝔞 ν := fun ν hν => by
    rw [← hfib]; exact (hOrb R hR ν hν).2
  have hLr0 : ∀ ν ∈ 𝒯, 0 ≤ L * rStar K 𝔞 ν := fun ν hν =>
    le_trans (Nat.cast_nonneg _) (hLr ν hν)
  have hSν : ∀ ν ϑ, ‖fibreSum K 𝔞 R ν ϑ‖ ≤ (Fib K 𝔞 R ν).card := fun ν ϑ => by
    rw [← hfib]; exact norm_fibreSum_le ν ϑ
  -- the support of `F * F̃` lies in `𝔅(3R)`
  have hUU : ∀ u ∈ U K S μ, ∀ u' ∈ U K S μ, u - u' ∈ D3 K 𝔞 R := by
    intro u hu u' hu'
    obtain ⟨s, hs, a, ha, rfl⟩ := mem_U.1 hu
    obtain ⟨s', hs', a', ha', rfl⟩ := mem_U.1 hu'
    exact sub_mem_D3' (hS hs) (hS hs') (hμsupp a ha) (hμsupp a' ha')
  have hconv0 : ∀ d, d ∉ D3 K 𝔞 R → smoothConv K S μ d = 0 := by
    intro d hd
    refine smoothConv_eq_zero fun u hu u' hu' h => hd ?_
    have : d = u - u' := by rw [h]; ring
    rw [this]; exact hUU u hu u' hu'
  have hconvsum : ∀ ν, ∑ᶠ d ∈ fibre K 𝔞 ν, smoothConv K S μ d
      = ∑ d ∈ Fib K 𝔞 R ν, smoothConv K S μ d := by
    intro ν
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext d
    simp only [Set.mem_inter_iff, Function.mem_support, Finset.mem_coe, Fib, Finset.mem_filter,
      fibre, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨⟨by_contra fun h => h3 (hconv0 d h), h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨(mem_D3.1 h1).1, h2⟩, h3⟩
  -- the finite mean
  set A : Finset K.K :=
    (((S ∪ U K S μ) ×ˢ (S ∪ U K S μ)) ×ˢ (insert 0 (D3 K 𝔞 R))).image
      fun p => p.1.2 - p.1.1 + p.2 with hA
  obtain ⟨ι, _, _, θ, hθ⟩ := exists_mean K A
  have hO : ∀ d ∈ insert 0 (D3 K 𝔞 R), ∀ z ∈ S ∪ U K S μ, ∀ z' ∈ S ∪ U K S μ,
      Orth K θ (z' - z + d) := by
    intro d hd z hz z' hz'
    refine hθ _ (Finset.mem_image.2 ⟨((z, z'), d), ?_, rfl⟩)
    exact Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨hz, hz'⟩, hd⟩
  have hO1 : ∀ ν, ∀ d ∈ Fib K 𝔞 R ν, ∀ z ∈ S, ∀ z' ∈ S, Orth K θ (z' - z + d) :=
    fun ν d hd z hz z' hz' => hO d (Finset.mem_insert_of_mem (Finset.mem_filter.1 hd).1)
      z (Finset.mem_union_left _ hz) z' (Finset.mem_union_left _ hz')
  have hO2 : ∀ ν, ∀ d ∈ Fib K 𝔞 R ν, ∀ z ∈ U K S μ, ∀ z' ∈ U K S μ, Orth K θ (z' - z + d) :=
    fun ν d hd z hz z' hz' => hO d (Finset.mem_insert_of_mem (Finset.mem_filter.1 hd).1)
      z (Finset.mem_union_right _ hz) z' (Finset.mem_union_right _ hz')
  have hPars : ∑ i, Wf K S (θ i) = (Fintype.card ι : ℝ) * S.card :=
    mean_Wf S fun z hz z' hz' => hO 0 (Finset.mem_insert_self _ _)
      z (Finset.mem_union_left _ hz) z' (Finset.mem_union_left _ hz')
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  -- the functions `h_ν`
  set hf : K.F → mixedSpace K.K → ℝ := fun ν ϑ =>
    max 0 ((1 - mf K μ ϑ) * ‖fibreSum K 𝔞 R ν ϑ‖ - ε * (L * rStar K 𝔞 ν)) with hhf
  -- the minor-arc sum is a finite sum over `𝒱`
  have hminor : ∀ ϑ, minorSum K 𝔞 R η₀ ϑ
      = ∑ ν ∈ 𝒱, ‖fibreSum K 𝔞 R ν ϑ‖ / rStar K 𝔞 ν := by
    intro ϑ
    unfold minorSum
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext ν
    simp only [Set.mem_inter_iff, Function.mem_support, Finset.mem_coe, h𝒱, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨by_contra fun h => h2 ?_, h1⟩, h2⟩
      rw [fibreSum_eq, fib_eq_empty h, Finset.sum_empty, norm_zero, zero_div]
    · rintro ⟨⟨_, h1⟩, h2⟩
      exact ⟨h1, h2⟩
  -- the pointwise bound for `∑_ν h_ν / r_*(ν)`
  have key : ∀ ϑ, ∑ ν ∈ 𝒱, hf ν ϑ / rStar K 𝔞 ν ≤ ε * sa (xR K R) := by
    intro ϑ
    obtain ⟨hm0, hm1⟩ := mf_bounds hμ0 hμ1 ϑ
    by_cases hϑ : ϑ ∈ majorArcs K 𝔞 Q 𝒦 R
    · have hz : ∀ ν ∈ 𝒱, hf ν ϑ / rStar K 𝔞 ν = 0 := by
        intro ν hν
        have hν' : ν ∈ 𝒯 := (Finset.mem_filter.1 hν).2
        have h1 : 1 - mf K μ ϑ ≤ ε := hmaj ϑ hϑ
        have h2 : (1 - mf K μ ϑ) * ‖fibreSum K 𝔞 R ν ϑ‖ ≤ ε * (L * rStar K 𝔞 ν) :=
          mul_le_mul h1 ((hSν ν ϑ).trans (hLr ν hν')) (norm_nonneg _) hε.le
        have : hf ν ϑ = 0 := max_eq_left (by linarith)
        rw [this, zero_div]
      rw [Finset.sum_eq_zero hz]
      positivity
    · refine le_trans ?_ (hmin ϑ hϑ)
      rw [hminor ϑ]
      refine Finset.sum_le_sum fun ν hν => ?_
      have hν' : ν ∈ 𝒯 := (Finset.mem_filter.1 hν).2
      refine div_le_div_of_nonneg_right ?_ (hr0 ν)
      refine max_le (norm_nonneg _) ?_
      nlinarith [norm_nonneg (fibreSum K 𝔞 R ν ϑ), mul_nonneg hε.le (hLr0 ν hν')]
  -- `e_ν`
  refine ⟨fun ν => if ν ∈ 𝒱 then (Fintype.card ι : ℝ)⁻¹ * ∑ i, Wf K S (θ i) * hf ν (θ i) else 0,
    ?_, ?_, ?_⟩
  · intro ν
    beta_reduce
    split_ifs
    · exact mul_nonneg (inv_nonneg.2 hn.le)
        (Finset.sum_nonneg fun i _ => mul_nonneg (Wf_nonneg _ _) (le_max_left _ _))
    · exact le_rfl
  · have hsum : ∑ᶠ ν ∈ 𝒯, (if ν ∈ 𝒱 then
          (Fintype.card ι : ℝ)⁻¹ * ∑ i, Wf K S (θ i) * hf ν (θ i) else 0) / rStar K 𝔞 ν
        = ∑ ν ∈ 𝒱, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, Wf K S (θ i) * hf ν (θ i)) / rStar K 𝔞 ν := by
      rw [finsum_mem_eq_sum_of_inter_support_eq (t := 𝒱)]
      · exact Finset.sum_congr rfl fun ν hν => by rw [if_pos hν]
      · ext ν
        simp only [Set.mem_inter_iff, Function.mem_support, Finset.mem_coe]
        constructor
        · rintro ⟨_, h2⟩
          refine ⟨by_contra fun h => h2 ?_, h2⟩
          rw [if_neg h, zero_div]
        · rintro ⟨h1, h2⟩
          exact ⟨(Finset.mem_filter.1 h1).2, h2⟩
    rw [hsum]
    have e1 : ∑ ν ∈ 𝒱, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, Wf K S (θ i) * hf ν (θ i)) / rStar K 𝔞 ν
        = (Fintype.card ι : ℝ)⁻¹ * ∑ i, Wf K S (θ i) * ∑ ν ∈ 𝒱, hf ν (θ i) / rStar K 𝔞 ν := by
      have h1 : ∀ i, Wf K S (θ i) * ∑ ν ∈ 𝒱, hf ν (θ i) / rStar K 𝔞 ν
          = ∑ ν ∈ 𝒱, Wf K S (θ i) * hf ν (θ i) / rStar K 𝔞 ν := fun i => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ν _ => by ring
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [mul_div_assoc, Finset.sum_div]
    rw [e1]
    calc (Fintype.card ι : ℝ)⁻¹ * ∑ i, Wf K S (θ i) * ∑ ν ∈ 𝒱, hf ν (θ i) / rStar K 𝔞 ν
        ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, Wf K S (θ i) * (ε * sa (xR K R)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (key (θ i)) (Wf_nonneg _ _)) (inv_nonneg.2 hn.le)
      _ = ε * S.card * sa (xR K R) := by
          rw [← Finset.sum_mul, hPars]; field_simp
  · intro ν hν
    beta_reduce
    rw [hconvsum ν]
    by_cases hνV : ν ∈ 𝒱
    · rw [if_pos hνV]
      have hT := T_sub_eq (μ := μ) hS ν (hO1 ν) (hO2 ν)
      have hb : ∑ i, (Wf K S (θ i) * (-(ε * (L * rStar K 𝔞 ν))) - Wf K S (θ i) * hf ν (θ i))
          ≤ ∑ i, Wf K S (θ i) * (1 - mf K μ (θ i)) * (fibreSum K 𝔞 R ν (θ i)).re := by
        refine Finset.sum_le_sum fun i _ => ?_
        obtain ⟨hm0, hm1⟩ := mf_bounds hμ0 hμ1 (θ i)
        have h1 : (1 - mf K μ (θ i)) * ‖fibreSum K 𝔞 R ν (θ i)‖ - ε * (L * rStar K 𝔞 ν)
            ≤ hf ν (θ i) := le_max_right _ _
        have h2 : -‖fibreSum K 𝔞 R ν (θ i)‖ ≤ (fibreSum K 𝔞 R ν (θ i)).re :=
          (abs_le.mp (Complex.abs_re_le_norm _)).1
        have h3 : -((1 - mf K μ (θ i)) * ‖fibreSum K 𝔞 R ν (θ i)‖)
            ≤ (1 - mf K μ (θ i)) * (fibreSum K 𝔞 R ν (θ i)).re := by nlinarith
        have h4 := mul_le_mul_of_nonneg_left
          (h3.trans' (neg_le_neg (sub_le_iff_le_add.mp h1))) (Wf_nonneg S (θ i))
        nlinarith [h4]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hPars, ← hT] at hb
      have hb' := mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hn.le)
      have e2 : (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) *
          ((pairCount K S ν : ℝ) - ∑ d ∈ Fib K 𝔞 R ν, smoothConv K S μ d))
          = (pairCount K S ν : ℝ) - ∑ d ∈ Fib K 𝔞 R ν, smoothConv K S μ d := by
        field_simp
      have e3 : (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * S.card *
          (-(ε * (L * rStar K 𝔞 ν))) - ∑ i, Wf K S (θ i) * hf ν (θ i))
          = -(ε * S.card * L * rStar K 𝔞 ν)
            - (Fintype.card ι : ℝ)⁻¹ * ∑ i, Wf K S (θ i) * hf ν (θ i) := by
        field_simp
      rw [e2, e3] at hb'
      linarith
    · rw [if_neg hνV]
      have hempty : Fib K 𝔞 R ν = ∅ :=
        fib_eq_empty fun h => hνV (Finset.mem_filter.2 ⟨h, hν⟩)
      rw [hempty, Finset.sum_empty]
      have h1 := hLr0 ν hν
      have h2 : 0 ≤ ε * S.card * L * rStar K 𝔞 ν := by
        have : ε * S.card * L * rStar K 𝔞 ν = ε * S.card * (L * rStar K 𝔞 ν) := by ring
        rw [this]; positivity
      have h3 : (0 : ℝ) ≤ pairCount K S ν := Nat.cast_nonneg _
      linarith

end

end Sieve
end PartIV
end ArithmeticRigidity
