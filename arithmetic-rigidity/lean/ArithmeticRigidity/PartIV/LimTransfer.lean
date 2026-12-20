/-
# Part IV, Proposition `nc:prop:limit`, Step 1: the transfer to the smoothed sets

For a box sequence `(R_i, S_i)` with limit `F` and a kernel `ψ` (`LimKernel.lean`):

* `uniform_weak`: `sup_x |λ_i(ψ(x - ·)) - (ψ * F)(x)| → 0` (the family of translates of `ψ` is
  compact in the sup norm, and the masses `|S_i| / W_i` are bounded);
* `riemann_family`: Riemann sums over `𝔞 ∩ 𝔅(3R_i)` of an equicontinuous family of functions
  supported in `𝔅_2 × 𝔞̂` converge uniformly (from `LimRiemann.riemann`);
* `muOf`: the measure `μ_i ∝ ψ(u/R_i, u)` on `𝔞`, and `smooth_muOf`: `1_{S_i} * μ_i` is the
  discrete convolution `(W_i/Z_i) λ_i(ψ((z/R_i, z) - ·))`;
* `transfer`: `W_i⁻¹ (F_i * F̃_i)(d) → H'(d/R_i, d)` uniformly in `d ∈ 𝔞`, with
  `H' = (ψ * F) ⋆ (ψ * F)~`.

Everything in this file is proved.
-/
import ArithmeticRigidity.PartIV.LimRiemann

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Lim

open PartIII PartII.Fibres

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-- `𝔞 ∩ 𝔅(3R)` as a finite set of lattice points. -/
def T3 (R : (K.K →+* ℂ) → ℝ) : Finset (Geo.Lat K 𝔞) :=
  if h : {z : Geo.Lat K 𝔞 | ‖(emb K 𝔞 R z).1‖ ≤ 3}.Finite then h.toFinset else ∅

section

variable (h𝔞 : 𝔞 ≠ 0)

include h𝔞 in
theorem mem_T3 {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (z : Geo.Lat K 𝔞) :
    z ∈ T3 (K := K) (𝔞 := 𝔞) R ↔ ‖(emb K 𝔞 R z).1‖ ≤ 3 := by
  obtain ⟨T, hT⟩ := exists_T h𝔞 hR (ρ := 3) (by norm_num)
  have hfin : {z : Geo.Lat K 𝔞 | ‖(emb K 𝔞 R z).1‖ ≤ 3}.Finite :=
    T.finite_toSet.subset fun z hz => Finset.mem_coe.2 ((hT z).2 hz)
  rw [T3, dite_eq_left hfin, Set.Finite.mem_toFinset]
  rfl

theorem big_radii {c : ℝ} {R : ℕ → (K.K →+* ℂ) → ℝ} {S : ℕ → Finset 𝔞}
    (hseq : IsBoxSeq K 𝔞 c R S) (ρ₀ : ℝ) : ∀ᶠ i in atTop, ∀ σ, ρ₀ ≤ R i σ := by
  obtain ⟨hRB, hx, -⟩ := hseq
  have hc : 0 < c := Geo.balanced_pos K (hRB 0).1 (hRB 0).2
  have hd : (0 : ℝ) < 1 / (K.degree : ℝ) := by
    have := Geo.degree_pos K
    positivity
  have ht : Tendsto (fun j => c⁻¹ * xR K (R j) ^ (1 / (K.degree : ℝ))) atTop atTop :=
    ((tendsto_rpow_atTop hd).comp hx).const_mul_atTop (inv_pos.2 hc)
  filter_upwards [ht.eventually_ge_atTop ρ₀] with j hj σ
  exact hj.trans ((hRB j).2 σ).1

/-- Eventually the cell `U_{M,R_i}` lies in a given neighbourhood of `0`. -/
theorem eventually_cell {c : ℝ} {R : ℕ → (K.K →+* ℂ) → ℝ} {S : ℕ → Finset 𝔞}
    (hseq : IsBoxSeq K 𝔞 c R S) {W₀ : Set (G K 𝔞)} (hW : W₀ ∈ 𝓝 (0 : G K 𝔞)) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ᶠ i in atTop, Geo.cellG K h𝔞 M (R i) ⊆ W₀ ∧
      ∀ u ∈ Geo.cellG K h𝔞 M (R i), ‖u.1‖ ≤ 1 := by
  have hstrip : {u : G K 𝔞 | ‖u.1‖ < 1} ∈ 𝓝 (0 : G K 𝔞) := by
    have hc : Continuous fun u : G K 𝔞 => ‖u.1‖ := continuous_norm.comp continuous_fst
    refine (isOpen_lt hc continuous_const).mem_nhds ?_
    show ‖(0 : mixedSpace K.K)‖ < 1
    simp
  obtain ⟨M, hM, ρ₀, h⟩ := Geo.cellG_subset K h𝔞 (Filter.inter_mem hW hstrip)
  refine ⟨M, hM, ?_⟩
  filter_upwards [big_radii hseq ρ₀] with i hi
  have := h (R i) (hseq.1 i).1 hi
  exact ⟨fun u hu => (this hu).1, fun u hu => le_of_lt (this hu).2⟩

include h𝔞 in
theorem eventually_card {c : ℝ} {R : ℕ → (K.K →+* ℂ) → ℝ} {S : ℕ → Finset 𝔞}
    (hseq : IsBoxSeq K 𝔞 c R S) :
    ∀ᶠ i in atTop, (WR K 𝔞 (R i))⁻¹ * ((T3 (K := K) (𝔞 := 𝔞) (R i)).card : ℝ)
      ≤ (volume (boxC K 4)).toReal := by
  obtain ⟨M, hM, hev⟩ := eventually_cell h𝔞 hseq (W₀ := Set.univ) Filter.univ_mem
  filter_upwards [hev] with i hi
  exact card_T_le h𝔞 hM (hseq.1 i).1 hi.2 fun z hz => (mem_T3 h𝔞 (hseq.1 i).1 z).1 hz

include h𝔞 in
/-- Uniform convergence of Riemann sums for an equicontinuous family supported in
`𝔅_2 × 𝔞̂`. -/
theorem riemann_family {c : ℝ} {R : ℕ → (K.K →+* ℂ) → ℝ} {S : ℕ → Finset 𝔞}
    (hseq : IsBoxSeq K 𝔞 c R S) {ι : Type*} (𝒢 : ι → G K 𝔞 → ℝ)
    (hint : ∀ j, Integrable (𝒢 j) (mG K 𝔞)) (hsupp : ∀ j, ∀ x : G K 𝔞, 2 < ‖x.1‖ → 𝒢 j x = 0)
    (hequi : ∀ ε : ℝ, 0 < ε → ∃ W₀ ∈ 𝓝 (0 : G K 𝔞), ∀ j x, ∀ u ∈ W₀,
      |𝒢 j (x + u) - 𝒢 j x| ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ j, |(WR K 𝔞 (R i))⁻¹ * ∑ z ∈ T3 (R i), 𝒢 j (emb K 𝔞 (R i) z)
      - ∫ x, 𝒢 j x ∂(mG K 𝔞)| ≤ ε := by
  set V : ℝ := (volume (boxC K 4)).toReal + 1 with hV
  have hV0 : 0 < V := by positivity
  obtain ⟨W₀, hW₀, hosc⟩ := hequi (ε / V) (by positivity)
  obtain ⟨M, hM, hev⟩ := eventually_cell h𝔞 hseq hW₀
  filter_upwards [hev, eventually_card h𝔞 hseq] with i hi hcard j
  have hR := (hseq.1 i).1
  have h := riemann h𝔞 hM hR hi.2 (fun z hz => (mem_T3 h𝔞 hR z).2 hz) (hint j) (hsupp j)
    (fun x u hu => hosc j x u (hi.1 hu))
  refine h.trans ?_
  calc ε / V * ((WR K 𝔞 (R i))⁻¹ * ((T3 (K := K) (𝔞 := 𝔞) (R i)).card : ℝ)) ≤ ε / V * V := by
        gcongr; linarith
    _ = ε := div_mul_cancel₀ _ hV0.ne'

variable {ψ : G K 𝔞 → ℝ} {η : ℝ} {M : ℕ}

/-- Uniform continuity of a kernel. -/
theorem IsKernel.modulus (hψ : IsKernel K 𝔞 ψ η M) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ 𝓝 (0 : G K 𝔞), ∀ a b : G K 𝔞, b - a ∈ W → |ψ a - ψ b| ≤ ε := by
  have huc := hψ.hasCompactSupport.uniformContinuous_of_continuous hψ.cont
  have h1 : {p : G K 𝔞 × G K 𝔞 | dist (ψ p.1) (ψ p.2) < ε} ∈ uniformity (G K 𝔞) :=
    huc (Metric.dist_mem_uniformity hε)
  rw [uniformity_eq_comap_nhds_zero (G K 𝔞)] at h1
  obtain ⟨W, hW, hWs⟩ := Filter.mem_comap.mp h1
  refine ⟨W, hW, fun a b hab => ?_⟩
  have h2 : (a, b) ∈ {p : G K 𝔞 × G K 𝔞 | dist (ψ p.1) (ψ p.2) < ε} := hWs hab
  have h3 : |ψ a - ψ b| < ε := by simpa [Real.dist_eq] using h2
  exact h3.le

include h𝔞 in
/-- **Uniform weak convergence** on the translates of `ψ`:
`sup_x |λ_i(ψ(x - ·)) - (ψ * F)(x)| → 0`. -/
theorem uniform_weak {c : ℝ} {R : ℕ → (K.K →+* ℂ) → ℝ} {S : ℕ → Finset 𝔞}
    (hseq : IsBoxSeq K 𝔞 c R S) {F : G K 𝔞 → ℝ} (hFm : Measurable F)
    (hF01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hFs : SuppInBox K 𝔞 1 F) (hlim : IsLimit K 𝔞 R S F)
    (hψ : IsKernel K 𝔞 ψ η M) (hη : η ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x : G K 𝔞,
      |lam K 𝔞 (R i) (S i) (fun y => ψ (x - y)) - conv ψ F x| ≤ ε := by
  have hFi := integrable_of_supp hFm hF01 hFs
  have hF0 : ∀ x, 0 ≤ F x := fun x => (hF01 x).1
  set V : ℝ := (volume (boxC K 4)).toReal + 1 with hV
  have hV0 : 0 < V := by positivity
  set ε₀ : ℝ := ε / (3 * V) with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  obtain ⟨W₁, hW₁, hψm⟩ := hψ.modulus hε₀0
  obtain ⟨W₂, hW₂, hcm⟩ := conv_modulus hψ hFm hF0 hFi (show 0 < ε / 3 by positivity)
  set Kc : Set (G K 𝔞) := Metric.closedBall (0 : mixedSpace K.K) 2 ×ˢ (Set.univ : Set (AHat K 𝔞))
    with hKc
  have hKcc : IsCompact Kc := (isCompact_closedBall 0 2).prod isCompact_univ
  obtain ⟨t, -, hcov⟩ := hKcc.elim_nhds_subcover (fun x => {x' : G K 𝔞 | x' - x ∈ W₁ ∩ W₂})
    (fun x _ => by
      have h := (continuous_sub_right x).tendsto x
      rw [sub_self] at h
      exact h (Filter.inter_mem hW₁ hW₂))
  have hfin : ∀ᶠ i in atTop, ∀ xj ∈ t,
      |lam K 𝔞 (R i) (S i) (fun y => ψ (xj - y)) - conv ψ F xj| ≤ ε / 3 := by
    rw [Filter.eventually_all_finset]
    intro xj _
    have hg : Continuous fun y : G K 𝔞 => ψ (xj - y) :=
      hψ.cont.comp (continuous_const.sub continuous_id)
    have h := hlim _ hg
    filter_upwards [h.eventually (Metric.closedBall_mem_nhds _ (show 0 < ε / 3 by positivity))]
      with i hi
    rw [Real.dist_eq] at hi
    exact hi
  filter_upwards [hfin, eventually_card h𝔞 hseq] with i hi hcard x
  have hR := (hseq.1 i).1
  have hWinv : 0 ≤ (WR K 𝔞 (R i))⁻¹ := inv_nonneg.2 (Geo.WR_pos K h𝔞 hR).le
  have hemb1 : ∀ z ∈ S i, ‖(emb K 𝔞 (R i) z).1‖ ≤ 1 := fun z hz =>
    Geo.norm_emb_le_one K hR (hseq.2.2 i z hz)
  have hSle : (WR K 𝔞 (R i))⁻¹ * ((S i).card : ℝ) ≤ V := by
    have hsub : S i ⊆ T3 (K := K) (𝔞 := 𝔞) (R i) := fun z hz =>
      (mem_T3 h𝔞 hR z).2 ((hemb1 z hz).trans (by norm_num))
    have h1 : ((S i).card : ℝ) ≤ (T3 (K := K) (𝔞 := 𝔞) (R i)).card := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 := mul_le_mul_of_nonneg_left h1 hWinv
    linarith
  by_cases hx : ‖x.1‖ ≤ 2
  · have hxK : x ∈ Kc := ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hx, trivial⟩
    have h0 := hcov hxK
    simp only [Set.mem_iUnion] at h0
    obtain ⟨xj, hxj, hxm⟩ := h0
    have h1 : |lam K 𝔞 (R i) (S i) (fun y => ψ (x - y))
        - lam K 𝔞 (R i) (S i) (fun y => ψ (xj - y))| ≤ ε₀ * ((WR K 𝔞 (R i))⁻¹ * (S i).card) := by
      unfold lam
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hWinv]
      calc (WR K 𝔞 (R i))⁻¹ * |∑ z ∈ S i, (ψ (x - emb K 𝔞 (R i) z) - ψ (xj - emb K 𝔞 (R i) z))|
          ≤ (WR K 𝔞 (R i))⁻¹ * ∑ _z ∈ S i, ε₀ := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun z _ => ?_)) hWinv
            rw [abs_sub_comm]
            refine hψm _ _ ?_
            rw [show x - emb K 𝔞 (R i) z - (xj - emb K 𝔞 (R i) z) = x - xj by abel]
            exact hxm.1
        _ = ε₀ * ((WR K 𝔞 (R i))⁻¹ * (S i).card) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : |conv ψ F xj - conv ψ F x| ≤ ε / 3 := hcm xj x hxm.2
    have h3 := hi xj hxj
    have h4 : ε₀ * ((WR K 𝔞 (R i))⁻¹ * (S i).card) ≤ ε / 3 := by
      calc ε₀ * ((WR K 𝔞 (R i))⁻¹ * (S i).card) ≤ ε₀ * V :=
            mul_le_mul_of_nonneg_left hSle hε₀0.le
        _ = ε / 3 := by rw [hε₀]; field_simp
    have h5 := abs_sub_le (lam K 𝔞 (R i) (S i) (fun y => ψ (x - y)))
      (lam K 𝔞 (R i) (S i) (fun y => ψ (xj - y))) (conv ψ F x)
    have h6 := abs_sub_le (lam K 𝔞 (R i) (S i) (fun y => ψ (xj - y))) (conv ψ F xj) (conv ψ F x)
    linarith
  · rw [not_le] at hx
    have e1 : lam K 𝔞 (R i) (S i) (fun y => ψ (x - y)) = 0 := by
      unfold lam
      rw [Finset.sum_eq_zero, mul_zero]
      intro z hz
      by_contra h
      have h1 := (hψ.supp _ h).1
      have h2 : ‖x.1‖ ≤ ‖(x - emb K 𝔞 (R i) z).1‖ + ‖(emb K 𝔞 (R i) z).1‖ := by
        have e : x.1 = (x - emb K 𝔞 (R i) z).1 + (emb K 𝔞 (R i) z).1 := by
          show x.1 = (x.1 - (emb K 𝔞 (R i) z).1) + (emb K 𝔞 (R i) z).1
          abel
        calc ‖x.1‖ = ‖(x - emb K 𝔞 (R i) z).1 + (emb K 𝔞 (R i) z).1‖ := by rw [← e]
          _ ≤ _ := norm_add_le _ _
      linarith [hemb1 z hz]
    have e2 : conv ψ F x = 0 :=
      (suppInBox_iff.1 (conv_supp hψ hFs)) x (by linarith)
    rw [e1, e2, sub_zero, abs_zero]
    exact hε.le

end

/-! ## The measures `μ_i` -/

/-- `Z = ∑_{u ∈ 𝔞 ∩ 𝔅(3R)} ψ(u/R, u)`. -/
def Zs (ψ : G K 𝔞 → ℝ) (R : (K.K →+* ℂ) → ℝ) : ℝ :=
  ∑ u ∈ T3 (K := K) (𝔞 := 𝔞) R, ψ (emb K 𝔞 R u)

/-- `μ(u) = ψ(u/R, u) / Z` for `u ∈ 𝔞`. -/
def muOf (ψ : G K 𝔞 → ℝ) (R : (K.K →+* ℂ) → ℝ) : K.K →₀ ℝ :=
  ∑ u ∈ T3 (K := K) (𝔞 := 𝔞) R, Finsupp.single (u : K.K) (ψ (emb K 𝔞 R u) / Zs ψ R)

/-- The discrete convolution `x ↦ λ(ψ(x - ·))`. -/
def dl (ψ : G K 𝔞 → ℝ) (R : (K.K →+* ℂ) → ℝ) (S : Finset 𝔞) (x : G K 𝔞) : ℝ :=
  lam K 𝔞 R S fun y => ψ (x - y)

theorem muOf_sum_index (ψ : G K 𝔞 → ℝ) (R : (K.K →+* ℂ) → ℝ) {N : Type*} [AddCommMonoid N]
    (h : K.K → ℝ → N) (h0 : ∀ a, h a 0 = 0) (hadd : ∀ a b₁ b₂, h a (b₁ + b₂) = h a b₁ + h a b₂) :
    (muOf ψ R).sum h
      = ∑ u ∈ T3 (K := K) (𝔞 := 𝔞) R, h (u : K.K) (ψ (emb K 𝔞 R u) / Zs ψ R) := by
  rw [muOf, ← Finsupp.sum_finsetSum_index h0 hadd]
  exact Finset.sum_congr rfl fun u _ => Finsupp.sum_single_index (h0 _)

section Mu

variable (h𝔞 : 𝔞 ≠ 0) {ψ : G K 𝔞 → ℝ} {η : ℝ} {M : ℕ}

include h𝔞 in
theorem Zs_pos (hψ : IsKernel K 𝔞 ψ η M) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) :
    0 < Zs ψ R := by
  have h0 : (0 : Geo.Lat K 𝔞) ∈ T3 (K := K) (𝔞 := 𝔞) R := by
    rw [mem_T3 h𝔞 hR, emb_zero]
    show ‖(0 : mixedSpace K.K)‖ ≤ 3
    simp
  have h1 := Finset.single_le_sum (f := fun u : Geo.Lat K 𝔞 => ψ (emb K 𝔞 R u))
    (fun u _ => hψ.nonneg _) h0
  have h2 : ψ (emb K 𝔞 R (0 : Geo.Lat K 𝔞)) = ψ 0 := by rw [emb_zero]
  have h3 := hψ.pos
  unfold Zs
  have h1' : ψ (emb K 𝔞 R (0 : Geo.Lat K 𝔞)) ≤ ∑ u ∈ T3 (K := K) (𝔞 := 𝔞) R, ψ (emb K 𝔞 R u) := h1
  linarith

include h𝔞 in
theorem muOf_nonneg (hψ : IsKernel K 𝔞 ψ η M) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R)
    (u : K.K) : 0 ≤ muOf ψ R u := by
  unfold muOf
  rw [sum_apply]
  refine Finset.sum_nonneg fun z _ => ?_
  rw [Finsupp.single_apply]
  split_ifs
  · exact div_nonneg (hψ.nonneg _) (Zs_pos h𝔞 hψ hR).le
  · exact le_rfl

include h𝔞 in
theorem muOf_total (hψ : IsKernel K 𝔞 ψ η M) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) :
    ((muOf ψ R).sum fun _ m => m) = 1 := by
  rw [muOf_sum_index ψ R (fun _ m => m) (fun _ => rfl) (fun _ _ _ => rfl), ← Finset.sum_div]
  exact div_self (Zs_pos h𝔞 hψ hR).ne'

theorem muOf_support (ψ : G K 𝔞 → ℝ) (R : (K.K →+* ℂ) → ℝ) {u : K.K}
    (hu : u ∈ (muOf ψ R).support) :
    ∃ z : Geo.Lat K 𝔞, (z : K.K) = u ∧ ψ (emb K 𝔞 R z) ≠ 0 := by
  rw [Finsupp.mem_support_iff, muOf, sum_apply] at hu
  obtain ⟨z, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  rw [Finsupp.single_apply] at hne
  by_cases hzu : u = (z : K.K)
  · refine ⟨z, hzu.symm, fun h0 => hne ?_⟩
    rw [h0, zero_div]
    exact ite_self 0
  · exact absurd (by simp [hzu]) hne

include h𝔞 in
/-- `1_S * μ` at a point of `𝔞`. -/
theorem smooth_muOf (hψ : IsKernel K 𝔞 ψ η M) (hη : η ≤ 1 / 2) {R : (K.K →+* ℂ) → ℝ}
    (hR : IsRadii K.K R) (S : Finset 𝔞) (z : Geo.Lat K 𝔞) :
    smooth K (S.image fun y : 𝔞 => (y : K.K)) (muOf ψ R) (z : K.K)
      = (Zs ψ R)⁻¹ * ∑ s ∈ S, ψ (emb K 𝔞 R z - emb K 𝔞 R s) := by
  have hT : ∀ t : Geo.Lat K 𝔞, t ∉ T3 (K := K) (𝔞 := 𝔞) R → ψ (emb K 𝔞 R t) = 0 := by
    intro t ht
    by_contra h
    exact ht ((mem_T3 h𝔞 hR t).2 (((hψ.supp _ h).1.trans hη).trans (by norm_num)))
  set cc : Geo.Lat K 𝔞 → ℝ := fun t => ψ (emb K 𝔞 R t) / Zs ψ R with hcc
  have key : ∀ t : Geo.Lat K 𝔞,
      ((z : K.K) - (t : K.K) ∈ S.image fun y : 𝔞 => (y : K.K)) ↔ z - t ∈ S := by
    intro t
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, hat⟩
      have : a = z - t := Subtype.ext hat
      rwa [← this]
    · intro h
      exact ⟨z - t, h, rfl⟩
  unfold smooth
  rw [muOf_sum_index ψ R _ (fun a => by simp) (fun a b₁ b₂ => by split_ifs <;> simp)]
  calc ∑ t ∈ T3 (K := K) (𝔞 := 𝔞) R,
        (if (z : K.K) - (t : K.K) ∈ S.image fun y : 𝔞 => (y : K.K) then cc t else 0)
      = ∑ t ∈ T3 (K := K) (𝔞 := 𝔞) R, ∑ s ∈ S, (if s = z - t then cc t else 0) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_ite_eq' S (z - t) fun _ => cc t]
        exact if_congr (key t) rfl rfl
    _ = ∑ s ∈ S, ∑ t ∈ T3 (K := K) (𝔞 := 𝔞) R, (if s = z - t then cc t else 0) :=
        Finset.sum_comm
    _ = ∑ s ∈ S, cc (z - s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        have e : ∀ t : Geo.Lat K 𝔞, (if s = z - t then cc t else 0)
            = if t = z - s then cc t else 0 := by
          intro t
          refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
          · rw [h]; abel
          · rw [h]; abel
        rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_ite_eq']
        split_ifs with hmem
        · rfl
        · rw [hcc]
          show 0 = ψ (emb K 𝔞 R (z - s)) / Zs ψ R
          rw [hT _ hmem, zero_div]
    _ = (Zs ψ R)⁻¹ * ∑ s ∈ S, ψ (emb K 𝔞 R z - emb K 𝔞 R s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hcc]
        show ψ (emb K 𝔞 R (z - s)) / Zs ψ R = _
        rw [emb_sub, div_eq_inv_mul]

/-- `1_S * μ` vanishes outside `𝔞`. -/
theorem smooth_muOf_notMem (ψ : G K 𝔞 → ℝ) (R : (K.K →+* ℂ) → ℝ) (S : Finset 𝔞) {z : K.K}
    (hz : z ∉ 𝔞) : smooth K (S.image fun y : 𝔞 => (y : K.K)) (muOf ψ R) z = 0 := by
  unfold smooth
  rw [muOf_sum_index ψ R _ (fun a => by simp) (fun a b₁ b₂ => by split_ifs <;> simp)]
  refine Finset.sum_eq_zero fun t _ => ?_
  refine ite_eq_right fun h => ?_
  obtain ⟨a, -, hat⟩ := Finset.mem_image.1 h
  apply hz
  have e : z = (a : K.K) + (t : K.K) := by rw [hat]; ring
  rw [e]
  exact (𝔞 : Submodule (𝓞 K.K) K.K).add_mem a.2 t.2

include h𝔞 in
/-- `1_S * μ = (W/Z) λ(ψ((z/R, z) - ·))` on `𝔞`. -/
theorem smooth_muOf' (hψ : IsKernel K 𝔞 ψ η M) (hη : η ≤ 1 / 2) {R : (K.K →+* ℂ) → ℝ}
    (hR : IsRadii K.K R) (S : Finset 𝔞) (z : Geo.Lat K 𝔞) :
    smooth K (S.image fun y : 𝔞 => (y : K.K)) (muOf ψ R) (z : K.K)
      = WR K 𝔞 R / Zs ψ R * dl ψ R S (emb K 𝔞 R z) := by
  rw [smooth_muOf h𝔞 hψ hη hR]
  have hW := (Geo.WR_pos K h𝔞 hR).ne'
  have hZ := (Zs_pos h𝔞 hψ hR).ne'
  unfold dl lam
  field_simp

include h𝔞 in
/-- `F_μ * F̃_μ` as a sum over `𝔞 ∩ 𝔅(3R)`. -/
theorem smoothConv_muOf (hψ : IsKernel K 𝔞 ψ η M) (hη : η ≤ 1 / 2) {R : (K.K →+* ℂ) → ℝ}
    (hR : IsRadii K.K R) (S : Finset 𝔞)
    (hS : ∀ z ∈ S, mixedEmbedding K.K (z : K.K) ∈ box K R) (d : Geo.Lat K 𝔞) :
    smoothConv K (S.image fun y : 𝔞 => (y : K.K)) (muOf ψ R) (d : K.K)
      = (WR K 𝔞 R / Zs ψ R) ^ 2 * ∑ z ∈ T3 (K := K) (𝔞 := 𝔞) R,
          dl ψ R S (emb K 𝔞 R z) * dl ψ R S (emb K 𝔞 R z - emb K 𝔞 R d) := by
  unfold smoothConv
  have hsub : Function.support (fun z : K.K =>
      smooth K (S.image fun y : 𝔞 => (y : K.K)) (muOf ψ R) z
        * smooth K (S.image fun y : 𝔞 => (y : K.K)) (muOf ψ R) (z - (d : K.K)))
      ⊆ ((T3 (K := K) (𝔞 := 𝔞) R).image fun y : Geo.Lat K 𝔞 => (y : K.K) : Finset K.K) := by
    intro z hz
    rw [Function.mem_support] at hz
    have h1 : smooth K (S.image fun y : 𝔞 => (y : K.K)) (muOf ψ R) z ≠ 0 :=
      left_ne_zero_of_mul hz
    have hz𝔞 : z ∈ 𝔞 := by
      by_contra h
      exact h1 (smooth_muOf_notMem ψ R S h)
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨⟨z, hz𝔞⟩, ?_, rfl⟩
    have h2 : smooth K (S.image fun y : 𝔞 => (y : K.K)) (muOf ψ R)
        ((⟨z, hz𝔞⟩ : Geo.Lat K 𝔞) : K.K) ≠ 0 := h1
    rw [smooth_muOf h𝔞 hψ hη hR] at h2
    obtain ⟨s, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h2)
    have h3 := (hψ.supp _ hne).1
    have h4 : ‖(emb K 𝔞 R s).1‖ ≤ 1 := Geo.norm_emb_le_one K hR (hS s hs)
    rw [mem_T3 h𝔞 hR]
    have e : (emb K 𝔞 R (⟨z, hz𝔞⟩ : Geo.Lat K 𝔞)).1
        = (emb K 𝔞 R (⟨z, hz𝔞⟩ : Geo.Lat K 𝔞) - emb K 𝔞 R s).1 + (emb K 𝔞 R s).1 := by
      show _ = ((emb K 𝔞 R (⟨z, hz𝔞⟩ : Geo.Lat K 𝔞)).1 - (emb K 𝔞 R s).1) + (emb K 𝔞 R s).1
      abel
    rw [e]
    exact (norm_add_le _ _).trans (by linarith)
  rw [finsum_eq_sum_of_support_subset _ hsub,
    Finset.sum_image fun a _ b _ h => Subtype.ext h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e : (z : K.K) - (d : K.K) = ((z - d : Geo.Lat K 𝔞) : K.K) := rfl
  rw [e, smooth_muOf' h𝔞 hψ hη hR, smooth_muOf' h𝔞 hψ hη hR, emb_sub]
  ring

end Mu

/-! ## The transfer -/

theorem final_est {V δ τ ε₁ A B Hh r : ℝ} (hV : 1 ≤ V) (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (hAB : |A - B| ≤ 3 * V * δ) (hB : |B| ≤ V)
    (hBH : |B - Hh| ≤ ε₁) (hr : |r - 1| ≤ τ) :
    |(1 / r) ^ 2 * A - Hh| ≤ 40 * V * τ + 3 * V * δ + ε₁ := by
  obtain ⟨hr1, hr2⟩ := abs_le.1 hr
  have hr0 : 0 < r := by linarith
  have hA : |A| ≤ 4 * V := by
    have h1 := abs_sub_abs_le_abs_sub A B
    nlinarith
  have hb1 : 0 ≤ (1 + r) / r ^ 2 := by positivity
  have hb2 : (1 + r) / r ^ 2 ≤ 10 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have e : (1 / r) ^ 2 - 1 = (1 - r) * ((1 + r) / r ^ 2) := by
    field_simp
    ring
  have hq : |(1 / r) ^ 2 - 1| ≤ 10 * τ := by
    rw [e, abs_mul, abs_of_nonneg hb1, abs_sub_comm]
    calc |r - 1| * ((1 + r) / r ^ 2) ≤ τ * 10 := mul_le_mul hr hb2 hb1 hτ0
      _ = 10 * τ := mul_comm _ _
  have e2 : (1 / r) ^ 2 * A - Hh = ((1 / r) ^ 2 - 1) * A + (A - B) + (B - Hh) := by ring
  rw [e2]
  have h3 : |((1 / r) ^ 2 - 1) * A| ≤ 10 * τ * (4 * V) := by
    rw [abs_mul]
    exact mul_le_mul hq hA (abs_nonneg _) (by positivity)
  have h4 := abs_add_le (((1 / r) ^ 2 - 1) * A + (A - B)) (B - Hh)
  have h5 := abs_add_le (((1 / r) ^ 2 - 1) * A) (A - B)
  nlinarith

section Transfer

variable (h𝔞 : 𝔞 ≠ 0) {ψ : G K 𝔞 → ℝ} {η : ℝ} {M : ℕ}

include h𝔞 in
/-- **The transfer** (`nc:eq:transfer`): `W_i⁻¹ (F_i * F̃_i)(d) - H'(d/R_i, d) → 0` uniformly
in `d ∈ 𝔞`, for `F_i = 1_{S_i} * μ_i`, `μ_i ∝ ψ(u/R_i, u)` and `H' = (ψ * F) ⋆ (ψ * F)~`. -/
theorem transfer {c : ℝ} {R : ℕ → (K.K →+* ℂ) → ℝ} {S : ℕ → Finset 𝔞}
    (hseq : IsBoxSeq K 𝔞 c R S) {F : G K 𝔞 → ℝ} (hFm : Measurable F)
    (hF01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hFs : SuppInBox K 𝔞 1 F) (hlim : IsLimit K 𝔞 R S F)
    (hψ : IsKernel K 𝔞 ψ η M) (hη : η ≤ 1 / 2) {ε' : ℝ} (hε' : 0 < ε') :
    ∀ᶠ i in atTop, ∀ d : 𝔞,
      |(WR K 𝔞 (R i))⁻¹ *
          smoothConv K ((S i).image fun z : 𝔞 => (z : K.K)) (muOf ψ (R i)) (d : K.K)
        - starConv K 𝔞 (conv ψ F) (emb K 𝔞 (R i) d)| ≤ ε' := by
  have hFi := integrable_of_supp hFm hF01 hFs
  have hF0 : ∀ x, 0 ≤ F x := fun x => (hF01 x).1
  set cf : G K 𝔞 → ℝ := conv ψ F with hcf
  have hc0 : ∀ x, 0 ≤ cf x := fun x => conv_nonneg hψ hF0 x
  have hc1 : ∀ x, cf x ≤ 1 := fun x => conv_le_one hψ hFm hF01 hFi x
  have hcm : Measurable cf := (conv_continuous hψ hFm hF0 hFi).measurable
  have hcs : ∀ x : G K 𝔞, 2 < ‖x.1‖ → cf x = 0 := fun x hx =>
    (suppInBox_iff.1 (conv_supp hψ hFs)) x (by linarith)
  have hci : Integrable cf (mG K 𝔞) :=
    integrable_of_supp hcm (fun x => ⟨hc0 x, hc1 x⟩) (conv_supp hψ hFs)
  set V : ℝ := (volume (boxC K 4)).toReal + 1 with hV
  have hV1 : 1 ≤ V := by rw [hV]; linarith [ENNReal.toReal_nonneg (a := volume (boxC K 4))]
  have hV0 : 0 < V := by linarith
  set δ : ℝ := min 1 (ε' / (9 * V)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  set τ : ℝ := min (1 / 2) (ε' / (120 * V)) with hτ
  have hτ0 : 0 < τ := lt_min (by norm_num) (by positivity)
  -- the three convergences
  have hU := uniform_weak h𝔞 hseq hFm hF01 hFs hlim hψ hη hδ0
  have hZ := riemann_family h𝔞 hseq (fun _ : Unit => ψ) (fun _ => hψ.integrable)
    (fun _ x hx => by
      by_contra h
      linarith [(hψ.supp x h).1])
    (fun ε hε => by
      obtain ⟨W, hW, hWs⟩ := hψ.modulus hε
      refine ⟨W, hW, fun _ x u hu => ?_⟩
      rw [abs_sub_comm]
      exact hWs x (x + u) (by rw [add_sub_cancel_left]; exact hu)) hτ0
  have hRc := riemann_family h𝔞 hseq (fun (y : G K 𝔞) (x : G K 𝔞) => cf x * cf (x - y))
    (fun y => hci.mono' (hcm.mul (hcm.comp (measurable_sub_const y))).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 _), abs_of_nonneg (hc0 _)]
        exact mul_le_of_le_one_right (hc0 _) (hc1 _)))
    (fun y x hx => by
      show cf x * cf (x - y) = 0
      rw [hcs x hx, zero_mul])
    (fun ε hε => by
      obtain ⟨W, hW, hWs⟩ := conv_modulus hψ hFm hF0 hFi (show 0 < ε / 2 by positivity)
      refine ⟨W, hW, fun y x u hu => ?_⟩
      show |cf (x + u) * cf (x + u - y) - cf x * cf (x - y)| ≤ ε
      have h1 : |cf (x + u) - cf x| ≤ ε / 2 := by
        rw [abs_sub_comm]
        exact hWs x (x + u) (by rw [add_sub_cancel_left]; exact hu)
      have h2 : |cf (x + u - y) - cf (x - y)| ≤ ε / 2 := by
        rw [abs_sub_comm]
        exact hWs (x - y) (x + u - y) (by
          rw [show x + u - y - (x - y) = u by abel]; exact hu)
      have e : cf (x + u) * cf (x + u - y) - cf x * cf (x - y)
          = (cf (x + u) - cf x) * cf (x + u - y) + cf x * (cf (x + u - y) - cf (x - y)) := by
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hc0 (x + u - y)), abs_of_nonneg (hc0 x)]
      have h3 := mul_le_mul h1 (hc1 (x + u - y)) (hc0 _) (by positivity : (0 : ℝ) ≤ ε / 2)
      have h4 := mul_le_mul (hc1 x) h2 (abs_nonneg _) zero_le_one
      linarith) (show 0 < ε' / 3 by positivity)
  filter_upwards [hU, hZ, hRc, eventually_card h𝔞 hseq] with i hUi hZi hRci hcard d
  have hR := (hseq.1 i).1
  have hW := Geo.WR_pos K h𝔞 hR
  have hZpos := Zs_pos h𝔞 hψ hR
  have hWinv : 0 ≤ (WR K 𝔞 (R i))⁻¹ := inv_nonneg.2 hW.le
  have hcardV : (WR K 𝔞 (R i))⁻¹ * ((T3 (K := K) (𝔞 := 𝔞) (R i)).card : ℝ) ≤ V := by
    linarith
  set r : ℝ := (WR K 𝔞 (R i))⁻¹ * Zs ψ (R i) with hr
  have hr1 : |r - 1| ≤ τ := by
    have := hZi ()
    rwa [hψ.int_one] at this
  set A : ℝ := (WR K 𝔞 (R i))⁻¹ * ∑ z ∈ T3 (K := K) (𝔞 := 𝔞) (R i),
    dl ψ (R i) (S i) (emb K 𝔞 (R i) z)
      * dl ψ (R i) (S i) (emb K 𝔞 (R i) z - emb K 𝔞 (R i) d) with hA
  set B : ℝ := (WR K 𝔞 (R i))⁻¹ * ∑ z ∈ T3 (K := K) (𝔞 := 𝔞) (R i),
    cf (emb K 𝔞 (R i) z) * cf (emb K 𝔞 (R i) z - emb K 𝔞 (R i) d) with hB
  have hBH : |B - starConv K 𝔞 cf (emb K 𝔞 (R i) d)| ≤ ε' / 3 := hRci (emb K 𝔞 (R i) d)
  have hdl : ∀ x, |dl ψ (R i) (S i) x - cf x| ≤ δ := hUi
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hterm : ∀ x y : G K 𝔞,
      |dl ψ (R i) (S i) x * dl ψ (R i) (S i) y - cf x * cf y| ≤ 3 * δ := by
    intro x y
    have e : dl ψ (R i) (S i) x * dl ψ (R i) (S i) y - cf x * cf y
        = (dl ψ (R i) (S i) x - cf x) * dl ψ (R i) (S i) y
          + cf x * (dl ψ (R i) (S i) y - cf y) := by ring
    have h1 : |dl ψ (R i) (S i) y| ≤ 2 := by
      have h := abs_sub_abs_le_abs_sub (dl ψ (R i) (S i) y) (cf y)
      have h2 := hdl y
      have h3 : |cf y| ≤ 1 := by rw [abs_of_nonneg (hc0 y)]; exact hc1 y
      linarith
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hc0 x)]
    have h3 := mul_le_mul (hdl x) h1 (abs_nonneg _) hδ0.le
    have h4 := mul_le_mul (hc1 x) (hdl y) (abs_nonneg _) zero_le_one
    linarith
  have hAB : |A - B| ≤ 3 * V * δ := by
    rw [hA, hB, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hWinv]
    calc (WR K 𝔞 (R i))⁻¹ * |∑ z ∈ T3 (K := K) (𝔞 := 𝔞) (R i),
          (dl ψ (R i) (S i) (emb K 𝔞 (R i) z)
              * dl ψ (R i) (S i) (emb K 𝔞 (R i) z - emb K 𝔞 (R i) d)
            - cf (emb K 𝔞 (R i) z) * cf (emb K 𝔞 (R i) z - emb K 𝔞 (R i) d))|
        ≤ (WR K 𝔞 (R i))⁻¹ * ∑ _z ∈ T3 (K := K) (𝔞 := 𝔞) (R i), 3 * δ :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun z _ => hterm _ _)) hWinv
      _ = (WR K 𝔞 (R i))⁻¹ * ((T3 (K := K) (𝔞 := 𝔞) (R i)).card : ℝ) * (3 * δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ V * (3 * δ) := mul_le_mul_of_nonneg_right hcardV (by positivity)
      _ = 3 * V * δ := by ring
  have hBV : |B| ≤ V := by
    rw [hB, abs_mul, abs_of_nonneg hWinv]
    calc (WR K 𝔞 (R i))⁻¹ * |∑ z ∈ T3 (K := K) (𝔞 := 𝔞) (R i),
          cf (emb K 𝔞 (R i) z) * cf (emb K 𝔞 (R i) z - emb K 𝔞 (R i) d)|
        ≤ (WR K 𝔞 (R i))⁻¹ * ∑ _z ∈ T3 (K := K) (𝔞 := 𝔞) (R i), (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun z _ => by
              rw [abs_mul, abs_of_nonneg (hc0 _), abs_of_nonneg (hc0 _)]
              exact (mul_le_of_le_one_right (hc0 _) (hc1 _)).trans (hc1 _))) hWinv
      _ = (WR K 𝔞 (R i))⁻¹ * ((T3 (K := K) (𝔞 := 𝔞) (R i)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ V := hcardV
  have hfin := final_est hV1 hδ0.le hδ1 hτ0.le (min_le_left _ _) hAB hBV hBH hr1
  have e : (WR K 𝔞 (R i))⁻¹ *
      smoothConv K ((S i).image fun z : 𝔞 => (z : K.K)) (muOf ψ (R i)) (d : K.K)
      = (1 / r) ^ 2 * A := by
    rw [smoothConv_muOf h𝔞 hψ hη hR (S i) (hseq.2.2 i) d, hA, hr]
    have hW' := hW.ne'
    have hZ' := hZpos.ne'
    field_simp
  rw [e]
  refine hfin.trans ?_
  have h1 : 40 * V * τ ≤ ε' / 3 := by
    calc 40 * V * τ ≤ 40 * V * (ε' / (120 * V)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε' / 3 := by field_simp; ring
  have h2 : 3 * V * δ ≤ ε' / 3 := by
    calc 3 * V * δ ≤ 3 * V * (ε' / (9 * V)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε' / 3 := by field_simp; ring
  linarith

end Transfer

end

end Lim
end PartIV
end ArithmeticRigidity
