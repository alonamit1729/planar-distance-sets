/-
# Part IV, Proposition `nc:prop:onecell`, Step 3: from the cell of `ν₀` to the ideals of `S_a`

Paper: `hexagon/part4.tex`, Step 3 of the proof of Proposition `nc:prop:onecell`
(`Y_a = #{ν ∈ 𝔫₀ ∩ λ𝒟 : 𝔪_ν ∈ S_a}`). See the header of `EQOChain.lean`.

* `CountSa K 𝔞` **(P)**: Step 3 in terms of the set of ideals `S_a = Sa K V a` alone (no cell, no
  level `N`, no `ν₀`): `#{ν ∈ 𝔫₀ ∩ λ𝒟 : 𝔪_ν ∈ S_a} = (d_a (b_K/ρ_F)(1 + 1[r = 0]) Leb(𝒟) + o(1))
  λ^g/(covol(𝔫₀) √(g log λ))`.
* `untwistedCountU_of_countSa : CountSa K 𝔞 → UntwistedCountU K 𝔞` (proved; axioms `propext`,
  `Classical.choice`, `Quot.sound`), with `N₀ = L`: the local-cell bookkeeping of `EQOCell.lean`
  (`Ycount_eq`) and `d_a = ∏_{v ∈ V} d_v(a_v)` (`dA_eq_dProd`).
* `Step3Limits K 𝔞` **(P)**: the two limits of Step 3 with the unknown integral `I_𝒟`;
  `LatticeCount K 𝔞` **(P)**: `#(𝔫₀ ∩ λ𝒟) = (Leb(𝒟) + o(1)) λ^g/covol(𝔫₀)`.
* `step3_compare`, `countSa_of_limits : Step3Limits K 𝔞 → LatticeCount K 𝔞 → CountSa K 𝔞` (proved):
  the elimination of `I_𝒟` ("Comparing, …") and `b_K/ρ_F`.
-/
import ArithmeticRigidity.PartIV.EQOCell

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQO

open PartIII EQ EQS

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- **(P) Step 3 of the proof of Proposition `nc:prop:onecell`, on ideals**: for a finite set `V`
of primes of `F`, exponents `a_v` and a cell `𝒟`,
`#{ν ∈ 𝔫₀ ∩ λ𝒟 : 𝔪_ν ∈ S_a} = (d_a (b_K/ρ_F)(1 + 1[r = 0]) Leb(𝒟) + o(1)) λ^g/(covol(𝔫₀) √(g log λ))`.
(From Lemmas `nc:lem:dirichlet`(a), (c), `nc:lem:weak`(i), (iii), `nc:lem:G0` and `nc:eq:group`.) -/
def CountSa : Prop :=
  ∀ (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) (𝒟 : Set (mixedSpace K.F)), IsCell K 𝒟 →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      |((dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x 𝒟 Set.univ).ncard : ℝ) -
        dProd K V a * bRho K * (if Ram K = ∅ then 2 else 1) *
          (volume 𝒟).toReal / covolN K 𝔞 * sa x| ≤ ε * sa x

variable {K 𝔞}

/-- `valAt` is the exact valuation. -/
theorem valAt_eq {v : PrimeF K} {ν₀ : K.F} {a : ℕ} (h1 : MemPow K 𝔞 v a ν₀)
    (h2 : ¬ MemPow K 𝔞 v (a + 1) ν₀) : valAt K 𝔞 v ν₀ = a := by
  have hset : {j | MemPow K 𝔞 v j ν₀} = Set.Iic a := by
    ext j
    simp only [Set.mem_setOf_eq, Set.mem_Iic]
    constructor
    · intro hj
      by_contra hlt
      exact h2 (memPow_anti K 𝔞 (by omega) hj)
    · intro hj
      exact memPow_anti K 𝔞 hj h1
  unfold valAt
  rw [hset, csSup_Iic]

theorem valAt_spec {v : PrimeF K} {L : ℕ} {ν₀ : K.F} (hν₀ : ν₀ ∈ n0 K 𝔞)
    (hL : ¬ MemPow K 𝔞 v L ν₀) :
    MemPow K 𝔞 v (valAt K 𝔞 v ν₀) ν₀ ∧ ¬ MemPow K 𝔞 v (valAt K 𝔞 v ν₀ + 1) ν₀ := by
  obtain ⟨a, -, h1, h2⟩ := exists_exact hν₀ hL
  rw [valAt_eq h1 h2]
  exact ⟨h1, h2⟩

/-- `d_a = ∏_{v ∈ V} d_v(a_v)`, `V` the primes dividing `M`, `a_v = v(𝔪_{ν₀})`. -/
theorem dA_eq_dProd {M : ℕ} (hM : 1 ≤ M) (ν₀ : K.F) :
    dA K 𝔞 M ν₀ = dProd K (finite_divM K hM).toFinset fun v => valAt K 𝔞 v ν₀ := by
  unfold dA dProd
  exact finprod_mem_eq_finite_toFinset_prod (s := {v : PrimeF K | DivM K M v}) _ (finite_divM K hM)

/-- **Step 3 on the cell from Step 3 on ideals.** -/
theorem untwistedCountU_of_countSa (h : CountSa K 𝔞) : UntwistedCountU K 𝔞 := by
  intro M L hM
  refine ⟨L, fun N hN ν₀ hNT 𝒟 h𝒟 ε hε => ?_⟩
  by_cases h𝔞 : 𝔞 = 0
  · subst h𝔞
    refine ⟨1, fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith
    have hY : Ycount K 0 M N ν₀ x 𝒟 = 0 := by
      unfold Ycount
      have : {ν | ν ∈ baseSet K 0 x 𝒟 ∧ UnitRep K 0 M N ν₀ ν} = ∅ := by
        ext ν
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hb _
        obtain ⟨-, hν, hd⟩ := (mem_baseSet K 0).1 hb
        exact (cell_facts K hx0 h𝒟 hd).1 (n0_zero_eq K ν hν)
      rw [this, Set.ncard_empty]
    have hc : covolN K (0 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) = 0 := by
      unfold covolN; simp
    rw [hY, hc, div_zero, zero_mul, Nat.cast_zero, sub_zero, abs_zero]
    have hsa : 0 ≤ sa x := by
      unfold sa
      exact div_nonneg hx0.le (Real.sqrt_nonneg _)
    exact mul_nonneg hε.le hsa
  · have hV : ∀ v : PrimeF K, v ∈ (finite_divM K hM).toFinset ↔ DivM K M v := fun v =>
      (finite_divM K hM).mem_toFinset
    have ha : ∀ v : PrimeF K, DivM K M v →
        MemPow K 𝔞 v (valAt K 𝔞 v (ν₀ : K.F)) (ν₀ : K.F) ∧
          ¬ MemPow K 𝔞 v (valAt K 𝔞 v (ν₀ : K.F) + 1) (ν₀ : K.F) := fun v hv =>
      valAt_spec ν₀.2 (hNT v hv)
    obtain ⟨x₀, hx₀⟩ := h (finite_divM K hM).toFinset (fun v => valAt K 𝔞 v (ν₀ : K.F)) 𝒟 h𝒟 ε hε
    refine ⟨x₀, fun x hx => ?_⟩
    rw [Ycount_eq hM hN h𝔞 ν₀ hNT hV ha x 𝒟, dA_eq_dProd hM]
    exact hx₀ x hx

/-! ## The integral `I_𝒟` -/

/-- **Step 3, the elimination of `I_𝒟`** (paper: "Comparing, `I_𝒟 = h Leb(𝒟) N𝔫₀/(ρ_F D₀ covol 𝔫₀)`
and `Y_a = …`"). With `y = c x` (`c = D₀/N𝔫₀`, `x = λ^g`): if
`Y(x) = (A I/h + o(1)) y/√(log y)`, `T(x) = (ρ I/h + o(1)) y` and `T(x) = (Λ + o(1)) x`, then
`Y(x) = (A Λ/ρ + o(1)) x/√(log x)`. -/
theorem step3_compare {Y T : ℝ → ℝ} {c I A ρ h Lv : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hh : 0 < h)
    (hA : Tendsto (fun x => Y x * (Real.sqrt (Real.log (c * x)) / (c * x))) atTop
      (nhds (A / h * I)))
    (hB : Tendsto (fun x => T x / (c * x)) atTop (nhds (ρ / h * I)))
    (hC : Tendsto (fun x => T x / x) atTop (nhds Lv)) :
    Tendsto (fun x => Y x / sa x) atTop (nhds (A / ρ * Lv)) := by
  -- `Λ = c ρ I / h`
  have hC' : Tendsto (fun x => T x / x) atTop (nhds (c * (ρ / h * I))) := by
    refine (hB.const_mul c).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp
  have hLv : Lv = c * (ρ / h * I) := tendsto_nhds_unique hC hC'
  -- `√(log x)/√(log (c x)) → 1`
  have h1 : Tendsto (fun t : ℝ => t / (Real.log c + t)) atTop (nhds 1) := by
    have h2 : Tendsto (fun t : ℝ => Real.log c / (Real.log c + t)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
    have h3 : Tendsto (fun t : ℝ => 1 - Real.log c / (Real.log c + t)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub h2
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (-Real.log c)] with t ht
    have : Real.log c + t ≠ 0 := by linarith
    field_simp
    ring
  have h4 : Tendsto (fun x : ℝ => Real.sqrt (Real.log x / (Real.log c + Real.log x))) atTop
      (nhds 1) := by
    have := (Real.continuous_sqrt.tendsto 1).comp (h1.comp Real.tendsto_log_atTop)
    rwa [Real.sqrt_one] at this
  have h5 : Tendsto (fun x => Y x * (Real.sqrt (Real.log (c * x)) / (c * x)) * c *
      Real.sqrt (Real.log x / (Real.log c + Real.log x))) atTop (nhds (A / h * I * c * 1)) :=
    (hA.mul_const c).mul h4
  have htarget : A / ρ * Lv = A / h * I * c * 1 := by
    rw [hLv]; field_simp
  rw [htarget]
  refine h5.congr' ?_
  have hlog : ∀ᶠ x : ℝ in atTop, 0 < Real.log c + Real.log x := by
    have := Real.tendsto_log_atTop.eventually (eventually_gt_atTop (-Real.log c))
    filter_upwards [this] with x hx
    linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlog] with x hx hl
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hcx : Real.log (c * x) = Real.log c + Real.log x := Real.log_mul hc.ne' hx0.ne'
  have hs1 : 0 < Real.sqrt (Real.log c + Real.log x) := Real.sqrt_pos.2 hl
  have hs2 : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.2 hlogx
  show Y x * (Real.sqrt (Real.log (c * x)) / (c * x)) * c *
    Real.sqrt (Real.log x / (Real.log c + Real.log x)) = Y x / sa x
  unfold sa
  rw [hcx, Real.sqrt_div hlogx.le]
  field_simp

variable (K 𝔞)

/-- **(P) Step 3 of the proof of Proposition `nc:prop:onecell`, before the elimination of `I_𝒟`**:
for a cell `𝒟` there are `c > 0` (`c = D₀/N𝔫₀`, so that `y = c λ^g`) and `I = I_𝒟` with
`Y_a = (d_a b_K (1 + 1[r = 0]) I/h + o(1)) y/√(log y)` and
`#(𝔫₀ ∩ λ𝒟) = (ρ_F I/h + o(1)) y`. (From Lemmas `nc:lem:dirichlet`(a), (c), `nc:lem:weak`(i),
(iii), `nc:lem:G0` and `nc:eq:group`.) -/
def Step3Limits : Prop :=
  ∀ (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) (𝒟 : Set (mixedSpace K.F)), IsCell K 𝒟 →
    ∃ c I : ℝ, 0 < c ∧
      Tendsto (fun x : ℝ => ((dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x 𝒟 Set.univ).ncard : ℝ) *
        (Real.sqrt (Real.log (c * x)) / (c * x))) atTop
        (nhds (dProd K V a * bK K * (if Ram K = ∅ then 2 else 1) / (classNumber K.F : ℝ) * I)) ∧
      Tendsto (fun x : ℝ => ((dilSet K 𝔞 Set.univ x 𝒟 Set.univ).ncard : ℝ) / (c * x)) atTop
        (nhds (residueF K / (classNumber K.F : ℝ) * I))

/-- **(P) Lattice points in a dilated cell** (the paper: "`𝒟` is bounded with null boundary, so
`#(𝔫₀ ∩ λ𝒟) = (Leb(𝒟) + o(1)) λ^g/covol(𝔫₀)`"), with `covol(𝔫₀) = covolN K 𝔞` given by the
formula `2^{-s} √|d_F| N𝔞`. -/
def LatticeCount : Prop :=
  ∀ 𝒟 : Set (mixedSpace K.F), IsCell K 𝒟 →
    Tendsto (fun x : ℝ => ((dilSet K 𝔞 Set.univ x 𝒟 Set.univ).ncard : ℝ) / x) atTop
      (nhds ((volume 𝒟).toReal / covolN K 𝔞))

variable {K 𝔞}

/-- **Step 3 on ideals** from its two limits and the lattice point count: the elimination of
`I_𝒟`, and `b_K/ρ_F`. -/
theorem countSa_of_limits (h3 : Step3Limits K 𝔞) (hLat : LatticeCount K 𝔞) : CountSa K 𝔞 := by
  intro V a 𝒟 h𝒟 ε hε
  obtain ⟨c, I, hc, hA, hB⟩ := h3 V a 𝒟 h𝒟
  have hρ : 0 < residueF K := NumberField.dedekindZeta_residue_pos K.F
  have hh : (0 : ℝ) < (classNumber K.F : ℝ) := Nat.cast_pos.2 (classNumber_pos K.F)
  have hlim := step3_compare hc hρ hh hA hB (hLat 𝒟 h𝒟)
  have hconst : dProd K V a * bK K * (if Ram K = ∅ then 2 else 1) / residueF K *
      ((volume 𝒟).toReal / covolN K 𝔞) =
      dProd K V a * bRho K * (if Ram K = ∅ then 2 else 1) * (volume 𝒟).toReal / covolN K 𝔞 := by
    rw [← bK_div K hρ]; ring
  rw [hconst] at hlim
  have hev := (Metric.tendsto_nhds.1 hlim) ε hε
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (hev.and (eventually_gt_atTop (1 : ℝ)))
  refine ⟨x₀, fun x hx => ?_⟩
  obtain ⟨hd, hx1⟩ := hx₀ x hx
  have hsa : 0 < sa x := by
    unfold sa
    exact div_pos (by linarith) (Real.sqrt_pos.2 (Real.log_pos hx1))
  rw [Real.dist_eq] at hd
  have e : ((dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x 𝒟 Set.univ).ncard : ℝ) -
      dProd K V a * bRho K * (if Ram K = ∅ then 2 else 1) * (volume 𝒟).toReal / covolN K 𝔞 * sa x =
      (((dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x 𝒟 Set.univ).ncard : ℝ) / sa x -
        dProd K V a * bRho K * (if Ram K = ∅ then 2 else 1) * (volume 𝒟).toReal / covolN K 𝔞) *
        sa x := by
    rw [sub_mul, div_mul_cancel₀ _ hsa.ne']
  rw [e, abs_mul, abs_of_pos hsa]
  exact mul_le_mul_of_nonneg_right hd.le hsa.le

end
end EQO
end PartIV
end ArithmeticRigidity
