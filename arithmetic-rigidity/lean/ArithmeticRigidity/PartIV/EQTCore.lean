/-
# Part IV, Lemma `nc:lem:weak`(i), (iii) for continuous functions (`EQT.Core`), and `EQW.WeakTrunc`

Package `EQT*`; see the header of `EQTFinal.lean`. Paper: `hexagon/part4.tex`, Lemma `nc:lem:weak`
(general form, last paragraph of the proof), `nc:eq:group`.

## Result (axioms `propext`, `Classical.choice`, `Quot.sound`)

`Dfun_el`, `Dfun_bound`, `mass_bound`, used in `EQTFinal.lean` for
`core : EQLiterature K → LemDirichlet K → LemWeak K 𝔞 → Core K 𝔞`.

Proof. For `φ` continuous of compact support in `F_ℝ^×`, `Φ = G_φ = ∑_u φ(u ·)` is continuous and
`U`-invariant (`EQTBridge.lean`), and the two sums of `Core` are the sums over the ideals of `𝒞`
of `Φ(ν_𝔪/λ)` and `(Φσ)(ν_𝔪/λ)` (`nu_bridge`); their combination is the functional `Dfun`.
`Dfun` is linear in `Φ` (`Dfun_sum`, `Dfun_add`), bounded by `sup |Φ|` times a bounded mass
(`Dfun_bound`, `mass_bound`: Lemma `nc:lem:dirichlet`(a), (c)), and tends to `0` on the test
functions `χ(ϑ) 1_{(c, d]}(ζ)` (`Dfun_el`: Lemma `nc:lem:weak`(i), (iii) on characters, for `χ`
and, if `r = 0`, for `χ sgn_E`; here the limits `(d_a b_K/h)(1[χ = 1] + 1[r = 0, χ = sgn_E])`
and `(ρ_F/h) 1[χ = 1]` are compared). The test functions are dense (`approx`).
-/
import ArithmeticRigidity.PartIV.EQTApprox

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding Metric Bornology
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQT

open PartIII EQ EQS EQO EQW

noncomputable section

/-! ## 1. Change of scale `y = β x` -/

/-- `√(log x)/x` as a complex number. -/
def wS (x : ℝ) : ℂ := ((Real.sqrt (Real.log x) / x : ℝ) : ℂ)

theorem tendsto_log_ratio {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ => Real.log x / Real.log (β * x)) atTop (𝓝 1) := by
  have hl : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have h1 : Tendsto (fun x : ℝ => 1 / (Real.log β / Real.log x + 1)) atTop (𝓝 (1 / (0 + 1))) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.div_atTop hl).add_const 1) (by norm_num)
  rw [zero_add, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx
  rw [Real.log_mul hβ.ne' hx0.ne']
  field_simp

theorem tendsto_w_ratio {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ => Real.sqrt (Real.log x / Real.log (β * x)) * β) atTop (𝓝 β) := by
  have := ((Real.continuous_sqrt.tendsto 1).comp (tendsto_log_ratio hβ)).mul_const β
  simpa using this

/-- If `F(y) √(log y)/y → A` then `F(β x) √(log x)/x → A β`. -/
theorem scaleS {F : ℝ → ℂ} {A : ℂ} (h : Tendsto (fun y => F y * wS y) atTop (𝓝 A)) {β : ℝ}
    (hβ : 0 < β) : Tendsto (fun x => F (β * x) * wS x) atTop (𝓝 (A * β)) := by
  have h1 := h.comp (tendsto_id.const_mul_atTop hβ)
  have h2 : Tendsto (fun x : ℝ => ((Real.sqrt (Real.log x / Real.log (β * x)) * β : ℝ) : ℂ)) atTop
      (𝓝 (β : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp (tendsto_w_ratio hβ)
  refine (h1.mul h2).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_gt_atTop (1 / β)] with x hx hxβ
  have hx0 : 0 < x := by linarith
  have hβx : 1 < β * x := by
    rw [div_lt_iff₀ hβ] at hxβ; linarith [mul_comm x β]
  have hl1 : 0 < Real.log x := Real.log_pos hx
  have hl2 : 0 < Real.log (β * x) := Real.log_pos hβx
  have hs2 : Real.sqrt (Real.log (β * x)) ≠ 0 := (Real.sqrt_pos.2 hl2).ne'
  simp only [Function.comp_apply, id]
  unfold wS
  rw [mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [Real.sqrt_div hl1.le]
  field_simp

/-- If `F(y)/y → A` then `F(β x)/x → A β`. -/
theorem scaleA {F : ℝ → ℂ} {A : ℂ} (h : Tendsto (fun y : ℝ => F y / (y : ℂ)) atTop (𝓝 A)) {β : ℝ}
    (hβ : 0 < β) : Tendsto (fun x : ℝ => F (β * x) / (x : ℂ)) atTop (𝓝 (A * β)) := by
  have h1 := (h.comp (tendsto_id.const_mul_atTop hβ)).mul_const (β : ℂ)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hβ0 : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  simp only [Function.comp_apply, id]
  push_cast
  field_simp

/-- `F(y) = (c + o(1)) y/√(log y)` in the form `F(y) √(log y)/y → c`. -/
theorem tendsto_of_isNegl {F : ℝ → ℂ} {c : ℝ}
    (h : IsNegl (fun y => F y - ((c * (y / Real.sqrt (Real.log y)) : ℝ) : ℂ))) :
    Tendsto (fun y => F y * wS y) atTop (𝓝 (c : ℂ)) := by
  unfold IsNegl at h
  have h1 := h.add_const (c : ℂ)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
  have hl : Real.sqrt (Real.log y) ≠ 0 := (Real.sqrt_pos.2 (Real.log_pos hy)).ne'
  have hy0 : y ≠ 0 := by positivity
  have hlc : ((Real.sqrt (Real.log y) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0
  unfold wS
  push_cast
  field_simp
  ring

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## 2. The functional `Dfun` -/

/-- `N𝔫₀`. -/
def nN : ℝ := ((FractionalIdeal.absNorm (n0 K 𝔞) : ℚ) : ℝ)

/-- `σ = 1 + 1[r = 0] sgn_E`, complex valued. -/
def sigC (t : mixedSpace K.F) : ℂ := 1 + if Ram K = ∅ then sgnEinf K t else 0

/-- `(√(log x)/x) ∑_{𝔪 ∈ S_a ∩ 𝒞} Ψ(ν_𝔪/λ) - (d_a b_K/ρ_F) (1/x) ∑_{𝔪 ∈ 𝒞} (Ψσ)(ν_𝔪/λ)`, the sums
over `N𝔪 ≤ b x/N𝔫₀` (i.e. `|N(ν_𝔪/λ)| ≤ b`). -/
def Dfun (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) (b x : ℝ) (Ψ : mixedSpace K.F → ℂ) : ℂ :=
  idealSum K (Sa K V a) (thetaFn K 𝔞 Ψ x) (b / nN K 𝔞 * x) * wS x -
    ((dProd K V a * bK K / residueF K : ℝ) : ℂ) *
      (idealSum K {𝔪 | 𝔪 ≠ ⊥} (thetaFn K 𝔞 (fun t => Ψ t * sigC K t) x) (b / nN K 𝔞 * x) /
        (x : ℂ))

variable {K 𝔞}

theorem nN_pos (h𝔞 : 𝔞 ≠ 0) : 0 < nN K 𝔞 := EQS.absNormN_pos K 𝔞 h𝔞

theorem Sa_ne_bot {V : Finset (PrimeF K)} {a : PrimeF K → ℕ} :
    ∀ 𝔪 ∈ Sa K V a, 𝔪 ≠ ⊥ := fun _ h => h.1.1

theorem thetaFn_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (Ψ : ι → mixedSpace K.F → ℂ) (x : ℝ)
    (𝔪 : Ideal (𝓞 K.F)) :
    thetaFn K 𝔞 (fun t => ∑ i ∈ s, c i * Ψ i t) x 𝔪 = ∑ i ∈ s, c i * thetaFn K 𝔞 (Ψ i) x 𝔪 := by
  unfold thetaFn
  split_ifs
  · rfl
  · simp

theorem thetaFn_add (Ψ₁ Ψ₂ : mixedSpace K.F → ℂ) (x : ℝ) (𝔪 : Ideal (𝓞 K.F)) :
    thetaFn K 𝔞 (fun t => Ψ₁ t + Ψ₂ t) x 𝔪 = thetaFn K 𝔞 Ψ₁ x 𝔪 + thetaFn K 𝔞 Ψ₂ x 𝔪 := by
  unfold thetaFn
  split_ifs
  · rfl
  · simp

theorem idealSum_add (𝒜 : Set (Ideal (𝓞 K.F))) (f g : Ideal (𝓞 K.F) → ℂ) (y : ℝ) :
    idealSum K 𝒜 (fun 𝔪 => f 𝔪 + g 𝔪) y = idealSum K 𝒜 f y + idealSum K 𝒜 g y := by
  unfold idealSum
  rw [finsum_mem_eq_finite_toFinset_sum _ (idealSet_finite K 𝒜 y),
    finsum_mem_eq_finite_toFinset_sum _ (idealSet_finite K 𝒜 y),
    finsum_mem_eq_finite_toFinset_sum _ (idealSet_finite K 𝒜 y), Finset.sum_add_distrib]

theorem Dfun_sum {ι : Type*} (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) (b x : ℝ) (s : Finset ι)
    (c : ι → ℂ) (Ψ : ι → mixedSpace K.F → ℂ) :
    Dfun K 𝔞 V a b x (fun t => ∑ i ∈ s, c i * Ψ i t) = ∑ i ∈ s, c i * Dfun K 𝔞 V a b x (Ψ i) := by
  unfold Dfun
  have h1 : idealSum K (Sa K V a) (thetaFn K 𝔞 (fun t => ∑ i ∈ s, c i * Ψ i t) x)
      (b / nN K 𝔞 * x) =
      ∑ i ∈ s, c i * idealSum K (Sa K V a) (thetaFn K 𝔞 (Ψ i) x) (b / nN K 𝔞 * x) := by
    rw [← idealSum_sum]
    exact idealSum_congr K (fun 𝔪 _ => thetaFn_sum s c Ψ x 𝔪) _
  have h2 : idealSum K {𝔪 | 𝔪 ≠ ⊥}
      (thetaFn K 𝔞 (fun t => (∑ i ∈ s, c i * Ψ i t) * sigC K t) x) (b / nN K 𝔞 * x) =
      ∑ i ∈ s, c i * idealSum K {𝔪 | 𝔪 ≠ ⊥} (thetaFn K 𝔞 (fun t => Ψ i t * sigC K t) x)
        (b / nN K 𝔞 * x) := by
    have e : (fun t => (∑ i ∈ s, c i * Ψ i t) * sigC K t) =
        fun t => ∑ i ∈ s, c i * (Ψ i t * sigC K t) := by
      funext t
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [e, ← idealSum_sum]
    exact idealSum_congr K (fun 𝔪 _ => thetaFn_sum s c (fun i t => Ψ i t * sigC K t) x 𝔪) _
  rw [h1, h2, Finset.sum_mul, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Dfun_sum' {ι : Type*} (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) (b x : ℝ) (s : Finset ι)
    (Ψ : ι → mixedSpace K.F → ℂ) :
    Dfun K 𝔞 V a b x (fun t => ∑ i ∈ s, Ψ i t) = ∑ i ∈ s, Dfun K 𝔞 V a b x (Ψ i) := by
  have := Dfun_sum (𝔞 := 𝔞) V a b x s (fun _ => 1) Ψ
  simpa using this

theorem Dfun_add (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) (b x : ℝ)
    (Ψ₁ Ψ₂ : mixedSpace K.F → ℂ) :
    Dfun K 𝔞 V a b x (fun t => Ψ₁ t + Ψ₂ t) =
      Dfun K 𝔞 V a b x Ψ₁ + Dfun K 𝔞 V a b x Ψ₂ := by
  unfold Dfun
  have e : (fun t => (Ψ₁ t + Ψ₂ t) * sigC K t) =
      fun t => Ψ₁ t * sigC K t + Ψ₂ t * sigC K t := funext fun t => add_mul _ _ _
  rw [e, idealSum_congr K (fun 𝔪 _ => thetaFn_add Ψ₁ Ψ₂ x 𝔪), idealSum_add,
    idealSum_congr K (fun 𝔪 _ => thetaFn_add (fun t => Ψ₁ t * sigC K t)
      (fun t => Ψ₂ t * sigC K t) x 𝔪), idealSum_add]
  ring

/-! ## 3. The bound for `Dfun` -/

theorem norm_idealSum_le {𝒜 : Set (Ideal (𝓞 K.F))} {f : Ideal (𝓞 K.F) → ℂ} {η : ℝ}
    (h : ∀ 𝔪 ∈ 𝒜, ‖f 𝔪‖ ≤ η) (y : ℝ) :
    ‖idealSum K 𝒜 f y‖ ≤ η * (({𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ 𝒜 ∧
      (Ideal.absNorm 𝔪 : ℝ) ≤ y}).ncard : ℝ) := by
  unfold idealSum
  rw [finsum_mem_eq_finite_toFinset_sum _ (idealSet_finite K 𝒜 y),
    Set.ncard_eq_toFinset_card _ (idealSet_finite K 𝒜 y), mul_comm, ← nsmul_eq_mul,
    ← Finset.sum_const]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun 𝔪 h𝔪 => ?_)
  rw [Set.Finite.mem_toFinset] at h𝔪
  exact h 𝔪 h𝔪.1

theorem norm_thetaFn_le (h𝔞 : 𝔞 ≠ 0) {x : ℝ} (hx : 0 < x) {𝔪 : Ideal (𝓞 K.F)} (h𝔪 : 𝔪 ≠ ⊥)
    {Ψ : mixedSpace K.F → ℂ} {η : ℝ} (hη : 0 ≤ η) (hΨ : ∀ t ∈ Om K, ‖Ψ t‖ ≤ η) :
    ‖thetaFn K 𝔞 Ψ x 𝔪‖ ≤ η := by
  unfold thetaFn
  split_ifs with h
  · exact hΨ _ (pt_mem_Om hx (gen_ne_zero h𝔞 h𝔪 h))
  · simpa using hη

theorem norm_sigC_le (t : mixedSpace K.F) : ‖sigC K t‖ ≤ 2 := by
  unfold sigC
  split_ifs
  · calc ‖(1 : ℂ) + sgnEinf K t‖ ≤ ‖(1 : ℂ)‖ + ‖sgnEinf K t‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith [norm_sgnEinf_le (K := K) t]
      _ = 2 := by norm_num
  · simp

theorem norm_wS {x : ℝ} (hx : 1 < x) : ‖wS x‖ = Real.sqrt (Real.log x) / x := by
  unfold wS
  rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by linarith))]

/-- The total mass of the two sums. -/
def mass (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) (b x : ℝ) : ℝ :=
  (({𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ Sa K V a ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ b / nN K 𝔞 * x}).ncard : ℝ) *
      (Real.sqrt (Real.log x) / x) +
    dProd K V a * bK K / residueF K *
      (2 * (({𝔪 : Ideal (𝓞 K.F) | 𝔪 ≠ ⊥ ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ b / nN K 𝔞 * x}).ncard : ℝ) / x)

theorem kappa_nonneg (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) :
    0 ≤ dProd K V a * bK K / residueF K :=
  div_nonneg (mul_nonneg (dProd_nonneg V a) (Real.sqrt_nonneg _))
    (NumberField.dedekindZeta_residue_pos K.F).le

theorem Dfun_bound (h𝔞 : 𝔞 ≠ 0) (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) (b : ℝ) {x : ℝ}
    (hx : 1 < x) {Ψ : mixedSpace K.F → ℂ} {η : ℝ} (hη : 0 ≤ η) (hΨ : ∀ t ∈ Om K, ‖Ψ t‖ ≤ η) :
    ‖Dfun K 𝔞 V a b x Ψ‖ ≤ η * mass (𝔞 := 𝔞) V a b x := by
  have hx0 : 0 < x := by linarith
  have hκ := kappa_nonneg (K := K) V a
  have h1 := norm_idealSum_le (K := K) (𝒜 := Sa K V a) (f := thetaFn K 𝔞 Ψ x) (η := η)
    (fun 𝔪 h𝔪 => norm_thetaFn_le h𝔞 hx0 (Sa_ne_bot 𝔪 h𝔪) hη hΨ) (b / nN K 𝔞 * x)
  have h2 : ‖idealSum K {𝔪 | 𝔪 ≠ ⊥} (thetaFn K 𝔞 (fun t => Ψ t * sigC K t) x)
      (b / nN K 𝔞 * x)‖ ≤ η * 2 * (({𝔪 : Ideal (𝓞 K.F) | 𝔪 ≠ ⊥ ∧
        (Ideal.absNorm 𝔪 : ℝ) ≤ b / nN K 𝔞 * x}).ncard : ℝ) :=
    norm_idealSum_le (K := K) (𝒜 := {𝔪 | 𝔪 ≠ ⊥})
      (f := thetaFn K 𝔞 (fun t => Ψ t * sigC K t) x) (η := η * 2)
      (fun 𝔪 h𝔪 => norm_thetaFn_le h𝔞 hx0 h𝔪 (by positivity) fun t ht => by
        rw [norm_mul]
        exact mul_le_mul (hΨ t ht) (norm_sigC_le t) (norm_nonneg _) hη) (b / nN K 𝔞 * x)
  have hw : 0 ≤ Real.sqrt (Real.log x) / x := div_nonneg (Real.sqrt_nonneg _) hx0.le
  unfold Dfun mass
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_div, norm_wS hx, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hκ, Real.norm_of_nonneg hx0.le]
  have h3 := mul_le_mul_of_nonneg_right h1 hw
  have h4 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hx0.le) hκ
  refine (add_le_add h3 h4).trans (le_of_eq ?_)
  ring

/-- **The masses are bounded** (Lemma `nc:lem:dirichlet`(a), (c)). -/
theorem mass_bound (hD : LemDirichlet K) (h𝔞 : 𝔞 ≠ 0) (V : Finset (PrimeF K)) (a : PrimeF K → ℕ)
    {b : ℝ} (hb : 0 < b) : ∃ M : ℝ, 0 < M ∧ ∀ᶠ x in atTop, mass (𝔞 := 𝔞) V a b x ≤ M := by
  have hβ : 0 < b / nN K 𝔞 := div_pos hb (nN_pos h𝔞)
  have hκ := kappa_nonneg (K := K) V a
  have hS0 : Tendsto (fun y : ℝ => ((({𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ Sa K V a ∧
      (Ideal.absNorm 𝔪 : ℝ) ≤ y}).ncard : ℝ) : ℂ) * wS y) atTop
      (𝓝 ((dProd K V a * bK K : ℝ) : ℂ)) := by
    have := (Complex.continuous_ofReal.tendsto _).comp (hD.1 V a)
    refine this.congr fun y => ?_
    simp only [Function.comp_apply]
    unfold wS
    push_cast
    rfl
  have hA0 : Tendsto (fun y : ℝ => ((({𝔪 : Ideal (𝓞 K.F) | 𝔪 ≠ ⊥ ∧
      (Ideal.absNorm 𝔪 : ℝ) ≤ y}).ncard : ℝ) : ℂ) / (y : ℂ)) atTop
      (𝓝 ((residueF K : ℝ) : ℂ)) := by
    have := (Complex.continuous_ofReal.tendsto _).comp hD.2.2.1
    refine this.congr fun y => ?_
    simp only [Function.comp_apply]
    push_cast
    rfl
  have hS := (scaleS hS0 hβ).norm
  have hA := (scaleA hA0 hβ).norm
  refine ⟨(‖((dProd K V a * bK K : ℝ) : ℂ) * ((b / nN K 𝔞 : ℝ) : ℂ)‖ + 1) +
    dProd K V a * bK K / residueF K *
      (2 * (‖((residueF K : ℝ) : ℂ) * ((b / nN K 𝔞 : ℝ) : ℂ)‖ + 1)), ?_, ?_⟩
  · have := norm_nonneg (((dProd K V a * bK K : ℝ) : ℂ) * ((b / nN K 𝔞 : ℝ) : ℂ))
    have := norm_nonneg (((residueF K : ℝ) : ℂ) * ((b / nN K 𝔞 : ℝ) : ℂ))
    positivity
  · filter_upwards [hS.eventually (gt_mem_nhds (lt_add_one _)),
      hA.eventually (gt_mem_nhds (lt_add_one _)), eventually_gt_atTop (1 : ℝ)] with x h1 h2 hx
    have hx0 : 0 < x := by linarith
    rw [norm_mul, norm_wS hx, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h1
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg hx0.le] at h2
    unfold mass
    refine add_le_add h1.le (mul_le_mul_of_nonneg_left ?_ hκ)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h2.le (by norm_num)

/-! ## 4. `Dfun` on the test functions `ω(ϑ) 1_{(c, d]}(ζ)` -/

theorem norm_pt {x : ℝ} (hx : 0 < x) (ν : K.F) :
    mixedEmbedding.norm (pt K x ν) = ((|Algebra.norm ℚ ν| : ℚ) : ℝ) / x := by
  rw [pt_eq, mixedEmbedding.norm_smul, mixedEmbedding.norm_eq_norm,
    abs_of_pos (inv_pos.2 (EQ.lam_pos K hx)), inv_pow, EQL.lam_pow K hx, inv_mul_eq_div]

theorem norm_pt_gen {x : ℝ} (hx : 0 < x) {𝔪 : Ideal (𝓞 K.F)} (h : IsPr K 𝔞 𝔪) :
    mixedEmbedding.norm (pt K x (gen K 𝔞 𝔪)) = (Ideal.absNorm 𝔪 : ℝ) * nN K 𝔞 / x := by
  rw [norm_pt hx, EQS.abs_norm_eq K 𝔞 (gen_spec h)]
  rfl

theorem thetaFn_el (h𝔞 : 𝔞 ≠ 0) {ω : mixedSpace K.F → ℂ} (hω : IsInfChar0 K ω) {x : ℝ}
    (hx : 0 < x) {𝔪 : Ideal (𝓞 K.F)} (h𝔪 : 𝔪 ≠ ⊥) (c d : ℝ) :
    thetaFn K 𝔞 (el K c d ω) x 𝔪 =
      (if c / nN K 𝔞 * x < (Ideal.absNorm 𝔪 : ℝ) ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ d / nN K 𝔞 * x
        then 1 else 0) * thetaChar K 𝔞 ω 𝔪 := by
  have hn := nN_pos h𝔞
  rw [thetaChar_eq_thetaFn h𝔞 hω hx h𝔪]
  unfold thetaFn
  by_cases h : IsPr K 𝔞 𝔪
  · rw [if_pos h, if_pos h]
    unfold el
    rw [norm_pt_gen hx h]
    congr 1
    refine if_congr ?_ rfl rfl
    rw [lt_div_iff₀ hx, div_le_iff₀ hx, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hn,
      le_div_iff₀ hn]
  · rw [if_neg h, if_neg h, mul_zero]

theorem idealSum_ite (𝒜 : Set (Ideal (𝓞 K.F))) (υ : Ideal (𝓞 K.F) → ℂ) {y y₃ : ℝ} (h : y ≤ y₃) :
    idealSum K 𝒜 υ y = ∑ 𝔪 ∈ (idealSet_finite K 𝒜 y₃).toFinset,
      if (Ideal.absNorm 𝔪 : ℝ) ≤ y then υ 𝔪 else 0 := by
  unfold idealSum
  rw [finsum_mem_eq_finite_toFinset_sum _ (idealSet_finite K 𝒜 y), ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext 𝔪
  simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Set.mem_ofPred_eq]
  exact ⟨fun h1 => ⟨⟨h1.1, h1.2.trans h⟩, h1.2⟩, fun h1 => ⟨h1.1.1, h1.2⟩⟩

theorem idealSum_window (𝒜 : Set (Ideal (𝓞 K.F))) (υ : Ideal (𝓞 K.F) → ℂ) {y₁ y₂ y₃ : ℝ}
    (h12 : y₁ ≤ y₂) (h23 : y₂ ≤ y₃) :
    idealSum K 𝒜 (fun 𝔪 => (if y₁ < (Ideal.absNorm 𝔪 : ℝ) ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y₂
      then 1 else 0) * υ 𝔪) y₃ = idealSum K 𝒜 υ y₂ - idealSum K 𝒜 υ y₁ := by
  rw [idealSum_ite 𝒜 υ h23, idealSum_ite 𝒜 υ (h12.trans h23), ← Finset.sum_sub_distrib]
  unfold idealSum
  rw [finsum_mem_eq_finite_toFinset_sum _ (idealSet_finite K 𝒜 y₃)]
  refine Finset.sum_congr rfl fun 𝔪 _ => ?_
  by_cases h1 : (Ideal.absNorm 𝔪 : ℝ) ≤ y₁
  · rw [if_neg (fun h => not_lt.2 h1 h.1), if_pos (h1.trans h12), if_pos h1, zero_mul, sub_self]
  · by_cases h2 : (Ideal.absNorm 𝔪 : ℝ) ≤ y₂
    · rw [if_pos ⟨not_le.1 h1, h2⟩, if_pos h2, if_neg h1, one_mul, sub_zero]
    · rw [if_neg (fun h => h2 h.2), if_neg h2, if_neg h1, zero_mul, sub_zero]

theorem el_window (h𝔞 : 𝔞 ≠ 0) {ω : mixedSpace K.F → ℂ} (hω : IsInfChar0 K ω) {x : ℝ}
    (hx : 0 < x) {𝒜 : Set (Ideal (𝓞 K.F))} (h𝒜 : ∀ 𝔪 ∈ 𝒜, 𝔪 ≠ ⊥) {c d b : ℝ} (hcd : c ≤ d)
    (hdb : d ≤ b) :
    idealSum K 𝒜 (thetaFn K 𝔞 (el K c d ω) x) (b / nN K 𝔞 * x) =
      idealSum K 𝒜 (thetaChar K 𝔞 ω) (d / nN K 𝔞 * x) -
        idealSum K 𝒜 (thetaChar K 𝔞 ω) (c / nN K 𝔞 * x) := by
  have hn := nN_pos h𝔞
  rw [idealSum_congr K (fun 𝔪 h => thetaFn_el h𝔞 hω hx (h𝒜 𝔪 h) c d)]
  exact idealSum_window 𝒜 _
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcd hn.le) hx.le)
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdb hn.le) hx.le)

/-! ### `sgn_E` as a character of `𝕋_F` when `r = 0` -/

theorem sgnEinf_smul {c : ℝ} (hc : 0 < c) (x : mixedSpace K.F) :
    sgnEinf K (c • x) = sgnEinf K x := by
  rw [EQX.sgnEinf_eq, EQX.sgnEinf_eq]
  refine Finset.prod_congr rfl fun ρ _ => ?_
  have : (c • x).1 ρ = c * x.1 ρ := rfl
  rw [this, sign_mul, sign_pos hc, one_mul]

theorem sgnEinf_eu (hL : EQLiterature K) (h0 : Ram K = ∅) (u : (𝓞 K.F)ˣ) :
    sgnEinf K (eu K u) = 1 := by
  have hu : ((u : 𝓞 K.F) : K.F) ≠ 0 := by
    have := u.ne_zero
    exact_mod_cast this
  unfold eu
  rw [← EQX.sgnE_eq_sgnEinf hu]
  exact ((hasseC (K := K) (𝔞 := 0) hL.symbols hL.product) h0).2.1 u

theorem sgnEinf_mul_self {x : mixedSpace K.F} (hx : x ∈ Om K) :
    sgnEinf K x * sgnEinf K x = 1 := by
  rw [EQX.sgnEinf_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun ρ _ => ?_
  by_cases hρ : IsEuclidean K ρ.1
  · simp only [hρ, ↓reduceIte]
    rcases EQX.signC_mul_self (EQX.real_coord_ne_zero hx ρ) with h | h <;> rw [h] <;> norm_num
  · simp [hρ]

/-- `ω sgn_E` is a character of `𝕋_F` if `r = 0`. -/
theorem isTorusChar_mul_sgn (hL : EQLiterature K) (h0 : Ram K = ∅) {ω : mixedSpace K.F → ℂ}
    (hω : IsTorusChar K ω) : IsTorusChar K fun t => ω t * sgnEinf K t := by
  have hs := EQX.sgnEinf_isInfChar K
  obtain ⟨⟨⟨hc, hm, hn⟩, hsc⟩, hu⟩ := hω
  refine ⟨⟨⟨hc.mul hs.1, fun x y hx hy => ?_, fun x hx => ?_⟩, fun c x hc0 hx => ?_⟩, fun u => ?_⟩
  · show ω (x * y) * sgnEinf K (x * y) = ω x * sgnEinf K x * (ω y * sgnEinf K y)
    rw [hm x y hx hy, hs.2.1 x y hx hy]; ring
  · show ‖ω x * sgnEinf K x‖ = 1
    rw [norm_mul, hn x hx, hs.2.2 x hx, one_mul]
  · show ω (c • x) * sgnEinf K (c • x) = ω x * sgnEinf K x
    rw [hsc c x hc0 hx, sgnEinf_smul hc0]
  · show ω (mixedEmbedding K.F ((u : 𝓞 K.F) : K.F)) * sgnEinf K (eu K u) = 1
    rw [hu u, sgnEinf_eu hL h0 u, one_mul]

theorem sigC_unit (hL : EQLiterature K) (u : (𝓞 K.F)ˣ) {t : mixedSpace K.F} (ht : t ∈ Om K) :
    sigC K (eu K u * t) = sigC K t := by
  unfold sigC
  by_cases h0 : Ram K = ∅
  · have hm := (EQX.sgnEinf_isInfChar K).2.1 (eu K u) t (unitEmb_mem_Om u) ht
    rw [if_pos h0, if_pos h0, hm, sgnEinf_eu hL h0 u, one_mul]
  · rw [if_neg h0, if_neg h0]

variable (K)

/-- `1[ω = 1]`. -/
def ind1 (ω : mixedSpace K.F → ℂ) : ℝ :=
  if ∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = 1 then 1 else 0

/-- `1[r = 0, ω = sgn_E]`. -/
def ind2 (ω : mixedSpace K.F → ℂ) : ℝ :=
  if Ram K = ∅ ∧ ∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = sgnEinf K x then 1 else 0

variable {K}

/-- **`Dfun` tends to `0` on the test functions** (Lemma `nc:lem:weak`(i), (iii) on
characters). -/
theorem Dfun_el (hL : EQLiterature K) (hW : LemWeak K 𝔞) (h𝔞 : 𝔞 ≠ 0) (V : Finset (PrimeF K))
    (a : PrimeF K → ℕ) {b c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (hdb : d ≤ b)
    {ω : mixedSpace K.F → ℂ} (hω : IsTorusChar K ω) :
    Tendsto (fun x => Dfun K 𝔞 V a b x (el K c d ω)) atTop (𝓝 0) := by
  obtain ⟨hW1, -, hW3⟩ := hW h𝔞
  have hn := nN_pos h𝔞
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  have hρ : residueF K ≠ 0 := (NumberField.dedekindZeta_residue_pos K.F).ne'
  have hh : ((classNumber K.F : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 (classNumber_pos K.F).ne'
  -- the limits on a character
  have hSlim : ∀ β : ℝ, 0 < β → Tendsto (fun x => idealSum K (Sa K V a) (thetaChar K 𝔞 ω) (β * x) *
      wS x) atTop (𝓝 (((dProd K V a * bK K / (classNumber K.F : ℝ) * (ind1 K ω + ind2 K ω) : ℝ) : ℂ) *
        (β : ℂ))) := fun β hβ => scaleS (tendsto_of_isNegl (hW1 V a ω hω)) hβ
  have hAlim : ∀ ω' : mixedSpace K.F → ℂ, IsTorusChar K ω' → ∀ β : ℝ, 0 < β →
      Tendsto (fun x : ℝ => idealSum K {𝔪 | 𝔪 ≠ ⊥} (thetaChar K 𝔞 ω') (β * x) / (x : ℂ)) atTop
        (𝓝 (((residueF K / (classNumber K.F : ℝ) * ind1 K ω' : ℝ) : ℂ) * (β : ℂ))) :=
    fun ω' hω' β hβ => scaleA (hW3 ω' hω') hβ
  have hS := (hSlim (d / nN K 𝔞) (div_pos hd hn)).sub (hSlim (c / nN K 𝔞) (div_pos hc hn))
  have hA : ∀ ω' : mixedSpace K.F → ℂ, IsTorusChar K ω' → Tendsto (fun x : ℝ =>
      idealSum K {𝔪 | 𝔪 ≠ ⊥} (thetaFn K 𝔞 (el K c d ω') x) (b / nN K 𝔞 * x) / (x : ℂ)) atTop
      (𝓝 (((residueF K / (classNumber K.F : ℝ) * ind1 K ω' : ℝ) : ℂ) * ((d / nN K 𝔞 : ℝ) : ℂ) -
        ((residueF K / (classNumber K.F : ℝ) * ind1 K ω' : ℝ) : ℂ) * ((c / nN K 𝔞 : ℝ) : ℂ))) := by
    intro ω' hω'
    refine ((hAlim ω' hω' _ (div_pos hd hn)).sub (hAlim ω' hω' _ (div_pos hc hn))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [el_window h𝔞 hω'.1 hx (fun _ h => h) hcd hdb, sub_div]
  have hS' : Tendsto (fun x : ℝ => idealSum K (Sa K V a) (thetaFn K 𝔞 (el K c d ω) x)
      (b / nN K 𝔞 * x) * wS x) atTop
      (𝓝 (((dProd K V a * bK K / (classNumber K.F : ℝ) * (ind1 K ω + ind2 K ω) : ℝ) : ℂ) *
          ((d / nN K 𝔞 : ℝ) : ℂ) -
        ((dProd K V a * bK K / (classNumber K.F : ℝ) * (ind1 K ω + ind2 K ω) : ℝ) : ℂ) *
          ((c / nN K 𝔞 : ℝ) : ℂ))) := by
    refine hS.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [el_window h𝔞 hω.1 hx Sa_ne_bot hcd hdb, sub_mul]
  have hL0 : ∀ {f : ℝ → ℂ} {L : ℂ}, Tendsto f atTop (𝓝 L) → L = 0 →
      (∀ x, f x = Dfun K 𝔞 V a b x (el K c d ω)) →
      Tendsto (fun x => Dfun K 𝔞 V a b x (el K c d ω)) atTop (𝓝 0) :=
    fun h1 h2 h3 => h2 ▸ h1.congr h3
  by_cases h0 : Ram K = ∅
  · -- `r = 0`: `el ω σ = el ω + el (ω sgn_E)`
    have hω' := isTorusChar_mul_sgn hL h0 hω
    have e : (fun t => el K c d ω t * sigC K t) =
        fun t => el K c d ω t + el K c d (fun t => ω t * sgnEinf K t) t := by
      funext t
      unfold sigC el
      rw [if_pos h0]; ring
    have hlim := hS'.sub (((hA ω hω).add (hA _ hω')).const_mul
      ((dProd K V a * bK K / residueF K : ℝ) : ℂ))
    have hiff : (∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x * sgnEinf K x = 1) ↔
        (Ram K = ∅ ∧ ∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = sgnEinf K x) := by
      constructor
      · intro h
        refine ⟨h0, fun x hx => ?_⟩
        have h1 := h x hx
        have h2 := sgnEinf_mul_self (K := K) (x := x) hx
        calc ω x = ω x * (sgnEinf K x * sgnEinf K x) := by rw [h2, mul_one]
          _ = ω x * sgnEinf K x * sgnEinf K x := by ring
          _ = sgnEinf K x := by rw [h1, one_mul]
      · rintro ⟨-, h⟩ x hx
        rw [h x hx, sgnEinf_mul_self (K := K) (x := x) hx]
    have hi : ind2 K ω = ind1 K (fun t => ω t * sgnEinf K t) := by
      unfold ind1 ind2
      exact (if_congr hiff rfl rfl).symm
    refine hL0 hlim ?_ fun x => ?_
    swap
    · unfold Dfun
      rw [e, idealSum_congr K (fun 𝔪 _ => thetaFn_add (el K c d ω)
        (el K c d (fun t => ω t * sgnEinf K t)) x 𝔪), idealSum_add, add_div]
    rw [hi]
    push_cast
    field_simp
    ring
  · have e : (fun t => el K c d ω t * sigC K t) = el K c d ω := by
      funext t
      unfold sigC
      rw [if_neg h0, add_zero, mul_one]
    have hlim := hS'.sub ((hA ω hω).const_mul ((dProd K V a * bK K / residueF K : ℝ) : ℂ))
    refine hL0 hlim ?_ fun x => ?_
    swap
    · unfold Dfun
      rw [e]
    have hfalse : ¬ (Ram K = ∅ ∧
        ∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = sgnEinf K x) := fun h => h0 h.1
    have hi : ind2 K ω = 0 := by
      unfold ind2
      rw [if_neg hfalse]
    rw [hi]
    push_cast
    field_simp
    ring

end
end EQT
end PartIV
end ArithmeticRigidity
