/-
# Part IV, Lemma `nc:lem:weak`, the end of the proof, and the truncation of Steps 2 and 3,
in abstract form

Paper: `hexagon/part4.tex`, last paragraph of the proof of Lemma `nc:lem:weak` (lines 968 to 978)
and "the same truncation" in Steps 2 and 3 of the proof of Proposition `nc:prop:onecell`.
No number field occurs in this file. All results have axioms `propext`, `Classical.choice`,
`Quot.sound`.

* `trunc_limit` (**truncation**): if `Y_ζ(x) → a I(ζ)`, `T_ζ(x) → b I(ζ)` (`b > 0`) for every
  `ζ > 0` and `|Y - Y_ζ|, |T - T_ζ| ≤ δ(ζ)` eventually, `δ(ζ) → 0` as `ζ → 0+`, then `I(ζ)` has a
  limit `I₀` as `ζ → 0+` and `Y → a I₀`, `T → b I₀`. (Used in `EQWSteps.lean`.)
* `avg s w c θ f y = ∑_{i ∈ s(y)} w_y(i) c(i) f(θ_y(i))` (weights `w ≥ 0`, twist `|c| ≤ 1`), a
  model of `m^ξ_y(f)`; `ravg` is the untwisted real sum.
* `char_to_cont`, `char_to_cont_zero` (**(SW)**): on a compact abelian group `G`, if the sums of
  all continuous characters converge (tend to `0`) and the mass is bounded, then the sums of all
  continuous functions converge (tend to `0`). Hypothesis: (L) `EQ.CharactersDense`.
* `RiemannType`: `f` is squeezed, for every `ε`, between two test functions whose sums differ by
  at most `ε` eventually.
* `squeeze_pos`, `squeeze_twist` (**the sandwich**): convergence on the test functions gives
  convergence on the functions of Riemann type; in the twisted case from
  `|m^ξ_y(f)| ≤ |m^ξ_y(f₁)| + m^1_y(f₂ - f₁)`.
* `riemann_of_characters`, `riemann_twist_of_characters`: the two steps combined: if the sums of
  all continuous characters converge, the sums of every function of Riemann type (for example the
  indicator function of a set squeezed between continuous functions) converge.

Not done here: the variable `ζ ∈ [0, 1]` (the test functions `ω(ϑ) 1_{[0, ζ₀]}(ζ)`: step functions
in `ζ`, "uniform continuity in `ζ`"); that a bounded function with `𝗆`-null set of discontinuities
is of Riemann type (regularity of `𝗆`); the identification of the limit with `∫ f d𝗆`. `𝕋_F` is not
constructed in the project, so these theorems are not yet applied to it (see `EQWSteps.lean`).
-/
import ArithmeticRigidity.PartIV.EQClassical

open Filter Topology

namespace ArithmeticRigidity
namespace PartIV
namespace EQW

/-! ## 1. Truncation (the passage `ζ₀ → 0` in Steps 2 and 3) -/

/-- If `Y_ζ(x) → a I(ζ)` for each `ζ > 0`, `|Y - Y_ζ| ≤ δ(ζ)` eventually, and `I(ζ) → I₀`,
`δ(ζ) → 0` as `ζ → 0+`, then `Y(x) → a I₀`. -/
theorem trunc_aux {Y : ℝ → ℝ} {Yz : ℝ → ℝ → ℝ} {I δ : ℝ → ℝ} {a I₀ : ℝ}
    (hδ : Tendsto δ (𝓝[>] 0) (𝓝 0)) (hI : Tendsto I (𝓝[>] 0) (𝓝 I₀))
    (hY : ∀ ζ, 0 < ζ → Tendsto (Yz ζ) atTop (𝓝 (a * I ζ)))
    (hYe : ∀ ζ, 0 < ζ → ∀ᶠ x in atTop, |Y x - Yz ζ x| ≤ δ ζ) :
    Tendsto Y atTop (𝓝 (a * I₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), dist (δ ζ) 0 < ε / 3 := Metric.tendsto_nhds.1 hδ _ (by positivity)
  have h2 : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), dist (a * I ζ) (a * I₀) < ε / 3 :=
    Metric.tendsto_nhds.1 (hI.const_mul a) _ (by positivity)
  obtain ⟨ζ, ⟨hζ1, hζ2⟩, hζ0⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have hζ0' : 0 < ζ := hζ0
  have h3 := Metric.tendsto_nhds.1 (hY ζ hζ0') (ε / 3) (by positivity)
  filter_upwards [h3, hYe ζ hζ0'] with x hx3 hx4
  rw [Real.dist_eq] at hζ1 hζ2 hx3 ⊢
  rw [sub_zero] at hζ1
  have hd : δ ζ < ε / 3 := lt_of_le_of_lt (le_abs_self _) hζ1
  calc |Y x - a * I₀| = |(Y x - Yz ζ x) + (Yz ζ x - a * I ζ) + (a * I ζ - a * I₀)| := by ring_nf
    _ ≤ |Y x - Yz ζ x| + |Yz ζ x - a * I ζ| + |a * I ζ - a * I₀| := abs_add_three _ _ _
    _ < ε := by linarith

/-- **Truncation**: if `Y_ζ(x) → a I(ζ)` and `T_ζ(x) → b I(ζ)` (`b > 0`) for each `ζ > 0`, and
`|Y - Y_ζ|, |T - T_ζ| ≤ δ(ζ)` eventually with `δ(ζ) → 0` as `ζ → 0+`, then `I(ζ)` has a limit `I₀`
as `ζ → 0+`, `Y(x) → a I₀` and `T(x) → b I₀`. -/
theorem trunc_limit {Y T : ℝ → ℝ} {Yz Tz : ℝ → ℝ → ℝ} {I δ : ℝ → ℝ} {a b : ℝ} (hb : 0 < b)
    (hδ : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hY : ∀ ζ, 0 < ζ → Tendsto (Yz ζ) atTop (𝓝 (a * I ζ)))
    (hT : ∀ ζ, 0 < ζ → Tendsto (Tz ζ) atTop (𝓝 (b * I ζ)))
    (hYe : ∀ ζ, 0 < ζ → ∀ᶠ x in atTop, |Y x - Yz ζ x| ≤ δ ζ)
    (hTe : ∀ ζ, 0 < ζ → ∀ᶠ x in atTop, |T x - Tz ζ x| ≤ δ ζ) :
    ∃ I₀ : ℝ, Tendsto Y atTop (𝓝 (a * I₀)) ∧ Tendsto T atTop (𝓝 (b * I₀)) := by
  have hI : ∀ ζ ζ' : ℝ, 0 < ζ → 0 < ζ' → |b * I ζ - b * I ζ'| ≤ δ ζ + δ ζ' := by
    intro ζ ζ' hζ hζ'
    refine le_of_tendsto ((hT ζ hζ).sub (hT ζ' hζ')).abs ?_
    filter_upwards [hTe ζ hζ, hTe ζ' hζ'] with x h1 h2
    calc |Tz ζ x - Tz ζ' x| = |(T x - Tz ζ' x) - (T x - Tz ζ x)| := by ring_nf
      _ ≤ |T x - Tz ζ' x| + |T x - Tz ζ x| := abs_sub _ _
      _ ≤ δ ζ + δ ζ' := by linarith
  have hC : Cauchy (map I (𝓝[>] (0 : ℝ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    have h1 : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), dist (δ ζ) 0 < ε * b / 2 :=
      Metric.tendsto_nhds.1 hδ _ (by positivity)
    refine ⟨I '' {ζ | dist (δ ζ) 0 < ε * b / 2 ∧ 0 < ζ}, image_mem_map (h1.and self_mem_nhdsWithin),
      ?_⟩
    rintro _ ⟨ζ, ⟨h2, hζ⟩, rfl⟩ _ ⟨ζ', ⟨h2', hζ'⟩, rfl⟩
    rw [Real.dist_eq, sub_zero] at h2 h2'
    have h3 := hI ζ ζ' hζ hζ'
    rw [← mul_sub, abs_mul, abs_of_pos hb] at h3
    have h4 : b * |I ζ - I ζ'| < b * ε := by
      have := le_abs_self (δ ζ); have := le_abs_self (δ ζ'); nlinarith
    rw [Real.dist_eq]
    exact lt_of_mul_lt_mul_left h4 hb.le
  obtain ⟨I₀, hI₀⟩ := cauchy_map_iff_exists_tendsto.1 hC
  exact ⟨I₀, trunc_aux hδ hI₀ hY hYe, trunc_aux hδ hI₀ hT hTe⟩

/-! ## 2. From characters to continuous functions and to functions of Riemann type

Weighted point sums `∑_{i ∈ s(y)} w_y(i) c(i) f(θ_y(i))` with weights `w ≥ 0` and a twist
`|c| ≤ 1` (the measures `m^ξ_y` of Lemma `nc:lem:weak`, in one variable). -/

section Avg

variable {X : Type*} {ι : Type*}

/-- `∑_{i ∈ s(y)} w_y(i) c(i) f(θ_y(i))`. -/
def avg (s : ℝ → Finset ι) (w : ℝ → ι → ℝ) (c : ι → ℂ) (θ : ℝ → ι → X) (f : X → ℂ) (y : ℝ) : ℂ :=
  ∑ i ∈ s y, (w y i : ℂ) * c i * f (θ y i)

/-- The untwisted real sum `∑_{i ∈ s(y)} w_y(i) f(θ_y(i))`. -/
def ravg (s : ℝ → Finset ι) (w : ℝ → ι → ℝ) (θ : ℝ → ι → X) (f : X → ℝ) (y : ℝ) : ℝ :=
  ∑ i ∈ s y, w y i * f (θ y i)

variable {s : ℝ → Finset ι} {w : ℝ → ι → ℝ} {c : ι → ℂ} {θ : ℝ → ι → X}

theorem avg_sub (f g : X → ℂ) (y : ℝ) :
    avg s w c θ (fun x => f x - g x) y = avg s w c θ f y - avg s w c θ g y := by
  unfold avg
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem avg_sum {κ : Type*} (t : Finset κ) (a : κ → ℂ) (F : κ → X → ℂ) (y : ℝ) :
    avg s w c θ (fun x => ∑ k ∈ t, a k * F k x) y = ∑ k ∈ t, a k * avg s w c θ (F k) y := by
  unfold avg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem norm_avg_le (hw : ∀ y i, 0 ≤ w y i) (hc : ∀ i, ‖c i‖ ≤ 1) {f : X → ℂ} {h : X → ℝ}
    (hf : ∀ x, ‖f x‖ ≤ h x) (y : ℝ) : ‖avg s w c θ f y‖ ≤ ravg s w θ h y := by
  unfold avg ravg
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw y i)]
  have h0 : 0 ≤ ‖f (θ y i)‖ := norm_nonneg _
  calc w y i * ‖c i‖ * ‖f (θ y i)‖ ≤ w y i * 1 * ‖f (θ y i)‖ := by
        gcongr
        · exact hw y i
        · exact hc i
    _ ≤ w y i * h (θ y i) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (hf _) (hw y i)

theorem ravg_const (η : ℝ) (y : ℝ) : ravg s w θ (fun _ => η) y = η * ∑ i ∈ s y, w y i := by
  unfold ravg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem ravg_mono (hw : ∀ y i, 0 ≤ w y i) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) (y : ℝ) :
    ravg s w θ f y ≤ ravg s w θ g y :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (hw y i)

theorem ravg_sub (f g : X → ℝ) (y : ℝ) :
    ravg s w θ (fun x => f x - g x) y = ravg s w θ f y - ravg s w θ g y := by
  unfold ravg
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end Avg

section Chars

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {ι : Type*} {s : ℝ → Finset ι} {w : ℝ → ι → ℝ} {c : ι → ℂ} {θ : ℝ → ι → G}

/-- **From characters to continuous functions** ((SW)): if the weighted sums of every continuous
character of the compact abelian group `G` converge, and the total mass is bounded, then the
weighted sums of every continuous function converge. -/
theorem char_to_cont (hCD : EQ.CharactersDense) (hw : ∀ y i, 0 ≤ w y i) (hc : ∀ i, ‖c i‖ ≤ 1)
    (hmass : ∃ B : ℝ, ∀ᶠ y in atTop, ∑ i ∈ s y, w y i ≤ B)
    (hχ : ∀ χ : G →* Circle, Continuous χ →
      ∃ ℓ : ℂ, Tendsto (avg s w c θ fun x => (χ x : ℂ)) atTop (𝓝 ℓ))
    {f : G → ℂ} (hf : Continuous f) : ∃ L : ℂ, Tendsto (avg s w c θ f) atTop (𝓝 L) := by
  obtain ⟨B, hB⟩ := hmass
  have hB1 : ∀ᶠ y in atTop, ∑ i ∈ s y, w y i ≤ max B 1 := hB.mono fun y hy => hy.trans (le_max_left _ _)
  have hBpos : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine cauchy_map_iff_exists_tendsto.1 ?_
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨t, a, ht, hP⟩ := hCD G f hf (ε / (3 * max B 1)) (by positivity)
  have hlim : ∀ χ : G →* Circle, ∃ ℓ : ℂ, χ ∈ t →
      Tendsto (avg s w c θ fun x => (χ x : ℂ)) atTop (𝓝 ℓ) := by
    intro χ
    by_cases h : χ ∈ t
    · obtain ⟨ℓ, hℓ⟩ := hχ χ (ht χ h)
      exact ⟨ℓ, fun _ => hℓ⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ℓ hℓ using hlim
  have hPlim : Tendsto (avg s w c θ fun x => ∑ χ ∈ t, a χ * (χ x : ℂ)) atTop
      (𝓝 (∑ χ ∈ t, a χ * ℓ χ)) := by
    have := tendsto_finsetSum t fun χ hχt => (hℓ χ hχt).const_mul (a χ)
    refine this.congr fun y => ?_
    rw [avg_sum]
  have h1 := Metric.tendsto_nhds.1 hPlim (ε / 12) (by positivity)
  refine ⟨_, image_mem_map (hB1.and h1), ?_⟩
  rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩ _ ⟨y', ⟨hy1', hy2'⟩, rfl⟩
  have key : ∀ z : ℝ, ∑ i ∈ s z, w z i ≤ max B 1 →
      ‖avg s w c θ f z - avg s w c θ (fun x => ∑ χ ∈ t, a χ * (χ x : ℂ)) z‖ ≤ ε / 3 := by
    intro z hz
    rw [← avg_sub]
    refine (norm_avg_le hw hc (h := fun _ => ε / (3 * max B 1)) hP z).trans ?_
    rw [ravg_const]
    calc ε / (3 * max B 1) * ∑ i ∈ s z, w z i ≤ ε / (3 * max B 1) * max B 1 :=
          mul_le_mul_of_nonneg_left hz (by positivity)
      _ = ε / 3 := by field_simp
  have k1 := key y hy1
  have k2 := key y' hy1'
  rw [dist_eq_norm] at hy2 hy2' ⊢
  calc ‖avg s w c θ f y - avg s w c θ f y'‖
      = ‖(avg s w c θ f y - avg s w c θ (fun x => ∑ χ ∈ t, a χ * (χ x : ℂ)) y) +
          (avg s w c θ (fun x => ∑ χ ∈ t, a χ * (χ x : ℂ)) y - ∑ χ ∈ t, a χ * ℓ χ) -
          (avg s w c θ (fun x => ∑ χ ∈ t, a χ * (χ x : ℂ)) y' - ∑ χ ∈ t, a χ * ℓ χ) -
          (avg s w c θ f y' - avg s w c θ (fun x => ∑ χ ∈ t, a χ * (χ x : ℂ)) y')‖ := by
        congr 1; ring
    _ ≤ ε / 3 + ε / 12 + ε / 12 + ε / 3 := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add k1 hy2.le)) hy2'.le)) k2)
    _ < ε := by linarith

/-- The same with limit `0` (Lemma `nc:lem:weak`(ii)): if the twisted sums of every continuous
character tend to `0`, so do the twisted sums of every continuous function. -/
theorem char_to_cont_zero (hCD : EQ.CharactersDense) (hw : ∀ y i, 0 ≤ w y i)
    (hc : ∀ i, ‖c i‖ ≤ 1) (hmass : ∃ B : ℝ, ∀ᶠ y in atTop, ∑ i ∈ s y, w y i ≤ B)
    (hχ : ∀ χ : G →* Circle, Continuous χ →
      Tendsto (avg s w c θ fun x => (χ x : ℂ)) atTop (𝓝 0))
    {f : G → ℂ} (hf : Continuous f) : Tendsto (avg s w c θ f) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hmass
  have hB1 : ∀ᶠ y in atTop, ∑ i ∈ s y, w y i ≤ max B 1 := hB.mono fun y hy => hy.trans (le_max_left _ _)
  have hBpos : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t, a, ht, hP⟩ := hCD G f hf (ε / (3 * max B 1)) (by positivity)
  have hPlim : Tendsto (avg s w c θ fun x => ∑ χ ∈ t, a χ * (χ x : ℂ)) atTop
      (𝓝 (∑ χ ∈ t, a χ * 0)) := by
    have := tendsto_finsetSum t fun χ hχt => (hχ χ (ht χ hχt)).const_mul (a χ)
    refine this.congr fun y => ?_
    rw [avg_sum]
  simp only [mul_zero, Finset.sum_const_zero] at hPlim
  filter_upwards [hB1, Metric.tendsto_nhds.1 hPlim (ε / 3) (by positivity)] with y hy1 hy2
  rw [dist_eq_norm, sub_zero] at hy2 ⊢
  have k1 : ‖avg s w c θ f y - avg s w c θ (fun x => ∑ χ ∈ t, a χ * (χ x : ℂ)) y‖ ≤ ε / 3 := by
    rw [← avg_sub]
    refine (norm_avg_le hw hc (h := fun _ => ε / (3 * max B 1)) hP y).trans ?_
    rw [ravg_const]
    calc ε / (3 * max B 1) * ∑ i ∈ s y, w y i ≤ ε / (3 * max B 1) * max B 1 :=
          mul_le_mul_of_nonneg_left hy1 (by positivity)
      _ = ε / 3 := by field_simp
  calc ‖avg s w c θ f y‖ = ‖(avg s w c θ f y -
        avg s w c θ (fun x => ∑ χ ∈ t, a χ * (χ x : ℂ)) y) +
        avg s w c θ (fun x => ∑ χ ∈ t, a χ * (χ x : ℂ)) y‖ := by congr 1; ring
    _ ≤ ε / 3 + ε / 3 := (norm_add_le _ _).trans (add_le_add k1 hy2.le)
    _ < ε := by linarith

end Chars

section Squeeze

variable {X : Type*} {ι : Type*} {s : ℝ → Finset ι} {w : ℝ → ι → ℝ} {c : ι → ℂ} {θ : ℝ → ι → X}

/-- `f` is of Riemann type for the sums `ravg` and a class `𝒞` of test functions (the continuous
functions): for every `ε > 0` there are `g₁ ≤ f ≤ g₂` in `𝒞` whose sums differ by at most `ε`
eventually (in Lemma `nc:lem:weak`: `∫ (g₂ - g₁) d𝗆 < ε`, for bounded `f` with `𝗆`-null set of
discontinuities; for the indicator function of a set this is a set with `𝗆`-null boundary). -/
def RiemannType (s : ℝ → Finset ι) (w : ℝ → ι → ℝ) (θ : ℝ → ι → X) (𝒞 : Set (X → ℝ))
    (f : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g₁ ∈ 𝒞, ∃ g₂ ∈ 𝒞, (∀ x, g₁ x ≤ f x ∧ f x ≤ g₂ x) ∧
    ∀ᶠ y in atTop, ravg s w θ g₂ y - ravg s w θ g₁ y ≤ ε

/-- **The sandwich, positive case** (Lemma `nc:lem:weak`(i), (iii), last paragraph of the proof):
if the sums of every function of `𝒞` converge, then the sums of every function of Riemann type
converge. -/
theorem squeeze_pos (hw : ∀ y i, 0 ≤ w y i) {𝒞 : Set (X → ℝ)}
    (h𝒞 : ∀ g ∈ 𝒞, ∃ L : ℝ, Tendsto (ravg s w θ g) atTop (𝓝 L)) {f : X → ℝ}
    (hf : RiemannType s w θ 𝒞 f) : ∃ L : ℝ, Tendsto (ravg s w θ f) atTop (𝓝 L) := by
  refine cauchy_map_iff_exists_tendsto.1 ?_
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨g₁, hg₁, g₂, hg₂, hle, hev⟩ := hf (ε / 4) (by positivity)
  obtain ⟨L₁, hL₁⟩ := h𝒞 g₁ hg₁
  have h1 := Metric.tendsto_nhds.1 hL₁ (ε / 4) (by positivity)
  refine ⟨_, image_mem_map (hev.and h1), ?_⟩
  have key : ∀ y : ℝ, ravg s w θ g₂ y - ravg s w θ g₁ y ≤ ε / 4 →
      dist (ravg s w θ g₁ y) L₁ < ε / 4 → |ravg s w θ f y - L₁| < ε / 2 := by
    intro y hy1 hy2
    rw [Real.dist_eq, abs_lt] at hy2
    have h3 := ravg_mono (s := s) (θ := θ) hw (fun x => (hle x).1) y
    have h4 := ravg_mono (s := s) (θ := θ) hw (fun x => (hle x).2) y
    rw [abs_lt]
    constructor <;> linarith [hy2.1, hy2.2]
  rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩ _ ⟨y', ⟨hy1', hy2'⟩, rfl⟩
  have k1 := key y hy1 hy2
  have k2 := key y' hy1' hy2'
  rw [Real.dist_eq]
  rw [abs_lt] at k1 k2 ⊢
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

/-- **The sandwich, twisted case** (Lemma `nc:lem:weak`(ii), from
`|m^ξ_y(f)| ≤ |m^ξ_y(f₁)| + m^1_y(f₂ - f₁)`): if the twisted sums of every function of `𝒞` tend
to `0`, so do the twisted sums of every function of Riemann type. -/
theorem squeeze_twist (hw : ∀ y i, 0 ≤ w y i) (hc : ∀ i, ‖c i‖ ≤ 1) {𝒞 : Set (X → ℝ)}
    (h𝒞 : ∀ g ∈ 𝒞, Tendsto (avg s w c θ fun x => (g x : ℂ)) atTop (𝓝 0)) {f : X → ℝ}
    (hf : RiemannType s w θ 𝒞 f) : Tendsto (avg s w c θ fun x => (f x : ℂ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g₁, hg₁, g₂, hg₂, hle, hev⟩ := hf (ε / 3) (by positivity)
  filter_upwards [hev, Metric.tendsto_nhds.1 (h𝒞 g₁ hg₁) (ε / 3) (by positivity)] with y hy1 hy2
  rw [dist_eq_norm, sub_zero] at hy2 ⊢
  have h3 : ‖avg s w c θ (fun x => (f x : ℂ) - (g₁ x : ℂ)) y‖ ≤
      ravg s w θ (fun x => f x - g₁ x) y := by
    refine norm_avg_le hw hc (fun x => ?_) y
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 (hle x).1)]
  have h4 : ravg s w θ (fun x => f x - g₁ x) y ≤ ε / 3 := by
    rw [ravg_sub]
    have := ravg_mono (s := s) (θ := θ) hw (fun x => (hle x).2) y
    linarith
  rw [avg_sub] at h3
  calc ‖avg s w c θ (fun x => (f x : ℂ)) y‖
      = ‖(avg s w c θ (fun x => (f x : ℂ)) y - avg s w c θ (fun x => (g₁ x : ℂ)) y) +
          avg s w c θ (fun x => (g₁ x : ℂ)) y‖ := by congr 1; ring
    _ ≤ ε / 3 + ε / 3 := (norm_add_le _ _).trans (add_le_add (h3.trans h4) hy2.le)
    _ < ε := by linarith

end Squeeze

section Riemann

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {ι : Type*} {s : ℝ → Finset ι} {w : ℝ → ι → ℝ} {c : ι → ℂ} {θ : ℝ → ι → G}

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
theorem avg_one_ofReal (g : G → ℝ) (y : ℝ) :
    avg s w (fun _ => 1) θ (fun x => (g x : ℂ)) y = ((ravg s w θ g y : ℝ) : ℂ) := by
  unfold avg ravg
  push_cast
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Equidistribution from characters**: if the weighted sums of every continuous character of
the compact abelian group `G` converge, then the weighted sums of every function of Riemann type
(squeezed between continuous functions) converge; in particular those of the indicator function
of a set squeezed between continuous functions. -/
theorem riemann_of_characters (hCD : EQ.CharactersDense) (hw : ∀ y i, 0 ≤ w y i)
    (hχ : ∀ χ : G →* Circle, Continuous χ →
      ∃ ℓ : ℂ, Tendsto (avg s w (fun _ => 1) θ fun x => (χ x : ℂ)) atTop (𝓝 ℓ))
    {f : G → ℝ} (hf : RiemannType s w θ {g | Continuous g} f) :
    ∃ L : ℝ, Tendsto (ravg s w θ f) atTop (𝓝 L) := by
  have hmass : ∃ B : ℝ, ∀ᶠ y in atTop, ∑ i ∈ s y, w y i ≤ B := by
    obtain ⟨ℓ, hℓ⟩ := hχ 1 (show Continuous fun _ : G => (1 : Circle) from continuous_const)
    refine ⟨‖ℓ‖ + 1, ?_⟩
    filter_upwards [Metric.tendsto_nhds.1 hℓ 1 one_pos] with y hy
    have e : avg s w (fun _ => 1) θ (fun x => (((1 : G →* Circle) x : Circle) : ℂ)) y =
        ((∑ i ∈ s y, w y i : ℝ) : ℂ) := by
      unfold avg; simp
    rw [e, dist_eq_norm] at hy
    have h1 := norm_sub_norm_le (((∑ i ∈ s y, w y i : ℝ) : ℂ)) ℓ
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have := le_abs_self (∑ i ∈ s y, w y i)
    linarith
  refine squeeze_pos hw (fun g hg => ?_) hf
  obtain ⟨L, hL⟩ := char_to_cont hCD hw (c := fun _ => 1) (fun _ => by simp) hmass hχ
    (f := fun x => (g x : ℂ)) (Complex.continuous_ofReal.comp hg)
  refine ⟨L.re, ?_⟩
  have := (Complex.continuous_re.tendsto L).comp hL
  refine this.congr fun y => ?_
  simp [avg_one_ofReal]

/-- **The twisted case**: if the twisted sums of every continuous character tend to `0` (and the
total mass is bounded), so do the twisted sums of every function of Riemann type. -/
theorem riemann_twist_of_characters (hCD : EQ.CharactersDense) (hw : ∀ y i, 0 ≤ w y i)
    (hc : ∀ i, ‖c i‖ ≤ 1) (hmass : ∃ B : ℝ, ∀ᶠ y in atTop, ∑ i ∈ s y, w y i ≤ B)
    (hχ : ∀ χ : G →* Circle, Continuous χ →
      Tendsto (avg s w c θ fun x => (χ x : ℂ)) atTop (𝓝 0))
    {f : G → ℝ} (hf : RiemannType s w θ {g | Continuous g} f) :
    Tendsto (avg s w c θ fun x => (f x : ℂ)) atTop (𝓝 0) :=
  squeeze_twist hw hc (fun _ hg => char_to_cont_zero hCD hw hc hmass hχ
    (Complex.continuous_ofReal.comp hg)) hf

end Riemann

end EQW
end PartIV
end ArithmeticRigidity
