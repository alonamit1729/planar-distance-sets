/-
# Part IV, Lemma `nc:lem:R`, case (II): points near the boundary, short representatives

Paper: `hexagon/part3.tex`, Lemma `cm:lem:lattice`(b), (c) (as used in the proof of
`cm:eq:cellint`), in the form of item 2 of the proof of Lemma `nc:lem:R` (`part4.tex`).

Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`):

* **`boundary_count`** (first statement of `cm:lem:lattice`(c), for cosets of ideal lattices):
  for balanced `Y` and `0 ≤ δ ≤ ϱ/(2c)`,
  `#((x₀+𝔟) ∩ 𝔅(Y+δ)) - #((x₀+𝔟) ∩ 𝔅(Y-δ)) ≤ C (1 + δ 𝓎^{1-1/2g}/N𝔟 + (𝓎/N𝔟)^{1-1/2g})`,
  uniformly in the fractional ideal `𝔟`;
* **`short_reps`** (`cm:lem:lattice`(b)): there is `C₁ = C₁(K)` such that for every fractional
  ideal `𝔟 ≠ 0`, with `ℓ = (N𝔟)^{1/2g}`: every class of `K/𝔟` contains an element all of whose
  conjugates are at most `C₁ ℓ`, and `𝔟` is generated as a group by elements with this property.
-/
import ArithmeticRigidity.PartIV.CaseIIBasic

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

variable (K : CField)

local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K

/-- `covol(𝔟) = k_K N𝔟`. -/
def covolConst : ℝ := (2 : ℝ)⁻¹ ^ nrComplexPlaces K.K * Real.sqrt (absDiscrK K)

theorem covolConst_pos : 0 < covolConst K := by
  have hd : 0 < Real.sqrt (absDiscrK K) :=
    Real.sqrt_pos.2 (abs_pos.2 (Int.cast_ne_zero.2 (NumberField.discr_ne_zero K.K)))
  unfold covolConst
  positivity

theorem covolA_eq (𝔟 : FI) : covolA K 𝔟 = covolConst K * normR K 𝔟 := rfl

variable {K} in
theorem balanced_one_le {c : ℝ} {Y : (K.K →+* ℂ) → ℝ} (hY : IsRadii K.K Y)
    (hbal : IsBalanced K c Y) : 1 ≤ c := by
  have hd := degree_pos K
  rw [← card_embeddings K] at hd
  obtain ⟨σ⟩ := Fintype.card_pos_iff.1 hd
  obtain ⟨h1, h2⟩ := hbal σ
  have hρ : 0 < xR K Y ^ (1 / (K.degree : ℝ)) := Real.rpow_pos_of_pos (xR_pos K hY) _
  have hYσ := hY.1 σ
  have hc0 : 0 < c := by
    by_contra h
    push Not at h
    nlinarith
  by_contra h
  push Not at h
  have : 1 < c⁻¹ := (one_lt_inv₀ hc0).2 h
  nlinarith

theorem bc_aux1 {C a b D t : ℝ} (hC : 0 ≤ C) (ha : a ≤ D * t) (hb : b ≤ t) (ht : 0 ≤ t)
    (hD : 1 ≤ D) : C * (1 + a) + C * (1 + b) ≤ C * (D + 2) * (1 + t) := by
  have h1 : C * (1 + a) + C * (1 + b) ≤ C * (2 + D * t + t) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hC
  have h2 : C * (2 + D * t + t) ≤ C * ((D + 2) * (1 + t)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hC
  linarith

theorem bc_aux2 {A B w t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    A * w + B * (1 + t) ≤ (A + B) * (1 + w + t) := by
  nlinarith [mul_nonneg hA ht, mul_nonneg hB hw, mul_nonneg hA hw]

/-- **Points near the boundary of a balanced box**, uniformly in the ideal lattice. -/
theorem boundary_count (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (𝔟 : FI), 𝔟 ≠ 0 → ∀ (Y : (K.K →+* ℂ) → ℝ), IsRadii K.K Y →
      IsBalanced K c Y → ∀ (x₀ : K.K) (δ : ℝ), 0 ≤ δ → 2 * c * δ ≤ rho K Y →
      ((cosetPts K 𝔟 x₀ (fun σ => Y σ + δ)).ncard : ℝ)
          - ((cosetPts K 𝔟 x₀ (fun σ => Y σ - δ)).ncard : ℝ)
        ≤ C * (1 + δ * xR K Y ^ (1 - 1 / (K.degree : ℝ)) / normR K 𝔟
            + (xR K Y / normR K 𝔟) ^ (1 - 1 / (K.degree : ℝ))) := by
  obtain ⟨C₀, hC₀, hcount⟩ := coset_count K (3 * c)
  set d : ℕ := K.degree with hd
  have hd1 : 1 ≤ d := degree_pos K
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hV₁ := volBox_one_pos K
  have hk := covolConst_pos K
  set V₁ := volBox K (fun _ => 1) with hV₁def
  set s : ℝ := 1 - 1 / (d : ℝ) with hs
  have hs0 : 0 ≤ s := by
    rw [hs, sub_nonneg, div_le_one (by positivity)]; exact hdR
  have hs1 : s ≤ 1 := by rw [hs]; have : (0 : ℝ) ≤ 1 / d := by positivity
                         linarith
  refine ⟨V₁ / covolConst K * ((2 ^ d + d) * |c|) + C₀ * (2 ^ d + 2), by positivity,
    fun 𝔟 h𝔟 Y hY hbal x₀ δ hδ0 hδ => ?_⟩
  have hc1 := balanced_one_le hY hbal
  have hc0 : 0 < c := by linarith
  rw [abs_of_pos hc0]
  have hx := xR_pos K hY
  set x := xR K Y with hxdef
  have hρ0 : 0 < rho K Y := rho_pos K hY
  have hρdef : rho K Y = x ^ (1 / (d : ℝ)) := rfl
  set ϱ := rho K Y with hϱ
  have hρpow : ϱ ^ d = x := rho_pow K hY
  replace hbal : ∀ σ, c⁻¹ * ϱ ≤ Y σ ∧ Y σ ≤ c * ϱ := hbal
  have hn := normR_pos h𝔟
  set n := normR K 𝔟 with hndef
  set u : ℝ := c * δ / ϱ with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 2 := by
    rw [hu, div_le_iff₀ hρ0]; linarith
  have hδu : ∀ σ, δ ≤ u * Y σ := fun σ => by
    have h1 := (hbal σ).1
    have h2 : c⁻¹ * ϱ * u = δ := by rw [hu]; field_simp
    have h3 := mul_le_mul_of_nonneg_right h1 hu0
    rw [h2] at h3
    linarith
  have hδY : ∀ σ, δ < Y σ := fun σ => by
    have := hδu σ
    have := hY.1 σ
    nlinarith
  have hYp := isRadii_add hY hδ0
  have hYm := isRadii_sub hY hδY
  -- the products
  have hxp : xR K (fun σ => Y σ + δ) ≤ x * (1 + u) ^ d :=
    (xR_mono K (fun σ => (hYp.1 σ).le) fun σ => by
      show Y σ + δ ≤ Y σ * (1 + u)
      have := hδu σ; linarith).trans (xR_mul_const K Y (1 + u)).le
  have hxm : x * (1 - u) ^ d ≤ xR K (fun σ => Y σ - δ) :=
    (xR_mul_const K Y (1 - u)).ge.trans (xR_mono K (fun σ => mul_nonneg (hY.1 σ).le (by linarith))
      fun σ => by
        show Y σ * (1 - u) ≤ Y σ - δ
        have := hδu σ; linarith)
  have hxp1 : x ≤ xR K (fun σ => Y σ + δ) :=
    xR_mono K (fun σ => (hY.1 σ).le) fun σ => by linarith
  have hxm1 : xR K (fun σ => Y σ - δ) ≤ x :=
    xR_mono K (fun σ => (hYm.1 σ).le) fun σ => by linarith
  have hxp0 := xR_pos K hYp
  have hxm0 := xR_pos K hYm
  set xp := xR K (fun σ => Y σ + δ) with hxpdef
  set xm := xR K (fun σ => Y σ - δ) with hxmdef
  have hroot : ∀ {a t : ℝ}, 0 ≤ a → 0 < t → a ≤ x * t ^ d → a ^ (1 / (d : ℝ)) ≤ ϱ * t := by
    intro a t ha ht h
    calc a ^ (1 / (d : ℝ)) ≤ (x * t ^ d) ^ (1 / (d : ℝ)) :=
          Real.rpow_le_rpow ha h (by positivity)
      _ = ϱ * t := by
          rw [Real.mul_rpow hx.le (by positivity), ← hρdef, ← Real.rpow_natCast t,
            ← Real.rpow_mul ht.le, mul_one_div_cancel (by positivity), Real.rpow_one]
  have hroot' : ∀ {a t : ℝ}, 0 < t → x * t ^ d ≤ a → ϱ * t ≤ a ^ (1 / (d : ℝ)) := by
    intro a t ht h
    calc ϱ * t = (x * t ^ d) ^ (1 / (d : ℝ)) := by
          rw [Real.mul_rpow hx.le (by positivity), ← hρdef, ← Real.rpow_natCast t,
            ← Real.rpow_mul ht.le, mul_one_div_cancel (by positivity), Real.rpow_one]
      _ ≤ a ^ (1 / (d : ℝ)) := Real.rpow_le_rpow (by positivity) h (by positivity)
  have hρp1 : ϱ ≤ xp ^ (1 / (d : ℝ)) := by
    have := hroot' (a := xp) one_pos (by rw [one_pow, mul_one]; exact hxp1)
    rwa [mul_one] at this
  have hρp2 : xp ^ (1 / (d : ℝ)) ≤ ϱ * (1 + u) := hroot hxp0.le (by linarith) hxp
  have hρm1 : ϱ * (1 - u) ≤ xm ^ (1 / (d : ℝ)) := hroot' (by linarith) hxm
  have hρm2 : xm ^ (1 / (d : ℝ)) ≤ ϱ := by
    have := hroot (a := xm) hxm0.le one_pos (by rw [one_pow, mul_one]; exact hxm1)
    rwa [mul_one] at this
  have h3c : (3 * c)⁻¹ = c⁻¹ / 3 := by rw [mul_inv]; ring
  have hcinv : 0 < c⁻¹ := inv_pos.2 hc0
  have hcc : c⁻¹ ≤ c := by
    have : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
    linarith
  -- balanced
  have hδhalf : ∀ σ, δ ≤ Y σ / 2 := fun σ => by
    have := hδu σ
    have := hY.1 σ
    nlinarith
  have hρp3 : xp ^ (1 / (d : ℝ)) ≤ 3 / 2 * ϱ := by nlinarith
  have hρm3 : ϱ / 2 ≤ xm ^ (1 / (d : ℝ)) := by nlinarith
  have hρpn : 0 ≤ xp ^ (1 / (d : ℝ)) := Real.rpow_nonneg hxp0.le _
  have hρmn : 0 ≤ xm ^ (1 / (d : ℝ)) := Real.rpow_nonneg hxm0.le _
  have hbalp : IsBalanced K (3 * c) (fun σ => Y σ + δ) := by
    intro σ
    rw [h3c]
    obtain ⟨h1, h2⟩ := hbal σ
    have := hδhalf σ
    have hYσ := hY.1 σ
    have e1 := mul_le_mul_of_nonneg_left hρp3 hcinv.le
    have e2 := mul_le_mul_of_nonneg_left hρp1 hc0.le
    have e3 := mul_nonneg hc0.le hρpn
    constructor
    · show c⁻¹ / 3 * xp ^ (1 / (d : ℝ)) ≤ Y σ + δ
      linarith
    · show Y σ + δ ≤ 3 * c * xp ^ (1 / (d : ℝ))
      linarith
  have hbalm : IsBalanced K (3 * c) (fun σ => Y σ - δ) := by
    intro σ
    rw [h3c]
    obtain ⟨h1, h2⟩ := hbal σ
    have := hδhalf σ
    have hYσ := hY.1 σ
    have e1 := mul_le_mul_of_nonneg_left hρm2 hcinv.le
    have e2 := mul_le_mul_of_nonneg_left hρm3 hc0.le
    have e3 := mul_nonneg hc0.le hρmn
    have e4 := mul_nonneg hcinv.le hρmn
    constructor
    · show c⁻¹ / 3 * xm ^ (1 / (d : ℝ)) ≤ Y σ - δ
      linarith
    · show Y σ - δ ≤ 3 * c * xm ^ (1 / (d : ℝ))
      linarith
  have hp := (abs_le.1 (hcount 𝔟 h𝔟 _ hYp hbalp x₀).2).2
  have hm := (abs_le.1 (hcount 𝔟 h𝔟 _ hYm hbalm x₀).2).1
  rw [volBox_eq K, ← hV₁def, covolA_eq, ← hxpdef, ← hndef] at hp
  rw [volBox_eq K, ← hV₁def, covolA_eq, ← hxmdef, ← hndef] at hm
  -- the difference of the volumes
  have hpow1 : (1 + u) ^ d ≤ 1 + (2 ^ d - 1) * u := one_add_pow_le d hu0 (by linarith)
  have hpow2 : 1 + (d : ℝ) * (-u) ≤ (1 + -u) ^ d := one_add_mul_le_pow (by linarith) d
  have hdiff : xp - xm ≤ x * ((2 ^ d + d) * u) := by
    have h1 : xp - xm ≤ x * (1 + u) ^ d - x * (1 - u) ^ d := by linarith
    have h2 : (1 + u) ^ d - (1 - u) ^ d ≤ (2 ^ d + d) * u := by
      rw [sub_eq_add_neg 1 u]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hx.le
    rw [mul_sub] at h3
    linarith
  have hxs : x / ϱ = x ^ s := by
    rw [hs, Real.rpow_sub hx, Real.rpow_one, hρdef]
  have hxu : x * u = c * (δ * x ^ s) := by
    rw [hu, ← hxs]; field_simp
  -- the powers
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hpp : (xp / n) ^ s ≤ 2 ^ d * (x / n) ^ s := by
    have h1 : xp ≤ 2 ^ d * x := by
      have : (1 + u) ^ d ≤ 2 ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
      calc xp ≤ x * (1 + u) ^ d := hxp
        _ ≤ x * 2 ^ d := mul_le_mul_of_nonneg_left this hx.le
        _ = 2 ^ d * x := mul_comm _ _
    calc (xp / n) ^ s ≤ (2 ^ d * (x / n)) ^ s := by
          refine Real.rpow_le_rpow (by positivity) ?_ hs0
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right h1 hn.le
      _ = (2 ^ d : ℝ) ^ s * (x / n) ^ s := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ 2 ^ d * (x / n) ^ s := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
          calc ((2 : ℝ) ^ d) ^ s ≤ ((2 : ℝ) ^ d) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h2d hs1
            _ = 2 ^ d := Real.rpow_one _
  have hmp : (xm / n) ^ s ≤ (x / n) ^ s :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hxm1 hn.le) hs0
  have hxn : 0 ≤ (x / n) ^ s := Real.rpow_nonneg (by positivity) _
  have hmain : V₁ * xp / (covolConst K * n) - V₁ * xm / (covolConst K * n)
      ≤ V₁ / covolConst K * ((2 ^ d + d) * c) * (δ * x ^ s / n) := by
    have e1 : V₁ * xp / (covolConst K * n) - V₁ * xm / (covolConst K * n)
        = V₁ / (covolConst K * n) * (xp - xm) := by ring
    have e2 : V₁ / covolConst K * ((2 ^ d + d) * c) * (δ * x ^ s / n)
        = V₁ / (covolConst K * n) * (x * ((2 ^ d + d) * u)) := by
      rw [show x * ((2 ^ d + (d : ℝ)) * u) = (2 ^ d + d) * (x * u) by ring, hxu]
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hdiff (by positivity)
  have hδx : 0 ≤ δ * x ^ s / n := by positivity
  have hfin : C₀ * (1 + (xp / n) ^ s) + C₀ * (1 + (xm / n) ^ s)
      ≤ C₀ * (2 ^ d + 2) * (1 + (x / n) ^ s) := bc_aux1 hC₀.le hpp hmp hxn h2d
  have hpos1 : 0 ≤ V₁ / covolConst K * ((2 ^ d + d) * c) := by positivity
  have hpos2 : 0 ≤ C₀ * (2 ^ d + 2) := by positivity
  calc ((cosetPts K 𝔟 x₀ (fun σ => Y σ + δ)).ncard : ℝ)
        - ((cosetPts K 𝔟 x₀ (fun σ => Y σ - δ)).ncard : ℝ)
      ≤ (V₁ * xp / (covolConst K * n) - V₁ * xm / (covolConst K * n))
        + (C₀ * (1 + (xp / n) ^ s) + C₀ * (1 + (xm / n) ^ s)) := by linarith
    _ ≤ V₁ / covolConst K * ((2 ^ d + d) * c) * (δ * x ^ s / n)
        + C₀ * (2 ^ d + 2) * (1 + (x / n) ^ s) := add_le_add hmain hfin
    _ ≤ (V₁ / covolConst K * ((2 ^ d + d) * c) + C₀ * (2 ^ d + 2))
        * (1 + δ * x ^ s / n + (x / n) ^ s) := bc_aux2 hpos1 hpos2 hδx hxn

/-! ## Short representatives and short generators -/

/-- The constant of `short_reps` for one class representative. -/
def shortConst (𝔞' : FI) : ℝ :=
  if h : 𝔞' ≠ 0 then balConst K * cellDiam K h / normR K 𝔞' ^ (1 / (K.degree : ℝ)) else 0

theorem shortConst_nonneg (𝔞' : FI) : 0 ≤ shortConst K 𝔞' := by
  unfold shortConst
  split_ifs with h
  · have h1 := cellDiam_nonneg K h
    have h2 := one_le_balConst K
    have h3 := normR_pos h
    positivity
  · exact le_rfl

variable {K} in
theorem norm_le_of_fundD {𝔞' : FI} (h : 𝔞' ≠ 0) {z : K.K}
    (hz : mixedEmbedding K.K z ∈ fundD K h) (σ : K.K →+* ℂ) : ‖σ z‖ ≤ cellDiam K h := by
  have := fundD_bound K h hz (InfinitePlace.mk σ)
  rwa [normAtPlace_apply, InfinitePlace.apply] at this

/-- **Short representatives and generators** (`cm:lem:lattice`(b)). -/
theorem short_reps :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ 𝔟 : FI, 𝔟 ≠ 0 →
      (∀ x : K.K, ∃ r : K.K, r - x ∈ 𝔟 ∧
        ∀ σ : K.K →+* ℂ, ‖σ r‖ ≤ C₁ * normR K 𝔟 ^ (1 / (K.degree : ℝ))) ∧
      ∃ G : Finset K.K, (∀ v ∈ G, v ∈ 𝔟 ∧
        ∀ σ : K.K →+* ℂ, ‖σ v‖ ≤ C₁ * normR K 𝔟 ^ (1 / (K.degree : ℝ))) ∧
        ∀ y ∈ 𝔟, y ∈ AddSubgroup.closure (G : Set K.K) := by
  have hsum := Finset.sum_nonneg fun 𝔞' (_ : 𝔞' ∈ classReps K) => shortConst_nonneg K 𝔞'
  refine ⟨1 + ∑ 𝔞' ∈ classReps K, shortConst K 𝔞', by linarith, fun 𝔟 h𝔟 => ?_⟩
  obtain ⟨𝔞', h𝔞'mem, β, hβ, rfl, hβbal⟩ := exists_balanced_generator K 𝔟 h𝔟
  have h𝔞' := classReps_ne_zero K h𝔞'mem
  have hn' := normR_pos h𝔞'
  have hP := prodNorm_pos hβ
  have hcd := cellDiam_nonneg K h𝔞'
  have hb1 := one_le_balConst K
  set e : ℝ := 1 / (K.degree : ℝ) with he
  set C₁ := 1 + ∑ 𝔞' ∈ classReps K, shortConst K 𝔞' with hC₁
  -- the size of `β` times the cell
  have hsize : ∀ σ : K.K →+* ℂ, ‖σ β‖ * cellDiam K h𝔞'
      ≤ C₁ * normR K (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) β * 𝔞') ^ e := by
    intro σ
    rw [normR_scale, Real.mul_rpow hP.le hn'.le]
    have h1 : shortConst K 𝔞' ≤ C₁ := by
      have := Finset.single_le_sum (fun 𝔞'' _ => shortConst_nonneg K 𝔞'') h𝔞'mem
      linarith
    have h2 : shortConst K 𝔞' * normR K 𝔞' ^ e = balConst K * cellDiam K h𝔞' := by
      unfold shortConst
      rw [dif_pos h𝔞']
      have : 0 < normR K 𝔞' ^ e := Real.rpow_pos_of_pos hn' _
      exact div_mul_cancel₀ _ this.ne'
    have h3 := (hβbal σ).2
    have hPe : 0 ≤ prodNorm K β ^ e := Real.rpow_nonneg hP.le _
    have hne : 0 ≤ normR K 𝔞' ^ e := Real.rpow_nonneg hn'.le _
    calc ‖σ β‖ * cellDiam K h𝔞' ≤ balConst K * prodNorm K β ^ e * cellDiam K h𝔞' :=
          mul_le_mul_of_nonneg_right h3 hcd
      _ = prodNorm K β ^ e * (shortConst K 𝔞' * normR K 𝔞' ^ e) := by rw [h2]; ring
      _ ≤ prodNorm K β ^ e * (C₁ * normR K 𝔞' ^ e) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hne) hPe
      _ = C₁ * (prodNorm K β ^ e * normR K 𝔞' ^ e) := by ring
  constructor
  · intro x
    obtain ⟨y', hy', hD⟩ := exists_cell K h𝔞' (mixedEmbedding K.K (β⁻¹ * x))
    rw [← map_sub] at hD
    refine ⟨β * (β⁻¹ * x - y'), ?_, fun σ => ?_⟩
    · rw [FractionalIdeal.mem_singleton_mul]
      refine ⟨-y', (𝔞' : Submodule (𝓞 K.K) K.K).neg_mem hy', ?_⟩
      field_simp
      ring
    · rw [map_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_le_of_fundD h𝔞' hD σ) (norm_nonneg _)).trans (hsize σ)
  · -- generators
    have hex : ∀ i, ∃ y : K.K, y ∈ 𝔞' ∧ mixedEmbedding K.K y = latB K h𝔞' i := fun i =>
      (mem_span_latB K h𝔞').1 (Submodule.subset_span ⟨i, rfl⟩)
    choose yv hyv hyv' using hex
    refine ⟨Finset.univ.image fun i => β * yv i, fun v hv => ?_, fun y hy => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      refine ⟨FractionalIdeal.mem_singleton_mul.2 ⟨yv i, hyv i, rfl⟩, fun σ => ?_⟩
      rw [map_mul, norm_mul]
      have h1 : ‖σ (yv i)‖ ≤ cellDiam K h𝔞' := by
        have h2 : ‖σ (yv i)‖ = normAtPlace (InfinitePlace.mk σ) (latB K h𝔞' i) := by
          rw [← hyv' i, normAtPlace_apply, InfinitePlace.apply]
        rw [h2]
        refine (normAtPlace_le_norm K _ _).trans ?_
        unfold cellDiam
        exact Finset.single_le_sum (f := fun i => ‖latB K h𝔞' i‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ i)
      exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans (hsize σ)
    · obtain ⟨y', hy', rfl⟩ := FractionalIdeal.mem_singleton_mul.1 hy
      set φ : K.K →+ mixedSpace K.K :=
        (mixedEmbedding K.K).toAddMonoidHom.comp (AddMonoidHom.mulLeft β⁻¹) with hφ
      have hφv : ∀ z : K.K, φ z = mixedEmbedding K.K (β⁻¹ * z) := fun z => rfl
      have hφinj : Function.Injective φ := by
        intro a b hab
        rw [hφv, hφv] at hab
        exact mul_left_cancel₀ (inv_ne_zero hβ) (mixedEmbedding_injective K.K hab)
      have himg : (φ '' ((Finset.univ.image fun i => β * yv i : Finset K.K) : Set K.K))
          = Set.range (latB K h𝔞') := by
        ext m
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image,
          Set.mem_range, exists_exists_eq_and]
        refine exists_congr fun i => ?_
        rw [hφv, inv_mul_cancel_left₀ hβ, hyv']
      have hmem : φ (β * y') ∈ AddSubgroup.closure (Set.range (latB K h𝔞')) := by
        rw [← Submodule.span_int_eq_addSubgroupClosure, hφv, inv_mul_cancel_left₀ hβ]
        exact (mem_span_latB K h𝔞').2 ⟨y', hy', rfl⟩
      rw [← himg, ← AddMonoidHom.map_closure] at hmem
      obtain ⟨g, hg, hgy⟩ := hmem
      rwa [← hφinj hgy]

end

end CaseII
end PartIV
end ArithmeticRigidity
