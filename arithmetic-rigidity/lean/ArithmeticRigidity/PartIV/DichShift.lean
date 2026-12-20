/-
# Part IV, Lemma `cm:lem:onelattice` (one lattice): the bound of one type I sum

Paper: `hexagon/part3.tex`, Lemma `cm:lem:onelattice` and Lemma `cm:lem:lattice`(c), first
statement (points near the boundary); `part4.tex`, proof of `nc:lem:R`, items 2 and 3.
See `DichMain.lean` for the main statement and the ISSUES block.

Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`):

* `shift_bound`: for finite sets `S₀ ⊆ S` of an abelian group with `S₀ ± b ⊆ S` and `f(y + b) =
  f(y) z`, `|f| ≤ 1`: `|∑_S f| |1 - z| ≤ 2 (#S - #S₀)` (the differencing by a basis vector);
* `count_diff`: `#(𝔟 ∩ 𝔅(Y)) - #(𝔟 ∩ 𝔅(λY)) ≤ (1 - λ^{2g}) vol 𝔅(Y)/covol 𝔟 + 2C (1 + (x/N𝔟)^{1-1/2g})`
  (from `LemR.coset_count`; this replaces the count of points near the boundary);
* **`one_lattice`** (Lemma `cm:lem:onelattice`): there are `C`, `κ ≥ 1` (depending on `K` and the
  balancing constant) such that for every fractional ideal `𝔟 ≠ 0`, balanced radii `Y` with
  `κ N𝔟 ≤ x(Y)` and `φ ∈ K_ℝ`: `|T_𝔟(φ)| ≤ C x/N𝔟`, and for every `M > 0` either there is
  `s ∈ 𝔟*` with `|φ - s|_w ≤ M/ϱ` at every place, or `|T_𝔟(φ)| ≤ C x/(N𝔟 M)`.
  Here `T_𝔟(φ) = ∑_{y ∈ 𝔟 ∩ 𝔅(Y)} e(⟨φ, y⟩)` (`latSum`).
-/
import ArithmeticRigidity.PartIV.DichBasic
import ArithmeticRigidity.PartIV.DichLattice

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Dich

open PartIII Geo Sieve LemR

noncomputable section

attribute [local instance] numberField_K numberField_F

/-! ## Differencing -/

theorem shift_bound {G : Type*} [AddCommGroup G] (S S₀ : Finset G) (b : G) (f : G → ℂ)
    (z : ℂ) (hf : ∀ y, ‖f y‖ ≤ 1) (hshift : ∀ y, f (y + b) = f y * z)
    (hplus : ∀ y ∈ S₀, y + b ∈ S) (hminus : ∀ y ∈ S₀, y - b ∈ S) (hsub : S₀ ⊆ S) :
    ‖∑ y ∈ S, f y‖ * ‖1 - z‖ ≤ 2 * ((S.card : ℝ) - S₀.card) := by
  set S' := S.image (· + b) with hS'
  have h1 : ∑ y ∈ S', f y = (∑ y ∈ S, f y) * z := by
    rw [hS', Finset.sum_image (fun x _ y _ h => add_right_cancel h), Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => hshift y
  have h2 : (∑ y ∈ S, f y) * (1 - z) = ∑ y ∈ S \ S', f y - ∑ y ∈ S' \ S, f y := by
    rw [Finset.sum_sdiff_sub_sum_sdiff, h1]; ring
  have hcard : ((S \ S₀).card : ℝ) = (S.card : ℝ) - S₀.card := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  have h3 : (S \ S').card ≤ (S \ S₀).card := by
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨hyS, hyS'⟩ := Finset.mem_sdiff.1 hy
    refine Finset.mem_sdiff.2 ⟨hyS, fun hy0 => hyS' ?_⟩
    exact Finset.mem_image.2 ⟨y - b, hminus y hy0, sub_add_cancel y b⟩
  have h4 : (S' \ S).card ≤ (S \ S₀).card := by
    refine le_trans (Finset.card_le_card fun y hy => ?_)
      (Finset.card_image_le (s := S \ S₀) (f := (· + b)))
    obtain ⟨hyS', hyS⟩ := Finset.mem_sdiff.1 hy
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hyS'
    exact Finset.mem_image.2 ⟨y', Finset.mem_sdiff.2 ⟨hy', fun h0 => hyS (hplus y' h0)⟩, rfl⟩
  have h5 : ∀ T : Finset G, ‖∑ y ∈ T, f y‖ ≤ T.card := fun T =>
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => hf y).trans (by simp))
  rw [← norm_mul, h2]
  have h6 := norm_sub_le (∑ y ∈ S \ S', f y) (∑ y ∈ S' \ S, f y)
  have h7 : ((S \ S').card : ℝ) ≤ (S \ S₀).card := by exact_mod_cast h3
  have h8 : ((S' \ S).card : ℝ) ≤ (S \ S₀).card := by exact_mod_cast h4
  linarith [h5 (S \ S'), h5 (S' \ S)]

variable (K : CField)

local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K

/-! ## Scaled radii -/

variable {K} in
theorem isRadii_mul {Y : (K.K →+* ℂ) → ℝ} (hY : IsRadii K.K Y) {a : ℝ} (ha : 0 < a) :
    IsRadii K.K fun σ => Y σ * a :=
  ⟨fun σ => mul_pos (hY.1 σ) ha, fun σ => by show Y _ * a = Y σ * a; rw [hY.2]⟩

variable {K} in
theorem rho_mul {Y : (K.K →+* ℂ) → ℝ} (hY : IsRadii K.K Y) {a : ℝ} (ha : 0 < a) :
    xR K (fun σ => Y σ * a) ^ (1 / (K.degree : ℝ)) = xR K Y ^ (1 / (K.degree : ℝ)) * a := by
  rw [xR_mul_const, Real.mul_rpow (xR_pos K hY).le (by positivity), one_div,
    Real.pow_rpow_inv_natCast ha.le (degree_pos K).ne']

variable {K} in
theorem isBalanced_mul {c : ℝ} {Y : (K.K →+* ℂ) → ℝ} (hY : IsRadii K.K Y)
    (hb : IsBalanced K c Y) {a : ℝ} (ha : 0 < a) : IsBalanced K c fun σ => Y σ * a := by
  intro σ
  rw [rho_mul hY ha, ← mul_assoc, ← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right (hb σ).1 ha.le, mul_le_mul_of_nonneg_right (hb σ).2 ha.le⟩

variable {K} in
/-- The balancing constant of radii is at least `1`. -/
theorem one_le_of_isBalanced {c : ℝ} {Y : (K.K →+* ℂ) → ℝ} (hY : IsRadii K.K Y)
    (hb : IsBalanced K c Y) : 1 ≤ c := by
  obtain ⟨σ⟩ : Nonempty (K.K →+* ℂ) := inferInstance
  have hρ : 0 < xR K Y ^ (1 / (K.degree : ℝ)) := Real.rpow_pos_of_pos (xR_pos K hY) _
  have h1 := (hb σ).1
  have h2 := (hb σ).2
  have hc : 0 < c := by
    by_contra h
    have : c * xR K Y ^ (1 / (K.degree : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hρ.le
    linarith [hY.1 σ]
  by_contra h
  have hc1 : c < 1 := not_le.1 h
  have h3 : 1 < c⁻¹ := (one_lt_inv₀ hc).2 hc1
  nlinarith

/-! ## Counting -/

theorem covolA_eq (𝔟 : FI) : covolA K 𝔟 = covolA K 1 * normR K 𝔟 := by
  unfold covolA normR
  rw [map_one]
  push_cast
  ring

theorem cosetPts_zero' (𝔟 : FI) (Y : (K.K →+* ℂ) → ℝ) :
    cosetPts K 𝔟 0 Y = {y : K.K | y ∈ 𝔟 ∧ mixedEmbedding K.K y ∈ box K Y} := by
  unfold cosetPts
  simp

theorem covolA_one_pos : 0 < covolA K 1 :=
  Geo.covolA_pos K (𝔞 := (1 : FI)) one_ne_zero

theorem vol_div_covol (𝔟 : FI) (Y : (K.K →+* ℂ) → ℝ) :
    volBox K Y / covolA K 𝔟
      = volBox K (fun _ => 1) / covolA K 1 * (xR K Y / normR K 𝔟) := by
  rw [volBox_eq K Y, covolA_eq K 𝔟]
  rw [div_mul_div_comm]

/-- `#(𝔟 ∩ 𝔅(Y))` and `#(𝔟 ∩ 𝔅(Y)) - #(𝔟 ∩ 𝔅(aY))` for `0 < a ≤ 1` and balanced `Y`. -/
theorem count_diff (c : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ 𝔟 : FI, 𝔟 ≠ 0 → ∀ Y : (K.K →+* ℂ) → ℝ,
    IsRadii K.K Y → IsBalanced K c Y → ∀ a : ℝ, 0 < a → a ≤ 1 →
    ((cosetPts K 𝔟 0 Y).ncard : ℝ) ≤ volBox K Y / covolA K 𝔟
        + C * (1 + (xR K Y / normR K 𝔟) ^ (1 - 1 / (K.degree : ℝ))) ∧
    ((cosetPts K 𝔟 0 Y).ncard : ℝ) - (cosetPts K 𝔟 0 fun σ => Y σ * a).ncard
      ≤ (1 - a ^ K.degree) * (volBox K Y / covolA K 𝔟)
        + 2 * C * (1 + (xR K Y / normR K 𝔟) ^ (1 - 1 / (K.degree : ℝ))) := by
  obtain ⟨C, hC, hcount⟩ := coset_count K c
  refine ⟨C, hC, fun 𝔟 h𝔟 Y hY hbal a ha ha1 => ?_⟩
  have h1 := (abs_le.1 (hcount 𝔟 h𝔟 Y hY hbal 0).2).2
  have h2 := (abs_le.1 (hcount 𝔟 h𝔟 _ (isRadii_mul hY ha) (isBalanced_mul hY hbal ha) 0).2).1
  have hN := normR_pos h𝔟
  have hx := xR_pos K hY
  have hd1 : (1 : ℝ) ≤ K.degree := by exact_mod_cast degree_pos K
  have hexp : 0 ≤ 1 - 1 / (K.degree : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hd1
  have had : a ^ K.degree ≤ 1 := pow_le_one₀ ha.le ha1
  have had0 : 0 < a ^ K.degree := by positivity
  have h3 : (xR K (fun σ => Y σ * a) / normR K 𝔟) ^ (1 - 1 / (K.degree : ℝ))
      ≤ (xR K Y / normR K 𝔟) ^ (1 - 1 / (K.degree : ℝ)) := by
    refine Real.rpow_le_rpow (by rw [xR_mul_const]; positivity) ?_ hexp
    rw [xR_mul_const]
    exact div_le_div_of_nonneg_right (by nlinarith) hN.le
  have h4 : volBox K (fun σ => Y σ * a) / covolA K 𝔟
      = a ^ K.degree * (volBox K Y / covolA K 𝔟) := by
    rw [volBox_eq K (fun σ => Y σ * a), volBox_eq K Y, xR_mul_const]; ring
  rw [h4] at h2
  constructor
  · linarith
  · nlinarith

/-! ## One lattice -/

/-- `T_𝔟(φ) = ∑_{y ∈ 𝔟 ∩ 𝔅(Y)} e(⟨φ, y⟩)`. -/
def latSum (𝔟 : FI) (Y : (K.K →+* ℂ) → ℝ) (φ : mixedSpace K.K) : ℂ :=
  ∑ᶠ y ∈ {y : K.K | y ∈ 𝔟 ∧ mixedEmbedding K.K y ∈ box K Y},
    eC (pairing K φ (mixedEmbedding K.K y))

theorem typeISum_eq_latSum (𝔞 : FI) (𝔠 : Ideal (𝓞 K.K)) (Y : (K.K →+* ℂ) → ℝ)
    (φ : mixedSpace K.K) : typeISum K 𝔞 𝔠 Y φ = latSum K ((𝔠 : FI) * 𝔞) Y φ := rfl

theorem arith_final {T τ E u M ℓ ϱ C₁ C₄ : ℝ} (hM : 0 < M) (hℓ : 0 < ℓ) (hϱ : 0 < ϱ)
    (hC₁ : 0 < C₁) (hC₄ : 0 ≤ C₄) (hu : 0 ≤ u) (hE : E = u * ℓ / ϱ)
    (hτ : τ = M * ℓ / (C₁ * ϱ)) (h : T * (4 * τ) ≤ 2 * C₄ * E) : T ≤ C₄ * C₁ * u / M := by
  rw [le_div_iff₀ hM]
  have h1 : T * (4 * τ) = T * M * (4 * ℓ / (C₁ * ϱ)) := by rw [hτ]; ring
  have h2 : 2 * C₄ * E = C₄ * C₁ * u / 2 * (4 * ℓ / (C₁ * ϱ)) := by
    rw [hE]; field_simp; ring
  rw [h1, h2] at h
  have h3 : 0 < 4 * ℓ / (C₁ * ϱ) := by positivity
  have h4 := le_of_mul_le_mul_right h h3
  have h5 : 0 ≤ C₄ * C₁ * u := by positivity
  linarith

theorem arith_mid {T z cS cS₀ a V' u C₂ E η C₁ cm τ C₄ : ℝ} {d : ℕ} (hT : 0 ≤ T)
    (h1 : T * z ≤ 2 * (cS - cS₀)) (h2 : cS - cS₀ ≤ (1 - a ^ d) * (V' * u) + 2 * C₂ * (1 + E))
    (hb : 1 - a ^ d ≤ d * η) (hηu : η * u = C₁ * cm * E) (hE1 : 1 ≤ E) (hC₂ : 0 ≤ C₂)
    (hV : 0 ≤ V' * u) (hz : 4 * τ ≤ z) (hC₄ : C₄ = d * C₁ * cm * V' + 4 * C₂) :
    T * (4 * τ) ≤ 2 * C₄ * E := by
  have h3 : (1 - a ^ d) * (V' * u) ≤ d * η * (V' * u) := mul_le_mul_of_nonneg_right hb hV
  have h4 : (d : ℝ) * η * (V' * u) = d * C₁ * cm * V' * E := by
    calc (d : ℝ) * η * (V' * u) = d * V' * (η * u) := by ring
      _ = d * C₁ * cm * V' * E := by rw [hηu]; ring
  have h5 : 2 * C₂ * (1 + E) ≤ 4 * C₂ * E := by nlinarith
  have h6 := mul_le_mul_of_nonneg_left hz hT
  rw [hC₄]
  linarith

/-- **Lemma `cm:lem:onelattice`** (item 3 of the proof of `nc:lem:R`), for every fractional ideal
`𝔟` and balanced radii `Y` with `κ N𝔟 ≤ x(Y)`. -/
theorem one_lattice (c : ℝ) : ∃ C κ : ℝ, 0 < C ∧ 1 ≤ κ ∧ ∀ 𝔟 : FI, 𝔟 ≠ 0 →
    ∀ Y : (K.K →+* ℂ) → ℝ, IsRadii K.K Y → IsBalanced K c Y → κ * normR K 𝔟 ≤ xR K Y →
    ∀ φ : mixedSpace K.K,
      ‖latSum K 𝔟 Y φ‖ ≤ C * xR K Y / normR K 𝔟 ∧
      ∀ M : ℝ, 0 < M →
        (∃ s ∈ dualA K 𝔟, ∀ w : InfinitePlace K.K,
          normAtPlace w (φ - mixedEmbedding K.K s) ≤ M / rho K Y) ∨
        ‖latSum K 𝔟 Y φ‖ ≤ C * xR K Y / (normR K 𝔟 * M) := by
  obtain ⟨C₁', hC₁', hrb⟩ := reduced_basis K
  set C₁ := max C₁' 1 with hC₁def
  have hC₁1 : 1 ≤ C₁ := le_max_right _ _
  have hC₁ : 0 < C₁ := by linarith
  obtain ⟨C₂, hC₂, hcd⟩ := count_diff K c
  set cm := max c 1 with hcm
  have hcm1 : 1 ≤ cm := le_max_right _ _
  set V := volBox K (fun _ => 1) with hV
  have hV0 : 0 < V := volBox_one_pos K
  set k0 := covolA K 1 with hk0
  have hk00 : 0 < k0 := covolA_one_pos K
  have hd0 : 0 < K.degree := degree_pos K
  have hd1 : (1 : ℝ) ≤ K.degree := by exact_mod_cast hd0
  set C₄ : ℝ := K.degree * C₁ * cm * (V / k0) + 4 * C₂ with hC₄
  have hC₄0 : 0 < C₄ := by positivity
  refine ⟨V / k0 + 2 * C₂ + C₄ * C₁, (2 * C₁ * cm) ^ K.degree, by positivity,
    one_le_pow₀ (by nlinarith), fun 𝔟 h𝔟 Y hY hbal hκ φ => ?_⟩
  have hc1 : 1 ≤ c := one_le_of_isBalanced hY hbal
  have hccm : c ≤ cm := le_max_left _ _
  have hN := normR_pos h𝔟
  have hx := xR_pos K hY
  set N := normR K 𝔟 with hNdef
  set x := xR K Y with hxdef
  set ℓ := N ^ (1 / (K.degree : ℝ)) with hℓdef
  have hϱdef : rho K Y = x ^ (1 / (K.degree : ℝ)) := rfl
  set ϱ := x ^ (1 / (K.degree : ℝ)) with hϱ'
  have hℓ0 : 0 < ℓ := Real.rpow_pos_of_pos hN _
  have hϱ0 : 0 < ϱ := Real.rpow_pos_of_pos hx _
  have hℓpow : ℓ ^ K.degree = N := by
    rw [hℓdef, ← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div,
      inv_mul_cancel₀ (by exact_mod_cast hd0.ne'), Real.rpow_one]
  have hϱpow : ϱ ^ K.degree = x := rho_pow K hY
  have hℓϱ : 2 * C₁ * cm * ℓ ≤ ϱ := by
    rw [← pow_le_pow_iff_left₀ (by positivity) hϱ0.le hd0.ne', mul_pow, hℓpow, hϱpow]
    exact hκ
  have hNx : N ≤ x := by
    have : (1 : ℝ) ≤ (2 * C₁ * cm) ^ K.degree := one_le_pow₀ (by nlinarith)
    nlinarith
  set u := x / N with hu
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hN]; linarith
  have hu0 : 0 < u := by linarith
  set E := u ^ (1 - 1 / (K.degree : ℝ)) with hEdef
  have hE : E = u * ℓ / ϱ := by
    rw [hEdef, Real.rpow_sub hu0, Real.rpow_one, hu, Real.div_rpow hx.le hN.le]
    field_simp
    rw [hℓdef, hϱ']
    ring
  have hC₁cm : 1 ≤ C₁ * cm := by nlinarith
  have hℓleϱ : ℓ ≤ ϱ := by
    nlinarith [mul_le_mul_of_nonneg_right hC₁cm hℓ0.le]
  have hE1 : 1 ≤ E := Real.one_le_rpow hu1 (by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hd1)
  have hEu : E ≤ u := by
    rw [hE, div_le_iff₀ hϱ0]
    exact mul_le_mul_of_nonneg_left hℓleϱ hu0.le
  have hvol : volBox K Y / covolA K 𝔟 = V / k0 * u := vol_div_covol K 𝔟 Y
  -- the points
  have hfin : {y : K.K | y ∈ 𝔟 ∧ mixedEmbedding K.K y ∈ box K Y}.Finite := by
    rw [← cosetPts_zero']; exact cosetPts_finite K h𝔟 hY 0
  set f : K.K → ℂ := fun y => eC (pairing K φ (mixedEmbedding K.K y)) with hf
  have hT : latSum K 𝔟 Y φ = ∑ y ∈ hfin.toFinset, f y := by
    unfold latSum
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hcardS : ((cosetPts K 𝔟 0 Y).ncard : ℝ) = hfin.toFinset.card := by
    rw [cosetPts_zero' K 𝔟 Y, Set.ncard_eq_toFinset_card _ hfin]
  -- the trivial bound
  have htriv : ‖latSum K 𝔟 Y φ‖ ≤ (V / k0 + 2 * C₂) * u := by
    rw [hT]
    have h1 : ‖∑ y ∈ hfin.toFinset, f y‖ ≤ hfin.toFinset.card :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => (norm_eC _).le).trans (by simp))
    have h2 := (hcd 𝔟 h𝔟 Y hY hbal 1 one_pos le_rfl).1
    rw [hcardS, hvol] at h2
    have h3 := mul_le_mul_of_nonneg_left (by linarith : 1 + E ≤ 2 * u) hC₂.le
    linarith
  have hCu : (V / k0 + 2 * C₂) * u ≤ (V / k0 + 2 * C₂ + C₄ * C₁) * x / N := by
    rw [mul_div_assoc, ← hu]
    exact mul_le_mul_of_nonneg_right (by linarith [mul_pos hC₄0 hC₁]) hu0.le
  refine ⟨htriv.trans hCu, fun M hM => ?_⟩
  obtain ⟨ι, hι, b, hb𝔟, hbnorm, hdual⟩ := (hrb 𝔟 h𝔟).mono (le_max_left C₁' 1) h𝔟
  set pr : ι → ℝ := fun i => pairing K φ (mixedEmbedding K.K (b i)) with hpr
  set τ := M * ℓ / (C₁ * ϱ) with hτ
  have hτ0 : 0 < τ := by positivity
  by_cases hall : ∀ i, |pr i - (round (pr i) : ℤ)| ≤ τ
  · left
    obtain ⟨s, hs, hsw⟩ := hdual φ (fun i => round (pr i)) τ hτ0.le hall
    refine ⟨s, hs, fun w => (hsw w).trans (le_of_eq ?_)⟩
    change C₁ * τ / ℓ = M / ϱ
    rw [hτ]
    field_simp
  right
  simp only [not_forall, not_le] at hall
  obtain ⟨i, hi⟩ := hall
  -- differencing by `b i`
  set η := C₁ * cm * ℓ / ϱ with hη
  have hη0 : 0 < η := by positivity
  have hη2 : η ≤ 1 / 2 := by
    rw [hη, div_le_iff₀ hϱ0]; linarith
  set a := 1 - η with ha
  have ha0 : 0 < a := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hYa := isRadii_mul hY ha0
  have hfin₀ : {y : K.K | y ∈ 𝔟 ∧ mixedEmbedding K.K y ∈ box K fun σ => Y σ * a}.Finite := by
    rw [← cosetPts_zero']; exact cosetPts_finite K h𝔟 hYa 0
  have hcardS₀ : ((cosetPts K 𝔟 0 fun σ => Y σ * a).ncard : ℝ) = hfin₀.toFinset.card := by
    rw [cosetPts_zero' K 𝔟, Set.ncard_eq_toFinset_card _ hfin₀]
  have hδ : ∀ σ : K.K →+* ℂ, ‖σ (b i)‖ ≤ Y σ * η := by
    intro σ
    have h1 := hbnorm i σ
    have h2 := (hbal σ).1
    have h3 : cm⁻¹ * ϱ ≤ Y σ := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hϱ0.le) h2
      exact inv_anti₀ (by linarith) hccm
    have h4 : C₁ * ℓ = cm⁻¹ * ϱ * η := by
      rw [hη]; field_simp
    calc ‖σ (b i)‖ ≤ C₁ * ℓ := h1
      _ = cm⁻¹ * ϱ * η := h4
      _ ≤ Y σ * η := mul_le_mul_of_nonneg_right h3 hη0.le
  have hin : ∀ y ∈ hfin₀.toFinset, y ∈ 𝔟 ∧ ∀ σ : K.K →+* ℂ, ‖σ y‖ ≤ Y σ - ‖σ (b i)‖ := by
    intro y hy
    rw [Set.Finite.mem_toFinset] at hy
    refine ⟨hy.1, fun σ => ?_⟩
    have h1 := (Geo.mem_box_iff K hYa y).1 hy.2 σ
    have h2 := hδ σ
    have e : Y σ * a = Y σ - Y σ * η := by rw [ha]; ring
    linarith
  have hshift := shift_bound hfin.toFinset hfin₀.toFinset (b i) f (eC (pr i))
    (fun y => (norm_eC _).le)
    (fun y => by
      simp only [hf, hpr]
      rw [map_add, pairing_add_right, eC_add])
    (fun y hy => by
      obtain ⟨h1, h2⟩ := hin y hy
      rw [Set.Finite.mem_toFinset]
      refine ⟨(𝔟 : Submodule (𝓞 K.K) K.K).add_mem h1 (hb𝔟 i), (Geo.mem_box_iff K hY _).2 fun σ => ?_⟩
      rw [map_add]
      exact (norm_add_le _ _).trans (by linarith [h2 σ]))
    (fun y hy => by
      obtain ⟨h1, h2⟩ := hin y hy
      rw [Set.Finite.mem_toFinset]
      refine ⟨(𝔟 : Submodule (𝓞 K.K) K.K).sub_mem h1 (hb𝔟 i), (Geo.mem_box_iff K hY _).2 fun σ => ?_⟩
      rw [map_sub]
      exact (norm_sub_le _ _).trans (by linarith [h2 σ]))
    (fun y hy => by
      obtain ⟨h1, h2⟩ := hin y hy
      rw [Set.Finite.mem_toFinset]
      exact ⟨h1, (Geo.mem_box_iff K hY _).2 fun σ => (h2 σ).trans (by linarith [norm_nonneg (σ (b i))])⟩)
  have hcount : (hfin.toFinset.card : ℝ) - hfin₀.toFinset.card
      ≤ (1 - a ^ K.degree) * (V / k0 * u) + 2 * C₂ * (1 + E) := by
    have := (hcd 𝔟 h𝔟 Y hY hbal a ha0 ha1).2
    rw [hcardS, hcardS₀, hvol] at this
    exact this
  have hbern : 1 - a ^ K.degree ≤ K.degree * η := by
    have := one_add_mul_le_pow (a := -η) (by linarith only [hη2]) K.degree
    have e : 1 + -η = a := by rw [ha]; ring
    rw [e] at this
    linarith only [this]
  have hηu : η * u = C₁ * cm * E := by
    rw [hE, hη]; ring
  have h4 : 4 * τ ≤ ‖1 - eC (pr i)‖ := by
    have := four_mul_le (pr i)
    linarith only [this, hi]
  have h5 : ‖latSum K 𝔟 Y φ‖ * (4 * τ) ≤ 2 * C₄ * E := by
    rw [hT]
    exact arith_mid (norm_nonneg _) hshift hcount hbern hηu hE1 hC₂.le
      (mul_nonneg (div_pos hV0 hk00).le hu0.le) h4 hC₄
  have h6 := arith_final hM hℓ0 hϱ0 hC₁ hC₄0.le hu0.le hE hτ h5
  refine h6.trans ?_
  have e : (V / k0 + 2 * C₂ + C₄ * C₁) * x / (N * M) = (V / k0 + 2 * C₂ + C₄ * C₁) * u / M := by
    rw [hu]; field_simp
  rw [e]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hu0.le) hM.le
  linarith only [div_pos hV0 hk00, hC₂]

end
end Dich
end PartIV
end ArithmeticRigidity
