/-
# Part IV, Lemma `nc:lem:R`, case (II), item 5: the sums `T_𝔢(t + η)`

Paper: `hexagon/part3.tex`, proof of Lemma `cm:lem:R`, "Case (II)", `cm:eq:classes`,
`cm:eq:cellint`, and item 5 of the proof of Lemma `nc:lem:R` (`part4.tex`).

Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`):

* **`classSums : 𝔞 ≠ 0 → ClassSums K 𝔞 c`**: for `φ = t + η`, `|η_σ| ≤ h/ϱ`, `𝔣 = 𝔣_𝔞(t)` and an
  integral ideal `𝔢` with `C N𝔣 h (N𝔢)^{1/2g} ≤ ϱ`,
  (A) if `𝔣 ∤ 𝔢`: `|T_𝔢(φ)| ≤ C N𝔣 (1 + (𝓎/N𝔢)^{1-1/2g})` (the character `e(⟨t,·⟩)` is not
      trivial on a short generator `v` of `𝔢𝔞`, `|1 - e(⟨φ, v⟩)| ≥ 2/N𝔣`, differencing by `v`);
  (B) if `𝔣 ∣ 𝔢`: `|T_𝔢(φ) - T_{(1)}(η)/N𝔢| ≤ C h (1 + (𝓎/N𝔢)^{1-1/2g})` (the `N𝔢` classes of
      `𝔞/𝔢𝔞` have short representatives `r`, and the sum over `r + 𝔢𝔞` differs from the sum
      over `𝔢𝔞` by a boundary term and by the factor `e(⟨η, r⟩) = 1 + O(h ℓ/ϱ)`).
-/
import ArithmeticRigidity.PartIV.CaseIIClass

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
set_option linter.unusedVariables false

variable {K : CField}

local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K

/-! ## Elementary inequalities -/

theorem pw_a {x N : ℝ} (d : ℝ) (hx : 0 < x) (hN : 0 < N) :
    N ^ (1 / d) * x ^ (1 - 1 / d) / N = (x / N) ^ (1 - 1 / d) := by
  rw [Real.div_rpow hx.le hN.le]
  have h := rpow_s_mul hN d
  have hNs : 0 < N ^ (1 - 1 / d) := Real.rpow_pos_of_pos hN _
  rw [div_eq_div_iff hN.ne' hNs.ne']
  calc N ^ (1 / d) * x ^ (1 - 1 / d) * N ^ (1 - 1 / d)
      = x ^ (1 - 1 / d) * (N ^ (1 - 1 / d) * N ^ (1 / d)) := by ring
    _ = x ^ (1 - 1 / d) * N := by rw [h]

/-- The boundary term for `δ = A₁ N^{1/d}` and the lattice of norm `N n`. -/
theorem cs_bdry {x N n A₁ : ℝ} (d : ℝ) (hx : 0 < x) (hN : 0 < N) (hn : 0 < n) :
    1 + A₁ * N ^ (1 / d) * x ^ (1 - 1 / d) / (N * n) + (x / (N * n)) ^ (1 - 1 / d)
      = 1 + (A₁ / n + (1 / n) ^ (1 - 1 / d)) * (x / N) ^ (1 - 1 / d) := by
  have h1 := pw_a d hx hN
  have h2 : (x / (N * n)) ^ (1 - 1 / d) = (x / N) ^ (1 - 1 / d) * (1 / n) ^ (1 - 1 / d) := by
    rw [← div_div]
    exact div_rpow_le' _ (by positivity) hn
  rw [h2, ← h1]
  field_simp
  ring

theorem cs_le {B a E : ℝ} (hB : 0 ≤ B) (ha : 0 ≤ a) (hE : 0 ≤ E) :
    B * (1 + a * E) ≤ B * (1 + a) * (1 + E) := by
  have : B * (1 + a) * (1 + E) - B * (1 + a * E) = B * (a + E) := by ring
  nlinarith [mul_nonneg hB (add_nonneg ha hE)]

theorem cs_auxA {T Nf b : ℝ} (hT : 0 ≤ T) (hNf : 1 ≤ Nf) (h : T * (2 / Nf) ≤ b) :
    T ≤ Nf * b := by
  have hNf0 : 0 < Nf := by linarith
  have h1 : T * 2 ≤ b * Nf := by
    have := mul_le_mul_of_nonneg_right h hNf0.le
    rwa [mul_assoc, div_mul_cancel₀ _ hNf0.ne'] at this
  nlinarith

/-- The main inequality of (B): `(h ℓ/ϱ) · #(𝔟 ∩ 𝔅) ≤ h (…) (1 + E)`. -/
theorem cs_auxB {h ℓ ϱ A₁ Ne x N n V k C₀ ns E cnt xs : ℝ} (hh : 1 ≤ h) (hℓ : ℓ = A₁ * Ne)
    (hℓ0 : 0 ≤ ℓ) (hℓϱ : ℓ ≤ ϱ) (hϱ : 0 < ϱ) (hx : 0 < x) (hN : 0 < N) (hn : 0 < n)
    (hk : 0 < k) (hV : 0 < V) (hC₀ : 0 < C₀) (hns : 0 ≤ ns) (hE0 : 0 ≤ E) (hA₁ : 0 ≤ A₁)
    (hxs : x / ϱ = xs) (hE : Ne * xs / N = E)
    (hcnt : cnt ≤ V * x / (k * (N * n)) + C₀ * (1 + ns * E)) (hcnt0 : 0 ≤ cnt) :
    h / ϱ * ℓ * cnt ≤ h * ((A₁ * V / (k * n) + C₀ * (1 + ns)) * (1 + E)) := by
  have h1 : h / ϱ * ℓ * cnt ≤ h / ϱ * ℓ * (V * x / (k * (N * n)) + C₀ * (1 + ns * E)) :=
    mul_le_mul_of_nonneg_left hcnt (by positivity)
  have h2 : h / ϱ * ℓ * (V * x / (k * (N * n))) = h * (A₁ * V / (k * n) * E) := by
    rw [← hE, ← hxs, hℓ]
    field_simp
  have h3 : h / ϱ * ℓ * (C₀ * (1 + ns * E)) ≤ h * (C₀ * (1 + ns * E)) := by
    have : h / ϱ * ℓ ≤ h := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hϱ]
      exact mul_le_mul_of_nonneg_left hℓϱ (by linarith)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h4 : A₁ * V / (k * n) * E + C₀ * (1 + ns * E)
      ≤ (A₁ * V / (k * n) + C₀ * (1 + ns)) * (1 + E) := by
    have p1 : 0 ≤ A₁ * V / (k * n) := by positivity
    nlinarith [mul_nonneg hC₀.le hE0, mul_nonneg hC₀.le hns, mul_nonneg p1 hE0]
  have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ h)
  rw [mul_add] at h1
  rw [mul_add] at h5
  linarith

variable (K) in
/-- **Item 5** (`cm:eq:classes`, `cm:eq:cellint`). -/
theorem classSums {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (c : ℝ) : ClassSums K 𝔞 c := by
  obtain ⟨C₁, hC₁, hshort⟩ := short_reps K
  obtain ⟨Cb, hCb, hbdry⟩ := boundary_count K c
  obtain ⟨C₀, hC₀, hcount⟩ := coset_count K c
  have hn := normR_pos h𝔞
  have hV₁ := volBox_one_pos K
  have hk := covolConst_pos K
  have hd0 : (0 : ℝ) < K.degree := by exact_mod_cast degree_pos K
  have hd1 : (1 : ℝ) ≤ K.degree := by exact_mod_cast degree_pos K
  have hs0 : (0 : ℝ) ≤ 1 - 1 / (K.degree : ℝ) := by
    rw [sub_nonneg, div_le_one hd0]; exact hd1
  have hDk : 0 ≤ Lim.Dk K := by unfold Lim.Dk; positivity
  set n : ℝ := normR K 𝔞 with hndef
  set V : ℝ := volBox K (fun _ => 1) with hVdef
  set A₁ : ℝ := C₁ * n ^ (1 / (K.degree : ℝ)) with hA₁
  have hA₁0 : 0 ≤ A₁ := by positivity
  set ns : ℝ := (1 / n) ^ (1 - 1 / (K.degree : ℝ)) with hns
  have hns0 : 0 ≤ ns := Real.rpow_nonneg (by positivity) _
  set B₁ : ℝ := Cb * (1 + (A₁ / n + ns)) with hB₁
  have hB₁0 : 0 ≤ B₁ := by positivity
  set B₂ : ℝ := 8 * Lim.Dk K * (A₁ * V / (covolConst K * n) + C₀ * (1 + ns)) with hB₂
  have hB₂0 : 0 ≤ B₂ := by
    have : 0 ≤ A₁ * V / (covolConst K * n) + C₀ * (1 + ns) := by positivity
    exact mul_nonneg (mul_nonneg (by norm_num) hDk) this
  have q1 : 0 ≤ 2 * |c| * A₁ := by positivity
  have q2 : 0 ≤ 4 * Lim.Dk K * A₁ := mul_nonneg (mul_nonneg (by norm_num) hDk) hA₁0
  refine ⟨1 + 2 * |c| * A₁ + 4 * Lim.Dk K * A₁ + B₁ + B₂, by linarith,
    fun Y hY hbal 𝔢 h𝔢 t η h hh hη hcond => ?_⟩
  have hc1 := balanced_one_le hY hbal
  have hc0 : 0 < c := by linarith
  rw [abs_of_pos hc0] at hcond ⊢
  have p1 : 0 ≤ 2 * c * A₁ := by positivity
  set Cbig : ℝ := 1 + 2 * c * A₁ + 4 * Lim.Dk K * A₁ + B₁ + B₂ with hCbig
  have hCbig0 : 0 ≤ Cbig := by linarith
  have h𝔣 := Lim.condIdeal_ne_bot h𝔞 t
  have hNf1 : (1 : ℝ) ≤ Ideal.absNorm (condIdeal K 𝔞 t) := one_le_absNorm h𝔣
  set Nf : ℝ := (Ideal.absNorm (condIdeal K 𝔞 t) : ℝ) with hNf
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm 𝔢 := one_le_absNorm h𝔢
  set N : ℝ := (Ideal.absNorm 𝔢 : ℝ) with hN
  have hN0 : 0 < N := by linarith
  have hNe1 : 1 ≤ N ^ (1 / (K.degree : ℝ)) := Real.one_le_rpow hN1 (by positivity)
  set Ne : ℝ := N ^ (1 / (K.degree : ℝ)) with hNe
  have hx := xR_pos K hY
  set x : ℝ := xR K Y with hxdef
  have hρ0 := rho_pos K hY
  have hρdef : rho K Y = x ^ (1 / (K.degree : ℝ)) := rfl
  set ϱ : ℝ := rho K Y with hϱ
  have hxs : x / ϱ = x ^ (1 - 1 / (K.degree : ℝ)) := by
    rw [hρdef, Real.rpow_sub hx, Real.rpow_one]
  set xs : ℝ := x ^ (1 - 1 / (K.degree : ℝ)) with hxsdef
  have hEdef : Ne * xs / N = (x / N) ^ (1 - 1 / (K.degree : ℝ)) := pw_a _ hx hN0
  set E : ℝ := (x / N) ^ (1 - 1 / (K.degree : ℝ)) with hE
  have hE0 : 0 ≤ E := Real.rpow_nonneg (by positivity) _
  -- the lattice `𝔟 = 𝔢𝔞`
  have h𝔟 := coe_mul_ne_zero h𝔞 h𝔢
  have hnb : normR K ((𝔢 : FI) * 𝔞) = N * n := normR_coe_mul K 𝔢 𝔞
  set ℓ : ℝ := C₁ * normR K ((𝔢 : FI) * 𝔞) ^ (1 / (K.degree : ℝ)) with hℓdef
  have hℓ : ℓ = A₁ * Ne := by
    rw [hℓdef, hnb, Real.mul_rpow hN0.le hn.le, hA₁, hNe]
    ring
  have hℓ0 : 0 ≤ ℓ := by rw [hℓ]; positivity
  -- consequences of the size condition
  set P : ℝ := Nf * h * Ne with hP
  have hP1 : Ne ≤ P := by
    have : 1 * Ne ≤ Nf * h * Ne :=
      mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hNf1 hh) (by linarith)
    linarith
  have hP0 : 0 ≤ P := by linarith
  have hcond' : Cbig * P ≤ ϱ := by
    have : Cbig * P = Cbig * Nf * h * Ne := by rw [hP]; ring
    rw [this]; exact hcond
  have hgen : ∀ a : ℝ, a ≤ Cbig → a * P ≤ ϱ := fun a ha =>
    (mul_le_mul_of_nonneg_right ha hP0).trans hcond'
  have h2cℓ : 2 * c * ℓ ≤ ϱ := by
    have h1 := hgen (2 * c * A₁) (by linarith)
    have h2 : 2 * c * A₁ * Ne ≤ 2 * c * A₁ * P := mul_le_mul_of_nonneg_left hP1 p1
    rw [hℓ]
    linarith
  have hℓϱ : ℓ ≤ ϱ := by
    have : ℓ * 1 ≤ ℓ * (2 * c) := mul_le_mul_of_nonneg_left (by linarith) hℓ0
    linarith
  have hDkℓ : 4 * Lim.Dk K * (h * ℓ) * Nf ≤ ϱ := by
    have h1 := hgen (4 * Lim.Dk K * A₁) (by linarith)
    have : 4 * Lim.Dk K * (h * ℓ) * Nf = 4 * Lim.Dk K * A₁ * P := by rw [hℓ, hP]; ring
    rw [this]; exact h1
  have hℓY : ∀ σ, ℓ < Y σ := fun σ => by
    have h2 : c⁻¹ * ϱ ≤ Y σ := (hbal σ).1
    have h3 : ℓ ≤ c⁻¹ * ϱ / 2 := by
      rw [le_div_iff₀ two_pos, inv_mul_eq_div, le_div_iff₀ hc0]
      linarith
    have h4 : 0 < c⁻¹ * ϱ := by positivity
    linarith
  -- the boundary term
  have hbd : ∀ x₀ : K.K,
      ((cosetPts K ((𝔢 : FI) * 𝔞) x₀ (fun σ => Y σ + ℓ)).ncard : ℝ)
        - ((cosetPts K ((𝔢 : FI) * 𝔞) x₀ (fun σ => Y σ - ℓ)).ncard : ℝ) ≤ B₁ * (1 + E) := by
    intro x₀
    refine (hbdry _ h𝔟 Y hY hbal x₀ ℓ hℓ0 h2cℓ).trans ?_
    rw [hnb, hℓ, cs_bdry _ hx hN0 hn]
    exact cs_le hCb.le (by positivity) hE0
  -- the number of points
  have hcnt : ((cosetPts K ((𝔢 : FI) * 𝔞) 0 Y).ncard : ℝ)
      ≤ V * x / (covolConst K * (N * n)) + C₀ * (1 + ns * E) := by
    have h1 := (abs_le.1 (hcount _ h𝔟 Y hY hbal 0).2).2
    rw [volBox_eq K, covolA_eq, hnb] at h1
    have h2 : (x / (N * n)) ^ (1 - 1 / (K.degree : ℝ)) = ns * E := by
      rw [← div_div, div_rpow_le' _ (by positivity) hn, mul_comm]
    rw [h2] at h1
    linarith
  -- the pairing with a short vector
  have hpair : ∀ v : K.K, (∀ σ : K.K →+* ℂ, ‖σ v‖ ≤ ℓ) →
      |pairing K η (mixedEmbedding K.K v)| ≤ Lim.Dk K * (h / ϱ * ℓ) := by
    intro v hv
    refine Lim.abs_pairing_le (K := K) fun w' => ?_
    have h3 : normAtPlace w' (mixedEmbedding K.K v) ≤ ℓ := by
      have := hv w'.embedding
      rwa [norm_embedding_eq, ← normAtPlace_apply] at this
    exact mul_le_mul (hη w') h3 (normAtPlace_nonneg _ _) (by positivity)
  have hhℓ : Lim.Dk K * (h / ϱ * ℓ) ≤ 1 / (4 * Nf) := by
    rw [show Lim.Dk K * (h / ϱ * ℓ) = Lim.Dk K * (h * ℓ) / ϱ by ring, div_le_div_iff₀ hρ0
      (by positivity)]
    linarith
  rw [typeISum_eq_cosetSum, typeISum_top]
  constructor
  · -- (A)
    intro hne
    obtain ⟨G, hG, hGgen⟩ := (hshort _ h𝔟).2
    obtain ⟨v, hvG, hvnon⟩ := exists_nonint h𝔞 hne hGgen
    obtain ⟨hv𝔟, hvn⟩ := hG v hvG
    obtain ⟨k, hk'⟩ := Lim.exists_int_trace h𝔞 (dvd_refl (Ideal.absNorm (condIdeal K 𝔞 t)))
      (mem_of_mem_mul hv𝔟)
    set q : ℝ := ((Algebra.trace ℚ K.K (t * v) : ℚ) : ℝ) with hq
    have hkq : ((Ideal.absNorm (condIdeal K 𝔞 t) : ℕ) : ℝ) * q = k := by
      rw [← hk', hq, mul_smul_comm, map_nsmul, nsmul_eq_mul]
      push_cast
      ring
    have hq4 := norm_one_sub_eC_of_denominator
      (Nat.pos_of_ne_zero fun h0 => h𝔣 (Ideal.absNorm_eq_zero_iff.1 h0)) hkq hvnon
    set p : ℝ := pairing K η (mixedEmbedding K.K v) with hp
    have hpb := (hpair v hvn).trans hhℓ
    have hsh := shift h𝔟 0 v hY hℓ0 hℓY hvn (mixedEmbedding K.K t + η)
    rw [cosetSum_add_mem _ 0 hv𝔟, pairing_add_left, Lim.pairing_mixedEmbedding, ← hq, ← hp,
      eC_add] at hsh
    set T := cosetSum K ((𝔢 : FI) * 𝔞) 0 Y (mixedEmbedding K.K t + η) with hT
    have e1 : T - eC q * eC p * T = (1 - eC q * eC p) * T := by ring
    rw [e1, norm_mul] at hsh
    have h1 : ‖1 - eC q‖ ≤ ‖1 - eC q * eC p‖ + ‖eC p - 1‖ := by
      have e2 : 1 - eC q = (1 - eC q * eC p) + eC q * (eC p - 1) := by ring
      rw [e2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_eC, one_mul]
    have h2 := norm_eC_sub_one_le p
    have h3 : 2 * Real.pi * |p| ≤ 2 / Nf := by
      have hpi := Real.pi_le_four
      have hpp := Real.pi_pos
      have h4 : 2 * Real.pi * |p| ≤ 2 * Real.pi * (1 / (4 * Nf)) :=
        mul_le_mul_of_nonneg_left hpb (by positivity)
      have h5 : 2 * Real.pi * (1 / (4 * Nf)) ≤ 2 * 4 * (1 / (4 * Nf)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h6 : 2 * 4 * (1 / (4 * Nf)) = 2 / Nf := by field_simp
      linarith
    have h4 : 2 / Nf ≤ ‖1 - eC q * eC p‖ := by
      have : 4 / Nf = 2 / Nf + 2 / Nf := by ring
      linarith
    have h5 : ‖T‖ * (2 / Nf) ≤ B₁ * (1 + E) := by
      have := mul_le_mul_of_nonneg_right h4 (norm_nonneg T)
      have hb := hbd (0 + v)
      linarith
    have h6 := cs_auxA (norm_nonneg T) hNf1 h5
    have h7 : Nf * (B₁ * (1 + E)) ≤ Cbig * Nf * (1 + E) := by
      have : B₁ * (Nf * (1 + E)) ≤ Cbig * (Nf * (1 + E)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    linarith
  · -- (B)
    intro hle
    -- the character is trivial on `𝔢𝔞`
    have htriv : cosetSum K ((𝔢 : FI) * 𝔞) 0 Y (mixedEmbedding K.K t + η)
        = cosetSum K ((𝔢 : FI) * 𝔞) 0 Y η := by
      rw [cosetSum_eq_sum h𝔟 0 hY, cosetSum_eq_sum h𝔟 0 hY]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Set.Finite.mem_toFinset] at hy
      have hy𝔟 : y ∈ (𝔢 : FI) * 𝔞 := by have := hy.1; rwa [sub_zero] at this
      obtain ⟨m, hm⟩ := int_of_le h𝔞 hle hy𝔟
      rw [pairing_add_left, Lim.pairing_mixedEmbedding, hm, eC_add, eC_int, one_mul]
    rw [htriv]
    set Tb := cosetSum K ((𝔢 : FI) * 𝔞) 0 Y η with hTb
    -- representatives
    choose sel hsel hseln using (hshort _ h𝔟).1
    obtain ⟨R, hRcard, hRmem, hRu⟩ := exists_transversal h𝔞 h𝔢 sel hsel
    rw [cosetSum_decomp h𝔞 h𝔢 hY η (fun r hr => (hRmem r hr).1) hRu]
    have hTbn := norm_cosetSum_le h𝔟 0 hY η
    rw [← hTb] at hTbn
    have hcnt0 : (0 : ℝ) ≤ ((cosetPts K ((𝔢 : FI) * 𝔞) 0 Y).ncard : ℝ) := Nat.cast_nonneg _
    have hB := cs_auxB hh hℓ hℓ0 hℓϱ hρ0 hx hN0 hn hk hV₁ hC₀ hns0 hE0 hA₁0 hxs hEdef hcnt hcnt0
    set M : ℝ := (B₁ + h * B₂) * (1 + E) with hM
    have hterm : ∀ r ∈ R, ‖cosetSum K ((𝔢 : FI) * 𝔞) r Y η - Tb‖ ≤ M := by
      intro r hr
      obtain ⟨-, x', rfl⟩ := hRmem r hr
      have hsh := shift h𝔟 0 (sel x') hY hℓ0 hℓY (hseln x') η
      rw [zero_add, ← hTb] at hsh
      have hb := hbd (0 + sel x')
      rw [zero_add] at hb
      set p : ℝ := pairing K η (mixedEmbedding K.K (sel x')) with hp
      have hpb := hpair (sel x') (hseln x')
      have h1 : ‖eC p * Tb - Tb‖ ≤ h * B₂ * (1 + E) := by
        have e1 : eC p * Tb - Tb = (eC p - 1) * Tb := by ring
        rw [e1, norm_mul]
        have h2 := norm_eC_sub_one_le p
        have hpi := Real.pi_le_four
        have hpp := Real.pi_pos
        have h3 : ‖eC p - 1‖ ≤ 8 * (Lim.Dk K * (h / ϱ * ℓ)) := by
          have h4 : 2 * Real.pi * |p| ≤ 2 * Real.pi * (Lim.Dk K * (h / ϱ * ℓ)) :=
            mul_le_mul_of_nonneg_left hpb (by positivity)
          have h5 : 2 * Real.pi * (Lim.Dk K * (h / ϱ * ℓ)) ≤ 2 * 4 * (Lim.Dk K * (h / ϱ * ℓ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (le_trans (abs_nonneg p) hpb)
          linarith
        have h6 : ‖eC p - 1‖ * ‖Tb‖
            ≤ 8 * (Lim.Dk K * (h / ϱ * ℓ)) * ((cosetPts K ((𝔢 : FI) * 𝔞) 0 Y).ncard : ℝ) :=
          mul_le_mul h3 hTbn (norm_nonneg _) (le_trans (norm_nonneg _) h3)
        have h7 : 8 * (Lim.Dk K * (h / ϱ * ℓ)) * ((cosetPts K ((𝔢 : FI) * 𝔞) 0 Y).ncard : ℝ)
            = 8 * Lim.Dk K * (h / ϱ * ℓ * ((cosetPts K ((𝔢 : FI) * 𝔞) 0 Y).ncard : ℝ)) := by ring
        have h8 := mul_le_mul_of_nonneg_left hB (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hDk)
        have h9 : 8 * Lim.Dk K * (h * ((A₁ * V / (covolConst K * n) + C₀ * (1 + ns)) * (1 + E)))
            = h * B₂ * (1 + E) := by rw [hB₂]; ring
        linarith
      have e2 : cosetSum K ((𝔢 : FI) * 𝔞) (sel x') Y η - Tb
          = (cosetSum K ((𝔢 : FI) * 𝔞) (sel x') Y η - eC p * Tb) + (eC p * Tb - Tb) := by ring
      rw [e2]
      refine (norm_add_le _ _).trans ?_
      rw [hM, add_mul]
      linarith
    have hsum : ‖∑ r ∈ R, cosetSum K ((𝔢 : FI) * 𝔞) r Y η - N * Tb‖ ≤ N * M := by
      have e3 : ∑ r ∈ R, cosetSum K ((𝔢 : FI) * 𝔞) r Y η - (N : ℂ) * Tb
          = ∑ r ∈ R, (cosetSum K ((𝔢 : FI) * 𝔞) r Y η - Tb) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hRcard, nsmul_eq_mul, hN]
        push_cast
        rfl
      rw [e3]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, hRcard, nsmul_eq_mul]
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
    have e4 : Tb - (∑ r ∈ R, cosetSum K ((𝔢 : FI) * 𝔞) r Y η) / (N : ℂ)
        = -((∑ r ∈ R, cosetSum K ((𝔢 : FI) * 𝔞) r Y η - N * Tb) / (N : ℂ)) := by
      field_simp
      ring
    rw [e4, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN0,
      div_le_iff₀ hN0]
    refine hsum.trans ?_
    have h10 : M ≤ Cbig * h * (1 + E) := by
      rw [hM]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have h11 : B₁ * 1 ≤ B₁ * h := mul_le_mul_of_nonneg_left hh hB₁0
      have h12 : (B₁ + B₂) * h ≤ Cbig * h := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    calc N * M ≤ N * (Cbig * h * (1 + E)) := mul_le_mul_of_nonneg_left h10 hN0.le
      _ = Cbig * h * (1 + E) * N := by ring

end

end CaseII
end PartIV
end ArithmeticRigidity
