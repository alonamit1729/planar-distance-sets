/-
Recovery of the remaining points (paper: circumcentre lemma `qr:lem:circumcentre` and the
last step of the proofs of the rigidity theorems).
-/
import ArithmeticRigidity.Defs

namespace ArithmeticRigidity

open Complex in
theorem mem_distSet {P : Finset ℂ} {d : ℝ} :
    d ∈ distSet P ↔ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ dist p q = d := by
  simp only [distSet, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨p, q, ⟨hp, hq, hpq⟩, rfl⟩
    exact ⟨p, hp, q, hq, hpq, rfl⟩
  · rintro ⟨p, hp, q, hq, hpq, rfl⟩
    exact ⟨p, q, ⟨hp, hq, hpq⟩, rfl⟩

/-- The number of distances is invariant under direct similarities. -/
theorem D_image_similarity (P : Finset ℂ) (a b : ℂ) (ha : a ≠ 0) :
    D (P.image fun z => a * z + b) = D P := by
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have key : distSet (P.image fun z => a * z + b) = (distSet P).image (fun d => ‖a‖ * d) := by
    ext d
    simp only [mem_distSet, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hne, rfl⟩
      refine ⟨dist p q, ⟨p, hp, q, hq, ?_, rfl⟩, ?_⟩
      · rintro rfl; exact hne rfl
      · rw [dist_eq_norm, dist_eq_norm, ← norm_mul]; congr 1; ring
    · rintro ⟨_, ⟨p, hp, q, hq, hne, rfl⟩, rfl⟩
      refine ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, ?_, ?_⟩
      · intro h
        apply hne
        have : a * (p - q) = 0 := by linear_combination h
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h ha
        · exact sub_eq_zero.mp h
      · rw [dist_eq_norm, dist_eq_norm, ← norm_mul]; congr 1; ring
  unfold D
  rw [key]
  exact Finset.card_image_of_injective _ (mul_right_injective₀ hna)

/-- A subset has at most as many distances. -/
theorem D_mono {S P : Finset ℂ} (h : S ⊆ P) : D S ≤ D P :=
  Finset.card_le_card (Finset.image_subset_image (Finset.offDiag_mono h))

theorem ω_sq : ω ^ 2 = -1 - ω := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [ω, pow_two]; nlinarith
  · simp [ω, pow_two]; ring

theorem ω_conj : (starRingEnd ℂ) ω = -1 - ω := by
  apply Complex.ext
  · simp [ω]; ring
  · simp [ω]

theorem ω_mem : ω ∈ Qω := IntermediateField.mem_adjoin_simple_self ℚ ω

theorem ω_integral : IsIntegral ℚ ω := by
  have h : ω ^ 3 = 1 := by
    have := ω_sq
    linear_combination (ω - 1) * this
  exact IsIntegral.of_pow (n := 3) (by norm_num) (h ▸ isIntegral_one)

/-- Every element of `ℚ(ω)` is `p + q ω` with `p, q` rational. -/
theorem exists_rat_of_mem_Qω {z : ℂ} (hz : z ∈ Qω) : ∃ p q : ℚ, z = p + q * ω := by
  have hz' : z ∈ Algebra.adjoin ℚ {ω} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ω_integral.isAlgebraic]
    exact hz
  clear hz
  induction hz' using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact ⟨0, 1, by simp [hx]⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, q, rfl⟩ := hx
    obtain ⟨p', q', rfl⟩ := hy
    exact ⟨p + p', q + q', by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, q, rfl⟩ := hx
    obtain ⟨p', q', rfl⟩ := hy
    exact ⟨p * p' - q * q', p * q' + q * p' - q * q', by
      push_cast; linear_combination (q : ℂ) * q' * ω_sq⟩

theorem conj_mem_Qω {z : ℂ} (hz : z ∈ Qω) : (starRingEnd ℂ) z ∈ Qω := by
  obtain ⟨p, q, rfl⟩ := exists_rat_of_mem_Qω hz
  have : (starRingEnd ℂ) ((p : ℂ) + q * ω) = (p : ℂ) + q * (-1 - ω) := by
    simp [ω_conj]
  rw [this]
  have hr : ∀ r : ℚ, (r : ℂ) ∈ Qω := fun r => by
    simpa only [eq_ratCast] using Qω.algebraMap_mem r
  exact Qω.add_mem (hr p) (Qω.mul_mem (hr q) (Qω.sub_mem (Qω.neg_mem Qω.one_mem) ω_mem))

/-- Circumcentre lemma: a point equidistant from three distinct points of a conjugation-stable
field lies in that field. -/
theorem circumcentre_mem (K : IntermediateField ℚ ℂ)
    (hK : ∀ z ∈ K, (starRingEnd ℂ) z ∈ K) (Y v w : ℂ) (hv : v ∈ K) (hw : w ∈ K)
    (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hvw : v ≠ w)
    (h1 : ‖Y‖ = ‖Y - v‖) (h2 : ‖Y‖ = ‖Y - w‖) : Y ∈ K := by
  have conv : ∀ u : ℂ, ‖Y‖ = ‖Y - u‖ →
      Y * (starRingEnd ℂ) u + (starRingEnd ℂ) Y * u = u * (starRingEnd ℂ) u := by
    intro u hu
    have h : Complex.normSq Y = Complex.normSq (Y - u) := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hu]
    have h' : Y * (starRingEnd ℂ) Y = (Y - u) * (starRingEnd ℂ) (Y - u) := by
      rw [Complex.mul_conj, Complex.mul_conj, h]
    rw [map_sub] at h'
    linear_combination h'
  have e1 := conv v h1
  have e2 := conv w h2
  set cv := (starRingEnd ℂ) v with hcv
  set cw := (starRingEnd ℂ) w with hcw
  set cY := (starRingEnd ℂ) Y
  have hcv0 : cv ≠ 0 := by simpa [hcv] using hv0
  have hdet : cv * w - v * cw ≠ 0 := by
    intro hd
    have hd' : cv * w = v * cw := sub_eq_zero.mp hd
    have a1 : w * (Y * cv + cY * v) = v * (Y * cw + cY * w) := by
      linear_combination Y * hd'
    rw [e1, e2] at a1
    have a2 : (v * w) * (cv - cw) = 0 := by linear_combination a1
    rcases mul_eq_zero.mp a2 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact hv0 h
      · exact hw0 h
    · exact hvw ((starRingEnd ℂ).injective (sub_eq_zero.mp h))
  have hY : Y = (v * cv * w - w * cw * v) / (cv * w - v * cw) := by
    rw [eq_div_iff hdet]
    linear_combination w * e1 - v * e2
  rw [hY]
  have hcvK : cv ∈ K := hK v hv
  have hcwK : cw ∈ K := hK w hw
  exact K.div_mem (K.sub_mem (K.mul_mem (K.mul_mem hv hcvK) hw) (K.mul_mem (K.mul_mem hw hcwK) hv))
    (K.sub_mem (K.mul_mem hcvK hw) (K.mul_mem hv hcwK))

/-- Clearing denominators over a finite set. -/
theorem exists_common_denominator (T : Finset ℂ) (hT : ∀ t ∈ T, ∃ p q : ℚ, t = p + q * ω) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ t ∈ T, (m : ℂ) * t ∈ triLattice := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert t T _ ih =>
    obtain ⟨m, hm, hmT⟩ := ih fun t ht => hT t (Finset.mem_insert_of_mem ht)
    obtain ⟨p, q, rfl⟩ := hT t (Finset.mem_insert_self _ _)
    have hp : (p.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.den_nz
    have hq : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    refine ⟨m * (p.den * q.den), mul_ne_zero hm (mul_ne_zero (by exact_mod_cast p.den_nz)
      (by exact_mod_cast q.den_nz)), ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · refine ⟨m * q.den * p.num, m * p.den * q.num, ?_⟩
      rw [Rat.cast_def p, Rat.cast_def q]
      push_cast
      field_simp
    · obtain ⟨c, d, hcd⟩ := hmT z hz
      refine ⟨p.den * q.den * c, p.den * q.den * d, ?_⟩
      push_cast
      linear_combination (p.den : ℂ) * q.den * hcd

/-- If more than `2 D(P)` points of `P` are mapped into `ℚ(ω)` by a similarity, then all of
`P` is, and `P` is similar to a subset of the triangular lattice. -/
theorem similar_of_large_subset_in_Qω (P S : Finset ℂ) (a b : ℂ) (ha : a ≠ 0) (hSP : S ⊆ P)
    (hS : ∀ z ∈ S, a * z + b ∈ Qω) (hcard : 2 * D P < S.card) :
    SimilarToSubsetOfTriLattice P := by
  have hall : ∀ x ∈ P, a * x + b ∈ Qω := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact hS x hxS
    have hmaps : ∀ s ∈ S, dist x s ∈ distSet P := fun s hs =>
      mem_distSet.mpr ⟨x, hx, s, hSP hs, fun h => hxS (h ▸ hs), rfl⟩
    have hc : (distSet P).card * 2 < S.card := by
      have : (distSet P).card = D P := rfl
      omega
    obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hc
    obtain ⟨s₁, s₂, s₃, h₁, h₂, h₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp hy
    simp only [Finset.mem_filter] at h₁ h₂ h₃
    have key : a * (x - s₁) ∈ Qω := by
      refine circumcentre_mem Qω (fun z hz => conj_mem_Qω hz) _ (a * (s₂ - s₁)) (a * (s₃ - s₁))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · have := Qω.sub_mem (hS s₂ h₂.1) (hS s₁ h₁.1)
        convert this using 1; ring
      · have := Qω.sub_mem (hS s₃ h₃.1) (hS s₁ h₁.1)
        convert this using 1; ring
      · exact mul_ne_zero ha (sub_ne_zero.mpr (Ne.symm h12))
      · exact mul_ne_zero ha (sub_ne_zero.mpr (Ne.symm h13))
      · intro h
        exact h23 (sub_left_injective (mul_left_cancel₀ ha h))
      · have e : a * (x - s₁) - a * (s₂ - s₁) = a * (x - s₂) := by ring
        rw [e, norm_mul, norm_mul, ← dist_eq_norm, ← dist_eq_norm, h₁.2, h₂.2]
      · have e : a * (x - s₁) - a * (s₃ - s₁) = a * (x - s₃) := by ring
        rw [e, norm_mul, norm_mul, ← dist_eq_norm, ← dist_eq_norm, h₁.2, h₃.2]
    have := Qω.add_mem key (hS s₁ h₁.1)
    convert this using 1; ring
  obtain ⟨m, hm, hmT⟩ := exists_common_denominator (P.image fun z => a * z + b) (by
    intro t ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    exact exists_rat_of_mem_Qω (hall z hz))
  refine ⟨m * a, m * b, mul_ne_zero (Int.cast_ne_zero.mpr hm) ha, fun z hz => ?_⟩
  have := hmT _ (Finset.mem_image_of_mem _ hz)
  convert this using 1; ring

end ArithmeticRigidity
