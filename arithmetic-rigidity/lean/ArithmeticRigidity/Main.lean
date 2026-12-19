/-
Theorem D of the paper: rigidity on Goel's structure theorem.
-/
import ArithmeticRigidity.Inputs
import ArithmeticRigidity.GoelEveryPoint
import ArithmeticRigidity.Constants
import ArithmeticRigidity.Geometry

namespace ArithmeticRigidity

/-- The conclusion of Theorem D for a constant `c`. -/
def RigidityBelow (c₀ : ℝ) : Prop :=
  ∀ c : ℝ, c < c₀ → ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ P.card → FewDistances c P →
    SimilarToSubsetOfTriLattice P

/-- `FewDistances` is monotone in the constant. -/
theorem fewDistances_mono {c c' : ℝ} {P : Finset ℂ} (h : c ≤ c') (hP : FewDistances c P) :
    FewDistances c' P := by
  unfold FewDistances at *
  refine hP.trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)

/-- The boxes of integers increase with the radius. -/
theorem intBox_mono {K : IntermediateField ℚ ℂ} {R R' : ℝ} (h : R ≤ R') {z : ℂ}
    (hz : z ∈ intBox K R) : z ∈ intBox K R' := by
  obtain ⟨hK, hint, hσ⟩ := hz
  exact ⟨hK, hint, fun σ => (hσ σ).trans h⟩

/-- A margin `t` with `c < c₀ (1 - t)²`. -/
theorem exists_margin {c c₀ : ℝ} (hc0 : 0 < c) (hc : c < c₀) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ c < c₀ * ((1 - t) * (1 - t)) := by
  have hc₀ : 0 < c₀ := hc0.trans hc
  set q : ℝ := c / c₀ with hq
  have hq0 : 0 < q := div_pos hc0 hc₀
  have hq1 : q < 1 := (div_lt_one hc₀).mpr hc
  have hcq : c = q * c₀ := by rw [hq]; field_simp
  refine ⟨(1 - q) / 2, by linarith, by linarith, ?_⟩
  rw [hcq]
  have : 0 < c₀ * ((1 - q) / 2) ^ 2 := by
    have : 0 < (1 - q) / 2 := by linarith
    positivity
  nlinarith

/-- Comparison of the lower bound on a large subset with the upper bound on the set. -/
theorem kappa_le {κ c ε τ s n : ℝ} (hκ : 0 ≤ κ) (hε : ε ≤ 1 / 2) (hτ : τ < 1) (hn : 4 ≤ n)
    (hs1 : (1 - ε) * n ≤ s) (hs2 : s ≤ n)
    (h : (1 - τ) * κ * s / Real.sqrt (Real.log s) ≤ c * n / Real.sqrt (Real.log (2 * n))) :
    (1 - τ) * (1 - ε) * κ ≤ c := by
  have hs : 2 ≤ s := by nlinarith
  have hlogs : 0 < Real.log s := Real.log_pos (by linarith)
  have hlogle : Real.log s ≤ Real.log (2 * n) := Real.log_le_log (by linarith) (by linarith)
  have hsq : 0 < Real.sqrt (Real.log s) := Real.sqrt_pos.mpr hlogs
  have hsq2 : 0 < Real.sqrt (Real.log (2 * n)) := Real.sqrt_pos.mpr (hlogs.trans_le hlogle)
  have h0 : 0 ≤ (1 - τ) * κ := mul_nonneg (by linarith) hκ
  have h1 : (1 - τ) * κ * s / Real.sqrt (Real.log (2 * n))
      ≤ (1 - τ) * κ * s / Real.sqrt (Real.log s) :=
    div_le_div_of_nonneg_left (mul_nonneg h0 (by linarith)) hsq (Real.sqrt_le_sqrt hlogle)
  have h2 : (1 - τ) * κ * s ≤ c * n := (div_le_div_iff_of_pos_right hsq2).mp (h1.trans h)
  have h3 : (1 - τ) * (1 - ε) * κ * n ≤ c * n := by
    nlinarith [mul_le_mul_of_nonneg_left hs1 h0]
  exact le_of_mul_le_mul_right h3 (by linarith)

/-- For large `n`, a set with few distances has fewer than `|S| / 2` of them when
`|S| ≥ n / 2`. -/
theorem two_D_lt {c n s : ℝ} {P : Finset ℂ} (hc : 0 < c) (hn : 0 < n)
    (hexp : Real.exp ((4 * c) ^ 2 + 1) ≤ n)
    (hD : (D P : ℝ) ≤ c * n / Real.sqrt (Real.log (2 * n))) (hs : n / 2 ≤ s) :
    2 * (D P : ℝ) < s := by
  have hlog : (4 * c) ^ 2 + 1 ≤ Real.log (2 * n) := by
    have h1 : (4 * c) ^ 2 + 1 ≤ Real.log n := (Real.le_log_iff_exp_le hn).mpr hexp
    exact h1.trans (Real.log_le_log hn (by linarith))
  have hsq : 4 * c < Real.sqrt (Real.log (2 * n)) :=
    (Real.lt_sqrt (by positivity)).mpr (by linarith)
  have hsq0 : 0 < Real.sqrt (Real.log (2 * n)) := by linarith
  have h1 : c * n / Real.sqrt (Real.log (2 * n)) < n / 4 := by
    rw [div_lt_iff₀ hsq0]
    nlinarith
  linarith

/-- Theorem D (deduction): Goel's structure theorem, the dense-subset bound and the gap
imply that every large planar set with `D(P) ≤ c n / √(log 2n)`, `c < c_□`, is similar to a
subset of the triangular lattice. -/
theorem theoremD_of_inputs (hG : GoelHypothesis) (κ : CField → ℝ)
    (hA : DenseSubsetBound κ) (hB : Gap κ) : RigidityBelow cSq := by
  obtain ⟨hω, hi, hother⟩ := hB
  have hTri0 : 0 < cTri := cTri_pos
  have hTriSq : cTri < cSq := cTri_lt_cSq
  have hSq : cSq < 1.066 := cSq_lt
  have hSq0 : 0 < cSq := hTri0.trans hTriSq
  intro c₁ hc₁
  -- enlarge `c` so that it is positive
  set c : ℝ := max c₁ (cSq / 2) with hc_def
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hc : c < cSq := max_lt hc₁ (by linarith)
  obtain ⟨t, ht0, hthalf, htc⟩ := exists_margin hc0 hc
  have ht1 : t < 1 := by linarith
  obtain ⟨𝒦, h𝒦fin, hG'⟩ := hG (max 1 c) (le_max_left _ _)
  obtain ⟨n₂, M, hGM⟩ := hG' t ht0 hthalf
  set M' : ℝ := max M 1 with hM'_def
  have hM'0 : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hδ : ∀ K : CField, 0 < (1 - t) / M' ^ K.degree := fun K =>
    div_pos (by linarith) (pow_pos hM'0 _)
  choose n₁ hn₁ using fun K : CField => hA K ((1 - t) / M' ^ K.degree) t (hδ K) ht0
  obtain ⟨N₁, hN₁⟩ := (h𝒦fin.image n₁).bddAbove
  refine ⟨max (max n₂ 4) (max (2 * N₁) ⌈Real.exp ((4 * c) ^ 2 + 1)⌉₊), ?_⟩
  intro P hPn hfew₁
  have hn2 : n₂ ≤ P.card := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hPn
  have hn4 : 4 ≤ P.card := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hPn
  have hnN : 2 * N₁ ≤ P.card := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hPn
  have hnE : ⌈Real.exp ((4 * c) ^ 2 + 1)⌉₊ ≤ P.card :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hPn
  have hn4' : (4 : ℝ) ≤ P.card := by exact_mod_cast hn4
  have hnpos : (0 : ℝ) < P.card := by linarith
  have hnE' : Real.exp ((4 * c) ^ 2 + 1) ≤ P.card := Nat.ceil_le.mp hnE
  have hfew : FewDistances c P := fewDistances_mono (le_max_left _ _) hfew₁
  have hfewC : FewDistances (max 1 c) P := fewDistances_mono (le_max_right _ _) hfew
  obtain ⟨K, hK, a, b, ha, S, hSP, hScard, hbox⟩ := hGM P hn2 hfewC
  have hSle : (S.card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card hSP
  have hShalf : (P.card : ℝ) / 2 ≤ S.card := by
    have : (1 - t) * (P.card : ℝ) ≤ S.card := hScard
    nlinarith
  have hDS : D S ≤ D P := D_mono hSP
  -- the field is `ℚ(ω)`
  have hKω : K.K = Qω := by
    by_contra hne
    have hκ : cSq ≤ κ K := by
      by_cases hKi : K.K = Qi
      · exact (hi K hKi).ge
      · exact le_trans hSq.le (hother K hne hKi)
    have hd : 0 < K.degree := by
      have := K.finite
      exact Module.finrank_pos
    have hdne : (K.degree : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    set R : ℝ := M' * (P.card : ℝ) ^ (1 / (K.degree : ℝ)) with hR_def
    have hrp : (0 : ℝ) < (P.card : ℝ) ^ (1 / (K.degree : ℝ)) := Real.rpow_pos_of_pos hnpos _
    have hR0 : 0 < R := mul_pos hM'0 hrp
    have hRd : R ^ K.degree = M' ^ K.degree * P.card := by
      rw [hR_def, mul_pow, ← Real.rpow_natCast ((P.card : ℝ) ^ (1 / (K.degree : ℝ))),
        ← Real.rpow_mul hnpos.le, one_div, inv_mul_cancel₀ hdne, Real.rpow_one]
    set S' : Finset ℂ := S.image fun z => a * z + b with hS'_def
    have hinj : Function.Injective fun z : ℂ => a * z + b := by
      intro x y hxy
      have : a * x = a * y := by simpa using hxy
      exact mul_left_cancel₀ ha this
    have hcard' : S'.card = S.card := Finset.card_image_of_injective _ hinj
    have hsub : (S' : Set ℂ) ⊆ intBox K.K R := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      exact intBox_mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hrp.le) (hbox z hz)
    have hN : n₁ K ≤ S'.card := by
      have h1 : n₁ K ≤ N₁ := hN₁ (Set.mem_image_of_mem _ hK)
      have h2 : ((2 * N₁ : ℕ) : ℝ) ≤ P.card := by exact_mod_cast hnN
      have h3 : (N₁ : ℝ) ≤ S.card := by push_cast at h2; linarith
      rw [hcard']
      exact le_trans h1 (by exact_mod_cast h3)
    have hdens : (1 - t) / M' ^ K.degree * R ^ K.degree ≤ S'.card := by
      rw [hRd, hcard']
      have : (1 - t) / M' ^ K.degree * (M' ^ K.degree * P.card) = (1 - t) * P.card := by
        field_simp
      rw [this]; exact hScard
    have hlow := hn₁ K R S' hR0 hsub hN hdens
    rw [hcard', D_image_similarity S a b ha] at hlow
    have hup : (D S : ℝ) ≤ c * P.card / Real.sqrt (Real.log (2 * P.card)) :=
      le_trans (by exact_mod_cast hDS) hfew
    have hkey := kappa_le (hSq0.le.trans hκ) hthalf ht1 hn4' hScard hSle (hlow.trans hup)
    have h1t : 0 < (1 - t) * (1 - t) := mul_pos (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hκ h1t.le]
  have hS : ∀ z ∈ S, a * z + b ∈ Qω := by
    intro z hz
    obtain ⟨h, -⟩ := hbox z hz
    exact hKω ▸ h
  have hbig : 2 * D P < S.card := by
    have : (2 * (D P : ℝ)) < S.card := two_D_lt hc0 hnpos hnE' hfew hShalf
    exact_mod_cast this
  exact similar_of_large_subset_in_Qω P S a b ha hSP hS hbig

/-- Theorem D. Depends on `goel_structure_theorem` (GOEL) and
`paper_dense_subsets_and_gap` (PAPER). -/
theorem theoremD : RigidityBelow cSq := by
  obtain ⟨κ, hA, hB⟩ := paper_dense_subsets_and_gap
  exact theoremD_of_inputs goel_structure_theorem κ hA hB

end ArithmeticRigidity
