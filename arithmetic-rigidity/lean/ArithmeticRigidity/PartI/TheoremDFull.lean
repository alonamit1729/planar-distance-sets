/-
Part I: the remaining statements of Theorem D (`qr:thm:introD`), that is, of
Theorem `qr:thm:spectrum`, Theorem `qr:thm:goelmain` and Corollary `qr:cor:sharpconstant`,
as deductions from the inputs

* `GoelHypothesis` (`qr:hyp:G`), `DenseSubsetBound κ` (Theorem A, `qr:thm:introA` /
  `qr:thm:MSall`), `Gap κ` (Theorem B, `qr:thm:gap`): for the lower bounds;
* `PartII.Classical.LandauTheorem` (Landau) and `BernaysTheorem` (Bernays): for the upper bounds
  from lattice discs.

See the summary and the ISSUES block at the end of the file.
-/
import ArithmeticRigidity.Main
import ArithmeticRigidity.PartI.ExactKProof

namespace ArithmeticRigidity

namespace PartI

open Complex PartII Filter

/-! ### Elementary facts -/

/-- A planar set with `k` distinct distances has at most `2 (k + 1)²` points: a point is
determined by its distances to two fixed points and the side of the line through them. So the
extremal functions `g_=(k)` and `g_≤(k)` are finite. -/
theorem card_le_of_D (P : Finset ℂ) : P.card ≤ 2 * (D P + 1) ^ 2 := by
  classical
  by_cases h : ∃ p ∈ P, ∃ q ∈ P, p ≠ q
  · obtain ⟨p, hp, q, hq, hpq⟩ := h
    have hqp : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
    set E : Finset ℝ := insert 0 (distSet P) with hE
    have hEc : E.card ≤ D P + 1 := Finset.card_insert_le _ _
    set φ : ℂ → ℝ × ℝ × Bool :=
      fun z => (dist z p, dist z q, decide (0 ≤ ((z - p) / (q - p)).im)) with hφ
    have hmaps : ∀ z ∈ P, φ z ∈ E ×ˢ E ×ˢ (Finset.univ : Finset Bool) := by
      intro z hz
      simp only [Finset.mem_product, Finset.mem_univ, and_true, hφ]
      constructor
      · by_cases hzp : z = p
        · simp [hzp, hE]
        · exact Finset.mem_insert_of_mem (mem_distSet.mpr ⟨z, hz, p, hp, hzp, rfl⟩)
      · by_cases hzq : z = q
        · simp [hzq, hE]
        · exact Finset.mem_insert_of_mem (mem_distSet.mpr ⟨z, hz, q, hq, hzq, rfl⟩)
    have hinj : Set.InjOn φ P := by
      intro z _ z' _ h
      simp only [hφ, Prod.mk.injEq, decide_eq_decide] at h
      obtain ⟨h1, h2, h3⟩ := h
      rw [dist_eq_norm, dist_eq_norm] at h1 h2
      set u : ℂ := (z - p) / (q - p) with hu
      set u' : ℂ := (z' - p) / (q - p) with hu'
      have hn1 : ‖u‖ = ‖u'‖ := by rw [hu, hu', norm_div, norm_div, h1]
      have hn2 : ‖u - 1‖ = ‖u' - 1‖ := by
        have e : u - 1 = (z - q) / (q - p) := by rw [hu]; field_simp; ring
        have e' : u' - 1 = (z' - q) / (q - p) := by rw [hu']; field_simp; ring
        rw [e, e', norm_div, norm_div, h2]
      have a1 : u.re ^ 2 + u.im ^ 2 = u'.re ^ 2 + u'.im ^ 2 := by
        have := congrArg (· ^ 2) hn1
        simp only [Complex.sq_norm, Complex.normSq_apply] at this
        nlinarith
      have a2 : (u.re - 1) ^ 2 + u.im ^ 2 = (u'.re - 1) ^ 2 + u'.im ^ 2 := by
        have := congrArg (· ^ 2) hn2
        simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, one_re, sub_im, one_im,
          sub_zero] at this
        nlinarith
      have hre : u.re = u'.re := by nlinarith
      have him2 : u.im ^ 2 = u'.im ^ 2 := by rw [hre] at a1; linarith
      have him : u.im = u'.im := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp him2 with h | h
        · exact h
        · by_cases h0 : 0 ≤ u.im
          · have := h3.mp h0; linarith
          · have : ¬ 0 ≤ u'.im := fun h' => h0 (h3.mpr h')
            push Not at h0 this
            linarith
      have huu : u = u' := Complex.ext hre him
      have := congrArg (· * (q - p)) huu
      simp only [hu, hu', div_mul_cancel₀ _ hqp] at this
      exact sub_left_injective this
    calc P.card ≤ (E ×ˢ E ×ˢ (Finset.univ : Finset Bool)).card :=
          Finset.card_le_card_of_injOn φ hmaps hinj
      _ = E.card * (E.card * 2) := by simp [Finset.card_product]
      _ ≤ (D P + 1) * ((D P + 1) * 2) :=
          Nat.mul_le_mul hEc (Nat.mul_le_mul_right 2 hEc)
      _ = 2 * (D P + 1) ^ 2 := by ring
  · push Not at h
    have : P.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => h a ha b hb
    have h1 : 1 ≤ (D P + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega

/-- A set that contains `0`, `1` and `i` is not similar to a subset of the triangular lattice
(paper: `K(P) = ℚ(i)` and Proposition `qr:prop:quadratic`). -/
theorem not_similar_of_mem {P : Finset ℂ} (h0 : (0 : ℂ) ∈ P) (h1 : (1 : ℂ) ∈ P) (hI : I ∈ P) :
    ¬ SimilarToSubsetOfTriLattice P := by
  rintro ⟨a, b, ha, hP⟩
  have hb := hP 0 h0
  have ha1 := hP 1 h1
  have haI := hP I hI
  rw [mul_zero, zero_add] at hb
  have h1' : a ∈ triLattice := by
    have := sub_mem_triLattice _ ha1 _ hb
    simpa using this
  have h2' : a * I ∈ triLattice := by
    have := sub_mem_triLattice _ haI _ hb
    simpa using this
  obtain ⟨p, q, hpq⟩ := h1'
  obtain ⟨p', q', hpq'⟩ := h2'
  have hirr : Irrational (Real.sqrt 3) := by
    have := Nat.Prime.irrational_sqrt (show Nat.Prime 3 by norm_num)
    simpa using this
  have e1 : a.re = p - q / 2 := by rw [hpq]; simp [ω]; ring
  have e2 : a.im = q * Real.sqrt 3 / 2 := by rw [hpq]; simp [ω]; ring
  have e3 : -a.im = p' - q' / 2 := by
    have := congrArg Complex.re hpq'
    simp [ω] at this
    rw [this]; ring
  have e4 : a.re = q' * Real.sqrt 3 / 2 := by
    have := congrArg Complex.im hpq'
    simp [ω] at this
    rw [this]; ring
  -- `√3 q = q' - 2p'` and `√3 q' = 2p - q`
  have f1 : Real.sqrt 3 * q = ((q' - 2 * p' : ℤ) : ℝ) := by push_cast; linarith
  have f2 : Real.sqrt 3 * q' = ((2 * p - q : ℤ) : ℝ) := by push_cast; linarith
  have key : ∀ m n : ℤ, Real.sqrt 3 * m = (n : ℝ) → m = 0 := by
    intro m n hmn
    by_contra hm
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    apply hirr.ne_rat ((n : ℚ) / m)
    push_cast
    field_simp
    exact hmn
  have hq : q = 0 := key _ _ f1
  have hq' : q' = 0 := key _ _ f2
  apply ha
  apply Complex.ext
  · rw [e4, hq']; simp
  · rw [e2, hq]; simp

/-- `t ↦ t / √(log 2t)` is increasing on `[1, ∞)` (copy of a private lemma of
`ErdosFishburn.lean`; paper, proof of `qr:prop:applies`(b)). -/
theorem div_sqrt_log_mono {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    s / Real.sqrt (Real.log (2 * s)) ≤ t / Real.sqrt (Real.log (2 * t)) := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hL : 1 / 2 ≤ Real.log (2 * s) := by
    have h2 : Real.log 2 ≤ Real.log (2 * s) := Real.log_le_log (by norm_num) (by linarith)
    have := Real.log_two_gt_d9
    linarith
  have hLt : Real.log (2 * t) = Real.log (2 * s) + Real.log (t / s) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hu : Real.log (t / s) ≤ t / s - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hu' : s ^ 2 * Real.log (t / s) ≤ s * t - s ^ 2 := by
    have := mul_le_mul_of_nonneg_left hu (sq_nonneg s)
    have e : s ^ 2 * (t / s - 1) = s * t - s ^ 2 := by field_simp
    linarith
  have hu0 : 0 ≤ Real.log (t / s) := Real.log_nonneg (by rw [le_div_iff₀ hs0]; linarith)
  have hLt0 : 0 < Real.log (2 * t) := by linarith
  have key : s ^ 2 * Real.log (2 * t) ≤ t ^ 2 * Real.log (2 * s) := by
    rw [hLt]
    have h1 : 0 ≤ (t + s) * Real.log (2 * s) - s := by nlinarith
    have h2 := mul_nonneg (sub_nonneg.mpr hst) h1
    nlinarith
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr hLt0)]
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero), mul_pow, mul_pow,
    Real.sq_sqrt hLt0.le, Real.sq_sqrt (by linarith)]
  exact key

/-- The asymptotic facts used for the extremal functions (copy of a private lemma of
`ErdosFishburn.lean`). -/
theorem eventually_bounds (A B N : ℝ) (hA : 0 < A) (hB : 1 < B) :
    ∀ᶠ k : ℕ in atTop, 1 ≤ Real.log k ∧ N ≤ A * k * Real.sqrt (Real.log k) ∧
      1 ≤ A * k * Real.sqrt (Real.log k) ∧
      Real.log (2 * (A * k * Real.sqrt (Real.log k))) ≤ B ^ 2 * Real.log k := by
  have hε : 0 < 2 * (B ^ 2 - 1) := by nlinarith
  have h1 : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (1 / (2 * A) ^ 2) * ‖x ^ (2 * (B ^ 2 - 1))‖ :=
    (isLittleO_log_rpow_atTop hε).bound (by positivity)
  have h2 : ∀ᶠ x : ℝ in atTop, Real.exp 1 ≤ x := eventually_ge_atTop _
  have h3 : ∀ᶠ x : ℝ in atTop, max N 1 / A ≤ x := eventually_ge_atTop _
  have h := (h1.and (h2.and h3))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with k ⟨hk1, hk2, hk3⟩
  have hk0 : (0:ℝ) < k := lt_of_lt_of_le (Real.exp_pos 1) hk2
  have hlog : 1 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le hk0]; exact hk2
  have hsq : 1 ≤ Real.sqrt (Real.log k) := by
    rw [Real.one_le_sqrt]; exact hlog
  have hAk : max N 1 ≤ A * k := by
    rw [div_le_iff₀ hA] at hk3; linarith
  have hx : max N 1 ≤ A * k * Real.sqrt (Real.log k) := by
    have : A * k * 1 ≤ A * k * Real.sqrt (Real.log k) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  refine ⟨hlog, le_trans (le_max_left _ _) hx, le_trans (le_max_right _ _) hx, ?_⟩
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.rpow_nonneg hk0.le _)] at hk1
  have hx0 : 0 < 2 * (A * k * Real.sqrt (Real.log k)) := by positivity
  have h4 : (2 * (A * k * Real.sqrt (Real.log k))) ^ 2 ≤ (k:ℝ) ^ (2 * B ^ 2) := by
    have e1 : (2 * (A * k * Real.sqrt (Real.log k))) ^ 2 = (2 * A) ^ 2 * Real.log k * (k:ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
    have e2 : (k:ℝ) ^ (2 * B ^ 2) = (k:ℝ) ^ (2 * (B ^ 2 - 1)) * (k:ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (k:ℝ) 2, ← Real.rpow_add hk0]; congr 1; push_cast; ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hA2 : (0:ℝ) < (2 * A) ^ 2 := by positivity
    calc (2 * A) ^ 2 * Real.log k
        ≤ (2 * A) ^ 2 * (1 / (2 * A) ^ 2 * (k:ℝ) ^ (2 * (B ^ 2 - 1))) :=
          mul_le_mul_of_nonneg_left hk1 hA2.le
      _ = (k:ℝ) ^ (2 * (B ^ 2 - 1)) := by field_simp
  have h5 := Real.log_le_log (by positivity) h4
  rw [Real.log_pow, Real.log_rpow hk0] at h5
  push_cast at h5
  linarith

/-- If more than `2 D(P)` points of `P` are mapped into a conjugation-stable field `K` by a
similarity, then all of `P` is (circumcentre lemma `qr:lem:circum`; generalizes the first half
of `similar_of_large_subset_in_Qω`). -/
theorem all_in_field (K : IntermediateField ℚ ℂ) (hK : ∀ z ∈ K, (starRingEnd ℂ) z ∈ K)
    (P S : Finset ℂ) (a b : ℂ) (ha : a ≠ 0) (hSP : S ⊆ P)
    (hS : ∀ z ∈ S, a * z + b ∈ K) (hcard : 2 * D P < S.card) :
    ∀ x ∈ P, a * x + b ∈ K := by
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
  have key : a * (x - s₁) ∈ K := by
    refine circumcentre_mem K hK _ (a * (s₂ - s₁)) (a * (s₃ - s₁)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have := K.sub_mem (hS s₂ h₂.1) (hS s₁ h₁.1)
      convert this using 1; ring
    · have := K.sub_mem (hS s₃ h₃.1) (hS s₁ h₁.1)
      convert this using 1; ring
    · exact mul_ne_zero ha (sub_ne_zero.mpr (Ne.symm h12))
    · exact mul_ne_zero ha (sub_ne_zero.mpr (Ne.symm h13))
    · intro h
      exact h23 (sub_left_injective (mul_left_cancel₀ ha h))
    · have e : a * (x - s₁) - a * (s₂ - s₁) = a * (x - s₂) := by ring
      rw [e, norm_mul, norm_mul, ← dist_eq_norm, ← dist_eq_norm, h₁.2, h₂.2]
    · have e : a * (x - s₁) - a * (s₃ - s₁) = a * (x - s₃) := by ring
      rw [e, norm_mul, norm_mul, ← dist_eq_norm, ← dist_eq_norm, h₁.2, h₃.2]
  have := K.add_mem key (hS s₁ h₁.1)
  convert this using 1; ring

/-! ### Theorem `qr:thm:spectrum` -/

/-- **Theorem `qr:thm:spectrum`** (deduction), without the identification of the field with
`K(P)`: on Goel's hypothesis and Theorem A, for every `c > 0` there is a finite set of fields
such that for every `ε ∈ (0, 1/2]` and every large set `P` with `D(P) ≤ c n / √(log 2n)`, the
field `K` of Goel's box has `κ_K ≤ c`, a direct similarity `φ` maps `P` into `K`, and all but
`ε n` points of `P` into the box of integers of `K` with radius `M n^{1/d}`. -/
theorem spectrum_of_inputs (hG : GoelHypothesis) (κ : CField → ℝ) (hA : DenseSubsetBound κ)
    {c : ℝ} (hc0 : 0 < c) :
    ∃ 𝒦 : Set CField, 𝒦.Finite ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ (n₀ : ℕ) (M : ℝ),
      ∀ P : Finset ℂ, n₀ ≤ P.card → FewDistances c P →
        ∃ K ∈ 𝒦, κ K ≤ c ∧ ∃ a b : ℂ, a ≠ 0 ∧ (∀ z ∈ P, a * z + b ∈ K.K) ∧
          ∃ S ⊆ P, (1 - ε) * P.card ≤ S.card ∧
            ∀ z ∈ S, a * z + b ∈ intBox K.K (M * (P.card : ℝ) ^ (1 / (K.degree : ℝ))) := by
  classical
  obtain ⟨𝒦, h𝒦fin, hG'⟩ := hG (max 1 c) (le_max_left _ _)
  refine ⟨𝒦, h𝒦fin, ?_⟩
  -- Step 2 of the paper: a margin `η` that serves all fields of the list with `κ_K > c`
  have hmarg : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      ∀ K ∈ 𝒦, c < κ K → c < κ K * ((1 - η) * (1 - η)) := by
    choose! t ht using fun (K : CField) (h : c < κ K) => exists_margin hc0 h
    set F : Finset CField := h𝒦fin.toFinset.filter (fun K => c < κ K) with hFdef
    by_cases hF : F.Nonempty
    · refine ⟨F.inf' hF t, ?_, ?_, ?_⟩
      · rw [Finset.lt_inf'_iff]
        intro K hK
        exact (ht K (Finset.mem_filter.mp hK).2).1
      · obtain ⟨K, hK⟩ := hF
        exact (Finset.inf'_le t hK).trans (ht K (Finset.mem_filter.mp hK).2).2.1
      · intro K hK hκ
        have hKF : K ∈ F := Finset.mem_filter.mpr ⟨h𝒦fin.mem_toFinset.mpr hK, hκ⟩
        have h1 : F.inf' hF t ≤ t K := Finset.inf'_le t hKF
        obtain ⟨h0, h3, h2⟩ := ht K hκ
        have h4 : (1 - t K) * (1 - t K) ≤ (1 - F.inf' hF t) * (1 - F.inf' hF t) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left h4 (by linarith))
    · refine ⟨1 / 2, by norm_num, le_refl _, fun K hK hκ => ?_⟩
      exact absurd ⟨K, Finset.mem_filter.mpr ⟨h𝒦fin.mem_toFinset.mpr hK, hκ⟩⟩ hF
  obtain ⟨η, hη0, hηhalf, hη⟩ := hmarg
  intro ε hε0 hεhalf
  set t : ℝ := min ε η with ht_def
  have ht0 : 0 < t := lt_min hε0 hη0
  have hthalf : t ≤ 1 / 2 := (min_le_left _ _).trans hεhalf
  have ht1 : t < 1 := by linarith
  obtain ⟨n₂, M, hGM⟩ := hG' t ht0 hthalf
  set M' : ℝ := max M 1 with hM'_def
  have hM'0 : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hδ : ∀ K : CField, 0 < (1 - t) / M' ^ K.degree := fun K =>
    div_pos (by linarith) (pow_pos hM'0 _)
  choose n₁ hn₁ using fun K : CField => hA K ((1 - t) / M' ^ K.degree) t (hδ K) ht0
  obtain ⟨N₁, hN₁⟩ := (h𝒦fin.image n₁).bddAbove
  refine ⟨max (max n₂ 4) (max (2 * N₁) ⌈Real.exp ((4 * c) ^ 2 + 1)⌉₊), M, ?_⟩
  intro P hPn hfew
  have hn2 : n₂ ≤ P.card := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hPn
  have hn4 : 4 ≤ P.card := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hPn
  have hnN : 2 * N₁ ≤ P.card := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hPn
  have hnE : ⌈Real.exp ((4 * c) ^ 2 + 1)⌉₊ ≤ P.card :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hPn
  have hn4' : (4 : ℝ) ≤ P.card := by exact_mod_cast hn4
  have hnpos : (0 : ℝ) < P.card := by linarith
  have hnE' : Real.exp ((4 * c) ^ 2 + 1) ≤ P.card := Nat.ceil_le.mp hnE
  have hfewC : FewDistances (max 1 c) P := fewDistances_mono (le_max_right _ _) hfew
  obtain ⟨K, hK, a, b, ha, S, hSP, hScard, hbox⟩ := hGM P hn2 hfewC
  have hSle : (S.card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card hSP
  have hShalf : (P.card : ℝ) / 2 ≤ S.card := by
    have : (1 - t) * (P.card : ℝ) ≤ S.card := hScard
    nlinarith
  have hDS : D S ≤ D P := D_mono hSP
  have hκc : κ K ≤ c := by
    by_contra hne
    push Not at hne
    have hmargin := hη K hK hne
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
    have hkey := kappa_le (hc0.le.trans hne.le) hthalf ht1 hn4' hScard hSle (hlow.trans hup)
    have htη : t ≤ η := min_le_right _ _
    have h1t : (1 - η) * (1 - η) ≤ (1 - t) * (1 - t) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1t (hc0.le.trans hne.le)]
  have hbig : 2 * D P < S.card := by
    have : (2 * (D P : ℝ)) < S.card := two_D_lt hc0 hnpos hnE' hfew hShalf
    exact_mod_cast this
  have hall := all_in_field K.K K.conj_mem P S a b ha hSP (fun z hz => (hbox z hz).1) hbig
  refine ⟨K, hK, hκc, a, b, ha, hall, S, hSP, ?_, hbox⟩
  have : (1 - ε) * (P.card : ℝ) ≤ (1 - t) * P.card :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_left ε η]) hnpos.le
  linarith

/-- Every field has `κ_K ≥ c_△` (last sentence of Theorem `qr:thm:gap`, from `Gap`). -/
theorem cTri_le_kappa {κ : CField → ℝ} (hB : Gap κ) (K : CField) : cTri ≤ κ K := by
  obtain ⟨h1, h2, h3⟩ := hB
  by_cases hω : K.K = Qω
  · rw [h1 K hω]
  by_cases hi : K.K = Qi
  · rw [h2 K hi]; exact cTri_lt_cSq.le
  have := h3 K hω hi
  have := cTri_lt_cSq
  have := cSq_lt
  linarith

/-- A field with `κ_K < c_□` is `ℚ(ω)` (Theorem `qr:thm:gap`, from `Gap`). -/
theorem eq_Qω_of_kappa_lt {κ : CField → ℝ} (hB : Gap κ) (K : CField) (h : κ K < cSq) :
    K.K = Qω := by
  obtain ⟨h1, h2, h3⟩ := hB
  by_contra hω
  by_cases hi : K.K = Qi
  · rw [h2 K hi] at h; exact lt_irrefl _ h
  have := h3 K hω hi
  have := cSq_lt
  linarith

/-- **Corollary `qr:cor:sharpconstant`(b), lower bound, first form**: on Goel's hypothesis,
Theorem A and the gap, for `c < c_△` there is no large set with `D(P) ≤ c n / √(log 2n)`. -/
theorem no_sets_below_cTri (hG : GoelHypothesis) (κ : CField → ℝ) (hA : DenseSubsetBound κ)
    (hB : Gap κ) {c : ℝ} (hc : c < cTri) :
    ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ P.card → ¬ FewDistances c P := by
  have hT := cTri_pos
  set c' : ℝ := max c (cTri / 2) with hc'
  have hc'0 : 0 < c' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hc'1 : c' < cTri := max_lt hc (by linarith)
  obtain ⟨𝒦, -, h⟩ := spectrum_of_inputs hG κ hA hc'0
  obtain ⟨n₀, M, hn₀⟩ := h (1 / 2) (by norm_num) le_rfl
  refine ⟨n₀, fun P hP hfew => ?_⟩
  obtain ⟨K, -, hκ, -⟩ := hn₀ P hP (fewDistances_mono (le_max_left _ _) hfew)
  have := cTri_le_kappa hB K
  linarith

/-- **Corollary `qr:cor:sharpconstant`(a)**: for `c < 1.066`, a large set with
`D(P) ≤ c n / √(log 2n)` is mapped into `ℚ(ω)` or into `ℚ(i)` by a direct similarity. -/
theorem two_fields_of_inputs (hG : GoelHypothesis) (κ : CField → ℝ) (hA : DenseSubsetBound κ)
    (hB : Gap κ) {c : ℝ} (hc : c < 1.066) :
    ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ P.card → FewDistances c P →
      ∃ a b : ℂ, a ≠ 0 ∧ ((∀ z ∈ P, a * z + b ∈ Qω) ∨ (∀ z ∈ P, a * z + b ∈ Qi)) := by
  set c' : ℝ := max c (1 / 2) with hc'
  have hc'0 : 0 < c' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hc'1 : c' < 1.066 := max_lt hc (by norm_num)
  obtain ⟨𝒦, -, h⟩ := spectrum_of_inputs hG κ hA hc'0
  obtain ⟨n₀, M, hn₀⟩ := h (1 / 2) (by norm_num) le_rfl
  refine ⟨n₀, fun P hP hfew => ?_⟩
  obtain ⟨K, -, hκ, a, b, ha, hall, -⟩ := hn₀ P hP (fewDistances_mono (le_max_left _ _) hfew)
  refine ⟨a, b, ha, ?_⟩
  by_cases hω : K.K = Qω
  · exact Or.inl (hω ▸ hall)
  by_cases hi : K.K = Qi
  · exact Or.inr (hi ▸ hall)
  have := hB.2.2 K hω hi
  linarith

/-- **Theorem `qr:thm:goelmain`, the "moreover" statement**: for `c < c_□` and
`ε ∈ (0, 1/2]` there are `C` and `n₀` such that for every set `P` with `n ≥ n₀` points and
`D(P) ≤ c n / √(log 2n)` a direct similarity `φ` maps `P` into `ℚ(ω)` and all but at most `ε n`
points of `P` into a disc of `ℤ[ω]` that contains at most `C n` lattice points. -/
theorem theoremD_disc_of_inputs (hG : GoelHypothesis) (κ : CField → ℝ)
    (hA : DenseSubsetBound κ) (hB : Gap κ) {c : ℝ} (hc : c < cSq) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 2) :
    ∃ (n₀ : ℕ) (C : ℝ), ∀ P : Finset ℂ, n₀ ≤ P.card → FewDistances c P →
      ∃ a b : ℂ, a ≠ 0 ∧ (∀ z ∈ P, a * z + b ∈ Qω) ∧ ∃ S ⊆ P, (1 - ε) * P.card ≤ S.card ∧
        ∃ R : ℝ, (∀ z ∈ S, a * z + b ∈ latticeDisc triLattice R) ∧
          ((latticeDisc triLattice R).ncard : ℝ) ≤ C * P.card := by
  have hSq : 0 < cSq := cTri_pos.trans cTri_lt_cSq
  set c' : ℝ := max c (cSq / 2) with hc'
  have hc'0 : 0 < c' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hc'1 : c' < cSq := max_lt hc (by linarith)
  obtain ⟨𝒦, -, h⟩ := spectrum_of_inputs hG κ hA hc'0
  obtain ⟨n₀, M, hn₀⟩ := h ε hε0 hε
  set M' : ℝ := max M 1 with hM'
  have hM'1 : 1 ≤ M' := le_max_right _ _
  refine ⟨max n₀ 1, (4 * M' + 1) ^ 2, fun P hP hfew => ?_⟩
  obtain ⟨K, -, hκ, a, b, ha, hall, S, hSP, hS, hbox⟩ :=
    hn₀ P ((le_max_left _ _).trans hP) (fewDistances_mono (le_max_left _ _) hfew)
  have hKω : K.K = Qω := eq_Qω_of_kappa_lt hB K (by linarith)
  have hn1 : (1 : ℝ) ≤ P.card := by exact_mod_cast (le_max_right _ _).trans hP
  have hd : (2 : ℝ) ≤ K.degree := by exact_mod_cast two_le_degree K
  have hrp : (P.card : ℝ) ^ (1 / (K.degree : ℝ)) ≤ Real.sqrt P.card := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hrp0 : 0 < (P.card : ℝ) ^ (1 / (K.degree : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  set R : ℝ := M' * (P.card : ℝ) ^ (1 / (K.degree : ℝ)) with hR
  have hR0 : 0 ≤ R := by positivity
  have hsq1 : 1 ≤ Real.sqrt P.card := by rw [Real.one_le_sqrt]; exact hn1
  have hsq2 : Real.sqrt P.card ^ 2 = P.card := Real.sq_sqrt (by linarith)
  have hRle : R ≤ M' * Real.sqrt P.card := mul_le_mul_of_nonneg_left hrp (by linarith)
  refine ⟨a, b, ha, hKω ▸ hall, S, hSP, hS, R, fun z hz => ?_, ?_⟩
  · have h1 := intBox_mono (mul_le_mul_of_nonneg_right (le_max_left M 1) hrp0.le) (hbox z hz)
    rw [hKω, intBox_Qω_eq] at h1
    exact h1
  · refine (ncard_latticeDisc_le boxCoords_tri hR0).trans ?_
    have h2 : 4 * R + 1 ≤ (4 * M' + 1) * Real.sqrt P.card := by nlinarith
    calc (4 * R + 1) ^ 2 ≤ ((4 * M' + 1) * Real.sqrt P.card) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
      _ = (4 * M' + 1) ^ 2 * P.card := by rw [mul_pow, hsq2]

/-! ### Lattice discs: the upper bounds -/

/-- From a bound for the distances of a subset of a lattice disc of radius `ρ` to a bound of
the form `D(P) ≤ c n / √(log 2n)`. -/
theorem fewDistances_of_disc {P : Finset ℂ} {ρ a K c δ : ℝ} (ha : 0 < a) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hc0 : 0 ≤ c) (hρ : 1 ≤ ρ) (hlog : 6 / δ ≤ Real.log (4 * ρ ^ 2))
    (hlow : a * (1 - δ) ^ 2 * ρ ^ 2 ≤ P.card) (hup : (P.card : ℝ) ≤ 25 * ρ ^ 2)
    (hD : (D P : ℝ) * Real.sqrt (Real.log (4 * ρ ^ 2)) ≤ K * ρ ^ 2)
    (hc : K * (1 + δ) ≤ c * (a * (1 - δ) ^ 2)) : FewDistances c P := by
  have h1δ : 0 < 1 - δ := by linarith
  have hn0 : (0 : ℝ) < P.card := lt_of_lt_of_le (by positivity) hlow
  have hn1 : (1 : ℝ) ≤ P.card := by
    have : 0 < P.card := by exact_mod_cast hn0
    exact_mod_cast this
  have hℓ : 0 < Real.log (4 * ρ ^ 2) := lt_of_lt_of_le (by positivity) hlog
  have hδℓ : 6 ≤ δ * Real.log (4 * ρ ^ 2) := by
    rw [div_le_iff₀ hδ0] at hlog; linarith
  have h2n : Real.log (2 * P.card) ≤ (1 + δ) ^ 2 * Real.log (4 * ρ ^ 2) := by
    have h1 : Real.log (2 * P.card) ≤ Real.log (50 * ρ ^ 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (50 * ρ ^ 2) = Real.log (25 / 2) + Real.log (4 * ρ ^ 2) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    have h3 : Real.log (25 / 2) ≤ 12 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 25 / 2 by norm_num)
      linarith
    nlinarith [sq_nonneg δ]
  have hlog2n : 0 < Real.log (2 * P.card) := Real.log_pos (by linarith)
  have hsq : Real.sqrt (Real.log (2 * P.card)) ≤ (1 + δ) * Real.sqrt (Real.log (4 * ρ ^ 2)) := by
    calc Real.sqrt (Real.log (2 * P.card))
        ≤ Real.sqrt ((1 + δ) ^ 2 * Real.log (4 * ρ ^ 2)) := Real.sqrt_le_sqrt h2n
      _ = (1 + δ) * Real.sqrt (Real.log (4 * ρ ^ 2)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  unfold FewDistances
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hlog2n)]
  calc (D P : ℝ) * Real.sqrt (Real.log (2 * P.card))
      ≤ D P * ((1 + δ) * Real.sqrt (Real.log (4 * ρ ^ 2))) :=
        mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
    _ = (1 + δ) * (D P * Real.sqrt (Real.log (4 * ρ ^ 2))) := by ring
    _ ≤ (1 + δ) * (K * ρ ^ 2) := mul_le_mul_of_nonneg_left hD (by linarith)
    _ = K * (1 + δ) * ρ ^ 2 := by ring
    _ ≤ c * (a * (1 - δ) ^ 2) * ρ ^ 2 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = c * (a * (1 - δ) ^ 2 * ρ ^ 2) := by ring
    _ ≤ c * P.card := mul_le_mul_of_nonneg_left hlow hc0

/-- Subsets of positive density of large discs of a lattice whose norms satisfy
`𝒩(X) ∼ C X / √(log X)` have `D ≤ c n / √(log 2n)`, if the density `a` (points per `ρ²`)
satisfies `4 C < c a`. -/
theorem disc_few {L : Set ℂ} (hLbox : BoxCoords L) (hLint : IntegralNorms L)
    (hLsub : ∀ x ∈ L, ∀ y ∈ L, x - y ∈ L) {C : ℝ}
    (hC : Tendsto (fun X : ℝ => (normCount L X : ℝ) * Real.sqrt (Real.log X) / X) atTop (nhds C))
    (hC0 : 0 ≤ C) {a c : ℝ} (ha : 0 < a) (hcC : 4 * C < c * a) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ ρ₀ : ℝ, 1 ≤ ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ P : Finset ℂ,
      (P : Set ℂ) ⊆ latticeDisc L ρ → a * (1 - δ) ^ 2 * ρ ^ 2 ≤ P.card → FewDistances c P := by
  have hca : 0 < c * a := by linarith
  have hc0 : 0 < c := by
    by_contra h
    have : c * a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) ha.le
    linarith
  set ε : ℝ := (c * a - 4 * C) / 8 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  set K : ℝ := 4 * (C + ε) with hKdef
  have hK0 : 0 < K := by rw [hKdef]; linarith
  have hKca : K < c * a := by rw [hKdef, hεdef]; linarith
  set δ : ℝ := min (1 / 2) ((c * a - K) / (K + 2 * (c * a))) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδK : δ * (K + 2 * (c * a)) ≤ c * a - K := by
    have := min_le_right (1 / 2 : ℝ) ((c * a - K) / (K + 2 * (c * a)))
    rwa [le_div_iff₀ (by linarith)] at this
  have hc : K * (1 + δ) ≤ c * (a * (1 - δ) ^ 2) := by
    nlinarith [mul_nonneg hca.le (sq_nonneg δ)]
  obtain ⟨X₀, hX₀1, hX₀⟩ := normCount_le_of_tendsto hC hε
  refine ⟨δ, hδ0, hδ1, max (max 1 X₀) (Real.exp (6 / δ)),
    le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro ρ hρ P hP hlow
  have hρ1 : 1 ≤ ρ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hρ
  have hρX : X₀ ≤ ρ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hρ
  have hρe : Real.exp (6 / δ) ≤ ρ := le_trans (le_max_right _ _) hρ
  have h4 : ρ ≤ 4 * ρ ^ 2 := by nlinarith
  refine fewDistances_of_disc (K := K) ha hδ0 hδ1 hc0.le hρ1 ?_ hlow ?_ ?_ hc
  · calc 6 / δ = Real.log (Real.exp (6 / δ)) := (Real.log_exp _).symm
      _ ≤ Real.log (4 * ρ ^ 2) := Real.log_le_log (Real.exp_pos _) (hρe.trans h4)
  · have := card_le_of_subset_latticeDisc hLbox (by linarith) hP
    nlinarith
  · have h1 := D_le_normCount hLint hLsub hP
    have h2 := hX₀ (4 * ρ ^ 2) (hρX.trans h4)
    calc (D P : ℝ) * Real.sqrt (Real.log (4 * ρ ^ 2))
        ≤ normCount L (4 * ρ ^ 2) * Real.sqrt (Real.log (4 * ρ ^ 2)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Real.sqrt_nonneg _)
      _ ≤ (C + ε) * (4 * ρ ^ 2) := h2
      _ = K * ρ ^ 2 := by rw [hKdef]; ring

/-- The disc `{z ∈ ℤ[i] : |z| ≤ ρ}` (the sets `P_ρ` of Theorem `qr:thm:goelmain`). -/
noncomputable def gaussDisc (ρ : ℝ) : Finset ℂ := (latticeDisc_gauss_finite ρ).toFinset

/-- The disc `{z ∈ ℤ[ω] : |z| ≤ ρ}`. -/
noncomputable def triDisc (ρ : ℝ) : Finset ℂ := (latticeDisc_tri_finite ρ).toFinset

theorem coe_gaussDisc (ρ : ℝ) : (gaussDisc ρ : Set ℂ) = latticeDisc gaussLattice ρ :=
  Set.Finite.coe_toFinset _

theorem coe_triDisc (ρ : ℝ) : (triDisc ρ : Set ℂ) = latticeDisc triLattice ρ :=
  Set.Finite.coe_toFinset _

theorem mem_gaussDisc {ρ : ℝ} {z : ℂ} : z ∈ gaussDisc ρ ↔ z ∈ gaussLattice ∧ ‖z‖ ≤ ρ := by
  simp [gaussDisc, latticeDisc]

theorem card_gaussDisc_ge {ρ : ℝ} (hρ : 2 ≤ ρ) :
    Real.pi * (ρ - 2) ^ 2 ≤ (gaussDisc ρ).card := by
  have := card_ge_of_disc_subset (τ := I) (by simp) (by simp) hρ (gaussDisc ρ)
    (by rw [coe_gaussDisc]; exact subset_rfl)
  simpa using this

theorem card_triDisc_ge {ρ : ℝ} (hρ : 2 ≤ ρ) :
    2 * Real.pi / Real.sqrt 3 * (ρ - 2) ^ 2 ≤ (triDisc ρ).card := by
  have := card_ge_of_disc_subset ω_im_pos ω_im_le hρ (triDisc ρ)
    (by rw [coe_triDisc]; exact subset_rfl)
  rw [ω_im] at this
  have hs := sqrt3_bounds
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  linarith

/-- **Theorem `qr:thm:goelmain`, sharpness** (from Landau's theorem): for every `c > c_□` and
all large `ρ` the set `P_ρ = {z ∈ ℤ[i] : |z| ≤ ρ}` satisfies `D(P_ρ) ≤ c n / √(log 2n)`, and it
is not similar to a subset of `ℤ[ω]` (it contains `0`, `1`, `i`); it has at least `π (ρ - 2)²`
points. -/
theorem theoremD_sharp (hL : Classical.LandauTheorem) {c : ℝ} (hc : cSq < c) :
    ∃ ρ₀ : ℝ, ∀ ρ : ℝ, ρ₀ ≤ ρ → FewDistances c (gaussDisc ρ) ∧
      ¬ SimilarToSubsetOfTriLattice (gaussDisc ρ) ∧
      Real.pi * (ρ - 2) ^ 2 ≤ (gaussDisc ρ).card := by
  have hSq : 0 < cSq := cTri_pos.trans cTri_lt_cSq
  have hpi := Real.pi_pos
  obtain ⟨δ, hδ0, hδ1, ρ₀, hρ₀, h⟩ := disc_few boxCoords_gauss integralNorms_gauss
    sub_mem_gaussLattice hL (by positivity) (a := Real.pi) (c := c) hpi (by nlinarith)
  refine ⟨max ρ₀ (2 / δ), fun ρ hρ => ?_⟩
  have hρ1 : ρ₀ ≤ ρ := (le_max_left _ _).trans hρ
  have hρ2 : 2 ≤ δ * ρ := by
    have := (le_max_right _ _).trans hρ
    rwa [div_le_iff₀ hδ0, mul_comm] at this
  have hρ3 : 2 ≤ ρ := by nlinarith
  have hcard := card_gaussDisc_ge hρ3
  refine ⟨h ρ hρ1 _ (by rw [coe_gaussDisc]) ?_, not_similar_of_mem ?_ ?_ ?_, hcard⟩
  · have h1 : (1 - δ) * ρ ≤ ρ - 2 := by linarith
    have h2 := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) h1 2
    nlinarith
  · exact mem_gaussDisc.mpr ⟨⟨0, 0, by simp⟩, by simp; linarith⟩
  · exact mem_gaussDisc.mpr ⟨⟨1, 0, by simp⟩, by simp; linarith⟩
  · exact mem_gaussDisc.mpr ⟨⟨0, 1, by simp⟩, by simp; linarith⟩

/-- **Theorem D, sharpness of the constant** (from Landau's theorem): the conclusion of
Theorem D fails for every constant larger than `c_□`. -/
theorem not_rigidityBelow_of_gt (hL : Classical.LandauTheorem) {c' : ℝ} (hc' : cSq < c') :
    ¬ RigidityBelow c' := by
  intro h
  obtain ⟨n₀, hn₀⟩ := h ((cSq + c') / 2) (by linarith)
  obtain ⟨ρ₀, hρ₀⟩ := theoremD_sharp hL (c := (cSq + c') / 2) (by linarith)
  obtain ⟨h1, h2, h3⟩ := hρ₀ (max ρ₀ (2 + n₀)) (le_max_left _ _)
  apply h2 (hn₀ _ ?_ h1)
  have h4 : (n₀ : ℝ) ≤ max ρ₀ (2 + n₀) - 2 := by
    have := le_max_right ρ₀ (2 + (n₀ : ℝ)); linarith
  have h5 : (n₀ : ℝ) ≤ (n₀ : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n₀
  have h6 := pow_le_pow_left₀ (Nat.cast_nonneg n₀) h4 2
  have h7 := Real.pi_gt_three
  have : (n₀ : ℝ) ≤ (gaussDisc (max ρ₀ (2 + n₀))).card := by nlinarith
  exact_mod_cast this

/-- **Corollary `qr:cor:sharpconstant`(b), lower bound**: for every `ε > 0` and all large `n`,
every planar set with `n` points has `D(P) ≥ (c_△ - ε) n / √(log n)`. -/
theorem minD_lower_of_inputs (hG : GoelHypothesis) (κ : CField → ℝ) (hA : DenseSubsetBound κ)
    (hB : Gap κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ P.card →
      (cTri - ε) * P.card / Real.sqrt (Real.log P.card) ≤ D P := by
  by_cases hneg : cTri - ε ≤ 0
  · refine ⟨0, fun P _ => le_trans ?_ (Nat.cast_nonneg _)⟩
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hneg (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  push Not at hneg
  set c₁ : ℝ := cTri - ε with hc₁
  set c : ℝ := cTri - ε / 2 with hcdef
  have hcc : c₁ < c := by rw [hc₁, hcdef]; linarith
  obtain ⟨n₀, hn₀⟩ := no_sets_below_cTri hG κ hA hB (show c < cTri by rw [hcdef]; linarith)
  have hgap : 0 < c ^ 2 - c₁ ^ 2 := by nlinarith
  refine ⟨max (max n₀ 2) ⌈Real.exp (c₁ ^ 2 / (c ^ 2 - c₁ ^ 2))⌉₊, fun P hP => ?_⟩
  have hP1 : n₀ ≤ P.card := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP
  have hP2 : (2 : ℝ) ≤ P.card := by
    exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP
  have hP3 : Real.exp (c₁ ^ 2 / (c ^ 2 - c₁ ^ 2)) ≤ P.card :=
    Nat.ceil_le.mp ((le_max_right _ _).trans hP)
  have hn0 : (0 : ℝ) < P.card := by linarith
  have hlogn : c₁ ^ 2 / (c ^ 2 - c₁ ^ 2) ≤ Real.log P.card :=
    (Real.le_log_iff_exp_le hn0).mpr hP3
  have hlogpos : 0 < Real.log P.card := Real.log_pos (by linarith)
  have hlog2 : Real.log (2 * P.card) = Real.log 2 + Real.log P.card :=
    Real.log_mul (by norm_num) (by linarith)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlog2pos : 0 < Real.log (2 * P.card) := Real.log_pos (by linarith)
  have hkey : c₁ ^ 2 * Real.log (2 * P.card) ≤ c ^ 2 * Real.log P.card := by
    rw [div_le_iff₀ hgap] at hlogn
    rw [hlog2]; nlinarith
  have hc0 : 0 < c := by linarith
  have hsq : c₁ * Real.sqrt (Real.log (2 * P.card)) ≤ c * Real.sqrt (Real.log P.card) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hlog2pos.le, Real.sq_sqrt hlogpos.le]
    exact hkey
  have hnot := hn₀ P hP1
  unfold FewDistances at hnot
  push Not at hnot
  refine le_trans ?_ hnot.le
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hlogpos) (Real.sqrt_pos.mpr hlog2pos)]
  nlinarith [mul_le_mul_of_nonneg_right hsq hn0.le]

/-- **Corollary `qr:cor:sharpconstant`(b), upper bound** (from Bernays's theorem; unconditional
in the paper): for every `ε > 0` and all large `n` there is a subset of `ℤ[ω]` with exactly `n`
points and `D ≤ (c_△ + ε) n / √(log 2n) ≤ (c_△ + ε) n / √(log n)`. -/
theorem minD_upper_of_bernays (hB : BernaysTheorem) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ P : Finset ℂ, (P : Set ℂ) ⊆ triLattice ∧ P.card = n ∧
      FewDistances (cTri + ε) P ∧
      (D P : ℝ) ≤ (cTri + ε) * n / Real.sqrt (Real.log n) := by
  have hT := cTri_pos
  have hpi := Real.pi_pos
  have hs := sqrt3_bounds
  have hs0 : 0 < Real.sqrt 3 := by linarith
  set a : ℝ := 2 * Real.pi / Real.sqrt 3 with hadef
  have ha : 0 < a := by positivity
  have h4C : 4 * (Real.pi / (2 * Real.sqrt 3) * cTri) = cTri * a := by
    rw [hadef]; field_simp; ring
  obtain ⟨δ, hδ0, hδ1, ρ₀, hρ₀, h⟩ := disc_few boxCoords_tri integralNorms_tri
    sub_mem_triLattice hB (by positivity) (a := a) (c := cTri + ε) ha (by rw [h4C]; nlinarith)
  set R₁ : ℝ := max ρ₀ (2 / δ) with hR₁
  have hR₁0 : 0 < R₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨⌈a * R₁ ^ 2⌉₊ + 2, fun n hn => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Nat.le_add_left 2 _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnR : a * R₁ ^ 2 ≤ n := by
    have h1 : a * R₁ ^ 2 ≤ (⌈a * R₁ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈a * R₁ ^ 2⌉₊ + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2; linarith
  set u : ℝ := Real.sqrt (n / a) with hu
  have hu2 : u ^ 2 = n / a := Real.sq_sqrt (by positivity)
  have hau : a * u ^ 2 = n := by rw [hu2]; field_simp
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hRu : R₁ ≤ u := by
    rw [hu]; apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ ha]; linarith
  set ρ : ℝ := 2 + u with hρdef
  have hρR : R₁ ≤ ρ := by linarith
  have hρ1 : ρ₀ ≤ ρ := (le_max_left _ _).trans hρR
  have hρ2 : 2 ≤ δ * ρ := by
    have := (le_max_right _ _).trans hρR
    rwa [div_le_iff₀ hδ0, mul_comm] at this
  have hcard : (n : ℝ) ≤ (triDisc ρ).card := by
    have := card_triDisc_ge (ρ := ρ) (by linarith)
    have e : ρ - 2 = u := by rw [hρdef]; ring
    rw [e, hau] at this
    exact this
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq (show n ≤ (triDisc ρ).card by
    exact_mod_cast hcard)
  have hPdisc : (P : Set ℂ) ⊆ latticeDisc triLattice ρ := by
    rw [← coe_triDisc]; exact_mod_cast hPsub
  have hfew : FewDistances (cTri + ε) P := by
    apply h ρ hρ1 P hPdisc
    rw [hPcard]
    have h1 : (1 - δ) * ρ ≤ u := by rw [hρdef] at hρ2 ⊢; linarith
    have h2 := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) h1 2
    calc a * (1 - δ) ^ 2 * ρ ^ 2 = a * ((1 - δ) * ρ) ^ 2 := by ring
      _ ≤ a * u ^ 2 := mul_le_mul_of_nonneg_left h2 ha.le
      _ = n := hau
  refine ⟨P, fun z hz => (hPdisc hz).1, hPcard, hfew, ?_⟩
  unfold FewDistances at hfew
  rw [hPcard] at hfew
  refine hfew.trans ?_
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  exact div_le_div_of_nonneg_left (mul_nonneg (by linarith) hn0.le) (Real.sqrt_pos.mpr hlogn)
    (Real.sqrt_le_sqrt (Real.log_le_log hn0 (by linarith)))

/-- **Corollary `qr:cor:sharpconstant`(c), upper bound**: for every `ε > 0` and all large `k`,
every planar set with at most `k` distinct distances has at most `(1/c_△ + ε) k √(log k)`
points; that is, `g_≤(k) ≤ (1/c_△ + ε) k √(log k)`. Stated for any lower bound of the kind of
`no_sets_below_cTri`. -/
theorem g_le_upper (hLB : ∀ c : ℝ, c < cTri → ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ P.card →
      ¬ FewDistances c P) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P ≤ k →
      (P.card : ℝ) ≤ (1 / cTri + ε) * k * Real.sqrt (Real.log k) := by
  have hT := cTri_pos
  set A : ℝ := 1 / cTri + ε with hA
  have hA0 : 0 < A := by positivity
  set B : ℝ := 1 + ε * cTri / 2 with hB
  have hB1 : 1 < B := by rw [hB]; nlinarith
  have hAc : A * cTri = 1 + ε * cTri := by rw [hA]; field_simp
  set c : ℝ := B / A with hc
  have hcT : c < cTri := by
    rw [hc, div_lt_iff₀ hA0, mul_comm, hAc, hB]; nlinarith
  have hcA : c * A = B := by rw [hc]; field_simp
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨n₀, hn₀⟩ := hLB c hcT
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp (eventually_bounds A B n₀ hA0 hB1)
  refine ⟨max k₂ 1, fun k hk P hDP => ?_⟩
  obtain ⟨hlog, hxn, hx1, hxlog⟩ := hk₂ k ((le_max_left _ _).trans hk)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (le_max_right _ _).trans hk
  by_contra hcon
  push Not at hcon
  set x : ℝ := A * k * Real.sqrt (Real.log k) with hxdef
  have hPn : n₀ ≤ P.card := by exact_mod_cast hxn.trans hcon.le
  have hnot := hn₀ P hPn
  unfold FewDistances at hnot
  push Not at hnot
  have hmono := div_sqrt_log_mono hx1 hcon.le
  have hsqk : 0 < Real.sqrt (Real.log k) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt (Real.log (2 * x)) ≤ B * Real.sqrt (Real.log k) := by
    calc Real.sqrt (Real.log (2 * x)) ≤ Real.sqrt (B ^ 2 * Real.log k) :=
          Real.sqrt_le_sqrt hxlog
      _ = B * Real.sqrt (Real.log k) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  have hx2 : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hkx : (k : ℝ) ≤ c * (x / Real.sqrt (Real.log (2 * x))) := by
    rw [← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.mpr hx2)]
    calc (k : ℝ) * Real.sqrt (Real.log (2 * x)) ≤ k * (B * Real.sqrt (Real.log k)) :=
          mul_le_mul_of_nonneg_left hsq hk0.le
      _ = c * x := by rw [hxdef, ← hcA]; ring
  have h1 : (k : ℝ) ≤ c * ((P.card : ℝ) / Real.sqrt (Real.log (2 * P.card))) :=
    hkx.trans (mul_le_mul_of_nonneg_left hmono hc0.le)
  have h2 : (D P : ℝ) ≤ k := by exact_mod_cast hDP
  have h3 : c * ((P.card : ℝ) / Real.sqrt (Real.log (2 * P.card)))
      = c * P.card / Real.sqrt (Real.log (2 * P.card)) := by ring
  linarith

/-- Corollary `qr:cor:sharpconstant`(c), upper bound, on the inputs. -/
theorem g_le_upper_of_inputs (hG : GoelHypothesis) (κ : CField → ℝ) (hA : DenseSubsetBound κ)
    (hB : Gap κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P ≤ k →
      (P.card : ℝ) ≤ (1 / cTri + ε) * k * Real.sqrt (Real.log k) :=
  g_le_upper (fun _ hc => no_sets_below_cTri hG κ hA hB hc) hε

/-- **Theorem D** (`qr:thm:introD`), the statements about constants, as one deduction from:
Goel's Theorem 6.1 (`qr:hyp:G`), Theorem A (`DenseSubsetBound`), Theorem B (`Gap`), Bernays's
theorem and Landau's theorem.

1. rigidity for every `c < c_□` (`theoremD_of_inputs`);
2. `c_□` cannot be replaced by a larger constant;
3. `min_{|P| = n} D(P) ≥ (c_△ - ε) n / √(log n)` for large `n`;
4. `min_{|P| = n} D(P) ≤ (c_△ + ε) n / √(log n)` for large `n`;
5. `g_=(k) ≤ g_≤(k) ≤ (1/c_△ + ε) k √(log k)` for large `k`;
6. `g_≤(k) ≥ g_=(k) ≥ (1/c_△ - ε) k √(log k)` for large `k` (`ExactKConstruction`).

The "moreover" statement is `theoremD_disc_of_inputs`, the statement `κ_{K(P)} ≤ c` is
`spectrum_of_inputs`, and "`K(P)` is `ℚ(√-3)` or `ℚ(i)` if `c < 1.066`" is
`two_fields_of_inputs`. -/
theorem theoremD_full_of_inputs (hG : GoelHypothesis) (κ : CField → ℝ)
    (hA : DenseSubsetBound κ) (hB : Gap κ) (hBer : BernaysTheorem)
    (hL : Classical.LandauTheorem) :
    RigidityBelow cSq ∧
    (∀ c' : ℝ, cSq < c' → ¬ RigidityBelow c') ∧
    (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ P.card →
      (cTri - ε) * P.card / Real.sqrt (Real.log P.card) ≤ D P) ∧
    (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ P : Finset ℂ, P.card = n ∧
      (D P : ℝ) ≤ (cTri + ε) * n / Real.sqrt (Real.log n)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P ≤ k →
      (P.card : ℝ) ≤ (1 / cTri + ε) * k * Real.sqrt (Real.log k)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ Q : Finset ℂ, D Q = k ∧
      (1 / cTri - ε) * k * Real.sqrt (Real.log k) ≤ Q.card) := by
  refine ⟨theoremD_of_inputs hG κ hA hB, fun c' hc' => not_rigidityBelow_of_gt hL hc',
    fun ε hε => minD_lower_of_inputs hG κ hA hB hε, fun ε hε => ?_,
    fun ε hε => g_le_upper_of_inputs hG κ hA hB hε, exactKConstruction_of_bernays hBer⟩
  obtain ⟨n₀, hn₀⟩ := minD_upper_of_bernays hBer hε
  exact ⟨n₀, fun n hn => by obtain ⟨P, -, h1, -, h2⟩ := hn₀ n hn; exact ⟨P, h1, h2⟩⟩

/-
SUMMARY.

Inputs (each a `Prop`, none proved here):
* `GoelHypothesis` (`Inputs.lean`): Hypothesis `qr:hyp:G`, Theorem 6.1 of Goel.
* `DenseSubsetBound κ` (`Inputs.lean`): Theorem A (`qr:thm:introA`; `qr:thm:MSall`), for
  `𝔞 = 𝒪_K` and equal radii.
* `Gap κ` (`Inputs.lean`): Theorem B (`qr:thm:introB`; `qr:thm:gap`).
* `BernaysTheorem` (`PartI/Lattice.lean`) and `PartII.Classical.LandauTheorem`: the theorems
  of Bernays and Landau with the constants `(π/(2√3)) c_△` and `(π/4) c_□`. Only their upper
  bounds are used (as the paper says in the proof of `qr:thm:goelmain`).

Results, with the paper's labels:
* `spectrum_of_inputs` (Goel, A): `qr:thm:spectrum`.
* `theoremD_disc_of_inputs` (Goel, A, B): `qr:thm:goelmain`, "moreover".
* `theoremD_sharp`, `not_rigidityBelow_of_gt` (Landau): `qr:thm:goelmain`, sharpness.
* `two_fields_of_inputs` (Goel, A, B): `qr:cor:sharpconstant`(a).
* `no_sets_below_cTri`, `minD_lower_of_inputs` (Goel, A, B): `qr:cor:sharpconstant`(b), lower
  bound; `minD_upper_of_bernays` (Bernays): upper bound.
* `g_le_upper_of_inputs` (Goel, A, B): `qr:cor:sharpconstant`(c), upper bound; the lower
  bound is `exactKConstruction_of_bernays` (Bernays).
* `card_le_of_D` (no input): a set with `k` distances has at most `2 (k+1)²` points.

ISSUES.
1. The field `K(P)` of a configuration (`qr:def:fields`) is not defined in Lean, and
   Proposition `qr:prop:quadratic`, Theorem `qr:thm:robust` and Lemma `qr:lem:boxfield` are not
   formalized. So `spectrum_of_inputs` asserts `κ_K ≤ c` for the field `K` of Goel's box
   (a field of the finite list `𝒦_{max(c,1)}` into which a direct similarity maps all of `P`),
   not for `K(P)`; that `K = K(P)` (Step 1 of the paper's proof) is not checked. In the same
   way `two_fields_of_inputs` says that a direct similarity maps `P` into `ℚ(ω)` or `ℚ(i)`, and
   the sharpness statement says "not similar to a subset of `ℤ[ω]`" (proved directly from
   `0, 1, i ∈ P_ρ`) instead of `K(P_ρ) = ℚ(i)`.
2. That all of `P` is mapped into `K` is proved by the circumcentre lemma (`all_in_field`), as
   in `Geometry.lean`, and not through `qr:thm:robust`.
3. In `theoremD_disc_of_inputs` the constant is `C = (4 M + 1)²` (from the count of
   `Reduction.lean`), not the paper's `9 M²`; the statement only asserts that some `C` exists.
   The disc is `latticeDisc triLattice R` with `R = max(M,1) n^{1/2}`.
4. `c_△ n/√(log n)`-type statements divide by `√(log n)`, which is `0` in Lean for `n ≤ 1`; all
   statements are for `n ≥ n₀`, and the thresholds are at least `2` where this matters.
5. `minD_upper_of_bernays` gives sets with exactly `n` points inside `ℤ[ω]`, and the bound
   in the stronger form with `√(log 2n)`. The radius is explicit, `ρ = 2 + √(n √3 / (2π))`,
   instead of "the smallest radius with `N(ρ) ≥ n`".
6. The number of lattice points of a disc is only bounded below, by `π (ρ - 2)² / Im τ`
   (`card_ge_of_disc_subset`), and above by `(4ρ + 1)²` (`Reduction.lean`); the paper's
   `N(ρ) = (2π/√3) ρ² + O(ρ)` is not needed in full.
-/

end PartI

end ArithmeticRigidity
