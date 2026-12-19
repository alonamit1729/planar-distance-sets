import ArithmeticRigidity.PartII.LemmaRTypeI

/-!
# Part II, Section 5: the sum over one coset (`CosetSum`), and Lemma R from the classical inputs

The sum of `e(⟨β, y⟩)` over the points `y` of a coset `y₀ + γ ℤ[i]` in the disc `N(y) ≤ Y` is
compared with `J(β, Y) / N(γ)` (a Riemann sum over the unit squares, after the change of variable
`u = y₀ + γ w`).  With the description of `{y : y ≡ x (mod ℓ), α ∣ y}` as such a coset this proves
`LemmaRTypeI.CosetSum`, hence `SmallTypeI`.
-/

open Finset MeasureTheory

namespace ArithmeticRigidity.PartII.LemmaRCoset

open _root_.Classical FibreSums LemmaRProof LemmaRTypeI

noncomputable section

/-! ## Change of variable -/

theorem integral_mul_left' (γ : ℂ) (hγ : γ ≠ 0) (F : ℂ → ℂ) :
    ∫ w, F (γ * w) = ((N γ)⁻¹ : ℝ) • ∫ u, F u := by
  have hpos : 0 < Complex.normSq γ := Complex.normSq_pos.mpr hγ
  have hdet : LinearMap.det (Algebra.lmul ℝ ℂ γ) = Complex.normSq γ := by
    rw [← Algebra.norm_complex_apply]; rfl
  have hne : LinearMap.det (Algebra.lmul ℝ ℂ γ) ≠ 0 := by rw [hdet]; exact hpos.ne'
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ) hne
  have hemb : MeasurableEmbedding (fun w : ℂ => γ * w) :=
    (Homeomorph.mulLeft₀ γ hγ).measurableEmbedding
  have h1 := hemb.integral_map (μ := volume) F
  have hmap' : Measure.map (fun w : ℂ => γ * w) volume
      = ENNReal.ofReal |(Complex.normSq γ)⁻¹| • volume := by
    rw [← hdet]; exact hmap
  rw [← h1, hmap', integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.mpr hpos)]
  rfl

/-! ## The Riemann sum over a disc -/

theorem exists_disc_finset (w₀ : ℂ) (r : ℝ) :
    ∃ T : Finset ℂ, ∀ t, t ∈ T ↔ t ∈ gaussLattice ∧ ‖t - w₀‖ ≤ r := by
  have hfin : {t : ℂ | t ∈ gaussLattice ∧ ‖t - w₀‖ ≤ r}.Finite := by
    refine (latticeDisc_gauss_finite (r + ‖w₀‖)).subset ?_
    rintro t ⟨ht, h⟩
    refine ⟨ht, ?_⟩
    calc ‖t‖ = ‖(t - w₀) + w₀‖ := by ring_nf
      _ ≤ ‖t - w₀‖ + ‖w₀‖ := norm_add_le _ _
      _ ≤ r + ‖w₀‖ := by linarith
  exact ⟨hfin.toFinset, fun t => by rw [Set.Finite.mem_toFinset]; rfl⟩

theorem intOn (t : ℂ) (f : ℂ → ℂ) (hf : Measurable f) (hb : ∀ w, ‖f w‖ ≤ 1) :
    IntegrableOn f (usq t) :=
  Measure.integrableOn_of_bounded (M := 1) (by rw [volume_usq]; exact ENNReal.one_ne_top)
    hf.aestronglyMeasurable (Filter.Eventually.of_forall hb)

theorem riemann_disc (w₀ : ℂ) (ρ : ℝ) (hρ : 1 ≤ ρ) (g : ℂ → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hgc : Continuous g) (hg1 : ∀ w, ‖g w‖ ≤ 1)
    (hgL : ∀ w w', ‖w - w'‖ ≤ 1 → ‖g w - g w'‖ ≤ K)
    (T : Finset ℂ) (hT : ∀ t, t ∈ T ↔ t ∈ gaussLattice ∧ ‖t - w₀‖ ≤ ρ) :
    ‖∑ t ∈ T, g t - ∫ w, (Metric.closedBall w₀ ρ).indicator g w‖ ≤ 80 * ρ + 4 * ρ ^ 2 * K := by
  obtain ⟨Tp, hTp⟩ := exists_disc_finset w₀ (ρ + 1)
  obtain ⟨Tm, hTm⟩ := exists_disc_finset w₀ (ρ - 1)
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, h = (Metric.closedBall w₀ ρ).indicator g := ⟨_, rfl⟩
  have hh1 : ∀ w, ‖h w‖ ≤ 1 := by
    intro w
    rw [hh]
    by_cases hw : w ∈ Metric.closedBall w₀ ρ
    · rw [Set.indicator_of_mem hw]; exact hg1 w
    · rw [Set.indicator_of_notMem hw]; simp
  have hhm : Measurable h := by
    rw [hh]; exact hgc.measurable.indicator Metric.isClosed_closedBall.measurableSet
  have hTsub : T ⊆ Tp := fun t ht =>
    (hTp t).mpr ⟨((hT t).mp ht).1, by have := ((hT t).mp ht).2; linarith⟩
  have hTmsub : Tm ⊆ T := fun t ht =>
    (hT t).mpr ⟨((hTm t).mp ht).1, by have := ((hTm t).mp ht).2; linarith⟩
  have hsupp : ∀ w, w ∉ ⋃ t ∈ Tp, usq t → h w = 0 := by
    intro w hw
    rw [hh]
    apply Set.indicator_of_notMem
    intro hwb
    apply hw
    obtain ⟨t, ht, hwt⟩ := exists_usq w
    simp only [Set.mem_iUnion]
    refine ⟨t, (hTp t).mpr ⟨ht, ?_⟩, hwt⟩
    have h1 := norm_le_one_of_mem_usq hwt
    rw [Metric.mem_closedBall, dist_eq_norm] at hwb
    calc ‖t - w₀‖ = ‖(w - w₀) - (w - t)‖ := by ring_nf
      _ ≤ ‖w - w₀‖ + ‖w - t‖ := norm_sub_le _ _
      _ ≤ ρ + 1 := by linarith
  have hint : ∫ w, h w = ∑ t ∈ Tp, ∫ w in usq t, h w := by
    rw [← integral_biUnion_finset Tp (fun t _ => usq_measurable t)
      (fun t ht t' ht' hne => usq_disjoint ((hTp t).mp ht).1 ((hTp t').mp ht').1 hne)
      (fun t _ => intOn t h hhm hh1)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
  have hsum : ∑ t ∈ T, g t = ∑ t ∈ Tp, (if t ∈ T then g t else 0) := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hTsub]
  have hterm : ∀ t ∈ Tp, ‖(if t ∈ T then g t else 0) - ∫ w in usq t, h w‖
      ≤ 2 + (if t ∈ Tm then K - 2 else 0) := by
    intro t ht
    have hvol : volume (usq t) < ⊤ := by rw [volume_usq]; exact ENNReal.one_lt_top
    have hreal : volume.real (usq t) = 1 := by simp [measureReal_def, volume_usq]
    by_cases htm : t ∈ Tm
    · rw [if_pos htm, if_pos (hTmsub htm)]
      have hin : ∀ w ∈ usq t, h w = g w := by
        intro w hw
        rw [hh]
        apply Set.indicator_of_mem
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 := norm_le_one_of_mem_usq hw
        have h2 := ((hTm t).mp htm).2
        calc ‖w - w₀‖ = ‖(w - t) + (t - w₀)‖ := by ring_nf
          _ ≤ ‖w - t‖ + ‖t - w₀‖ := norm_add_le _ _
          _ ≤ ρ := by linarith
      have e0 : ∫ _w in usq t, g t = g t := by
        rw [setIntegral_const, hreal, one_smul]
      have e1 : g t - ∫ w in usq t, h w = ∫ w in usq t, (g t - g w) := by
        rw [setIntegral_congr_fun (usq_measurable t) hin,
          integral_sub (intOn t (fun _ => g t) measurable_const (fun _ => hg1 t))
            (intOn t g hgc.measurable hg1), e0]
      rw [e1]
      have := norm_setIntegral_le_of_norm_le_const (f := fun w => g t - g w) hvol (C := K)
        (fun w hw => hgL t w (by rw [norm_sub_rev]; exact norm_le_one_of_mem_usq hw))
      rw [hreal, mul_one] at this
      linarith
    · rw [if_neg htm]
      have h1 : ‖(if t ∈ T then g t else 0 : ℂ)‖ ≤ 1 := by
        by_cases htT : t ∈ T
        · rw [if_pos htT]; exact hg1 t
        · rw [if_neg htT]; simp
      have h2 := norm_setIntegral_le_of_norm_le_const (f := h) hvol (C := 1) (fun w _ => hh1 w)
      rw [hreal, mul_one] at h2
      have h3 := norm_sub_le (if t ∈ T then g t else 0 : ℂ) (∫ w in usq t, h w)
      linarith
  have hp := gauss_circle w₀ (by linarith : (0 : ℝ) ≤ ρ + 1) Tp hTp
  have hm := gauss_circle w₀ (by linarith : (0 : ℝ) ≤ ρ - 1) Tm hTm
  rw [abs_le] at hp hm
  have hpi0 := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hTmc : (Tm.card : ℝ) ≤ 4 * ρ ^ 2 := by
    have e : Real.pi * (ρ - 1) ^ 2 + Real.pi * (2 * (ρ - 1) + 1) = Real.pi * ρ ^ 2 := by ring
    have h1 : Real.pi * ρ ^ 2 ≤ 4 * ρ ^ 2 := mul_le_mul_of_nonneg_right hpi4 (sq_nonneg ρ)
    linarith [hm.2]
  have hdiff : (Tp.card : ℝ) - Tm.card ≤ 40 * ρ := by
    have e : Real.pi * (ρ + 1) ^ 2 + Real.pi * (2 * (ρ + 1) + 1)
        - (Real.pi * (ρ - 1) ^ 2 - Real.pi * (2 * (ρ - 1) + 1)) = Real.pi * (8 * ρ + 2) := by ring
    have h1 : Real.pi * (8 * ρ + 2) ≤ 4 * (8 * ρ + 2) :=
      mul_le_mul_of_nonneg_right hpi4 (by linarith)
    linarith [hp.2, hm.1]
  have hdiff0 : (0 : ℝ) ≤ (Tp.card : ℝ) - Tm.card := by
    have : Tm.card ≤ Tp.card := Finset.card_le_card (hTmsub.trans hTsub)
    have : (Tm.card : ℝ) ≤ Tp.card := by exact_mod_cast this
    linarith
  have htot : ∑ t ∈ Tp, (2 + (if t ∈ Tm then K - 2 else 0))
      = 2 * ((Tp.card : ℝ) - Tm.card) + K * Tm.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr (hTmsub.trans hTsub), Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hKT : K * Tm.card ≤ K * (4 * ρ ^ 2) := mul_le_mul_of_nonneg_left hTmc hK
  calc ‖∑ t ∈ T, g t - ∫ w, (Metric.closedBall w₀ ρ).indicator g w‖
      = ‖∑ t ∈ Tp, ((if t ∈ T then g t else 0) - ∫ w in usq t, h w)‖ := by
        rw [Finset.sum_sub_distrib, ← hsum, ← hint, hh]
    _ ≤ ∑ t ∈ Tp, (2 + (if t ∈ Tm then K - 2 else 0)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ 80 * ρ + 4 * ρ ^ 2 * K := by rw [htot]; linarith

/-! ## The sum over a coset -/

theorem norm_e_sub_le (s t : ℝ) : ‖e s - e t‖ ≤ 2 * Real.pi * |s - t| := by
  have h1 : e s = e t * e (s - t) := by rw [← e_add]; congr 1; ring
  have h2 : e (s - t) = Complex.exp (Complex.I * ((2 * Real.pi * (s - t) : ℝ) : ℂ)) := by
    unfold e; congr 1; push_cast; ring
  have h3 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (s - t))
  rw [← h2, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h3
  calc ‖e s - e t‖ = ‖e t * (e (s - t) - 1)‖ := by rw [h1]; ring_nf
    _ = ‖e (s - t) - 1‖ := by rw [norm_mul, norm_e, one_mul]
    _ ≤ _ := h3

theorem abs_ip_sub_le (β z z' : ℂ) : |ip β z - ip β z'| ≤ ‖β‖ * ‖z - z'‖ := by
  have h1 : ip β z - ip β z' = (β * (starRingEnd ℂ) (z - z')).re := by
    unfold ip; rw [map_sub, mul_sub, Complex.sub_re]
  rw [h1]
  calc |(β * (starRingEnd ℂ) (z - z')).re| ≤ ‖β * (starRingEnd ℂ) (z - z')‖ := Complex.abs_re_le_norm _
    _ = ‖β‖ * ‖z - z'‖ := by rw [norm_mul, Complex.norm_conj]

theorem coset_riemann (β γ y₀ : ℂ) (Y : ℝ) (hγ : γ ≠ 0) (hY : ‖γ‖ ≤ Real.sqrt Y)
    (T : Finset ℂ) (hT : ∀ y, y ∈ T ↔ (∃ t ∈ gaussLattice, y = y₀ + γ * t) ∧ N y ≤ Y) :
    ‖∑ y ∈ T, e (ip β y) - J β Y / (N γ : ℂ)‖ ≤ 80 * (Real.sqrt Y + Y * ‖β‖) / ‖γ‖ := by
  have hn : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  have hY0 : 0 ≤ Y := (Real.sqrt_pos.mp (lt_of_lt_of_le hn hY)).le
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℂ, w₀ = -y₀ / γ := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.sqrt Y / ‖γ‖ := ⟨_, rfl⟩
  have hρ1 : 1 ≤ ρ := by rw [hρ, le_div_iff₀ hn]; linarith
  have hργ : ρ * ‖γ‖ = Real.sqrt Y := by rw [hρ]; field_simp
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun w => e (ip β (y₀ + γ * w)) := ⟨_, rfl⟩
  have hball : ∀ w, N (y₀ + γ * w) ≤ Y ↔ w ∈ Metric.closedBall w₀ ρ := by
    intro w
    have e1 : y₀ + γ * w = γ * (w - w₀) := by rw [hw₀]; field_simp; ring
    rw [Metric.mem_closedBall, dist_eq_norm, e1, N_eq, norm_mul, hρ, le_div_iff₀ hn]
    constructor
    · intro h
      have := Real.abs_le_sqrt h
      rw [abs_of_nonneg (by positivity)] at this
      linarith [mul_comm ‖γ‖ ‖w - w₀‖]
    · intro h
      have := pow_le_pow_left₀ (by positivity) h 2
      rw [Real.sq_sqrt hY0] at this
      rw [mul_comm]; exact this
  obtain ⟨Tw, hTwd⟩ : ∃ Tw : Finset ℂ, Tw = T.image (fun y => (y - y₀) / γ) := ⟨_, rfl⟩
  have hTw : ∀ t, t ∈ Tw ↔ t ∈ gaussLattice ∧ ‖t - w₀‖ ≤ ρ := by
    intro t
    rw [hTwd, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨⟨t, ht, rfl⟩, hNy⟩ := (hT y).mp hy
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hγ]
      have := (hball t).mp hNy
      rw [Metric.mem_closedBall, dist_eq_norm] at this
      exact ⟨ht, this⟩
    · rintro ⟨ht, hb⟩
      refine ⟨y₀ + γ * t, (hT _).mpr ⟨⟨t, ht, rfl⟩, (hball t).mpr ?_⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]; exact hb
      · rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hγ]
  have hsum : ∑ y ∈ T, e (ip β y) = ∑ t ∈ Tw, g t := by
    rw [hTwd, Finset.sum_image (fun y _ y' _ h => sub_left_injective ((div_left_inj' hγ).mp h))]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [hg]
    have : y₀ + γ * ((y - y₀) / γ) = y := by field_simp; ring
    simp only [this]
  have hmeas : MeasurableSet {u : ℂ | N u ≤ Y} :=
    measurableSet_le Complex.continuous_normSq.measurable measurable_const
  have hJ : ∫ w, (Metric.closedBall w₀ ρ).indicator g w = J β Y / (N γ : ℂ) := by
    obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = {u : ℂ | N u ≤ Y}.indicator (fun u => e (ip β u)) :=
      ⟨_, rfl⟩
    have hJF : J β Y = ∫ u, F u := by unfold J; rw [hF, integral_indicator hmeas]
    have e1 : ∀ w, (Metric.closedBall w₀ ρ).indicator g w
        = (fun w => F (γ * w)) (w + y₀ / γ) := by
      intro w
      have e2 : γ * (w + y₀ / γ) = y₀ + γ * w := by field_simp; ring
      show _ = F (γ * (w + y₀ / γ))
      rw [e2, hF, hg]
      by_cases hw : w ∈ Metric.closedBall w₀ ρ
      · rw [Set.indicator_of_mem hw,
          Set.indicator_of_mem (show y₀ + γ * w ∈ {u : ℂ | N u ≤ Y} from (hball w).mpr hw)]
      · rw [Set.indicator_of_notMem hw,
          Set.indicator_of_notMem (fun h : y₀ + γ * w ∈ {u : ℂ | N u ≤ Y} => hw ((hball w).mp h))]
    rw [integral_congr_ae (Filter.Eventually.of_forall e1),
      integral_add_right_eq_self (fun w => F (γ * w)) (y₀ / γ), integral_mul_left' γ hγ F, ← hJF,
      Complex.real_smul, div_eq_inv_mul]
    push_cast
    rfl
  have hgc : Continuous g := by
    rw [hg]; unfold e ip; fun_prop
  have hg1 : ∀ w, ‖g w‖ ≤ 1 := fun w => by rw [hg]; exact (norm_e _).le
  have hK : (0 : ℝ) ≤ 2 * Real.pi * (‖β‖ * ‖γ‖) := by positivity
  have hgL : ∀ w w', ‖w - w'‖ ≤ 1 → ‖g w - g w'‖ ≤ 2 * Real.pi * (‖β‖ * ‖γ‖) := by
    intro w w' hww
    rw [hg]
    refine (norm_e_sub_le _ _).trans ?_
    have h1 := abs_ip_sub_le β (y₀ + γ * w) (y₀ + γ * w')
    have e2 : y₀ + γ * w - (y₀ + γ * w') = γ * (w - w') := by ring
    rw [e2, norm_mul] at h1
    have h2 : ‖β‖ * (‖γ‖ * ‖w - w'‖) ≤ ‖β‖ * (‖γ‖ * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hww (norm_nonneg _)) (norm_nonneg _)
    have h3 : (0 : ℝ) < 2 * Real.pi := by positivity
    nlinarith
  have hR := riemann_disc w₀ ρ hρ1 g _ hK hgc hg1 hgL Tw hTw
  rw [hsum, ← hJ]
  refine hR.trans ?_
  rw [le_div_iff₀ hn]
  have e3 : (80 * ρ + 4 * ρ ^ 2 * (2 * Real.pi * (‖β‖ * ‖γ‖))) * ‖γ‖
      = 80 * (ρ * ‖γ‖) + 8 * Real.pi * ‖β‖ * (ρ * ‖γ‖) ^ 2 := by ring
  rw [e3, hργ, Real.sq_sqrt hY0]
  have h4 : 8 * Real.pi * ‖β‖ * Y ≤ 80 * (Y * ‖β‖) := by
    have := mul_le_mul_of_nonneg_right Real.pi_le_four
      (mul_nonneg hY0 (norm_nonneg β))
    nlinarith
  linarith

/-! ## The coset `{y : y ≡ x (mod ℓ), α ∣ y}` -/

theorem cls_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : ℕ × ℕ} (hx : x ∈ Finset.range ℓ ×ˢ Finset.range ℓ)
    {y : ℂ} (hy : y ∈ gaussLattice) :
    cls ℓ y = x ↔ ∃ s ∈ gaussLattice, y = xi x + ℓ * s := by
  have hcls : ∀ A B : ℤ, cls ℓ ((A : ℂ) + B * Complex.I)
      = ((A % (ℓ : ℤ)).toNat, (B % (ℓ : ℤ)).toNat) := by
    intro A B; simp [cls]
  constructor
  · rintro rfl
    obtain ⟨a, b, rfl⟩ := hy
    refine ⟨((a / (ℓ : ℤ) : ℤ) : ℂ) + ((b / (ℓ : ℤ) : ℤ) : ℂ) * Complex.I, ⟨_, _, rfl⟩, ?_⟩
    rw [hcls]
    unfold xi
    simp only []
    rw [toNat_emod_cast hℓ, toNat_emod_cast hℓ]
    ring
  · rintro ⟨s, ⟨c, d, rfl⟩, rfl⟩
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    rw [Finset.mem_range] at hx1 hx2
    have e : xi x + (ℓ : ℂ) * ((c : ℂ) + d * Complex.I)
        = (((x.1 : ℤ) + (ℓ : ℤ) * c : ℤ) : ℂ) + (((x.2 : ℤ) + (ℓ : ℤ) * d : ℤ) : ℂ) * Complex.I := by
      unfold xi; push_cast; ring
    rw [e, hcls]
    have h1 : ((x.1 : ℤ) + (ℓ : ℤ) * c) % (ℓ : ℤ) = x.1 := by
      rw [Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hx1)
    have h2 : ((x.2 : ℤ) + (ℓ : ℤ) * d) % (ℓ : ℤ) = x.2 := by
      rw [Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hx2)
    rw [h1, h2]
    simp

theorem coset_desc {α : ℂ} {ℓ : ℕ} (x : ℕ × ℕ) (hℓ : 1 ≤ ℓ)
    (hx : x ∈ Finset.range ℓ ×ˢ Finset.range ℓ) (hα : α ∈ gaussLattice)
    (hcop : Nat.Coprime (natNorm α) ℓ) :
    ∃ y₀ ∈ gaussLattice, ∀ y ∈ gaussLattice,
      (cls ℓ y = x ∧ Dv α y) ↔ ∃ t ∈ gaussLattice, y = y₀ + α * (ℓ : ℂ) * t := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have h1 : (u : ℂ) * (α * (starRingEnd ℂ) α) + v * (ℓ : ℂ) = 1 := by
    rw [← natNorm_cast_eq hα]
    exact_mod_cast huv
  have hu : (u : ℂ) ∈ gaussLattice := ⟨u, 0, by simp⟩
  have hv : (v : ℂ) ∈ gaussLattice := ⟨v, 0, by simp⟩
  have hc := gauss_conj hα
  refine ⟨xi x * (u * (α * (starRingEnd ℂ) α)),
    gauss_mul (xi_mem x) (gauss_mul hu (gauss_mul hα hc)), fun y hy => ?_⟩
  have hcls := cls_iff hℓ hx hy
  constructor
  · rintro ⟨hcl, r, hr, hyr⟩
    obtain ⟨s, hs, hys⟩ := hcls.mp hcl
    refine ⟨s * u * (starRingEnd ℂ) α + r * v,
      gauss_add (gauss_mul (gauss_mul hs hu) hc) (gauss_mul hr hv), ?_⟩
    linear_combination (u * (α * (starRingEnd ℂ) α)) * hys + (v * (ℓ : ℂ)) * hyr - y * h1
  · rintro ⟨t, ht, hyt⟩
    constructor
    · apply hcls.mpr
      refine ⟨α * t - xi x * v,
        sub_mem_gaussLattice _ (gauss_mul hα ht) _ (gauss_mul (xi_mem x) hv), ?_⟩
      linear_combination hyt + (xi x) * h1
    · exact ⟨xi x * u * (starRingEnd ℂ) α + ℓ * t,
        gauss_add (gauss_mul (gauss_mul (xi_mem x) hu) hc) (gauss_mul (nat_mem ℓ) ht),
        by rw [hyt]; ring⟩

/-- **The sum over one coset** (`LemmaRTypeI.CosetSum`). -/
theorem cosetSum : CosetSum := by
  refine ⟨80, fun Y β α ℓ x hℓ hx hα hα0 hcop hle => ?_⟩
  obtain ⟨γ, hγd⟩ : ∃ γ : ℂ, γ = α * (ℓ : ℂ) := ⟨_, rfl⟩
  have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  have hγ0 : γ ≠ 0 := by rw [hγd]; exact mul_ne_zero hα0 hℓ0
  have hγn : ‖γ‖ = ‖α‖ * ℓ := by rw [hγd, norm_mul, Complex.norm_natCast]
  have hγl : γ ∈ gaussLattice := by rw [hγd]; exact gauss_mul hα (nat_mem ℓ)
  have hNγ : (N γ : ℂ) = (N α : ℂ) * (ℓ : ℂ) ^ 2 := by
    rw [hγd, N_mul, N_eq (ℓ : ℂ), Complex.norm_natCast]; push_cast; ring
  have hn : 0 < ‖γ‖ := norm_pos_iff.mpr hγ0
  have hY0 : 0 ≤ Y := by
    rw [← hγn] at hle
    exact (Real.sqrt_pos.mp (lt_of_lt_of_le hn hle)).le
  obtain ⟨y₀, hy₀l, hy₀⟩ := coset_desc x hℓ hx hα hcop
  rw [← hγd] at hy₀
  obtain ⟨T, hT⟩ : ∃ T : Finset ℂ,
      T = (insert 0 (ballFin Y)).filter (fun y => cls ℓ y = x ∧ Dv α y) := ⟨_, rfl⟩
  have hTm : ∀ y, y ∈ T ↔ (∃ t ∈ gaussLattice, y = y₀ + γ * t) ∧ N y ≤ Y := by
    intro y
    rw [hT, Finset.mem_filter, Finset.mem_insert, mem_ballFin]
    constructor
    · rintro ⟨hy, hc⟩
      have hyl : y ∈ gaussLattice := by
        rcases hy with rfl | h
        · exact ⟨0, 0, by simp⟩
        · exact h.1
      have hyN : N y ≤ Y := by
        rcases hy with rfl | h
        · simpa [N] using hY0
        · exact h.2.2
      exact ⟨(hy₀ y hyl).mp hc, hyN⟩
    · rintro ⟨hex, hNy⟩
      have hyl : y ∈ gaussLattice := by
        obtain ⟨t, ht, rfl⟩ := hex
        exact gauss_add hy₀l (gauss_mul hγl ht)
      refine ⟨?_, (hy₀ y hyl).mpr hex⟩
      by_cases h0 : y = 0
      · left; exact h0
      · right; exact ⟨hyl, Complex.normSq_pos.mpr h0, hNy⟩
  have hR := coset_riemann β γ y₀ Y hγ0 (by rw [hγn]; exact hle) T hTm
  obtain ⟨T', hT'⟩ : ∃ T' : Finset ℂ,
      T' = ((ballFin Y).filter (fun y => cls ℓ y = x)).filter (fun y => Dv α y) := ⟨_, rfl⟩
  have hsub : T' ⊆ T := by
    intro y hy
    rw [hT'] at hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
    obtain ⟨hy3, hy4⟩ := Finset.mem_filter.mp hy1
    rw [hT]
    exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hy3, hy4, hy2⟩
  have hsd := Finset.sum_sdiff (f := fun y => e (ip β y)) hsub
  have hcard : T \ T' ⊆ {0} := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
    rw [hT] at hy1
    obtain ⟨hy3, hy4, hy5⟩ := Finset.mem_filter.mp hy1
    rcases Finset.mem_insert.mp hy3 with h | h
    · exact Finset.mem_singleton.mpr h
    · exact absurd (by rw [hT']; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h, hy4⟩, hy5⟩) hy2
  have h1 : ‖∑ y ∈ T \ T', e (ip β y)‖ ≤ 1 := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_e, Finset.sum_const, nsmul_eq_mul, mul_one]
    have := Finset.card_le_card hcard
    rw [Finset.card_singleton] at this
    exact_mod_cast this
  rw [← hT', ← hNγ]
  have e1 : ∑ y ∈ T', e (ip β y) - J β Y / (N γ : ℂ)
      = (∑ y ∈ T, e (ip β y) - J β Y / (N γ : ℂ)) - ∑ y ∈ T \ T', e (ip β y) := by
    rw [← hsd]; ring
  rw [e1, ← hγn]
  have h2 := norm_sub_le (∑ y ∈ T, e (ip β y) - J β Y / (N γ : ℂ)) (∑ y ∈ T \ T', e (ip β y))
  linarith

/-! ## Consequences -/

/-- `ds:eq:classmain`. -/
theorem classMain : ClassMain := classMain_of cosetSum

/-- **The small denominators** (`LemmaRProof.SmallTypeI`). -/
theorem smallTypeI : SmallTypeI := smallTypeI_of_cosetSum cosetSum

/-- **Lemma R** from the fundamental lemma of the sieve, Mertens' theorems and the decay of the
Bessel integral `J`: both hypotheses on sums of type I of `lemmaR_of_classical` are proved. -/
theorem lemmaR_of_sieve (hF : FundamentalLemma) (hM : MertensProduct)
    (hM4 : HRProof.MertensOneModFour) (hB : BesselDecay) : FibreSums.LemmaR :=
  lemmaR_of_classical hF hM hM4 typeIBound smallTypeI hB

end

end ArithmeticRigidity.PartII.LemmaRCoset
