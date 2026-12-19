/-
Part I, Lemma `qr:lem:exactk`: the proof as written in the paper (Steps 1 to 5), with the
paper's constants, and the description of the sets in the second sentence of the lemma.

`ExactKProof.lean` proves `ExactKConstruction` by a shorter variant (no count of lattice points
in a rectangle). This file checks the paper's own Steps 1 to 4:

* `step1_paper`  : every Loeschian number `≤ (2ρ - 2)²` is a squared distance of `V_ρ`, `ρ ≥ 3`;
* `step2_paper`  : one more point of `V_{r+1}` gives at most `104 √(r+1)` new distances, `r ≥ 7`;
* `exists_Q`     : Step 3 (the chain), in the form "a set `Q` between `V_r` and `V_{r+1}` that is
                   maximal with `D(Q) ≤ k`";
* `gadget_paper` : Step 4, the points `y = r + 2` and `w_t = -(r + 2) + t √3 i`;
* `exactK_structure`, `exactK_paper` : the sets `Q*` of the lemma, and their size (Step 5).

See the ISSUES block at the end.
-/
import ArithmeticRigidity.PartI.ExactKProof

namespace ArithmeticRigidity

namespace PartI

open Complex PartII MeasureTheory

/-! ### Step 1 -/

/-- Every point of the plane is within `0.67` of a point of `ℤ[ω]` (the paper uses the exact
covering radius `1/√3 = 0.577…`; any constant below `1` serves). -/
theorem exists_tri_near (w : ℂ) : ∃ z ∈ triLattice, ‖w - z‖ ≤ 0.67 := by
  have hs := sqrt3_bounds
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < ω.im := ω_im_pos
  set n : ℤ := round (w.im / ω.im) with hn
  set m : ℤ := round (w.re - n * ω.re) with hm
  refine ⟨m + n * ω, ⟨m, n, rfl⟩, ?_⟩
  have h1 : |w.im / ω.im - n| ≤ 1 / 2 := abs_sub_round _
  have h2 : |w.re - n * ω.re - m| ≤ 1 / 2 := abs_sub_round _
  have eim : (w - (m + n * ω)).im = ω.im * (w.im / ω.im - n) := by
    simp only [sub_im, add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero]
    field_simp
    ring
  have ere : (w - (m + n * ω)).re = w.re - n * ω.re - m := by
    simp only [sub_re, add_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero]
    ring
  have him : (w - (m + n * ω)).im ^ 2 ≤ 3 / 16 := by
    rw [eim, mul_pow]
    have : (w.im / ω.im - n) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (by linarith [abs_le.mp h1])
      (abs_le.mp h1).2
    have hω : ω.im ^ 2 = 3 / 4 := by rw [ω_im, div_pow, h3]; norm_num
    rw [hω]; nlinarith
  have hre : (w - (m + n * ω)).re ^ 2 ≤ 1 / 4 := by
    rw [ere]
    have : (w.re - n * ω.re - m) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (by linarith [abs_le.mp h2])
      (abs_le.mp h2).2
    linarith
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith

/-- **Step 1** of the paper's proof: for `ρ ≥ 3`, every Loeschian number `m ≤ (2ρ - 2)²` lies
in `Δ(V_ρ)`. -/
theorem step1_paper {ε ρ : ℝ} (hε : ε ≤ 1 / 4) (hρ : 3 ≤ ρ) {d : ℂ} (hd : d ∈ triLattice)
    (hd0 : d ≠ 0) (hdn : ‖d‖ ≤ 2 * ρ - 2) : ‖d‖ ∈ distSet (V ε ρ) := by
  obtain ⟨d', hd', hn, hre⟩ := exists_rot hd
  obtain ⟨z, hz, hwz⟩ := exists_tri_near (-d' / 2)
  have hd'0 : d' ≠ 0 := by
    intro h; rw [h, norm_zero] at hn; exact hd0 (norm_eq_zero.mp hn.symm)
  set u : ℂ := -d' / 2 - z with hu
  have hure : |u.re| ≤ 0.67 := (Complex.abs_re_le_norm u).trans hwz
  have hz_eq : z = -d' / 2 - u := by rw [hu]; ring
  have hzd_eq : z + d' = d' / 2 - u := by rw [hu]; ring
  have hhalf : ‖d' / 2‖ = ‖d‖ / 2 := by rw [norm_div, hn]; simp
  have hhalf' : ‖-d' / 2‖ = ‖d‖ / 2 := by rw [neg_div, norm_neg, hhalf]
  have hprod : 0 ≤ (1 / 4 - ε) * ρ := mul_nonneg (by linarith) (by linarith)
  obtain ⟨hr1, hr2⟩ := abs_le.mp hre
  obtain ⟨hu1, hu2⟩ := abs_le.mp hure
  rw [mem_distSet]
  refine ⟨z, mem_V.mpr ⟨hz, ?_, ?_⟩, z + d', mem_V.mpr ⟨add_mem_triLattice hz hd', ?_, ?_⟩, ?_, ?_⟩
  · rw [hz_eq]
    have := norm_sub_le (-d' / 2) u
    linarith
  · rw [hz_eq, abs_le]
    simp only [sub_re, neg_re, div_ofNat_re]
    constructor <;> nlinarith
  · rw [hzd_eq]
    have := norm_sub_le (d' / 2) u
    linarith
  · rw [hzd_eq, abs_le]
    simp only [sub_re, div_ofNat_re]
    constructor <;> nlinarith
  · intro h
    exact hd'0 (by simpa using h.symm)
  · rw [dist_eq_norm]; simp [hn]

/-! ### Step 2 -/

/-- Points of the plane at mutual distances at least `1` in a rectangle with sides `b - a` and
`d - c`: there are at most `4 (b - a + 1)(d - c + 1) / π` of them (the open discs of radius `1/2`
about them are disjoint). -/
theorem card_le_of_separated_rect (T : Finset ℂ)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 1 ≤ ‖x - y‖) {a b c d : ℝ}
    (hT : ∀ x ∈ T, a ≤ x.re ∧ x.re ≤ b ∧ c ≤ x.im ∧ x.im ≤ d) (hab : a ≤ b) (hcd : c ≤ d) :
    (T.card : ℝ) * (Real.pi / 4) ≤ (b - a + 1) * (d - c + 1) := by
  have hdisj : (T : Set ℂ).PairwiseDisjoint (fun x => Metric.ball x (1 / 2 : ℝ)) := by
    intro x hx y hy hxy
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    have := hsep x hx y hy hxy
    linarith
  have hmeas := measure_biUnion_finset (μ := volume) hdisj (fun x _ => measurableSet_ball)
  have hsub : (⋃ x ∈ T, Metric.ball x (1 / 2 : ℝ)) ⊆
      {w : ℂ | w.re ∈ Set.Icc (a - 1 / 2) (b + 1 / 2) ∧ w.im ∈ Set.Icc (c - 1 / 2) (d + 1 / 2)} := by
    intro w hw
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm] at hw
    obtain ⟨x, hx, hwx⟩ := hw
    obtain ⟨h1, h2, h3, h4⟩ := hT x hx
    have hre := abs_le.mp ((Complex.abs_re_le_norm (w - x)).trans hwx.le)
    have him := abs_le.mp ((Complex.abs_im_le_norm (w - x)).trans hwx.le)
    simp only [sub_re, sub_im] at hre him
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have h := measure_mono (μ := volume) hsub
  rw [hmeas, volume_rect] at h
  simp only [Complex.volume_ball, Finset.sum_const, nsmul_eq_mul] at h
  have hpi : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hpi0 := Real.pi_pos
  rw [hpi, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_natCast (T.card), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by linarith) (by linarith))] at h
  nlinarith

/-- The count in Step 2: at most `104 √R` points `q ∈ ℤ[ω]` with `|q| ≤ R` are at distance more
than `2R - 4` from a given point `p` with `|p| ≤ R`, for `R ≥ 8`. -/
theorem card_far_le {R : ℝ} (hR : 8 ≤ R) {p : ℂ} (hp : ‖p‖ ≤ R) (F : Finset ℂ)
    (hF : ∀ q ∈ F, q ∈ triLattice ∧ ‖q‖ ≤ R ∧ 2 * R - 4 < ‖q - p‖) :
    (F.card : ℝ) ≤ 104 * Real.sqrt R := by
  classical
  have hsR : 0 ≤ Real.sqrt R := Real.sqrt_nonneg _
  have hsR2 : Real.sqrt R ^ 2 = R := Real.sq_sqrt (by linarith)
  have hsR1 : 1 ≤ Real.sqrt R := by rw [Real.one_le_sqrt]; linarith
  by_cases hemp : F = ∅
  · rw [hemp]; simp
  obtain ⟨q₀, hq₀⟩ := Finset.nonempty_of_ne_empty hemp
  have hp0 : p ≠ 0 := by
    rintro rfl
    obtain ⟨-, h1, h2⟩ := hF q₀ hq₀
    rw [sub_zero] at h2; linarith
  have hP0 : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  -- the unit vector `e = p / |p|` and the rotation `q ↦ q ē`
  set e : ℂ := p / (‖p‖ : ℂ) with he
  have hne : ‖e‖ = 1 := by
    rw [he, norm_div, Complex.norm_real, Real.norm_of_nonneg hP0.le, div_self hP0.ne']
  set c : ℂ := (starRingEnd ℂ) e with hc
  have hnc : ‖c‖ = 1 := by rw [hc, RCLike.norm_conj, hne]
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hnc; exact zero_ne_one hnc
  have hpc : p * c = (‖p‖ : ℂ) := by
    have h1 : e * c = 1 := by
      rw [hc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hne]; simp
    have h2 : p = (‖p‖ : ℂ) * e := by
      rw [he]; field_simp
    calc p * c = (‖p‖ : ℂ) * (e * c) := by rw [← mul_assoc, ← h2]
      _ = (‖p‖ : ℂ) := by rw [h1, mul_one]
  set T : Finset ℂ := F.image (fun q => q * c) with hTdef
  have hinj : Function.Injective fun q : ℂ => q * c := fun x y hxy => mul_right_cancel₀ hc0 hxy
  have hTcard : T.card = F.card := Finset.card_image_of_injective _ hinj
  have hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 1 ≤ ‖x - y‖ := by
    intro x hx y hy hxy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hy
    have hqq : q ≠ q' := fun h => hxy (by rw [h])
    obtain ⟨n, hn⟩ := integralNorms_tri q (hF q hq).1 q' (hF q' hq').1
    rw [N_eq] at hn
    have hpos : 0 < ‖q - q'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqq)
    have hn1 : 1 ≤ n := by
      by_contra h
      have : n = 0 := by omega
      rw [this] at hn
      simp at hn
      exact hqq (sub_eq_zero.mp hn)
    have hn1' : (1 : ℝ) ≤ ‖q - q'‖ ^ 2 := by rw [hn]; exact_mod_cast hn1
    have : ‖q * c - q' * c‖ = ‖q - q'‖ := by rw [← sub_mul, norm_mul, hnc, mul_one]
    rw [this]
    nlinarith
  have hrect : ∀ x ∈ T, -R ≤ x.re ∧ x.re ≤ -(R - 8) ∧ -(4 * Real.sqrt R) ≤ x.im ∧
      x.im ≤ 4 * Real.sqrt R := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨-, hqn, hqp⟩ := hF q hq
    have h1 : (q * c).re ^ 2 + (q * c).im ^ 2 ≤ R ^ 2 := by
      have : ‖q * c‖ ≤ R := by rw [norm_mul, hnc, mul_one]; exact hqn
      have := pow_le_pow_left₀ (norm_nonneg _) this 2
      rwa [Complex.sq_norm, Complex.normSq_apply, ← pow_two, ← pow_two] at this
    have h2 : (2 * R - 4) ^ 2 < ((q * c).re - ‖p‖) ^ 2 + (q * c).im ^ 2 := by
      have e1 : ‖q - p‖ = ‖q * c - (‖p‖ : ℂ)‖ := by
        rw [← hpc, ← sub_mul, norm_mul, hnc, mul_one]
      have := pow_lt_pow_left₀ hqp (by linarith) two_ne_zero
      rw [e1, Complex.sq_norm, Complex.normSq_apply] at this
      simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at this
      nlinarith
    set x : ℝ := (q * c).re with hx
    set y : ℝ := (q * c).im with hy
    have hxneg : x < 0 := by
      by_contra h
      have h0 : 0 ≤ x := not_lt.mp h
      nlinarith [mul_nonneg h0 hP0.le, sq_nonneg y]
    have hxR : x < -(R - 8) := by
      by_contra h
      have h0 : -(R - 8) ≤ x := not_lt.mp h
      nlinarith [mul_nonneg (neg_nonneg.mpr hxneg.le) (sub_nonneg.mpr hp),
        mul_le_mul_of_nonneg_right h0 (by linarith : (0 : ℝ) ≤ R), sq_nonneg y]
    have hxR' : -R ≤ x := by nlinarith [sq_nonneg y]
    have hy2 : y ^ 2 ≤ (4 * Real.sqrt R) ^ 2 := by
      rw [mul_pow, hsR2]; nlinarith
    have hy' := abs_le.mp (abs_le_of_sq_le_sq hy2 (by positivity))
    exact ⟨hxR', hxR.le, hy'.1, hy'.2⟩
  have hpack := card_le_of_separated_rect T hsep hrect (by linarith) (by linarith)
  rw [hTcard] at hpack
  have hpi := Real.pi_gt_d2
  have hcard0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  nlinarith

theorem distSet_mono {S P : Finset ℂ} (h : S ⊆ P) : distSet S ⊆ distSet P := by
  intro t ht
  obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_distSet.mp ht
  exact mem_distSet.mpr ⟨p, h hp, q, h hq, hpq, rfl⟩

/-- **Step 2** of the paper's proof: for an integer `r ≥ 7`, `V_r ⊆ Q ⊆ V_{r+1}` and
`p ∈ V_{r+1}`, `D(Q ∪ {p}) - D(Q) ≤ 104 √(r+1)`. -/
theorem step2_paper {ε : ℝ} (hε : ε ≤ 1 / 4) {r : ℕ} (hr : 7 ≤ r) {Q : Finset ℂ}
    (hVQ : V ε r ⊆ Q) (hQV : Q ⊆ V ε ((r + 1 : ℕ) : ℝ)) {p : ℂ}
    (hp : p ∈ V ε ((r + 1 : ℕ) : ℝ)) :
    (D (insert p Q) : ℝ) ≤ D Q + 104 * Real.sqrt ((r : ℝ) + 1) := by
  classical
  have hr' : (7 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨hpL, hpn, -⟩ := mem_V.mp hp
  push_cast at hpn
  set F : Finset ℂ := Q.filter (fun q => 2 * ((r : ℝ) + 1) - 4 < ‖q - p‖) with hFdef
  have hFcard : (F.card : ℝ) ≤ 104 * Real.sqrt ((r : ℝ) + 1) := by
    apply card_far_le (by linarith) hpn F
    intro q hq
    obtain ⟨hqQ, hqp⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqL, hqn, -⟩ := mem_V.mp (hQV hqQ)
    push_cast at hqn
    exact ⟨hqL, hqn, hqp⟩
  have key : ∀ q ∈ Q, q ≠ p → dist p q ∈ distSet Q ∪ F.image (fun q => dist p q) := by
    intro q hq hqp
    by_cases hfar : 2 * ((r : ℝ) + 1) - 4 < ‖q - p‖
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hfar⟩, rfl⟩)
    · push Not at hfar
      refine Finset.mem_union_left _ (distSet_mono hVQ ?_)
      rw [dist_comm, dist_eq_norm]
      exact step1_paper hε (by linarith) (sub_mem_triLattice q (mem_V.mp (hQV hq)).1 p hpL)
        (sub_ne_zero.mpr hqp) (by linarith)
  have hsub : distSet (insert p Q) ⊆ distSet Q ∪ F.image (fun q => dist p q) := by
    intro t ht
    obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_distSet.mp ht
    rw [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact key y hy (Ne.symm hxy)
    · rw [dist_comm]; exact key x hx hxy
    · exact Finset.mem_union_left _ (mem_distSet.mpr ⟨x, hx, y, hy, hxy, rfl⟩)
  have h1 : D (insert p Q) ≤ D Q + F.card :=
    calc D (insert p Q) ≤ (distSet Q ∪ F.image (fun q => dist p q)).card :=
          Finset.card_le_card hsub
      _ ≤ D Q + (F.image (fun q => dist p q)).card := Finset.card_union_le _ _
      _ ≤ D Q + F.card := Nat.add_le_add_left Finset.card_image_le _
  have h2 : (D (insert p Q) : ℝ) ≤ D Q + F.card := by exact_mod_cast h1
  linarith

/-! ### Step 3 -/

/-- **Step 3** of the paper's proof: if `D(V_r) ≤ k < D(V_{r+1})`, there is `Q` with
`V_r ⊆ Q ⊆ V_{r+1}`, `D(Q) ≤ k` and `g = k - D(Q) < 104 √(r+1)`. (The paper lists the points and
takes the last set of the chain with `D ≤ k`; here `Q` is a largest set between `V_r` and
`V_{r+1}` with `D(Q) ≤ k`, and the point `p` is any point of `V_{r+1}` outside it.) -/
theorem exists_Q {ε : ℝ} (hε : ε ≤ 1 / 4) {r : ℕ} (hr : 7 ≤ r) {k : ℕ}
    (h1 : D (V ε r) ≤ k) (h2 : k < D (V ε ((r + 1 : ℕ) : ℝ))) :
    ∃ Q : Finset ℂ, V ε r ⊆ Q ∧ Q ⊆ V ε ((r + 1 : ℕ) : ℝ) ∧ D Q ≤ k ∧
      (k : ℝ) < D Q + 104 * Real.sqrt ((r : ℝ) + 1) := by
  classical
  have hmono : V ε r ⊆ V ε ((r + 1 : ℕ) : ℝ) := V_mono (by linarith) (by push_cast; linarith)
  set 𝒮 : Finset (Finset ℂ) :=
    (V ε ((r + 1 : ℕ) : ℝ)).powerset.filter (fun Q => V ε r ⊆ Q ∧ D Q ≤ k) with h𝒮
  have hne : 𝒮.Nonempty :=
    ⟨V ε r, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hmono, subset_rfl, h1⟩⟩
  obtain ⟨Q, hQ, hmax⟩ := Finset.exists_max_image 𝒮 Finset.card hne
  obtain ⟨hQpow, hVQ, hDQ⟩ := Finset.mem_filter.mp hQ
  have hQV : Q ⊆ V ε ((r + 1 : ℕ) : ℝ) := Finset.mem_powerset.mp hQpow
  have hex : ∃ p ∈ V ε ((r + 1 : ℕ) : ℝ), p ∉ Q := by
    by_contra h
    push Not at h
    have : Q = V ε ((r + 1 : ℕ) : ℝ) := Finset.Subset.antisymm hQV h
    rw [this] at hDQ
    omega
  obtain ⟨p, hp, hpQ⟩ := hex
  have hnot : ¬ D (insert p Q) ≤ k := by
    intro hD
    have hmem : insert p Q ∈ 𝒮 := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hp hQV),
        hVQ.trans (Finset.subset_insert _ _), hD⟩
    have := hmax _ hmem
    rw [Finset.card_insert_of_notMem hpQ] at this
    omega
  push Not at hnot
  have h3 := step2_paper hε hr hVQ hQV hp
  have h4 : (k : ℝ) < D (insert p Q) := by exact_mod_cast hnot
  exact ⟨Q, hVQ, hQV, hDQ, by linarith⟩

/-! ### Step 4 -/

private lemma poly_ineq' {ε r u : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (hr : 0 < r) (hu : 0 ≤ u)
    (hu' : u ≤ ε * r / 4) :
    r ^ 2 + 2 * (r + u) * ((1 - ε) * r) + (r + u) ^ 2 ≤ (2 * r - ε * r / 4) ^ 2 := by
  have h1 : u * r ≤ ε * r / 4 * r := mul_le_mul_of_nonneg_right hu' hr.le
  have h2 : u * u ≤ (ε * r / 4) * (ε * r / 4) := mul_self_le_mul_self hu hu'
  have h3 : (4 - 2 * ε) * (u * r) ≤ (4 - 2 * ε) * (ε * r / 4 * r) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith [mul_pos hε0 (mul_pos hr hr), sq_nonneg (ε * r)]

/-- The estimate of Step 4: a real point `c` with `R ≤ |c| ≤ (1 + ε/4) R` is within
`2R - εR/4 = 2R(1 - ε/8)` of every point of `Ω_R`. -/
theorem far_point' {ε r c : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (hr : 0 < r) (hc : r ≤ |c|)
    (hc' : |c| ≤ r + ε * r / 4) {z : ℂ} (hzn : ‖z‖ ≤ r) (hzre : |z.re| ≤ (1 - ε) * r) :
    ‖z - (c : ℂ)‖ ≤ 2 * r - ε * r / 4 := by
  have h1 : -(c * z.re) ≤ |c| * ((1 - ε) * r) := by
    calc -(c * z.re) ≤ |c * z.re| := neg_le_abs _
      _ = |c| * |z.re| := abs_mul _ _
      _ ≤ |c| * ((1 - ε) * r) := mul_le_mul_of_nonneg_left hzre (abs_nonneg c)
  have h2 : z.re ^ 2 + z.im ^ 2 ≤ r ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg z) hzn 2
    rwa [Complex.sq_norm, Complex.normSq_apply, ← pow_two, ← pow_two] at this
  have h3 := poly_ineq' hε0 hε hr (sub_nonneg.mpr hc) (by linarith : |c| - r ≤ ε * r / 4)
  have h4 : (r + (|c| - r)) = |c| := by ring
  rw [h4] at h3
  have h5 : |c| ^ 2 = c ^ 2 := sq_abs c
  have hpos : 0 ≤ 2 * r - ε * r / 4 := by nlinarith
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) hpos two_ne_zero).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
  nlinarith

/-- The point `w_t = -(r + 2) + t √3 i = -(r + 2) + t (1 + 2ω)` of Step 4. -/
noncomputable def wp (r t : ℕ) : ℂ :=
  ((-(r + 2 : ℤ) + t : ℤ) : ℂ) + ((2 * t : ℤ) : ℂ) * ω

theorem wp_mem (r t : ℕ) : wp r t ∈ triLattice := ⟨_, _, rfl⟩

theorem wp_re (r t : ℕ) : (wp r t).re = -((r : ℝ) + 2) := by
  simp [wp, ω]; ring

theorem wp_im (r t : ℕ) : (wp r t).im = t * Real.sqrt 3 := by
  simp [wp, ω]; ring

/-- **Step 4** of the paper's proof. Let `R = r + 1`, `V_r ⊆ Q ⊆ V_R`, `0 ≤ g < 104 √R`, and
`(ε/4) R ≥ 4 + 104 √(3R)`. Then `Q* = Q ∪ {y, w_0, …, w_{g-1}}` has exactly `D(Q) + g` distances,
where `y = r + 2` and `w_t = -(r + 2) + t √3 i`. The added points form the set `A`: at most
`g + 1` points of `ℤ[ω]` outside the disc `|z| ≤ R`. -/
theorem gadget_paper {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) {r : ℕ} (hr : 7 ≤ r)
    (hbig : 4 + 104 * Real.sqrt (3 * ((r : ℝ) + 1)) ≤ ε / 4 * ((r : ℝ) + 1))
    {Q : Finset ℂ} (hVQ : V ε r ⊆ Q) (hQV : Q ⊆ V ε ((r + 1 : ℕ) : ℝ)) {g : ℕ}
    (hg : (g : ℝ) < 104 * Real.sqrt ((r : ℝ) + 1)) :
    ∃ A : Finset ℂ, (∀ z ∈ A, z ∈ triLattice ∧ (r : ℝ) + 1 < ‖z‖) ∧ A.card ≤ g + 1 ∧
      D (Q ∪ A) = D Q + g := by
  classical
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 := sqrt3_bounds
  have hr' : (7 : ℝ) ≤ r := by exact_mod_cast hr
  set R : ℝ := (r : ℝ) + 1 with hR
  have hR0 : 0 < R := by linarith
  have hsR : Real.sqrt (3 * R) = Real.sqrt 3 * Real.sqrt R := Real.sqrt_mul (by norm_num) R
  have hsR0 : 0 ≤ Real.sqrt R := Real.sqrt_nonneg _
  have hεR : 16 ≤ ε * R := by
    have : 0 ≤ Real.sqrt (3 * R) := Real.sqrt_nonneg _
    nlinarith
  have hεR1 : ε * R ≤ R / 4 := by nlinarith
  -- all `t √3`, `t < g`, are below `104 √(3R)`
  have ht3 : ∀ t : ℕ, t < g → (t : ℝ) * Real.sqrt 3 ≤ 104 * Real.sqrt (3 * R) := by
    intro t ht
    have h1 : (t : ℝ) < g := by exact_mod_cast ht
    rw [hsR]
    nlinarith
  set J : Finset ℕ := Finset.range g with hJ
  set y : ℂ := ((r + 2 : ℕ) : ℂ) with hy
  set A : Finset ℂ := insert y (J.image fun t => wp r t) with hA
  set F : ℕ → ℕ := fun t => (2 * r + 4) ^ 2 + 3 * t ^ 2 with hF
  have hyL : y ∈ triLattice := natCast_mem_triLattice _
  have hyre : y.re = (r : ℝ) + 2 := by simp [hy]
  have hyim : y.im = 0 := by simp [hy]
  have hQΩ : ∀ z ∈ Q, z ∈ triLattice ∧ ‖z‖ ≤ R ∧ |z.re| ≤ (1 - ε) * R := by
    intro z hz
    have := mem_V.mp (hQV hz)
    push_cast at this
    exact this
  have old : ∀ p q : ℂ, p ∈ triLattice → q ∈ triLattice → p ≠ q → ‖p - q‖ ≤ 2 * R - 4 →
      dist p q ∈ distSet Q := by
    intro p q hp hq hpq hn
    rw [dist_eq_norm]
    exact distSet_mono hVQ (step1_paper hε (by linarith) (sub_mem_triLattice p hp q hq)
      (sub_ne_zero.mpr hpq) (by rw [hR] at hn; linarith))
  have hVy : ∀ z ∈ Q, z ≠ y ∧ ‖z - y‖ ≤ 2 * R - 4 := by
    intro z hz
    obtain ⟨-, hzn, hzre⟩ := hQΩ z hz
    constructor
    · rintro rfl
      have : ‖y‖ = (r : ℝ) + 2 := by rw [hy, Complex.norm_natCast]; push_cast; ring
      rw [hR] at hzn; linarith
    · have := far_point' (c := (r : ℝ) + 2) hε0 hε hR0
        (by rw [abs_of_pos (by linarith)]; rw [hR]; linarith)
        (by rw [abs_of_pos (by linarith)]; rw [hR] at hεR ⊢; linarith) hzn hzre
      have e : y = (((r : ℝ) + 2 : ℝ) : ℂ) := by rw [hy]; push_cast; ring
      rw [e]; linarith
  have hVw : ∀ z ∈ Q, ∀ t ∈ J, z ≠ wp r t ∧ ‖z - wp r t‖ ≤ 2 * R - 4 := by
    intro z hz t ht
    obtain ⟨-, hzn, hzre⟩ := hQΩ z hz
    have ht' := ht3 t (Finset.mem_range.mp ht)
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    constructor
    · rintro rfl
      have h1 := Complex.abs_re_le_norm (wp r t)
      rw [wp_re, abs_neg, abs_of_pos (by linarith)] at h1
      rw [hR] at hzn; linarith
    · set c : ℝ := -((r : ℝ) + 2) with hc
      have hcabs : |c| = (r : ℝ) + 2 := by rw [hc, abs_neg, abs_of_pos (by linarith)]
      have h1 := far_point' (c := c) hε0 hε hR0 (by rw [hcabs, hR]; linarith)
        (by rw [hcabs]; rw [hR] at hεR ⊢; linarith) hzn hzre
      have h2 : ‖(c : ℂ) - wp r t‖ ≤ 104 * Real.sqrt (3 * R) := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp only [sub_re, ofReal_re, sub_im, ofReal_im, wp_re, wp_im]
        rw [hc, sub_self, abs_zero, zero_add, zero_sub, abs_neg,
          abs_of_nonneg (mul_nonneg ht0 (by linarith))]
        exact ht'
      have h3 : ‖z - wp r t‖ ≤ ‖z - (c : ℂ)‖ + ‖(c : ℂ) - wp r t‖ := by
        have := norm_add_le (z - (c : ℂ)) ((c : ℂ) - wp r t)
        simpa using this
      linarith
  have hww : ∀ t ∈ J, ∀ t' ∈ J, t ≠ t' → wp r t ≠ wp r t' ∧
      ‖wp r t - wp r t'‖ ≤ 2 * R - 4 := by
    intro t ht t' ht' hne
    have a1 := ht3 t (Finset.mem_range.mp ht)
    have a2 := ht3 t' (Finset.mem_range.mp ht')
    have b1 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have b2 : (0 : ℝ) ≤ t' := Nat.cast_nonneg _
    constructor
    · intro h
      have him := congrArg Complex.im h
      rw [wp_im, wp_im] at him
      have := mul_right_cancel₀ (by linarith : Real.sqrt 3 ≠ 0) him
      exact hne (by exact_mod_cast this)
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [sub_re, sub_im, wp_re, wp_im, sub_self, abs_zero, zero_add]
      have h2 : |(t : ℝ) * Real.sqrt 3 - t' * Real.sqrt 3| ≤ 104 * Real.sqrt (3 * R) := by
        rw [abs_le]; constructor <;> nlinarith
      linarith
  have hyw : ∀ t ∈ J, y ≠ wp r t ∧ dist y (wp r t) = Real.sqrt (F t) := by
    intro t _
    constructor
    · intro h
      have hre := congrArg Complex.re h
      rw [wp_re, hyre] at hre
      linarith
    · rw [dist_eq_norm]
      have : ‖y - wp r t‖ ^ 2 = (F t : ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [sub_re, sub_im, wp_re, wp_im, hyre, hyim, hF]
        push_cast
        linear_combination ((t : ℝ) ^ 2) * h3
      rw [← this, Real.sqrt_sq (norm_nonneg _)]
  have hFinj : ∀ t t' : ℕ, F t = F t' → t = t' := by
    intro t t' h
    simp only [hF] at h
    have : t ^ 2 = t' ^ 2 := by omega
    exact Nat.pow_left_injective two_ne_zero this
  have hFbig : ∀ t : ℕ, 2 * R < Real.sqrt (F t) := by
    intro t
    rw [Real.lt_sqrt (by positivity)]
    have : ((2 * r + 2) ^ 2 : ℕ) < F t := by
      have h1 : (2 * r + 2) ^ 2 < (2 * r + 4) ^ 2 := Nat.pow_lt_pow_left (by omega) two_ne_zero
      simp only [hF]; omega
    have : (((2 * r + 2) ^ 2 : ℕ) : ℝ) < F t := by exact_mod_cast this
    rw [hR]; push_cast at this ⊢; linarith
  have hVle : ∀ t ∈ distSet Q, t ≤ 2 * R := by
    intro t ht
    obtain ⟨p, hp, q, hq, -, rfl⟩ := mem_distSet.mp ht
    rw [dist_eq_norm]
    have := norm_sub_le p q
    have := (hQΩ p hp).2.1
    have := (hQΩ q hq).2.1
    linarith
  have hdist : distSet (Q ∪ A) = distSet Q ∪ J.image (fun t => Real.sqrt (F t)) := by
    have hVL : ∀ z ∈ Q, z ∈ triLattice := fun z hz => (hQΩ z hz).1
    have symm_old : ∀ p q : ℂ, p ∈ triLattice → q ∈ triLattice → q ≠ p → ‖q - p‖ ≤ 2 * R - 4 →
        dist p q ∈ distSet Q := by
      intro p q hp hq hne hn
      rw [dist_comm]; exact old q p hq hp hne hn
    ext t
    constructor
    · intro ht
      obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_distSet.mp ht
      rw [Finset.mem_union]
      rw [Finset.mem_union, hA, Finset.mem_insert, Finset.mem_image] at hp hq
      rcases hp with hp | rfl | ⟨j, hj, rfl⟩ <;> rcases hq with hq | rfl | ⟨j', hj', rfl⟩
      · exact Or.inl (mem_distSet.mpr ⟨p, hp, q, hq, hpq, rfl⟩)
      · exact Or.inl (old p _ (hVL p hp) hyL hpq (hVy p hp).2)
      · exact Or.inl (old p _ (hVL p hp) (wp_mem _ _) hpq (hVw p hp j' hj').2)
      · exact Or.inl (symm_old _ q hyL (hVL q hq) (hVy q hq).1 (hVy q hq).2)
      · exact absurd rfl hpq
      · exact Or.inr (Finset.mem_image.mpr ⟨j', hj', (hyw j' hj').2.symm⟩)
      · exact Or.inl (symm_old _ q (wp_mem _ _) (hVL q hq) (hVw q hq j hj).1
          (hVw q hq j hj).2)
      · exact Or.inr (Finset.mem_image.mpr ⟨j, hj, by rw [dist_comm]; exact (hyw j hj).2.symm⟩)
      · have hne : j ≠ j' := by rintro rfl; exact hpq rfl
        exact Or.inl (old _ _ (wp_mem _ _) (wp_mem _ _) hpq (hww j hj j' hj' hne).2)
    · intro ht
      rcases Finset.mem_union.mp ht with ht | ht
      · exact distSet_mono Finset.subset_union_left ht
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
        refine mem_distSet.mpr ⟨y, Finset.mem_union_right _ (Finset.mem_insert_self _ _),
          wp r j, Finset.mem_union_right _ (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨j, hj, rfl⟩)), (hyw j hj).1, (hyw j hj).2⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · intro z hz
    rw [hA, Finset.mem_insert, Finset.mem_image] at hz
    rcases hz with rfl | ⟨t, -, rfl⟩
    · refine ⟨hyL, ?_⟩
      have : ‖y‖ = (r : ℝ) + 2 := by rw [hy, Complex.norm_natCast]; push_cast; ring
      rw [this]; linarith
    · refine ⟨wp_mem _ _, ?_⟩
      have h1 := Complex.abs_re_le_norm (wp r t)
      rw [wp_re, abs_neg, abs_of_pos (by linarith)] at h1
      linarith
  · calc A.card ≤ (J.image fun t => wp r t).card + 1 := Finset.card_insert_le _ _
      _ ≤ J.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = g + 1 := by rw [hJ, Finset.card_range]
  · unfold D
    rw [hdist, Finset.card_union_of_disjoint, Finset.card_image_of_injOn, hJ, Finset.card_range]
    · intro j _ j' _ h
      have h' : Real.sqrt (F j) = Real.sqrt (F j') := h
      have := (Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp h'
      exact hFinj j j' (by exact_mod_cast this)
    · rw [Finset.disjoint_left]
      intro t ht ht'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ht'
      have := hVle _ ht
      have := hFbig j
      linarith

/-! ### The sets of the lemma, and Step 5 -/

/-- **Lemma `qr:lem:exactk`, second sentence** (Steps 1 to 4; no input): for
`ε ∈ (0, 1/4]` and `k ≥ k(ε)` there is a set `Q* = Q ∪ A ⊂ ℤ[ω]` with exactly `k` distinct
distances, where `V_r ⊆ Q ⊆ V_{r+1}` (the points of `ℤ[ω]` in the disc `|z| ≤ r` with
`|Re z| ≤ (1 - ε) r`, and some further points of the disc `|z| ≤ r + 1`) and `A` consists of at
most `104 √(r+1) + 1` points outside the disc `|z| ≤ r + 1`. Moreover `r` can be taken at least
any given `r₁`, and `k < D(V_{r+1})`. -/
theorem exactK_structure {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (r₁ : ℕ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ (r : ℕ) (Q A : Finset ℂ), r₁ ≤ r ∧ 7 ≤ r ∧
      V ε r ⊆ Q ∧ Q ⊆ V ε ((r + 1 : ℕ) : ℝ) ∧
      (∀ z ∈ A, z ∈ triLattice ∧ (r : ℝ) + 1 < ‖z‖) ∧
      (A.card : ℝ) ≤ 104 * Real.sqrt ((r : ℝ) + 1) + 1 ∧
      D (Q ∪ A) = k ∧ k < D (V ε ((r + 1 : ℕ) : ℝ)) := by
  set m : ℕ := ⌈800 / ε⌉₊ with hm
  set r₀ : ℕ := 7 + r₁ + m ^ 2 with hr₀
  refine ⟨D (V ε r₀), fun k hk0 => ?_⟩
  have hr₀7 : 7 ≤ r₀ := le_trans (Nat.le_add_right 7 _) (Nat.le_add_right _ _)
  have hr₀1 : r₁ ≤ r₀ := le_trans (Nat.le_add_left r₁ 7) (Nat.le_add_right _ _)
  have hr₀m : m ^ 2 ≤ r₀ := Nat.le_add_left _ _
  have hr₀k : r₀ ≤ k + 4 := by have := le_D_V hε (show 4 ≤ r₀ by omega); omega
  set r : ℕ := Nat.findGreatest (fun r : ℕ => D (V ε (r : ℝ)) ≤ k) (k + 4) with hrdef
  have hrr₀ : r₀ ≤ r := Nat.le_findGreatest hr₀k hk0
  have hDr : D (V ε r) ≤ k :=
    Nat.findGreatest_spec (P := fun r : ℕ => D (V ε (r : ℝ)) ≤ k) hr₀k hk0
  have hr7 : 7 ≤ r := hr₀7.trans hrr₀
  have hrk : r < k + 4 := by have := le_D_V hε (show 4 ≤ r by omega); omega
  have hDr1 : k < D (V ε ((r + 1 : ℕ) : ℝ)) := by
    have := Nat.findGreatest_is_greatest (P := fun r : ℕ => D (V ε (r : ℝ)) ≤ k)
      (Nat.lt_succ_self r) (by omega : r + 1 ≤ k + 4)
    exact not_le.mp this
  obtain ⟨Q, hVQ, hQV, hDQ, hkQ⟩ := exists_Q hε hr7 hDr hDr1
  set g : ℕ := k - D Q with hgdef
  have hgk : (g : ℝ) = (k : ℝ) - D Q := by rw [hgdef, Nat.cast_sub hDQ]
  have hg : (g : ℝ) < 104 * Real.sqrt ((r : ℝ) + 1) := by rw [hgk]; linarith
  have hR0 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hsR0 : 0 ≤ Real.sqrt ((r : ℝ) + 1) := Real.sqrt_nonneg _
  have hsR2 : Real.sqrt ((r : ℝ) + 1) ^ 2 = (r : ℝ) + 1 := Real.sq_sqrt hR0.le
  have hsR1 : 1 ≤ Real.sqrt ((r : ℝ) + 1) := by rw [Real.one_le_sqrt]; linarith
  have hmR : (m : ℝ) ^ 2 ≤ (r : ℝ) + 1 := by
    have : ((m ^ 2 : ℕ) : ℝ) ≤ r := by exact_mod_cast hr₀m.trans hrr₀
    push_cast at this; linarith
  have h800 : 800 / ε ≤ (m : ℝ) := Nat.le_ceil _
  have hsq : 800 / ε ≤ Real.sqrt ((r : ℝ) + 1) := by
    apply Real.le_sqrt_of_sq_le
    exact (pow_le_pow_left₀ (by positivity) h800 2).trans hmR
  have hεs : 800 ≤ Real.sqrt ((r : ℝ) + 1) * ε := by rwa [div_le_iff₀ hε0] at hsq
  have hbig : 4 + 104 * Real.sqrt (3 * ((r : ℝ) + 1)) ≤ ε / 4 * ((r : ℝ) + 1) := by
    rw [Real.sqrt_mul (by norm_num) ((r : ℝ) + 1)]
    have hs3 := sqrt3_bounds
    have h1 : 800 * Real.sqrt ((r : ℝ) + 1) ≤ ε * ((r : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_right hεs hsR0
      nlinarith
    have h2 : Real.sqrt 3 * Real.sqrt ((r : ℝ) + 1) ≤ 1.8 * Real.sqrt ((r : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hs3.2.le hsR0
    linarith
  obtain ⟨A, hA1, hA2, hA3⟩ := gadget_paper hε0 hε hr7 hbig hVQ hQV hg
  refine ⟨r, Q, A, hr₀1.trans hrr₀, hr7, hVQ, hQV, hA1, ?_, by rw [hA3]; omega, hDr1⟩
  have : (A.card : ℝ) ≤ (g : ℝ) + 1 := by exact_mod_cast hA2
  linarith

set_option maxHeartbeats 1000000 in
/-- **Lemma `qr:lem:exactk`** in the form of the paper's proof (from Bernays's theorem): for
`ε ∈ (0, 1/4]`, `τ > 0` and all large `k`, the set `Q* = Q ∪ A` of `exactK_structure` has at
least `((1 - ε)² - τ) k √(log k) / c_△` points. (The paper has `1 - 2 ε^{3/2}` in place of
`(1 - ε)²`; see ISSUES.) -/
theorem exactK_paper (hB : BernaysTheorem) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) {τ : ℝ}
    (hτ : 0 < τ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ (r : ℕ) (Q A : Finset ℂ),
      V ε r ⊆ Q ∧ Q ⊆ V ε ((r + 1 : ℕ) : ℝ) ∧
      (∀ z ∈ A, z ∈ triLattice ∧ (r : ℝ) + 1 < ‖z‖) ∧
      (A.card : ℝ) ≤ 104 * Real.sqrt ((r : ℝ) + 1) + 1 ∧
      ((Q ∪ A : Finset ℂ) : Set ℂ) ⊆ triLattice ∧ D (Q ∪ A) = k ∧
      ((1 - ε) ^ 2 - τ) / cTri * (k * Real.sqrt (Real.log k)) ≤ (Q ∪ A).card := by
  have hc := cTri_pos
  have hs3 := sqrt3_bounds
  have hs0 : 0 < Real.sqrt 3 := by linarith
  have hpi := Real.pi_pos
  have hlat : ∀ (r : ℕ) (Q A : Finset ℂ), Q ⊆ V ε ((r + 1 : ℕ) : ℝ) →
      (∀ z ∈ A, z ∈ triLattice ∧ (r : ℝ) + 1 < ‖z‖) →
      ((Q ∪ A : Finset ℂ) : Set ℂ) ⊆ triLattice := by
    intro r Q A hQV hA z hz
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with h | h
    · exact (mem_V.mp (hQV h)).1
    · exact (hA z h).1
  set L : ℝ := ((1 - ε) ^ 2 - τ) / cTri with hLdef
  by_cases hL : L ≤ 0
  · obtain ⟨k₀, hk₀⟩ := exactK_structure hε0 hε 0
    refine ⟨k₀, fun k hk => ?_⟩
    obtain ⟨r, Q, A, -, -, hVQ, hQV, hA1, hA2, hD, -⟩ := hk₀ k hk
    refine ⟨r, Q, A, hVQ, hQV, hA1, hA2, hlat r Q A hQV hA1, hD, ?_⟩
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg hL (by positivity)) (Nat.cast_nonneg _)
  push Not at hL
  set G : ℝ := 2 * Real.pi / Real.sqrt 3 with hG
  have hG0 : 0 < G := by positivity
  set C₃ : ℝ := Real.pi / (2 * Real.sqrt 3) * cTri with hC₃
  have hLC : L * C₃ * 4 = G * ((1 - ε) ^ 2 - τ) := by
    rw [hLdef, hC₃, hG]; field_simp; ring
  set ε' : ℝ := G * τ / (8 * L) with hε'def
  have hε' : 0 < ε' := by rw [hε'def]; positivity
  have hkey : L * (C₃ + ε') * 4 = G * ((1 - ε) ^ 2 - τ / 2) := by
    rw [mul_add, add_mul, hLC, hε'def]; field_simp; ring
  obtain ⟨X₀, hX₀1, hX₀⟩ := normCount_le_of_tendsto hB hε'
  obtain ⟨k₀, hk₀⟩ := exactK_structure hε0 hε (⌈X₀⌉₊ + ⌈12 / τ⌉₊)
  refine ⟨max k₀ 2, fun k hk => ?_⟩
  have hk2 : 2 ≤ k := (le_max_right _ _).trans hk
  obtain ⟨r, Q, A, hr1, hr7, hVQ, hQV, hA1, hA2, hD, hDr1⟩ := hk₀ k ((le_max_left _ _).trans hk)
  refine ⟨r, Q, A, hVQ, hQV, hA1, hA2, hlat r Q A hQV hA1, hD, ?_⟩
  have hr7' : (7 : ℝ) ≤ r := by exact_mod_cast hr7
  have hr1' : ((⌈X₀⌉₊ : ℝ)) + (⌈12 / τ⌉₊ : ℝ) ≤ r := by exact_mod_cast hr1
  have hXr : X₀ ≤ r := by
    have h1 : X₀ ≤ (⌈X₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (0 : ℝ) ≤ (⌈12 / τ⌉₊ : ℝ) := Nat.cast_nonneg _
    linarith
  have hτr : 12 ≤ τ * r := by
    have h1 : 12 / τ ≤ (⌈12 / τ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (0 : ℝ) ≤ (⌈X₀⌉₊ : ℝ) := Nat.cast_nonneg _
    have h3 : 12 / τ ≤ r := by linarith
    rwa [div_le_iff₀ hτ, mul_comm] at h3
  set X : ℝ := 4 * ((r + 1 : ℕ) : ℝ) ^ 2 with hXdef
  have hXeq : X = 4 * ((r : ℝ) + 1) ^ 2 := by rw [hXdef]; push_cast; ring
  have hX : X₀ ≤ X := by rw [hXeq]; nlinarith
  have hcardV : G * ((1 - ε) * (r : ℝ) - 2) ^ 2 ≤ (V ε r).card := by
    have hρ : 2 ≤ (1 - ε) * (r : ℝ) := by nlinarith
    have := card_ge_of_disc_subset ω_im_pos ω_im_le (ρ := (1 - ε) * r) hρ (V ε r) (by
      intro z hz
      obtain ⟨hzL, hzn⟩ := hz
      exact Finset.mem_coe.mpr (mem_V.mpr ⟨hzL, hzn.trans (by nlinarith),
        (Complex.abs_re_le_norm z).trans hzn⟩))
    rw [ω_im] at this
    rw [hG, div_mul_eq_mul_div, div_le_iff₀ hs0]
    linarith
  have hQcard : ((V ε r).card : ℝ) ≤ (Q ∪ A).card := by
    exact_mod_cast Finset.card_le_card (hVQ.trans Finset.subset_union_left)
  have hNC : k < normCount triLattice X :=
    lt_of_lt_of_le hDr1 (D_le_normCount_tri (V_subset_latticeDisc ε ((r + 1 : ℕ) : ℝ)))
  have hX0 : 0 ≤ X := by rw [hXeq]; positivity
  have hkX : (k : ℝ) ≤ X := by
    have h1 := normCount_le_floor triLattice hX0
    have h2 : k ≤ ⌊X⌋₊ := by omega
    exact le_trans (by exact_mod_cast h2) (Nat.floor_le hX0)
  have hB' := hX₀ X hX
  have hk0' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlog : Real.sqrt (Real.log k) ≤ Real.sqrt (Real.log X) :=
    Real.sqrt_le_sqrt (Real.log_le_log hk0' hkX)
  have hkNC : (k : ℝ) ≤ normCount triLattice X := by exact_mod_cast hNC.le
  have hβ : ((1 - ε) ^ 2 - τ / 2) * ((r : ℝ) + 1) ^ 2 ≤ ((1 - ε) * (r : ℝ) - 2) ^ 2 := by
    have h1 : 12 * (r : ℝ) ≤ τ * r * r := mul_le_mul_of_nonneg_right hτr (by linarith)
    have h2 : 0 ≤ ε * (r : ℝ) := by positivity
    nlinarith [sq_nonneg ε, mul_nonneg hε0.le h2]
  calc L * (k * Real.sqrt (Real.log k))
      ≤ L * ((normCount triLattice X : ℝ) * Real.sqrt (Real.log X)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hkNC hlog (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) hL.le
    _ ≤ L * ((C₃ + ε') * X) := mul_le_mul_of_nonneg_left hB' hL.le
    _ = L * (C₃ + ε') * 4 * ((r : ℝ) + 1) ^ 2 := by rw [hXeq]; ring
    _ = G * (((1 - ε) ^ 2 - τ / 2) * ((r : ℝ) + 1) ^ 2) := by rw [hkey]; ring
    _ ≤ G * ((1 - ε) * (r : ℝ) - 2) ^ 2 := mul_le_mul_of_nonneg_left hβ hG0.le
    _ ≤ (V ε r).card := hcardV
    _ ≤ (Q ∪ A).card := hQcard

/-- `ExactKLattice` again, this time through the paper's Steps 1 to 5. -/
theorem exactKLattice_of_bernays_paper (hB : BernaysTheorem) : ExactKLattice := by
  intro η hη
  have hc := cTri_pos
  set ε : ℝ := min (1 / 4) (η * cTri / 4) with hεdef
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε : ε ≤ 1 / 4 := min_le_left _ _
  have hε2 : ε ≤ η * cTri / 4 := min_le_right _ _
  obtain ⟨k₀, hk₀⟩ := exactK_paper hB hε0 hε (τ := η * cTri / 2) (by positivity)
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨r, Q, A, -, -, -, -, hL, hD, hcard⟩ := hk₀ k hk
  refine ⟨Q ∪ A, hL, hD, le_trans ?_ hcard⟩
  have h1 : 1 / cTri - η ≤ ((1 - ε) ^ 2 - η * cTri / 2) / cTri := by
    rw [le_div_iff₀ hc]
    have : (1 / cTri - η) * cTri = 1 - η * cTri := by field_simp
    rw [this]; nlinarith [sq_nonneg ε]
  have h2 : (0 : ℝ) ≤ k * Real.sqrt (Real.log k) := by positivity
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 h2

/-
ISSUES (the paper's proof of Lemma `qr:lem:exactk` against this file).

No error was found in the paper's proof. Differences:

1. Step 1 uses "every point of the plane is within `1/√3` of `ℤ[ω]`". Here the constant is
   `0.67` (round the two coordinates, `exists_tri_near`); the conclusion of Step 1 is the paper's,
   for `ρ ≥ 3` and all Loeschian `m ≤ (2ρ - 2)²`.
2. Step 2 is the paper's, with the same constants: `s > R - 8`, `|u| < 4 √R`, the count
   `4 (a + 1)(b + 1) / π` with `a = 8`, `b = 8 √R`, and `36 (8 √R + 1) / π < 104 √R`
   (`card_far_le`; `π > 3.14` is used). The paper's coordinates `q = -s e + u i e` are
   `q ē = -s + u i`.
3. Step 3: instead of an enumeration of `ℤ[ω] \ V_{r₀}` and the chain `Q_0 ⊂ Q_1 ⊂ …`, the
   integer `r` is the largest with `D(V_r) ≤ k`, and `Q` is a set of largest size with
   `V_r ⊆ Q ⊆ V_{r+1}` and `D(Q) ≤ k`. This gives what Step 3 concludes:
   `V_r ⊆ Q ⊂ V_{r+1}` and `0 ≤ g = k - D(Q) < 104 √(r+1)`.
4. Step 4 is the paper's: `y = r + 2`, `w_t = -(r + 2) + t √3 i`, the bound
   `2R - (ε/4) R` for the distance from a real point `Y ≤ (1 + ε/4) R` to `Ω_R`, the conditions
   `ε R ≥ 4` (here a consequence of the next one) and `(ε/4) R ≥ 4 + 104 √(3R)`, and the new
   squared distances `(2r + 4)² + 3t²`. The threshold is `r₀ = 7 + (⌈800/ε⌉)²`.
5. Step 5: the number of points of `V_r` is bounded below by the number of lattice points in the
   disc of radius `(1 - ε) r ⊂ Ω_r`, so the factor is `(1 - ε)²` and not the paper's
   `1 - 2 ε^{3/2}` (which needs the area of the two caps and a count of lattice points in a
   convex region). Both tend to `1` as `ε → 0`, which is all the lemma uses.
6. "Unconditional" in the paper means: no hypothesis from the manuscripts of Price and Goel.
   The lemma uses Bernays's theorem (upper bound), which is the input `BernaysTheorem`;
   `exactK_structure` (the sets with exactly `k` distances) uses no input at all.
-/

end PartI

end ArithmeticRigidity
