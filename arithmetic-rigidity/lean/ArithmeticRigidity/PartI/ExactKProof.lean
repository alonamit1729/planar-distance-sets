/-
Part I, Lemma `qr:lem:exactk` (Section `qr:sub:EF`): subsets of the triangular lattice with
exactly `k` distances and at least `(1/c_△ - o(1)) k √(log k)` points.

Result: `exactKConstruction_of_bernays : BernaysTheorem → ExactKConstruction`, and the stronger
`exactKLattice_of_bernays` (the sets lie in `ℤ[ω]`, as in the paper: `g^Λ_=`).

This file proves it by a shorter variant of the paper's argument (see the ISSUES block at the
end). The paper's own Steps 1 to 5, with its constants and with the description of the sets
in the second sentence of the lemma, are checked in `ExactKPaper.lean`.
-/
import ArithmeticRigidity.PartI.Lattice

namespace ArithmeticRigidity

namespace PartI

open Complex PartII

open Classical in
/-- `V_ρ = Ω_ρ ∩ ℤ[ω]`, `Ω_ρ = {|z| ≤ ρ, |Re z| ≤ (1 - ε) ρ}` (paper, proof of
`qr:lem:exactk`). -/
noncomputable def V (ε ρ : ℝ) : Finset ℂ :=
  (latticeDisc_tri_finite ρ).toFinset.filter fun z => |z.re| ≤ (1 - ε) * ρ

theorem mem_V {ε ρ : ℝ} {z : ℂ} :
    z ∈ V ε ρ ↔ z ∈ triLattice ∧ ‖z‖ ≤ ρ ∧ |z.re| ≤ (1 - ε) * ρ := by
  simp [V, latticeDisc, and_assoc]

theorem natCast_mem_triLattice (n : ℕ) : (n : ℂ) ∈ triLattice := ⟨n, 0, by simp⟩

/-- One of `d`, `ω d`, `ω² d` has real part at most `|d| / 2` in absolute value. -/
theorem exists_rot {d : ℂ} (hd : d ∈ triLattice) :
    ∃ d' ∈ triLattice, ‖d'‖ = ‖d‖ ∧ |d'.re| ≤ ‖d‖ / 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hn : ‖d‖ ^ 2 = d.re ^ 2 + d.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have key : ∀ x : ℝ, x ^ 2 ≤ (d.re ^ 2 + d.im ^ 2) / 4 → |x| ≤ ‖d‖ / 2 := by
    intro x hx
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [div_pow, hn]; linarith
  by_cases h : 3 * d.re ^ 2 ≤ d.im ^ 2
  · exact ⟨d, hd, rfl, key _ (by linarith)⟩
  · push Not at h
    have h4 : (d.im ^ 2) ^ 2 ≤ 3 * d.re ^ 2 * d.im ^ 2 :=
      by nlinarith [mul_le_mul_of_nonneg_right h.le (sq_nonneg d.im)]
    by_cases hab : d.re * d.im ≤ 0
    · refine ⟨ω * d, ω_mul_mem_triLattice hd, by rw [norm_mul, norm_ω, one_mul], key _ ?_⟩
      have hb : d.im ^ 2 ≤ Real.sqrt 3 * (-(d.re * d.im)) := by
        apply (pow_le_pow_iff_left₀ (sq_nonneg _)
          (mul_nonneg hs0 (by linarith)) two_ne_zero).mp
        have : (Real.sqrt 3 * (-(d.re * d.im))) ^ 2 = 3 * d.re ^ 2 * d.im ^ 2 := by
          rw [mul_pow, h3]; ring
        rw [this]; exact h4
      have e2 : (ω * d).re ^ 2
          = d.re ^ 2 / 4 + Real.sqrt 3 * (d.re * d.im) / 2 + 3 * d.im ^ 2 / 4 := by
        rw [mul_re, ω_re, ω_im]
        linear_combination (d.im ^ 2 / 4) * h3
      rw [e2]; linarith
    · push Not at hab
      refine ⟨ω * (ω * d), ω_mul_mem_triLattice (ω_mul_mem_triLattice hd),
        by rw [norm_mul, norm_mul, norm_ω, one_mul, one_mul], key _ ?_⟩
      have hb : d.im ^ 2 ≤ Real.sqrt 3 * (d.re * d.im) := by
        apply (pow_le_pow_iff_left₀ (sq_nonneg _)
          (mul_nonneg hs0 (by linarith)) two_ne_zero).mp
        have : (Real.sqrt 3 * (d.re * d.im)) ^ 2 = 3 * d.re ^ 2 * d.im ^ 2 := by
          rw [mul_pow, h3]; ring
        rw [this]; exact h4
      have e1 : (ω * (ω * d)).re = -d.re / 2 + Real.sqrt 3 / 2 * d.im := by
        rw [mul_re, mul_re, mul_im, ω_re, ω_im]
        linear_combination (-(d.re / 4)) * h3
      have e2 : (ω * (ω * d)).re ^ 2
          = d.re ^ 2 / 4 - Real.sqrt 3 * (d.re * d.im) / 2 + 3 * d.im ^ 2 / 4 := by
        rw [e1]
        linear_combination (d.im ^ 2 / 4) * h3
      rw [e2]; linarith

/-- Step 1 of the paper's proof (with `2ρ - 4` in place of `2ρ - 2`): every norm of a nonzero
lattice point up to `2ρ - 4` is a distance of `V_ρ`. -/
theorem step1 {ε ρ : ℝ} (hε : ε ≤ 1 / 4) (hρ : 4 ≤ ρ) {d : ℂ} (hd : d ∈ triLattice)
    (hd0 : d ≠ 0) (hdn : ‖d‖ ≤ 2 * ρ - 4) : ‖d‖ ∈ distSet (V ε ρ) := by
  obtain ⟨d', hd', hn, hre⟩ := exists_rot hd
  obtain ⟨z, hz, hwz⟩ := exists_lat_near ω_im_pos ω_im_le (-d' / 2)
  have hd'0 : d' ≠ 0 := by
    intro h; rw [h, norm_zero] at hn; exact hd0 (norm_eq_zero.mp hn.symm)
  set u : ℂ := -d' / 2 - z with hu
  have hure : |u.re| ≤ 2 := (Complex.abs_re_le_norm u).trans hwz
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

theorem V_mono {ε ρ ρ' : ℝ} (hε : ε ≤ 1) (h : ρ ≤ ρ') : V ε ρ ⊆ V ε ρ' := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := mem_V.mp hz
  exact mem_V.mpr ⟨h1, h2.trans h, h3.trans (mul_le_mul_of_nonneg_left h (by linarith))⟩

theorem V_subset_latticeDisc (ε ρ : ℝ) : (V ε ρ : Set ℂ) ⊆ latticeDisc triLattice ρ := by
  intro z hz
  obtain ⟨h1, h2, -⟩ := mem_V.mp (Finset.mem_coe.mp hz)
  exact ⟨h1, h2⟩

open Classical in
theorem normCount_le_floor (L : Set ℂ) {X : ℝ} (hX : 0 ≤ X) : normCount L X ≤ ⌊X⌋₊ + 1 := by
  rw [← card_normsUpTo L hX]
  unfold normsUpTo
  have h := Finset.card_le_card (Finset.filter_subset (fun n => n ∈ normSet L)
    (Finset.range (⌊X⌋₊ + 1)))
  rw [Finset.card_range] at h
  convert h

private lemma sq_diff_le {r : ℕ} (hr : 4 ≤ r) : (2 * r + 2) ^ 2 - (2 * r - 4) ^ 2 ≤ 24 * r := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 4 := ⟨r - 4, by omega⟩
  have h1 : 2 * (s + 4) - 4 = 2 * s + 4 := by omega
  have h2 : (2 * (s + 4) + 2) ^ 2 = (2 * s + 4) ^ 2 + (24 * s + 84) := by ring
  rw [h1, h2]; omega

/-- The step from `V_r` to `V_{r+1}` adds at most `24 r` distances: the new squared distances
are integers in `((2r - 4)², (2r + 2)²]`. (This replaces Steps 2 and 3 of the paper.) -/
theorem D_V_succ_le {ε : ℝ} (hε : ε ≤ 1 / 4) {r : ℕ} (hr : 4 ≤ r) :
    D (V ε ((r + 1 : ℕ) : ℝ)) ≤ D (V ε r) + 24 * r := by
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hsub : distSet (V ε ((r + 1 : ℕ) : ℝ)) ⊆ distSet (V ε r) ∪
      (Finset.Ioc ((2 * r - 4) ^ 2) ((2 * r + 2) ^ 2)).image (fun n : ℕ => Real.sqrt n) := by
    intro t ht
    obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_distSet.mp ht
    obtain ⟨hpL, hpn, -⟩ := mem_V.mp hp
    obtain ⟨hqL, hqn, -⟩ := mem_V.mp hq
    have hdL : p - q ∈ triLattice := sub_mem_triLattice p hpL q hqL
    have hd0 : p - q ≠ 0 := sub_ne_zero.mpr hpq
    obtain ⟨n, hn⟩ := integralNorms_tri p hpL q hqL
    rw [N_eq] at hn
    rw [dist_eq_norm]
    by_cases hle : ‖p - q‖ ≤ 2 * r - 4
    · exact Finset.mem_union_left _ (step1 hε hr' hdL hd0 hle)
    · push Not at hle
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩)
      · have : (((2 * r - 4) ^ 2 : ℕ) : ℝ) < n := by
          rw [← hn]
          push_cast [Nat.cast_sub (by omega : 4 ≤ 2 * r)]
          exact pow_lt_pow_left₀ hle (by linarith) two_ne_zero
        exact_mod_cast this
      · have : (n : ℝ) ≤ ((2 * r + 2) ^ 2 : ℕ) := by
          rw [← hn]
          push_cast
          have h1 : ‖p - q‖ ≤ 2 * r + 2 := by
            have := norm_sub_le p q
            push_cast at hpn hqn
            linarith
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        exact_mod_cast this
      · rw [← hn, Real.sqrt_sq (norm_nonneg _)]
  calc D (V ε ((r + 1 : ℕ) : ℝ)) ≤ (distSet (V ε r) ∪
        (Finset.Ioc ((2 * r - 4) ^ 2) ((2 * r + 2) ^ 2)).image
          (fun n : ℕ => Real.sqrt n)).card := Finset.card_le_card hsub
    _ ≤ D (V ε r) + ((Finset.Ioc ((2 * r - 4) ^ 2) ((2 * r + 2) ^ 2)).image
          (fun n : ℕ => Real.sqrt n)).card := Finset.card_union_le _ _
    _ ≤ D (V ε r) + (Finset.Ioc ((2 * r - 4) ^ 2) ((2 * r + 2) ^ 2)).card :=
        Nat.add_le_add_left Finset.card_image_le _
    _ ≤ D (V ε r) + 24 * r := by
        rw [Nat.card_Ioc]; exact Nat.add_le_add_left (sq_diff_le hr) _

/-- `D(V_r) ≥ 2r - 4`: the integers `1, …, 2r - 4` are distances. -/
theorem le_D_V {ε : ℝ} (hε : ε ≤ 1 / 4) {r : ℕ} (hr : 4 ≤ r) : 2 * r - 4 ≤ D (V ε r) := by
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hsub : (Finset.Icc 1 (2 * r - 4)).image (fun n : ℕ => (n : ℝ)) ⊆ distSet (V ε r) := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_Icc] at hn
    have h1 : ((n : ℕ) : ℝ) ≤ 2 * r - 4 := by
      have : ((n : ℕ) : ℝ) ≤ ((2 * r - 4 : ℕ) : ℝ) := by exact_mod_cast hn.2
      rwa [Nat.cast_sub (by omega), Nat.cast_mul] at this
    have := step1 (ε := ε) (ρ := r) hε hr' (natCast_mem_triLattice n)
      (by simp; omega) (by simpa using h1)
    simpa using this
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc] at this
  simpa [D] using this

/-! ### Step 4: the points outside the disc -/

/-- The point `w_{s,t} = -(r + 1 + s) + t √3 i = -(r + 1 + s) + t (1 + 2ω)`. -/
noncomputable def wpt (r s t : ℕ) : ℂ :=
  ((-(r + 1 + s : ℤ) + t : ℤ) : ℂ) + ((2 * t : ℤ) : ℂ) * ω

theorem wpt_mem (r s t : ℕ) : wpt r s t ∈ triLattice := ⟨_, _, rfl⟩

theorem wpt_re (r s t : ℕ) : (wpt r s t).re = -((r : ℝ) + 1 + s) := by
  simp [wpt, ω]; ring

theorem wpt_im (r s t : ℕ) : (wpt r s t).im = t * Real.sqrt 3 := by
  simp [wpt, ω]; ring

private lemma poly_ineq {ε r u : ℝ} (hε0 : 0 < ε) (hr : 0 < r) (hu : 0 ≤ u)
    (hu' : u ≤ ε * r / 8) :
    r ^ 2 + 2 * (r + u) * ((1 - ε) * r) + (r + u) ^ 2 ≤ (2 * r - ε * r / 4) ^ 2 := by
  have h1 : u * r ≤ ε * r / 8 * r := mul_le_mul_of_nonneg_right hu' hr.le
  have h2 : u * u ≤ (ε * r / 8) * (ε * r / 8) := mul_self_le_mul_self hu hu'
  have h3 : 0 ≤ ε * (u * r) := mul_nonneg hε0.le (mul_nonneg hu hr.le)
  nlinarith [mul_pos hε0 (mul_pos hr hr), sq_nonneg (ε * r)]

/-- A real point `c` just outside `Ω_r` is within `2r - εr/4` of every point of `Ω_r`. -/
theorem far_point {ε r c : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (hr : 0 < r) (hc : r ≤ |c|)
    (hc' : |c| ≤ r + ε * r / 8) {z : ℂ} (hzn : ‖z‖ ≤ r) (hzre : |z.re| ≤ (1 - ε) * r) :
    ‖z - (c : ℂ)‖ ≤ 2 * r - ε * r / 4 := by
  have h1 : -(c * z.re) ≤ |c| * ((1 - ε) * r) := by
    calc -(c * z.re) ≤ |c * z.re| := neg_le_abs _
      _ = |c| * |z.re| := abs_mul _ _
      _ ≤ |c| * ((1 - ε) * r) := mul_le_mul_of_nonneg_left hzre (abs_nonneg c)
  have h2 : z.re ^ 2 + z.im ^ 2 ≤ r ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg z) hzn 2
    rwa [Complex.sq_norm, Complex.normSq_apply, ← pow_two, ← pow_two] at this
  have h3 := poly_ineq hε0 hr (sub_nonneg.mpr hc) (by linarith : |c| - r ≤ ε * r / 8)
  have h4 : (r + (|c| - r)) = |c| := by ring
  rw [h4] at h3
  have h5 : |c| ^ 2 = c ^ 2 := sq_abs c
  have hpos : 0 ≤ 2 * r - ε * r / 4 := by nlinarith
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) hpos two_ne_zero).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
  nlinarith

/-- Step 4 of the paper's proof, with a two-parameter family of points `w_{s,t}`: from `V_r`
to a set with exactly `g` more distances, for every `g ≤ 24 r`. -/
theorem gadget {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) {r T : ℕ} (hT1 : 1 ≤ T) (hT : T ^ 2 ≤ r)
    (hT' : r < (T + 1) ^ 2) (hbig : 800 * (T : ℝ) ≤ ε * r) {g : ℕ} (hg : g ≤ 24 * r) :
    ∃ Q : Finset ℂ, V ε r ⊆ Q ∧ (Q : Set ℂ) ⊆ triLattice ∧ D Q = D (V ε r) + g := by
  classical
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 := sqrt3_bounds
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hTsq : (T : ℝ) ^ 2 ≤ r := by exact_mod_cast hT
  have hr0 : (0 : ℝ) < r := by nlinarith
  have hr3200 : 3200 * (T : ℝ) ≤ r := by nlinarith
  have hr4 : (4 : ℝ) ≤ r := by linarith
  -- the index set
  have hcard : g ≤ (Finset.range (96 * T) ×ˢ Finset.range T).card := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
    nlinarith
  obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hcard
  have hJ : ∀ j ∈ J, j.1 < 96 * T ∧ j.2 < T := by
    intro j hj
    have := hJsub hj
    simpa using this
  set y : ℂ := ((r + 1 : ℕ) : ℂ) with hy
  set A : Finset ℂ := insert y (J.image fun j => wpt r j.1 j.2) with hA
  set F : ℕ × ℕ → ℕ := fun j => (2 * r + 2 + j.1) ^ 2 + 3 * j.2 ^ 2 with hF
  have hyL : y ∈ triLattice := natCast_mem_triLattice _
  have hyre : y.re = (r : ℝ) + 1 := by simp [hy]
  have hyim : y.im = 0 := by simp [hy]
  -- distances that are already present
  have old : ∀ p q : ℂ, p ∈ triLattice → q ∈ triLattice → p ≠ q → ‖p - q‖ ≤ 2 * r - 4 →
      dist p q ∈ distSet (V ε r) := by
    intro p q hp hq hpq hn
    rw [dist_eq_norm]
    exact step1 hε hr4 (sub_mem_triLattice p hp q hq) (sub_ne_zero.mpr hpq) hn
  have hVy : ∀ z ∈ V ε r, z ≠ y ∧ ‖z - y‖ ≤ 2 * r - 4 := by
    intro z hz
    obtain ⟨-, hzn, hzre⟩ := mem_V.mp hz
    constructor
    · rintro rfl
      have : ‖y‖ = (r : ℝ) + 1 := by rw [hy, Complex.norm_natCast]; push_cast; ring
      linarith
    · have := far_point (c := (r : ℝ) + 1) hε0 hε hr0 (by rw [abs_of_pos (by linarith)]; linarith)
        (by rw [abs_of_pos (by linarith)]; nlinarith) hzn hzre
      have e : y = (((r : ℝ) + 1 : ℝ) : ℂ) := by rw [hy]; push_cast; ring
      rw [e]; linarith
  have hVw : ∀ z ∈ V ε r, ∀ j ∈ J, z ≠ wpt r j.1 j.2 ∧ ‖z - wpt r j.1 j.2‖ ≤ 2 * r - 4 := by
    intro z hz j hj
    obtain ⟨-, hzn, hzre⟩ := mem_V.mp hz
    obtain ⟨hj1, hj2⟩ := hJ j hj
    have hj1' : (j.1 : ℝ) < 96 * T := by exact_mod_cast hj1
    have hj2' : (j.2 : ℝ) < T := by exact_mod_cast hj2
    have hs0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
    have ht0 : (0 : ℝ) ≤ j.2 := Nat.cast_nonneg _
    constructor
    · rintro rfl
      have h1 := Complex.abs_re_le_norm (wpt r j.1 j.2)
      rw [wpt_re, abs_neg, abs_of_pos (by linarith)] at h1
      linarith
    · set c : ℝ := -((r : ℝ) + 1 + j.1) with hc
      have hcabs : |c| = (r : ℝ) + 1 + j.1 := by rw [hc, abs_neg, abs_of_pos (by linarith)]
      have h1 := far_point (c := c) hε0 hε hr0 (by rw [hcabs]; linarith)
        (by rw [hcabs]; linarith) hzn hzre
      have h2 : ‖(c : ℂ) - wpt r j.1 j.2‖ ≤ 2 * T := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp only [sub_re, ofReal_re, sub_im, ofReal_im, wpt_re, wpt_im]
        rw [hc, sub_self, abs_zero, zero_add, zero_sub, abs_neg,
          abs_of_nonneg (mul_nonneg ht0 (by linarith))]
        nlinarith
      have h3 : ‖z - wpt r j.1 j.2‖ ≤ ‖z - (c : ℂ)‖ + ‖(c : ℂ) - wpt r j.1 j.2‖ := by
        have := norm_add_le (z - (c : ℂ)) ((c : ℂ) - wpt r j.1 j.2)
        simpa using this
      linarith
  have hww : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → wpt r j.1 j.2 ≠ wpt r j'.1 j'.2 ∧
      ‖wpt r j.1 j.2 - wpt r j'.1 j'.2‖ ≤ 2 * r - 4 := by
    intro j hj j' hj' hne
    obtain ⟨hj1, hj2⟩ := hJ j hj
    obtain ⟨hj1', hj2'⟩ := hJ j' hj'
    have a1 : (j.1 : ℝ) < 96 * T := by exact_mod_cast hj1
    have a2 : (j.2 : ℝ) < T := by exact_mod_cast hj2
    have a3 : (j'.1 : ℝ) < 96 * T := by exact_mod_cast hj1'
    have a4 : (j'.2 : ℝ) < T := by exact_mod_cast hj2'
    have b1 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
    have b2 : (0 : ℝ) ≤ j.2 := Nat.cast_nonneg _
    have b3 : (0 : ℝ) ≤ j'.1 := Nat.cast_nonneg _
    have b4 : (0 : ℝ) ≤ j'.2 := Nat.cast_nonneg _
    constructor
    · intro h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      rw [wpt_re, wpt_re] at hre
      rw [wpt_im, wpt_im] at him
      have e1 : (j.1 : ℝ) = j'.1 := by linarith
      have e2 : (j.2 : ℝ) = j'.2 := by
        have := mul_right_cancel₀ (by linarith : Real.sqrt 3 ≠ 0) him
        exact this
      exact hne (Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2))
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [sub_re, sub_im, wpt_re, wpt_im]
      have h1 : |(-((r : ℝ) + 1 + j.1) - -((r : ℝ) + 1 + j'.1))| ≤ 96 * T := by
        rw [abs_le]; constructor <;> linarith
      have h2 : |(j.2 : ℝ) * Real.sqrt 3 - j'.2 * Real.sqrt 3| ≤ 2 * T := by
        rw [abs_le]; constructor <;> nlinarith
      linarith
  have hyw : ∀ j ∈ J, y ≠ wpt r j.1 j.2 ∧ dist y (wpt r j.1 j.2) = Real.sqrt (F j) := by
    intro j hj
    constructor
    · intro h
      have hre := congrArg Complex.re h
      rw [wpt_re, hyre] at hre
      have b1 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
      linarith
    · rw [dist_eq_norm]
      have : ‖y - wpt r j.1 j.2‖ ^ 2 = (F j : ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [sub_re, sub_im, wpt_re, wpt_im, hyre, hyim, hF]
        push_cast
        linear_combination ((j.2 : ℝ) ^ 2) * h3
      rw [← this, Real.sqrt_sq (norm_nonneg _)]
  -- `F` is injective on the index set and its values are new
  have hFinj : ∀ j ∈ J, ∀ j' ∈ J, F j = F j' → j = j' := by
    have aux : ∀ j ∈ J, ∀ j' ∈ J, j.1 < j'.1 → F j < F j' := by
      intro j hj j' hj' hlt
      obtain ⟨-, hj2⟩ := hJ j hj
      have h1 : (2 * r + 2 + j.1 + 1) ^ 2 ≤ (2 * r + 2 + j'.1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have h2 : j.2 ^ 2 < T ^ 2 := Nat.pow_lt_pow_left hj2 two_ne_zero
      simp only [hF]
      nlinarith
    intro j hj j' hj' h
    have e1 : j.1 = j'.1 := by
      rcases Nat.lt_trichotomy j.1 j'.1 with h1 | h1 | h1
      · exact absurd h (aux j hj j' hj' h1).ne
      · exact h1
      · exact absurd h.symm (aux j' hj' j hj h1).ne
    have e2 : j.2 = j'.2 := by
      simp only [hF, e1] at h
      have : j.2 ^ 2 = j'.2 ^ 2 := by omega
      exact Nat.pow_left_injective two_ne_zero this
    exact Prod.ext e1 e2
  have hFbig : ∀ j : ℕ × ℕ, 2 * (r : ℝ) < Real.sqrt (F j) := by
    intro j
    rw [Real.lt_sqrt (by positivity)]
    have : ((2 * r) ^ 2 : ℕ) < F j := by
      have h1 : (2 * r) ^ 2 < (2 * r + 2 + j.1) ^ 2 :=
        Nat.pow_lt_pow_left (by omega) two_ne_zero
      simp only [hF]; omega
    have : (((2 * r) ^ 2 : ℕ) : ℝ) < F j := by exact_mod_cast this
    simpa using this
  have hVle : ∀ t ∈ distSet (V ε r), t ≤ 2 * (r : ℝ) := by
    intro t ht
    obtain ⟨p, hp, q, hq, -, rfl⟩ := mem_distSet.mp ht
    rw [dist_eq_norm]
    have := norm_sub_le p q
    have := (mem_V.mp hp).2.1
    have := (mem_V.mp hq).2.1
    linarith
  -- the distance set of the new set
  have hdist : distSet (V ε r ∪ A) = distSet (V ε r) ∪ J.image (fun j => Real.sqrt (F j)) := by
    have hVL : ∀ z ∈ V ε r, z ∈ triLattice := fun z hz => (mem_V.mp hz).1
    have symm_old : ∀ p q : ℂ, p ∈ triLattice → q ∈ triLattice → q ≠ p → ‖q - p‖ ≤ 2 * r - 4 →
        dist p q ∈ distSet (V ε r) := by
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
      · exact Or.inl (old p _ (hVL p hp) (wpt_mem _ _ _) hpq (hVw p hp j' hj').2)
      · exact Or.inl (symm_old _ q hyL (hVL q hq) (hVy q hq).1 (hVy q hq).2)
      · exact absurd rfl hpq
      · exact Or.inr (Finset.mem_image.mpr ⟨j', hj', (hyw j' hj').2.symm⟩)
      · exact Or.inl (symm_old _ q (wpt_mem _ _ _) (hVL q hq) (hVw q hq j hj).1
          (hVw q hq j hj).2)
      · exact Or.inr (Finset.mem_image.mpr ⟨j, hj, by rw [dist_comm]; exact (hyw j hj).2.symm⟩)
      · have hne : j ≠ j' := by rintro rfl; exact hpq rfl
        exact Or.inl (old _ _ (wpt_mem _ _ _) (wpt_mem _ _ _) hpq (hww j hj j' hj' hne).2)
    · intro ht
      rcases Finset.mem_union.mp ht with ht | ht
      · obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_distSet.mp ht
        exact mem_distSet.mpr ⟨p, Finset.mem_union_left _ hp, q, Finset.mem_union_left _ hq,
          hpq, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
        refine mem_distSet.mpr ⟨y, Finset.mem_union_right _ (Finset.mem_insert_self _ _),
          wpt r j.1 j.2, Finset.mem_union_right _ (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨j, hj, rfl⟩)), (hyw j hj).1, (hyw j hj).2⟩
  refine ⟨V ε r ∪ A, Finset.subset_union_left, ?_, ?_⟩
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_union, hA, Finset.mem_insert, Finset.mem_image] at hz
    rcases hz with hz | rfl | ⟨j, -, rfl⟩
    · exact (mem_V.mp hz).1
    · exact hyL
    · exact wpt_mem _ _ _
  · unfold D
    rw [hdist, Finset.card_union_of_disjoint, Finset.card_image_of_injOn, hJcard]
    · intro j hj j' hj' h
      have h' : Real.sqrt (F j) = Real.sqrt (F j') := h
      have := (Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp h'
      exact hFinj j hj j' hj' (by exact_mod_cast this)
    · rw [Finset.disjoint_left]
      intro t ht ht'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ht'
      have := hVle _ ht
      have := hFbig j
      linarith

/-! ### Step 5 and the lemma -/

/-- Lemma `qr:lem:exactk` in the form of the paper: the sets are subsets of `ℤ[ω]`
(the function `g^Λ_=`). -/
def ExactKLattice : Prop :=
  ∀ η : ℝ, 0 < η → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ Q : Finset ℂ, (Q : Set ℂ) ⊆ triLattice ∧
    D Q = k ∧ (1 / cTri - η) * k * Real.sqrt (Real.log k) ≤ Q.card

theorem exactKLattice_imp (h : ExactKLattice) : ExactKConstruction := by
  intro η hη
  obtain ⟨k₀, hk₀⟩ := h η hη
  exact ⟨k₀, fun k hk => by obtain ⟨Q, -, h1, h2⟩ := hk₀ k hk; exact ⟨Q, h1, h2⟩⟩

set_option maxHeartbeats 1000000 in
private theorem exactK_core (hB : BernaysTheorem) {η : ℝ} (hη : 0 < η) (hη1 : η * cTri < 1) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ Q : Finset ℂ, (Q : Set ℂ) ⊆ triLattice ∧
      D Q = k ∧ (1 / cTri - η) * k * Real.sqrt (Real.log k) ≤ Q.card := by
  have hc := cTri_pos
  have hs3 := sqrt3_bounds
  have hs0 : 0 < Real.sqrt 3 := by linarith
  have hpi := Real.pi_pos
  set L : ℝ := 1 / cTri - η with hLdef
  have hL : 0 < L := by rw [hLdef, sub_pos, lt_div_iff₀ hc]; exact hη1
  set a : ℝ := 1 - η * cTri with hadef
  set G : ℝ := 2 * Real.pi / Real.sqrt 3 with hG
  have hG0 : 0 < G := by positivity
  set C₃ : ℝ := Real.pi / (2 * Real.sqrt 3) * cTri with hC₃
  have hLC : L * C₃ * 4 = G * a := by
    rw [hLdef, hC₃, hG, hadef]; field_simp; ring
  set ε : ℝ := (1 - a) / 8 with hεdef
  have hε0 : 0 < ε := by rw [hεdef, hadef]; nlinarith
  have hε : ε ≤ 1 / 4 := by rw [hεdef, hadef]; nlinarith
  set ε' : ℝ := G * (1 - a) / (8 * L) with hε'def
  have hε' : 0 < ε' := by
    rw [hε'def]; apply div_pos _ (by positivity)
    exact mul_pos hG0 (by rw [hadef]; nlinarith)
  have hkey : L * (C₃ + ε') * 4 ≤ G * (1 - 2 * ε) ^ 2 := by
    have e : L * (C₃ + ε') * 4 = G * a + G * (1 - a) / 2 := by
      rw [mul_add, add_mul, hLC, hε'def]; field_simp; ring
    rw [e]
    have : G * a + G * (1 - a) / 2 = G * (1 - 4 * ε) := by rw [hεdef]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ε]) hG0.le
  obtain ⟨X₀, hX₀1, hX₀⟩ := normCount_le_of_tendsto hB hε'
  set m : ℕ := ⌈800 / ε⌉₊ with hm
  set r₀ : ℕ := 4 + ⌈3 / ε⌉₊ + ⌈X₀⌉₊ + m ^ 2 with hr₀
  refine ⟨max (D (V ε r₀)) 2, fun k hk => ?_⟩
  have hk0 : D (V ε r₀) ≤ k := (le_max_left _ _).trans hk
  have hk2 : 2 ≤ k := (le_max_right _ _).trans hk
  have hr₀4 : 4 ≤ r₀ :=
    le_trans (le_trans (Nat.le_add_right 4 _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have hr₀k : r₀ ≤ k + 4 := by have := le_D_V hε hr₀4; omega
  set r : ℕ := Nat.findGreatest (fun r : ℕ => D (V ε (r : ℝ)) ≤ k) (k + 4) with hrdef
  have hrr₀ : r₀ ≤ r := Nat.le_findGreatest hr₀k hk0
  have hDr : D (V ε r) ≤ k :=
    Nat.findGreatest_spec (P := fun r : ℕ => D (V ε (r : ℝ)) ≤ k) hr₀k hk0
  have hr4 : 4 ≤ r := hr₀4.trans hrr₀
  have hrk : r < k + 4 := by have := le_D_V hε hr4; omega
  have hDr1 : k < D (V ε ((r + 1 : ℕ) : ℝ)) := by
    have := Nat.findGreatest_is_greatest (P := fun r : ℕ => D (V ε (r : ℝ)) ≤ k)
      (Nat.lt_succ_self r) (by omega : r + 1 ≤ k + 4)
    exact not_le.mp this
  have hinc := D_V_succ_le hε hr4
  set g : ℕ := k - D (V ε r) with hgdef
  have hg : g ≤ 24 * r := by omega
  set T : ℕ := Nat.sqrt r with hTdef
  have hT : T ^ 2 ≤ r := Nat.sqrt_le' r
  have hT' : r < (T + 1) ^ 2 := Nat.lt_succ_sqrt' r
  have hmT : m ≤ T := Nat.le_sqrt'.mpr (le_trans (Nat.le_add_left _ _) hrr₀)
  have hT800 : 800 ≤ (T : ℝ) * ε := by
    have h1 : 800 / ε ≤ (m : ℝ) := Nat.le_ceil _
    have h2 : 800 / ε ≤ (T : ℝ) := h1.trans (by exact_mod_cast hmT)
    rwa [div_le_iff₀ hε0] at h2
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hTpos : (0 : ℝ) < T := by
    by_contra h
    have h0 : (T : ℝ) ≤ 0 := not_lt.mp h
    nlinarith
  have hT1 : 1 ≤ T := by
    have : 0 < T := by exact_mod_cast hTpos
    exact this
  have hTsq : (T : ℝ) ^ 2 ≤ r := by exact_mod_cast hT
  have hbig : 800 * (T : ℝ) ≤ ε * r := by nlinarith
  obtain ⟨Q, hVQ, hQL, hDQ⟩ := gadget hε0 hε hT1 hT hT' hbig hg
  refine ⟨Q, hQL, by rw [hDQ]; omega, ?_⟩
  have hrR : (r₀ : ℝ) ≤ r := by exact_mod_cast hrr₀
  have hr4' : (4 : ℝ) ≤ r := by exact_mod_cast hr4
  have h3ε : 3 ≤ ε * r := by
    have h1 : 3 / ε ≤ (⌈3 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈3 / ε⌉₊ : ℝ) ≤ r₀ := by
      rw [hr₀]; push_cast
      have : (0 : ℝ) ≤ ⌈X₀⌉₊ := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ (m : ℝ) ^ 2 := by positivity
      linarith
    have h3 := h1.trans (h2.trans hrR)
    rwa [div_le_iff₀ hε0, mul_comm] at h3
  set X : ℝ := 4 * ((r + 1 : ℕ) : ℝ) ^ 2 with hXdef
  have hXr : X = 4 * ((r : ℝ) + 1) ^ 2 := by rw [hXdef]; push_cast; ring
  have hX : X₀ ≤ X := by
    have h1 : X₀ ≤ (⌈X₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈X₀⌉₊ : ℝ) ≤ r₀ := by
      rw [hr₀]; push_cast
      have : (0 : ℝ) ≤ ⌈3 / ε⌉₊ := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ (m : ℝ) ^ 2 := by positivity
      linarith
    rw [hXr]; nlinarith
  have hcardV : G * ((1 - 2 * ε) * ((r : ℝ) + 1)) ^ 2 ≤ (V ε r).card := by
    have hρ : 2 ≤ (1 - ε) * (r : ℝ) := by nlinarith
    have := card_ge_of_disc_subset ω_im_pos ω_im_le (ρ := (1 - ε) * r) hρ (V ε r) (by
      intro z hz
      obtain ⟨hzL, hzn⟩ := hz
      exact Finset.mem_coe.mpr (mem_V.mpr ⟨hzL, hzn.trans (by nlinarith),
        (Complex.abs_re_le_norm z).trans hzn⟩))
    rw [ω_im] at this
    have h1 : (1 - 2 * ε) * ((r : ℝ) + 1) ≤ (1 - ε) * r - 2 := by nlinarith
    have h2 : ((1 - 2 * ε) * ((r : ℝ) + 1)) ^ 2 ≤ ((1 - ε) * r - 2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) h1 2
    rw [hG, div_mul_eq_mul_div, div_le_iff₀ hs0]
    nlinarith [mul_le_mul_of_nonneg_left h2 hpi.le]
  have hQcard : ((V ε r).card : ℝ) ≤ Q.card := by exact_mod_cast Finset.card_le_card hVQ
  have hNC : k < normCount triLattice X :=
    lt_of_lt_of_le hDr1 (D_le_normCount_tri (V_subset_latticeDisc ε ((r + 1 : ℕ) : ℝ)))
  have hX0 : 0 ≤ X := by rw [hXr]; positivity
  have hkX : (k : ℝ) ≤ X := by
    have h1 := normCount_le_floor triLattice hX0
    have h2 : k ≤ ⌊X⌋₊ := by omega
    exact le_trans (by exact_mod_cast h2) (Nat.floor_le hX0)
  have hB' := hX₀ X hX
  have hk0' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlog : Real.sqrt (Real.log k) ≤ Real.sqrt (Real.log X) :=
    Real.sqrt_le_sqrt (Real.log_le_log hk0' hkX)
  have hkNC : (k : ℝ) ≤ normCount triLattice X := by exact_mod_cast hNC.le
  calc L * k * Real.sqrt (Real.log k)
      ≤ L * ((normCount triLattice X : ℝ) * Real.sqrt (Real.log X)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hkNC hlog (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) hL.le
    _ ≤ L * ((C₃ + ε') * X) := mul_le_mul_of_nonneg_left hB' hL.le
    _ = L * (C₃ + ε') * 4 * ((r : ℝ) + 1) ^ 2 := by rw [hXr]; ring
    _ ≤ G * (1 - 2 * ε) ^ 2 * ((r : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hkey (by positivity)
    _ = G * ((1 - 2 * ε) * ((r : ℝ) + 1)) ^ 2 := by ring
    _ ≤ (V ε r).card := hcardV
    _ ≤ Q.card := hQcard

/-- **Lemma `qr:lem:exactk`** (from Bernays's theorem): for every `η > 0` and all large `k`
there is a subset of `ℤ[ω]` with exactly `k` distinct distances and at least
`(1/c_△ - η) k √(log k)` points. -/
theorem exactKLattice_of_bernays (hB : BernaysTheorem) : ExactKLattice := by
  intro η hη
  have hc := cTri_pos
  set η' : ℝ := min η (1 / (2 * cTri)) with hη'
  have h1 : 0 < η' := lt_min hη (by positivity)
  have h2 : η' * cTri < 1 := by
    have : η' * cTri ≤ 1 / (2 * cTri) * cTri := mul_le_mul_of_nonneg_right (min_le_right _ _) hc.le
    have e : 1 / (2 * cTri) * cTri = 1 / 2 := by field_simp
    linarith
  obtain ⟨k₀, hk₀⟩ := exactK_core hB h1 h2
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨Q, hQL, hDQ, hQ⟩ := hk₀ k hk
  refine ⟨Q, hQL, hDQ, le_trans ?_ hQ⟩
  have h3 : 1 / cTri - η ≤ 1 / cTri - η' := by linarith [min_le_left η (1 / (2 * cTri))]
  have h4 : (0 : ℝ) ≤ k * Real.sqrt (Real.log k) := by positivity
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 h4

/-- The input `ExactKConstruction` of `Inputs.lean`, from Bernays's theorem. -/
theorem exactKConstruction_of_bernays (hB : BernaysTheorem) : ExactKConstruction :=
  exactKLattice_imp (exactKLattice_of_bernays hB)

/-
ISSUES (comparison with the paper's proof of Lemma `qr:lem:exactk`).

1. The lemma is not unconditional in the sense of a Lean proof: its Step 5 uses Bernays's
   theorem (with the constant `C₃ = (π/(2√3)) c_△`), which is the hypothesis `BernaysTheorem`
   here. Only the upper bound for `B(x)` is used.
2. Step 1 is proved with the covering radius `2` in place of `1/√3` (so "every Loeschian number
   up to `(2ρ - 4)²` occurs in `V_ρ`", for `ρ ≥ 4`).
3. Steps 2 and 3 of the paper (points added one at a time, each adding at most `104 √R`
   distances, by a count of lattice points in a rectangle) are not used in this file; they are
   formalized in `ExactKPaper.lean`. Here the chain is `V_r`, `r = r₀, r₀ + 1, …`, and one step adds at most `24 r` distances
   (`D_V_succ_le`), because the new squared distances are integers in `((2r-4)², (2r+2)²]`.
4. Step 4 is changed accordingly: the missing `g ≤ 24 r` distances are supplied by the point
   `y = r + 1` and `g` points `w_{s,t} = -(r + 1 + s) + t √3 i` with `s < 96 T`, `t < T`,
   `T = ⌊√r⌋`, whose squared distances to `y`, `(2r + 2 + s)² + 3t²`, are distinct and larger than
   `(2r)²`; all other new distances are at most `2r - 4` and occur in `V_r` (`gadget`).
   The estimate for a point of the real axis near `Ω_r` is that of the paper (`far_point`).
5. Step 5: `|V_r|` is bounded below by the number of lattice points in the disc of radius
   `(1 - ε) r`, which is contained in `Ω_r`; this loses the factor `(1 - ε)²` instead of
   `1 - 2 ε^{3/2}`, which is immaterial.
6. `ExactKConstruction` (`Inputs.lean`) is the statement for `g_=`; the paper's lemma is for
   `g^Λ_=` (subsets of the lattice), which is `ExactKLattice` here and is what is proved.
   For `k = 0, 1` the expression `k √(log k)` is `0` in Lean; this does not matter, the
   statement is for large `k`.
-/

end PartI

end ArithmeticRigidity
