/-
The stop rule of Section 15.4 of Price's manuscript (Hexagon 2612.03581v1) in the unrestricted
range.

"In the unrestricted range stop test 1 if it has removed at least `nL^{−0.02}` points. If this
happens take `U₀` all points so removed. By (15.8) the cost of comparisons on `U₀` in the range of
test 1 in either orientation is `O(n³LS^{−30})`. Full multiplicities `> n/S^{10⁶}` cost
`O(n³ log S)` by (15.3). This leaves comparisons with both multiplicities below `K_*`. By §10.9,
after omitting `O(n²L^{−0.1})` segments on rich lines of `P₀`, these comparisons cost
`O(n³L^{0.1})`. This contradicts Cauchy–Schwarz giving `≫ n³L^{0.42}` on the remaining
`≫ n²L^{−0.04}` segments of `U₀`. Hence this stop cannot occur." (Section 15.4)

THIS FILE (Claude):
* `stop_num`: the arithmetic of the contradiction.
* `card_sdiff_run_lt`: **the stop rule**. For a run of removals from `P₀` to `U` in the range
  `K₁ ≤ k_g ≤ up` of cost `κ ≤ K₀n²` per point, with the two consequences of Section 10.9 on `P₀`
  (at most `C₁n²t^{−10}` segments on lines with more than `B` points of `P₀`; at most
  `C₁n³t^{10}` comparisons of segments of `P₀` with first segment on no such line and both
  in-order multiplicities at most `K₁`), the bound `D(P) ≤ C_d n t^{−50}` on distances and
  `4 + 6 log(n/up) ≤ Yt`: if `t ≥ 1`, `4t⁴ ≤ n`, `4C₁ ≤ t⁶` and `4C_d(16K₀ + 16CY + C₁) < t^{32}`,
  then fewer than `n t^{−2}` points are removed. With `t = L^{1/100}` the segments of the removed
  set `U₀` off rich lines number `≥ n²/(2t⁴)`, Cauchy–Schwarz on their distances gives
  `≥ n³t^{42}/(4C_d)` comparisons among them, and the comparisons number at most
  `(16K₀ + 16CY + C₁)n³t^{10}`: at most `8κn` in the range of the run in each orientation, by
  (15.8) (`sum_sq_run_le`), at most `8Cn³(4 + 6 log(n/up))` above `up` in each orientation, by
  Guth and Katz, and the rest by Section 10.9.
-/
import ArithmeticRigidity.AssertionB.TestPhases

open Finset NumberField IsDedekindDomain

namespace ArithmeticRigidity.AssertionB

/-- **The arithmetic of the stop rule**: with `m ≥ nt^{−2}` removed points, `e ≥ m² − m − r`
segments off rich lines, `r ≤ C₁n²t^{−10}`, `e² ≤ Dc`, `D ≤ C_d n t^{−50}` and
`c ≤ 16κn + 16CYn³t + C₁n³t^{10}` comparisons, the conditions on `t` are contradictory. -/
theorem stop_num {n m e c r D Cd K₀ C Y Cb₁ t κ : ℝ} (hn : 0 < n) (ht : 1 ≤ t)
    (hm : n ≤ m * t ^ 2) (hmn : m ≤ n) (he : m ^ 2 - m - r ≤ e) (hr : r * t ^ 10 ≤ Cb₁ * n ^ 2)
    (hec : e ^ 2 ≤ D * c) (hD : D * t ^ 50 ≤ Cd * n) (hc0 : 0 ≤ c)
    (hc : c ≤ 2 * (8 * κ * n) + 2 * (8 * C * n ^ 3 * (Y * t)) + Cb₁ * n ^ 3 * t ^ 10)
    (hκ : 0 ≤ κ) (hκ' : κ ≤ K₀ * n ^ 2) (hC : 0 ≤ C) (hY : 0 ≤ Y) (hCd : 0 ≤ Cd)
    (hnt : 4 * t ^ 4 ≤ n) (hCbt : 4 * Cb₁ ≤ t ^ 6)
    (hX : 4 * Cd * (16 * K₀ + 16 * C * Y + Cb₁) < t ^ 32) : False := by
  have ht0 : 0 < t := by linarith
  have hn4 : 0 < n ^ 4 := by positivity
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 16 * K₀ + 16 * C * Y + Cb₁ := ⟨_, rfl⟩
  rw [← hXdef] at hX
  -- `c ≤ X n³ t^{10}`
  have ht10 : t ≤ t ^ 10 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 10 := pow_le_pow_right₀ ht (by norm_num)
  have h1t : (1 : ℝ) ≤ t ^ 10 := one_le_pow₀ ht
  have hcX : c ≤ X * n ^ 3 * t ^ 10 := by
    have a1 : 2 * (8 * κ * n) ≤ 16 * K₀ * n ^ 3 * t ^ 10 := by
      have b1 : κ * n ≤ K₀ * n ^ 2 * n := mul_le_mul_of_nonneg_right hκ' hn.le
      have b2 : K₀ * n ^ 3 ≤ K₀ * n ^ 3 * t ^ 10 := by
        have : 0 ≤ K₀ * n ^ 3 := by
          have : 0 ≤ K₀ := by
            have c1 : 0 * n ^ 2 ≤ K₀ * n ^ 2 := by rw [zero_mul]; exact hκ.trans hκ'
            exact le_of_mul_le_mul_right c1 (by positivity)
          positivity
        nlinarith
      have e1 : K₀ * n ^ 2 * n = K₀ * n ^ 3 := by ring
      linarith
    have a2 : 2 * (8 * C * n ^ 3 * (Y * t)) ≤ 16 * C * Y * n ^ 3 * t ^ 10 := by
      have b1 : 0 ≤ 16 * C * Y * n ^ 3 := by positivity
      have b2 : 16 * C * Y * n ^ 3 * t ≤ 16 * C * Y * n ^ 3 * t ^ 10 :=
        mul_le_mul_of_nonneg_left ht10 b1
      have e1 : 2 * (8 * C * n ^ 3 * (Y * t)) = 16 * C * Y * n ^ 3 * t := by ring
      linarith
    have e2 : X * n ^ 3 * t ^ 10 =
        16 * K₀ * n ^ 3 * t ^ 10 + 16 * C * Y * n ^ 3 * t ^ 10 + Cb₁ * n ^ 3 * t ^ 10 := by
      rw [hXdef]; ring
    linarith
  -- `e t⁴ ≥ n²/2`
  have h1 : n ^ 2 ≤ (m * t ^ 2) ^ 2 := pow_le_pow_left₀ hn.le hm 2
  have h2 : m * t ^ 4 ≤ n * t ^ 4 := mul_le_mul_of_nonneg_right hmn (by positivity)
  have h3 : n * t ^ 4 ≤ n ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_left hnt hn.le
    nlinarith
  have h4 : r * t ^ 4 ≤ n ^ 2 / 4 := by
    have h6 : 0 < t ^ 6 := by positivity
    have b1 : Cb₁ * n ^ 2 * 4 ≤ t ^ 6 * n ^ 2 := by
      have := mul_le_mul_of_nonneg_right hCbt (sq_nonneg n)
      linarith
    have b2 : r * t ^ 4 * t ^ 6 * 4 ≤ n ^ 2 * t ^ 6 := by
      have e1 : r * t ^ 4 * t ^ 6 = r * t ^ 10 := by ring
      rw [e1]
      linarith
    have b3 : (r * t ^ 4 * 4) * t ^ 6 ≤ n ^ 2 * t ^ 6 := by linarith
    have := le_of_mul_le_mul_right b3 h6
    linarith
  have h5 : n ^ 2 / 2 ≤ e * t ^ 4 := by
    have b1 : (m ^ 2 - m - r) * t ^ 4 ≤ e * t ^ 4 := mul_le_mul_of_nonneg_right he (by positivity)
    have e1 : (m ^ 2 - m - r) * t ^ 4 = (m * t ^ 2) ^ 2 - m * t ^ 4 - r * t ^ 4 := by ring
    rw [e1] at b1
    linarith
  -- `e² t⁸ ≥ n⁴/4`
  have h6 : n ^ 4 / 4 ≤ e ^ 2 * t ^ 8 := by
    have b1 := pow_le_pow_left₀ (by positivity) h5 2
    have e1 : (e * t ^ 4) ^ 2 = e ^ 2 * t ^ 8 := by ring
    have e2 : (n ^ 2 / 2) ^ 2 = n ^ 4 / 4 := by ring
    rw [e1, e2] at b1
    exact b1
  -- Cauchy–Schwarz on distances against the count of comparisons
  have h7 : e ^ 2 * t ^ 50 ≤ Cd * n * c := by
    calc e ^ 2 * t ^ 50 ≤ D * c * t ^ 50 := mul_le_mul_of_nonneg_right hec (by positivity)
      _ = D * t ^ 50 * c := by ring
      _ ≤ Cd * n * c := mul_le_mul_of_nonneg_right hD hc0
  have h8 : Cd * n * c ≤ Cd * n * (X * n ^ 3 * t ^ 10) :=
    mul_le_mul_of_nonneg_left hcX (by positivity)
  have h9 : n ^ 4 / 4 * t ^ 42 ≤ e ^ 2 * t ^ 50 := by
    have b1 := mul_le_mul_of_nonneg_right h6 (by positivity : (0 : ℝ) ≤ t ^ 42)
    have e1 : e ^ 2 * t ^ 8 * t ^ 42 = e ^ 2 * t ^ 50 := by ring
    linarith
  have h10 : n ^ 4 * (t ^ 10 * (t ^ 32 - 4 * Cd * X)) ≤ 0 := by
    have e1 : n ^ 4 * (t ^ 10 * (t ^ 32 - 4 * Cd * X)) =
        4 * (n ^ 4 / 4 * t ^ 42 - Cd * n * (X * n ^ 3 * t ^ 10)) := by ring
    rw [e1]
    linarith
  have h11 : 0 < n ^ 4 * (t ^ 10 * (t ^ 32 - 4 * Cd * X)) :=
    mul_pos hn4 (mul_pos (by positivity) (by linarith))
  linarith

variable {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K)

omit [NumberField K] in
/-- Comparisons between subsets are comparisons. -/
theorem cmp_subset_of_subset {E E' : Finset (K × K)} (h : E ⊆ E') :
    cmpBetween E E ⊆ cmpBetween E' E' := by
  intro q hq
  obtain ⟨h1, h2, hd⟩ := mem_cmpBetween.1 hq
  exact mem_cmpBetween.2 ⟨h h1, h h2, hd⟩

omit [NumberField K] in
/-- **The stop rule of Section 15.4.** For a run of removals from `P₀` to `U` in the range
`K₁ ≤ k_g ≤ up` of cost `κ ≤ K₀n²` per point, with the two consequences of Section 10.9 on `P₀`,
the bound on distances `D(P) ≤ C_d n t^{−50}` and `4 + 6 log(n/up) ≤ Yt`, fewer than `n t^{−2}`
points are removed, when `t ≥ 1`, `4t⁴ ≤ n`, `4C₁ ≤ t⁶` and `4C_d(16K₀ + 16CY + C₁) < t^{32}`. -/
theorem card_sdiff_run_lt {C K₁ up κ K₀ Y Cb₁ Cd t B : ℝ} (hC : 0 ≤ C)
    (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C) {P P₀ U : Finset K} (hP₀P : P₀ ⊆ P)
    (hrun : RunTo hK P₀ K₁ up κ P₀ U) (hκ : 0 ≤ κ) (hκ' : κ ≤ K₀ * (#P : ℝ) ^ 2)
    (hup : 2 ≤ up) (hlog : 4 + 6 * Real.log (#P / up) ≤ Y * t)
    (hrich : (#(P₀.offDiag.filter fun q => RichSeg P₀ B q) : ℝ) * t ^ 10 ≤ Cb₁ * (#P : ℝ) ^ 2)
    (hcmp : (#((cmpBetween P₀.offDiag P₀.offDiag).filter fun q =>
        ¬ RichSeg P₀ B q.1 ∧ (#(omatch hK P₀ 0 (omotion hK 0 q)) : ℝ) ≤ K₁ ∧
        (#(omatch hK P₀ 1 (omotion hK 1 q)) : ℝ) ≤ K₁) : ℝ) ≤ Cb₁ * (#P : ℝ) ^ 3 * t ^ 10)
    (hD : (D (P.image (algebraMap K ℂ)) : ℝ) * t ^ 50 ≤ Cd * #P)
    (hCd : 0 ≤ Cd) (hY : 0 ≤ Y) (ht : 1 ≤ t) (hnt : 4 * t ^ 4 ≤ #P) (hCbt : 4 * Cb₁ ≤ t ^ 6)
    (hX : 4 * Cd * (16 * K₀ + 16 * C * Y + Cb₁) < t ^ 32) :
    (#(P₀ \ U) : ℝ) * t ^ 2 < #P := by
  classical
  by_contra hcon'
  have hcon := not_lt.1 hcon'
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : Finset K, U₀ = P₀ \ U := ⟨_, rfl⟩
  rw [← hU₀] at hcon
  have hU₀P₀ : U₀ ⊆ P₀ := hU₀ ▸ sdiff_subset
  have hU₀P : U₀ ⊆ P := hU₀P₀.trans hP₀P
  obtain ⟨E, hEdef⟩ : ∃ E : Finset (K × K), E = U₀.offDiag.filter fun q => ¬ RichSeg P₀ B q :=
    ⟨_, rfl⟩
  have hEU : E ⊆ U₀.offDiag := hEdef ▸ filter_subset _ _
  have hEP : E ⊆ P.offDiag := hEU.trans (offDiag_mono hU₀P)
  have hE' : ∀ e ∈ E, e.1 ∈ U₀ ∧ e.2 ∈ U₀ ∧ e.1 ≠ e.2 := fun e he => mem_offDiag.1 (hEU he)
  have hn0 : (0 : ℝ) ≤ #P := Nat.cast_nonneg _
  have hU₀n : (#U₀ : ℝ) ≤ #P := by exact_mod_cast card_le_card hU₀P
  have hP₀n : (#P₀ : ℝ) ≤ #P := by exact_mod_cast card_le_card hP₀P
  -- the segments of `U₀` off rich lines
  have hEcard : (#U₀ : ℝ) ^ 2 - #U₀ - #(P₀.offDiag.filter fun q => RichSeg P₀ B q) ≤ #E := by
    have h1 : #(U₀.offDiag.filter fun q => RichSeg P₀ B q) + #E = #U₀.offDiag := by
      rw [hEdef]
      exact card_filter_add_card_filter_not _
    have h2 : #(U₀.offDiag.filter fun q => RichSeg P₀ B q) ≤
        #(P₀.offDiag.filter fun q => RichSeg P₀ B q) :=
      card_le_card (filter_subset_filter _ (offDiag_mono hU₀P₀))
    have h3 : #U₀.offDiag = #U₀ * #U₀ - #U₀ := offDiag_card U₀
    have h4 : #U₀ ≤ #U₀ * #U₀ := Nat.le_mul_self _
    have h5 : ((#U₀.offDiag : ℕ) : ℝ) = (#U₀ : ℝ) ^ 2 - #U₀ := by
      rw [h3, Nat.cast_sub h4, Nat.cast_mul, sq]
    have h6 : ((#(U₀.offDiag.filter fun q => RichSeg P₀ B q) : ℕ) : ℝ) + #E = #U₀.offDiag := by
      exact_mod_cast h1
    have h7 : ((#(U₀.offDiag.filter fun q => RichSeg P₀ B q) : ℕ) : ℝ) ≤
        #(P₀.offDiag.filter fun q => RichSeg P₀ B q) := by exact_mod_cast h2
    linarith
  -- comparisons in the range of the run: (15.8)
  have hS : ∀ ε : Fin 2, (#((cmpBetween E E).filter fun q =>
      InRange hK P₀ ε K₁ up (omotion hK ε q)) : ℝ) ≤ 8 * κ * #P := by
    intro ε
    obtain ⟨M, hM, hcnt⟩ := card_cmp_bad_le (hK := hK) hE' ε (InRange hK P₀ ε K₁ up)
    have h1 := sum_sq_run_le hrun hκ ε M fun g hg => (hM g hg).2
    rw [← hU₀] at h1
    calc _ ≤ _ := hcnt
      _ = ∑ g ∈ M, (#(omatch hK U₀ ε g) : ℝ) ^ 2 := by
          refine sum_congr rfl fun g _ => ?_
          rw [sq]
      _ ≤ 8 * κ * #U₀ := h1
      _ ≤ 8 * κ * #P := mul_le_mul_of_nonneg_left hU₀n (by positivity)
  -- comparisons with a multiplicity above the range: Guth and Katz
  have hT : ∀ ε : Fin 2, (#((cmpBetween E E).filter fun q =>
      up < (#(omatch hK P₀ ε (omotion hK ε q)) : ℝ)) : ℝ) ≤
        8 * C * (#P : ℝ) ^ 3 * (Y * t) := by
    intro ε
    obtain ⟨M, hM, hcnt⟩ := card_cmp_bad_le (hK := hK) hE' ε
      (fun g => up < (#(omatch hK P₀ ε g) : ℝ))
    have ht0 : (0 : ℝ) ≤ t := by linarith
    rcases M.eq_empty_or_nonempty with hM0 | ⟨g₀, hg₀⟩
    · rw [hM0, sum_empty] at hcnt
      have : 0 ≤ 8 * C * (#P : ℝ) ^ 3 * (Y * t) := by positivity
      linarith
    have hupP : up ≤ #P₀ := (hM g₀ hg₀).2.le.trans (by
      exact_mod_cast card_le_card (omatch_subset P₀ ε g₀))
    have h1 := sum_sq_omatch_le (hK := hK) hC hGK hup P₀ hupP ε M
      fun g hg => ⟨(hM g hg).1, (hM g hg).2.le⟩
    have h2 : ∑ g ∈ M, (#(omatch hK U₀ ε g) : ℝ) * #(omatch hK U₀ ε g) ≤
        ∑ g ∈ M, (#(omatch hK P₀ ε g) : ℝ) ^ 2 := by
      refine sum_le_sum fun g _ => ?_
      have : (#(omatch hK U₀ ε g) : ℝ) ≤ #(omatch hK P₀ ε g) := by
        exact_mod_cast card_le_card (omatch_mono hU₀P₀ ε g)
      rw [sq]
      exact mul_le_mul this this (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hup0 : 0 < up := by linarith
    have hq0 : 0 < (#P₀ : ℝ) / up := div_pos (by linarith) hup0
    have hlog0 : 0 ≤ Real.log (#P₀ / up) :=
      Real.log_nonneg (by rw [le_div_iff₀ hup0]; linarith)
    have hlog1 : Real.log (#P₀ / up) ≤ Real.log (#P / up) :=
      Real.log_le_log hq0 (div_le_div_of_nonneg_right hP₀n hup0.le)
    have h3 : 8 * C * (#P₀ : ℝ) ^ 3 * (4 + 6 * Real.log (#P₀ / up)) ≤
        8 * C * (#P : ℝ) ^ 3 * (Y * t) := by
      have a1 : (#P₀ : ℝ) ^ 3 ≤ (#P : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP₀n 3
      have a2 : 4 + 6 * Real.log (#P₀ / up) ≤ Y * t := by linarith
      have a3 : 0 ≤ 4 + 6 * Real.log (#P₀ / up) := by linarith
      calc 8 * C * (#P₀ : ℝ) ^ 3 * (4 + 6 * Real.log (#P₀ / up))
          ≤ 8 * C * (#P : ℝ) ^ 3 * (4 + 6 * Real.log (#P₀ / up)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a1 (by positivity)) a3
        _ ≤ 8 * C * (#P : ℝ) ^ 3 * (Y * t) :=
            mul_le_mul_of_nonneg_left a2 (by positivity)
    linarith
  -- every comparison of `E` is of one of these kinds, or of the kind of Section 10.9
  obtain ⟨SA, hSA⟩ : ∃ S, S = (cmpBetween E E).filter fun q =>
      InRange hK P₀ 0 K₁ up (omotion hK 0 q) := ⟨_, rfl⟩
  obtain ⟨SB, hSB⟩ : ∃ S, S = (cmpBetween E E).filter fun q =>
      InRange hK P₀ 1 K₁ up (omotion hK 1 q) := ⟨_, rfl⟩
  obtain ⟨TA, hTA⟩ : ∃ S, S = (cmpBetween E E).filter fun q =>
      up < (#(omatch hK P₀ 0 (omotion hK 0 q)) : ℝ) := ⟨_, rfl⟩
  obtain ⟨TB, hTB⟩ : ∃ S, S = (cmpBetween E E).filter fun q =>
      up < (#(omatch hK P₀ 1 (omotion hK 1 q)) : ℝ) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ S, S = (cmpBetween P₀.offDiag P₀.offDiag).filter fun q =>
      ¬ RichSeg P₀ B q.1 ∧ (#(omatch hK P₀ 0 (omotion hK 0 q)) : ℝ) ≤ K₁ ∧
        (#(omatch hK P₀ 1 (omotion hK 1 q)) : ℝ) ≤ K₁ := ⟨_, rfl⟩
  have hsub : cmpBetween E E ⊆ (SA ∪ SB) ∪ ((TA ∪ TB) ∪ R) := by
    intro q hq
    obtain ⟨hq1, hq2, hlen⟩ := mem_cmpBetween.1 hq
    have hne : q.1.1 ≠ q.1.2 := (hE' _ hq1).2.2
    have hk : ∀ ε : Fin 2, InRange hK P₀ ε K₁ up (omotion hK ε q) ∨
        up < (#(omatch hK P₀ ε (omotion hK ε q)) : ℝ) ∨
        (#(omatch hK P₀ ε (omotion hK ε q)) : ℝ) ≤ K₁ := by
      intro ε
      by_cases hup' : up < (#(omatch hK P₀ ε (omotion hK ε q)) : ℝ)
      · exact Or.inr (Or.inl hup')
      by_cases hK₁ : K₁ ≤ (#(omatch hK P₀ ε (omotion hK ε q)) : ℝ)
      · exact Or.inl ⟨norm_omotion ε hne hlen, hK₁, not_lt.1 hup'⟩
      · exact Or.inr (Or.inr (not_le.1 hK₁).le)
    rw [hSA, hSB, hTA, hTB, hR]
    simp only [mem_union, mem_filter]
    rcases hk 0 with h | h | h0
    · exact Or.inl (Or.inl ⟨hq, h⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨hq, h⟩))
    rcases hk 1 with h | h | h1
    · exact Or.inl (Or.inr ⟨hq, h⟩)
    · exact Or.inr (Or.inl (Or.inr ⟨hq, h⟩))
    have hEq1 : q.1 ∈ E := hq1
    rw [hEdef, mem_filter] at hEq1
    refine Or.inr (Or.inr ⟨mem_cmpBetween.2 ⟨?_, ?_, hlen⟩, hEq1.2, h0, h1⟩)
    · exact offDiag_mono hU₀P₀ (hEU hq1)
    · exact offDiag_mono hU₀P₀ (hEU hq2)
  have hcnt : (#(cmpBetween E E) : ℝ) ≤ #SA + #SB + #TA + #TB + #R := by
    have h := card_le_card hsub
    have u1 := card_union_le (SA ∪ SB) ((TA ∪ TB) ∪ R)
    have u2 := card_union_le SA SB
    have u3 := card_union_le (TA ∪ TB) R
    have u4 := card_union_le TA TB
    have : #(cmpBetween E E) ≤ #SA + #SB + #TA + #TB + #R := by omega
    exact_mod_cast this
  have hSA' := hS 0
  have hSB' := hS 1
  have hTA' := hT 0
  have hTB' := hT 1
  rw [← hSA] at hSA'
  rw [← hSB] at hSB'
  rw [← hTA] at hTA'
  rw [← hTB] at hTB'
  rw [← hR] at hcmp
  have hc : (#(cmpBetween E E) : ℝ) ≤
      2 * (8 * κ * #P) + 2 * (8 * C * (#P : ℝ) ^ 3 * (Y * t)) + Cb₁ * (#P : ℝ) ^ 3 * t ^ 10 := by
    linarith
  -- the rectangle bound: Cauchy–Schwarz on distances
  have hrect := sq_card_le_D_mul_cmp P hEP
  have hn : (0 : ℝ) < #P := by
    have : (0 : ℝ) < 4 * t ^ 4 := by positivity
    linarith
  exact stop_num hn ht hcon hU₀n hEcard hrich hrect hD (Nat.cast_nonneg _) hc hκ hκ' hC hY hCd
    hnt hCbt hX

end ArithmeticRigidity.AssertionB
