/-
Part II: the Brunn–Minkowski inequality in the plane, for compact sets
(`BrunnMinkowskiPlane` of `NormKneser.lean`, the classical input of Lemma `ds:lem:Linf`).

Mathlib (v4.37.1) has neither Brunn–Minkowski nor Prékopa–Leindler. This file proves the
inequality `√|A| + √|B| ≤ √|A + B|` for nonempty compact `A, B ⊆ ℂ` from scratch, by the
elementary proof of Hadwiger and Ohmann (Math. Z. 66 (1956)):

1. for two boxes it is `(√(p₀p₁) + √(q₀q₁))² ≤ (p₀ + q₀)(p₁ + q₁)` (`bm_single`);
2. for two finite unions of boxes that are pairwise separated by coordinate lines, by induction
   on the total number of boxes: a line `x_i = t` that separates two boxes of `A` cuts `A` into
   two parts with fewer boxes; `B` is cut by a parallel line `x_i = s` in the same ratio of areas
   (intermediate value theorem); the two sums `A⁻ + B⁻`, `A⁺ + B⁺` lie on different sides of the
   line `x_i = t + s` (`bm_step`, `bm_list`, `bm_boxes`);
3. a compact set is covered by the grid cubes of side `1/m` that meet it; their union lies in the
   closed `1/m`-neighbourhood, and the measure of the closed `2/m`-neighbourhood of `A + B` tends
   to the measure of `A + B` (`bm_pi`, in `Fin 2 → ℝ` with the sup metric);
4. `ℂ ≃ Fin 2 → ℝ` preserves measure and sums (`brunnMinkowski_complex`).

Results: `BM.brunnMinkowskiPlane_proof : BrunnMinkowskiPlane` and, with `lem_Linf_of_BM`,
`BM.lem_Linf_proved` (Lemma `ds:lem:Linf`, first inequality, with no `sorry`). No `sorry` here.
-/
import ArithmeticRigidity.PartII.NormKneser

namespace ArithmeticRigidity

namespace PartII

namespace BM

open MeasureTheory Set

open scoped Pointwise

/-! ## Boxes -/

/-- The plane as `Fin 2 → ℝ` (sup metric, product Lebesgue measure). -/
abbrev Pt := Fin 2 → ℝ

/-- A box, given by its lower and upper corner. -/
abbrev Box := Pt × Pt

def bset (P : Box) : Set Pt := Icc P.1 P.2

def wd (P : Box) (i : Fin 2) : ℝ := P.2 i - P.1 i

def area (P : Box) : ℝ := wd P 0 * wd P 1

def Nondeg (P : Box) : Prop := ∀ i, P.1 i < P.2 i

/-- Two boxes are separated by a coordinate line. -/
def Sep (P Q : Box) : Prop := ∃ i, P.2 i ≤ Q.1 i ∨ Q.2 i ≤ P.1 i

def U (l : List Box) : Set Pt := ⋃ P ∈ l, bset P

def tot (l : List Box) : ℝ := (l.map area).sum

def Good (l : List Box) : Prop := (∀ P ∈ l, Nondeg P) ∧ l.Pairwise Sep

/-- The other coordinate. -/
def oth (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

theorem oth_ne (i : Fin 2) : oth i ≠ i := by fin_cases i <;> simp [oth]

theorem area_eq (P : Box) (i : Fin 2) : area P = wd P i * wd P (oth i) := by
  fin_cases i
  · simp [area, oth]
  · simp [area, oth]; ring

theorem area_pos {P : Box} (h : Nondeg P) : 0 < area P := by
  unfold area wd
  exact mul_pos (sub_pos.mpr (h 0)) (sub_pos.mpr (h 1))

theorem tot_nil : tot [] = 0 := rfl

theorem tot_cons (P : Box) (l : List Box) : tot (P :: l) = area P + tot l := by
  simp [tot]

theorem tot_nonneg {l : List Box} (h : ∀ P ∈ l, Nondeg P) : 0 ≤ tot l := by
  induction l with
  | nil => simp [tot]
  | cons P l ih =>
    rw [tot_cons]
    have := area_pos (h P (by simp))
    have := ih fun Q hQ => h Q (by simp [hQ])
    linarith

theorem tot_pos {l : List Box} (h : ∀ P ∈ l, Nondeg P) (hne : l ≠ []) : 0 < tot l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons P l =>
    rw [tot_cons]
    have := area_pos (h P (by simp))
    have := tot_nonneg (l := l) fun Q hQ => h Q (by simp [hQ])
    linarith

theorem isCompact_U (l : List Box) : IsCompact (U l) := by
  unfold U
  exact (List.finite_toSet l).isCompact_biUnion fun P _ => isCompact_Icc

theorem bset_subset_U {l : List Box} {P : Box} (h : P ∈ l) : bset P ⊆ U l :=
  fun _ hx => mem_iUnion₂.mpr ⟨P, h, hx⟩

/-! ## Cutting a list of boxes by the line `x i = t` -/

noncomputable def loB (i : Fin 2) (t : ℝ) (P : Box) : Box :=
  (P.1, Function.update P.2 i (min (P.2 i) t))

noncomputable def hiB (i : Fin 2) (t : ℝ) (P : Box) : Box :=
  (Function.update P.1 i (max (P.1 i) t), P.2)

noncomputable def loL (i : Fin 2) (t : ℝ) (l : List Box) : List Box :=
  (l.filter fun P => P.1 i < t).map (loB i t)

noncomputable def hiL (i : Fin 2) (t : ℝ) (l : List Box) : List Box :=
  (l.filter fun P => t < P.2 i).map (hiB i t)

noncomputable def loArea (i : Fin 2) (t : ℝ) (P : Box) : ℝ :=
  (min (P.2 i) t - min (P.1 i) t) * wd P (oth i)

noncomputable def hiArea (i : Fin 2) (t : ℝ) (P : Box) : ℝ :=
  (max (P.2 i) t - max (P.1 i) t) * wd P (oth i)

theorem loArea_add_hiArea (i : Fin 2) (t : ℝ) (P : Box) :
    loArea i t P + hiArea i t P = area P := by
  rw [area_eq P i]
  unfold loArea hiArea wd
  have h1 := min_add_max (P.2 i) t
  have h2 := min_add_max (P.1 i) t
  have : min (P.2 i) t - min (P.1 i) t + (max (P.2 i) t - max (P.1 i) t) = P.2 i - P.1 i := by
    linarith
  rw [← add_mul, this]

theorem area_loB {i : Fin 2} {t : ℝ} {P : Box} (h : P.1 i < t) :
    area (loB i t P) = loArea i t P := by
  rw [area_eq _ i]
  unfold loArea loB wd
  simp only [Function.update_self, Function.update_of_ne (oth_ne i), min_eq_left h.le]

theorem area_hiB {i : Fin 2} {t : ℝ} {P : Box} (h : t < P.2 i) :
    area (hiB i t P) = hiArea i t P := by
  rw [area_eq _ i]
  unfold hiArea hiB wd
  simp only [Function.update_self, Function.update_of_ne (oth_ne i), max_eq_left h.le]

theorem loArea_eq_zero {i : Fin 2} {t : ℝ} {P : Box} (hP : Nondeg P) (h : ¬ P.1 i < t) :
    loArea i t P = 0 := by
  unfold loArea
  have h1 : t ≤ P.1 i := not_lt.mp h
  rw [min_eq_right h1, min_eq_right (h1.trans (hP i).le), sub_self, zero_mul]

theorem hiArea_eq_zero {i : Fin 2} {t : ℝ} {P : Box} (hP : Nondeg P) (h : ¬ t < P.2 i) :
    hiArea i t P = 0 := by
  unfold hiArea
  have h1 : P.2 i ≤ t := not_lt.mp h
  rw [max_eq_right h1, max_eq_right ((hP i).le.trans h1), sub_self, zero_mul]

theorem tot_loL (i : Fin 2) (t : ℝ) {l : List Box} (hl : ∀ P ∈ l, Nondeg P) :
    tot (loL i t l) = (l.map (loArea i t)).sum := by
  induction l with
  | nil => simp [loL, tot]
  | cons P l ih =>
    have ih' := ih fun Q hQ => hl Q (by simp [hQ])
    unfold loL tot at ih' ⊢
    rw [List.filter_cons]
    by_cases h : P.1 i < t
    · simp only [h, decide_true, if_true, List.map_cons, List.sum_cons]
      rw [ih', area_loB h]
    · simp only [h, decide_false, Bool.false_eq_true, if_false, List.map_cons, List.sum_cons]
      rw [ih', loArea_eq_zero (hl P (by simp)) h, zero_add]

theorem tot_hiL (i : Fin 2) (t : ℝ) {l : List Box} (hl : ∀ P ∈ l, Nondeg P) :
    tot (hiL i t l) = (l.map (hiArea i t)).sum := by
  induction l with
  | nil => simp [hiL, tot]
  | cons P l ih =>
    have ih' := ih fun Q hQ => hl Q (by simp [hQ])
    unfold hiL tot at ih' ⊢
    rw [List.filter_cons]
    by_cases h : t < P.2 i
    · simp only [h, decide_true, if_true, List.map_cons, List.sum_cons]
      rw [ih', area_hiB h]
    · simp only [h, decide_false, Bool.false_eq_true, if_false, List.map_cons, List.sum_cons]
      rw [ih', hiArea_eq_zero (hl P (by simp)) h, zero_add]

theorem tot_lo_add_hi (i : Fin 2) (t : ℝ) {l : List Box} (hl : ∀ P ∈ l, Nondeg P) :
    tot (loL i t l) + tot (hiL i t l) = tot l := by
  rw [tot_loL i t hl, tot_hiL i t hl]
  unfold tot
  clear hl
  induction l with
  | nil => simp
  | cons P l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := loArea_add_hiArea i t P
    linarith

theorem nondeg_loB {i : Fin 2} {t : ℝ} {P : Box} (hP : Nondeg P) (h : P.1 i < t) :
    Nondeg (loB i t P) := by
  intro j
  unfold loB
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]; exact lt_min (hP j) h
  · simp only [Function.update_of_ne hj]; exact hP j

theorem nondeg_hiB {i : Fin 2} {t : ℝ} {P : Box} (hP : Nondeg P) (h : t < P.2 i) :
    Nondeg (hiB i t P) := by
  intro j
  unfold hiB
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]; exact max_lt (hP j) h
  · simp only [Function.update_of_ne hj]; exact hP j

theorem loB_snd_le (i : Fin 2) (t : ℝ) (P : Box) (j : Fin 2) : (loB i t P).2 j ≤ P.2 j := by
  unfold loB
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]; exact min_le_left _ _
  · simp only [Function.update_of_ne hj]; exact le_rfl

theorem le_hiB_fst (i : Fin 2) (t : ℝ) (P : Box) (j : Fin 2) : P.1 j ≤ (hiB i t P).1 j := by
  unfold hiB
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]; exact le_max_left _ _
  · simp only [Function.update_of_ne hj]; exact le_rfl

theorem sep_loB {i : Fin 2} {t : ℝ} {P Q : Box} (h : Sep P Q) : Sep (loB i t P) (loB i t Q) := by
  obtain ⟨j, h | h⟩ := h
  · exact ⟨j, Or.inl ((loB_snd_le i t P j).trans h)⟩
  · exact ⟨j, Or.inr ((loB_snd_le i t Q j).trans h)⟩

theorem sep_hiB {i : Fin 2} {t : ℝ} {P Q : Box} (h : Sep P Q) : Sep (hiB i t P) (hiB i t Q) := by
  obtain ⟨j, h | h⟩ := h
  · exact ⟨j, Or.inl (h.trans (le_hiB_fst i t Q j))⟩
  · exact ⟨j, Or.inr (h.trans (le_hiB_fst i t P j))⟩

theorem good_loL (i : Fin 2) (t : ℝ) {l : List Box} (hl : Good l) : Good (loL i t l) := by
  refine ⟨fun P hP => ?_, ?_⟩
  · unfold loL at hP
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hP
    rw [List.mem_filter] at hQ
    exact nondeg_loB (hl.1 Q hQ.1) (by simpa using hQ.2)
  · unfold loL
    exact List.Pairwise.map _ (fun P Q h => sep_loB h) (hl.2.filter _)

theorem good_hiL (i : Fin 2) (t : ℝ) {l : List Box} (hl : Good l) : Good (hiL i t l) := by
  refine ⟨fun P hP => ?_, ?_⟩
  · unfold hiL at hP
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hP
    rw [List.mem_filter] at hQ
    exact nondeg_hiB (hl.1 Q hQ.1) (by simpa using hQ.2)
  · unfold hiL
    exact List.Pairwise.map _ (fun P Q h => sep_hiB h) (hl.2.filter _)

theorem U_loL_subset (i : Fin 2) (t : ℝ) (l : List Box) :
    U (loL i t l) ⊆ U l ∩ {x | x i ≤ t} := by
  intro x hx
  obtain ⟨P', hP', hx⟩ := mem_iUnion₂.mp hx
  unfold loL at hP'
  obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hP'
  have hPl := (List.mem_filter.mp hP).1
  have hx2 : x ≤ (loB i t P).2 := hx.2
  refine ⟨bset_subset_U hPl ⟨hx.1, fun j => (hx2 j).trans (loB_snd_le i t P j)⟩, ?_⟩
  have := hx2 i
  unfold loB at this
  simp only [Function.update_self] at this
  exact this.trans (min_le_right _ _)

theorem U_hiL_subset (i : Fin 2) (t : ℝ) (l : List Box) :
    U (hiL i t l) ⊆ U l ∩ {x | t ≤ x i} := by
  intro x hx
  obtain ⟨P', hP', hx⟩ := mem_iUnion₂.mp hx
  unfold hiL at hP'
  obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hP'
  have hPl := (List.mem_filter.mp hP).1
  have hx1 : (hiB i t P).1 ≤ x := hx.1
  refine ⟨bset_subset_U hPl ⟨fun j => (le_hiB_fst i t P j).trans (hx1 j), hx.2⟩, ?_⟩
  have := hx1 i
  unfold hiB at this
  simp only [Function.update_self] at this
  exact (le_max_right _ _).trans this

theorem length_loL_le (i : Fin 2) (t : ℝ) (l : List Box) : (loL i t l).length ≤ l.length := by
  unfold loL; rw [List.length_map]; exact List.length_filter_le _ _

theorem length_hiL_le (i : Fin 2) (t : ℝ) (l : List Box) : (hiL i t l).length ≤ l.length := by
  unfold hiL; rw [List.length_map]; exact List.length_filter_le _ _

theorem length_loL_lt {i : Fin 2} {t : ℝ} {l : List Box} (h : ∃ Q ∈ l, t ≤ Q.1 i) :
    (loL i t l).length < l.length := by
  unfold loL; rw [List.length_map]
  obtain ⟨Q, hQ, hq⟩ := h
  exact List.length_filter_lt_length_iff_exists.mpr ⟨Q, hQ, by simpa using hq⟩

theorem length_hiL_lt {i : Fin 2} {t : ℝ} {l : List Box} (h : ∃ Q ∈ l, Q.2 i ≤ t) :
    (hiL i t l).length < l.length := by
  unfold hiL; rw [List.length_map]
  obtain ⟨Q, hQ, hq⟩ := h
  exact List.length_filter_lt_length_iff_exists.mpr ⟨Q, hQ, by simpa using hq⟩

/-! ## Cutting a list in a given ratio -/

theorem continuous_sum_loArea (i : Fin 2) (l : List Box) :
    Continuous fun s => (l.map (loArea i s)).sum := by
  induction l with
  | nil => simpa using continuous_const
  | cons P l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (by unfold loArea; fun_prop : Continuous fun s => loArea i s P).add ih

theorem exists_lower (i : Fin 2) (l : List Box) : ∃ s : ℝ, ∀ P ∈ l, s ≤ P.1 i := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons P l ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨min (P.1 i) s, fun Q hQ => ?_⟩
    rcases List.mem_cons.mp hQ with rfl | hQ
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hs Q hQ)

theorem exists_upper (i : Fin 2) (l : List Box) : ∃ s : ℝ, ∀ P ∈ l, P.2 i ≤ s := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons P l ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨max (P.2 i) s, fun Q hQ => ?_⟩
    rcases List.mem_cons.mp hQ with rfl | hQ
    · exact le_max_left _ _
    · exact (hs Q hQ).trans (le_max_right _ _)

theorem exists_cut (i : Fin 2) {l : List Box} (hl : ∀ P ∈ l, Nondeg P) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c ≤ tot l) : ∃ s, tot (loL i s l) = c := by
  obtain ⟨s₀, h₀⟩ := exists_lower i l
  obtain ⟨s₁, h₁⟩ := exists_upper i l
  have g0 : (l.map (loArea i (min s₀ s₁))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hx
    exact loArea_eq_zero (hl P hP) (not_lt.mpr ((min_le_left _ _).trans (h₀ P hP)))
  have g1 : (l.map (loArea i s₁)).sum = tot l := by
    unfold tot
    congr 1
    apply List.map_congr_left
    intro P hP
    have := loArea_add_hiArea i s₁ P
    rw [hiArea_eq_zero (hl P hP) (not_lt.mpr (h₁ P hP))] at this
    linarith
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (min_le_right s₀ s₁)
    (continuous_sum_loArea i l).continuousOn
    (show c ∈ Icc ((l.map (loArea i (min s₀ s₁))).sum) ((l.map (loArea i s₁)).sum) from
      ⟨by rw [g0]; exact hc0, by rw [g1]; exact hc⟩)
  exact ⟨s, by rw [tot_loL i s hl]; exact hs⟩

/-! ## The base case: two boxes -/

theorem Icc_add_subset (P Q : Box) (hP : P.1 ≤ P.2) (hQ : Q.1 ≤ Q.2) :
    Icc (P.1 + Q.1) (P.2 + Q.2) ⊆ bset P + bset Q := by
  intro z hz
  refine ⟨fun i => max (P.1 i) (z i - Q.2 i),
    ⟨fun i => le_max_left _ _, fun i => max_le (hP i) ?_⟩,
    fun i => z i - max (P.1 i) (z i - Q.2 i), ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
  · have := hz.2 i; simp only [Pi.add_apply] at this; linarith
  · have := hz.1 i
    simp only [Pi.add_apply] at this
    have h2 : max (P.1 i) (z i - Q.2 i) ≤ z i - Q.1 i :=
      max_le (by linarith) (by linarith [hQ i])
    show Q.1 i ≤ z i - max (P.1 i) (z i - Q.2 i)
    linarith
  · have := le_max_right (P.1 i) (z i - Q.2 i)
    show z i - max (P.1 i) (z i - Q.2 i) ≤ Q.2 i
    linarith
  · funext i; simp

theorem base_ineq {p0 p1 q0 q1 : ℝ} (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hq0 : 0 ≤ q0)
    (hq1 : 0 ≤ q1) :
    (Real.sqrt (p0 * p1) + Real.sqrt (q0 * q1)) ^ 2 ≤ (p0 + q0) * (p1 + q1) := by
  have h1 := Real.sq_sqrt (mul_nonneg hp0 hp1)
  have h2 := Real.sq_sqrt (mul_nonneg hq0 hq1)
  have h3 : Real.sqrt (p0 * p1) * Real.sqrt (q0 * q1) ≤ (p0 * q1 + q0 * p1) / 2 := by
    rw [← Real.sqrt_mul (mul_nonneg hp0 hp1)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg (p0 * q1 - q0 * p1)]
  nlinarith

theorem bm_single {P Q : Box} (hP : Nondeg P) (hQ : Nondeg Q) :
    (Real.sqrt (area P) + Real.sqrt (area Q)) ^ 2 ≤ (volume (bset P + bset Q)).toReal := by
  have hsub := Icc_add_subset P Q (fun i => (hP i).le) (fun i => (hQ i).le)
  have hfin : volume (bset P + bset Q) ≠ ⊤ :=
    ((isCompact_Icc (a := P.1) (b := P.2)).add (isCompact_Icc (a := Q.1) (b := Q.2))).measure_lt_top.ne
  have h1 : (volume (Icc (P.1 + Q.1) (P.2 + Q.2))).toReal ≤ (volume (bset P + bset Q)).toReal :=
    ENNReal.toReal_mono hfin (measure_mono hsub)
  rw [Real.volume_Icc_pi_toReal (a := P.1 + Q.1) (b := P.2 + Q.2)
      (fun i => add_le_add (hP i).le (hQ i).le),
    Fin.prod_univ_two] at h1
  refine le_trans ?_ h1
  have := base_ineq (p0 := wd P 0) (p1 := wd P 1) (q0 := wd Q 0) (q1 := wd Q 1)
    (sub_nonneg.mpr (hP 0).le) (sub_nonneg.mpr (hP 1).le) (sub_nonneg.mpr (hQ 0).le)
    (sub_nonneg.mpr (hQ 1).le)
  unfold area
  refine this.trans (le_of_eq ?_)
  simp only [wd, Pi.add_apply]
  ring

/-! ## The induction of Hadwiger and Ohmann -/

/-- The Brunn–Minkowski inequality for two unions of boxes with at most `n` boxes in all. -/
def BMList (n : ℕ) : Prop :=
  ∀ A B : List Box, A.length + B.length ≤ n → Good A → Good B → A ≠ [] → B ≠ [] →
    (Real.sqrt (tot A) + Real.sqrt (tot B)) ^ 2 ≤ (volume (U A + U B)).toReal

theorem volume_hyperplane (i : Fin 2) (c : ℝ) : volume {x : Pt | x i = c} = 0 := by
  rw [volume_pi]
  exact Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) i c

theorem ne_nil_of_tot_pos {l : List Box} (h : 0 < tot l) : l ≠ [] := by
  rintro rfl
  simp [tot] at h

theorem bm_step {n : ℕ} (ih : BMList n) {A B : List Box} (hlen : A.length + B.length ≤ n + 1)
    (hA : Good A) (hB : Good B) (hBne : B ≠ []) (i : Fin 2) (t : ℝ)
    (hP : ∃ P ∈ A, P.2 i ≤ t) (hQ : ∃ Q ∈ A, t ≤ Q.1 i) :
    (Real.sqrt (tot A) + Real.sqrt (tot B)) ^ 2 ≤ (volume (U A + U B)).toReal := by
  have hβ : 0 < tot B := tot_pos hB.1 hBne
  -- the two parts of `A`
  have hAlo_ne : loL i t A ≠ [] := by
    obtain ⟨P, hPA, hPt⟩ := hP
    refine List.ne_nil_of_mem (a := loB i t P) ?_
    unfold loL
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hPA, by
      simpa using lt_of_lt_of_le (hA.1 P hPA i) hPt⟩)
  have hAhi_ne : hiL i t A ≠ [] := by
    obtain ⟨Q, hQA, hQt⟩ := hQ
    refine List.ne_nil_of_mem (a := hiB i t Q) ?_
    unfold hiL
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hQA, by
      simpa using lt_of_le_of_lt hQt (hA.1 Q hQA i)⟩)
  have hαlo : 0 < tot (loL i t A) := tot_pos (good_loL i t hA).1 hAlo_ne
  have hαhi : 0 < tot (hiL i t A) := tot_pos (good_hiL i t hA).1 hAhi_ne
  have hαsum := tot_lo_add_hi i t hA.1
  have hα : 0 < tot A := by linarith
  set ρ := tot (loL i t A) / tot A with hρdef
  have hρ0 : 0 < ρ := div_pos hαlo hα
  have hρ1 : ρ < 1 := by rw [hρdef, div_lt_one hα]; linarith
  have hαlo_eq : tot (loL i t A) = ρ * tot A := by rw [hρdef]; field_simp
  have hαhi_eq : tot (hiL i t A) = (1 - ρ) * tot A := by linarith
  -- cut `B` in the same ratio
  obtain ⟨s, hs⟩ := exists_cut i hB.1 (c := ρ * tot B) (by positivity) (by nlinarith)
  have hβsum := tot_lo_add_hi i s hB.1
  have hβhi_eq : tot (hiL i s B) = (1 - ρ) * tot B := by linarith
  have hBlo_ne : loL i s B ≠ [] := ne_nil_of_tot_pos (by rw [hs]; positivity)
  have hBhi_ne : hiL i s B ≠ [] := ne_nil_of_tot_pos (by rw [hβhi_eq]; nlinarith)
  -- the inductive hypothesis
  have hlo := ih (loL i t A) (loL i s B)
    (by have := length_loL_lt hQ; have := length_loL_le i s B; omega)
    (good_loL i t hA) (good_loL i s hB) hAlo_ne hBlo_ne
  have hhi := ih (hiL i t A) (hiL i s B)
    (by have := length_hiL_lt hP; have := length_hiL_le i s B; omega)
    (good_hiL i t hA) (good_hiL i s hB) hAhi_ne hBhi_ne
  rw [hs, hαlo_eq] at hlo
  rw [hβhi_eq, hαhi_eq] at hhi
  -- the two sums lie on different sides of the line `x i = t + s`
  set Slo := U (loL i t A) + U (loL i s B) with hSlo
  set Shi := U (hiL i t A) + U (hiL i s B) with hShi
  have hSlo_sub : Slo ⊆ U A + U B :=
    Set.add_subset_add (fun x hx => (U_loL_subset i t A hx).1) fun x hx => (U_loL_subset i s B hx).1
  have hShi_sub : Shi ⊆ U A + U B :=
    Set.add_subset_add (fun x hx => (U_hiL_subset i t A hx).1) fun x hx => (U_hiL_subset i s B hx).1
  have hSlo_le : Slo ⊆ {x | x i ≤ t + s} := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have h1 : x i ≤ t := (U_loL_subset i t A hx).2
    have h2 : y i ≤ s := (U_loL_subset i s B hy).2
    exact add_le_add h1 h2
  have hShi_ge : Shi ⊆ {x | t + s ≤ x i} := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have h1 : t ≤ x i := (U_hiL_subset i t A hx).2
    have h2 : s ≤ y i := (U_hiL_subset i s B hy).2
    exact add_le_add h1 h2
  have hinter : volume (Slo ∩ Shi) = 0 :=
    measure_mono_null (fun x hx => le_antisymm (hSlo_le hx.1) (hShi_ge hx.2))
      (volume_hyperplane i (t + s))
  have cSlo : IsCompact Slo := (isCompact_U _).add (isCompact_U _)
  have cShi : IsCompact Shi := (isCompact_U _).add (isCompact_U _)
  have cAB : IsCompact (U A + U B) := (isCompact_U _).add (isCompact_U _)
  have hunion : volume (Slo ∪ Shi) = volume Slo + volume Shi := by
    have := measure_union_add_inter Slo cShi.measurableSet (μ := volume)
    rwa [hinter, add_zero] at this
  have hmain : (volume Slo).toReal + (volume Shi).toReal ≤ (volume (U A + U B)).toReal := by
    rw [← ENNReal.toReal_add cSlo.measure_lt_top.ne cShi.measure_lt_top.ne, ← hunion]
    exact ENNReal.toReal_mono cAB.measure_lt_top.ne (measure_mono (union_subset hSlo_sub hShi_sub))
  -- arithmetic
  have hρ1' : 0 < 1 - ρ := by linarith
  have e1 : (Real.sqrt (ρ * tot A) + Real.sqrt (ρ * tot B)) ^ 2
      = ρ * (Real.sqrt (tot A) + Real.sqrt (tot B)) ^ 2 := by
    rw [Real.sqrt_mul hρ0.le, Real.sqrt_mul hρ0.le, ← mul_add, mul_pow, Real.sq_sqrt hρ0.le]
  have e2 : (Real.sqrt ((1 - ρ) * tot A) + Real.sqrt ((1 - ρ) * tot B)) ^ 2
      = (1 - ρ) * (Real.sqrt (tot A) + Real.sqrt (tot B)) ^ 2 := by
    rw [Real.sqrt_mul hρ1'.le, Real.sqrt_mul hρ1'.le, ← mul_add, mul_pow, Real.sq_sqrt hρ1'.le]
  rw [e1] at hlo
  rw [e2] at hhi
  linarith

theorem exists_sep {A : List Box} (hA : Good A) (h : 2 ≤ A.length) :
    ∃ (i : Fin 2) (t : ℝ), (∃ P ∈ A, P.2 i ≤ t) ∧ ∃ Q ∈ A, t ≤ Q.1 i := by
  match A, hA, h with
  | P :: P' :: A', hA, _ =>
    have hsep : Sep P P' := (List.pairwise_cons.mp hA.2).1 P' (by simp)
    obtain ⟨i, h | h⟩ := hsep
    · exact ⟨i, P.2 i, ⟨P, by simp, le_rfl⟩, ⟨P', by simp, h⟩⟩
    · exact ⟨i, P'.2 i, ⟨P', by simp, le_rfl⟩, ⟨P, by simp, h⟩⟩

theorem U_singleton (P : Box) : U [P] = bset P := by
  unfold U; simp

theorem bm_list : ∀ n, BMList n := by
  intro n
  induction n with
  | zero =>
    intro A B hlen _ _ hA _
    cases A with
    | nil => exact absurd rfl hA
    | cons P A => simp at hlen
  | succ n ih =>
    intro A B hlen hA hB hAne hBne
    by_cases h2 : 2 ≤ A.length
    · obtain ⟨i, t, hP, hQ⟩ := exists_sep hA h2
      exact bm_step ih hlen hA hB hBne i t hP hQ
    by_cases h2' : 2 ≤ B.length
    · obtain ⟨i, t, hP, hQ⟩ := exists_sep hB h2'
      have := bm_step ih (by omega : B.length + A.length ≤ n + 1) hB hA hAne i t hP hQ
      rwa [add_comm (U B), add_comm (Real.sqrt (tot B))] at this
    · have hA1 : A.length = 1 := by
        have := List.length_pos_iff.mpr hAne; omega
      have hB1 : B.length = 1 := by
        have := List.length_pos_iff.mpr hBne; omega
      obtain ⟨P, rfl⟩ := List.length_eq_one_iff.mp hA1
      obtain ⟨Q, rfl⟩ := List.length_eq_one_iff.mp hB1
      rw [U_singleton, U_singleton]
      have := bm_single (hA.1 P (by simp)) (hB.1 Q (by simp))
      simpa [tot] using this

/-- **Brunn–Minkowski for finite unions of boxes** (Hadwiger–Ohmann). -/
theorem bm_boxes {A B : List Box} (hA : Good A) (hB : Good B) (hAne : A ≠ []) (hBne : B ≠ []) :
    (Real.sqrt (tot A) + Real.sqrt (tot B)) ^ 2 ≤ (volume (U A + U B)).toReal :=
  bm_list _ A B le_rfl hA hB hAne hBne

/-! ## Approximation of a compact set by grid cubes -/

/-- The grid cube of side `1/m` with index `k`. -/
noncomputable def cube (m : ℕ) (k : Fin 2 → ℤ) : Box :=
  (fun i => (k i : ℝ) / m, fun i => ((k i : ℝ) + 1) / m)

/-- The index of a grid cube that contains `x`. -/
noncomputable def idx (m : ℕ) (x : Pt) : Fin 2 → ℤ := fun i => ⌊(m : ℝ) * x i⌋

theorem nondeg_cube {m : ℕ} (hm : 0 < m) (k : Fin 2 → ℤ) : Nondeg (cube m k) := by
  intro i
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  show (k i : ℝ) / m < ((k i : ℝ) + 1) / m
  exact div_lt_div_of_pos_right (by linarith) hm'

theorem sep_cube {m : ℕ} {k k' : Fin 2 → ℤ} (h : k ≠ k') : Sep (cube m k) (cube m k') := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rcases lt_or_gt_of_ne hi with h1 | h1
  · refine ⟨i, Or.inl ?_⟩
    show ((k i : ℝ) + 1) / m ≤ (k' i : ℝ) / m
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.add_one_le_iff.mpr h1)
      (Nat.cast_nonneg m)
  · refine ⟨i, Or.inr ?_⟩
    show ((k' i : ℝ) + 1) / m ≤ (k i : ℝ) / m
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.add_one_le_iff.mpr h1)
      (Nat.cast_nonneg m)

theorem mem_cube_idx {m : ℕ} (hm : 0 < m) (x : Pt) : x ∈ bset (cube m (idx m x)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  constructor <;> intro i
  · show ((⌊(m : ℝ) * x i⌋ : ℤ) : ℝ) / m ≤ x i
    rw [div_le_iff₀ hm']
    linarith [Int.floor_le ((m : ℝ) * x i)]
  · show x i ≤ (((⌊(m : ℝ) * x i⌋ : ℤ) : ℝ) + 1) / m
    rw [le_div_iff₀ hm']
    linarith [Int.lt_floor_add_one ((m : ℝ) * x i)]

theorem dist_le_of_mem_cube {m : ℕ} {k : Fin 2 → ℤ} {x y : Pt}
    (hx : x ∈ bset (cube m k)) (hy : y ∈ bset (cube m k)) : dist x y ≤ 1 / m := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  have h1 : (k i : ℝ) / m ≤ x i := hx.1 i
  have h2 : x i ≤ ((k i : ℝ) + 1) / m := hx.2 i
  have h3 : (k i : ℝ) / m ≤ y i := hy.1 i
  have h4 : y i ≤ ((k i : ℝ) + 1) / m := hy.2 i
  rw [add_div] at h2 h4
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

theorem finite_idx_image (m : ℕ) {A : Set Pt} (hA : IsCompact A) : (idx m '' A).Finite := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hA.isBounded
  set M : ℤ := (⌈(m : ℝ) * R⌉₊ : ℤ) + 1 with hM
  refine (Finset.finite_toSet (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-M) M)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hxi : |x i| ≤ R := (norm_le_pi_norm x i).trans (hR x hx)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (m : ℝ) * x i ≤ m * R := mul_le_mul_of_nonneg_left (abs_le.mp hxi).2 hm0
  have h2 : -((m : ℝ) * R) ≤ m * x i := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp hxi).1 hm0
    linarith
  have h3 : (m : ℝ) * R ≤ (⌈(m : ℝ) * R⌉₊ : ℝ) := Nat.le_ceil _
  have hMr : (M : ℝ) = (⌈(m : ℝ) * R⌉₊ : ℝ) + 1 := by rw [hM]; push_cast; rfl
  constructor
  · unfold idx
    rw [Int.le_floor]
    push_cast
    rw [hMr]
    linarith
  · unfold idx
    rw [Int.floor_le_iff, hMr]
    linarith

/-- The grid cubes of side `1/m` that are needed to cover `A`. -/
noncomputable def gridList (m : ℕ) {A : Set Pt} (hA : IsCompact A) : List Box :=
  ((finite_idx_image m hA).toFinset.toList).map (cube m)

theorem mem_gridList {m : ℕ} {A : Set Pt} (hA : IsCompact A) {P : Box} :
    P ∈ gridList m hA ↔ ∃ x ∈ A, cube m (idx m x) = P := by
  unfold gridList
  simp only [List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_image]
  constructor
  · rintro ⟨k, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨idx m x, ⟨x, hx, rfl⟩, rfl⟩

theorem good_gridList {m : ℕ} (hm : 0 < m) {A : Set Pt} (hA : IsCompact A) :
    Good (gridList m hA) := by
  refine ⟨fun P hP => ?_, ?_⟩
  · obtain ⟨x, -, rfl⟩ := (mem_gridList hA).mp hP
    exact nondeg_cube hm _
  · unfold gridList
    exact List.Pairwise.map _ (fun k k' h => sep_cube h) (Finset.nodup_toList _)

theorem gridList_ne_nil {m : ℕ} {A : Set Pt} (hA : IsCompact A) (hne : A.Nonempty) :
    gridList m hA ≠ [] := by
  obtain ⟨x, hx⟩ := hne
  exact List.ne_nil_of_mem ((mem_gridList hA).mpr ⟨x, hx, rfl⟩)

theorem subset_U_gridList {m : ℕ} (hm : 0 < m) {A : Set Pt} (hA : IsCompact A) :
    A ⊆ U (gridList m hA) := fun x hx =>
  bset_subset_U ((mem_gridList hA).mpr ⟨x, hx, rfl⟩) (mem_cube_idx hm x)

theorem exists_near_of_mem_U {m : ℕ} (hm : 0 < m) {A : Set Pt} (hA : IsCompact A) {y : Pt}
    (hy : y ∈ U (gridList m hA)) : ∃ x ∈ A, dist y x ≤ 1 / m := by
  obtain ⟨P, hP, hy⟩ := mem_iUnion₂.mp hy
  obtain ⟨x, hx, rfl⟩ := (mem_gridList hA).mp hP
  exact ⟨x, hx, dist_le_of_mem_cube hy (mem_cube_idx hm x)⟩

theorem volume_bset {P : Box} (hP : Nondeg P) : volume (bset P) = ENNReal.ofReal (area P) := by
  unfold bset area wd
  rw [Real.volume_Icc_pi, Fin.prod_univ_two, ENNReal.ofReal_mul (sub_nonneg.mpr (hP 0).le)]

theorem volume_U_le {l : List Box} (hl : ∀ P ∈ l, Nondeg P) :
    volume (U l) ≤ ENNReal.ofReal (tot l) := by
  induction l with
  | nil => simp [U]
  | cons P l ih =>
    have hU : U (P :: l) = bset P ∪ U l := by
      unfold U; ext x; simp
    have hP := hl P (by simp)
    have hl' : ∀ Q ∈ l, Nondeg Q := fun Q hQ => hl Q (by simp [hQ])
    rw [hU, tot_cons, ENNReal.ofReal_add (area_pos hP).le (tot_nonneg hl')]
    refine (measure_union_le _ _).trans (add_le_add ?_ (ih hl'))
    rw [volume_bset hP]

theorem volume_le_tot_gridList {m : ℕ} (hm : 0 < m) {A : Set Pt} (hA : IsCompact A) :
    (volume A).toReal ≤ tot (gridList m hA) := by
  have hg := good_gridList hm hA
  have h1 : volume A ≤ ENNReal.ofReal (tot (gridList m hA)) :=
    (measure_mono (subset_U_gridList hm hA)).trans (volume_U_le hg.1)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal (tot_nonneg hg.1)] at this

/-! ## Brunn–Minkowski for compact sets -/

/-- **The Brunn–Minkowski inequality** for compact sets in `ℝ² = Fin 2 → ℝ`. -/
theorem bm_pi {A B : Set Pt} (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty)
    (hBne : B.Nonempty) :
    Real.sqrt (volume A).toReal + Real.sqrt (volume B).toReal
      ≤ Real.sqrt (volume (A + B)).toReal := by
  set c : ℝ := (Real.sqrt (volume A).toReal + Real.sqrt (volume B).toReal) ^ 2 with hc
  have hAB : IsCompact (A + B) := hA.add hB
  have key : ∀ m : ℕ, 1 ≤ m →
      ENNReal.ofReal c ≤ volume (Metric.cthickening (2 / (m : ℝ)) (A + B)) := by
    intro m hm
    have hm0 : 0 < m := hm
    have hfin : volume (Metric.cthickening (2 / (m : ℝ)) (A + B)) ≠ ⊤ :=
      hAB.cthickening.measure_lt_top.ne
    rw [ENNReal.ofReal_le_iff_le_toReal hfin]
    have hbox := bm_boxes (good_gridList hm0 hA) (good_gridList hm0 hB)
      (gridList_ne_nil hA hAne) (gridList_ne_nil hB hBne)
    have h1 : c ≤ (Real.sqrt (tot (gridList m hA)) + Real.sqrt (tot (gridList m hB))) ^ 2 := by
      rw [hc]
      exact pow_le_pow_left₀ (by positivity)
        (add_le_add (Real.sqrt_le_sqrt (volume_le_tot_gridList hm0 hA))
          (Real.sqrt_le_sqrt (volume_le_tot_gridList hm0 hB))) 2
    have hsub : U (gridList m hA) + U (gridList m hB)
        ⊆ Metric.cthickening (2 / (m : ℝ)) (A + B) := by
      rintro _ ⟨y, hy, y', hy', rfl⟩
      obtain ⟨x, hx, hd⟩ := exists_near_of_mem_U hm0 hA hy
      obtain ⟨x', hx', hd'⟩ := exists_near_of_mem_U hm0 hB hy'
      refine Metric.mem_cthickening_of_dist_le _ (x + x') _ _ ⟨x, hx, x', hx', rfl⟩ ?_
      calc dist (y + y') (x + x') ≤ dist y x + dist y' x' := dist_add_add_le _ _ _ _
        _ ≤ 1 / m + 1 / m := add_le_add hd hd'
        _ = 2 / (m : ℝ) := by ring
    exact h1.trans (hbox.trans (ENNReal.toReal_mono hfin (measure_mono hsub)))
  have hlim : Filter.Tendsto (fun m : ℕ => volume (Metric.cthickening (2 / (m : ℝ)) (A + B)))
      Filter.atTop (nhds (volume (A + B))) := by
    have h1 := tendsto_measure_cthickening_of_isClosed (μ := (volume : Measure Pt))
      (s := A + B) ⟨1, one_pos, hAB.cthickening.measure_lt_top.ne⟩ hAB.isClosed
    exact h1.comp (tendsto_const_div_atTop_nhds_zero_nat 2)
  have hle : ENNReal.ofReal c ≤ volume (A + B) :=
    ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, key⟩)
  have hc' : c ≤ (volume (A + B)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hAB.measure_lt_top.ne).mp hle
  have := Real.sqrt_le_sqrt hc'
  rwa [hc, Real.sqrt_sq (by positivity)] at this

/-- **The Brunn–Minkowski inequality in the plane `ℂ`**, for compact sets: the statement
`BrunnMinkowskiPlane` of `NormKneser.lean`. -/
theorem brunnMinkowski_complex {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    Real.sqrt (volume A).toReal + Real.sqrt (volume B).toReal
      ≤ Real.sqrt (volume (A + B)).toReal := by
  set L : ℂ ≃L[ℝ] (Fin 2 → ℝ) := Complex.basisOneI.equivFun.toContinuousLinearEquiv with hL
  have hvol : ∀ S : Set ℂ, volume (L '' S) = volume S := by
    intro S
    have h1 : L '' S = Complex.measurableEquivPi '' S := rfl
    rw [h1, Complex.measurableEquivPi.image_eq_preimage_symm]
    exact (Complex.volume_preserving_equiv_pi.symm _).measure_preimage_equiv S
  have hadd : L '' (A + B) = L '' A + L '' B := Set.image_add L
  have := bm_pi (hA.image L.continuous) (hB.image L.continuous) (hAne.image L) (hBne.image L)
  rwa [← hadd, hvol, hvol, hvol] at this

/-- `BrunnMinkowskiPlane` (`NormKneser.lean`) holds. -/
theorem brunnMinkowskiPlane_proof : NormKneser.BrunnMinkowskiPlane :=
  fun _ _ hA hB hAne hBne => brunnMinkowski_complex hA hB hAne hBne

/-- **Lemma `ds:lem:Linf`**, first inequality, with no `sorry`:
`|{|w - w'|² : w ∈ W, w' ∈ W'}| ≥ (1/π) (√|W| + √|W'|)²` for nonempty compact `W, W' ⊆ ℂ`. -/
theorem lem_Linf_proved {W W' : Set ℂ} (hW : IsCompact W) (hW' : IsCompact W')
    (hne : W.Nonempty) (hne' : W'.Nonempty) :
    1 / Real.pi * (Real.sqrt (volume W).toReal + Real.sqrt (volume W').toReal) ^ 2
      ≤ (volume (NormKneser.distSq W W')).toReal :=
  NormKneser.lem_Linf_of_BM brunnMinkowskiPlane_proof hW hW' hne hne'

end BM
end PartII
end ArithmeticRigidity
