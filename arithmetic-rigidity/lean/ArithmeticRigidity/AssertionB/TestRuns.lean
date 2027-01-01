/-
The three tests of Section 15 of Price's manuscript (Hexagon 2612.03581v1) and their runs.

Section 15.1: "Consider a current subset `P′ ⊆ P₀`. We test it at the following fixed places for
the stated mass threshold `D₀`. The possible choices of coordinates at those places will be called
the partitions of the test.
• Test 1 uses one place, either single coordinate, `D₀ = S^C/min(p, √n)`.
• Test 2 uses between two and `b` eligible places in one interval with distinct rational primes,
  one coordinate each, `D₀ = S^C/min(q, √n)`. Require (15.1) already on every proper sublist for
  all choices of coordinates, and suppose (15.1) fails on this list for some choice. ...
• Test 3 uses one eligible place in an interval, both coordinates together, `D₀ = 1/(pS^{100})`,
  requiring the conclusion of test 1 there."

Section 15.3: "While the desired `D₀` fails in a test, use the following rules in order,
recomputing masses on the current set `P′`. (1) If in any partition the classes of mass
`> D₀S^{−200}` have total mass at least `S^{−100}`, choose one such partition and remove the union
of its indicated classes as one group. (2) Otherwise remove a single largest class across the
test's partitions."

THIS FILE (Claude):
* `listThr n J = nL^C/min(∏_{𝔭 ∈ J} p, √n)` (tests 1 and 2, `C = 10⁷`, `S = L`) and
  `dblThr n 𝔭 = n/(pL^{100})` (test 3), thresholds in points; `ListConcl hK a W J t`: every class
  of `W` for one coordinate per place of `J` has at most `t` points; `DblConcl hK a W 𝔭 t`: every
  class of `W` for both coordinates at `𝔭` has at most `t` points. Both persist under subsets.
* `exists_run`, `exists_run_all`: a test (or a finite set of tests with a common precondition
  that persists under subsets) whose failure always allows a removal of cost at most `κ` per point
  can be run to completion: a run of removals to a set on which its conclusions hold.
* `list_step`, `dbl_step`: **the two removal rules** for tests of one coordinate per place and for
  test 3. If the test fails on `W`, there is a removal of cost at most `κ` per point: the first
  rule when some partition has at least `T₁` points in classes of more than `m_b` points, the
  second rule (a largest class) otherwise; the costs are those of `GroupCosts.lean` and
  `FirstRuleCosts.lean`, and the numerical inequalities are hypotheses (proved in
  `TestNumerics.lean`).
-/
import ArithmeticRigidity.AssertionB.FirstRuleCosts

open Finset NumberField IsDedekindDomain

namespace ArithmeticRigidity.AssertionB

section Tests

variable {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K)
  (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K)

/-- The threshold of tests 1 and 2 in points: `nL^C/min(q, √n)`, `q = ∏_{𝔭 ∈ J} p`,
`C = 10⁷`. -/
noncomputable def listThr (n : ℕ) (J : Finset (HeightOneSpectrum (𝓞 K))) : ℝ :=
  n * Real.log (2 * n) ^ (10000000 : ℕ) /
    min (∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)) (Real.sqrt n)

/-- The threshold of test 3 in points: `n/(pL^{100})`. -/
noncomputable def dblThr (n : ℕ) (𝔭 : HeightOneSpectrum (𝓞 K)) : ℝ :=
  n / (resChar 𝔭.asIdeal * Real.log (2 * n) ^ (100 : ℕ))

/- The thresholds are irreducible: unfolding the power `L^{10⁷}` in a definitional check would
exhaust the recursion depth. -/
attribute [irreducible] listThr dblThr

/-- The conclusion of a test of one coordinate per place of `J` on `W`: every class of `W` for one
coordinate per place has at most `t` points. -/
def ListConcl (W : Finset K) (J : Finset (HeightOneSpectrum (𝓞 K))) (t : ℝ) : Prop :=
  ∀ (c : HeightOneSpectrum (𝓞 K) → Fin 2), ∀ x ∈ W, (#(zcls hK a W (graphZ J c) x) : ℝ) ≤ t

/-- The conclusion of test 3 at `𝔭` on `W`: every class of `W` for both coordinates at `𝔭` has at
most `t` points. -/
def DblConcl (W : Finset K) (𝔭 : HeightOneSpectrum (𝓞 K)) (t : ℝ) : Prop :=
  ∀ x ∈ W, (#(zcls hK a W (bothZ 𝔭) x) : ℝ) ≤ t

variable {hK a}

theorem ListConcl.mono {W W' : Finset K} (h : W' ⊆ W) {J : Finset (HeightOneSpectrum (𝓞 K))}
    {t : ℝ} (hW : ListConcl hK a W J t) : ListConcl hK a W' J t := fun c x hx =>
  le_trans (by exact_mod_cast card_le_card (zcls_mono h _ x)) (hW c x (h hx))

theorem DblConcl.mono {W W' : Finset K} (h : W' ⊆ W) {𝔭 : HeightOneSpectrum (𝓞 K)} {t : ℝ}
    (hW : DblConcl hK a W 𝔭 t) : DblConcl hK a W' 𝔭 t := fun x hx =>
  le_trans (by exact_mod_cast card_le_card (zcls_mono h _ x)) (hW x (h hx))

end Tests

section Running

variable {K : IntermediateField ℚ ℂ} {hK : ConjStable K}

/-- **Running one test to completion**: if, on every set with the precondition `Pre` (which
persists under subsets) where the conclusion fails, some removal costs at most `κ` per point, then
from any set with the precondition there is a run of removals to a set with the conclusion. -/
theorem exists_run {P₀ : Finset K} {K₁ up κ : ℝ} (Pre Concl : Finset K → Prop)
    (hPre : ∀ W W', W' ⊆ W → Pre W → Pre W')
    (hstep : ∀ W, Pre W → ¬ Concl W → ∃ G, StepOK hK P₀ K₁ up κ W G) :
    ∀ W, Pre W → ∃ W', RunTo hK P₀ K₁ up κ W W' ∧ Concl W' := by
  classical
  intro W
  induction h : #W using Nat.strong_induction_on generalizing W with
  | _ k ih =>
    intro hW
    by_cases hC : Concl W
    · exact ⟨W, RunTo.refl W, hC⟩
    obtain ⟨G, hG⟩ := hstep W hW hC
    obtain ⟨x, hx⟩ := hG.2.1
    have hlt : #(W \ G) < k := by
      rw [← h]
      refine card_lt_card ⟨sdiff_subset, fun hsub => ?_⟩
      exact (mem_sdiff.1 (hsub (hG.1 hx))).2 hx
    obtain ⟨W', hrun, hW'⟩ := ih _ hlt (W \ G) rfl (hPre W _ sdiff_subset hW)
    exact ⟨W', RunTo.step W G W' hG hrun, hW'⟩

/-- **Running a finite set of tests** with a common precondition, one after the other: their
conclusions persist under subsets, so at the end all of them hold. -/
theorem exists_run_all {ι : Type*} {P₀ : Finset K} {K₁ up κ : ℝ} (T : Finset ι)
    (Pre : Finset K → Prop) (Concl : ι → Finset K → Prop)
    (hPre : ∀ W W', W' ⊆ W → Pre W → Pre W')
    (hConcl : ∀ t ∈ T, ∀ W W', W' ⊆ W → Concl t W → Concl t W')
    (hstep : ∀ t ∈ T, ∀ W, Pre W → ¬ Concl t W → ∃ G, StepOK hK P₀ K₁ up κ W G) :
    ∀ W, Pre W → ∃ W', RunTo hK P₀ K₁ up κ W W' ∧ ∀ t ∈ T, Concl t W' := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro W hW
    exact ⟨W, RunTo.refl W, fun t ht => absurd ht (notMem_empty t)⟩
  | insert t T ht ih =>
    intro W hW
    obtain ⟨W₁, hrun₁, hW₁⟩ := ih (fun s hs => hConcl s (mem_insert_of_mem hs))
      (fun s hs => hstep s (mem_insert_of_mem hs)) W hW
    have hPre₁ : Pre W₁ := hPre W W₁ hrun₁.subset hW
    obtain ⟨W₂, hrun₂, hW₂⟩ := exists_run (hK := hK) (P₀ := P₀) (K₁ := K₁) (up := up) (κ := κ)
      (fun W' => W' ⊆ W₁ ∧ Pre W') (Concl t)
      (fun W' W'' h h' => ⟨h.trans h'.1, hPre W' W'' h h'.2⟩)
      (fun W' hW' hC => hstep t (mem_insert_self t T) W' hW'.2 hC) W₁ ⟨subset_rfl, hPre₁⟩
    refine ⟨W₂, hrun₁.trans hrun₂, fun s hs => ?_⟩
    rcases mem_insert.1 hs with rfl | hs
    · exact hW₂
    · exact hConcl s (mem_insert_of_mem hs) W₁ W₂ hrun₂.subset (hW₁ s hs)

end Running

section Steps

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

/-- **The removal rules of a test of one coordinate per place** (tests 1 and 2; Section 15.3):
if the test fails on `W` for the threshold `t`, some removal costs at most `κ` per point. With
`Γ = 8Cn³(4 + 6 log n)` the bound of Guth and Katz over the range, the first rule is used when
some partition has at least `T₁ > 0` points in classes of more than `m_b` points (its cost is
bounded by `hnum₁`, with `Inc` the bound (15.4) on the matches between classes of more than `m_h`
points), the second rule otherwise (its cost for a removed class of `G > t` points is bounded by
`hnum₂`). -/
theorem list_step {C K₁ up κ T₁ mb mh md t Inc : ℝ} {n : ℕ} (hC : 0 ≤ C)
    (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C) (hK₁ : 2 ≤ K₁) (hκ : 0 ≤ κ)
    {J : Finset (HeightOneSpectrum (𝓞 K))} {P₀ W : Finset K} (hWP : W ⊆ P₀) (hP₀ : #P₀ ≤ n)
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) (hW : ∀ x ∈ W, ∀ 𝔭 ∈ J, ∀ c, NInt hK a z₀ 𝔭 c x)
    (hmd : ∀ 𝔭 ∈ J, ∀ c, ∀ x ∈ W, (#(zcls hK a W {(𝔭, c)} x) : ℝ) ≤ md)
    (hT₁ : 0 < T₁) (hmb : 0 < mb) (hmhb : mh ≤ mb) (hfail : ¬ ListConcl hK a W J t)
    (hInc : ∀ (c : HeightOneSpectrum (𝓞 K) → Fin 2) (ε : Fin 2) (M : Finset (K × K)),
      (∀ g ∈ M, InRange hK P₀ ε K₁ up g ∧ ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1) →
      ∑ g ∈ M, (#(omatch hK P₀ ε g) : ℝ) * #(heavyMatches hK a W (graphZ J c) ε mh g) ≤ Inc)
    (hnum₁ : Inc + (√(2 * (C * (4 + 6 * Real.log (2 * n))) * n ^ 3 * (√mh / √mb)) *
        √(8 * C * n ^ 3 * (4 + 6 * Real.log n)) +
          n / mb * (8 * C * n ^ 3 * (4 + 6 * Real.log n) / K₁)) +
        #J * (2 * (C * (4 + 6 * Real.log (2 * n)) * ((2 * (√md * n)) * (2 * (√md * n)))) +
          8 * C * n ^ 3 * (4 + 6 * Real.log n) / K₁) ≤ κ * T₁)
    (hnum₂ : ∀ G : ℝ, t < G →
      √(2 * (C * (4 + 6 * Real.log (2 * n)) * (G * √G * (2 ^ #J * (√G * T₁ + √mb * n))))) *
        √(8 * C * n ^ 3 * (4 + 6 * Real.log n)) + 8 * C * n ^ 3 * (4 + 6 * Real.log n) / K₁ ≤
          κ * G) :
    ∃ G, StepOK hK P₀ K₁ up κ W G := by
  classical
  have hc0 : 0 ≤ C * (4 + 6 * Real.log (2 * n)) := by
    have := log_two_mul_nonneg n
    positivity
  have hWn : (#W : ℝ) ≤ n := by exact_mod_cast (card_le_card hWP).trans hP₀
  unfold ListConcl at hfail
  push Not at hfail
  obtain ⟨c₁, x₁, hx₁, hbig₁⟩ := hfail
  have hΓ : ∀ (ε : Fin 2) (M : Finset (K × K)), (∀ g ∈ M, InRange hK P₀ ε K₁ up g) →
      ∑ g ∈ M, (#(omatch hK P₀ ε g) : ℝ) ^ 2 ≤ 8 * C * n ^ 3 * (4 + 6 * Real.log n) :=
    fun ε M hM => sum_sq_range_le hC hGK hK₁ hP₀ ε M hM
  have hΓ₁ : ∀ (ε : Fin 2) (M : Finset (K × K)), (∀ g ∈ M, InRange hK P₀ ε K₁ up g) →
      ∑ g ∈ M, (#(omatch hK P₀ ε g) : ℝ) ≤ 8 * C * n ^ 3 * (4 + 6 * Real.log n) / K₁ :=
    fun ε M hM => sum_range_le (by linarith) ε M hM (hΓ ε M hM)
  by_cases hr1 : ∃ c, T₁ ≤ #(W.filter fun x => mb < #(zcls hK a W (graphZ J c) x))
  · -- the first rule
    obtain ⟨c, hc⟩ := hr1
    refine ⟨W.filter fun x => mb < #(zcls hK a W (graphZ J c) x), filter_subset _ _, ?_, ?_⟩
    · have : 0 < #(W.filter fun x => mb < #(zcls hK a W (graphZ J c) x)) := by
        exact_mod_cast hT₁.trans_le hc
      exact card_pos.1 this
    · intro ε M hM
      have h := rule1_cost (z₀ := z₀) hC hGK (J := J) (Z := graphZ J c)
        (fun q hq => (mem_graphZ.1 hq).1) hWP hP₀ ha hW hmb hmhb hmd ε M
        (fun g hg => (hM g hg).1) (hΓ ε M hM) (hΓ₁ ε M hM)
        (hInc c ε _ fun g hg => ⟨hM g (mem_filter.1 hg).1, (mem_filter.1 hg).2⟩)
      exact h.trans (hnum₁.trans (mul_le_mul_of_nonneg_left hc hκ))
  · -- the second rule: a largest class across the partitions
    push Not at hr1
    obtain ⟨cT, hcT⟩ : ∃ cT : Finset (HeightOneSpectrum (𝓞 K)) → HeightOneSpectrum (𝓞 K) → Fin 2,
        cT = fun T 𝔭 => if 𝔭 ∈ T then 1 else 0 := ⟨_, rfl⟩
    have hfin2 : ∀ s : Fin 2, s ≠ 1 → 0 = s := by decide
    have hcT' : ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2,
        graphZ J (cT (J.filter fun 𝔭 => c 𝔭 = 1)) = graphZ J c := by
      intro c
      refine graphZ_congr fun 𝔭 h𝔭 => ?_
      rw [hcT]
      simp only
      split_ifs with h
      · exact ((mem_filter.1 h).2).symm
      · exact hfin2 _ fun h' => h (mem_filter.2 ⟨h𝔭, h'⟩)
    obtain ⟨p₀, hp₀, hmax⟩ := exists_max_image (J.powerset ×ˢ W)
      (fun p => #(zcls hK a W (graphZ J (cT p.1)) p.2))
      ⟨(∅, x₁), mem_product.2 ⟨empty_mem_powerset J, hx₁⟩⟩
    have hx₀ : p₀.2 ∈ W := (mem_product.1 hp₀).2
    have hmaxc : ∀ (c : HeightOneSpectrum (𝓞 K) → Fin 2), ∀ x ∈ W,
        #(zcls hK a W (graphZ J c) x) ≤ #(zcls hK a W (graphZ J (cT p₀.1)) p₀.2) := by
      intro c x hx
      have h := hmax (J.filter fun 𝔭 => c 𝔭 = 1, x)
        (mem_product.2 ⟨mem_powerset.2 (filter_subset _ _), hx⟩)
      simp only at h
      rwa [hcT' c] at h
    have haZ : ∀ q ∈ graphZ J (cT p₀.1), a q.1 q.2 ≠ 0 := fun q hq =>
      ha q.1 (mem_graphZ.1 hq).1 q.2
    refine ⟨zcls hK a W (graphZ J (cT p₀.1)) p₀.2, zcls_subset _ _ _,
      ⟨p₀.2, self_mem_zcls haZ hx₀⟩, ?_⟩
    intro ε M hM
    have h := rule2_list_cost (z₀ := z₀) hC hGK hWP hP₀ ha hW (cT p₀.1) p₀.2 hmaxc
      (fun c => (hr1 c).le) ε M (fun g hg => (hM g hg).1) (hΓ ε M hM) (hΓ₁ ε M hM)
    have hG : t < #(zcls hK a W (graphZ J (cT p₀.1)) p₀.2) :=
      lt_of_lt_of_le hbig₁ (by exact_mod_cast hmaxc c₁ x₁ hx₁)
    refine h.trans (le_trans ?_ (hnum₂ _ hG))
    have hG0 : (0 : ℝ) ≤ #(zcls hK a W (graphZ J (cT p₀.1)) p₀.2) := Nat.cast_nonneg _
    have h1 : √(#(zcls hK a W (graphZ J (cT p₀.1)) p₀.2) : ℝ) * T₁ + √mb * #W ≤
        √(#(zcls hK a W (graphZ J (cT p₀.1)) p₀.2) : ℝ) * T₁ + √mb * n := by
      have := Real.sqrt_nonneg mb
      gcongr
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ #J)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity :
      (0 : ℝ) ≤ (#(zcls hK a W (graphZ J (cT p₀.1)) p₀.2) : ℝ) *
        √(#(zcls hK a W (graphZ J (cT p₀.1)) p₀.2) : ℝ))
    have h4 := mul_le_mul_of_nonneg_left h3 hc0
    have h5 := mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 2)
    have h6 := Real.sqrt_le_sqrt h5
    have h7 := mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg
      (8 * C * n ^ 3 * (4 + 6 * Real.log n)))
    linarith

/-- **The removal rules of test 3** (Section 15.3): if the test fails on `W` for the threshold
`t` at `𝔭` and every class of `W` for one coordinate at `𝔭` has at most `m_M` points (the
conclusion of test 1 there), some removal costs at most `κ` per point; as in `list_step`, with the
partition of both coordinates at `𝔭`. -/
theorem dbl_step {C K₁ up κ T₁ mb mh md mM t Inc : ℝ} {n : ℕ} (hC : 0 ≤ C)
    (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C) (hK₁ : 2 ≤ K₁) (hκ : 0 ≤ κ)
    {𝔭 : HeightOneSpectrum (𝓞 K)} {P₀ W : Finset K} (hWP : W ⊆ P₀) (hP₀ : #P₀ ≤ n)
    (ha : ∀ c, a 𝔭 c ≠ 0) (hW : ∀ x ∈ W, ∀ c, NInt hK a z₀ 𝔭 c x)
    (hmd : ∀ c, ∀ x ∈ W, (#(zcls hK a W {(𝔭, c)} x) : ℝ) ≤ md)
    (hone : ∀ c, ∀ x ∈ W, (#(zcls hK a W {(𝔭, c)} x) : ℝ) ≤ mM)
    (hT₁ : 0 < T₁) (hmb : 0 < mb) (hmhb : mh ≤ mb) (hfail : ¬ DblConcl hK a W 𝔭 t)
    (hInc : ∀ (ε : Fin 2) (M : Finset (K × K)),
      (∀ g ∈ M, InRange hK P₀ ε K₁ up g ∧ OUnit a 𝔭 ε g.1) →
      ∑ g ∈ M, (#(omatch hK P₀ ε g) : ℝ) * #(heavyMatches hK a W (bothZ 𝔭) ε mh g) ≤ Inc)
    (hnum₁ : Inc + (√(2 * (C * (4 + 6 * Real.log (2 * n))) * n ^ 3 * (√mh / √mb)) *
        √(8 * C * n ^ 3 * (4 + 6 * Real.log n)) +
          n / mb * (8 * C * n ^ 3 * (4 + 6 * Real.log n) / K₁)) +
        (1 : ℕ) * (2 * (C * (4 + 6 * Real.log (2 * n)) * ((2 * (√md * n)) * (2 * (√md * n)))) +
          8 * C * n ^ 3 * (4 + 6 * Real.log n) / K₁) ≤ κ * T₁)
    (hnum₂ : ∀ G : ℝ, t < G →
      (√(2 * (C * (4 + 6 * Real.log (2 * n)) * (G * √G * (√G * T₁ + √mb * n)))) *
        √(8 * C * n ^ 3 * (4 + 6 * Real.log n)) + 8 * C * n ^ 3 * (4 + 6 * Real.log n) / K₁) +
      (√(2 * (C * (4 + 6 * Real.log (2 * n)) * (G * √G * (2 * (√mM * n))))) *
        √(2 * (C * (4 + 6 * Real.log (2 * n)) * ((2 * (√mM * n)) * (2 * (√mM * n))))) +
          8 * C * n ^ 3 * (4 + 6 * Real.log n) / K₁) ≤ κ * G) :
    ∃ G, StepOK hK P₀ K₁ up κ W G := by
  classical
  have hc0 : 0 ≤ C * (4 + 6 * Real.log (2 * n)) := by
    have := log_two_mul_nonneg n
    positivity
  have hWn : (#W : ℝ) ≤ n := by exact_mod_cast (card_le_card hWP).trans hP₀
  unfold DblConcl at hfail
  push Not at hfail
  obtain ⟨x₁, hx₁, hbig₁⟩ := hfail
  have hΓ : ∀ (ε : Fin 2) (M : Finset (K × K)), (∀ g ∈ M, InRange hK P₀ ε K₁ up g) →
      ∑ g ∈ M, (#(omatch hK P₀ ε g) : ℝ) ^ 2 ≤ 8 * C * n ^ 3 * (4 + 6 * Real.log n) :=
    fun ε M hM => sum_sq_range_le hC hGK hK₁ hP₀ ε M hM
  have hΓ₁ : ∀ (ε : Fin 2) (M : Finset (K × K)), (∀ g ∈ M, InRange hK P₀ ε K₁ up g) →
      ∑ g ∈ M, (#(omatch hK P₀ ε g) : ℝ) ≤ 8 * C * n ^ 3 * (4 + 6 * Real.log n) / K₁ :=
    fun ε M hM => sum_range_le (by linarith) ε M hM (hΓ ε M hM)
  have haZ : ∀ q ∈ bothZ 𝔭, a q.1 q.2 ≠ 0 := fun q hq => by rw [mem_bothZ.1 hq]; exact ha q.2
  by_cases hr1 : T₁ ≤ #(W.filter fun x => mb < #(zcls hK a W (bothZ 𝔭) x))
  · -- the first rule
    refine ⟨W.filter fun x => mb < #(zcls hK a W (bothZ 𝔭) x), filter_subset _ _, ?_, ?_⟩
    · have : 0 < #(W.filter fun x => mb < #(zcls hK a W (bothZ 𝔭) x)) := by
        exact_mod_cast hT₁.trans_le hr1
      exact card_pos.1 this
    · intro ε M hM
      have h := rule1_cost (z₀ := z₀) hC hGK (J := {𝔭}) (Z := bothZ 𝔭)
        (fun q hq => mem_singleton.2 (mem_bothZ.1 hq)) hWP hP₀
        (fun 𝔮 h𝔮 => by rw [mem_singleton.1 h𝔮]; exact ha)
        (fun x hx 𝔮 h𝔮 => by rw [mem_singleton.1 h𝔮]; exact hW x hx) hmb hmhb
        (fun 𝔮 h𝔮 => by rw [mem_singleton.1 h𝔮]; exact hmd) ε M
        (fun g hg => (hM g hg).1) (hΓ ε M hM) (hΓ₁ ε M hM)
        (hInc ε _ fun g hg => ⟨hM g (mem_filter.1 hg).1,
          (mem_filter.1 hg).2 𝔭 (mem_singleton_self 𝔭)⟩)
      rw [card_singleton] at h
      exact h.trans (hnum₁.trans (mul_le_mul_of_nonneg_left hr1 hκ))
  · -- the second rule: a largest class
    push Not at hr1
    obtain ⟨x₀, hx₀, hmax⟩ := exists_max_image W (fun x => #(zcls hK a W (bothZ 𝔭) x))
      ⟨x₁, hx₁⟩
    refine ⟨zcls hK a W (bothZ 𝔭) x₀, zcls_subset _ _ _, ⟨x₀, self_mem_zcls haZ hx₀⟩, ?_⟩
    intro ε M hM
    have h := rule2_double_cost (z₀ := z₀) hC hGK hWP hP₀ ha hW hx₀ hmax hr1.le hone ε M
      (fun g hg => (hM g hg).1) (hΓ ε M hM) (hΓ₁ ε M hM)
    have hG : t < #(zcls hK a W (bothZ 𝔭) x₀) :=
      lt_of_lt_of_le hbig₁ (by exact_mod_cast hmax x₁ hx₁)
    refine h.trans (le_trans ?_ (hnum₂ _ hG))
    have hG0 : (0 : ℝ) ≤ #(zcls hK a W (bothZ 𝔭) x₀) := Nat.cast_nonneg _
    have hGG : (0 : ℝ) ≤ (#(zcls hK a W (bothZ 𝔭) x₀) : ℝ) * √(#(zcls hK a W (bothZ 𝔭) x₀) : ℝ) :=
      by positivity
    have h1 : √(#(zcls hK a W (bothZ 𝔭) x₀) : ℝ) * T₁ + √mb * #W ≤
        √(#(zcls hK a W (bothZ 𝔭) x₀) : ℝ) * T₁ + √mb * n := by
      have := Real.sqrt_nonneg mb
      gcongr
    have hA : √(2 * (C * (4 + 6 * Real.log (2 * n)) *
        ((#(zcls hK a W (bothZ 𝔭) x₀) : ℝ) * √(#(zcls hK a W (bothZ 𝔭) x₀) : ℝ) *
          (√(#(zcls hK a W (bothZ 𝔭) x₀) : ℝ) * T₁ + √mb * #W)))) ≤
        √(2 * (C * (4 + 6 * Real.log (2 * n)) *
          ((#(zcls hK a W (bothZ 𝔭) x₀) : ℝ) * √(#(zcls hK a W (bothZ 𝔭) x₀) : ℝ) *
            (√(#(zcls hK a W (bothZ 𝔭) x₀) : ℝ) * T₁ + √mb * n)))) := by
      refine Real.sqrt_le_sqrt ?_
      have := mul_le_mul_of_nonneg_left h1 hGG
      have := mul_le_mul_of_nonneg_left this hc0
      linarith
    have hM1 : 2 * (√mM * #W) ≤ 2 * (√mM * n) := by
      have := Real.sqrt_nonneg mM
      gcongr
    have hM0 : 0 ≤ 2 * (√mM * #W) := by positivity
    have hB : √(2 * (C * (4 + 6 * Real.log (2 * n)) *
        ((#(zcls hK a W (bothZ 𝔭) x₀) : ℝ) * √(#(zcls hK a W (bothZ 𝔭) x₀) : ℝ) *
          (2 * (√mM * #W))))) ≤
        √(2 * (C * (4 + 6 * Real.log (2 * n)) *
          ((#(zcls hK a W (bothZ 𝔭) x₀) : ℝ) * √(#(zcls hK a W (bothZ 𝔭) x₀) : ℝ) *
            (2 * (√mM * n))))) := by
      refine Real.sqrt_le_sqrt ?_
      have := mul_le_mul_of_nonneg_left hM1 hGG
      have := mul_le_mul_of_nonneg_left this hc0
      linarith
    have hB' : √(2 * (C * (4 + 6 * Real.log (2 * n)) * ((2 * (√mM * #W)) * (2 * (√mM * #W))))) ≤
        √(2 * (C * (4 + 6 * Real.log (2 * n)) * ((2 * (√mM * n)) * (2 * (√mM * n))))) := by
      refine Real.sqrt_le_sqrt ?_
      have := mul_le_mul hM1 hM1 hM0 (hM0.trans hM1)
      have := mul_le_mul_of_nonneg_left this hc0
      linarith
    have hΓ0 : 0 ≤ √(8 * C * n ^ 3 * (4 + 6 * Real.log n)) := Real.sqrt_nonneg _
    have e1 := mul_le_mul_of_nonneg_right hA hΓ0
    have e2 := mul_le_mul hB hB' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith

end Steps

end ArithmeticRigidity.AssertionB
