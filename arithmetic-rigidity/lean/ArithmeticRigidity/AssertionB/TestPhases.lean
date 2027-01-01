/-
The runs of the tests of Section 15 of Price's manuscript (Hexagon 2612.03581v1) at the parameters
of Section 15, from the incidence bound (15.4).

"Run all tests of type 1. Then run the intervals in increasing order, in each using test 3 and
test 2 in increasing order of list length, so required sublists have already been treated. While
the desired `D₀` fails in a test, use the following rules in order, recomputing masses on the
current set `P′`." (Section 15.3)

THIS FILE (Claude):
* `IncBound`, `IncTests`: **the incidence bound (15.4)** for one test on a set `W ⊆ P₀`, and for
  the three tests: for every `W ⊆ P₀` where a test fails (with its requirements: (15.1) on every
  proper sublist for test 2, the conclusion of test 1 at the place for test 3), every partition of
  the test, either orientation and motions of the range of the test (`K_* ≤ k_g ≤ n/L^{10⁶}` for
  test 1, `K_* ≤ k_g ≤ n/R^{0.5}` for tests 2 and 3, `R` the interval start) that are units at
  every place of the test, `∑_g k_g l_g ≤ C_b n³L^{−499}`, where `l_g` counts the matches between
  classes of more than `D₀L^{−1000}` points (heavy classes) of the source and target partitions.
* `TestSetting`: the setting of Section 15 for one set: the constant `C` of Guth and Katz,
  `L = log 2n ≥ 3`, `F ≥ L^{1000}`, `K₀ ≥ 240(C + 1)2^b`, `A ≥ 15000150 = 3C/2 + 150`, the
  normalizations `a, z₀` with all coordinates of `P₀` integral at the places of `Λ`, individual
  diffuseness `≤ nL^{−B}` (`B = 10⁸`), and (15.4).
* `TestSetting.list_step'`, `TestSetting.dbl_step'`: in that setting, a failing test allows a
  removal of cost at most `κ = K₀n²L^{−49}` per point.
* `TestSetting.phase_one`: **running test 1** at all places: a run from `P₀` to a set `U` with
  single coordinate classes of at most `nL^C/min(p, √n)` points.
* `TestSetting.interval_run`: **running one interval** from any `W ⊆ U`: test 3 at the eligible
  places of the interval, then test 2 by list length; at the end (15.1) holds for every list of
  two to `b` eligible places of the interval with distinct primes, and joint classes of both
  coordinates at each eligible place of the interval have at most `n/(pL^{100})` points.
-/
import ArithmeticRigidity.AssertionB.TestNumerics
import ArithmeticRigidity.AssertionB.GroupBounds

open Finset NumberField IsDedekindDomain

namespace ArithmeticRigidity.AssertionB

section Setting

variable {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K)
  (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K)

/-- **The incidence bound (15.4) for one test** on `W`, with source partition `Z` of the places
`J` of the test: for either orientation and every finite set of motions of the range
`K₁ ≤ k_g(P₀) ≤ up` that are units at every place of `J`, `∑ k_g(P₀) l_g ≤ X`, where `l_g` counts
the matches on `W` between classes of more than `m_h` points of `W`. -/
def IncBound (P₀ W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (J : Finset (HeightOneSpectrum (𝓞 K))) (K₁ up mh X : ℝ) : Prop :=
  ∀ (ε : Fin 2) (M : Finset (K × K)),
    (∀ g ∈ M, InRange hK P₀ ε K₁ up g ∧ ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1) →
    ∑ g ∈ M, (#(omatch hK P₀ ε g) : ℝ) * #(heavyMatches hK a W Z ε mh g) ≤ X

/-- **The incidence bound (15.4) for the three tests** on every `W ⊆ P₀` where the test fails,
for every partition of the test, with `C_b n³L^{−499}` on the right. Test 1 at a place of `Λ`
uses the range `K_* ≤ k_g ≤ n/L^{10⁶}`; tests 2 and 3 use eligible places of the interval `i`
(test 2: two to `b` of them with distinct primes, (15.1) on every proper sublist; test 3: the
conclusion of test 1 at the place) and the range `K_* ≤ k_g ≤ n/R_i^{0.5}`. -/
def IncTests (P₀ : Finset K) (Λ : Finset (HeightOneSpectrum (𝓞 K))) (n b : ℕ) (A Cb : ℝ) :
    Prop :=
  ∀ W ⊆ P₀,
    (∀ 𝔭 ∈ Λ, ¬ ListConcl hK a W {𝔭} (listThr n {𝔭}) →
      ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2,
        IncBound hK a P₀ W (graphZ {𝔭} c) {𝔭} (kStar n) (n / Real.log (2 * n) ^ (1000000 : ℕ))
          (listThr n {𝔭} / Real.log (2 * n) ^ (1000 : ℕ))
          (Cb * n ^ 3 * Real.log (2 * n) ^ (-499 : ℝ))) ∧
    (∀ (i : ℕ) (J : Finset (HeightOneSpectrum (𝓞 K))), J ⊆ Λ →
      (∀ 𝔭 ∈ J, InIv n A i (resChar 𝔭.asIdeal)) → 2 ≤ #J → #J ≤ b →
      Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J →
      (∀ I ⊂ J, ListConcl hK a W I (listThr n I)) → ¬ ListConcl hK a W J (listThr n J) →
      ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2,
        IncBound hK a P₀ W (graphZ J c) J (kStar n) (n / ivStart n A i ^ (1 / 2 : ℝ))
          (listThr n J / Real.log (2 * n) ^ (1000 : ℕ))
          (Cb * n ^ 3 * Real.log (2 * n) ^ (-499 : ℝ))) ∧
    (∀ (i : ℕ), ∀ 𝔭 ∈ Λ, InIv n A i (resChar 𝔭.asIdeal) →
      ListConcl hK a W {𝔭} (listThr n {𝔭}) → ¬ DblConcl hK a W 𝔭 (dblThr n 𝔭) →
      IncBound hK a P₀ W (bothZ 𝔭) {𝔭} (kStar n) (n / ivStart n A i ^ (1 / 2 : ℝ))
        (dblThr n 𝔭 / Real.log (2 * n) ^ (1000 : ℕ))
        (Cb * n ^ 3 * Real.log (2 * n) ^ (-499 : ℝ)))

/-- **The setting of Section 15 for one set** `P₀` of `n`-point scale: the constant `C` of Guth
and Katz, `L = log 2n ≥ 3`, `F ≥ L^{1000}`, `K₀ ≥ 240(C + 1)2^b`, `C_b ≤ L`, `A ≥ 15000150`,
nonzero normalizations `a` with all coordinates of `P₀` integral at the places of `Λ` (over primes
`p > L^A`), individual diffuseness `≤ nL^{−B}` with `B = 10⁸`, and (15.4). -/
structure TestSetting (z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K) (P₀ : Finset K)
    (Λ : Finset (HeightOneSpectrum (𝓞 K))) (n b : ℕ) (A C K₀ Cb : ℝ) : Prop where
  hC : 0 ≤ C
  hGK : ∀ Q : Finset ℂ, RichMotionTail Q C
  hL : 3 ≤ Real.log (2 * n)
  hF : Real.log (2 * n) ^ 1000 ≤ bigF n
  hK₀ : 240 * (C + 1) * 2 ^ b ≤ K₀
  hCb : Cb ≤ Real.log (2 * n)
  hb : 1 ≤ b
  hA : 15000150 ≤ A
  hP₀ : #P₀ ≤ n
  ha : ∀ 𝔭 ∈ Λ, ∀ c, a 𝔭 c ≠ 0
  hint : ∀ x ∈ P₀, ∀ 𝔭 ∈ Λ, ∀ c, NInt hK a z₀ 𝔭 c x
  hdiff : ∀ 𝔭 ∈ Λ, ∀ c, ∀ x ∈ P₀,
    (#(P₀.filter fun y => SameRes hK a 𝔭 c x y) : ℝ) ≤ n * Real.log (2 * n) ^ (-(10 ^ 8 : ℝ))
  hΛ : ∀ 𝔭 ∈ Λ, Real.log (2 * n) ^ A < resChar 𝔭.asIdeal
  inc : IncTests hK a P₀ Λ n b A Cb

/-- The conclusions of the tests of the interval `i` on `W`: joint classes of both coordinates at
each eligible place of the interval of at most `n/(pL^{100})` points, and (15.1) for every list of
two to `b` eligible places of the interval with distinct primes. -/
def IvConcl (W : Finset K) (Λ : Finset (HeightOneSpectrum (𝓞 K))) (n b : ℕ) (A : ℝ) (i : ℕ) :
    Prop :=
  (∀ 𝔭 ∈ Λ, InIv n A i (resChar 𝔭.asIdeal) → DblConcl hK a W 𝔭 (dblThr n 𝔭)) ∧
  (∀ J ⊆ Λ, (∀ 𝔭 ∈ J, InIv n A i (resChar 𝔭.asIdeal)) → 2 ≤ #J → #J ≤ b →
    Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J →
    ListConcl hK a W J (listThr n J))

variable {hK a}

theorem IvConcl.mono {W W' : Finset K} (h : W' ⊆ W) {Λ : Finset (HeightOneSpectrum (𝓞 K))}
    {n b : ℕ} {A : ℝ} {i : ℕ} (hW : IvConcl hK a W Λ n b A i) : IvConcl hK a W' Λ n b A i :=
  ⟨fun 𝔭 h𝔭 hiv => (hW.1 𝔭 h𝔭 hiv).mono h,
    fun J hJ hiv h2 hb hinj => (hW.2 J hJ hiv h2 hb hinj).mono h⟩

variable {z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {P₀ : Finset K}
  {Λ : Finset (HeightOneSpectrum (𝓞 K))} {n b : ℕ} {A C K₀ Cb : ℝ}

namespace TestSetting

variable (hS : TestSetting hK a z₀ P₀ Λ n b A C K₀ Cb)
include hS

theorem four_le : 4 ≤ n := four_le_of_log hS.hL

theorem one_le_n : (1 : ℝ) ≤ n := by
  have := hS.four_le
  exact_mod_cast (show 1 ≤ n by omega)

theorem resChar_pos {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∈ Λ) :
    (0 : ℝ) < resChar 𝔭.asIdeal := by
  have hL0 : 0 < Real.log (2 * n) := by linarith [hS.hL]
  exact lt_trans (Real.rpow_pos_of_pos hL0 A) (hS.hΛ 𝔭 h𝔭)

/-- `p ≥ L^{15000150}` at the places of `Λ`. -/
theorem pow_le_resChar {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∈ Λ) :
    Real.log (2 * n) ^ (15000150 : ℕ) ≤ resChar 𝔭.asIdeal := by
  have hL1 : 1 ≤ Real.log (2 * n) := by linarith [hS.hL]
  have h := Real.rpow_le_rpow_of_exponent_le hL1 hS.hA
  rw [show ((15000150 : ℝ)) = ((15000150 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  exact h.trans (hS.hΛ 𝔭 h𝔭).le

/-- Individual diffuseness on subsets: classes of one coordinate at one place of `Λ` in `W ⊆ P₀`
have at most `nL^{−300}` points. -/
theorem md_le {W : Finset K} (hWP : W ⊆ P₀) {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∈ Λ)
    (c : Fin 2) {x : K} (hx : x ∈ W) :
    (#(zcls hK a W {(𝔭, c)} x) : ℝ) ≤ n / Real.log (2 * n) ^ 300 := by
  have hL0 : 0 < Real.log (2 * n) := by linarith [hS.hL]
  have hL1 : 1 ≤ Real.log (2 * n) := by linarith [hS.hL]
  have hsub : zcls hK a W {(𝔭, c)} x ⊆ P₀.filter fun y => SameRes hK a 𝔭 c x y := by
    intro y hy
    obtain ⟨hyW, hy⟩ := mem_zcls.1 hy
    exact mem_filter.2 ⟨hWP hyW, hy (𝔭, c) (mem_singleton_self _)⟩
  have h1 : (#(zcls hK a W {(𝔭, c)} x) : ℝ) ≤ #(P₀.filter fun y => SameRes hK a 𝔭 c x y) := by
    exact_mod_cast card_le_card hsub
  have h2 := hS.hdiff 𝔭 h𝔭 c x (hWP hx)
  rw [show (-(10 ^ 8 : ℝ)) = -((10 ^ 8 : ℕ) : ℝ) by norm_num,
    rpow_neg_natCast_eq hL0.le, mul_one_div] at h2
  refine h1.trans (h2.trans ?_)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (pow_le_pow_right₀ hL1 (by norm_num))

/-- The empty list: its only class is the whole set, of at most `n ≤ nL^C` points. -/
theorem listConcl_empty {W : Finset K} (hWP : W ⊆ P₀) :
    ListConcl hK a W ∅ (listThr (K := K) n ∅) := by
  intro c x _
  have hL1 : 1 ≤ Real.log (2 * n) := by linarith [hS.hL]
  have hs1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hS.one_le_n
  have hW : (#(zcls hK a W (graphZ ∅ c) x) : ℝ) ≤ n := by
    have : #(zcls hK a W (graphZ ∅ c) x) ≤ n :=
      (card_le_card (zcls_subset _ _ _)).trans ((card_le_card hWP).trans hS.hP₀)
    exact_mod_cast this
  refine hW.trans ?_
  unfold listThr
  rw [prod_empty, min_eq_left hs1, div_one]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hL1)

/-- **A failing test of one coordinate per place** (tests 1 and 2) allows a removal of cost at
most `κ = K₀n²L^{−49}` per point, in any range `K_* ≤ k_g ≤ up` for which (15.4) holds. -/
theorem list_step' {J : Finset (HeightOneSpectrum (𝓞 K))} (hJ : J ⊆ Λ) (hJb : #J ≤ b)
    {W : Finset K} (hWP : W ⊆ P₀) {up : ℝ} (hfail : ¬ ListConcl hK a W J (listThr n J))
    (hInc : ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2,
      IncBound hK a P₀ W (graphZ J c) J (kStar n) up
        (listThr n J / Real.log (2 * n) ^ (1000 : ℕ))
        (Cb * n ^ 3 * Real.log (2 * n) ^ (-499 : ℝ))) :
    ∃ G, StepOK hK P₀ (kStar n) up (K₀ * n ^ 2 / Real.log (2 * n) ^ 49) W G := by
  classical
  have hL := hS.hL
  have hn4 := hS.four_le
  have hn1 := hS.one_le_n
  have hn0 : (0 : ℝ) < n := by linarith
  have hL0 : 0 < Real.log (2 * (n : ℝ)) := by linarith
  have hL1 : 1 ≤ Real.log (2 * (n : ℝ)) := by linarith
  have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hs1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hn1
  have hlg : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hlg' : Real.log (n : ℝ) ≤ Real.log (2 * n) := Real.log_le_log hn0 (by linarith)
  have hK₀0 : 0 ≤ K₀ := le_trans (by have := hS.hC; positivity) hS.hK₀
  have hq : 0 < ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) :=
    prod_pos fun 𝔭 h𝔭 => hS.resChar_pos (hJ h𝔭)
  set m := min (∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)) (Real.sqrt n) with hm
  have hm0 : 0 < m := lt_min hq (by positivity)
  have hms : m ≤ Real.sqrt n := min_le_right _ _
  have hLC : 1 ≤ Real.log (2 * (n : ℝ)) ^ (10000000 : ℕ) := one_le_pow₀ hL1
  have ht0 : 0 < listThr n J := by
    unfold listThr
    rw [← hm]
    positivity
  have hnt : (n : ℝ) / listThr n J ≤ Real.sqrt n := by
    unfold listThr
    rw [← hm]
    calc (n : ℝ) / (n * Real.log (2 * n) ^ (10000000 : ℕ) / m)
        = m / Real.log (2 * n) ^ (10000000 : ℕ) := by field_simp
      _ ≤ m := div_le_self hm0.le hLC
      _ ≤ Real.sqrt n := hms
  have hs0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
  have hts : Real.sqrt n ≤ listThr n J := by
    have h := (div_le_iff₀ ht0).1 hnt
    by_contra hcon
    push Not at hcon
    have h2 := mul_lt_mul_of_pos_left hcon hs0
    rw [hsn] at h2
    linarith
  have hnmb : (n : ℝ) / (listThr n J / Real.log (2 * n) ^ 200) ≤
      Real.sqrt n * Real.log (2 * n) ^ 300 := by
    calc (n : ℝ) / (listThr n J / Real.log (2 * n) ^ 200)
        = n / listThr n J * Real.log (2 * n) ^ 200 := by field_simp
      _ ≤ Real.sqrt n * Real.log (2 * n) ^ 300 :=
          mul_le_mul hnt (pow_le_pow_right₀ hL1 (by norm_num)) (by positivity) (by positivity)
  have hmh : listThr n J / Real.log (2 * n) ^ 200 / Real.log (2 * n) ^ 800 =
      listThr n J / Real.log (2 * n) ^ (1000 : ℕ) := by
    rw [div_div, ← pow_add]
  have h2J : (2 : ℝ) ^ #J ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hJb
  refine list_step (z₀ := z₀) (C := C) (K₁ := kStar n) (up := up)
    (κ := K₀ * n ^ 2 / Real.log (2 * n) ^ 49) (T₁ := n / Real.log (2 * n) ^ 100)
    (mb := listThr n J / Real.log (2 * n) ^ 200)
    (mh := listThr n J / Real.log (2 * n) ^ 200 / Real.log (2 * n) ^ 800)
    (md := n / Real.log (2 * n) ^ 300) (t := listThr n J)
    (Inc := Cb * n ^ 3 * Real.log (2 * n) ^ (-499 : ℝ)) hS.hC hS.hGK (two_le_kStar hn4)
    (by positivity) hWP hS.hP₀ (fun 𝔭 h𝔭 => hS.ha 𝔭 (hJ h𝔭))
    (fun x hx 𝔭 h𝔭 => hS.hint x (hWP hx) 𝔭 (hJ h𝔭))
    (fun 𝔭 h𝔭 c x hx => hS.md_le hWP (hJ h𝔭) c hx) (by positivity) (by positivity)
    (div_le_self (by positivity) (one_le_pow₀ hL1)) hfail
    (fun c ε M hM => by rw [hmh]; exact hInc c ε M hM) ?_ ?_
  · exact rule1_num hS.hC hL hS.hF hn1 hs1 hS.hK₀ hJb hS.hCb (by positivity) (by positivity)
      le_rfl hnmb hlg hlg'
  · intro G hG
    have e1 := rule2_sqrt_num (lg := Real.log n) hS.hC hL hn0.le hS.hK₀ ht0 hG (by positivity)
      h2J hlg hlg'
    have e2 := range_moment_num (lg := Real.log n) (G := G) hS.hC hL hS.hF (by positivity) hsn
      hS.hK₀ (hts.trans hG.le) hlg'
    have hG0 : 0 ≤ K₀ * n ^ 2 / Real.log (2 * n) ^ 49 * G := by
      have : 0 < G := ht0.trans hG
      positivity
    unfold kStar
    linarith

/-- **A failing test 3** at an eligible place of `Λ`, where the conclusion of test 1 holds,
allows a removal of cost at most `κ = K₀n²L^{−49}` per point, in any range `K_* ≤ k_g ≤ up` for
which (15.4) holds. -/
theorem dbl_step' {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∈ Λ) {i : ℕ}
    (hiv : InIv n A i (resChar 𝔭.asIdeal)) {W : Finset K} (hWP : W ⊆ P₀) {up : ℝ}
    (hone : ListConcl hK a W {𝔭} (listThr n {𝔭})) (hfail : ¬ DblConcl hK a W 𝔭 (dblThr n 𝔭))
    (hInc : IncBound hK a P₀ W (bothZ 𝔭) {𝔭} (kStar n) up
      (dblThr n 𝔭 / Real.log (2 * n) ^ (1000 : ℕ))
      (Cb * n ^ 3 * Real.log (2 * n) ^ (-499 : ℝ))) :
    ∃ G, StepOK hK P₀ (kStar n) up (K₀ * n ^ 2 / Real.log (2 * n) ^ 49) W G := by
  classical
  have hL := hS.hL
  have hn4 := hS.four_le
  have hn1 := hS.one_le_n
  have hn0 : (0 : ℝ) < n := by linarith
  have hL0 : 0 < Real.log (2 * (n : ℝ)) := by linarith
  have hL1 : 1 ≤ Real.log (2 * (n : ℝ)) := by linarith
  have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hs0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
  have hs1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hn1
  have hlg : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hlg' : Real.log (n : ℝ) ≤ Real.log (2 * n) := Real.log_le_log hn0 (by linarith)
  have hK₀0 : 0 ≤ K₀ := le_trans (by have := hS.hC; positivity) hS.hK₀
  have hp0 := hS.resChar_pos h𝔭
  have hpL := hS.pow_le_resChar h𝔭
  set p := (resChar 𝔭.asIdeal : ℝ) with hpdef
  have hF0 : 0 < bigF n := bigF_pos n
  have hpe : p ≤ Real.sqrt n / bigF n ^ 20 := hiv.2.2
  have hps : p ≤ Real.sqrt n := hpe.trans (eligBound_le_sqrt n)
  have hF20 : Real.log (2 * (n : ℝ)) ^ 100 ≤ bigF n ^ 20 := by
    have h1 : Real.log (2 * (n : ℝ)) ^ 5 ≤ bigF n :=
      le_trans (pow_le_pow_right₀ hL1 (by norm_num)) hS.hF
    calc Real.log (2 * (n : ℝ)) ^ 100 = (Real.log (2 * (n : ℝ)) ^ 5) ^ 20 := by rw [← pow_mul]
      _ ≤ bigF n ^ 20 := pow_le_pow_left₀ (by positivity) h1 20
  have hpL100 : p * Real.log (2 * n) ^ 100 ≤ Real.sqrt n := by
    calc p * Real.log (2 * n) ^ 100 ≤ Real.sqrt n / bigF n ^ 20 * bigF n ^ 20 := by gcongr
      _ = Real.sqrt n := by field_simp
  have ht0 : 0 < dblThr n 𝔭 := by
    unfold dblThr
    rw [← hpdef]
    positivity
  have hts : Real.sqrt n ≤ dblThr n 𝔭 := by
    unfold dblThr
    rw [← hpdef, le_div_iff₀ (by positivity)]
    calc Real.sqrt n * (p * Real.log (2 * n) ^ 100) ≤ Real.sqrt n * Real.sqrt n := by gcongr
      _ = n := hsn
  have hnmb : (n : ℝ) / (dblThr n 𝔭 / Real.log (2 * n) ^ 200) ≤
      Real.sqrt n * Real.log (2 * n) ^ 300 := by
    unfold dblThr
    rw [← hpdef]
    calc (n : ℝ) / (n / (p * Real.log (2 * n) ^ 100) / Real.log (2 * n) ^ 200)
        = p * Real.log (2 * n) ^ 300 := by field_simp
      _ ≤ Real.sqrt n * Real.log (2 * n) ^ 300 := by gcongr
  have hmh : dblThr n 𝔭 / Real.log (2 * n) ^ 200 / Real.log (2 * n) ^ 800 =
      dblThr n 𝔭 / Real.log (2 * n) ^ (1000 : ℕ) := by
    rw [div_div, ← pow_add]
  have hmM : listThr n {𝔭} = n * Real.log (2 * n) ^ (10000000 : ℕ) / p := by
    unfold listThr
    rw [prod_singleton, ← hpdef, min_eq_left hps]
  have hone' : ∀ c, ∀ x ∈ W, (#(zcls hK a W {(𝔭, c)} x) : ℝ) ≤ listThr n {𝔭} := by
    intro c x hx
    have h := hone (fun _ => c) x hx
    rwa [graphZ_singleton] at h
  have hb1 : 1 ≤ b := hS.hb
  refine dbl_step (z₀ := z₀) (C := C) (K₁ := kStar n) (up := up)
    (κ := K₀ * n ^ 2 / Real.log (2 * n) ^ 49) (T₁ := n / Real.log (2 * n) ^ 100)
    (mb := dblThr n 𝔭 / Real.log (2 * n) ^ 200)
    (mh := dblThr n 𝔭 / Real.log (2 * n) ^ 200 / Real.log (2 * n) ^ 800)
    (md := n / Real.log (2 * n) ^ 300) (mM := listThr n {𝔭}) (t := dblThr n 𝔭)
    (Inc := Cb * n ^ 3 * Real.log (2 * n) ^ (-499 : ℝ)) hS.hC hS.hGK (two_le_kStar hn4)
    (by positivity) hWP hS.hP₀ (hS.ha 𝔭 h𝔭) (fun x hx => hS.hint x (hWP hx) 𝔭 h𝔭)
    (fun c x hx => hS.md_le hWP h𝔭 c hx) hone' (by positivity) (by positivity)
    (div_le_self (by positivity) (one_le_pow₀ hL1)) hfail
    (fun ε M hM => by
      rw [hmh]
      exact hInc ε M fun g hg => ⟨(hM g hg).1, fun 𝔮 h𝔮 => by
        rw [mem_singleton.1 h𝔮]; exact (hM g hg).2⟩) ?_ ?_
  · exact rule1_num (j := 1) hS.hC hL hS.hF hn1 hs1 hS.hK₀ hb1 hS.hCb (by positivity)
      (by positivity) le_rfl hnmb hlg hlg'
  · intro G hG
    have hG0 : 0 < G := ht0.trans hG
    have e1 := rule2_sqrt_num (lg := Real.log n) (e := 1) hS.hC hL hn0.le hS.hK₀ ht0 hG
      (by norm_num) (one_le_pow₀ (by norm_num)) hlg hlg'
    rw [one_mul] at e1
    have e2 := range_moment_num (lg := Real.log n) (G := G) hS.hC hL hS.hF hs0 hsn
      hS.hK₀ (hts.trans hG.le) hlg'
    have hmM₁ : listThr n {𝔭} ≤ G * Real.log (2 * n) ^ 10000100 := by
      rw [hmM]
      have h1 : (n : ℝ) / (p * Real.log (2 * n) ^ 100) ≤ G := by
        have hG' : dblThr n 𝔭 ≤ G := hG.le
        unfold dblThr at hG'
        rwa [← hpdef] at hG'
      have h2 : (n : ℝ) / (p * Real.log (2 * n) ^ 100) * Real.log (2 * n) ^ 10000100 ≤
          G * Real.log (2 * n) ^ 10000100 := mul_le_mul_of_nonneg_right h1 (by positivity)
      calc (n : ℝ) * Real.log (2 * n) ^ (10000000 : ℕ) / p
          = n / (p * Real.log (2 * n) ^ 100) * Real.log (2 * n) ^ 10000100 := by
            field_simp
        _ ≤ G * Real.log (2 * n) ^ 10000100 := h2
    have hmM₂ : listThr n {𝔭} ≤ n / Real.log (2 * n) ^ 5000150 := by
      rw [hmM]
      calc (n : ℝ) * Real.log (2 * n) ^ (10000000 : ℕ) / p
          ≤ n * Real.log (2 * n) ^ (10000000 : ℕ) / Real.log (2 * n) ^ (15000150 : ℕ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpL
        _ = n / Real.log (2 * n) ^ 5000150 := by field_simp
    have e3 := dbl_nonunit_num (b := b) hS.hC hL hn0.le hS.hK₀ hG0
      (by rw [hmM]; positivity) hmM₁ hmM₂
    have hκG : 0 ≤ K₀ * n ^ 2 / Real.log (2 * n) ^ 49 * G := by positivity
    unfold kStar
    linarith

/-- **Running test 1 at all places** of `Λ` (Section 15.3), in the range `K_* ≤ k_g ≤ n/L^{10⁶}`:
a run of removals from `P₀` to a set `U` on which every class of one coordinate at a place of
`Λ` has at most `nL^C/min(p, √n)` points. -/
theorem phase_one :
    ∃ U, RunTo hK P₀ (kStar n) (n / Real.log (2 * n) ^ (1000000 : ℕ))
      (K₀ * n ^ 2 / Real.log (2 * n) ^ 49) P₀ U ∧
      ∀ 𝔭 ∈ Λ, ListConcl hK a U {𝔭} (listThr n {𝔭}) :=
  exists_run_all (hK := hK) (P₀ := P₀) (K₁ := kStar n)
    (up := n / Real.log (2 * n) ^ (1000000 : ℕ)) (κ := K₀ * n ^ 2 / Real.log (2 * n) ^ 49) Λ
    (fun W => W ⊆ P₀) (fun 𝔭 W => ListConcl hK a W {𝔭} (listThr n {𝔭}))
    (fun _ _ h hW => h.trans hW) (fun _ _ _ _ h hW => hW.mono h)
    (fun 𝔭 h𝔭 W hW hC => hS.list_step' (singleton_subset_iff.2 h𝔭)
      (by rw [card_singleton]; exact hS.hb) hW hC ((hS.inc W hW).1 𝔭 h𝔭 hC))
    P₀ subset_rfl

/-- **Running the interval `i`** (Section 15.3), in the range `K_* ≤ k_g ≤ n/R_i^{0.5}`, from any
`W ⊆ U`, where `U ⊆ P₀` satisfies the conclusions of test 1: first test 3 at the eligible places
of the interval, then test 2 by increasing list length, so that the required sublists have
already been treated. -/
theorem interval_run {U : Finset K} (hUP : U ⊆ P₀)
    (hU : ∀ 𝔭 ∈ Λ, ListConcl hK a U {𝔭} (listThr n {𝔭})) (i : ℕ) :
    ∀ W ⊆ U, ∃ W', RunTo hK P₀ (kStar n) (n / ivStart n A i ^ (1 / 2 : ℝ))
      (K₀ * n ^ 2 / Real.log (2 * n) ^ 49) W W' ∧ IvConcl hK a W' Λ n b A i := by
  classical
  intro W₀ hW₀
  -- test 3 at the eligible places of the interval
  obtain ⟨W₁, hrun₁, hW₁⟩ := exists_run_all (hK := hK) (P₀ := P₀) (K₁ := kStar n)
    (up := n / ivStart n A i ^ (1 / 2 : ℝ)) (κ := K₀ * n ^ 2 / Real.log (2 * n) ^ 49)
    (Λ.filter fun 𝔭 => InIv n A i (resChar 𝔭.asIdeal)) (fun W => W ⊆ W₀)
    (fun 𝔭 W => DblConcl hK a W 𝔭 (dblThr n 𝔭))
    (fun _ _ h hW => h.trans hW) (fun _ _ _ _ h hW => hW.mono h)
    (fun 𝔭 h𝔭 W hW hC => by
      obtain ⟨h𝔭Λ, hiv⟩ := mem_filter.1 h𝔭
      have hWU : W ⊆ U := hW.trans hW₀
      have hWP : W ⊆ P₀ := hWU.trans hUP
      have hone := (hU 𝔭 h𝔭Λ).mono hWU
      exact hS.dbl_step' h𝔭Λ hiv hWP hone hC ((hS.inc W hWP).2.2 i 𝔭 h𝔭Λ hiv hone hC))
    W₀ subset_rfl
  -- test 2 by list length
  have key : ∀ ℓ : ℕ, ∃ W', RunTo hK P₀ (kStar n) (n / ivStart n A i ^ (1 / 2 : ℝ))
      (K₀ * n ^ 2 / Real.log (2 * n) ^ 49) W₁ W' ∧
      ∀ J ⊆ Λ, (∀ 𝔭 ∈ J, InIv n A i (resChar 𝔭.asIdeal)) → 2 ≤ #J → #J ≤ b → #J ≤ ℓ →
        Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J →
        ListConcl hK a W' J (listThr n J) := by
    intro ℓ
    induction ℓ with
    | zero => exact ⟨W₁, RunTo.refl W₁, fun J _ _ h2 _ h0 _ => absurd (h2.trans h0) (by omega)⟩
    | succ ℓ ih =>
      obtain ⟨W₂, hrun₂, hW₂⟩ := ih
      obtain ⟨W₃, hrun₃, hW₃⟩ := exists_run_all (hK := hK) (P₀ := P₀) (K₁ := kStar n)
        (up := n / ivStart n A i ^ (1 / 2 : ℝ)) (κ := K₀ * n ^ 2 / Real.log (2 * n) ^ 49)
        ((Λ.filter fun 𝔭 => InIv n A i (resChar 𝔭.asIdeal)).powerset.filter fun J =>
          #J = ℓ + 1 ∧ 2 ≤ #J ∧ #J ≤ b ∧
            Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J)
        (fun W => W ⊆ W₂) (fun J W => ListConcl hK a W J (listThr n J))
        (fun _ _ h hW => h.trans hW) (fun _ _ _ _ h hW => hW.mono h)
        (fun J hJ W hW hC => by
          obtain ⟨hJp, hJℓ, hJ2, hJb, hJinj⟩ := mem_filter.1 hJ
          have hJ' := mem_powerset.1 hJp
          have hJΛ : J ⊆ Λ := fun 𝔭 h => (mem_filter.1 (hJ' h)).1
          have hJiv : ∀ 𝔭 ∈ J, InIv n A i (resChar 𝔭.asIdeal) := fun 𝔭 h =>
            (mem_filter.1 (hJ' h)).2
          have hWU : W ⊆ U := hW.trans (hrun₂.subset.trans (hrun₁.subset.trans hW₀))
          have hWP : W ⊆ P₀ := hWU.trans hUP
          have hpre : ∀ I ⊂ J, ListConcl hK a W I (listThr n I) := by
            intro I hI
            have hIJ : I ⊆ J := hI.subset
            have hIc : #I < #J := card_lt_card hI
            rcases Nat.lt_or_ge #I 2 with hI2 | hI2
            · rcases Nat.lt_or_ge #I 1 with hI1 | hI1
              · rw [card_eq_zero.1 (show #I = 0 by omega)]
                exact hS.listConcl_empty hWP
              · obtain ⟨𝔭, rfl⟩ := card_eq_one.1 (show #I = 1 by omega)
                exact (hU 𝔭 (hJΛ (hIJ (mem_singleton_self 𝔭)))).mono hWU
            · exact (hW₂ I (hIJ.trans hJΛ) (fun 𝔭 h => hJiv 𝔭 (hIJ h)) hI2 (by omega)
                (by omega) (hJinj.mono (coe_subset.2 hIJ))).mono hW
          exact hS.list_step' hJΛ hJb hWP hC
            ((hS.inc W hWP).2.1 i J hJΛ hJiv hJ2 hJb hJinj hpre hC))
        W₂ subset_rfl
      refine ⟨W₃, hrun₂.trans hrun₃, fun J hJΛ hJiv hJ2 hJb hJℓ hJinj => ?_⟩
      rcases Nat.lt_or_ge #J (ℓ + 1) with h | h
      · exact (hW₂ J hJΛ hJiv hJ2 hJb (by omega) hJinj).mono hrun₃.subset
      · exact hW₃ J (mem_filter.2 ⟨mem_powerset.2 fun 𝔭 h => mem_filter.2 ⟨hJΛ h, hJiv 𝔭 h⟩,
          by omega, hJ2, hJb, hJinj⟩)
  obtain ⟨W', hrun', hW'⟩ := key b
  refine ⟨W', hrun₁.trans hrun', fun 𝔭 h𝔭 hiv => ?_,
    fun J hJΛ hJiv hJ2 hJb hJinj => hW' J hJΛ hJiv hJ2 hJb hJb hJinj⟩
  exact (hW₁ 𝔭 (mem_filter.2 ⟨h𝔭, hiv⟩)).mono hrun'.subset

end TestSetting

end Setting

end ArithmeticRigidity.AssertionB
