/-
Part I: Corollary E in full (`qr:cor:introE`, proved in the paper as Corollaries
`qr:cor:extremizers` and `qr:cor:exactk`).

`ErdosFishburn.lean` has the main statement on Goel's hypothesis (`corollaryE_of_inputs`).
Here: the main statement for an arbitrary rigidity threshold (`corollaryE_general`), hence the
form on Hypothesis P with `ϑ > c_△ / (0.9 c_□)`; statements (i), (ii), (iii); and the statement
that the proportion `c_△ / c_□` cannot be lowered. See the summary at the end of the file.
-/
import ArithmeticRigidity.ErdosFishburn
import ArithmeticRigidity.PriceDeduction
import ArithmeticRigidity.PartI.TheoremDFull

namespace ArithmeticRigidity

namespace PartI

open Complex PartII Filter Constants

/-- `c_△ < 0.9 c_□` (paper: `0.70449… < 0.87573…`, from `qr:eq:enclosures`; needed for the form
of Corollary E on Hypothesis P, Remark `qr:rem:proportions`(2)). Proved from `P₃ ≤ 5/3` and
`P₄ ≥ 9/8`. -/
theorem cTri_lt_nine_tenths_cSq : cTri < 0.9 * cSq := by
  have h2 := eulerProd_three_le
  have h1 := one_le_eulerProd_three
  have h4 := le_eulerProd_four
  have hpi := Real.pi_pos
  have h3 : Real.sqrt 3 < 1.75 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h30 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hS0 : 0 < cSq := cTri_pos.trans cTri_lt_cSq
  have hT2 : cTri ^ 2 = 2 * Real.sqrt 3 / Real.pi ^ 2 * eulerProd 3 2 := by
    unfold cTri
    exact Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))
  have hS2 : cSq ^ 2 = 8 / Real.pi ^ 2 * eulerProd 4 3 := by
    unfold cSq
    exact Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))
  apply (pow_lt_pow_iff_left₀ cTri_pos.le (by positivity) two_ne_zero).mp
  rw [mul_pow, hT2, hS2, div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc,
    div_lt_div_iff_of_pos_right (by positivity)]
  have h5 : Real.sqrt 3 * eulerProd 3 2 ≤ 1.75 * (5 / 3) :=
    mul_le_mul h3.le h2 (by linarith) (by norm_num)
  nlinarith

/-- **Corollary E, main statement, for a general threshold `c₀ > c_△` and a general conclusion
`Φ`** (the proof of Corollaries `qr:cor:extremizers` and `qr:cor:exactk`:
Proposition `qr:prop:applies`(b) with `γ = g_=`): if every large set with
`D(P) ≤ c n / √(log 2n)`, `c < c₀`, has the property `Φ`, then for `ϑ > c_△ / c₀` and large `k`
every set with at most `k` distances and at least `ϑ g_=(k)` points has it.
(`corollaryE_of_inputs` is the case `c₀ = c_□`, `Φ` = "similar to a subset of `ℤ[ω]`".) -/
theorem corollaryE_general' {Φ : Finset ℂ → Prop} {c₀ : ℝ}
    (hD : ∀ c : ℝ, c < c₀ → ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ P.card → FewDistances c P → Φ P)
    (hQ : ExactKConstruction)
    (hc : 0 < cTri ∧ cTri < c₀) (ϑ : ℝ) (hϑ : cTri / c₀ < ϑ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P ≤ k →
      (∀ Q : Finset ℂ, D Q = k → ϑ * Q.card ≤ P.card) → Φ P := by
  obtain ⟨hc0, hc1⟩ := hc
  have hSq : 0 < c₀ := hc0.trans hc1
  have hϑ0 : 0 < ϑ := lt_trans (div_pos hc0 hSq) hϑ
  have hlt : cTri / ϑ < c₀ := by
    rw [div_lt_iff₀ hSq] at hϑ
    rw [div_lt_iff₀ hϑ0]; linarith
  set c : ℝ := (cTri / ϑ + c₀) / 2 with hcdef
  have hcSq : c < c₀ := by rw [hcdef]; linarith
  have hcl : cTri / ϑ < c := by rw [hcdef]; linarith
  have hcpos : 0 < c := lt_trans (div_pos hc0 hϑ0) hcl
  have hinv : 1 / c < ϑ / cTri := by
    rw [div_lt_div_iff₀ hcpos hc0]
    rw [div_lt_iff₀ hϑ0] at hcl; linarith
  set A : ℝ := (ϑ / cTri + 1 / c) / 2 with hAdef
  have hA1 : 1 / c < A := by rw [hAdef]; linarith
  have hA2 : A < ϑ / cTri := by rw [hAdef]; linarith
  have hA0 : 0 < A := lt_trans (by positivity) hA1
  have hB : 1 < c * A := by
    rw [div_lt_iff₀ hcpos] at hA1; linarith
  set η : ℝ := 1 / cTri - A / ϑ with hηdef
  have hη : 0 < η := by
    rw [hηdef, sub_pos, div_lt_div_iff₀ hϑ0 hc0]
    rw [lt_div_iff₀ hc0] at hA2; linarith
  have hAη : ϑ * (1 / cTri - η) = A := by rw [hηdef]; field_simp; ring
  obtain ⟨n₀, hn₀⟩ := hD c hcSq
  obtain ⟨k₁, hk₁⟩ := hQ η hη
  obtain ⟨k₂, hk₂⟩ := Filter.eventually_atTop.mp (eventually_bounds A (c * A) n₀ hA0 hB)
  refine ⟨max k₁ k₂, fun k hk P hDP hP => ?_⟩
  obtain ⟨Q, hQk, hQc⟩ := hk₁ k (le_trans (le_max_left _ _) hk)
  obtain ⟨hlog, hxn, hx1, hxlog⟩ := hk₂ k (le_trans (le_max_right _ _) hk)
  have hPQ := hP Q hQk
  set x : ℝ := A * k * Real.sqrt (Real.log k) with hxdef
  have hxP : x ≤ P.card := by
    have := mul_le_mul_of_nonneg_left hQc hϑ0.le
    have e : ϑ * ((1 / cTri - η) * k * Real.sqrt (Real.log k)) = x := by
      rw [hxdef, ← hAη]; ring
    linarith
  apply hn₀ P
  · exact_mod_cast hxn.trans hxP
  · unfold FewDistances
    have hmono := div_sqrt_log_mono hx1 hxP
    have hsqk : 0 < Real.sqrt (Real.log k) := Real.sqrt_pos.mpr (by linarith)
    have hsq : Real.sqrt (Real.log (2 * x)) ≤ c * A * Real.sqrt (Real.log k) := by
      calc Real.sqrt (Real.log (2 * x)) ≤ Real.sqrt ((c * A) ^ 2 * Real.log k) :=
            Real.sqrt_le_sqrt hxlog
        _ = c * A * Real.sqrt (Real.log k) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hx2 : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
    have hkx : (k:ℝ) ≤ c * (x / Real.sqrt (Real.log (2 * x))) := by
      rw [← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.mpr hx2)]
      calc (k:ℝ) * Real.sqrt (Real.log (2 * x)) ≤ k * (c * A * Real.sqrt (Real.log k)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = c * x := by rw [hxdef]; ring
    calc (D P : ℝ) ≤ k := by exact_mod_cast hDP
      _ ≤ c * (x / Real.sqrt (Real.log (2 * x))) := hkx
      _ ≤ c * ((P.card : ℝ) / Real.sqrt (Real.log (2 * P.card))) :=
          mul_le_mul_of_nonneg_left hmono hcpos.le
      _ = c * P.card / Real.sqrt (Real.log (2 * P.card)) := by ring

/-- The case of `corollaryE_general'` in which the conclusion is that `P` is similar to a
subset of the triangular lattice. -/
theorem corollaryE_general {c₀ : ℝ} (hD : RigidityBelow c₀) (hQ : ExactKConstruction)
    (hc : 0 < cTri ∧ cTri < c₀) (ϑ : ℝ) (hϑ : cTri / c₀ < ϑ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P ≤ k →
      (∀ Q : Finset ℂ, D Q = k → ϑ * Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P :=
  corollaryE_general' hD hQ hc ϑ hϑ

/-- The conclusion of the main statement of Corollary E for a proportion `ϑ`: for large `k`,
every set with at most `k` distances and at least `ϑ g_=(k)` points is similar to a subset of
the triangular lattice. -/
def CorollaryEMain (ϑ : ℝ) : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P ≤ k →
    (∀ Q : Finset ℂ, D Q = k → ϑ * Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P

/-- **Corollary E on Hypothesis P**: Theorem C (rigidity below `0.9 c_□`) and the exact-`k`
construction give the main statement for every `ϑ > c_△ / (0.9 c_□)`. -/
theorem corollaryE_price_of_rigidity (hC : RigidityBelow' (0.9 * cSq)) (hQ : ExactKConstruction)
    (ϑ : ℝ) (hϑ : cTri / (0.9 * cSq) < ϑ) : CorollaryEMain ϑ :=
  corollaryE_general (c₀ := 0.9 * cSq) hC hQ ⟨cTri_pos, cTri_lt_nine_tenths_cSq⟩ ϑ hϑ

/-- **Corollary E on Hypothesis P**, from the inputs of Theorem C and Bernays's theorem. -/
theorem corollaryE_price_of_inputs (hP : PriceHypothesis) (κ : CField → ℝ)
    (hA : DenseSubsetBoundGeneral κ) (hB : Gap κ) (hBer : BernaysTheorem)
    (ϑ : ℝ) (hϑ : cTri / (0.9 * cSq) < ϑ) : CorollaryEMain ϑ :=
  corollaryE_price_of_rigidity (PriceDeduction.theoremC_of_inputs hP κ hA hB)
    (exactKConstruction_of_bernays hBer) ϑ hϑ

/-- **Corollary E on Hypothesis G**, from the inputs of Theorem D and Bernays's theorem. -/
theorem corollaryE_goel_of_inputs (hG : GoelHypothesis) (κ : CField → ℝ)
    (hA : DenseSubsetBound κ) (hB : Gap κ) (hBer : BernaysTheorem)
    (ϑ : ℝ) (hϑ : cTri / cSq < ϑ) : CorollaryEMain ϑ :=
  corollaryE_of_inputs (theoremD_of_inputs hG κ hA hB) (exactKConstruction_of_bernays hBer)
    ⟨cTri_pos, cTri_lt_cSq⟩ ϑ hϑ

/-- **Corollary `qr:cor:extremizers`**: the same for the sets with at least `ϑ g_≤(k)` points
(a weaker statement, since `g_= ≤ g_≤`). -/
theorem corollary_extremizers {ϑ : ℝ} (h : CorollaryEMain ϑ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P ≤ k →
      (∀ Q : Finset ℂ, D Q ≤ k → ϑ * Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P := by
  obtain ⟨k₀, hk₀⟩ := h
  exact ⟨k₀, fun k hk P hDP hP => hk₀ k hk P hDP fun Q hQ => hP Q hQ.le⟩

/-- **Remark `qr:rem:proportions`(1)**: on Goel's hypothesis, for `ϑ > c_△ / 1.066` and large
`k`, a set with at most `k` distances and at least `ϑ g_=(k)` points is mapped into `ℚ(ω)` or
into `ℚ(i)` by a direct similarity. -/
theorem proportions_two_fields (hG : GoelHypothesis) (κ : CField → ℝ)
    (hA : DenseSubsetBound κ) (hB : Gap κ) (hQ : ExactKConstruction)
    (ϑ : ℝ) (hϑ : cTri / 1.066 < ϑ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P ≤ k →
      (∀ Q : Finset ℂ, D Q = k → ϑ * Q.card ≤ P.card) →
      ∃ a b : ℂ, a ≠ 0 ∧ ((∀ z ∈ P, a * z + b ∈ Qω) ∨ (∀ z ∈ P, a * z + b ∈ Qi)) :=
  corollaryE_general' (c₀ := 1.066) (fun _ hc => two_fields_of_inputs hG κ hA hB hc) hQ
    ⟨cTri_pos, cTri_lt_cSq.trans cSq_lt⟩ ϑ hϑ

/-! ### Statements (i), (ii), (iii) -/

/-- **Corollary E (i)**: for large `k`, every set with exactly `k` distances and `g_=(k)`
points is similar to a subset of the triangular lattice. -/
theorem corollaryE_i (h : CorollaryEMain 1) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P = k →
      (∀ Q : Finset ℂ, D Q = k → Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P := by
  obtain ⟨k₀, hk₀⟩ := h
  refine ⟨k₀, fun k hk P hDP hP => hk₀ k hk P hDP.le fun Q hQ => ?_⟩
  rw [one_mul]
  exact_mod_cast hP Q hQ

/-- **Corollary E (ii)**: for large `k`, every set with at most `k` distances and `g_≤(k)`
points is similar to a subset of the triangular lattice. -/
theorem corollaryE_ii (h : CorollaryEMain 1) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P ≤ k →
      (∀ Q : Finset ℂ, D Q ≤ k → Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P := by
  obtain ⟨k₀, hk₀⟩ := h
  refine ⟨k₀, fun k hk P hDP hP => hk₀ k hk P hDP fun Q hQ => ?_⟩
  rw [one_mul]
  exact_mod_cast hP Q hQ.le

/-- A maximum of the number of points exists in every nonempty class of sets with at most `k`
distances (the extremal functions are finite: `card_le_of_D`). -/
theorem exists_max_card (p : Finset ℂ → Prop) (k : ℕ) (hne : ∃ Q, p Q)
    (hk : ∀ Q, p Q → D Q ≤ k) : ∃ P, p P ∧ ∀ Q, p Q → Q.card ≤ P.card := by
  classical
  have hbd : ∀ Q, p Q → Q.card ≤ 2 * (k + 1) ^ 2 := fun Q hQ =>
    (card_le_of_D Q).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.add_le_add_right (hk Q hQ) 1) 2))
  obtain ⟨Q₀, hQ₀⟩ := hne
  have hspec := Nat.findGreatest_spec (P := fun n => ∃ Q, p Q ∧ Q.card = n)
    (hbd Q₀ hQ₀) ⟨Q₀, hQ₀, rfl⟩
  obtain ⟨P, hP, hPcard⟩ := hspec
  refine ⟨P, hP, fun Q hQ => ?_⟩
  rw [hPcard]
  exact Nat.le_findGreatest (P := fun n => ∃ Q, p Q ∧ Q.card = n) (hbd Q hQ) ⟨Q, hQ, rfl⟩

/-- A set similar to a subset of the triangular lattice has a copy in the lattice with the
same numbers of points and of distances. -/
theorem lattice_copy {P : Finset ℂ} (h : SimilarToSubsetOfTriLattice P) :
    ∃ P' : Finset ℂ, (P' : Set ℂ) ⊆ triLattice ∧ P'.card = P.card ∧ D P' = D P := by
  obtain ⟨a, b, ha, hP⟩ := h
  refine ⟨P.image fun z => a * z + b, ?_, ?_, D_image_similarity P a b ha⟩
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    exact hP z hz
  · apply Finset.card_image_of_injective
    intro x y hxy
    have : a * x = a * y := by simpa using hxy
    exact mul_left_cancel₀ ha this

/-- **Corollary E (iii)**: for large `k`, `g_=(k)` and `g_≤(k)` are attained by subsets of the
triangular lattice; in particular `g_=(k) = g^Λ_=(k)`. -/
theorem corollaryE_iii (h : CorollaryEMain 1) (hQ : ExactKConstruction) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (∃ P : Finset ℂ, (P : Set ℂ) ⊆ triLattice ∧ D P = k ∧
        ∀ Q : Finset ℂ, D Q = k → Q.card ≤ P.card) ∧
      (∃ P : Finset ℂ, (P : Set ℂ) ⊆ triLattice ∧ D P ≤ k ∧
        ∀ Q : Finset ℂ, D Q ≤ k → Q.card ≤ P.card) := by
  obtain ⟨k₁, hk₁⟩ := corollaryE_i h
  obtain ⟨k₂, hk₂⟩ := corollaryE_ii h
  obtain ⟨k₃, hk₃⟩ := hQ 1 one_pos
  refine ⟨max (max k₁ k₂) k₃, fun k hk => ⟨?_, ?_⟩⟩
  · obtain ⟨Q₀, hQ₀, -⟩ := hk₃ k ((le_max_right _ _).trans hk)
    obtain ⟨P, hP, hmax⟩ := exists_max_card (fun Q => D Q = k) k ⟨Q₀, hQ₀⟩ (fun Q hQ => hQ.le)
    obtain ⟨P', hP'L, hP'c, hP'D⟩ := lattice_copy
      (hk₁ k (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk) P hP hmax)
    exact ⟨P', hP'L, by rw [hP'D, hP], fun Q hQ => by rw [hP'c]; exact hmax Q hQ⟩
  · obtain ⟨P, hP, hmax⟩ := exists_max_card (fun Q => D Q ≤ k) k
      ⟨∅, by simp [D, distSet]⟩ (fun Q hQ => hQ)
    obtain ⟨P', hP'L, hP'c, hP'D⟩ := lattice_copy
      (hk₂ k (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk) P hP hmax)
    exact ⟨P', hP'L, by rw [hP'D]; exact hP, fun Q hQ => by rw [hP'c]; exact hmax Q hQ⟩

/-! ### The proportion `c_△ / c_□` cannot be lowered -/

private lemma exists_slack {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ u * (1 + s) ^ 2 ≤ v * (1 - s) ^ 2 := by
  have hv : 0 < v := hu.trans huv
  refine ⟨(v - u) / (8 * v), div_pos (by linarith) (by positivity), ?_, ?_⟩
  · rw [div_lt_one (by positivity)]; linarith
  · set s : ℝ := (v - u) / (8 * v) with hs
    have hs0 : 0 < s := div_pos (by linarith) (by positivity)
    have hs1 : s ≤ 1 / 8 := by
      rw [hs, div_le_iff₀ (by positivity)]; linarith
    have hsv : s * (8 * v) = v - u := by rw [hs]; field_simp
    nlinarith [mul_pos hs0 hu, mul_pos hs0 hv, mul_pos (mul_pos hs0 hs0) hu,
      mul_pos (mul_pos hs0 hs0) hv]

set_option maxHeartbeats 1000000 in
/-- **Corollary E, sharpness of the proportion** (Corollary `qr:cor:exactk`, last statement):
from Landau's theorem and the upper bound `g_≤(k) ≤ (1/c_△ + o(1)) k √(log k)` of
Corollary `qr:cor:sharpconstant`(c). For every `ϑ < c_△ / c_□` and every large `k` there is a
subset of `ℤ[i]` (a disc) with at most `k` distances and at least `ϑ g_≤(k)` points that
contains `0`, `1`, `i` and is not similar to a subset of `ℤ[ω]`. -/
theorem corollaryE_sharp (hL : Classical.LandauTheorem)
    (hUB : ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P ≤ k →
      (P.card : ℝ) ≤ (1 / cTri + ε) * k * Real.sqrt (Real.log k))
    {ϑ : ℝ} (hϑ : ϑ < cTri / cSq) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ P : Finset ℂ, (P : Set ℂ) ⊆ gaussLattice ∧ D P ≤ k ∧
      (∀ Q : Finset ℂ, D Q ≤ k → ϑ * Q.card ≤ P.card) ∧
      (0 : ℂ) ∈ P ∧ (1 : ℂ) ∈ P ∧ I ∈ P ∧ ¬ SimilarToSubsetOfTriLattice P := by
  have hT := cTri_pos
  have hSq : 0 < cSq := hT.trans cTri_lt_cSq
  have hpi := Real.pi_pos
  -- we may assume `ϑ > 0`
  set ϑ' : ℝ := max ϑ (cTri / (2 * cSq)) with hϑ'
  have hϑ'0 : 0 < ϑ' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hϑ'1 : ϑ' < cTri / cSq := by
    apply max_lt hϑ
    rw [div_lt_div_iff₀ (by positivity) hSq]; nlinarith
  have huv : ϑ' * cSq < cTri := by rwa [lt_div_iff₀ hSq] at hϑ'1
  obtain ⟨s, hs0, hs1, hs⟩ := exists_slack (mul_pos hϑ'0 hSq) huv
  set b : ℝ := Real.pi / 4 * cSq with hb
  have hb0 : 0 < b := by positivity
  set ε₁ : ℝ := Real.pi * cSq * s / 8 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hb2 : 4 * (b + 2 * ε₁) = Real.pi * cSq * (1 + s) := by rw [hb, hε₁]; ring
  obtain ⟨k₁, hk₁⟩ := hUB (s / cTri) (by positivity)
  obtain ⟨X₀, hX₀1, hX₀⟩ := normCount_le_of_tendsto hL hε₁0
  refine ⟨max (max k₁ ⌈X₀⌉₊) (max (⌈16 / s ^ 2⌉₊ + 4) ⌈Real.exp ((b + 2 * ε₁) ^ 2)⌉₊),
    fun k hk => ?_⟩
  have hkk₁ : k₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hkX₀ : X₀ ≤ k := by
    have h1 : X₀ ≤ (⌈X₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈X₀⌉₊ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
    exact h1.trans (by exact_mod_cast h2)
  have hk16 : 16 / s ^ 2 + 4 ≤ k := by
    have h1 : 16 / s ^ 2 ≤ (⌈16 / s ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈16 / s ^ 2⌉₊ + 4 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    have h3 : ((⌈16 / s ^ 2⌉₊ + 4 : ℕ) : ℝ) ≤ k := by exact_mod_cast h2
    push_cast at h3; linarith
  have hkexp : Real.exp ((b + 2 * ε₁) ^ 2) ≤ k :=
    Nat.ceil_le.mp (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
  have h16 : 0 < 16 / s ^ 2 := by positivity
  have hk4 : (4 : ℝ) ≤ k := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hlogk : (b + 2 * ε₁) ^ 2 ≤ Real.log k := (Real.le_log_iff_exp_le hk0).mpr hkexp
  have hsqk : b + 2 * ε₁ ≤ Real.sqrt (Real.log k) := Real.le_sqrt_of_sq_le hlogk
  have hbε : 0 < b + 2 * ε₁ := by linarith
  set W : ℝ := k * Real.sqrt (Real.log k) with hW
  have hW0 : 0 < W := by rw [hW]; exact mul_pos hk0 (by linarith)
  set X : ℝ := W / (b + 2 * ε₁) with hX
  have hXk : (k : ℝ) ≤ X := by
    rw [hX, le_div_iff₀ hbε, hW]
    exact mul_le_mul_of_nonneg_left hsqk hk0.le
  have hX0 : 0 < X := by linarith
  set ρ : ℝ := Real.sqrt X / 2 with hρ
  have hρ2 : 4 * ρ ^ 2 = X := by
    rw [hρ, div_pow, Real.sq_sqrt hX0.le]; ring
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρ1 : 1 ≤ ρ := by nlinarith
  have hsρ : 2 ≤ s * ρ := by
    have h1 : 16 / s ^ 2 ≤ 4 * ρ ^ 2 := by rw [hρ2]; linarith
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : (4 : ℝ) ≤ (s * ρ) ^ 2 := by nlinarith
    nlinarith [mul_nonneg hs0.le hρ0]
  have hρ2' : 2 ≤ ρ := by nlinarith
  -- the disc
  have hDP : D (gaussDisc ρ) ≤ k := by
    have h1 : D (gaussDisc ρ) ≤ normCount gaussLattice (4 * ρ ^ 2) :=
      D_le_normCount_gauss (by rw [coe_gaussDisc])
    rw [hρ2] at h1
    have h2 := hX₀ X (hkX₀.trans hXk)
    have h3 : Real.sqrt (Real.log k) ≤ Real.sqrt (Real.log X) :=
      Real.sqrt_le_sqrt (Real.log_le_log hk0 hXk)
    have h4 : (normCount gaussLattice X : ℝ) * Real.sqrt (Real.log k) ≤ (b + ε₁) * X :=
      le_trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)) h2
    have h5 : (b + ε₁) * X ≤ k * Real.sqrt (Real.log k) := by
      have : (b + 2 * ε₁) * X = W := by rw [hX]; field_simp
      rw [← hW, ← this]
      exact mul_le_mul_of_nonneg_right (by linarith) hX0.le
    have h6 : (normCount gaussLattice X : ℝ) ≤ k :=
      le_of_mul_le_mul_right (h4.trans h5) (by linarith)
    exact h1.trans (by exact_mod_cast h6)
  have hcard := card_gaussDisc_ge hρ2'
  have hcard' : (1 - s) ^ 2 * W / (cSq * (1 + s)) ≤ (gaussDisc ρ).card := by
    have h1 : (1 - s) * ρ ≤ ρ - 2 := by linarith
    have h2 := pow_le_pow_left₀ (mul_nonneg (by linarith) hρ0) h1 2
    have h3 : Real.pi * ((1 - s) * ρ) ^ 2 ≤ (gaussDisc ρ).card :=
      (mul_le_mul_of_nonneg_left h2 hpi.le).trans hcard
    have h4 : Real.pi * ((1 - s) * ρ) ^ 2 = (1 - s) ^ 2 * W / (cSq * (1 + s)) := by
      have e1 : Real.pi * ((1 - s) * ρ) ^ 2 = (1 - s) ^ 2 * (Real.pi * (4 * ρ ^ 2)) / 4 := by ring
      have e2 : W = X * (b + 2 * ε₁) := by rw [hX]; field_simp
      have e3 : b + 2 * ε₁ = Real.pi * cSq * (1 + s) / 4 := by linarith
      rw [e1, hρ2, e2, e3]
      field_simp
    rw [← h4]; exact h3
  refine ⟨gaussDisc ρ, by rw [coe_gaussDisc]; exact fun z hz => hz.1, hDP, fun Q hQ => ?_,
    mem_gaussDisc.mpr ⟨⟨0, 0, by simp⟩, by simp; linarith⟩,
    mem_gaussDisc.mpr ⟨⟨1, 0, by simp⟩, by simp; linarith⟩,
    mem_gaussDisc.mpr ⟨⟨0, 1, by simp⟩, by simp; linarith⟩,
    not_similar_of_mem (mem_gaussDisc.mpr ⟨⟨0, 0, by simp⟩, by simp; linarith⟩)
      (mem_gaussDisc.mpr ⟨⟨1, 0, by simp⟩, by simp; linarith⟩)
      (mem_gaussDisc.mpr ⟨⟨0, 1, by simp⟩, by simp; linarith⟩)⟩
  have hQ := hk₁ k hkk₁ Q hQ
  have h1 : ϑ * (Q.card : ℝ) ≤ ϑ' * Q.card :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  have h2 : ϑ' * (Q.card : ℝ) ≤ ϑ' * ((1 / cTri + s / cTri) * W) := by
    have e : (1 / cTri + s / cTri) * W = (1 / cTri + s / cTri) * k * Real.sqrt (Real.log k) := by
      rw [hW]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hQ hϑ'0.le
  have h3 : ϑ' * ((1 / cTri + s / cTri) * W) ≤ (1 - s) ^ 2 * W / (cSq * (1 + s)) := by
    have eL : ϑ' * ((1 / cTri + s / cTri) * W)
        = (ϑ' * cSq * (1 + s) ^ 2) * W / (cTri * cSq * (1 + s)) := by
      field_simp
    have eR : (1 - s) ^ 2 * W / (cSq * (1 + s))
        = (cTri * (1 - s) ^ 2) * W / (cTri * cSq * (1 + s)) := by
      field_simp
    rw [eL, eR]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hW0.le) (by positivity)
  exact h1.trans (h2.trans (h3.trans hcard'))

/-- Sharpness of the proportion in Corollary E on the inputs of Theorem D and Landau's theorem. -/
theorem corollaryE_sharp_of_inputs (hG : GoelHypothesis) (κ : CField → ℝ)
    (hA : DenseSubsetBound κ) (hB : Gap κ) (hL : Classical.LandauTheorem)
    {ϑ : ℝ} (hϑ : ϑ < cTri / cSq) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ P : Finset ℂ, (P : Set ℂ) ⊆ gaussLattice ∧ D P ≤ k ∧
      (∀ Q : Finset ℂ, D Q ≤ k → ϑ * Q.card ≤ P.card) ∧
      (0 : ℂ) ∈ P ∧ (1 : ℂ) ∈ P ∧ I ∈ P ∧ ¬ SimilarToSubsetOfTriLattice P :=
  corollaryE_sharp hL (fun _ hε => g_le_upper_of_inputs hG κ hA hB hε) hϑ

/-- The main statement of Corollary E fails for every `ϑ < c_△ / c_□`: "the proportion
`c_△ / c_□` cannot be replaced by a smaller one". -/
theorem not_corollaryEMain_of_lt (hG : GoelHypothesis) (κ : CField → ℝ)
    (hA : DenseSubsetBound κ) (hB : Gap κ) (hL : Classical.LandauTheorem)
    {ϑ : ℝ} (hϑ : ϑ < cTri / cSq) : ¬ CorollaryEMain ϑ := by
  rintro ⟨k₀, hk₀⟩
  obtain ⟨k₁, hk₁⟩ := corollaryE_sharp_of_inputs hG κ hA hB hL hϑ
  obtain ⟨P, -, hDP, hP, -, -, -, hnot⟩ := hk₁ (max k₀ k₁) (le_max_right _ _)
  exact hnot (hk₀ _ (le_max_left _ _) P hDP fun Q hQ => hP Q hQ.le)

/-- **Corollary E** (`qr:cor:introE`, `qr:cor:exactk`) on Hypothesis G, all statements, as one
deduction from: Goel's Theorem 6.1 (`qr:hyp:G`), Theorem A (`DenseSubsetBound`), Theorem B
(`Gap`), Bernays's theorem and Landau's theorem. -/
theorem corollaryE_full_of_inputs (hG : GoelHypothesis) (κ : CField → ℝ)
    (hA : DenseSubsetBound κ) (hB : Gap κ) (hBer : BernaysTheorem)
    (hL : Classical.LandauTheorem) :
    -- the main statement
    (∀ ϑ : ℝ, cTri / cSq < ϑ → CorollaryEMain ϑ) ∧
    -- (i)
    (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P = k →
      (∀ Q : Finset ℂ, D Q = k → Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P) ∧
    -- (ii)
    (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P ≤ k →
      (∀ Q : Finset ℂ, D Q ≤ k → Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P) ∧
    -- (iii)
    (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (∃ P : Finset ℂ, (P : Set ℂ) ⊆ triLattice ∧ D P = k ∧
        ∀ Q : Finset ℂ, D Q = k → Q.card ≤ P.card) ∧
      (∃ P : Finset ℂ, (P : Set ℂ) ⊆ triLattice ∧ D P ≤ k ∧
        ∀ Q : Finset ℂ, D Q ≤ k → Q.card ≤ P.card)) ∧
    -- the proportion cannot be lowered
    (∀ ϑ : ℝ, ϑ < cTri / cSq → ¬ CorollaryEMain ϑ) := by
  have hQ := exactKConstruction_of_bernays hBer
  have hmain : ∀ ϑ : ℝ, cTri / cSq < ϑ → CorollaryEMain ϑ :=
    fun ϑ hϑ => corollaryE_goel_of_inputs hG κ hA hB hBer ϑ hϑ
  have h1 : CorollaryEMain 1 :=
    hmain 1 (by rw [div_lt_one (cTri_pos.trans cTri_lt_cSq)]; exact cTri_lt_cSq)
  exact ⟨hmain, corollaryE_i h1, corollaryE_ii h1, corollaryE_iii h1 hQ,
    fun ϑ hϑ => not_corollaryEMain_of_lt hG κ hA hB hL hϑ⟩

/-- **Corollary E on Hypothesis P**, the main statement and (i), (ii), (iii), as one deduction
from: the assertions of Price's manuscript (`qr:hyp:P`), Theorem `qr:thm:MSall`
(`DenseSubsetBoundGeneral`), Theorem B (`Gap`) and Bernays's theorem. -/
theorem corollaryE_price_full_of_inputs (hP : PriceHypothesis) (κ : CField → ℝ)
    (hA : DenseSubsetBoundGeneral κ) (hB : Gap κ) (hBer : BernaysTheorem) :
    (∀ ϑ : ℝ, cTri / (0.9 * cSq) < ϑ → CorollaryEMain ϑ) ∧
    (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P = k →
      (∀ Q : Finset ℂ, D Q = k → Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P) ∧
    (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P ≤ k →
      (∀ Q : Finset ℂ, D Q ≤ k → Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P) ∧
    (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (∃ P : Finset ℂ, (P : Set ℂ) ⊆ triLattice ∧ D P = k ∧
        ∀ Q : Finset ℂ, D Q = k → Q.card ≤ P.card) ∧
      (∃ P : Finset ℂ, (P : Set ℂ) ⊆ triLattice ∧ D P ≤ k ∧
        ∀ Q : Finset ℂ, D Q ≤ k → Q.card ≤ P.card)) := by
  have hQ := exactKConstruction_of_bernays hBer
  have hmain : ∀ ϑ : ℝ, cTri / (0.9 * cSq) < ϑ → CorollaryEMain ϑ :=
    fun ϑ hϑ => corollaryE_price_of_inputs hP κ hA hB hBer ϑ hϑ
  have h9 : 0 < 0.9 * cSq := lt_trans cTri_pos cTri_lt_nine_tenths_cSq
  have h1 : CorollaryEMain 1 :=
    hmain 1 (by rw [div_lt_one h9]; exact cTri_lt_nine_tenths_cSq)
  exact ⟨hmain, corollaryE_i h1, corollaryE_ii h1, corollaryE_iii h1 hQ⟩

/-
SUMMARY.

Inputs (each a `Prop`, none proved here):
* `GoelHypothesis` (`Inputs.lean`): Hypothesis `qr:hyp:G`, Theorem 6.1 of Goel.
* `PriceHypothesis` (`Price.lean`): Hypothesis `qr:hyp:P`.
* `DenseSubsetBound κ` (`Inputs.lean`): Theorem A, `qr:thm:introA`, for `𝔞 = 𝒪_K` and equal
  radii; `DenseSubsetBoundGeneral κ` (`Price.lean`): Theorem `qr:thm:MSall`.
* `Gap κ` (`Inputs.lean`): Theorem B, `qr:thm:introB` / `qr:thm:gap`.
* `BernaysTheorem` (`PartI/Lattice.lean`): Bernays's theorem with the constant
  `C₃ = (π/(2√3)) c_△`, as quoted in Sections `qr:sub:problem` and `qr:sub:EF`.
* `PartII.Classical.LandauTheorem`: Landau's theorem with the constant `b = (π/4) c_□`.
Only the upper bounds of the last two are used.

ISSUES.
1. The functions `g_=`, `g_≤`, `g^Λ_=` are not defined; "`P` has at least `ϑ g_=(k)` points"
   is written `∀ Q, D Q = k → ϑ * Q.card ≤ P.card`, and similarly for `g_≤`. The maxima exist
   (`exists_max_card`, from the elementary bound `card_le_of_D`), so this is the same statement.
2. (iii) of the paper includes `g_=(k) = g^Λ_=(k)`; this is the first half of `corollaryE_iii`
   (a subset of `ℤ[ω]` with exactly `k` distances has the largest number of points among all
   planar sets with exactly `k` distances).
3. In the paper's proof of the sharpness statement the radius is defined through the largest
   `y_k` with `r₂(y_k) ≤ k`; here the radius is explicit, `4ρ² = k √(log k) / (b + 2ε₁)`. The
   statement is the paper's.
4. "The threshold `k₀` is not effective" is not a mathematical statement and is not formalized.
5. On Hypothesis P the paper does not claim that the proportion is sharp, and nothing of the
   kind is proved here.
-/

end PartI

end ArithmeticRigidity
