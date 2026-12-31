/-
The bound of Guth and Katz for rich motions, estimate (2.1) of Price's manuscript (Hexagon
2612.03581v1), as a theorem of this library, and Proposition 22.1 with it supplied.

THE PROOF OF THE BOUND IS NOT OURS. It is in the Lean package `priceEntropy24`, written by
ChatGPT (GPT-6.3 Astra) and published in this repository in
`arithmetic-rigidity/assertion-a/extended` (see `arithmetic-rigidity/assertion-a/README.md`).
The package proves Price's Assertion A, and on the way the bound of Guth and Katz,
Proposition 2.5 of their paper (Annals of Mathematics 181, 2015): for `N` points of the
plane and `2 ≤ k ≤ N`, at most `O(N³/k²)` direct motions of the plane carry at least `k` of
the points to points. The package is a dependency of this library since 31 December 2026.

THIS FILE (Claude) composes declarations of the package and changes vocabulary: the package
indexes the points by a finite type and counts pairs of indices, the statement
`RichMotionTail` of `RichMotions.lean` takes a finite set of complex numbers and counts
points. It adds no mathematics. The two theorems of the namespace `GuthKatzBridge` were
written on 30 December 2026 and checked then against the package outside this library, by
two kernels (`arithmetic-rigidity/assertion-b/guth-katz-bridge/` in this repository).

* `GuthKatzBridge.rich_motions`: the bound in the vocabulary of the package, with an
  absolute constant and no incidence hypothesis.
* `GuthKatzBridge.guthKatz_richMotions`, `guthKatz`: **the statement `GuthKatz`** of
  `BoxFromRotations.lean`: one constant `C ≥ 0` serves every finite set of complex numbers.
* `admitsBox_of_progression`: **Proposition 22.1, first conclusion**: the theorem
  `admitsBox_of_guthKatz` with its hypothesis `GuthKatz` supplied. Its hypotheses are those
  of Section 22.1 of the manuscript and no other.
* `admitsBox_of_sanders`: Proposition 22.1 with the bound `|P − P| ≤ exp(R^0.001) |P|` in
  place of the progression (22.1), on the theorem of Sanders (`DoublingProgression.lean`)
  and no other statement from outside the proposition.
-/
import Application.CountMiddle
import Application.PointPartition
import Application.JetCover
import Application.EqualCapIncidence
import Application.SpatialSummation
import Application.TwoRichQuadricBound
import Application.RichMotionEnergy
import Reusable.Combinatorics.ComplexIncidence
import ArithmeticRigidity.AssertionB.DoublingProgression

namespace GuthKatzBridge

open PriceEntropy Finset

/-- The tail of Guth and Katz for direct motions of the plane, in the vocabulary of
`priceEntropy24`, with an absolute constant and no incidence hypothesis. -/
theorem rich_motions :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (z : Y → ℂ),
      Function.Injective z → RichMotionBound z C := by
  obtain ⟨K, hk, two⟩ := Wall.equal_cap_two_rich
  have hb : (1:ℝ) ≤ 32 := by norm_num
  have g : ComplexGraphIncidence 32 := Complex.graph_incidence_le
  obtain ⟨hd, mid⟩ := point_richCellCover.middle (by decide) hb g (by norm_num)
  have hss := mid.spatial hd g hb
  have htwo := two.spatial hk
  refine ⟨_, ?_, fun z hz => htwo.richMotionBound hz (by nlinarith only [hb, hd]) hss⟩
  positivity

/-- **The bound of Guth and Katz for rich motions, as this library states it**: one constant
`C` serves every finite set of complex numbers. -/
theorem guthKatz_richMotions :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : Finset ℂ, ArithmeticRigidity.AssertionB.RichMotionTail Q C := by
  obtain ⟨C, hC, h⟩ := rich_motions
  refine ⟨C, hC, fun Q S r hr hS => ?_⟩
  have hz : Function.Injective (fun x : ↥Q => (x : ℂ)) := Subtype.val_injective
  have hb := h (fun x : ↥Q => (x : ℂ)) hz (univ : Finset ↥Q) S r hr (by
    intro m hm
    refine ⟨(hS m hm).1, (hS m hm).2.trans ?_⟩
    have hsub : ArithmeticRigidity.AssertionB.matchSet Q m.1 m.2 ⊆
        (directMatches (fun x : ↥Q => (x : ℂ)) m.1 m.2 ∩ (univ ×ˢ univ)).image
          (fun p => (p.1 : ℂ)) := by
      intro w hw
      simp only [ArithmeticRigidity.AssertionB.matchSet, mem_filter] at hw
      refine mem_image.2 ⟨(⟨w, hw.1⟩, ⟨m.1 * w + m.2, hw.2⟩), ?_, rfl⟩
      rw [mem_inter]
      exact ⟨mem_directMatches.2 rfl, by simp⟩
    exact_mod_cast (card_le_card hsub).trans card_image_le)
  simpa using hb

end GuthKatzBridge

namespace ArithmeticRigidity.AssertionB

open Finset Module NumberField
open scoped Pointwise

/-- **The bound of Guth and Katz for rich motions**: the statement `GuthKatz`, which
Section 22.2 uses, is a theorem. -/
theorem guthKatz : GuthKatz := GuthKatzBridge.guthKatz_richMotions

/-- **Proposition 22.1 of the manuscript, first conclusion.** From the hypotheses of
Section 22.1, which are the progression (22.1) in `ProgressionHyp`, the sieve in `SieveHyp`,
the degree `[K : ℚ] ≤ A₁ (log R)²` and `D ≤ C* n / √L`: for `R ≥ R₀` and every `b` with
`b C₁ ≤ θ − ε`, a set of at least `b n` of the points admits a box of parameter `R^20` in
a conjugation-stable field, counted with `n`. This is `admitsBox_of_guthKatz` with the bound
of Guth and Katz supplied. -/
theorem admitsBox_of_progression.{u, v, w} (Cs C₀ C₁ c₂ A₁ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hC₁ : 0 < C₁) :
    ∃ R₀ : ℝ, ∀ (K : Type u) [Field K] [NumberField K] [DecidableEq K] (ι : Type v)
      [Fintype ι] [DecidableEq ι] (γ : Type w) [DecidableEq γ] (emb : K →+* ℂ)
      (P : Finset K) (β : ι → K) (M : ι → ℕ) (A : Finset K) (R ω θ D : ℝ)
      (pass S : Finset (K × K)) (col : K × K → γ) (T : Finset K),
      R₀ ≤ R → R ≤ Real.log (2 * #P) ^ (0.01 : ℝ) →
      (finrank ℚ K : ℝ) ≤ A₁ * Real.log R ^ 2 →
      ProgressionHyp P β M A R → SieveHyp emb P R ω C₁ C₀ θ c₂ D pass S col T →
      D ≤ Cs * #P / Real.sqrt (Real.log (2 * #P)) →
      ∀ b : ℝ, b * C₁ ≤ θ - ε →
        ∃ S' ⊆ P.image emb, b * #P ≤ #S' ∧
          AdmitsBoxCounted S' #P (R ^ 20) (rotFieldC emb P R) :=
  admitsBox_of_guthKatz.{u, v, w} guthKatz Cs C₀ C₁ c₂ A₁ hε hC₁

/-- **Proposition 22.1, first conclusion, with the doubling bound in place of (22.1)**, on
the theorem of Sanders: the statement of `admitsBox_of_progression` in which the
progression, its cover and its sizes are replaced by the bound
`|P − P| ≤ exp(R^0.001) |P|`. -/
theorem admitsBox_of_sanders.{u, w} (hSa : Sanders) (Cs C₀ C₁ c₂ A₁ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hC₁ : 0 < C₁) :
    ∃ R₀ : ℝ, ∀ (K : Type u) [Field K] [NumberField K] [DecidableEq K] (γ : Type w)
      [DecidableEq γ] (emb : K →+* ℂ) (P : Finset K) (R ω θ D : ℝ)
      (pass S : Finset (K × K)) (col : K × K → γ) (T : Finset K),
      R₀ ≤ R → R ≤ Real.log (2 * #P) ^ (0.01 : ℝ) →
      (finrank ℚ K : ℝ) ≤ A₁ * Real.log R ^ 2 →
      (#(P - P) : ℝ) ≤ Real.exp (R ^ (0.001 : ℝ)) * #P →
      SieveHyp emb P R ω C₁ C₀ θ c₂ D pass S col T →
      D ≤ Cs * #P / Real.sqrt (Real.log (2 * #P)) →
      ∀ b : ℝ, b * C₁ ≤ θ - ε →
        ∃ S' ⊆ P.image emb, b * #P ≤ #S' ∧
          AdmitsBoxCounted S' #P (R ^ 20) (rotFieldC emb P R) :=
  admitsBox_of_guthKatz_of_sanders.{u, w} guthKatz hSa Cs C₀ C₁ c₂ A₁ hε hC₁

end ArithmeticRigidity.AssertionB
