/-
The dictionary between our vocabulary and that of Price's Lean library: boxes, the distance
hypothesis, the ratio, and `L^δ`. This is `PriceKBridge/Common.lean` of
`../price-library/every-ratio/` with the copied statements replaced by our own definitions
(`ArithmeticRigidity/Defs.lean`, `ArithmeticRigidity/Price.lean`), and with `rpow_Lof` and
`W_nonneg` of `PriceKBridge/BridgeB.lean` moved here. The proofs are unchanged.
-/
import ArithmeticRigidity.Price
import Erdos89

set_option autoImplicit false

open NumberField Filter

namespace PriceLibrary

open ArithmeticRigidity Erdos89
open Erdos89.Rotation.Signal.Wide.Terminal.Rebox (exponent)

/-- A subfield of `ℂ` as an intermediate field of `ℂ` over `ℚ`, with the same carrier. -/
noncomputable def toIF (S : Subfield ℂ) : IntermediateField ℚ ℂ :=
  S.toIntermediateField (fun x => by simp)

/-- A box of ours is a box of Price's library, with the same similarity, fractional ideal
and radii; its field is ours, seen as a subfield of `ℂ`. -/
theorem inBox_of_admitsBox {S : Finset ℂ} {T : ℝ} {d : ℕ} (h : AdmitsBox S T d) :
    InBox S T d := by
  obtain ⟨K₀, hd, hfin, hc, a, b, ha, 𝔞, h𝔞, R, hR, h1, h2, h3⟩ := h
  let F : StableField :=
    { K := K₀.toSubfield
      nf := (numberFieldOfFinite K₀ hfin : NumberField K₀)
      stable := hc }
  refine ⟨F, le_of_eq (by rw [← hd]; rfl), ⟨?_⟩⟩
  exact
    { u := a
      v := b
      hu := ha
      image := fun z hz => (h3 z hz).fst
      lattice := 𝔞
      nonzero := h𝔞
      R := R
      pos := hR.1
      paired := fun σ τ hστ => by
        have hτ : τ = ComplexEmbedding.conjugate σ := RingHom.ext fun z => hστ z
        subst hτ
        exact (hR.2 σ).symm
      discr := h1
      volume := h2
      bounded := fun z hz σ => (h3 z hz).snd.1 σ
      clears := fun z hz => (h3 z hz).snd.2 }

/-- A box of Price's library is a box of ours, with the same degree. -/
theorem admitsBoxDegLE_of_inBox {S : Finset ℂ} {T B : ℝ} (h : InBox S T B) :
    AdmitsBoxDegLE S T B := by
  obtain ⟨F, hF, ⟨b⟩⟩ := h
  have hfin : FiniteDimensional ℚ (toIF F.K) := F.nf.to_finiteDimensional
  refine ⟨F.degree, hF, toIF F.K, rfl, hfin, F.stable, b.u, b.v, b.hu, b.lattice, b.nonzero,
    b.R, ⟨b.pos, fun σ => (b.paired σ _ fun z => rfl).symm⟩, b.discr, b.volume,
    fun z hz => ⟨b.image z hz, b.bounded z hz, b.clears z hz⟩⟩

/-- Our `D` is the library's `distinctDistances`. -/
theorem D_eq (P : Finset ℂ) : D P = distinctDistances P := rfl

/-- Our hypothesis `FewDistances θ P` is the library's `ratio P ≤ θ`, for `n ≥ 1`. -/
theorem ratio_le_of_fewDistances {θ : ℝ} {P : Finset ℂ} (hP : 1 ≤ P.card)
    (h : FewDistances θ P) : ratio P ≤ θ := by
  have hn : (0 : ℝ) < P.card := by exact_mod_cast hP
  have hL : 0 < Real.log (2 * P.card) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ P.card := by exact_mod_cast hP
    linarith
  have hs : 0 < Real.sqrt (Real.log (2 * P.card)) := Real.sqrt_pos.2 hL
  unfold FewDistances at h
  rw [le_div_iff₀ hs, D_eq] at h
  unfold ratio L
  rw [div_le_iff₀ hn]
  exact h

/-- `L^δ` of our vocabulary is `exp (δ W)` of Price's library. -/
theorem rpow_Lof {P : Finset ℂ} (hP : 1 ≤ P.card) (δ : ℝ) :
    Real.exp (δ * W P.card) = Lof P ^ δ := by
  have hL : 0 < Lof P := by
    unfold Lof
    apply Real.log_pos
    have : (1 : ℝ) ≤ P.card := by exact_mod_cast hP
    linarith
  rw [Real.rpow_def_of_pos hL, mul_comm]
  rfl

/-- `W n ≥ 0` for `n ≥ 2`. -/
theorem W_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ W n := by
  unfold W
  apply Real.log_nonneg
  unfold L
  have h4 : (4 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact Real.exp_one_lt_d9.le.trans (by linarith)

end PriceLibrary
