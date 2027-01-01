/-
Our hypothesis (P3) is a theorem: it follows from Assertion C of Price's Lean library.

`PriceP3` (in `Statement.lean`, copied word for word from our project) is proved here for
`δ₀ = Erdos89.exponent = 10⁻¹⁴`, the constant of Price's library, from
`Erdos89.box_improvement_theta` (in `Theta.lean`), with `C₀ = 1`.

The two vocabularies differ only in form.
* Price's library measures a set by `ratio P = D(P) √(log 2n) / n`; our hypothesis
  `FewDistances θ P` is `D(P) ≤ θ n / √(log 2n)`. For `n ≥ 1` the two say the same.
* It writes the box parameter as `exp t` with `t = log T`, and its admissible range is
  `t ≤ δ₀ log log 2n`, which is our `T ≤ (log 2n)^δ₀`.
* Its field of a box is a `Subfield ℂ` with a `NumberField` instance; ours is an
  `IntermediateField ℚ ℂ` of finite dimension. The two conversions below keep the carrier,
  the degree, the discriminant, the ring of integers and its fractional ideals, the
  embeddings and the norms, all by definition.
* Its radii are equal at `σ` and `τ` whenever `τ = conj ∘ σ`; ours are equal at `σ` and
  `ComplexEmbedding.conjugate σ`, which is the same embedding.
-/
import PriceBridge.Statement
import PriceBridge.Theta

set_option autoImplicit false

open NumberField Filter

namespace PriceBridge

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

/-- **Our (P3) holds**, with `δ₀ = 10⁻¹⁴` (the constant `exponent` of Price's library),
`C₀ = 1` and `T_θ = exp (max t_θ 1)`, where `t_θ` is the threshold of
`box_improvement_theta`. -/
theorem priceP3 : PriceP3 exponent := by
  intro θ hθ
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (box_improvement_theta hθ)
  refine ⟨1, Real.exp (max t₀ 1), ?_⟩
  intro P T d hfew hbox hd hT hTL
  have hT0 : 0 < T := (Real.exp_pos _).trans_le hT
  have ht : max t₀ 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).2 hT
  have hexp : (0 : ℝ) < exponent := by unfold exponent; norm_num
  have hT1 : (1 : ℝ) < T :=
    calc (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
      _ ≤ Real.exp (max t₀ 1) := Real.exp_le_exp.2 (le_max_right _ _)
      _ ≤ T := hT
  -- `T ≤ L^δ₀` with `T > 1` forces `n ≥ 2`.
  have hcard : 2 ≤ P.card := by
    by_contra hlt
    replace hlt : P.card < 2 := by omega
    have h1 : Lof P ^ exponent ≤ 1 := by
      unfold Lof
      interval_cases hc : P.card
      · simp [Real.zero_rpow hexp.ne']
      · apply Real.rpow_le_one _ _ hexp.le
        · positivity
        · have := Real.log_two_lt_d9
          norm_num at this ⊢
          linarith
    linarith
  have hL1 : 1 < Lof P := by
    unfold Lof
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have h2 : (2 : ℝ) ≤ P.card := by exact_mod_cast hcard
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have htW : Real.log T ≤ exponent * W P.card := by
    have := Real.log_le_log hT0 hTL
    rwa [Real.log_rpow (by linarith)] at this
  have hbox' : InBox P (Real.exp (Real.log T)) (Real.log T ^ 3) := by
    rw [Real.exp_log hT0]
    exact (inBox_of_admitsBox hbox).mono le_rfl hd
  obtain ⟨Q, hQ, hc, hb⟩ := ht₀ (Real.log T) (le_of_max_le_left ht) P ⟨hcard, htW, hbox'⟩
    (ratio_le_of_fewDistances (by omega) hfew)
  have hsq : Real.sqrt T = Real.exp (Real.log T / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hT0]
    congr 1
    ring
  refine ⟨Q, hQ, hc, ?_⟩
  rw [hsq, Real.log_exp]
  exact admitsBoxDegLE_of_inBox hb

/-- The form in which our chain theorems use it: (P3) holds for some `δ₀ > 0`. -/
theorem exists_priceP3 : ∃ δ₀ : ℝ, 0 < δ₀ ∧ PriceP3 δ₀ :=
  ⟨exponent, by unfold exponent; norm_num, priceP3⟩

end PriceBridge

#print axioms PriceBridge.priceP3
#print axioms PriceBridge.exists_priceP3
#print axioms Erdos89.box_improvement_theta
