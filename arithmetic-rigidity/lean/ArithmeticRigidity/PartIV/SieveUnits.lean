/-
# Part IV: reduced representatives and the orbit count for arbitrary radii

Two of the inputs of `SieveCount.countingBound_of` and `SieveTheoremE.theoremE_of` are proved
here from Dirichlet's unit theorem in the form `Geo.exists_unit_log_near` (`GeoBalancing.lean`)
and from `Geo.unit_bound`, `Geo.fibreFinite` (`GeoOrbit.lean`):

* `reducedRep K : ReducedRep K (2 * Geo.logConst K.K)` (`nc:eq:reducedsize`, Section
  `nc:sub:pos`): every orbit `yU¹` contains an element `uy` with
  `e^{-C_Λ} √|ρ(N y)| ≤ |σ(uy)| ≤ e^{C_Λ} √|ρ(N y)|` for all `σ ∣ ρ`.
  Proof: for a unit `ε` of `K` the unit `u = ε / τ(ε)` lies in `U¹`, and
  `log|σ u| = log|σ ε| - log|στ ε|`; the vector `a_σ = (log|στ y| - log|σ y|)/2` is
  antisymmetric under `σ ↦ στ`, so `-a/2` has weighted sum `0` and is approximated by the
  logarithms of a unit `ε` up to `C`; then `|log|σ u| - a_σ| ≤ 2C`. (The paper takes a
  fundamental domain of the lattice `Λ = log U¹`; the constant here is `C_Λ = 2 C`.)
* `orbitGen K 𝔞 : OrbitGen K 𝔞` (Lemma `nc:lem:orbit` in the form `nc:eq:Lc` for arbitrary
  radii `Y`), by the argument of `Geo.orbitBound`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.SieveWindow
import ArithmeticRigidity.PartIV.GeoBalancing
import ArithmeticRigidity.PartIV.GeoOrbit

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Sieve

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

/-- A sum over the embeddings of a function that is equal at conjugate embeddings is the sum
over the places with multiplicities. -/
theorem sum_embeddings_eq_sum_places (L : Type*) [Field L] [NumberField L]
    (f : (L →+* ℂ) → ℝ) (hf : ∀ σ, f (ComplexEmbedding.conjugate σ) = f σ) :
    ∑ σ : L →+* ℂ, f σ = ∑ w : InfinitePlace L, (mult w : ℝ) * f w.embedding := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (L →+* ℂ)) (fun σ => mk σ) f]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← card_filter_mk_eq w, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [Finset.mem_filter] at hσ
  rw [← hσ.2]
  rcases embedding_mk_eq σ with h | h
  · rw [h]
  · rw [h, hf]

variable (K : CField)

/-- **`nc:eq:reducedsize`**: reduced representatives of the orbits of `U¹`. -/
theorem reducedRep : ReducedRep K (2 * Geo.logConst K.K) := by
  intro y hy
  have hτy : tau K y ≠ 0 := fun h => hy (by simpa using congrArg (tau K) h)
  set a : (K.K →+* ℂ) → ℝ := fun σ => (Real.log ‖σ (tau K y)‖ - Real.log ‖σ y‖) / 2 with ha
  have ha_conj : ∀ σ, a (ComplexEmbedding.conjugate σ) = a σ := fun σ => by
    simp only [ha, norm_conjugate]
  have ha_tau : ∀ σ, a (compTau K σ) = -a σ := fun σ => by
    simp only [ha, compTau_apply, tau_tau]; ring
  have hsum : ∑ w : InfinitePlace K.K, (mult w : ℝ) * (-(a w.embedding) / 2) = 0 := by
    rw [← sum_embeddings_eq_sum_places K.K (fun σ => -(a σ) / 2)
      (fun σ => by simp only [ha_conj])]
    have h1 : ∑ σ, a (compTau K σ) = ∑ σ, a σ := Equiv.sum_comp (compTauEquiv K) a
    simp_rw [ha_tau] at h1
    rw [Finset.sum_neg_distrib] at h1
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    linarith
  obtain ⟨ε, hε⟩ := Geo.exists_unit_log_near K.K (fun w => -(a w.embedding) / 2) hsum
  have hσ : ∀ σ : K.K →+* ℂ,
      |-(a σ) / 2 + Real.log ‖σ ((ε : 𝓞 K.K) : K.K)‖| ≤ Geo.logConst K.K := by
    intro σ
    have h : |-(a (mk σ).embedding) / 2 + Real.log ‖σ ((ε : 𝓞 K.K) : K.K)‖|
        ≤ Geo.logConst K.K := hε (mk σ)
    rwa [← Geo.eq_at_place K.K a ha_conj σ] at h
  set e : K.K := ((ε : 𝓞 K.K) : K.K) with he
  have he0 : e ≠ 0 := by
    have := ε.ne_zero
    rw [he]; exact_mod_cast this
  have ht0 : tau K e ≠ 0 := fun h => he0 (by simpa using congrArg (tau K) h)
  obtain ⟨u, hu⟩ : ∃ u : (𝓞 K.K)ˣ, u = ε * (Units.map (tauO K).toMonoidHom ε)⁻¹ := ⟨_, rfl⟩
  have hucoe : ((u : 𝓞 K.K) : K.K) * tau K e = e := by
    have h1 : u * Units.map (tauO K).toMonoidHom ε = ε := by rw [hu, inv_mul_cancel_right]
    have h2 := congrArg (fun v : (𝓞 K.K)ˣ => ((v : 𝓞 K.K) : K.K)) h1
    simpa using h2
  set uK : K.K := ((u : 𝓞 K.K) : K.K) with huK
  have huU : u ∈ U1 K := by
    show relNorm K uK = 1
    have h3 : tau K uK * e = tau K e := by
      have := congrArg (tau K) hucoe
      rwa [map_mul, tau_tau] at this
    have h4 : uK * tau K uK = 1 := by
      have h5 : uK * tau K uK * (tau K e * e) = tau K e * e := by
        calc uK * tau K uK * (tau K e * e) = (uK * tau K e) * (tau K uK * e) := by ring
          _ = e * tau K e := by rw [hucoe, h3]
          _ = tau K e * e := by ring
      exact mul_right_cancel₀ (mul_ne_zero ht0 he0) (h5.trans (one_mul _).symm)
    apply (incl K).injective
    rw [incl_relNorm, h4, map_one]
  refine ⟨u, huU, fun σ => ?_⟩
  have hp : 0 < ‖σ y‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hy)
  have hq : 0 < ‖σ (tau K y)‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hτy)
  have hue : 0 < ‖σ e‖ := norm_pos_iff.2 ((map_ne_zero σ).2 he0)
  have hut : 0 < ‖σ (tau K e)‖ := norm_pos_iff.2 ((map_ne_zero σ).2 ht0)
  have huu : 0 < ‖σ uK‖ := by
    have h : ‖σ uK‖ * ‖σ (tau K e)‖ = ‖σ e‖ := by rw [← norm_mul, ← map_mul, hucoe]
    by_contra hneg
    have h0 : ‖σ uK‖ = 0 := le_antisymm (not_lt.1 hneg) (norm_nonneg _)
    rw [h0, zero_mul] at h
    exact hue.ne h
  have hlog : Real.log ‖σ uK‖ = Real.log ‖σ e‖ - Real.log ‖σ (tau K e)‖ := by
    have h : ‖σ uK‖ * ‖σ (tau K e)‖ = ‖σ e‖ := by rw [← norm_mul, ← map_mul, hucoe]
    rw [← h, Real.log_mul huu.ne' hut.ne']; ring
  have h1 := abs_le.1 (hσ σ)
  have h2 := abs_le.1 (hσ (compTau K σ))
  rw [ha_tau, compTau_apply] at h2
  have hpq : ‖σ y‖ * ‖σ (tau K y)‖ = ‖σ y‖ ^ 2 * Real.exp (2 * a σ) := by
    have : 2 * a σ = Real.log ‖σ (tau K y)‖ - Real.log ‖σ y‖ := by simp only [ha]; ring
    rw [this, Real.exp_sub, Real.exp_log hq, Real.exp_log hp]
    field_simp
  have hU : ‖σ uK‖ ^ 2 = Real.exp (Real.log ‖σ uK‖ + Real.log ‖σ uK‖) := by
    rw [Real.exp_add, Real.exp_log huu, sq]
  rw [map_mul, norm_mul, mul_pow, hpq, hU]
  constructor
  · calc Real.exp (-(2 * (2 * Geo.logConst K.K))) * (‖σ y‖ ^ 2 * Real.exp (2 * a σ))
        = ‖σ y‖ ^ 2 * (Real.exp (-(2 * (2 * Geo.logConst K.K))) * Real.exp (2 * a σ)) := by ring
      _ ≤ ‖σ y‖ ^ 2 * Real.exp (Real.log ‖σ uK‖ + Real.log ‖σ uK‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith [h1.1, h1.2, h2.1, h2.2])
      _ = _ := by ring
  · calc Real.exp (Real.log ‖σ uK‖ + Real.log ‖σ uK‖) * ‖σ y‖ ^ 2
        = ‖σ y‖ ^ 2 * Real.exp (Real.log ‖σ uK‖ + Real.log ‖σ uK‖) := by ring
      _ ≤ ‖σ y‖ ^ 2 * (Real.exp (2 * (2 * Geo.logConst K.K)) * Real.exp (2 * a σ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith [h1.1, h1.2, h2.1, h2.2])
      _ = _ := by ring

variable (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- **Lemma `nc:lem:orbit`** in the form `nc:eq:Lc` for arbitrary radii `Y`. -/
theorem orbitGen : OrbitGen K 𝔞 := by
  intro η hη
  set η₀ := min (9 * η) (1 / 2) with hη₀
  have h0 : 0 < η₀ := lt_min (by positivity) (by norm_num)
  have h1 : η₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h9 : η₀ ≤ 9 * η := min_le_left _ _
  refine ⟨((Geo.unitsBdd K (9 / η₀)).ncard : ℝ), Nat.cast_nonneg _, fun Y hY ν _ htype => ?_⟩
  obtain ⟨R, hRdef⟩ : ∃ R : (K.K →+* ℂ) → ℝ, R = fun σ => Y σ / 3 := ⟨_, rfl⟩
  have hR : IsRadii K.K R := by
    rw [hRdef]
    exact ⟨fun σ => by have := hY.1 σ; positivity, fun σ => by simp only [hY.2]⟩
  have hY3 : (fun σ => 3 * R σ) = Y := by funext σ; rw [hRdef]; ring
  have htypeR : ∀ ρ : InfinitePlace K.F, ¬ IsEuclidean K ρ →
      η₀ ≤ normAtPlace ρ (typeAt K R ν) := by
    intro ρ hρ
    have h := htype ρ hρ
    rw [normAtPlace_typeAt hY] at h
    rw [normAtPlace_typeAt hR]
    have hX : Xrad K R ρ = Xrad K Y ρ / 9 := by unfold Xrad; rw [hRdef]; ring
    have hXY := Xrad_pos hY ρ
    rw [le_div_iff₀ hXY] at h
    rw [hX, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 h9) hXY.le]
  have hset : {d | d ∈ fibre K 𝔞 ν ∧ mixedEmbedding K.K d ∈ box K Y} = fibreIn K 𝔞 R 3 ν := by
    unfold fibreIn; rw [hY3]
  rw [hset]
  set Orb : Set (Set K.K) := {o | ∃ d ∈ fibre K 𝔞 ν, o = orbitU1 K d} with hOrb
  have hOrbfin : Orb.Finite := Geo.fibreFinite K 𝔞 ν
  have hT := Geo.unitsBdd_finite K (9 / η₀)
  have h3R := Geo.isRadii_mul K hR (c := 3) (by norm_num)
  let rep : Set K.K → K.K := fun o =>
    if h : ∃ y, y ∈ fibreIn K 𝔞 R 3 ν ∧ y ∈ o then h.choose else 0
  let f : Set K.K × (𝓞 K.K)ˣ → K.K := fun p => ((p.2 : 𝓞 K.K) : K.K) * rep p.1
  have hsub : fibreIn K 𝔞 R 3 ν ⊆ f '' (Orb ×ˢ Geo.unitsBdd K (9 / η₀)) := by
    intro y hy
    have h : ∃ y', y' ∈ fibreIn K 𝔞 R 3 ν ∧ y' ∈ orbitU1 K y :=
      ⟨y, hy, Geo.mem_orbitU1_self K y⟩
    have hrep : rep (orbitU1 K y) = h.choose := by simp only [rep, h, ↓reduceDIte]
    obtain ⟨hy₀, u₀, hu₀, hy₀u⟩ := h.choose_spec
    rw [← hrep] at hy₀ hy₀u
    have hyy : y = (((u₀⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * rep (orbitU1 K y) := by
      rw [hy₀u, ← mul_assoc, Geo.coe_inv_mul, one_mul]
    refine ⟨(orbitU1 K y, u₀⁻¹), ⟨⟨y, hy.1, rfl⟩, ?_⟩, hyy.symm⟩
    refine Geo.unit_bound K hR h0 h1 ((U1 K).inv_mem hu₀) ?_
      ((Geo.mem_box_iff K h3R _).1 hy₀.2) ?_
    · rw [hy₀.1.2]
      exact htypeR
    · rw [← hyy]
      exact (Geo.mem_box_iff K h3R _).1 hy.2
  have hfin : (f '' (Orb ×ˢ Geo.unitsBdd K (9 / η₀))).Finite := (hOrbfin.prod hT).image f
  have h2 : (fibreIn K 𝔞 R 3 ν).ncard ≤ Orb.ncard * (Geo.unitsBdd K (9 / η₀)).ncard :=
    calc (fibreIn K 𝔞 R 3 ν).ncard ≤ (f '' (Orb ×ˢ Geo.unitsBdd K (9 / η₀))).ncard :=
          Set.ncard_le_ncard hsub hfin
      _ ≤ (Orb ×ˢ Geo.unitsBdd K (9 / η₀)).ncard := Set.ncard_image_le (hOrbfin.prod hT)
      _ = Orb.ncard * (Geo.unitsBdd K (9 / η₀)).ncard := Set.ncard_prod
  have h4 : (rStar K 𝔞 ν : ℝ) = Orb.ncard := rfl
  rw [h4, mul_comm]
  exact_mod_cast h2

end

end Sieve
end PartIV
end ArithmeticRigidity
