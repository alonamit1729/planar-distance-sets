/-
# Part IV: the fibre is a finite union of orbits, and the orbit count

Proved here, for every `K : CField` and every fractional ideal `𝔞` (also `𝔞 = 0`):

* `fibreFinite K 𝔞 : FibreFinite K 𝔞` (`nc:lem:fibre`(b), the finiteness statement);
* `orbitBound K 𝔞 : OrbitBound K 𝔞 η₀ (unitsBdd K (9/η₀)).ncard` for `0 < η₀ < 1`
  (`nc:eq:Lc` with `c = 3`);
* `orbitCount K 𝔞 : OrbitCount K 𝔞` (Lemma `nc:lem:orbit`, in the form `nc:eq:Lc`).

Also: `ext_cases` (an embedding of `F` has exactly the two extensions `χ`, `χ ∘ τ` to `K`),
`R_mul_R_tau` (`X_ρ(R) = R_σ R_{στ}` for every embedding `σ` above `ρ`: `Xrad` does not depend
on the choice `extEmb`), `norm_eq_one_of_euclidean` (`nc:lem:U1`(a), first statement),
`normAtPlace_typeAt`.

No `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

## Proofs (they differ from the paper's, the statements do not)

* `FibreFinite`: the paper identifies `Φ_ν / U¹` with a set of ideals. Here: let `δ ∈ 𝒪_K`,
  `δ ≠ 0`, with `δ𝔞 ⊆ 𝒪_K`, and `m = N(δ) ν ∈ 𝒪_K`. If `d, d' ∈ Φ_ν` and `δd ≡ δd'` modulo
  `m𝒪_K`, then `d/d' = 1 + τ(δd') y` is an integer, and so is `d'/d`; so `d = εd'` with a unit
  `ε`, and `N(ε) = 1` because `N(d) = N(d') = ν ≠ 0`. Hence `|Φ_ν / U¹| ≤ |𝒪_K / m|`.
* `OrbitBound`: if `d` and `ud` (`u ∈ U¹`) lie in `Φ_ν ∩ 𝔅(3R)` and `t_R(ν) ∈ 𝔗_9^{η₀}`, then
  `|σu| ≤ 9/η₀` for every embedding `σ` (`= 1` at Euclidean places). The units with this
  property are a finite set `T` (Northcott: `Embeddings.finite_of_norm_le`), so every orbit has
  at most `|T|` points in `𝔅(3R)`. The constant is `L = |T|`, not the paper's
  `w_K C'_Λ (1 + log(9/η₀))^k`; `OrbitCount` asks only for some constant.

## ISSUES

1. `OrbitBound` as stated does not need `ν ≠ 0`, `𝔞 ≠ 0` or the upper bound `t ∈ 𝔗_9`; only
   the lower bound `|t_ρ| ≥ η₀` at the places that are not Euclidean is used.
-/
import ArithmeticRigidity.PartIV.SettingStatements

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Geo

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-! ## The two extensions of an embedding of `F` -/

theorem incl_relTrace (z : K.K) : incl K (relTrace K z) = z + tau K z := Subtype.ext rfl

/-- Two embeddings of `K` that agree on `F` are equal or differ by `τ`. -/
theorem ext_cases (ψ χ : K.K →+* ℂ) (h : ψ.comp (incl K) = χ.comp (incl K)) :
    ψ = χ ∨ ψ = χ.comp (tau K).toRingHom := by
  have key : ∀ z : K.K, ψ z = χ z ∨ ψ z = χ (tau K z) := by
    intro z
    have h1 : ψ z + ψ (tau K z) = χ z + χ (tau K z) := by
      have := congrArg (fun f : K.F →+* ℂ => f (relTrace K z)) h
      simpa [RingHom.comp_apply, incl_relTrace] using this
    have h2 : ψ z * ψ (tau K z) = χ z * χ (tau K z) := by
      have := congrArg (fun f : K.F →+* ℂ => f (relNorm K z)) h
      simpa [RingHom.comp_apply, incl_relNorm] using this
    have h3 : (ψ z - χ z) * (ψ z - χ (tau K z)) = 0 := by
      linear_combination (ψ z) * h1 - h2
    rcases mul_eq_zero.1 h3 with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (sub_eq_zero.1 h)
  by_contra hne
  push Not at hne
  obtain ⟨hA, hB⟩ := hne
  obtain ⟨a, ha⟩ : ∃ a, ψ a ≠ χ a := by
    by_contra h'
    push Not at h'
    exact hA (RingHom.ext h')
  obtain ⟨b, hb⟩ : ∃ b, ψ b ≠ χ (tau K b) := by
    by_contra h'
    push Not at h'
    exact hB (RingHom.ext h')
  have ha' : ψ a = χ (tau K a) := (key a).resolve_left ha
  have hb' : ψ b = χ b := (key b).resolve_right hb
  rcases key (a + b) with h | h
  · rw [map_add, map_add] at h
    exact ha (by linear_combination h - hb')
  · rw [map_add, map_add, map_add] at h
    exact hb (by linear_combination h - ha')

theorem comp_tau_tau (χ : K.K →+* ℂ) :
    (χ.comp (tau K).toRingHom).comp (tau K).toRingHom = χ := by
  ext z
  simp

theorem R_pair {R : (K.K →+* ℂ) → ℝ} (σ χ : K.K →+* ℂ)
    (h : σ = χ ∨ σ = χ.comp (tau K).toRingHom) :
    R σ * R (σ.comp (tau K).toRingHom) = R χ * R (χ.comp (tau K).toRingHom) := by
  rcases h with rfl | rfl
  · rfl
  · rw [comp_tau_tau, mul_comm]

/-- `X_ρ(R) = R_σ R_{στ}` for every embedding `σ` of `K` above the place `ρ` of `F`; so `Xrad`
does not depend on the choice of `extEmb` (`Setting.lean`, ISSUES 3). -/
theorem R_mul_R_tau {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (σ : K.K →+* ℂ) :
    R σ * R (σ.comp (tau K).toRingHom) = Xrad K R (mk (σ.comp (incl K))) := by
  unfold Xrad extEmb'
  have hext := extEmb_comp K (mk (σ.comp (incl K))).embedding
  rcases embedding_mk_eq (σ.comp (incl K)) with h | h
  · exact R_pair K σ _ (ext_cases K σ _ (by rw [hext, h]))
  · have h1 : (ComplexEmbedding.conjugate σ).comp (incl K)
        = (extEmb K (mk (σ.comp (incl K))).embedding).comp (incl K) := by
      rw [hext, h, ComplexEmbedding.conjugate_comp]
    have h2 := R_pair K (R := R) (ComplexEmbedding.conjugate σ) _ (ext_cases K _ _ h1)
    rw [← h2, ComplexEmbedding.conjugate_comp, hR.2, hR.2]

/-! ## Boxes and types in terms of embeddings -/

theorem mem_box_iff {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (z : K.K) :
    mixedEmbedding K.K z ∈ box K R ↔ ∀ σ : K.K →+* ℂ, ‖σ z‖ ≤ R σ := by
  constructor
  · intro hb σ
    have h1 := hb (mk σ)
    rw [normAtPlace_apply, ← norm_embedding_eq] at h1
    rcases embedding_mk_eq σ with h2 | h2
    · rw [h2] at h1; exact h1
    · rw [h2, hR.2, ComplexEmbedding.conjugate_coe_eq, RCLike.norm_conj] at h1; exact h1
  · intro h w
    rw [normAtPlace_apply, ← norm_embedding_eq]
    exact h w.embedding

theorem isRadii_mul {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) {c : ℝ} (hc : 0 < c) :
    IsRadii K.K fun σ => c * R σ :=
  ⟨fun σ => mul_pos hc (hR.1 σ), fun σ => by simp only [hR.2]⟩

theorem Xrad_pos {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (ρ : InfinitePlace K.F) :
    0 < Xrad K R ρ := mul_pos (hR.1 _) (hR.1 _)

/-- `|t_R(ν)_ρ| = |ρ(ν)| / X_ρ`. -/
theorem normAtPlace_typeAt {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (ν : K.F)
    (ρ : InfinitePlace K.F) : normAtPlace ρ (typeAt K R ν) = ρ ν / Xrad K R ρ := by
  have hX := Xrad_pos K hR ρ
  by_cases h : IsReal ρ
  · rw [normAtPlace_apply_of_isReal h]
    show ‖(mixedEmbedding K.F ν).1 ⟨ρ, h⟩ / Xrad K R ρ‖ = _
    rw [norm_div, ← normAtPlace_apply_of_isReal h, normAtPlace_apply, Real.norm_of_nonneg hX.le]
  · have h' := not_isReal_iff_isComplex.1 h
    rw [normAtPlace_apply_of_isComplex h']
    show ‖(mixedEmbedding K.F ν).2 ⟨ρ, h'⟩ / (Xrad K R ρ : ℂ)‖ = _
    rw [norm_div, ← normAtPlace_apply_of_isComplex h', normAtPlace_apply, Complex.norm_real,
      Real.norm_of_nonneg hX.le]

/-- `|ρ(N d)| = |σ d| |στ d|` for an embedding `σ` above `ρ`. -/
theorem place_relNorm (σ : K.K →+* ℂ) (d : K.K) :
    (mk (σ.comp (incl K))) (relNorm K d) = ‖σ d‖ * ‖σ (tau K d)‖ := by
  rw [InfinitePlace.apply, RingHom.comp_apply, incl_relNorm, map_mul, norm_mul]

/-! ## Units of relative norm one -/

theorem coe_inv_mul (u : (𝓞 K.K)ˣ) :
    (((u⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * ((u : 𝓞 K.K) : K.K) = 1 := by
  rw [← map_mul, ← Units.val_mul, inv_mul_cancel]
  simp

theorem mul_tau_of_mem_U1 {u : (𝓞 K.K)ˣ} (hu : u ∈ U1 K) :
    ((u : 𝓞 K.K) : K.K) * tau K ((u : 𝓞 K.K) : K.K) = 1 := by
  have h : relNorm K ((u : 𝓞 K.K) : K.K) = 1 := hu
  rw [← incl_relNorm, h, map_one]

/-- **`nc:lem:U1`(a)**, first statement: `|σu| = 1` for `u ∈ U¹` and `σ` above a Euclidean
place. -/
theorem norm_eq_one_of_euclidean {u : (𝓞 K.K)ˣ} (hu : u ∈ U1 K) (σ : K.K →+* ℂ)
    (hE : IsEuclidean K (mk (σ.comp (incl K)))) : ‖σ ((u : 𝓞 K.K) : K.K)‖ = 1 := by
  have hreal : ComplexEmbedding.conjugate (σ.comp (incl K)) = σ.comp (incl K) :=
    ComplexEmbedding.isReal_iff.1 (isReal_mk_iff.1 hE.1)
  have h1 : (ComplexEmbedding.conjugate σ).comp (incl K) = σ.comp (incl K) := by
    rw [ComplexEmbedding.conjugate_comp, hreal]
  rcases ext_cases K _ _ h1 with h | h
  · exfalso
    refine hE.2 ⟨mk σ, isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 h), ?_⟩
    rw [comap_mk]
  · have h2 : σ ((u : 𝓞 K.K) : K.K) * (starRingEnd ℂ) (σ ((u : 𝓞 K.K) : K.K)) = 1 := by
      have h3 : (starRingEnd ℂ) (σ ((u : 𝓞 K.K) : K.K)) = σ (tau K ((u : 𝓞 K.K) : K.K)) := by
        rw [← ComplexEmbedding.conjugate_coe_eq, h]
        rfl
      rw [h3, ← map_mul, mul_tau_of_mem_U1 K hu, map_one]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h2
    have h4 : ‖σ ((u : 𝓞 K.K) : K.K)‖ ^ 2 = 1 := by exact_mod_cast h2
    nlinarith [norm_nonneg (σ ((u : 𝓞 K.K) : K.K))]

/-- The units all of whose conjugates have absolute value at most `B`. -/
def unitsBdd (B : ℝ) : Set (𝓞 K.K)ˣ := {u | ∀ σ : K.K →+* ℂ, ‖σ ((u : 𝓞 K.K) : K.K)‖ ≤ B}

theorem unitsBdd_finite (B : ℝ) : (unitsBdd K B).Finite := by
  have h := NumberField.Embeddings.finite_of_norm_le K.K ℂ B
  refine (h.preimage (f := fun u : (𝓞 K.K)ˣ => ((u : 𝓞 K.K) : K.K)) ?_).subset ?_
  · intro u _ v _ huv
    exact Units.ext (RingOfIntegers.ext huv)
  · intro u hu
    exact ⟨(u : 𝓞 K.K).2, hu⟩

/-- The key estimate: if `d` and `ud` lie in `𝔅(3R)` and the type of `N(d)` is at least `η₀`
at the places that are not Euclidean, then every conjugate of `u ∈ U¹` is at most `9/η₀`. -/
theorem unit_bound {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) {η₀ : ℝ} (h0 : 0 < η₀)
    (h1 : η₀ < 1) {d : K.K} {u : (𝓞 K.K)ˣ} (hu : u ∈ U1 K)
    (htype : ∀ ρ : InfinitePlace K.F, ¬ IsEuclidean K ρ →
      η₀ ≤ normAtPlace ρ (typeAt K R (relNorm K d)))
    (hd : ∀ σ : K.K →+* ℂ, ‖σ d‖ ≤ 3 * R σ)
    (hud : ∀ σ : K.K →+* ℂ, ‖σ (((u : 𝓞 K.K) : K.K) * d)‖ ≤ 3 * R σ) :
    u ∈ unitsBdd K (9 / η₀) := by
  intro σ
  by_cases hE : IsEuclidean K (mk (σ.comp (incl K)))
  · rw [norm_eq_one_of_euclidean K hu σ hE, le_div_iff₀ h0]
    linarith
  · have h2 := htype _ hE
    rw [normAtPlace_typeAt K hR, place_relNorm, ← R_mul_R_tau K hR σ,
      le_div_iff₀ (mul_pos (hR.1 _) (hR.1 _))] at h2
    have h3 : ‖σ (tau K d)‖ ≤ 3 * R (σ.comp (tau K).toRingHom) :=
      hd (σ.comp (tau K).toRingHom)
    have h4 := hud σ
    rw [map_mul, norm_mul] at h4
    have hRσ := hR.1 σ
    have hRτ := hR.1 (σ.comp (tau K).toRingHom)
    have h5 : η₀ * R σ ≤ 3 * ‖σ d‖ := by
      have : η₀ * R σ * R (σ.comp (tau K).toRingHom)
          ≤ 3 * ‖σ d‖ * R (σ.comp (tau K).toRingHom) := by
        calc η₀ * R σ * R (σ.comp (tau K).toRingHom)
            = η₀ * (R σ * R (σ.comp (tau K).toRingHom)) := by ring
          _ ≤ ‖σ d‖ * ‖σ (tau K d)‖ := h2
          _ ≤ ‖σ d‖ * (3 * R (σ.comp (tau K).toRingHom)) :=
              mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
          _ = 3 * ‖σ d‖ * R (σ.comp (tau K).toRingHom) := by ring
      exact le_of_mul_le_mul_right this hRτ
    rw [le_div_iff₀ h0]
    have h6 : ‖σ ((u : 𝓞 K.K) : K.K)‖ * (η₀ * R σ) ≤ 9 * R σ := by
      calc ‖σ ((u : 𝓞 K.K) : K.K)‖ * (η₀ * R σ)
          ≤ ‖σ ((u : 𝓞 K.K) : K.K)‖ * (3 * ‖σ d‖) :=
            mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
        _ = 3 * (‖σ ((u : 𝓞 K.K) : K.K)‖ * ‖σ d‖) := by ring
        _ ≤ 3 * (3 * R σ) := by linarith
        _ = 9 * R σ := by ring
    have h7 : ‖σ ((u : 𝓞 K.K) : K.K)‖ * η₀ * R σ ≤ 9 * R σ := by linarith
    exact le_of_mul_le_mul_right h7 hRσ

/-! ## Orbits -/

variable (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

theorem orbitU1_eq {d d' : K.K} {u : (𝓞 K.K)ˣ} (hu : u ∈ U1 K)
    (h : d = ((u : 𝓞 K.K) : K.K) * d') : orbitU1 K d = orbitU1 K d' := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v * u, (U1 K).mul_mem hv hu, ?_⟩
    rw [h]
    push_cast
    ring
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v * u⁻¹, (U1 K).mul_mem hv ((U1 K).inv_mem hu), ?_⟩
    have hc := coe_inv_mul K u
    rw [h]
    push_cast
    linear_combination (-(((v : 𝓞 K.K) : K.K) * d')) * hc

theorem mem_orbitU1_self (d : K.K) : d ∈ orbitU1 K d :=
  ⟨1, (U1 K).one_mem, by simp⟩

/-- **Lemma `nc:lem:fibre`(b)**, finiteness: `Φ_ν` is a finite union of orbits of `U¹`. -/
theorem fibreFinite : FibreFinite K 𝔞 := by
  intro ν
  by_cases hν : ν = 0
  · subst hν
    refine (Set.finite_singleton (orbitU1 K 0)).subset ?_
    rintro o ⟨d, ⟨-, hd⟩, rfl⟩
    rw [(relNorm_eq_zero K).1 hd]
    rfl
  by_cases hne : (fibre K 𝔞 ν).Nonempty
  swap
  · refine Set.finite_empty.subset ?_
    rintro o ⟨d, hd, -⟩
    exact absurd ⟨d, hd⟩ hne
  obtain ⟨d₁, hd₁⟩ := hne
  obtain ⟨δ, hδ, hint⟩ := 𝔞.isFractional
  have hδ0 : (δ : K.K) ≠ 0 := by
    have := nonZeroDivisors.ne_zero hδ
    exact_mod_cast this
  have hex : ∀ d : K.K, ∃ x : 𝓞 K.K, d ∈ 𝔞 → (x : K.K) = (δ : K.K) * d := by
    intro d
    by_cases hd : d ∈ 𝔞
    · obtain ⟨x, hx⟩ := hint d hd
      exact ⟨x, fun _ => by rw [← Algebra.smul_def]; exact hx⟩
    · exact ⟨0, fun h => absurd h hd⟩
  choose xx hxx using hex
  have hincl : incl K ν ≠ 0 := fun h => hν ((map_eq_zero (incl K)).1 h)
  -- the norm of `δ d` is the same integer `m` for all `d` in the fibre
  have hnorm : ∀ d ∈ fibre K 𝔞 ν,
      ((xx d * tauO K (xx d) : 𝓞 K.K) : K.K) = (δ : K.K) * tau K δ * incl K ν := by
    intro d hd
    have ht : ((xx d * tauO K (xx d) : 𝓞 K.K) : K.K)
        = ((xx d : 𝓞 K.K) : K.K) * tau K ((xx d : 𝓞 K.K) : K.K) := by
      push_cast
      rfl
    rw [ht, hxx d hd.1, ← hd.2, incl_relNorm, map_mul]
    ring
  set m : 𝓞 K.K := xx d₁ * tauO K (xx d₁) with hm
  have hmd : ∀ d ∈ fibre K 𝔞 ν, xx d * tauO K (xx d) = m := fun d hd =>
    RingOfIntegers.ext ((hnorm d hd).trans (hnorm d₁ hd₁).symm)
  have hm0 : m ≠ 0 := by
    intro h
    have h1 := hnorm d₁ hd₁
    rw [← hm, h] at h1
    have h2 : (δ : K.K) * tau K δ * incl K ν ≠ 0 :=
      mul_ne_zero (mul_ne_zero hδ0 ((map_ne_zero (tau K)).2 hδ0)) hincl
    exact h2 (by rw [← h1]; simp)
  have : Finite (𝓞 K.K ⧸ Ideal.span {m}) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (by rwa [Ne, Ideal.span_singleton_eq_bot])
  -- congruent modulo `m` implies same orbit
  have key : ∀ d ∈ fibre K 𝔞 ν, ∀ d' ∈ fibre K 𝔞 ν,
      Ideal.Quotient.mk (Ideal.span {m}) (xx d) = Ideal.Quotient.mk (Ideal.span {m}) (xx d') →
      orbitU1 K d = orbitU1 K d' := by
    intro d hd d' hd' hq
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hq)
    have hx := hmd d hd
    have hx' := hmd d' hd'
    set x := xx d
    set x' := xx d'
    have e1 : x' * (1 + tauO K x' * y) = x := by linear_combination y * hx' + hy
    have e2 : x * (1 - tauO K x * y) = x' := by linear_combination (-y) * hx - hy
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, zero_mul] at hx
      exact hm0 hx.symm
    have e3 : (1 + tauO K x' * y) * (1 - tauO K x * y) = 1 := by
      apply mul_left_cancel₀ hx0
      rw [mul_one, mul_comm (1 + tauO K x' * y), ← mul_assoc, e2, e1]
    set ε : (𝓞 K.K)ˣ := Units.mkOfMulEqOne _ _ e3 with hε
    have hεval : (ε : 𝓞 K.K) = 1 + tauO K x' * y := rfl
    have hdd : d = ((ε : 𝓞 K.K) : K.K) * d' := by
      apply mul_left_cancel₀ hδ0
      have h1 : ((x : 𝓞 K.K) : K.K) = (δ : K.K) * d := hxx d hd.1
      have h2 : ((x' : 𝓞 K.K) : K.K) = (δ : K.K) * d' := hxx d' hd'.1
      have hxe : ((x : 𝓞 K.K) : K.K) = ((x' : 𝓞 K.K) : K.K) * ((ε : 𝓞 K.K) : K.K) := by
        rw [← map_mul, hεval, e1]
      rw [← h1, hxe, h2]
      ring
    have hU : ε ∈ U1 K := by
      show relNorm K ((ε : 𝓞 K.K) : K.K) = 1
      have h1 : relNorm K d = relNorm K ((ε : 𝓞 K.K) : K.K) * relNorm K d' := by
        rw [← relNorm_mul, ← hdd]
      rw [hd.2, hd'.2] at h1
      exact mul_right_cancel₀ hν (by rw [one_mul]; exact h1.symm)
    exact orbitU1_eq K hU hdd
  let g : (𝓞 K.K ⧸ Ideal.span {m}) → K.K := fun c =>
    if h : ∃ d ∈ fibre K 𝔞 ν, Ideal.Quotient.mk (Ideal.span {m}) (xx d) = c then h.choose else 0
  refine (Set.finite_range fun c => orbitU1 K (g c)).subset ?_
  rintro o ⟨d, hd, rfl⟩
  refine ⟨Ideal.Quotient.mk (Ideal.span {m}) (xx d), ?_⟩
  have h : ∃ d' ∈ fibre K 𝔞 ν, Ideal.Quotient.mk (Ideal.span {m}) (xx d')
      = Ideal.Quotient.mk (Ideal.span {m}) (xx d) := ⟨d, hd, rfl⟩
  show orbitU1 K (g _) = orbitU1 K d
  simp only [g, h, ↓reduceDIte]
  exact key _ h.choose_spec.1 d hd h.choose_spec.2

/-- **`nc:eq:Lc`** with `c = 3` and the constant `L = #{u ∈ 𝒪_K^× : |σu| ≤ 9/η₀ for all σ}`. -/
theorem orbitBound {η₀ : ℝ} (h0 : 0 < η₀) (h1 : η₀ < 1) :
    OrbitBound K 𝔞 η₀ ((unitsBdd K (9 / η₀)).ncard : ℝ) := by
  rintro R hR ν ⟨-, htype⟩
  set Orb : Set (Set K.K) := {o | ∃ d ∈ fibre K 𝔞 ν, o = orbitU1 K d} with hOrb
  have hOrbfin : Orb.Finite := fibreFinite K 𝔞 ν
  have hT := unitsBdd_finite K (9 / η₀)
  have h3R := isRadii_mul K hR (c := 3) (by norm_num)
  let rep : Set K.K → K.K := fun o =>
    if h : ∃ y, y ∈ fibreIn K 𝔞 R 3 ν ∧ y ∈ o then h.choose else 0
  let f : Set K.K × (𝓞 K.K)ˣ → K.K := fun p => ((p.2 : 𝓞 K.K) : K.K) * rep p.1
  have hsub : fibreIn K 𝔞 R 3 ν ⊆ f '' (Orb ×ˢ unitsBdd K (9 / η₀)) := by
    intro y hy
    have h : ∃ y', y' ∈ fibreIn K 𝔞 R 3 ν ∧ y' ∈ orbitU1 K y := ⟨y, hy, mem_orbitU1_self K y⟩
    have hrep : rep (orbitU1 K y) = h.choose := by simp only [rep, h, ↓reduceDIte]
    obtain ⟨hy₀, u₀, hu₀, hy₀u⟩ := h.choose_spec
    rw [← hrep] at hy₀ hy₀u
    have hyy : y = (((u₀⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * rep (orbitU1 K y) := by
      rw [hy₀u, ← mul_assoc, coe_inv_mul, one_mul]
    refine ⟨(orbitU1 K y, u₀⁻¹), ⟨⟨y, hy.1, rfl⟩, ?_⟩, hyy.symm⟩
    refine unit_bound K hR h0 h1 ((U1 K).inv_mem hu₀) ?_ ((mem_box_iff K h3R _).1 hy₀.2) ?_
    · rw [hy₀.1.2]
      exact htype.2
    · rw [← hyy]
      exact (mem_box_iff K h3R _).1 hy.2
  have hfin : (f '' (Orb ×ˢ unitsBdd K (9 / η₀))).Finite := (hOrbfin.prod hT).image f
  refine ⟨hfin.subset hsub, ?_⟩
  have h2 : (fibreIn K 𝔞 R 3 ν).ncard ≤ Orb.ncard * (unitsBdd K (9 / η₀)).ncard :=
    calc (fibreIn K 𝔞 R 3 ν).ncard ≤ (f '' (Orb ×ˢ unitsBdd K (9 / η₀))).ncard :=
          Set.ncard_le_ncard hsub hfin
      _ ≤ (Orb ×ˢ unitsBdd K (9 / η₀)).ncard := Set.ncard_image_le (hOrbfin.prod hT)
      _ = Orb.ncard * (unitsBdd K (9 / η₀)).ncard := Set.ncard_prod
  have h4 : (rStar K 𝔞 ν : ℝ) = Orb.ncard := rfl
  rw [h4, mul_comm]
  exact_mod_cast h2

/-- **Lemma `nc:lem:orbit`** in the form `nc:eq:Lc` (`c = 3`). -/
theorem orbitCount : OrbitCount K 𝔞 := fun η₀ h0 h1 =>
  ⟨((unitsBdd K (9 / η₀)).ncard : ℝ), Nat.cast_nonneg _, orbitBound K 𝔞 h0 h1⟩

end

end Geo
end PartIV
end ArithmeticRigidity
