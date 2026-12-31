/-
Section 19.4 of Price's manuscript (Hexagon 2612.03581v1), the finiteness of the fibres of the
product map.

"The projective product map `P(E) × P(E) → P(F)` over `ℂ` has finite fibers, each of size at most
`e^{O(m²)}`. Indeed it is a linear projection of the Segre variety with center disjoint from that
variety by §19.3. A positive-dimensional projective fiber would meet the center, since the center
is a hyperplane in the linear subspace over any image point if nonempty. An empty center gives
injectivity."

This file proves the finiteness, by a route that needs no dimension theory: a bounded algebraic
set in `ℂⁿ` is finite (Noether normalization, lying over and the Nullstellensatz, all in Mathlib),
and the rank-one tensors with a prescribed nonzero image under a bilinear map without zero
divisors are bounded (a compactness argument on the unit sphere). The bound `e^{O(m²)}` on the
size of a fibre comes later, from the elimination estimate (19.1).

* `zeros_finite_of_bounded`: **a bounded algebraic subset of `ℂⁿ` is finite.**
* `bil μ c d`: the bilinear map `ℂ^ι × ℂ^ι → ℂ^κ` with coefficients `μ`; `linT`, `tensC`,
  `RankLeOne`: the same map on tensors, the tensor `c ⊗ d`, the vanishing of the `2 × 2` minors.
* `exists_bound_tensC`: without zero divisors, the rank-one tensors with a prescribed nonzero image
  are bounded.
* `finite_fiber`: **Section 19.4.** Without zero divisors, for `f ≠ 0` the pairs `(c, d)` with
  `M(c, d) = f` and one coordinate of `c` equal to `1` are finite in number.
-/
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

open MvPolynomial Finset

namespace ArithmeticRigidity.AssertionB

/-- Common zeros of a set of polynomials over `ℂ`, as a set of points. -/
def zeros {σ : Type*} (S : Set (MvPolynomial σ ℂ)) : Set (σ → ℂ) :=
  {x | ∀ p ∈ S, eval x p = 0}

theorem eval_eq_zero_of_mem_span {σ : Type*} {S : Set (MvPolynomial σ ℂ)} {x : σ → ℂ}
    (hx : x ∈ zeros S) {p : MvPolynomial σ ℂ} (hp : p ∈ Ideal.span S) : eval x p = 0 := by
  have : S ⊆ RingHom.ker (eval x) := fun q hq => by simpa using hx q hq
  simpa using (Ideal.span_le.2 this) hp

/-- **A bounded algebraic set in `ℂⁿ` is finite.** -/
theorem zeros_finite_of_bounded {σ : Type*} [Fintype σ] (S : Set (MvPolynomial σ ℂ)) (R : ℝ)
    (hR : ∀ x ∈ zeros S, ‖x‖ ≤ R) : (zeros S).Finite := by
  classical
  set I := Ideal.span S with hIdef
  by_cases hI : I = ⊤
  · refine Set.Finite.subset Set.finite_empty fun x hx => ?_
    have := eval_eq_zero_of_mem_span hx (hI ▸ Submodule.mem_top : (1 : MvPolynomial σ ℂ) ∈ I)
    simp at this
  have : Nontrivial (MvPolynomial σ ℂ ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg ℂ (MvPolynomial σ ℂ ⧸ I)
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    -- every coordinate is a root of a fixed monic polynomial
    have hg : g.toRingHom = (algebraMap ℂ (MvPolynomial σ ℂ ⧸ I)).comp
        (isEmptyAlgEquiv ℂ (Fin 0)).toAlgHom.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; exact i.elim0
    have hroot : ∀ i : σ, ∃ q : Polynomial ℂ, q ≠ 0 ∧ ∀ x ∈ zeros S, q.eval (x i) = 0 := by
      intro i
      obtain ⟨p, hpm, hp⟩ := hint (Ideal.Quotient.mk I (X i))
      set q := p.map (isEmptyAlgEquiv ℂ (Fin 0)).toAlgHom.toRingHom
      have hqm : q.Monic := hpm.map _
      refine ⟨q, hqm.ne_zero, fun x hx => ?_⟩
      have h1 : Polynomial.eval₂ (algebraMap ℂ (MvPolynomial σ ℂ ⧸ I))
          (Ideal.Quotient.mk I (X i)) q = 0 := by
        rw [Polynomial.eval₂_map, ← hg]; exact hp
      have h2 : Ideal.Quotient.mk I (Polynomial.eval₂ C (X i) q) = 0 := by
        rw [Polynomial.hom_eval₂]; exact h1
      have h3 := eval_eq_zero_of_mem_span hx (Ideal.Quotient.eq_zero_iff_mem.1 h2)
      rw [Polynomial.hom_eval₂] at h3
      have h4 : (eval x).comp C = RingHom.id ℂ := by ext c; simp
      rw [h4, eval_X] at h3
      exact h3
    choose q hq0 hq using hroot
    refine Set.Finite.subset (Set.Finite.pi (t := fun i => {z : ℂ | (q i).IsRoot z})
      fun i => Polynomial.finite_setOfPred_isRoot (hq0 i)) fun x hx => ?_
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_const]
    exact fun i => hq i x hx
  · exfalso
    obtain ⟨l, hl⟩ := Ideal.Quotient.mk_surjective (I := I) (g (X ⟨0, hs⟩))
    -- the polynomial `l` is bounded on the bounded set
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x : σ → ℂ, ‖x‖ ≤ R → ‖eval x l‖ ≤ B := by
      have hc : IsCompact (Metric.closedBall (0 : σ → ℂ) R) := isCompact_closedBall 0 R
      obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn
        (f := fun x => eval x l) (MvPolynomial.continuous_eval l).continuousOn
      exact ⟨B, fun x hx => hB x (by simpa using hx)⟩
    set y : Fin s → ℂ := fun j => if j = ⟨0, hs⟩ then (B + 1 : ℝ) else 0
    let _ : Algebra (MvPolynomial (Fin s) ℂ) (MvPolynomial σ ℂ ⧸ I) := g.toRingHom.toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) (MvPolynomial σ ℂ ⧸ I) := ⟨fun a => hint a⟩
    have hmax : (RingHom.ker (eval y)).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ fun c => ⟨C c, by simp⟩
    obtain ⟨Q, hQ, hQu⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := MvPolynomial σ ℂ ⧸ I)
      (RingHom.ker (eval y)) (by
        intro a ha
        have : g a = 0 := ha
        rw [show a = 0 from hinj (by rw [this, map_zero])]
        exact zero_mem _)
    have := hQ
    have : (Q.comap (Ideal.Quotient.mk I)).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ this
    have hmem : ∀ p, p ∈ Q.comap (Ideal.Quotient.mk I) → eval x p = 0 := by
      intro p hp
      rw [hx] at hp
      simpa using (mem_vanishingIdeal_singleton_iff x p).1 hp
    have hxS : x ∈ zeros S := by
      intro p hp
      apply hmem
      show Ideal.Quotient.mk I p ∈ Q
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hp)]
      exact zero_mem _
    have hval : eval x l = (B + 1 : ℝ) := by
      have h1 : X ⟨0, hs⟩ - C (y ⟨0, hs⟩) ∈ RingHom.ker (eval y) := by
        simp [RingHom.mem_ker, y]
      rw [← hQu] at h1
      have h2 : g (X ⟨0, hs⟩ - C (y ⟨0, hs⟩)) ∈ Q := h1
      rw [map_sub, MvPolynomial.algHom_C, ← hl] at h2
      have h3 : l - C (y ⟨0, hs⟩) ∈ Q.comap (Ideal.Quotient.mk I) := by
        show Ideal.Quotient.mk I (l - C (y ⟨0, hs⟩)) ∈ Q
        rw [map_sub, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
        exact h2
      have := hmem _ h3
      simp only [map_sub, eval_C, sub_eq_zero] at this
      simpa [y] using this
    have := hB x (hR x hxS)
    rw [hval] at this
    have h0 : (0 : ℝ) ≤ B := le_trans (norm_nonneg _) (hB 0 (by
      simpa using le_trans (norm_nonneg _) (hR x hxS)))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
    linarith

variable {ι κ : Type*}

/-- The tensor `c ⊗ d`. -/
def tensC (c d : ι → ℂ) : ι × ι → ℂ := fun p => c p.1 * d p.2

/-- The `2 × 2` minors of a tensor vanish. -/
def RankLeOne (u : ι × ι → ℂ) : Prop :=
  ∀ a b a' b' : ι, u (a, b) * u (a', b') = u (a, b') * u (a', b)

theorem rankLeOne_tensC (c d : ι → ℂ) : RankLeOne (tensC c d) := by
  intro a b a' b'; simp only [tensC]; ring

theorem exists_eq_tensC {u : ι × ι → ℂ} (hu : RankLeOne u) (h0 : u ≠ 0) :
    ∃ c d : ι → ℂ, c ≠ 0 ∧ d ≠ 0 ∧ u = tensC c d := by
  obtain ⟨⟨a₀, b₀⟩, hab⟩ : ∃ p, u p ≠ 0 := by
    by_contra h; push Not at h; exact h0 (funext h)
  refine ⟨fun a => u (a, b₀), fun b => u (a₀, b) / u (a₀, b₀), fun h => hab ?_, fun h => hab ?_, ?_⟩
  · exact congrFun h a₀
  · have := congrFun h b₀; simp only [Pi.zero_apply, div_eq_zero_iff] at this
    rcases this with h1 | h1 <;> exact h1
  · funext ⟨a, b⟩
    simp only [tensC]
    have := hu a b₀ a₀ b
    field_simp
    linear_combination -this

variable [Fintype ι] [Fintype κ]

/-- The bilinear map `ℂ^ι × ℂ^ι → ℂ^κ` with coefficients `μ`. -/
def bil (μ : ι → ι → κ → ℂ) (c d : ι → ℂ) : κ → ℂ :=
  fun l => ∑ i, ∑ j, μ i j l * (c i * d j)

/-- The same map on tensors. -/
def linT (μ : ι → ι → κ → ℂ) (u : ι × ι → ℂ) : κ → ℂ :=
  fun l => ∑ p : ι × ι, μ p.1 p.2 l * u p

omit [Fintype κ] in
theorem linT_tensC (μ : ι → ι → κ → ℂ) (c d : ι → ℂ) : linT μ (tensC c d) = bil μ c d := by
  ext l
  simp only [linT, bil, tensC, ← Finset.sum_product', Finset.univ_product_univ]

/-- **Bounded fibres on rank-one tensors.** If the bilinear map has no zero divisors, the rank-one
tensors with a prescribed nonzero image are bounded. -/
theorem exists_bound_tensC (μ : ι → ι → κ → ℂ) (hμ : ∀ c d, bil μ c d = 0 → c = 0 ∨ d = 0)
    (f : κ → ℂ) (hf : f ≠ 0) : ∃ R : ℝ, ∀ u, RankLeOne u → linT μ u = f → ‖u‖ ≤ R := by
  classical
  set T : Set (ι × ι → ℂ) := Metric.sphere 0 1 ∩ {v | RankLeOne v}
  have hT : IsCompact T := by
    refine (isCompact_sphere 0 1).inter_right ?_
    have : {v : ι × ι → ℂ | RankLeOne v} = ⋂ a, ⋂ b, ⋂ a', ⋂ b',
        {v | v (a, b) * v (a', b') = v (a, b') * v (a', b)} := by
      ext v; simp [RankLeOne]
    rw [this]
    refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun a' =>
      isClosed_iInter fun b' => isClosed_eq ?_ ?_ <;> fun_prop
  have hcont : Continuous fun v => ‖linT μ v‖ := by
    unfold linT; fun_prop
  have hpos : ∀ v ∈ T, 0 < ‖linT μ v‖ := by
    rintro v ⟨hv1, hv2⟩
    rw [norm_pos_iff]
    intro h
    have hv0 : v ≠ 0 := by
      rintro rfl; simp at hv1
    obtain ⟨c, d, hc, hd, rfl⟩ := exists_eq_tensC hv2 hv0
    rw [linT_tensC] at h
    rcases hμ c d h with h | h
    exacts [hc h, hd h]
  rcases T.eq_empty_or_nonempty with hTe | hTn
  · refine ⟨0, fun u hu hfu => ?_⟩
    by_cases hu0 : u = 0
    · simp [hu0]
    exfalso
    have : (‖u‖⁻¹ : ℂ) • u ∈ T := by
      refine ⟨?_, ?_⟩
      · rw [mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, Complex.norm_real, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
      · intro a b a' b'; simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination (‖u‖⁻¹ : ℂ) ^ 2 * hu a b a' b'
    rw [hTe] at this; exact this
  obtain ⟨v₀, hv₀, hmin⟩ := hT.exists_isMinOn hTn hcont.continuousOn
  have hm := hpos v₀ hv₀
  refine ⟨‖f‖ / ‖linT μ v₀‖, fun u hu hfu => ?_⟩
  by_cases hu0 : u = 0
  · rw [hu0, norm_zero]; positivity
  have hv : (‖u‖⁻¹ : ℂ) • u ∈ T := by
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
    · intro a b a' b'; simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (‖u‖⁻¹ : ℂ) ^ 2 * hu a b a' b'
  have h1 : ‖linT μ v₀‖ ≤ ‖linT μ ((‖u‖⁻¹ : ℂ) • u)‖ := hmin hv
  have hlin : linT μ ((‖u‖⁻¹ : ℂ) • u) = (‖u‖⁻¹ : ℂ) • linT μ u := by
    ext l; simp only [linT, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hlin, hfu, norm_smul, norm_inv, Complex.norm_real, norm_norm] at h1
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu0
  rw [le_div_iff₀ hm]
  calc ‖u‖ * ‖linT μ v₀‖ ≤ ‖u‖ * (‖u‖⁻¹ * ‖f‖) := mul_le_mul_of_nonneg_left h1 hu'.le
    _ = ‖f‖ := by field_simp

/-- The equations of rank-one tensors with image `f`. -/
noncomputable def fiberEqs (μ : ι → ι → κ → ℂ) (f : κ → ℂ) : Set (MvPolynomial (ι × ι) ℂ) :=
  Set.range (fun q : ι × ι × ι × ι =>
      X (q.1, q.2.1) * X (q.2.2.1, q.2.2.2) - X (q.1, q.2.2.2) * X (q.2.2.1, q.2.1)) ∪
    Set.range (fun l : κ => ∑ p : ι × ι, C (μ p.1 p.2 l) * X p - C (f l))

omit [Fintype κ] in
theorem mem_zeros_fiberEqs (μ : ι → ι → κ → ℂ) (f : κ → ℂ) (u : ι × ι → ℂ) :
    u ∈ zeros (fiberEqs μ f) ↔ RankLeOne u ∧ linT μ u = f := by
  simp only [zeros, fiberEqs, Set.mem_union, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun a b a' b' => ?_, funext fun l => ?_⟩
    · have := h _ (Or.inl ⟨(a, b, a', b'), rfl⟩)
      simpa [sub_eq_zero] using this
    · have := h _ (Or.inr ⟨l, rfl⟩)
      simpa [linT, sub_eq_zero] using this
  · rintro ⟨h1, h2⟩ p (⟨⟨a, b, a', b'⟩, rfl⟩ | ⟨l, rfl⟩)
    · simpa [sub_eq_zero] using h1 a b a' b'
    · simpa [linT, sub_eq_zero] using congrFun h2 l

/-- **Section 19.4, finiteness.** If the bilinear map has no zero divisors over `ℂ`, then for a
nonzero `f` the solutions of `M(c, d) = f` with one coordinate of `c` normalized to `1` are finite
in number. -/
theorem finite_fiber [DecidableEq ι] (μ : ι → ι → κ → ℂ)
    (hμ : ∀ c d, bil μ c d = 0 → c = 0 ∨ d = 0) (f : κ → ℂ) (hf : f ≠ 0) (j : ι) :
    {p : (ι → ℂ) × (ι → ℂ) | p.1 j = 1 ∧ bil μ p.1 p.2 = f}.Finite := by
  obtain ⟨R, hR⟩ := exists_bound_tensC μ hμ f hf
  have hfin : (zeros (fiberEqs μ f)).Finite := zeros_finite_of_bounded _ R fun u hu => by
    rw [mem_zeros_fiberEqs] at hu; exact hR u hu.1 hu.2
  refine Set.Finite.of_finite_image (f := fun p => tensC p.1 p.2) (hfin.subset ?_) ?_
  · rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    rw [mem_zeros_fiberEqs, linT_tensC]
    exact ⟨rankLeOne_tensC _ _, hp2⟩
  · rintro ⟨c, d⟩ ⟨hc, hcd⟩ ⟨c', d'⟩ ⟨hc', hcd'⟩ h
    simp only at hc hc' h hcd hcd'
    have hd : d = d' := funext fun b => by
      have := congrFun h (j, b); simpa [tensC, hc, hc'] using this
    subst hd
    have hd0 : d ≠ 0 := by
      rintro rfl
      apply hf; rw [← hcd]; ext l; simp [bil]
    obtain ⟨b, hb⟩ : ∃ b, d b ≠ 0 := by
      by_contra h'; push Not at h'; exact hd0 (funext h')
    have hcc : c = c' := funext fun a => by
      have := congrFun h (a, b); simp only [tensC] at this
      exact mul_right_cancel₀ hb this
    rw [hcc]

end ArithmeticRigidity.AssertionB
