/-
Section 21.1 of Price's manuscript (Hexagon 2612.03581v1), second part: the estimate (21.2) with
the parameters of the manuscript, and the number of scalars between two affine forms.

"Consequently for two such forms on their respective retained boxes, the scalar `λ ∈ k^×` in
`F_1(x) = λF_2(y)` takes at most `exp(O(L^{2τ}))` values. The ideal of `λ` is specified by the two
contents. Its log absolute values at all embeddings are bounded in absolute value by
`O(d(exp(L^γ) + L))`, since a nonzero integral entry has a lower bound by its norm as well as the
upper bound. Divide these ranges into unit intervals. At a fixed ideal and set of intervals, ratios
to one realizing scalar are units bounded by `e` in every embedding."

The parameters are written with `u = L^{τ/8}`, which is `L^{ω_0}` in the manuscript. The hits are
allowed only above rational primes up to `Z = exp(u²)`, there are at most `l = u⁴` of them for each
variable, and the widths are at least `T = exp(u⁸) = exp(L^τ)`. The manuscript takes
`Z = exp(L^{τ/2})` and `l = L^{τ/8}`; with the choice here `Z^l ≤ T` still holds. The exceptional
proportion is `exp(−L^{τ/8}/2)` as in the manuscript, and the numbers of contents and of scalars
are at most `exp(4L^τ)` and `exp(9L^τ)`, in place of `exp(L^{2τ})` and `exp(O(L^{2τ}))`.

* `isIntegral_div_of_vecContent`: two scalars with the same two contents differ by a unit.
* `log_conjugate_bounds`: the conjugates of a nonzero algebraic integer from below.
* `card_scalars_le`: the number of scalars, with explicit constants.
* `exists_minor_of_rank`: rank at least two gives a minor of `F(x)` and a coefficient `A_i` that
  does not vanish identically.
* `exists_content_count_param`: (21.2) in terms of `u`.
* `exists_content_count`: **(21.2)**, for a field of degree at most `200 (log L)²`.
* `exists_scalar_count`: **the number of scalars** in `F_1(x) = λF_2(y)`.
-/
import ArithmeticRigidity.AssertionB.AffineContent
import ArithmeticRigidity.AssertionB.FixedIdeal
import ArithmeticRigidity.PriceDeduction

open Finset Module NumberField
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

section Scalars

variable {k : Type*} [Field k] [NumberField k] {ν : Type*}

omit [NumberField k] in
/-- If `v = c w`, the content of `v` is `c` times the content of `w`. -/
theorem scale_vecContent {v w : ν → 𝓞 k} {c : k} (h : ∀ a, (v a : k) = c * w a) :
    (∀ y ∈ vecContent w, ∃ x ∈ vecContent v, (x : k) = c * y) ∧
      ∀ x ∈ vecContent v, ∃ y ∈ vecContent w, (x : k) = c * y := by
  constructor
  · intro y hy
    refine Submodule.span_induction
      (p := fun (y : 𝓞 k) _ => ∃ x ∈ vecContent v, (x : k) = c * y) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a, rfl⟩
      exact ⟨v a, mem_vecContent v a, h a⟩
    · exact ⟨0, Ideal.zero_mem _, by simp⟩
    · rintro y y' - - ⟨x, hx, hxy⟩ ⟨x', hx', hxy'⟩
      refine ⟨x + x', Ideal.add_mem _ hx hx', ?_⟩
      rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap] at hxy hxy' ⊢
      rw [map_add, map_add, hxy, hxy']; ring
    · rintro r y - ⟨x, hx, hxy⟩
      refine ⟨r * x, Ideal.mul_mem_left _ _ hx, ?_⟩
      rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap] at hxy ⊢
      rw [smul_eq_mul, map_mul, map_mul, hxy]; ring
  · intro x hx
    refine Submodule.span_induction
      (p := fun (x : 𝓞 k) _ => ∃ y ∈ vecContent w, (x : k) = c * y) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩
      exact ⟨w a, mem_vecContent w a, h a⟩
    · exact ⟨0, Ideal.zero_mem _, by simp⟩
    · rintro x x' - - ⟨y, hy, hxy⟩ ⟨y', hy', hxy'⟩
      refine ⟨y + y', Ideal.add_mem _ hy hy', ?_⟩
      rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap] at hxy hxy' ⊢
      rw [map_add, map_add, hxy, hxy']; ring
    · rintro r x - ⟨y, hy, hxy⟩
      refine ⟨r * y, Ideal.mul_mem_left _ _ hy, ?_⟩
      rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap] at hxy ⊢
      rw [smul_eq_mul, map_mul, map_mul, hxy]; ring

/-- **The ideal of the scalar is specified by the two contents**: two scalars with the same two
contents differ by a unit. -/
theorem isIntegral_div_of_vecContent {v w v' w' : ν → 𝓞 k} {c c' : k} (hc' : c' ≠ 0)
    (h : ∀ a, (v a : k) = c * w a) (h' : ∀ a, (v' a : k) = c' * w' a)
    (hv : vecContent v = vecContent v') (hw : vecContent w = vecContent w')
    (hw0 : vecContent w ≠ ⊥) : IsIntegral ℤ (c / c') := by
  let φ : 𝓞 k →ₗ[ℤ] k := (Algebra.linearMap (𝓞 k) k).restrictScalars ℤ
  let N : Submodule ℤ k := ((vecContent w).restrictScalars ℤ).map φ
  have hmem : ∀ y : k, y ∈ N ↔ ∃ x : 𝓞 k, x ∈ vecContent w ∧ (x : k) = y := fun y =>
    Submodule.mem_map
  have hN : N ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hw0
    intro hbot
    have hxN : (x : k) ∈ N := (hmem _).2 ⟨x, hx, rfl⟩
    rw [hbot, Submodule.mem_bot] at hxN
    exact hx0 (RingOfIntegers.coe_eq_zero_iff.1 hxN)
  have hfg : N.FG := (IsNoetherian.noetherian _).map φ
  refine isIntegral_of_smul_mem_submodule N hN hfg (c / c') ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (hmem y).1 hy
  obtain ⟨x₁, hx₁, hx₁e⟩ := (scale_vecContent h).1 x hx
  rw [hv] at hx₁
  obtain ⟨x₂, hx₂, hx₂e⟩ := (scale_vecContent h').2 x₁ hx₁
  refine (hmem _).2 ⟨x₂, by rwa [hw], ?_⟩
  rw [smul_eq_mul, div_mul_eq_mul_div, ← hx₁e, hx₂e, mul_div_cancel_left₀ _ hc']

/-- The logarithms of the conjugates of a nonzero algebraic integer with conjugates at most
`e ^ V`: "a nonzero integral entry has a lower bound by its norm as well as the upper bound". -/
theorem log_conjugate_bounds {x : 𝓞 k} (hx : x ≠ 0) {V : ℝ} (hV : 0 ≤ V)
    (h : ∀ σ : k →+* ℂ, ‖σ x‖ ≤ Real.exp V) (σ : k →+* ℂ) :
    -(finrank ℚ k * V) ≤ Real.log ‖σ x‖ ∧ Real.log ‖σ x‖ ≤ finrank ℚ k * V := by
  classical
  have hx' : (x : k) ≠ 0 := fun h0 => hx (RingOfIntegers.coe_eq_zero_iff.1 h0)
  have hpos : ∀ σ : k →+* ℂ, 0 < ‖σ x‖ := fun σ => norm_pos_iff.2 ((map_ne_zero σ).2 hx')
  have hle : ∀ σ : k →+* ℂ, Real.log ‖σ x‖ ≤ V := fun σ =>
    (Real.log_le_iff_le_exp (hpos σ)).2 (h σ)
  have hd : (1 : ℝ) ≤ finrank ℚ k := by exact_mod_cast (finrank_pos : 0 < finrank ℚ k)
  have hsum : 0 ≤ ∑ σ : k →+* ℂ, Real.log ‖σ x‖ := by
    rw [← Real.log_prod fun σ _ => (hpos σ).ne', PriceDeduction.prod_norm_embeddings]
    refine Real.log_nonneg ?_
    have h1 : ((Algebra.norm ℚ (x : k) : ℚ) : ℝ) = ((Algebra.norm ℤ x : ℤ) : ℝ) := by
      rw [← Algebra.coe_norm_int]; norm_cast
    rw [h1, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.2 hx)
  constructor
  · have h1 : ∑ σ' ∈ univ.erase σ, Real.log ‖σ' x‖ ≤ (finrank ℚ k - 1) * V := by
      refine (sum_le_card_nsmul _ _ V fun σ' _ => hle σ').trans ?_
      rw [card_erase_of_mem (mem_univ σ), card_univ, NumberField.Embeddings.card k ℂ, nsmul_eq_mul,
        Nat.cast_sub finrank_pos, Nat.cast_one]
    rw [← add_sum_erase _ _ (mem_univ σ)] at hsum
    nlinarith
  · exact (hle σ).trans (by nlinarith)

/-- The absolute norm of an algebraic integer with conjugates at most `e ^ V`. -/
theorem natAbs_norm_le {x : 𝓞 k} {V : ℝ} (h : ∀ σ : k →+* ℂ, ‖σ x‖ ≤ Real.exp V) {N : ℕ}
    (hN : 2 * (finrank ℚ k * V) ≤ N) : (Algebra.norm ℤ x).natAbs ≤ 2 ^ N := by
  have h1 : (((Algebra.norm ℤ x).natAbs : ℕ) : ℝ) ≤ Real.exp (finrank ℚ k * V) := by
    have h2 : (((Algebra.norm ℤ x).natAbs : ℕ) : ℝ) = |((Algebra.norm ℚ (x : k) : ℚ) : ℝ)| := by
      rw [← Algebra.coe_norm_int, Nat.cast_natAbs]
      push_cast
      norm_cast
    rw [h2, ← PriceDeduction.prod_norm_embeddings]
    calc ∏ σ : k →+* ℂ, ‖σ x‖ ≤ ∏ _σ : k →+* ℂ, Real.exp V :=
          prod_le_prod₀ (fun σ _ => norm_nonneg _) fun σ _ => h σ
      _ = Real.exp (finrank ℚ k * V) := by
          rw [prod_const, card_univ, NumberField.Embeddings.card k ℂ, ← Real.exp_natCast_mul]
  have h3 : Real.exp (finrank ℚ k * V) ≤ (2 : ℝ) ^ N := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 ^ N by positivity), Real.exp_le_exp, Real.log_pow]
    have h4 : (0.5 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h5 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  exact_mod_cast h1.trans h3

/-- **The number of scalars** `c` with `v = c w`, for vectors `v` and `w` from two finite sets
with bounded conjugates: at most the product of the numbers of contents, times
`(4 d V + 2) ^ d e ^ {9 d²}`. -/
theorem card_scalars_le [DecidableEq (Ideal (𝓞 k))] {V : ℝ} (hV : 0 ≤ V) {𝒱 𝒲 : Finset (ν → 𝓞 k)}
    (h𝒱 : ∀ v ∈ 𝒱, vecContent v ≠ ⊥ ∧ ∀ (σ : k →+* ℂ) (a : ν), ‖σ (v a)‖ ≤ Real.exp V)
    (h𝒲 : ∀ w ∈ 𝒲, ∀ (σ : k →+* ℂ) (a : ν), ‖σ (w a)‖ ≤ Real.exp V) (Λ : Finset k)
    (hΛ : ∀ c ∈ Λ, ∃ v ∈ 𝒱, ∃ w ∈ 𝒲, ∀ a, (v a : k) = c * w a) :
    (#Λ : ℝ) ≤ (4 * (finrank ℚ k * V) + 2) ^ finrank ℚ k *
      Real.exp (9 * (finrank ℚ k : ℝ) ^ 2) * (#(𝒱.image vecContent) * #(𝒲.image vecContent)) := by
  classical
  have hch : ∀ c : k, ∃ vw : (ν → 𝓞 k) × (ν → 𝓞 k), c ∈ Λ → vw.1 ∈ 𝒱 ∧ vw.2 ∈ 𝒲 ∧
      ∀ a, (vw.1 a : k) = c * vw.2 a := by
    intro c
    by_cases hc : c ∈ Λ
    · obtain ⟨v, hv, w, hw, h⟩ := hΛ c hc
      exact ⟨(v, w), fun _ => ⟨hv, hw, h⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hc⟩
  choose f hf using hch
  -- a nonzero entry
  have hentry : ∀ c ∈ Λ, ∃ a, (f c).1 a ≠ 0 := by
    intro c hc
    by_contra! hcon
    refine (h𝒱 _ (hf c hc).1).1 (le_bot_iff.1 (vecContent_le.2 fun a => ?_))
    rw [hcon a]; exact Ideal.zero_mem _
  have hc0 : ∀ c ∈ Λ, c ≠ 0 := by
    rintro c hc rfl
    obtain ⟨a, ha⟩ := hentry 0 hc
    have h1 : ((f 0).1 a : k) = 0 := by rw [(hf 0 hc).2.2 a, zero_mul]
    exact ha (RingOfIntegers.coe_eq_zero_iff.1 h1)
  set F : ℝ := (4 * (finrank ℚ k * V) + 2) ^ finrank ℚ k *
    Real.exp (9 * (finrank ℚ k : ℝ) ^ 2) with hF
  have hfib : ∀ x ∈ 𝒱.image vecContent ×ˢ 𝒲.image vecContent,
      (#{c ∈ Λ | (vecContent (f c).1, vecContent (f c).2) = x} : ℝ) ≤ F := by
    intro x _
    refine (card_le_of_integral_ratios (q := 2 * (finrank ℚ k * V)) (by positivity) _
      (fun c hc => hc0 c (mem_filter.1 hc).1) (fun c hc c' hc' => ?_)
      fun c hc σ => ?_).trans (le_of_eq ?_)
    · obtain ⟨hcΛ, hcx⟩ := mem_filter.1 hc
      obtain ⟨hcΛ', hcx'⟩ := mem_filter.1 hc'
      have h1 := Prod.ext_iff.1 (hcx'.trans hcx.symm)
      refine isIntegral_div_of_vecContent (hc0 c hcΛ) (hf c' hcΛ').2.2 (hf c hcΛ).2.2 h1.1 h1.2 ?_
      intro h0
      obtain ⟨a, ha⟩ := hentry c' hcΛ'
      have h2 := mem_vecContent (f c').2 a
      rw [h0, Ideal.mem_bot] at h2
      have h3 : ((f c').1 a : k) = 0 := by rw [(hf c' hcΛ').2.2 a, h2]; simp
      exact ha (RingOfIntegers.coe_eq_zero_iff.1 h3)
    · have hcΛ := (mem_filter.1 hc).1
      obtain ⟨a, ha⟩ := hentry c hcΛ
      have h1 := (hf c hcΛ).2.2 a
      have h2 : (f c).2 a ≠ 0 := by
        intro h0
        have h3 : ((f c).1 a : k) = 0 := by rw [h1, h0]; simp
        exact ha (RingOfIntegers.coe_eq_zero_iff.1 h3)
      have h3 := log_conjugate_bounds ha hV (fun σ => (h𝒱 _ (hf c hcΛ).1).2 σ a) σ
      have h4 := log_conjugate_bounds h2 hV (fun σ => h𝒲 _ (hf c hcΛ).2.1 σ a) σ
      have h5 : Real.log ‖σ ((f c).1 a)‖ = Real.log ‖σ c‖ + Real.log ‖σ ((f c).2 a)‖ := by
        rw [h1, map_mul, norm_mul, Real.log_mul]
        · exact (norm_pos_iff.2 ((map_ne_zero σ).2 (hc0 c hcΛ))).ne'
        · exact (norm_pos_iff.2 ((map_ne_zero σ).2 fun h =>
            h2 (RingOfIntegers.coe_eq_zero_iff.1 h))).ne'
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    · rw [hF]; ring_nf
  have hmaps : ∀ c ∈ Λ, (vecContent (f c).1, vecContent (f c).2) ∈
      𝒱.image vecContent ×ˢ 𝒲.image vecContent := fun c hc =>
    mem_product.2 ⟨mem_image_of_mem _ (hf c hc).1, mem_image_of_mem _ (hf c hc).2.1⟩
  calc (#Λ : ℝ) = ∑ x ∈ 𝒱.image vecContent ×ˢ 𝒲.image vecContent,
        (#{c ∈ Λ | (vecContent (f c).1, vecContent (f c).2) = x} : ℝ) := by
        exact_mod_cast card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _x ∈ 𝒱.image vecContent ×ˢ 𝒲.image vecContent, F := sum_le_sum hfib
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_product]; push_cast; ring

end Scalars

section Parameters

variable {k : Type*} [Field k] [NumberField k] {ι ν : Type*} [Fintype ι]

/-- The vectors of coefficients of the form, including the constant, over the field. -/
def coeffVectors (A₀ : ν → 𝓞 k) (A : ι → ν → 𝓞 k) : Set (ν → k) :=
  insert (fun a => (A₀ a : k)) (Set.range fun j a => (A j a : k))

omit [NumberField k] in
/-- **Rank at least two** gives a nonzero coefficient `A_i` and a minor of `F(x)` and `A_i` that
does not vanish identically. -/
theorem exists_minor_of_rank {A₀ : ν → 𝓞 k} {A : ι → ν → 𝓞 k}
    (h : 2 ≤ finrank k (Submodule.span k (coeffVectors A₀ A))) :
    ∃ i a b, A i a ≠ 0 ∧
      (A₀ b * A i a - A₀ a * A i b ≠ 0 ∨ ∃ j, A j b * A i a - A j a * A i b ≠ 0) := by
  classical
  -- a line that contains all the vectors
  have hline : ∀ v : ν → k, ¬ ∀ w ∈ coeffVectors A₀ A, w ∈ Submodule.span k {v} := by
    intro v hv
    have h1 : Submodule.span k (coeffVectors A₀ A) ≤ Submodule.span k {v} := Submodule.span_le.2 hv
    have h2 := Submodule.finrank_mono h1
    have h3 : finrank k (Submodule.span k {v}) ≤ 1 := by
      refine (finrank_span_le_card ({v} : Set (ν → k))).trans (by simp)
    lia
  by_cases hA : ∃ i a, A i a ≠ 0
  · obtain ⟨i, a, ha⟩ := hA
    by_contra! hcon
    have ha' : (A i a : k) ≠ 0 := fun h0 => ha (RingOfIntegers.coe_eq_zero_iff.1 h0)
    have key : ∀ w : ν → 𝓞 k, (∀ b, w b * A i a - w a * A i b = 0) →
        (fun b => (w b : k)) ∈ Submodule.span k {fun b => (A i b : k)} := by
      intro w hw
      refine Submodule.mem_span_singleton.2 ⟨(w a : k) / A i a, ?_⟩
      funext b
      have h1 := congrArg (algebraMap (𝓞 k) k) (hw b)
      rw [map_sub, map_mul, map_mul, map_zero, sub_eq_zero] at h1
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff ha']
      exact h1.symm
    refine hline (fun b => (A i b : k)) fun w hw => ?_
    rcases hw with rfl | ⟨j, rfl⟩
    · exact key A₀ fun b => (hcon i a b ha).1
    · exact key (A j) fun b => (hcon i a b ha).2 j
  · push Not at hA
    exfalso
    refine hline (fun a => (A₀ a : k)) fun w hw => ?_
    rcases hw with rfl | ⟨j, rfl⟩
    · exact Submodule.mem_span_singleton_self _
    · have h1 : (fun a => (A j a : k)) = 0 := by
        funext a; rw [hA j a]; simp
      simp only [h1]
      exact Submodule.zero_mem _

omit [NumberField k] in
/-- The size of the form on the box. -/
theorem norm_affForm_le [DecidableEq ι] {A₀ : ν → 𝓞 k} {A : ι → ν → 𝓞 k} {M : ι → ℕ} {u : ℝ}
    (hr : (Fintype.card ι : ℝ) ≤ u)
    (h₀ : ∀ (σ : k →+* ℂ) a, ‖σ (A₀ a)‖ ≤ Real.exp (Real.exp u))
    (hA : ∀ (σ : k →+* ℂ) j a, ‖σ (A j a)‖ ≤ Real.exp (Real.exp u))
    (hM : ∀ j, (M j : ℝ) ≤ Real.exp (2 * Real.exp u)) {x : ι → ℤ} (hx : x ∈ intBox M)
    (σ : k →+* ℂ) (a : ν) : ‖σ (affForm A₀ A x a)‖ ≤ Real.exp (4 * Real.exp u) := by
  set E := Real.exp (Real.exp u) with hE
  set F := Real.exp (2 * Real.exp u) with hF
  have hE0 : 0 < E := Real.exp_pos _
  have hF1 : 1 ≤ F := Real.one_le_exp (by positivity)
  have h1 : σ (affForm A₀ A x a) = σ (A₀ a) + ∑ j, (x j : ℂ) * σ (A j a) := by
    have h2 : ((affForm A₀ A x a : 𝓞 k) : k) = (A₀ a : k) + ∑ j, (x j : k) * (A j a : k) := by
      rw [affForm, RingOfIntegers.coe_eq_algebraMap, map_add, map_sum]
      exact congrArg _ (sum_congr rfl fun j _ => by rw [map_mul, map_intCast])
    rw [h2, map_add, map_sum]
    congr 1
    exact sum_congr rfl fun j _ => by rw [map_mul, map_intCast]
  have h2 : ∀ j, ‖(x j : ℂ) * σ (A j a)‖ ≤ F * E := by
    intro j
    rw [norm_mul, Complex.norm_intCast]
    refine mul_le_mul (le_trans ?_ (hM j)) (hA σ j a) (norm_nonneg _) (by positivity)
    exact_mod_cast mem_intBox.1 hx j
  have h3 : ‖σ (affForm A₀ A x a)‖ ≤ E + u * (F * E) := by
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add (h₀ σ a) ?_)
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans ?_)
    rw [card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hr (by positivity)
  refine h3.trans ?_
  have h4 : 1 + u ≤ E := by
    have h5 := Real.add_one_le_exp u
    have h6 := Real.add_one_le_exp (Real.exp u)
    linarith
  calc E + u * (F * E) ≤ (1 + u) * (F * E) := by nlinarith
    _ ≤ E * (F * E) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = Real.exp (4 * Real.exp u) := by
        rw [hE, hF, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

end Parameters

section Arithmetic

theorem poly_le_exp {u : ℝ} (hu : 100 ≤ u) : 1000 * u ^ 2 ≤ Real.exp u := by
  have h1 := Real.pow_div_factorial_le_exp (x := u) (by linarith) 5
  have h2 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [h2] at h1
  refine le_trans ?_ h1
  rw [le_div_iff₀ (by norm_num)]
  have h3 : (1000000 : ℝ) ≤ u ^ 3 := by
    calc (1000000 : ℝ) = 100 ^ 3 := by norm_num
      _ ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu 3
  have h4 : (0 : ℝ) ≤ u ^ 2 := by positivity
  nlinarith

/-- The arithmetic of the exceptional proportion. -/
theorem exceptional_arith {u d r T Z z' N : ℝ} (hu : 100 ≤ u) (hd0 : 0 ≤ d) (hd : d ≤ u)
    (hr : r ≤ u) (hT : T = Real.exp (u ^ 8)) (hZ1 : Real.exp (u ^ 2) ≤ Z + 1)
    (hZ2 : Z ≤ Real.exp (u ^ 2)) (hZ : 1 ≤ Z) (hN : N ≤ 13 * u * Real.exp u)
    (hz' : Real.exp (u ^ 4) ≤ z') :
    1 / T + 2 * N * (1 / Z + 1 / T) +
      r * (2 * (Real.exp (Real.exp 1 * (d * (1 + Real.log Z))) / z')) ≤ Real.exp (-u / 2) := by
  have hu0 : 0 < u := by linarith
  have hZ0 : 0 < Z := by linarith
  have hlogZ : Real.log Z ≤ u ^ 2 := (Real.log_le_iff_le_exp hZ0).2 hZ2
  have hlogZ0 : 0 ≤ Real.log Z := Real.log_nonneg hZ
  have hT0 : 0 < T := hT ▸ Real.exp_pos _
  have hz'0 : 0 < z' := (Real.exp_pos _).trans_le hz'
  have hp := poly_le_exp hu
  have h100 : 100 * u ≤ u ^ 2 := by nlinarith
  -- `1 / T`
  have h1 : 1 / T ≤ Real.exp (-(u ^ 2)) := by
    rw [hT, one_div, ← Real.exp_neg]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  -- `1 / Z`
  have h2 : 1 / Z ≤ 2 * Real.exp (-(u ^ 2)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hZ0 (Real.exp_pos _)]
    linarith
  -- the second term
  have h3 : 2 * N * (1 / Z + 1 / T) ≤ Real.exp (-u) := by
    calc 2 * N * (1 / Z + 1 / T)
        ≤ 2 * (13 * u * Real.exp u) * (2 * Real.exp (-(u ^ 2)) + Real.exp (-(u ^ 2))) := by
          gcongr
      _ = 78 * u * (Real.exp u * Real.exp (-(u ^ 2))) := by ring
      _ ≤ Real.exp u * (Real.exp u * Real.exp (-(u ^ 2))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
      _ = Real.exp (u + (u + -(u ^ 2))) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (-u) := Real.exp_le_exp.2 (by nlinarith)
  -- the third term
  have h4 : r * (2 * (Real.exp (Real.exp 1 * (d * (1 + Real.log Z))) / z')) ≤ Real.exp (-u) := by
    have h5 : Real.exp (Real.exp 1 * (d * (1 + Real.log Z))) ≤
        Real.exp (3 * (u * (1 + u ^ 2))) := by
      refine Real.exp_le_exp.2 ?_
      have h6 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
      gcongr
    calc r * (2 * (Real.exp (Real.exp 1 * (d * (1 + Real.log Z))) / z'))
        ≤ u * (2 * (Real.exp (3 * (u * (1 + u ^ 2))) / Real.exp (u ^ 4))) := by gcongr
      _ = 2 * u * Real.exp (3 * (u * (1 + u ^ 2)) - u ^ 4) := by rw [Real.exp_sub]; ring
      _ ≤ Real.exp u * Real.exp (3 * (u * (1 + u ^ 2)) - u ^ 4) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          nlinarith
      _ = Real.exp (u + (3 * (u * (1 + u ^ 2)) - u ^ 4)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-u) := by
          refine Real.exp_le_exp.2 ?_
          have h6 : 100 * u ^ 3 ≤ u ^ 4 := by
            have : (0 : ℝ) ≤ u ^ 3 := by positivity
            nlinarith
          have h7 : 100 * u ^ 2 ≤ u ^ 3 := by
            have : (0 : ℝ) ≤ u ^ 2 := by positivity
            nlinarith
          nlinarith
  have h5 : 1 / T ≤ Real.exp (-u) := h1.trans (Real.exp_le_exp.2 (by nlinarith))
  have h6 : (3 : ℝ) ≤ Real.exp (u / 2) := by
    have := Real.add_one_le_exp (u / 2)
    linarith
  calc 1 / T + 2 * N * (1 / Z + 1 / T) +
        r * (2 * (Real.exp (Real.exp 1 * (d * (1 + Real.log Z))) / z'))
      ≤ Real.exp (-u) + Real.exp (-u) + Real.exp (-u) := add_le_add (add_le_add h5 h3) h4
    _ = 3 * Real.exp (-u) := by ring
    _ ≤ Real.exp (u / 2) * Real.exp (-u) := mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
    _ = Real.exp (-u / 2) := by rw [← Real.exp_add]; congr 1; ring

/-- The arithmetic of the number of contents. -/
theorem contents_arith {u P N : ℝ} {D : ℕ} (hu : 100 ≤ u) (hP0 : 0 ≤ P)
    (hP : P ≤ u * Real.exp (u ^ 2)) (hN0 : 0 ≤ N) (hN : N ≤ 13 * u * Real.exp u)
    (hD : (D : ℝ) ≤ u * (u * (u ^ 4 + 1))) : (1 + P * N) ^ D ≤ Real.exp (4 * u ^ 8) := by
  have hu0 : 0 < u := by linarith
  have hp := poly_le_exp hu
  have h1 : 1 + P * N ≤ Real.exp (u ^ 2 + 2 * u) := by
    have h2 : P * N ≤ (u * Real.exp (u ^ 2)) * (13 * u * Real.exp u) := by gcongr
    have h3 : (1 : ℝ) ≤ Real.exp (u ^ 2) * Real.exp u := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by positivity)
    calc 1 + P * N ≤ Real.exp (u ^ 2) * Real.exp u +
          (u * Real.exp (u ^ 2)) * (13 * u * Real.exp u) := add_le_add h3 h2
      _ = (1 + 13 * u ^ 2) * (Real.exp (u ^ 2) * Real.exp u) := by ring
      _ ≤ Real.exp u * (Real.exp (u ^ 2) * Real.exp u) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
      _ = Real.exp (u ^ 2 + 2 * u) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (1 + P * N) ^ D ≤ Real.exp (u ^ 2 + 2 * u) ^ D :=
        pow_le_pow_left₀ (by positivity) h1 _
    _ = Real.exp (D * (u ^ 2 + 2 * u)) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp (4 * u ^ 8) := by
        refine Real.exp_le_exp.2 ?_
        have h2 : u ^ 2 + 2 * u ≤ 2 * u ^ 2 := by nlinarith
        have h3 : u ^ 4 + 1 ≤ 2 * u ^ 4 := by
          have : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ (by linarith)
          linarith
        calc (D : ℝ) * (u ^ 2 + 2 * u) ≤ (u * (u * (2 * u ^ 4))) * (2 * u ^ 2) := by
              refine mul_le_mul (hD.trans ?_) h2 (by positivity) (by positivity)
              gcongr
          _ = _ := by ring

end Arithmetic

section Main

variable {k : Type*} [Field k] [NumberField k] {ι ν : Type*} [Fintype ι] [DecidableEq ι]

/-- **Section 21.1 with one parameter `u ≥ 100`**, which is `L ^ {τ/8}` in the application: the
degree and the number of variables are at most `u`, the coefficients have logarithmic size at
most `e ^ u`, and the widths lie between `e ^ {u ^ 8}` and `e ^ {2 e ^ u}`. -/
theorem exists_content_count_param {A₀ : ν → 𝓞 k} {A : ι → ν → 𝓞 k} {M : ι → ℕ} {u : ℝ}
    (hu : 100 ≤ u) (hd : (finrank ℚ k : ℝ) ≤ u) (hr : (Fintype.card ι : ℝ) ≤ u)
    (h₀ : ∀ (σ : k →+* ℂ) a, ‖σ (A₀ a)‖ ≤ Real.exp (Real.exp u))
    (hA : ∀ (σ : k →+* ℂ) j a, ‖σ (A j a)‖ ≤ Real.exp (Real.exp u))
    (hM₁ : ∀ j, Real.exp (u ^ 8) ≤ M j) (hM₂ : ∀ j, (M j : ℝ) ≤ Real.exp (2 * Real.exp u))
    (hrank : 2 ≤ finrank k (Submodule.span k (coeffVectors A₀ A))) :
    ∃ G ⊆ intBox M, (#(intBox M \ G) : ℝ) ≤ Real.exp (-u / 2) * #(intBox M) ∧
      (∀ x ∈ G, vecContent (affForm A₀ A x) ≠ ⊥) ∧
      ∀ 𝒞 : Finset (Ideal (𝓞 k)), (∀ I ∈ 𝒞, ∃ x ∈ G, vecContent (affForm A₀ A x) = I) →
        (#𝒞 : ℝ) ≤ Real.exp (4 * u ^ 8) := by
  classical
  obtain ⟨i, a, b, ha, hab⟩ := exists_minor_of_rank hrank
  have hu0 : 0 < u := by linarith
  set d := finrank ℚ k with hdd
  have hd0 : 0 < d := finrank_pos
  have hexp1 : 1 ≤ Real.exp u := Real.one_le_exp hu0.le
  -- the parameters
  set T := Real.exp (u ^ 8) with hT
  set Z := ⌊Real.exp (u ^ 2)⌋₊ with hZ
  set l := ⌈u ^ 4⌉₊ with hl
  set N := ⌈2 * (d * (6 * Real.exp u))⌉₊ with hN
  have hZ1 : 1 ≤ Z := Nat.le_floor (by exact_mod_cast Real.one_le_exp (by positivity))
  have hZ2 : (Z : ℝ) ≤ Real.exp (u ^ 2) := Nat.floor_le (Real.exp_pos _).le
  have hZ3 : Real.exp (u ^ 2) ≤ Z + 1 := (Nat.lt_floor_add_one _).le
  have hl1 : u ^ 4 ≤ l := Nat.le_ceil _
  have hl2 : (l : ℝ) ≤ u ^ 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hN1 : 2 * (d * (6 * Real.exp u)) ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ 13 * u * Real.exp u := by
    have h1 : (N : ℝ) ≤ 2 * (d * (6 * Real.exp u)) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (d : ℝ) * Real.exp u ≤ u * Real.exp u := by gcongr
    have h3 : 1 ≤ u * Real.exp u := by nlinarith
    linarith
  have hTM : ∀ j, T ≤ 2 * M j + 1 := fun j => by
    have h1 := hM₁ j
    have h2 : (0 : ℝ) ≤ M j := Nat.cast_nonneg _
    linarith
  have hZl : (Z : ℝ) ^ l ≤ T := by
    calc (Z : ℝ) ^ l ≤ Real.exp (u ^ 2) ^ l := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ2 _
      _ = Real.exp (l * u ^ 2) := (Real.exp_natCast_mul _ _).symm
      _ ≤ T := by
          refine Real.exp_le_exp.2 ?_
          have h1 : u ^ 4 + 1 ≤ u ^ 6 := by
            have h2 : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ (by linarith)
            have h3 : (2 : ℝ) ≤ u ^ 2 := by nlinarith
            calc u ^ 4 + 1 ≤ u ^ 4 * 2 := by linarith
              _ ≤ u ^ 4 * u ^ 2 := by gcongr
              _ = u ^ 6 := by ring
          calc (l : ℝ) * u ^ 2 ≤ u ^ 6 * u ^ 2 :=
                mul_le_mul_of_nonneg_right (hl2.trans h1) (by positivity)
            _ = u ^ 8 := by ring
  -- the sizes
  have hF : ∀ x ∈ intBox M, ∀ (σ : k →+* ℂ) c, ‖σ (affForm A₀ A x c)‖ ≤
      Real.exp (4 * Real.exp u) := fun x hx σ c => norm_affForm_le hr h₀ hA hM₂ hx σ c
  have hNa : (Algebra.norm ℤ (A i a)).natAbs ≤ 2 ^ N :=
    natAbs_norm_le (V := 6 * Real.exp u) (fun σ => (hA σ i a).trans
      (Real.exp_le_exp.2 (by linarith))) hN1
  have hNm : ∀ x ∈ intBox M, minorAt A₀ A i a b x ≠ 0 →
      (Algebra.norm ℤ (minorAt A₀ A i a b x)).natAbs ≤ 2 ^ N := by
    intro x hx _
    refine natAbs_norm_le (V := 6 * Real.exp u) (fun σ => ?_) hN1
    have h1 : σ (minorAt A₀ A i a b x) =
        σ (affForm A₀ A x b) * σ (A i a) - σ (affForm A₀ A x a) * σ (A i b) := by
      rw [minorAt, RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul, map_mul, map_sub, map_mul,
        map_mul]
    have h2 : ∀ c c', ‖σ (affForm A₀ A x c) * σ (A i c')‖ ≤ Real.exp (5 * Real.exp u) := by
      intro c c'
      rw [norm_mul]
      calc ‖σ (affForm A₀ A x c)‖ * ‖σ (A i c')‖
          ≤ Real.exp (4 * Real.exp u) * Real.exp (Real.exp u) :=
            mul_le_mul (hF x hx σ c) (hA σ i c') (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (5 * Real.exp u) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : (2 : ℝ) ≤ Real.exp (Real.exp u) := by
      have := Real.add_one_le_exp (Real.exp u)
      linarith
    rw [h1]
    calc _ ≤ Real.exp (5 * Real.exp u) + Real.exp (5 * Real.exp u) :=
          (norm_sub_le _ _).trans (add_le_add (h2 b a) (h2 a b))
      _ = 2 * Real.exp (5 * Real.exp u) := by ring
      _ ≤ Real.exp (Real.exp u) * Real.exp (5 * Real.exp u) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (6 * Real.exp u) := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨G, hGM, hGc, hG⟩ := exists_good_points (Real.exp_pos _) hTM hZ1 hZl
    (Real.exp_pos 1) ha hab hNa hNm
  refine ⟨G, hGM, hGc.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)),
    fun x hx => (hG x hx).1, fun 𝒞 h𝒞 => ?_⟩
  · refine exceptional_arith hu (Nat.cast_nonneg _) hd hr rfl hZ3 hZ2 (by exact_mod_cast hZ1) hN2 ?_
    rw [← Real.exp_natCast_mul, mul_one]
    exact Real.exp_le_exp.2 hl1
  · have h1 := card_contents_le (I₀ := formContent A₀ A) (Z := Z) (E := N)
      (D := d * (Fintype.card ι * l)) 𝒞 (fun I hI => ?_) (fun I hI P hP hP0 hle => ?_)
      (fun I hI S hS hSP => ?_)
    · have h2 : (#𝒞 : ℝ) ≤ (1 + #(smallPrimes k Z) * N) ^ (d * (Fintype.card ι * l)) := by
        exact_mod_cast h1
      refine h2.trans (contents_arith hu (Nat.cast_nonneg _) ?_ (Nat.cast_nonneg _) hN2 ?_)
      · calc (#(smallPrimes k Z) : ℝ) ≤ d * Z := by exact_mod_cast card_smallPrimes_le Z
          _ ≤ u * Real.exp (u ^ 2) := by gcongr
      · push_cast
        gcongr
    · obtain ⟨x, hx, rfl⟩ := h𝒞 I hI
      refine ⟨(hG x hx).1, vecContent_affForm_le A₀ A x, ?_⟩
      obtain ⟨c, hc⟩ : ∃ c, affForm A₀ A x c ≠ 0 := by
        by_contra! hcon
        refine (hG x hx).1 (le_bot_iff.1 (vecContent_le.2 fun c => ?_))
        rw [hcon c]; exact Ideal.zero_mem _
      have h2 : (Algebra.norm ℤ (affForm A₀ A x c)).natAbs ≤ 2 ^ N :=
        natAbs_norm_le (V := 6 * Real.exp u) (fun σ => (hF x (hGM hx) σ c).trans
          (Real.exp_le_exp.2 (by linarith))) hN1
      refine le_trans (Nat.le_of_dvd (Int.natAbs_pos.2 (Algebra.norm_ne_zero_iff.2 hc)) ?_) h2
      rw [← Ideal.absNorm_span_singleton]
      exact Ideal.absNorm_dvd_absNorm_of_le
        ((Ideal.span_singleton_le_iff_mem _).2 (mem_vecContent _ c))
    · obtain ⟨x, hx, rfl⟩ := h𝒞 I hI
      exact (hG x hx).2.1 P hP hP0 hle
    · obtain ⟨x, hx, rfl⟩ := h𝒞 I hI
      exact (hG x hx).2.2 S hS hSP

end Main

section Statements

/-- The parameter `u = L ^ {τ/8}` for large `L`. -/
theorem eventually_content_param {τ : ℝ} (hτ : 0 < τ) : ∀ᶠ L : ℝ in Filter.atTop,
    100 ≤ L ^ (τ / 8) ∧ 200 * Real.log L ^ 2 ≤ L ^ (τ / 8) ∧ L ≤ Real.exp (L ^ (τ / 8)) ∧
      L ^ (τ / 10) ≤ L ^ (τ / 8) ∧ (L ^ (τ / 8)) ^ 8 = L ^ τ := by
  have h8 : 0 < τ / 8 := by positivity
  have h1 := (isLittleO_log_rpow_rpow_atTop (s := τ / 8) 2 h8).bound
    (show (0 : ℝ) < 1 / 200 by norm_num)
  have h2 := (isLittleO_log_rpow_atTop h8).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop h8).eventually_ge_atTop 100, h1, h2] with L hL h3 h4 h5
  have hL0 : 0 < L := by linarith
  have hp : 0 < L ^ (τ / 8) := Real.rpow_pos_of_pos hL0 _
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  refine ⟨h3, ?_, ?_, Real.rpow_le_rpow_of_exponent_le hL (by linarith), ?_⟩
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hp.le] at h4
    have h6 : Real.log L ^ (2 : ℝ) = Real.log L ^ 2 := by norm_cast
    rw [h6] at h4
    linarith
  · rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hp.le, one_mul] at h5
    exact (Real.log_le_iff_le_exp hL0).1 h5
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1
    push_cast
    ring

/-- **Section 21.1 of the manuscript, estimate (21.2).**  Let `F(x) = A₀ + ∑ x_j A_j` be a
vector-valued affine form over the integers of a number field of degree at most `200 (log L)²`,
in at most `L ^ {τ/10}` variables, whose coefficient vectors, including the constant, have rank at
least two and logarithmic size at most `exp(L ^ {τ/10})`.  On the box `|x_j| ≤ M_j`, with
`exp(L ^ τ) ≤ M_j ≤ e ^ {2L}`, except for a proportion at most `exp(−L ^ {τ/8} / 2)`, the vector
`F(x)` is nonzero, and its content takes at most `exp(4 L ^ τ)` values. -/
theorem exists_content_count.{u₁, u₂, u₃} {τ : ℝ} (hτ : 0 < τ) : ∃ L₀ : ℝ, ∀ L ≥ L₀,
    ∀ (k : Type u₁) [Field k] [NumberField k] (ι : Type u₂) [Fintype ι] [DecidableEq ι]
      (ν : Type u₃) (A₀ : ν → 𝓞 k) (A : ι → ν → 𝓞 k) (M : ι → ℕ),
      (finrank ℚ k : ℝ) ≤ 200 * Real.log L ^ 2 → (Fintype.card ι : ℝ) ≤ L ^ (τ / 10) →
      (∀ (σ : k →+* ℂ) a, ‖σ (A₀ a)‖ ≤ Real.exp (Real.exp (L ^ (τ / 10)))) →
      (∀ (σ : k →+* ℂ) j a, ‖σ (A j a)‖ ≤ Real.exp (Real.exp (L ^ (τ / 10)))) →
      (∀ j, Real.exp (L ^ τ) ≤ M j) → (∀ j, (M j : ℝ) ≤ Real.exp (2 * L)) →
      2 ≤ finrank k (Submodule.span k (coeffVectors A₀ A)) →
      ∃ G ⊆ intBox M,
        (#(intBox M \ G) : ℝ) ≤ Real.exp (-(L ^ (τ / 8)) / 2) * #(intBox M) ∧
        (∀ x ∈ G, affForm A₀ A x ≠ 0) ∧
        ∀ 𝒞 : Finset (Ideal (𝓞 k)), (∀ I ∈ 𝒞, ∃ x ∈ G, vecContent (affForm A₀ A x) = I) →
          (#𝒞 : ℝ) ≤ Real.exp (4 * L ^ τ) := by
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 (eventually_content_param hτ)
  refine ⟨L₀, fun L hL k _ _ ι _ _ ν A₀ A M hd hr h₀ hA hM₁ hM₂ hrank => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hL₀ L hL
  have h6 : Real.exp (Real.exp (L ^ (τ / 10))) ≤ Real.exp (Real.exp (L ^ (τ / 8))) :=
    Real.exp_le_exp.2 (Real.exp_le_exp.2 h4)
  obtain ⟨G, hG, hGc, hG0, hGn⟩ := exists_content_count_param (M := M) h1 (hd.trans h2)
    (hr.trans h4) (fun σ a => (h₀ σ a).trans h6) (fun σ j a => (hA σ j a).trans h6)
    (fun j => by rw [h5]; exact hM₁ j)
    (fun j => (hM₂ j).trans (Real.exp_le_exp.2 (by linarith))) hrank
  refine ⟨G, hG, hGc, fun x hx h0 => hG0 x hx ?_, fun 𝒞 h𝒞 => ?_⟩
  · refine le_bot_iff.1 (vecContent_le.2 fun a => ?_)
    rw [h0]; exact Ideal.zero_mem _
  · rw [← h5]; exact hGn 𝒞 h𝒞

/-- **Section 21.1 of the manuscript, the scalars.**  For two forms as in `exists_content_count`,
and sets `G₁`, `G₂` of points of their boxes on which the forms do not vanish and have at most
`exp(4 L ^ τ)` contents, the scalars `c` with `F₁(x) = c F₂(y)`, `x ∈ G₁`, `y ∈ G₂`, take at most
`exp(9 L ^ τ)` values. -/
theorem exists_scalar_count.{u₁, u₂, u₃} {τ : ℝ} (hτ : 0 < τ) : ∃ L₀ : ℝ, ∀ L ≥ L₀,
    ∀ (k : Type u₁) [Field k] [NumberField k] (ι κ : Type u₂) [Fintype ι] [DecidableEq ι]
      [Fintype κ] [DecidableEq κ] (ν : Type u₃) (A₀ : ν → 𝓞 k) (A : ι → ν → 𝓞 k) (M : ι → ℕ)
      (B₀ : ν → 𝓞 k) (B : κ → ν → 𝓞 k) (N : κ → ℕ),
      (finrank ℚ k : ℝ) ≤ 200 * Real.log L ^ 2 → (Fintype.card ι : ℝ) ≤ L ^ (τ / 10) →
      (Fintype.card κ : ℝ) ≤ L ^ (τ / 10) →
      (∀ (σ : k →+* ℂ) a, ‖σ (A₀ a)‖ ≤ Real.exp (Real.exp (L ^ (τ / 10)))) →
      (∀ (σ : k →+* ℂ) j a, ‖σ (A j a)‖ ≤ Real.exp (Real.exp (L ^ (τ / 10)))) →
      (∀ (σ : k →+* ℂ) a, ‖σ (B₀ a)‖ ≤ Real.exp (Real.exp (L ^ (τ / 10)))) →
      (∀ (σ : k →+* ℂ) j a, ‖σ (B j a)‖ ≤ Real.exp (Real.exp (L ^ (τ / 10)))) →
      (∀ j, (M j : ℝ) ≤ Real.exp (2 * L)) → (∀ j, (N j : ℝ) ≤ Real.exp (2 * L)) →
      ∀ G₁ ⊆ intBox M, ∀ G₂ ⊆ intBox N, (∀ x ∈ G₁, affForm A₀ A x ≠ 0) →
        (∀ 𝒞 : Finset (Ideal (𝓞 k)), (∀ I ∈ 𝒞, ∃ x ∈ G₁, vecContent (affForm A₀ A x) = I) →
          (#𝒞 : ℝ) ≤ Real.exp (4 * L ^ τ)) →
        (∀ 𝒞 : Finset (Ideal (𝓞 k)), (∀ I ∈ 𝒞, ∃ y ∈ G₂, vecContent (affForm B₀ B y) = I) →
          (#𝒞 : ℝ) ≤ Real.exp (4 * L ^ τ)) →
        ∀ Λ : Finset k, (∀ c ∈ Λ, ∃ x ∈ G₁, ∃ y ∈ G₂, ∀ a,
          (affForm A₀ A x a : k) = c * affForm B₀ B y a) →
          (#Λ : ℝ) ≤ Real.exp (9 * L ^ τ) := by
  classical
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 (eventually_content_param hτ)
  refine ⟨L₀, fun L hL k _ _ ι κ _ _ _ _ ν A₀ A M B₀ B N hd hr hs h₀ hA hB₀ hB hM hN G₁ hG₁ G₂ hG₂
    hne h𝒞₁ h𝒞₂ Λ hΛ => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hL₀ L hL
  set u := L ^ (τ / 8) with hu
  have hu0 : 0 < u := by linarith
  have h6 : Real.exp (Real.exp (L ^ (τ / 10))) ≤ Real.exp (Real.exp u) :=
    Real.exp_le_exp.2 (Real.exp_le_exp.2 h4)
  have h7 : Real.exp (2 * L) ≤ Real.exp (2 * Real.exp u) := Real.exp_le_exp.2 (by linarith)
  have hdu : (finrank ℚ k : ℝ) ≤ u := hd.trans h2
  have hmain := card_scalars_le (V := 4 * Real.exp u) (by positivity)
    (𝒱 := G₁.image fun x => affForm A₀ A x) (𝒲 := G₂.image fun y => affForm B₀ B y)
    (fun v hv => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      refine ⟨fun h => hne x hx (funext fun a => ?_), fun σ a =>
        norm_affForm_le (hr.trans h4) (fun σ a => (h₀ σ a).trans h6)
          (fun σ j a => (hA σ j a).trans h6) (fun j => (hM j).trans h7) (hG₁ hx) σ a⟩
      have h8 := mem_vecContent (affForm A₀ A x) a
      rwa [h, Ideal.mem_bot] at h8)
    (fun w hw σ a => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
      exact norm_affForm_le (hs.trans h4) (fun σ a => (hB₀ σ a).trans h6)
        (fun σ j a => (hB σ j a).trans h6) (fun j => (hN j).trans h7) (hG₂ hy) σ a) Λ
    fun c hc => by
      obtain ⟨x, hx, y, hy, h⟩ := hΛ c hc
      exact ⟨_, mem_image_of_mem _ hx, _, mem_image_of_mem _ hy, h⟩
  have h8 := h𝒞₁ ((G₁.image fun x => affForm A₀ A x).image vecContent) fun I hI => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hI
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    exact ⟨x, hx, rfl⟩
  have h9 := h𝒞₂ ((G₂.image fun y => affForm B₀ B y).image vecContent) fun I hI => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hI
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
    exact ⟨y, hy, rfl⟩
  refine hmain.trans ?_
  rw [← h5] at h8 h9 ⊢
  -- the factor of the units
  have hp := poly_le_exp h1
  have h10 : (4 * (finrank ℚ k * (4 * Real.exp u)) + 2) ^ finrank ℚ k ≤ Real.exp (2 * u ^ 2) := by
    have h11 : 4 * (finrank ℚ k * (4 * Real.exp u)) + 2 ≤ Real.exp (2 * u) := by
      have h12 : (finrank ℚ k : ℝ) * Real.exp u ≤ u * Real.exp u := by gcongr
      have h13 : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp hu0.le
      have h14 : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; congr 1; ring
      rw [h14]
      calc 4 * (finrank ℚ k * (4 * Real.exp u)) + 2 ≤ (16 * u + 2) * Real.exp u := by nlinarith
        _ ≤ Real.exp u * Real.exp u := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            nlinarith
    calc _ ≤ Real.exp (2 * u) ^ finrank ℚ k := pow_le_pow_left₀ (by positivity) h11 _
      _ = Real.exp (finrank ℚ k * (2 * u)) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (2 * u ^ 2) := by
          refine Real.exp_le_exp.2 ?_
          nlinarith
  have h11 : Real.exp (9 * (finrank ℚ k : ℝ) ^ 2) ≤ Real.exp (9 * u ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    gcongr
  calc _ ≤ Real.exp (2 * u ^ 2) * Real.exp (9 * u ^ 2) *
        (Real.exp (4 * u ^ 8) * Real.exp (4 * u ^ 8)) := by gcongr
    _ = Real.exp (11 * u ^ 2 + 8 * u ^ 8) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (9 * u ^ 8) := by
        refine Real.exp_le_exp.2 ?_
        have h12 : 11 * u ^ 2 ≤ u ^ 8 := by
          have h13 : (11 : ℝ) ≤ u ^ 6 := by
            calc (11 : ℝ) ≤ 100 ^ 6 := by norm_num
              _ ≤ u ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
          calc 11 * u ^ 2 ≤ u ^ 6 * u ^ 2 := by gcongr
            _ = u ^ 8 := by ring
        linarith

end Statements

end ArithmeticRigidity.AssertionB
