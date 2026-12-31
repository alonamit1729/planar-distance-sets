/-
Sections 21.2 and 21.3 of Price's manuscript (Hexagon 2612.03581v1): the model of Section 19 for
one ordered pair of offsets, the bad displacements, and the forms of Section 21.3.

"Call `j` long when `2M_j ≥ e^{L^τ}`, and define the residual offset
`s_x = s + ∑_{j short} x_j β_j`. Call a segment bad if some `β_j` with `j` long, or the residual
offset `s_x`, has no log size bound `exp(L^γ)`. We will show the number of bad segments is
`o(n²)`.
   For any ordered offset pair `s, t ∈ A − A` used to compare (21.4) to `w = t + ∑ y_j β_j`,
apply Section 19 to the list
                          `β₁, …, β_r, s, t` and their conjugates
of length `m = 2r + 4`, allowing repetitions. Write `v̂, v̂*, ŵ, ŵ*` for the projections into `E`
of the four expressions for the differences and their conjugates. The two copies of 1 project to
`e` by a short relation. Fixing the short parameters on either side, each projected vector is an
affine form in its own long variables. On a bad segment its form and its conjugate form both have
coefficient rank at least two, including the constant. Indeed the coefficient of `x₁` or `y₁` is
`e`. If the rank is one, all long coefficients and the constant are multiples of `e`, with
multipliers of log size `(m′)^{O(1)} (h + L)` by the projection bounds and the short-parameter
bounds. By evaluation and (19.5), the corresponding long coefficients and residual offset would
all have log size at most `exp(L^γ)`, even if tested on their conjugates." (Section 21.2)

"For each fixed choice of short parameters giving bad segments, the tuples where such a form
belongs to any specified line through the origin in `E` cost a fraction at most `e^{−L^τ}` of its
long box. Indeed a linear functional vanishing on the line gives a nonzero affine polynomial on
the box for a suitable choice of functional, by the rank property. A nonzero constant has no
zero, and otherwise one variable has at most one possible value for given others." (Section 21.3)

Here `K ⊆ ℂ` is a number field stable under complex conjugation (`conjRing`), and the
coefficient field `k` is a subfield of `K` that contains the integers of `K` with small
conjugates; it has a rational basis of integers with small conjugates (`exists_small_basis`,
Section 19.2). The model `E`, `F`, `M(x, y) = π(x ⊗ y)` is the one of `ShortModel.lean`, and the
bound `exp(L^γ)` is a parameter `h_g`.

* `CmpIdx`, `cmpList`, `dispInt`, `disp`: the list `β₁, …, β_r, s, t` with its conjugates, of
  length `m = 2r + 4`, and the displacements `o + ∑ x_j β_j`, `o = s` or `t`, with their integer
  coefficient vectors.
* `shortPart`, `BadDisp`: the short part of a parameter vector, and the bad displacements.
* `proj_single_conj_one`, `logSize_of_proj_mem_span`, `not_mem_span_of_bad`: the two copies of 1
  project to `e`; rank one gives small log sizes; so a bad displacement and its conjugate give
  forms of rank at least two, including the constant.
* `card_mul_le_of_mem_line`, `card_fiber_excl_le`: the line exclusions, and their sum over the
  short-parameter fibers.
* `proj_tens_icast_eq`, `eq_zero_of_proj_tens`: the product relation `M(ŵ, ŵ*) = M(v̂, v̂*)` holds
  in `F`; Lemma 19.1 in the form used here.
* `formConst`, `formCoeff`, `two_le_finrank_form`: the forms of (21.5), cleared into integral
  forms, keep rank at least two.
* `PairLevel`: the numerical conditions at one level `h` of Section 19.3.
-/
import ArithmeticRigidity.AssertionB.AffineScalars
import ArithmeticRigidity.AssertionB.MovingFactors
import ArithmeticRigidity.AssertionB.ZeroDivisors
import ArithmeticRigidity.AssertionB.Lifting

open Finset Module NumberField

namespace ArithmeticRigidity.AssertionB

section Lines

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V] {ι : Type*}
  [Fintype ι] [DecidableEq ι]

open scoped Classical in
/-- **The line exclusions of Section 21.3.** Let `F(x) = a₀ + ∑_j x_j b_j` on a box, and `ℓ` a
subspace. Among the points where `F(x) ∈ ℓ` but the constant at fixed short variables (those
outside `Lg`) and the long coefficients `b_j`, `j ∈ Lg`, do not all lie in `ℓ`, every line in a
suitable long direction `j₀` has at most one point: so they are at most the proportion
`1/(2 M_{j₀} + 1)` of the box. -/
theorem card_mul_le_of_mem_line (M : ι → ℕ) (Lg : Finset ι) (a₀ : V) (b : ι → V)
    (ℓ : Submodule k V) {T : ℝ} (hT : ∀ j ∈ Lg, T ≤ 2 * M j + 1) :
    (#((intBox M).filter fun x => a₀ + ∑ j, (x j : k) • b j ∈ ℓ ∧
      ¬ (a₀ + ∑ j ∈ univ.filter (· ∉ Lg), (x j : k) • b j ∈ ℓ ∧ ∀ j ∈ Lg, b j ∈ ℓ)) : ℝ) * T ≤
      #(intBox M) := by
  classical
  set X := (intBox M).filter fun x => a₀ + ∑ j, (x j : k) • b j ∈ ℓ ∧
      ¬ (a₀ + ∑ j ∈ univ.filter (· ∉ Lg), (x j : k) • b j ∈ ℓ ∧ ∀ j ∈ Lg, b j ∈ ℓ) with hX
  by_cases hall : ∀ j ∈ Lg, b j ∈ ℓ
  · have hX0 : X = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      rw [hX, mem_filter] at hx
      obtain ⟨-, hF, hrank⟩ := hx
      refine hrank ⟨?_, hall⟩
      have hsplit : a₀ + ∑ j, (x j : k) • b j = (a₀ + ∑ j ∈ univ.filter (· ∉ Lg),
          (x j : k) • b j) + ∑ j ∈ univ.filter (· ∈ Lg), (x j : k) • b j := by
        rw [add_assoc, add_comm (∑ j ∈ univ.filter (· ∉ Lg), (x j : k) • b j),
          sum_filter_add_sum_filter_not]
      have hLg : ∑ j ∈ univ.filter (· ∈ Lg), (x j : k) • b j ∈ ℓ :=
        Submodule.sum_mem _ fun j hj => ℓ.smul_mem _ (hall j (mem_filter.1 hj).2)
      have := ℓ.sub_mem hF hLg
      rwa [hsplit, add_sub_cancel_right] at this
    rw [hX0, card_empty, Nat.cast_zero, zero_mul]
    exact Nat.cast_nonneg _
  · push Not at hall
    obtain ⟨j₀, hj₀, hb⟩ := hall
    have hXbox : X ⊆ intBox M := filter_subset _ _
    have key := card_mul_width_le M j₀ hXbox (N := 1) fun x hx => by
      rw [card_le_one]
      intro y hy y' hy'
      rw [mem_filter] at hy hy'
      have hyy : ∀ i ≠ j₀, y i = y' i := fun i hi => (hy.2 i hi).trans (hy'.2 i hi).symm
      have hFy := (mem_filter.1 hy.1).2.1
      have hFy' := (mem_filter.1 hy'.1).2.1
      have hdiff : (a₀ + ∑ j, (y j : k) • b j) - (a₀ + ∑ j, (y' j : k) • b j) =
          ((y j₀ : k) - y' j₀) • b j₀ := by
        rw [add_sub_add_left_eq_sub, ← sum_sub_distrib, sum_eq_single j₀]
        · rw [sub_smul]
        · intro j _ hj
          rw [hyy j hj, sub_self]
        · intro h; exact absurd (mem_univ j₀) h
      have hmem := ℓ.sub_mem hFy hFy'
      rw [hdiff] at hmem
      funext i
      by_cases hi : i = j₀
      · subst hi
        by_contra hne
        have hne' : (y i : k) - y' i ≠ 0 := by
          rw [sub_ne_zero]
          exact_mod_cast hne
        exact hb ((Submodule.smul_mem_iff ℓ hne').1 hmem)
      · exact hyy i hi
    have key' : (#X : ℝ) * (2 * M j₀ + 1) ≤ #(intBox M) := by
      have := key
      rw [one_mul] at this
      exact_mod_cast this
    calc (#X : ℝ) * T ≤ #X * (2 * M j₀ + 1) :=
          mul_le_mul_of_nonneg_left (hT j₀ hj₀) (Nat.cast_nonneg _)
      _ ≤ _ := key'

end Lines

section Rank

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Two independent vectors in a set give rank at least two. -/
theorem two_le_finrank_span [FiniteDimensional k V] {S : Set V} {u v : V} (hu : u ∈ S)
    (hv : v ∈ S) (huv : LinearIndependent k ![u, v]) :
    2 ≤ finrank k (Submodule.span k S) := by
  have h1 : finrank k (Submodule.span k (Set.range ![u, v])) = 2 := by
    rw [finrank_span_eq_card huv]; simp
  have h2 : Submodule.span k (Set.range ![u, v]) ≤ Submodule.span k S := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simpa using hu
    · simpa using hv
  calc 2 = _ := h1.symm
    _ ≤ _ := Submodule.finrank_mono h2

/-- A vector outside the line of a nonzero vector `e` is independent of it. -/
theorem linearIndependent_pair_of_not_mem {e u : V} (he : e ≠ 0)
    (hu : u ∉ Submodule.span k {e}) : LinearIndependent k ![e, u] := by
  rw [LinearIndependent.pair_iff' he]
  intro a ha
  exact hu (Submodule.mem_span_singleton.2 ⟨a, ha⟩)

end Rank

section LogSizes

/-- **Log size of a quotient** (Section 19: "For the inverse of a nonzero element in degree `d`
one can use the integral norm after clearing"): if `D a` and `D b ≠ 0` are integral with
conjugates at most `B`, and `D ≤ B`, then `a / b` has log size at most `d log B`. -/
theorem logSize_div {E : Type*} [Field E] [NumberField E] {a b : E} {D : ℕ} {B : ℝ}
    (hD : 1 ≤ D) (hDB : (D : ℝ) ≤ B) (ha : IsIntegral ℤ ((D : E) * a))
    (hb : IsIntegral ℤ ((D : E) * b)) (hb0 : b ≠ 0)
    (haB : ∀ σ : E →+* ℂ, ‖σ ((D : E) * a)‖ ≤ B) (hbB : ∀ σ : E →+* ℂ, ‖σ ((D : E) * b)‖ ≤ B) :
    LogSize (a / b) (finrank ℚ E * Real.log B) := by
  have hB1 : 1 ≤ B := le_trans (by exact_mod_cast hD) hDB
  have hB0 : 0 < B := by linarith
  have hD0 : (D : E) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  obtain ⟨n₀, δ', hn₀1, hn₀B, hδ'int, hn₀eq, hδ'B⟩ :=
    exists_cofactor hb (mul_ne_zero hD0 hb0) hbB
  have hd1 : 1 ≤ finrank ℚ E := Module.finrank_pos
  have hexp : Real.exp (finrank ℚ E * Real.log B) = B ^ finrank ℚ E := by
    rw [Real.exp_natCast_mul, Real.exp_log hB0]
  have hkey : (n₀ : E) * (a / b) = ((D : E) * a) * δ' := by
    rw [hn₀eq]
    field_simp
  refine ⟨n₀, hn₀1, by rw [hexp]; exact hn₀B, ?_, fun σ => ?_⟩
  · rw [hkey]; exact ha.mul hδ'int
  · rw [hkey, map_mul, norm_mul, hexp]
    have hpow : B ^ finrank ℚ E = B * B ^ (finrank ℚ E - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd1]
    rw [hpow]
    exact mul_le_mul (haB σ) (hδ'B σ) (norm_nonneg _) hB0.le

/-- Log sizes pass from a subfield to the field: embeddings of the field restrict. -/
theorem LogSize.of_subfield {k K : Type*} [Field k] [Field K] [Algebra k K] {x : k} {h : ℝ}
    (hx : LogSize x h) : LogSize (algebraMap k K x) h := by
  obtain ⟨D, hD1, hDh, hint, hσ⟩ := hx
  refine ⟨D, hD1, hDh, ?_, fun ρ => ?_⟩
  · have := hint.map (algebraMap k K).toIntAlgHom
    simpa [map_mul, map_natCast] using this
  · have := hσ (ρ.comp (algebraMap k K))
    simpa [map_mul, map_natCast] using this

/-- Log sizes are invariant under an involution of the field (complex conjugation). -/
theorem LogSize.of_involution {K : Type*} [Field K] (f : K →+* K) (hf : ∀ z, f (f z) = z)
    {z : K} {h : ℝ} (hz : LogSize (f z) h) : LogSize z h := by
  obtain ⟨D, hD1, hDh, hint, hσ⟩ := hz
  refine ⟨D, hD1, hDh, ?_, fun σ => ?_⟩
  · have := hint.map f.toIntAlgHom
    simpa [map_mul, map_natCast, hf] using this
  · have := hσ (σ.comp f)
    simpa [map_mul, map_natCast, hf] using this

end LogSizes

section SmallBasis

/-- The degree of a subfield is at most the degree of the field. -/
theorem finrank_subfield_le {K : Type*} [Field K] [NumberField K] (k : IntermediateField ℚ K) :
    finrank ℚ k ≤ finrank ℚ K := by
  have h1 := Module.finrank_mul_finrank ℚ k K
  have h2 : 0 < finrank k K := Module.finrank_pos
  calc finrank ℚ k = finrank ℚ k * 1 := (mul_one _).symm
    _ ≤ finrank ℚ k * finrank k K := Nat.mul_le_mul_left _ h2
    _ = finrank ℚ K := h1

/-- **Section 19.2: a rational basis of the coefficient field of integral elements.** The field
`k` generated over `ℚ` by the elements of log size at most `H` of a number field `K` has a
rational basis of algebraic integers whose conjugates are at most `e^{2 [K : ℚ] H}`: products of
at most `[k : ℚ] − 1` generators (`exists_monomial_basis`), each multiplied by an integer that
clears it (`exists_integral_multiple_of_mem_monomials`). -/
theorem exists_small_basis (K : Type) [Field K] [NumberField K] {H : ℝ} (hH : 0 ≤ H) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (ω : Basis J ℚ (smallField K H)),
      (∀ j, IsIntegral ℤ (ω j)) ∧
      ∀ j (σ : smallField K H →+* ℂ), ‖σ (ω j)‖ ≤ Real.exp (2 * finrank ℚ K * H) := by
  classical
  set k := smallField K H with hk
  set S : Set k := {z | LogSize (z : K) H} with hS
  have hcl : ∀ z ∈ S, ClearedBy z (Real.exp (Real.sqrt H ^ 2)) := by
    intro z hz
    rw [Real.sq_sqrt hH]
    obtain ⟨D, hD1, hDH, hint, hσ⟩ := hz
    refine ⟨⟨D, hD1, hDH, ?_⟩, fun σ => ?_⟩
    · have : IsIntegral ℤ (algebraMap k K ((D : k) * z)) := by simpa using hint
      exact isIntegral_algebraMap_iff.1 this
    · obtain ⟨ρ, hρ⟩ := exists_extend_embedding k σ
      rw [← hρ z]
      have h1 := hσ ρ
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h1
      have hD : (1 : ℝ) ≤ D := by exact_mod_cast hD1
      calc ‖ρ z‖ ≤ D * ‖ρ z‖ := le_mul_of_one_le_left (norm_nonneg _) hD
        _ ≤ _ := h1
  have hT : (k.val '' S) = {z : K | LogSize z H} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨⟨z, mem_smallField hz⟩, hz, rfl⟩
  have htop : Algebra.adjoin ℚ S = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : (z : K) ∈ Algebra.adjoin ℚ {z : K | LogSize z H} := by
      have h1 : (z : K) ∈ (smallField K H).toSubalgebra := z.2
      rwa [smallField, IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)] at h1
    rw [← hT, ← AlgHom.map_adjoin] at hz
    obtain ⟨w, hw, hwz⟩ := Subalgebra.mem_map.1 hz
    have : w = z := Subtype.ext hwz
    rwa [← this]
  have : FiniteDimensional ℚ (Algebra.adjoin ℚ S) := by
    rw [htop]; infer_instance
  obtain ⟨vs, -, hmon, hli, hspan, -⟩ := exists_monomial_basis (F := ℚ) S
  set D := finrank ℚ (Algebra.adjoin ℚ S) - 1 with hD
  have hDK : (D : ℝ) ≤ finrank ℚ K := by
    have h1 : finrank ℚ (Algebra.adjoin ℚ S) ≤ finrank ℚ k := by
      rw [← Subalgebra.finrank_toSubmodule]
      exact Submodule.finrank_le _
    have h2 := finrank_subfield_le k
    exact_mod_cast (show D ≤ finrank ℚ K by omega)
  have hli' : LinearIndependent ℚ (fun j : vs => (j : k)) := hli
  have hsp' : ⊤ ≤ Submodule.span ℚ (Set.range fun j : vs => (j : k)) := by
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem, hspan, htop, Algebra.top_toSubmodule]
  set b := Basis.mk hli' hsp' with hb
  have hmult : ∀ j : vs, ∃ m : ℕ, 1 ≤ m ∧ IsIntegral ℤ ((m : k) * (j : k)) ∧
      ∀ σ : k →+* ℂ, ‖σ ((m : k) * (j : k))‖ ≤ Real.exp (2 * finrank ℚ K * H) := by
    intro j
    obtain ⟨m, hm1, -, hmint, hmσ⟩ :=
      exists_integral_multiple_of_mem_monomials hcl (hmon j j.2)
    refine ⟨m, hm1, hmint, fun σ => (hmσ σ).trans (Real.exp_le_exp.2 ?_)⟩
    rw [Real.sq_sqrt hH]
    have : (2 : ℝ) * D * H ≤ 2 * finrank ℚ K * H := by
      have := mul_le_mul_of_nonneg_right hDK hH
      nlinarith
    exact this
  choose m hm1 hmint hmσ using hmult
  refine ⟨vs, inferInstance, inferInstance,
    b.unitsSMul fun j => Units.mk0 (m j : ℚ) (by have := hm1 j; positivity), fun j => ?_,
    fun j σ => ?_⟩
  · rw [Basis.unitsSMul_apply, hb, Basis.mk_apply, Units.smul_def, Units.val_mk0,
      Algebra.smul_def, map_natCast]
    exact hmint j
  · rw [Basis.unitsSMul_apply, hb, Basis.mk_apply, Units.smul_def, Units.val_mk0,
      Algebra.smul_def, map_natCast]
    exact hmσ j σ

end SmallBasis

section CmpList

variable {r : ℕ}

/-- The indices of the list `β₁, …, β_r, s, t` of Section 21.2 and of its conjugates: `(b, inl j)`
stands for `β_j`, `(b, inr false)` for `s`, `(b, inr true)` for `t`, conjugated when `b = true`;
so `m = 2r + 4`. -/
abbrev CmpIdx (r : ℕ) := Bool × (Fin r ⊕ Bool)

/-- The offset `s` (for `false`) or `t` (for `true`). -/
def offs {K : Type*} (s t : K) : Bool → K
  | false => s
  | true => t

/-- The list `β₁, …, β_r, s, t`. -/
def baseList {K : Type*} (β : Fin r → K) (s t : K) : Fin r ⊕ Bool → K
  | Sum.inl j => β j
  | Sum.inr o => offs s t o

/-- The list `β₁, …, β_r, s, t` and their conjugates. -/
def cmpList {K : Type*} [Field K] (cj : K →+* K) (β : Fin r → K) (s t : K) : CmpIdx r → K
  | (false, i) => baseList β s t i
  | (true, i) => cj (baseList β s t i)

/-- The integer coefficient vector of the displacement `o + ∑_j x_j β_j` in copy `b` of the list,
`o = s` for `b₀ = false` and `o = t` for `b₀ = true`. -/
def dispInt (b b₀ : Bool) (x : Fin r → ℤ) : CmpIdx r → ℤ
  | (b', Sum.inl j) => if b' = b then x j else 0
  | (b', Sum.inr o) => if b' = b ∧ o = b₀ then 1 else 0

/-- The displacement `o + ∑_j x_j β_j`. -/
def disp {K : Type*} [Field K] (β : Fin r → K) (s t : K) (b₀ : Bool) (x : Fin r → ℤ) : K :=
  offs s t b₀ + ∑ j, (x j : K) * β j

/-- A vector of integers, as a vector over `k`. -/
def icast {k : Type*} [Field k] {ι : Type*} (Y : ι → ℤ) : ι → k := fun i => (Y i : k)

theorem sum_dispInt {K : Type*} [Field K] (f : CmpIdx r → K) (b b₀ : Bool) (x : Fin r → ℤ) :
    ∑ i, (dispInt b b₀ x i : K) * f i = f (b, Sum.inr b₀) + ∑ j, (x j : K) * f (b, Sum.inl j) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, dispInt]
  cases b <;> cases b₀ <;> simp [add_comm]

theorem linEval_icast {k K : Type*} [Field k] [Field K] [Algebra k K] {ι : Type*} [Fintype ι]
    (α : ι → K) (Y : ι → ℤ) : linEval (k := k) α (icast Y) = ∑ i, (Y i : K) * α i := by
  simp [linEval_apply, icast, Algebra.smul_def]

theorem linEval_dispInt_false {k K : Type*} [Field k] [Field K] [Algebra k K] (cj : K →+* K)
    (β : Fin r → K) (s t : K) (b₀ : Bool) (x : Fin r → ℤ) :
    linEval (k := k) (cmpList cj β s t) (icast (dispInt false b₀ x)) = disp β s t b₀ x := by
  rw [linEval_icast, sum_dispInt]
  simp [cmpList, baseList, disp]

theorem linEval_dispInt_true {k K : Type*} [Field k] [Field K] [Algebra k K] (cj : K →+* K)
    (β : Fin r → K) (s t : K) (b₀ : Bool) (x : Fin r → ℤ) :
    linEval (k := k) (cmpList cj β s t) (icast (dispInt true b₀ x)) = cj (disp β s t b₀ x) := by
  rw [linEval_icast, sum_dispInt]
  simp [cmpList, baseList, disp, map_add, map_sum, map_mul]

/-- The coefficient vector is the standard vector of the offset plus `∑ x_j` times those of the
`β_j`. -/
theorem icast_dispInt {k : Type*} [Field k] (b b₀ : Bool) (x : Fin r → ℤ) :
    (icast (dispInt b b₀ x) : CmpIdx r → k) =
      Pi.single (b, Sum.inr b₀) 1 + ∑ j, (x j : k) • Pi.single (b, Sum.inl j) 1 := by
  funext ⟨b', i⟩
  simp only [icast, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Prod.mk.injEq]
  cases i with
  | inl j =>
    simp only [dispInt, reduceCtorEq, and_false, ite_false, zero_add, Sum.inl.injEq]
    split_ifs with h
    · subst h; simp
    · simp [h]
  | inr o =>
    simp only [dispInt, reduceCtorEq, and_false, ite_false, Finset.sum_const_zero, add_zero,
      Sum.inr.injEq]
    split_ifs <;> simp_all

end CmpList

section ModelFacts

theorem isIntegral_intCast_of_field {k : Type*} [Field k] (n : ℤ) : IsIntegral ℤ (n : k) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := k) (x := n))

variable {k : Type*} [Field k] {s : Type*} [Fintype s] [DecidableEq s]

/-- The coordinates of an integer vector are the integer combinations of those of the standard
vectors. -/
theorem QuotCoords.map_icast_apply {V : Submodule k (s → k)} {B : ℝ} (c : QuotCoords V B)
    (Y : s → ℤ) (p : s) : c.π (icast Y) p = ∑ i, (Y i : k) * c.π (Pi.single i 1) p := by
  conv_lhs => rw [eq_sum_single (icast Y)]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rfl

/-- The cleared coordinates of an integer vector are integral, with conjugates at most
`B ∑ |Y_i|`. -/
theorem QuotCoords.cleared_icast {V : Submodule k (s → k)} {B : ℝ} (c : QuotCoords V B)
    (Y : s → ℤ) (p : s) : IsIntegral ℤ ((c.D : k) * c.π (icast Y) p) ∧
      ∀ σ : k →+* ℂ, ‖σ ((c.D : k) * c.π (icast Y) p)‖ ≤ B * ∑ i, |(Y i : ℝ)| := by
  have hexp : (c.D : k) * c.π (icast Y) p =
      ∑ i, (Y i : k) * ((c.D : k) * c.π (Pi.single i 1) p) := by
    rw [c.map_icast_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  refine ⟨?_, fun σ => ?_⟩
  · rw [hexp]
    refine IsIntegral.sum _ fun i _ => ?_
    exact (isIntegral_intCast_of_field (Y i)).mul (c.int i p)
  · rw [hexp, map_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_mul, norm_mul, map_intCast, Complex.norm_intCast, mul_comm B]
    exact mul_le_mul_of_nonneg_left (c.bound i p σ) (abs_nonneg _)

end ModelFacts

section ModelLemmas

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {r : ℕ}

/-- **The two copies of 1 project to `e` by a short relation** (Section 21.2). -/
theorem proj_single_conj_one (cj : K →+* K) {β : Fin r → K} {s t : K} {j₁ : Fin r}
    (hβ : β j₁ = 1) {h B₁ : ℝ} (hh : 0 ≤ h)
    (c₁ : QuotCoords (relLin k (cmpList cj β s t) h) B₁) :
    c₁.π (Pi.single (true, Sum.inl j₁) 1) = c₁.π (Pi.single (false, Sum.inl j₁) 1) := by
  rw [← sub_eq_zero, ← map_sub]
  have h1 : (1 : ℝ) ≤ Real.exp h := Real.one_le_exp hh
  refine proj_eq_zero_of_linEval c₁ rfl ?_ one_ne_zero (fun i => ?_) (fun i σ => ?_)
  · rw [map_sub, linEval_single, linEval_single]
    simp [cmpList, baseList, hβ]
  · rw [one_mul, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp only [sub_zero, zero_sub, sub_self] <;>
      first | exact isIntegral_one | exact isIntegral_one.neg | exact isIntegral_zero
  · rw [one_mul, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp only [sub_zero, zero_sub, sub_self, map_neg, map_one, map_zero, norm_neg,
      norm_one, norm_zero] <;> linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → K} {h B₁ B₂ : ℝ}

/-- **The product relation of Section 21.3** (`M(ŵ, ŵ*) = M(v̂, v̂*)` for equal lengths): an
identity `y y' = z z'` between evaluations of integer vectors whose tensors differ by integers of
size at most `e^h` holds for the projections. -/
theorem proj_tens_icast_eq (c₁ : QuotCoords (relLin k α h) B₁)
    (c₂ : QuotCoords (relProd k α h) B₂) {Y Y' Z Z' : ι → ℤ}
    (hev : linEval α (icast Y : ι → k) * linEval α (icast Y' : ι → k) =
      linEval α (icast Z : ι → k) * linEval α (icast Z' : ι → k))
    (hb : ∀ i i', (|Y i * Y' i' - Z i * Z' i'| : ℝ) ≤ Real.exp h) :
    c₂.π (tens (c₁.π (icast Y)) (c₁.π (icast Y'))) =
      c₂.π (tens (c₁.π (icast Z)) (c₁.π (icast Z'))) := by
  rw [← proj_tens c₁ c₂, ← proj_tens c₁ c₂, ← sub_eq_zero, ← map_sub]
  refine proj_eq_zero_of_prodEval c₂ rfl ?_ one_ne_zero (fun p => ?_) (fun p σ => ?_)
  · rw [map_sub, prodEval_tens, prodEval_tens, hev, sub_self]
  · have : (1 : k) * (tens (icast Y : ι → k) (icast Y') - tens (icast Z : ι → k) (icast Z') :
        ι × ι → k) p =
        ((Y p.1 * Y' p.2 - Z p.1 * Z' p.2 : ℤ) : k) := by
      simp [tens, icast]
    rw [this]
    exact isIntegral_intCast_of_field _
  · have : (1 : k) * (tens (icast Y : ι → k) (icast Y') - tens (icast Z : ι → k) (icast Z') :
        ι × ι → k) p =
        ((Y p.1 * Y' p.2 - Z p.1 * Z' p.2 : ℤ) : k) := by
      simp [tens, icast]
    rw [this, map_intCast, Complex.norm_intCast]
    exact_mod_cast hb p.1 p.2

/-- **Rank one gives small log sizes** (Section 21.2): if the projection of an integer vector `Y`
is a multiple `l e` of the class `e` of a coordinate vector of `1`, then `Y` evaluates to `l`,
and `l` has log size at most `[k : ℚ] log Z` for `Z ≥ B₁ (1 + ∑ |Y_i|)`, by the projection
bounds and the norm. -/
theorem logSize_of_proj_mem_span [NumberField k] (c₁ : QuotCoords (relLin k α h) B₁) {i₁ : ι}
    (hα : α i₁ = 1) {Y : ι → ℤ} {Z : ℝ} (hZ : B₁ * (1 + ∑ i, |(Y i : ℝ)|) ≤ Z)
    (hmem : c₁.π (icast Y) ∈ Submodule.span k {c₁.π (Pi.single i₁ 1)}) :
    ∃ l : k, linEval α (icast Y : ι → k) = algebraMap k K l ∧
      LogSize l (finrank ℚ k * Real.log Z) := by
  obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.1 hmem
  set e := c₁.π (Pi.single i₁ 1) with he
  have hev : linEval α e = 1 := by rw [he, linEval_proj, linEval_single, hα]
  have hlev : linEval α (icast Y : ι → k) = algebraMap k K l := by
    rw [← linEval_proj c₁, ← hl, map_smul, hev, Algebra.smul_def, mul_one]
  refine ⟨l, hlev, ?_⟩
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hev
    exact zero_ne_one hev
  obtain ⟨p, hp⟩ : ∃ p, e p ≠ 0 := by
    by_contra hall
    push Not at hall
    exact he0 (funext hall)
  have hlq : l = c₁.π (icast Y) p / e p := by
    rw [← hl, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hp, mul_one]
  have hB1 : (1 : ℝ) ≤ B₁ := le_trans (by exact_mod_cast c₁.one_le) c₁.D_le
  have hsum : 0 ≤ ∑ i, |(Y i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hB1Z : B₁ ≤ Z := by nlinarith
  obtain ⟨hint, hbd⟩ := c₁.cleared_icast Y p
  rw [hlq]
  refine logSize_div c₁.one_le (c₁.D_le.trans hB1Z) hint (c₁.int i₁ p) hp
    (fun σ => (hbd σ).trans ?_) (fun σ => (c₁.bound i₁ p σ).trans hB1Z)
  nlinarith

/-- **Lemma 19.1 in the form used in Section 21.3**: `M(x, y) = 0` for `x, y ∈ E` forces
`x = 0` or `y = 0`. -/
theorem eq_zero_of_proj_tens [NumberField k] (c₁ : QuotCoords (relLin k α h) B₁)
    (c₂ : QuotCoords (relProd k α h) B₂)
    (hzd : ∀ (σ : k →+* ℂ) (c c' : ι → ℂ), (∀ i ∉ c₁.S, c i = 0) → (∀ i ∉ c₁.S, c' i = 0) →
      (∀ u, ∑ i, ∑ j, c i * c' j * σ (c₂.π (Pi.single (i, j) 1) u) = 0) → c = 0 ∨ c' = 0)
    {x y : ι → k} (hx : ∀ i ∉ c₁.S, x i = 0) (hy : ∀ i ∉ c₁.S, y i = 0)
    (h0 : c₂.π (tens x y) = 0) : x = 0 ∨ y = 0 := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (k →+* ℂ))
  have key := hzd σ (fun i => σ (x i)) (fun j => σ (y j)) (fun i hi => by simp [hx i hi])
    (fun i hi => by simp [hy i hi]) (fun u => ?_)
  · rcases key with hc | hc
    · left
      funext i
      have := congrFun hc i
      simpa using this
    · right
      funext i
      have := congrFun hc i
      simpa using this
  · have h1 := congrFun h0 u
    rw [proj_tens_eq_bilk c₂ x y] at h1
    have h2 := congrArg σ h1
    rw [Pi.zero_apply, map_zero] at h2
    rw [← h2]
    simp only [bilk, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `M(x, y)` with `y` a standard vector. -/
theorem proj_tens_single_apply (c₂ : QuotCoords (relProd k α h) B₂) (x : ι → k) (i' : ι)
    (a : ι × ι) : c₂.π (tens x (Pi.single i' 1)) a = ∑ i, x i * c₂.π (Pi.single (i, i') 1) a := by
  rw [proj_tens_eq_bilk c₂]
  simp only [bilk, Pi.single_apply, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq']
  simp [mul_comm]

/-- `M(x, ·)` on integer vectors: `M(x, Y) = ∑_i Y_i M(x, e_i)`. -/
theorem proj_tens_icast (c₂ : QuotCoords (relProd k α h) B₂) (x : ι → k) (Y : ι → ℤ) :
    c₂.π (tens x (icast Y)) = ∑ i', (Y i' : k) • c₂.π (tens x (Pi.single i' 1)) := by
  conv_lhs => rw [eq_sum_single (icast Y)]
  have : tens x (∑ l, (icast Y : ι → k) l • (Pi.single l 1 : ι → k)) =
      ∑ l, (Y l : k) • tens x (Pi.single l 1) := by
    funext p
    simp [tens, Finset.sum_apply, Finset.mul_sum, icast]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul]

end ModelLemmas

section BadForms

variable {r : ℕ}

/-- The short part of a parameter vector: the long coordinates (those in `Lg`) set to zero. -/
def shortPart (Lg : Finset (Fin r)) (x : Fin r → ℤ) : Fin r → ℤ :=
  fun j => if j ∈ Lg then 0 else x j

theorem icast_single {k : Type*} [Field k] {ι : Type*} [DecidableEq ι] (i : ι) :
    (icast (Pi.single i 1 : ι → ℤ) : ι → k) = Pi.single i 1 := by
  funext l
  simp only [icast, Pi.single_apply]
  split_ifs <;> simp

theorem sum_abs_dispInt (b b₀ : Bool) (x : Fin r → ℤ) :
    ∑ i, |(dispInt b b₀ x i : ℝ)| = 1 + ∑ j, |(x j : ℝ)| := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, dispInt]
  cases b <;> cases b₀ <;> simp [add_comm]

theorem sum_abs_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    ∑ l, |((Pi.single i 1 : ι → ℤ) l : ℝ)| = 1 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl; simp [hl]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem disp_shortPart {K : Type*} [Field K] (β : Fin r → K) (s t : K) (b₀ : Bool)
    (Lg : Finset (Fin r)) (x : Fin r → ℤ) :
    disp β s t b₀ (shortPart Lg x) = offs s t b₀ + ∑ j ∈ univ.filter (· ∉ Lg), (x j : K) * β j := by
  rw [disp, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [shortPart]
  split_ifs <;> simp

/-- A displacement is **bad** (Section 21.2) if some long `β_j` or the residual offset
`s_x = o + ∑_{j short} x_j β_j` has no log size bound `h_g`. -/
def BadDisp {K : Type*} [Field K] (β : Fin r → K) (Lg : Finset (Fin r)) (hg : ℝ) (o : K)
    (x : Fin r → ℤ) : Prop :=
  ¬ ((∀ j ∈ Lg, LogSize (β j) hg) ∧
    LogSize (o + ∑ j ∈ univ.filter (· ∉ Lg), (x j : K) * β j) hg)

variable {k K : Type*} [Field k] [NumberField k] [Field K] [Algebra k K]

/-- **On a bad segment its form and its conjugate form both have coefficient rank at least two,
including the constant** (Section 21.2): at a bad displacement, the projections of the short part
of the displacement and of the long `β_j` are not all multiples of the class `e` of `1`, in either
copy of the list. Otherwise all of them evaluate to elements of `k` of log size at most
`[k : ℚ] log Z`, which is at most `h_g`. -/
theorem not_mem_span_of_bad (cj : K →+* K) (hcj : ∀ z, cj (cj z) = z) {β : Fin r → K}
    {s t : K} {j₁ : Fin r} (hβ : β j₁ = 1) {h B₁ : ℝ}
    (c₁ : QuotCoords (relLin k (cmpList cj β s t) h) B₁) {Lg : Finset (Fin r)} {hg Z : ℝ}
    (b b₀ : Bool) {x : Fin r → ℤ} (hZ : B₁ * (2 + ∑ j, |(x j : ℝ)|) ≤ Z)
    (hZg : finrank ℚ k * Real.log Z ≤ hg) (hbad : BadDisp β Lg hg (offs s t b₀) x) :
    ¬ (c₁.π (icast (dispInt b b₀ (shortPart Lg x))) ∈
        Submodule.span k {c₁.π (Pi.single (b, Sum.inl j₁) 1)} ∧
      ∀ j ∈ Lg, c₁.π (Pi.single (b, Sum.inl j) 1) ∈
        Submodule.span k {c₁.π (Pi.single (b, Sum.inl j₁) 1)}) := by
  rintro ⟨h0, hL⟩
  have hα : cmpList cj β s t (b, Sum.inl j₁) = 1 := by
    cases b <;> simp [cmpList, baseList, hβ]
  have hB1 : (1 : ℝ) ≤ B₁ := le_trans (by exact_mod_cast c₁.one_le) c₁.D_le
  have hxs : 0 ≤ ∑ j, |(x j : ℝ)| := Finset.sum_nonneg fun j _ => abs_nonneg _
  -- the transfer of log sizes from `k` to `K`, undoing the conjugation for `b = true`
  have htr : ∀ z : K, ∀ l : k, (if b then cj z else z) = algebraMap k K l →
      LogSize l (finrank ℚ k * Real.log Z) → LogSize z hg := by
    intro z l hzl hl
    have h1 : LogSize (algebraMap k K l) hg := (hl.mono hZg).of_subfield
    rw [← hzl] at h1
    cases b
    · simpa using h1
    · exact LogSize.of_involution cj hcj (by simpa using h1)
  refine hbad ⟨fun j hj => ?_, ?_⟩
  · have hmem : c₁.π (icast (Pi.single (b, Sum.inl j) 1 : CmpIdx r → ℤ)) ∈
        Submodule.span k {c₁.π (Pi.single (b, Sum.inl j₁) 1)} := by
      rw [icast_single]; exact hL j hj
    have hZ' : B₁ * (1 + ∑ l, |((Pi.single (b, Sum.inl j) 1 : CmpIdx r → ℤ) l : ℝ)|) ≤ Z := by
      rw [sum_abs_single]; nlinarith
    obtain ⟨l, hl, hls⟩ := logSize_of_proj_mem_span c₁ hα hZ' hmem
    refine htr (β j) l ?_ hls
    rw [← hl, icast_single, linEval_single]
    cases b <;> simp [cmpList, baseList]
  · have hZ' : B₁ * (1 + ∑ i, |(dispInt b b₀ (shortPart Lg x) i : ℝ)|) ≤ Z := by
      rw [sum_abs_dispInt]
      have : ∑ j, |((shortPart Lg x j : ℤ) : ℝ)| ≤ ∑ j, |(x j : ℝ)| :=
        Finset.sum_le_sum fun j _ => by
          simp only [shortPart]; split_ifs <;> simp
      nlinarith
    obtain ⟨l, hl, hls⟩ := logSize_of_proj_mem_span c₁ hα hZ' h0
    refine htr _ l ?_ hls
    rw [← hl]
    cases b
    · rw [linEval_dispInt_false, disp_shortPart]; rfl
    · rw [linEval_dispInt_true, disp_shortPart]; rfl

end BadForms

section Fibers

variable {r : ℕ}

/-- The long part of a parameter vector, indexed by the long coordinates. -/
def longPart (Lg : Finset (Fin r)) (x : Fin r → ℤ) : Lg → ℤ := fun j => x j

/-- The parameter vector with short part `z` and long part `y`. -/
def mergeParts (Lg : Finset (Fin r)) (z : Fin r → ℤ) (y : Lg → ℤ) : Fin r → ℤ :=
  fun j => if h : j ∈ Lg then y ⟨j, h⟩ else z j

theorem mergeParts_self (Lg : Finset (Fin r)) (x : Fin r → ℤ) :
    mergeParts Lg (shortPart Lg x) (longPart Lg x) = x := by
  funext j
  simp only [mergeParts, shortPart, longPart]
  split_ifs <;> rfl

theorem shortPart_mergeParts (Lg : Finset (Fin r)) (x : Fin r → ℤ) (y : Lg → ℤ) :
    shortPart Lg (mergeParts Lg (shortPart Lg x) y) = shortPart Lg x := by
  funext j
  simp only [mergeParts, shortPart]
  split_ifs <;> rfl

theorem longPart_mergeParts (Lg : Finset (Fin r)) (z : Fin r → ℤ) (y : Lg → ℤ) :
    longPart Lg (mergeParts Lg z y) = y := by
  funext j
  simp [longPart, mergeParts, j.2]

theorem longPart_mem_intBox {Lg : Finset (Fin r)} {M : Fin r → ℕ} {x : Fin r → ℤ}
    (hx : x ∈ intBox M) : longPart Lg x ∈ intBox (fun j : Lg => M j) := by
  rw [mem_intBox] at hx ⊢
  exact fun j => hx j

theorem mergeParts_mem_intBox {Lg : Finset (Fin r)} {M : Fin r → ℕ} {x : Fin r → ℤ}
    (hx : x ∈ intBox M) {y : Lg → ℤ} (hy : y ∈ intBox (fun j : Lg => M j)) :
    mergeParts Lg (shortPart Lg x) y ∈ intBox M := by
  rw [mem_intBox] at hx hy ⊢
  intro j
  simp only [mergeParts, shortPart]
  split_ifs with h
  · exact hy ⟨j, h⟩
  · exact hx j

/-- **Exclusions within the short-parameter fibers** (Section 21.3: "Apply its exclusions on both
sides, separately within each short-parameter fiber of its own side"): if in every fiber the
long parts outside `G` are at most the proportion `η` of the long box, the excluded points are at
most the proportion `η` of the whole box. -/
theorem card_fiber_excl_le (M : Fin r → ℕ) (Lg : Finset (Fin r))
    (G : (Fin r → ℤ) → Finset (Lg → ℤ)) {η : ℝ} (hη : 0 ≤ η)
    (hG : ∀ z, (#(intBox (fun j : Lg => M j) \ G z) : ℝ) ≤ η * #(intBox (fun j : Lg => M j))) :
    (#((intBox M).filter fun x => longPart Lg x ∉ G (shortPart Lg x)) : ℝ) ≤
      η * #(intBox M) := by
  classical
  set X := (intBox M).filter fun x => longPart Lg x ∉ G (shortPart Lg x) with hX
  set Zs := (intBox M).image (shortPart Lg) with hZs
  have hfib : ∀ z ∈ Zs, (#(X.filter fun x => shortPart Lg x = z) : ℝ) ≤
      η * #((intBox M).filter fun x => shortPart Lg x = z) := by
    intro z hz
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hz
    have h1 : #(X.filter fun x => shortPart Lg x = shortPart Lg x₀) ≤
        #(intBox (fun j : Lg => M j) \ G (shortPart Lg x₀)) := by
      refine card_le_card_of_injOn (longPart Lg) (fun x hx => ?_) (fun x hx x' hx' hxx => ?_)
      · rw [coe_filter, Set.mem_ofPred_eq, hX, mem_filter] at hx
        rw [coe_sdiff, Set.mem_sdiff, mem_coe, mem_coe]
        refine ⟨longPart_mem_intBox hx.1.1, ?_⟩
        rw [← hx.2]
        exact hx.1.2
      · rw [coe_filter, Set.mem_ofPred_eq] at hx hx'
        rw [← mergeParts_self Lg x, ← mergeParts_self Lg x', hx.2, hx'.2, hxx]
    have h2 : #(intBox (fun j : Lg => M j)) ≤
        #((intBox M).filter fun x => shortPart Lg x = shortPart Lg x₀) := by
      refine card_le_card_of_injOn (mergeParts Lg (shortPart Lg x₀)) (fun y hy => ?_)
        (fun y _ y' _ hyy => ?_)
      · rw [coe_filter, Set.mem_ofPred_eq]
        exact ⟨mergeParts_mem_intBox hx₀ hy, shortPart_mergeParts Lg x₀ y⟩
      · rw [← longPart_mergeParts Lg (shortPart Lg x₀) y,
          ← longPart_mergeParts Lg (shortPart Lg x₀) y', hyy]
    calc (#(X.filter fun x => shortPart Lg x = shortPart Lg x₀) : ℝ)
        ≤ #(intBox (fun j : Lg => M j) \ G (shortPart Lg x₀)) := by exact_mod_cast h1
      _ ≤ η * #(intBox (fun j : Lg => M j)) := hG _
      _ ≤ η * #((intBox M).filter fun x => shortPart Lg x = shortPart Lg x₀) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast h2) hη
  have hXsum : #X = ∑ z ∈ Zs, #(X.filter fun x => shortPart Lg x = z) :=
    card_eq_sum_card_fiberwise fun x hx => mem_image_of_mem _ (mem_filter.1 hx).1
  have hBsum : #(intBox M) = ∑ z ∈ Zs, #((intBox M).filter fun x => shortPart Lg x = z) :=
    card_eq_sum_card_fiberwise fun x hx => mem_image_of_mem _ hx
  rw [hXsum, hBsum]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hfib

end Fibers

section Forms

variable {r : ℕ} {k : Type*} [Field k] {ν : Type*}

/-- The constant of the affine form `x_long ↦ D ∑_{i'} Y_{i'}(x) T_{i'}` at the short part `z`,
`Y = dispInt b b₀ x`, as a vector of integers of `k`. -/
def formConst (T : CmpIdx r → ν → k) (D : ℕ) (hT : ∀ i a, IsIntegral ℤ ((D : k) * T i a))
    (b b₀ : Bool) (z : Fin r → ℤ) : ν → 𝓞 k := fun a =>
  ⟨(D : k) * ∑ i, (dispInt b b₀ z i : k) * T i a, by
    rw [Finset.mul_sum]
    refine IsIntegral.sum _ fun i _ => ?_
    have : (D : k) * ((dispInt b b₀ z i : k) * T i a) =
        (dispInt b b₀ z i : k) * ((D : k) * T i a) := by ring
    rw [this]
    exact (isIntegral_intCast_of_field _).mul (hT i a)⟩

/-- The coefficients of the long variables of that form. -/
def formCoeff (T : CmpIdx r → ν → k) (D : ℕ) (hT : ∀ i a, IsIntegral ℤ ((D : k) * T i a))
    (b : Bool) (Lg : Finset (Fin r)) : Lg → ν → 𝓞 k := fun j a =>
  ⟨(D : k) * T (b, Sum.inl j) a, hT _ a⟩

theorem formConst_coe (T : CmpIdx r → ν → k) (D : ℕ) (hT : ∀ i a, IsIntegral ℤ ((D : k) * T i a))
    (b b₀ : Bool) (z : Fin r → ℤ) (a : ν) :
    ((formConst T D hT b b₀ z a : 𝓞 k) : k) = (D : k) * ∑ i, (dispInt b b₀ z i : k) * T i a :=
  rfl

theorem formCoeff_coe (T : CmpIdx r → ν → k) (D : ℕ) (hT : ∀ i a, IsIntegral ℤ ((D : k) * T i a))
    (b : Bool) (Lg : Finset (Fin r)) (j : Lg) (a : ν) :
    ((formCoeff T D hT b Lg j a : 𝓞 k) : k) = (D : k) * T (b, Sum.inl j) a :=
  rfl

theorem affForm_coe_eq {ι : Type*} [Fintype ι] (A₀ : ν → 𝓞 k) (A : ι → ν → 𝓞 k) (x : ι → ℤ)
    (a : ν) : ((affForm A₀ A x a : 𝓞 k) : k) = (A₀ a : k) + ∑ j, (x j : k) * (A j a : k) := by
  rw [affForm, RingOfIntegers.coe_eq_algebraMap, map_add, map_sum]
  exact congrArg _ (sum_congr rfl fun j _ => by rw [map_mul, map_intCast])

/-- The affine form at the short part of `x`, evaluated at the long part of `x`, is
`D ∑_{i'} Y_{i'}(x) T_{i'}`. -/
theorem affForm_form (T : CmpIdx r → ν → k) (D : ℕ) (hT : ∀ i a, IsIntegral ℤ ((D : k) * T i a))
    (b b₀ : Bool) (Lg : Finset (Fin r)) (x : Fin r → ℤ) (a : ν) :
    ((affForm (formConst T D hT b b₀ (shortPart Lg x)) (formCoeff T D hT b Lg)
      (longPart Lg x) a : 𝓞 k) : k) = (D : k) * ∑ i, (dispInt b b₀ x i : k) * T i a := by
  have h1 := sum_dispInt (fun i => T i a) b b₀ x
  have h2 := sum_dispInt (fun i => T i a) b b₀ (shortPart Lg x)
  rw [affForm_coe_eq, formConst_coe, h2, h1]
  simp only [formCoeff_coe, longPart]
  rw [Finset.sum_coe_sort Lg (fun j => (x j : k) * ((D : k) * T (b, Sum.inl j) a))]
  have h3 : ∑ j, ((shortPart Lg x j : ℤ) : k) * T (b, Sum.inl j) a =
      ∑ j ∈ univ.filter (· ∉ Lg), (x j : k) * T (b, Sum.inl j) a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [shortPart]
    split_ifs <;> simp
  have h4 : ∑ j ∈ Lg, (x j : k) * ((D : k) * T (b, Sum.inl j) a) =
      (D : k) * ∑ j ∈ univ.filter (· ∈ Lg), (x j : k) * T (b, Sum.inl j) a := by
    rw [Finset.mul_sum, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h3, h4, ← Finset.sum_filter_not_add_sum_filter univ (· ∈ Lg)]
  ring

theorem norm_formConst_le (T : CmpIdx r → ν → k) (D : ℕ)
    (hT : ∀ i a, IsIntegral ℤ ((D : k) * T i a)) {Bd : ℝ}
    (hB : ∀ i a (σ : k →+* ℂ), ‖σ ((D : k) * T i a)‖ ≤ Bd) (b b₀ : Bool) (z : Fin r → ℤ)
    (σ : k →+* ℂ) (a : ν) :
    ‖σ (formConst T D hT b b₀ z a)‖ ≤ Bd * (1 + ∑ j, |(z j : ℝ)|) := by
  rw [formConst_coe, Finset.mul_sum, ← sum_abs_dispInt b b₀ z, Finset.mul_sum, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have : (D : k) * ((dispInt b b₀ z i : k) * T i a) =
      (dispInt b b₀ z i : k) * ((D : k) * T i a) := by ring
  rw [this, map_mul, norm_mul, map_intCast, Complex.norm_intCast, mul_comm Bd]
  exact mul_le_mul_of_nonneg_left (hB i a σ) (abs_nonneg _)

theorem norm_formCoeff_le (T : CmpIdx r → ν → k) (D : ℕ)
    (hT : ∀ i a, IsIntegral ℤ ((D : k) * T i a)) {Bd : ℝ}
    (hB : ∀ i a (σ : k →+* ℂ), ‖σ ((D : k) * T i a)‖ ≤ Bd) (b : Bool) (Lg : Finset (Fin r))
    (σ : k →+* ℂ) (j : Lg) (a : ν) : ‖σ (formCoeff T D hT b Lg j a)‖ ≤ Bd := by
  rw [formCoeff_coe]
  exact hB _ a σ

/-- **The forms keep rank at least two** (Section 21.3: "the two linear maps `M(e, ·)` and
`M(C, ·)` are injective by Section 19. The two affine forms in the second equation of (21.5)
therefore retain rank at least two in the long variables for bad segments"). If
`T_{i'} = Ψ(e_{i'})` for a linear map `Ψ` whose kernel lies in that of the projection `π`, and the
projections of the short part and of the long coordinate vectors are not all multiples of the
nonzero projection `e` of a long coordinate vector `j₁`, the cleared form has rank at least two. -/
theorem two_le_finrank_form [CharZero k] [Fintype ν] [DecidableEq (CmpIdx r)]
    (T : CmpIdx r → ν → k) (D : ℕ) (hD : D ≠ 0) (hT : ∀ i a, IsIntegral ℤ ((D : k) * T i a))
    (Ψ : (CmpIdx r → k) →ₗ[k] (ν → k)) (hΨ : ∀ i, T i = Ψ (Pi.single i 1))
    (π : (CmpIdx r → k) →ₗ[k] (CmpIdx r → k)) (hker : ∀ y, Ψ y = 0 → π y = 0)
    (b b₀ : Bool) (Lg : Finset (Fin r)) {j₁ : Fin r} (hj₁ : j₁ ∈ Lg)
    (he : π (Pi.single (b, Sum.inl j₁) 1) ≠ 0) (z : Fin r → ℤ)
    (hrank : ¬ (π (icast (dispInt b b₀ z)) ∈ Submodule.span k {π (Pi.single (b, Sum.inl j₁) 1)} ∧
      ∀ j ∈ Lg, π (Pi.single (b, Sum.inl j) 1) ∈
        Submodule.span k {π (Pi.single (b, Sum.inl j₁) 1)})) :
    2 ≤ finrank k (Submodule.span k
      (coeffVectors (formConst T D hT b b₀ z) (formCoeff T D hT b Lg))) := by
  set e := π (Pi.single (b, Sum.inl j₁) 1) with he_def
  have hDk : (D : k) ≠ 0 := by exact_mod_cast hD
  have hΨY : ∀ Y : CmpIdx r → ℤ, Ψ (icast Y) = fun a => ∑ i, (Y i : k) * T i a := by
    intro Y
    conv_lhs => rw [eq_sum_single (icast Y)]
    rw [map_sum]
    funext a
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hΨ, Pi.smul_apply, smul_eq_mul]
    rfl
  have hv₁ : (fun a => ((formCoeff T D hT b Lg ⟨j₁, hj₁⟩ a : 𝓞 k) : k)) =
      (D : k) • Ψ (Pi.single (b, Sum.inl j₁) 1) := by
    funext a
    rw [formCoeff_coe, hΨ, Pi.smul_apply, smul_eq_mul]
  have hmem₁ : (D : k) • Ψ (Pi.single (b, Sum.inl j₁) 1) ∈
      coeffVectors (formConst T D hT b b₀ z) (formCoeff T D hT b Lg) := by
    rw [← hv₁]
    exact Set.mem_insert_of_mem _ ⟨⟨j₁, hj₁⟩, rfl⟩
  -- a second vector, outside the line of `e` after projection
  obtain ⟨Y₂, hY₂mem, hY₂⟩ : ∃ Y₂ : CmpIdx r → k, (D : k) • Ψ Y₂ ∈
      coeffVectors (formConst T D hT b b₀ z) (formCoeff T D hT b Lg) ∧
      π Y₂ ∉ Submodule.span k {e} := by
    by_cases h0 : π (icast (dispInt b b₀ z)) ∈ Submodule.span k {e}
    · have : ¬ ∀ j ∈ Lg, π (Pi.single (b, Sum.inl j) 1) ∈ Submodule.span k {e} :=
        fun h => hrank ⟨h0, h⟩
      push Not at this
      obtain ⟨j, hj, hjn⟩ := this
      refine ⟨Pi.single (b, Sum.inl j) 1, ?_, hjn⟩
      have : (fun a => ((formCoeff T D hT b Lg ⟨j, hj⟩ a : 𝓞 k) : k)) =
          (D : k) • Ψ (Pi.single (b, Sum.inl j) 1) := by
        funext a
        rw [formCoeff_coe, hΨ, Pi.smul_apply, smul_eq_mul]
      rw [← this]
      exact Set.mem_insert_of_mem _ ⟨⟨j, hj⟩, rfl⟩
    · refine ⟨icast (dispInt b b₀ z), ?_, h0⟩
      have : (fun a => ((formConst T D hT b b₀ z a : 𝓞 k) : k)) =
          (D : k) • Ψ (icast (dispInt b b₀ z)) := by
        funext a
        rw [formConst_coe, hΨY, Pi.smul_apply, smul_eq_mul]
      rw [← this]
      exact Set.mem_insert _ _
  refine two_le_finrank_span hmem₁ hY₂mem ?_
  have hne : (D : k) • Ψ (Pi.single (b, Sum.inl j₁) 1) ≠ 0 := by
    intro h0
    rw [smul_eq_zero] at h0
    exact he (hker _ (h0.resolve_left hDk))
  rw [LinearIndependent.pair_iff' hne]
  intro c hc
  apply hY₂
  have h1 : Ψ (c • Pi.single (b, Sum.inl j₁) 1 - Y₂) = 0 := by
    rw [map_sub, map_smul]
    have h3 : (D : k) • (c • Ψ (Pi.single (b, Sum.inl j₁) 1) - Ψ Y₂) = 0 := by
      rw [smul_sub, smul_comm, hc, sub_self]
    exact (smul_eq_zero.1 h3).resolve_left hDk
  have h2 := hker _ h1
  rw [map_sub, map_smul, sub_eq_zero] at h2
  rw [← h2]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)

end Forms

section Aux

variable {r : ℕ}

/-- Complex conjugation on a conjugation-stable subfield of `ℂ`. -/
def conjRing (K : IntermediateField ℚ ℂ) (hK : ConjStable K) : K →+* K where
  toFun x := ⟨(starRingEnd ℂ) (x : ℂ), hK _ x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

theorem conjRing_coe (K : IntermediateField ℚ ℂ) (hK : ConjStable K) (z : K) :
    ((conjRing K hK z : K) : ℂ) = (starRingEnd ℂ) (z : ℂ) := rfl

theorem conjRing_conjRing (K : IntermediateField ℚ ℂ) (hK : ConjStable K) (z : K) :
    conjRing K hK (conjRing K hK z) = z :=
  Subtype.ext (by simp [conjRing_coe])

theorem proj_icast_dispInt {k : Type*} [Field k] (π : (CmpIdx r → k) →ₗ[k] (CmpIdx r → k))
    (b b₀ : Bool) (x : Fin r → ℤ) :
    π (icast (dispInt b b₀ x)) =
      π (Pi.single (b, Sum.inr b₀) 1) + ∑ j, (x j : k) • π (Pi.single (b, Sum.inl j) 1) := by
  rw [icast_dispInt, map_add, map_sum]
  simp only [map_smul]

theorem sum_shortPart_smul {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (Lg : Finset (Fin r)) (x : Fin r → ℤ) (v : Fin r → V) :
    ∑ j, ((shortPart Lg x j : ℤ) : k) • v j = ∑ j ∈ univ.filter (· ∉ Lg), (x j : k) • v j := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [shortPart]
  split_ifs <;> simp

theorem badDisp_shortPart {K : Type*} [Field K] (β : Fin r → K) (Lg : Finset (Fin r)) (hg : ℝ)
    (o : K) (x : Fin r → ℤ) : BadDisp β Lg hg o (shortPart Lg x) ↔ BadDisp β Lg hg o x := by
  have : ∑ j ∈ univ.filter (· ∉ Lg), ((shortPart Lg x j : ℤ) : K) * β j =
      ∑ j ∈ univ.filter (· ∉ Lg), (x j : K) * β j :=
    Finset.sum_congr rfl fun j hj => by
      rw [mem_filter] at hj
      simp [shortPart, hj.2]
  simp only [BadDisp, this]

theorem dispInt_update (b b₀ : Bool) (x : Fin r → ℤ) (j₁ : Fin r) :
    dispInt b b₀ x = dispInt b b₀ (Function.update x j₁ 0) +
      x j₁ • (Pi.single (b, Sum.inl j₁) 1 : CmpIdx r → ℤ) := by
  funext ⟨b', i⟩
  cases i with
  | inl j =>
    simp only [dispInt, Pi.add_apply, Pi.smul_apply, Pi.single_apply, Prod.mk.injEq,
      Sum.inl.injEq, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hb : b' = b
    · by_cases hj : j = j₁
      · subst hj; simp [hb]
      · simp [hb, hj]
    · simp [hb]
  | inr o =>
    simp [dispInt]

theorem icast_add {k : Type*} [Field k] {ι : Type*} (Y Z : ι → ℤ) :
    (icast (Y + Z) : ι → k) = icast Y + icast Z := by
  funext i; simp [icast]

theorem icast_smul {k : Type*} [Field k] {ι : Type*} (n : ℤ) (Y : ι → ℤ) :
    (icast (n • Y) : ι → k) = (n : k) • icast Y := by
  funext i; simp [icast]

/-- The tensor with a fixed left factor, as a linear map. -/
def tensLeft {k : Type*} [Field k] {ι : Type*} (x : ι → k) : (ι → k) →ₗ[k] (ι × ι → k) where
  toFun y := tens x y
  map_add' y y' := tens_add_right x y y'
  map_smul' c y := tens_smul_right c x y

theorem tensLeft_apply {k : Type*} [Field k] {ι : Type*} (x y : ι → k) :
    tensLeft x y = tens x y := rfl

/-- If a line `k C` contains a nonzero `e`, it is the line `k e`. -/
theorem span_le_of_mem_span {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {e C : V}
    (he : e ≠ 0) (hC : e ∈ Submodule.span k {C}) :
    Submodule.span k {C} ≤ Submodule.span k {e} := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hC
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    exact he ha.symm
  rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  exact ⟨a⁻¹, by rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]⟩

end Aux

section PairBounds

/-- The coordinate bound `(m! e^{hm})^d` of `exists_quotCoords_relLin`. -/
noncomputable def bLin (d m : ℕ) (h : ℝ) : ℝ := ((m.factorial : ℝ) * Real.exp h ^ m) ^ d

/-- The coordinate bound `((m²)! e^{hm²})^d` of `exists_quotCoords_relProd`. -/
noncomputable def bProd (d m : ℕ) (h : ℝ) : ℝ :=
  (((m ^ 2).factorial : ℝ) * Real.exp h ^ (m ^ 2)) ^ d

/-- The numerical conditions at the level `h` for one ordered offset pair: Lemma 19.1
(`zdBound`), Lemma 20.1 (`elimBound`, `mpBound`), the product relation, the rank-one log sizes,
the coefficient bounds of Section 21.1 and the exceptional proportion `η` of the source box. Here
`d = [k : ℚ]`, `m = 2r + 4` is the length of the list, `nJ` the size of the basis of `k`, `Gω` its
bound, `S = ∑_j 2 M_j` and `M₁` the width of the coordinate of `1`. -/
def PairLevel (Cz Cm L τ hk hg η : ℝ) (d m nJ : ℕ) (Gω S : ℝ) (M₁ : ℕ) (h G : ℝ) : Prop :=
  zdBound Cz d m (bProd d m h) ≤ Real.exp (h * G) ∧ zdBound Cz d m (bProd d m h) ≤ Real.exp hk ∧
  2 * (bLin d m h * bProd d m h * (1 + S)) *
      elimBound Cm (m * nJ) (mfW nJ m Gω (bLin d m h * bProd d m h * (1 + S))) ^ 2 ≤
    Real.exp (h * G) ∧
  2 * (1 + S) ^ 2 ≤ Real.exp h ∧
  d * Real.log (bLin d m h * (2 + S)) ≤ hg ∧
  m * elimBound Cm (m * nJ) (mfW nJ m Gω (bLin d m h * bProd d m h * (1 + S))) *
      bProd d m h * (1 + S) ≤ Real.exp (Real.exp (L ^ (τ / 10))) ∧
  bProd d m h * (1 + S) ≤ Real.exp (Real.exp (L ^ (τ / 10))) ∧
  2 / Real.exp (L ^ τ) +
      m * mpBound Cm (m * nJ) (mfW nJ m Gω (bLin d m h * bProd d m h * (1 + S))) (2 * M₁) /
        (4 * M₁ + 1) +
      2 * m * elimCount Cm (m * nJ) * Real.exp (-(L ^ (τ / 8)) / 2) ≤ η

end PairBounds

end ArithmeticRigidity.AssertionB
