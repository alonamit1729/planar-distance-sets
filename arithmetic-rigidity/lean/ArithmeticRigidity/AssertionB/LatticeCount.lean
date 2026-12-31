/-
# Section 22.3 of Price's manuscript: the lattice count (22.5)

The third paragraph of Section 22.3 of Price, *Distinct distances in the plane*
(Hexagon 2612.03581v1), with `N_H ⊆ E^r` the `E`-span of the integral relations of size `H`
and `H` chosen with `N_H = N_{H e^{2R³}}` (file `ModuleOverE.lean`), reads:

> Write `W_* = E^r / N_H`, `w_i = [e_i]`, `[x] = ∑_i x_i w_i`, `Λ = ∑_i 𝒪_E w_i`. Evaluation
> induces `φ : W_* → K` by `φ([x]) = αx`. In `W_* ⊗_ℚ ℝ` take the compact convex body
> `𝒦 = {[x] : x_i ∈ E_∞, max_σ |σ x_i| ≤ M_i}`. We have
> `|Λ ∩ 𝒦| ≤ n e^{R⁷}`.   (22.5)
> Indeed an element of the intersection has an integral lift and a lift bounded by the `M_i`.
> Their difference lies in the extended `N_H`, with an `E_∞`-basis from the defining short
> relations. Round the coefficients of this difference to `𝒪_E` with the error above, and
> subtract the rounded combination from the integral lift. This gives an integral lift with
> bounds `(1 + r H e^{R³}) M_i` on all embeddings. Two such lifts having the same evaluation
> differ by a relation in `N_{H e^{2R³}} = N_H`, so evaluation is injective on the
> intersection. The preceding evaluation count proves (22.5).

Here `E_∞ = E ⊗_ℚ ℝ` is the mixed space of `E` (file `Rounding.lean`). The space
`W_* ⊗_ℚ ℝ` is the quotient of `E_∞^r` by the extended `N_H`, which is the `E_∞`-span of the
integral relations of size `H` (`relSpanReal`). So the class of `x ∈ E^r` lies in `𝒦` when
`x - y` is in the extended `N_H` for some `y ∈ E_∞^r` with `|y_i|_w ≤ M_i` at every place `w`
(`InBody`), and `Λ ∩ 𝒦` is the set of the classes in `W_*` of the vectors `x ∈ 𝒪_E^r` whose
class lies in `𝒦` (`latticeInterBody`).

* `relSpanReal_eq_span_image_relSpan`: the extended `N_H` is the `E_∞`-span of the image
  of `N_H`.
* `InBody.of_sub_mem`: the condition depends only on the class of `x` in `W_*`.
* `mk_mem_latticeInterBody`: the class of an integral vector with `max_σ |σ x_i| ≤ M_i`
  belongs to `Λ ∩ 𝒦`.
* `exists_finset_span_eq_relSpan`: at most `r` integral relations of size `H` span `N_H`.
* `exists_intBounded_lift`: every element of `Λ ∩ 𝒦` has an integral lift with bounds
  `(1 + r ρ₀ H) M_i` on all embeddings, when every element of `E_∞` is within `ρ₀` at every
  place of an element of `𝒪_E`.
* `evalQ_injOn`: if `2 (1 + r ρ₀ H) ≤ H'` and `N_H = N_{H'}`, evaluation is injective on
  `Λ ∩ 𝒦`.
* `ncard_latticeInterBody_le`: then `Λ ∩ 𝒦` is finite, with at most as many elements as
  there are evaluations of the integral vectors with bounds `(1 + r ρ₀ H) M_i`.
* `ncard_latticeInterBody_le_explicit`: (22.5) with the parameters of the manuscript,
  `Λ ∩ 𝒦` is finite and `|Λ ∩ 𝒦| ≤ n e^{R⁷}`, for `e^{R⁵} ≤ H ≤ e^{2R⁵}` with
  `N_H = N_{H e^{2R³}}`, under the conditions `2 r d ≤ R` and `8 d ≤ R` of the count of
  evaluations.
* `exists_level_ncard_latticeInterBody_le`: the same together with the existence of such a
  level `H`.

The cardinality is `Set.ncard`, which is `0` for an infinite set; this is why finiteness is
part of each statement.
-/
import ArithmeticRigidity.AssertionB.Rounding

open Finset Module NumberField NumberField.mixedEmbedding
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

section LatticeCount

variable {E K ι : Type*} [Field E] [AddCommGroup K] [Module E K]

/-- The image in `E_∞^r` of a vector of `E^r`. -/
noncomputable def toMixed (x : ι → E) : ι → mixedSpace E := fun i => mixedEmbedding E (x i)

theorem toMixed_apply (x : ι → E) (i : ι) : toMixed x i = mixedEmbedding E (x i) := rfl

theorem toMixed_zero : toMixed (0 : ι → E) = 0 := by
  funext i
  simp [toMixed]

theorem toMixed_add (x y : ι → E) : toMixed (x + y) = toMixed x + toMixed y := by
  funext i
  simp [toMixed]

theorem toMixed_sub (x y : ι → E) : toMixed (x - y) = toMixed x - toMixed y := by
  funext i
  simp [toMixed]

theorem toMixed_smul (a : E) (x : ι → E) :
    toMixed (a • x) = mixedEmbedding E a • toMixed x := by
  funext i
  simp [toMixed]

/-- The map `x ↦ toMixed x` sends the `E`-span of a set into the `E_∞`-span of its image. -/
theorem toMixed_mem_span_image {A : Set (ι → E)} {x : ι → E} (hx : x ∈ Submodule.span E A) :
    toMixed x ∈ Submodule.span (mixedSpace E) (toMixed '' A) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero =>
    rw [toMixed_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [toMixed_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [toMixed_smul]
    exact Submodule.smul_mem _ _ hx

/-- An element of the `E_∞`-span of the image of a finite set `T` is a combination of the
images of the elements of `T` with coefficients in `E_∞`. -/
theorem exists_coeffs_of_mem_span_image [DecidableEq (ι → E)] (T : Finset (ι → E))
    {v : ι → mixedSpace E}
    (hv : v ∈ Submodule.span (mixedSpace E) (toMixed '' (T : Set (ι → E)))) :
    ∃ c : (ι → E) → mixedSpace E, v = ∑ s ∈ T, c s • toMixed s := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨s, hs, rfl⟩ := hv
    refine ⟨fun s' => if s' = s then 1 else 0, ?_⟩
    have hs' : s ∈ T := hs
    simp [ite_smul, Finset.sum_ite_eq', hs']
  | zero => exact ⟨0, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨c, rfl⟩ := hv
    obtain ⟨c', rfl⟩ := hw
    exact ⟨c + c', by simp [add_smul, Finset.sum_add_distrib]⟩
  | smul a v _ hv =>
    obtain ⟨c, rfl⟩ := hv
    exact ⟨fun s => a * c s, by simp [Finset.smul_sum, mul_smul]⟩

/-- The extended `N_H` of the manuscript, `N_H ⊗_ℚ ℝ` inside `E_∞^r`: the `E_∞`-span of the
integral relations of size `H`. -/
noncomputable def relSpanReal (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) :
    Submodule (mixedSpace E) (ι → mixedSpace E) :=
  Submodule.span (mixedSpace E) (toMixed '' shortRelations α M H)

theorem toMixed_mem_relSpanReal {α : (ι → E) →ₗ[E] K} {M : ι → ℝ} {H : ℝ} {x : ι → E}
    (hx : x ∈ relSpan α M H) : toMixed x ∈ relSpanReal α M H :=
  toMixed_mem_span_image hx

/-- The extended `N_H` is also the `E_∞`-span of the image of all of `N_H`. -/
theorem relSpanReal_eq_span_image_relSpan (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) :
    relSpanReal α M H =
      Submodule.span (mixedSpace E) (toMixed '' (relSpan α M H : Set (ι → E))) := by
  refine le_antisymm (Submodule.span_mono (Set.image_mono Submodule.subset_span)) ?_
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact toMixed_mem_relSpanReal hx

/-- The class of `x ∈ E^r` in `W_* ⊗_ℚ ℝ` lies in the convex body `𝒦` of the manuscript: it
is the class of some `y ∈ E_∞^r` with `|y_i| ≤ M_i` at every place. -/
def InBody (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (x : ι → E) : Prop :=
  ∃ y : ι → mixedSpace E, (∀ i (w : InfinitePlace E), normAtPlace w (y i) ≤ M i) ∧
    toMixed x - y ∈ relSpanReal α M H

/-- The condition `InBody` depends only on the class in `W_* = E^r / N_H`. -/
theorem InBody.of_sub_mem {α : (ι → E) →ₗ[E] K} {M : ι → ℝ} {H : ℝ} {x x' : ι → E}
    (h : InBody α M H x) (hx : x' - x ∈ relSpan α M H) : InBody α M H x' := by
  obtain ⟨y, hy, hmem⟩ := h
  refine ⟨y, hy, ?_⟩
  have e : toMixed x' - y = toMixed (x' - x) + (toMixed x - y) := by
    rw [toMixed_sub]
    abel
  rw [e]
  exact Submodule.add_mem _ (toMixed_mem_relSpanReal hx) hmem

/-- `Λ ∩ 𝒦` of the manuscript: the classes in `W_* = E^r / N_H` of the vectors with entries
in `𝒪_E` whose class lies in the convex body. -/
def latticeInterBody (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) :
    Set ((ι → E) ⧸ relSpan α M H) :=
  {l | ∃ x : ι → E, (∀ i, IsIntegral ℤ (x i)) ∧ InBody α M H x ∧ Submodule.Quotient.mk x = l}

/-- The map `φ : W_* → K` of the manuscript, induced by evaluation. -/
def evalQ (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) : ((ι → E) ⧸ relSpan α M H) →ₗ[E] K :=
  (relSpan α M H).liftQ α (relSpan_le_ker α M H)

theorem evalQ_mk (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (x : ι → E) :
    evalQ α M H (Submodule.Quotient.mk x) = α x := rfl

/-- The class of an integral vector with `max_σ |σ x_i| ≤ M_i` belongs to `Λ ∩ 𝒦`. -/
theorem mk_mem_latticeInterBody (α : (ι → E) →ₗ[E] K) {M : ι → ℝ} (H : ℝ) {x : ι → E}
    (hx : IntBounded x M) :
    (Submodule.Quotient.mk x : (ι → E) ⧸ relSpan α M H) ∈ latticeInterBody α M H := by
  refine ⟨x, fun i => (hx i).1, ⟨toMixed x, fun i w => ?_, ?_⟩, rfl⟩
  · exact normAtPlace_mixedEmbedding_le (hx i).2 w
  · rw [sub_self]
    exact Submodule.zero_mem _

variable [Fintype ι]

/-- At most `r` integral relations of size `H` span `N_H`. -/
theorem exists_finset_span_eq_relSpan (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) :
    ∃ T : Finset (ι → E), (T : Set (ι → E)) ⊆ shortRelations α M H ∧
      Submodule.span E (T : Set (ι → E)) = relSpan α M H ∧ #T ≤ Fintype.card ι := by
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent E (shortRelations α M H)
  have hfin : b.Finite := hli.setFinite
  have hfinset : LinearIndependent E (fun x : hfin.toFinset => (x : ι → E)) := by
    have e : (hfin.toFinset : Set (ι → E)) = b := hfin.coe_toFinset
    have h : LinearIndepOn E id (hfin.toFinset : Set (ι → E)) := by
      rw [e]
      exact hli
    exact h
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · rw [hfin.coe_toFinset]
    exact hb
  · rw [hfin.coe_toFinset]
    exact hspan
  · have h := hfinset.finset_card_le_finrank
    rwa [Module.finrank_fintype_fun_eq_card] at h

variable [NumberField E]

/-- **Section 22.3, the integral lift with bounds.** Suppose every element of `E_∞` is within
`ρ₀` at every place of an element of `𝒪_E`. If `x ∈ 𝒪_E^r` and the class of `x` lies in the
convex body `𝒦`, there is `x' ∈ 𝒪_E^r` in the same class of `W_* = E^r / N_H` with
`max_σ |σ x'_i| ≤ (1 + r ρ₀ H) M_i` for every `i`. -/
theorem exists_intBounded_lift (α : (ι → E) →ₗ[E] K) {M : ι → ℝ} (hM : ∀ i, 0 ≤ M i)
    {H ρ₀ : ℝ} (hH : 0 ≤ H)
    (hround : ∀ c : mixedSpace E, ∃ a : E, IsIntegral ℤ a ∧
      ∀ w : InfinitePlace E, normAtPlace w (c - mixedEmbedding E a) ≤ ρ₀)
    {x : ι → E} (hx : ∀ i, IsIntegral ℤ (x i)) (hbody : InBody α M H x) :
    ∃ x' : ι → E, x - x' ∈ relSpan α M H ∧
      IntBounded x' (fun i => (1 + Fintype.card ι * ρ₀ * H) * M i) := by
  classical
  obtain ⟨T, hTsub, hTspan, hTcard⟩ := exists_finset_span_eq_relSpan α M H
  obtain ⟨y, hy, hmem⟩ := hbody
  have hmem' : toMixed x - y ∈ Submodule.span (mixedSpace E) (toMixed '' (T : Set (ι → E))) := by
    refine (Submodule.span_le.2 ?_ : relSpanReal α M H ≤ _) hmem
    rintro _ ⟨z, hz, rfl⟩
    refine toMixed_mem_span_image ?_
    rw [hTspan]
    exact Submodule.subset_span hz
  obtain ⟨c, hc⟩ := exists_coeffs_of_mem_span_image T hmem'
  choose a ha hae using hround
  have hρ0 : 0 ≤ ρ₀ := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
    exact (normAtPlace_nonneg w _).trans (hae 0 w)
  have hTr : (#T : ℝ) ≤ Fintype.card ι := by exact_mod_cast hTcard
  refine ⟨x - ∑ s ∈ T, a (c s) • s, ?_, fun i => ⟨?_, fun σ => ?_⟩⟩
  · have e : x - (x - ∑ s ∈ T, a (c s) • s) = ∑ s ∈ T, a (c s) • s := by abel
    rw [e, ← hTspan]
    exact Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (Submodule.subset_span hs)
  · have e : (x - ∑ s ∈ T, a (c s) • s) i = x i - ∑ s ∈ T, a (c s) * s i := by
      simp [Finset.sum_apply]
    rw [e]
    exact (hx i).sub (IsIntegral.sum _ fun s hs => (ha (c s)).mul ((hTsub hs).2 i).1)
  · refine norm_le_of_normAtPlace_le (fun w => ?_) σ
    have h1 : mixedEmbedding E (x i) - y i = ∑ s ∈ T, c s * mixedEmbedding E (s i) := by
      have := congrFun hc i
      simpa [toMixed, Finset.sum_apply] using this
    have hkey : mixedEmbedding E ((x - ∑ s ∈ T, a (c s) • s) i) =
        y i + ∑ s ∈ T, (c s - mixedEmbedding E (a (c s))) * mixedEmbedding E (s i) := by
      have e : mixedEmbedding E ((x - ∑ s ∈ T, a (c s) • s) i) =
          mixedEmbedding E (x i) -
            ∑ s ∈ T, mixedEmbedding E (a (c s)) * mixedEmbedding E (s i) := by
        simp [Finset.sum_apply, map_sub, map_sum, map_mul]
      rw [e]
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← h1]
      abel
    rw [hkey]
    have h0 : 0 ≤ ρ₀ * (H * M i) := mul_nonneg hρ0 (mul_nonneg hH (hM i))
    calc normAtPlace w
          (y i + ∑ s ∈ T, (c s - mixedEmbedding E (a (c s))) * mixedEmbedding E (s i))
        ≤ normAtPlace w (y i) + normAtPlace w
            (∑ s ∈ T, (c s - mixedEmbedding E (a (c s))) * mixedEmbedding E (s i)) :=
          normAtPlace_add_le _ _ _
      _ ≤ M i + ∑ s ∈ T,
            normAtPlace w ((c s - mixedEmbedding E (a (c s))) * mixedEmbedding E (s i)) :=
          add_le_add (hy i w)
            (Finset.le_sum_of_subadditive _ (map_zero _).le (normAtPlace_add_le w) _ _)
      _ ≤ M i + ∑ _s ∈ T, ρ₀ * (H * M i) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun s hs => ?_)
          rw [map_mul]
          exact mul_le_mul (hae (c s) w)
            (normAtPlace_mixedEmbedding_le ((hTsub hs).2 i).2 w) (normAtPlace_nonneg _ _) hρ0
      _ = M i + #T * (ρ₀ * (H * M i)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 + Fintype.card ι * ρ₀ * H) * M i := by
          have := mul_le_mul_of_nonneg_right hTr h0
          nlinarith

/-- **Section 22.3: evaluation is injective on `Λ ∩ 𝒦`.** "Two such lifts having the same
evaluation differ by a relation in `N_{H e^{2R³}} = N_H`." -/
theorem evalQ_injOn (α : (ι → E) →ₗ[E] K) {M : ι → ℝ} (hM : ∀ i, 0 ≤ M i) {H H' ρ₀ : ℝ}
    (hH : 0 ≤ H)
    (hround : ∀ c : mixedSpace E, ∃ a : E, IsIntegral ℤ a ∧
      ∀ w : InfinitePlace E, normAtPlace w (c - mixedEmbedding E a) ≤ ρ₀)
    (hH' : 2 * (1 + Fintype.card ι * ρ₀ * H) ≤ H') (hstable : relSpan α M H = relSpan α M H') :
    Set.InjOn (evalQ α M H) (latticeInterBody α M H) := by
  rintro l ⟨x, hx, hbody, rfl⟩ l' ⟨z, hz, hbody', rfl⟩ heq
  obtain ⟨x', hrel, hb⟩ := exists_intBounded_lift α hM hH hround hx hbody
  obtain ⟨z', hrel', hb'⟩ := exists_intBounded_lift α hM hH hround hz hbody'
  have ex : (Submodule.Quotient.mk x : (ι → E) ⧸ relSpan α M H) = Submodule.Quotient.mk x' :=
    (Submodule.Quotient.eq _).2 hrel
  have ez : (Submodule.Quotient.mk z : (ι → E) ⧸ relSpan α M H) = Submodule.Quotient.mk z' :=
    (Submodule.Quotient.eq _).2 hrel'
  rw [ex, ez] at heq ⊢
  rw [evalQ_mk, evalQ_mk] at heq
  rw [Submodule.Quotient.eq, hstable]
  refine Submodule.subset_span ⟨?_, fun i => ⟨(hb i).1.sub (hb' i).1, fun σ => ?_⟩⟩
  · rw [map_sub, sub_eq_zero]
    exact heq
  · calc ‖σ ((x' - z') i)‖ = ‖σ (x' i) - σ (z' i)‖ := by rw [Pi.sub_apply, map_sub]
      _ ≤ ‖σ (x' i)‖ + ‖σ (z' i)‖ := norm_sub_le _ _
      _ ≤ (1 + Fintype.card ι * ρ₀ * H) * M i + (1 + Fintype.card ι * ρ₀ * H) * M i :=
        add_le_add ((hb i).2 σ) ((hb' i).2 σ)
      _ = 2 * (1 + Fintype.card ι * ρ₀ * H) * M i := by ring
      _ ≤ H' * M i := mul_le_mul_of_nonneg_right hH' (hM i)

/-- Evaluation maps `Λ ∩ 𝒦` into any set that contains the evaluations of the integral
vectors with bounds `(1 + r ρ₀ H) M_i`. -/
theorem evalQ_mapsTo (α : (ι → E) →ₗ[E] K) {M : ι → ℝ} (hM : ∀ i, 0 ≤ M i) {H ρ₀ : ℝ}
    (hH : 0 ≤ H)
    (hround : ∀ c : mixedSpace E, ∃ a : E, IsIntegral ℤ a ∧
      ∀ w : InfinitePlace E, normAtPlace w (c - mixedEmbedding E a) ≤ ρ₀)
    (F : Set K)
    (hF : ∀ x : ι → E, IntBounded x (fun i => (1 + Fintype.card ι * ρ₀ * H) * M i) → α x ∈ F) :
    Set.MapsTo (evalQ α M H) (latticeInterBody α M H) F := by
  rintro l ⟨x, hx, hbody, rfl⟩
  obtain ⟨x', hrel, hb⟩ := exists_intBounded_lift α hM hH hround hx hbody
  have ex : (Submodule.Quotient.mk x : (ι → E) ⧸ relSpan α M H) = Submodule.Quotient.mk x' :=
    (Submodule.Quotient.eq _).2 hrel
  rw [ex, evalQ_mk]
  exact hF x' hb

/-- **Section 22.3, the count (22.5) in general form.** Suppose every element of `E_∞` is
within `ρ₀` at every place of an element of `𝒪_E`, `2 (1 + r ρ₀ H) ≤ H'` and
`N_H = N_{H'}`. If all evaluations `αx` of the vectors `x ∈ 𝒪_E^r` with
`max_σ |σ x_i| ≤ (1 + r ρ₀ H) M_i` lie in a finite set `F`, then `Λ ∩ 𝒦` is finite and
`|Λ ∩ 𝒦| ≤ |F|`. -/
theorem ncard_latticeInterBody_le (α : (ι → E) →ₗ[E] K) {M : ι → ℝ} (hM : ∀ i, 0 ≤ M i)
    {H H' ρ₀ : ℝ} (hH : 0 ≤ H)
    (hround : ∀ c : mixedSpace E, ∃ a : E, IsIntegral ℤ a ∧
      ∀ w : InfinitePlace E, normAtPlace w (c - mixedEmbedding E a) ≤ ρ₀)
    (hH' : 2 * (1 + Fintype.card ι * ρ₀ * H) ≤ H') (hstable : relSpan α M H = relSpan α M H')
    (F : Finset K)
    (hF : ∀ x : ι → E, IntBounded x (fun i => (1 + Fintype.card ι * ρ₀ * H) * M i) → α x ∈ F) :
    (latticeInterBody α M H).Finite ∧ (latticeInterBody α M H).ncard ≤ #F := by
  have hmaps : Set.MapsTo (evalQ α M H) (latticeInterBody α M H) (F : Set K) :=
    evalQ_mapsTo α hM hH hround (F : Set K) hF
  have hinj := evalQ_injOn α hM hH hround hH' hstable
  refine ⟨Set.Finite.of_injOn hmaps hinj (Finset.finite_toSet F), ?_⟩
  rw [← Set.ncard_coe_finset F]
  exact Set.ncard_le_ncard_of_injOn (evalQ α M H) hmaps hinj (Finset.finite_toSet F)

end LatticeCount

/-! ### The count (22.5) with the parameters of the manuscript -/

section Explicit

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Estimate (22.5) of the manuscript.** In the setting of the count of evaluations
(`card_evaluations_le`): `|P − P| ≤ e^κ |P|` with `κ ≤ R⁴`, `S` a set of significant
rotations, `E = ℚ(S)` of degree at most `d`, the progression `B` of widths `M_i` inside
`2(P − P)`, `2 r d ≤ R` and `8 d ≤ R`. Let `α : E^r → K` be the evaluation `x ↦ ∑_i x_i β_i`
and let `e^{R⁵} ≤ H ≤ e^{2R⁵}` with `N_H = N_{H e^{2R³}}`. Then `|Λ ∩ 𝒦| ≤ n e^{R⁷}`. -/
theorem ncard_latticeInterBody_le_explicit {P : Finset K} {S : Set K} {κ R : ℝ} {d : ℕ}
    (hP : P.Nonempty) (hd : finrank ℚ (IntermediateField.adjoin ℚ S) ≤ d)
    (hr : 2 * ((Fintype.card ι : ℝ) * d) ≤ R) (hR : 8 * (d : ℝ) ≤ R) (hκ : κ ≤ R ^ 4)
    (hK₀ : (#(P - P) : ℝ) ≤ Real.exp κ * #P)
    (hS : ∀ u ∈ S, u ≠ 0 ∧ rotHeight K u ≤ R ^ 2 ∧
      ∃ t : K, (#P : ℝ) * Real.exp (-R ^ 4) ≤ #(P ∩ P.image (fun x => u * x + t)))
    (β : ι → K) (M : ι → ℕ) (hB : prog β M ⊆ (P - P) + (P - P)) {H : ℝ}
    (hH1 : Real.exp (R ^ 5) ≤ H) (hH2 : H ≤ Real.exp (2 * R ^ 5))
    (hstable :
      relSpan (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β)
          (fun i => (M i : ℝ)) H =
        relSpan (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β)
          (fun i => (M i : ℝ)) (H * Real.exp (2 * R ^ 3))) :
    (latticeInterBody (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β)
        (fun i => (M i : ℝ)) H).Finite ∧
      ((latticeInterBody (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β)
        (fun i => (M i : ℝ)) H).ncard : ℝ) ≤ #P * Real.exp (R ^ 7) := by
  have hn1 : 1 ≤ finrank ℚ (IntermediateField.adjoin ℚ S) :=
    Nat.succ_le_of_lt (finrank_pos (R := ℚ) (M := IntermediateField.adjoin ℚ S))
  have hd1 : 1 ≤ d := le_trans hn1 hd
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hR8 : (8 : ℝ) ≤ R := by linarith
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hr0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hrR : 2 * (Fintype.card ι : ℝ) ≤ R := by
    have := mul_le_mul_of_nonneg_left hdR hr0
    linarith
  obtain ⟨F, hFcard, hF⟩ := card_evaluations_le hP hd hr hR hκ hK₀ hS β M hB
  have hround := exists_round_of_heights hd hR (fun u hu => (hS u hu).2.1)
  have hH0 : 0 ≤ H := (Real.exp_pos _).le.trans hH1
  have hHone : 1 ≤ H := (Real.one_le_exp (by positivity)).trans hH1
  have hρ1 : 1 ≤ Real.exp (R ^ 3) := Real.one_le_exp (by positivity)
  have hρH : 1 ≤ Real.exp (R ^ 3) * H := one_le_mul_of_one_le_of_one_le hρ1 hHone
  have hR2 : (64 : ℝ) ≤ R ^ 2 := by nlinarith
  have hR3 : 64 * R ≤ R ^ 3 := by
    have e : R ^ 3 = R * R ^ 2 := by ring
    rw [e]
    nlinarith
  have hR5 : 64 * R ^ 3 ≤ R ^ 5 := by
    have e : R ^ 5 = R ^ 3 * R ^ 2 := by ring
    rw [e]
    have : (0 : ℝ) ≤ R ^ 3 := by positivity
    nlinarith
  have hR6 : 8 * R ^ 5 ≤ R ^ 6 := by
    have e : R ^ 6 = R ^ 5 * R := by ring
    rw [e]
    have : (0 : ℝ) ≤ R ^ 5 := by positivity
    nlinarith
  -- `2 (1 + r e^{R³} H) ≤ H e^{2R³}`
  have hH' : 2 * (1 + Fintype.card ι * Real.exp (R ^ 3) * H) ≤ H * Real.exp (2 * R ^ 3) := by
    have e : Real.exp (2 * R ^ 3) = Real.exp (R ^ 3) * Real.exp (R ^ 3) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hρR : 2 + 2 * (Fintype.card ι : ℝ) ≤ Real.exp (R ^ 3) := by
      have h1 := Real.add_one_le_exp (R ^ 3)
      linarith
    have h2 : 2 * (1 + Fintype.card ι * Real.exp (R ^ 3) * H) ≤
        (2 + 2 * (Fintype.card ι : ℝ)) * (Real.exp (R ^ 3) * H) := by
      nlinarith
    have h3 : (2 + 2 * (Fintype.card ι : ℝ)) * (Real.exp (R ^ 3) * H) ≤
        Real.exp (R ^ 3) * (Real.exp (R ^ 3) * H) :=
      mul_le_mul_of_nonneg_right hρR (by positivity)
    rw [e]
    linarith
  -- `1 + r e^{R³} H ≤ e^{R⁶}`
  have hbound : 1 + Fintype.card ι * Real.exp (R ^ 3) * H ≤ Real.exp (R ^ 6) := by
    have h1 : 1 + (Fintype.card ι : ℝ) ≤ Real.exp R := by
      have := Real.add_one_le_exp R
      linarith
    have h2 : 1 + Fintype.card ι * Real.exp (R ^ 3) * H ≤
        (1 + (Fintype.card ι : ℝ)) * (Real.exp (R ^ 3) * H) := by
      nlinarith
    have h3 : (1 + (Fintype.card ι : ℝ)) * (Real.exp (R ^ 3) * H) ≤
        Real.exp R * (Real.exp (R ^ 3) * Real.exp (2 * R ^ 5)) :=
      mul_le_mul h1 (mul_le_mul_of_nonneg_left hH2 (Real.exp_pos _).le) (by positivity)
        (Real.exp_pos _).le
    have h4 : Real.exp R * (Real.exp (R ^ 3) * Real.exp (2 * R ^ 5)) =
        Real.exp (R + (R ^ 3 + 2 * R ^ 5)) := by
      rw [Real.exp_add, Real.exp_add]
    have h5 : R + (R ^ 3 + 2 * R ^ 5) ≤ R ^ 6 := by
      have : (0 : ℝ) ≤ R ^ 3 := by positivity
      nlinarith
    calc 1 + Fintype.card ι * Real.exp (R ^ 3) * H
        ≤ Real.exp (R + (R ^ 3 + 2 * R ^ 5)) := by rw [← h4]; exact h2.trans h3
      _ ≤ Real.exp (R ^ 6) := Real.exp_le_exp.2 h5
  have hM : ∀ i, (0 : ℝ) ≤ (M i : ℝ) := fun i => Nat.cast_nonneg _
  have hmain := ncard_latticeInterBody_le
    (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β) hM hH0 hround hH' hstable F
    (fun x hx => by
      have h := hF x (hx.mono fun i => mul_le_mul_of_nonneg_right hbound (hM i))
      have e : Fintype.linearCombination (IntermediateField.adjoin ℚ S) β x =
          ∑ i, ((x i : IntermediateField.adjoin ℚ S) : K) * β i := by
        rw [Fintype.linearCombination_apply]
        rfl
      rw [e]
      exact h)
  refine ⟨hmain.1, ?_⟩
  calc ((latticeInterBody (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β)
        (fun i => (M i : ℝ)) H).ncard : ℝ) ≤ #F := by exact_mod_cast hmain.2
    _ ≤ #P * Real.exp (R ^ 7) := hFcard

/-- **The level `H` and estimate (22.5) together**, as in the third paragraph of
Section 22.3: there is `e^{R⁵} ≤ H ≤ e^{2R⁵}` with `N_H = N_{H e^{2R³}}`, and for every such
`H` the set `Λ ∩ 𝒦` is finite with `|Λ ∩ 𝒦| ≤ n e^{R⁷}`. -/
theorem exists_level_ncard_latticeInterBody_le {P : Finset K} {S : Set K} {κ R : ℝ} {d : ℕ}
    (hP : P.Nonempty) (hd : finrank ℚ (IntermediateField.adjoin ℚ S) ≤ d)
    (hr : 2 * ((Fintype.card ι : ℝ) * d) ≤ R) (hR : 8 * (d : ℝ) ≤ R) (hκ : κ ≤ R ^ 4)
    (hK₀ : (#(P - P) : ℝ) ≤ Real.exp κ * #P)
    (hS : ∀ u ∈ S, u ≠ 0 ∧ rotHeight K u ≤ R ^ 2 ∧
      ∃ t : K, (#P : ℝ) * Real.exp (-R ^ 4) ≤ #(P ∩ P.image (fun x => u * x + t)))
    (β : ι → K) (M : ι → ℕ) (hB : prog β M ⊆ (P - P) + (P - P)) :
    ∃ H : ℝ, Real.exp (R ^ 5) ≤ H ∧ H ≤ Real.exp (2 * R ^ 5) ∧
      relSpan (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β)
          (fun i => (M i : ℝ)) H =
        relSpan (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β)
          (fun i => (M i : ℝ)) (H * Real.exp (2 * R ^ 3)) ∧
      (latticeInterBody (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β)
        (fun i => (M i : ℝ)) H).Finite ∧
      ((latticeInterBody (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β)
        (fun i => (M i : ℝ)) H).ncard : ℝ) ≤ #P * Real.exp (R ^ 7) := by
  have hn1 : 1 ≤ finrank ℚ (IntermediateField.adjoin ℚ S) :=
    Nat.succ_le_of_lt (finrank_pos (R := ℚ) (M := IntermediateField.adjoin ℚ S))
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast le_trans hn1 hd
  have hR8 : (8 : ℝ) ≤ R := by linarith
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hr0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hrR : 2 * (Fintype.card ι : ℝ) ≤ R ^ 2 := by
    have := mul_le_mul_of_nonneg_left hdR hr0
    nlinarith
  obtain ⟨H, hH1, hH2, hstable⟩ :=
    exists_stable_level (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β)
      (M := fun i => (M i : ℝ)) (fun i => Nat.cast_nonneg _) hR0 hrR
  exact ⟨H, hH1, hH2, hstable,
    ncard_latticeInterBody_le_explicit hP hd hr hR hκ hK₀ hS β M hB hH1 hH2 hstable⟩

end Explicit

end ArithmeticRigidity.AssertionB
