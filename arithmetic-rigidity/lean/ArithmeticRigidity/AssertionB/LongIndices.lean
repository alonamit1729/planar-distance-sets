/-
# Section 22.3 of Price's manuscript: the long indices

The last paragraph of Section 22.3 of Price, *Distinct distances in the plane*
(Hexagon 2612.03581v1), with `W_* = E^r / N_H`, `w_i = [e_i]` and `Λ = ∑_i 𝒪_E w_i` as in the
file `LatticeCount.lean`, reads:

> Call indices with `M_i ≥ e^{R⁸}` long. Let `W₀ ⊂ W_*` be the `E`-span of their images and
> let `ψ : W_* → W_*/W₀` be projection. […] We need two consequences of the cutoff for short
> indices.
> (1) In a suitable basis all `ψ(w_i)` have a common integer denominator `≤ e^{R¹⁰}`, and
>     cleared coordinates integral with conjugates bounded by `e^{R¹⁰}`. Indeed the quotient
>     is obtained on the short coordinates by factoring out the restrictions of the defining
>     relations to those coordinates. Extend a basis of these restrictions by standard vectors
>     and invert using determinants. The matrices have order at most `r` and entries bounded
>     by `H e^{R⁸}` at all embeddings. Use the absolute rational norm of a nonzero determinant
>     to clear its inverse.
> (2) For `Λ₀ = ∑_{i long} 𝒪_E w_i` there is a single integer `1 ≤ D₀ ≤ e^{R¹⁰}` with
>     `D₀ (Λ ∩ W₀) ⊆ Λ₀`. Indeed if `[x] ∈ W₀` with `x` integral then its short coordinates
>     are a combination of the restricted relations in the preceding basis. Clear the
>     coefficients using the same determinant, and subtract the matching combination of full
>     relations from `D₀ x`. The long coordinates remain integral, irrespective of their sizes.

Here the set of long indices is any set `Lg` of indices; the other indices are the short
ones.

* `wCls`, `longSpan`, `projLong`: the classes `w_i`, the space `W₀` and the projection `ψ`.
* `mk_mem_longSpan_iff`: `[x] ∈ W₀` exactly when `x` agrees on the short coordinates with an
  element of `N_H`; `mk_mem_longSpan_iff_restr`: exactly when the restriction of `x` to the
  short coordinates lies in the span of the restrictions of the defining relations. This is
  "the quotient is obtained on the short coordinates by factoring out the restrictions of the
  defining relations".
* `exists_cleared_basis_projLong`: the 2 consequences, with one integer `D` for both. If
  `H M_i ≤ B` for every short index `i`, with `B ≥ 1`, there are a set `I₀` of short indices
  and an integer `1 ≤ D ≤ (r! B^r)^d`, `d = [E : ℚ]`, such that the `ψ(w_l)`, `l ∈ I₀`, are a
  basis of `W_*/W₀`; `D ψ(w_i) = ∑_{l ∈ I₀} a_{il} ψ(w_l)` for every `i`, with `a_{il} ∈ 𝒪_E`
  whose conjugates are at most `(r! B^r)^d`; and for every `x ∈ 𝒪_E^r` with `[x] ∈ W₀` there
  is `y ∈ 𝒪_E^r`, zero at the short indices, with `D [x] = [y]`.
* `exists_cleared_basis_projLong_explicit`: the statement of the manuscript, with the bound
  `e^{R¹⁰}`, for `H ≤ e^{2R⁵}`, short widths at most `e^{R⁸}`, `2rd ≤ R` and `8d ≤ R`.
-/
import ArithmeticRigidity.AssertionB.Cramer
import ArithmeticRigidity.AssertionB.LatticeCount

open Finset Module NumberField

namespace ArithmeticRigidity.AssertionB

section LongIndices

variable {E K ι : Type*} [Field E] [AddCommGroup K] [Module E K]

/-- The restriction of a vector of `E^r` to the indices outside `Lg` (the short indices). -/
def restr (Lg : Set ι) : (ι → E) →ₗ[E] ({i // i ∉ Lg} → E) := LinearMap.funLeft E E Subtype.val

theorem restr_apply (Lg : Set ι) (x : ι → E) (i : {i // i ∉ Lg}) : restr Lg x i = x i := rfl

variable [DecidableEq ι]

theorem restr_single (Lg : Set ι) (l : {i // i ∉ Lg}) :
    restr Lg (Pi.single (l : ι) (1 : E)) = Pi.single l 1 := by
  funext i
  rw [restr_apply]
  by_cases h : i = l
  · subst h
    simp
  · have h' : (i : ι) ≠ (l : ι) := fun h' => h (Subtype.ext h')
    simp [h, h']

/-- The class `w_i = [e_i]` of the `i`-th standard vector in `W_* = E^r / N_H`. -/
def wCls (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (i : ι) : (ι → E) ⧸ relSpan α M H :=
  Submodule.Quotient.mk (Pi.single i 1)

/-- `W₀` of the manuscript: the `E`-span in `W_*` of the classes `w_i` of the long indices. -/
def longSpan (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (Lg : Set ι) :
    Submodule E ((ι → E) ⧸ relSpan α M H) :=
  Submodule.span E (wCls α M H '' Lg)

/-- The projection `ψ : W_* → W_* / W₀` of the manuscript. -/
def projLong (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (Lg : Set ι) :
    ((ι → E) ⧸ relSpan α M H) →ₗ[E] ((ι → E) ⧸ relSpan α M H) ⧸ longSpan α M H Lg :=
  (longSpan α M H Lg).mkQ

theorem wCls_mem_longSpan (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) {Lg : Set ι} {i : ι}
    (hi : i ∈ Lg) : wCls α M H i ∈ longSpan α M H Lg :=
  Submodule.subset_span ⟨i, hi, rfl⟩

theorem projLong_eq_zero_iff (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (Lg : Set ι)
    (z : (ι → E) ⧸ relSpan α M H) : projLong α M H Lg z = 0 ↔ z ∈ longSpan α M H Lg :=
  Submodule.Quotient.mk_eq_zero _

/-- "So `W₀ ≠ 0`, as its image has nonzero evaluation": if some long index `i` has
`φ(w_i) = α e_i ≠ 0`, then `W₀ ≠ 0`. -/
theorem longSpan_ne_bot (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) {Lg : Set ι} {i : ι}
    (hi : i ∈ Lg) (hα : α (Pi.single i 1) ≠ 0) : longSpan α M H Lg ≠ ⊥ := by
  intro h
  have h1 : wCls α M H i ∈ longSpan α M H Lg := wCls_mem_longSpan α M H hi
  rw [h, Submodule.mem_bot] at h1
  apply hα
  have h2 : evalQ α M H (wCls α M H i) = α (Pi.single i 1) := rfl
  rw [← h2, h1, map_zero]

variable [Fintype ι]

/-- The span of the standard vectors `e_i`, `i ∈ Lg`, consists of the vectors that vanish
outside `Lg`. -/
theorem mem_span_single_iff (Lg : Set ι) (x : ι → E) :
    x ∈ Submodule.span E ((fun i => (Pi.single i 1 : ι → E)) '' Lg) ↔ ∀ i, i ∉ Lg → x i = 0 := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      intro i hi
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      simp [hne]
    | zero =>
      intro i _
      rfl
    | add x y _ _ hx hy =>
      intro i hi
      simp [hx i hi, hy i hi]
    | smul a x _ hx =>
      intro i hi
      simp [hx i hi]
  · intro h
    have hx : x = ∑ i, x i • (Pi.single i 1 : ι → E) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ Lg
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [h i hi, zero_smul]
      exact Submodule.zero_mem _

/-- `[x] ∈ W₀` exactly when `x` agrees on the short coordinates with an element of `N_H`. -/
theorem mk_mem_longSpan_iff (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (Lg : Set ι)
    (x : ι → E) :
    (Submodule.Quotient.mk x : (ι → E) ⧸ relSpan α M H) ∈ longSpan α M H Lg ↔
      ∃ n ∈ relSpan α M H, ∀ i, i ∉ Lg → x i = n i := by
  have hmap : longSpan α M H Lg = Submodule.map (relSpan α M H).mkQ
      (Submodule.span E ((fun i => (Pi.single i 1 : ι → E)) '' Lg)) := by
    rw [Submodule.map_span, Set.image_image]
    rfl
  rw [hmap, Submodule.mem_map]
  constructor
  · rintro ⟨c, hc, hcx⟩
    rw [Submodule.mkQ_apply, Submodule.Quotient.eq] at hcx
    refine ⟨x - c, ?_, fun i hi => ?_⟩
    · have h := Submodule.neg_mem _ hcx
      rwa [neg_sub] at h
    · have h := (mem_span_single_iff Lg c).1 hc i hi
      simp [h]
  · rintro ⟨n, hn, hxn⟩
    refine ⟨x - n, (mem_span_single_iff Lg _).2 fun i hi => by simp [hxn i hi], ?_⟩
    rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
    have h : x - n - x = -n := by abel
    rw [h]
    exact Submodule.neg_mem _ hn

/-- `[x] ∈ W₀` exactly when the restriction of `x` to the short coordinates lies in the span
of the restrictions of the defining relations. -/
theorem mk_mem_longSpan_iff_restr (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (Lg : Set ι)
    (x : ι → E) :
    (Submodule.Quotient.mk x : (ι → E) ⧸ relSpan α M H) ∈ longSpan α M H Lg ↔
      restr Lg x ∈ Submodule.span E (restr Lg '' shortRelations α M H) := by
  rw [mk_mem_longSpan_iff, ← Submodule.map_span, Submodule.mem_map]
  constructor
  · rintro ⟨n, hn, h⟩
    exact ⟨n, hn, funext fun i => (h i i.2).symm⟩
  · rintro ⟨n, hn, h⟩
    exact ⟨n, hn, fun i hi => (congrFun h ⟨i, hi⟩).symm⟩

variable [NumberField E]

/-- **Section 22.3, the 2 consequences of the cutoff for short indices.** Let `Lg` be the set
of long indices and suppose `H M_i ≤ B` for every other index `i`, with `B ≥ 1`. There are a
set `I₀` of short indices and an integer `1 ≤ D ≤ (r! B^r)^d`, `d = [E : ℚ]`, such that
(1) the `ψ(w_l)`, `l ∈ I₀`, are a basis of `W_* / W₀`, and for every `i` one has
    `D ψ(w_i) = ∑_{l ∈ I₀} a_l ψ(w_l)` with `a_l ∈ 𝒪_E` whose conjugates are at most
    `(r! B^r)^d`;
(2) for every `x ∈ 𝒪_E^r` with `[x] ∈ W₀` there is `y ∈ 𝒪_E^r`, zero at the short indices,
    with `D [x] = [y]`; that is, `D (Λ ∩ W₀) ⊆ Λ₀`. -/
theorem exists_cleared_basis_projLong (α : (ι → E) →ₗ[E] K) {M : ι → ℝ} {H B : ℝ}
    (Lg : Set ι) (hB1 : 1 ≤ B) (hB : ∀ i, i ∉ Lg → H * M i ≤ B) :
    ∃ (I₀ : Finset ι) (D : ℕ), (∀ l ∈ I₀, l ∉ Lg) ∧ 1 ≤ D ∧
      (D : ℝ) ≤ ((Fintype.card ι).factorial * B ^ Fintype.card ι) ^ finrank ℚ E ∧
      LinearIndepOn E (fun l => projLong α M H Lg (wCls α M H l)) (I₀ : Set ι) ∧
      (∀ z, z ∈ Submodule.span E ((fun l => projLong α M H Lg (wCls α M H l)) '' (I₀ : Set ι))) ∧
      (∀ i, ∃ a : ι → E, (∀ l, IsIntegral ℤ (a l)) ∧
        (∀ l (σ : E →+* ℂ), ‖σ (a l)‖ ≤
          ((Fintype.card ι).factorial * B ^ Fintype.card ι) ^ finrank ℚ E) ∧
        (D : E) • projLong α M H Lg (wCls α M H i) =
          ∑ l ∈ I₀, a l • projLong α M H Lg (wCls α M H l)) ∧
      (∀ x : ι → E, (∀ i, IsIntegral ℤ (x i)) →
        (Submodule.Quotient.mk x : (ι → E) ⧸ relSpan α M H) ∈ longSpan α M H Lg →
        ∃ y : ι → E, (∀ i, IsIntegral ℤ (y i)) ∧ (∀ i, i ∉ Lg → y i = 0) ∧
          (D : E) • (Submodule.Quotient.mk x : (ι → E) ⧸ relSpan α M H) =
            Submodule.Quotient.mk y) := by
  classical
  set G : Set ({i // i ∉ Lg} → E) := restr Lg '' shortRelations α M H with hG
  have hGint : ∀ g ∈ G, ∀ i, IsIntegral ℤ (g i) := by
    rintro _ ⟨n, hn, rfl⟩ i
    exact (hn.2 i).1
  have hGB : ∀ g ∈ G, ∀ i (σ : E →+* ℂ), ‖σ (g i)‖ ≤ B := by
    rintro _ ⟨n, hn, rfl⟩ i σ
    exact ((hn.2 i).2 σ).trans (hB i i.2)
  obtain ⟨I₀, J₁, g, D, hgG, hD1, hDle, ha, hb, hc⟩ := exists_clearing_of_span hB1 hGint hGB
  set Bd : ℝ := ((Fintype.card ι).factorial * B ^ Fintype.card ι) ^ finrank ℚ E with hBd
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have hBd0 : 0 ≤ Bd := by positivity
  have hmono : (((Fintype.card {i // i ∉ Lg}).factorial : ℝ) *
      B ^ Fintype.card {i // i ∉ Lg}) ^ finrank ℚ E ≤ Bd := by
    have hcard : Fintype.card {i // i ∉ Lg} ≤ Fintype.card ι := Fintype.card_subtype_le _
    refine pow_le_pow_left₀ (by positivity) ?_ _
    refine mul_le_mul ?_ (pow_le_pow_right₀ hB1 hcard) (by positivity) (by positivity)
    exact_mod_cast Nat.factorial_le hcard
  -- the composite `E^r → W_* → W_* / W₀`
  set Ψ : (ι → E) →ₗ[E] ((ι → E) ⧸ relSpan α M H) ⧸ longSpan α M H Lg :=
    (projLong α M H Lg).comp (relSpan α M H).mkQ with hΨ
  have hΨw : ∀ i, projLong α M H Lg (wCls α M H i) = Ψ (Pi.single i 1) := fun i => rfl
  have hΨ0 : ∀ z : ι → E, Ψ z = 0 ↔ restr Lg z ∈ Submodule.span E G := fun z => by
    rw [← mk_mem_longSpan_iff_restr]
    exact projLong_eq_zero_iff α M H Lg _
  have hrestr : ∀ t : {i // i ∉ Lg} → E,
      restr Lg (∑ l ∈ I₀, t l • (Pi.single (l : ι) 1 : ι → E)) =
        ∑ l ∈ I₀, t l • (Pi.single l 1 : {i // i ∉ Lg} → E) := fun t => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, restr_single]
  have hcomb : ∀ t : {i // i ∉ Lg} → E,
      ∑ l ∈ I₀, t l • projLong α M H Lg (wCls α M H l) =
        Ψ (∑ l ∈ I₀, t l • (Pi.single (l : ι) 1 : ι → E)) := fun t => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, hΨw]
  let emb : {i // i ∉ Lg} ↪ ι := Function.Embedding.subtype _
  have hrepr : ∀ i, ∃ a : ι → E, (∀ l, IsIntegral ℤ (a l)) ∧
      (∀ l (σ : E →+* ℂ), ‖σ (a l)‖ ≤ Bd) ∧
      (D : E) • projLong α M H Lg (wCls α M H i) =
        ∑ l ∈ I₀.map emb, a l • projLong α M H Lg (wCls α M H l) := by
    intro i
    by_cases hi : i ∈ Lg
    · refine ⟨0, fun _ => isIntegral_zero, fun _ σ => ?_, ?_⟩
      · rw [Pi.zero_apply, map_zero, norm_zero]
        exact hBd0
      · rw [(projLong_eq_zero_iff α M H Lg _).2 (wCls_mem_longSpan α M H hi)]
        simp
    · obtain ⟨a, haint, haB, hmem⟩ := hb ⟨i, hi⟩
      refine ⟨fun l => if h : l ∉ Lg then a ⟨l, h⟩ else 0, fun l => ?_, fun l σ => ?_, ?_⟩
      · by_cases h : l ∉ Lg
        · simp only [dite_eq_left h]
          exact haint _
        · simp only [dite_eq_right h]
          exact isIntegral_zero
      · by_cases h : l ∉ Lg
        · simp only [dite_eq_left h]
          exact (haB _ σ).trans hmono
        · simp only [dite_eq_right h]
          rw [map_zero, norm_zero]
          exact hBd0
      · rw [Finset.sum_map]
        have h1 : ∑ l ∈ I₀, (if h : (emb l) ∉ Lg then a ⟨emb l, h⟩ else 0) •
            projLong α M H Lg (wCls α M H (emb l)) =
            ∑ l ∈ I₀, a l • projLong α M H Lg (wCls α M H l) :=
          Finset.sum_congr rfl fun l _ => by
            have hl : (emb l) ∉ Lg := l.2
            rw [dite_eq_left hl]
            rfl
        rw [h1, hcomb a, hΨw, ← map_smul, ← sub_eq_zero, ← map_sub, hΨ0, map_sub, map_smul,
          hrestr]
        have h3 : restr Lg (Pi.single i (1 : E)) = Pi.single (⟨i, hi⟩ : {i // i ∉ Lg}) 1 :=
          restr_single Lg ⟨i, hi⟩
        rw [h3]
        exact hmem
  refine ⟨I₀.map emb, D, ?_, hD1, hDle.trans hmono, ?_, ?_, hrepr, ?_⟩
  · intro l hl
    obtain ⟨l', _, rfl⟩ := Finset.mem_map.1 hl
    exact l'.2
  · -- independence
    rw [linearIndepOn_finset_iff]
    intro f hf l hl
    obtain ⟨l', hl', rfl⟩ := Finset.mem_map.1 hl
    rw [Finset.sum_map] at hf
    have h1 : ∑ l ∈ I₀, f (emb l) • projLong α M H Lg (wCls α M H (emb l)) =
        Ψ (∑ l ∈ I₀, f (emb l) • (Pi.single (l : ι) 1 : ι → E)) :=
      hcomb fun l => f (emb l)
    rw [h1, hΨ0, hrestr] at hf
    exact ha (fun l => f (emb l)) hf l' hl'
  · -- the `ψ(w_l)`, `l ∈ I₀`, span the quotient
    intro z
    obtain ⟨z', rfl⟩ := Submodule.mkQ_surjective (longSpan α M H Lg) z
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (relSpan α M H) z'
    have hx : x = ∑ i, x i • (Pi.single i 1 : ι → E) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have h1 : (longSpan α M H Lg).mkQ ((relSpan α M H).mkQ x) =
        ∑ i, x i • projLong α M H Lg (wCls α M H i) := by
      have h2 : (longSpan α M H Lg).mkQ ((relSpan α M H).mkQ x) = Ψ x := rfl
      rw [h2]
      conv_lhs => rw [hx]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hΨw]
    rw [h1]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    obtain ⟨a, _, _, hai⟩ := hrepr i
    have hD0 : (D : E) ≠ 0 := by
      have : D ≠ 0 := by omega
      exact_mod_cast this
    have h3 : projLong α M H Lg (wCls α M H i) =
        (D : E)⁻¹ • ∑ l ∈ I₀.map emb, a l • projLong α M H Lg (wCls α M H l) := by
      rw [← hai, smul_smul, inv_mul_cancel₀ hD0, one_smul]
    rw [h3]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨l, hl, rfl⟩
  · -- (2)
    intro x hx hmem
    have h1 : restr Lg x ∈ Submodule.span E G := (mk_mem_longSpan_iff_restr α M H Lg x).1 hmem
    obtain ⟨c, hcint, hceq⟩ := hc (restr Lg x) h1 fun i => hx i
    have hex : ∀ j ∈ J₁, ∃ n, n ∈ shortRelations α M H ∧ restr Lg n = g j := fun j hj =>
      hgG j hj
    choose! nf hnf using hex
    have hval : ∀ i, ((D : E) • x - ∑ j ∈ J₁, c j • nf j) i =
        (D : E) * x i - ∑ j ∈ J₁, c j * nf j i := fun i => by
      simp [Finset.sum_apply]
    refine ⟨(D : E) • x - ∑ j ∈ J₁, c j • nf j, fun i => ?_, fun i hi => ?_, ?_⟩
    · rw [hval]
      exact ((isIntegral_natCast D).mul (hx i)).sub
        (IsIntegral.sum _ fun j hj => (hcint j).mul (((hnf j hj).1).2 i).1)
    · rw [hval, sub_eq_zero]
      have h2 := congrFun hceq ⟨i, hi⟩
      have h4 : ∑ j ∈ J₁, c j * nf j i = ∑ j ∈ J₁, c j * g j ⟨i, hi⟩ :=
        Finset.sum_congr rfl fun j hj => by
          rw [← (hnf j hj).2]
          rfl
      rw [h4]
      simpa [Finset.sum_apply, restr_apply] using h2
    · rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      have h2 : (D : E) • x - ((D : E) • x - ∑ j ∈ J₁, c j • nf j) = ∑ j ∈ J₁, c j • nf j := by
        abel
      rw [h2]
      exact Submodule.sum_mem _ fun j hj =>
        Submodule.smul_mem _ _ (Submodule.subset_span (hnf j hj).1)

/-- The bound of Section 22.3 for the common denominator: `(r! B^r)^n ≤ e^{R¹⁰}` for
`B = e^{2R⁵ + R⁸}`, `n ≤ d`, `2rd ≤ R` and `8d ≤ R`. -/
theorem clearing_bound_le_exp {r n d : ℕ} {R : ℝ} (hn : n ≤ d) (hd1 : 1 ≤ d)
    (hr : 2 * ((r : ℝ) * d) ≤ R) (hR : 8 * (d : ℝ) ≤ R) :
    ((r.factorial : ℝ) * Real.exp (2 * R ^ 5 + R ^ 8) ^ r) ^ n ≤ Real.exp (R ^ 10) := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hR8 : (8 : ℝ) ≤ R := by linarith
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hrR : 2 * (r : ℝ) ≤ R := by
    have := mul_le_mul_of_nonneg_left hdR hr0
    linarith
  have hre : (r : ℝ) ≤ Real.exp r := by
    have := Real.add_one_le_exp (r : ℝ)
    linarith
  have hfact : (r.factorial : ℝ) ≤ Real.exp (r * r) := by
    have h1 : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
    have h2 : (r : ℝ) ^ r ≤ Real.exp r ^ r := pow_le_pow_left₀ hr0 hre r
    have h3 : Real.exp (r : ℝ) ^ r = Real.exp (r * r) := by rw [← Real.exp_natCast_mul]
    linarith
  have hbase : (r.factorial : ℝ) * Real.exp (2 * R ^ 5 + R ^ 8) ^ r ≤
      Real.exp (r * (r + 2 * R ^ 5 + R ^ 8)) := by
    have h3 : Real.exp (2 * R ^ 5 + R ^ 8) ^ r = Real.exp (r * (2 * R ^ 5 + R ^ 8)) := by
      rw [← Real.exp_natCast_mul]
    have h4 : Real.exp (r * (r + 2 * R ^ 5 + R ^ 8)) =
        Real.exp (r * r) * Real.exp (r * (2 * R ^ 5 + R ^ 8)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h3, h4]
    exact mul_le_mul_of_nonneg_right hfact (Real.exp_pos _).le
  have hone : 1 ≤ Real.exp (r * (r + 2 * R ^ 5 + R ^ 8)) := Real.one_le_exp (by positivity)
  have hexp : (d : ℝ) * (r * (r + 2 * R ^ 5 + R ^ 8)) ≤ R ^ 10 := by
    have hdr : (d : ℝ) * r ≤ R / 2 := by linarith [mul_comm (r : ℝ) (d : ℝ)]
    have hsum : (r : ℝ) + 2 * R ^ 5 + R ^ 8 ≤ R / 2 + 2 * R ^ 5 + R ^ 8 := by linarith
    have hpos : 0 ≤ (r : ℝ) + 2 * R ^ 5 + R ^ 8 := by positivity
    have h2 : R ^ 2 ≤ R ^ 9 := pow_le_pow_right₀ hR1 (by norm_num)
    have h6 : R ^ 6 ≤ R ^ 9 := pow_le_pow_right₀ hR1 (by norm_num)
    have h9 : 8 * R ^ 9 ≤ R ^ 10 := by
      have e : R ^ 10 = R * R ^ 9 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hR8 (by positivity)
    have h90 : (0 : ℝ) ≤ R ^ 9 := by positivity
    calc (d : ℝ) * (r * (r + 2 * R ^ 5 + R ^ 8)) = (d * r) * (r + 2 * R ^ 5 + R ^ 8) := by ring
      _ ≤ (R / 2) * (R / 2 + 2 * R ^ 5 + R ^ 8) := mul_le_mul hdr hsum hpos (by linarith)
      _ = R ^ 2 / 4 + R ^ 6 + R ^ 9 / 2 := by ring
      _ ≤ R ^ 10 := by linarith
  calc ((r.factorial : ℝ) * Real.exp (2 * R ^ 5 + R ^ 8) ^ r) ^ n
      ≤ Real.exp (r * (r + 2 * R ^ 5 + R ^ 8)) ^ n := pow_le_pow_left₀ (by positivity) hbase n
    _ ≤ Real.exp (r * (r + 2 * R ^ 5 + R ^ 8)) ^ d := pow_le_pow_right₀ hone hn
    _ = Real.exp (d * (r * (r + 2 * R ^ 5 + R ^ 8))) := by rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp (R ^ 10) := Real.exp_le_exp.2 hexp

/-- **Section 22.3, the 2 consequences with the bounds of the manuscript.** Let the indices
outside `Lg` have widths `M_i ≤ e^{R⁸}`, let `0 ≤ H ≤ e^{2R⁵}`, `[E : ℚ] ≤ d`, `2rd ≤ R` and
`8d ≤ R`. There are a set `I₀` of short indices and an integer `1 ≤ D ≤ e^{R¹⁰}` such that
(1) the `ψ(w_l)`, `l ∈ I₀`, are a basis of `W_* / W₀`, and for every `i` one has
    `D ψ(w_i) = ∑_{l ∈ I₀} a_l ψ(w_l)` with `a_l ∈ 𝒪_E` whose conjugates are at most
    `e^{R¹⁰}`;
(2) for every `x ∈ 𝒪_E^r` with `[x] ∈ W₀` there is `y ∈ 𝒪_E^r`, zero at the short indices,
    with `D [x] = [y]`. -/
theorem exists_cleared_basis_projLong_explicit (α : (ι → E) →ₗ[E] K) {M : ι → ℝ} {H R : ℝ}
    {d : ℕ} (Lg : Set ι) (hd : finrank ℚ E ≤ d) (hr : 2 * ((Fintype.card ι : ℝ) * d) ≤ R)
    (hR : 8 * (d : ℝ) ≤ R) (hH0 : 0 ≤ H) (hH : H ≤ Real.exp (2 * R ^ 5))
    (hshort : ∀ i, i ∉ Lg → M i ≤ Real.exp (R ^ 8)) :
    ∃ (I₀ : Finset ι) (D : ℕ), (∀ l ∈ I₀, l ∉ Lg) ∧ 1 ≤ D ∧ (D : ℝ) ≤ Real.exp (R ^ 10) ∧
      LinearIndepOn E (fun l => projLong α M H Lg (wCls α M H l)) (I₀ : Set ι) ∧
      (∀ z, z ∈ Submodule.span E ((fun l => projLong α M H Lg (wCls α M H l)) '' (I₀ : Set ι))) ∧
      (∀ i, ∃ a : ι → E, (∀ l, IsIntegral ℤ (a l)) ∧
        (∀ l (σ : E →+* ℂ), ‖σ (a l)‖ ≤ Real.exp (R ^ 10)) ∧
        (D : E) • projLong α M H Lg (wCls α M H i) =
          ∑ l ∈ I₀, a l • projLong α M H Lg (wCls α M H l)) ∧
      (∀ x : ι → E, (∀ i, IsIntegral ℤ (x i)) →
        (Submodule.Quotient.mk x : (ι → E) ⧸ relSpan α M H) ∈ longSpan α M H Lg →
        ∃ y : ι → E, (∀ i, IsIntegral ℤ (y i)) ∧ (∀ i, i ∉ Lg → y i = 0) ∧
          (D : E) • (Submodule.Quotient.mk x : (ι → E) ⧸ relSpan α M H) =
            Submodule.Quotient.mk y) := by
  have hd1 : 1 ≤ d := le_trans (Nat.succ_le_of_lt (finrank_pos (R := ℚ) (M := E))) hd
  have hR0 : (0 : ℝ) ≤ R := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hB1 : 1 ≤ Real.exp (2 * R ^ 5 + R ^ 8) := Real.one_le_exp (by positivity)
  have hB : ∀ i, i ∉ Lg → H * M i ≤ Real.exp (2 * R ^ 5 + R ^ 8) := fun i hi => by
    rw [Real.exp_add]
    rcases le_total 0 (M i) with hM | hM
    · exact mul_le_mul hH (hshort i hi) hM (Real.exp_pos _).le
    · exact (mul_nonpos_of_nonneg_of_nonpos hH0 hM).trans (by positivity)
  obtain ⟨I₀, D, h1, h2, h3, h4, h5, h6, h7⟩ := exists_cleared_basis_projLong α Lg hB1 hB
  have hbound := clearing_bound_le_exp (r := Fintype.card ι) hd hd1 hr hR
  refine ⟨I₀, D, h1, h2, h3.trans hbound, h4, h5, fun i => ?_, h7⟩
  obtain ⟨a, ha1, ha2, ha3⟩ := h6 i
  exact ⟨a, ha1, fun l σ => (ha2 l σ).trans hbound, ha3⟩

end LongIndices

end ArithmeticRigidity.AssertionB
