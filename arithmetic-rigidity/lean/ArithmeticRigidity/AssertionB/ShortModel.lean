/-
Section 19.3 of Price's manuscript (Hexagon 2612.03581v1), modeling a list and its products.

"Let `α₁, …, α_m` be any elements of `K`, including `1`, with `2 ≤ m ≤ 3L^ϵ + 10`. Write
`m′ = (d + 2)(m + 1)`, `N = ⌈e^{2L}⌉`, `h₀ = 100(H + log(2N))`, `G = exp(C(m′)^{10})` with a
sufficiently large absolute `C`. On `k^m` evaluate vectors by `∑ x_j α_j ∈ K`, and on `k^{m²}`
by `∑ x_{jl} α_j α_l`. In each kernel take the `k`-span of the relations with coefficients
integral in `k` of log size at most `h`, clearing integer `1`. There is some
`h = h₀ G^j`, `0 ≤ j ≤ m + m²` (19.4)
at which both spans are unchanged on increasing to `Gh`, by adding their dimensions. Let `E, F`
be the respective spaces modulo the spans at this `h`. Evaluation factors through them. In
particular any relation in the original lists with coefficients of common log size at most `Gh`
holds in the quotient, by clearing and (19.4)."

"Tensoring representatives and projecting induces a symmetric `k`-bilinear map
`M : E × E → F`. (19.6)
Tensoring any defining short relation with a coordinate vector, in either order, gives a
defining relation in products. Symmetry follows from exchange of factors. Denote the class of a
coordinate vector corresponding to `1` by `e`. Use bases in both spaces chosen among the original
coordinate vectors. Then coordinates of projected standard vectors, and all coefficients of `M`,
have log size `(m′)^{O(1)} h`. Indeed extend a short basis of each relation subspace by the
indicated coordinate vectors, and use cofactor inversion and the norm for denominators on
matrices of size at most `m²`."

Here `k` is any field and `K` any `k`-algebra; the vectors are functions `ι → k`, and the
products are indexed by `ι × ι`.

* `linEval α`, `prodEval α`: the two evaluations; `tens x y`: the tensor `x ⊗ y`.
* `relLin k α h`, `relProd k α h`: the spans of the relations with integral coefficients whose
  conjugates are at most `e^h` (clearing integer `1`).
* `exists_stable_pair`: **(19.4)**, both spans stable at a common `h = h₀ G^j`, `j ≤ m + m²`.
* `QuotCoords V B`: coordinates modulo a subspace `V`, with a basis of the quotient chosen
  among the standard vectors (indices `S`), a clearing integer `D ≤ B` and conjugates of the
  cleared coordinates of the standard vectors at most `B`. Here `E = k^ι / relLin` and
  `F = k^{ι × ι} / relProd`, and `M(e_i, e_j)` has the coordinates `π (e_{(i,j)})`.
* `exists_quotCoords`, `exists_quotCoords_relLin`, `exists_quotCoords_relProd`: such coordinates
  with `B = (s! e^{hs})^d` (`s` the number of coordinates, `d = [k : ℚ]`), by Cramer's rule and
  the norm (`exists_clearing_of_span`); `log B = O(d s (h + log s))`.
* `tens_mem_relProd`: tensoring a defining relation with any vector, in either order, gives a
  defining relation in products; `proj_tens`: so `M` is well defined.
* `prodEval_proj_tens`: evaluation takes `M` to multiplication.
* `proj_eq_zero_of_linEval`, `proj_eq_zero_of_prodEval`: **transfer of relations**, a relation
  of log size at most `h'` holds in the quotient when the span at `h'` is the span at `h`.
-/
import ArithmeticRigidity.AssertionB.Cramer

open Finset Module NumberField

namespace ArithmeticRigidity.AssertionB

section Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {ι : Type*} [Fintype ι]

/-- Evaluation `x ↦ ∑ x_i α_i` of coefficient vectors on the list `α`. -/
noncomputable def linEval (α : ι → K) : (ι → k) →ₗ[k] K := Fintype.linearCombination k α

/-- Evaluation `z ↦ ∑ z_{ij} α_i α_j` on the products of the list. -/
noncomputable def prodEval (α : ι → K) : (ι × ι → k) →ₗ[k] K :=
  Fintype.linearCombination k fun p => α p.1 * α p.2

/-- The tensor `x ⊗ y`, indexed by pairs. -/
def tens (x y : ι → k) : ι × ι → k := fun p => x p.1 * y p.2

variable (k) in
/-- The span `N_h` of the integral relations of log size at most `h` (clearing integer 1)
among the elements of the list. -/
noncomputable def relLin (α : ι → K) (h : ℝ) : Submodule k (ι → k) :=
  relSpan (linEval (k := k) α) (fun _ => 1) (Real.exp h)

variable (k) in
/-- The same for the products of the list. -/
noncomputable def relProd (α : ι → K) (h : ℝ) : Submodule k (ι × ι → k) :=
  relSpan (prodEval (k := k) α) (fun _ => 1) (Real.exp h)

theorem linEval_apply (α : ι → K) (x : ι → k) : linEval α x = ∑ i, x i • α i := rfl

theorem prodEval_apply (α : ι → K) (z : ι × ι → k) :
    prodEval α z = ∑ p, z p • (α p.1 * α p.2) := rfl

theorem prodEval_tens (α : ι → K) (x y : ι → k) :
    prodEval α (tens x y) = linEval α x * linEval α y := by
  rw [prodEval_apply, linEval_apply, linEval_apply, Finset.sum_mul_sum,
    ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [tens, Algebra.smul_def, map_mul]; ring

/-- **Section 19.3: a common stable level.** Along `h₀ G^j`, some `j ≤ m + m²` (with `m` the
length of the list) leaves both spans unchanged on passing from `h` to `G h`. -/
theorem exists_stable_pair (α : ι → K) {h₀ G : ℝ} (hh₀ : 0 ≤ h₀) (hG : 1 ≤ G) :
    ∃ j ≤ Fintype.card ι + Fintype.card ι ^ 2,
      relLin k α (h₀ * G ^ j) = relLin k α (h₀ * G ^ j * G) ∧
      relProd k α (h₀ * G ^ j) = relProd k α (h₀ * G ^ j * G) := by
  classical
  set W : ℕ → Submodule k ((ι → k) × (ι × ι → k)) := fun j =>
    (relLin k α (h₀ * G ^ j)).prod (relProd k α (h₀ * G ^ j))
  have hlev : Monotone fun j : ℕ => Real.exp (h₀ * G ^ j) := fun i j hij =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG hij) hh₀)
  have hW : Monotone W := fun i j hij =>
    Submodule.prod_mono (relSpan_mono _ (fun _ => zero_le_one) (hlev hij))
      (relSpan_mono _ (fun _ => zero_le_one) (hlev hij))
  obtain ⟨j, hj, hjeq⟩ := exists_eq_succ_of_monotone W hW ⊤ fun _ => le_top
  have hdim : finrank k (⊤ : Submodule k ((ι → k) × (ι × ι → k))) =
      Fintype.card ι + Fintype.card ι ^ 2 := by
    rw [finrank_top, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_prod, sq]
  refine ⟨j, by omega, ?_, ?_⟩
  · ext x
    have := congrArg (fun S => (x, (0 : ι × ι → k)) ∈ S) hjeq
    simpa [W, Submodule.mem_prod, pow_succ, mul_assoc] using this
  · ext z
    have := congrArg (fun S => ((0 : ι → k), z) ∈ S) hjeq
    simpa [W, Submodule.mem_prod, pow_succ, mul_assoc] using this

end Model

section Coords

variable {k : Type*} [Field k] {s : Type*} [DecidableEq s]

/-- **Coordinates modulo a subspace** `V` of `k^s`: the classes of the standard vectors `e_l`,
`l ∈ S`, form a basis of `k^s / V`, and `π x` is the coordinate vector of the class of `x` in
it (supported on `S`). The integer `D` clears the coordinates of all standard vectors, and
`B` bounds `D` and all conjugates of the cleared coordinates. -/
structure QuotCoords (V : Submodule k (s → k)) (B : ℝ) where
  /-- the indices of the basis -/
  S : Finset s
  /-- the coordinates -/
  π : (s → k) →ₗ[k] (s → k)
  supp : ∀ x, ∀ l ∉ S, π x l = 0
  sub_mem : ∀ x, x - π x ∈ V
  indep : ∀ y : s → k, (∀ l ∉ S, y l = 0) → y ∈ V → y = 0
  /-- the clearing integer -/
  D : ℕ
  one_le : 1 ≤ D
  D_le : (D : ℝ) ≤ B
  int : ∀ i l, IsIntegral ℤ ((D : k) * π (Pi.single i 1) l)
  bound : ∀ i l (σ : k →+* ℂ), ‖σ ((D : k) * π (Pi.single i 1) l)‖ ≤ B

namespace QuotCoords

variable {V : Submodule k (s → k)} {B : ℝ} (c : QuotCoords V B)

theorem map_eq_zero_of_mem {x : s → k} (hx : x ∈ V) : c.π x = 0 := by
  apply c.indep _ (c.supp x)
  have := V.sub_mem hx (c.sub_mem x)
  rwa [sub_sub_cancel] at this

theorem map_eq_zero_iff {x : s → k} : c.π x = 0 ↔ x ∈ V := by
  refine ⟨fun h => ?_, c.map_eq_zero_of_mem⟩
  have := c.sub_mem x
  rwa [h, sub_zero] at this

theorem map_of_supp {y : s → k} (hy : ∀ l ∉ c.S, y l = 0) : c.π y = y := by
  have h := c.indep (y - c.π y) (fun l hl => by simp [hy l hl, c.supp y l hl]) (c.sub_mem y)
  rw [sub_eq_zero] at h
  exact h.symm

theorem map_map (x : s → k) : c.π (c.π x) = c.π x := c.map_of_supp (c.supp x)

theorem map_eq_iff {x y : s → k} : c.π x = c.π y ↔ x - y ∈ V := by
  rw [← c.map_eq_zero_iff, map_sub, sub_eq_zero]

end QuotCoords

variable [Fintype s] [NumberField k]

/-- **Coordinates for a span of integral vectors** (the last paragraph of Section 19.3: extend a
short basis of the relation space by standard vectors and clear the inverse with the norm). If
`G` consists of integral vectors whose entries have conjugates at most `B ≥ 1`, then the span of
`G` has coordinates with clearing integer and bounds `(m! B^m)^d`, `m = |s|`, `d = [k : ℚ]`. -/
theorem exists_quotCoords {G : Set (s → k)} {B : ℝ} (hB1 : 1 ≤ B)
    (hGint : ∀ g ∈ G, ∀ i, IsIntegral ℤ (g i))
    (hGB : ∀ g ∈ G, ∀ i (σ : k →+* ℂ), ‖σ (g i)‖ ≤ B) :
    Nonempty (QuotCoords (Submodule.span k G)
      (((Fintype.card s).factorial * B ^ Fintype.card s) ^ finrank ℚ k)) := by
  obtain ⟨I₀, J₁, g, D, -, hD1, hDle, hindep, ha, -⟩ := exists_clearing_of_span hB1 hGint hGB
  choose a ha_int ha_bound ha_mem using ha
  set v : s → s → k := fun i l => if l ∈ I₀ then (D : k)⁻¹ * a i l else 0 with hv
  have hD0 : (D : k) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have hvsum : ∀ i, v i = (D : k)⁻¹ • ∑ l ∈ I₀, a i l • (Pi.single l 1 : s → k) := by
    intro i; ext l'
    simp only [hv, Pi.smul_apply, Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, smul_eq_mul]
  refine ⟨⟨I₀, Fintype.linearCombination k v, ?_, ?_, ?_, D, hD1, hDle, ?_, ?_⟩⟩
  · intro x l hl
    simp [Fintype.linearCombination_apply, hv, hl]
  · intro x
    have hx : x = ∑ i, x i • (Pi.single i 1 : s → k) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    have : x - Fintype.linearCombination k v x =
        ∑ i, x i • ((Pi.single i 1 : s → k) - v i) := by
      rw [Fintype.linearCombination_apply]
      simp_rw [smul_sub, Finset.sum_sub_distrib]
      rw [← hx]
    rw [this]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have h1 : (Pi.single i 1 : s → k) - v i = (D : k)⁻¹ • ((D : k) • (Pi.single i 1 : s → k) -
        ∑ l ∈ I₀, a i l • (Pi.single l 1 : s → k)) := by
      rw [hvsum i, smul_sub, smul_smul, inv_mul_cancel₀ hD0, one_smul]
    rw [h1]
    exact Submodule.smul_mem _ _ (ha_mem i)
  · intro y hy hyV
    have hy' : y = ∑ l ∈ I₀, y l • (Pi.single l 1 : s → k) := by
      ext l'
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · exact hy l' h
    have h0 := hindep y (hy' ▸ hyV)
    ext l
    by_cases hl : l ∈ I₀
    · exact h0 l hl
    · exact hy l hl
  · intro i l
    rw [Fintype.linearCombination_apply_single, one_smul]
    by_cases hl : l ∈ I₀
    · simp only [hv, hl, ite_true, ← mul_assoc, mul_inv_cancel₀ hD0, one_mul]
      exact ha_int i l
    · simp only [hv, hl, ite_false, mul_zero]
      exact isIntegral_zero
  · intro i l σ
    rw [Fintype.linearCombination_apply_single, one_smul]
    by_cases hl : l ∈ I₀
    · simp only [hv, hl, ite_true, ← mul_assoc, mul_inv_cancel₀ hD0, one_mul]
      exact ha_bound i l σ
    · simp only [hv, hl, ite_false, mul_zero, map_zero, norm_zero]
      positivity

end Coords

section Tensor

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {ι : Type*}

theorem tens_add_left (x x' y : ι → k) : tens (x + x') y = tens x y + tens x' y := by
  ext p; simp [tens, add_mul]

theorem tens_add_right (x y y' : ι → k) : tens x (y + y') = tens x y + tens x y' := by
  ext p; simp [tens, mul_add]

theorem tens_smul_left (c : k) (x y : ι → k) : tens (c • x) y = c • tens x y := by
  ext p; simp [tens, mul_assoc]

theorem tens_smul_right (c : k) (x y : ι → k) : tens x (c • y) = c • tens x y := by
  ext p; simp [tens, mul_left_comm]

theorem tens_sub_left (x x' y : ι → k) : tens (x - x') y = tens x y - tens x' y := by
  ext p; simp [tens, sub_mul]

theorem tens_sub_right (x y y' : ι → k) : tens x (y - y') = tens x y - tens x y' := by
  ext p; simp [tens, mul_sub]

theorem tens_zero_left (y : ι → k) : tens 0 y = 0 := by ext p; simp [tens]

theorem tens_zero_right (x : ι → k) : tens x 0 = 0 := by ext p; simp [tens]

variable [DecidableEq ι]

theorem tens_single_single (i j : ι) :
    tens (Pi.single i (1 : k)) (Pi.single j 1) = Pi.single (i, j) 1 := by
  ext ⟨a, b⟩
  simp only [tens, Pi.single_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

variable [Fintype ι]

theorem eq_sum_single (x : ι → k) : x = ∑ l, x l • (Pi.single l 1 : ι → k) := by
  ext l; simp [Finset.sum_apply, Pi.single_apply]

/-- A short relation tensored with a standard vector, in either order, is a short relation among
the products. -/
theorem tens_single_mem {α : ι → K} {H : ℝ} (hH : 0 ≤ H) {x : ι → k}
    (hx : x ∈ shortRelations (linEval α) (fun _ => 1) H) (l : ι) :
    tens x (Pi.single l 1) ∈ shortRelations (prodEval α) (fun _ => 1) H ∧
      tens (Pi.single l 1) x ∈ shortRelations (prodEval α) (fun _ => 1) H := by
  obtain ⟨hx0, hxb⟩ := hx
  have hev : linEval α x = 0 := hx0
  refine ⟨⟨?_, fun p => ⟨?_, fun σ => ?_⟩⟩, ⟨?_, fun p => ⟨?_, fun σ => ?_⟩⟩⟩
  · show prodEval α _ = 0
    rw [prodEval_tens, hev, zero_mul]
  · simp only [tens, Pi.single_apply]
    split_ifs
    · rw [mul_one]; exact (hxb p.1).1
    · rw [mul_zero]; exact isIntegral_zero
  · simp only [tens, Pi.single_apply]
    split_ifs
    · rw [mul_one]; exact (hxb p.1).2 σ
    · simpa using hH
  · show prodEval α _ = 0
    rw [prodEval_tens, hev, mul_zero]
  · simp only [tens, Pi.single_apply]
    split_ifs
    · rw [one_mul]; exact (hxb p.2).1
    · rw [zero_mul]; exact isIntegral_zero
  · simp only [tens, Pi.single_apply]
    split_ifs
    · rw [one_mul]; exact (hxb p.2).2 σ
    · simpa using hH

/-- **Section 19.3**: tensoring a defining relation with any vector, in either order, gives a
defining relation among the products. -/
theorem tens_mem_relProd {α : ι → K} {h : ℝ} {x y : ι → k} (hx : x ∈ relLin k α h) :
    tens x y ∈ relProd k α h ∧ tens y x ∈ relProd k α h := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    constructor
    · have key : tens x y = ∑ l, y l • tens x (Pi.single l 1) := by
        ext p; simp [tens, Finset.sum_apply, Pi.single_apply, mul_comm]
      rw [key]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
        (Submodule.subset_span (tens_single_mem (Real.exp_pos h).le hx l).1)
    · have key : tens y x = ∑ l, y l • tens (Pi.single l 1) x := by
        ext p; simp [tens, Finset.sum_apply, Pi.single_apply]
      rw [key]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
        (Submodule.subset_span (tens_single_mem (Real.exp_pos h).le hx l).2)
  | zero => rw [tens_zero_left, tens_zero_right]; exact ⟨zero_mem _, zero_mem _⟩
  | add x x' _ _ hx hx' =>
    rw [tens_add_left, tens_add_right]
    exact ⟨add_mem hx.1 hx'.1, add_mem hx.2 hx'.2⟩
  | smul c x _ hx =>
    rw [tens_smul_left, tens_smul_right]
    exact ⟨Submodule.smul_mem _ _ hx.1, Submodule.smul_mem _ _ hx.2⟩

variable {α : ι → K} {h B₁ B₂ : ℝ}

/-- The projection of a product only depends on the classes of the factors: the bilinear map
`M` of (19.6) is well defined. -/
theorem proj_tens (c₁ : QuotCoords (relLin k α h) B₁) (c₂ : QuotCoords (relProd k α h) B₂)
    (x y : ι → k) : c₂.π (tens x y) = c₂.π (tens (c₁.π x) (c₁.π y)) := by
  rw [c₂.map_eq_iff]
  have : tens x y - tens (c₁.π x) (c₁.π y) =
      tens (x - c₁.π x) y + tens (c₁.π x) (y - c₁.π y) := by
    rw [tens_sub_left, tens_sub_right]; abel
  rw [this]
  exact add_mem (tens_mem_relProd (c₁.sub_mem x)).1 (tens_mem_relProd (c₁.sub_mem y)).2

/-- Evaluation factors through the coordinates. -/
theorem linEval_proj (c₁ : QuotCoords (relLin k α h) B₁) (x : ι → k) :
    linEval α (c₁.π x) = linEval α x := by
  have := relSpan_le_ker _ _ _ (c₁.sub_mem x)
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
  exact this.symm

theorem prodEval_proj (c₂ : QuotCoords (relProd k α h) B₂) (z : ι × ι → k) :
    prodEval α (c₂.π z) = prodEval α z := by
  have := relSpan_le_ker _ _ _ (c₂.sub_mem z)
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
  exact this.symm

/-- **Evaluation takes the bilinear map to multiplication.** -/
theorem prodEval_proj_tens (c₂ : QuotCoords (relProd k α h) B₂) (x y : ι → k) :
    prodEval α (c₂.π (tens x y)) = linEval α x * linEval α y := by
  rw [prodEval_proj, prodEval_tens]

/-- **Transfer of relations** (Section 19.3): a relation among the products whose coefficients
become integral with conjugates at most `e^{h'}` after multiplication by some `N ≠ 0` holds in
`F`, if the span at `h'` is the span at `h`. -/
theorem proj_eq_zero_of_prodEval (c₂ : QuotCoords (relProd k α h) B₂) {h' : ℝ}
    (hstab : relProd k α h = relProd k α h') {z : ι × ι → k} (hz : prodEval α z = 0) {N : k}
    (hN : N ≠ 0) (hint : ∀ p, IsIntegral ℤ (N * z p))
    (hbd : ∀ p (σ : k →+* ℂ), ‖σ (N * z p)‖ ≤ Real.exp h') : c₂.π z = 0 := by
  have hmem : N • z ∈ relProd k α h := by
    rw [hstab]
    refine Submodule.subset_span ⟨?_, fun p => ⟨?_, fun σ => ?_⟩⟩
    · show prodEval α (N • z) = 0
      rw [map_smul, hz, smul_zero]
    · exact hint p
    · simpa using hbd p σ
  have := c₂.map_eq_zero_of_mem hmem
  rw [map_smul] at this
  exact (smul_eq_zero.1 this).resolve_left hN

theorem proj_eq_zero_of_linEval (c₁ : QuotCoords (relLin k α h) B₁) {h' : ℝ}
    (hstab : relLin k α h = relLin k α h') {x : ι → k} (hx : linEval α x = 0) {N : k}
    (hN : N ≠ 0) (hint : ∀ i, IsIntegral ℤ (N * x i))
    (hbd : ∀ i (σ : k →+* ℂ), ‖σ (N * x i)‖ ≤ Real.exp h') : c₁.π x = 0 := by
  have hmem : N • x ∈ relLin k α h := by
    rw [hstab]
    refine Submodule.subset_span ⟨?_, fun i => ⟨?_, fun σ => ?_⟩⟩
    · show linEval α (N • x) = 0
      rw [map_smul, hx, smul_zero]
    · exact hint i
    · simpa using hbd i σ
  have := c₁.map_eq_zero_of_mem hmem
  rw [map_smul] at this
  exact (smul_eq_zero.1 this).resolve_left hN

end Tensor

section RelCoords

variable {k K : Type*} [Field k] [NumberField k] [Field K] [Algebra k K] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- Coordinates modulo the span of the short relations among the list (`E` of the manuscript). -/
theorem exists_quotCoords_relLin (α : ι → K) {h : ℝ} (hh : 0 ≤ h) :
    Nonempty (QuotCoords (relLin k α h)
      (((Fintype.card ι).factorial * Real.exp h ^ Fintype.card ι) ^ finrank ℚ k)) :=
  exists_quotCoords (Real.one_le_exp hh) (fun _ hg i => (hg.2 i).1)
    (fun _ hg i σ => by simpa using (hg.2 i).2 σ)

/-- Coordinates modulo the span of the short relations among the products (`F`). -/
theorem exists_quotCoords_relProd (α : ι → K) {h : ℝ} (hh : 0 ≤ h) :
    Nonempty (QuotCoords (relProd k α h)
      (((Fintype.card ι ^ 2).factorial * Real.exp h ^ (Fintype.card ι ^ 2)) ^ finrank ℚ k)) := by
  have := exists_quotCoords (s := ι × ι)
    (G := shortRelations (prodEval (k := k) α) (fun _ => 1) (Real.exp h)) (Real.one_le_exp hh)
    (fun _ hg i => (hg.2 i).1) (fun _ hg i σ => by simpa using (hg.2 i).2 σ)
  rwa [Fintype.card_prod, ← sq] at this

end RelCoords

end ArithmeticRigidity.AssertionB
