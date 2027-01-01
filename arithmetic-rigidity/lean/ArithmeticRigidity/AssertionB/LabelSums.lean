/-
Section 11.4 of Price's manuscript (Hexagon 2612.03581v1): labels as elements of groups, and the
label sum of a segment read off a match of the swapped motion.

"A depth `h` label on integral elements is reduction modulo `ϖ^h O`, `h ≥ 0`. [...] Use
componentwise depths for tuples of coordinates, with labels in the product of additive groups of
the indicated quotients." (Section 11.1)

"Fix the rectangles and the in-order motion `g`. If `s` occurs in a surviving comparison, the
swapped motion has translation equal to the translation of `g` plus `G_g s` at the source depths.
For the swapped order, each of the `≥ rS^{−10D}` label pairs from the first side to the opposite
target side specifies `s`, by invertibility." (Section 11.4)

THIS FILE (Claude). A field `K`, coordinates `k` with valuations `v k` and coordinate maps `f k`,
depths `h k`:
* `mulDepth v h w`: multiplication by `w` on `K` modulo depth `h`, for `v w ≤ 1`.
* `labQ v f h x`: **the label of `x`** at the depths `h`, the classes of its coordinates `f k x`
  modulo depth `h k`: an element of the group `∏_k K/ϖ^{h k}`.
* `labQ_eq_iff`: two points have the same label exactly when they have the same parent
  (`SameDepth` of `DepthClasses.lean`); `labelPop_labQ`: so the populations of these labels are
  those of the depth classes.
* `labelBij_labQ`: a motion acting by `f′ (g x) = μ f x + τ` with unit `μ` gives a partial
  bijection of these labels.
* `pairSum v h μ τ (i, j) = μ⁻¹(j − τ) + i`, and `labQ_add_eq_pairSum`: if
  `f′ w′ = μ(f x + f y − f w) + τ`, then `ℓ x + ℓ y = pairSum μ τ (ℓ w, ℓ′ w′)`.
For points of a number field and the normalized coordinates at the places of a list `J`, both
coordinates at each place:
* `jlab hK J a z h`: the labels; `jlab_eq_iff_dlab`, `labelPop_jlab`: the same classes and
  populations as the depth labels `dlab` of `DepthLabels.lean`.
* `motSlope`, `motShift`: the multiplier `G_g` and the translation of a motion in these
  coordinates (`ncoord_direct`); `labelBij_jlab`.
* `motK_swap_apply`: the swapped motion of a comparison `((x, y), (x′, y′))` is
  `g′ w = g x + g y − g w`; `ncoord_swap`: so `ncoord′(g′ w) = G_g(ncoord x + ncoord y −
  ncoord w) + τ_g`, the manuscript's "translation of `g` plus `G_g s`".
* `jlab_add_eq_pairSum`: **the label pair of any match of the swapped motion determines the label
  sum of the source segment**: `ℓ x + ℓ y = pairSum G_g τ_g (ℓ w, ℓ′(g′ w))`, with `ℓ′` the
  target labels read at the source depths.
-/
import ArithmeticRigidity.AssertionB.DepthLabels

open Finset NumberField IsDedekindDomain
open scoped WithZero

namespace ArithmeticRigidity.AssertionB

section Groups

variable {K : Type*} [Field K]

/-- Multiplication by `w` with `v w ≤ 1` keeps the depth. -/
theorem mul_mem_depthSubgroup {v : Valuation K ℤᵐ⁰} {h : ℤ} {w y : K} (hw : v w ≤ 1)
    (hy : y ∈ depthSubgroup v h) : w * y ∈ depthSubgroup v h := by
  rw [mem_depthSubgroup, Valuation.map_mul]
  exact (mul_le_of_le_one_left' hw).trans hy

/-- **Multiplication by `w`** on `K` modulo depth `h`, for `v w ≤ 1` (and `0` otherwise). -/
noncomputable def mulDepth (v : Valuation K ℤᵐ⁰) (h : ℤ) (w : K) :
    K ⧸ depthSubgroup v h →+ K ⧸ depthSubgroup v h :=
  if hw : v w ≤ 1 then
    QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft w) fun _ hy => mul_mem_depthSubgroup hw hy
  else 0

theorem mulDepth_mk {v : Valuation K ℤᵐ⁰} {h : ℤ} {w : K} (hw : v w ≤ 1) (y : K) :
    mulDepth v h w (y : K ⧸ depthSubgroup v h) = ((w * y : K) : K ⧸ depthSubgroup v h) := by
  unfold mulDepth
  rw [dite_eq_left hw]
  rfl

variable {ν : Type*}

/-- **The label of `x` at the depths `h`** (Section 11.1): the classes of its coordinates `f k x`
modulo depth `h k`, an element of `∏_k K/ϖ^{h k}`. -/
def labQ (v : ν → Valuation K ℤᵐ⁰) (f : ν → K → K) (h : ν → ℤ) (x : K) :
    (k : ν) → K ⧸ depthSubgroup (v k) (h k) :=
  fun k => (f k x : K ⧸ depthSubgroup (v k) (h k))

variable {v : ν → Valuation K ℤᵐ⁰} {f f' : ν → K → K} {h : ν → ℤ}

/-- Two points have the same label exactly when they have the same parent. -/
theorem labQ_eq_iff {x x' : K} : labQ v f h x = labQ v f h x' ↔ SameDepth v f h x x' := by
  unfold labQ SameDepth
  rw [funext_iff]
  refine forall_congr' fun k => ?_
  rw [QuotientAddGroup.eq, mem_depthSubgroup, neg_add_eq_sub]

/-- The label sum specified by a label pair `(i, j)` of a match of the swapped motion, when the
in-order motion acts by `μ, τ`: `μ⁻¹(j − τ) + i` (Section 11.4: "by invertibility"). -/
noncomputable def pairSum (v : ν → Valuation K ℤᵐ⁰) (h : ν → ℤ) (μ τ : ν → K)
    (p : ((k : ν) → K ⧸ depthSubgroup (v k) (h k)) × ((k : ν) → K ⧸ depthSubgroup (v k) (h k))) :
    (k : ν) → K ⧸ depthSubgroup (v k) (h k) :=
  fun k => mulDepth (v k) (h k) (μ k)⁻¹ (p.2 k - (τ k : K ⧸ depthSubgroup (v k) (h k))) + p.1 k

/-- **The label sum from a label pair**: if `f′ w′ = μ(f x + f y − f w) + τ` with `μ` a unit in
every coordinate, then `ℓ x + ℓ y = pairSum μ τ (ℓ w, ℓ′ w′)`. -/
theorem labQ_add_eq_pairSum {μ τ : ν → K} (hμ : ∀ k, v k (μ k) = 1) {x y w w' : K}
    (hw : ∀ k, f' k w' = μ k * (f k x + f k y - f k w) + τ k) :
    labQ v f h x + labQ v f h y = pairSum v h μ τ (labQ v f h w, labQ v f' h w') := by
  funext k
  have hμ0 : μ k ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hμ k]; exact one_ne_zero)
  have hinv : v k (μ k)⁻¹ ≤ 1 := by rw [map_inv₀, hμ k, inv_one]
  simp only [pairSum, labQ, Pi.add_apply]
  rw [← QuotientAddGroup.mk_sub, mulDepth_mk hinv, ← QuotientAddGroup.mk_add,
    ← QuotientAddGroup.mk_add, hw k]
  congr 1
  field_simp
  ring

end Groups

section Points

variable {K : IntermediateField ℚ ℂ} {ν : Type*} {v : ν → Valuation K ℤᵐ⁰} {f f' : ν → K → K}
  {h : ν → ℤ}

/-- The populations of the labels are those of the depth classes. -/
theorem labelPop_labQ [Fintype ν] [DecidableEq K]
    [DecidableEq ((k : ν) → K ⧸ depthSubgroup (v k) (h k))] {A X : Finset K} (hX : X ⊆ A)
    (x : K) : labelPop X (labQ v f h) x = labelPop X (depthClass A v f h) x := by
  unfold labelPop
  congr 1
  refine filter_congr fun x' hx' => ?_
  rw [labQ_eq_iff, depthClass_eq_iff (hX hx')]

/-- **A unit linear part gives a partial bijection** of the labels. -/
theorem labelBij_labQ [DecidableEq ((k : ν) → K ⧸ depthSubgroup (v k) (h k))] {X W : Finset K}
    {g : K × K} {μ τ : ν → K} (hμ : ∀ k, v k (μ k) = 1)
    (hg : ∀ x ∈ X, ∀ k, f' k (g.1 * x + g.2) = μ k * f k x + τ k) :
    LabelBij X W (labQ v f h) (labQ v f' h) g := by
  intro x hx x' hx' _ _
  rw [labQ_eq_iff, labQ_eq_iff]
  exact (sameDepth_map_iff (T := fun x => g.1 * x + g.2) hμ (hg x hx) (hg x' hx')).symm

end Points

section Joint

variable {K : IntermediateField ℚ ℂ}

/-- **The swapped motion** of a comparison `((x, y), (x′, y′))`: `g′ w = g x + g y − g w`, where
`g x = x′` and `g y = y′`. -/
theorem motK_swap_apply {q : (K × K) × (K × K)} (hxy : q.1.1 ≠ q.1.2) (w : K) :
    (motK (q.1, q.2.swap)).1 * w + (motK (q.1, q.2.swap)).2 =
      ((motK q).1 * q.1.1 + (motK q).2) + ((motK q).1 * q.1.2 + (motK q).2) -
        ((motK q).1 * w + (motK q).2) := by
  rw [motK_apply_fst q, motK_apply_snd hxy]
  have e1 : (motK (q.1, q.2.swap)).1 = -(motK q).1 := by
    simp only [motK, Prod.fst_swap, Prod.snd_swap]
    rw [← neg_sub, neg_div]
  have e2 : (motK (q.1, q.2.swap)).2 = q.2.2 - (motK (q.1, q.2.swap)).1 * q.1.1 := by
    simp only [motK, Prod.fst_swap, Prod.snd_swap]
  have e3 : (motK q).2 = q.2.1 - (motK q).1 * q.1.1 := by
    simp only [motK]
  rw [e2, e1, e3]
  ring

variable [NumberField K] {hK : ConjStable K} {J : Finset (HeightOneSpectrum (𝓞 K))}
  {a z a' z' : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

/-- **The joint labels** of points of `K` in the normalizations `(a, z)` at the places of `J`,
both coordinates at each place, at the depths `h`. -/
noncomputable def jlab (hK : ConjStable K) (J : Finset (HeightOneSpectrum (𝓞 K)))
    (a z : HeightOneSpectrum (𝓞 K) → Fin 2 → K) (h : ↥J × Fin 2 → ℤ) (x : K) :
    (k : ↥J × Fin 2) → K ⧸ depthSubgroup (k.1.1.valuation K) (h k) :=
  fun k => (ncoord hK a z k.1.1 k.2 x : K ⧸ depthSubgroup (k.1.1.valuation K) (h k))

theorem jlab_eq_labQ (hK : ConjStable K) (J : Finset (HeightOneSpectrum (𝓞 K)))
    (a z : HeightOneSpectrum (𝓞 K) → Fin 2 → K) (h : ↥J × Fin 2 → ℤ) :
    jlab hK J a z h = labQ (fun k : ↥J × Fin 2 => k.1.1.valuation K)
      (fun k => ncoord hK a z k.1.1 k.2) h := rfl

/-- The joint labels have the classes of the depth labels. -/
theorem jlab_eq_iff_dlab {P : Finset K} {h : ↥J × Fin 2 → ℤ} {x x' : K} (hx : x ∈ P) :
    jlab hK J a z h x = jlab hK J a z h x' ↔ dlab hK P J a z h x = dlab hK P J a z h x' := by
  rw [jlab_eq_labQ, labQ_eq_iff, dlab_eq_iff hx]

/-- The joint labels have the populations of the depth labels. -/
theorem labelPop_jlab [DecidableEq K] {h : ↥J × Fin 2 → ℤ}
    [DecidableEq ((k : ↥J × Fin 2) → K ⧸ depthSubgroup (k.1.1.valuation K) (h k))]
    {P X : Finset K} (hX : X ⊆ P) (x : K) :
    labelPop X (jlab hK J a z h) x = labelPop X (dlab hK P J a z h) x := by
  rw [jlab_eq_labQ]
  exact labelPop_labQ hX x

/-- The multiplier `G_g` of the motion `g = (u, t)` between the normalizations `(a, z)` and
`(a′, z′)` in the coordinate `k = (𝔭, c)`: `σ_c(u) a/a′` (`ncoord_direct`). -/
noncomputable def motSlope (hK : ConjStable K) (a a' : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (g : K × K) (k : ↥J × Fin 2) : K :=
  coordHom hK k.2 g.1 * a k.1.1 k.2 / a' k.1.1 k.2

/-- The translation of the motion `g = (u, t)` in the coordinate `k = (𝔭, c)`:
`(σ_c(u) z + σ_c(t) − z′)/a′` (`ncoord_direct`). -/
noncomputable def motShift (hK : ConjStable K) (z a' z' : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (g : K × K) (k : ↥J × Fin 2) : K :=
  (coordHom hK k.2 g.1 * z k.1.1 k.2 + coordHom hK k.2 g.2 - z' k.1.1 k.2) / a' k.1.1 k.2

/-- **A unit multiplier gives a partial bijection** of the joint labels, the target read at the
source depths. -/
theorem labelBij_jlab {h : ↥J × Fin 2 → ℤ}
    [DecidableEq ((k : ↥J × Fin 2) → K ⧸ depthSubgroup (k.1.1.valuation K) (h k))]
    (ha : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0) (ha' : ∀ k : ↥J × Fin 2, a' k.1.1 k.2 ≠ 0)
    {X W : Finset K} {g : K × K}
    (hg : ∀ k : ↥J × Fin 2, k.1.1.valuation K (motSlope hK a a' g k) = 1) :
    LabelBij X W (jlab hK J a z h) (jlab hK J a' z' h) g := by
  rw [jlab_eq_labQ, jlab_eq_labQ]
  exact labelBij_labQ hg fun x _ k => ncoord_direct (z := z) (z' := z') (ha k) (ha' k) g x

omit [NumberField K] in
/-- The normalized coordinates respect the combinations `w₁ + w₂ − w₃`. -/
theorem ncoord_add_sub (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (w₁ w₂ w₃ : K) :
    ncoord hK a z 𝔭 c (w₁ + w₂ - w₃) =
      ncoord hK a z 𝔭 c w₁ + ncoord hK a z 𝔭 c w₂ - ncoord hK a z 𝔭 c w₃ := by
  unfold ncoord
  rw [map_sub, map_add]
  ring

omit [NumberField K] in
/-- **The translation of the swapped motion** (Section 11.4: "the swapped motion has translation
equal to the translation of `g` plus `G_g s` at the source depths"): in the normalized
coordinates, `ncoord′(g′ w) = G_g(ncoord x + ncoord y − ncoord w) + τ_g`. -/
theorem ncoord_swap {q : (K × K) × (K × K)} (hxy : q.1.1 ≠ q.1.2)
    {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} (ha : a 𝔭 c ≠ 0) (ha' : a' 𝔭 c ≠ 0) (w : K) :
    ncoord hK a' z' 𝔭 c ((motK (q.1, q.2.swap)).1 * w + (motK (q.1, q.2.swap)).2) =
      coordHom hK c (motK q).1 * a 𝔭 c / a' 𝔭 c *
          (ncoord hK a z 𝔭 c q.1.1 + ncoord hK a z 𝔭 c q.1.2 - ncoord hK a z 𝔭 c w) +
        (coordHom hK c (motK q).1 * z 𝔭 c + coordHom hK c (motK q).2 - z' 𝔭 c) / a' 𝔭 c := by
  rw [motK_swap_apply hxy, ncoord_add_sub, ncoord_direct (z := z) ha ha',
    ncoord_direct (z := z) ha ha', ncoord_direct (z := z) ha ha']
  ring

/-- **The label pair of a match of the swapped motion determines the label sum of the source
segment** (Section 11.4): for a comparison `q` from the segment `(x, y)` with unit multipliers,
and any `w`, `ℓ x + ℓ y = pairSum G_g τ_g (ℓ w, ℓ′(g′ w))`, where `g` and `g′` are the motions
of the two target orders and `ℓ′` reads the target at the source depths. -/
theorem jlab_add_eq_pairSum {q : (K × K) × (K × K)} (hxy : q.1.1 ≠ q.1.2)
    (ha : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0) (ha' : ∀ k : ↥J × Fin 2, a' k.1.1 k.2 ≠ 0)
    {h : ↥J × Fin 2 → ℤ}
    (hμ : ∀ k : ↥J × Fin 2, k.1.1.valuation K (motSlope hK a a' (motK q) k) = 1) (w : K) :
    jlab hK J a z h q.1.1 + jlab hK J a z h q.1.2 =
      pairSum (fun k : ↥J × Fin 2 => k.1.1.valuation K) h (motSlope hK a a' (motK q))
        (motShift hK z a' z' (motK q))
        (jlab hK J a z h w,
          jlab hK J a' z' h ((motK (q.1, q.2.swap)).1 * w + (motK (q.1, q.2.swap)).2)) := by
  rw [jlab_eq_labQ, jlab_eq_labQ]
  exact labQ_add_eq_pairSum hμ fun k => ncoord_swap hxy (ha k) (ha' k) w

end Joint

end ArithmeticRigidity.AssertionB
