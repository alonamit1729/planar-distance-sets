/-
The parents and children of Section 11.1 of Price's manuscript (Hexagon 2612.03581v1) and the
parts of Section 11.3, which give the hypotheses of the child estimate (11.3).

"A depth `h` label on integral elements is reduction modulo `ϖ^h O`, `h ≥ 0`. Depth zero gives a
single label. Parents at depth `h` split into children at `h + 1`. Use componentwise depths for
tuples of coordinates, with labels in the product of additive groups of the indicated quotients.
[...] Between segments of `ρ, ρ′` of equal length the direct motion in these systems is affine with
diagonal unit linear part `G_g` [...] When using a label of the source, read the target at the
source depths, in the target's own affine system. Thus each motion gives a partial bijection on
those labels, irrespective of the target's own depth choices. The affine constants are integral
since at least one match exists." (Section 11.1)

"Indeed read parents on the target at the source depths. Within each pair of parents subtract
representatives, divide each coordinate by the corresponding power of the uniformizer and reduce
to first residues. Partition potential matches by target digit vector minus the prescribed
diagonal times source digit vector. Each part has fraction `≤ λ` by fixing the target point. Each
motion uses one part in a parent pair and has the partial bijection property. This proves
(11.3)." (Section 11.3)

Setting. A field `K` with an embedding `emb` into `ℂ`, finitely many coordinates `k`, each with a
valuation `v k` with values in `ℤᵐ⁰` (the place), a source coordinate `f k` and a target coordinate
`f' k` (the normalized coordinates of the 2 rectangles), and depths `h k`. Two points have the same
parent when all their coordinates agree to depth `h` (`SameDepth`: valuation of the difference at
most `exp(−h)`, `depthBound`), and the parent of `x` in a finite set `A` is its class
(`depthClass`). A motion acts on the coordinates by `f' k (g x) = μ k · f k x + τ k` with `μ k` a
unit, and the prescribed first-residue multipliers are units `μ₀ k` with `v (μ k − μ₀ k) < 1`.

The part of a pair `(x, y)` is the class of `f' y − f' y₀ − μ₀ (f x − f x₀)` modulo depth `h + 1`,
where `x₀` and `y₀` represent the parents of `x` and `y` (`partLabel`). Dividing by `ϖ^h` and
reducing to first residues identifies the elements of depth `h` modulo depth `h + 1` with the
residue field, so this is the manuscript's digit vector; no uniformizer is needed here.

Main declarations:
* `depthSubgroup`, `SameDepth`, `depthClass`, `classRep`: depths, parents and representatives.
* `sameDepth_map_iff`: **the partial bijection**: a motion with unit linear part keeps and
  reflects parents read at the source depths.
* `partLabel_eq_of_match`: **each motion uses one part in a parent pair**.
* `sameDepth_succ_of_partLabel_eq`, `card_part_le_depth`: **fixing the target point**, the points
  of a parent in one part lie in one child, so a part holds at most `λ` of its parent.
* `childEstimate_depths`: **estimate (11.3)** for points of `K`, with the constant of
  `childEstimate`; `comparisonEstimate_depths`: the comparisons between 2 rectangles at
  prescribed multipliers, (11.3) on both sides, as (12.3) uses it.
* `ncoord_direct`, `val_dslope`: in a number field, a direct motion between 2 rectangles with
  their own normalizations acts on the normalized coordinates by `f' (g x) = μ f x + τ`, and `μ`
  is a unit as soon as the motion maps one segment of the first rectangle onto one of the second
  (the cross-differences are units), as in Section 11.1.
-/
import ArithmeticRigidity.AssertionB.ChildEstimate
import ArithmeticRigidity.AssertionB.ResidueFields

open Finset NumberField IsDedekindDomain
open scoped WithZero

namespace ArithmeticRigidity.AssertionB

section Depths

variable {K : Type*} [Field K]

/-- The bound `exp(−h)` of depth `h`, in `ℤᵐ⁰`. -/
def depthBound (h : ℤ) : ℤᵐ⁰ := ((Multiplicative.ofAdd (-h) : Multiplicative ℤ) : ℤᵐ⁰)

theorem depthBound_zero : depthBound 0 = 1 := by
  simp [depthBound]

/-- A value below `1` is at most `exp(−1)`. -/
theorem le_depthBound_one {γ : ℤᵐ⁰} (hγ : γ < 1) : γ ≤ depthBound 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_le
  | coe a =>
    have ha : a < 1 := by
      rw [← WithZero.coe_one] at hγ
      exact WithZero.coe_lt_coe.1 hγ
    have h1 : Multiplicative.toAdd a < Multiplicative.toAdd (1 : Multiplicative ℤ) :=
      Multiplicative.toAdd_lt.2 ha
    rw [toAdd_one] at h1
    unfold depthBound
    refine WithZero.coe_le_coe.2 ?_
    rw [← ofAdd_toAdd a]
    exact Multiplicative.ofAdd_le.2 (by omega)

theorem depthBound_mul (h h' : ℤ) : depthBound h * depthBound h' = depthBound (h + h') := by
  unfold depthBound
  rw [← WithZero.coe_mul, ← ofAdd_add, neg_add]

/-- **One more depth**: a nonunit times an element of depth `h` has depth `h + 1`. -/
theorem val_mul_le_depth_succ (v : Valuation K ℤᵐ⁰) {w u : K} {h : ℤ} (hw : v w < 1)
    (hu : v u ≤ depthBound h) : v (w * u) ≤ depthBound (h + 1) := by
  rw [Valuation.map_mul, add_comm, ← depthBound_mul]
  exact mul_le_mul' (le_depthBound_one hw) hu

/-- The elements of depth `h`: valuation at most `exp(−h)`. -/
def depthSubgroup (v : Valuation K ℤᵐ⁰) (h : ℤ) : AddSubgroup K where
  carrier := {w | v w ≤ depthBound h}
  add_mem' ha hb := (v.map_add _ _).trans (max_le ha hb)
  zero_mem' := by
    show v 0 ≤ depthBound h
    rw [Valuation.map_zero]
    exact zero_le
  neg_mem' ha := by
    show v (-_) ≤ depthBound h
    rw [Valuation.map_neg]
    exact ha

theorem mem_depthSubgroup {v : Valuation K ℤᵐ⁰} {h : ℤ} {w : K} :
    w ∈ depthSubgroup v h ↔ v w ≤ depthBound h := Iff.rfl

variable {ν : Type*}

/-- `x` and `x'` have the same parent at the depths `h`: every coordinate of `x' − x` has
depth `h`. -/
def SameDepth (v : ν → Valuation K ℤᵐ⁰) (f : ν → K → K) (h : ν → ℤ) (x x' : K) : Prop :=
  ∀ k, v k (f k x' - f k x) ≤ depthBound (h k)

instance [Fintype ν] (v : ν → Valuation K ℤᵐ⁰) (f : ν → K → K) (h : ν → ℤ) (x x' : K) :
    Decidable (SameDepth v f h x x') :=
  inferInstanceAs (Decidable (∀ k, v k (f k x' - f k x) ≤ depthBound (h k)))

variable {v : ν → Valuation K ℤᵐ⁰} {f f' : ν → K → K} {h : ν → ℤ}

theorem sameDepth_refl (x : K) : SameDepth v f h x x := fun k => by
  rw [sub_self, Valuation.map_zero]
  exact zero_le

theorem sameDepth_symm {x x' : K} (hx : SameDepth v f h x x') : SameDepth v f h x' x := fun k => by
  rw [Valuation.map_sub_swap]
  exact hx k

theorem sameDepth_trans {x x' x'' : K} (h1 : SameDepth v f h x x') (h2 : SameDepth v f h x' x'') :
    SameDepth v f h x x'' := fun k => by
  have e : f k x'' - f k x = (f k x'' - f k x') + (f k x' - f k x) := by ring
  rw [e]
  exact ((v k).map_add _ _).trans (max_le (h2 k) (h1 k))

/-- A deeper agreement is an agreement. -/
theorem SameDepth.mono {h' : ν → ℤ} (hh : ∀ k, h k ≤ h' k) {x x' : K}
    (hx : SameDepth v f h' x x') : SameDepth v f h x x' := fun k => by
  refine (hx k).trans ?_
  unfold depthBound
  exact WithZero.coe_le_coe.2 (Multiplicative.ofAdd_le.2 (by linarith [hh k]))

/-- **The partial bijection**: if `f' (g x) = μ f x + τ` with `μ` a unit in every coordinate,
then `g x` and `g x'` agree to the depths `h` in the target coordinates exactly when `x` and `x'`
agree to them in the source coordinates. -/
theorem sameDepth_map_iff {μ τ : ν → K} {T : K → K} (hμ : ∀ k, v k (μ k) = 1) {x x' : K}
    (hx : ∀ k, f' k (T x) = μ k * f k x + τ k) (hx' : ∀ k, f' k (T x') = μ k * f k x' + τ k) :
    SameDepth v f' h (T x) (T x') ↔ SameDepth v f h x x' := by
  have e : ∀ k, v k (f' k (T x') - f' k (T x)) = v k (f k x' - f k x) := fun k => by
    rw [hx k, hx' k, show μ k * f k x' + τ k - (μ k * f k x + τ k) = μ k * (f k x' - f k x) by
      ring, Valuation.map_mul, hμ k, one_mul]
  unfold SameDepth
  simp only [e]

variable [Fintype ν]

/-- The parent of `x` in `A` at the depths `h`: the points of `A` with the same parent. -/
def depthClass (A : Finset K) (v : ν → Valuation K ℤᵐ⁰) (f : ν → K → K) (h : ν → ℤ) (x : K) :
    Finset K :=
  A.filter (SameDepth v f h x)

theorem mem_depthClass {A : Finset K} {x x' : K} :
    x' ∈ depthClass A v f h x ↔ x' ∈ A ∧ SameDepth v f h x x' := mem_filter

/-- Two points of `A` have the same parent exactly when they agree to the depths `h`. -/
theorem depthClass_eq_iff {A : Finset K} {x x' : K} (hx : x ∈ A) :
    depthClass A v f h x = depthClass A v f h x' ↔ SameDepth v f h x x' := by
  constructor
  · intro he
    have : x ∈ depthClass A v f h x' := he ▸ mem_depthClass.2 ⟨hx, sameDepth_refl x⟩
    exact sameDepth_symm (mem_depthClass.1 this).2
  · intro hs
    ext y
    simp only [mem_depthClass]
    exact ⟨fun ⟨hy, hxy⟩ => ⟨hy, sameDepth_trans (sameDepth_symm hs) hxy⟩,
      fun ⟨hy, hxy⟩ => ⟨hy, sameDepth_trans hs hxy⟩⟩

/-- A representative of a nonempty finite set. -/
noncomputable def classRep (s : Finset K) : K :=
  if hs : s.Nonempty then hs.choose else 0

theorem classRep_mem {s : Finset K} (hs : s.Nonempty) : classRep s ∈ s := by
  rw [classRep, dite_eq_left hs]
  exact hs.choose_spec

/-- The representative of the parent of `x` has the parent of `x`. -/
theorem sameDepth_classRep {A : Finset K} {x : K} (hx : x ∈ A) :
    SameDepth v f h x (classRep (depthClass A v f h x)) :=
  (mem_depthClass.1 (classRep_mem ⟨x, mem_depthClass.2 ⟨hx, sameDepth_refl x⟩⟩)).2

/-- **The part of a pair** `(x, y)` in the pair of their parents: in each coordinate, the class of
`f' y − f' y₀ − μ₀ (f x − f x₀)` modulo depth `h + 1`, with `x₀`, `y₀` the representatives of the
parents (the target read at the source depths). -/
noncomputable def partLabel (v : ν → Valuation K ℤᵐ⁰) (f f' : ν → K → K) (h : ν → ℤ)
    (μ₀ : ν → K) (A B : Finset K) (x y : K) : (k : ν) → K ⧸ depthSubgroup (v k) (h k + 1) :=
  fun k => ((f' k y - f' k (classRep (depthClass B v f' h y)) -
    μ₀ k * (f k x - f k (classRep (depthClass A v f h x))) : K) : K ⧸ depthSubgroup (v k) (h k + 1))

/-- **Each motion uses one part in a parent pair**: two matches of the motion from the same
parent have the same part, when the first residues of its multipliers are the prescribed ones. -/
theorem partLabel_eq_of_match (μ₀ : ν → K) {A B : Finset K} {μ τ : ν → K} {T : K → K}
    (hμ : ∀ k, v k (μ k) = 1) (hμμ₀ : ∀ k, v k (μ k - μ₀ k) < 1) {x x' : K} (hxA : x ∈ A)
    (hx : ∀ k, f' k (T x) = μ k * f k x + τ k) (hx' : ∀ k, f' k (T x') = μ k * f k x' + τ k)
    (hTx : T x ∈ B) (hxx' : SameDepth v f h x x') :
    partLabel v f f' h μ₀ A B x (T x) = partLabel v f f' h μ₀ A B x' (T x') := by
  have hp : depthClass A v f h x = depthClass A v f h x' := (depthClass_eq_iff hxA).2 hxx'
  have hp' : depthClass B v f' h (T x) = depthClass B v f' h (T x') :=
    (depthClass_eq_iff hTx).2 ((sameDepth_map_iff hμ hx hx').2 hxx')
  funext k
  unfold partLabel
  rw [← hp, ← hp', QuotientAddGroup.eq, mem_depthSubgroup]
  have e : -(f' k (T x) - f' k (classRep (depthClass B v f' h (T x))) -
      μ₀ k * (f k x - f k (classRep (depthClass A v f h x)))) +
      (f' k (T x') - f' k (classRep (depthClass B v f' h (T x))) -
      μ₀ k * (f k x' - f k (classRep (depthClass A v f h x)))) =
      (μ k - μ₀ k) * (f k x' - f k x) := by
    rw [hx k, hx' k]
    ring
  rw [e]
  exact val_mul_le_depth_succ (v k) (hμμ₀ k) (hxx' k)

/-- **Fixing the target point**: two points of one parent whose pairs with the same `y` lie in
the same part agree to one more depth, when the prescribed multipliers are units. -/
theorem sameDepth_succ_of_partLabel_eq (μ₀ : ν → K) (hμ₀ : ∀ k, v k (μ₀ k) = 1)
    {A B : Finset K} {x x' y : K} (hxA : x ∈ A) (hxx' : SameDepth v f h x x')
    (he : partLabel v f f' h μ₀ A B x y = partLabel v f f' h μ₀ A B x' y) :
    SameDepth v f (h + 1) x x' := by
  have hp : depthClass A v f h x = depthClass A v f h x' := (depthClass_eq_iff hxA).2 hxx'
  intro k
  have hk := congrFun he k
  unfold partLabel at hk
  rw [← hp, QuotientAddGroup.eq, mem_depthSubgroup] at hk
  have e : -(f' k y - f' k (classRep (depthClass B v f' h y)) -
      μ₀ k * (f k x - f k (classRep (depthClass A v f h x)))) +
      (f' k y - f' k (classRep (depthClass B v f' h y)) -
      μ₀ k * (f k x' - f k (classRep (depthClass A v f h x)))) =
      -(μ₀ k * (f k x' - f k x)) := by ring
  rw [e, Valuation.map_neg, Valuation.map_mul, hμ₀ k, one_mul] at hk
  exact hk

/-- **Each part has fraction `≤ λ` by fixing the target point**: if no child holds more than `λ`
of its parent, then for every target point `y` the points of a parent whose pair with `y` lies
in one part are at most `λ` of the parent. -/
theorem card_part_le_depth [DecidableEq K] (μ₀ : ν → K) (hμ₀ : ∀ k, v k (μ₀ k) = 1)
    {A B : Finset K} {lam : ℝ} (hlam : 0 ≤ lam)
    (hchild : ∀ x ∈ A, (#(depthClass A v f (h + 1) x) : ℝ) ≤ lam * #(depthClass A v f h x))
    (i : Finset K) (y : K) (c : (k : ν) → K ⧸ depthSubgroup (v k) (h k + 1))
    [DecidableEq ((k : ν) → K ⧸ depthSubgroup (v k) (h k + 1))] :
    (#(A.filter fun x => depthClass A v f h x = i ∧ partLabel v f f' h μ₀ A B x y = c) : ℝ) ≤
      lam * #(A.filter fun x => depthClass A v f h x = i) := by
  rcases (A.filter fun x => depthClass A v f h x = i ∧
    partLabel v f f' h μ₀ A B x y = c).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · rw [he, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hx₀A, hx₀i, hx₀c⟩ := mem_filter.1 hx₀
  have hsub : (A.filter fun x => depthClass A v f h x = i ∧
      partLabel v f f' h μ₀ A B x y = c) ⊆ depthClass A v f (h + 1) x₀ := by
    intro x hx
    obtain ⟨hxA, hxi, hxc⟩ := mem_filter.1 hx
    have hsd : SameDepth v f h x₀ x := (depthClass_eq_iff hx₀A).1 (hx₀i.trans hxi.symm)
    exact mem_depthClass.2 ⟨hxA, sameDepth_succ_of_partLabel_eq μ₀ hμ₀ hx₀A hsd
      (hx₀c.trans hxc.symm)⟩
  have hpar : (A.filter fun x => depthClass A v f h x = i) = depthClass A v f h x₀ := by
    ext x
    simp only [mem_filter, mem_depthClass]
    constructor
    · rintro ⟨hxA, hxi⟩
      exact ⟨hxA, (depthClass_eq_iff hx₀A).1 (hx₀i.trans hxi.symm)⟩
    · rintro ⟨hxA, hsd⟩
      exact ⟨hxA, ((depthClass_eq_iff hx₀A).2 hsd).symm.trans hx₀i⟩
  rw [hpar]
  exact (Nat.cast_le.2 (card_le_card hsub)).trans (hchild x₀ hx₀A)

end Depths

section Transport

variable {K : Type*} [Field K] [DecidableEq K]

/-- The matches of `g` from `A` into `B` do not change under an embedding of the field. -/
theorem card_filter_image_emb (emb : K →+* ℂ) (A B : Finset K) (u t : K) :
    #((A.image emb).filter fun z => emb u * z + emb t ∈ B.image emb) =
      #(A.filter fun x => u * x + t ∈ B) := by
  have hinj : Function.Injective emb := emb.injective
  have h : (A.image emb).filter (fun z => emb u * z + emb t ∈ B.image emb) =
      (A.filter fun x => u * x + t ∈ B).image emb := by
    ext w
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, y, hy, hyx⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      have : y = u * x + t := hinj (by rw [hyx, map_add, map_mul])
      rwa [← this]
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, u * x + t, hx', by rw [map_add, map_mul]⟩
  rw [h, card_image_of_injective _ hinj]

end Transport

/-- **Estimate (11.3) for points of a field** `K` embedded in `ℂ`, with the constant `C₀` of
`childEstimate`: the source side `A` has parents at the depths `h` in the coordinates `f`, at
most `K₀^{1/10}` of them occupied, and no child holds more than `λ` of its parent; every motion
`g = (u, t)` of the family is in the middle range and acts on the coordinates by
`f' (g x) = μ f x + τ` with unit multipliers of the prescribed first residues `μ₀`. Then
`∑_g l_g² ≤ C₀ n³ (L√λ + K₀^{−1/4})` for the matches `l_g` from `A` into `B`. -/
theorem childEstimate_depths.{u, w} : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {K : Type u} [Field K] [DecidableEq K] (emb : K →+* ℂ) {ν : Type w} [Fintype ν]
      (v : ν → Valuation K ℤᵐ⁰) (f f' : ν → K → K) (h : ν → ℤ) (μ₀ : ν → K)
      (_ : ∀ k, v k (μ₀ k) = 1) {P A B : Finset K} (_ : A ⊆ P) (_ : B ⊆ P) {lam K₀ : ℝ}
      (_ : 0 ≤ lam) (_ : (#(A.image (depthClass A v f h)) : ℝ) ≤ K₀ ^ (1 / 10 : ℝ))
      (_ : Real.log (2 * #P) ≤ K₀ ^ (1 / 100 : ℝ)) (_ : C₀ ≤ K₀)
      (_ : ∀ x ∈ A, (#(depthClass A v f (h + 1) x) : ℝ) ≤ lam * #(depthClass A v f h x))
      (G : Finset (K × K))
      (_ : ∀ g ∈ G, ‖emb g.1‖ = 1 ∧ K₀ ≤ #(matchSet P g.1 g.2) ∧
        (#(matchSet P g.1 g.2) : ℝ) ≤ #P / K₀)
      (_ : ∀ g ∈ G, ∃ μ τ : ν → K, ∀ k, v k (μ k) = 1 ∧ v k (μ k - μ₀ k) < 1 ∧
        ∀ x ∈ A, f' k (g.1 * x + g.2) = μ k * f k x + τ k),
      ∑ g ∈ G, (#(A.filter fun x => g.1 * x + g.2 ∈ B) : ℝ) ^ 2 ≤
        C₀ * #P ^ 3 * (Real.log (2 * #P) * Real.sqrt lam + K₀ ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C₀, hC₀, hCE⟩ := childEstimate.{u, u, max u w}
  refine ⟨C₀, hC₀, ?_⟩
  intro K _ _ emb ν _ v f f' h μ₀ hμ₀ P A B hA hB lam K₀ hlam hR hLK hK hchild G hG hmot
  classical
  have hinj : Function.Injective emb := emb.injective
  have hli : ∀ x, Function.invFun emb (emb x) = x := Function.leftInverse_invFun hinj
  have hP : #(P.image emb) = #P := card_image_of_injective _ hinj
  let embG : K × K → ℂ × ℂ := fun g => (emb g.1, emb g.2)
  have hembG : Function.Injective embG := fun g g' he =>
    Prod.ext (hinj (Prod.ext_iff.1 he).1) (hinj (Prod.ext_iff.1 he).2)
  -- a point of the image, and its motion
  have hpt : ∀ g : K × K, ∀ x : K, (embG g).1 * emb x + (embG g).2 = emb (g.1 * x + g.2) :=
    fun g x => by simp only [embG, map_add, map_mul]
  have hmemB : ∀ y : K, emb y ∈ B.image emb → y ∈ B := fun y hy => by
    obtain ⟨y', hy', he⟩ := mem_image.1 hy
    rwa [← hinj he]
  have key := hCE (Q := P.image emb) (A := A.image emb) (B := B.image emb)
    (image_subset_image hA) (image_subset_image hB)
    (fun z => depthClass A v f h (Function.invFun emb z))
    (fun z => depthClass B v f' h (Function.invFun emb z))
    (fun m => partLabel v f f' h μ₀ A B (Function.invFun emb m.1) (Function.invFun emb m.2))
    hlam ?_ (by rw [hP]; exact hLK) hK ?_ (G.image embG) ?_ ?_ ?_
  · rw [sum_image (fun g _ g' _ he => hembG he), hP] at key
    refine le_trans (le_of_eq ?_) key
    refine sum_congr rfl fun g _ => ?_
    rw [card_filter_image_emb emb A B g.1 g.2]
  · rw [image_image]
    refine le_of_eq_of_le ?_ hR
    congr 2
    exact image_congr fun x _ => by simp only [Function.comp_apply, hli]
  · intro i y hy c
    obtain ⟨y₀, -, rfl⟩ := mem_image.1 hy
    rw [filter_image, filter_image, card_image_of_injective _ hinj,
      card_image_of_injective _ hinj]
    simp only [hli]
    convert card_part_le_depth μ₀ hμ₀ hlam hchild i y₀ c
  · intro gc hgc
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hgc
    obtain ⟨hu, hlo, hhi⟩ := hG g hg
    refine ⟨hu, ?_, ?_⟩
    · rw [card_matchSet_image emb P g.1 g.2]
      exact hlo
    · rw [card_matchSet_image emb P g.1 g.2, hP]
      exact hhi
  · intro gc hgc z hz z' hz' hgz hgz'
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hgc
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    obtain ⟨x', hx', rfl⟩ := mem_image.1 hz'
    obtain ⟨μ, τ, hμτ⟩ := hmot g hg
    rw [hpt] at hgz hgz' ⊢
    rw [hpt]
    simp only [hli]
    rw [depthClass_eq_iff hx, depthClass_eq_iff (hmemB (g.1 * x + g.2) hgz)]
    exact (sameDepth_map_iff (T := fun x => g.1 * x + g.2) (f := f) (f' := f')
      (fun k => (hμτ k).1) (fun k => (hμτ k).2.2 x hx) (fun k => (hμτ k).2.2 x' hx')).symm
  · intro gc hgc z hz z' hz' hgz hgz' hpar
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hgc
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    obtain ⟨x', hx', rfl⟩ := mem_image.1 hz'
    obtain ⟨μ, τ, hμτ⟩ := hmot g hg
    rw [hpt] at hgz hgz' ⊢
    rw [hpt]
    simp only [hli] at hpar ⊢
    exact partLabel_eq_of_match (T := fun x => g.1 * x + g.2) (f := f) (f' := f') μ₀
      (fun k => (hμτ k).1) (fun k => (hμτ k).2.1) hx (fun k => (hμτ k).2.2 x hx)
      (fun k => (hμτ k).2.2 x' hx') (hmemB (g.1 * x + g.2) hgz) ((depthClass_eq_iff hx).1 hpar)

/-- **The comparisons at prescribed multipliers**, as in (12.3): (11.3) on both sides of a
rectangle `A × B` with parents at the same depths, and Cauchy–Schwarz. The comparisons with a
rectangle `A' × B'` number at most `C₀ n³ (L√λ + K₀^{−1/4})`. -/
theorem comparisonEstimate_depths.{u, w} : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {K : Type u} [Field K] [DecidableEq K] (emb : K →+* ℂ) {ν : Type w} [Fintype ν]
      (v : ν → Valuation K ℤᵐ⁰) (f f' : ν → K → K) (h : ν → ℤ) (μ₀ : ν → K)
      (_ : ∀ k, v k (μ₀ k) = 1) {P A B A' B' : Finset K} (_ : A ⊆ P) (_ : B ⊆ P) (_ : A' ⊆ P)
      (_ : B' ⊆ P) {lam K₀ : ℝ} (_ : 0 ≤ lam)
      (_ : (#(A.image (depthClass A v f h)) : ℝ) ≤ K₀ ^ (1 / 10 : ℝ))
      (_ : (#(B.image (depthClass B v f h)) : ℝ) ≤ K₀ ^ (1 / 10 : ℝ))
      (_ : Real.log (2 * #P) ≤ K₀ ^ (1 / 100 : ℝ)) (_ : C₀ ≤ K₀)
      (_ : ∀ x ∈ A, (#(depthClass A v f (h + 1) x) : ℝ) ≤ lam * #(depthClass A v f h x))
      (_ : ∀ x ∈ B, (#(depthClass B v f (h + 1) x) : ℝ) ≤ lam * #(depthClass B v f h x))
      (G : Finset (K × K))
      (_ : ∀ g ∈ G, ‖emb g.1‖ = 1 ∧ K₀ ≤ #(matchSet P g.1 g.2) ∧
        (#(matchSet P g.1 g.2) : ℝ) ≤ #P / K₀)
      (_ : ∀ g ∈ G, ∃ μ τ : ν → K, ∀ k, v k (μ k) = 1 ∧ v k (μ k - μ₀ k) < 1 ∧
        ∀ x ∈ A ∪ B, f' k (g.1 * x + g.2) = μ k * f k x + τ k),
      ∑ g ∈ G, (#(A.filter fun x => g.1 * x + g.2 ∈ A') : ℝ) *
          #(B.filter fun x => g.1 * x + g.2 ∈ B') ≤
        C₀ * #P ^ 3 * (Real.log (2 * #P) * Real.sqrt lam + K₀ ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C₀, hC₀, hCE⟩ := childEstimate_depths.{u, w}
  refine ⟨C₀, hC₀, ?_⟩
  intro K _ _ emb ν _ v f f' h μ₀ hμ₀ P A B A' B' hA hB hA' hB' lam K₀ hlam hRA hRB hLK hK
    hchA hchB G hG hmot
  have h1 := hCE emb v f f' h μ₀ hμ₀ hA hA' hlam hRA hLK hK hchA G hG fun g hg => by
    obtain ⟨μ, τ, hμτ⟩ := hmot g hg
    exact ⟨μ, τ, fun k => ⟨(hμτ k).1, (hμτ k).2.1,
      fun x hx => (hμτ k).2.2 x (mem_union_left _ hx)⟩⟩
  have h2 := hCE emb v f f' h μ₀ hμ₀ hB hB' hlam hRB hLK hK hchB G hG fun g hg => by
    obtain ⟨μ, τ, hμτ⟩ := hmot g hg
    exact ⟨μ, τ, fun k => ⟨(hμτ k).1, (hμτ k).2.1,
      fun x hx => (hμτ k).2.2 x (mem_union_right _ hx)⟩⟩
  have h := sum_mul_le_of_sum_sq_le G _ _ h1 h2
  have hX : 0 ≤ C₀ * #P ^ 3 * (Real.log (2 * #P) * Real.sqrt lam + K₀ ^ (-(1 / 4 : ℝ))) :=
    le_trans (sum_nonneg fun g _ => sq_nonneg _) h1
  rwa [Real.sqrt_mul_self hX] at h

section Direct

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z a' z' : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

omit [NumberField K] in
/-- **A direct motion between 2 normalizations**: `g = (u, t)` acts on the normalized
coordinates by `ncoord' (u x + t) = μ ncoord x + τ`, with `μ = σ_c(u) a/a'` and
`τ = (σ_c(u) z + σ_c(t) − z')/a'`. -/
theorem ncoord_direct {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} (ha : a 𝔭 c ≠ 0)
    (ha' : a' 𝔭 c ≠ 0) (g : K × K) (x : K) :
    ncoord hK a' z' 𝔭 c (g.1 * x + g.2) =
      coordHom hK c g.1 * a 𝔭 c / a' 𝔭 c * ncoord hK a z 𝔭 c x +
        (coordHom hK c g.1 * z 𝔭 c + coordHom hK c g.2 - z' 𝔭 c) / a' 𝔭 c := by
  unfold ncoord
  rw [map_add, map_mul]
  field_simp
  ring

/-- **The linear part is a unit**: if `g` maps a segment `(x, y)` with cross-difference of
valuation `v(a)` onto a segment with cross-difference of valuation `v(a')`, then
`v(σ_c(u) a/a') = 1`. -/
theorem val_dslope {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} (ha' : a' 𝔭 c ≠ 0) {g : K × K}
    {x y : K} (hxy : 𝔭.valuation K (coordHom hK c x - coordHom hK c y) = 𝔭.valuation K (a 𝔭 c))
    (hgxy : 𝔭.valuation K (coordHom hK c (g.1 * x + g.2) - coordHom hK c (g.1 * y + g.2)) =
      𝔭.valuation K (a' 𝔭 c)) :
    𝔭.valuation K (coordHom hK c g.1 * a 𝔭 c / a' 𝔭 c) = 1 := by
  have e : coordHom hK c (g.1 * x + g.2) - coordHom hK c (g.1 * y + g.2) =
      coordHom hK c g.1 * (coordHom hK c x - coordHom hK c y) := by
    rw [map_add, map_add, map_mul, map_mul]
    ring
  rw [e, Valuation.map_mul, hxy] at hgxy
  rw [map_div₀, Valuation.map_mul, hgxy]
  exact div_self ((Valuation.ne_zero_iff _).2 ha')

end Direct

end ArithmeticRigidity.AssertionB
