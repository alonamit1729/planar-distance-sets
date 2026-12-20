/-
# Part IV, Proposition `nc:prop:F`, Step 4: Stone-Weierstrass on a coset space, finite nets
(abstract part)

Paper: `hexagon/part4.tex`, lines 2666-2680.

* `PFU.density`: `G` a topological group, `N` a subgroup with `G ⧸ N` compact; a family `ev ξ`
  of continuous right-`N`-invariant functions `G → ℂ`, closed under products and complex
  conjugation, containing `1`, and separating the cosets of `N`. Then every continuous
  right-`N`-invariant `h : G → ℂ` is a uniform limit of finite linear combinations of the `ev ξ`
  (Stone-Weierstrass, `ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints`,
  on the compact space `G ⧸ N`).
* `PFU.finite_net`: a jointly continuous family `F : Z → P → ℝ`, `Z` and `P` compact, has a
  finite `δ`-net for the supremum norm ("a compact subset of `C(Γ_nc)` is covered by finitely
  many balls").

No `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib

open Set

namespace ArithmeticRigidity
namespace PartIV
namespace PFU

section Net

variable {Z P : Type*} [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace P] [CompactSpace P]

/-- A jointly continuous family of functions on a compact space, parametrised by a compact
space, has a finite `δ`-net in the supremum norm. -/
theorem finite_net (F : Z → P → ℝ) (hF : Continuous fun q : Z × P => F q.1 q.2) {δ : ℝ}
    (hδ : 0 < δ) : ∃ T : Finset Z, ∀ z, ∃ t ∈ T, ∀ p, |F z p - F t p| ≤ δ := by
  set Φ : C(Z, C(P, ℝ)) := ContinuousMap.curry ⟨fun q : Z × P => F q.1 q.2, hF⟩ with hΦ
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun t : Z => {z | dist (Φ z) (Φ t) < δ})
    (fun t => isOpen_lt (Φ.continuous.dist continuous_const) continuous_const)
    (fun z _ => mem_iUnion.2 ⟨z, by simpa using hδ⟩)
  refine ⟨T, fun z => ?_⟩
  obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 (hT (mem_univ z))
  refine ⟨t, ht, fun p => ?_⟩
  have h1 : dist (Φ z p) (Φ t p) ≤ dist (Φ z) (Φ t) := ContinuousMap.dist_apply_le_dist p
  have h2 : dist (Φ z p) (Φ t p) = |F z p - F t p| := Real.dist_eq _ _
  rw [← h2]
  exact h1.trans (le_of_lt hzt)

end Net

section Density

variable {G X : Type*} [Group G] [TopologicalSpace G] (N : Subgroup G)

/-- A continuous right-`N`-invariant function on `G` as a continuous function on `G ⧸ N`. -/
def desc (f : G → ℂ) (hf : Continuous f) (hinv : ∀ γ, ∀ n ∈ N, f (γ * n) = f γ) : C(G ⧸ N, ℂ) where
  toFun y := Quotient.liftOn' y f (fun a b hab => by
    have h := hinv a (a⁻¹ * b) (QuotientGroup.leftRel_apply.1 hab)
    rw [mul_inv_cancel_left] at h
    exact h.symm)
  continuous_toFun := hf.quotient_liftOn' _

@[simp]
theorem desc_mk (f : G → ℂ) (hf : Continuous f) (hinv : ∀ γ, ∀ n ∈ N, f (γ * n) = f γ) (γ : G) :
    desc N f hf hinv (QuotientGroup.mk γ) = f γ := rfl

/-- **Stone-Weierstrass on `G ⧸ N`** for a family of "characters" `ev ξ`. -/
theorem density [CompactSpace (G ⧸ N)] (ev : X → G → ℂ) (hcont : ∀ ξ, Continuous (ev ξ))
    (hinv : ∀ ξ γ, ∀ n ∈ N, ev ξ (γ * n) = ev ξ γ)
    (hone : ∃ ξ, ∀ γ, ev ξ γ = 1)
    (hmul : ∀ ξ ξ', ∃ ξ'', ∀ γ, ev ξ'' γ = ev ξ γ * ev ξ' γ)
    (hconj : ∀ ξ, ∃ ξ', ∀ γ, ev ξ' γ = star (ev ξ γ))
    (hsep : ∀ γ γ', (∀ ξ, ev ξ γ = ev ξ γ') → γ⁻¹ * γ' ∈ N)
    (h : G → ℂ) (hh : Continuous h) (hhinv : ∀ γ, ∀ n ∈ N, h (γ * n) = h γ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ c : X →₀ ℂ, ∀ γ, ‖h γ - c.sum fun ξ a => a * ev ξ γ‖ ≤ δ := by
  classical
  set bar : X → C(G ⧸ N, ℂ) := fun ξ => desc N (ev ξ) (hcont ξ) (hinv ξ) with hbar
  have hext : ∀ {f g : C(G ⧸ N, ℂ)}, (∀ γ : G, f (QuotientGroup.mk γ) = g (QuotientGroup.mk γ)) →
      f = g := fun {f g} hfg => ContinuousMap.ext fun y => Quotient.inductionOn y hfg
  let S : Submonoid C(G ⧸ N, ℂ) :=
    { carrier := range bar
      mul_mem' := by
        rintro _ _ ⟨ξ, rfl⟩ ⟨ξ', rfl⟩
        obtain ⟨ξ'', h''⟩ := hmul ξ ξ'
        exact ⟨ξ'', hext fun γ => h'' γ⟩
      one_mem' := by
        obtain ⟨ξ, hξ⟩ := hone
        exact ⟨ξ, hext fun γ => hξ γ⟩ }
  have hspan : Subalgebra.toSubmodule (Algebra.adjoin ℂ (S : Set C(G ⧸ N, ℂ)))
      = Submodule.span ℂ (range bar) := by
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq]; rfl
  have hmem : ∀ a : C(G ⧸ N, ℂ), a ∈ Algebra.adjoin ℂ (S : Set C(G ⧸ N, ℂ)) ↔
      a ∈ Submodule.span ℂ (range bar) := fun a => by
    rw [← hspan]; rfl
  let A : StarSubalgebra ℂ C(G ⧸ N, ℂ) :=
    { Algebra.adjoin ℂ (S : Set C(G ⧸ N, ℂ)) with
      star_mem' := by
        intro a ha
        change a ∈ Algebra.adjoin ℂ (S : Set C(G ⧸ N, ℂ)) at ha
        change star a ∈ Algebra.adjoin ℂ (S : Set C(G ⧸ N, ℂ))
        rw [hmem] at ha ⊢
        induction ha using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨ξ, rfl⟩ := hx
          obtain ⟨ξ', hξ'⟩ := hconj ξ
          exact Submodule.subset_span ⟨ξ', hext fun γ => hξ' γ⟩
        | zero => simp
        | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
        | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx }
  have hA : A.SeparatesPoints := by
    intro y y' hyy'
    induction y using Quotient.inductionOn with | _ γ => ?_
    induction y' using Quotient.inductionOn with | _ γ' => ?_
    have hnot : ¬ ∀ ξ, ev ξ γ = ev ξ γ' := fun hall =>
      hyy' (Quotient.sound' (QuotientGroup.leftRel_apply.2 (hsep γ γ' hall)))
    push Not at hnot
    obtain ⟨ξ, hξ⟩ := hnot
    refine ⟨bar ξ, ⟨bar ξ, ?_, rfl⟩, hξ⟩
    exact (hmem _).2 (Submodule.subset_span ⟨ξ, rfl⟩)
  have hdense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA
  have hmemcl : desc N h hh hhinv ∈ closure (A : Set C(G ⧸ N, ℂ)) := by
    have : desc N h hh hhinv ∈ A.topologicalClosure := by rw [hdense]; trivial
    exact this
  obtain ⟨a, haA, hda⟩ := Metric.mem_closure_iff.1 hmemcl δ hδ
  have haS : a ∈ Submodule.span ℂ (range bar) := (hmem a).1 haA
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 haS
  refine ⟨c, fun γ => ?_⟩
  have h1 := ContinuousMap.dist_apply_le_dist (f := desc N h hh hhinv)
    (g := c.sum fun i a => a • bar i) (QuotientGroup.mk γ)
  rw [dist_eq_norm] at h1
  have h2 : (c.sum fun i a => a • bar i) (QuotientGroup.mk γ) = c.sum fun ξ a => a * ev ξ γ := by
    simp only [Finsupp.sum, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, hbar, desc_mk]
  rw [h2, desc_mk] at h1
  exact h1.trans hda.le

end Density

end PFU
end PartIV
end ArithmeticRigidity
