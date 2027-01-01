/-
The omission of light parents in Section 12.1 of Price's manuscript (Hexagon 2612.03581v1), and
the child fractions that (11.6) and (12.2) give on the retained parents.

"For any selection to be tested, omit on each side of the rectangle parents with mass less than
`S^{−E}/|π₋X|`, with `E` a sufficiently large constant depending only on `C`. By the size
comparison of §11.5 this loses `o(1)` of each side even over all sublists. For this test use the
larger sets with its own omissions alone. On them every child fraction in a retained parent on
either side is at most `S^{O_C(1)}/N`, by (11.6) and (12.2). No omission depends on `s`."
(Section 12.1)

THIS FILE (Claude).
* `parCount A ℓ πc πp`, `parPop A ℓ πc πp x`: the number of parents `|π₋ℓ(A)|` and the
  population of the parent of `x`; `keepPar A ℓ πc πp θ Np`: **the retained parents**, those with
  at least `θ|A|/Np` points.
* `card_sdiff_keepPar_le`: **the loss** of the omission is at most `θ|A| |π₋ℓ(A)|/Np`;
  `keepPar_filter_par`: a retained parent is retained whole.
* `card_child_mul_le`: **the child fraction in a retained parent**, from the populations of the
  labels (at most `M` points each) and a fiber bound `|fiber of π₊| · D ≤ F` (as in (11.6)):
  `child · θ|A|D ≤ M F Np · parent`.
* `childHom_jlab_eq_iff`, `parentHom_childHom_jlab_eq_iff`: for points of a number field, the
  children and parents of their joint labels are the classes `SameDepth` of Section 11.1 at the
  child and parent depths of the tested coordinates; `depthClass_child_eq`,
  `depthClass_parent_eq`, `card_image_depthClass_le`.
-/
import ArithmeticRigidity.AssertionB.DigitMaps

open Finset NumberField IsDedekindDomain
open scoped WithZero Pointwise

namespace ArithmeticRigidity.AssertionB

section Omissions

variable {α G H H' : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup H] [DecidableEq H]
  [AddCommGroup H'] [DecidableEq H']

/-- The number of parents `|π₋X|` of the label set `X = ℓ(A)`. -/
def parCount (A : Finset α) (ℓ : α → G) (πc : G →+ H) (πp : H →+ H') : ℕ :=
  #(((A.image ℓ).image πc).image πp)

/-- The population of the parent of `x` in `A`. -/
def parPop (A : Finset α) (ℓ : α → G) (πc : G →+ H) (πp : H →+ H') (x : α) : ℕ :=
  #(A.filter fun x' => πp (πc (ℓ x)) = πp (πc (ℓ x')))

/-- **The retained parents** (Section 12.1: "omit on each side of the rectangle parents with
mass less than `S^{−E}/|π₋X|`"): the points of `A` whose parent has at least `θ|A|/Np` points. -/
noncomputable def keepPar (A : Finset α) (ℓ : α → G) (πc : G →+ H) (πp : H →+ H') (θ : ℝ)
    (Np : ℝ) : Finset α :=
  A.filter fun x => θ * #A ≤ (parPop A ℓ πc πp x : ℝ) * Np

variable {A : Finset α} {ℓ : α → G} {πc : G →+ H} {πp : H →+ H'} {θ Np : ℝ}

omit [DecidableEq G] [DecidableEq H] in
theorem keepPar_subset : keepPar A ℓ πc πp θ Np ⊆ A := filter_subset _ _

omit [DecidableEq G] [DecidableEq H] in
theorem mem_keepPar {x : α} :
    x ∈ keepPar A ℓ πc πp θ Np ↔ x ∈ A ∧ θ * #A ≤ (parPop A ℓ πc πp x : ℝ) * Np :=
  mem_filter

omit [DecidableEq G] [DecidableEq H] in
theorem parPop_eq_of_par {x x' : α} (h : πp (πc (ℓ x)) = πp (πc (ℓ x'))) :
    parPop A ℓ πc πp x' = parPop A ℓ πc πp x := by
  unfold parPop
  rw [h]

omit [DecidableEq G] [DecidableEq H] in
/-- **A retained parent is retained whole.** -/
theorem keepPar_filter_par {x : α} (hx : x ∈ keepPar A ℓ πc πp θ Np) :
    (keepPar A ℓ πc πp θ Np).filter (fun x' => πp (πc (ℓ x)) = πp (πc (ℓ x'))) =
      A.filter fun x' => πp (πc (ℓ x)) = πp (πc (ℓ x')) := by
  ext x'
  simp only [mem_filter, mem_keepPar]
  constructor
  · rintro ⟨⟨hx', -⟩, he⟩
    exact ⟨hx', he⟩
  · rintro ⟨hx', he⟩
    refine ⟨⟨hx', ?_⟩, he⟩
    rw [parPop_eq_of_par he]
    exact (mem_keepPar.1 hx).2

/-- The parent label of a point lies among the parents. -/
theorem par_mem_parents {x : α} (hx : x ∈ A) :
    πp (πc (ℓ x)) ∈ ((A.image ℓ).image πc).image πp :=
  mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ hx))

/-- **The loss of the omission** (Section 12.1: "this loses `o(1)` of each side"): the points of
light parents number at most `θ|A| · |π₋ℓ(A)|/Np`. -/
theorem card_sdiff_keepPar_le [DecidableEq α] (hθ : 0 ≤ θ) (hNp : 0 < Np) :
    (#(A \ keepPar A ℓ πc πp θ Np) : ℝ) * Np ≤ θ * #A * parCount A ℓ πc πp := by
  classical
  obtain ⟨Par, hPar⟩ : ∃ Par, Par = ((A.image ℓ).image πc).image πp := ⟨_, rfl⟩
  have hfib : ∀ c ∈ Par, (#((A \ keepPar A ℓ πc πp θ Np).filter
      fun x => πp (πc (ℓ x)) = c) : ℝ) * Np ≤ θ * #A := by
    intro c _
    rcases ((A \ keepPar A ℓ πc πp θ Np).filter fun x => πp (πc (ℓ x)) = c).eq_empty_or_nonempty
      with he | ⟨x, hx⟩
    · rw [he, card_empty, Nat.cast_zero, zero_mul]
      positivity
    · obtain ⟨hxd, hxc⟩ := mem_filter.1 hx
      obtain ⟨hxA, hxk⟩ := mem_sdiff.1 hxd
      have hlight : (parPop A ℓ πc πp x : ℝ) * Np < θ * #A := by
        by_contra hcon
        push Not at hcon
        exact hxk (mem_keepPar.2 ⟨hxA, hcon⟩)
      have hsub : ((A \ keepPar A ℓ πc πp θ Np).filter fun x' => πp (πc (ℓ x')) = c) ⊆
          A.filter fun x' => πp (πc (ℓ x)) = πp (πc (ℓ x')) := by
        intro y hy
        obtain ⟨hyd, hyc⟩ := mem_filter.1 hy
        exact mem_filter.2 ⟨(mem_sdiff.1 hyd).1, hxc.trans hyc.symm⟩
      have h1 : (#((A \ keepPar A ℓ πc πp θ Np).filter fun x' => πp (πc (ℓ x')) = c) : ℝ) ≤
          parPop A ℓ πc πp x := by
        exact_mod_cast card_le_card hsub
      have h2 := mul_le_mul_of_nonneg_right h1 hNp.le
      linarith
  have hmaps : ∀ x ∈ A \ keepPar A ℓ πc πp θ Np, πp (πc (ℓ x)) ∈ Par := fun x hx => by
    rw [hPar]
    exact par_mem_parents (mem_sdiff.1 hx).1
  calc (#(A \ keepPar A ℓ πc πp θ Np) : ℝ) * Np
      = ∑ c ∈ Par, (#((A \ keepPar A ℓ πc πp θ Np).filter
          fun x => πp (πc (ℓ x)) = c) : ℝ) * Np := by
        rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum, sum_mul]
    _ ≤ ∑ _c ∈ Par, θ * #A := sum_le_sum hfib
    _ = θ * #A * parCount A ℓ πc πp := by
        rw [sum_const, nsmul_eq_mul, hPar, parCount]
        ring

/-- The points of `A` with the child `t` are at most `M` times the labels in the fiber of `π₊`
over `t` when every label has at most `M` points. -/
theorem card_child_le_fiber {M : ℝ}
    (hmass : ∀ x ∈ A, (#(A.filter fun x' => ℓ x' = ℓ x) : ℝ) ≤ M) (t : H) :
    (#(A.filter fun x' => t = πc (ℓ x')) : ℝ) ≤
      #((A.image ℓ).filter fun w => πc w = t) * M := by
  have himg : (A.filter fun x' => t = πc (ℓ x')).image ℓ =
      (A.image ℓ).filter fun w => πc w = t := by
    ext w
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨y, ⟨hy, hyt⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hyt.symm⟩
    · rintro ⟨⟨y, hy, rfl⟩, hyt⟩
      exact ⟨y, ⟨hy, hyt.symm⟩, rfl⟩
  rcases (A.filter fun x' => t = πc (ℓ x')).eq_empty_or_nonempty with he | ⟨y₀, hy₀⟩
  · rw [← himg, he]
    simp
  · have h := card_le_card_image_mul (A.filter fun x' => t = πc (ℓ x')) ℓ (M := M)
      fun b hb => by
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
        have hsub : ((A.filter fun x' => t = πc (ℓ x')).filter fun a => ℓ a = ℓ y) ⊆
            A.filter fun x' => ℓ x' = ℓ y := fun a ha => by
          obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
          exact mem_filter.2 ⟨(mem_filter.1 ha1).1, ha2⟩
        exact le_trans (by exact_mod_cast card_le_card hsub) (hmass y (mem_filter.1 hy).1)
    rwa [himg] at h

/-- **The child fraction in a retained parent** (Section 12.1: "On them every child fraction in a
retained parent on either side is at most `S^{O_C(1)}/N`, by (11.6) and (12.2)"): if every label
has at most `M` points and every fiber of `π₊` on the labels satisfies `|fiber| · D ≤ F`, then in
a retained parent `child · θ|A|D ≤ M F Np · parent`. -/
theorem card_child_mul_le {M D F : ℝ} (hθ : 0 ≤ θ) (hD : 0 ≤ D)
    (hmass : ∀ x ∈ A, (#(A.filter fun x' => ℓ x' = ℓ x) : ℝ) ≤ M)
    (hfib : ∀ t : H, (#((A.image ℓ).filter fun w => πc w = t) : ℝ) * D ≤ F)
    {x : α} (hx : x ∈ keepPar A ℓ πc πp θ Np) :
    (#((keepPar A ℓ πc πp θ Np).filter fun x' => πc (ℓ x) = πc (ℓ x')) : ℝ) * (θ * #A * D) ≤
      M * F * Np *
        #((keepPar A ℓ πc πp θ Np).filter fun x' => πp (πc (ℓ x)) = πp (πc (ℓ x'))) := by
  obtain ⟨hxA, hxk⟩ := mem_keepPar.1 hx
  rw [keepPar_filter_par hx]
  -- the child
  have hch : (#((keepPar A ℓ πc πp θ Np).filter fun x' => πc (ℓ x) = πc (ℓ x')) : ℝ) ≤
      #(A.filter fun x' => πc (ℓ x) = πc (ℓ x')) := by
    exact_mod_cast card_le_card (filter_subset_filter _ keepPar_subset)
  have h1 := card_child_le_fiber (πc := πc) hmass (πc (ℓ x))
  have hM : 0 ≤ M := le_trans (Nat.cast_nonneg _) (hmass x hxA)
  have h2 : (#(A.filter fun x' => πc (ℓ x) = πc (ℓ x')) : ℝ) * D ≤ M * F := by
    calc (#(A.filter fun x' => πc (ℓ x) = πc (ℓ x')) : ℝ) * D
        ≤ #((A.image ℓ).filter fun w => πc w = πc (ℓ x)) * M * D :=
          mul_le_mul_of_nonneg_right h1 hD
      _ = (#((A.image ℓ).filter fun w => πc w = πc (ℓ x)) * D) * M := by ring
      _ ≤ F * M := mul_le_mul_of_nonneg_right (hfib _) hM
      _ = M * F := by ring
  have hpar : θ * #A ≤ #(A.filter fun x' => πp (πc (ℓ x)) = πp (πc (ℓ x'))) * Np := hxk
  have hMF : 0 ≤ M * F := le_trans (by positivity) h2
  have hθA : 0 ≤ θ * #A := by positivity
  calc (#((keepPar A ℓ πc πp θ Np).filter fun x' => πc (ℓ x) = πc (ℓ x')) : ℝ) * (θ * #A * D)
      ≤ #(A.filter fun x' => πc (ℓ x) = πc (ℓ x')) * (θ * #A * D) :=
        mul_le_mul_of_nonneg_right hch (by positivity)
    _ = (#(A.filter fun x' => πc (ℓ x) = πc (ℓ x')) * D) * (θ * #A) := by ring
    _ ≤ M * F * (θ * #A) := mul_le_mul_of_nonneg_right h2 hθA
    _ ≤ M * F * (#(A.filter fun x' => πp (πc (ℓ x)) = πp (πc (ℓ x'))) * Np) :=
        mul_le_mul_of_nonneg_left hpar hMF
    _ = M * F * Np * #(A.filter fun x' => πp (πc (ℓ x)) = πp (πc (ℓ x'))) := by ring

end Omissions

section Points

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {J : Finset (HeightOneSpectrum (𝓞 K))} {a z : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
  {h pd : ↥J × Fin 2 → ℕ} {I : Finset ↥J}

/-- **The children of joint labels** are the classes at the child depths `pd + 1` of the tested
coordinates. -/
theorem childHom_jlab_eq_iff
    (hδ : ∀ k : ↥I × Fin 2, (pd (k.1.1, k.2) : ℤ) + 1 ≤ (h (k.1.1, k.2) : ℤ)) {x x' : K} :
    childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x) =
        childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x') ↔
      SameDepth (fun k : ↥I × Fin 2 => k.1.1.1.valuation K)
        (fun k => ncoord hK a z k.1.1.1 k.2) (fun k => (pd (k.1.1, k.2) : ℤ) + 1) x x' := by
  rw [funext_iff]
  refine forall_congr' fun k => ?_
  rw [childHom_apply_mk hδ (b := jlab hK J a z (fun k => (h k : ℤ)) x) (k := k)
      (y := ncoord hK a z k.1.1.1 k.2 x) rfl,
    childHom_apply_mk hδ (b := jlab hK J a z (fun k => (h k : ℤ)) x') (k := k)
      (y := ncoord hK a z k.1.1.1 k.2 x') rfl, QuotientAddGroup.eq,
    mem_depthSubgroup, neg_add_eq_sub]

/-- **The parents of joint labels** are the classes at the parent depths `pd` of the tested
coordinates. -/
theorem parentHom_childHom_jlab_eq_iff
    (hδ : ∀ k : ↥I × Fin 2, (pd (k.1.1, k.2) : ℤ) + 1 ≤ (h (k.1.1, k.2) : ℤ)) {x x' : K} :
    parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x)) =
        parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x')) ↔
      SameDepth (fun k : ↥I × Fin 2 => k.1.1.1.valuation K)
        (fun k => ncoord hK a z k.1.1.1 k.2) (fun k => (pd (k.1.1, k.2) : ℤ)) x x' := by
  rw [funext_iff]
  refine forall_congr' fun k => ?_
  have e : ∀ y : K, parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) y)) k =
      (ncoord hK a z k.1.1.1 k.2 y : K ⧸ depthSubgroup (k.1.1.1.valuation K)
        (pd (k.1.1, k.2) : ℤ)) := fun y => by
    show QuotientAddGroup.map (depthSubgroup (k.1.1.1.valuation K) ((pd (k.1.1, k.2) : ℤ) + 1))
      (depthSubgroup (k.1.1.1.valuation K) (pd (k.1.1, k.2) : ℤ)) (AddMonoidHom.id K)
      (fun _ hy => depthSubgroup_anti (k.1.1.1.valuation K) (by omega) hy)
      (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) y) k) = _
    rw [childHom_apply_mk hδ (b := jlab hK J a z (fun k => (h k : ℤ)) y) (k := k)
      (y := ncoord hK a z k.1.1.1 k.2 y) rfl]
    rfl
  rw [e x, e x', QuotientAddGroup.eq, mem_depthSubgroup, neg_add_eq_sub]

open scoped Classical in
/-- The child classes of Section 11.1 at the depths `pd + 1` are the fibers of the children of the
joint labels. -/
theorem depthClass_child_eq
    (hδ : ∀ k : ↥I × Fin 2, (pd (k.1.1, k.2) : ℤ) + 1 ≤ (h (k.1.1, k.2) : ℤ)) (A : Finset K)
    (x : K) :
    depthClass A (fun k : ↥I × Fin 2 => k.1.1.1.valuation K) (fun k => ncoord hK a z k.1.1.1 k.2)
        ((fun k => (pd (k.1.1, k.2) : ℤ)) + 1) x =
      A.filter fun x' => childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x) =
        childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x') := by
  unfold depthClass
  refine filter_congr fun x' _ => ?_
  exact (childHom_jlab_eq_iff hδ).symm

open scoped Classical in
/-- The parent classes of Section 11.1 at the depths `pd` are the fibers of the parents of the
joint labels. -/
theorem depthClass_parent_eq
    (hδ : ∀ k : ↥I × Fin 2, (pd (k.1.1, k.2) : ℤ) + 1 ≤ (h (k.1.1, k.2) : ℤ)) (A : Finset K)
    (x : K) :
    depthClass A (fun k : ↥I × Fin 2 => k.1.1.1.valuation K) (fun k => ncoord hK a z k.1.1.1 k.2)
        (fun k => (pd (k.1.1, k.2) : ℤ)) x =
      A.filter fun x' => parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x)) =
        parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x')) := by
  unfold depthClass
  refine filter_congr fun x' _ => ?_
  exact (parentHom_childHom_jlab_eq_iff hδ).symm

open scoped Classical in
/-- **The occupied parents** of a subset of `A` are at most the labels of `A`. -/
theorem card_image_depthClass_le
    (hδ : ∀ k : ↥I × Fin 2, (pd (k.1.1, k.2) : ℤ) + 1 ≤ (h (k.1.1, k.2) : ℤ)) {A A₂ : Finset K}
    (hA : A₂ ⊆ A) :
    #(A₂.image (depthClass A₂ (fun k : ↥I × Fin 2 => k.1.1.1.valuation K)
        (fun k => ncoord hK a z k.1.1.1 k.2) (fun k => (pd (k.1.1, k.2) : ℤ)))) ≤
      #(A.image (jlab hK J a z (fun k => (h k : ℤ)))) := by
  classical
  have e : A₂.image (depthClass A₂ (fun k : ↥I × Fin 2 => k.1.1.1.valuation K)
        (fun k => ncoord hK a z k.1.1.1 k.2) (fun k => (pd (k.1.1, k.2) : ℤ))) =
      (A₂.image (jlab hK J a z (fun k => (h k : ℤ)))).image fun w =>
        A₂.filter fun x' => parentHom pd I (childHom pd I hδ w) =
          parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x')) := by
    rw [image_image]
    refine image_congr fun x _ => ?_
    exact depthClass_parent_eq hδ A₂ x
  rw [e]
  exact (card_image_le).trans (card_le_card (image_subset_image hA))

end Points

end ArithmeticRigidity.AssertionB
