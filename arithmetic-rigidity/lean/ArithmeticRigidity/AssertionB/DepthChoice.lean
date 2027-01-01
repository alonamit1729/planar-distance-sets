/-
The choice of depths of Section 11.3 of Price's manuscript (Hexagon 2612.03581v1), in the
abstract: medians, the last depth, the contradiction of setting 1 and the joint median.

"For each individual coordinate take the last depth `h` of first-side median `v ≥ e^{−8H}`.
There is such a positive depth by the hypotheses on first residues and the lower bound on side
sizes. In fact with `e^{√H}` possible labels the total mass in labels smaller than `e^{−8H}` is at
most `e^{√H−8H}`. A last depth exists by injectivity and `1/n < e^{−8H}`. We claim that except on
rectangles of total area `o(S^{−0.002})`, `e^{−8H} ≤ v ≤ e^{−4H}` (11.4). In setting 1, if
`v > e^{−4H}`, the comparable parents in (11.2) number `≤ e^{4H}S^{6D}`. Their children of mass
`< e^{−8H}` therefore have negligible total mass by the alphabet bound. This contradicts the next
median. [...] Now take the joint depth given by these individual choices. Its first-side median
is at least `e^{−10bH}`. Indeed on `1 − o(1)` of that side all the individual labels belong to
sets of size `≤ e^{8H}S^{6D}`, and the joint labels there of mass smaller than `e^{−10bH}` account
for negligible mass. [...] On any `1 − o(1)` fraction of `A⁰`, each coordinate projection has log
size at least `3H`, by (11.2), (11.4) for the individual depths and the lower bound on the side
size."

THIS FILE (Claude). Populations are counted in points (`labelPop`, mass times `n`).
* `medHi A p`: the largest value `p x` with at least half of `A` at or above it; it is a median
  (`medianOf_medHi`), and `θ ≤ medHi A p` as soon as at least half of `A` has `p ≥ θ`
  (`le_medHi`, `MedGe`).
* `exists_step`: a property of depths that holds at depth 1 and fails at some depth holds at
  some depth `h ≥ 1` and fails at `h + 1` (the last depth, read as the first failure).
* `card_image_le_of_factor`: a labelling determined by another on a set has at most as many
  values there (the alphabet bound through an injection into a residue field).
* `med_le_of_alphabet`: **the step of setting 1**: if the children of each parent number at most
  `N`, all but `δ|A|` points have parent populations within the factor `T` of the median `v`, and
  fewer than half of `A` have child populations at least `θ`, then `v ≤ θ'` as soon as
  `δ + NTθ/θ' ≤ 1/2`.
* `card_small_joint_le`: **the joint median**: if in each of `b` coordinates all but `δ|A|` points
  have populations at least `w`, the points of joint population below `θ_J` number at most
  `bδ|A| + (|A|/w)^b θ_J`.
* `card_image_ge_of_upper`: a subset of at least half of `A` meets at least `|A|/(4U)` labels when
  all but `|A|/4` points of `A` have populations at most `U`.
* `medGe_of_few_labels`, `not_medGe_of_singletons`: the first depth and the existence of a last
  depth.
-/
import ArithmeticRigidity.AssertionB.ComparingMasses

open Finset

namespace ArithmeticRigidity.AssertionB

section Medians

variable {K : IntermediateField ℚ ℂ}

/-- The upper end of the medians of the populations `p` on `A`: the largest value `p x` with at
least half of `A` at or above it (`0` for the empty set). -/
noncomputable def medHi (A : Finset K) (p : K → ℕ) : ℕ :=
  (A.filter fun x => #A ≤ 2 * #(A.filter fun x' => p x ≤ p x')).sup p

/-- At least half of `A` has `p ≥ θ`. -/
def MedGe (A : Finset K) (p : K → ℕ) (θ : ℝ) : Prop :=
  (#A : ℝ) ≤ 2 * #(A.filter fun x => θ ≤ p x)

/-- A minimizer of `p` over a nonempty set. -/
theorem exists_minimizer {s : Finset K} (p : K → ℕ) (hs : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, p x ≤ p y := s.exists_min_image p hs

/-- **`medHi` is a median**. -/
theorem medianOf_medHi {A : Finset K} (p : K → ℕ) (hA : A.Nonempty) :
    MedianOf A p (medHi A p) := by
  classical
  set F := A.filter fun x => #A ≤ 2 * #(A.filter fun x' => p x ≤ p x') with hF
  have hFne : F.Nonempty := by
    obtain ⟨x, hx, hmin⟩ := exists_minimizer p hA
    refine ⟨x, mem_filter.2 ⟨hx, ?_⟩⟩
    have : A.filter (fun x' => p x ≤ p x') = A := filter_true_of_mem fun y hy => hmin y hy
    rw [this]
    omega
  obtain ⟨x₀, hx₀, hsup⟩ := exists_mem_eq_sup F hFne p
  have hmed : medHi A p = p x₀ := hsup
  obtain ⟨hx₀A, hx₀h⟩ := mem_filter.1 hx₀
  refine ⟨?_, ?_⟩
  · rw [hmed]
    have : (A.filter fun x' => ((p x₀ : ℕ) : ℝ) ≤ p x') = A.filter fun x' => p x₀ ≤ p x' := by
      ext y
      simp only [mem_filter, Nat.cast_le]
    rw [this]
    exact_mod_cast hx₀h
  · rw [hmed]
    by_contra hlt
    push Not at hlt
    -- more than half of `A` lies strictly above `p x₀`
    set U := A.filter fun x => p x₀ < p x with hU
    have hsplit : #(A.filter fun x => (p x : ℝ) ≤ p x₀) + #U = #A := by
      have h := card_filter_add_card_filter_not (s := A) (fun x => (p x : ℝ) ≤ p x₀)
      have e : (A.filter fun x => ¬ ((p x : ℝ) ≤ p x₀)) = U := by
        ext y
        simp only [mem_filter, not_le, hU, Nat.cast_lt]
      rw [e] at h
      exact h
    have hUne : U.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, card_empty, add_zero] at hsplit
      have : (#A : ℝ) ≤ 2 * #(A.filter fun x => (p x : ℝ) ≤ p x₀) := by
        rw [hsplit]
        have : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
        linarith
      linarith
    obtain ⟨x₁, hx₁, hmin⟩ := exists_minimizer p hUne
    obtain ⟨hx₁A, hx₁gt⟩ := mem_filter.1 hx₁
    have hsame : (A.filter fun x' => p x₁ ≤ p x') = U := by
      ext y
      simp only [mem_filter, hU]
      constructor
      · rintro ⟨hy, hle⟩
        exact ⟨hy, lt_of_lt_of_le hx₁gt hle⟩
      · rintro ⟨hy, hlt⟩
        exact ⟨hy, hmin y (mem_filter.2 ⟨hy, hlt⟩)⟩
    have hx₁F : x₁ ∈ F := by
      refine mem_filter.2 ⟨hx₁A, ?_⟩
      rw [hsame]
      have h1 : (#A : ℝ) = #(A.filter fun x => (p x : ℝ) ≤ p x₀) + #U := by
        exact_mod_cast hsplit.symm
      have h2 : (#A : ℝ) ≤ 2 * #U := by linarith
      exact_mod_cast h2
    have := le_sup (f := p) hx₁F
    rw [hsup] at this
    omega

/-- **Lower bounds on `medHi`**: if at least half of `A` has `p ≥ θ`, then `θ ≤ medHi A p`. -/
theorem le_medHi {A : Finset K} {p : K → ℕ} {θ : ℝ} (hA : A.Nonempty) (h : MedGe A p θ) :
    θ ≤ medHi A p := by
  classical
  set G := A.filter fun x => θ ≤ p x with hG
  have hGne : G.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    unfold MedGe at h
    rw [← hG, hne, card_empty] at h
    have : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
    push_cast at h
    linarith
  obtain ⟨x₂, hx₂, hmin⟩ := exists_minimizer p hGne
  obtain ⟨hx₂A, hx₂θ⟩ := mem_filter.1 hx₂
  have hsub : G ⊆ A.filter fun x' => p x₂ ≤ p x' := fun y hy =>
    mem_filter.2 ⟨(mem_filter.1 hy).1, hmin y hy⟩
  have hx₂F : x₂ ∈ A.filter fun x => #A ≤ 2 * #(A.filter fun x' => p x ≤ p x') := by
    refine mem_filter.2 ⟨hx₂A, ?_⟩
    have h1 : (#A : ℝ) ≤ 2 * #(A.filter fun x' => p x₂ ≤ p x') := by
      have : (#G : ℝ) ≤ #(A.filter fun x' => p x₂ ≤ p x') := by exact_mod_cast card_le_card hsub
      unfold MedGe at h
      rw [← hG] at h
      linarith
    exact_mod_cast h1
  have := le_sup (f := p) hx₂F
  calc θ ≤ p x₂ := hx₂θ
    _ ≤ (medHi A p : ℝ) := by exact_mod_cast this

/-- **The last depth**, read as the first failure: a property of depths that holds at depth 1
and fails at some depth holds at some `h ≥ 1` and fails at `h + 1`. -/
theorem exists_step (M : ℕ → Prop) [DecidablePred M] (h1 : M 1)
    (hex : ∃ h, 1 ≤ h ∧ ¬ M h) : ∃ h, 1 ≤ h ∧ M h ∧ ¬ M (h + 1) := by
  classical
  let h' := Nat.find hex
  have hh' : 1 ≤ h' ∧ ¬ M h' := Nat.find_spec hex
  have h'2 : 2 ≤ h' := by
    by_contra hlt
    push Not at hlt
    have : h' = 1 := by omega
    rw [this] at hh'
    exact hh'.2 h1
  refine ⟨h' - 1, by omega, ?_, ?_⟩
  · by_contra hM
    have := Nat.find_min hex (show h' - 1 < h' by omega)
    exact this ⟨by omega, hM⟩
  · rw [show h' - 1 + 1 = h' by omega]
    exact hh'.2

end Medians

section Counts

variable {K : IntermediateField ℚ ℂ} {Λ Λ' : Type*} [DecidableEq Λ] [DecidableEq Λ']

/-- **A labelling determined by another on a set has at most as many values there.** -/
theorem card_image_le_of_factor {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (s : Finset α)
    (f : α → β) (g : α → γ) (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y → g x = g y) :
    #(s.image g) ≤ #(s.image f) := by
  classical
  have h1 : s.image g = (s.image fun x => (f x, g x)).image Prod.snd := by
    rw [image_image]
    rfl
  have h2 : #((s.image fun x => (f x, g x)).image Prod.fst) = #(s.image fun x => (f x, g x)) := by
    refine card_image_of_injOn ?_
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    simp only at hab
    simp only [Prod.mk.injEq]
    exact ⟨hab, h x hx y hy hab⟩
  have h3 : (s.image fun x => (f x, g x)).image Prod.fst = s.image f := by
    rw [image_image]
    rfl
  rw [h1]
  calc #((s.image fun x => (f x, g x)).image Prod.snd) ≤ #(s.image fun x => (f x, g x)) :=
        card_image_le
    _ = #((s.image fun x => (f x, g x)).image Prod.fst) := h2.symm
    _ = #(s.image f) := by rw [h3]

/-- The points of `S ⊆ A` whose label population in `A` is below `θ`, among at most `N` labels:
at most `Nθ`. -/
theorem card_small_pop_le {A S : Finset K} (ℓ : K → Λ) {N : ℕ} {θ : ℝ} (hSA : S ⊆ A)
    (hN : #(S.image ℓ) ≤ N) (hθ : 0 ≤ θ) (hS : ∀ x ∈ S, (labelPop A ℓ x : ℝ) < θ) :
    (#S : ℝ) ≤ N * θ := by
  classical
  rw [card_eq_sum_card_image ℓ S]
  push_cast
  calc ∑ j ∈ S.image ℓ, (#(S.filter fun x => ℓ x = j) : ℝ)
      ≤ ∑ _j ∈ S.image ℓ, θ := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hj
        have hsub : (S.filter fun y => ℓ y = ℓ x) ⊆ A.filter fun y => ℓ y = ℓ x :=
          filter_subset_filter _ hSA
        have h1 : (#(S.filter fun y => ℓ y = ℓ x) : ℝ) ≤ labelPop A ℓ x := by
          exact_mod_cast card_le_card hsub
        linarith [hS x hx]
    _ = #(S.image ℓ) * θ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N * θ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hθ

/-- **The step of setting 1** (Section 11.3: "if `v > e^{−4H}`, the comparable parents in (11.2)
number `≤ e^{4H}S^{6D}`. Their children of mass `< e^{−8H}` therefore have negligible total mass
by the alphabet bound. This contradicts the next median."): if each parent holds at most `N`
children, all but `δ|A|` points have parent populations within the factor `T` of `v`, and fewer
than half of `A` have child populations at least `θ`, then `v ≤ θ'` when
`δ + NTθ/θ' ≤ 1/2`. -/
theorem med_le_of_alphabet {A : Finset K} {ℓ : K → Λ} {ℓ' : K → Λ'} {N : ℕ} {T v θ θ' δ : ℝ}
    (hT : 0 < T) (hθ : 0 ≤ θ) (hθ' : 0 < θ')
    (hchild : ∀ x ∈ A, #((A.filter fun y => ℓ y = ℓ x).image ℓ') ≤ N)
    (hmass : (#(A.filter fun x => ¬ MassIn T v (labelPop A ℓ x)) : ℝ) ≤ δ * #A)
    (hnext : ¬ MedGe A (labelPop A ℓ') θ)
    (hnum : δ + N * T * θ / θ' ≤ 1 / 2) : v ≤ θ' := by
  classical
  by_contra hv
  push Not at hv
  have hv0 : 0 < v := hθ'.trans hv
  set G := A.filter fun x => MassIn T v (labelPop A ℓ x) with hG
  set Par := G.image ℓ with hPar
  have hA0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
  -- the parents of the good points are few
  have hPar_le : (#Par : ℝ) * (v / T) ≤ #A := by
    have hbig : ∀ i ∈ Par, v / T ≤ #(A.filter fun y => ℓ y = i) := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
      obtain ⟨-, hm1, -⟩ := mem_filter.1 hx
      rw [div_le_iff₀ hT]
      have e : (labelPop A ℓ x : ℝ) = #(A.filter fun y => ℓ y = ℓ x) := rfl
      rw [← e]
      linarith
    have hsum : (∑ i ∈ Par, (#(A.filter fun y => ℓ y = i) : ℝ)) ≤ #A := by
      exact_mod_cast sum_card_label_le A ℓ Par
    calc (#Par : ℝ) * (v / T) = ∑ _i ∈ Par, v / T := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Par, (#(A.filter fun y => ℓ y = i) : ℝ) := sum_le_sum hbig
      _ ≤ #A := hsum
  -- the good points in small children
  set Sm := G.filter fun x => (labelPop A ℓ' x : ℝ) < θ with hSm
  set Si := fun i => (A.filter fun y => ℓ y = i).filter fun x => (labelPop A ℓ' x : ℝ) < θ
    with hSi
  have hSm_sub : Sm ⊆ Par.biUnion Si := by
    intro x hx
    obtain ⟨hxG, hxθ⟩ := mem_filter.1 hx
    exact mem_biUnion.2 ⟨ℓ x, mem_image.2 ⟨x, hxG, rfl⟩,
      mem_filter.2 ⟨mem_filter.2 ⟨(mem_filter.1 hxG).1, rfl⟩, hxθ⟩⟩
  have hSi_le : ∀ i ∈ Par, (#(Si i) : ℝ) ≤ N * θ := by
    intro i hi
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hi
    refine card_small_pop_le ℓ' ((filter_subset _ _).trans (filter_subset _ _)) ?_ hθ
      fun x hx => (mem_filter.1 hx).2
    refine (card_le_card (image_subset_image (filter_subset _ _))).trans ?_
    exact hchild x₀ (mem_filter.1 hx₀).1
  have hSm_le : (#Sm : ℝ) ≤ #Par * (N * θ) := by
    calc (#Sm : ℝ) ≤ ∑ i ∈ Par, (#(Si i) : ℝ) := by
          exact_mod_cast (card_le_card hSm_sub).trans card_biUnion_le
      _ ≤ ∑ _i ∈ Par, (N : ℝ) * θ := sum_le_sum hSi_le
      _ = #Par * (N * θ) := by rw [sum_const, nsmul_eq_mul]
  -- so `#Sm ≤ |A| N T θ/θ'`
  have hPar_le' : (#Par : ℝ) ≤ #A * T / v := by
    rw [le_div_iff₀ hv0]
    have := hPar_le
    rw [mul_div_assoc', div_le_iff₀ hT] at this
    linarith
  have hNθ : (0 : ℝ) ≤ N * θ := by positivity
  have hSm_le' : (#Sm : ℝ) ≤ #A * (N * T * θ / θ') := by
    calc (#Sm : ℝ) ≤ #Par * (N * θ) := hSm_le
      _ ≤ #A * T / v * (N * θ) := mul_le_mul_of_nonneg_right hPar_le' hNθ
      _ ≤ #A * T / θ' * (N * θ) := by
          refine mul_le_mul_of_nonneg_right ?_ hNθ
          exact div_le_div_of_nonneg_left (by positivity) hθ' hv.le
      _ = #A * (N * T * θ / θ') := by ring
  -- the good points number at least `(1 − δ)|A|`
  have hG_ge : (#A : ℝ) - δ * #A ≤ #G := by
    have h := card_filter_add_card_filter_not (s := A) (fun x => MassIn T v (labelPop A ℓ x))
    have h' : (#G : ℝ) + #(A.filter fun x => ¬ MassIn T v (labelPop A ℓ x)) = #A := by
      exact_mod_cast h
    linarith
  -- the good points outside `Sm` have child populations at least `θ`
  have hsub : G \ Sm ⊆ A.filter fun x => θ ≤ labelPop A ℓ' x := by
    intro x hx
    obtain ⟨hxG, hxS⟩ := mem_sdiff.1 hx
    refine mem_filter.2 ⟨(mem_filter.1 hxG).1, ?_⟩
    by_contra hlt
    push Not at hlt
    exact hxS (mem_filter.2 ⟨hxG, hlt⟩)
  have hcard : (#G : ℝ) - #Sm ≤ #(A.filter fun x => θ ≤ labelPop A ℓ' x) := by
    have h1 : #G - #Sm ≤ #(G \ Sm) := le_card_sdiff Sm G
    have h2 := card_le_card hsub
    have h3 : (#G : ℝ) ≤ #(G \ Sm) + #Sm := by exact_mod_cast (by omega : #G ≤ #(G \ Sm) + #Sm)
    have h4 : (#(G \ Sm) : ℝ) ≤ #(A.filter fun x => θ ≤ labelPop A ℓ' x) := by exact_mod_cast h2
    linarith
  apply hnext
  unfold MedGe
  have : (#A : ℝ) * (δ + N * T * θ / θ') ≤ #A * (1 / 2) := mul_le_mul_of_nonneg_left hnum hA0
  nlinarith

/-- **The joint median** (Section 11.3: "on `1 − o(1)` of that side all the individual labels
belong to sets of size `≤ e^{8H}S^{6D}`, and the joint labels there of mass smaller than
`e^{−10bH}` account for negligible mass"): if the joint label is determined by the `b` individual
labels and in each coordinate all but `δ|A|` points have populations at least `w`, the points of
joint population below `θ_J` number at most `bδ|A| + (|A|/w)^b θ_J`. -/
theorem card_small_joint_le {ν : Type*} [Fintype ν] [DecidableEq ν] {A : Finset K}
    (ℓ : ν → K → Λ) (ℓJ : K → Λ') {w θJ δ : ℝ} (hw : 0 < w) (hθJ : 0 ≤ θJ)
    (hJ : ∀ x ∈ A, ∀ y ∈ A, (∀ k, ℓ k x = ℓ k y) → ℓJ x = ℓJ y)
    (hsmall : ∀ k, (#(A.filter fun x => (labelPop A (ℓ k) x : ℝ) < w) : ℝ) ≤ δ * #A) :
    (#(A.filter fun x => (labelPop A ℓJ x : ℝ) < θJ) : ℝ) ≤
      Fintype.card ν * δ * #A + (#A / w) ^ Fintype.card ν * θJ := by
  classical
  set A₁ := A.filter fun x => ∀ k, w ≤ labelPop A (ℓ k) x with hA₁
  -- the points outside `A₁`
  have hout : (#(A.filter fun x => ¬ ∀ k, w ≤ labelPop A (ℓ k) x) : ℝ) ≤
      Fintype.card ν * δ * #A := by
    have hsub : (A.filter fun x => ¬ ∀ k, w ≤ labelPop A (ℓ k) x) ⊆
        univ.biUnion fun k => A.filter fun x => (labelPop A (ℓ k) x : ℝ) < w := by
      intro x hx
      obtain ⟨hxA, hx⟩ := mem_filter.1 hx
      push Not at hx
      obtain ⟨k, hk⟩ := hx
      exact mem_biUnion.2 ⟨k, mem_univ _, mem_filter.2 ⟨hxA, hk⟩⟩
    calc (#(A.filter fun x => ¬ ∀ k, w ≤ labelPop A (ℓ k) x) : ℝ)
        ≤ ∑ k, (#(A.filter fun x => (labelPop A (ℓ k) x : ℝ) < w) : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _k : ν, δ * #A := sum_le_sum fun k _ => hsmall k
      _ = Fintype.card ν * δ * #A := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  -- the labels of `A₁` in each coordinate are few
  have hcoord : ∀ k, (#(A₁.image (ℓ k)) : ℝ) ≤ #A / w := by
    intro k
    rw [le_div_iff₀ hw]
    have hsub : A₁.image (ℓ k) ⊆
        (A.image (ℓ k)).filter fun i => w ≤ #(A.filter fun x => ℓ k x = i) := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
      obtain ⟨hxA, hxw⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_image.2 ⟨x, hxA, rfl⟩, hxw k⟩
    have h1 := mul_card_big_labels_le A (ℓ k) w
    have h2 : (#(A₁.image (ℓ k)) : ℝ) ≤
        #((A.image (ℓ k)).filter fun i => w ≤ #(A.filter fun x => ℓ k x = i)) := by
      exact_mod_cast card_le_card hsub
    nlinarith
  -- the joint labels of `A₁` are few
  have hjoint : (#(A₁.image ℓJ) : ℝ) ≤ (#A / w) ^ Fintype.card ν := by
    have h1 : #(A₁.image ℓJ) ≤ #(A₁.image fun x k => ℓ k x) := by
      refine card_image_le_of_factor A₁ _ ℓJ fun x hx y hy hxy => ?_
      exact hJ x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 fun k => congrFun hxy k
    have h2 : A₁.image (fun x k => ℓ k x) ⊆ Fintype.piFinset fun k => A₁.image (ℓ k) := by
      intro f hf
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hf
      exact Fintype.mem_piFinset.2 fun k => mem_image.2 ⟨x, hx, rfl⟩
    have h3 := card_le_card h2
    rw [Fintype.card_piFinset] at h3
    have h4 : (#(A₁.image ℓJ) : ℝ) ≤ ∏ k, (#(A₁.image (ℓ k)) : ℝ) := by
      exact_mod_cast h1.trans h3
    calc (#(A₁.image ℓJ) : ℝ) ≤ ∏ k, (#(A₁.image (ℓ k)) : ℝ) := h4
      _ ≤ ∏ _k : ν, (#A / w) := prod_le_prod₀ (fun k _ => Nat.cast_nonneg _) fun k _ => hcoord k
      _ = (#A / w) ^ Fintype.card ν := by rw [prod_const, card_univ]
  -- the small joint classes within `A₁`
  have hin : (#(A₁.filter fun x => (labelPop A ℓJ x : ℝ) < θJ) : ℝ) ≤
      (#A / w) ^ Fintype.card ν * θJ := by
    have h := card_small_pop_le ℓJ (A := A) (S := A₁.filter fun x => (labelPop A ℓJ x : ℝ) < θJ)
      ((filter_subset _ _).trans (filter_subset _ _)) le_rfl hθJ fun x hx => (mem_filter.1 hx).2
    have h'' : (#((A₁.filter fun x => (labelPop A ℓJ x : ℝ) < θJ).image ℓJ) : ℝ) ≤
        #(A₁.image ℓJ) := by
      exact_mod_cast card_le_card (image_subset_image (filter_subset _ _))
    have h' := h''.trans hjoint
    exact h.trans (mul_le_mul_of_nonneg_right h' hθJ)
  -- together
  have hsplit : (A.filter fun x => (labelPop A ℓJ x : ℝ) < θJ) ⊆
      (A.filter fun x => ¬ ∀ k, w ≤ labelPop A (ℓ k) x) ∪
        (A₁.filter fun x => (labelPop A ℓJ x : ℝ) < θJ) := by
    intro x hx
    obtain ⟨hxA, hxθ⟩ := mem_filter.1 hx
    by_cases hall : ∀ k, w ≤ labelPop A (ℓ k) x
    · exact mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨hxA, hall⟩, hxθ⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hxA, hall⟩)
  calc (#(A.filter fun x => (labelPop A ℓJ x : ℝ) < θJ) : ℝ)
      ≤ #(A.filter fun x => ¬ ∀ k, w ≤ labelPop A (ℓ k) x) +
          #(A₁.filter fun x => (labelPop A ℓJ x : ℝ) < θJ) := by
        exact_mod_cast (card_le_card hsplit).trans (card_union_le _ _)
    _ ≤ _ := add_le_add hout hin

/-- **Projections are large** (Section 11.3: "On any `1 − o(1)` fraction of `A⁰`, each
coordinate projection has log size at least `3H`"): a subset of at least half of `A` meets at
least `|A|/(4U)` labels when at most `|A|/4` points of `A` have populations above `U`. -/
theorem card_image_ge_of_upper {A A'' : Finset K} (ℓ : K → Λ) {U : ℝ} (hU : 0 < U)
    (hsub : A'' ⊆ A) (hhalf : (#A : ℝ) ≤ 2 * #A'')
    (hup : (#(A.filter fun x => U < labelPop A ℓ x) : ℝ) ≤ #A / 4) :
    (#A : ℝ) / (4 * U) ≤ #(A''.image ℓ) := by
  classical
  set A₃ := A''.filter fun x => (labelPop A ℓ x : ℝ) ≤ U with hA₃
  have hA₃ge : (#A : ℝ) / 4 ≤ #A₃ := by
    have h1 := card_filter_add_card_filter_not (s := A'') (fun x => (labelPop A ℓ x : ℝ) ≤ U)
    have h2 : (A''.filter fun x => ¬ (labelPop A ℓ x : ℝ) ≤ U) ⊆
        A.filter fun x => U < labelPop A ℓ x := by
      intro x hx
      obtain ⟨hx, hlt⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨hsub hx, not_le.1 hlt⟩
    have h3 : (#A₃ : ℝ) + #(A''.filter fun x => ¬ (labelPop A ℓ x : ℝ) ≤ U) = #A'' := by
      exact_mod_cast h1
    have h4 : (#(A''.filter fun x => ¬ (labelPop A ℓ x : ℝ) ≤ U) : ℝ) ≤
        #(A.filter fun x => U < labelPop A ℓ x) := by exact_mod_cast card_le_card h2
    linarith
  have hA₃le : (#A₃ : ℝ) ≤ #(A₃.image ℓ) * U := by
    rw [card_eq_sum_card_image ℓ A₃]
    push_cast
    calc ∑ j ∈ A₃.image ℓ, (#(A₃.filter fun x => ℓ x = j) : ℝ)
        ≤ ∑ _j ∈ A₃.image ℓ, U := by
          refine sum_le_sum fun j hj => ?_
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hj
          have hs : (A₃.filter fun y => ℓ y = ℓ x) ⊆ A.filter fun y => ℓ y = ℓ x :=
            filter_subset_filter _ ((filter_subset _ _).trans hsub)
          have h1 : (#(A₃.filter fun y => ℓ y = ℓ x) : ℝ) ≤ labelPop A ℓ x := by
            exact_mod_cast card_le_card hs
          linarith [(mem_filter.1 hx).2]
      _ = #(A₃.image ℓ) * U := by rw [sum_const, nsmul_eq_mul]
  have himg : (#(A₃.image ℓ) : ℝ) ≤ #(A''.image ℓ) := by
    exact_mod_cast card_le_card (image_subset_image (filter_subset _ _))
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **Medians at depth one** (Section 11.3: "with `e^{√H}` possible labels the total mass in
labels smaller than `e^{−8H}` is at most `e^{√H−8H}`"): with at most `N` labels on `A` and
`Nθ ≤ |A|/2`, at least half of `A` has populations at least `θ`. -/
theorem medGe_of_few_labels {A : Finset K} {ℓ : K → Λ} {N : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hN : #(A.image ℓ) ≤ N) (hsmall : (N : ℝ) * θ ≤ #A / 2) : MedGe A (labelPop A ℓ) θ := by
  classical
  unfold MedGe
  have h1 := card_small_pop_le ℓ (A := A) (S := A.filter fun x => (labelPop A ℓ x : ℝ) < θ)
    (filter_subset _ _) ((card_le_card (image_subset_image (filter_subset _ _))).trans hN) hθ
    fun x hx => (mem_filter.1 hx).2
  have h2 := card_filter_add_card_filter_not (s := A) (fun x => θ ≤ (labelPop A ℓ x : ℝ))
  have e : (A.filter fun x => ¬ θ ≤ (labelPop A ℓ x : ℝ)) =
      A.filter fun x => (labelPop A ℓ x : ℝ) < θ := by
    ext x
    simp only [mem_filter, not_le]
  rw [e] at h2
  have h3 : (#(A.filter fun x => θ ≤ (labelPop A ℓ x : ℝ)) : ℝ) +
      #(A.filter fun x => (labelPop A ℓ x : ℝ) < θ) = #A := by exact_mod_cast h2
  linarith

/-- **A last depth exists** (Section 11.3: "A last depth exists by injectivity and
`1/n < e^{−8H}`"): when the labels on `A` are all distinct and `θ > 1`, fewer than half of a
nonempty `A` have populations at least `θ`. -/
theorem not_medGe_of_singletons {A : Finset K} {ℓ : K → Λ} {θ : ℝ} (hA : A.Nonempty) (hθ : 1 < θ)
    (hs : ∀ x ∈ A, ∀ y ∈ A, ℓ y = ℓ x → y = x) : ¬ MedGe A (labelPop A ℓ) θ := by
  classical
  intro hM
  unfold MedGe at hM
  have hpop : ∀ x ∈ A, labelPop A ℓ x = 1 := by
    intro x hx
    unfold labelPop
    rw [card_eq_one]
    refine ⟨x, ?_⟩
    ext y
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hy, he⟩ => hs x hx y hy he, fun e => by subst e; exact ⟨hx, rfl⟩⟩
  have h0 : (A.filter fun x => θ ≤ labelPop A ℓ x) = ∅ := by
    refine filter_eq_empty_iff.2 fun x hx => ?_
    rw [hpop x hx]
    push_cast
    linarith
  rw [h0, card_empty] at hM
  have : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  push_cast at hM
  linarith

end Counts

end ArithmeticRigidity.AssertionB
