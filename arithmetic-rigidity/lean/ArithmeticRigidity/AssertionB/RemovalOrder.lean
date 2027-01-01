/-
The removal of groups in order, Section 15.3 of Price's manuscript (Hexagon 2612.03581v1): the
common estimate (15.8) for any run of removals, from the cost of each removed group.

"Here is a common estimate on the union `U₀` of any consecutive stretch of groups. Use a range of
full multiplicities `k_g` satisfying the restrictions of all their tests, in either orientation.
Then `∑_g k_g(U₀)² ≪_b n³ L S^{−30}` (15.8). We take ranges defined by `k_g` so they are invariant
under inversion. Let `e_j(g)` count matches from group `j` into `U₀` whose target is removed no
earlier than the source. Let `f_j(g)` count all matches on `P′` just before that removal. Since
later matches are among those counted by `f_j(g)`, we have `(∑_j e_j(g))² ≤ 2 ∑_j e_j(g) f_j(g)`.
Every other match on `U₀` is counted on inversion. Thus it suffices to sum the right side. Write
`e, f` at one group." (Section 15.3)

THIS FILE (Claude):
* `InRange hK P₀ ε K₁ up g`: the motion `g = (u, t)` of orientation `ε` has `|u| = 1` and
  `K₁ ≤ k_g(P₀) ≤ up`; the range is invariant under inversion (`inRange_oinv`).
* `StepOK hK P₀ K₁ up κ W G`: the removal of the group `G` from the current set `W` costs at most
  `κ|G|`: `G ⊆ W` is nonempty and, in either orientation, for every finite set `M` of motions in
  the range, `∑_{g ∈ M} e(g) f(g) ≤ κ|G|`, where `e(g)` counts the matches from `G` into `W` and
  `f(g) = k_g(W)`.
* `RunTo hK P₀ K₁ up κ W W'`: a run of such removals from `W` down to `W'`.
* `sum_sq_run_le`: **(15.8) for a run**: over motions in the range, `∑ k_g(W \ W')² ≤ 8κ|W \ W'|`.
  By induction on the run: with `e`, `f` at the first group `G` and `b(g)` the matches from `W`
  into `G` (those of the inverse motion from `G` into `W`), `k_g(U₀) ≤ e + b + k_g(U₁)`,
  `e + k_g(U₁) ≤ f` and `b + k_g(U₁) ≤ f`, so `k_g(U₀)² ≤ 2ef + 2bf + k_g(U₁)²`.
-/
import ArithmeticRigidity.AssertionB.TestClasses

open Finset NumberField IsDedekindDomain

namespace ArithmeticRigidity.AssertionB

section Runs

variable {K : IntermediateField ℚ ℂ} (hK : ConjStable K)

/-- The motion `g = (u, t)` of orientation `ε` has `|u| = 1` and `K₁ ≤ k_g(P₀) ≤ up`. -/
def InRange (P₀ : Finset K) (ε : Fin 2) (K₁ up : ℝ) (g : K × K) : Prop :=
  ‖(g.1 : ℂ)‖ = 1 ∧ K₁ ≤ #(omatch hK P₀ ε g) ∧ (#(omatch hK P₀ ε g) : ℝ) ≤ up

/-- **The cost of one removal**: `G ⊆ W` is nonempty and, in either orientation, for every finite
set `M` of motions in the range, `∑_{g ∈ M} e(g) f(g) ≤ κ|G|`, with `e(g)` the matches from `G`
into `W` and `f(g) = k_g(W)`. -/
def StepOK (P₀ : Finset K) (K₁ up κ : ℝ) (W G : Finset K) : Prop :=
  G ⊆ W ∧ G.Nonempty ∧ ∀ (ε : Fin 2) (M : Finset (K × K)),
    (∀ g ∈ M, InRange hK P₀ ε K₁ up g) →
    ∑ g ∈ M, (#(ointo hK G W ε g) : ℝ) * #(omatch hK W ε g) ≤ κ * #G

/-- **A run of removals** from `W` down to `W'`, each of cost at most `κ` per point. -/
inductive RunTo (P₀ : Finset K) (K₁ up κ : ℝ) : Finset K → Finset K → Prop
  | refl (W : Finset K) : RunTo P₀ K₁ up κ W W
  | step (W G W' : Finset K) : StepOK hK P₀ K₁ up κ W G → RunTo P₀ K₁ up κ (W \ G) W' →
      RunTo P₀ K₁ up κ W W'

variable {hK}

theorem inRange_oinv {P₀ : Finset K} {ε : Fin 2} {K₁ up : ℝ} {g : K × K}
    (h : InRange hK P₀ ε K₁ up g) : InRange hK P₀ ε K₁ up (oinv hK ε g) := by
  have hg : g.1 ≠ 0 := ne_zero_of_norm_eq_one h.1
  refine ⟨norm_oinv ε h.1, ?_, ?_⟩ <;> rw [card_omatch_oinv P₀ ε hg]
  exacts [h.2.1, h.2.2]

theorem RunTo.subset {P₀ : Finset K} {K₁ up κ : ℝ} {W W' : Finset K}
    (h : RunTo hK P₀ K₁ up κ W W') : W' ⊆ W := by
  induction h with
  | refl W => exact subset_rfl
  | step W G W' _ _ ih => exact ih.trans sdiff_subset

theorem RunTo.trans {P₀ : Finset K} {K₁ up κ : ℝ} {W W' W'' : Finset K}
    (h : RunTo hK P₀ K₁ up κ W W') (h' : RunTo hK P₀ K₁ up κ W' W'') :
    RunTo hK P₀ K₁ up κ W W'' := by
  induction h with
  | refl W => exact h'
  | step W G W' hs _ ih => exact RunTo.step W G W'' hs (ih h')

theorem StepOK.mono {P₀ : Finset K} {K₁ up up' κ κ' : ℝ} {W G : Finset K}
    (h : StepOK hK P₀ K₁ up κ W G) (hup : up' ≤ up) (hκ : κ ≤ κ') :
    StepOK hK P₀ K₁ up' κ' W G := by
  refine ⟨h.1, h.2.1, fun ε M hM => ?_⟩
  refine (h.2.2 ε M fun g hg => ⟨(hM g hg).1, (hM g hg).2.1, (hM g hg).2.2.trans hup⟩).trans ?_
  exact mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg _)

theorem RunTo.mono {P₀ : Finset K} {K₁ up up' κ κ' : ℝ} {W W' : Finset K}
    (h : RunTo hK P₀ K₁ up κ W W') (hup : up' ≤ up) (hκ : κ ≤ κ') :
    RunTo hK P₀ K₁ up' κ' W W' := by
  induction h with
  | refl W => exact RunTo.refl W
  | step W G W' hs _ ih => exact RunTo.step W G W' (hs.mono hup hκ) ih

/-- The cost bound at a step is nonnegative. -/
theorem StepOK.kappa_nonneg {P₀ : Finset K} {K₁ up κ : ℝ} {W G : Finset K}
    (h : StepOK hK P₀ K₁ up κ W G) : 0 ≤ κ := by
  have h0 := h.2.2 0 ∅ (by simp)
  rw [sum_empty] at h0
  have hG : (0 : ℝ) < #G := by exact_mod_cast card_pos.2 h.2.1
  exact nonneg_of_mul_nonneg_left h0 hG

/-- One step of (15.8): for `G ⊆ W`, `U₁ ⊆ W \ G` and `U₀ = G ∪ U₁`,
`k_g(U₀)² ≤ 2 e(g) f(g) + 2 b(g) f(g) + k_g(U₁)²`, with `b(g)` the matches of the inverse motion
from `G` into `W`. -/
theorem sq_omatch_union_le {W G U₁ : Finset K} (hGW : G ⊆ W) (hU₁ : U₁ ⊆ W \ G) (ε : Fin 2)
    {g : K × K} (hg : g.1 ≠ 0) :
    (#(omatch hK (G ∪ U₁) ε g) : ℝ) ^ 2 ≤
      2 * (#(ointo hK G W ε g) * #(omatch hK W ε g)) +
        2 * (#(ointo hK G W ε (oinv hK ε g)) * #(omatch hK W ε (oinv hK ε g))) +
          #(omatch hK U₁ ε g) ^ 2 := by
  classical
  have hU₁W : U₁ ⊆ W := hU₁.trans sdiff_subset
  have hdisj : Disjoint G U₁ := by
    rw [disjoint_left]
    intro x hx hx'
    exact (mem_sdiff.1 (hU₁ hx')).2 hx
  set e := #(ointo hK G W ε g) with he
  set b := #(ointo hK W G ε g) with hb
  set k₁ := #(omatch hK U₁ ε g) with hk₁
  set f := #(omatch hK W ε g) with hf
  have hbinv : #(ointo hK G W ε (oinv hK ε g)) = b := card_ointo_oinv W G ε hg
  have hfinv : #(omatch hK W ε (oinv hK ε g)) = f := card_omatch_oinv W ε hg
  -- the three pieces of `k_g(U₀)`
  have h1 : #(omatch hK (G ∪ U₁) ε g) ≤ e + b + k₁ := by
    have hsub : omatch hK (G ∪ U₁) ε g ⊆
        ointo hK G W ε g ∪ ointo hK W G ε g ∪ omatch hK U₁ ε g := by
      intro w hw
      obtain ⟨hw, hgw⟩ := mem_omatch.1 hw
      rcases mem_union.1 hw with hwG | hwU
      · exact mem_union_left _ (mem_union_left _
          (mem_ointo.2 ⟨hwG, (union_subset hGW hU₁W) hgw⟩))
      · rcases mem_union.1 hgw with hgG | hgU
        · exact mem_union_left _ (mem_union_right _ (mem_ointo.2 ⟨hU₁W hwU, hgG⟩))
        · exact mem_union_right _ (mem_omatch.2 ⟨hwU, hgU⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have h2 : e + k₁ ≤ f := by
    rw [he, hk₁, hf, ← card_union_of_disjoint]
    · refine card_le_card (union_subset (ointo_mono hGW subset_rfl ε g) ?_)
      exact omatch_mono hU₁W ε g
    · exact disjoint_of_subset_left (filter_subset _ _)
        (disjoint_of_subset_right (filter_subset _ _) hdisj)
  have h3 : b + k₁ ≤ f := by
    rw [hb, hk₁, hf, ← card_union_of_disjoint]
    · refine card_le_card (union_subset (ointo_mono subset_rfl hGW ε g) ?_)
      exact omatch_mono hU₁W ε g
    · rw [disjoint_left]
      intro w hw hw'
      have h₁ := (mem_ointo.1 hw).2
      have h₂ := (mem_omatch.1 hw').2
      exact disjoint_left.1 hdisj h₁ h₂
  rw [hbinv, hfinv]
  have h1' : (#(omatch hK (G ∪ U₁) ε g) : ℝ) ≤ e + b + k₁ := by exact_mod_cast h1
  have h2' : (e : ℝ) + k₁ ≤ f := by exact_mod_cast h2
  have h3' : (b : ℝ) + k₁ ≤ f := by exact_mod_cast h3
  have hk0 : (0 : ℝ) ≤ #(omatch hK (G ∪ U₁) ε g) := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hk0' : (0 : ℝ) ≤ k₁ := Nat.cast_nonneg _
  calc (#(omatch hK (G ∪ U₁) ε g) : ℝ) ^ 2 ≤ ((e : ℝ) + b + k₁) ^ 2 := by gcongr
    _ = ((e : ℝ) + b) * ((e + k₁) + (b + k₁)) + (k₁ : ℝ) ^ 2 := by ring
    _ ≤ ((e : ℝ) + b) * (f + f) + (k₁ : ℝ) ^ 2 := by gcongr
    _ = _ := by ring

/-- **(15.8) for a run of removals** (Section 15.3): over the motions of either orientation in
the range, `∑ k_g(W \ W')² ≤ 8κ|W \ W'|`. -/
theorem sum_sq_run_le {P₀ : Finset K} {K₁ up κ : ℝ} {W W' : Finset K}
    (h : RunTo hK P₀ K₁ up κ W W') (hκ : 0 ≤ κ) (ε : Fin 2) (M : Finset (K × K))
    (hM : ∀ g ∈ M, InRange hK P₀ ε K₁ up g) :
    ∑ g ∈ M, (#(omatch hK (W \ W') ε g) : ℝ) ^ 2 ≤ 8 * κ * #(W \ W') := by
  classical
  induction h with
  | refl W => simp [omatch]
  | step W G W' hs hr ih =>
    have hW' : W' ⊆ W \ G := hr.subset
    have hGW := hs.1
    set U₁ := (W \ G) \ W' with hU₁
    have hU₁sub : U₁ ⊆ W \ G := sdiff_subset
    have hU₀ : W \ W' = G ∪ U₁ := by
      ext x
      simp only [hU₁, mem_sdiff, mem_union]
      constructor
      · rintro ⟨hxW, hxW'⟩
        by_cases hxG : x ∈ G
        · exact Or.inl hxG
        · exact Or.inr ⟨⟨hxW, hxG⟩, hxW'⟩
      · rintro (hxG | ⟨⟨hxW, _⟩, hxW'⟩)
        · exact ⟨hGW hxG, fun h' => (mem_sdiff.1 (hW' h')).2 hxG⟩
        · exact ⟨hxW, hxW'⟩
    have hcard : (#(W \ W') : ℝ) = #G + #U₁ := by
      rw [hU₀]
      have hd : Disjoint G U₁ := by
        rw [disjoint_left]
        intro x hx hx'
        exact (mem_sdiff.1 (hU₁sub hx')).2 hx
      exact_mod_cast card_union_of_disjoint hd
    have hstep := fun g (hg : g ∈ M) =>
      sq_omatch_union_le (hK := hK) hGW hU₁sub ε (g := g) (ne_zero_of_norm_eq_one (hM g hg).1)
    have hA := hs.2.2 ε M hM
    have hinj : Set.InjOn (oinv hK ε) (M : Set (K × K)) := by
      intro g hg g' hg' he
      have := congrArg (oinv hK ε) he
      rwa [oinv_oinv ε (ne_zero_of_norm_eq_one (hM g hg).1),
        oinv_oinv ε (ne_zero_of_norm_eq_one (hM g' hg').1)] at this
    have hB := hs.2.2 ε (M.image (oinv hK ε)) (by
      intro h' hh'
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hh'
      exact inRange_oinv (hM g hg))
    rw [sum_image hinj] at hB
    rw [hU₀]
    calc ∑ g ∈ M, (#(omatch hK (G ∪ U₁) ε g) : ℝ) ^ 2
        ≤ ∑ g ∈ M, (2 * ((#(ointo hK G W ε g) : ℝ) * #(omatch hK W ε g)) +
            2 * ((#(ointo hK G W ε (oinv hK ε g)) : ℝ) * #(omatch hK W ε (oinv hK ε g))) +
              (#(omatch hK U₁ ε g) : ℝ) ^ 2) := sum_le_sum hstep
      _ = 2 * ∑ g ∈ M, (#(ointo hK G W ε g) : ℝ) * #(omatch hK W ε g) +
            2 * ∑ g ∈ M, (#(ointo hK G W ε (oinv hK ε g)) : ℝ) *
              #(omatch hK W ε (oinv hK ε g)) +
            ∑ g ∈ M, (#(omatch hK U₁ ε g) : ℝ) ^ 2 := by
          rw [sum_add_distrib, sum_add_distrib, mul_sum, mul_sum]
      _ ≤ 2 * (κ * #G) + 2 * (κ * #G) + 8 * κ * #U₁ := by
          gcongr
      _ ≤ 8 * κ * #(G ∪ U₁) := by
          rw [← hU₀, hcard]
          have : (0 : ℝ) ≤ κ * #G := mul_nonneg hκ (Nat.cast_nonneg _)
          nlinarith

end Runs

end ArithmeticRigidity.AssertionB
