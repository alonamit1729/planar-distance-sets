module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Reusable.Topology.AntipodalLabel
import Reusable.Topology.AntipodalIndex

/-! # Borsuk–Ulam on a sphere in a finite-dimensional real normed space

First use the mod-two obstruction on the boundary of a cross-polytope.
Then project radially to the prescribed sphere. Continuity is needed
only there. Neither an inner product nor smoothness is needed.
-/

public section
open Finset Module Metric

/-- The odd zero form of Borsuk–Ulam on the boundary of the unit
cross-polytope in a real coordinate space. -/
theorem Real.exists_zero_odd_of_sum_abs {I J : Type} [Fintype I] [Fintype J]
    (hd : Fintype.card J < Fintype.card I) (f : (I → ℝ) → (J → ℝ))
    (hc : ContinuousOn f {x | ∑ i, |x i| = 1})
    (ho : ∀ x, (∑ i, |x i|) = 1 → f (-x) = - f x) :
    ∃ x, (∑ i, |x i|) = 1 ∧ f x = 0 := by
  by_contra! hn
  have : Nonempty I := Fintype.card_pos_iff.mp ((Nat.zero_le _).trans_lt hd)
  obtain ⟨L,ε,he,hneg,hsep⟩ := Antipodal.exists_label f hc ho hn
  apply hd.not_ge
  apply Antipodal.card_le_of_compatible L ε he
  intro s hs
  exact ⟨fun x hx => hneg x (hs x hx x hx).1.1,
    fun x hx y hy => hsep x y (hs x hx y hy).1.1 (hs y hy x hx).1.1 (hs x hx y hy).2⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- **Borsuk–Ulam.** A continuous map on a positive-radius sphere centered
at zero has the same value at two antipodes when the target has smaller
real dimension than the ambient space. -/
theorem ContinuousOn.exists_eq_antipode {r : ℝ} (hr : 0 < r) {f : E → F}
    (hf : ContinuousOn f (sphere 0 r)) (hd : finrank ℝ F < finrank ℝ E) :
    ∃ x ∈ sphere (0 : E) r, f x = f (-x) := by
  let I := Fin (finrank ℝ E)
  let J := Fin (finrank ℝ F)
  let e : (I → ℝ) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_fintype_fun_eq_card, Fintype.card_fin])
  let g : F ≃L[ℝ] (J → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_fintype_fun_eq_card, Fintype.card_fin])
  let S := {x : I → ℝ | ∑ i, |x i| = 1}
  let u (x : I → ℝ) := (r / ‖e x‖) • e x
  have hne (x) (hx : x ∈ S) : ‖e x‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro he
    have hx0 : x = 0 := e.injective (he.trans (map_zero e).symm)
    simp [S,hx0] at hx
  have hmem : Set.MapsTo u S (sphere 0 r) := by
    intro x hx
    unfold u
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hr.le (norm_nonneg _)), div_mul_cancel₀ _ (hne x hx)]
  have hu : ContinuousOn u S :=
    (continuousOn_const.div e.continuous.continuousOn.norm hne).smul e.continuous.continuousOn
  have hflip (x) : u (-x) = -u x := by simp [u]
  have hflipmem : Set.MapsTo (fun x => -u x) S (sphere 0 r) := by
    intro x hx
    simpa only [mem_sphere_zero_iff_norm, norm_neg] using hmem hx
  let a (x : I → ℝ) := g (f (u x) - f (-u x))
  have ha : ContinuousOn a S := g.continuous.comp_continuousOn
    ((hf.comp hu hmem).sub (hf.comp hu.neg hflipmem))
  obtain ⟨x,hx,hz⟩ := Real.exists_zero_odd_of_sum_abs
    (show Fintype.card J < Fintype.card I by simp [I,J,hd]) a ha
    (fun x _ => by simp [a,hflip])
  exact ⟨u x,hmem hx,sub_eq_zero.mp (g.injective (hz.trans (map_zero g).symm))⟩

/-- A continuous odd map to a space of smaller dimension has a zero
away from the origin. -/
theorem Continuous.exists_ne_zero_of_odd {f : E → F} (hf : Continuous f)
    (ho : ∀ x, f (-x) = - f x) (hd : finrank ℝ F < finrank ℝ E) :
    ∃ x, x ≠ 0 ∧ f x = 0 := by
  obtain ⟨x,hx,h⟩ := hf.continuousOn.exists_eq_antipode zero_lt_one hd
  rw [ho] at h
  have hz : (2 : ℝ) • f x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
  exact ⟨x, fun he => by simp [he] at hx, (smul_eq_zero.mp hz).resolve_left two_ne_zero⟩

