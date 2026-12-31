module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Measurable polynomials from almost everywhere vanishing differences

The exceptional set can depend on the increments. No local integrability
assumption or choice of a common good base point is required.
-/

public section

open Filter MeasureTheory.Measure

namespace MeasureTheory

/-- A family of essentially constant functions determines a measurable parameter
function if the family is jointly measurable, even for infinite total measure. -/
theorem measurable_of_ae_const_sections {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure Y} [SFinite μ] [NeZero μ] {f : X × Y → ℝ} {g : X → ℝ}
    (hf : Measurable f) (h : ∀ t, ∀ᵐ x ∂μ, f (t, x) = g t) : Measurable g := by
  apply measurable_of_Ioi
  intro r
  let s := f ⁻¹' Set.Ioi r
  have hs : MeasurableSet s := hf measurableSet_Ioi
  have he : g ⁻¹' Set.Ioi r = {t | 0 < μ (Prod.mk t ⁻¹' s)} := by
    ext t
    have hh : Prod.mk t ⁻¹' s =ᵐ[μ] { _y : Y | r < g t } := by
      filter_upwards [h t] with x hx
      change (r < f (t, x)) ↔ (r < g t)
      rw [hx]
    change r < g t ↔ 0 < μ (Prod.mk t ⁻¹' s)
    rw [measure_congr hh]
    by_cases hr : r < g t
    · simpa [hr] using (measure_univ_pos.mpr (NeZero.ne μ))
    · simp [hr]
  rw [he]
  exact measurableSet_lt measurable_const (measurable_measure_prodMk_left hs)

/-- A measurable function invariant almost everywhere under each fixed translation is
essentially constant. The measure need only be nonzero, s-finite and left invariant. -/
theorem ae_eq_const_of_ae_add_right {G F : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] [MeasurableSpace F] [MeasurableEq F]
    {μ : Measure G} [SFinite μ] [NeZero μ] [μ.IsAddLeftInvariant] {f : G → F}
    (hf : Measurable f) (h : ∀ t, ∀ᵐ x ∂μ, f (x + t) = f x) :
    ∃ c, ∀ᵐ x ∂μ, f x = c := by
  have hh : ∀ᵐ x ∂μ, ∀ᵐ t ∂μ, f (x + t) = f x := by
    rw [ae_ae_comm]
    · exact ae_of_all _ h
    · exact measurableSet_eq_fun (hf.comp (measurable_fst.add measurable_snd))
        (hf.comp measurable_fst)
  obtain ⟨x, hx⟩ := hh.exists
  use f x
  simpa using (measurePreserving_add_left μ (-x)).quasiMeasurePreserving.ae hx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]

/-- Measurable functions on finite-dimensional real spaces with vanishing second
differences are affine almost everywhere. Each pair of shifts has its own null set. -/
theorem ae_affine_of_second_difference {f : E → ℝ} (hf : Measurable f)
    (h : ∀ u v, ∀ᵐ x ∂μ, f (x + v + u) - f (x + v) = f (x + u) - f x) :
    ∃ (l : E →ₗ[ℝ] ℝ) (c : ℝ), ∀ᵐ x ∂μ, f x = c + l x := by
  have hc (u : E) : ∃ c, ∀ᵐ x ∂μ, f (x + u) - f x = c :=
    ae_eq_const_of_ae_add_right (f := fun x => f (x + u) - f x)
      ((hf.comp (measurable_id.add measurable_const)).sub hf) (h u)
  choose g hg using hc
  have hadd (u v) : g (u + v) = g u + g v := by
    obtain ⟨x, huv, hu, hv⟩ := ((hg (u + v)).and
      ((hg u).and ((quasiMeasurePreserving_add_right μ u).ae (hg v)))).exists
    change f (x + u + v) - f (x + u) = g v at hv
    rw [add_assoc] at hv
    linear_combination -huv + hu + hv
  have hm : Measurable g :=
    measurable_of_ae_const_sections (f := fun p : E × E => f (p.2 + p.1) - f p.2)
      ((hf.comp (measurable_snd.add measurable_fst)).sub (hf.comp measurable_snd)) hg
  let A := AddMonoidHom.mk' g hadd
  let l := A.toRealLinearMap (Measure.AddMonoidHom.continuous_of_measurable A hm)
  have hi (u : E) : ∀ᵐ x ∂μ, f (x + u) - l (x + u) = f x - l x := by
    filter_upwards [hg u] with x hx
    change f (x + u) - f x = l u at hx
    rw [map_add]
    linear_combination hx
  obtain ⟨c, hc'⟩ := ae_eq_const_of_ae_add_right (hf.sub l.continuous.measurable) hi
  refine ⟨l.toLinearMap, c, ?_⟩
  filter_upwards [hc'] with x hx
  exact sub_eq_iff_eq_add.mp hx

/-- A measurable function on a finite-dimensional real vector space whose third
differences vanish almost everywhere for each triple of shifts agrees almost
everywhere with a quadratic polynomial, including its affine terms. -/
theorem ae_quadratic_of_third_difference {f : E → ℝ} (hf : Measurable f)
    (h : ∀ u v w, ∀ᵐ x ∂μ,
      (f (x + w + v + u) - f (x + w + v)) - (f (x + w + u) - f (x + w)) =
      (f (x + v + u) - f (x + v)) - (f (x + u) - f x)) :
    ∃ (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (l : E →ₗ[ℝ] ℝ) (c : ℝ),
      (∀ u v, B u v = B v u) ∧ ∀ᵐ x ∂μ, f x = c + l x + B x x := by
  have hd (u : E) : ∃ (l : E →ₗ[ℝ] ℝ) (c : ℝ), ∀ᵐ x ∂μ, f (x + u) - f x = c + l x :=
    ae_affine_of_second_difference (f := fun x => f (x + u) - f x)
      ((hf.comp (measurable_id.add measurable_const)).sub hf) (h u)
  choose L d hL using hd
  have pp (u v : E) : ∀ᵐ x ∂μ,
      (f (x + v + u) - f (x + v)) - (f (x + u) - f x) = L u v := by
    filter_upwards [hL u, (quasiMeasurePreserving_add_right μ v).ae (hL u)] with x hx hy
    change f (x + v + u) - f (x + v) = d u + L u (x + v) at hy
    rw [hy, hx, map_add]
    ring
  have sym (u v : E) : L u v = L v u := by
    obtain ⟨x, hx, hy⟩ := ((pp u v).and (pp v u)).exists
    rw [add_right_comm x v u] at hx
    linear_combination hy - hx
  let B := LinearMap.mk₂ ℝ (fun u v => L u v / 2)
    (by intro x y z; rw [sym (x + y), map_add, sym z x, sym z y, add_div])
    (by intro t x y; rw [sym (t • x), map_smul, sym y x, smul_eq_mul, mul_div_assoc, smul_eq_mul])
    (by intro x y z; rw [map_add, add_div])
    (by intro t x y; rw [map_smul, smul_eq_mul, mul_div_assoc, smul_eq_mul])
  have bs (u v : E) : B u v = B v u := congrArg (· / 2) (sym u v)
  have hB : Continuous (fun x => B x x) :=
    B.toContinuousBilinearMap.continuous.clm_apply continuous_id
  have ha (u v : E) : ∀ᵐ x ∂μ,
      (f (x + v + u) - B (x + v + u) (x + v + u)) - (f (x + v) - B (x + v) (x + v)) =
      (f (x + u) - B (x + u) (x + u)) - (f x - B x x) := by
    filter_upwards [pp u v] with x hx
    have eq : B u v = L u v / 2 := rfl
    simp only [map_add, LinearMap.add_apply, bs v u, eq]
    linear_combination hx
  obtain ⟨l, c, hc⟩ := ae_affine_of_second_difference (hf.sub hB.measurable) ha
  refine ⟨B, l, c, bs, ?_⟩
  filter_upwards [hc] with x hx
  exact sub_eq_iff_eq_add.mp hx

open scoped fwdDiff

section Differences
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] {ν : Measure G} [SFinite ν] [ν.IsAddLeftInvariant]

private theorem diff_comp {f g : G → ℝ} (u : G) (h : f =ᵐ[ν] g) :
    Δ_[u] f =ᵐ[ν] Δ_[u] g := by
  filter_upwards [h, (quasiMeasurePreserving_add_right ν u).ae h] with x hx hy
  exact congrArg₂ (· - ·) hy hx

omit [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] in
private theorem diff_swap (u v : G) (f : G → ℝ) : Δ_[u] (Δ_[v] f) = Δ_[v] (Δ_[u] f) := by
  funext x
  simp only [fwdDiff, add_right_comm x u v]
  ring

private theorem diff_zero (u : G) {f : G → ℝ} (h : f =ᵐ[ν] 0) : Δ_[u] f =ᵐ[ν] 0 := by
  have hz : Δ_[u] (0 : G → ℝ) = 0 := fwdDiff_const u 0
  exact (diff_comp u h).trans (EventuallyEq.of_eq hz)

omit [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite ν] [ν.IsAddLeftInvariant] in
private theorem shift_choice {f g : G → ℝ} {u v : G}
    (h : ∀ᵐ x ∂ν, f (x + u) = f (x + v) ∧ g (x + v) = g x) :
    Δ_[u] f =ᵐ[ν] Δ_[v] f ∧ Δ_[v] g =ᵐ[ν] 0 := by
  constructor
  · filter_upwards [h] with x hx
    exact congrArg (· - f x) hx.1
  · filter_upwards [h] with x hx
    exact sub_eq_zero.mpr hx.2

/-- If a sum of three functions can be shifted by arbitrary amounts while keeping any
one chosen summand fixed (by changing the shift), its third differences vanish.
All equalities are only required almost everywhere, separately for each shift. -/
theorem third_difference_of_three_summands {f g₁ g₂ g₃ : G → ℝ}
    (he : f =ᵐ[ν] g₁ + g₂ + g₃)
    (h₁ : ∀ u, ∃ v, ∀ᵐ x ∂ν, f (x + u) = f (x + v) ∧ g₁ (x + v) = g₁ x)
    (h₂ : ∀ u, ∃ v, ∀ᵐ x ∂ν, f (x + u) = f (x + v) ∧ g₂ (x + v) = g₂ x)
    (h₃ : ∀ u, ∃ v, ∀ᵐ x ∂ν, f (x + u) = f (x + v) ∧ g₃ (x + v) = g₃ x)
    (u v w : G) : Δ_[w] (Δ_[v] (Δ_[u] f)) =ᵐ[ν] 0 := by
  obtain ⟨a, ha⟩ := h₁ u
  obtain ⟨b, hb⟩ := h₂ v
  obtain ⟨c, hc⟩ := h₃ w
  obtain ⟨ea, za⟩ := shift_choice ha
  obtain ⟨eb, zb⟩ := shift_choice hb
  obtain ⟨ec, zc⟩ := shift_choice hc
  apply (diff_comp w (diff_comp v ea)).trans
  rw [diff_swap v a]
  apply (diff_comp w (diff_comp a eb)).trans
  rw [diff_swap w a, diff_swap w b]
  apply (diff_comp a (diff_comp b ec)).trans
  apply (diff_comp a (diff_comp b (diff_comp c he))).trans
  simp only [fwdDiff_add]
  have za' : Δ_[a] (Δ_[b] (Δ_[c] g₁)) =ᵐ[ν] 0 := by
    rw [diff_swap a b, diff_swap a c]
    exact diff_zero b (diff_zero c za)
  have zb' : Δ_[a] (Δ_[b] (Δ_[c] g₂)) =ᵐ[ν] 0 := by
    rw [diff_swap b c]
    exact diff_zero a (diff_zero c zb)
  simpa only [add_zero] using (za'.add zb').add (diff_zero a (diff_zero b zc))

end Differences

/-- A measurable sum of three ridge functions is essentially quadratic when its
periods together with those of each summand span the domain, in the sense that
any shift on the sum can be realized by a period of that summand. -/
theorem ae_quadratic_of_three_summands {f g₁ g₂ g₃ : E → ℝ} (hf : Measurable f)
    (he : f =ᵐ[μ] g₁ + g₂ + g₃)
    (h₁ : ∀ u, ∃ v, ∀ᵐ x ∂μ, f (x + u) = f (x + v) ∧ g₁ (x + v) = g₁ x)
    (h₂ : ∀ u, ∃ v, ∀ᵐ x ∂μ, f (x + u) = f (x + v) ∧ g₂ (x + v) = g₂ x)
    (h₃ : ∀ u, ∃ v, ∀ᵐ x ∂μ, f (x + u) = f (x + v) ∧ g₃ (x + v) = g₃ x) :
    ∃ (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (l : E →ₗ[ℝ] ℝ) (c : ℝ),
      (∀ u v, B u v = B v u) ∧ ∀ᵐ x ∂μ, f x = c + l x + B x x := by
  apply ae_quadratic_of_third_difference hf
  intro u v w
  filter_upwards [third_difference_of_three_summands he h₁ h₂ h₃ u v w] with x hx
  exact sub_eq_zero.mp hx

/-- A parallelogram identity forces a measurable function to be essentially quadratic.
Four functions factor almost everywhere through two jointly surjective additive
coordinates and their sum and difference. No integrability or regularity of the
factor functions is required. -/
theorem ae_quadratic_of_parallelogram_factors {F : Type*} [AddCommGroup F]
    (s t : E →+ F) (hst : ∀ x y, ∃ u, s u = x ∧ t u = y)
    {a c p q : E → ℝ} (ha : Measurable a)
    (he : ∀ᵐ z ∂μ, p z + q z = 2 * (a z + c z))
    {A C P Q : F → ℝ}
    (hA : ∀ᵐ z ∂μ, a z = A (s z)) (hC : ∀ᵐ z ∂μ, c z = C (t z))
    (hP : ∀ᵐ z ∂μ, p z = P (s z + t z)) (hQ : ∀ᵐ z ∂μ, q z = Q (s z - t z)) :
    ∃ (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (l : E →ₗ[ℝ] ℝ) (b : ℝ),
      (∀ u v, B u v = B v u) ∧ ∀ᵐ x ∂μ, a x = b + l x + B x x := by
  have transfer (u v : E) (e : s v = s u) : ∀ᵐ z ∂μ, a (z + u) = a (z + v) := by
    filter_upwards [(quasiMeasurePreserving_add_right μ u).ae hA,
      (quasiMeasurePreserving_add_right μ v).ae hA] with z hz hw
    exact hz.trans
      ((congrArg A (show s (z + u) = s (z + v) by rw [map_add, map_add, e])).trans hw.symm)
  apply ae_quadratic_of_three_summands (μ := μ) (g₁ := fun z => p z / 2)
    (g₂ := fun z => q z / 2) (g₃ := fun z => -c z) ha
  · filter_upwards [he] with z hz
    change a z = p z / 2 + q z / 2 + -c z
    linear_combination -hz / 2
  · intro u
    obtain ⟨v, hv, kv⟩ := hst (s u) (-s u)
    refine ⟨v, (transfer u v hv).and ?_⟩
    filter_upwards [hP, (quasiMeasurePreserving_add_right μ v).ae hP] with z hz hw
    change p (z + v) = P (s (z + v) + t (z + v)) at hw
    rw [hw, hz, map_add, map_add, hv, kv, add_add_add_comm, add_neg_cancel, add_zero]
  · intro u
    obtain ⟨v, hv, kv⟩ := hst (s u) (s u)
    refine ⟨v, (transfer u v hv).and ?_⟩
    filter_upwards [hQ, (quasiMeasurePreserving_add_right μ v).ae hQ] with z hz hw
    change q (z + v) = Q (s (z + v) - t (z + v)) at hw
    rw [hw, hz, map_add, map_add, hv, kv, add_sub_add_right_eq_sub]
  · intro u
    obtain ⟨v, hv, kv⟩ := hst (s u) 0
    refine ⟨v, (transfer u v hv).and ?_⟩
    filter_upwards [hC, (quasiMeasurePreserving_add_right μ v).ae hC] with z hz hw
    change c (z + v) = C (t (z + v)) at hw
    rw [hw, hz, map_add, kv, add_zero]

end MeasureTheory
