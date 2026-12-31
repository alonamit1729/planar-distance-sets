module

public import Application.RoutedBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Near equality for varying single-block laws

The limits include the signed directional energy, missing mass,
discrepancy uniformly over all graph probes and joint convergence in
probability in the weak topologies. Both label sets and probability
laws can vary. The routing choice precedes all tests and tolerances.
-/

@[expose] public section

open MeasureTheory Real Filter Topology Metric InformationTheory

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "β" => (Module.finrank ℝ K : ℝ)
local notation "EndPt" => (V × V) →ₗ[ℝ] V
local notation "Z" => (sphere (0 : WithLp 2 (ℝ × K)) 1)
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

namespace BlockLaw

variable {J : Type*} {l : Filter J} {j : J → ℕ}
  {ι : J → Type*} [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
  {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}
  {P : ∀ n, BlockLaw K (ι n)}

/-- Hypotheses on the array. The last inequality asks only for the
reverse bound up to vanishing errors. -/
structure NearEquality (P : ∀ n, BlockLaw K (ι n))
    (W : ℕ → Finset (Y → ℝ)) (j : J → ℕ) (l : Filter J) : Prop where
  lists : SliceLists W
  late : Tendsto j l atTop
  cap : Tendsto (fun n => (P n).D) l atTop
  separation : Tendsto (fun n => (P n).M - (P n).D) l atBot
  reverse : ∀ r : ℝ, 0 < r → ∀ᶠ n in l, (P n).deficit (W (j n)) ≤ r

omit [∀ n, Nonempty (ι n)] in
/-- Both truncation corrections vanish and the corrected deficit has
nonpositive upper limit. -/
theorem NearEquality.errors (h : NearEquality P W j l) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in l, (P n).slack (W (j n)) ≤ r ∧ 3 * exp (-2 * (P n).D) ≤ r := by
  have h₁ := tendsto_exp_atBot.comp h.separation
  have h₂ := tendsto_exp_atBot.comp (h.cap.const_mul_atTop_of_neg (show (-2:ℝ) < 0 by norm_num))
  filter_upwards [h.reverse (r/2) (by positivity),
    h₁.eventually (gt_mem_nhds (show 0 < r/10 by positivity)),
    h₂.eventually (gt_mem_nhds (show 0 < r/10 by positivity))] with n hn hM hD
  change exp ((P n).M - (P n).D) < r/10 at hM
  change exp (-2 * (P n).D) < r/10 at hD
  unfold slack
  constructor <;> linarith only [hn,hM,hD,hr]

/-- The same measurable pairing works simultaneously for (3.10) and
every joint posterior neighborhood. The discrepancy is uniform over
all bounded measurable probes, including sequences of varying probes.
No smallness of the endpoint comparison term itself is needed here. -/
theorem NearEquality.limits (h : NearEquality P W j l) (R : ∀ n, (P n).Route) :
    Tendsto (fun n => (R n).energy (W (j n))) l (𝓝 0) ∧
    Tendsto (fun n => (R n).missing) l (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ H : ι n → ι n → Y → ℝ,
      (∀ i k, Measurable (H i k)) → (∀ i k z, |H i k z| ≤ 1) →
        |(R n).discrepancy H| < ε) ∧
    ∀ U ∈ 𝓝 (uniformDirections K, (uniformDirectionPair K).toFiniteMeasure),
      Tendsto (fun n => (R n).exception U) l (𝓝 0) := by
  have ha (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in l,
      |(R n).energy (W (j n))| < ε ∧ |(R n).missing| < ε ∧
      ∀ H : ι n → ι n → Y → ℝ, (∀ i k, Measurable (H i k)) → (∀ i k z, |H i k z| ≤ 1) →
        |(R n).discrepancy H| < ε := by
    let r := min (ε/4) (ε^2/8)
    have hr : 0 < r := by unfold r; positivity
    have he : r ≤ ε/4 := min_le_left _ _
    have hs : r ≤ ε^2/8 := min_le_right _ _
    filter_upwards [h.errors hr, h.late.eventually (route_budget h.lists hr)] with n hn hb
    obtain ⟨_,hl,heq,hd,ht⟩ := hb (R n)
    have hlo : 0 ≤ (R n).energy (W (j n)) + (3 * exp (-2 * (P n).D) + r) :=
      (integral_nonneg (fun y => hl y)).trans_eq heq
    have hzero := ht (fun _ _ _ => 0) (fun _ _ => measurable_const) (by simp)
    have hu : (R n).energy (W (j n)) + 3 * exp (-2 * (P n).D) + (R n).missing ≤ r :=
      (le_add_of_nonneg_right (by positivity)).trans (hzero.trans hn.1)
    refine ⟨abs_lt.mpr ⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩,?_⟩
    · linarith only [hlo,hn.2,he,hε]
    · linarith only [hu,hd,he,hε,exp_pos (-2 * (P n).D)]
    · linarith only [hd,hε]
    · linarith only [hu,hlo,he,hε]
    · intro H hm hh
      apply lt_of_pow_lt_pow_left₀ 2 hε.le
      rw [sq_abs]
      linarith only [(ht H hm hh).trans hn.1,hlo,hd,hs,pow_pos hε 2]
  refine ⟨Metric.tendsto_nhds.mpr (fun ε hε => ?_),
    Metric.tendsto_nhds.mpr (fun ε hε => ?_), fun ε hε => ?_, fun U hU => ?_⟩
  · filter_upwards [ha ε hε] with n hn
    simpa only [Real.dist_eq, sub_zero] using hn.1
  · filter_upwards [ha ε hε] with n hn
    simpa only [Real.dist_eq, sub_zero] using hn.2.1
  · filter_upwards [ha ε hε] with n hn using hn.2.2
  obtain ⟨δ,hδ,hbad⟩ := h.lists.joint_bad_mass hU
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := δ * ε / 4
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [h.errors hr, h.late.eventually (route_budget h.lists hr),
      h.late.eventually hbad] with n hn hb hbad'
  obtain ⟨hi,hl,heq,hd,ht⟩ := hb (R n)
  have hzero := ht (fun _ _ _ => 0) (fun _ _ => measurable_const) (by simp)
  have hu : (R n).energy (W (j n)) + 3 * exp (-2 * (P n).D) + (R n).missing ≤ r :=
    (le_add_of_nonneg_right (by positivity)).trans (hzero.trans hn.1)
  have hbound : δ * (R n).exception U ≤ (R n).energy (W (j n)) + (3 * exp (-2 * (P n).D) + r) :=
    (hbad' (P n).cap hr.le (P n).ref.unit (P n).int (P n).pos (P n).nonneg (P n).prob
      (R n).valid hi hl).trans_eq heq
  have hz : 0 ≤ (R n).exception U := measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hz]
  apply lt_of_mul_lt_mul_left _ hδ.le
  unfold r at hu hr hbound
  linarith only [hu,hd,hbound,hr]

end BlockLaw
end PriceEntropy
