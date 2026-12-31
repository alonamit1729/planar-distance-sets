module

public import Application.AdaptiveGrid
public import Application.AffineEntropy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The finite affine-graph lower bound with a comparison plane

Use the actual atomic law in the grid argument and exactly its conditional
pushforward in the incidence argument. The test and the first marginal
remain fixed when moving the plane in the normalizer. The comparison plane
may in particular be the orthogonal sum of block tangents.
-/

public section

open MeasureTheory Real Finset InformationTheory

namespace PriceEntropy

variable {X T : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]
  {Q J : ℝ} {W : X × X → ℝ}

private theorem log_score_move (h : GraphTest W Q)
    (hQ : 4096 ≤ Q) (hJ : Q ^ 12 ≤ J) (hd : (Module.finrank ℝ X : ℝ) ≤ 80 * Q ^ 2)
    (e f : X ≃ₗᵢ[ℝ] WithLp 2 (T × T))
    (he : ‖e.firstSubspace.starProjection - f.firstSubspace.starProjection‖ ≤
      exp (Q ^ 8) * exp (-J) / 2)
    {y : X → ℝ} (hy : ∀ x, 0 ≤ y x) (hy₁ : (∫ x, y x) = 1)
    (hi : Integrable (fun x => y x * (log (y x) + log (graphC W e x))) volume) :
    Integrable (fun x => y x * (log (y x) + log (graphC W f x))) volume ∧
    (∫ x, y x * (log (y x) + log (graphC W f x))) ≤
      (∫ x, y x * (log (y x) + log (graphC W e x))) + exp (-Q) := by
  have hm (a : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) : Measurable (graphC W a) :=
    (graph_sections one_pos a 0 W (graphRho W a) (graphC W a) h.measurable
      h.nonneg h.height h.supp (fun _ _ => rfl) (fun _ => rfl) (h.channel a 0).1).2.2.1
  let E := fun x => log (graphC W f x) - log (graphC W e x)
  have hE (x) : ‖E x‖ ≤ exp (-Q) := by
    unfold E
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (h.projector e f hQ hJ hd he x).1
  have hyi := integrable_of_integral_eq_one hy₁
  have hiE : Integrable (fun x => y x * E x) volume :=
    hyi.mul_bdd ((hm f).log.sub (hm e).log).aestronglyMeasurable (ae_of_all _ hE)
  have ht := integral_mono hiE (hyi.mul_const (exp (-Q))) (fun x =>
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      (hE x))) (hy x))
  rw [integral_mul_const, hy₁, one_mul] at ht
  rw [show (fun x => y x * (log (y x) + log (graphC W f x))) =
    (fun x => y x * (log (y x) + log (graphC W e x))) + (fun x => y x * E x) from
      funext fun x => by simp only [Pi.add_apply,E]; ring]
  rw [integral_add' hi hiE]
  exact ⟨hi.add hiE,add_le_add_right ht _⟩

variable {Y G ι : Type*} [DecidableEq Y] [Fintype G] [DecidableEq G]
    {M : G → Finset Y} {tr : Finset G} {n C A V : ℝ}
    {s : Finset ι} {P : ι → ℝ} {g : ι → G} {z : ι → Y × Y} {S : Finset Y}
    {Z : Y → X}

omit [Fintype G] in
private theorem push_score (hp : ∀ i ∈ s, 0 < P i)
    (hz : ∀ i ∈ s, z i ∈ (M (g i) ∩ S) ×ˢ (M (g i) ∩ S))
    (j : G) (F : Y × Y → ℝ) :
    let m := ∑ i ∈ s with g i = j, P i
    let law := fun a => (∑ i ∈ s with g i = j ∧ z i = a, P i) / m
    m * ∑ a ∈ (M j ∩ S) ×ˢ (M j ∩ S), law a * F a =
      ∑ i ∈ s with g i = j, P i * F (z i) := by
  intro m law
  let t := s.filter fun i => g i = j
  by_cases h : t.Nonempty
  · have hm : 0 < m := sum_pos (fun i hi => hp i (mem_filter.mp hi).1) h
    have hmap (i) (hi : i ∈ t) : z i ∈ (M j ∩ S) ×ˢ (M j ∩ S) :=
      (mem_filter.mp hi).2 ▸ hz i (mem_filter.mp hi).1
    rw [← sum_fiberwise_of_maps_to hmap (fun i => P i * F (z i)),mul_sum]
    refine sum_congr rfl fun a _ => ?_
    unfold law
    rw [← mul_assoc, mul_div_cancel₀ _ hm.ne', sum_mul]
    unfold t
    rw [filter_filter]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2.2]
  · have ht : (s.filter fun i => g i = j) = ∅ := not_nonempty_iff_eq_empty.mp h
    simp [m,ht]

variable [Fintype Y] {κ Λ : Type*} [DecidableEq κ] [Fintype Λ] [DecidableEq Λ]
  {cells : Finset κ} {group : κ → Λ} {fine : ι → κ}

/-- Finite form of the affine entropy comparison just before the block
factorization in (4.10). The law is on its positive support. Motion labels
may still have zero mass. The two projector estimates are separate, for
the rounded grid direction label and for the final comparison plane. -/
theorem MiddleGeometry.affine_grid
    (h : MiddleGeometry M tr n (exp (log (2 * n) ^ (3 / 20 : ℝ))) C)
    (hk : (8 * C) ^ 2 ≤ exp (log (2 * n) ^ (3 / 20 : ℝ)))
    (hQ : 4096 ≤ Q) (hV : Q ^ 30 ≤ V) (hVL : V ≤ log (2 * n) ^ (2 / 25 : ℝ))
    (hJ : Q ^ 12 ≤ J) (hd : (Module.finrank ℝ X : ℝ) ≤ 80 * Q ^ 2)
    (hp : ∀ i ∈ s, 0 < P i) (hp₁ : ∑ i ∈ s, P i = 1)
    (hsq : ∑ i ∈ s, P i ^ 2 ≤ exp A / (n ^ 3 * log (2 * n)))
    (hz : ∀ i ∈ s, z i ∈ (M (g i) ∩ S) ×ˢ (M (g i) ∩ S))
    (hi : ∀ i ∈ s, ∀ j ∈ s, g i = g j → z i = z j → i = j)
    (e f : G → X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) (b : G → T)
    (hZ : ∀ a ∈ S, ‖Z a‖ ≤ 2 * exp V)
    (hg : ∀ j, ∀ a ∈ M j ∩ S, (e j (Z a)).snd = b j)
    (hw : GraphTest W Q) (grid : NestedGrid X cells group Q J)
    (hf : ∀ i ∈ s, fine i ∈ cells)
    (hcell : ∀ i ∈ s, Z (z i).1 ∈ grid.region (fine i))
    (hm : ∀ j, 0 < ∑ a ∈ cells with group a = j, ∑ i ∈ s with fine i = a, P i)
    (rep : Λ → X ≃ₗᵢ[ℝ] WithLp 2 (T × T))
    (hrep : ∀ i ∈ s, ‖(e (g i)).firstSubspace.starProjection -
      (rep (group (fine i))).firstSubspace.starProjection‖ ≤ exp (Q ^ 8) * exp (-J) / 2)
    (hcomp : ∀ j, ‖(e j).firstSubspace.starProjection - (f j).firstSubspace.starProjection‖ ≤
      exp (Q ^ 8) * exp (-J) / 2) :
    let σ := exp (J / 8)
    let D := Module.finrank ℝ X
    let hN := (D : ℝ) / 4 * (log (2 * π) + 2 * log σ + 1)
    let Δ := NestedGrid.deficit D J cells group s P fine
    let m := fun j => ∑ i ∈ s with g i = j, P i
    let law := fun j a => (∑ i ∈ s with g i = j ∧ z i = a, P i) / m j
    let y := fun j => firstOutput (M j ∩ S) (law j) σ Z
    let Y₀ := fun x => ∑ i ∈ s, P i * gaussianDifference σ (x, Z (z i).1)
    let c := fun j => graphC W (f j)
    let B := testConstant C (V ^ (3 / 2 : ℝ)) * (4 * exp (exp (-Q)) + 1)
    let U := exp (exp (-Q)) + exp (-Q)
    (∀ j x, 0 < c j x) ∧ Integrable (fun x => Y₀ x * log (Y₀ x)) volume ∧
    (∀ j, 0 < m j → Integrable (fun x => y j x * (log (y j x) + log (c j x))) volume) ∧
    (∑ j, m j * ∫ x, y j x * (log (y j x) + log (c j x))) + hN -
      (∫ x, Y₀ x * log (Y₀ x)) / 2 ≤
      2 * A + log (80 * C ^ 2) + log B + log U / 2 + Δ / 2 + 3 * exp (-Q) := by
  intro σ D hN Δ m law y Y₀ c B U
  have hs : 0 < σ := exp_pos _
  have hp' (i) (hi : i ∈ s) := (hp i hi).le
  have hu (u) : W u ≤ exp (Q^11) := by
    refine (hw.height u).trans (exp_le_exp.mpr ?_)
    rw [pow_succ Q 10,mul_comm (Q^10)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hQ]) (by positivity)
  obtain ⟨-, -, hiY, hA⟩ := h.affine_entropy hk (by linarith only [hQ] : 4 ≤ Q) hV hVL hJ hd
    hp' hp₁ hsq (fun i h _ => hz i h) (fun i h _ j h' _ => hi i h j h') e b hZ hg
    hw.measurable hw.nonneg hu hw.supp hw.power
  obtain ⟨-,hi₀,-,hG⟩ := grid.entropy (e := fun i => e (g i)) (Z := fun i => Z (z i).1)
    hw hQ hJ hd hp' hp₁ hf hcell hm rep hrep
  let L := fun u : X × X => ∑ i ∈ s, P i *
    (gaussianDifference σ (u.1,Z (z i).1) * graphNoise W (e (g i)) u.1 (u.2 - Z (z i).1))
  let k := fun j => matchKernel σ Z (shiftedTest S Z W)
    (normalFactor (e j) (b j) (graphRho W (e j))) (fun u => graphC W (e j) u.1)
  let L' := fun u => ∑ j, m j * mixtureDensity ((M j ∩ S) ×ˢ (M j ∩ S)) (law j) (k j) u
  have hLL : L' = L := by
    funext u
    have hmap (i) (_ : i ∈ s) : g i ∈ univ := mem_univ _
    unfold L L'
    rw [← sum_fiberwise_of_maps_to hmap (fun i => P i * (gaussianDifference σ (u.1,Z (z i).1) *
      graphNoise W (e (g i)) u.1 (u.2 - Z (z i).1)))]
    refine sum_congr rfl fun j _ => ?_
    refine (push_score hp hz j (fun a => k j a u)).trans ?_
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi,hij⟩ := mem_filter.mp hi
    have ha := (mem_product.mp (hz i hi)).1
    rw [hij] at ha
    rw [hij]
    unfold k matchKernel shiftedTest normalFactor graphNoise
    rw [ite_eq_left (mem_inter.mp ha).2, map_sub]
    change _ = P i * (_ * (W _ * graphRho W (e j) _ ((e j u.2).snd - (e j (Z (z i).1)).snd) / _))
    rw [hg j _ ha]
  let ν := (volume : Measure X).prod (volume : Measure X)
  let score := fun (a : G → X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) j x =>
    y j x * (log (y j x) + log (graphC W (a j) x))
  let E := 2 * A + log (80 * C ^ 2) + log B + log U / 2
  change (∑ j, m j * ∫ x, score e j x) - (∫ u, L' u * log (L' u) ∂ν) / 2 ≤ E + exp (-Q) at hA
  rw [hLL] at hA
  have hm₀ (j) : 0 ≤ m j := sum_nonneg fun i hi => hp' i (mem_filter.mp hi).1
  have hm₁ : ∑ j, m j = 1 :=
    (sum_fiberwise_of_maps_to (t := univ) (s := s) (fun i _ => mem_univ (g i)) P).trans hp₁
  have hmove (j) (hj : 0 < m j) :
      Integrable (score f j) volume ∧ (∫ x, score f j x) ≤ (∫ x, score e j x) + exp (-Q) := by
    have hnn (a : Y × Y) : 0 ≤ law j a :=
      div_nonneg (sum_nonneg fun i hi => hp' i (mem_filter.mp hi).1) hj.le
    have hy (x) : 0 ≤ y j x :=
      sum_nonneg fun a _ => mul_nonneg (hnn a) (gaussianDifference_nonneg hs _)
    have hy₁ : (∫ x, y j x) = 1 := by
      let t := (M j ∩ S) ×ˢ (M j ∩ S)
      have hz₁ (a : Y × Y) : (∫ x, gaussianDifference σ (x, Z a.1)) = 1 :=
        integral_radialGaussian_sub (Z a.1) hs
      have ht (a) (_ : a ∈ t) := (integrable_of_integral_eq_one (hz₁ a)).const_mul (law j a)
      refine (integral_finsetSum _ ht).trans ?_
      simp_rw [integral_const_mul, hz₁]
      apply mul_left_cancel₀ hj.ne'
      rw [mul_one]
      exact (push_score hp hz j (fun _ => 1)).trans (by simp [m])
    exact log_score_move hw hQ hJ hd (e j) (f j) (hcomp j) hy hy₁ (hiY j hj)
  refine ⟨fun j => (hw.channel (f j) 0).1, hi₀, fun j hj => (hmove j hj).1, ?_⟩
  have hcost : (∑ j, m j * ∫ x, score f j x) ≤ (∑ j, m j * ∫ x, score e j x) + exp (-Q) := by
    calc
      _ ≤ ∑ j, m j * ((∫ x, score e j x) + exp (-Q)) := by
        refine sum_le_sum fun j _ => ?_
        rcases (hm₀ j).eq_or_lt with hj|hj
        · simp [← hj]
        exact mul_le_mul_of_nonneg_left (hmove j hj).2 hj.le
      _ = _ := by simp only [mul_add,sum_add_distrib,← sum_mul,hm₁,one_mul]
  have hH : (D : ℝ) / 2 * (log (2 * π) + 2 * log σ + 1) = 2 * hN := by unfold hN; ring
  change (D : ℝ) / 2 * (log (2 * π) + 2 * log σ + 1) - Δ - 2 * exp (-Q) ≤
    -(∫ u, L u * log (L u) ∂ν) + ∫ x, Y₀ x * log (Y₀ x) at hG
  rw [hH] at hG
  change (∑ j, m j * ∫ x, score f j x) + hN - (∫ x, Y₀ x * log (Y₀ x)) / 2 ≤
    E + Δ / 2 + 3 * exp (-Q)
  linarith only [hcost,hG,hA]

end PriceEntropy
