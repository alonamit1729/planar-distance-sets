module

public import Application.GraphFrame
public import Application.GridEntropy
public import Reusable.InformationTheory.ConditionalWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From geometric grid and graph data to the entropy difference in §4

Fill every fine cell once, keeping the original law unchanged. The reference
uses the actual conditional mixture at occupied cells and the representative
tangent at each empty cell. No boundary exception or decoding argument enters.
-/

@[expose] public section

open MeasureTheory Real Finset InformationTheory

namespace PriceEntropy

variable {X T A ι G : Type*} [DecidableEq ι] [DecidableEq G]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]
  {Q J : ℝ} {W : X × X → ℝ} {cells : Finset ι} {group : ι → G}


/-- Data of a finite part of a nested grid, indexed by fine and direction
labels. The group records the coarse and direction labels. Only occurring
groups are needed. The grid hypothesis is geometric and independent of
all atom probabilities, test functions and smoothing densities. -/
structure NestedGrid (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (cells : Finset ι) (group : ι → G) (Q J : ℝ) where
  region : ι → Set X
  coords : X → Fin (Module.finrank ℝ X) → ℝ
  lower : G → Fin (Module.finrank ℝ X) → ℝ
  count : ∀ j, ((cells.filter fun i => group i = j).card : ℝ) =
    (exp J ^ Module.finrank ℝ X) ^ 2
  meas : ∀ i ∈ cells, MeasurableSet (region i)
  vol : ∀ i ∈ cells, volume.real (region i) = (exp J ^ Module.finrank ℝ X)⁻¹
  disjoint : ∀ j, Set.PairwiseDisjoint (↑(cells.filter fun i => group i = j) : Set ι) region
  diameter : ∀ i ∈ cells, ∀ z ∈ region i, ∀ x ∈ region i, ‖z-x‖ ≤ 80 * Q ^ 2 * exp (-J)
  preserve : MeasurePreserving coords volume volume
  contract : ∀ x z i, |coords x i - coords z i| ≤ ‖x - z‖
  box : ∀ i ∈ cells, ∀ z ∈ region i, ∀ r, lower (group i) r ≤ coords z r ∧
    coords z r ≤ lower (group i) r + exp J

namespace NestedGrid

variable [Fintype G] {s : Finset A} {p : A → ℝ} {Z : A → X} {e : A → (X ≃ₗᵢ[ℝ] WithLp 2 (T × T))}
  {fine : A → ι}

/-- Conditional entropy deficit relative to uniform fine labels within
each coarse and direction group. The sum runs over the full fine grid. -/
noncomputable def deficit (D : ℕ) (J : ℝ) (cells : Finset ι) (group : ι → G)
    (s : Finset A) (p : A → ℝ) (fine : A → ι) : ℝ :=
  let r := fun i => ∑ a ∈ s with fine a = i, p a
  let m := fun j => ∑ i ∈ cells with group i = j, r i
  2 * D * J - (-(∑ i ∈ cells, r i * log (r i / m (group i))))

/-- The actual smoothed output has joint entropy at least the first
entropy plus the exact Gaussian entropy, less the input deficit and
2 exp(−Q). The motion label can depend on the original discrete atom.
Only closeness of orthogonal projectors is needed. -/
theorem entropy (g : NestedGrid X cells group Q J) (h : GraphTest W Q)
    (hQ : 4096 ≤ Q) (hJ : Q ^ 12 ≤ J) (hd : (Module.finrank ℝ X : ℝ) ≤ 80 * Q ^ 2)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hp₁ : ∑ a ∈ s, p a = 1)
    (hf : ∀ a ∈ s, fine a ∈ cells) (hz : ∀ a ∈ s, Z a ∈ g.region (fine a))
    (hm : ∀ j, 0 < ∑ i ∈ cells with group i = j, ∑ a ∈ s with fine a = i, p a)
    (rep : G → (X ≃ₗᵢ[ℝ] WithLp 2 (T × T)))
    (he : ∀ a ∈ s, ‖(e a).firstSubspace.starProjection -
      (rep (group (fine a))).firstSubspace.starProjection‖ ≤ exp (Q ^ 8) * exp (-J) / 2) :
    let D := Module.finrank ℝ X
    let σ := exp (J/8)
    let H := (D : ℝ) / 2 * (log (2 * π) + 2 * log σ + 1)
    let L := fun u : X × X => ∑ a ∈ s, p a *
      (gaussianDifference σ (u.1, Z a) * graphNoise (T := T) W (e a) u.1 (u.2 - Z a))
    let Y := fun x => ∑ a ∈ s, p a * gaussianDifference σ (x, Z a)
    let ν := (volume : Measure X).prod (volume : Measure X)
    Integrable (fun u => L u * log (L u)) ν ∧ Integrable (fun x => Y x * log (Y x)) volume ∧
    (∀ x, (∫ y, L (x,y)) = Y x) ∧
    H - deficit D J cells group s p fine - 2 * exp (-Q) ≤
      -(∫ u, L u * log (L u) ∂ν) + ∫ x, Y x * log (Y x) := by
  intro D σ H L Y ν
  let r := fun i => ∑ a ∈ s with fine a = i, p a
  let F : A ⊕ ι → ι := Sum.elim fine id
  let t := s.disjSum cells
  obtain ⟨hr,hr₁,hF,w,hw,hw₁,hw',-⟩ := exists_conditional_weights_disjSum fine hf hp hp₁
  have hex (i : ι) : ∃ z : X, i ∈ cells → z ∈ g.region i := by
    by_cases hi : i ∈ cells
    · have hne : (g.region i).Nonempty := by
        by_contra! h0
        have hpos : 0 < volume.real (g.region i) := (g.vol i hi).symm ▸ (by positivity)
        simp [h0] at hpos
      exact ⟨hne.some, fun _ => hne.some_mem⟩
    exact ⟨0, fun h => (hi h).elim⟩
  choose center hcenter using hex
  let z := Sum.elim Z center
  let E : A ⊕ ι → (X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) := Sum.elim e (rep ∘ group)
  let k := fun a (u : X × X) => graphNoise W (E a) u.1 (u.2 - z a)
  let d : CellSampling (A ⊕ ι) ι G X := ⟨t,cells,F,group,z,w,k,hF,hw,hw₁⟩
  have hreg (a) (ha : a ∈ t) : z a ∈ g.region (F a) := by
    cases a with
    | inl a => exact hz a (inl_mem_disjSum.mp ha)
    | inr i => exact hcenter i (inr_mem_disjSum.mp ha)
  have hclose (a) (ha : a ∈ t) : ‖(E a).firstSubspace.starProjection -
      (rep (group (F a))).firstSubspace.starProjection‖ ≤ exp (Q ^ 8) * exp (-J) / 2 := by
    cases a with
    | inl a => exact he a (inl_mem_disjSum.mp ha)
    | inr i =>
      simp only [F,E,Sum.elim_inr,id_eq,Function.comp_apply,sub_self,norm_zero]
      positivity
  have hk (a) := h.channel (E a) (z a)
  have hrp (j) := h.channel (rep j) 0
  let gc : GridComparison d Q J := {
    region := g.region
    repr := fun j => graphNoise W (rep j)
    count := g.count
    meas := g.meas
    vol := g.vol
    disjoint := g.disjoint
    diameter := fun a ha => g.diameter _ (hF a ha) _ (hreg a ha)
    nonneg := fun j y v => by
      have hp' : 0 ≤ graphNoise W (rep j) y (v - 0) := (hrp j).2.2.1 (y,v)
      rwa [sub_zero] at hp'
    mass := fun j y => by
      have ht : (∫ v, graphNoise W (rep j) y (v - 0)) = 1 := (hrp j).2.2.2.2.2 y
      simpa only [sub_zero] using ht
    noise_nonneg := fun a _ => (hk a).2.2.1
    support := fun a _ => (hk a).2.2.2.2.1
    perturb := fun a ha u _ v => by
      have hpt := (h.projector _ _ hQ hJ hd (hclose a ha) u.1).2 (u.2-z a) v
      exact (sub_le_iff_le_add'.mp (abs_le.mp hpt).2)
  }
  have ht := gc.entropy (by linarith only [hQ]) hJ hd hr hr₁ hm
    (fun a _ => (hk a).2.1) (fun a _ => (hk a).2.2.2.1) (fun a _ => (hk a).2.2.2.2.2)
    g.preserve g.contract (fun a ha => g.box _ (hF a ha) _ (hreg a ha))
  let P := fun a => r (F a) * w a
  have hsum (B : A ⊕ ι → ℝ) :
      (∑ a ∈ t, P a * B a) = ∑ a ∈ s, p a * B (.inl a) := by
    rw [sum_disjSum]
    have he₁ (a : A) (ha : a ∈ s) : P (.inl a) = p a := hw' _ (inl_mem_disjSum.mpr ha)
    have he₂ (i : ι) (hi : i ∈ cells) : P (.inr i) = 0 := hw' _ (inr_mem_disjSum.mpr hi)
    rw [sum_eq_zero (s := cells) (fun i hi => by rw [he₂ i hi,zero_mul]),add_zero]
    exact sum_congr rfl fun a ha => by rw [he₁ a ha]
  let L' := fun u : X × X => ∑ a ∈ t, P a * (gaussianDifference σ (u.1,z a) * k a u)
  have heL : L' = L := funext fun u => hsum (fun a => gaussianDifference σ (u.1,z a) * k a u)
  obtain ⟨hl,hy,hy',hte⟩ := ht
  have hey : (fun x => ∫ y, L' (x,y)) = Y := funext fun x =>
    (hy' x).trans (hsum (fun a => gaussianDifference σ (x,z a)))
  change Integrable (fun u => L' u * log (L' u)) ν at hl
  let Y' := fun x => ∫ y, L' (x,y)
  change Integrable (fun x => Y' x * log (Y' x)) volume at hy
  change H - deficit D J cells group s p fine - 2 * exp (-Q) ≤
    -(∫ u, L' u * log (L' u) ∂ν) + ∫ x, Y' x * log (Y' x) at hte
  have hyY : Y' = Y := hey
  rw [heL] at hl hey hte
  rw [hyY] at hy hte
  exact ⟨hl,hy,congrFun hey,hte⟩

end NestedGrid
end PriceEntropy
