module

public import Application.SelectedUpper
public import Application.GaussianBlocks
public import Application.ComparisonEntropy
public import Application.ObstructionLimit
import Mathlib.Tactic.Choose

/-!
# The finite affine obstruction

The strictness constants are chosen before all geometric scales,
comparison laws and lengths. Only the geometric assumptions on the
ordered matches and the actual auxiliary coordinates remain.
-/

public section

open MeasureTheory Real Finset InformationTheory WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 7000000

/-- Finite quantitative obstruction for a fixed collection of fields.
The incidence data enter through MiddleGeometry, which is available
for planar comparisons subject to the spatial incidence theorem. -/
theorem finite_affine_obstruction {F : Type} [Fintype F] [Nonempty F] (K : F → Type)
    [∀ f, RCLike (K f)] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ Q : ℝ in atTop,
    ∀ (l : ℕ → F) {α γ Y κ Λ : Type} [Fintype α] [Fintype γ] [Nonempty γ] [DecidableEq γ]
      [Fintype Y] [DecidableEq Y] [DecidableEq κ] [Fintype Λ] [DecidableEq Λ]
      {L : ℕ} {J V C₀ n C A : ℝ} {d : α → ℝ} {t : α → γ}
      {z : α → (Y × Y) × (Y × Y)} {M : γ → Finset (Y × Y)} {tr : Finset γ}
      {S : Finset (Y × Y)} {cells : Finset κ} {group : κ → Λ} {fine : α → κ}
    (_P : AffineCoordinates (fun i => K (l i)) L Q J V C₀ d t z M S cells group fine)
    (_h : MiddleGeometry M tr n (exp (log (2 * n) ^ (3 / 20 : ℝ))) C)
    (_hk : (8 * C) ^ 2 ≤ exp (log (2 * n) ^ (3 / 20 : ℝ)))
    (_hV : Q ^ 30 ≤ V) (_hVL : V ≤ log (2 * n) ^ (2 / 25 : ℝ))
    (_hJ : Q ^ 12 ≤ J) (_hr : (L : ℝ) ≤ 10 * Q ^ 2)
    (_ht : Function.Surjective t) (_hp : ∀ i, 0 < d i) (_hp₁ : ∑ i, d i = 1)
    (_hsq : ∑ i, d i ^ 2 ≤ exp A / (n ^ 3 * log (2 * n)))
    (_hz : ∀ i, z i ∈ (M (t i) ∩ S) ×ˢ (M (t i) ∩ S))
    (_hi : ∀ i j, t i = t j → z i = z j → i = j)
    (_h₀ : 0 ≤ C₀) (_ha : 1 ≤ A)
    (_hA : A ≤ log (exp (log (2 * n) ^ (3 / 20 : ℝ))) / 6)
    (_hL : 12 * log (2 * log (2 * n)) ≤ log (exp (log (2 * n) ^ (3 / 20 : ℝ)))),
    let Δ := NestedGrid.deficit (Module.finrank ℝ (Past (fun i => K (l i)) L)) J cells group univ d fine
    L * δ ≤ 2 * A + 5 * log C + 3 * log V + 35 + Δ / 2 +
      (4 + 2 * log (40 * C ^ 2) + √(40 * C ^ 2)) * A +
      L * (C₀ ^ 2 * exp (-17 * J / 4) + 8 * L * exp (-4 * J)) := by
  choose W hW using fun f => exists_sliceLists (K f)
  obtain ⟨N,δ,hδ,H⟩ := gaussian_blocks (K := K) hW
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_packed_tests hW N] with Q hq
  obtain ⟨hQ,hD,hM,hw⟩ := hq
  intro l α γ Y κ Λ _ _ _ _ _ _ _ _ _ L J V C₀ n C A d t z M tr S cells group fine
    P h hk hV hVL hJ hr ht hp hp₁ hsq hz hi h₀ ha hA hL Δ
  obtain ⟨m,w,B,hB,Hg⟩ := H N le_rfl (Q^6) hD l P.u P.unit
  obtain ⟨g,hg,Hl⟩ := Hg L d (fun i => (z i).1) t ht hp hp₁ P.loc P.X P.C P.ξ P.χ
    (exp (J / 8)) (Q^4) (exp_pos _) hM P.left P.right P.orthogonal P.left_det P.right_det
  let ρ (_ : ℕ) := C₀ * exp (-2 * J)
  let τ (_ : ℕ) := exp (-2 * J)
  have hlow := (Hl ρ τ P.intercept P.slope P.residual P.small).2
  have hup := P.predictive_upper h hk hQ hV hVL hJ hr ht hp hp₁ hsq hz hi w B
    (fun i k => ⟨hw _ _ (hB i k).1,(hB i k).2⟩) g hg
  have hmi := h.endpoint_entropy (s := univ) (motion := t) (a := fun i => (z i).1)
    (b := fun i => (z i).2) (P := d)
    (fun i _ j _ e => hi i j (congrArg Prod.fst e) (congrArg Prod.snd e))
    (fun i _ => ⟨(mem_inter.mp (mem_product.mp (hz i)).1).1,
      (mem_inter.mp (mem_product.mp (hz i)).2).1⟩)
    (fun i _ => (hp i).le) hp₁ hsq ha hA hL
  have he := sum_prediction_le (r := L) (J := J) (C₀ := C₀) (ρ := ρ) (τ := τ)
    (h := fun i => Module.finrank ℝ (Past (fun i => K (l i)) i))
    (fun i _ => ⟨mul_nonneg h₀ (exp_pos _).le, le_rfl⟩)
    (fun i _ => ⟨(exp_pos _).le, le_rfl⟩)
    (fun i hi => (past_dimension_le (fun i => K (l i)) i).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi.le) (by norm_num)))
  exact hlow.trans (add_le_add (add_le_add hup (hmi.1.trans hmi.2)) he)

end PriceEntropy
