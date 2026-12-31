module

public import Application.PositiveIncrement
public import Application.ResidualTail
import Application.EmbeddingAction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A bounded new coordinate for §7.4

The new embedding is used without the preliminary centering or scaling,
since the free affine term and the positive minimizing width absorb both.
The slope tests are unchanged.
-/
public section
open Finset Filter Real
namespace PriceEntropy
universe u

private theorem residual_affine_match {Y V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (v : Y → V) (z : Y → ℂ) (f : V →L[ℂ] ℂ) (c s : ℂ) (M : Finset (Y × Y))
    (T : V →L[ℂ] V) (u b : ℂ) (t : V)
    (hv : ∀ p ∈ M, v p.2 = T (v p.1)+t) (hz : ∀ p ∈ M, z p.2 = u*z p.1+b) :
    let w := fun x => (z x - (f (v x)+c))/s
    ∃ (g : V →L[ℂ] ℂ) (d : ℂ), ∀ p ∈ M, w p.2 = u*w p.1 + (g (v p.1)+d) := by
  intro w
  refine ⟨s⁻¹ • (u • f - f.comp T), (b + u*c - (f t+c))/s, fun p hp => ?_⟩
  unfold w
  rw [hv p hp,hz p hp,map_add,smul_apply,sub_apply,smul_apply,smul_eq_mul,
    smul_eq_mul,ContinuousLinearMap.comp_apply]
  simp only [div_eq_mul_inv]
  ring

set_option maxHeartbeats 1700000 in
/-- The new residual is normalized on a minimizing sample. Its large
tail has cardinality below the trimming threshold, and it supplies the
required width on the remaining portion of every half-size test.
The full-match affine law holds before and after this deletion. -/
theorem eventually_bounded_increment {A B D₀ C : ℝ}
    (ha : 0 ≤ A) (hb : 1 ≤ B) (hss : SpatialBound B) (htwo : SpatialTwoRichBound D₀)
    (hc : 0 ≤ C) (hst : ComplexGraphLineBound.{u} C) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y : Type u} {Λ F : Type*} [Field F] [Fintype Y] [DecidableEq Y] [DecidableEq Λ]
      (φ τ : F →+* ℂ) (y : Y → F) (E : Finset Y) (l : Y → Λ),
      let z := φ ∘ y
      let n := (Fintype.card Y:ℝ)
      let h := (log L)^100
      let k := exp (L^(3/20:ℝ))
      let J := middleMotions z k
      let M := fun j : ↥J => directMatches z j.val.1 j.val.2
      let X := E.image l
      ∀ (G : Finset ↥J) (a : ↥J → F),
      Subfield.closure (Set.range y) = ⊤ → 0 ∈ Set.range z → 1 ∈ Set.range z →
      (∀ j, φ (a j) = j.val.1) →
      L = log (2*n) → 2 ≤ n → Function.Injective y →
      (X.card:ℝ) ≤ k →
      (∀ i ∈ X, ((E.filter fun y => l y = i).card:ℝ)*X.card ≤ n*exp (h/100)) →
      (∀ j ∈ G, ∀ i ∈ X,
        ((((M j ∩ (E ×ˢ E)).image fun p => (l p.1,l p.2)).filter
          fun v => v.1 = i).card:ℝ) ≤ exp (h/100)) →
      ∀ P ⊆ E, X.Nonempty →
      (∀ i ∈ P.image l, n*exp (-10*h) ≤ ((P.filter fun y => l y = i).card:ℝ)*X.card) →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) → n ≤ 2*P.card →
      ∀ {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (v : Y → V),
      let R := (log L)^400
      (∀ g : V →L[ℂ] ℂ, ‖g‖ = 1 → ∀ c : ℂ,
        ((P.filter fun x => ‖g (v x)-c‖ ≤ exp (-R)).card:ℝ) ≤ n*exp (-(log L)^200)) →
      (∀ x ∈ P, ∀ y ∈ P, l x = l y → ‖v x-v y‖ ≤ exp (-R)/2) →
      ∀ (e : Module.Basis ι ℂ V) (T : ↥J → V →L[ℂ] V) (σ : ι → F →+* ℂ)
        (D : Finset (Y × Y)) (U : Finset ((Y × Y) × (Y × Y))),
      (∀ i, σ i ≠ τ) →
      (D.card:ℝ) ≤ n^2/L^(1/10:ℝ) → (U.card:ℝ) ≤ A*L^(4/25:ℝ)*n^3 →
      (∀ j ∈ G, ∀ i, T j (e i) = σ i (a j) • e i) →
      (∀ j ∈ G, ∃ b : V, ∀ p ∈ M j,
        v p.2 = T j (v p.1)+b) →
      (∀ q ∈ regularComparisons z P D U, ∃ j ∈ G, j.val = directMotion z q) →
      (∀ x ∈ P, ‖v x‖ ≤ 1) →
      (∀ j ∈ G, τ (a j) ≠ 0 ∧ |log ‖τ (a j)‖| ≤ 2071*(log L)^3) →
      (∀ c : ℂ, c ≠ 0 → (∑ j with ‖τ (a j)/c-1‖ ≤ exp (-1035*(log L)^3),
          ((M j ∩ (P ×ˢ P)).card:ℝ)^2) ≤ n^3 * exp (-100*(log L)^3)) →
      ∃ (s : ℝ) (f : V →L[ℂ] ℂ) (c : ℂ) (S : Finset Y),
        let w := fun x => (τ (y x) - (f (v x)+c))/(s:ℂ)
        let P' := P.filter fun x => ‖w x‖ ≤ exp (5*R)
        0 < s ∧ S ⊆ P' ∧ n/L^(3/100:ℝ) ≤ S.card ∧ (∀ x ∈ S, ‖w x‖ ≤ 1) ∧
        (P.card:ℝ)-P'.card < n/L^(3/100:ℝ) ∧
        (∀ j ∈ G, ∃ (g : V →L[ℂ] ℂ) (b : ℂ), ∀ p ∈ M j,
          w p.2 = τ (a j) * w p.1 + (g (v p.1)+b)) ∧
        ∀ S' ⊆ P', n ≤ 2*S'.card → ∀ g : (V × ℂ) →L[ℂ] ℂ, ‖g‖ = 1 →
            ∃ x ∈ S', ∃ t ∈ S', exp (-20*R) ≤ ‖g (v x,w x)-g (v t,w t)‖ := by
  filter_upwards [eventually_positive_increment ha hb hss htwo hc hst,
    eventually_residual_tail ha hb hss htwo, eventually_ge_atTop (1:ℝ)] with L hi htail hl
  intro Y Λ F _ _ _ _ φ τ y E l z n h k J M X G a hgen h₀ h₁ ha' hL hn hy hx
    he hd P hp hX hpop hlen hsize V ι _ _ v R hsmall hdiam e T σ D U
    hne hD hU heig hact hcov hv hlog hslope
  obtain ⟨s,f,c,S,hs,hS,hcard,hunit,_,hwide⟩ :=
    hi φ τ y E l G a hgen h₀ h₁ ha' hL hn hy hx he hd P hp hX hpop hlen hsize
      v hsmall hdiam e T σ D U hne hD hU heig hact hcov
  let w := fun x => (τ (y x) - (f (v x)+c))/(s:ℂ)
  let P' := P.filter fun x => ‖w x‖ ≤ exp (5*R)
  have hw : ∀ j ∈ G, ∃ (g : V →L[ℂ] ℂ) (b : ℂ), ∀ p ∈ M j,
      w p.2 = τ (a j) * w p.1 + (g (v p.1)+b) := by
    obtain ⟨a',t,hcoeff,hmatch⟩ := exists_embedding_action φ y hy k
    intro j hj
    obtain ⟨b,hb'⟩ := hact j hj
    have ea : a j = a' j := φ.injective ((ha' j).trans (hcoeff j).1.symm)
    exact residual_affine_match v (τ ∘ y) f c s (M j) (T j) (τ (a j)) (τ (t j)) b hb'
      (fun p hpm => by rw [ea]; exact hmatch τ j p hpm)
  have hD' := hD.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (rpow_le_rpow_of_exponent_le hl (by norm_num : (2:ℝ)/25 ≤ 1/10)))
  have ho := htail z E S l G hL hn (φ.injective.comp hy) (hS.trans hp) hx he hd
    P hp hS hX hpop v w (fun j => τ (a j)) D U hlen hcard hD' hU hcov hlog
    hslope hunit hv hsmall hdiam hw
  have hsp : S ⊆ P' := fun x hxs => mem_filter.mpr
    ⟨hS hxs,(hunit x hxs).trans (one_le_exp (by unfold R; positivity))⟩
  refine ⟨s,f,c,S,hs,hsp,hcard,hunit,?_,hw,?_⟩
  · change (P.card:ℝ)-P'.card < _
    rw [← Nat.cast_sub (card_le_card (show P' ⊆ P from filter_subset _ _)),
      ← card_sdiff_of_subset (show P' ⊆ P from filter_subset _ _)]
    refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) ho
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨hx,lt_of_not_ge fun h => hx' (mem_filter.mpr ⟨hx,h⟩)⟩
  · intro S' hS' hs'
    exact hwide S' (hS'.trans (filter_subset _ _)) hs'
      (fun x hx' => (mem_filter.mp (hS' hx')).2)

end PriceEntropy
