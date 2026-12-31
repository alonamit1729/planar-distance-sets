module

public import Application.EmbeddingWidth
public import Reusable.Analysis.ProductDiameter
public import Reusable.Analysis.NormalizedResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A positive minimal width and a diameter certificate for the enlarged chart

The diameter certificate is valid on subsets of the bounded part of the
residual. Its conclusion does not assert that this part is large.
-/
public section
open Filter Real Finset
namespace PriceEntropy
universe u

private theorem increment_parameters {R H : ℝ} (hR : 2 ≤ R) (hH : 2 ≤ H) :
    exp (-10*R) ≤ 1/2 ∧
      2*(exp (-20*R)+exp (-10*R)*(2*exp (5*R))) ≤ exp (-R) ∧
      exp (-20*R) / exp (-10*R) < 1 ∧ exp (-H) < 1/2 := by
  have h₁ : exp (-H) < 1/2 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num)
      (lt_of_lt_of_le (by linarith only [hH] : 2 < H+1) (add_one_le_exp H))
  refine ⟨?_,?_,?_,h₁⟩
  · rw [show -10*R = -(10*R) by ring,exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((by linarith only [hR] : 2 ≤ 10*R+1).trans (add_one_le_exp _))
  · rw [mul_left_comm (exp _) 2,← exp_add]
    have h₂ : exp (-20*R) ≤ exp (-10*R + 5*R) :=
      exp_le_exp.mpr (by linarith only [hR])
    have h₃ : 6*exp (-10*R+5*R) ≤ exp (-R) := by
      rw [← exp_log (by norm_num : (0:ℝ)<6),← exp_add]
      exact exp_le_exp.mpr (by linarith only [hR, log_le_self (by norm_num : (0:ℝ) ≤ 6)])
    linarith only [h₂,h₃]
  · rw [div_lt_one (exp_pos _)]
    exact exp_lt_exp.mpr (by linarith only [hR])

/-- A best normalized residual has the new width property on every
half-size subset where its modulus is bounded, relative to the original
size parameter `n`. The strict sample-size inequality is not needed. -/
theorem residual_diameter {Y V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (P : Finset Y) (v : Y → V) (w : Y → ℂ) {R H n k : ℝ}
    (hR : 2 ≤ R) (hH : 2 ≤ H) (hn : 0 < n) (hk : k ≤ n/2)
    (hsmall : ∀ f : V →L[ℂ] ℂ, ‖f‖ = 1 → ∀ c : ℂ,
      ((P.filter fun x => ‖f (v x)-c‖ ≤ exp (-R)).card:ℝ) ≤ n*exp (-H))
    (hmin : ∀ T ⊆ P, k ≤ T.card → ∀ (g : V →L[ℂ] ℂ) (b : ℂ) (r : ℝ), 0 ≤ r →
        (∀ x ∈ T, ‖w x - (g (v x)+b)‖ ≤ r) → 1 ≤ r)
    (S : Finset Y) (hS : S ⊆ P) (hsize : n ≤ 2*S.card)
    (hw : ∀ x ∈ S, ‖w x‖ ≤ exp (5*R)) (g : (V × ℂ) →L[ℂ] ℂ) (hg : ‖g‖ = 1) :
    ∃ x ∈ S, ∃ y ∈ S, exp (-20*R) ≤ ‖g (v x,w x)-g (v y,w y)‖ := by
  by_contra! h
  obtain ⟨ha,herr,hgap,hhalf⟩ := increment_parameters hR hH
  have hs : S.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    (by linarith only [hn,hsize] : 0 < (S.card:ℝ)))
  rcases exists_disk_or_affine_of_prod_diameter S v w (exp_pos _).le
      (exp_pos _) ha (exp_pos _).le herr hw hs g hg (fun x hx y hy => (h x hx y hy).le) with
    ⟨f,c,hf,hdisk⟩ | ⟨f,c,haff⟩
  · have h₀ : (S.card:ℝ) ≤ n*exp (-H) :=
      le_trans (Nat.cast_le.mpr (card_le_card fun x hx => mem_filter.mpr
        ⟨hS hx,hdisk x hx⟩)) (hsmall f hf c)
    linarith only [h₀,hsize,mul_lt_mul_of_pos_left hhalf hn]
  · exact (not_le_of_gt hgap) (hmin S hS (by linarith only [hk,hsize]) f c _
      (by positivity) haff)

private theorem size_gt_one {n L : ℝ} (hL : L = log (2*n)) (hn : 2 ≤ n)
    (hl : 10 ≤ L) : 1 < n/L^(3/100:ℝ) := by
  have hp : 1 ≤ L := by linarith only [hl]
  have h₁ : 1 + L/2 ≤ exp (L/2) := by rw [add_comm]; exact add_one_le_exp _
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  rw [sq (exp _),← exp_add,add_halves,show exp L = 2*n by rw [hL,exp_log (by positivity)]] at h₂
  apply (one_lt_div (by positivity)).mpr
  calc
    _ ≤ L^((1:ℝ)) := rpow_le_rpow_of_exponent_le hp (by norm_num)
    _ = L := rpow_one _
    _ < n := by nlinarith only [h₂,hl]

set_option maxHeartbeats 1000000 in
/-- Minimize over all admissible samples with the original size threshold.
The normalized error has diameter control on its bounded part. The bound
on the number of points outside that part is a separate task. -/
theorem eventually_positive_increment {A B D₀ C : ℝ}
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
      ∃ (s : ℝ) (f : V →L[ℂ] ℂ) (c : ℂ) (S : Finset Y),
        let w := fun x => (τ (y x) - (f (v x)+c))/(s:ℂ)
        0 < s ∧ S ⊆ P ∧ n/L^(3/100:ℝ) ≤ S.card ∧ (∀ x ∈ S, ‖w x‖ ≤ 1) ∧
        (∀ S' ⊆ P, n/L^(3/100:ℝ) ≤ S'.card → ∀ (g : V →L[ℂ] ℂ) (b : ℂ) (r : ℝ),
          0 ≤ r → (∀ x ∈ S', ‖w x - (g (v x)+b)‖ ≤ r) → 1 ≤ r) ∧
        ∀ S' ⊆ P, n ≤ 2*S'.card → (∀ x ∈ S', ‖w x‖ ≤ exp (5*R)) →
          ∀ g : (V × ℂ) →L[ℂ] ℂ, ‖g‖ = 1 →
            ∃ x ∈ S', ∃ t ∈ S', exp (-20*R) ≤ ‖g (v x,w x)-g (v t,w t)‖ := by
  filter_upwards [eventually_embedding_no_zero_width ha hb hss htwo hc hst,
    eventually_ge_atTop (10:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/100)).eventually
      (eventually_ge_atTop 2)] with L hzero hl hw hpow
  intro Y Λ F _ _ _ _ φ τ y E l z n h k J M X G a hgen h₀ h₁ ha' hL hn hy hx
    he hd P hp hX hpop hlen hsize V ι _ _ v R hsmall hdiam e T σ D U
    hne hD hU heig hact hcov
  have hn' : 0 < n := zero_lt_two.trans_le hn
  have hk := div_le_div_of_nonneg_left hn'.le (by norm_num : (0:ℝ)<2) hpow
  have hno : ∀ S ⊆ P, n/L^(3/100:ℝ) ≤ S.card → ∀ (f : V →L[ℂ] ℂ) (c : ℂ),
      ¬ ∀ x ∈ S, τ (y x) = f (v x)+c := by
    intro S hs hcard
    have h₁' : 1 < S.card := Nat.one_lt_cast.mp ((size_gt_one hL hn hl).trans_le hcard)
    refine hzero φ τ y E S l G a hgen h₀ h₁ ha' hL hn hy (hs.trans hp) hx he hd P hp
      hs hX hpop hlen hcard h₁' v R hsmall hdiam e T σ D U hne hD hU heig hact ?_
    intro q hq
    obtain ⟨h,hx',hy',hu⟩ := mem_filter.mp hq
    have hs' : (S ×ˢ S) \ D ⊆ (P ×ˢ P) \ D :=
      sdiff_subset_sdiff (product_subset_product hs hs) (Subset.refl _)
    exact hcov q (mem_filter.mpr ⟨h,hs' hx',hs' hy',hu⟩)
  obtain ⟨s,f,c,S,hs,hS,hcard,hunit,hmin⟩ := exists_normalized_affine_residual P v
    (τ ∘ y) _ (hk.trans (by linarith only [hsize])) hno
  change 2 ≤ log L at hw
  have hR : 2 ≤ R := hw.trans (le_self_pow₀ (one_le_two.trans hw) (by decide : 400 ≠ 0))
  have hH : 2 ≤ (log L)^200 :=
    hw.trans (le_self_pow₀ (one_le_two.trans hw) (by decide : 200 ≠ 0))
  exact ⟨s,f,c,S,hs,hS,hcard,hunit,hmin,residual_diameter P v _ hR hH hn' hk hsmall hmin⟩

end PriceEntropy
