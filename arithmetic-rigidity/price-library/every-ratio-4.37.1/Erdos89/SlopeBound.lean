module

public import Erdos89.TagWeights

@[expose] public section

/-!
# A prescribed-slope estimate on one large subset

The subset is chosen before the slope or its precision. The precision
parameter n is the reciprocal of the relative radius, up to a factor 32.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}


def SlopeBound (a : Coordinate P) (E : Finset ℂ) (H : ℝ) (n : ℕ) (η : ℝ) :=
  ∀ u : ℂ, u ≠ 0 → ∀ G : Finset Motion,
    (∀ g ∈ G, Middle P H g ∧ Close a u n g) →
      ∑ g ∈ G, mass E g ^ 2 ≤ η * P.card^3

theorem SlopeBound.mono {η η' : ℝ} {U : Finset ℂ} (h : SlopeBound a E H n η)
    (hu : U ⊆ E) (he : η ≤ η') : SlopeBound a U H n η' := by
  intro u h₀ G hg
  apply le_trans _ ((h u h₀ G hg).trans (mul_le_mul_of_nonneg_right he (by positivity)))
  apply sum_le_sum
  intro g _
  rw [← pop_full,← pop_full]
  exact pow_le_pow_left₀ (pop_nonneg ..) (pop_mono (product_subset_product hu hu) _) _

theorem Spread.slope (h : Spread E a.val M D P.card) (he : E ⊆ P)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hn : 1 ≤ n) (hm : 4*n ≤ M) (hd : 0 < δ) (hd' : 50000*δ ≤ 1)
    (hδ : D ≤ δ^2*n) (hr : rowCount E a.val ≤ δ*H) :
    SlopeBound a E H n (3200000*δ*C*L P.card) := by
  intro u _ G hg
  simp_rw [← pop_full]
  have hp := card_pos.mpr (h.nonempty.mono he)
  apply (hC.partition hc hH hp (fun g h => (hg g h).1) (product_subset_product he he)
    (tag a.val u n) (by positivity : 0 ≤ 50000*δ) hd'
    (fun g h' => h.total_load he hn hm hd hδ hH hr (hg g h').2)).trans_eq
  ring

open Erdos89.Additive
variable {T R : ℝ} {k : ℕ}

theorem Budget.slopes (h : Budget P a.val H T R)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hp : 0 < P.card) (hr : 0 < ρ) (hr' : ρ ≤ 1) (hv : 1 < ρ*P.card)
    (ht : 1 ≤ T) (hd : 2048000*T^9 ≤ H^2 * ρ) (he : 100*R ≤ (P.card:ℝ)^2)
    (hk : 64*T^80 ≤ exp k) (hk' : 0 < k) (hm : 1 ≤ M)
    (hM : 8 * ρ * exp (Additive.loss k) * (4*(M:ℝ)+1)^(rankBound k) < 1) :
    ∃ s E, Extraction P a.val ρ R T s E ∧
      ∀ n : ℕ, 1 ≤ n → 4*n ≤ M →
      ∀ δ : ℝ, 0 < δ → 50000*δ ≤ 1 → 361*exp (10*k)*T^16 ≤ δ^2*n →
      100352*T^8 ≤ δ*H*ρ → SlopeBound a E H n (3200000*δ*C*L P.card) := by
  obtain ⟨s,E,hE⟩ := h.extract a.inj hp hr hr' hv ht hd he
  obtain ⟨t,ht',hr₁,hs⟩ := hE.spread hr hk hk' hm hM
  obtain ⟨b,hb,hb'⟩ := a.scale ht'
  rw [← hb] at hs hr₁
  refine ⟨s,E,hE,?_⟩
  intro n hn hn' δ hδ hδ' hh hR
  have hu := hs.slope hE.sub hC hc hH hn hn' hδ hδ' hh
    (le_of_mul_le_mul_right (hr₁.trans hR) hr)
  simpa only [SlopeBound,Close,hb'] using hu

end Erdos89.Scale
