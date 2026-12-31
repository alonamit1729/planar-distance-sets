module

public import Reusable.Analysis.ProjectedWidths
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Long directions from projected width in §8.5

Freeze the offset and the short coefficients in the cover by twice
the progression. This step uses the interval obstruction of (8.4).
-/

public section
open Real Finset
open scoped RealInnerProductSpace
namespace PriceEntropy

variable {α σ ι E : Type*} [Fintype α] [Fintype σ] [Fintype ι] [DecidableEq σ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : ℝ}

private theorem short_card (s : σ → ℕ) (hQ : 100 ≤ Q)
    (ha : (Fintype.card α : ℝ) ≤ exp (Q ^ 700))
    (hk : (Fintype.card σ : ℝ) ≤ Q ^ 700)
    (hs : ∀ i, (s i : ℝ) ≤ exp (Q ^ 2200)) :
    (Fintype.card (α × (∀ i, Fin (4 * s i + 1))) : ℝ) ≤ exp (Q ^ 4000) := by
  have hq : 1 ≤ Q := by linarith only [hQ]
  have hp := zero_le_one.trans hq
  have h₁ : 5 ≤ exp (Q ^ 2200) := by
    have h₀ : Q ≤ Q ^ 2200 := le_self_pow₀ hq (by decide)
    linarith only [hQ,h₀,add_one_le_exp (Q ^ 2200)]
  have h₂ (i : σ) : ((4 * s i + 1 : ℕ) : ℝ) ≤ exp (2 * Q ^ 2200) := by
    rw [two_mul, exp_add,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hs i,h₁,mul_le_mul_of_nonneg_right h₁ (exp_pos (Q ^ 2200)).le]
  rw [Fintype.card_prod,Fintype.card_pi,Nat.cast_mul,Nat.cast_prod]
  simp_rw [Fintype.card_fin]
  apply (mul_le_mul ha (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    (fun i _ => h₂ i)) (by positivity) (exp_pos _).le).trans
  rw [prod_const,card_univ,←exp_nat_mul,←exp_add,exp_le_exp]
  have h₃ : Q ^ 700 * (2 * Q ^ 2200) = 2 * Q ^ 2900 := by
    rw [mul_left_comm, ← pow_add]
  have h₄ : 3 * Q ^ 2900 ≤ Q ^ 4000 := by
    apply (mul_le_mul_of_nonneg_right (show 3 ≤ Q by linarith only [hQ])
      (pow_nonneg hp 2900)).trans
    rw [←pow_succ']
    exact pow_le_pow_right₀ hq (by decide)
  linarith only [h₃,h₄,pow_le_pow_right₀ hq (by decide : 700 ≤ 2900),
    mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 2 * Q ^ 2200)]

private theorem width_loss {k : ℝ} (hQ : 100 ≤ Q) (hk : k ≤ Q ^ 700) :
    exp (-(Q ^ 5100)) + k * (2 * exp (-(Q ^ 5100))) ≤ exp (-(Q ^ 5000)) / 2 := by
  have hq : 1 ≤ Q := by linarith only [hQ]
  have h : 100 * Q ^ 5000 ≤ Q ^ 5100 := by
    apply (mul_le_mul_of_nonneg_right hQ (pow_nonneg (zero_le_one.trans hq) 5000)).trans
    rw [←pow_succ']
    exact pow_le_pow_right₀ hq (by decide)
  have hh : 2 + 4 * k ≤ exp (Q ^ 5100 - Q ^ 5000) := by
    linarith only [hk,h,pow_le_pow_right₀ hq (by decide : 700 ≤ 5000),
      one_le_pow₀ hq (n := 5000),add_one_le_exp (Q ^ 5100 - Q ^ 5000)]
  have he := mul_le_mul_of_nonneg_right hh (exp_pos (-(Q ^ 5100))).le
  rw [←exp_add,show Q ^ 5100 - Q ^ 5000 + -(Q ^ 5100) = -(Q ^ 5000) by ring] at he
  linarith only [he]

/-- The lower half of (8.7) from (8.4) and a thickened progression cover.
The two sets of indices are the long and the short ones respectively.
The cover allows arbitrary real long coefficients with the indicated
bounds. Short coefficients must be integral. -/
theorem long_width_of_no_cover (X : Set E) (a : α → E)
    (N : ι → ℕ) (β : ι → E) (s : σ → ℕ) (γ : σ → E)
    (hQ : 100 ≤ Q) (ha : (Fintype.card α : ℝ) ≤ exp (Q ^ 700))
    (hk : (Fintype.card σ : ℝ) ≤ Q ^ 700) (hn : (Fintype.card ι : ℝ) ≤ Q ^ 700)
    (hs : ∀ i, (s i : ℝ) ≤ exp (Q ^ 2200))
    (hc : ∀ x ∈ X, ∃ b : α, ∃ t : σ → ℤ, ∃ c : ι → ℝ,
      (∀ i, |t i| ≤ 2 * (s i : ℤ)) ∧ (∀ i, |c i| ≤ 2 * (N i : ℝ)) ∧
      ‖x - (a b + (∑ i, (t i : ℝ) • γ i) + ∑ i, c i • β i)‖ ≤ exp (-(Q ^ 5100)))
    (hX : ∀ v : E, ‖v‖ = 1 → ∀ S : Finset ℝ, (S.card : ℝ) ≤ exp (Q ^ 4000) →
      ∃ x ∈ X, ∀ t ∈ S, exp (-(Q ^ 5000))/2 < |⟪v, x⟫ - t|) (u : E) (hu : ‖u‖ ≠ 0) :
    ∃ i, exp (-(Q ^ 5100)) * ‖u‖ ≤ (N i : ℝ) * |⟪u, β i⟫| := by
  let A := α × (∀ i, Fin (4 * s i + 1))
  let f (b : A) := a b.1 + ∑ i, (((b.2 i).val : ℝ) - 2 * s i) • γ i
  have hc' (x : E) (hx : x ∈ X) :
      ∃ b : A, ∃ c : ι → ℝ, (∀ i, |c i| ≤ 2 * (N i : ℝ)) ∧
        ‖x - (f b + ∑ i, c i • β i)‖ ≤ exp (-(Q ^ 5100)) := by
    obtain ⟨b,t,c,ht,hc₁,he⟩ := hc x hx
    let z (i : σ) : Fin (4 * s i + 1) := ⟨(t i + 2 * (s i : ℤ)).toNat,by
      have := abs_le.mp (ht i)
      omega⟩
    have hz (i : σ) : ((z i).val : ℝ) - 2 * s i = (t i : ℝ) := by
      have h : ((z i).val : ℤ) - 2 * s i = t i := by
        have := abs_le.mp (ht i)
        dsimp only [z]
        omega
      exact_mod_cast h
    refine ⟨(b,z),c,hc₁,?_⟩
    simpa only [f,hz] using he
  have hX' (v : E) (hv : ‖v‖ = 1) (S : Finset ℝ) (hS : S.card ≤ Fintype.card A) :=
    hX v hv S ((Nat.cast_le.mpr hS).trans (short_card s hQ ha hk hs))
  obtain ⟨i,hh⟩ := X.exists_generator_of_no_projected_cover f
    (fun i => 2 * (N i : ℝ)) β (width_loss hQ hn) hc' hX' u hu
  exact ⟨i,by linarith only [hh]⟩

end PriceEntropy

