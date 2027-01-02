module

public import Erdos89.Sanders

@[expose] public section

/-!
# Extracting a long side and a small covering
-/
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}

open Real
variable {k : ℕ}

omit [DecidableEq G] in
theorem Detects.of_hom (h : ∀ x : G, x ≠ 0 → ∃ f : G →+ ℝ, f x ≠ 0) :
    Detects G := by
  intro x hx
  obtain ⟨f,hf⟩ := h x hx
  refine ⟨(3 / f x) • f,?_⟩
  rw [AddMonoidHom.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hf]

theorem detects_grid (ι : Type*) : Detects (ι → ℤ) := by
  apply Detects.of_hom
  intro x hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  refine ⟨AddMonoidHom.mk' (fun a => (a i:ℝ)) (by simp),?_⟩
  simpa using hi

theorem Detects.singleton (hg : Detects G) (hz : 0 ∈ A)
    (hs : ∀ a ∈ A, ∀ b ∈ A, a-b ∈ A) : A = {0} := by
  apply Subset.antisymm _ (singleton_subset_iff.mpr hz)
  intro x hx
  apply mem_singleton.mpr
  by_contra he
  obtain ⟨f,hf⟩ := hg _ he
  obtain ⟨y,hy,hm⟩ := exists_max_image A f ⟨0,hz⟩
  have hl := hm _ (hs _ hy _ (hs _ hz _ hx))
  rw [map_sub,map_sub,map_zero,hf] at hl
  linarith

theorem Boxed.long (hg : Detects G) (hb : Boxed k A)
    (h : (2*m+1)^k < A.card) :
    ∃ v : G, v ≠ 0 ∧ ∀ i : ℕ, i ≤ m → i • v ∈ A := by
  induction hb with
  | base hz hs => simp [hg.singleton hz hs] at h
  | @step r B v j hB he ih =>
    rw [pow_succ,he,mul_comm (2*j+1)] at h
    by_cases ht : (2*m+1)^r < B.card
    · obtain ⟨w,hw,hh⟩ := ih ht
      exact ⟨w,hw,fun i hi => subset_extend _ _ _ (hh i hi)⟩
    have hj : m < j := by
      by_contra! hh
      exact h.not_ge (Nat.mul_le_mul (le_of_not_gt ht) (by omega))
    have hv : v ≠ 0 := by
      rintro rfl
      have ht' : extend B 0 j ⊆ B := by
        intro x hx
        obtain ⟨i,hi,b,hb,rfl⟩ := mem_extend.mp hx
        simpa
      have hh := card_le_card ht'
      rw [he] at hh
      have h₁ : 1 < 2*j+1 := by omega
      have h₂ := Nat.mul_lt_mul_of_pos_right h₁ (card_pos.mpr ⟨0,hB.zero_mem⟩)
      omega
    refine ⟨v,hv,fun i hi => mem_extend.mpr ⟨i,?_,0,hB.zero_mem,by simp⟩⟩
    simp only [interval,mem_Icc]
    omega

theorem Small.long (hg : Detects G) (h : Small A k)
    (hm : exp (loss k) * (2*(m:ℝ)+1)^(rankBound k) < A.card) :
    ∃ v : G, v ≠ 0 ∧ ∀ i : ℕ, i ≤ m → i • v ∈ 4 • A - 4 • A := by
  obtain ⟨r,hr,U,hu,hU,hc⟩ := h.progression hg
  have ht := lt_of_lt_of_le hm hc
  have ht' : (2*m+1)^r < U.card := by
    refine lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0 < 2*m+1) hr) ?_
    exact_mod_cast lt_of_mul_lt_mul_left ht (exp_pos _).le
  obtain ⟨v,hv,hi⟩ := hU.long hg ht'
  exact ⟨v,hv,fun i hi' => hu (hi i hi')⟩

theorem Small.cover (hg : Detects G) (h : Small A k) :
    ∃ r ≤ rankBound k, ∃ U ⊆ 4 • A - 4 • A, Boxed r U ∧
      (A.card:ℝ) ≤ exp (loss k) * U.card ∧
      ∃ F ⊆ A, (F.card:ℝ) ≤ exp (9*k + loss k) ∧ A ⊆ F + (U-U) := by
  obtain ⟨r,hr,U,hu,hU,hc⟩ := h.progression hg
  refine ⟨r,hr,U,hu,hU,hc,ruzsa_covering_add ⟨0,hU.zero_mem⟩ ?_⟩
  have hs : A + U ⊆ 5 • A - 4 • A := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    obtain ⟨c,hc',d,hd,rfl⟩ := mem_sub.mp (hu hb)
    rw [← add_sub_assoc]
    apply sub_mem_sub _ hd
    rw [show 5 = 4+1 by decide, succ_nsmul,add_comm]
    exact add_mem_add ha hc'
  have hv : ((5 • A - 4 • A).card:ℝ) ≤ exp (9*k) * A.card := by
    simpa only [Nat.cast_ofNat,show (5:ℝ)+4 = 9 by norm_num] using h.growth 5 4
  rw [Real.exp_add,mul_assoc]
  exact ((Nat.cast_le.mpr (card_le_card hs)).trans hv).trans (mul_le_mul_of_nonneg_left hc (exp_pos _).le)

end Erdos89.Additive
