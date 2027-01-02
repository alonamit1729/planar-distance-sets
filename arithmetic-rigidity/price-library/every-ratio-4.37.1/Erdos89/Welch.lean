module

public import Erdos89.Isotropy

@[expose] public section

/-!
# The Welch bound for lists of vectors on a subspace
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate InnerProductSpace

namespace Erdos89.Beck

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]

variable {ι : Type}

/-- The frame operator, applied to x. -/
def frame (S : Finset ι) (v : ι → V) (x : V) : V :=
  ∑ i ∈ S, inner ℂ (v i) x • v i

omit [FiniteDimensional ℂ V] in
theorem mul_inner (x y : V) : inner ℂ x y * inner ℂ y x = (‖inner ℂ x y‖:ℂ)^2 := by
  rw [← inner_conj_symm y x,RCLike.mul_conj]
  rfl

omit [FiniteDimensional ℂ V] in
theorem frame_diag (S : Finset ι) (v : ι → V) (x : V) :
    ‖inner ℂ (frame S v x) x‖ = ∑ i ∈ S, ‖inner ℂ (v i) x‖^2 := by
  have he : inner ℂ (frame S v x) x = (↑(∑ i ∈ S, ‖inner ℂ (v i) x‖^2) : ℂ) := by
    rw [frame,sum_inner,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [inner_smul_left,inner_conj_symm,mul_comm,mul_inner,Complex.ofReal_pow]
  rw [he,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]

omit [FiniteDimensional ℂ V] in
theorem frame_sum (S : Finset ι) (v : ι → V) {α : Type} [Fintype α]
    (b : OrthonormalBasis α ℂ V) :
    (∑ j, ‖frame S v (b j)‖^2) = ∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2 := by
  apply Complex.ofReal_injective
  have hn (x : V) : (‖x‖:ℂ)^2 = inner ℂ x x := (inner_self_eq_norm_sq_to_K x).symm
  simp_rw [Complex.ofReal_sum,Complex.ofReal_pow,hn]
  simp_rw [frame,sum_inner,inner_sum,inner_smul_right,inner_smul_left,inner_conj_symm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  calc
    _ = (∑ j, inner ℂ (v k) (b j) * inner ℂ (b j) (v i)) * inner ℂ (v i) (v k) := by
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [b.sum_inner_mul_inner,mul_comm,mul_inner]

theorem welch (S : Finset ι) (v : ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1) :
    (S.card:ℝ)^2 ≤ (Module.finrank ℂ V:ℝ) * (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) := by
  let b := stdOrthonormalBasis ℂ V
  have ht : (S.card:ℝ) = ∑ j, ‖inner ℂ (frame S v (b j)) (b j)‖ := by
    simp_rw [frame_diag]
    rw [sum_comm]
    simp_rw [b.sum_sq_norm_inner_left]
    rw [sum_congr rfl (g:= fun _ => (1:ℝ)) (fun i hi => by rw [hv i hi,one_pow])]
    simp
  conv_lhs => rw [ht]
  apply sq_sum_le_card_mul_sum_sq.trans
  rw [card_univ,Fintype.card_fin,← frame_sum S v b]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _)
    ((norm_inner_le_norm _ _).trans_eq (by rw [b.norm_eq_one,mul_one])) 2

theorem welch_subspace (S : Finset ι) (v : ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1)
    (W : Submodule ℂ V) (hw : ∀ i ∈ S, v i ∈ W) :
    (S.card:ℝ)^2 ≤ (Module.finrank ℂ W:ℝ) * (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) := by
  let u : ι → W := fun i => if h : i ∈ S then ⟨v i,hw i h⟩ else 0
  have he (i) (hi : i ∈ S) : (u i : V) = v i := by simp [u,hi]
  have hh := welch S u (fun i hi => by change ‖(u i : V)‖ = _; rw [he i hi,hv i hi])
  apply hh.trans_eq
  congr 1
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro k hk
  change ‖inner ℂ (u i : V) (u k : V)‖^2 = _
  rw [he i hi,he k hk]

def correlation (v : ι → V) (a : ι × ι) : ℝ := ‖inner ℂ (v a.1) (v a.2)‖^2

theorem welch_pairs (S : Finset ι) (v : ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1)
    (W : Submodule ℂ V) (hw : ∀ i ∈ S, v i ∈ W) {r : ℕ}
    (hr : Module.finrank ℂ W ≤ r) (hs : 2*r ≤ S.card) :
    (S.card:ℝ)^2 ≤ 2*r*∑ a ∈ S.offDiag, correlation v a := by
  have h₁ := welch_subspace S v hv W hw
  have he : (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) =
      S.card + ∑ a ∈ S.offDiag, correlation v a := by
    have he' : (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) =
        ∑ a ∈ S ×ˢ S, correlation v a := (sum_product S S (correlation v)).symm
    rw [he',← diag_union_offDiag,sum_union (disjoint_diag_offDiag _),sum_diag]
    congr 1
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (by
      intro i hi
      simp [correlation,inner_self_eq_norm_sq_to_K,hv i hi])]
    simp
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hr)
    (sum_nonneg (fun i _ => sum_nonneg (fun k _ => sq_nonneg _))))
  rw [he] at h₂
  have hs' : 2*(r:ℝ) ≤ S.card := by exact_mod_cast hs
  linarith only [h₂,mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg S.card)]

omit [FiniteDimensional ℂ V] in
theorem correlation_total (S : Finset ι) (v : ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1)
    {c : ℝ} (h : ∀ x : V, ‖x‖ = 1 → (∑ i ∈ S, ‖inner ℂ x (v i)‖^2) ≤ c) :
    ∑ a ∈ S ×ˢ S, correlation v a ≤ S.card * c := by
  rw [sum_product]
  exact (sum_le_card_nsmul S _ c (fun i hi => h _ (hv _ hi))).trans_eq (nsmul_eq_mul ..)

end Erdos89.Beck
