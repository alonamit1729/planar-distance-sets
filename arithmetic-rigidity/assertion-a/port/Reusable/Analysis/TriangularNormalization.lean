module

public import Reusable.Analysis.TriangularPivot
public import Reusable.Analysis.TriangularUpdate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reconditioning by triangular row replacement

A guaranteed diameter in every direction and a way of reducing the
diameter of a crowded projection give a single change of coordinates
with no crowded projection. The iteration uses a sum of log diagonal
entries and the sup norm. The set for the projection tests stays fixed.
-/

public section
open Real ContinuousLinearMap
namespace Finset
variable {Y : Type*} {m : ℕ}
local notation "V" => (Fin m → ℂ)

private theorem norm_operator_le_of_width (S : Finset Y) (v : Y → V) (A : V →L[ℂ] V)
    {d : ℝ} (hd : 0 < d)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖A (v x - v y)‖ ≤ 1)
    (hwidth : ∀ f : V →L[ℂ] ℂ, ‖f‖ = 1 → ∃ x ∈ S, ∃ y ∈ S, 1 ≤ d * ‖f (v x - v y)‖) :
    ‖A‖ ≤ d := by
  apply A.opNorm_le_bound hd.le
  intro z
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  let g := (ContinuousLinearMap.proj i : V →L[ℂ] ℂ).comp A
  change ‖g z‖ ≤ _
  refine (g.le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  by_cases hg : g = 0
  · rw [hg,norm_zero]; exact hd.le
  have hp : 0 < ‖g‖ := norm_pos_iff.mpr hg
  obtain ⟨x,hx,y,hy,h⟩ := hwidth ((‖g‖:ℂ)⁻¹ • g) (norm_smul_inv_norm hg)
  rw [smul_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le,
    mul_left_comm,le_inv_mul_iff₀ hp,mul_one] at h
  exact h.trans (mul_le_of_le_one_right hd.le
    ((norm_le_pi_norm (A (v x - v y)) i).trans (hdiam x hx y hy)))

private theorem small_diameter_of_crowded (E S : Finset Y) (hS : S ⊆ E) (v : Y → V)
    (A : V →L[ℂ] V) {d t K η r : ℝ} (ht : 0 < t)
    (hA : ‖A‖ ≤ d) (g : V →L[ℂ] ℂ) (hg : ‖g‖ = 1) (c : ℂ)
    (hbad : K < ((S.filter fun x => ‖g (A (v x))-c‖ ≤ t⁻¹).card : ℝ))
    (htest : ∀ f : V →L[ℂ] ℂ, ‖f‖ ≤ t*d → ∀ b : ℂ,
      K < ((E.filter fun x => ‖f (v x)-b‖ ≤ 1).card:ℝ) →
      ∃ P ⊆ E, (E.card:ℝ)-P.card ≤ η ∧ ∀ x ∈ P, ∀ y ∈ P, ‖f (v x)-f (v y)‖ ≤ t*r) :
    ∃ P ⊆ E, (E.card:ℝ)-P.card ≤ η ∧
      ∀ x ∈ P, ∀ y ∈ P, ‖g (A (v x - v y))‖ ≤ r := by
  let f := (t:ℂ) • (g.comp A)
  have hn : ‖(t:ℂ)‖ = t := by rw [Complex.norm_real,Real.norm_of_nonneg ht.le]
  have hf : ‖f‖ ≤ t*d := by
    unfold f
    rw [norm_smul,hn]
    apply mul_le_mul_of_nonneg_left _ ht.le
    exact (g.opNorm_comp_le A).trans (by rw [hg,one_mul]; exact hA)
  have hb : K < ((E.filter fun x => ‖f (v x) - (t:ℂ) • c‖ ≤ 1).card:ℝ) := by
    refine hbad.trans_le (Nat.cast_le.mpr (card_le_card ?_))
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hS hx,?_⟩
    unfold f
    rw [smul_apply,comp_apply,← smul_sub,norm_smul,hn]
    exact (mul_le_mul_of_nonneg_left hx' ht.le).trans_eq (mul_inv_cancel₀ ht.ne')
  obtain ⟨P,hp,hl,h⟩ := htest f hf _ hb
  refine ⟨P,hp,hl,fun x hx y hy => ?_⟩
  have he := h x hx y hy
  unfold f at he
  rw [smul_apply,smul_apply,comp_apply,comp_apply,← smul_sub,norm_smul,hn,
    ← map_sub,← map_sub] at he
  exact le_of_mul_le_mul_left he ht

set_option maxHeartbeats 1400000 in
/-- A triangular change of basis removing all crowded projections.
Each failed test costs at most `η` deletions and increases the log diagonal
sum by `log C`. The width hypothesis on large subsets bounds the operator
norm, so the strict potential inequality rules out `N` failures. -/
theorem exists_triangular_normalization (E : Finset Y) (v : Y → V)
    {b d B C t K η r : ℝ} {N : ℕ} (hb : 0 < b) (hd : 0 < d) (ht : 0 < t)
    (hB : 1 ≤ B) (hC : 0 < C) (hη : 0 ≤ η)
    (hgrowth : m * (log b + log d) < N * log C)
    (hgain : C * (m * B^m * r + (m:ℝ)/B * 1) ≤ 1)
    (hstart : ∀ x ∈ E, ∀ y ∈ E, ‖v x - v y‖ ≤ b)
    (hwidth : ∀ S ⊆ E, (E.card:ℝ) - S.card ≤ N*η →
      ∀ f : V →L[ℂ] ℂ, ‖f‖ = 1 → ∃ x ∈ S, ∃ y ∈ S, 1 ≤ d * ‖f (v x - v y)‖)
    (htest : ∀ f : V →L[ℂ] ℂ, ‖f‖ ≤ t*d → ∀ c : ℂ,
      K < ((E.filter fun x => ‖f (v x)-c‖ ≤ 1).card:ℝ) →
      ∃ P ⊆ E, (E.card:ℝ)-P.card ≤ η ∧ ∀ x ∈ P, ∀ y ∈ P, ‖f (v x)-f (v y)‖ ≤ t*r) :
    ∃ S ⊆ E, (E.card:ℝ)-S.card ≤ N*η ∧ ∃ A : V ≃L[ℂ] V,
      (∀ i j, i < j → A (Pi.single j 1) i = 0) ∧ ‖A.toContinuousLinearMap‖ ≤ d ∧
      (∀ x ∈ S, ∀ y ∈ S, ‖A (v x - v y)‖ ≤ 1) ∧
      ∀ g : V →L[ℂ] ℂ, ‖g‖ = 1 → ∀ c : ℂ,
        ((S.filter fun x => ‖g (A (v x))-c‖ ≤ t⁻¹).card : ℝ) ≤ K := by
  classical
  by_contra hno
  have iter (k : ℕ) (hk : k ≤ N) :
      ∃ S ⊆ E, (E.card:ℝ)-S.card ≤ k*η ∧ ∃ A : V →L[ℂ] V,
        (∀ i j, i < j → A (Pi.single j 1) i = 0) ∧ (∀ i, A (Pi.single i 1) i ≠ 0) ∧
        (∑ i, log ‖A (Pi.single i 1) i‖) = k * log C - m * log b ∧
        ∀ x ∈ S, ∀ y ∈ S, ‖A (v x - v y)‖ ≤ 1 := by
    induction k with
    | zero =>
      let A := ((b:ℂ)⁻¹) • ContinuousLinearMap.id ℂ V
      have hn : ‖(b:ℂ)⁻¹‖ = b⁻¹ := by
        rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg hb.le]
      refine ⟨E,Subset.refl _,by simp,A,?_,?_,?_,?_⟩
      · intro i j hij
        simp [A,Pi.single_eq_of_ne hij.ne]
      · intro i
        simp [A,hb.ne']
      · simp [A,norm_inv,Complex.norm_real,Real.norm_of_nonneg hb.le,log_inv]
      · intro x hx y hy
        unfold A
        rw [smul_apply,id_apply,norm_smul,hn,inv_mul_le_iff₀ hb,mul_one]
        exact hstart x hx y hy
    | succ k ih =>
      obtain ⟨S,hS,hl,A,htri,hne,hlog,hdiam⟩ := ih (by omega)
      have hl' := hl.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show k ≤ N by omega)) hη)
      have hA := norm_operator_le_of_width S v A hd hdiam (hwidth S hS hl')
      have bad : ∃ g : V →L[ℂ] ℂ, ‖g‖ = 1 ∧ ∃ c : ℂ,
          K < ((S.filter fun x => ‖g (A (v x))-c‖ ≤ t⁻¹).card:ℝ) := by
        by_contra! h
        obtain ⟨T,hT⟩ := exists_equiv_of_lowerTriangular A htri hne
        have he : T.toContinuousLinearMap = A := ContinuousLinearMap.ext hT
        apply hno
        refine ⟨S,hS,hl',T,fun i j hij => by rw [hT]; exact htri i j hij,
          by rw [he]; exact hA,?_,?_⟩
        · simpa only [hT] using hdiam
        · simpa only [hT] using h
      obtain ⟨g,hg,c,hbad⟩ := bad
      obtain ⟨P,hp,hcost,hsmall⟩ :=
        small_diameter_of_crowded E S hS v A ht hA g hg c hbad htest
      obtain ⟨j,f,_,hf,he⟩ := exists_triangular_pivot g hg hB
      obtain ⟨A',ht',hne',hlog',hbound⟩ := exists_triangular_update A htri hne j f hf hC
      refine ⟨S ∩ P, inter_subset_left.trans hS, ?_,A',ht',hne',?_,?_⟩
      · have hu : ((S ∪ P).card:ℝ) ≤ E.card := Nat.cast_le.mpr (card_le_card (union_subset hS hp))
        have h : ((S ∪ P).card:ℝ) + (S ∩ P).card = (S.card:ℝ) + P.card := by
          exact_mod_cast card_union_add_card_inter S P
        rw [Nat.cast_succ]
        linarith only [h,hu,hcost,hl]
      · rw [hlog',hlog,Nat.cast_succ]
        ring
      · intro x hx y hy
        have h₁ := hdiam x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
        have h₂ := hsmall x (mem_inter.mp hx).2 y (mem_inter.mp hy).2
        apply hbound _ h₁
        exact (mul_le_mul_of_nonneg_left ((he _).trans (add_le_add
          (mul_le_mul_of_nonneg_left h₂ (by positivity))
          (mul_le_mul_of_nonneg_left h₁ (by positivity)))) hC.le).trans hgain
  obtain ⟨S,hS,hl,A,_,hne,hlog,hdiam⟩ := iter N le_rfl
  have hA := norm_operator_le_of_width S v A hd hdiam (hwidth S hS hl)
  have hmax (i) : log ‖A (Pi.single i 1) i‖ ≤ log d := by
    apply log_le_log (norm_pos_iff.mpr (hne i))
    refine (norm_le_pi_norm _ _).trans ((A.le_opNorm _).trans ?_)
    simpa only [Pi.norm_single,norm_one,mul_one] using hA
  have h := sum_le_sum (s := univ) (fun i _ => hmax i)
  rw [hlog,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  linarith only [h,hgrowth]

end Finset
