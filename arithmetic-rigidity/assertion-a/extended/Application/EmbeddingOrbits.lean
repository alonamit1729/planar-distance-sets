module

public import Application.OrbitSelection
public import Application.OrbitTests
import Reusable.Analysis.EmbeddingInvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Embedding selection with the comparison-law tests of §8.1

Only representatives are tested. In particular, almost real does not
require a second probability estimate for the reciprocal. Its imaginary
part is controlled afterwards using the modulus bounds on retained motions.
-/

public section
open Finset Real
open scoped ComplexConjugate
namespace PriceEntropy

variable {Y F : Type*} [Field F] [Fintype Y] [DecidableEq Y]

/-- Upper-tail probability under the original unpruned comparison law. -/
@[expose] noncomputable def orbitTail (φ : F →+* ℂ) (y : Y → F) (δ : ℝ)
    (σ : F →+* ℂ) (score : ℂ → ℝ) : ℝ :=
  ∑ q ∈ allComparisons (φ ∘ y) with δ < score (embeddedRatio σ y q),
    uniformSegmentWeight (φ ∘ y) q

private theorem orbitTail_zero (φ σ : F →+* ℂ) (y : Y → F) {δ : ℝ} (hd : 0 ≤ δ) :
    orbitTail φ y δ σ (fun _ => 0) = 0 := by
  simp [orbitTail,not_lt.mpr hd]

private theorem compact_tail (φ σ : F →+* ℂ) (y : Y → F) (τ : F ≃+* F)
    (hz : Function.Injective (φ ∘ y)) (hu : ∀ x, ‖φ x‖ = 1 → τ x = x⁻¹)
    (h : star σ = σ.comp τ.toRingHom) {δ : ℝ} (hd : 0 ≤ δ) :
    orbitTail φ y δ σ (fun z => |‖z‖ - 1|) = 0 := by
  unfold orbitTail
  apply sum_eq_zero
  intro q hq
  obtain ⟨hq,ht⟩ := mem_filter.mp hq
  let x := (y q.2.2 - y q.1.2)/(y q.2.1 - y q.1.1)
  have hn : ‖φ x‖ = 1 := by
    rw [show φ x = (directMotion (φ ∘ y) q).1 by
      simp only [x,map_div₀,map_sub,directMotion,Function.comp_apply]]
    exact (directMotion_spec hz ((mem_allComparisons hz).mp hq)).1
  have hx : x ≠ 0 := by
    intro he
    simp [he] at hn
  have he : ‖embeddedRatio σ y q‖ = 1 :=
    σ.norm_eq_one_of_star_eq_comp _ h hx (hu x hn)
  simp only [he,sub_self,abs_zero] at ht
  exact (hd.not_gt ht).elim

namespace OrbitClass

/-- Score imposed at the representative of each block. A zero score
imposes no restriction. -/
@[expose] noncomputable def score : OrbitClass → ℂ → ℝ
  | compact => fun z => |‖z‖ - 1|
  | nearReal => fun z => |z.im|
  | real | separated => fun _ => 0

/-- Only the first slot of each block is tested. -/
@[expose] noncomputable def test (b : OrbitClass) {m : ℕ} (t : Fin (m*b.width)) : ℂ → ℝ :=
  if ((finProdFinEquiv (m := m) (n := b.width)).symm t).2.val = 0 then b.score else fun _ => 0

private theorem tail_of_valid {τ : F ≃+* F} {φ σ : F →+* ℂ} {y : Y → F}
    (hz : Function.Injective (φ ∘ y)) (hu : ∀ x, ‖φ x‖ = 1 → τ x = x⁻¹)
    {δ η : ℝ} (hd : 0 ≤ δ) (he : 0 ≤ η) {b : OrbitClass}
    (hv : Valid star (fun f : F →+* ℂ => f.comp τ.toRingHom)
      (fun f => orbitTail φ y δ f (fun z => |‖z‖-1|) ≤ η)
      (fun f => orbitTail φ y δ f (fun z => |z.im|) ≤ η) σ b) :
    orbitTail φ y δ σ b.score ≤ η := by
  cases b with
  | real | separated => exact (orbitTail_zero φ σ y hd).trans_le he
  | nearReal => exact hv.2.2.2
  | compact =>
    rcases hv.2 with h|h
    · exact (compact_tail φ σ y τ hz hu h hd).trans_le he
    · exact h

private theorem enough_candidates {E : Type*} {W : ℝ} (hW : 1 ≤ W)
    (hmany : ∀ t : Fintype E, 100*W < (@Fintype.card E t : ℝ)) :
    ∃ S : Finset E, 16 * ⌈W⌉₊ ≤ S.card := by
  cases finite_or_infinite E with
  | inl h =>
    let _ := Fintype.ofFinite E
    refine ⟨univ,?_⟩
    rw [card_univ]
    have hv := Nat.ceil_lt_add_one (zero_le_one.trans hW)
    have hx : (16:ℝ)*⌈W⌉₊ ≤ Fintype.card E := by linarith only [hW,hv,hmany (inferInstance)]
    exact_mod_cast hx
  | inr h =>
    obtain ⟨S,hs⟩ := Infinite.exists_subset_card_eq E (16*⌈W⌉₊)
    exact ⟨S,hs.ge⟩

set_option maxHeartbeats 800000 in
/-- Price §8.1. The hypothesis on the number of embeddings is automatic
for infinitely many embeddings. The list has `⌈(log L)^2⌉₊` consecutive
blocks, has the size needed in `eventually_orbit_tests`, and contains
the full conjugate of every listed embedding in the same block.
The compact case includes the exact unit-circle case. The two strict
tails are both guaranteed at every separated representative. -/
theorem exists_selected_embeddings (φ : F →+* ℂ) (y : Y → F) (τ : F ≃+* F)
    (hz : Function.Injective (φ ∘ y)) (hτ : Function.Involutive τ) (hne : ∃ x, τ x ≠ x)
    (hu : ∀ x, ‖φ x‖ = 1 → τ x = x⁻¹)
    (L : ℝ) (hL : 1 ≤ L) (hW : 1 ≤ (log L)^2)
    (hmany : ∀ t : Fintype (F →+* ℂ), 100*(log L)^2 < (@Fintype.card _ t : ℝ)) :
    let m := ⌈(log L)^2⌉₊
    let δ := exp (-(L^(1/10000:ℝ)))
    let η := 1/L^(3/500:ℝ)
    let p := fun f : F →+* ℂ => f.comp τ.toRingHom
    let C := fun f => orbitTail φ y δ f (fun z => |‖z‖-1|)
    let R := fun f => orbitTail φ y δ f (fun z => |z.im|)
    ∃ b : OrbitClass, ∃ f : Fin m → F →+* ℂ, ∃ σ : Fin (m*b.width) ↪ (F →+* ℂ),
      (∀ i, Valid star p (fun u => C u ≤ η) (fun u => R u ≤ η) (f i) b) ∧
      (∀ i j, σ (finProdFinEquiv (i,j)) = entry star p (f i) b j) ∧
      (∀ i j, ∃ k, σ (finProdFinEquiv (i,k)) = star (σ (finProdFinEquiv (i,j)))) ∧
      (∃ ω, Function.Involutive ω ∧ ∀ i x, σ (ω i) x = conj (σ i x)) ∧
      (∀ i, ∃ t, σ t = f i ∧ b.test t = b.score) ∧
      (Fintype.card (Fin (m*b.width)):ℝ) ≤ 40*(log L)^2 ∧
      (∀ (t : Fin (m*b.width)) z, b.test t (-z) = b.test t z) ∧
      (∀ t, orbitTail φ y δ (σ t) (b.test t) ≤ η) ∧
      (b = separated → ∀ i, η < C (f i) ∧ η < R (f i)) := by
  intro m δ η p C R
  have hδ : 0 ≤ δ := (exp_pos _).le
  have hη : 0 ≤ η := by unfold η; positivity
  have hp : Function.Involutive p := by
    intro f
    apply RingHom.ext
    intro x
    exact congrArg f (hτ x)
  have hc : Function.Commute star p := fun _ => rfl
  have hfree (f) : p f ≠ f := by
    obtain ⟨x,hx⟩ := hne
    exact fun he => hx (f.injective (RingHom.congr_fun he x))
  obtain ⟨S,hS⟩ := enough_candidates hW hmany
  obtain ⟨b,f,σ,hf,he,hconj,hconj',_⟩ := exists_embedding star_involutive hp hc hfree
    (fun x => C x ≤ η) (fun x => R x ≤ η) S m hS
  have hzero (i : Fin m) (j : Fin b.width) (hj : j.val = 0) :
      σ (finProdFinEquiv (i,j)) = f i := by
    rw [he]
    suffices ∀ (k : OrbitClass) (t : Fin k.width), t.val = 0 → entry star p (f i) k t = f i from
      this b j hj
    intro k t ht
    cases k <;> simp [entry,ht]
  refine ⟨b,f,σ,fun i => (hf i).2,he,hconj,?_,?_,?_,?_,?_,?_⟩
  · choose ω hω using hconj'
    refine ⟨ω,?_,fun i x => RingHom.congr_fun (hω i) x⟩
    intro i
    apply σ.injective
    rw [hω,hω,star_star]
  · intro i
    let j : Fin b.width := ⟨0,by cases b <;> decide⟩
    refine ⟨_,hzero i j rfl,?_⟩
    rw [test,Equiv.symm_apply_apply,ite_eq_left (show j.val = 0 from rfl)]
  · rw [Fintype.card_fin,Nat.cast_mul]
    have hm : (m:ℝ) < (log L)^2+1 := Nat.ceil_lt_add_one (sq_nonneg _)
    have hw : (b.width:ℝ) ≤ 4 := by cases b <;> norm_num [width]
    exact (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg m)).trans (by linarith only [hm,hW])
  · intro t z
    unfold test
    split
    · suffices ∀ k : OrbitClass, k.score (-z) = k.score z from this b
      intro k
      cases k <;> simp [score]
    · rfl
  · intro t
    obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := m) (n := b.width)).surjective t
    rw [test,Equiv.symm_apply_apply]
    split
    next hj =>
      rw [hzero i j hj]
      exact tail_of_valid (τ := τ) hz hu hδ hη (hf i).2
    next => exact (orbitTail_zero _ _ _ hδ).trans_le hη
  · intro hb i
    have hv := (hf i).2
    rw [hb] at hv
    exact ⟨lt_of_not_ge hv.2.2.1,lt_of_not_ge hv.2.2.2⟩

end OrbitClass
end PriceEntropy
