module
public import Reusable.Algebra.JetLinear
public import Reusable.Algebra.JetSymmetry

/-! # Testing jets on spanning sets of directions -/
@[expose] public noncomputable section
namespace MvPolynomial.Surface
open Finset
variable {σ K : Type*} [Fintype σ] [CommRing K]
local notation "P" => MvPolynomial σ K

variable [DecidableEq σ]

/-- Linearity in the outer direction with the pivot direction in the kernel. -/
theorem sample_slot (G : P) (a : σ) (x : σ → K) (s : List (σ → K)) (f : P) :
    ∃ L : (σ → K) →ₗ[K] K, L (Pi.single a 1) = 0 ∧
      ∀ v, sample G a x (v :: s) f = L v := by
  refine ⟨{toFun := fun v => sample G a x (v :: s) f
           map_add' := fun v w => ?_
           map_smul' := fun r v => ?_}, ?_, fun _ => rfl⟩
  · simp only [sample_apply, jet_cons, step_vadd, map_add]
  · simp only [sample_apply, jet_cons, step_vscale, map_mul, eval_C,
      RingHom.id_apply, smul_eq_mul]
  · change sample G a x (Pi.single a 1 :: s) f = 0
    simp only [sample_apply, jet_cons, step_pivot, map_zero]

/-- Linear dependence on each direction, with the specified pivot in the
kernel. Includes a prefix of already specified directions. -/
def Slots (a : σ) (F : List (σ → K) → K) : Prop :=
  ∀ u w : List (σ → K), ∃ L : (σ → K) →ₗ[K] K, L (Pi.single a 1) = 0 ∧
    ∀ v, F (u ++ v :: w) = L v

theorem slots_sample (G : P) (a : σ) (x : σ → K) (f : P) :
    Slots a (fun s => sample G a x s f) := by
  intro u w
  obtain ⟨L,hL,h⟩ := sample_slot G a x (u++w) f
  refine ⟨L,hL,fun v => ?_⟩
  change sample G a x (u ++ v :: w) f = L v
  rw [← h, sample_apply, sample_apply, jet_perm G a List.perm_middle]

omit [Fintype σ] in
theorem Slots.cons {a : σ} {F : List (σ → K) → K} (h : Slots a F) (v : σ → K) :
    Slots a (fun s => F (v :: s)) := fun u w => h (v :: u) w

omit [Fintype σ] in
theorem Slots.add {a : σ} {F H : List (σ → K) → K} (h : Slots a F) (k : Slots a H) :
    Slots a (fun s => F s + H s) := by
  intro u w
  obtain ⟨L,hL,h'⟩ := h u w
  obtain ⟨M,hM,k'⟩ := k u w
  exact ⟨L+M, by simp [hL,hM], fun v => by simp [h',k']⟩

omit [Fintype σ] in
/-- A spanning family modulo the pivot detects vanishing in every order. -/
theorem Slots.of_directions {a : σ} {F : List (σ → K) → K} (h : Slots a F)
    {S : (σ → K) → Prop}
    (span : ∀ L : (σ → K) →ₗ[K] K, L (Pi.single a 1) = 0 →
      (∀ x, S x → L x = 0) → ∀ v, L v = 0)
    (n : ℕ) (hz : ∀ s : List (σ → K), s.length ≤ n → (∀ v ∈ s, S v) → F s = 0)
    (s : List (σ → K)) (hs : s.length ≤ n) : F s = 0 := by
  suffices ∀ t : List (σ → K), (t++s).length ≤ n → (∀ v ∈ t, S v) → F (t++s) = 0 by
    exact this [] hs (by simp)
  clear hs
  induction s with
  | nil => simpa using hz
  | cons v s ih =>
    intro t ht hS
    obtain ⟨L,ha,hv⟩ := h t s
    rw [hv]
    apply span L ha _ v
    intro x hx
    rw [← hv]
    change F (t ++ ([x] ++ s)) = 0
    rw [← List.append_assoc]
    exact ih _ (by simpa [Nat.add_assoc, Nat.add_comm 1] using ht) (by
      intro u hu
      rcases List.mem_append.mp hu with hh | hh
      · exact hS u hh
      · rwa [List.mem_singleton.mp hh])

/-- Coordinate directions suffice for the vanishing test. -/
theorem Slots.of_coordinates {a : σ} {F : List (σ → K) → K} (h : Slots a F)
    (n : ℕ) (hz : ∀ s : List (σ → K), s.length ≤ n →
      (∀ v ∈ s, ∃ i, v = Pi.single i 1) → F s = 0) :
    ∀ s : List (σ → K), s.length ≤ n → F s = 0 := by
  apply h.of_directions _ n hz
  intro L _ hl v
  have he : v = ∑ i, v i • (Pi.single i 1 : σ → K) := by
    funext j
    simp [Pi.single_apply]
  rw [he, map_sum]
  exact sum_eq_zero fun i _ => by rw [map_smul, hl _ ⟨i,rfl⟩, smul_zero]

end MvPolynomial.Surface
