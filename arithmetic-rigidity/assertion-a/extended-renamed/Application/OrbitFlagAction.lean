module

public import Application.OrbitSelection
public import Reusable.Analysis.OrbitFlag
import Reusable.Analysis.OrbitFlagCoordinates
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Orthogonal coordinates on whole orbits

Use the inverse complex chart restricted to the real form as a list of separating
coordinates. Keep one entry from each conjugate pair. The orthogonal flag is defined
on this real form with its original metric, independently of the particular motion.
-/

public section
open Module
open scoped ComplexConjugate
namespace PriceEntropy

variable {E F κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field F] {m : ℕ}

/-- One orthogonal decomposition and one similarity per block, valid for all
motions acting by the same ordered list of embeddings. Multiplication in a pair
is coordinatewise. The map `d` records the diagonal entries recovered from the
first embedding in the orbit. -/
@[expose] def OrthogonalBlocks (t : E →ₗ[ℝ] (κ → ℂ)) (τ : F ≃+* F)
    (f : Fin m → F →+* ℂ) (σ : κ ↪ (F →+* ℂ))
    {X : Type} [Ring X] [Algebra ℝ X] (d : ℂ → X) : Prop :=
  ∃ (A : Fin m → Submodule ℝ E) (U : E ≃ₗᵢ[ℝ] PiLp 2 fun i => A i)
      (g : ∀ i, A i ≃ₗ[ℝ] X),
    (∀ x i, U x i = (A i).orthogonalProjectionOnto x) ∧
    (∀ y, U.symm y = ∑ i, (y i : E)) ∧
    ∀ (a : F), τ a = a⁻¹ → ∀ N : E →L[ℝ] E, (∀ x j, t (N x) j = σ j a * t x j) →
      ∃ B : ∀ i j, A j →L[ℝ] A i,
        (∀ i j, ‖B i j‖ ≤ ‖N‖) ∧
        (∀ i j, i < j → B i j = 0) ∧
        (∀ i x, g i (B i i x) = d (f i a) * g i x) ∧
        (∀ x i, U (N x) i = ∑ j, B i j (U x j))

private theorem blocks_of_coordinates (t : E →ₗ[ℝ] (κ → ℂ)) (τ : F ≃+* F)
    (f : Fin m → F →+* ℂ) (σ : κ ↪ (F →+* ℂ))
    {X : Type} [Ring X] [Algebra ℝ X] {d : ℂ → X} (e : E ≃ₗ[ℝ] (Fin m → X))
    (h : ∀ a : F, τ a = a⁻¹ → ∀ N : E →L[ℝ] E, (∀ x j, t (N x) j = σ j a * t x j) →
      ∀ x i, e (N x) i = d (f i a) * e x i) :
    OrthogonalBlocks t τ f σ d := by
  obtain ⟨A,U,g,hU,hV,_,_,hB⟩ := e.exists_orthogonal_blocks (X := fun _ => X)
  refine ⟨A,U,g,hU,hV,?_⟩
  intro a ha N hn
  exact hB N (fun i => LinearMap.mul ℝ X (d (f i a))) fun i x _ => h a ha N hn x i

private theorem blocks_of_four (t : E →ₗ[ℝ] (κ → ℂ)) (ht : Function.Injective t)
    (τ : F ≃+* F) (f : Fin m → F →+* ℂ) (σ : κ ↪ (F →+* ℂ))
    (hc : ∀ l j, σ j = star (σ l) → ∀ x, t x j = conj (t x l))
    (hd : finrank ℝ E = m*4) (b : Fin m × Fin 4 ≃ κ)
    (h : ∀ i, σ (b (i,0)) = f i ∧ σ (b (i,1)) = star (f i) ∧
      σ (b (i,2)) = (f i).comp τ.toRingHom ∧ σ (b (i,3)) = star ((f i).comp τ.toRingHom)) :
    OrthogonalBlocks t τ f σ (fun z => (z,z⁻¹)) := by
  rw [← Fintype.card_fin m] at hd
  obtain ⟨e,he⟩ := t.exists_complex_pair_coordinates ht b hd (by
    intro x i
    obtain ⟨h₀,h₁,h₂,h₃⟩ := h i
    exact ⟨hc _ _ (by rw [h₁,h₀]) x,hc _ _ (by rw [h₃,h₂]) x⟩)
  apply blocks_of_coordinates t τ f σ e
  intro a ha N hn x i
  obtain ⟨h₀,_,h₂,_⟩ := h i
  rw [he,he,hn,hn,h₀,h₂,RingHom.comp_apply,
    RingEquiv.coe_toRingHom,ha,map_inv₀]
  rfl

set_option maxHeartbeats 1400000 in
/-- The ordered real-form coordinates and the middle-family generation conclusion
give the common real orthogonal flag and the exact quotient actions in all four cases.
No prior bound on the norm of either direction of the coordinate change is used. -/
theorem OrbitClass.orthogonal_blocks {J : Type*} (k : OrbitClass)
    (t : E →ₗ[ℝ] (κ → ℂ)) (ht : Function.Injective t)
    (τ : F ≃+* F) (f : Fin m → F →+* ℂ) (σ : κ ↪ (F →+* ℂ))
    (ω : κ → κ) (a : J → F) (hgen : Subfield.closure (Set.range a) = ⊤)
    (hreal : k = .real → ∀ j i, (f i (a j)).im = 0)
    (b : Fin m × Fin k.width ≃ κ)
    (hord : ∀ i j, σ (b (i,j)) =
      OrbitClass.entry star (fun g : F →+* ℂ => g.comp τ.toRingHom) (f i) k j)
    (hω : ∀ i x, σ (ω i) x = conj (σ i x))
    (hc : ∀ x i, t x (ω i) = conj (t x i))
    (hd : finrank ℝ E = m*k.width) :
    match k with
    | .real => OrthogonalBlocks t τ f σ (fun z => (z.re,(z⁻¹).re))
    | .compact => OrthogonalBlocks t τ f σ id
    | .nearReal | .separated => OrthogonalBlocks t τ f σ (fun z => (z,z⁻¹)) := by
  have hconj (l j : κ) (he : σ j = star (σ l)) (x : E) : t x j = conj (t x l) := by
    have hω' : σ (ω l) = star (σ l) := RingHom.ext (hω l)
    rw [σ.injective (he.trans hω'.symm), hc]
  cases k with
  | real =>
    have hfix (i : Fin m) : star (f i) = f i := by
      apply RingHom.eq_of_eqOn_of_field_closure_eq_top hgen
      rintro _ ⟨j,rfl⟩
      exact Complex.conj_eq_iff_im.mpr (hreal rfl j i)
    have hr (x : E) (j : κ) : conj (t x j) = t x j := by
      apply Eq.symm
      apply hconj
      obtain ⟨⟨i,q⟩,rfl⟩ := b.surjective j
      rw [hord]
      simp only [entry]
      split
      · exact (hfix i).symm
      · exact RingHom.ext fun z => (RingHom.congr_fun (hfix i) (τ z)).symm
    change Fin m × Fin 2 ≃ κ at b
    rw [← Fintype.card_fin m] at hd
    obtain ⟨e,he⟩ := t.exists_real_pair_coordinates ht b hd hr
    apply blocks_of_coordinates t τ f σ e
    intro c hτ N hn x i
    have h₀ : σ (b (i,(0 : Fin 2))) = f i := hord i (0 : Fin 2)
    have h₁ : σ (b (i,(1 : Fin 2))) = (f i).comp τ.toRingHom := hord i (1 : Fin 2)
    rw [he,he,hn,hn,h₀,h₁,RingHom.comp_apply,
      RingEquiv.coe_toRingHom,hτ,map_inv₀]
    simp only [Complex.mul_re, fun j => Complex.conj_eq_iff_im.mp (hr x j), mul_zero, sub_zero]
    rfl
  | compact =>
    change Fin m × Fin 2 ≃ κ at b
    rw [← Fintype.card_fin m] at hd
    have h₀ (i) : σ (b (i,(0 : Fin 2))) = f i := hord i (0 : Fin 2)
    have h₁ (i) : σ (b (i,(1 : Fin 2))) = star (f i) := hord i (1 : Fin 2)
    obtain ⟨e,he⟩ := t.exists_complex_coordinates ht b hd (fun x i =>
      hconj _ _ (by rw [h₀,h₁]) x)
    apply blocks_of_coordinates t τ f σ e
    intro c _ N hn x i
    rw [he,he,hn,h₀]
    rfl
  | nearReal | separated =>
    exact blocks_of_four t ht τ f σ hconj hd b
      fun i => ⟨hord i (0 : Fin 4),hord i (1 : Fin 4),hord i (2 : Fin 4),hord i (3 : Fin 4)⟩

end PriceEntropy
