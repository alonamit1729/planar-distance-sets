module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio-4.37.1) for Lean 4.37.1 and its Mathlib (2027-01-02).

public import Erdos89.Integral

@[expose] public section

/-!
# Packing the integral lattice

Reduction modulo an integer larger than the diameter is injective.
The resulting count is sufficient for a fixed field and avoids any
boundary estimate that depends on the shape of a fundamental domain.
-/

noncomputable section
open Finset NumberField
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

/-- Restriction of an embedding to integral elements. -/
def emb (σ : K →+* ℂ) : 𝓞 K →+* ℂ := σ.comp (algebraMap (𝓞 K) K)

theorem finite_box (K : Type) [Field K] [NumberField K] (R : ℝ) :
    {x : 𝓞 K | ∀ σ : K →+* ℂ, ‖emb σ x‖ ≤ R}.Finite := by
  refine Set.Finite.of_injOn (f := algebraMap (𝓞 K) K) ?_
    RingOfIntegers.coe_injective.injOn (Embeddings.finite_of_norm_le K ℂ R)
  exact fun x hx => ⟨RingOfIntegers.isIntegral_coe x,hx⟩

def box (K : Type) [Field K] [NumberField K] (R : ℝ) : Finset (𝓞 K) :=
  (finite_box K R).toFinset

@[simp] theorem mem_box {R : ℝ} {x : 𝓞 K} :
    x ∈ box K R ↔ ∀ σ : K →+* ℂ, ‖emb σ x‖ ≤ R :=
  Set.Finite.mem_toFinset _

theorem box_mono {R S : ℝ} (h : R ≤ S) : box K R ⊆ box K S :=
  fun _ hx => mem_box.mpr fun σ => (mem_box.mp hx σ).trans h

theorem add_box {x y : 𝓞 K} {R S : ℝ} (hx : x ∈ box K R) (hy : y ∈ box K S) :
    x+y ∈ box K (R+S) := by
  refine mem_box.mpr fun σ => ?_
  rw [map_add]
  exact (norm_add_le ..).trans (add_le_add (mem_box.mp hx σ) (mem_box.mp hy σ))

theorem sub_box {x y : 𝓞 K} {R S : ℝ} (hx : x ∈ box K R) (hy : y ∈ box K S) :
    x-y ∈ box K (R+S) := by
  refine mem_box.mpr fun σ => ?_
  rw [map_sub]
  exact (norm_sub_le ..).trans (add_le_add (mem_box.mp hx σ) (mem_box.mp hy σ))

theorem box_of_balanced {A : Finset (𝓞 K)} {C : ℝ} (h : Balanced A C) :
    A ⊆ box K (C * scale (Module.finrank ℚ K) A.card) :=
  fun x hx => mem_box.mpr (h x hx)

theorem reduction_injective {A : Finset (𝓞 K)} {R : ℝ} (h : A ⊆ box K R)
    {m : ℕ} (hm : 2*R < (m : ℝ)) :
    Set.InjOn (Ideal.Quotient.mk (Ideal.span {(m : 𝓞 K)})) (A : Set (𝓞 K)) := by
  intro x hx y hy e
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
  by_cases h0 : v = 0
  · exact sub_eq_zero.mp (by simpa [h0] using hv)
  obtain ⟨σ,hσ⟩ : ∃ σ : K →+* ℂ, 1 ≤ ‖emb σ v‖ := exists_conjugate_one_le_norm h0
  have hxy := mem_box.mp (sub_box (h hx) (h hy)) σ
  rw [hv,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at hxy
  have := le_mul_of_one_le_right (Nat.cast_nonneg m : (0:ℝ) ≤ m) hσ
  linarith

theorem card_box_nat {R : ℝ} (K : Type) [Field K] [NumberField K]
    {m : ℕ} (hm : 2*R < (m : ℝ)) (hpos : m ≠ 0) :
    (box K R).card ≤ m ^ Module.finrank ℚ K := by
  let I : Ideal (𝓞 K) := Ideal.span {(m : 𝓞 K)}
  have hc : Nat.card (𝓞 K ⧸ I) = m ^ Module.finrank ℚ K := by
    rw [← Ideal.absNorm_eq_natCard]
    unfold I
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank]
  have : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero (hc.symm ▸ pow_ne_zero _ hpos)
  have hi := reduction_injective (K := K) (A := box K R) (Subset.refl _) hm
  have hcard := Nat.card_le_card_of_injective
    (fun x : ↥(box K R) => Ideal.Quotient.mk I x) (fun x y he =>
      Subtype.ext (hi x.property y.property he))
  rw [hc,Nat.card_eq_fintype_card,Fintype.card_coe] at hcard
  exact hcard

theorem card_box (K : Type) [Field K] [NumberField K] {R : ℝ} (hr : 0 ≤ R) :
    ((box K R).card : ℝ) ≤ (2*R+1)^Module.finrank ℚ K := by
  have hm : 2*R < (↑(⌊2*R⌋₊ + 1) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
  apply le_trans (Nat.cast_le.mpr (card_box_nat K hm (Nat.succ_ne_zero _)))
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le (show 0 ≤ 2*R by positivity)]) _

/-- A bound linear in the size n used to set the scale. -/
theorem card_scaled_box (K : Type) [Field K] [NumberField K] {C : ℝ} (hc : 0 ≤ C)
    {n : ℕ} (hn : 0 < n) :
    ((box K (C * scale (Module.finrank ℚ K) n)).card : ℝ) ≤
      (2*C+1)^Module.finrank ℚ K * n := by
  have h := scale_one_le (Module.finrank ℚ K) hn
  have hp := scale_pos (Module.finrank ℚ K) hn
  apply (card_box K (mul_nonneg hc hp.le)).trans
  calc
    _ ≤ ((2*C+1) * scale (Module.finrank ℚ K) n)^Module.finrank ℚ K :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by rw [mul_pow,scale_pow Module.finrank_pos]

end Erdos89.Lattice
