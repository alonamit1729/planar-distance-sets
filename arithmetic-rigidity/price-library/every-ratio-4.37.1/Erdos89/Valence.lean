module

public import Erdos89.Cells

@[expose] public section

/-!
# Marginal bounds for the incidence relation on cells
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

theorem sum_fiber_bound {α β : Type*} [DecidableEq β] {S : Finset α} {B : Finset β}
    {f : α → β} (hf : ∀ x ∈ S, f x ∈ B) {w : α → ℝ} {v : β → ℝ}
    (h : ∀ y ∈ B, ∑ x ∈ S with f x = y, w x ≤ v y) :
    ∑ x ∈ S, w x ≤ ∑ y ∈ B, v y := by
  rw [← sum_fiberwise_of_maps_to hf w]
  exact sum_le_sum h

theorem sum_weight_le {α β : Type*} [DecidableEq β] {S : Finset α} {B : Finset β}
    {f : α → β} (hf : ∀ x ∈ S, f x ∈ B) {b : ℝ}
    (hb : ∀ y ∈ B, ((S.filter fun x => f x = y).card:ℝ) ≤ b)
    (v : β → ℝ) (hv : ∀ i ∈ B, 0 ≤ v i) :
    ∑ x ∈ S, v (f x) ≤ b * ∑ y ∈ B, v y := by
  rw [← sum_fiberwise_of_maps_to' hf v, mul_sum]
  apply sum_le_sum
  intro y hy
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hb y hy) (hv y hy)

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

/-- At most b incidences at every source or target label. -/
structure Valence (b : ℝ) (g : Motion) : Prop where
  row : ∀ i ∈ d.rows, (((d.edges g).filter fun c => c.1 = i).card:ℝ) ≤ b
  col : ∀ j ∈ d.cols, (((d.edges g).filter fun c => c.2 = j).card:ℝ) ≤ b

variable {d}

theorem Valence.sizeX (h : d.Valence b g) :
    ∑ c ∈ d.edges g, d.sizeX c.1 ≤ b*d.U.card := by
  have t := sum_weight_le (f := Prod.fst)
    (fun c hc => (mem_product.mp (d.edges_sub g hc)).1) h.row d.sizeX
    (fun _ hi => (d.sizeX_pos hi).le)
  rwa [sum_sizeX] at t

theorem Valence.sizeY (h : d.Valence b g) :
    ∑ c ∈ d.edges g, d.sizeY c.2 ≤ b*d.U.card := by
  have t := sum_weight_le (f := Prod.snd)
    (fun c hc => (mem_product.mp (d.edges_sub g hc)).2) h.col d.sizeY
    (fun _ hi => (d.sizeY_pos hi).le)
  rwa [sum_sizeY] at t

theorem Valence.card (h : d.Valence b g) : ((d.edges g).card:ℝ) ≤ b*d.rows.card := by
  simpa using sum_weight_le (f := Prod.fst)
    (fun c hc => (mem_product.mp (d.edges_sub g hc)).1) h.row
    (fun _ => 1) (fun _ _ => zero_le_one)

variable (d)

/-- A regular cell has multiplicity comparable to both populations. The
last inequality tests the total area of cells used by the motion. -/
structure Regular (P : Finset ℂ) (T : ℝ) (g : Motion) (c : ι × κ) : Prop where
  loX : mass P g * d.sizeX c.1 ≤ d.count g c * P.card * T
  loY : mass P g * d.sizeY c.2 ≤ d.count g c * P.card * T
  hi : d.count g c * P.card ≤ mass P g * T * Real.sqrt (d.area c)
  coverage : (P.card:ℝ) * d.sizeX c.1 ≤ T^4 * d.volume g

variable {d}

theorem Regular.compare_of_bounds {n k l a y T : ℝ} (hk : 0 < k)
    (ha : 0 < a) (hy : 0 < y) (ht : 1 ≤ T)
    (h₁ : k * a ≤ l * n * T) (h₂ : k * y ≤ l*n*T)
    (h₃ : l*n ≤ k*T*Real.sqrt (a*y)) :
    a ≤ T^4*y ∧ y ≤ T^4*a ∧ l*n ≤ k*T^3*a ∧ l*n ≤ k*T^3*y := by
  have ht' : 0 < T := by linarith
  have h (x : ℝ) (hx : k*x ≤ l*n*T) : x ≤ T^2 * Real.sqrt (a*y) := by
    apply le_of_mul_le_mul_left _ hk
    exact (hx.trans (mul_le_mul_of_nonneg_right h₃ ht'.le)).trans_eq (by ring)
  have hsq (x : ℝ) (hx' : 0 < x) (hx : k*x ≤ l*n*T) :
      x^2 ≤ T^4 * (a*y) := by
    apply (pow_le_pow_left₀ hx'.le (h x hx) 2).trans_eq
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have he : a ≤ T^4*y := le_of_mul_le_mul_left (by linarith [hsq a ha h₁]) ha
  have he' : y ≤ T^4*a := le_of_mul_le_mul_left (by linarith [hsq y hy h₂]) hy
  have hit (x : ℝ) (hx : 0 < x) (hxy : a*y ≤ T^4*x^2) :
      l*n ≤ k*T^3*x := by
    have hq : Real.sqrt (a*y) ≤ T^2*x :=
      Real.sqrt_le_iff.mpr ⟨by positivity,hxy.trans_eq (by ring)⟩
    exact (h₃.trans (mul_le_mul_of_nonneg_left hq (by positivity))).trans_eq (by ring)
  exact ⟨he,he',hit a ha (by linarith [mul_le_mul_of_nonneg_left he' ha.le]),
    hit y hy (by linarith [mul_le_mul_of_nonneg_right he hy.le])⟩

theorem Regular.compare (hr : d.Regular P T g c) (hk : 0 < mass P g) (ht : 1 ≤ T)
    (he : c ∈ d.edges g) :
    d.sizeX c.1 ≤ T^4*d.sizeY c.2 ∧ d.sizeY c.2 ≤ T^4*d.sizeX c.1 ∧
    d.count g c * P.card ≤ mass P g * T^3*d.sizeX c.1 ∧
    d.count g c * P.card ≤ mass P g * T^3*d.sizeY c.2 :=
  Regular.compare_of_bounds hk (d.pos_of_edge he).1 (d.pos_of_edge he).2 ht hr.loX hr.loY hr.hi

end Cells
end Erdos89
