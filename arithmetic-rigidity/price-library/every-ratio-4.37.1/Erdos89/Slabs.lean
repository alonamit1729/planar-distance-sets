module

public import Erdos89.Packing

@[expose] public section

/-!
# Separating the embeddings

The translates of a thin slab by a suitably spaced progression of
ordinary integers are disjoint. They fit in a box of comparable size.
-/

noncomputable section
open Finset NumberField Filter
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

def slab (P : Finset (𝓞 K)) (σ : K →+* ℂ) (c r : ℝ) :=
  P.filter (fun x => |(emb σ x).re - c| < 2*r)

omit [NumberField K] in
theorem slab_shift {P : Finset (𝓞 K)} (σ : K →+* ℂ) {c r : ℝ} {m : ℕ}
    (hm : 4*r < m) {x y : 𝓞 K} (hx : x ∈ slab P σ c r) (hy : y ∈ slab P σ c r)
    {i j : ℕ} (h : x + (↑(i*m) : 𝓞 K) = y + ↑(j*m)) : j ≤ i := by
  by_contra! hji
  have hj : ((i*m+m:ℕ):ℝ) ≤ ↑(j*m) := by
    exact_mod_cast (show i*m+m ≤ j*m by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hji)
  have he := congrArg (fun z => (emb σ z).re) h
  simp only [map_add,map_natCast,Complex.add_re,Complex.natCast_re] at he
  rw [Nat.cast_add] at hj
  linarith [(abs_lt.mp (mem_filter.mp hx).2).2,(abs_lt.mp (mem_filter.mp hy).2).1]

theorem slab_card {P : Finset (𝓞 K)} {C R r : ℝ} (hP : P ⊆ box K (C*R))
    {J : ℕ} (hr : 0 ≤ r) (hJ : (J:ℝ) * (4*r+1) ≤ R) (σ : K →+* ℂ) (c : ℝ) :
    J * (slab P σ c r).card ≤ (box K ((C+1)*R)).card := by
  let m := ⌊4*r⌋₊ + 1
  have hm : 4*r < m := by unfold m; push_cast; exact Nat.lt_floor_add_one _
  have hm' : (m:ℝ) ≤ 4*r+1 := by
    unfold m
    push_cast
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  let f (a : ℕ × 𝓞 K) := a.2 + (↑(a.1*m) : 𝓞 K)
  rw [← card_range J,← card_product]
  apply card_le_card_of_injOn f
  · rintro ⟨i,x⟩ ha
    obtain ⟨hi,hx⟩ := mem_product.mp ha
    have hii : (i:ℝ) ≤ J := Nat.cast_le.mpr (mem_range.mp hi).le
    have hbox : (↑(i*m) : 𝓞 K) ∈ box K R := by
      apply mem_box.mpr
      intro τ
      rw [map_natCast,Complex.norm_natCast,Nat.cast_mul]
      exact (mul_le_mul hii hm' (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hJ
    rw [add_mul,one_mul]
    exact add_box (hP (mem_filter.mp hx).1) hbox
  · rintro ⟨i,x⟩ hx ⟨j,y⟩ hy he
    have hi := (mem_product.mp hx).2
    have hj := (mem_product.mp hy).2
    obtain rfl : i = j := le_antisymm (slab_shift σ hm hj hi he.symm) (slab_shift σ hm hi hj he)
    exact Prod.ext rfl (add_right_cancel he)

theorem scale_top {d : ℕ} (h : 0 < d) : Tendsto (scale d) atTop atTop :=
  (tendsto_rpow_atTop (show 0 < (d:ℝ)⁻¹ by positivity)).comp tendsto_natCast_atTop_atTop

/-- All but half the points can be kept outside any prescribed collection
of thin slabs, one slab for each embedding. -/
theorem outside_slabs (K : Type) [Field K] [NumberField K] {C : ℝ} (hc : 0 ≤ C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop, ∀ P : Finset (𝓞 K), P.card = n →
    P ⊆ box K (C * scale (Module.finrank ℚ K) n) → ∀ c : (K →+* ℂ) → ℝ,
    ∃ T ⊆ P, (n:ℝ)/2 ≤ T.card ∧ ∀ y ∈ T, ∀ σ : K →+* ℂ,
      2 * (ρ * scale (Module.finrank ℚ K) n) ≤ |(emb σ y).re - c σ| := by
  let d := Module.finrank ℚ K
  let b := (2*(C+1)+1)^d
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt (2*d*b)
  have hj : 0 < (J:ℝ) := lt_of_le_of_lt (by positivity) hJ
  let ρ := 1 / (8*(J:ℝ))
  refine ⟨ρ,by unfold ρ; positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ), (scale_top (d:=d) Module.finrank_pos).eventually_ge_atTop
    (2*(J:ℝ))] with n hn hr P hP hp c
  let R := scale d n
  let S (σ) := slab P σ (c σ) (ρ*R)
  let U := univ.biUnion S
  have hrad : (J:ℝ)*(4*(ρ*R)+1) ≤ R := by
    have he : (J:ℝ)*(4*(ρ*R)+1) = R/2+J := by unfold ρ; field_simp; ring
    rw [he]
    change 2*(J:ℝ) ≤ R at hr
    linarith
  have hs (σ) : (J:ℝ)*(S σ).card ≤ b*n := by
    have hr' := scale_pos d hn
    exact (Nat.cast_le (α:=ℝ) |>.mpr (slab_card hp
      (show 0 ≤ ρ*R by unfold ρ R; positivity) hrad σ (c σ)) |>.trans'
      (by simp only [S,Nat.cast_mul, le_refl])).trans (card_scaled_box K (by positivity) hn)
  have hu : (J:ℝ)*U.card ≤ (d:ℝ)*(b*n) := by
    have hct : (U.card:ℝ) ≤ ∑ σ, ((S σ).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s:=univ) (t:=S))
    apply (mul_le_mul_of_nonneg_left hct hj.le).trans
    rw [mul_sum]
    apply (sum_le_sum (fun σ _ => hs σ)).trans_eq
    rw [sum_const,card_univ,nsmul_eq_mul,Embeddings.card]
  have hu' : (U.card:ℝ) ≤ n/2 := by
    apply (mul_le_mul_iff_right₀ hj).mp
    linarith only [hu,mul_le_mul_of_nonneg_right hJ.le (Nat.cast_nonneg n)]
  refine ⟨P \ U,sdiff_subset,?_,?_⟩
  · have hh : (P.card:ℝ) ≤ (P \ U).card + (U.card:ℝ) := by
      exact_mod_cast (show P.card ≤ (P \ U).card + U.card from card_le_card_sdiff_add_card)
    rw [hP] at hh
    linarith
  · intro y hy σ
    exact le_of_not_gt fun hh => (mem_sdiff.mp hy).2 (mem_biUnion.mpr
      ⟨σ,mem_univ _,mem_filter.mpr ⟨(mem_sdiff.mp hy).1,hh⟩⟩)

end Erdos89.Lattice
