module

public import Erdos89.Slabs

@[expose] public section

/-!
# Two large sets with separated coordinates at every embedding
-/

noncomputable section
open Finset NumberField Filter
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

theorem cell (K : Type) [Field K] [NumberField K] (C : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ b : ℝ, 0 < b ∧ ∀ (R : ℝ), 0 < R → ∀ P : Finset (𝓞 K), P ⊆ box K (C * R) →
      ∃ (A : Finset (𝓞 K)) (c : (K →+* ℂ) → ℝ), A ⊆ P ∧ b*P.card ≤ A.card ∧
      ∀ x ∈ A, ∀ σ : K →+* ℂ, |(emb σ x).re - c σ| ≤ ρ*R := by
  let M := ⌊2*C/ρ⌋₊
  let W : Finset ((K →+* ℂ) → ℕ) := Fintype.piFinset (fun _ => range (M+1))
  have hw : W.Nonempty := Fintype.piFinset_nonempty.mpr
    (fun _ => ⟨0,mem_range.mpr (Nat.succ_pos _)⟩)
  have hw' : 0 < (W.card:ℝ) := by exact_mod_cast card_pos.mpr hw
  refine ⟨(W.card:ℝ)⁻¹,by positivity,?_⟩
  intro R hr P hp
  let f (x : 𝓞 K) (σ : K →+* ℂ) := ⌊((emb σ x).re + C*R) / (ρ*R)⌋₊
  have hr' := mul_pos hρ hr
  have he (x) (hx : x ∈ P) (σ : K →+* ℂ) :=
    abs_le.mp ((Complex.abs_re_le_norm _).trans (mem_box.mp (hp hx) σ))
  have hf (x) (hx : x ∈ P) : f x ∈ W := by
    apply Fintype.mem_piFinset.mpr
    intro σ
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    rw [div_le_div_iff₀ hr' hρ]
    nlinarith [mul_le_mul_of_nonneg_right (he x hx σ).2 hρ.le]
  obtain ⟨v,-,hsize⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (b := (W.card:ℝ)⁻¹ * P.card) hf hw (by rw [nsmul_eq_mul,mul_inv_cancel_left₀ hw'.ne'])
  refine ⟨P.filter (fun x => f x = v),fun σ => (v σ:ℝ)*(ρ*R)-C*R,filter_subset _ _,hsize,?_⟩
  intro x hx σ
  obtain ⟨hxx,rfl⟩ := mem_filter.mp hx
  have hh : 0 ≤ (emb σ x).re+C*R := by linarith [(he x hxx σ).1]
  have h₁ := (le_div_iff₀ hr').mp (Nat.floor_le (div_nonneg hh hr'.le))
  have h₂ := (div_lt_iff₀ hr').mp (Nat.lt_floor_add_one (((emb σ x).re+C*R)/(ρ*R)))
  unfold f
  rw [abs_le]
  constructor <;> linarith

def Away (r : ℝ) (v : 𝓞 K) : Prop := ∀ σ : K →+* ℂ, r ≤ ‖emb σ v‖

omit [NumberField K] in
theorem Away.ne_zero {r : ℝ} {v : 𝓞 K} (h : Away r v) (hr : 0 < r)
    (σ : K →+* ℂ) : v ≠ 0 := by
  intro hv
  have hh := h σ
  simp only [hv,map_zero,norm_zero] at hh
  exact hr.not_ge hh

theorem separated (K : Type) [Field K] [NumberField K] {C : ℝ} (hc : 0 ≤ C) :
    ∃ α ρ : ℝ, 0 < α ∧ 0 < ρ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ P : Finset (𝓞 K), P.card = n → P ⊆ box K (C * scale (Module.finrank ℚ K) n) →
    ∃ A T : Finset (𝓞 K), A ⊆ P ∧ T ⊆ P ∧ Disjoint A T ∧ α * n^2 ≤ (A.card:ℝ)*T.card ∧
      ∀ x ∈ A, ∀ y ∈ T, Away (ρ * scale (Module.finrank ℚ K) n) (x-y) := by
  obtain ⟨ρ,hρ,h⟩ := outside_slabs K hc
  obtain ⟨b,hb,hcell⟩ := cell K C hρ
  refine ⟨b/2,ρ,by positivity,hρ,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hn' P hP hp
  let R := scale (Module.finrank ℚ K) n
  have hr : 0 < R := scale_pos _ hn'
  obtain ⟨A,c,ha,hca,hA⟩ := hcell R hr P hp
  obtain ⟨T,ht,hct,hT⟩ := hn P hP hp c
  have he (x) (hx : x ∈ A) (y) (hy : y ∈ T) : Away (ρ * R) (x-y) := by
    intro σ
    rw [map_sub]
    apply le_trans _ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re,abs_sub_comm]
    have hh := abs_add_le ((emb σ y).re - (emb σ x).re) ((emb σ x).re - c σ)
    rw [sub_add_sub_cancel] at hh
    linarith only [hh,hA x hx σ,hT y hy σ]
  refine ⟨A,T,ha,ht,?_,?_,he⟩
  · apply disjoint_left.mpr
    intro x hx hx'
    have hne : Nonempty (K →+* ℂ) := Fintype.card_pos_iff.mp
      (by rw [Embeddings.card]; exact Module.finrank_pos)
    exact (he x hx x hx').ne_zero (mul_pos hρ hr) hne.some (sub_self _)
  · rw [hP] at hca
    apply le_trans _ (mul_le_mul hca hct (by positivity) (Nat.cast_nonneg _))
    exact le_of_eq (by ring)

end Erdos89.Lattice
