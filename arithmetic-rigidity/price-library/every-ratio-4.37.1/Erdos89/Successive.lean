module

public import Erdos89.Progression

@[expose] public section

/-!
# Successive radii yield a large proper progression

The packing estimates telescope. Each new scale s contributes a side
of radius floor(δ/s). The factor for changing the ambient dimension
depends only on the initial dimension.
-/

noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

open Module
variable {G V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A : Finset G} {f : G → V}

variable [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {δ R : ℝ}

theorem radius_product {s q : ℝ} (hs : 0 < s) (hR : 0 < R) (hd : 0 < δ)
    (hq : δ/s ≤ q) (k : ℕ) :
    (6*R/s)^(k+1) * (6^(k^2)*(s/δ)^k) ≤
      (6:ℝ)^((k+1)^2)*(R/δ)^(k+1)*q := by
  have hh : (6:ℝ)^(k+1+k^2) ≤ 6^((k+1)^2) :=
    pow_le_pow_right₀ (by norm_num) (by nlinarith)
  calc
    _ = 6^(k+1+k^2)*(R/δ)^(k+1)*(δ/s) := by
      rw [pow_add _ (k+1),div_pow,mul_pow,div_pow,div_pow]
      simp only [pow_succ]
      field_simp
    _ ≤ _ := by gcongr

theorem Phase.box_aux (hf : Phase f) (hd : 0 < δ)
    (hR : 0 < R) (hu : R ≤ 1)
    (hA : ∀ i ∈ A, ‖f i‖ ≤ R)
    (hc : ∀ a b, a ∈ A → b ∈ A → ‖f a - f b‖ < R → a-b ∈ A)
    (k : ℕ) (hr : finrank ℝ (space f A) = k) (hk : (k:ℝ)*δ ≤ 1) :
    ∃ B : Finset G, Boxed k B ∧
      (∀ b ∈ B, f b ∈ space f A ∧ ‖f b‖ ≤ (k:ℝ)*δ) ∧
      (A.card:ℝ) ≤ 6^(k^2)*(R/δ)^k * B.card := by
  induction k generalizing A R with
  | zero =>
    let B := univ.filter fun x => f x = 0
    have hb : Boxed 0 B := by
      refine .base (mem_filter.mpr ⟨mem_univ _,hf.zero⟩) ?_
      intro x hx y hy
      have h₀ := (mem_filter.mp hx).2
      have h₁ := (mem_filter.mp hy).2
      apply mem_filter.mpr
      exact ⟨mem_univ _,by rw [hf.sub,h₀,h₁,sub_zero]; simp [h₀,h₁]⟩
    have hs : A ⊆ B := by
      intro a ha
      have h := mem_space f ha
      rw [Submodule.finrank_eq_zero.mp hr,Submodule.mem_bot] at h
      exact mem_filter.mpr ⟨mem_univ _,h⟩
    refine ⟨B,hb,?_,?_⟩
    · intro b hb
      simp [(mem_filter.mp hb).2]
    simpa using (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs))
  | succ k ih =>
    obtain ⟨v,hv,S,hs,hp,hn,he,hs',hc',hm⟩ :=
      hf.step (by rw [hr]; omega) hu hA hc
    have hs'' : finrank ℝ (space f S) = k := by omega
    rw [Nat.cast_succ] at hk
    obtain ⟨B,hB,hb,hl⟩ := ih hp ((hA v hv).trans hu) hs' hc' hs'' (by linarith)
    let m := ⌊δ / ‖f v‖⌋₊
    have hm' : (m:ℝ) * ‖f v‖ ≤ δ := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
    obtain ⟨he',hx⟩ := hf.extend_card hn hk hd.le hm' hb
    refine ⟨extend B v m,.step v m hB he',?_,?_⟩
    · intro z hz
      rw [Nat.cast_succ]
      refine ⟨?_,(hx _ hz).1⟩
      have hh : space f S ⊔ ℝ ∙ f v ≤ space f A :=
        sup_le (space_mono f hs) ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_space f hv))
      exact hh (hx z hz).2
    rw [hr] at hm
    apply hm.trans
    rw [he',Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    apply (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (6*R/‖f v‖)^(k+1))).trans
    have hh : δ/‖f v‖ ≤ 2*(m:ℝ)+1 := by
      have hi : δ/‖f v‖ < m+1 := Nat.lt_floor_add_one _
      linarith [Nat.cast_nonneg (α:=ℝ) m]
    linarith [mul_le_mul_of_nonneg_right (radius_product hp hR hd hh k) (Nat.cast_nonneg B.card)]

end Erdos89.Additive
