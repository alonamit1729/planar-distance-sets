module

public import Erdos89.Exponents

@[expose] public section

/-!
# Counting surviving vectors of one prescribed length
-/

noncomputable section
open Finset NumberField Filter Erdos89.Lattice
open scoped Classical nonZeroDivisors

namespace Erdos89.StableField

variable (F : StableField)

def lengthNZ (v : 𝓞 F.K) (hv : v ≠ 0) : NZ F.K :=
  ⟨F.lengthIdeal v,mem_nonZeroDivisors_iff_ne_zero.mpr (F.lengthIdeal_ne hv)⟩

theorem log_length_le {v : 𝓞 F.K} (hv : v ≠ 0) {L C : ℝ} (hl : 0 < L)
    {n : ℕ} (hn : 0 < n) (hc : C ^ Module.finrank ℚ F.K ≤ (n:ℝ))
    (hbox : v ∈ box F.K (C * scale (Module.finrank ℚ F.K) n)) :
    Real.log (sizeI (F.lengthNZ v hv)) ≤ ⌈4*L⌉₊ * height L n := by
  have he : sizeI (F.lengthNZ v hv) ≤ (n:ℝ)^4 := by
    change (Ideal.absNorm (F.lengthIdeal v):ℝ) ≤ _
    rw [lengthIdeal_size,show (4:ℕ) = 2*2 from rfl,pow_mul]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((principal_bound hbox).trans ?_) _
    rw [mul_pow,scale_pow Module.finrank_pos,sq]
    exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
  apply (Real.log_le_log (sizeI_pos _) he).trans
  rw [Real.log_pow]
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hh : 0 ≤ height L n := div_nonneg hlog hl.le
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil (4*L)) hh)
  unfold height
  push_cast
  field_simp
  exact le_rfl

theorem valid_displacement {v w : 𝓞 F.K} (hv : v ≠ 0) (hw : w ≠ 0)
    (he : ‖F.evalC w‖ = ‖F.evalC v‖) {E : ℕ} {Y : ℝ}
    (h : Clean (powers E) (F.mirror.side Y) w) :
    Compatible F.mirror E (F.lengthNZ v hv) Y (Lattice.principal w) := by
  refine ⟨principal_ne.mpr hw,?_,?_⟩
  · intro p
    change ord p (F.lengthIdeal v) = _
    rw [← F.lengthIdeal_eq he,F.ord_lengthIdeal hw]
  · intro p hp
    exact lt_of_not_ge (fun hge => h p hp ((ord_ge _ (principal_ne.mpr hw)).mp hge))

def lengthCost (C ρ L : ℝ) (E : ℕ) : ℕ :=
  (box F.K (C/ρ)).card * possibilities F.K ⌈4*L⌉₊ E

theorem few_vectors {L C ρ : ℝ} (hl : 0 < L) (hρ : 0 < ρ)
    {n : ℕ} (hn : 0 < n) (hy : 0 < height L n) (hc : C ^ Module.finrank ℚ F.K ≤ (n:ℝ))
    {E : ℕ} {V : Finset (𝓞 F.K)}
    (h : ∀ v ∈ V, v ∈ box F.K (C * scale (Module.finrank ℚ F.K) n) ∧
      Away (ρ * scale (Module.finrank ℚ F.K) n) v ∧
      Clean (powers E) (F.mirror.side (height L n)) v)
    (he : ∀ v ∈ V, ∀ w ∈ V, ‖F.evalC v‖ = ‖F.evalC w‖) :
    V.card ≤ F.lengthCost C ρ L E := by
  obtain hV|⟨v,hv⟩ := V.eq_empty_or_nonempty
  · simp [hV]
  have hr := scale_pos (Module.finrank ℚ F.K) hn
  have hz (w) (hw : w ∈ V) : w ≠ 0 :=
    (h w hw).2.1.ne_zero (mul_pos hρ hr) F.K.subtype
  have hi : (V.image Lattice.principal).card ≤ possibilities F.K ⌈4*L⌉₊ E := by
    apply card_compatible (τ:=F.mirror) hy (F.log_length_le (hz v hv) hl hn hc (h v hv).1)
    intro I hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    exact F.valid_displacement (hz v hv) (hz w hw) (he w hw v hv) (h w hw).2.2
  apply le_trans _ (Nat.mul_le_mul_left _ hi)
  apply card_le_mul_card_image_of_maps_to (fun w hw => mem_image_of_mem Lattice.principal hw)
  intro I _
  apply few_generators hr hρ
  · intro w hw
    have hh := h w (mem_filter.mp hw).1
    exact ⟨hh.1,hh.2.1⟩
  · exact fun _ hw _ hw' => (mem_filter.mp hw).2.trans (mem_filter.mp hw').2.symm

end Erdos89.StableField
