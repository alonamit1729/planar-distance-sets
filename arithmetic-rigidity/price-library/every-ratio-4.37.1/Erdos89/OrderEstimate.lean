module

public import Erdos89.DifferenceOverlap

@[expose] public section

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

def inc (F : StableField) : 𝓞 F.K →+* ℂ := F.K.subtype.comp (algebraMap (𝓞 F.K) F.K)

theorem inc_inj (F : StableField) : Function.Injective (inc F) := by
  intro x y he
  apply Subtype.ext
  exact F.K.subtype.injective he

@[simp] theorem inc_mem (F : StableField) (z : 𝓞 F.K) : inc F z ∈ F.K :=
  (z:F.K).property

theorem whole_box (F : StableField) (u : ℂ) (H : ℝ) :
    Whole F u H ↔ ∃ v ∈ Lattice.box F.K H, inc F v = u := by
  have he (x : F.K) : IsIntegral ℤ (x:ℂ) ↔ IsIntegral ℤ x :=
    isIntegral_algHom_iff F.K.subtype.toIntAlgHom F.K.subtype.injective
  constructor
  · rintro ⟨hi,x,rfl,hx⟩
    exact ⟨⟨x,(he x).mp hi⟩,Lattice.mem_box.mpr hx,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨(he _).mpr v.property,v,rfl,Lattice.mem_box.mp hv⟩

def pick (F : StableField) (x : ℂ) : F.K := if hx : x ∈ F.K then ⟨x,hx⟩ else 0

theorem pick_spec (hx : x ∈ F.K) : (pick F x:ℂ) = x := by simp [pick,hx]

@[simp] theorem pick_coe (x : F.K) : pick F (x:ℂ) = x := by simp [pick,x.property]

@[simp] theorem pick_inc (x : 𝓞 F.K) : pick F (inc F x) = x := pick_coe (x:F.K)

theorem pick_add (hx : x ∈ F.K) (hy : y ∈ F.K) : pick F (x+y) = pick F x + pick F y := by
  apply Subtype.ext
  rw [pick_spec (F.K.add_mem hx hy),Subfield.coe_add,pick_spec hx,pick_spec hy]

theorem pick_sub (hx : x ∈ F.K) (hy : y ∈ F.K) : pick F (x-y) = pick F x - pick F y := by
  apply Subtype.ext
  rw [pick_spec (F.K.sub_mem hx hy),Subfield.coe_sub,pick_spec hx,pick_spec hy]

theorem pick_mul (hx : x ∈ F.K) (hy : y ∈ F.K) : pick F (x*y) = pick F x * pick F y := by
  apply Subtype.ext
  rw [pick_spec (F.K.mul_mem hx hy),Subfield.coe_mul,pick_spec hx,pick_spec hy]

theorem pick_div (hx : x ∈ F.K) (hy : y ∈ F.K) : pick F (x/y) = pick F x / pick F y := by
  apply Subtype.ext
  rw [pick_spec (F.K.div_mem hx hy),Subfield.coe_div,pick_spec hx,pick_spec hy]

theorem pick_ne (hx : x ∈ F.K) (hz : x ≠ 0) : pick F x ≠ 0 := by
  intro he
  exact hz ((pick_spec hx).symm.trans (by rw [he]; rfl))

theorem picked (h : Capped F x H) (σ : F.K →+* ℂ) : ‖σ (pick F x)‖ ≤ H := by
  obtain ⟨z,rfl,hz⟩ := h
  simpa using hz σ
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

theorem cofactor_bound {x : 𝓞 L₀} (hx : x ∈ Lattice.box L₀ H) (hH : 1 ≤ H)
    (σ : L₀ →+* ℂ) :
    (Ideal.absNorm (principal x):ℝ) ≤ H ^ Module.finrank ℚ L₀ * ‖emb σ x‖ := by
  rw [integral_norm,← prod_erase_mul univ _ (mem_univ σ)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc
    _ ≤ ∏ _ ∈ univ.erase σ, H :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _) fun τ _ => Lattice.mem_box.mp hx τ
    _ ≤ _ := by
      rw [prod_const,card_erase_of_mem (mem_univ _),card_univ,Embeddings.card]
      exact pow_le_pow_right₀ hH (Nat.sub_le _ _)

theorem norm_pos {x : 𝓞 L₀} (hx : x ≠ 0) : 0 < Ideal.absNorm (principal x) :=
  Nat.pos_of_ne_zero fun h => (principal_ne.mpr hx) (Ideal.absNorm_eq_zero_iff.mp h)

theorem cofactor {x : 𝓞 L₀} (hx : x ∈ Lattice.box L₀ H) (hH : 1 ≤ H) (hz : x ≠ 0) :
    ∃ z ∈ Lattice.box L₀ (H ^ Module.finrank ℚ L₀),
      x*z = (Ideal.absNorm (principal x) : 𝓞 L₀) := by
  obtain ⟨z,he⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (principal x))
  refine ⟨z,Lattice.mem_box.mpr fun σ => ?_,he.symm⟩
  have hp : 0 < ‖emb σ x‖ := norm_pos_iff.mpr (by
    change σ (x:L₀) ≠ 0
    exact (map_ne_zero σ).mpr (fun h => hz (Subtype.ext h)))
  have ht := cofactor_bound hx hH σ
  have hu := congrArg (fun y => ‖emb σ y‖) he
  simp only [map_natCast,Complex.norm_natCast,map_mul,norm_mul] at hu
  rw [hu,mul_comm] at ht
  exact le_of_mul_le_mul_right ht hp

theorem whole_inverse (h : Whole F x H) (hz : x ≠ 0) (hH : 1 ≤ H) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ H^F.degree ∧ Whole F ((m:ℂ)*x⁻¹) (H^F.degree) := by
  obtain ⟨v,hv,rfl⟩ := (whole_box F x H).mp h
  have h₀ : v ≠ 0 := fun h => hz (by rw [h,map_zero])
  obtain ⟨z,ht,he⟩ := cofactor hv hH h₀
  refine ⟨_,norm_pos h₀,principal_bound hv,(whole_box ..).mpr ⟨z,ht,?_⟩⟩
  rw [← div_eq_mul_inv,eq_div_iff hz,mul_comm,← map_mul,he,map_natCast]

theorem whole_const (F : StableField) (m : ℕ) : Whole F (m:ℂ) m :=
  ⟨isIntegral_natCast _,(m:F.K),by simp,fun σ => by simp⟩

theorem whole_scale (h : Whole F x H) (m : ℕ) : Whole F ((m:ℂ)*x) (m*H) :=
  (whole_const ..).mul h

theorem limited_lower (h : Limited F u a) : 0 ≤ a := by
  obtain ⟨m,hm,h₁,_⟩ := h
  exact one_le_exp_iff.mp ((by exact_mod_cast hm : (1:ℝ) ≤ m).trans h₁)

theorem limited_inverse (h : Limited F u a) (hu : u ≠ 0) :
    Limited F u⁻¹ ((F.degree+1)*a) := by
  have ha := limited_lower h
  obtain ⟨m,hm,h₁,h₂⟩ := h
  obtain ⟨n,hn,h₃,h₄⟩ := whole_inverse h₂ (mul_ne_zero (by exact_mod_cast hm.ne') hu)
    (one_le_exp_iff.mpr ha)
  rw [Limited,add_mul,one_mul,exp_add,exp_nat_mul]
  refine ⟨n,hn,h₃.trans (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr ha)),?_⟩
  have ht := whole_scale h₄ m
  have h₀ : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show (m:ℂ)*(n*((m:ℂ)*u)⁻¹) = n*u⁻¹ by field_simp] at ht
  rw [mul_comm _ (exp a)]
  exact ht.mono (mul_le_mul_of_nonneg_right h₁ (by positivity))
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

def countBound (F : StableField) (a : ℝ) := exp a * (2 * exp a + 1)^F.degree

theorem count_limited (h : ∀ u ∈ U, Limited F u a) : (U.card:ℝ) ≤ countBound F a := by
  let I := Icc 1 ⌊exp a⌋₊
  let B := Lattice.box F.K (exp a)
  have hs : U ⊆ (I ×ˢ B).image fun z => inc F z.2 / z.1 := by
    intro u hu
    obtain ⟨m,hm,hh,ht⟩ := h _ hu
    obtain ⟨x,hx,he⟩ := (whole_box ..).mp ht
    have hz : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    exact mem_image.mpr ⟨(m,x),mem_product.mpr ⟨mem_Icc.mpr ⟨hm,Nat.le_floor hh⟩,hx⟩,
      by simp only [he,mul_div_cancel_left₀ _ hz]⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans ?_
  rw [card_product,Nat.cast_mul]
  have hh : (I.card:ℝ) ≤ exp a := by
    simpa [I] using Nat.floor_le (exp_pos a).le
  exact mul_le_mul hh (Lattice.card_box F.K (exp_pos _).le) (by positivity) (exp_pos _).le

theorem count_estimate (h : ∀ u ∈ U, Limited F u a) (ha : 0 ≤ a) :
    (U.card:ℝ) ≤ exp ((F.degree+1)*(a+101)) := by
  apply (count_limited h).trans
  unfold countBound
  cap_bound
  rw [max_eq_left (by linarith : 0 ≤ 100+a)]
  nlinarith

theorem limited_cap (h : Limited F u a) : Capped F u (exp a) := by
  have hu := h.mem
  obtain ⟨m,hm,hb,_,hc⟩ := h
  refine ⟨⟨u,hu⟩,rfl,fun σ => ?_⟩
  have he : (↑((m:F.K)*(⟨u,hu⟩:F.K)):ℂ) = m*u := by simp
  rw [← he] at hc
  obtain ⟨z,hz,hz'⟩ := hc
  have hh : z = (m:F.K)*⟨u,hu⟩ := Subtype.ext hz
  have ht := hz' σ
  rw [hh,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at ht
  exact (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ m by exact_mod_cast hm)).trans ht

theorem limited_log (h : Limited F u a) (hu : u ≠ 0) (σ : F.K →+* ℂ) :
    |log ‖σ (pick F u)‖| ≤ (F.degree+1)*a := by
  have hz : 0 < ‖σ (pick F u)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr (pick_ne h.mem hu))
  have ht := log_le_log hz (picked (limited_cap h) σ)
  rw [log_exp] at ht
  have he : pick F u⁻¹ = (pick F u)⁻¹ := by
    apply Subtype.ext
    rw [pick_spec (F.K.inv_mem h.mem),Subfield.coe_inv,pick_spec h.mem]
  have hh := picked (limited_cap (limited_inverse h hu)) σ
  rw [he,map_inv₀,norm_inv] at hh
  have hl := log_le_log (inv_pos.mpr hz) hh
  rw [log_inv,log_exp] at hl
  exact abs_le.mpr ⟨by linarith,ht.trans (le_mul_of_one_le_left (limited_lower h) (by simp))⟩
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

open IsDedekindDomain FinitePlace

def rates (F : StableField) (x : ℂ) (p : Place F.K) := val p (pick F x)

def logs (F : StableField) (x : ℂ) (σ : F.K →+* ℂ) := log ‖σ (pick F x)‖

def flags (F : StableField) (x : ℂ) (σ : F.K →+* ℂ) := ⌊logs F x σ⌋

theorem log_ratio (hu : u ∈ F.K) (hv : v ∈ F.K) (hu' : u ≠ 0) (hv' : v ≠ 0)
    (he : flags F u = flags F v) (σ : F.K →+* ℂ) :
    ‖σ (pick F u / pick F v)‖ ≤ exp 1 := by
  have ht := congrFun he σ
  have h : logs F u σ ≤ 1 + logs F v σ := by
    unfold flags at ht
    linarith [Int.floor_le (logs F v σ),Int.lt_floor_add_one (logs F u σ),congrArg (Int.cast (R:=ℝ)) ht]
  have hp : 0 < ‖σ (pick F u)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr (pick_ne hu hu'))
  have hq : 0 < ‖σ (pick F v)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr (pick_ne hv hv'))
  rw [map_div₀,norm_div,div_le_iff₀ hq,← log_le_log_iff hp (by positivity),log_mul (by positivity) hq.ne',log_exp]
  exact h

theorem order_flag_size (hh : ∀ u ∈ U, u ∈ F.K ∧ u ≠ 0)
    (hr : ∀ u ∈ U, ∀ v ∈ U, rates F u = rates F v)
    (hf : ∀ u ∈ U, ∀ v ∈ U, flags F u = flags F v) :
    (U.card:ℝ) ≤ (2*exp 1+1)^F.degree := by
  obtain rfl|⟨v,hv⟩ := U.eq_empty_or_nonempty
  · simp only [card_empty,Nat.cast_zero]
    positivity
  obtain ⟨hm,hz⟩ := hh _ hv
  have hs : U ⊆ (Lattice.box F.K (exp 1)).image (fun x => inc F x * v) := by
    intro u hu
    obtain ⟨hn,hq⟩ := hh _ hu
    have ht (p : Place F.K) : val p (pick F u / pick F v) ≤ 1 := by
      have he : val p (pick F u) = val p (pick F v) := congrFun (hr _ hu _ hv) p
      rw [map_div₀,he,div_self (show val p (pick F v) ≠ 0 by
        exact (map_ne_zero _).mpr (pick_ne hm hz))]
    obtain ⟨x,hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R:=𝓞 F.K) _ _ ht
    refine mem_image.mpr ⟨x,Lattice.mem_box.mpr fun σ => ?_,?_⟩
    · change ‖σ (algebraMap _ F.K x)‖ ≤ _
      rw [hx]
      exact log_ratio hn hm hq hz (hf _ hu _ hv) σ
    change (↑(algebraMap _ F.K x):ℂ)*v = u
    rw [hx,Subfield.coe_div,pick_spec hn,pick_spec hm,div_mul_cancel₀ _ hz]
  exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans (Lattice.card_box _ (exp_pos _).le)
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

def flagLimit (F : StableField) (a : ℝ) := ⌈(F.degree+1)*a+1⌉₊

theorem flag_card (ha : 0 ≤ a) (h : ∀ u ∈ U, u ≠ 0 ∧ Limited F u a) :
    ((U.image (flags F)).card:ℝ) ≤ (2*((F.degree+1)*a+2)+1)^F.degree := by
  let m := flagLimit F a
  have hs : U.image (flags F) ⊆ sides (fun _ => m) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    apply Fintype.mem_piFinset.mpr
    intro σ
    apply mem_Icc.mpr
    have hb : (F.degree+1)*a+1 ≤ (m:ℝ) := Nat.le_ceil _
    have hx : |logs F u σ| ≤ (F.degree+1)*a := limited_log (h _ hu).2 (h _ hu).1 σ
    unfold flags
    have he := abs_le.mp hx
    have hh := Int.lt_floor_add_one (logs F u σ)
    have hl := Int.floor_le (logs F u σ)
    exact_mod_cast (show -(m:ℝ) ≤ (⌊logs F u σ⌋:ℝ) ∧ (⌊logs F u σ⌋:ℝ) ≤ m from ⟨by linarith,by linarith⟩)
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  rw [card_sides,prod_const,card_univ,NumberField.Embeddings.card]
  push_cast
  have ht : (m:ℝ) ≤ (F.degree+1)*a+2 := by
    unfold m flagLimit
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (F.degree+1)*a+1 by positivity)]
  unfold StableField.degree at *
  gcongr

def orderLimit (F : StableField) (a : ℝ) :=
  (2*((F.degree+1)*a+2)+1)^F.degree * (2*exp 1+1)^F.degree

theorem order_size (ha : 0 ≤ a) (h : ∀ u ∈ U, u ≠ 0 ∧ Limited F u a)
    (hr : ∀ u ∈ U, ∀ v ∈ U, rates F u = rates F v) :
    (U.card:ℝ) ≤ orderLimit F a := by
  refine Spatial.count_by (fun x hx => mem_image_of_mem (flags F) hx) (flag_card ha h)
    (by positivity) ?_
  intro B hb ht
  exact order_flag_size (fun u hu => ⟨(h _ (hb hu)).2.mem,(h _ (hb hu)).1⟩)
    (fun u hu v hv => hr _ (hb hu) _ (hb hv)) ht

theorem order_count (ha : 0 ≤ a) (h : ∀ u ∈ U, u ≠ 0 ∧ Limited F u a) :
    (U.card:ℝ) ≤ (U.image (rates F)).card * orderLimit F a := by
  refine Spatial.count_by (fun x hx => mem_image_of_mem (rates F) hx) le_rfl
    (by unfold orderLimit; positivity) ?_
  exact fun _ hb => order_size ha (fun _ hu => h _ (hb hu))
end Erdos89.Rotation

end
