module

public import Erdos89.RowBasis

@[expose] public section

/-!
# Existence of an adapted frame
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}


variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

omit [Fintype ι] in
theorem residual_smul (a : ι → Coordinate P) (g : Motion) (i : ι)
    (c : ℂ) (f : ι → ℂ) :
    residual a g i (c • f) = c • residual a g i f := by
  ext1 j
  simp only [residual,moved,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Frame.extend (h : Frame a S I G B D w) (hi : i ∉ I) (hd : 1 ≤ D)
    (hb : 0 ≤ B) (ha : Action a S (insert i I) G B)
    (hf : f ∈ rows (insert i I)) (hs : osc a S f = 1)
    (ht : ∀ b ∈ rows (insert i I), ∃ c : ℂ, b - c • f ∈ rows I ∧ ‖c‖ ≤ osc a S b) :
    Frame a S (insert i I) G B D (extendRows w f i D) := by
  have hu : rows I ≤ rows (insert i I) := rows_mono (subset_insert ..)
  have hw := h.off i hi
  have hd' : 0 < D := by linarith
  have hD : ‖(D:ℂ)‖ = D := by simp [abs_of_pos hd']
  have h₀ : (D:ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  constructor
  · intro j
    apply (rows _).smul_mem
    split
    · exact hf
    exact hu (h.mem _)
  · intro j hj
    obtain ⟨hj,hh⟩ := not_or.mp (mt mem_insert.mpr hj)
    simp [extendRows,hj,h.off _ hh]
  · intro j
    rw [extendRows,osc_smul,hD,card_insert_of_notMem hi,pow_succ',mul_le_mul_iff_right₀ hd']
    split
    · exact hs.le.trans (one_le_pow₀ hd)
    exact h.size _
  · intro b hbb
    obtain ⟨c,hc,hc'⟩ := ht b hbb
    obtain ⟨l,hl,he,hl'⟩ := h.expand _ hc
    let v : ι → ℂ := Pi.single i c
    have hv : v ∈ rows (insert i I) := fun j hj =>
      Pi.single_eq_of_ne (show j ≠ i by intro e;rw [e] at hj;exact hj (mem_insert_self ..)) _
    refine ⟨(D:ℂ)⁻¹ • (l+v),(rows _).smul_mem _ ((rows _).add_mem (hu hl) hv),?_,?_⟩
    · intro x
      rw [smul_dotProduct,add_dotProduct,desc_extend he hw (hl i hi),along_sub,along_smul,
        smul_eq_mul]
      have hx : v ⬝ᵥ samples a (extendRows w f i D) x = c * (D * along a f x) := by
        rw [show v = Pi.single i c by rfl,single_dotProduct]
        simp [-Complex.coe_smul,samples,extendRows,along_smul]
      rw [hx]
      field_simp
      ring
    rw [norm_smul,norm_inv,hD,← mul_assoc,mul_inv_cancel₀ hd'.ne',one_mul,
      card_insert_of_notMem hi,pow_succ]
    have hv' : ‖v‖ = ‖c‖ := Pi.norm_single _
    have h₁ := (osc_sub a S b (c • f))
    rw [osc_smul,hs,mul_one] at h₁
    have h₂ := le_mul_of_one_le_left (norm_nonneg l) hd
    have h₃ := mul_le_mul_of_nonneg_left
      (h₁.trans (add_le_add le_rfl hc')) (by positivity : 0 ≤ (3:ℝ)^I.card)
    have h₄ := le_mul_of_one_le_left (osc_nonneg a S b)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=I.card))
    linarith only [norm_add_le l v,hv',h₂,h₃,h₄,hl',hc']
  intro g hg j
  have hh : ∃ c ∈ rows I,
      Describes a w (residual a g j (if j = i then f else w j)) c ∧
      D * ‖c‖ ≤ 3^I.card * B := by
    split
    next e =>
      subst j
      obtain ⟨c,hc,he,ht⟩ := h.expand _ (rows_residual (a:=a) (g:=g) hf)
      have h₁ := ha g hg f hf i
      rw [hs,mul_one] at h₁
      exact ⟨c,hc,he,ht.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))⟩
    exact h.near g hg j
  obtain ⟨c,hc,he,hc'⟩ := hh
  refine ⟨c,hu hc,?_,hc'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (card_le_card (subset_insert i I))) hb)⟩
  intro x
  rw [desc_extend he hw (hc i hi),extendRows,residual_smul,along_smul]

theorem has_frame (h : Faithful a S I) (hd : 1 ≤ D) (hb : 0 ≤ B)
    (ha : Action a S I G B) : ∃ w, Frame a S I G B D w := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨0,fun _ => (rows _).zero_mem,fun _ _ => rfl,?_,?_,?_⟩
    · simp [osc]
    · intro b hh
      obtain rfl := rows_empty hh
      refine ⟨0,(rows _).zero_mem,?_,?_⟩
      · intro x; simp [along]
      simp [osc]
    intro g _ i
    refine ⟨0,(rows _).zero_mem,?_,?_⟩
    · intro x
      have hh : moved a g 0 = 0 := by ext;simp [moved]
      simp [residual,hh,along]
    simp [hb]
  | @insert i I hi ih =>
    obtain ⟨w,hw⟩ := ih (h.mono (subset_insert ..))
      (fun g hg _ h' => ha g hg _ (rows_mono (subset_insert ..) h'))
    obtain ⟨f,hf,hs,ht⟩ := h.pivot hi
    exact ⟨_,hw.extend hi hd hb ha hf hs ht⟩

end Erdos89.Scale
