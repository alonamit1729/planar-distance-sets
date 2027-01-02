module

public import Erdos89.AxisAction

@[expose] public section

/-!
# Scaling an entire layer to absorb a coefficient bound
-/

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

variable {x y z' : ι → ℂ} {τ δ H : ℝ}


omit [Fintype ι] in
theorem rows_scaled (w : κ → ι → ℂ) (c : κ → ℂ) (d : ℂ) :
    combineRows (fun j => d • w j) c = d • combineRows w c := by
  simp only [combineRows,smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm .. 

theorem layer_scaled {D H : ℝ} {b : Motion → κ → κ → ℂ}
    (hs : Fintype.card κ = I.card)
    (hw : ∀ j, w j ∈ rows (J ∪ I))
    (hr : ∀ j, RealRow a (w j))
    (hh : ∀ j, osc a S (w j) ≤ D) (hp : 0 < H) (hd : H*D ≤ L)
    (he : ∀ f ∈ rows (J ∪ I), ∃ c, f - combineRows w c ∈ rows J ∧ ‖c‖ ≤ H * osc a S f)
    (ha : ∀ g, G g → ∀ j, moved a g (w j) - combineRows w (b g j) ∈ rows J)
    (hb : ∀ g, G g → ∀ j, ‖b g j‖ ≤ L) :
    ∃ w', Layer a S G J I L w' b := by
  refine ⟨fun j => (H:ℂ) • w j,hs,fun j => (rows _).smul_mem _ (hw j),
    fun j => RealRow.scale (hr j),?_,?_,?_,hb⟩
  · intro j
    rw [osc_smul,Complex.norm_real,norm_of_nonneg hp.le]
    exact (mul_le_mul_of_nonneg_left (hh j) hp.le).trans hd
  · intro f hf
    obtain ⟨c,hc,hc'⟩ := he _ hf
    refine ⟨(H:ℂ)⁻¹ • c,?_,?_⟩
    · rw [rows_scaled,combine_smul,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne')]
      exact hc
    rw [norm_smul,norm_inv,Complex.norm_real,norm_of_nonneg hp.le]
    exact (inv_mul_le_iff₀ hp).mpr hc'
  intro g hg j
  rw [move_smul,rows_scaled,← smul_sub]
  exact (rows _).smul_mem _ (ha _ hg j)

theorem Layer.weaken {b : Motion → κ → κ → ℂ}
    (h : Layer a S G J I L w b) (hd : L ≤ D) : Layer a S G J I D w b :=
  { h with size := fun j => (h.size j).trans hd
           coeff := fun g hg j => (h.coeff g hg j).trans hd }

def two {X : Type*} (x y : X) (i : Bool) := if i then x else y

@[simp] theorem two_left {X : Type*} (x y : X) : two x y true = x := rfl

@[simp] theorem two_right {X : Type*} (x y : X) : two x y false = y := rfl

theorem two_norm {X : Type*} [NormedAddCommGroup X] {x y : X}
    (hx : ‖x‖ ≤ H) (hy : ‖y‖ ≤ H) : ‖two x y‖ ≤ H := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hx)).mpr
  rintro (_|_)
  · exact hy
  exact hx

omit [Fintype ι] in
theorem combine_two (x y : ι → ℂ) (c d : ℂ) :
    combineRows (two x y) (two c d) = c • x + d • y := by
  rw [combineRows,Fintype.sum_bool]
  rfl

theorem matrix_two (b : Bool → Bool → ℂ) (x : Bool → ℝ) (j : Bool) :
    matrix b x j = (b j true).re * x true + (b j false).re * x false := by
  simp [matrix_apply,readings_apply]

theorem two_layer {b : Motion → Bool → Bool → ℂ} (hne : l ≠ k)
    (hx : x ∈ rows (J ∪ {l,k})) (hy : y ∈ rows (J ∪ {l,k}))
    (hx' : RealRow a x) (hy' : RealRow a y)
    (h₁ : osc a S x ≤ D) (h₂ : osc a S y ≤ D)
    (hp : 0 < H) (hd : H*D ≤ L)
    (he : ∀ f ∈ rows (J ∪ {l,k}), ∃ c d : ℂ,
      f - (c • x + d • y) ∈ rows J ∧ ‖c‖ ≤ H * osc a S f ∧ ‖d‖ ≤ H * osc a S f)
    (ha : ∀ g, G g → ∀ j, moved a g (two x y j) -
      (b g j true • x + b g j false • y) ∈ rows J)
    (hb : ∀ g, G g → ∀ j, ‖b g j‖ ≤ L) :
    ∃ w', Layer a S G J {l,k} L w' b := by
  apply layer_scaled (w:=two x y) (by rw [card_pair hne,Fintype.card_bool])
    (fun j => by cases j; exact hy; exact hx)
    (fun j => by cases j; exact hy'; exact hx')
    (fun j => by cases j; exact h₂; exact h₁) hp hd _ _ hb
  · intro f hf
    obtain ⟨c,d,hh,hc,hd⟩ := he _ hf
    exact ⟨_,by rw [combine_two];exact hh,two_norm hc hd⟩
  intro g hg j
  rw [combineRows,Fintype.sum_bool]
  exact ha g hg j

end Layers
end Erdos89.Scale

end

/-!
# Testing a small real matrix against a complex scalar

The test is a complex coordinate in a complex plane, or one real
coordinate at a time for an approximately real scalar.
-/

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

variable {x y z' : ι → ℂ} {τ δ H : ℝ}


structure Tests (e : β → (β → ℝ) → ℂ) : Prop where
  sub : ∀ j x y, e j (x-y) = e j x - e j y
  upper : ∀ j x, ‖e j x‖ ≤ 2 * ‖x‖
  lower : ∀ x r, 0 ≤ r → (∀ j, ‖e j x‖ ≤ r) → ‖x‖ ≤ r

def testReal (i : β) (x : β → ℝ) : ℂ := x i

theorem tests_real : Tests (testReal (β:=β)) where
  sub _ _ _ := by simp [testReal]
  upper j x := by
    rw [testReal,Complex.norm_real];linarith [norm_le_pi_norm x j,norm_nonneg x]
  lower x r hr he := by
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro j
    simpa only [testReal,Complex.norm_real] using he j

def testComplex (_ : Bool) (x : Bool → ℝ) : ℂ := x true + x false * Complex.I

theorem tests_complex : Tests testComplex where
  sub _ _ _ := by simp [testComplex];ring
  upper _ x := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real]
    linarith [norm_le_pi_norm x true,norm_le_pi_norm x false]
  lower x r hr he := by
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    rintro (_|_)
    · simpa [testComplex] using (Complex.abs_im_le_norm _).trans (he true)
    simpa [testComplex] using (Complex.abs_re_le_norm _).trans (he true)

def Models (e : β → (β → ℝ) → ℂ) (q : ℝ) (c : ℂ) (A : β → β → ℂ) : Prop :=
  ∀ j x, ‖e j (matrix A x) - c * e j x‖ ≤ exp (-level q 110)*‖x‖

variable {e : β → (β → ℝ) → ℂ} {A A' : β → β → ℂ}

theorem Models.upper (h : Models e q α A) (ht : Tests e)
    (hN : Large N q C) (hc : Band q α) (x : β → ℝ) :
    ‖matrix A x‖ ≤ 3 * exp (level q 1) * ‖x‖ := by
  apply ht.lower _ _ (by positivity)
  intro j
  have hv := norm_le_norm_add_norm_sub (α * e j x) (e j (matrix A x))
  rw [norm_sub_rev,norm_mul] at hv
  have hu := mul_le_mul (hc.relax hN).1 (ht.upper j x) (norm_nonneg _) (exp_pos _).le
  have he : exp (-level q 110) ≤ exp (level q 1) :=
    exp_le_exp.mpr ((neg_nonpos.mpr (level_pos ..).le).trans (level_pos ..).le)
  linarith [h j x,mul_le_mul_of_nonneg_right he (norm_nonneg x)]

theorem Models.lower (h : Models e q α A) (ht : Tests e)
    (hN : Large N q C) (hc : Band q α) (x : β → ℝ) :
    ‖x‖ ≤ 3 * exp (level q 1) * ‖matrix A x‖ := by
  have hv : ‖x‖ ≤ exp (level q 1) * (2 * ‖matrix A x‖ + exp (-level q 110) * ‖x‖) := by
    apply ht.lower _ _ (by positivity)
    intro j
    have hm := le_mul_of_one_le_left (norm_nonneg (e j x)) (hc.relax hN).2
    rw [mul_comm ‖α‖,mul_assoc,← norm_mul] at hm
    apply hm.trans
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add (ht.upper _ _) (h _ _))
  have he : 3 * exp (level q 1) * exp (-level q 110) ≤ 1 := by
    apply le_trans _ exp_zero.le
    cap_bound
    linarith [hN.step (show (1:ℝ)+1 ≤ 110 by norm_num),hN.tall (le_refl 1)]
  linarith [mul_le_mul_of_nonneg_right he (norm_nonneg x)]

theorem Models.close (h : Models e q α A) (h' : Models e q μ A') (ht : Tests e)
    (hN : Large N q C) (hc : ‖α-μ‖ ≤ exp (-level q 90)) (x : β → ℝ) :
    ‖matrix A x - matrix A' x‖ ≤ exp (-level q 89) / 2 * ‖x‖ := by
  apply ht.lower _ _ (by positivity)
  intro j
  have he : e j (matrix A x - matrix A' x) =
      (e j (matrix A x) - α * e j x) - (e j (matrix A' x) - μ * e j x) +
      (α-μ)*e j x := by rw [ht.sub];ring
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_mul]
  apply (add_le_add (norm_sub_le_of_le (h _ _) (h' _ _))
    (mul_le_mul hc (ht.upper _ _) (norm_nonneg _) (exp_pos _).le)).trans
  have hh : 8 * exp (-level q 90) ≤ exp (-level q 89) := by
    cap_bound
    linarith [hN.step (show (89:ℝ)+1 ≤ 90 by norm_num),hN.tall (show (1:ℝ) ≤ 89 by norm_num)]
  have ho := exp_le_exp.mpr (neg_le_neg (hN.level_mono (show (90:ℝ) ≤ 110 by norm_num)))
  linarith [mul_le_mul_of_nonneg_right hh (norm_nonneg x),
    mul_le_mul_of_nonneg_right ho (norm_nonneg x)]

omit [Fintype ι] in
theorem local_of_tests {D : Motion → β → β → ℂ} (ht : Tests e)
    (hN : Large P.card q C) (hf : Family P q a S G) (hl : l ∈ I)
    (hh : ∀ g, G g → Models e q ((a l).slope g) (D g)) :
    LocalBounds a G q I D where
  upper g hg := (hh g hg).upper ht hN (hf.band _ hg _)
  lower g hg := (hh g hg).lower ht hN (hf.band _ hg _)
  close g hg g' hg' hc := (hh g hg).close (hh g' hg') ht hN (hc _ hl)

end Layers
end Erdos89.Scale

end

/-!
# The real scalar and complex multiplication matrices
-/

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

variable {x y z' : ι → ℂ} {τ δ H : ℝ}


def line (c : ℂ) (_ _ : Unit) := c

def plane (c : ℂ) : Bool → Bool → ℂ :=
  two (two c.re (-c.im:ℂ)) (two c.im c.re)

theorem line_models (q : ℝ) (hc : α.im = 0) : Models testReal q α (line α) := by
  intro j x
  have he := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hc)
  simp [testReal,matrix_apply,line,readings_apply,he,show j = default from Subsingleton.elim ..]
  positivity

theorem plane_models (q : ℝ) (c : ℂ) : Models testComplex q c (plane c) := by
  intro j x
  have he : testComplex j (matrix (plane c) x) = c * testComplex j x := by
    simp only [testComplex,matrix_two,plane,two_left,two_right,Complex.neg_re,Complex.ofReal_re]
    push_cast
    conv => rhs; lhs; rw [← Complex.re_add_im c]
    linear_combination -c.im * x false * Complex.I_mul_I
  rw [he,sub_self,norm_zero]
  positivity

theorem plane_coeff (c : ℂ) (j : Bool) : ‖plane c j‖ ≤ ‖c‖ := by
  cases j
  · apply two_norm <;> simp [Complex.abs_re_le_norm,Complex.abs_im_le_norm]
  apply two_norm <;> simp [Complex.abs_re_le_norm,Complex.abs_im_le_norm]

omit [Fintype ι] in
theorem PlaneAction.rows (h : PlaneAction a J g x y α) (i : Bool) :
    moved a g (two x y i) - (plane α i true • x + plane α i false • y) ∈ rows J := by
  intro j hj
  obtain ⟨hu,hv⟩ := h j hj
  cases i <;> simp [moved,plane,hu,hv,sub_eq_add_neg]

theorem line_layer (hN : Large P.card q C) (hs : State a univ q S G v)
    (h : UnitRow a S J l f) (hf : RealRow a f)
    (hr : ∀ g, G g → ((a l).slope g).im = 0) (hp : 1 ≤ p) :
    (∃ w, Layer a S G J {l} (exp (level q p)) w (fun g => line ((a l).slope g))) ∧
    LocalBounds a G q {l} (fun g => line ((a l).slope g)) := by
  refine ⟨⟨fun _ => f,by simp,fun _ => rows_mono (by grind) h.mem,fun _ => hf,
    fun _ => h.width.trans_le (one_le_exp (level_pos ..).le),?_,?_,?_⟩,
    local_of_tests tests_real hN hs.family (mem_singleton_self l)
    (fun g hg => line_models q (hr _ hg))⟩
  · intro b hb
    obtain ⟨c,hc,hw⟩ := h.expand (rows_mono (by grind) hb)
    refine ⟨fun _ => c,?_,?_⟩
    · simpa [combineRows]
    apply (pi_norm_le_iff_of_nonneg (osc_nonneg ..)).mpr
    exact fun _ => hw
  · intro g _ j
    simpa [combineRows,line,residual] using (rows_residual (a:=a) (g:=g) h.mem)
  intro g hg j
  apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
  exact fun _ => ((hs.family.band _ hg l).relax hN).1.trans
    (exp_le_exp.mpr (hN.level_mono hp))

theorem exact_plane (hN : Large P.card q C) (hs : State a univ q S G v)
    (h : Twins a S J l k f b) (hp : EigenPair a G l k)
    (ht : 1 ≤ p)
    (he : ∀ r ∈ rows (J ∪ {l,k}), ∃ c d : ℂ,
      r - (c • avg f b + d • imag f b) ∈ rows J ∧
      ‖c‖ ≤ exp (level q p)*osc a S r ∧ ‖d‖ ≤ exp (level q p)*osc a S r) :
    (∃ w, Layer a S G J {l,k} (exp (level q p)) w (fun g => plane ((a l).slope g))) ∧
    LocalBounds a G q {l,k} (fun g => plane ((a l).slope g)) := by
  refine ⟨two_layer h.ne h.avg_mem h.imag_mem h.avg_real h.imag_real h.avg_size
    h.imag_size (exp_pos _) (mul_one _).le he (fun _ hg => (h.act hp hg).rows) ?_,
    local_of_tests tests_complex hN hs.family (mem_insert_self l {k})
      (fun _ _ => plane_models q _)⟩
  intro g hg j
  apply (plane_coeff ..).trans
  exact ((hs.family.band _ hg l).relax hN).1.trans (exp_le_exp.mpr (hN.level_mono ht))

end Layers
end Erdos89.Scale

end

/-!
# Conditioning a complex plane by a witness away from the real line
-/

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

variable {x y z' : ι → ℂ} {τ δ H : ℝ}


theorem Twins.flip (h : Twins a S J l k f b) : Twins a S J k l b f :=
  ⟨h.right,h.left,h.refl.flip,h.ne.symm⟩

theorem Twins.extract (h : Twins a S J l k f b) (hr : r - (α • f + μ • b) ∈ rows J)
    (g : Motion) : ‖α‖ * ‖(a l).slope g - (a k).slope g‖ ≤ osc a S (residual a g k r) := by
  rw [← norm_mul]
  apply h.left.bound
  intro j hj
  have hr' := sub_eq_zero.mp (hr j hj)
  simp only [residual,moved,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,hr']
  by_cases h₁ : j = l
  · subst j;rw [h.right_zero];ring
  rw [h.left.mem _ (by simp [hj,h₁])]
  by_cases h₂ : j = k
  · subst j;ring
  rw [h.right.mem _ (by simp [hj,h₂])]
  ring

theorem Twins.weight (h : Twins a S J l k f b) (hr : r - (α • f + μ • b) ∈ rows J)
    (hs : State a univ q S G v) (hN : Large P.card q C)
    (hg : G g) (he : exp (-level q p) ≤ ‖(a l).slope g - (a k).slope g‖) :
    ‖α‖ ≤ exp (level q p + level q 16) * osc a S r := by
  rw [exp_add,mul_assoc,show exp (level q p) = (exp (-level q p))⁻¹ by rw [exp_neg,inv_inv],
    le_inv_mul_iff₀ (exp_pos _)]
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans
  exact (h.extract hr g).trans (hs.action hN _ hg _ (rows_iff.mpr (by simp)) k)

theorem plane_layer (hN : Large P.card q C) (hs : State a univ q S G v)
    (h : Twins a S J l k f b) (hp : EigenPair a G l k) (hg : G g)
    (hgap : exp (-level q p) ≤ |((a l).slope g).im|) (ht : 16 ≤ p) (hp' : p+1 ≤ L) :
    (∃ w, Layer a S G J {l,k} (exp (level q L)) w (fun g => plane ((a l).slope g))) ∧
    LocalBounds a G q {l,k} (fun g => plane ((a l).slope g)) := by
  apply exact_plane hN hs h hp (by linarith)
  intro r hr
  obtain ⟨c,d,he⟩ := h.expand hr
  have hgap' : exp (-level q p) ≤ ‖(a l).slope g - (a k).slope g‖ := by
    rw [hp g hg,Complex.sub_conj,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [exp_pos (-level q p)]
  have hc := h.weight he hs hN hg hgap'
  rw [add_comm (c • f)] at he
  rw [norm_sub_rev] at hgap'
  have hd := h.flip.weight he hs hN hg hgap'
  have hu : 2 * exp (level q p + level q 16) ≤ exp (level q L) := by
    cap_bound
    linarith [hN.step hp',hN.tall (show 1 ≤ p by linarith),hN.level_mono ht]
  have hb := mul_le_mul_of_nonneg_right hu (osc_nonneg a S r)
  rw [add_comm (d • b),change_pair] at he
  refine ⟨_,_,he,?_,?_⟩
  · linarith [norm_add_le c d]
  rw [norm_mul,Complex.norm_I,mul_one]
  linarith [norm_sub_le c d]

end Layers
end Erdos89.Scale

end

/-!
# Quantitative form of a nearly real plane

Only the entry from the first to the second coordinate is allowed a
larger error. The diagonal entries are compared to the complex scalar
before taking real parts.
-/

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

variable {x y z' : ι → ℂ} {τ δ H : ℝ}


structure Near (q : ℝ) (c : ℂ) (A : Bool → Bool → ℂ) : Prop where
  real : ∀ i j, (A i j).im = 0
  diag : ∀ i, ‖A i i - c‖ ≤ exp (-level q 800)
  top : ‖A true false‖ ≤ exp (-level q 800)
  bot : ‖A false true‖ ≤ exp (-level q 115)

variable {A : Bool → Bool → ℂ}

theorem Near.est (h : Near q α A) (hN : Large N q C) (i j : Bool) :
    ‖A i j - (if j = i then α else 0)‖ ≤ exp (-level q 115) := by
  have he := exp_le_exp.mpr (neg_le_neg (hN.level_mono (show (115:ℝ) ≤ 800 by norm_num)))
  cases i <;> cases j <;> simp only [if_true,Bool.false_eq_true,Bool.true_eq_false,
    if_false,sub_zero]
  · exact (h.diag _).trans he
  · exact h.bot
  · exact h.top.trans he
  exact (h.diag _).trans he

theorem Near.models (h : Near q α A) (hN : Large N q C) : Models testReal q α A := by
  intro i x
  have hr (j) := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (h.real i j))
  have he : testReal i (matrix A x) - α * testReal i x =
      (A i true - (if true = i then α else 0)) * x true +
      (A i false - (if false = i then α else 0)) * x false := by
    rw [testReal,matrix_two,testReal]
    push_cast
    rw [hr,hr]
    cases i <;> simp <;> ring
  have hu (j) : ‖(A i j - (if j = i then α else 0)) * (x j:ℂ)‖ ≤
      exp (-level q 115) * ‖x‖ := by
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul (h.est hN _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (exp_pos _).le
  rw [he]
  apply (norm_add_le ..).trans
  apply (add_le_add (hu true) (hu false)).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  cap_bound
  rw [max_self]
  linarith [hN.step (show (110:ℝ)+1 ≤ 115 by norm_num),hN.tall (show (1:ℝ) ≤ 110 by norm_num)]

theorem Near.coeff (h : Near q α A) (hc : Band q α) (hN : Large N q C)
    (hp : 2 ≤ p) (i : Bool) : ‖A i‖ ≤ exp (level q p) := by
  apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
  intro j
  let c := if j = i then α else 0
  have he := norm_le_norm_add_norm_sub c (A i j)
  rw [norm_sub_rev] at he
  have hh : ‖c‖ ≤ exp (level q 1) := by
    unfold c
    split
    · exact (hc.relax hN).1
    rw [norm_zero];positivity
  apply he.trans
  apply (add_le_add hh (h.est hN i j)).trans
  cap_bound
  rw [max_eq_left (by linarith [level_pos q 1,level_pos q 115])]
  linarith [hN.step (show 1+1 ≤ p by linarith),hN.tall (le_refl 1)]

def skew (q τ δ : ℝ) (c : ℂ) : Bool → Bool → ℂ :=
  two (two ((c.re-τ*c.im:ℝ):ℂ) ((exp (level q 120)*(-δ*c.im):ℝ):ℂ))
      (two ((low c τ δ / exp (level q 120):ℝ):ℂ) ((c.re+τ*c.im:ℝ):ℂ))

theorem skew_diag (hN : Large N q C) (ht : |τ| ≤ 4) (hc : |α.im| ≤ exp (-level q 900)) :
    ‖((α.re + τ*α.im:ℝ):ℂ) - α‖ ≤ exp (-level q 800) := by
  have he : ((α.re + τ*α.im:ℝ):ℂ) - α = ((τ:ℂ)-Complex.I)*α.im := by
    push_cast
    linear_combination Complex.re_add_im α
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hs : ‖(τ:ℂ)-Complex.I‖ ≤ 5 := by
    apply (norm_sub_le ..).trans
    rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I];linarith
  apply (mul_le_mul hs hc (abs_nonneg _) (by norm_num)).trans
  cap_bound
  linarith [hN.step (show (800:ℝ)+1 ≤ 900 by norm_num),hN.tall (show (1:ℝ) ≤ 800 by norm_num)]

theorem near_skew (hN : Large N q C) (ht : |τ| ≤ 4) (hd : |δ| ≤ 1)
    (hc : |α.im| ≤ exp (-level q 900)) (hb : |low α τ δ| ≤ 4 * exp (level q 17)) :
    Near q α (skew q τ δ α) where
  real i j := by cases i <;> cases j <;> simp only [skew,two_left,two_right,Complex.ofReal_im]
  diag i := by
    cases i
    · exact skew_diag hN ht hc
    simpa [skew,sub_eq_add_neg] using
      skew_diag hN (show |-τ| ≤ 4 by rwa [abs_neg]) hc
  top := by
    rw [skew,two_left,two_right,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_mul,abs_neg,abs_of_pos (exp_pos _)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul hd hc (abs_nonneg _) zero_le_one)
      (exp_pos _).le).trans
    cap_bound
    linarith [hN.step (show (800:ℝ)+1 ≤ 900 by norm_num),
      hN.level_mono (show (120:ℝ) ≤ 800 by norm_num),level_pos q 800]
  bot := by
    rw [skew,two_right,two_left,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (exp_pos _)]
    apply (div_le_div_of_nonneg_right hb (exp_pos _).le).trans
    cap_bound
    linarith [hN.step (show (115:ℝ)+1 ≤ 120 by norm_num),
      hN.level_mono (show (17:ℝ) ≤ 115 by norm_num),hN.tall (show (1:ℝ) ≤ 115 by norm_num)]

end Layers
end Erdos89.Scale

end

/-!
# A nearly real layer without a lower bound on the second pivot

The actual shear in the action is bounded by the intrinsic action estimate.
The scale change uses that bound, independently of the second pivot width.
-/

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

variable {x y z' : ι → ℂ} {τ δ H : ℝ}


theorem Adapted.low_bound (h : Adapted a S J x y z' τ δ)
    (hs : State a univ q S G v) (hN : Large P.card q C)
    (ha : PlaneAction a J g x y α) (hg : G g) :
    |low α τ δ| ≤ 4 * exp (level q 17) := by
  have hm : moved a g z' - ((low α τ δ:ℂ) • x +
      ((α.re+τ*α.im:ℝ):ℂ) • z') ∈ rows J := by
    intro j hj
    exact sub_eq_zero.mpr ((ha.adapt (fun _ => h.point) h.pos _ hj).2)
  have ht := (h.coeff hm).1
  rw [Complex.norm_real,Real.norm_eq_abs] at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hh := (hs.action hN).bound hN (hs.family.band g hg) hg
    (f:=z') (rows_iff.mpr (by simp))
  rwa [h.width,mul_one] at hh

theorem Adapted.skew_action (h : Adapted a S J x y z' τ δ)
    (ha : PlaneAction a J g x y α) (q : ℝ) (i : Bool) :
    moved a g (two ((exp (level q 120):ℂ) • x) z' i) -
      (skew q τ δ α i true • (exp (level q 120):ℂ) • x +
       skew q τ δ α i false • z') ∈ rows J := by
  intro j hj
  obtain ⟨h₁,h₂⟩ := ha.adapt (fun _ => h.point) h.pos j hj
  rw [Pi.sub_apply, sub_eq_zero]
  have hp := Complex.ofReal_ne_zero.mpr (exp_pos (level q 120)).ne'
  cases i
  · simp only [moved,two_right,skew,two_left,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h₂]
    rw [Complex.ofReal_div,← mul_assoc,div_mul_cancel₀ _ hp]
  simp only [moved,two_right,skew,two_left,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [mul_assoc,h₁,Complex.ofReal_mul (exp _)]
  ring

theorem Adapted.skew_expand (h : Adapted a S J x y z' τ δ)
    (hb : b - (α • x + μ • y) ∈ rows J) (q : ℝ) :
    ∃ c d : ℂ, b - (c • (exp (level q 120):ℂ) • x + d • z') ∈ rows J ∧
      ‖c‖ ≤ 4 * osc a S b ∧ ‖d‖ ≤ 4 * osc a S b := by
  obtain ⟨c,d,he,hc,hd⟩ := h.expand hb
  let F := exp (level q 120)
  refine ⟨c/F,d,?_,?_,by linarith [osc_nonneg a S b]⟩
  · rwa [smul_smul,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')]
  rw [norm_div,Complex.norm_real,norm_of_nonneg (exp_pos _).le]
  exact (div_le_self (norm_nonneg _) (one_le_exp (level_pos ..).le)).trans hc

theorem skew_layer (hN : Large P.card q C) (hs : State a univ q S G v)
    (h : Twins a S J l k f b) (hp : EigenPair a G l k) (hj : Reflects a J)
    (hc : ∀ g, G g → |((a l).slope g).im| ≤ exp (-level q 900)) (ht : 121 ≤ p) :
    ∃ w B, Layer a S G J {l,k} (exp (level q p)) w B ∧ LocalBounds a G q {l,k} B ∧
      ∀ g, G g → Near q ((a l).slope g) (B g) := by
  obtain ⟨u,v,hu,hw⟩ := h.broad
  obtain ⟨z,τ,δ,ha⟩ := adapt hs.faithful hj hu.avg_real hu.imag_real
    hu.avg_size hu.imag_size hw hu.indep
  let B := fun g => skew q τ δ ((a l).slope g)
  have he (g) (hg : G g) : Near q ((a l).slope g) (B g) :=
    near_skew hN ha.shear (by rw [abs_of_pos ha.pos];exact ha.le) (hc _ hg)
      (ha.low_bound hs hN (hu.act hp hg) hg)
  have h₁ : osc a S ((exp (level q 120):ℂ) • avg u v) ≤ exp (level q 120) := by
    rw [osc_smul,Complex.norm_real,norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_right (exp_pos _).le hu.avg_size
  have h₂ : osc a S z ≤ exp (level q 120) :=
    ha.width.trans_le (one_le_exp (level_pos ..).le)
  have hd : 4 * exp (level q 120) ≤ exp (level q p) := by
    cap_bound
    linarith [hN.step (show 120+1 ≤ p by linarith),hN.tall (show (1:ℝ) ≤ 120 by norm_num)]
  have hm : ∃ w, Layer a S G J {l,k} (exp (level q p)) w B := by
    apply two_layer hu.ne ((rows _).smul_mem _ hu.avg_mem)
      (ha.mem subset_union_left hu.avg_mem hu.imag_mem)
      (RealRow.scale hu.avg_real) ha.real h₁ h₂ (by norm_num) hd _
      (fun g hg => ha.skew_action (hu.act hp hg) q)
      (fun g hg => (he _ hg).coeff (hs.family.band _ hg l) hN (by linarith))
    intro r hr
    obtain ⟨c,d,ht⟩ := hu.span hr
    exact ha.skew_expand ht q
  obtain ⟨w,hwm⟩ := hm
  exact ⟨w,B,hwm,local_of_tests tests_real hN hs.family (mem_insert_self l {k})
    (fun g hg => (he _ hg).models hN),he⟩

end Layers
end Erdos89.Scale

end
