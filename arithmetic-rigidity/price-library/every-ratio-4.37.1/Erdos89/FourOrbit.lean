module

public import Erdos89.NearLayer

@[expose] public section

/-!
# Splitting two conjugate eigenvalue lists

The polynomial Q kills the second list. For each of the two eigenvalues
z of the first list apply 1 - Q/Q(z). The composition retains the second
list and kills the first. Repeated eigenvalues within a list are allowed.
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


variable {l' k' : ι} {K : Finset ι}

def polynomial (a : ι → Coordinate P) (g : Motion) (k k' j : ι) :=
  ((a j).slope g - (a k).slope g) * ((a j).slope g - (a k').slope g)

def kill (a : ι → Coordinate P) (g : Motion) (k k' l : ι) (f : ι → ℂ) :=
  f - (polynomial a g k k' l)⁻¹ • residual a g k' (residual a g k f)

omit [Fintype ι] in
theorem kill_at (a : ι → Coordinate P) (g : Motion) (k k' l j : ι) (f : ι → ℂ) :
    kill a g k k' l f j = f j * (1 - (polynomial a g k k' l)⁻¹ * polynomial a g k k' j) := by
  simp only [kill,residual,moved,polynomial,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

omit [Fintype ι] in
theorem kill_off (f : ι → ℂ) (h : polynomial a g k k' l ≠ 0) :
    kill a g k k' l f l = 0 := by rw [kill_at,inv_mul_cancel₀ h,sub_self,mul_zero]

omit [Fintype ι] in
theorem kill_on (a : ι → Coordinate P) (g : Motion) (l : ι) (f : ι → ℂ)
    {j : ι} (hj : j ∈ ({k,k'}:Finset ι)) :
    kill a g k k' l f j = f j := by
  rw [kill_at]
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl <;> simp [polynomial]

theorem kill_bound (hs : State a univ q S G v) (hN : Large P.card q C)
    (hg : G g) (hp : 16 ≤ p)
    (hu : exp (-level q p) ≤ ‖(a l).slope g - (a k).slope g‖)
    (hv : exp (-level q p) ≤ ‖(a l).slope g - (a k').slope g‖) :
    polynomial a g k k' l ≠ 0 ∧ ∀ f,
    osc a S (kill a g k k' l f) ≤ exp (level q (p+1))*osc a S f := by
  have ht : exp (-level q p) * exp (-level q p) ≤ ‖polynomial a g k k' l‖ := by
    rw [polynomial,norm_mul]
    exact mul_le_mul hu hv (exp_pos _).le (norm_nonneg _)
  have hn := (mul_pos (exp_pos _) (exp_pos _)).trans_le ht
  refine ⟨norm_pos_iff.mp hn,fun f => ?_⟩
  have he : ‖(polynomial a g k k' l)⁻¹‖ ≤ exp (level q p)*exp (level q p) := by
    rw [norm_inv]
    rw [exp_neg] at ht
    simpa using (inv_le_inv₀ hn (by positivity)).mpr ht
  have ha := hs.action hN
  have hb := ha g hg f (rows_iff.mpr (by simp)) k
  have hc := ha g hg (residual a g k f) (rows_iff.mpr (by simp)) k'
  apply (osc_sub ..).trans
  rw [osc_smul]
  apply (add_le_add le_rfl (mul_le_mul he (hc.trans
    (mul_le_mul_of_nonneg_left hb (exp_pos _).le)) (osc_nonneg ..) (by positivity))).trans
  unfold actionBound
  rw [← mul_assoc,← mul_assoc,← one_add_mul]
  apply mul_le_mul_of_nonneg_right _ (osc_nonneg ..)
  cap_bound
  rw [max_def]
  split <;> linarith [hN.step (le_refl (p+1)),hN.tall (show 1 ≤ p by linarith),
    hN.level_mono hp]

def Split (a : ι → Coordinate P) (S : Finset ℂ) (J I K : Finset ι) (H : ℝ) : Prop :=
  ∀ f ∈ rows (J ∪ (I ∪ K)), ∃ r ∈ rows (J ∪ I), ∃ s ∈ rows (J ∪ K),
    f = r+s ∧ osc a S r ≤ H * osc a S f ∧ osc a S s ≤ H * osc a S f

theorem spectral_split (hs : State a univ q S G v) (hN : Large P.card q C)
    (hg : G g) (hp : 16 ≤ p) (hp' : p+2 ≤ H)
    (hi : I = {l,l'}) (hk : K = {k,k'})
    (hd : ∀ i ∈ I, ∀ j ∈ K, exp (-level q p) ≤ ‖(a i).slope g - (a j).slope g‖) :
    Split a S J I K (exp (level q H)) := by
  subst I K
  have ht (i) (hi : i ∈ ({l,l'}:Finset ι)) := kill_bound hs hN hg hp
    (hd _ hi k (by simp)) (hd _ hi k' (by simp))
  obtain ⟨hn,hb⟩ := ht l (by simp)
  obtain ⟨hn',hb'⟩ := ht l' (by simp)
  intro f hf
  let s := kill a g k k' l' (kill a g k k' l f)
  have hs' : osc a S s ≤ exp (level q (p+1))*exp (level q (p+1))*osc a S f :=
    (hb' _).trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (hb f) (exp_pos _).le)
  have hu : 1+exp (level q (p+1))*exp (level q (p+1)) ≤ exp (level q H) := by
    cap_bound
    rw [max_def]
    split <;> linarith [hN.step (show p+1+1 ≤ H by linarith),
      hN.tall (show 1 ≤ p+1 by linarith)]
  have hs'' : osc a S f + osc a S s ≤ exp (level q H)*osc a S f :=
    (add_le_add le_rfl hs').trans (by rw [← one_add_mul]
                                      exact mul_le_mul_of_nonneg_right hu (osc_nonneg ..))
  refine ⟨f-s,?_,s,?_,(sub_add_cancel ..).symm,(osc_sub ..).trans hs'',
    (le_add_of_nonneg_left (osc_nonneg ..)).trans hs''⟩
  · intro j hj
    rw [Pi.sub_apply,sub_eq_zero]
    unfold s
    by_cases h : j ∈ ({k,k'}:Finset ι)
    · rw [kill_on _ _ _ _ h,kill_on _ _ _ _ h]
    rw [kill_at,kill_at,hf j (by grind),zero_mul,zero_mul]
  intro j hj
  unfold s
  by_cases h : j ∈ ({l,l'}:Finset ι)
  · simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · rw [kill_at,kill_off _ hn,zero_mul]
    exact kill_off _ hn'
  rw [kill_at,kill_at,hf j (by grind),zero_mul,zero_mul]

end Layers
end Erdos89.Scale

end

/-!
# Direct sums of the two reciprocal pieces of a layer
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


variable {K : Finset ι} {u₁ u₂ : β → ι → ℂ} {b₁ b₂ : Motion → β → β → ℂ}

def blocks (b c : β → β → ℂ) : β ⊕ β → β ⊕ β → ℂ :=
  Sum.elim (fun j => Sum.elim (b j) 0) (fun j => Sum.elim 0 (c j))

theorem norm_join {X : Type*} [NormedAddCommGroup X] {x y : β → X}
    (hx : ‖x‖ ≤ H) (hy : ‖y‖ ≤ H) : ‖Sum.elim x y‖ ≤ H := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hx)).mpr
  rintro (j|j)
  · exact (norm_le_pi_norm x j).trans hx
  exact (norm_le_pi_norm y j).trans hy

omit [Fintype ι] in
theorem combine_join (u v : β → ι → ℂ) (x y : β → ℂ) :
    combineRows (Sum.elim u v) (Sum.elim x y) = combineRows u x + combineRows v y := by
  rw [combineRows,Fintype.sum_sum_type]
  rfl

theorem join_layer (h₁ : Layer a S G J I L u₁ b₁) (h₂ : Layer a S G J K L u₂ b₂)
    (hd : Disjoint I K) (he : Split a S J I K H)
    (hp : 0 < H) (hD : H * L ≤ D) (hl : L ≤ D) :
    ∃ w, Layer a S G J (I ∪ K) D w (fun g => blocks (b₁ g) (b₂ g)) := by
  refine layer_scaled (w:=Sum.elim u₁ u₂)
    (by rw [Fintype.card_sum,card_union_of_disjoint hd,← h₁.card,← h₂.card])
    ?_ ?_ ?_ hp hD ?_ ?_ ?_
  · rintro (i|i)
    · exact rows_mono (by grind) (h₁.sub i)
    exact rows_mono (by grind) (h₂.sub i)
  · rintro (i|i)
    · exact h₁.real i
    exact h₂.real i
  · rintro (i|i)
    · exact h₁.size i
    exact h₂.size i
  · intro f hf
    obtain ⟨r,hr,s,hs,he',hr',hs'⟩ := he _ hf
    obtain ⟨c,hc,hc'⟩ := h₁.expand r hr
    obtain ⟨d,hd,hd'⟩ := h₂.expand s hs
    refine ⟨_,?_,norm_join (hc'.trans hr') (hd'.trans hs')⟩
    rw [combine_join,he',← sub_add_sub_comm]
    exact (rows _).add_mem hc hd
  · intro g hg j
    cases j with
    | inl j =>
      simp only [blocks,Sum.elim_inl,combine_join]
      have hz : combineRows u₂ 0 = 0 := by simp [combineRows]
      rw [hz,add_zero]
      exact h₁.action g hg j
    | inr j =>
      simp only [blocks,Sum.elim_inr,combine_join]
      have hz : combineRows u₁ 0 = 0 := by simp [combineRows]
      rw [hz,zero_add]
      exact h₂.action g hg j
  intro g hg j
  cases j with
  | inl j =>
    have ht := (h₁.coeff _ hg j).trans hl
    exact norm_join ht (norm_zero.trans_le ((norm_nonneg _).trans ht))
  | inr j =>
    have ht := (h₂.coeff _ hg j).trans hl
    exact norm_join (norm_zero.trans_le ((norm_nonneg _).trans ht)) ht

def lhsPart (x : β ⊕ β → ℝ) (j : β) := x (.inl j)
def rhsPart (x : β ⊕ β → ℝ) (j : β) := x (.inr j)

theorem both {x : β ⊕ β → ℝ} (h₁ : ‖lhsPart x‖ ≤ H) (h₂ : ‖rhsPart x‖ ≤ H) : ‖x‖ ≤ H := by
  have he : x = Sum.elim (lhsPart x) (rhsPart x) := by ext1 j;cases j <;> rfl
  rw [he]
  exact norm_join h₁ h₂

theorem lhs_le (x : β ⊕ β → ℝ) : ‖lhsPart x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j => norm_le_pi_norm x (.inl j)

theorem rhs_le (x : β ⊕ β → ℝ) : ‖rhsPart x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j => norm_le_pi_norm x (.inr j)

theorem matrix_lhs (b c : β → β → ℂ) (x : β ⊕ β → ℝ) :
    lhsPart (matrix (blocks b c) x) = matrix b (lhsPart x) := by
  ext1 j
  simp [lhsPart,matrix_apply,readings_apply,Fintype.sum_sum_type,blocks]

theorem matrix_rhs (b c : β → β → ℂ) (x : β ⊕ β → ℝ) :
    rhsPart (matrix (blocks b c) x) = matrix c (rhsPart x) := by
  ext1 j
  simp [rhsPart,matrix_apply,readings_apply,Fintype.sum_sum_type,blocks]

omit [Fintype ι] in
theorem LocalBounds.join (h₁ : LocalBounds a G q I b₁) (h₂ : LocalBounds a G q K b₂) :
    LocalBounds a G q (I ∪ K) (fun g => blocks (b₁ g) (b₂ g)) where
  upper g hg x := by
    apply both
    · rw [matrix_lhs]
      exact (h₁.upper _ hg _).trans (mul_le_mul_of_nonneg_left (lhs_le _) (by positivity))
    rw [matrix_rhs]
    exact (h₂.upper _ hg _).trans (mul_le_mul_of_nonneg_left (rhs_le _) (by positivity))
  lower g hg x := by
    apply both
    · apply (h₁.lower _ hg _).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← matrix_lhs _ (b₂ g)]
      exact lhs_le _
    apply (h₂.lower _ hg _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← matrix_rhs (b₁ g)]
    exact rhs_le _
  close g hg g' hg' he x := by
    apply both
    · change ‖lhsPart _ - lhsPart _‖ ≤ _
      rw [matrix_lhs,matrix_lhs]
      exact (h₁.close _ hg _ hg' (fun _ hi => he _ (mem_union_left _ hi)) _).trans
        (mul_le_mul_of_nonneg_left (lhs_le _) (by positivity))
    change ‖rhsPart _ - rhsPart _‖ ≤ _
    rw [matrix_rhs,matrix_rhs]
    exact (h₂.close _ hg _ hg' (fun _ hi => he _ (mem_union_right _ hi)) _).trans
      (mul_le_mul_of_nonneg_left (rhs_le _) (by positivity))

end Layers
end Erdos89.Scale

end

/-!
# Separating real, complex and reciprocal eigenvalue lists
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


theorem alt_gap (hN : Large N q C) (hc : Band q α)
    (hw : exp (-804 * level q 25) < ‖α^2 - 1‖) :
    exp (-level q 30) ≤ |‖α‖-1| ∨ exp (-level q 30) ≤ |α.im| := by
  by_contra! hn
  have he : α^2-1 = α*(α-conj α) + ((‖α‖:ℂ)-1)*((‖α‖:ℂ)+1) := by
    have ht := Complex.mul_conj α
    rw [Complex.normSq_eq_norm_sq,Complex.ofReal_pow] at ht
    linear_combination ht
  have hm : ‖α-conj α‖ ≤ 2*exp (-level q 30) := by
    rw [Complex.sub_conj,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [hn.2]
  have h₁ : ‖(‖α‖:ℂ)-1‖ ≤ exp (-level q 30) := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hn.1.le
  have h₂ : ‖(‖α‖:ℂ)+1‖ ≤ exp (level q 1)+1 := by
    apply (norm_add_le ..).trans
    rw [Complex.norm_real,norm_norm,norm_one]
    exact add_le_add (hc.relax hN).1 le_rfl
  apply hw.not_ge
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  apply (add_le_add (mul_le_mul (hc.relax hN).1 hm (norm_nonneg _) (by positivity))
    (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))).trans
  cap_bound
  rw [max_eq_left (level_pos q 1).le,max_def]
  split <;> linarith [hN.step (show (25:ℝ)+1 ≤ 30 by norm_num),
    hN.level_mono (show (1:ℝ) ≤ 25 by norm_num),hN.tall (le_refl 1)]

theorem inv_gap (hc : α ≠ 0) :
    |‖α‖ - 1| ≤ |‖α‖ - ‖α⁻¹‖| := by
  rw [norm_inv]
  rcases le_total 1 ‖α‖ with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (sub_le_sub_left (inv_le_one_of_one_le₀ h) _).trans (le_abs_self _)
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  have he := (one_le_inv₀ (norm_pos_iff.mpr hc)).mpr h
  exact le_trans (by linarith : -(‖α‖-1) ≤ -(‖α‖-‖α‖⁻¹)) (neg_le_abs _)

theorem inv_im_le (hN : Large N q C) (hc : Band q α⁻¹) :
    |(α⁻¹).im| ≤ |α.im| * exp (level q 1)^2 := by
  rw [Complex.inv_im,Complex.normSq_eq_norm_sq,abs_div,abs_neg,
    abs_of_nonneg (sq_nonneg ‖α‖),div_eq_mul_inv,← inv_pow,← norm_inv]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hc.relax hN).1 _)
    (abs_nonneg _)

theorem small_im (hN : Large N q C) (hc : Band q α⁻¹) (hh : |α.im| ≤ exp (-level q 1000)) :
    |(α⁻¹).im| ≤ exp (-level q 900) := by
  apply (inv_im_le hN hc).trans
  apply (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans
  cap_bound
  linarith [hN.step (show (900:ℝ)+1 ≤ 1000 by norm_num),
    hN.level_mono (show (1:ℝ) ≤ 900 by norm_num),level_pos q 900]

theorem big_im (hN : Large N q C) (hc : Band q α) (hh : exp (-level q 1000) ≤ |α.im|) :
    exp (-level q 1010) ≤ |(α⁻¹).im| := by
  have hv := inv_im_le (α:=α⁻¹) hN (by rwa [inv_inv])
  rw [inv_inv] at hv
  apply le_of_mul_le_mul_right _ (by positivity : 0 < exp (level q 1)^2)
  apply le_trans _ (hh.trans hv)
  cap_bound
  linarith [hN.step (show (1000:ℝ)+1 ≤ 1010 by norm_num),
    hN.level_mono (show (1:ℝ) ≤ 1000 by norm_num),level_pos q 1000]

theorem smaller_level (hN : Large N q C) {p r : ℝ} (hp : p ≤ r) :
    exp (-level q r) ≤ exp (-level q p) := exp_le_exp.mpr (neg_le_neg (hN.level_mono hp))

theorem gap_of_small (hN : Large N q C) (hc : Band q α)
    (hw : exp (-804 * level q 25) < ‖α^2 - 1‖)
    (he : |α.im| ≤ exp (-level q 1000)) : exp (-level q 30) ≤ |‖α‖-1| := by
  apply (alt_gap hN hc hw).resolve_right
  exact not_le.mpr (he.trans_lt (exp_lt_exp.mpr (by
    linarith [hN.step (show (30:ℝ)+1 ≤ 1000 by norm_num), level_pos q 30])))

theorem gap_of_compact (hN : Large N q C) (hc : Band q α)
    (hw : exp (-804 * level q 25) < ‖α^2 - 1‖)
    (he : |‖α‖-1| ≤ exp (-level q 1000)) : exp (-level q 30) ≤ |α.im| := by
  apply (alt_gap hN hc hw).resolve_left
  exact not_le.mpr (he.trans_lt (exp_lt_exp.mpr (by
    linarith [hN.step (show (30:ℝ)+1 ≤ 1000 by norm_num), level_pos q 30])))

end Layers
end Erdos89.Scale

end

/-!
# Combining the two halves of a noncompact orbit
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

variable {l' k' : ι} {K : Finset ι} {b₁ b₂ : Motion → β → β → ℂ}
    {g₀ g₁ : Motion}


/-- The complete local input to assembly of the chart. -/
def Ready (a : ι → Coordinate P) (S : Finset ℂ) (G : Motion → Prop)
    (q p : ℝ) (J I : Finset ι) (B : Motion → β → β → ℂ) : Prop :=
  (∃ w, Layer a S G J I (exp (level q p)) w B) ∧ LocalBounds a G q I B

theorem reciprocal_split (hN : Large P.card q C) (hs : State a univ q S G v)
    (hl : EigenPair a G l l') (hk : EigenPair a G k k') (hg : G g)
    (hinv : (a k).slope g = ((a l).slope g)⁻¹)
    (hp : 16 ≤ p) (hp' : p+2 ≤ H)
    (hd : exp (-level q p) ≤ |‖(a l).slope g‖-1|) :
    Split a S J {l,l'} {k,k'} (exp (level q H)) := by
  apply spectral_split hs hN hg hp hp' (l:=l) (l':=l') (k:=k) (k':=k') rfl rfl
  intro i hi j hj
  apply le_trans _ (abs_norm_sub_norm_le ..)
  have he := hd.trans (inv_gap (hs.family.band _ hg l).ne)
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · rwa [hinv]
  · rwa [hk _ hg,Complex.norm_conj,hinv]
  · rwa [hl _ hg,Complex.norm_conj,hinv]
  rwa [hl _ hg,hk _ hg,Complex.norm_conj,Complex.norm_conj,hinv]

theorem Ready.join (h₁ : Ready a S G q L J I b₁) (h₂ : Ready a S G q L J K b₂)
    (hN : Large P.card q C) (hd : Disjoint I K)
    (he : Split a S J I K (exp (level q L))) (hp : L+1 ≤ p) :
    Ready a S G q p J (I ∪ K) (fun g => blocks (b₁ g) (b₂ g)) := by
  obtain ⟨⟨_,hw⟩,hb⟩ := h₁
  obtain ⟨⟨_,hw'⟩,hb'⟩ := h₂
  refine ⟨join_layer hw hw' hd he (exp_pos _) ?_ ?_,hb.join hb'⟩
  · rw [← exp_add,exp_le_exp]
    linarith [hN.step hp,level_pos q L]
  exact exp_le_exp.mpr (hN.level_mono (by linarith))

def Reciprocal (a : ι → Coordinate P) (G : Motion → Prop) (l k : ι) :=
  ∀ g, G g → (a k).slope g = ((a l).slope g)⁻¹

def Witness (a : ι → Coordinate P) (q : ℝ) (g : Motion) :=
  ∀ l, exp (-804 * level q 25) < ‖(a l).slope g ^ 2 - 1‖

def RealIndex (a : ι → Coordinate P) (l : ι) :=
  (∀ x y, conj ((a l).val x - (a l).val y) = (a l).val x - (a l).val y) ∧
  ∀ g, ((a l).slope g).im = 0

omit [Fintype ι] in
theorem RealIndex.pair (h : RealIndex a l) : EigenPair a G l l :=
  fun g _ => (Complex.conj_eq_iff_im.mpr (h.2 g)).symm

theorem real_orbit (hN : Large P.card q C) (hs : State a univ q S G v)
    (hj : Reflects a J) (hl : l ∉ J) (hk : k ∉ J)
    (hr : RealIndex a l) (hr' : RealIndex a k)
    (hinv : Reciprocal a G l k) (hne : l ≠ k)
    (hg : G g) (hw : Witness a q g) :
    Ready a S G q 240 J {l,k} (fun g =>
      blocks (line ((a l).slope g)) (line ((a k).slope g))) := by
  obtain ⟨f,hf,hf'⟩ := UnitRow.real_exists hs.faithful hj hl hr.1
  obtain ⟨b,hb,hb'⟩ := UnitRow.real_exists hs.faithful hj hk hr'.1
  have h₁ := line_layer (p:=170) hN hs hf hf' (fun g _ => hr.2 g) (by norm_num)
  have h₂ := line_layer (p:=170) hN hs hb hb' (fun g _ => hr'.2 g) (by norm_num)
  have hd := gap_of_small hN (hs.family.band _ hg l) (hw l) (by rw [hr.2,abs_zero];positivity)
  have he := reciprocal_split (J:=J) (H:=170) hN hs hr.pair hr'.pair hg (hinv g hg)
    (by norm_num) (by norm_num) hd
  simp only [insert_eq_of_mem (mem_singleton_self _)] at he
  rw [show ({l,k}:Finset ι) = {l} ∪ {k} by simp]
  exact Ready.join h₁ h₂ hN (by simp [hne]) he (by norm_num)

structure PairData (a : ι → Coordinate P) (G : Motion → Prop) (J : Finset ι)
    (l k : ι) : Prop where
  left : l ∉ J
  right : k ∉ J
  ne : l ≠ k
  pair : Pair a l k
  eigen : EigenPair a G l k

theorem PairData.twins (h : PairData a G J l k)
    (hs : State a univ q S G v) (hj : Reflects a J) :
    ∃ f b, Twins a S J l k f b := Layers.twins hs.faithful hj h.left h.right h.ne h.pair

theorem compact_orbit (hN : Large P.card q C) (hs : State a univ q S G v)
    (hj : Reflects a J) (hl : PairData a G J l l') (hg : G g) (hw : Witness a q g)
    (hc : ∀ g, G g → |‖(a l).slope g‖-1| ≤ exp (-level q 1000)) :
    Ready a S G q 240 J {l,l'} (fun g => plane ((a l).slope g)) := by
  obtain ⟨f,b,hf⟩ := hl.twins hs hj
  have hd := gap_of_compact hN (hs.family.band _ hg l) (hw l) (hc g hg)
  exact plane_layer hN hs hf hl.eigen hg hd (by norm_num) (by norm_num)

end Layers
end Erdos89.Scale

end

/-!
# Orbits with four embeddings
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

variable {l' k' : ι} {K : Finset ι} {b₁ b₂ : Motion → β → β → ℂ}
    {g₀ g₁ : Motion}


def AlmostReal (q : ℝ) (c d : ℂ) (B : Bool ⊕ Bool → Bool ⊕ Bool → ℂ) :=
  ∃ b b', Near q c b ∧ Near q d b' ∧ B = blocks b b'

omit [Fintype ι] in
theorem far_disjoint (hs : Family P q a S G)
    (hl : EigenPair a G l l') (hk : EigenPair a G k k')
    (hi : Reciprocal a G l k) (hg : G g)
    (ht : 0 < |‖(a l).slope g‖-1|) : Disjoint ({l,l'}:Finset ι) {k,k'} := by
  have hne : ‖(a l).slope g‖ ≠ ‖(a k).slope g‖ := by
    rw [hi g hg]
    exact sub_ne_zero.mp (abs_pos.mp (ht.trans_le (inv_gap (hs.band _ hg _).ne)))
  apply disjoint_left.mpr
  intro i hi hj
  apply hne
  apply Eq.trans (b:=‖(a i).slope g‖)
  · simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · rfl
    rw [hl g hg,Complex.norm_conj]
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl
  · rfl
  rw [hk g hg,Complex.norm_conj]

theorem near_orbit (hN : Large P.card q C) (hs : State a univ q S G v)
    (hj : Reflects a J) (hl : PairData a G J l l') (hk : PairData a G J k k')
    (hi : Reciprocal a G l k) (hg : G g) (hw : Witness a q g)
    (hc : ∀ g, G g → |((a l).slope g).im| ≤ exp (-level q 1000)) :
    ∃ B, Ready a S G q 240 J ({l,l'} ∪ {k,k'}) B ∧
      ∀ g, G g → AlmostReal q ((a l).slope g) ((a k).slope g) (B g) := by
  obtain ⟨f,b,hf⟩ := hl.twins hs hj
  obtain ⟨x,y,hx⟩ := hk.twins hs hj
  have hd := gap_of_small hN (hs.family.band _ hg l) (hw l) (hc g hg)
  have he := reciprocal_split (J:=J) (H:=170) hN hs hl.eigen hk.eigen hg (hi g hg)
    (by norm_num) (by norm_num) hd
  have hh := far_disjoint hs.family hl.eigen hk.eigen hi hg ((exp_pos _).trans_le hd)
  obtain ⟨w,B,hb,hb',h₁⟩ := skew_layer (p:=170) hN hs hf hl.eigen hj
    (fun g hg => (hc g hg).trans (smaller_level hN (by norm_num))) (by norm_num)
  have ht (g) (hg : G g) : |((a k).slope g).im| ≤ exp (-level q 900) := by
    rw [hi g hg]
    exact small_im hN (by rw [← hi g hg];exact hs.family.band _ hg _) (hc g hg)
  obtain ⟨u,D,hD,hD',h₂⟩ := skew_layer (p:=170) hN hs hx hk.eigen hj ht (by norm_num)
  exact ⟨_,Ready.join ⟨⟨w,hb⟩,hb'⟩ ⟨⟨u,hD⟩,hD'⟩ hN hh he (by norm_num),
    fun g hg => ⟨_,_,h₁ g hg,h₂ g hg,rfl⟩⟩

theorem separated_orbit (hN : Large P.card q C) (hs : State a univ q S G v)
    (hj : Reflects a J) (hl : PairData a G J l l') (hk : PairData a G J k k')
    (hi : Reciprocal a G l k) (hg : G g) (hg' : G g₁)
    (hc : exp (-level q 1000) ≤ |‖(a l).slope g‖ - 1|)
    (hc' : exp (-level q 1000) ≤ |((a l).slope g₁).im|) :
    Ready a S G q 2090 J ({l,l'} ∪ {k,k'})
      (fun g => blocks (plane ((a l).slope g)) (plane ((a k).slope g))) := by
  obtain ⟨f,b,hf⟩ := hl.twins hs hj
  obtain ⟨x,y,hx⟩ := hk.twins hs hj
  have hb := big_im hN (hs.family.band _ hg' l) hc'
  rw [← hi g₁ hg'] at hb
  have he := reciprocal_split (J:=J) (H:=2000) hN hs hl.eigen hk.eigen hg (hi g hg)
    (by norm_num) (by norm_num) hc
  have hh := far_disjoint hs.family hl.eigen hk.eigen hi hg ((exp_pos _).trans_le hc)
  have h₁ := plane_layer (L:=2000) hN hs hf hl.eigen hg' hc' (by norm_num) (by norm_num)
  have h₂ := plane_layer (L:=2000) hN hs hx hk.eigen hg' hb (by norm_num) (by norm_num)
  exact Ready.join h₁ h₂ hN hh he (by norm_num)

end Layers
end Erdos89.Scale

end
