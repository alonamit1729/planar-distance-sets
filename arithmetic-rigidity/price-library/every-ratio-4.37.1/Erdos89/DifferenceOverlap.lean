module

public import Erdos89.WideField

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

/-- Simultaneously bound one clearing integer and the conjugates of the cleared number. -/
def Limited (F : StableField) (u : ℂ) (a : ℝ) :=
  ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp a ∧ Whole F ((m:ℂ)*u) (exp a)

theorem Limited.mono (h : Limited F u a) (he : a ≤ b) : Limited F u b := by
  obtain ⟨m,hm,hb,hc⟩ := h
  exact ⟨m,hm,hb.trans (exp_le_exp.mpr he),hc.mono (exp_le_exp.mpr he)⟩

theorem Limited.mul (h : Limited F u a) (k : Limited F v b) : Limited F (u*v) (a+b) := by
  obtain ⟨m,hm,hb,hc⟩ := h
  obtain ⟨n,hn,ht,hd⟩ := k
  refine ⟨m*n,by positivity,?_,?_⟩
  · rw [Nat.cast_mul,exp_add]
    exact mul_le_mul hb ht (by positivity) (by positivity)
  rw [Nat.cast_mul,mul_mul_mul_comm,exp_add]
  exact hc.mul hd

theorem Limited.one : Limited F 1 0 :=
  ⟨1,by exact one_pos,by simp,by simpa [Whole] using
    (show Whole F 1 1 from ⟨isIntegral_one,1,by simp,fun σ => by simp⟩)⟩

theorem Limited.mem (h : Limited F u a) : u ∈ F.K := by
  obtain ⟨m,hm,_,_,hk⟩ := h
  simpa [hm.ne'] using F.K.div_mem hk.mem (show (m:ℂ) ∈ F.K by simpa using F.K.intCast_mem (m:ℤ))

open Polynomial

theorem limited_of_polynomial (hu : u ∈ F.K) {p : ℤ[X]} (hp : p ≠ 0)
    (hz : p.eval₂ (Int.castRingHom ℂ) u = 0) (hh : ∀ k, |(p.coeff k:ℝ)| ≤ H)
    (ht : H*(H+1) ≤ exp a) : Limited F u a := by
  have hs : ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ H ∧ IsIntegral ℤ ((m:ℂ)*u) := by
    refine ⟨p.leadingCoeff.natAbs,Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp),?_,?_⟩
    · rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
      exact hh _
    have hu : aeval u p = 0 := hz
    have hi := isIntegral_leadingCoeff_smul _ _ hu
    rw [zsmul_eq_mul] at hi
    rcases Int.natAbs_eq p.leadingCoeff with h | h
    · rwa [h,Int.cast_natCast] at hi
    · rwa [h,Int.cast_neg,Int.cast_natCast,neg_mul,IsIntegral.neg_iff] at hi
  obtain ⟨m,hm,hb,hi⟩ := hs
  have hh₀ := (abs_nonneg _).trans (hh 0)
  refine ⟨m,hm,hb.trans ((by nlinarith : H ≤ H*(H+1)).trans ht),hi,?_⟩
  suffices hc : Capped F u (H+1) from
    (hc.scale m).mono ((mul_le_mul_of_nonneg_right hb (by positivity)).trans ht)
  refine ⟨⟨u,hu⟩,rfl,fun τ => ?_⟩
  let z : F.K := ⟨u,hu⟩
  let q := p.map (Int.castRingHom ℂ)
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hp
  have hr : q.IsRoot (τ z) := by
    unfold q
    rw [IsRoot,eval_map]
    have he : p.eval₂ (Int.castRingHom F.K) (⟨u,hu⟩:F.K) = 0 := by
      apply F.K.subtype.injective
      rw [hom_eval₂,map_zero]
      convert hz using 2
      · exact Subsingleton.elim _ _
      rfl
    have hy := congrArg τ he
    rw [hom_eval₂,map_zero] at hy
    convert hy using 2
    exact Subsingleton.elim _ _
  have hx := hr.norm_lt_cauchyBound hq
  have h₁ : (1:ℝ) ≤ ‖q.leadingCoeff‖ := by
    unfold q
    rw [leadingCoeff_map_of_injective hinj,
      Int.coe_castRingHom,Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
  have h₂ : (↑((range q.natDegree).sup fun i => ‖q.coeff i‖₊):ℝ) ≤ H := by
    have hh₀ := (abs_nonneg _).trans (hh 0)
    rw [← Real.coe_toNNReal H hh₀,NNReal.coe_le_coe]
    apply Finset.sup_le
    intro i _
    unfold q
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hh₀,coe_nnnorm,coeff_map,Int.coe_castRingHom,
      Complex.norm_intCast]
    exact hh _
  refine (NNReal.coe_le_coe.mpr hx.le).trans ?_
  rw [cauchyBound,NNReal.coe_add,NNReal.coe_div,NNReal.coe_one,coe_nnnorm]
  exact add_le_add_left ((div_le_self (by positivity) h₁).trans h₂) _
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

open Polynomial

def digits (f : Fin n → Fin k) : ℤ[X] :=
  ∑ i : Fin n, Polynomial.monomial i ((f i).val:ℤ)

def series (u : ℂ) (f : Fin n → Fin k) :=
  ∑ i, (↑(f i).val:ℂ) * u ^ (i:ℕ)

theorem digit_coeff (f : Fin n → Fin k) (i : Fin n) :
    (digits f).coeff i = ↑(f i).val := by
  rw [digits,finsetSum_coeff,sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j hj h
  simp [coeff_monomial,show j.val ≠ i.val from fun he => h (Fin.ext he)]

theorem high_coeff (f : Fin n → Fin k) (h : n ≤ j) : (digits f).coeff j = 0 := by
  rw [digits,finsetSum_coeff]
  apply sum_eq_zero
  intro i _
  simp [coeff_monomial,ne_of_lt (i.isLt.trans_le h)]

theorem digit_eval (f : Fin n → Fin k) (u : ℂ) :
    (digits f).eval₂ (Int.castRingHom ℂ) u = series u f := by
  simp [series,digits,eval₂_finsetSum,eval₂_monomial]

theorem series_succ (f : Fin (n+1) → Fin k) (u : ℂ) :
    series u f = ↑(f 0).val + u * series u (fun i => f i.succ) := by
  rw [series,Fin.sum_univ_succ,series,mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  congr 1
  apply sum_congr rfl
  intros
  ring

theorem series_injective (hu : u ∈ F.K) (ht : (k:ℝ)*(k+1) ≤ exp a)
    (hx : ¬Limited F u a) (n : ℕ) : Function.Injective (series (n := n) (k := k) u) := by
  intro f g he
  by_contra h
  apply hx
  apply limited_of_polynomial hu (p := digits f - digits g) _ _ _ ht
  · intro h'
    apply h
    funext i
    have hb := congrArg (fun p : ℤ[X] => p.coeff i) (sub_eq_zero.mp h')
    simp only [digit_coeff,Int.natCast_inj] at hb
    exact Fin.ext hb
  · rw [eval₂_sub,digit_eval,digit_eval,he,sub_self]
  intro j
  rw [coeff_sub]
  by_cases hj : j < n
  · let i : Fin n := ⟨j,hj⟩
    change |(↑((digits f).coeff i - (digits g).coeff i):ℝ)| ≤ k
    rw [digit_coeff,digit_coeff]
    push_cast
    apply abs_sub_le_iff.mpr
    constructor <;> refine (sub_le_self _ (by positivity)).trans ?_ <;> exact_mod_cast (Fin.isLt _).le
  · rw [high_coeff _ (le_of_not_gt hj),high_coeff _ (le_of_not_gt hj)]
    simp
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

/-- An arithmetic progression of the required length inside a sum set. -/
def Run (P : Finset ℂ) (k : ℕ) := ∃ γ : ℂ, γ ≠ 0 ∧ ∀ i : Fin k, (i.val:ℂ)*γ ∈ P

theorem Run.mono (h : Run P k) (hk : m ≤ k) (hp : P ⊆ Q) : Run Q m := by
  obtain ⟨γ,hγ,ht⟩ := h
  exact ⟨γ,hγ,fun i => hp (ht (i.castLE hk))⟩

theorem series_cover (h : ∀ i : Fin k, (i.val:ℂ)*γ ∈ B)
    (hs : B + u • U ⊆ A + U) (h₀ : 0 ∈ U) (n : ℕ) :
    ∃ D : Finset ℂ, D.card ≤ A.card^n ∧
      ∀ f : Fin n → Fin k, series u f * γ ∈ D + U := by
  induction n with
  | zero =>
    refine ⟨{0},by simp,fun f => ?_⟩
    exact mem_add.mpr ⟨0,by simp,0,h₀,by simp [series]⟩
  | succ n ih =>
    obtain ⟨D,hD,hd⟩ := ih
    refine ⟨A + u • D,?_,fun f => ?_⟩
    · rw [pow_succ']
      exact card_add_le.trans (Nat.mul_le_mul_left _ (card_smul_finset_le.trans hD))
    obtain ⟨a,ha,b,hb,he⟩ := mem_add.mp (hd fun i => f i.succ)
    obtain ⟨d,h₁,e,h₂,h₃⟩ := mem_add.mp (hs (mem_add.mpr
      ⟨_,h (f 0),_,mem_smul_finset.mpr ⟨_,hb,rfl⟩,rfl⟩))
    refine mem_add.mpr ⟨_,mem_add.mpr ⟨_,h₁,_,mem_smul_finset.mpr ⟨_,ha,rfl⟩,rfl⟩,_,h₂,?_⟩
    simp only [smul_eq_mul] at h₃ ⊢
    rw [series_succ,add_mul,mul_assoc,← he]
    linear_combination h₃

theorem le_power_aux (h : ∀ n : ℕ, k^n ≤ l^n*m) : k ≤ l := by
  by_contra! hn
  have hk : (0:ℝ) < k := by exact_mod_cast (Nat.zero_le _).trans_lt hn
  have hu : (l:ℝ)/k < 1 := (div_lt_one hk).mpr (by exact_mod_cast hn)
  obtain ⟨n,h₁⟩ := exists_pow_lt_of_lt_one
    (show 0 < ((m:ℝ)+1)⁻¹ by positivity) hu
  rw [div_pow,← one_div,div_lt_div_iff₀ (by positivity) (by positivity)] at h₁
  have hv : (k:ℝ)^n ≤ (l:ℝ)^n*m := by exact_mod_cast h n
  nlinarith [pow_nonneg (Nat.cast_nonneg l : (0:ℝ) ≤ l) n]

theorem Run.height_or_short (h : Run B k) (hs : B + u • U ⊆ A + U) (h₀ : 0 ∈ U)
    (hu : u ∈ F.K) (ht : (k:ℝ)*(k+1) ≤ exp a) (hx : ¬Limited F u a) : k ≤ A.card := by
  obtain ⟨γ,hγ,h⟩ := h
  apply le_power_aux (m := U.card)
  intro n
  obtain ⟨D,hD,hh⟩ := series_cover h hs h₀ n
  have hi : Function.Injective (fun f : Fin n → Fin k => series u f * γ) :=
    fun _ _ he => series_injective hu ht hx n (mul_right_cancel₀ hγ he)
  have hq := card_le_card_of_injOn (s := univ) _ (fun f _ => hh f) hi.injOn
  simpa [Fintype.card_fun] using hq.trans (card_add_le.trans (Nat.mul_le_mul_right _ hD))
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

def region (P : Finset ℂ) (j : ℕ) := j • P - j • P

theorem left_cost (ht : V ⊆ P) (hb : B ⊆ region P j) :
    (V - (B + P)).card ≤ (region P (j+1)).card := by
  apply card_le_card
  intro z hz
  obtain ⟨v,hv,_,hu,rfl⟩ := mem_sub.mp hz
  obtain ⟨b,hb',p,hp,rfl⟩ := mem_add.mp hu
  obtain ⟨a,ha,b',hb'',rfl⟩ := mem_sub.mp (hb hb')
  rw [region,succ_nsmul]
  exact mem_sub.mpr ⟨_,mem_add.mpr ⟨_,hb'',_,ht hv,rfl⟩,
    _,mem_add.mpr ⟨_,ha,_,hp,rfl⟩,by ring⟩

theorem right_cost (ht : V ⊆ copy P u v) :
    (V + u • (P-P)).card ≤ (2 • P-P).card := by
  apply le_trans _ (card_image_le (s := 2 • P-P) (f := fun x => u*x+v))
  apply card_le_card
  intro z hz
  obtain ⟨a,ha,_,hb,rfl⟩ := mem_add.mp hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp (ht ha)
  obtain ⟨x,hx,rfl⟩ := mem_smul_finset.mp hb
  obtain ⟨b,hb',c,hc,rfl⟩ := mem_sub.mp hx
  rw [two_smul]
  refine mem_image.mpr ⟨_,mem_sub.mpr ⟨_,mem_add.mpr ⟨_,hp,_,hb',rfl⟩,_,hc,rfl⟩,?_⟩
  simp only [smul_eq_mul]
  ring

theorem rotation_cost (hp : Additive.Small P k) (hb : B ⊆ region P j)
    (hs : V ⊆ P) (ht : V ⊆ copy P u v) :
    (V.card:ℝ) * ((B + u • (P-P) + P).card:ℝ) ≤ exp ((2*j+5)*k) * P.card^2 := by
  have h₁ := (Nat.cast_le (α := ℝ) |>.mpr (left_cost hs hb)).trans (hp.growth _ _)
  have hh := hp.growth 2 1
  rw [one_smul] at hh
  have h₂ := (Nat.cast_le (α := ℝ) |>.mpr (right_cost ht)).trans hh
  have h₃ := (Nat.cast_le (α := ℝ)).mpr (ruzsa_triangle_inequality_add_sub_add
    (B+P) V (u • (P-P)))
  rw [Nat.cast_mul,Nat.cast_mul] at h₃
  rw [add_right_comm]
  refine h₃.trans ((mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq ?_)
  rw [mul_mul_mul_comm,← exp_add,sq]
  push_cast
  congr 2 <;> ring

theorem Run.match_bound (hp : Additive.Small P k) (h : Run (region P j) m)
    (hs : V ⊆ P) (ht : V ⊆ copy P u v) (hu : u ∈ F.K)
    (he : (m:ℝ)*(m+1) ≤ exp a) (hx : ¬Limited F u a) :
    (V.card:ℝ) * m ≤ exp ((2*j+5)*k) * P.card := by
  by_cases hv : V.Nonempty
  · have hz : 0 ∈ P-P := by
      obtain ⟨p,h⟩ := hp.nonempty
      exact mem_sub.mpr ⟨p,h,p,h,sub_self _⟩
    have hv' : (0:ℝ) < V.card := by exact_mod_cast card_pos.mpr hv
    have hc : ((region P j + u • (P-P) + P).card:ℝ) ≤
        (exp ((2*j+5)*k) * P.card / V.card) * P.card := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hv',mul_comm _ (V.card:ℝ),mul_assoc,← sq]
      exact rotation_cost hp (Subset.refl _) hs ht
    obtain ⟨A,_,ha,hb⟩ := ruzsa_covering_add hp.nonempty hc
    have hd := (Nat.cast_le.mpr (h.height_or_short hb hz hu he hx)).trans ha
    rw [mul_comm]
    exact (le_div_iff₀ hv').mp hd
  · rw [not_nonempty_iff_eq_empty.mp hv,card_empty,Nat.cast_zero,zero_mul]
    positivity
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

theorem run_length (M : ℕ) (ha : 10 ≤ a) (hm : exp (a/4) ≤ M) :
    ∃ m : ℕ, m ≤ M ∧ exp (a/4) ≤ m ∧ (m:ℝ)*(m+1) ≤ exp a := by
  refine ⟨⌈exp (a/4)⌉₊,Nat.ceil_le.mpr hm,Nat.le_ceil _,?_⟩
  have h := Nat.ceil_lt_add_one (exp_pos (a/4)).le
  have h' : 1 ≤ exp (a/4) := one_le_exp_iff.mpr (by linarith)
  have hx : 6 ≤ exp (a/2) := by linarith [add_one_le_exp (a/2)]
  calc
    _ ≤ (2 * exp (a/4)) * (3 * exp (a/4)) := by gcongr <;> linarith
    _ = 6 * (exp (a/4) * exp (a/4)) := by ring
    _ ≤ exp (a/2) * (exp (a/4) * exp (a/4)) := by gcongr
    _ = _ := by rw [← exp_add,← exp_add]; congr 1; ring

theorem copy_on (hu : u ≠ 0) (V : Finset ℂ) (v : ℂ) (h : V ⊆ P)
    (he : ∀ x ∈ V, u*x+v ∈ P) :
    copy V u v ⊆ P ∧ copy V u v ⊆ copy P u v ∧ (copy V u v).card = V.card := by
  refine ⟨?_,image_mono _ h,copy_card _ hu _⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact he x hx

theorem overlap (hp : Additive.Small P k) (h : Run (region P j) m)
    (hs : V ⊆ P) (ht : ∀ x ∈ V, u*x+v ∈ P) (hu : u ∈ F.K) (hu' : u ≠ 0)
    (ha : 10 ≤ a) (hm : exp (a/4) ≤ m) (hx : ¬Limited F u a) :
    (V.card:ℝ) ≤ exp ((2*j+5)*k - a/4) * P.card := by
  obtain ⟨l,hl,hl',hl''⟩ := run_length _ ha hm
  obtain ⟨h₁,h₂,h₃⟩ := copy_on hu' _ _ hs ht
  have ht₀ := (h.mono hl (Subset.refl _)).match_bound hp h₁ h₂ hu hl'' hx
  rw [h₃] at ht₀
  rw [exp_sub,div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg _)).trans ht₀

theorem chart_run (p : Chart P ι) (i : ι) : Run (region P 4) (p.M i) := by
  refine ⟨p.β i,p.proper.nonzero i,fun t => p.inside ?_⟩
  rw [← p.proper.image,← Int.cast_natCast,← form_single]
  apply mem_image_of_mem
  apply Fintype.mem_piFinset.mpr
  intro l
  by_cases he : l = i
  · subst l
    simp [interval,t.isLt.le]
  · simp [Pi.single_eq_of_ne he,interval]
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

theorem region_eq (P : Finset ℂ) (m : ℕ) : region P m = m • (P-P) := by
  induction m with
  | zero =>
    ext z
    simp [region,Finset.mem_sub]
  | succ m ih =>
    rw [region,succ_nsmul,succ_nsmul,← ih,region]
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
      obtain ⟨c,hc,x,hx,rfl⟩ := mem_add.mp ha
      obtain ⟨d,hd,y,hy,rfl⟩ := mem_add.mp hb
      exact mem_add.mpr ⟨_,mem_sub.mpr ⟨_,hc,_,hd,rfl⟩,_,mem_sub.mpr ⟨_,hx,_,hy,rfl⟩,by ring⟩
    · intro hz
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
      obtain ⟨c,hc,d,hd,rfl⟩ := mem_sub.mp ha
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hb
      exact mem_sub.mpr ⟨_,mem_add.mpr ⟨_,hc,_,hx,rfl⟩,_,mem_add.mpr ⟨_,hd,_,hy,rfl⟩,by ring⟩

theorem diff_self (P : Finset ℂ) : (P-P)-(P-P) = region P 2 := by
  rw [region_eq,two_smul]
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hb
    exact mem_add.mpr ⟨a,ha,_,mem_sub.mpr ⟨_,hy,_,hx,rfl⟩,by ring⟩
  · intro hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hb
    exact mem_sub.mpr ⟨a,ha,_,mem_sub.mpr ⟨_,hy,_,hx,rfl⟩,by ring⟩

theorem diff_small (hp : Additive.Small P k) : Additive.Small (P-P) (4*k) := by
  refine ⟨Nat.mul_pos (by decide) hp.pos,hp.nonempty.sub hp.nonempty,?_⟩
  rw [diff_self]
  apply (hp.growth 2 2).trans
  push_cast
  have hs := card_le_card_sub_right (s := P) hp.nonempty
  rw [show (2:ℝ)+2=4 by norm_num]
  gcongr

theorem diff_region (hp : P.Nonempty) (j : ℕ) : region P j ⊆ region (P-P) j := by
  have hz : 0 ∈ P-P := by
    obtain ⟨x,hx⟩ := hp
    exact mem_sub.mpr ⟨_,hx,_,hx,sub_self _⟩
  have hs : P-P ⊆ (P-P)-(P-P) := fun x hx =>
    mem_sub.mpr ⟨x,hx,_,hz,sub_zero _⟩
  rw [region_eq,region_eq]
  exact nsmul_subset_nsmul hs (hs hz) le_rfl

theorem diff_overlap (hp : Additive.Small P k) (h : Run (region P 4) m)
    (hs : V ⊆ P-P) (ht : ∀ x ∈ V, u*x+v ∈ P-P) (hu : u ∈ F.K) (hu' : u ≠ 0)
    (ha : 10 ≤ a) (hm : exp (a/4) ≤ m) (hx : ¬Limited F u a) :
    (V.card:ℝ) ≤ exp (53*k - a/4) * P.card := by
  have hb := overlap (diff_small hp) (h.mono le_rfl (diff_region hp.nonempty 4)) hs ht
    hu hu' ha hm hx
  refine hb.trans ((mul_le_mul_of_nonneg_left hp.diff (exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc,← exp_add]
  push_cast
  congr 2
  ring
end Erdos89.Rotation

end
