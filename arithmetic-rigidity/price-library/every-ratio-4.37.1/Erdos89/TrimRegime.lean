module

public import Erdos89.TestRows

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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}

theorem Admits.zero (ha : Admits A₀ r₀) : r₀ 0 = 0 := by
  have h := ha _ A₀.zero_mem _ A₀.zero_mem
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem Admits.neg (ha : Admits A₀ r₀) (hx : x ∈ A₀) : r₀ (-x) = -r₀ x := by
  symm
  apply neg_eq_of_add_eq_zero_left
  rw [← ha _ (A₀.neg_mem hx) _ hx,neg_add_cancel,ha.zero]

theorem Admits.sub (ha : Admits A₀ r₀) (hx : x ∈ A₀) (hy : y ∈ A₀) :
    r₀ (x-y) = r₀ x - r₀ y := by
  rw [sub_eq_add_neg,ha _ hx _ (A₀.neg_mem hy), ha.neg hy,sub_eq_add_neg]

theorem Admits.sums (ha : Admits A₀ r₀) (hv : ∀ x ∈ V, x ∈ A₀) (m : ℕ) :
    m • V.image r₀ ⊆ (m • V).image r₀ := by
  induction m with
  | zero => rw [zero_smul,zero_smul]; change ({0} : Finset Γ) ⊆ ({0} : Finset ℂ).image r₀; simp [ha.zero]
  | succ m ih =>
    rw [succ_nsmul,succ_nsmul]
    intro t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (ih hx)
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨u+v,add_mem_add hu hv', ha _ (in_sumset hv hu) _ (hv _ hv')⟩

theorem missed (ha : Admits A₀ r₀) (hv : ∀ x ∈ V, x ∈ A₀) (hz : 0 ∈ V)
    (hs : ∀ x ∈ V, -x ∈ V) (hg : AddSubgroup.closure (V.image r₀ : Set Γ) = ⊤)
    (hm : (3*n) • V ⊆ U) (hu : U.image r₀ ≠ univ) :
    (n:ℝ) * pop r₀ V ≤ pop r₀ U := by
  have h₀ : (0:Γ) ∈ V.image r₀ := mem_image.mpr ⟨0,hz,ha.zero⟩
  have h₁ : ∀ x ∈ V.image r₀, -x ∈ V.image r₀ := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨-y,hs _ hy,ha.neg (hv _ hy)⟩
  have h₂ := (ha.sums hv (3*n)).trans (image_mono r₀ hm)
  have hh : (3*n) • V.image r₀ ≠ univ := fun e =>
    hu (eq_univ_of_forall fun x => h₂ (by rw [e]; exact mem_univ x))
  unfold pop
  exact_mod_cast (grows h₀ h₁ hg hh).trans (card_le_card h₂)


end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}

variable {Δ : ι₀ → Type} [∀ i, AddCommGroup (Δ i)] [∀ i, Fintype (Δ i)]
    {res : ∀ i, ℂ → Δ i} {I : Finset ι₀}

variable {V' U' : Finset ℂ}

structure Regime (A : AddSubgroup ℂ) (P B U V : Finset ℂ) (n : ℕ) (K Y : ℝ) : Prop where
  large : 1 ≤ (n:ℝ)
  cost : 1 ≤ K
  inP : ∀ x ∈ P, x ∈ A
  inB : ∀ x ∈ B, x ∈ A
  nonempty : P.Nonempty
  zero : 0 ∈ V
  symm : ∀ x ∈ V, -x ∈ V
  sub : V ⊆ U
  sub' : U ⊆ B
  add : (3*n) • V ⊆ U
  size : 2*K*Y ≤ V.card
  smooth : Smooth B U n
  small : ((U+U).card:ℝ) ≤ K * U.card
  double : ((P+P).card:ℝ) ≤ K * P.card
  triple : ((P-P+P).card:ℝ) ≤ K * P.card
  mixed : ((P+U).card:ℝ) ≤ K * P.card
  sumset : ((P - 4 • B).card:ℝ) ≤ K * P.card

namespace Regime
variable (h₀ : Regime A₀ P B U V n K Y)
include h₀

theorem pos : 0 < K := zero_lt_one.trans_le h₀.cost
theorem np : (0:ℝ) < n := zero_lt_one.trans_le h₀.large
theorem inU : ∀ x ∈ U, x ∈ A₀ := fun _ hx => h₀.inB _ (h₀.sub' hx)
theorem inV : ∀ x ∈ V, x ∈ A₀ := fun _ hx => h₀.inU _ (h₀.sub hx)
theorem small_pop (ha : Admits A₀ r₀) : pop r₀ U ≤ K * pop r₀ P :=
  pop_upper ha h₀.inP h₀.inU h₀.nonempty h₀.mixed

theorem good_pop (ha : Admits A₀ r₀) (he : U.image r₀ = univ) : q Γ ≤ K * pop r₀ P :=
  (pop_surj he).symm.le.trans (h₀.small_pop ha)

theorem classes (ha : Admits A₀ r₀)
    (hs : U' ⊆ P) (he : ∀ x ∈ U', ∀ y ∈ U', r₀ x = r₀ y) :
    (U'.card:ℝ) * pop r₀ P ≤ K * P.card :=
  (pop_mul ha h₀.inP h₀.inP hs he).trans h₀.double

theorem displacements (ha : Admits A₀ r₀) (he : U.image r₀ = univ)
    (hs : U' ⊆ P-P) (hz : ∀ x ∈ U', r₀ x = 0) :
    (U'.card:ℝ) * q Γ ≤ K^2 * P.card := by
  have hu : ∀ x ∈ P-P, x ∈ A₀ := by
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sub.mp hx
    exact A₀.sub_mem (h₀.inP _ hy) (h₀.inP _ hz)
  have hb := (pop_mul ha hu h₀.inP hs (fun x hx y hy => (hz _ hx).trans (hz _ hy).symm)).trans
    h₀.triple
  linarith only [mul_le_mul_of_nonneg_left (h₀.good_pop ha he) (Nat.cast_nonneg U'.card),
    mul_le_mul_of_nonneg_left hb h₀.pos.le]

theorem hits (ha : Admits A₀ r₀) (hu : U' ⊆ P) (hv : V' ⊆ P) :
    ((Signal.hits r₀ U' V').card:ℝ) ≤ (K * (P.card:ℝ)^2) * (pop r₀ P)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (pop_pos r₀ h₀.nonempty)]
  refine (hits_upper ha h₀.inP h₀.inP hu V').trans ?_
  exact (mul_le_mul (Nat.cast_le.mpr (card_le_card hv)) h₀.double (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)).trans_eq (by ring)

theorem errors (ha : Admits A₀ r₀) (hu : U' ⊆ P) (hv : V' ⊆ P) :
    discrepancy r₀ U' V' ≤ (K * (P.card:ℝ)^2) * (pop r₀ P)⁻¹ := by
  have h₁ := h₀.hits ha hu hv
  have h₂ : (U'.card:ℝ)*V'.card/q Γ ≤ K * (P.card:ℝ)^2 * (pop r₀ P)⁻¹ := by
    rw [← div_eq_mul_inv]
    refine div_le_div₀ (mul_nonneg h₀.pos.le (sq_nonneg _)) ?_ (pop_pos _ h₀.nonempty) (pop_le _ _)
    refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) h₀.cost)
    rw [sq]
    exact mul_le_mul (Nat.cast_le.mpr (card_le_card hu)) (Nat.cast_le.mpr (card_le_card hv))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hp := qp Γ
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans h₁,
    (sub_le_self _ (Nat.cast_nonneg _)).trans h₂⟩

end Regime


end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}

variable {Δ : ι₀ → Type} [∀ i, AddCommGroup (Δ i)] [∀ i, Fintype (Δ i)]
    {res : ∀ i, ℂ → Δ i} {I : Finset ι₀}

variable {V' U' : Finset ℂ}

variable (h₀ : Regime A₀ P B U V n K Y)

structure Trials (A : AddSubgroup ℂ) (res : ∀ i, ℂ → Δ i) (I : Finset ι₀)
    (U V : Finset ℂ) (n : ℕ) (d : ℝ) : Prop where
  adm : ∀ i ∈ I, Admits A (res i)
  rough : ∀ i ∈ I, Rough (Δ i) n
  pos : 0 ≤ d
  pay : Chips res I U d
  gen : ∀ i ∈ I, AddSubgroup.closure (V.image (res i) : Set (Δ i)) = ⊤

theorem Trials.subset (h : Trials A₀ res I U V n d) {J : Finset ι₀} (hj : J ⊆ I) :
    Trials A₀ res J U V n d :=
  ⟨fun _ hi => h.adm _ (hj hi),fun _ hi => h.rough _ (hj hi),h.pos,
    h.pay.mono hj (Subset.refl U),fun _ hi => h.gen _ (hj hi)⟩

namespace Regime
include h₀
theorem inverse (ha : Admits A₀ r₀)
    (hg : AddSubgroup.closure (V.image r₀ : Set Γ) = ⊤)
    (he : U.image r₀ ≠ univ) :
    (n:ℝ)*(pop r₀ P)⁻¹ ≤ K*(pop r₀ V)⁻¹ := by
  rw [← div_eq_mul_inv,← div_eq_mul_inv,
    div_le_div_iff₀ (pop_pos r₀ h₀.nonempty) (pop_pos r₀ ⟨0,h₀.zero⟩)]
  exact (missed ha h₀.inV h₀.zero h₀.symm hg h₀.add he).trans (h₀.small_pop ha)

theorem inverse_sum (h : Trials A₀ res I U V n d) (he : ∀ i ∈ I, U.image (res i) ≠ univ)
    (hp : ∀ i ∈ I, pop (res i) P ≤ Y) :
    ∑ i ∈ I, (pop (res i) P)⁻¹ ≤ K*(2*d) / n := by
  have hh : ∀ i ∈ I, 2 * pop (res i) V ≤ V.card := by
    intro i hi
    have hb := ((pop_mono (res i) h₀.sub).trans (h₀.small_pop (h.adm _ hi))).trans
      (mul_le_mul_of_nonneg_left (hp i hi) h₀.pos.le)
    exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans
      (by rw [← mul_assoc]; exact h₀.size)
  have ht := (h.pay.mono (Subset.refl I) h₀.sub).fee h.pos ⟨0,h₀.zero⟩ hh
  rw [le_div_iff₀ h₀.np,mul_comm,Finset.mul_sum]
  refine (sum_le_sum fun i hi => h₀.inverse (h.adm i hi) (h.gen i hi) (he i hi)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ht h₀.pos.le

theorem bad_pay (h : Trials A₀ res I U V n d) (he : ∀ i ∈ I, U.image (res i) ≠ univ)
    (hp : ∀ i ∈ I, pop (res i) P ≤ Y) (f : ι₀ → ℝ)
    (hf : ∀ i ∈ I, f i ≤ K * (P.card:ℝ)^2 * (pop (res i) P)⁻¹) :
    ∑ i ∈ I, f i ≤ 2 * K^2 * d / n * (P.card:ℝ)^2 := by
  refine (sum_le_sum hf).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (h₀.inverse_sum h he hp)
    (mul_nonneg h₀.pos.le (sq_nonneg _))).trans_eq (by ring)

theorem bad_mass (h : Trials A₀ res I U V n d) (he : ∀ i ∈ I, U.image (res i) ≠ univ)
    (hp : ∀ i ∈ I, pop (res i) P ≤ Y) :
    ∑ i ∈ I, ((Signal.hits (res i) P P).card:ℝ) ≤ 2 * K^2 * d / n * (P.card:ℝ)^2 :=
  h₀.bad_pay h he hp _ fun _ hi => h₀.hits (h.adm _ hi) Subset.rfl Subset.rfl

end Regime


end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}

variable {Δ : ι₀ → Type} [∀ i, AddCommGroup (Δ i)] [∀ i, Fintype (Δ i)]
    {res : ∀ i, ℂ → Δ i} {I : Finset ι₀}

variable {V' U' : Finset ℂ}

variable (h₀ : Regime A₀ P B U V n K Y)

namespace Regime
include h₀

theorem covered (h : Trials A₀ res I U V n d) (he : ∀ i ∈ I, U.image (res i) = univ)
    (hp : ∀ i ∈ I, q (Δ i) ≤ Y) : Good A₀ res I B U n K d := by
  refine ⟨h.adm,h.rough,h₀.large,h.pos,he,?_,h.pay,h₀.sub h₀.zero,h₀.inU,h₀.inB,
    ⟨0,h₀.sub' (h₀.sub h₀.zero)⟩,h₀.smooth,h₀.small⟩
  intro i hi
  have hq := qp (Δ i)
  have hc := hq.le.trans (hp i hi)
  refine (mul_le_mul_of_nonneg_left ((pop_le _ _).trans (hp i hi)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hh := h₀.size.trans (Nat.cast_le.mpr (card_le_card h₀.sub))
  linarith only [hh,le_mul_of_one_le_left hc h₀.cost]

theorem good_error (h : Trials A₀ res I U V n d) (he : ∀ i ∈ I, U.image (res i) = univ)
    (hp : ∀ i ∈ I, q (Δ i) ≤ Y) (hu : U' ⊆ P) (hv : V' ⊆ P) :
    ∑ i ∈ I, discrepancy (res i) U' V' ≤ 8*K^2*d / n * (P.card:ℝ)^2 := by
  have hg := h₀.covered h he hp
  have hk := h₀.pos
  have hd := h.pos
  have hs := hg.tested.lift (fun _ _ => weight_nonneg _) (fun _ hi => sound_phase h.adm hi)
    hg.ne hg.inB h₀.inP
  refine (family_err hs (by positivity) hu hv).trans ?_
  have hsum := h₀.sumset
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum
    (by positivity : (0:ℝ) ≤ 4*(K+1)*d/n)) (Nat.cast_nonneg P.card)).trans ?_
  have ha : K+1 ≤ 2*K := by linarith only [h₀.cost]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 4)) hd)
        (Nat.cast_nonneg n)) (by positivity : (0:ℝ) ≤ K * P.card)) (Nat.cast_nonneg P.card)) ?_
  exact le_of_eq (by ring)

/-- An absolute aggregate error on any rectangle of the point set. -/
theorem congruence_sum (h : Trials A₀ res I U V n d)
    (hp : ∀ i ∈ I, q (Δ i) ≤ Y) (hu : U' ⊆ P) (hv : V' ⊆ P) :
    ∑ i ∈ I, discrepancy (res i) U' V' ≤ 10*K^2*d / n * (P.card:ℝ)^2 := by
  let p i := U.image (res i) = univ
  have hl := h₀.good_error (h.subset (filter_subset p I))
    (fun _ hi => (mem_filter.mp hi).2) (fun _ hi => hp _ (mem_filter.mp hi).1) hu hv
  have hr := h₀.bad_pay (h.subset (filter_subset (fun i => ¬p i) I))
    (fun _ hi => (mem_filter.mp hi).2)
    (fun _ hi => (pop_le _ P).trans (hp _ (mem_filter.mp hi).1))
    (fun i => discrepancy (res i) U' V')
    (fun _ hi => h₀.errors (h.adm _ (mem_filter.mp hi).1) hu hv)
  rw [← sum_filter_add_sum_filter_not I p]
  exact (add_le_add hl hr).trans_eq (by ring)

end Regime


end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

def core (β : ι → ℂ) (M : ι → ℕ) := (sides M).image (form β)

def trim (M : ι → ℕ) (m : ℕ) (i : ι) := M i / m

variable {M' : ι → ℕ}

theorem core_mono (β : ι → ℂ) (h : M' ≤ M) : core β M' ⊆ core β M := by
  refine image_mono _ (show sides M' ⊆ sides M from ?_)
  intro x hx
  refine mem_sides.mpr fun i => ?_
  have hi := mem_sides.mp hx i
  have hm : M' i ≤ M i := h i
  rw [interval,mem_Icc] at hi ⊢
  omega

theorem core_zero (β : ι → ℂ) (M : ι → ℕ) : 0 ∈ core β M :=
  mem_image.mpr ⟨0,zero_sides _,by simp [form]⟩

theorem core_neg (β : ι → ℂ) (M : ι → ℕ) : ∀ x ∈ core β M, -x ∈ core β M := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨-u,mem_sides.mpr fun i => ?_,by simp [form]⟩
  have hi := mem_sides.mp hu i
  simp only [interval,mem_Icc,Pi.neg_apply] at hi ⊢; omega

theorem core_step (β : ι → ℂ) {o : ι} (h : 1 ≤ M o) : β o ∈ core β M := by
  refine mem_image.mpr ⟨Pi.single o (1:ℤ),mem_sides.mpr fun i => ?_,by simp [form_single]⟩
  rw [interval,mem_Icc,Pi.single_apply]
  split <;> subst_vars <;> omega

theorem core_add (β : ι → ℂ) (M M' : ι → ℕ) :
    core β M + core β M' ⊆ core β (M + M') := by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  refine mem_image.mpr ⟨u+v,mem_sides.mpr fun i => ?_,form_add ..⟩
  have hi := mem_sides.mp hu i
  have hj := mem_sides.mp hv i
  simp only [interval,mem_Icc,Pi.add_apply] at hi hj ⊢; omega

theorem core_sum (β : ι → ℂ) (M : ι → ℕ) (n : ℕ) :
    n • core β M ⊆ core β (n • M) := by
  induction n with
  | zero =>
    rw [zero_smul,zero_smul]
    change ({0}:Finset ℂ) ⊆ _
    exact singleton_subset_iff.mpr (core_zero ..)
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul]
    exact (add_subset_add_right ih).trans (core_add ..)

theorem trim_le (M : ι → ℕ) (m : ℕ) : trim M m ≤ M := fun _ => Nat.div_le_self _ _

theorem core_trim (β : ι → ℂ) (M : ι → ℕ) (m : ℕ) (hn : n ≤ m) :
    n • core β (trim M m) ⊆ core β M := by
  refine (core_sum ..).trans (core_mono _ fun i => ?_)
  simp only [Pi.smul_apply,smul_eq_mul,trim]
  exact (Nat.mul_le_mul_right _ hn).trans (Nat.mul_div_le _ _)

theorem card_core (hp : Proper B β M) (hm : M' ≤ M) :
    (core β M').card = (sides M').card := by
  apply card_image_of_injOn
  apply hp.inj.mono
  intro x hx
  refine mem_sides.mpr fun i => ?_
  have hi := mem_sides.mp (show x ∈ sides M' from hx) i
  have h : M' i ≤ M i := hm i
  rw [interval,mem_Icc] at hi ⊢
  omega


end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

variable {M' : ι → ℕ}

theorem sides_vol (M : ι → ℕ) : ((sides M).card:ℝ) = ∏ i, (2*(M i:ℝ)+1) := by
  rw [card_sides]; push_cast; rfl

theorem sides_bound (h : ∀ i, 2*(M i:ℝ)+1 ≤ X * (2*(M' i:ℝ)+1)) :
    ((sides M).card:ℝ) ≤ X ^ Fintype.card ι * ((sides M').card:ℝ) := by
  rw [sides_vol,sides_vol]
  exact (prod_le_prod₀ (s := univ) (fun _ _ => by positivity)
    (fun i _ => h i)).trans_eq (by rw [prod_mul_distrib,prod_const,card_univ])

theorem trim_loss (M : ι → ℕ) (hm : 0 < m) :
    ((sides M).card:ℝ) ≤ (2*(m:ℝ)) ^ Fintype.card ι * ((sides (trim M m)).card:ℝ) := by
  refine sides_bound fun i => ?_
  have ht : M i < m * (trim M m i + 1) := by
    unfold trim
    rw [mul_comm m,← Nat.div_lt_iff_lt_mul hm]
    exact Nat.lt_succ_self _
  have hh : (M i:ℝ)+1 ≤ (m:ℝ) * ((trim M m i:ℝ)+1) := by exact_mod_cast ht
  linarith only [hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg (trim M m i))]

theorem trim_doubling (hp : Proper B β M) (hm : M' ≤ M) :
    ((core β M' + core β M').card:ℝ) ≤ (2:ℝ)^Fintype.card ι * (core β M').card := by
  rw [card_core hp hm]
  refine (Nat.cast_le.mpr (card_le_card (core_add β M' M'))).trans ?_
  refine (Nat.cast_le.mpr card_image_le).trans (sides_bound ?_)
  intro i
  simp only [Pi.add_apply,Nat.cast_add]
  linarith

theorem trim_expand (hp : Proper B β M) (hm : 0 < m) :
    ((B + core β (trim M m)).card:ℝ) ≤ exp (Fintype.card ι / (m:ℝ)) * B.card := by
  have hd : B + core β (trim M m) ⊆ core β (M + trim M m) := by
    rw [← hp.image]
    exact core_add ..
  refine (Nat.cast_le.mpr (card_le_card hd)).trans ((Nat.cast_le.mpr card_image_le).trans ?_)
  rw [← hp.size,div_eq_mul_inv,exp_nat_mul]
  refine sides_bound fun i => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity))
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  have hh : (m:ℝ) * trim M m i ≤ M i := by exact_mod_cast Nat.mul_div_le (M i) m
  simp only [Pi.add_apply,Nat.cast_add]
  field_simp
  linarith only [hh]

theorem trim_smooth (hp : Proper B β M) (hm : 0 < m) (hn : 1 ≤ (n:ℝ))
    (hc : 32*(n:ℝ)^2 * Fintype.card ι ≤ m) :
    Smooth B (core β (trim M m)) n := by
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  let t := (Fintype.card ι:ℝ) / m
  have ht : 32*(n:ℝ)^2*t ≤ 1 := by
    unfold t
    rw [← mul_div_assoc,div_le_iff₀ hmp,one_mul]
    exact hc
  have hp' : 0 ≤ t := by unfold t; positivity
  have hs : t ≤ 1/2 := by
    linarith only [ht, mul_le_mul_of_nonneg_right (by nlinarith : (1:ℝ) ≤ (n:ℝ)^2) hp']
  have he : exp t ≤ 1 + 2*t := by
    refine (exp_bound_div_one_sub_of_interval hp' (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hd := (trim_expand hp hm).trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg B.card))
  unfold Smooth
  linarith only [mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 16*(n:ℝ)^2),
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg B.card)]


end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

def window (β : ι → ℂ) (M : ι → ℕ) (m : ℕ) := core β (trim M m)
def inner (β : ι → ℂ) (M : ι → ℕ) (m : ℕ) := window β (trim M m) m

theorem inner_step {o : ι} (β : ι → ℂ) (hm : 0 < m) (ho : m^2 ≤ M o) :
    β o ∈ inner β M m := by
  apply core_step
  simp only [trim,Nat.le_div_iff_mul_le hm,one_mul]
  exact (sq _).symm.le.trans ho

theorem inner_size (hp : Proper B β M) (hm : 0 < m) :
    (B.card:ℝ) ≤ (2*(m:ℝ))^(2*Fintype.card ι) * (inner β M m).card := by
  unfold inner window
  rw [card_core hp ((trim_le _ _).trans (trim_le _ _)),← hp.size]
  refine (trim_loss M hm).trans ?_
  refine (mul_le_mul_of_nonneg_left (trim_loss (trim M m) hm) (by positivity)).trans_eq ?_
  rw [two_mul (Fintype.card ι),pow_add,mul_assoc]

theorem growth_limit (hs : Small P k) (hk : (k:ℝ) ≤ X) (h : m+n ≤ 33) :
    ((m • P - n • P).card:ℝ) ≤ exp (33*X) * P.card := by
  refine (hs.growth m n).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))
  exact mul_le_mul (by exact_mod_cast h) hk (by positivity) (by norm_num)

theorem trim_regime (a : Chart P ι) (hs : Small P k)
    (hk : (k:ℝ) ≤ X) (hr : (Fintype.card ι:ℝ) ≤ X) (ha : ∀ t ∈ P, t ∈ A₀)
    (hm : 0 < m) (hn : 1 ≤ (n:ℝ)) (hnm : 3*n ≤ m)
    (hc : 32*(n:ℝ)^2 * Fintype.card ι ≤ m)
    (hy : (2*(m:ℝ))^(2*Fintype.card ι) * (2*exp (33*X)*Y) ≤ a.U.card) :
    Regime A₀ P a.U (window a.β a.M m) (inner a.β a.M m) n (exp (33*X)) Y := by
  have hx := (Nat.cast_nonneg _).trans hk
  have h₀ : window a.β a.M m ⊆ a.U := (core_mono _ (trim_le _ _)).trans a.proper.image.subset
  have h₁ := a.inside
  refine ⟨hn,one_le_exp_iff.mpr (by positivity),ha,?_,hs.nonempty,core_zero ..,core_neg _ _,
    core_mono _ (trim_le _ _),h₀,core_trim _ _ m hnm,?_,trim_smooth a.proper hm hn hc,
    ?_,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp (h₁ ht)
    exact A₀.sub_mem (in_sumset ha hx) (in_sumset ha hy)
  · exact le_of_mul_le_mul_left (hy.trans (inner_size a.proper hm)) (by positivity)
  · refine (trim_doubling a.proper (trim_le _ m)).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have he : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
    refine (pow_le_pow_left₀ (by norm_num) he _).trans ?_
    rw [← exp_nat_mul,exp_le_exp]
    linarith only [hx,hr]
  · simpa only [two_smul,zero_smul,sub_zero] using growth_limit hs hk (m := 2) (n := 0) (by decide)
  · rw [sub_add_eq_add_sub]
    simpa only [two_smul,one_smul] using growth_limit hs hk (m := 2) (n := 1) (by decide)
  · refine (Nat.cast_le.mpr (card_le_card (add_subset_add_left (s := P) (h₀.trans h₁)))).trans ?_
    rw [← add_sub_assoc,← succ_nsmul']
    exact growth_limit hs hk (by decide)
  · refine (Nat.cast_le.mpr (card_le_card (sub_subset_sub_left (s := P)
      (nsmul_subset_nsmul_left (n := 4) h₁)))).trans ?_
    rw [nsmul_sub,← mul_nsmul,sub_sub_eq_add_sub,← succ_nsmul']
    exact growth_limit hs hk (by decide)


end Signal
end Erdos89.Rotation

end
