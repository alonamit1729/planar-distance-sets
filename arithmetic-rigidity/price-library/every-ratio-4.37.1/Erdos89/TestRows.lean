module

public import Erdos89.FamilyError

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

variable {H₀ : Finset Γ}

theorem saturated (h₀ : 0 ∈ H₀) (hs : ∀ x ∈ H₀, -x ∈ H₀)
    (he : AddSubgroup.closure (H₀ : Set Γ) = ⊤)
    (hn : (n+1) • H₀ ⊆ n • H₀) : n • H₀ = univ := by
  rw [succ_nsmul] at hn
  apply eq_univ_of_forall
  intro x
  have hx : x ∈ AddSubgroup.closure (H₀ : Set Γ) := he.symm ▸ AddSubgroup.mem_top _
  have ht : ∀ y ∈ n • H₀, y+x ∈ n • H₀ ∧ y+(-x) ∈ n • H₀ := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      exact fun y hy => ⟨hn (add_mem_add hy hx), hn (add_mem_add hy (hs x hx))⟩
    | zero => simp
    | add a b _ _ ha hb =>
      intro y hy
      rw [← add_assoc,neg_add,← add_assoc]
      exact ⟨(hb _ (ha _ hy).1).1,(hb _ (ha _ hy).2).2⟩
    | neg a _ ha => simp only [neg_neg]; exact fun y hy => (ha _ hy).symm
  have hz : (0:Γ) ∈ n • H₀ :=
    Finset.nsmul_subset_nsmul_right h₀ (Nat.zero_le n) (by simp)
  simpa using (ht _ hz).1

theorem grows_three (h₀ : 0 ∈ H₀) (hs : ∀ x ∈ H₀, -x ∈ H₀)
    (he : AddSubgroup.closure (H₀ : Set Γ) = ⊤)
    (hn : (n+3) • H₀ ≠ univ) :
    (n • H₀).card + H₀.card ≤ ((n+3) • H₀).card := by
  have htt : ¬ ((n+2) • H₀ ⊆ (n+1) • H₀) := by
    intro ht
    have hu := saturated h₀ hs he ht
    apply hn
    exact eq_univ_of_forall fun x => nsmul_subset_nsmul_right h₀
      (show n+1 ≤ n+3 by omega) (by rw [hu]; exact mem_univ x)
  obtain ⟨x,hx,hx'⟩ := not_subset.mp htt
  have hd : Disjoint (n • H₀) (x +ᵥ H₀) := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨z,hz,rfl⟩ := mem_vadd_finset.mp hy'
    apply hx'
    rw [succ_nsmul]
    simpa only [vadd_eq_add,add_neg_cancel_right] using add_mem_add hy (hs _ hz)
  rw [← card_vadd_finset x H₀,← card_union_of_disjoint hd]
  apply card_le_card
  apply union_subset (nsmul_subset_nsmul_right h₀ (by omega))
  rw [show n+3 = (n+2)+1 from rfl,succ_nsmul]
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_vadd_finset.mp hy
  exact add_mem_add hx hz

theorem grows (h₀ : 0 ∈ H₀) (hs : ∀ x ∈ H₀, -x ∈ H₀)
    (he : AddSubgroup.closure (H₀ : Set Γ) = ⊤)
    (hn : (3*n) • H₀ ≠ univ) :
    n * H₀.card ≤ ((3*n) • H₀).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ] at hn ⊢
    rw [Nat.succ_mul]
    have hn' : (3*n) • H₀ ≠ univ := by
      intro h
      exact hn (eq_univ_of_forall fun x =>
        nsmul_subset_nsmul_right h₀ (show 3*n ≤ 3*n+3 by omega)
          (by rw [h]; exact mem_univ x))
    exact (Nat.add_le_add_right (ih hn') _).trans (grows_three h₀ hs he hn)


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

def Rough (Γ : Type) [Fintype Γ] (n : ℕ) :=
  ∀ m : ℕ, m ∣ Fintype.card Γ → 1 < m → n ≤ m

theorem Rough.small (hr : Rough Γ n) {H : Finset Γ}
    (he : AddSubgroup.closure (H : Set Γ) ≠ ⊤) : n * H.card ≤ Fintype.card Γ := by
  let L := AddSubgroup.closure (H : Set Γ)
  have hd : L.index ∣ Fintype.card Γ := by simpa using L.index_dvd_card
  have hn := hr _ hd (Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨(Nat.pos_of_dvd_of_pos hd Fintype.card_pos).ne', mt AddSubgroup.index_eq_one.mp he⟩)
  let f : ↥H → L := fun x => ⟨x.val, AddSubgroup.subset_closure x.property⟩
  have hi : H.card ≤ Nat.card L := by
    have h := Nat.card_le_card_of_injective f
      (fun a b h' => Subtype.ext (congrArg (fun x : L => x.val) h'))
    simpa using h
  have hm := L.index_mul_card
  rw [Nat.card_eq_fintype_card (α := Γ)] at hm
  exact (Nat.mul_le_mul hn hi).trans_eq hm

def arc (ψ : AddChar Γ ℂ) (δ : ℝ) := univ.filter fun x => ‖ψ x - 1‖ ≤ δ

theorem arc_mem {x : Γ} : x ∈ arc ψ δ ↔ ‖ψ x - 1‖ ≤ δ := by simp [arc]

theorem arc_zero (ψ : AddChar Γ ℂ) (hd : 0 ≤ δ) : (0:Γ) ∈ arc ψ δ := by
  simpa [arc,AddChar.map_zero_eq_one]

theorem arc_neg (ψ : AddChar Γ ℂ) (δ : ℝ) : ∀ x ∈ arc ψ δ, -x ∈ arc ψ δ := by
  intro x hx
  rw [arc_mem,AddChar.map_neg_eq_conj,← map_one (conj : ℂ →+* ℂ),← map_sub,Complex.norm_conj]
  exact arc_mem.mp hx

theorem arc_sub (ψ : AddChar Γ ℂ) (x y : Γ) :
    ‖ψ (x-y) - 1‖ = ‖ψ x - ψ y‖ := by
  rw [← one_mul ‖_‖,← ψ.norm_apply y,← norm_mul,mul_sub,
    ← AddChar.map_add_eq_mul,add_sub_cancel,mul_one]

theorem arc_sum (ψ : AddChar Γ ℂ) (δ : ℝ) (m : ℕ) :
    ∀ x ∈ m • arc ψ δ, ‖ψ x-1‖ ≤ m * δ := by
  induction m with
  | zero => simp [AddChar.map_zero_eq_one]
  | succ m ih =>
    rw [succ_nsmul]
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    refine (norm_sub_le_norm_sub_add_norm_sub _ (ψ b) _).trans ?_
    rw [← arc_sub,add_sub_cancel_right,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih a ha) (arc_mem.mp hb)

theorem arc_proper (hp : ψ ≠ 1) (hm : m * δ < 1) : m • arc ψ δ ≠ univ := by
  intro he
  have ho := AddChar.sum_eq_zero_of_ne_one hp
  have hl := arc_sum ψ δ m
  rw [he] at hl
  have hs := (norm_sum_le univ (fun x => ψ x - 1)).trans (sum_le_card_nsmul _ _ _ hl)
  simp [sum_sub_distrib,ho,nsmul_eq_mul] at hs
  exact (not_lt_of_ge hs) (mul_lt_of_lt_one_right (by positivity) hm)

theorem arc_size (hr : Rough Γ n) (hp : ψ ≠ 1) (hd : 0 ≤ δ) (hm : 3 * n * δ < 1) :
    n * (arc ψ δ).card ≤ Fintype.card Γ := by
  by_cases he : AddSubgroup.closure (arc ψ δ : Set Γ) = ⊤
  · exact (grows (arc_zero _ hd) (arc_neg _ _) he
      (arc_proper hp (by push_cast; exact hm))).trans (card_le_univ _)
  exact hr.small he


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

def pop {α : Type} (r : ℂ → α) (V : Finset ℂ) : ℝ := (V.image r).card

theorem pop_nonneg (r : ℂ → α) (V : Finset ℂ) : 0 ≤ pop r V := Nat.cast_nonneg _

theorem pop_pos (r : ℂ → α) (hv : V.Nonempty) : 0 < pop r V :=
  Nat.cast_pos.mpr (card_pos.mpr (hv.image _))

theorem pop_le (r : ℂ → Γ) (V : Finset ℂ) : pop r V ≤ q Γ :=
  Nat.cast_le.mpr (card_le_univ _)

theorem pop_surj (hs : V.image r₀ = univ) : pop r₀ V = q Γ := by
  simp only [pop,hs,card_univ,q]

theorem pop_mono (r : ℂ → α) (hs : U ⊆ V) : pop r U ≤ pop r V :=
  Nat.cast_le.mpr (card_le_card (image_mono _ hs))

theorem pop_mul (ha : Admits A₀ r₀) (hu : ∀ x ∈ U, x ∈ A₀)
    (hv : ∀ x ∈ V, x ∈ A₀) (hs : B ⊆ U) (he : ∀ x ∈ B, ∀ y ∈ B, r₀ x = r₀ y) :
    (B.card:ℝ) * pop r₀ V ≤ (U+V).card := by
  obtain ⟨W,hw,hi,hf⟩ := exists_subset_injOn_image_eq_of_surjOn (f := r₀) (V : Set ℂ) (V.image r₀)
    (by rw [coe_image]; exact Set.surjOn_image ..)
  have hj : (B+W).card = B.card * W.card := by
    apply card_add_iff.mpr
    rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨z,t⟩ ⟨hz,ht⟩ (h : x+y=z+t)
    have hl : r₀ x + r₀ y = r₀ z + r₀ t := by
      rw [← ha _ (hu _ (hs hx)) _ (hv _ (hw hy)),h,
        ha _ (hu _ (hs hz)) _ (hv _ (hw ht))]
    rw [he _ hx _ hz] at hl
    have hy' := hi hy ht (add_left_cancel hl)
    exact Prod.ext (add_right_cancel (h.trans (congrArg (z+·) hy'.symm))) hy'
  unfold pop
  rw [← hf,card_image_of_injOn hi,← Nat.cast_mul,← hj]
  exact Nat.cast_le.mpr (card_le_card (add_subset_add hs hw))

theorem pop_upper (ha : Admits A₀ r₀) (hu : ∀ x ∈ U, x ∈ A₀)
    (hv : ∀ x ∈ V, x ∈ A₀) (hn : U.Nonempty)
    (hc : ((U+V).card:ℝ) ≤ C * U.card) :
    pop r₀ V ≤ C * pop r₀ U := by
  have hp := pop_pos r₀ hn
  obtain ⟨B,hb,hh,he⟩ := popular_fiber (f := r₀) (J := U.image r₀)
    (fun x hx => mem_image_of_mem _ hx) hp le_rfl
    (by positivity : (0:ℝ) ≤ U.card/pop r₀ U) (div_mul_cancel₀ _ hp.ne').le
  have hw := (mul_le_mul_of_nonneg_right hh (pop_nonneg r₀ V)).trans
    ((pop_mul ha hu hv hb he).trans hc)
  rw [div_mul_eq_mul_div,div_le_iff₀ hp] at hw
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hn) : (0:ℝ) < U.card)
  exact hw.trans_eq (by ring)

theorem pair_count (V U : Finset ℂ) (p : ℂ → ℂ → Prop) [DecidableRel p] :
    (((V ×ˢ U).filter fun z => p z.1 z.2).card:ℝ) =
      ∑ y ∈ U, ((V.filter fun x => p x y).card:ℝ) := by
  rw [← sum_boole,sum_product,sum_comm]
  simp only [sum_boole]

theorem hits_upper (ha : Admits A₀ r₀) (hu : ∀ x ∈ U, x ∈ A₀)
    (hv : ∀ x ∈ V, x ∈ A₀) (hs : B ⊆ U) (P : Finset ℂ) :
    ((hits r₀ B P).card:ℝ) * pop r₀ V ≤ P.card * ((U+V).card:ℝ) := by
  unfold hits
  rw [pair_count B P (fun x y => r₀ x = r₀ y),Finset.sum_mul,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y _ => pop_mul ha hu hv ((filter_subset _ B).trans hs) ?_
  exact fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm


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

def near (Ξ : ℂ → ℂ) (B : Finset ℂ) (δ : ℝ) :=
  (B ×ˢ B).filter fun z => ‖Ξ z.1 - Ξ z.2‖ ≤ δ

theorem arc_fiber (ha : Admits A₀ r₀) (hb : ∀ x ∈ B, x ∈ A₀)
    (he : B.image r₀ = univ) (hr : Rough Γ n)
    (hp : ψ ≠ 1) (hd : 0 ≤ δ) (hm : 3*n*δ < 1) (y : ℂ) :
    (n:ℝ) * (B.filter fun x => ‖tone r₀ ψ x - tone r₀ ψ y‖ ≤ δ).card ≤
      (B+B).card := by
  let L := B.filter fun x => ‖tone r₀ ψ x - tone r₀ ψ y‖ ≤ δ
  have hq := qp Γ
  have h : (L.card:ℝ) ≤ ((arc ψ δ).card:ℝ) * ((B+B).card / q Γ) := by
    refine count_by (f := fun x => r₀ x - r₀ y) (I := arc ψ δ) ?_ le_rfl (by positivity) ?_
    · intro x hx
      rw [arc_mem,arc_sub]
      exact (mem_filter.mp hx).2
    intro U hu hi
    rw [le_div_iff₀ hq,← pop_surj he]
    exact pop_mul ha hb hb (hu.trans (filter_subset ..))
      fun x hx z hz => sub_left_inj.mp (hi _ hx _ hz)
  have ht : (n:ℝ) * (arc ψ δ).card ≤ q Γ := by
    unfold q; exact_mod_cast arc_size hr hp hd hm
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq (mul_div_cancel₀ _ hq.ne')

theorem near_le (ha : Admits A₀ r₀) (hb : ∀ x ∈ B, x ∈ A₀)
    (he : B.image r₀ = univ) (hr : Rough Γ n)
    (hp : ψ ≠ 1) (hd : 0 ≤ δ) (hm : 3*n*δ < 1) :
    (n:ℝ) * (near (tone r₀ ψ) B δ).card ≤ B.card * ((B+B).card:ℝ) := by
  unfold near
  rw [pair_count B B (fun x y => ‖tone r₀ ψ x - tone r₀ ψ y‖ ≤ δ),Finset.mul_sum,
    ← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun y _ => arc_fiber ha hb he hr hp hd hm y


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

theorem sum_boundary (h : Phase A₀ Ξ) (hu : U ⊆ V) :
    ‖(∑ x ∈ V, Ξ x) - ∑ x ∈ U, Ξ x‖ ≤ (V.card:ℝ) - U.card := by
  rw [← eq_sub_of_add_eq (sum_sdiff (f := Ξ) hu)]
  refine (norm_sum_le ..).trans_eq ?_
  simp [h.unit,card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)]

theorem phase_move (h : Phase A₀ Ξ) (hb : ∀ x ∈ B, x ∈ A₀) (hu : 0 ∈ U)
    (hy : y ∈ U) (hy' : y ∈ A₀) :
    ‖Ξ y - 1‖ * ‖∑ x ∈ B, Ξ x‖ ≤ 2 * (((B+U).card:ℝ) - B.card) := by
  have h₀ : B ⊆ B+U := fun x hx => by simpa using add_mem_add hx hu
  let T := B.image (fun x => y+x)
  have hi : Set.InjOn (fun x => y+x) (B : Set ℂ) := fun _ _ _ _ h => add_left_cancel h
  have ht : T ⊆ B+U :=
    image_subset_iff.mpr fun x hx => by rw [add_comm B]; exact Finset.add_mem_add hy hx
  have hm : Ξ y * (∑ x ∈ B, Ξ x) = ∑ x ∈ T, Ξ x := by
    rw [Finset.mul_sum,sum_image hi]
    exact sum_congr rfl fun x hx => (h.add y hy' x (hb x hx)).symm
  rw [← norm_mul,sub_mul,hm,one_mul,two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ x ∈ B+U, Ξ x) _).trans ?_
  rw [norm_sub_rev (∑ x ∈ T, _)]
  refine add_le_add ?_ (sum_boundary h h₀)
  simpa only [T,card_image_of_injOn hi] using sum_boundary h ht

theorem close_motion (h : Phase A₀ Ξ) (h' : Phase A₀ Ψ)
    (hb : ∀ x ∈ B, x ∈ A₀) (hu : 0 ∈ U) (hy : y ∈ U) (hy' : y ∈ A₀) :
    ‖Ξ y - Ψ y‖ * ‖corr B Ξ Ψ‖ ≤ 2 * (((B+U).card:ℝ) - B.card) := by
  have he : ‖Ξ y - Ψ y‖ = ‖Ξ y * conj (Ψ y) - 1‖ := by
    rw [← mul_one ‖_‖,← h'.unit y,← Complex.norm_conj (Ψ y),← norm_mul,sub_mul,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,h'.unit,one_pow,Complex.ofReal_one]
  rw [he]
  exact phase_move (h.pairs h') hb hu hy hy'

def Smooth (B U : Finset ℂ) (n : ℕ) :=
  16*(n:ℝ)^2 * (((B+U).card:ℝ) - B.card) ≤ B.card

theorem Smooth.compare (hs : Smooth B U n) (hn : 1 ≤ (n:ℝ)) :
    ((B+U).card:ℝ) ≤ 2 * B.card := by
  unfold Smooth at hs
  by_cases hh : (B.card:ℝ) ≤ (B+U).card
  · have h : (1:ℝ) ≤ 16*(n:ℝ)^2 := by nlinarith
    linarith only [hs, le_mul_of_one_le_left (sub_nonneg.mpr hh) h]
  linarith only [hh,Nat.cast_nonneg (α := ℝ) B.card]

theorem close_on (hs : Smooth B U n) (hn : 1 ≤ (n:ℝ))
    (hb : ∀ x ∈ B, x ∈ A₀) (hb' : B.Nonempty)
    (hu : 0 ∈ U) (hu' : ∀ x ∈ U, x ∈ A₀)
    (h : Phase A₀ Ξ) (h' : Phase A₀ Ψ)
    (hc : 1 ≤ n * overlap B Ξ Ψ) (hy : y ∈ U) :
    ‖Ξ y - Ψ y‖ ≤ 1 / (8*n) := by
  have hp : (0:ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr hb')
  have ht : (0:ℝ) < n := by linarith
  unfold overlap at hc
  rw [← mul_div_assoc,le_div_iff₀ hp,one_mul] at hc
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  unfold Smooth at hs
  linarith only [hs,mul_le_mul_of_nonneg_left
    (close_motion h h' hb hu hy (hu' _ hy)) (by positivity : (0:ℝ) ≤ 8*(n:ℝ)^2),
    mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ ‖Ξ y - Ψ y‖ * (8*n))]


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

def off {α : Type} (r : ℂ → α) (U : Finset ℂ) :=
  (hits r U U).filter fun z => z.1 ≠ z.2

def Chips (r : ∀ i, ℂ → Δ i) (I : Finset ι₀) (U : Finset ℂ) (d : ℝ) :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ((I.filter fun i => r i x = r i y).card:ℝ) ≤ d

theorem Chips.mono (h : Chips res I U d) {I' : Finset ι₀} (hi : I' ⊆ I)
    (hv : V ⊆ U) : Chips res I' V d := by
  intro x hx y hy he
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hi))).trans
    (h _ (hv hx) _ (hv hy) he)

theorem off_diag (r : ℂ → α) (U : Finset ℂ) :
    ((hits r U U).card:ℝ) = (off r U).card + (U.card:ℝ) := by
  have he : ((hits r U U).filter fun z => z.1 = z.2) = U.diag := by
    ext ⟨x,y⟩
    simp only [hits,mem_filter,mem_product,mem_diag]
    grind
  have h := card_filter_add_card_filter_not (s := hits r U U) (fun z => z.1 = z.2)
  rw [he,diag_card,add_comm] at h
  exact_mod_cast h.symm

theorem pay_off (r : ℂ → α) (hu : U.Nonempty)
    (hp : 2 * pop r U ≤ U.card) :
    (pop r U)⁻¹ ≤ 2 * (off r U).card / (U.card:ℝ)^2 := by
  have hm : (U.card:ℝ)^2 ≤ pop r U * (hits r U U).card := by
    unfold pop hits
    exact_mod_cast comparisons_cs (S := U) (B := U.image r) (f := r)
      (fun _ h => mem_image_of_mem _ h)
  rw [off_diag] at hm
  rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (card_pos.mpr hu)) _),inv_mul_le_iff₀ (pop_pos r hu)]
  linarith only [hm,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg U.card)]

theorem Chips.total (h : Chips res I U d) (hd : 0 ≤ d)
    (he : ∀ i ∈ I, off (res i) U ⊆ E) :
    ∑ i ∈ I, ((off (res i) U).card:ℝ) ≤ E.card * d := by
  have hb : ∀ i ∈ I, off (res i) U = E.filter fun z => z ∈ off (res i) U := by
    exact fun i hi => (filter_mem_eq_inter ..).trans (inter_eq_right.mpr (he _ hi)) |>.symm
  rw [sum_congr rfl (fun i hi => congrArg (fun W : Finset Segment => (W.card:ℝ)) (hb i hi)),← nsmul_eq_mul,← sum_const]
  simp_rw [← sum_boole (fun z => z ∈ off _ U) E]
  rw [sum_comm]
  simp_rw [sum_boole]
  refine sum_le_sum fun z _ => ?_
  by_cases hh : z.1 ∈ U ∧ z.2 ∈ U ∧ z.1 ≠ z.2
  · refine (Nat.cast_le.mpr (card_le_card ?_)).trans (h _ hh.1 _ hh.2.1 hh.2.2)
    simp only [off,hits,subset_iff,mem_filter,mem_product]; tauto
  have hz : (I.filter fun i => z ∈ off (res i) U) = ∅ := by
    ext i; simp only [off,hits,mem_filter,mem_product,notMem_empty]; tauto
  simpa [hz] using hd

theorem Chips.pay (h : Chips res I U d) (hd : 0 ≤ d) (hu : U.Nonempty)
    (hp : ∀ i ∈ I, 2 * pop (res i) U ≤ U.card)
    (he : ∀ i ∈ I, off (res i) U ⊆ E) :
    ∑ i ∈ I, (pop (res i) U)⁻¹ ≤ 2 * (E.card:ℝ) * d / (U.card:ℝ)^2 := by
  refine (sum_le_sum fun i hi => pay_off _ hu (hp _ hi)).trans ?_
  rw [← Finset.sum_div,← Finset.mul_sum,mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.total hd he) (by norm_num))
    (by positivity)

theorem Chips.fee (h : Chips res I U d) (hd : 0 ≤ d) (hu : U.Nonempty)
    (hp : ∀ i ∈ I, 2 * pop (res i) U ≤ U.card) :
    ∑ i ∈ I, (pop (res i) U)⁻¹ ≤ 2*d := by
  refine (h.pay hd hu hp (E := U ×ˢ U) fun i _ =>
    (filter_subset ..).trans (filter_subset ..)).trans ?_
  rw [card_product,Nat.cast_mul]
  apply div_le_of_le_mul₀ (by positivity) (by positivity)
  exact le_of_eq (by ring)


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

def Fourth (r : ℂ → Γ) (B : Finset ℂ) (Ξ : ℂ → ℂ) :=
  ∑ ψ ∈ active Γ, (q Γ)⁻¹ * overlap B Ξ (tone r ψ)^4

def Close (r : ℂ → Γ) (B : Finset ℂ) (Ξ : ℂ → ℂ) (n : ℕ) :=
  ∃ ψ ∈ active Γ, 1 ≤ n * overlap B Ξ (tone r ψ)

theorem second_small (h : Phase A₀ Ξ) (ha : Admits A₀ r₀)
    (hb : ∀ x ∈ B, x ∈ A₀) (hu : ∀ x ∈ U, x ∈ A₀)
    (he : U.image r₀ = univ) (hs : Smooth B U n) (hn : 1 ≤ (n:ℝ)) :
    ∑ ψ ∈ active Γ, (q Γ)⁻¹ * overlap B Ξ (tone r₀ ψ)^2 ≤
      2 * (pop r₀ U)⁻¹ := by
  have ht := hits_upper ha hb hu (show B ⊆ B from Subset.rfl) B
  have hp : 0 < pop r₀ U := (pop_surj he).symm ▸ qp Γ
  refine (overlap_energy h _ _).trans (div_le_of_le_mul₀ (by positivity) (by positivity) ?_)
  apply le_of_mul_le_mul_right _ hp
  refine ht.trans ((mul_le_mul_of_nonneg_left (hs.compare hn) (Nat.cast_nonneg B.card)).trans_eq ?_)
  field_simp

theorem fourth_small (h : Phase A₀ Ξ) (ha : Admits A₀ r₀)
    (hb : ∀ x ∈ B, x ∈ A₀) (hu : ∀ x ∈ U, x ∈ A₀)
    (he : U.image r₀ = univ) (hs : Smooth B U n) (hn : 1 ≤ (n:ℝ)) :
    Fourth r₀ B Ξ ≤ 2 * (pop r₀ U)⁻¹ := by
  refine le_trans ?_ (second_small h ha hb hu he hs hn)
  exact sum_le_sum fun ψ _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (overlap_nonneg ..) (overlap_le h (ha.phase ψ) B) (by norm_num))
    (inv_nonneg.mpr (qp _).le)

theorem fourth_far (h : Phase A₀ Ξ) (ha : Admits A₀ r₀)
    (hb : ∀ x ∈ B, x ∈ A₀) (hu : ∀ x ∈ U, x ∈ A₀)
    (he : U.image r₀ = univ) (hs : Smooth B U n) (hn : 1 ≤ (n:ℝ))
    (hf : ¬ Close r₀ B Ξ n) :
    (n:ℝ) * Fourth r₀ B Ξ ≤ 2 * (pop r₀ U)⁻¹ := by
  refine le_trans ?_ (second_small h ha hb hu he hs hn)
  unfold Fourth
  rw [Finset.mul_sum]
  refine sum_le_sum fun ψ hψ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (qp _).le)
  have hh : (n:ℝ)*overlap B Ξ (tone r₀ ψ) ≤ 1 := le_of_not_ge (fun t => hf ⟨ψ,hψ,t⟩)
  rw [show (4:ℕ) = 1 + 3 from rfl,pow_add,pow_one,← mul_assoc]
  exact (mul_le_of_le_one_left (pow_nonneg (overlap_nonneg ..) _) hh).trans
    (pow_le_pow_of_le_one (overlap_nonneg ..) (overlap_le h (ha.phase ψ) B) (by norm_num))

theorem Close.off_near (h : Phase A₀ Ξ) (ha : Admits A₀ r₀)
    (hb : ∀ x ∈ B, x ∈ A₀) (hb' : B.Nonempty)
    (hz : 0 ∈ U) (hu : ∀ x ∈ U, x ∈ A₀)
    (hs : Smooth B U n) (hn : 1 ≤ (n:ℝ)) (hc : Close r₀ B Ξ n) :
    off r₀ U ⊆ near Ξ U (1 / (4*n)) := by
  obtain ⟨ψ,_,hψ⟩ := hc
  rintro ⟨x,y⟩ hxy
  obtain ⟨hh,hxy'⟩ := mem_filter.mp (mem_filter.mp hxy).1
  obtain ⟨hx,hy⟩ := mem_product.mp hh
  refine mem_filter.mpr ⟨hh,?_⟩
  have hc' {z} (hz' : z ∈ U) := close_on hs hn hb hb' hz hu h (ha.phase ψ) hψ hz'
  change x ∈ U at hx
  change y ∈ U at hy
  change ‖Ξ x - Ξ y‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (tone r₀ ψ x) _).trans ?_
  have he : tone r₀ ψ x = tone r₀ ψ y := congrArg ψ hxy'
  rw [norm_sub_rev (tone _ _ x)]
  have ht := hc' hy
  rw [← he] at ht
  exact (add_le_add (hc' hx) ht).trans_eq (by ring)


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

structure Good (A : AddSubgroup ℂ) (r : ∀ i, ℂ → Δ i) (I : Finset ι₀)
    (B U : Finset ℂ) (n : ℕ) (K d : ℝ) : Prop where
  adm : ∀ i ∈ I, Admits A (r i)
  rough : ∀ i ∈ I, Rough (Δ i) n
  large : 1 ≤ (n:ℝ)
  pos : 0 ≤ d
  full : ∀ i ∈ I, U.image (r i) = univ
  many : ∀ i ∈ I, 2 * pop (r i) U ≤ U.card
  pay : Chips r I U d
  zero : 0 ∈ U
  inU : ∀ x ∈ U, x ∈ A
  inB : ∀ x ∈ B, x ∈ A
  ne : B.Nonempty
  smooth : Smooth B U n
  small : ((U+U).card:ℝ) ≤ K * U.card

variable {z₀ : Σ i, AddChar (Δ i) ℂ}

theorem Good.close (h : Good A₀ res I B U n K d)
    (hz : z₀ ∈ Family Δ I) {J : Finset ι₀} (hj : J ⊆ I)
    (hc : ∀ i ∈ J, Close (res i) B (sound res z₀) n) :
    (n:ℝ) * (∑ i ∈ J, Fourth (res i) B (sound res z₀)) ≤ 4*K*d := by
  have hφ := sound_phase h.adm hz
  have hu : U.Nonempty := ⟨0,h.zero⟩
  have hn : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one h.large
  let E := near (sound res z₀) U (1 / (4*n))
  have hp := (h.pay.mono hj (Subset.refl U)).pay h.pos hu (fun _ hi => h.many _ (hj hi))
    (E := E) fun i hi => Close.off_near hφ (h.adm i (hj hi)) h.inB h.ne h.zero h.inU
      h.smooth h.large (hc i hi)
  obtain ⟨hi,hψ⟩ := mem_sigma.mp hz
  have he : (n:ℝ) * E.card ≤ U.card * ((U+U).card:ℝ) :=
    near_le (h.adm _ hi) h.inU (h.full _ hi) (h.rough _ hi) (mem_erase.mp hψ).1
      (by positivity) (by rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]; linarith)
  have he' : (n:ℝ)*E.card ≤ K*(U.card:ℝ)^2 :=
    (he.trans (mul_le_mul_of_nonneg_left h.small (Nat.cast_nonneg U.card))).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i hi =>
    fourth_small hφ (h.adm i (hj hi)) h.inB h.inU (h.full _ (hj hi)) h.smooth h.large) hn.le).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2))
    hn.le).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (card_pos.mpr hu)) _)]
  linarith only [mul_le_mul_of_nonneg_right he' h.pos]

theorem Good.tested (h : Good A₀ res I B U n K d) :
    Tested B (Family Δ I) weight (sound res) 4 (4*(K+1)*d / n) := by
  intro z hz
  have hn := lt_of_lt_of_le zero_lt_one h.large
  have hφ := sound_phase h.adm hz
  have hfee := h.pay.fee h.pos ⟨0,h.zero⟩ h.many
  let f i := Fourth (res i) B (sound res z)
  let p i := Close (res i) B (sound res z) n
  have hfar : (n:ℝ) * (∑ i ∈ I with ¬ p i, f i) ≤ 4*d := by
    rw [Finset.mul_sum]
    refine (sum_le_sum fun i hi => fourth_far hφ (h.adm _ (mem_filter.mp hi).1) h.inB h.inU
      (h.full _ (mem_filter.mp hi).1) h.smooth h.large (mem_filter.mp hi).2).trans ?_
    rw [← Finset.mul_sum]
    have hle := sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => ¬p i) I)
      (f := fun i => (pop (res i) U)⁻¹) (fun _ _ _ => inv_nonneg.mpr (pop_nonneg ..))
    linarith only [hle.trans hfee]
  have hclose := h.close hz (filter_subset p I) (fun _ hi => (mem_filter.mp hi).2)
  unfold Family
  rw [sum_sigma]
  change ∑ i ∈ I, f i ≤ _
  rw [le_div_iff₀ hn,mul_comm,← sum_filter_add_sum_filter_not I p,mul_add]
  linarith only [hfar,show (n:ℝ) * (∑ i ∈ I with p i, f i) ≤ 4*K*d from hclose]


end Signal
end Erdos89.Rotation

end
