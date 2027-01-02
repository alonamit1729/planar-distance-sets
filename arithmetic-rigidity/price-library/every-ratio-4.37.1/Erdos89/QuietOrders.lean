module

public import Erdos89.ShortList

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

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial
set_option maxHeartbeats 1000000
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : Conditions P F θ}

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

open Erdos89.Classes
variable {axes : Place F.K → Pair P F} {v₁ : ℝ}

theorem same_label {α : Type*} [DecidableEq α] (f : ℂ → α)
    (hu : Small.PairUpper P E w₁ r₁) (hb : B ⊆ P)
    (he : D ⊆ E) (hd : D ⊆ B ×ˢ B) (hh : ∀ s ∈ D, f s.1 = f s.2)
    (hc : ∀ A ⊆ B, (∀ x ∈ A, ∀ y ∈ A, f x = f y) → (A.card:ℝ) ≤ K)
    (hk : P.card/r₁ ≤ K) :
    (D.card:ℝ) ≤ 2*w₁*P.card*K := by
  have hw := hu.weight
  have hr := hu.positive
  have hk' : 0 ≤ K := le_trans (by positivity) hk
  have hd' : Set.MapsTo (fun s : Segment => f s.1) D (B.image f) :=
    fun s hs => mem_image_of_mem _ (mem_product.mp (hd hs)).1
  have hb' : Set.MapsTo f B (B.image f) := fun x hx => mem_image_of_mem _ hx
  have hi (i : α) :
      (((D.filter fun s => f s.1 = i).card:ℝ)) ≤
        2*w₁*((B.filter fun x => f x = i).card:ℝ)*K := by
    let A := B.filter fun x => f x = i
    have hA := filter_subset (fun x => f x = i) B
    have ha : (A.card:ℝ) ≤ K := hc _ hA (fun _ hx _ hy =>
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    refine (hu.square A (hA.trans hb) _ ((filter_subset _ _).trans he) ?_).trans ?_
    · intro s hs
      obtain ⟨h,hi'⟩ := mem_filter.mp hs
      obtain ⟨h₁,h₂⟩ := mem_product.mp (hd h)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨h₁,hi'⟩,mem_filter.mpr ⟨h₂,(hh _ h).symm.trans hi'⟩⟩
    · linarith [mul_le_mul_of_nonneg_left (add_le_add ha hk)
        (show 0 ≤ w₁*A.card by positivity)]
  have hs := sum_le_sum (s:=B.image f) (fun i _ => hi i)
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise hd',← sum_mul,← mul_sum,
    ← Nat.cast_sum,← card_eq_sum_card_fiberwise hb'] at hs
  exact hs.trans (by gcongr)

theorem assigned (h : JointCap B axes id Aₛ M₀ Z) (he : D ⊆ E) (hd : D ⊆ B ×ˢ B)
    (hb : B ⊆ P) (hu : Small.PairUpper P E w₁ r₁)
    (hz : 1 ≤ Z) (hm : M₀ ≤ r₁) (hq : prodP id Aₛ ≤ M₀)
    (hh : ∀ s ∈ D, ∀ i ∈ Aₛ, touched axes id s i) :
    (D.card:ℝ) ≤ (2:ℝ)^Aₛ.card * (2*w₁*P.card^2*Z^500/prodP id Aₛ) := by
  let q := fun (s : Segment) (c : Aₛ → Bool) =>
    ∀ i : Aₛ, relates (axes i) i s (c i)
  have h1 (s) (hs : s ∈ D) : ∃ c ∈ univ, q s c := by
    choose c hc using fun i : Aₛ => hh s hs i i.property
    exact ⟨c,mem_univ _,hc⟩
  have hp := prime_product_pos (F:=F) id Aₛ
  have hc (c : Aₛ → Bool) (_ : c ∈ univ) (A : Finset Segment) (ha : A ⊆ D)
      (hA : ∀ s ∈ A, q s c) :
      (A.card:ℝ) ≤ 2*w₁*P.card^2*Z^500/prodP id Aₛ := by
    let f : ℂ → (i : Aₛ) → Res i.val := fun x i => (axes i (c i)).residue i x
    rw [show 2*w₁*P.card^2*Z^500/prodP id Aₛ =
      2*w₁*P.card*(P.card*Z^500/prodP id Aₛ) by ring]
    refine same_label f hu hb (ha.trans he) (ha.trans hd) (fun s hs => funext (hA _ hs)) ?_ ?_
    · intro T ht ht'
      apply (le_div_iff₀ hp).mpr
      have hl := h T ht (fun i hi =>
        ⟨c ⟨i,hi⟩,fun x hx y hy => congrFun (ht' x hx y hy) ⟨i,hi⟩⟩)
      rwa [min_eq_left hq] at hl
    · exact (div_le_div_of_nonneg_left (by positivity) hp (hq.trans hm)).trans
        (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz)) hp.le)
  simpa [Fintype.card_fun] using by_options q h1 hc


end Orders

end Terminal

end Wide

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

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial
set_option maxHeartbeats 1000000
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : Conditions P F θ}

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

open Erdos89.Classes
variable {axes : Place F.K → Pair P F} {v₁ : ℝ}

theorem residue_moment (h : Many B axes id (Erdos89.Classes.block Aₛ id v₁ M₀) (2*k) M₀ Z)
    (hb : B ⊆ P) (hu : Small.PairUpper P E w₁ r₁)
    (hz : 1 ≤ Z) (hm : M₀ ≤ r₁) (hy : 1 ≤ Y) (hy' : Y^k ≤ M₀)
    (hp : ∀ i ∈ Aₛ, (prime i:ℝ) ≤ Y)
    (hd : 0 ≤ d) (hM : Multiplicity Aₛ prime d) (hv : 1 ≤ v₁)
    (hx : 0 ≤ X) (he : D ⊆ E) (hD : D ⊆ B ×ˢ B)
    (h' : ∀ s ∈ D, X+k*d ≤ ((hitsAt axes id (Erdos89.Classes.block Aₛ id v₁ M₀) s).card:ℝ)) :
    D.card*X^k ≤ (2:ℝ)^k*(2*w₁*P.card^2*Z^500)*(4*d)^k := by
  have hw := hu.weight
  refine moment_bound hx (by positivity) hd (hM.sub (filter_subset _ _))
    (fun _ _ => by positivity) (block_weight (ps:=id) hM hd hv) ?_ h'
  intro J hj hh hc
  have hq := (Levels.prod_upper (F:=F) id hy hp
    (hj.trans (filter_subset _ _)) hc.le).trans hy'
  have h₁ := assigned (h J hj (by omega) hh) ((filter_subset _ _).trans he)
    ((filter_subset _ _).trans hD) hb hu hz hm hq (fun s hs => (mem_filter.mp hs).2)
  rw [hc] at h₁
  rw [prod_inv_distrib,← div_eq_mul_inv,mul_div_assoc (2^k)]
  exact h₁

theorem residue_cut (a : Quotas k T d Z)
    (h : Many B axes id (Erdos89.Classes.block Aₛ id v₁ M₀) (2*k) M₀ Z)
    (hb : B ⊆ P) (hu : Small.PairUpper P E w₁ r₁)
    (hm : M₀ ≤ r₁) (hy : 1 ≤ Y) (hy' : Y^k ≤ M₀)
    (hp : ∀ i ∈ Aₛ, (prime i:ℝ) ≤ Y)
    (hM : Multiplicity Aₛ prime d) (hv : 1 ≤ v₁)
    (he : D ⊆ E) (hD : D ⊆ B ×ˢ B)
    (h' : ∀ s ∈ D, T^4 < ((hitsAt axes id (Erdos89.Classes.block Aₛ id v₁ M₀) s).card:ℝ)) :
    (D.card:ℝ) ≤ 2*w₁*P.card^2/Z := by
  have ht := a.tp
  have hz := a.zp
  have hw := hu.weight
  have ha : (k:ℝ)*d ≤ T^2 := by
    rw [sq]
    exact mul_le_mul (by linarith [a.dim,(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
      a.small a.places ht.le
  have hb' : T^2*T+k*d ≤ T^4 := by
    calc
      _ ≤ T^3 + T^3 := add_le_add (pow_succ T 2).symm.le
        (ha.trans (pow_le_pow_right₀ a.t1 (by decide)))
      _ ≤ _ := by
        rw [← two_mul,pow_succ T 3,mul_comm (2:ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith [a.base]) (by positivity)
  have hh := residue_moment h hb hu a.z1 hm hy hy' hp a.places hM hv (by positivity : 0 ≤ T^2*T)
    he hD (fun s hs => hb'.trans (h' s hs).le)
  have h₁ : D.card*((T^2)^k*Z^501) ≤ 2*w₁*P.card^2*Z^500*(T^2)^k := by
    calc
      _ ≤ D.card*(T^2*T)^k := by rw [mul_pow]; gcongr; exact a.room
      _ ≤ (2:ℝ)^k*(2*w₁*P.card^2*Z^500)*(4*d)^k := hh
      _ = 2*w₁*P.card^2*Z^500*(8*d)^k := by
        rw [mul_comm (2^k),mul_assoc,← mul_pow,show (2:ℝ)*(4*d) = 8*d by ring]
      _ ≤ _ := by have := a.places; gcongr; exact a.mul_cost
  rw [le_div_iff₀ hz]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Z^500*(T^2)^k)
  calc
    _ = D.card*((T^2)^k*Z^501) := by ring
    _ ≤ _ := h₁.trans_eq (by ring)


end Orders

end Terminal

end Wide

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

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial
set_option maxHeartbeats 1000000
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : Conditions P F θ}

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

open Erdos89.Classes
variable {axes : Place F.K → Pair P F} {v₁ : ℝ}

/-- Using a single cutoff for all moments avoids a last incomplete prime block. -/
theorem sparse_residues (a : Quotas k T d Z) (hl : (l:ℝ) ≤ T)
    (h : Complete B axes id Aₛ (2*k) l M₀ Z) (hb : B ⊆ P)
    (hu : Small.PairUpper P E w₁ r₁)
    (hm : M₀ ≤ r₁) (hy : 1 ≤ Y) (hy' : Y^k ≤ M₀) (hy'' : Y < M₀)
    (hp : ∀ i ∈ Aₛ, (prime i:ℝ) ≤ Y) (hM : Multiplicity Aₛ prime d) :
    ∃ D ⊆ E, D ⊆ B ×ˢ B ∧
      ((E \ D).card:ℝ) ≤ 2*w₁*P.card*((P \ B).card+P.card/r₁) + T*(2*w₁*P.card^2/Z) ∧
      ∀ s ∈ D, ((hitsAt axes id Aₛ s).card:ℝ) ≤ T^5 := by
  obtain ⟨_,live,hsize,hpass,hcover⟩ := h
  have hw := hu.weight
  have hz := a.zp
  let test (s : Segment) (v : ℝ) :=
    T^4 < ((hitsAt axes id (Erdos89.Classes.block Aₛ id v M₀) s).card:ℝ)
  let D := E.filter fun s => s ∈ B ×ˢ B ∧ ¬∃ v ∈ live, test s v
  have hs : D ⊆ B ×ˢ B := fun s h => (mem_filter.mp h).2.1
  refine ⟨D,filter_subset _ _,hs,?_,?_⟩
  · refine card_or (fun s => s ∉ B ×ˢ B)
      (fun s => s ∈ B ×ˢ B ∧ ∃ v ∈ live, test s v) ?_ ?_ ?_
    · intro s he
      obtain ⟨he,he'⟩ := mem_sdiff.mp he
      by_cases h : s ∈ B ×ˢ B
      · exact .inr ⟨h,by_contra (fun hh => he' (mem_filter.mpr ⟨he,h,hh⟩))⟩
      exact .inl h
    · intro A ha hin
      have hA : A ⊆ E := ha.trans sdiff_subset
      refine hu.row (P \ B) sdiff_subset _ hA ?_
      intro s hs
      obtain ⟨hx,hy⟩ := mem_product.mp (off_sub P (hu.off (hA hs)))
      by_cases h : s.1 ∈ B
      · exact Or.inr (mem_sdiff.mpr ⟨hy,fun h' => hin _ hs (mem_product.mpr ⟨h,h'⟩)⟩)
      exact Or.inl (mem_sdiff.mpr ⟨hx,h⟩)
    · intro A ha hin
      have hA : A ⊆ E := ha.trans sdiff_subset
      have hB : A ⊆ B ×ˢ B := fun s h => (hin s h).1
      apply le_trans _ (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hsize).trans hl)
        (by positivity : 0 ≤ 2*w₁*P.card^2/Z))
      refine by_options test (fun s hs => (hin _ hs).2) ?_
      intro v hv U hU hu'
      exact residue_cut a (hpass _ hv).2.many hb hu hm hy hy' hp hM (hpass _ hv).1
        (hU.trans hA) (hU.trans hB) hu'
  intro s hs
  have h₁ : ∀ i ∈ hitsAt axes id Aₛ s, ∃ v ∈ live,
      i ∈ hitsAt axes id (Erdos89.Classes.block Aₛ id v M₀) s := by
    intro i hi
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    obtain ⟨v,hv,hb⟩ := hcover i hi ((hp i hi).trans_lt hy'')
    exact ⟨v,hv,mem_filter.mpr ⟨hb,ht⟩⟩
  apply (card_cover _ h₁).trans
  calc
    _ ≤ ∑ _v ∈ live, T^4 := by
      refine sum_le_sum fun v hv => ?_
      apply le_trans _ (le_of_not_gt (show ¬test s v from
        fun ht => (mem_filter.mp hs).2.2 ⟨v,hv,ht⟩))
      apply Nat.cast_le.mpr
      apply card_le_card
      intro i hi
      simp only [mem_filter] at hi
      exact hi.2
    _ ≤ T^5 := by
      rw [sum_const,nsmul_eq_mul,pow_succ T 4,mul_comm (T^4)]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hsize).trans hl) (by positivity)


end Orders

end Terminal

end Wide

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

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial
set_option maxHeartbeats 1000000
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : Conditions P F θ}

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

open Erdos89.Classes
variable {axes : Place F.K → Pair P F} {v₁ : ℝ}

theorem same_untouched (rm : Room P F H)
    (hin : B ⊆ (axes p₀).common p₀ P)
    (hs : s ∈ B ×ˢ B) (hs' : s' ∈ B ×ˢ B)
    (hc : (s,s') ∈ Motion.all P)
    (h : ¬touched axes id s p₀) :
    FinitePlace.val p₀ ((reader rm).delta s) =
      FinitePlace.val p₀ ((reader rm).delta s') := by
  have he (b : Bool) : FinitePlace.val p₀ ((axes p₀ b).delta s) = 1 :=
    (Pair.within hin b).unit (mem_product.mp hs).1 (mem_product.mp hs).2
      (fun hv => h ⟨b,hv⟩)
  have he' : (axes p₀).product p₀ s = 1 := by rw [Pair.product,he,he,mul_one]
  have hv := Pair.is_unit false hc (product_subset_product hin hin hs') he'
  obtain ⟨ht,ht',_⟩ := mem_comparisons.mp hc
  exact same_order (axes p₀ false) _ ht ht' ((he false).trans hv.symm)

/-- Once the distance is fixed, only the places touched by any one
    representative can vary. This also covers simultaneous hits. -/
theorem fixed_length_list (rm : Room P F H) (hD : D ⊆ P.offDiag) (hd : D ⊆ B ×ˢ B)
    (hin : ∀ p ∈ Aₛ, B ⊆ (axes p).common p P)
    (hh : ∀ s ∈ D, ((hitsAt axes id Aₛ s).card:ℝ) ≤ T)
    (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hc : ∀ i ∈ Aₛ, ((D.image (fun s => FinitePlace.val i ((reader rm).delta s))).card:ℝ) ≤ X)
    (hp : ∀ n : ℕ, (n:ℝ) ≤ T → X^n ≤ Y) :
    PerLength D (listAt rm Aₛ) Y := by
  intro U hu x hU
  rcases U.eq_empty_or_nonempty with h | ⟨r,hr⟩
  · simpa only [h,image_empty,card_empty,Nat.cast_zero] using hy
  let J := hitsAt axes id Aₛ r
  have hJ : J ⊆ Aₛ := filter_subset _ _
  have hm : ((U.image (listAt rm J)).card:ℝ) ≤ X^J.card := by
    refine Small.tuple_bound (f:=fun s i => FinitePlace.val i ((reader rm).delta s))
      (I:=J) (A:=U) hx (fun i hi => ?_)
    exact (Nat.cast_le.mpr (card_le_card ((image_mono _) hu))).trans (hc i (hJ hi))
  refine determined_card ?_ (hm.trans (hp _ (hh r (hu hr))))
  intro s hs z hz he
  funext i
  by_cases hi : i.val ∈ J
  · exact congrFun he ⟨i.val,hi⟩
  have hn : ¬touched axes id r i.val := fun h => hi (mem_filter.mpr ⟨i.property,h⟩)
  have hn' (y) (hy : y ∈ U) :=
    same_untouched rm (hin _ i.property) (hd (hu hr)) (hd (hu hy))
      (mem_comparisons.mpr ⟨hD (hu hr),hD (hu hy),(hU r hr).trans (hU y hy).symm⟩) hn
  exact (hn' s hs).symm.trans (hn' z hz)


end Orders

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
