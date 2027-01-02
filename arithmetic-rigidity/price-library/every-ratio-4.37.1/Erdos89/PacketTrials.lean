module

public import Erdos89.TrimRegime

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

variable {Δ : ι₀ → Type} [∀ i, AddCommGroup (Δ i)] [∀ i, Fintype (Δ i)]
    {res : ∀ i, ℂ → Δ i} {I : Finset ι₀}

variable {V' U' : Finset ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

abbrev integral (F : StableField) : AddSubgroup ℂ := F.evalC.range.toAddSubgroup

theorem whole_in (hx : Whole F x H) : x ∈ integral F := by
  obtain ⟨v,_,he⟩ := (whole_box ..).mp hx
  exact ⟨v,he⟩

def reprZ (F : StableField) := Function.invFun F.evalC

theorem rep_eval (F : StableField) (z : 𝓞 F.K) : reprZ F (F.evalC z) = z :=
  Function.leftInverse_invFun F.evalC_injective _

theorem eval_rep (hx : x ∈ integral F) : F.evalC (reprZ F x) = x := by
  obtain ⟨z,rfl⟩ := hx
  rw [rep_eval]

theorem in_K (hx : x ∈ integral F) : x ∈ F.K := by
  obtain ⟨z,rfl⟩ := hx
  exact (algebraMap (𝓞 F.K) F.K z).property

theorem reprZ_box (hx : Whole F x H) : reprZ F x ∈ Lattice.box F.K H := by
  obtain ⟨v,hv,he⟩ := (whole_box ..).mp hx
  change F.evalC v = x at he
  rw [← he,rep_eval]
  exact hv

theorem reprZ_ne (hx : x ∈ integral F) (hn : x ≠ 0) : reprZ F x ≠ 0 :=
  fun he => hn ((eval_rep hx).symm.trans (by rw [he,map_zero]))

theorem reprZ_ord (hx : x ∈ integral F) (hn : x ≠ 0) (p : Place F.K) :
    step F x p = (ord p (principal (reprZ F x)) : ℤ) :=
  (congrArg (fun z => step F z p) (eval_rep hx).symm).trans (step_eval (reprZ_ne hx hn) _)

theorem reprZ_add (hx : x ∈ integral F) (hy : y ∈ integral F) :
    reprZ F (x+y) = reprZ F x + reprZ F y := by
  apply F.evalC_injective
  rw [eval_rep ((integral F).add_mem hx hy),map_add,eval_rep hx,eval_rep hy]

theorem reprZ_mul (hx : x ∈ integral F) (hy : y ∈ integral F) :
    reprZ F (x*y) = reprZ F x * reprZ F y := by
  apply F.evalC_injective
  rw [eval_rep (show x*y ∈ integral F from F.evalC.range.mul_mem hx hy),
    map_mul,eval_rep hx,eval_rep hy]

abbrev Residues (I : NZ L₀) := (𝓞 L₀) ⧸ I.val

noncomputable instance resFintype (I : NZ L₀) : Fintype (Residues I) :=
  @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot I.val
    (mem_nonZeroDivisors_iff_ne_zero.mp I.property))

theorem residues_card (I : NZ L₀) : Fintype.card (Residues I) = Ideal.absNorm I.val := by
  rw [← Nat.card_eq_fintype_card,Ideal.absNorm_apply]
  rfl

theorem res_q (I : NZ L₀) : q (Residues I) = sizeI I := by rw [q,residues_card,sizeI]

def residue (F : StableField) (I : NZ F.K) (x : ℂ) : Residues I :=
  Ideal.Quotient.mk I.val (reprZ F x)

theorem admits_residue (I : NZ F.K) : Admits (integral F) (residue F I) :=
  fun _ hx _ hy => by simp only [residue,reprZ_add hx hy,map_add]

theorem residue_zero (I : NZ F.K) (x : ℂ) :
    residue F I x = 0 ↔ I.val ∣ principal (reprZ F x) := by
  rw [residue,Ideal.Quotient.eq_zero_iff_mem,Ideal.dvd_iff_le,Lattice.principal,
    Ideal.span_singleton_le_iff_mem]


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

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

theorem lives (p : Place L₀) :
    p.asIdeal.LiesOver (Ideal.span {(prime p:ℤ)}) := by
  have hp := Levels.dvd_char p
  rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem] at hp
  rw [Ideal.liesOver_span_iff p.isPrime.ne_top (Nat.prime_iff_prime_int.mp (natPrime p)),
    map_natCast]
  exact hp

theorem natural_mem (p : Place L₀) (n : ℕ) :
    (n : 𝓞 L₀) ∈ p.asIdeal ↔ prime p ∣ n := by
  rw [← Int.natCast_dvd_natCast,← Ideal.mem_span_singleton,
    (lives p).over,Ideal.mem_under,map_natCast]

theorem principal_ne {v : 𝓞 L₀} (hv : v ≠ 0) : principal v ≠ 0 := by
  rw [Lattice.principal,Ideal.zero_eq_bot,ne_eq,Ideal.span_singleton_eq_bot]
  exact hv

theorem rational_order (p : Place L₀) (hd : ¬(prime p:ℤ) ∣ NumberField.discr L₀) :
    ord p (principal (prime p : 𝓞 L₀)) = 1 := by
  have hu := (NumberField.not_dvd_discr_iff_isUnramifiedIn L₀ (𝓞 L₀)
    (Nat.prime_iff_prime_int.mp (natPrime p))).mp hd
  have hl := lives p
  have ht := hu.ramificationIdx_eq_one hl
  have hm : Ideal.map (algebraMap ℤ (𝓞 L₀)) (Ideal.span {(prime p:ℤ)}) =
      principal (prime p : 𝓞 L₀) := by
    simp [Ideal.map_span,Lattice.principal]
  have hn := principal_ne (L₀ := L₀) (v := (prime p : 𝓞 L₀)) (Nat.cast_ne_zero.mpr (natPrime p).ne_zero)
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ (by rw [hm,← Ideal.zero_eq_bot]; exact hn),
    hm] at ht
  exact ht

theorem natural_order (p : Place L₀) (hn : n ≠ 0) :
    1 ≤ ord p (principal (n : 𝓞 L₀)) ↔ prime p ∣ n := by
  rw [ord_ge _ (principal_ne (Nat.cast_ne_zero.mpr hn)),pow_one,Ideal.dvd_iff_le,
    Lattice.principal,Ideal.span_singleton_le_iff_mem,natural_mem]

theorem integer_dvd (p : Place L₀) (hd : ¬(prime p:ℤ) ∣ NumberField.discr L₀)
    (hn : n ≠ 0) (ho : m ≤ ord p (principal (n : 𝓞 L₀))) : prime p ^ m ∣ n := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    obtain ⟨k,hk⟩ := (natural_order p hn).mp (le_trans (by omega) ho)
    subst n
    have hp := left_ne_zero_of_mul hn
    have hk := right_ne_zero_of_mul hn
    rw [Nat.cast_mul,Lattice.principal,← Ideal.span_singleton_mul_span_singleton,
      ← Lattice.principal,← Lattice.principal,ord_mul _
        (principal_ne (Nat.cast_ne_zero.mpr hp)) (principal_ne (Nat.cast_ne_zero.mpr hk)),
      rational_order p hd] at ho
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih hk (by omega))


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

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

def packet (T : Finset (Place L₀)) (m : ℕ) : NZ L₀ :=
  ⟨factors T ^ m,mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ (factors_ne _))⟩

theorem packet_val (T : Finset (Place L₀)) (m : ℕ) :
    (packet T m).val = ∏ p ∈ T, p.asIdeal ^ m := (prod_pow _ _ _).symm

theorem packet_order (T : Finset (Place L₀)) (m : ℕ) (p : Place L₀) :
    ord p (packet T m).val = if p ∈ T then m else 0 := by
  rw [packet_val,ord_factors]

theorem packet_card (T : Finset (Place L₀)) (m : ℕ)
    (h : ∀ p ∈ T, Ideal.absNorm p.asIdeal = prime p) :
    Fintype.card (Residues (packet T m)) = ∏ p ∈ T, prime p ^ m := by
  rw [residues_card,packet_val,map_prod]
  exact prod_congr rfl fun p hp => by rw [map_pow,h p hp]

theorem packet_size (T : Finset (Place L₀)) (m : ℕ) :
    sizeI (packet T m) = exp (m * price T) := by
  unfold sizeI packet
  simp only [map_pow,Nat.cast_pow,Real.exp_nat_mul]
  have hp : 0 < Ideal.absNorm (factors T) :=
    Ideal.absNorm_pos_of_nonZeroDivisors (⟨_,mem_nonZeroDivisors_iff_ne_zero.mpr (factors_ne T)⟩ : NZ L₀)
  rw [← price_log,logN,Real.exp_log (Nat.cast_pos.mpr hp)]

theorem packet_rough (T : Finset (Place L₀)) (m : ℕ)
    (h : ∀ p ∈ T, Ideal.absNorm p.asIdeal = prime p) (hh : ∀ p ∈ T, n ≤ prime p) :
    Rough (Residues (packet T m)) n := by
  intro k hk hk'
  rw [packet_card _ _ h] at hk
  obtain ⟨t,ht,hk''⟩ := Nat.exists_prime_and_dvd hk'.ne'
  obtain ⟨p,hp,hd⟩ := (ht.prime.dvd_finsetProd_iff _).mp (hk''.trans hk)
  have he := (Nat.Prime.dvd_iff_eq (natPrime p) ht.ne_one).mp (ht.dvd_of_dvd_pow hd)
  exact (hh _ hp).trans (he.symm ▸ Nat.le_of_dvd (by omega) hk'')

theorem packet_prime (T : Finset (Place L₀)) (m : ℕ) {p : Place L₀} (hp : p ∈ T) :
    p.asIdeal^m ∣ (packet T m).val := by
  rw [packet_val]
  exact dvd_prod_of_mem _ hp

theorem packet_dvd (T : Finset (Place L₀)) (m : ℕ) (h : Set.InjOn prime (T : Set (Place L₀)))
    (hd : ∀ p ∈ T, ¬(prime p:ℤ) ∣ NumberField.discr L₀)
    {v : 𝓞 L₀} (hv : v ≠ 0) (hz : ∀ p ∈ T, ord p (principal v) = 0)
    (hn : n ≠ 0) (he : (packet T m).val ∣ principal ((n:𝓞 L₀)*v)) :
    ∏ p ∈ T, prime p^m ∣ n := by
  apply prod_dvd_of_isRelPrime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp (Nat.Coprime.pow _ _
      ((Nat.coprime_primes (natPrime p) (natPrime q)).mpr (fun e => hpq (h hp hq e))))
  intro p hp
  have hh := (ord_ge p (principal_ne (mul_ne_zero (Nat.cast_ne_zero.mpr hn) hv))).mpr
    ((packet_prime T m hp).trans he)
  rw [Lattice.principal,← Ideal.span_singleton_mul_span_singleton,← Lattice.principal,
    ← Lattice.principal,ord_mul _ (principal_ne (Nat.cast_ne_zero.mpr hn)) (principal_ne hv),
    hz _ hp,add_zero] at hh
  exact integer_dvd _ (hd _ hp) hn hh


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

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

structure Eligible (F : StableField) (z : ℂ) (n : ℕ) (p : Place F.K) : Prop where
  degree : Ideal.absNorm p.asIdeal = prime p
  disc : ¬(prime p:ℤ) ∣ NumberField.discr F.K
  long : step F z p = 0
  lower : n ≤ prime p

def Distinct (T : Finset (Place L₀)) := Set.InjOn prime (T : Set (Place L₀))

def label (F : StableField) (m : ℕ) (T : Finset (Place F.K)) := residue F (packet T m)

theorem full_order (he : ∀ p ∈ T₀, Eligible F z n p) (ht : Distinct T₀)
    (hz : z ∈ integral F) (hz' : z ≠ 0) (m : ℕ) :
    Fintype.card (Residues (packet T₀ m)) ≤ addOrderOf (label F m T₀ z) := by
  let r := addOrderOf (label F m T₀ z)
  have hr : 0 < r := addOrderOf_pos _
  have h₀ : Ideal.Quotient.mk (packet T₀ m).val ((r:𝓞 F.K)*reprZ F z) = 0 := by
    rw [map_mul,map_natCast,← nsmul_eq_mul]
    exact addOrderOf_nsmul_eq_zero _
  rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.span_singleton_le_iff_mem,← Ideal.dvd_iff_le] at h₀
  rw [packet_card _ _ (fun p hp => (he _ hp).degree)]
  refine Nat.le_of_dvd hr (packet_dvd T₀ m ht (fun _ hp => (he _ hp).disc)
    (reprZ_ne hz hz') ?_ hr.ne' h₀)
  intro p hp
  have ho := (he _ hp).long
  rw [reprZ_ord hz hz'] at ho
  exact_mod_cast ho

theorem generated (he : ∀ p ∈ T₀, Eligible F z n p) (ht : Distinct T₀)
    (hz : z ∈ integral F) (hz' : z ≠ 0) (hv : z ∈ V) (m : ℕ) :
    AddSubgroup.closure (V.image (label F m T₀) : Set (Residues (packet T₀ m))) = ⊤ := by
  let L := AddSubgroup.closure (V.image (label F m T₀) : Set (Residues (packet T₀ m)))
  apply L.eq_top_of_card_eq
  refine le_antisymm L.card_le_card_addGroup ?_
  rw [Nat.card_eq_fintype_card]
  exact (full_order he ht hz hz' m).trans
    (L.addOrderOf_le_card (Set.toFinite _) (AddSubgroup.subset_closure (mem_image_of_mem _ hv)))

theorem packet_iff {T : Finset (Place L₀)} {I : Ideal (𝓞 L₀)} :
    (packet T m).val ∣ I ↔ ∀ p ∈ T, p.asIdeal^m ∣ I := by
  refine ⟨fun h _ hp => (packet_prime T m hp).trans h,fun h => ?_⟩
  rw [packet_val]
  refine prod_dvd_of_isRelPrime ?_ h
  intro p _ q _ hpq
  exact (Ideal.isCoprime_of_isMaximal (show p.asIdeal ≠ q.asIdeal from
    fun e => hpq (IsDedekindDomain.HeightOneSpectrum.ext e))).isRelPrime.pow

theorem label_zero (hx : x ∈ integral F) (hn : x ≠ 0) :
    label F m T₀ x = 0 ↔ ∀ p ∈ T₀, (m:ℤ) ≤ step F x p := by
  rw [label,residue_zero,packet_iff]
  have hv := principal_ne (reprZ_ne hx hn)
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  rw [reprZ_ord hx hn,← ord_ge p hv]
  exact_mod_cast Iff.rfl

theorem label_eq (hx : x ∈ integral F) (hy : y ∈ integral F) (hn : x ≠ y) :
    label F m T₀ x = label F m T₀ y ↔ ∀ p ∈ T₀, (m:ℤ) ≤ step F (x-y) p := by
  rw [← label_zero ((integral F).sub_mem hx hy) (sub_ne_zero.mpr hn),label,
    (admits_residue _).sub hx hy,sub_eq_zero]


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

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

def carrierI (F : StableField) (x : ℂ) : NZ F.K :=
  if h : reprZ F x ≠ 0 then
    ⟨principal (reprZ F x),mem_nonZeroDivisors_iff_ne_zero.mpr (principal_ne h)⟩
  else 1

theorem carrierI_val (hx : x ∈ integral F) (hn : x ≠ 0) :
    (carrierI F x).val = principal (reprZ F x) := by simp [carrierI,reprZ_ne hx hn]

def supp (F : StableField) (x : ℂ) := Lattice.large (carrierI F x) (1/4)

theorem mem_supp (hx : x ∈ integral F) (hn : x ≠ 0) :
    p₀ ∈ supp F x ↔ 1 ≤ step F x p₀ := by
  have hh : 1/4 < log (primeSize p₀) := by linarith only [Counting.log_prime p₀]
  rw [supp,Lattice.mem_large,and_iff_right hh,carrierI_val hx hn,reprZ_ord hx hn]
  have he := ord_ge p₀ (m := 1) (principal_ne (reprZ_ne hx hn))
  rw [pow_one] at he
  exact_mod_cast he.symm

theorem step_ge (hx : x ∈ integral F) (hn : x ≠ 0) (p : Place F.K) :
    0 ≤ step F x p := by rw [reprZ_ord hx hn]; exact Int.natCast_nonneg _

theorem carrier_bound (hx : Whole F x H) (hn : x ≠ 0) :
    log (sizeI (carrierI F x)) ≤ F.degree * log H := by
  have he : sizeI (carrierI F x) ≤ H^F.degree := by
    rw [sizeI,carrierI_val (whole_in hx) hn,integral_norm]
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => Lattice.mem_box.mp (reprZ_box hx) σ)).trans_eq ?_
    rw [prod_const,card_univ,Embeddings.card,StableField.degree]
  exact (Real.log_le_log (sizeI_pos _) he).trans_eq (Real.log_pow _ _)

theorem step_upper (hx : Whole F x H) (hn : x ≠ 0) (p : Place F.K) :
    (step F x p:ℝ) ≤ 2 * F.degree * log H := by
  have ht := (ord_log_le (carrierI F x) p).trans (carrier_bound hx hn)
  rw [carrierI_val (whole_in hx) hn] at ht
  rw [reprZ_ord (whole_in hx) hn,Int.cast_natCast]
  linarith only [ht,mul_le_mul_of_nonneg_left (Counting.log_prime p)
    (Nat.cast_nonneg (ord p (principal (reprZ F x))))]

theorem supp_bound (hx : Whole F x H) (hn : x ≠ 0) :
    ((supp F x).card:ℝ) ≤ 2 * F.degree * log H := by
  have hh : ∀ p ∈ supp F x, exp (1/2) ≤ primeSize p :=
    fun p _ => (exp_le_exp.mpr (Counting.log_prime p)).trans_eq (exp_log (primeSize_pos p))
  have ht := PrimeCount.count_support (Ideal.absNorm_pos_of_nonZeroDivisors (carrierI F x))
    (fun _ hp => (Lattice.mem_large.mp hp).2) hh
  have hu := ht.trans (carrier_bound hx hn)
  unfold supp
  linarith only [hu]

theorem label_supp (hx : x ∈ integral F) (hy : y ∈ integral F) (hn : x ≠ y)
    (hm : 0 < m) (he : label F m T₀ x = label F m T₀ y) : T₀ ⊆ supp F (x-y) := by
  intro p hp
  rw [mem_supp ((integral F).sub_mem hx hy) (sub_ne_zero.mpr hn)]
  exact le_trans (by omega) ((label_eq hx hy hn).mp he _ hp)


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

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

variable {𝒯 : Finset (Finset (Place F.K))}

theorem label_chips (hu : ∀ x ∈ U, Whole F x H)
    (hh : 2 * F.degree * log (H+H) + 1 ≤ exp a)
    (ha : 0 ≤ a) (hk : ∀ T ∈ 𝒯, T.card ≤ k) (hm : 0 < m) :
    Chips (label F m) 𝒯 U (exp (k*a)) := by
  intro x hx y hy hxy
  have hf := supp_bound ((hu _ hx).sub (hu _ hy)) (sub_ne_zero.mpr hxy)
  have ht := lists_bound (supp F (x-y)) ((add_le_add_left hf 1).trans hh) (Nat.cast_nonneg k) ha
  rw [Nat.floor_natCast] at ht
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans ht
  intro T hT
  obtain ⟨ht,he⟩ := mem_filter.mp hT
  exact lists_mem (label_supp (whole_in (hu _ hx)) (whole_in (hu _ hy)) hxy hm he) (hk _ ht)

structure Allowed (F : StableField) (z : ℂ) (n k : ℕ) (T : Finset (Place F.K)) : Prop where
  few : T.card ≤ k
  inj : Distinct T
  valid : ∀ p ∈ T, Eligible F z n p

theorem packet_trials (hu : ∀ x ∈ U, Whole F x H)
    (hh : 2 * F.degree * log (H+H) + 1 ≤ exp a)
    (ha : 0 ≤ a) (he : ∀ T ∈ 𝒯, Allowed F z n k T)
    (hz : z ∈ integral F) (hz' : z ≠ 0) (hv : z ∈ V) (hm : 0 < m) :
    Trials (integral F) (label F m) 𝒯 U V n (exp (k*a)) :=
  ⟨fun _ _ => admits_residue _,fun T hT => packet_rough T m
    (fun _ hp => ((he _ hT).valid _ hp).degree) (fun _ hp => ((he _ hT).valid _ hp).lower),
    (exp_pos _).le,label_chips hu hh ha (fun _ hT => (he _ hT).few) hm,
    fun _ hT => generated (he _ hT).valid (he _ hT).inj hz hz' hv _⟩

theorem label_agrees (hx : x ∈ integral F) (hy : y ∈ integral F) :
    label F m T₀ x = label F m T₀ y ↔ ∀ p ∈ T₀, label F m {p} x = label F m {p} y := by
  by_cases he : x = y
  · simp [he]
  simp [label_eq hx hy he]

theorem single_one (hx : x ∈ integral F) (hy : y ∈ integral F) (hn : x ≠ y) :
    label F 1 {p₀} x = label F 1 {p₀} y ↔ p₀ ∈ supp F (x-y) := by
  simp [label_eq hx hy hn,mem_supp ((integral F).sub_mem hx hy) (sub_ne_zero.mpr hn)]

theorem card_one (T : Finset (Place L₀)) :
    q (Residues (packet T 1)) = ∏ p ∈ T, primeSize p := by
  rw [res_q,sizeI,packet_val,map_prod,Nat.cast_prod]
  simp [primeSize]

theorem packet_discrepancy (F : StableField) (T : Finset (Place F.K)) (U V : Finset ℂ) :
    discrepancy (label F 1 T) U V =
      |((hits (label F 1 T) U V).card:ℝ) - U.card * (V.card:ℝ) * ∏ p ∈ T, (primeSize p)⁻¹| := by
  rw [discrepancy,card_one,div_eq_mul_inv,prod_inv_distrib]


end Signal
end Erdos89.Rotation

end
