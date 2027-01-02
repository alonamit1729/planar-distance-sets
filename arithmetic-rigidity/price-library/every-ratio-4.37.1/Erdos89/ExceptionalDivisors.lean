module

public import Erdos89.ScaledDifference
public import Erdos89.Exponents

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

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

namespace Counting
variable {P₀ : Finset (Place L₀)} {p₀ : Place L₀}
    {A₀ : Finset (Ideal (𝓞 L₀))} {I J' : Ideal (𝓞 L₀)}

def Supported (P₀ : Finset (Place L₀)) (I : Ideal (𝓞 L₀)) : Prop :=
  I ≠ 0 ∧ ∀ p : Place L₀, p.asIdeal ∣ I → p ∈ P₀

theorem Supported.vanish (hi : Supported P₀ I) (hp : p₀ ∉ P₀) :
    ord p₀ I = 0 := multiplicity_eq_zero_of_not_dvd (mt (hi.2 _) hp)

theorem Supported.fact (hi : Supported P₀ I) : ∏ p ∈ P₀, p.asIdeal ^ ord p I = I := by
  refine Eq.trans (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
    (Ideal.finprod_heightOneSpectrum_pow_multiplicity hi.1)
  intro p hp
  by_contra hn
  exact hp (by simp only [hi.vanish hn,pow_zero])

theorem Supported.cost (hi : Supported P₀ I) :
    logN I = ∑ p ∈ P₀, (ord p I:ℝ)*log (primeSize p) := by
  have he := congrArg (fun J : Ideal (𝓞 L₀) => (Ideal.absNorm J:ℝ)) hi.fact
  simp only [map_prod,map_pow,Nat.cast_prod,Nat.cast_pow] at he
  rw [logN,← he,log_prod]
  · simp only [log_pow,primeSize]
  exact fun p _ => pow_ne_zero _ (primeSize_pos p).ne'

theorem Supported.restr (hi : Supported P₀ I) (hj : Supported P₀ J')
    (he : ∀ p ∈ P₀, ord p I = ord p J') : I = J' := by
  rw [← hi.fact,← hj.fact]
  exact prod_congr rfl fun p hp => by rw [he p hp]

theorem euler (h : ∀ I ∈ A₀, Supported P₀ I) (f : Place L₀ → ℕ → ℝ)
    (hf : ∀ p i, 0 ≤ f p i) (g : Place L₀ → ℝ) (hg : ∀ p ∈ P₀,
      ∀ k, ∑ i ∈ range k, f p i ≤ g p) :
    ∑ I ∈ A₀, ∏ p ∈ P₀, f p (ord p I) ≤ ∏ p ∈ P₀, g p := by
  let K := A₀.sup fun I => P₀.sup fun p => ord p I
  let tag (I : Ideal (𝓞 L₀)) (p : P₀) := ord p.val I
  have ht : Set.InjOn tag A₀ := by
    intro I hi J hj e
    exact (h I hi).restr (h J hj) fun p hp => congrFun e ⟨p,hp⟩
  let weight (c : P₀ → ℕ) := ∏ p, f p.val (c p)
  have he : ∑ I ∈ A₀, ∏ p ∈ P₀, f p (ord p I) = ∑ c ∈ A₀.image tag, weight c := by
    rw [sum_image ht]
    exact sum_congr rfl fun I _ => prod_attach P₀ (fun p => f p (ord p I)) |>.symm
  rw [he, ← prod_attach P₀ g]
  have hs : A₀.image tag ⊆ Fintype.piFinset (fun _ : P₀ => range (K+1)) := by
    intro c hc
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hc
    apply Fintype.mem_piFinset.mpr
    intro p
    exact mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.le_sup (f := fun q => ord q I) p.property).trans (Finset.le_sup (f := fun J => P₀.sup fun q => ord q J) hi)))
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => prod_nonneg fun _ _ => hf _ _)).trans ?_
  have hprod := prod_univ_sum (fun _ : P₀ => range (K+1)) (fun p i => f p.val i)
  rw [← hprod]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => hf _ _) (fun p _ => hg _ p.property _)


end Counting

end Descent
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

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

namespace Counting
variable {P₀ : Finset (Place L₀)} {p₀ : Place L₀}
    {A₀ : Finset (Ideal (𝓞 L₀))} {I J' : Ideal (𝓞 L₀)}

def debt (a : ℝ) (p : Place L₀) := 1/(exp (a*log (primeSize p))-1)

theorem log_prime (p : Place L₀) : 1/2 ≤ log (primeSize p) :=
  (show 1/2 ≤ log (2:ℝ) by linarith [log_two_gt_d9]).trans
    (log_le_log (by norm_num) (two_le_primeSize p))

theorem debt_pos (ha : 0 < a) (p : Place L₀) : 0 < debt a p := by
  have hp := Real.log_pos (one_lt_primeSize p)
  exact one_div_pos.mpr (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos ha hp)))

theorem geo_bound (hz : 0 < Z) (k : ℕ) :
    ∑ j ∈ range k, exp (-Z)^j ≤ exp (1/(exp Z-1)) := by
  have h₁ := sub_pos.mpr (one_lt_exp_iff.mpr hz)
  have h₂ := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))
  have h := geom_sum_mul_neg (exp (-Z)) k
  refine le_trans ?_ (add_one_le_exp _)
  apply le_of_mul_le_mul_right _ h₂
  rw [h]
  refine (sub_le_self _ (by positivity)).trans_eq ?_
  rw [exp_neg]
  have he := exp_pos Z
  field_simp
  <;> ring

theorem harmonic_bound (hs : ∀ I ∈ A₀, Supported P₀ I) (ha : 0 < a) :
    ∑ I ∈ A₀, exp (-a*logN I) ≤ exp (∑ p ∈ P₀, debt a p) := by
  let f (p : Place L₀) (j : ℕ) := exp (-(a*log (primeSize p))) ^ j
  have hg : ∀ p ∈ P₀, ∀ k, ∑ i ∈ range k, f p i ≤ exp (debt a p) :=
    fun p _ k => geo_bound (mul_pos ha (Real.log_pos (one_lt_primeSize p))) k
  rw [exp_sum]
  refine le_trans ?_ (euler hs f (fun _ _ => pow_nonneg (exp_pos _).le _) _ hg)
  refine sum_le_sum fun I hI => le_of_eq ?_
  rw [(hs I hI).cost,Finset.mul_sum,exp_sum]
  exact prod_congr rfl fun p _ => by unfold f; rw [← exp_nat_mul]; congr 1; ring

theorem total_bound (hs : ∀ I ∈ A₀, Supported P₀ I) (ha : 0 < a)
    (hx : ∀ I ∈ A₀, logN I ≤ X) :
    (A₀.card:ℝ) ≤ exp (a*X + ∑ p ∈ P₀, debt a p) := by
  rw [exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_bound hs ha) (exp_pos _).le)
  rw [Finset.mul_sum]
  calc
    _ = ∑ _ ∈ A₀, (1:ℝ) := by simp
    _ ≤ _ := sum_le_sum fun I hi => by
      rw [← exp_add]
      exact one_le_exp (by linarith only [mul_le_mul_of_nonneg_left (hx I hi) ha.le])


end Counting

end Descent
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

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

namespace Counting
variable {P₀ : Finset (Place L₀)} {p₀ : Place L₀}
    {A₀ : Finset (Ideal (𝓞 L₀))} {I J' : Ideal (𝓞 L₀)}

open Erdos89.FinitePlace

theorem small_rational (h : ∀ p ∈ P₀, (prime p:ℝ) ≤ X) (hx : 0 ≤ X) :
    (P₀.card:ℝ) ≤ (X+2)*deg L₀ := by
  have ht := (Levels.multiplicity P₀).count (range (⌈X⌉₊+1))
  have he : P₀.filter (fun p => prime p ∈ range (⌈X⌉₊+1)) = P₀ :=
    filter_true_of_mem fun p hp => mem_range.mpr (Nat.lt_succ_of_le
      (Nat.cast_le (α := ℝ) |>.mp ((h _ hp).trans (Nat.le_ceil X))))
  rw [he,card_range,Nat.cast_add,Nat.cast_one] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.ceil_lt_add_one hx])
    (deg_pos L₀).le)

theorem interval_prime (h : ∀ p ∈ P₀, Y ≤ log (prime p) ∧ log (prime p) ≤ 2*Y)
    (hy : 0 ≤ Y) : ∑ p ∈ P₀, (prime p:ℝ)⁻¹ ≤ 4*deg L₀ := by
  refine (Levels.multiplicity P₀).weight (deg_pos L₀).le (one_le_exp hy)
    (fun p _ => natPrime p) fun p hp => ?_
  have h0 : (0:ℝ) < prime p := by exact_mod_cast (natPrime p).pos
  rw [sq,← exp_add,← two_mul]
  exact ⟨(le_log_iff_exp_le h0).mp (h p hp).1,(log_le_iff_le_exp h0).mp (h p hp).2⟩

theorem split_prime (n : ℕ) (h : ∀ p ∈ P₀, log (prime p) ≤ (1/2)*2^n) :
    ∑ p ∈ P₀, (prime p:ℝ)⁻¹ ≤ n*(4*deg L₀) := by
  induction n generalizing P₀ with
  | zero =>
    have he : P₀ = ∅ := eq_empty_of_forall_notMem (fun p hp => by
      have ht := log_le_log (show (0:ℝ) < 2 by norm_num)
        (show (2:ℝ) ≤ prime p by exact_mod_cast (natPrime p).two_le)
      linarith [h p hp,log_two_gt_d9])
    simp [he]
  | succ n ih =>
    rw [← sum_filter_add_sum_filter_not P₀ (fun p => log (prime p) ≤ (1/2)*2^n),
      Nat.cast_succ,add_mul,one_mul]
    refine add_le_add (ih (fun p hp => (mem_filter.mp hp).2))
      (interval_prime (Y := (1/2)*2^n) ?_ (by positivity))
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    refine ⟨(lt_of_not_ge he).le,?_⟩
    rw [pow_succ] at h
    linarith [h p hp]


end Counting

end Descent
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

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

namespace Counting
variable {P₀ : Finset (Place L₀)} {p₀ : Place L₀}
    {A₀ : Finset (Ideal (𝓞 L₀))} {I J' : Ideal (𝓞 L₀)}

open Erdos89.FinitePlace

theorem prime_sum (hx : 0 ≤ X) (h : ∀ p ∈ P₀, log (prime p) ≤ X) :
    ∑ p ∈ P₀, (prime p:ℝ)⁻¹ ≤ (12+8*log (X+1))*deg L₀ := by
  have hl : 0 ≤ log (X+1) := log_nonneg (by linarith)
  let n := ⌈2*(1+log (X+1))⌉₊
  have hn : 2*(1+log (X+1)) ≤ n := Nat.le_ceil _
  have hn' : (n:ℝ) ≤ 2*(1+log (X+1))+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have he : X ≤ 1/2*2^n := by
    have ht : log 2 + log (X+1) ≤ n * log 2 := by
      nlinarith [log_two_gt_d9,log_two_lt_d9]
    apply_fun Real.exp at ht using exp_monotone
    rw [exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2),exp_log (by positivity)] at ht
    linarith only [ht]
  refine (split_prime n (fun p hp => (h p hp).trans he)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (deg_pos _).le

theorem rat_pos (p : Place L₀) : (0:ℝ) < prime p := by exact_mod_cast (natPrime p).pos

theorem rat_size (p : Place L₀) : (prime p:ℝ) ≤ primeSize p :=
  Nat.cast_le.mpr (Levels.prime_le_norm p)

theorem debt_one (p : Place L₀) : debt 1 p ≤ 2*(prime p:ℝ)⁻¹ := by
  rw [debt,one_mul,exp_log (primeSize_pos _),← div_eq_mul_inv,div_le_div_iff₀
    (sub_pos.mpr (one_lt_primeSize _)) (rat_pos p)]
  linarith only [rat_size p,two_le_primeSize p]

def bonus (K : Type) [Field K] [NumberField K] (X : ℝ) := (24+16*log (X+1))*deg K

theorem ideal_count (hx : 0 ≤ X) (h : ∀ I ∈ A₀, I ≠ 0 ∧ logN I ≤ X) :
    (A₀.card:ℝ) ≤ exp (X + bonus L₀ X) := by
  let B₀ := places L₀ (exp X)
  have hs (I) (hi : I ∈ A₀) : Supported B₀ I := by
    obtain ⟨hne,ht⟩ := h I hi
    refine ⟨hne,fun p hp => mem_places.mpr ?_⟩
    rw [← log_le_iff_le_exp (primeSize_pos _)]
    exact (log_le_log (primeSize_pos p) (Nat.cast_le.mpr (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (norm_nonzero hne)) (map_dvd Ideal.absNorm hp)))).trans ht
  refine (total_bound hs one_pos (fun I hi => (h I hi).2)).trans (exp_le_exp.mpr ?_)
  rw [one_mul]
  apply add_le_add_right
  have ht := prime_sum (P₀ := B₀) hx (fun p hp =>
    (log_le_iff_le_exp (rat_pos p)).mpr ((rat_size p).trans (mem_places.mp hp)))
  refine (sum_le_sum (s := B₀) (fun p _ => debt_one p)).trans ?_
  rw [← Finset.mul_sum,bonus]
  linarith only [ht]


end Counting

end Descent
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

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

namespace Counting
variable {P₀ : Finset (Place L₀)} {p₀ : Place L₀}
    {A₀ : Finset (Ideal (𝓞 L₀))} {I J' : Ideal (𝓞 L₀)}

def overhead (K : Type) [Field K] [NumberField K] := 128*(exp 8192 + 2)*deg K

theorem debt_const (p : Place L₀) : debt (1/64) p ≤ 128 := by
  have ht : 1/128 ≤ exp (1/64*log (primeSize p))-1 := by
    linarith only [log_prime p,add_one_le_exp (1/64*log (primeSize p))]
  rw [debt,div_le_iff₀ (by linarith only [ht] : 0 < exp (1/64*log (primeSize p))-1)]
  linarith

theorem divisor_cost (P₀ : Finset (Place L₀)) :
    ∑ p ∈ P₀, debt (1/64) p ≤ overhead L₀ + (∑ p ∈ P₀, log (primeSize p))/64 := by
  let f (p : Place L₀) := log (primeSize p) ≤ 8192
  rw [← sum_filter_add_sum_filter_not P₀ f (debt (1/64))]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum fun p _ => debt_const p).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have ht := small_rational (P₀ := P₀.filter f)
      (fun p hp => (rat_size p).trans
        ((log_le_iff_le_exp (primeSize_pos p)).mp (mem_filter.mp hp).2))
      (exp_pos 8192).le
    rw [overhead, mul_assoc,mul_comm _ (128:ℝ)]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  rw [Finset.sum_div]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun p => ¬ f p) P₀)
    (fun p _ _ => by linarith [log_prime p]))
  refine sum_le_sum fun p hp => ?_
  have ht : 8192 < log (primeSize p) := lt_of_not_ge (mem_filter.mp hp).2
  linarith only [ht,debt_const p]

theorem divisor_bound (hi : I ≠ 0) (h : ∀ J ∈ A₀, J ∣ I) :
    (A₀.card:ℝ) ≤ exp (logN I/32 + overhead L₀) := by
  let J₀ : NZ L₀ := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hi⟩
  have hs (J) (hj : J ∈ A₀) : Supported (large J₀ 0) J :=
    ⟨ne_zero_of_dvd_ne_zero hi (h J hj),fun p hp => mem_large.mpr
      ⟨Real.log_pos (one_lt_primeSize p),dvd_trans hp (h J hj)⟩⟩
  have hb (J) (hj : J ∈ A₀) : logN J ≤ logN I :=
    log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (norm_nonzero (hs J hj).1))
      (sizeI_of_dvd (J := J₀) (h J hj))
  refine (total_bound hs (show (0:ℝ) < 1/64 by norm_num) hb).trans (exp_le_exp.mpr ?_)
  have ht := sum_log_primes_dvd J₀ (large J₀ 0)
  rw [filter_true_of_mem (fun p hp => (mem_large.mp hp).2)] at ht
  change _ ≤ logN I at ht
  linarith only [ht,divisor_cost (large J₀ 0)]


end Counting

end Descent
end Erdos89.Rotation

end
