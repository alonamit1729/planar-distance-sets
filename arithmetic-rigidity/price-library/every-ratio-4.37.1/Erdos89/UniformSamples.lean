module

public import Erdos89.BoxSpectrum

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

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}

theorem other_prime (h : p₀ ∉ T₀) : IsCoprime p₀.asIdeal (factors T₀) := by
  apply IsCoprime.prod_right
  exact fun q hq => Ideal.isCoprime_iff_sup_eq.mpr
    (p₀.isMaximal.coprime_of_ne q.isMaximal
      (fun e => h (IsDedekindDomain.HeightOneSpectrum.ext e ▸ hq)))

theorem disjoint_factors (h : Disjoint S₀ T₀) : IsCoprime (factors S₀) (factors T₀) :=
  IsCoprime.prod_left fun _ hp => other_prime (disjoint_left.mp h hp)

theorem periodic.required (hm : periodic (I * factors S₀) χ) (h : ¬periodic I χ) :
    ∃ p ∈ S₀, ∀ T, periodic (I * factors T) χ → p ∈ T := by
  induction S₀ using Finset.induction_on with
  | empty => simp [factors] at hm; exact (h hm).elim
  | @insert p A hp ih =>
    by_cases hA : periodic (I*factors A) χ
    · obtain ⟨q,hq,hq'⟩ := ih hA
      exact ⟨q,mem_insert_of_mem hq,hq'⟩
    refine ⟨p,mem_insert_self _ _,fun T ht => ?_⟩
    by_contra hpt
    have e : p.asIdeal ⊔ factors T = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.mp (other_prime hpt)
    have h1 : periodic (I*factors A*p.asIdeal) χ := by
      rw [mul_assoc,mul_comm (factors A)]
      simpa only [factors,prod_insert hp] using hm
    have h2 : periodic (I*factors A*factors T) χ := by
      rw [mul_right_comm]
      exact ht.mono Ideal.mul_le_left
    have hh := h1.sup h2
    rw [← Ideal.mul_sup,e,Ideal.mul_top] at hh
    exact hA hh

def attachI (I₀ : NZ F.K) (T : Finset (Place F.K)) := I₀ * packet T 1

theorem attach_val (I₀ : NZ F.K) (T : Finset (Place F.K)) :
    (attachI I₀ T).val = I₀.val * factors T := by
  change I₀.val * (packet T 1).val = _
  simp only [packet_val,pow_one,factors]

theorem attach_log (I₀ : NZ F.K) (T : Finset (Place F.K)) :
    logN (attachI I₀ T).val = logN I₀.val + price T := by
  change logN (I₀.val * (packet T 1).val) = _
  rw [logN_mul (nz _) (nz _),packet_log]

theorem attach_twice (I₀ : NZ F.K) (h : Disjoint S₀ T₀) :
    attachI I₀ (S₀ ∪ T₀) = attachI (attachI I₀ S₀) T₀ := by
  apply Subtype.ext
  simp only [attach_val,factors,prod_union h,mul_assoc]

def prob (S₀ : Finset (Place L₀)) := ∏ p ∈ S₀, chance p

theorem prob_pos (T : Finset (Place L₀)) : 0 < prob T :=
  prod_pos (fun _ _ => chance_pos _)

theorem prob_union {T U : Finset (Place L₀)} (h : Disjoint T U) :
    prob (T ∪ U) = prob T * prob U := prod_union h

theorem prob_val (T : Finset (Place L₀)) : prob T = exp (-price T) := by
  simp only [prob,price,chance,exp_neg,exp_sum,prod_inv_distrib,exp_log (primeSize_pos _)]

theorem prob_powerset (T : Finset (Place L₀)) :
    ∑ S ∈ T.powerset, prob S ≤ exp (volume T) := by
  rw [volume,exp_sum]
  unfold prob
  rw [← prod_one_add]
  apply prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (chance_pos _).le)
  exact fun i _ => by linarith [add_one_le_exp (chance i)]

theorem attach_prob (I₀ : NZ F.K) (T : Finset (Place F.K)) :
    (sizeI (attachI I₀ T))⁻¹ = (sizeI I₀)⁻¹ * prob T := by
  rw [attachI,sizeI_mul,packet_size,prob_val,exp_neg,mul_inv, Nat.cast_one,one_mul]

def novel (I₀ : NZ F.K) (T : Finset (Place F.K)) :=
  spectrum (attachI I₀ T) \ spectrum I₀

theorem novel_witness (h : χ ∈ novel I₀ S₀) :
    ∃ p ∈ S₀, ∀ T, χ ∈ novel I₀ T → p ∈ T := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp h
  rw [mem_spectrum,attach_val] at hm
  obtain ⟨p,hp,hh⟩ := hm.required (mt mem_spectrum.mpr hn)
  exact ⟨p,hp,fun T ht => hh T (by
    rw [← attach_val,← mem_spectrum]; exact (mem_sdiff.mp ht).1)⟩

theorem novel_short (h : χ ∈ novel I₀ S₀)
    (hl : logN I₀.val + price S₀ ≤ Λ/16) : Short Λ χ :=
  ⟨_,by rwa [attach_log],(mem_sdiff.mp h).1⟩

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

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}

theorem p_cost (hp : Y ≤ log (primeSize p₀)) : chance p₀ ≤ exp (-Y) := by
  rw [chance,exp_neg]
  exact (inv_le_inv₀ (primeSize_pos _) (exp_pos _)).mpr ((le_log_iff_exp_le (primeSize_pos _)).mp hp)

theorem required_bound (h : 𝒟 ⊆ S₀.powerset) (hp : ∀ T ∈ 𝒟, p₀ ∈ T) :
    ∑ T ∈ 𝒟, prob T ≤ chance p₀ * exp (volume S₀) := by
  let g := fun T : Finset (Place F.K) => T.erase p₀
  have h1 : Set.InjOn g (𝒟 : Set (Finset (Place F.K))) := by
    intro x hx y hy e
    have he := congrArg (insert p₀) e
    simpa only [g,insert_erase (hp x hx),insert_erase (hp y hy)] using he
  have h2 : 𝒟.image g ⊆ S₀.powerset := by
    intro _ ht
    obtain ⟨T,hT,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp (h hT)))
  calc
    _ = chance p₀ * ∑ T ∈ 𝒟.image g, prob T := by
      rw [sum_image h1,mul_sum]
      exact sum_congr rfl (fun T hT => (mul_prod_erase T chance (hp T hT)).symm)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg h2 (fun T _ _ => (prob_pos T).le)).trans
        (prob_powerset S₀)) (chance_pos _).le

theorem novel_mass (h : 𝒟 ⊆ S₀.powerset)
    (hp : ∀ p ∈ S₀, Y ≤ log (primeSize p)) (hc : χ ∈ 𝒟.biUnion (novel I₀)) :
    ∑ T ∈ 𝒟 with χ ∈ novel I₀ T, prob T ≤ exp (volume S₀ - Y) := by
  obtain ⟨T,hT,ht⟩ := mem_biUnion.mp hc
  obtain ⟨p,hp',hr⟩ := novel_witness ht
  have hy := p_cost (hp p (mem_powerset.mp (h hT) hp'))
  rw [sub_eq_neg_add,exp_add]
  exact (required_bound ((filter_subset _ _).trans h)
    (fun A hA => hr A (mem_filter.mp hA).2)).trans
    (mul_le_mul_of_nonneg_right hy (exp_pos _).le)

theorem reverse_sum {ι ι' : Type} (S : Finset ι) (t : ι → Finset ι')
    (a : ι → ℝ) (b : ι' → ℝ) :
    ∑ i ∈ S, a i * ∑ j ∈ t i, b j =
    ∑ j ∈ S.biUnion t, (∑ i ∈ S with j ∈ t i, a i) * b j := by
  simp only [sum_filter,mul_sum,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := S.biUnion t)]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter]
  have h : (S.biUnion t).filter (· ∈ t i) = t i := by
    ext j
    exact mem_filter.trans ⟨And.right,fun hj => ⟨mem_biUnion.mpr ⟨i,hi,hj⟩,hj⟩⟩
  rw [h]

theorem summed_cost {f : Frequency F → ℝ} (hn : ∀ χ, 0 ≤ f χ)
    (hf : ∀ 𝒳, (∀ χ ∈ 𝒳, Short Λ χ) → ∑ χ ∈ 𝒳, f χ ≤ C)
    (h : 𝒟 ⊆ S₀.powerset) (hp : ∀ p ∈ S₀, Y ≤ log (primeSize p))
    (hl : ∀ T ∈ 𝒟, logN I₀.val + price T ≤ Λ/16) :
    ∑ T ∈ 𝒟, prob T * ∑ χ ∈ novel I₀ T, f χ ≤ exp (volume S₀ - Y) * C := by
  rw [reverse_sum]
  apply le_trans (b := exp (volume S₀ - Y) * ∑ χ ∈ 𝒟.biUnion (novel I₀), f χ)
  · rw [mul_sum]
    exact sum_le_sum fun χ hχ => mul_le_mul_of_nonneg_right (novel_mass h hp hχ) (hn χ)
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply hf
  intro χ hχ
  obtain ⟨T,hT,ht⟩ := mem_biUnion.mp hχ
  exact novel_short ht (hl T hT)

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

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}

variable {A₁ : Finset α} {B₁ : Finset ι₀} {r₁ : α → ℂ} {r₂ : ι₀ → ℂ}

def massAt (A : Finset α) (r : α → ℂ) (χ : Frequency F) : ℂ := ∑ x ∈ A, wave χ (r x)

def billAt (A : Finset α) (r : α → ℂ) (B : Finset ι₀) (t : ι₀ → ℂ) (χ : Frequency F) :=
  ‖massAt A r χ‖ * ‖massAt B t χ‖

def SumBound (F : StableField) (Λ C : ℝ) (A : Finset α) (r : α → ℂ) (B : Finset ι₀)
    (t : ι₀ → ℂ) :=
  ∀ 𝒳 : Finset (Frequency F), (∀ χ ∈ 𝒳, Short Λ χ) → ∑ χ ∈ 𝒳, billAt A r B t χ ≤ C

theorem SumBound.nonneg (h : SumBound F Λ C A₁ r₁ B₁ r₂) : 0 ≤ C := by
  simpa using h ∅ (by simp)

def Classes (F : StableField) (Λ H : ℝ) (A : Finset α) (r : α → ℂ) :=
  ∀ 𝒳 : Finset (Frequency F), (∀ χ ∈ 𝒳, Short Λ χ) → ∑ χ ∈ 𝒳, ‖massAt A r χ‖^2 ≤ H

theorem Classes.pair (ha : Classes F Λ H A₁ r₁) (hb : Classes F Λ K B₁ r₂) :
    SumBound F Λ (√H * √K) A₁ r₁ B₁ r₂ := by
  intro 𝒳 h𝒳
  apply (Real.sum_mul_le_sqrt_mul_sqrt 𝒳
    (fun χ => ‖massAt A₁ r₁ χ‖) (fun χ => ‖massAt B₁ r₂ χ‖)).trans
  exact mul_le_mul (Real.sqrt_le_sqrt (ha 𝒳 h𝒳)) (Real.sqrt_le_sqrt (hb 𝒳 h𝒳))
    (sqrt_nonneg _) (sqrt_nonneg _)

theorem Span.classes (env : Span F M₀ Λ) (h : Set.InjOn r₁ ↑A₁)
    (hs : ∀ x ∈ A₁, Whole F (r₁ x) (radius F M₀ Λ)) :
    Classes F Λ (exp (Λ+4*M₀^2) * A₁.card) A₁ r₁ := by
  have hi : A₁.image r₁ ⊆ cube F (radius F M₀ Λ) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_cube.mpr (hs _ hx)
  intro 𝒳 h𝒳
  simpa only [one_mul,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one,
    card_image_of_injOn h,sum_image h,massAt] using env.spectrum_bound h𝒳 hi (fun _ => 1)

theorem Span.pair (env : Span F M₀ Λ) (ha : Set.InjOn r₁ ↑A₁)
    (hs : ∀ x ∈ A₁, Whole F (r₁ x) (radius F M₀ Λ))
    (hb : Set.InjOn r₂ ↑B₁) (ht : ∀ x ∈ B₁, Whole F (r₂ x) (radius F M₀ Λ)) :
    SumBound F Λ (exp (Λ+4*M₀^2) * (√(A₁.card:ℝ) * √(B₁.card:ℝ))) A₁ r₁ B₁ r₂ := by
  have h := (env.classes ha hs).pair (env.classes hb ht)
  rw [Real.sqrt_mul (exp_pos _).le,Real.sqrt_mul (exp_pos _).le,mul_mul_mul_comm,
    Real.mul_self_sqrt (exp_pos _).le] at h
  exact h

def collision (I : NZ F.K) (r : α → ℂ) (t : ι₀ → ℂ) (x : α × ι₀) : ℝ :=
  if reprZ F (r x.1) - reprZ F (t x.2) ∈ I.val then 1 else 0

def sample (F : StableField) (r : α → ℂ) (t : ι₀ → ℂ) (x : α × ι₀) (p : Place F.K) : ℝ :=
  if reprZ F (r x.1) - reprZ F (t x.2) ∈ p.asIdeal then 1 else 0

theorem collision_nonneg (I₀ : NZ F.K) (x : α × ι₀) : 0 ≤ collision I₀ r₁ r₂ x := by
  unfold collision; split <;> simp

theorem sample_range (F : StableField) (x : α × ι₀) (p : Place F.K) :
    sample F r₁ r₂ x p ∈ Set.Icc (0:ℝ) 1 := by unfold sample; split <;> simp

theorem collision_transform (I₀ : NZ F.K) (A₁ : Finset α) (r₁ : α → ℂ)
    (B₁ : Finset ι₀) (r₂ : ι₀ → ℂ) :
    ((∑ x ∈ A₁ ×ˢ B₁, collision I₀ r₁ r₂ x : ℝ) : ℂ) =
    (↑(sizeI I₀) : ℂ)⁻¹ *
      ∑ χ ∈ spectrum I₀, massAt A₁ r₁ χ * conj (massAt B₁ r₂ χ) := by
  have he (χ : Frequency F) : massAt A₁ r₁ χ * conj (massAt B₁ r₂ χ) =
      ∑ x ∈ A₁ ×ˢ B₁, wave χ (r₁ x.1) * conj (wave χ (r₂ x.2)) := by
    rw [massAt,massAt,map_sum,sum_mul_sum,sum_product]
  simp_rw [he]
  rw [sum_comm, mul_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold wave
  rw [fourier,collision]
  split
  · rw [Complex.ofReal_one,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (sizeI_pos _).ne')]
  · rw [Complex.ofReal_zero,mul_zero]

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

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}

variable {A₁ : Finset α} {B₁ : Finset ι₀} {r₁ : α → ℂ} {r₂ : ι₀ → ℂ}

def incidence (I₀ : NZ F.K) (A₁ : Finset α) (r₁ : α → ℂ)
    (B₁ : Finset ι₀) (r₂ : ι₀ → ℂ) := ∑ x ∈ A₁ ×ˢ B₁, collision I₀ r₁ r₂ x

theorem incidence_nonneg (I₀ : NZ F.K) : 0 ≤ incidence I₀ A₁ r₁ B₁ r₂ :=
  sum_nonneg (fun x _ => collision_nonneg I₀ x)

theorem bill_nonneg (χ : Frequency F) : 0 ≤ billAt A₁ r₁ B₁ r₂ χ :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem norm_charge (𝒳 : Finset (Frequency F)) :
    ‖∑ χ ∈ 𝒳, massAt A₁ r₁ χ * conj (massAt B₁ r₂ χ)‖ ≤
      ∑ χ ∈ 𝒳, billAt A₁ r₁ B₁ r₂ χ := by
  apply (norm_sum_le _ _).trans
  simp [billAt]

theorem SumBound.incidence_bound (hb : SumBound F Λ C A₁ r₁ B₁ r₂)
    (hl : logN I₀.val ≤ Λ/16) : incidence I₀ A₁ r₁ B₁ r₂ ≤ (sizeI I₀)⁻¹ * C := by
  have hn : incidence I₀ A₁ r₁ B₁ r₂ = ‖(incidence I₀ A₁ r₁ B₁ r₂:ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (incidence_nonneg _)]
  rw [hn,incidence,collision_transform,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sizeI_pos _)]
  exact mul_le_mul_of_nonneg_left ((norm_charge _).trans
    (hb _ (fun _ h => ⟨_,hl,h⟩))) (inv_pos.mpr (sizeI_pos _)).le

theorem spectrum_grows (I₀ : NZ F.K) (T : Finset (Place F.K)) :
    spectrum I₀ ⊆ spectrum (attachI I₀ T) :=
  fun _ h => mem_spectrum.mpr ((mem_spectrum.mp h).mono Ideal.mul_le_left)

theorem extra_bound (I₀ : NZ F.K) (T : Finset (Place F.K)) :
    |incidence (attachI I₀ T) A₁ r₁ B₁ r₂ - incidence I₀ A₁ r₁ B₁ r₂ * prob T| ≤
      (sizeI I₀)⁻¹ * (prob T * ∑ χ ∈ novel I₀ T, billAt A₁ r₁ B₁ r₂ χ) := by
  let f := fun χ : Frequency F => massAt A₁ r₁ χ * conj (massAt B₁ r₂ χ)
  have he : ((incidence (attachI I₀ T) A₁ r₁ B₁ r₂ -
      incidence I₀ A₁ r₁ B₁ r₂ * prob T : ℝ):ℂ) =
      (↑((sizeI I₀)⁻¹ * prob T) : ℂ) * ∑ χ ∈ novel I₀ T, f χ := by
    rw [Complex.ofReal_sub,Complex.ofReal_mul,incidence,incidence,
      collision_transform,collision_transform,novel,sum_sdiff_eq_sub (spectrum_grows _ _),
      ← Complex.ofReal_inv,attach_prob]
    unfold f
    push_cast
    ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos (inv_pos.mpr (sizeI_pos _)) (prob_pos _)),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_charge _) (mul_pos (inv_pos.mpr
    (sizeI_pos _)) (prob_pos _)).le

theorem SumBound.extra (hb : SumBound F Λ C A₁ r₁ B₁ r₂)
    (h : 𝒟 ⊆ S₀.powerset) (hp : ∀ p ∈ S₀, Y ≤ log (primeSize p))
    (hl : ∀ T ∈ 𝒟, logN I₀.val + price T ≤ Λ/16) :
    ∑ T ∈ 𝒟, |incidence (attachI I₀ T) A₁ r₁ B₁ r₂ - incidence I₀ A₁ r₁ B₁ r₂ * prob T| ≤
      ((sizeI I₀)⁻¹ * C) * exp (volume S₀ - Y) := by
  apply (sum_le_sum (fun T _ => extra_bound (A₁ := A₁) (r₁ := r₁) (B₁ := B₁)
    (r₂ := r₂) I₀ T)).trans
  rw [← mul_sum, mul_assoc,mul_comm C]
  exact mul_le_mul_of_nonneg_left (summed_cost bill_nonneg hb h hp hl)
    (inv_pos.mpr (sizeI_pos _)).le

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

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}

variable {A₁ : Finset α} {B₁ : Finset ι₀} {r₁ : α → ℂ} {r₂ : ι₀ → ℂ}

open Bonferroni
variable {Ω : Type} {R₀ : Finset Ω} {w₁ w₂ : Ω → ℝ} {f : Ω → Place F.K → ℝ}

theorem factors_mem {T : Finset (Place F.K)} :
    v₀ ∈ factors T ↔ ∀ p ∈ T, v₀ ∈ p.asIdeal := by
  have hv : (packet T 1).val = factors T := by simp only [packet_val,pow_one,factors]
  rw [← hv,← Ideal.span_singleton_le_iff_mem,← Ideal.dvd_iff_le,packet_iff]
  simp only [pow_one,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]

def Free (I₀ : NZ F.K) (S₀ : Finset (Place F.K)) :=
  ∀ p ∈ S₀, IsCoprime I₀.val p.asIdeal

theorem Free.mono (h : Free I₀ S₀) (ht : T₀ ⊆ S₀) : Free I₀ T₀ :=
  fun _ hp => h _ (ht hp)

theorem Free.attach (h : Free I₀ S₀) (ht : Disjoint S₀ T₀) : Free (attachI I₀ T₀) S₀ := by
  intro p hp
  rw [attach_val]
  exact (h _ hp).mul_left (other_prime (disjoint_left.mp ht hp)).symm

theorem Free.product (h : Free I₀ S₀) (x : α × ι₀) :
    collision I₀ r₁ r₂ x * ∏ p ∈ S₀, sample F r₁ r₂ x p =
      collision (attachI I₀ S₀) r₁ r₂ x := by
  have hh : IsCoprime I₀.val (factors S₀) := IsCoprime.prod_right h
  unfold sample collision
  rw [prod_boole,attach_val,Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.mp hh),
    Submodule.mem_inf,factors_mem]
  split_ifs <;> simp_all only [one_mul,zero_mul] <;> tauto

/-- Uniformity after adjoining any disjoint list of smaller congruences. -/
def Flat (R : Finset Ω) (f : Ω → Place F.K → ℝ) (S : Finset (Place F.K))
    (K C : ℝ) (w : Ω → ℝ) : Prop :=
  ∀ (U V : Finset (Place F.K)), U ⊆ S → V ⊆ S → Disjoint U V →
    ∀ 𝒟 ⊆ V.powerset, (∀ T ∈ 𝒟, price U + price T ≤ K) →
    ∀ Y, (∀ p ∈ V, Y ≤ log (primeSize p)) →
      totalError (fun x => w x * ∏ p ∈ U, f x p) f
        (∑ x ∈ R, w x * ∏ p ∈ U, f x p) chance 𝒟 R ≤
        (C * prob U) * exp (volume V - Y)

structure Regular (R : Finset Ω) (f : Ω → Place F.K → ℝ) (S : Finset (Place F.K))
    (K C : ℝ) (w : Ω → ℝ) : Prop where
  flat : Flat R f S K C w
  nonneg : ∀ x ∈ R, 0 ≤ w x
  mass : ∑ x ∈ R, w x ≤ C
  data : ∀ x ∈ R, ∀ p ∈ S, f x p ∈ Set.Icc 0 1

theorem SumBound.regular (hb : SumBound F Λ C A₁ r₁ B₁ r₂) (hf : Free I₀ S₀)
    (hk : 0 ≤ K) (hl : logN I₀.val + K ≤ Λ/16) :
    Regular (A₁ ×ˢ B₁) (sample F r₁ r₂) S₀ K ((sizeI I₀)⁻¹*C) (collision I₀ r₁ r₂) := by
  refine ⟨?_,fun x _ => collision_nonneg _ x,hb.incidence_bound (by linarith),
    fun x _ p _ => sample_range _ x p⟩
  intro U V hu hv hd 𝒟 h𝒟 hs y hy
  have hl' : ∀ T ∈ 𝒟, logN (attachI I₀ U).val + price T ≤ Λ/16 := by
    intro T hT
    rw [attach_log]
    linarith [hs T hT]
  have he := hb.extra h𝒟 hy hl'
  have ft := (hf.mono hv).attach hd.symm
  unfold totalError
  simp_rw [(hf.mono hu).product]
  rw [attach_prob,mul_right_comm _ (prob U) C] at he
  refine (le_of_eq ?_).trans he
  refine sum_congr rfl fun T hT => ?_
  simp_rw [(ft.mono (mem_powerset.mp (h𝒟 hT))).product]
  rfl

end Wide

end Signal
end Erdos89.Rotation

end
