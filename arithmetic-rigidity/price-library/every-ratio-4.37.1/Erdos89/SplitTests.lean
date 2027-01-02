module

public import Erdos89.BoxSieve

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

variable {A₁ : Finset α} {B₁ : Finset ι₀} {r₁ : α → ℂ} {r₂ : ι₀ → ℂ}

variable {E₁ : Finset (α × ι₀)} {Z₁ : Finset ℂ} {r₃ : ℂ → ℂ}

/-- Norm estimate on a set of distinct samples, with arbitrary coefficients. -/
theorem Span.pullback (env : Span F M₀ Λ) (h : Set.InjOn r₁ ↑A₁)
    (hs : ∀ x ∈ A₁, Whole F (r₁ x) (radius F M₀ Λ))
    (hχ : ∀ χ ∈ 𝒳, Short Λ χ) (d : α → ℂ) :
    ∑ χ ∈ 𝒳, ‖∑ x ∈ A₁, d x * wave χ (r₁ x)‖^2 ≤
      exp (Λ+4*M₀^2) * ∑ x ∈ A₁, ‖d x‖^2 := by
  let w := fun z : ℂ => if hz : ∃ x ∈ A₁, r₁ x = z then d hz.choose else 0
  have hw (x : α) (hx : x ∈ A₁) : w (r₁ x) = d x := by
    have e : ∃ y ∈ A₁, r₁ y = r₁ x := ⟨x,hx,rfl⟩
    rw [show w (r₁ x) = _ from dif_pos e,h e.choose_spec.1 hx e.choose_spec.2]
  have hi : A₁.image r₁ ⊆ cube F (radius F M₀ Λ) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_cube.mpr (hs _ hx)
  have e := env.spectrum_bound hχ hi w
  simp_rw [sum_image h] at e
  have h1 (χ : Frequency F) :
      ∑ x ∈ A₁, w (r₁ x) * wave χ (r₁ x) = ∑ x ∈ A₁, d x * wave χ (r₁ x) :=
    sum_congr rfl fun x hx => by rw [hw x hx]
  have h2 : ∑ x ∈ A₁, ‖w (r₁ x)‖^2 = ∑ x ∈ A₁, ‖d x‖^2 :=
    sum_congr rfl fun x hx => by rw [hw x hx]
  simpa only [h1,h2] using e

def pairWave (E₁ : Finset (α × ι₀)) (r₁ : α → ℂ) (r₂ : ι₀ → ℂ)
    (ξ : Frequency F × Frequency F) :=
  ∑ x ∈ E₁, wave ξ.1 (r₁ x.1) * wave ξ.2 (r₂ x.2)

theorem Span.tensor (env : Span F M₀ Λ) (h : Set.InjOn r₁ ↑A₁)
    (hs : ∀ x ∈ A₁, Whole F (r₁ x) (radius F M₀ Λ))
    (h' : Set.InjOn r₂ ↑B₁) (ht : ∀ x ∈ B₁, Whole F (r₂ x) (radius F M₀ Λ))
    (he : E₁ ⊆ A₁ ×ˢ B₁) (hχ : ∀ χ ∈ 𝒳, Short Λ χ) (hψ : ∀ ψ ∈ 𝒴, Short Λ ψ) :
    ∑ ξ ∈ 𝒳 ×ˢ 𝒴, ‖pairWave E₁ r₁ r₂ ξ‖^2 ≤
      exp (Λ+4*M₀^2)^2 * (A₁.card*B₁.card:ℝ) := by
  let D := fun x => B₁.filter fun y => (x,y) ∈ E₁
  let G := exp (Λ+4*M₀^2)
  have hp : 0 ≤ G := (exp_pos _).le
  have e (χ ψ : Frequency F) : pairWave E₁ r₁ r₂ (χ,ψ) =
      ∑ x ∈ A₁, massAt (D x) r₂ ψ * wave χ (r₁ x) := by
    have hs' : E₁ = (A₁ ×ˢ B₁).filter (· ∈ E₁) := by
      ext x
      exact ⟨fun hx => mem_filter.mpr ⟨he hx,hx⟩,fun hx => (mem_filter.mp hx).2⟩
    unfold pairWave
    conv_lhs => rw [hs',sum_filter,sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [massAt,mul_comm,mul_sum]
    simp only [D,sum_filter]
  rw [sum_product,sum_comm]
  simp_rw [e]
  calc
    _ ≤ ∑ ψ ∈ 𝒴, G * ∑ x ∈ A₁, ‖massAt (D x) r₂ ψ‖ ^ 2 :=
      sum_le_sum fun ψ _ => env.pullback h hs hχ (fun x => massAt (D x) r₂ ψ)
    _ = G * ∑ x ∈ A₁, ∑ ψ ∈ 𝒴, ‖massAt (D x) r₂ ψ‖ ^ 2 := by rw [← mul_sum,sum_comm]
    _ ≤ G * ∑ _ ∈ A₁, G*B₁.card := by
      apply mul_le_mul_of_nonneg_left _ hp
      refine sum_le_sum fun x _ => ?_
      have hd : D x ⊆ B₁ := filter_subset _ _
      exact (env.classes (h'.mono hd) (fun y hy => ht _ (hd hy)) 𝒴 hψ).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hd)) hp)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; unfold G; ring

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

variable {E₁ : Finset (α × ι₀)} {Z₁ : Finset ℂ} {r₃ : ℂ → ℂ}

/-! Opposite choices of sides for the two legs give disjoint prime support. -/

def restrict (v : 𝓞 F.K) (χ : Frequency F) :=
  χ.compAddMonoidHom (AddMonoidHom.mulLeft v)

theorem restricted (v : 𝓞 F.K) (χ : Frequency F) (w : 𝓞 F.K) :
    restrict v χ w = χ (v*w) := rfl

theorem Short.restrict (h : Short Λ χ) (v : 𝓞 F.K) :
    Short Λ (Wide.restrict v χ) := by
  obtain ⟨I,hI,h⟩ := h
  exact ⟨I,hI,mem_spectrum.mpr (fun x hx => mem_spectrum.mp h _ (I.val.mul_mem_left v hx))⟩

def parts (v w : 𝓞 F.K) (χ : Frequency F) := (restrict v χ, restrict w χ)

theorem parts_inj (he : v₀+w₀ = 1) : Function.Injective (parts v₀ w₀) := by
  have eq (χ : Frequency F) (x : 𝓞 F.K) : (parts v₀ w₀ χ).1 x * (parts v₀ w₀ χ).2 x = χ x := by
    change χ (v₀*x) * χ (w₀*x) = χ x
    rw [← AddChar.map_add_eq_mul,← add_mul,he,one_mul]
  intro χ ψ h
  exact AddChar.ext _ _ fun x => by rw [← eq χ,← eq ψ,h]

def crt (v w : 𝓞 F.K) (r₁ : α → ℂ) (r₂ : ι₀ → ℂ) (x : α × ι₀) :=
  F.evalC (v*reprZ F (r₁ x.1)+w*reprZ F (r₂ x.2))

theorem crt_mass (χ : Frequency F) :
    massAt E₁ (crt v₀ w₀ r₁ r₂) χ = pairWave E₁ r₁ r₂ (parts v₀ w₀ χ) := by
  refine sum_congr rfl fun x _ => ?_
  rw [crt,at_eval,AddChar.map_add_eq_mul]
  rfl

theorem Span.pair_classes (env : Span F M₀ Λ) (h : Set.InjOn r₁ ↑A₁)
    (hs : ∀ x ∈ A₁, Whole F (r₁ x) (radius F M₀ Λ))
    (h' : Set.InjOn r₂ ↑B₁) (ht : ∀ x ∈ B₁, Whole F (r₂ x) (radius F M₀ Λ))
    (he : E₁ ⊆ A₁ ×ˢ B₁) (hw : v₀+w₀ = 1) :
    Classes F Λ (exp (Λ+4*M₀^2)^2 * (A₁.card*B₁.card:ℝ)) E₁ (crt v₀ w₀ r₁ r₂) := by
  intro 𝒳 hχ
  have ho (z : 𝓞 F.K) : ∀ ψ ∈ 𝒳.image (restrict z), Short Λ ψ := by
    intro ψ hψ
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hψ
    exact (hχ _ hx).restrict _
  have hu : 𝒳.image (parts v₀ w₀) ⊆ 𝒳.image (restrict v₀) ×ˢ 𝒳.image (restrict w₀) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
  refine le_trans ?_ (env.tensor h hs h' ht he (ho v₀) (ho w₀))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _))
  rw [sum_image (parts_inj hw).injOn]
  simp only [crt_mass]
  exact le_rfl

theorem Span.two_ends (env : Span F M₀ Λ) (h : Set.InjOn r₁ ↑A₁)
    (hs : ∀ x ∈ A₁, Whole F (r₁ x) (radius F M₀ Λ))
    (h' : Set.InjOn r₂ ↑B₁) (ht : ∀ x ∈ B₁, Whole F (r₂ x) (radius F M₀ Λ))
    (h₃ : Set.InjOn r₃ ↑Z₁) (ht₃ : ∀ x ∈ Z₁, Whole F (r₃ x) (radius F M₀ Λ))
    (he : E₁ ⊆ A₁ ×ˢ B₁) (hw : v₀+w₀ = 1)
    (ha : (A₁.card:ℝ) ≤ exp Λ) (hb : (B₁.card:ℝ) ≤ exp Λ) (hc : (Z₁.card:ℝ) ≤ exp Λ) :
    SumBound F Λ (exp (3*Λ+6*M₀^2)) E₁ (crt v₀ w₀ r₁ r₂) Z₁ r₃ := by
  intro 𝒳 hχ
  apply ((env.pair_classes h hs h' ht he hw).pair (env.classes h₃ ht₃) 𝒳 hχ).trans
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  calc
    _ ≤ exp (Λ+4*M₀^2)^2 * (exp Λ * exp Λ) * (exp (Λ+4*M₀^2) * exp Λ) := by gcongr
    _ = _ := by simp only [← exp_nat_mul,← exp_add]; congr 1; push_cast; ring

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

variable {E₁ : Finset (α × ι₀)} {Z₁ : Finset ℂ} {r₃ : ℂ → ℂ}

theorem collision_one (x : α × ι₀) :
    collision (1 : NZ F.K) r₁ r₂ x = 1 := by
  unfold collision
  change (if _ ∈ (1 : Ideal (𝓞 F.K)) then _ else _) = _
  rw [Ideal.one_eq_top,if_pos Submodule.mem_top]

theorem free_unit (S₀ : Finset (Place F.K)) : Free 1 S₀ := by
  intro p _
  apply Ideal.isCoprime_iff_sup_eq.mpr
  change 1 ⊔ p.asIdeal = ⊤
  rw [Ideal.one_eq_top,top_sup_eq]

theorem SumBound.plain (hb : SumBound F Λ C A₁ r₁ B₁ r₂)
    (hl : 0 ≤ Λ) (hd : Interval S₀ Λ Y) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Estimate (∑ x ∈ A₁ ×ˢ B₁, survive a S₀ (sample F r₁ r₂ x))
      (A₁.card*B₁.card) (model a S₀) (exp (-Y/2)*C) := by
  have hi : logN (1 : NZ F.K).val ≤ Λ/32 := by
    change logN (1 : Ideal (𝓞 F.K)) ≤ _
    rw [logN,map_one,Nat.cast_one,log_one]
    positivity
  simpa only [measure,incidence,collision_one,one_mul,sum_const,nsmul_eq_mul,mul_one,
    sizeI_one,inv_one,card_product,Nat.cast_mul] using hb.sieve hd (free_unit S₀) hi ha ha'

def gate (F : StableField) (S₀ : Finset (Place F.K)) (r : α → ℂ) (t : ι₀ → ℂ)
    (x : α) (z : ι₀) :=
  survive 1 S₀ (sample F r t (x,z))

theorem gate_split (he : v₀+w₀ = 1) (hv : v₀ ∈ factors T₀) (hw : w₀ ∈ factors S₀)
    (hd : Disjoint S₀ T₀) (t : α × ι₀) (z : ℂ) :
    survive 1 (S₀ ∪ T₀) (sample F (crt v₀ w₀ r₁ r₂) r₃ (t,z)) =
      gate F S₀ r₁ r₃ t.1 z * gate F T₀ r₂ r₃ t.2 z := by
  let x := reprZ F (r₁ t.1)
  let y := reprZ F (r₂ t.2)
  let c := reprZ F (crt v₀ w₀ r₁ r₂ t)
  have e : c = v₀*x + w₀*y := rep_eval F _
  have hs : ∀ p ∈ S₀, c-x ∈ p.asIdeal := by
    intro p hp
    rw [e,show v₀*x + w₀*y - x = (y-x)*w₀ by linear_combination x*he]
    exact p.asIdeal.mul_mem_left _ (factors_mem.mp hw p hp)
  have ht : ∀ p ∈ T₀, c-y ∈ p.asIdeal := by
    intro p hp
    rw [e,show v₀*x + w₀*y - y = (x-y)*v₀ by linear_combination y*he]
    exact p.asIdeal.mul_mem_left _ (factors_mem.mp hv p hp)
  have hh (p : Place F.K) (v) (h : c-v ∈ p.asIdeal) :
      c - reprZ F (r₃ z) ∈ p.asIdeal ↔ v - reprZ F (r₃ z) ∈ p.asIdeal := by
    rw [← Ideal.Quotient.eq,← Ideal.Quotient.eq,Ideal.Quotient.eq.mpr h]
  rw [survive_union _ hd]
  unfold gate survive Bonferroni.avoid Bonferroni.scale sample
  congr 1
  · apply prod_congr rfl
    intro p hp
    rw [hh p x (hs p hp)]
  · apply prod_congr rfl
    intro p hp
    rw [hh p y (ht p hp)]

theorem Span.split_test (env : Span F M₀ Λ) (h : Set.InjOn r₁ ↑A₁)
    (hs : ∀ x ∈ A₁, Whole F (r₁ x) (radius F M₀ Λ))
    (h' : Set.InjOn r₂ ↑B₁) (ht : ∀ x ∈ B₁, Whole F (r₂ x) (radius F M₀ Λ))
    (h₃ : Set.InjOn r₃ ↑Z₁) (ht₃ : ∀ x ∈ Z₁, Whole F (r₃ x) (radius F M₀ Λ))
    (he : E₁ ⊆ A₁ ×ˢ B₁) (hd : Disjoint S₀ T₀) (hi : Interval (S₀ ∪ T₀) Λ Y)
    (ha : (A₁.card:ℝ) ≤ exp Λ) (hb : (B₁.card:ℝ) ≤ exp Λ) (hc : (Z₁.card:ℝ) ≤ exp Λ) :
    Estimate (∑ t ∈ E₁ ×ˢ Z₁,
        gate F S₀ r₁ r₃ t.1.1 t.2 * gate F T₀ r₂ r₃ t.1.2 t.2)
      (E₁.card * Z₁.card) (model 1 (S₀ ∪ T₀)) (exp (-Y/2)*exp (3*Λ+6*M₀^2)) := by
  have hcop := Ideal.isCoprime_iff_sup_eq.mp (disjoint_factors hd.symm)
  have hm : (1 : 𝓞 F.K) ∈ factors T₀ ⊔ factors S₀ := by rw [hcop]; exact Submodule.mem_top
  obtain ⟨v,hv,w,hw,heq⟩ := Submodule.mem_sup.mp hm
  have hh := (env.two_ends h hs h' ht h₃ ht₃ he heq ha hb hc).plain
    (by linarith [env.large]) hi zero_le_one le_rfl
  simpa only [gate_split heq hv hw hd] using hh

end Wide

end Signal
end Erdos89.Rotation

end
