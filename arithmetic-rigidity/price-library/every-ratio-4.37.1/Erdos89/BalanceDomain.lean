module

public import Erdos89.SplitWeights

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

structure Angle (F : StableField) (u : ℂ) : Prop where
  field : u ∈ F.K
  unit : ‖u‖ = 1
  nonreal : Nonreal F

theorem angle_of_move (rm : Room P F H) (hf : Nonreal F) (hc : c ∈ All P) (o : Bool) :
    Angle F (move o c).u := ⟨move_mem rm hc o,unit_move o hc,hf⟩

theorem Angle.ne (hu : Angle F u) : u ≠ 0 := nz_of_unit hu.unit

theorem Angle.rev (hu : Angle F u) (p : Place F.K) :
    step F u (F.mirror.act p) = -step F u p := reverse_order hu.nonreal hu.field hu.unit p

theorem Angle.denom_exists (hu : Angle F u) :
    ∃ B : NZ F.K, ∀ p, ord p B.val = (-step F u p).toNat := by
  obtain ⟨_,B,_,_,_,hb,he⟩ := numerator_ideal hu.nonreal (F.stable u hu.field)
    ((Complex.norm_conj _).trans hu.unit)
  refine ⟨⟨B,mem_nonZeroDivisors_iff_ne_zero.mpr hb⟩,fun p => ?_⟩
  rw [he,plus,step_conj hu.field hu.ne,hu.rev]

def denom (F : StableField) (u : ℂ) : NZ F.K :=
  if hu : Angle F u then hu.denom_exists.choose else 1

theorem Angle.denom_ord (hu : Angle F u) (p : Place F.K) :
    ord p (denom F u).val = (-step F u p).toNat := by
  rw [denom,dif_pos hu]
  exact hu.denom_exists.choose_spec _

theorem Angle.order (hu : Angle F u) (p : Place F.K) :
    step F u p = (ord (F.mirror.act p) (denom F u).val:ℤ) - ord p (denom F u).val := by
  rw [hu.denom_ord,hu.denom_ord,hu.rev]
  omega

theorem Angle.rates (hu : Angle F u) (hv : Angle F v) (he : denom F u = denom F v) :
    Rotation.rates F u = Rotation.rates F v := by
  funext p
  apply (step_iff hu.field hv.field hu.ne hv.ne).mp
  rw [hu.order,hv.order,he]

theorem Angle.denom_dvd (hu : Angle F u) (p : Place F.K) :
    p.asIdeal ∣ (denom F u).val ↔ step F u p < 0 := by
  rw [← pow_one p.asIdeal,← ord_ge p (nz _),hu.denom_ord]
  omega

theorem integral_of_orders (hx : x ∈ F.K) (hn : x ≠ 0) (hp : ∀ p, 0 ≤ step F x p) :
    x ∈ integral F := by
  have he (p : Place F.K) : Rotation.rates F x p ≤ 1 := by
    rw [← WithZero.exp_zero,← WithZero.log_le_iff_le_exp (rates_ne hx hn p)]
    exact neg_nonneg.mp (hp p)
  obtain ⟨v,hv⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R:=𝓞 F.K) F.K (pick F x) he
  exact ⟨v,(congrArg F.K.subtype hv).trans (pick_spec hx)⟩


end Weighted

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

def growthAt (F : StableField) (u : ℂ) (σ : F.K →+* ℂ) := max 0 (logs F u σ)

def expansion (F : StableField) (u : ℂ) := ∑ σ, growthAt F u σ

theorem expansion_nn (F : StableField) (u : ℂ) : 0 ≤ expansion F u :=
  sum_nonneg (fun _ _ => le_max_left ..)

theorem log_bound (F : StableField) (u : ℂ) (σ : F.K →+* ℂ) :
    logs F u σ ≤ expansion F u :=
  (le_max_right _ _).trans (single_le_sum (f:=growthAt F u)
    (fun _ _ => le_max_left ..) (mem_univ σ))

theorem pick_conj (hu : u ∈ F.K) : pick F (conj u) = F.conjHom (pick F u) := by
  apply Subtype.ext
  rw [pick_spec (F.stable u hu)]
  change _ = conj (pick F u:ℂ)
  rw [pick_spec hu]

theorem Angle.logs_le (hu : Angle F u) (σ : F.K →+* ℂ) :
    |logs F u σ| ≤ expansion F u := by
  have hc := log_mul_coord hu.field (F.stable u hu.field) hu.ne ((map_ne_zero _).mpr hu.ne) σ
  have he : logs F (conj u) σ = logs F u (σ.comp F.conjHom) := by
    rw [logs,pick_conj hu.field]; rfl
  have h : logs F 1 σ = 0 := by
    have h₁ : pick F 1 = 1 := Subtype.ext (pick_spec (one_mem F.K))
    rw [logs,h₁,map_one,norm_one,log_one]
  rw [mul_conjugate hu.unit,h,he] at hc
  exact abs_le.mpr ⟨by linarith [log_bound F u (σ.comp F.conjHom)],log_bound ..⟩

def charge (F : StableField) (u : ℂ) := expansion F u + logN (denom F u).val

theorem charge_nn (F : StableField) (u : ℂ) : 0 ≤ charge F u :=
  add_nonneg (expansion_nn ..) (logN_nonneg (nz _))

theorem sum_infinite (f : InfinitePlace L₀ → ℝ) :
    ∑ σ : L₀ →+* ℂ, f (InfinitePlace.mk σ) =
      ∑ w : InfinitePlace L₀, (w.mult:ℝ) * f w := by
  rw [← sum_fiberwise_of_maps_to (g:=InfinitePlace.mk)
    (fun σ (_ : σ ∈ (univ : Finset (L₀ →+* ℂ))) => mem_univ (InfinitePlace.mk σ))]
  refine sum_congr rfl fun w _ => ?_
  calc
    _ = ∑ _σ : L₀ →+* ℂ with InfinitePlace.mk _σ = w, f w :=
      sum_congr rfl fun σ hσ => congrArg f (mem_filter.mp hσ).2
    _ = _ := by rw [sum_const,nsmul_eq_mul,InfinitePlace.card_filter_mk_eq]

def slope (F : StableField) (H : ℝ) (u : ℂ) := (3*H - charge F u) / F.degree

theorem slope_eq (F : StableField) (H : ℝ) (u : ℂ) :
    (F.degree:ℝ) * slope F H u = 3*H - charge F u :=
  mul_div_cancel₀ _ (by linarith [dim_one F])


end Weighted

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

def setting (F : StableField) (H : ℝ) (u : ℂ) (v : 𝓞 F.K) (w : InfinitePlace F.K) :=
  log (w (v:F.K)) + growthAt F u w.embedding + slope F H u

theorem setting_eq (F : StableField) (H : ℝ) (u : ℂ) (v : 𝓞 F.K) (σ : F.K →+* ℂ) :
    setting F H u v (InfinitePlace.mk σ) = ell σ v + growthAt F u σ + slope F H u := by
  simp only [setting,growthAt,logs,InfinitePlace.norm_embedding_eq]
  rfl

theorem setting_sum (hv : v₀ ≠ 0) (H : ℝ) (u : ℂ) :
    ∑ w : InfinitePlace F.K, (w.mult:ℝ)*setting F H u v₀ w =
      logN (principal v₀) - logN (denom F u).val + 3*H := by
  rw [← sum_infinite]
  simp only [setting_eq,sum_add_distrib,ell_sum hv,sum_const,card_univ,
    Embeddings.card,nsmul_eq_mul]
  change _ + expansion F u + (F.degree:ℝ)*slope F H u = _
  rw [slope_eq,charge]
  ring

structure Balanced (F : StableField) (H : ℝ) (u α : ℂ) : Prop where
  field : α ∈ F.K
  ne : α ≠ 0
  logs : ∀ σ, Rotation.logs F α σ ≤ growthAt F u σ + slope F H u
  places : ∃ B : NZ F.K, logN B.val ≤ 3*H ∧
    ∀ p, step F α p + ord p (denom F u).val = (ord p B.val:ℤ)

theorem balance_domain (rm : Room P F H) (u : ℂ) : ∃ α : ℂ, Balanced F H u α := by
  let I := (denom F u).val
  have hi := nz (denom F u)
  let v : 𝓞 F.K := (Ideal.absNorm I:𝓞 F.K)
  have hv : v ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hi (Ideal.absNorm_eq_zero_iff.mp h))
  obtain ⟨J,hj⟩ := Ideal.dvd_span_singleton.mpr (Ideal.absNorm_mem I)
  change principal v = (denom F u).val * J at hj
  have hj' : J ≠ 0 := fun h => Lattice.principal_ne.mpr hv (by rw [hj,h,mul_zero])
  have h₁ : logN (principal v) = logN (denom F u).val + logN J := by
    rw [hj,logN_mul hi hj']
  have h₂ : logN J + delta F.K/2 + 2*deg F.K ≤
      ∑ w : InfinitePlace F.K, (w.mult:ℝ)*setting F H u v w := by
    rw [setting_sum hv,h₁]
    have hd : deg F.K ≤ H := rm.dim
    linarith [rm.disc,rm.min]
  obtain ⟨y,hy,hy',he⟩ := small_point hj' _ h₂
  have h₃ (σ : F.K →+* ℂ) : ell σ y ≤ ell σ v + growthAt F u σ + slope F H u := by
    rw [← setting_eq]
    exact (log_le_iff_le_exp (ell_pos _ hy')).mpr (he (InfinitePlace.mk σ))
  let α := F.evalC y / F.evalC v
  have ha : α ∈ F.K := F.K.div_mem (y:F.K).property (v:F.K).property
  have hn : α ≠ 0 := div_ne_zero (eval_ne hy') (eval_ne hv)
  have h₄ : F.evalC y = α * F.evalC v := (div_mul_cancel₀ _ (eval_ne hv)).symm
  refine ⟨α,ha,hn,fun σ => ?_,?_⟩
  · have h := log_mul_coord ha (show F.evalC v ∈ F.K from (v:F.K).property) hn (eval_ne hv) σ
    have hp (x : 𝓞 F.K) : Rotation.logs F (F.evalC x) σ = ell σ x := by
      rw [logs,show pick F (F.evalC x) = (x:F.K) from pick_coe _]
      rfl
    rw [← h₄,hp,hp] at h
    linarith [h₃ σ]
  obtain ⟨B,hb⟩ := Ideal.dvd_span_singleton.mpr hy
  change principal y = J*B at hb
  have hb' : B ≠ 0 := fun h => Lattice.principal_ne.mpr hy' (by rw [hb,h,mul_zero])
  refine ⟨⟨B,mem_nonZeroDivisors_iff_ne_zero.mpr hb'⟩,?_,fun p => ?_⟩
  · have hg := sum_le_sum (s:=univ) (fun σ _ => h₃ σ)
    simp only [sum_add_distrib,ell_sum hv,ell_sum hy',sum_const,card_univ,
      Embeddings.card,nsmul_eq_mul] at hg
    change logN (principal y) ≤ logN (principal v) + expansion F u +
      (F.degree:ℝ)*slope F H u at hg
    rw [hb,logN_mul hj' hb',slope_eq,charge] at hg
    change logN B ≤ _
    linarith
  rw [step_eq ha hn hv h₄,hj,hb,ord_mul _ hi hj',ord_mul _ hj' hb']
  change _ = (ord p B:ℤ)
  omega


end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
