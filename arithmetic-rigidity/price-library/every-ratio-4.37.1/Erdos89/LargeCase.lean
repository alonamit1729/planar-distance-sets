module

public import Erdos89.CommonModel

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

namespace WindowData
variable (a₁ : WindowData P F X)

def baseSet (Z : ℝ) := (Terminal.below F.K (highMark X)).filter (a₁.Records Z)

def baseIdeal (Z : ℝ) (u : ℂ) := prescribed (a₁.baseSet Z) (plus F u)

def code (Z : ℝ) (u : ℂ) := (a₁.baseIdeal Z u,flags F u)

def variableSet (Z : ℝ) (u : ℂ) :=
  a₁.ordinary.filter fun p => Z < log (primeSize p) ∧ 1 ≤ Descent.step F u p

theorem in_base : p₀ ∈ a₁.baseSet Z ↔ log (primeSize p₀) ≤ highMark X ∧ a₁.Records Z p₀ := by
  rw [baseSet,mem_filter,Terminal.below_iff]

theorem in_variable : p₀ ∈ a₁.variableSet Z u ↔ p₀ ∈ a₁.ordinary ∧
    Z < log (primeSize p₀) ∧ 1 ≤ Descent.step F u p₀ := mem_filter

theorem code_eq (hc : c ∈ a₁.pairs S₀) (hc' : c' ∈ a₁.pairs S₀)
    (he : a₁.tag Z c = a₁.tag Z c') :
    a₁.code Z (rotation c) = a₁.code Z (rotation c') := by
  obtain ⟨hl,hr⟩ := Prod.mk.inj he
  refine Prod.ext ?_ hr
  change a₁.baseIdeal Z (rotation c) = a₁.baseIdeal Z (rotation c')
  apply Subtype.ext
  refine ord_ext (nonZeroDivisors.ne_zero (a₁.baseIdeal _ _).property)
    (nonZeroDivisors.ne_zero (a₁.baseIdeal _ _).property) (fun p => ?_)
  rw [baseIdeal,baseIdeal,prescribed_order,prescribed_order]
  split
  next hp =>
    have h := a₁.in_base.mp hp
    rw [plus,plus,a₁.duo_eq hc hc' hl h.1 h.2]
  rfl

theorem code_card (hs : S ⊆ a₁.pairs S₀)
    (hh : (((a₁.safe S₀).image (a₁.record Z)).card:ℝ) ≤ C) :
    (((S.image rotation).image (a₁.code Z)).card:ℝ) ≤ C^2 * (2*(exp (10*old X)+2+3)+1)^F.degree := by
  rw [image_image]
  exact Orders.determined_card (fun _ hc _ hc' he => a₁.code_eq (hs hc) (hs hc') he)
    (a₁.tag_count hs hh)

theorem ordered (hc : c ∈ a₁.pairs S₀) (hp : p₀ ∈ a₁.ordinary) :
    Descent.step F (rotation c) p₀ ≤ Descent.step F (vec c.2) p₀ := by
  have h := a₁.good (a₁.pair_left hc)
  rw [by_rotation a₁.ctx.room (a₁.pairs_all hc)]
  exact sub_le_self _ (a₁.natural (vec_product h.mem) h.ne (a₁.ordinary_iff.mp hp).1)

theorem single (hc : c ∈ a₁.pairs S₀) (hp : p₀ ∈ a₁.ordinary)
    (hz : exp (0.1*X) < log (primeSize p₀)) :
    Descent.step F (rotation c) p₀ ≤ 1 := by
  refine (a₁.ordered hc hp).trans ?_
  exact Int.lt_add_one_iff.mp (lt_of_not_ge fun h =>
    (a₁.light (a₁.pair_right hc)).squarefree ⟨p₀,hp,hz,h⟩)

theorem rotation_profile (ha : Abundant P F (old X)) (ht : Half F (Main P F (old X)) S₀)
    (hc : c ∈ a₁.pairs S₀) (hz : exp (0.1*X) ≤ Z) :
    Profile (a₁.baseIdeal Z (rotation c)).val (rotation c) (a₁.variableSet Z (rotation c)) := by
  have hu := a₁.angle hc
  refine ⟨hu.field,hu.unit,nonZeroDivisors.ne_zero (a₁.baseIdeal _ _).property,fun p => ?_⟩
  rw [baseIdeal,prescribed_order,bit]
  by_cases h : log (primeSize p) ≤ highMark X
  · by_cases he : a₁.Records Z p
    · have hn : p ∉ a₁.variableSet Z (rotation c) := by
        intro hp
        have hr := a₁.in_variable.mp hp
        exact he.elim (a₁.ordinary_iff.mp hr.1).1 (not_le.mpr hr.2.1)
      rw [if_pos (a₁.in_base.mpr ⟨h,he⟩),if_neg hn,add_zero]
    have h₁ := a₁.ordinary_iff.mpr ⟨fun hh => he (.inl hh),h⟩
    have h₂ : Z < log (primeSize p) := lt_of_not_ge fun hh => he (.inr hh)
    have hh := a₁.single hc h₁ (hz.trans_lt h₂)
    rw [if_neg (show p ∉ a₁.baseSet Z from fun hp => he (a₁.in_base.mp hp).2),zero_add,plus]
    simp only [a₁.in_variable,h₁,h₂,true_and]
    split <;> omega
  have he := a₁.high_fixed ha ht hc (lt_of_not_ge h)
  rw [if_neg (show p ∉ a₁.baseSet Z from fun hp => h (a₁.in_base.mp hp).1),
    if_neg (show p ∉ a₁.variableSet Z (rotation c) from fun hp =>
      h (a₁.ordinary_iff.mp (a₁.in_variable.mp hp).1).2),plus,he]
  simp

theorem variable_count (Z : ℝ) (hc : c ∈ a₁.pairs S₀) :
    (a₁.variableSet Z (rotation c)).card ≤ F.degree * expLen X := by
  refine le_trans (card_le_card ?_) (a₁.light (a₁.pair_right hc)).few
  intro p hp
  obtain ⟨h,_,hl⟩ := a₁.in_variable.mp hp
  exact mem_filter.mpr ⟨h,hl.trans (a₁.ordered hc h)⟩

theorem variable_price (Z : ℝ) (hc : c ∈ a₁.pairs S₀) :
    price (a₁.variableSet Z (rotation c)) ≤ exp (0.005*X)*highMark X := by
  refine (norm_price (fun _ h => (a₁.ordinary_iff.mp (a₁.in_variable.mp h).1).2)).trans
    (mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.mpr (a₁.variable_count _ hc)) ?_) (exp_pos _).le)
  rw [Nat.cast_mul]
  refine (mul_le_mul a₁.dim (len_le X) (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith [a₁.pos]

end WindowData

end Rebox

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

theorem flag_cost :
    ∀ᶠ X : ℝ in atTop, ∀ d : ℕ, (d:ℝ) ≤ exp (0.00001*X) →
      (2*(exp (10*old X)+2+3)+1)^d ≤ big 0.001 X ∧
      (2*exp 1 + 1)^d ≤ big 0.001 X := by
  apply uniform_nat (by norm_num)
  intro f hf
  have h : ∀ᶠ X : ℝ in atTop, (2*(exp (100000*X)+2+3)+1)^(f X) ≤ big 0.001 X := by
    tower_bound
  filter_upwards [h,eventually_ge_atTop 1] with X hx ht
  rw [old,show (10:ℝ)*(10000*X)=100000*X by ring]
  refine ⟨hx,le_trans ?_ hx⟩
  apply pow_le_pow_left₀ (by positivity)
  linarith only [exp_le_exp.mpr (by linarith : (1:ℝ) ≤ 100000*X)]

theorem code_limits (ha : 0.025 ≤ a) (hc : 0.051 < d) (hd : a+0.012 < d) (he : d < b) :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ : Finset (Place F.K)} {S : Finset Comparison}, S ⊆ a₁.pairs S₀ →
      (((S.image rotation).image (a₁.code (exp (a*X)))).card:ℝ) ≤ big b X := by
  have h : ∀ᶠ X : ℝ in atTop, big d X^2*big 0.001 X ≤ big b X := by
    tower_bound
  filter_upwards [register_limit ha hc hd,flag_cost,h] with X hl hf ht P F a₁ S₀ S hs
  exact (a₁.code_card hs (hl a₁ (Subset.refl _))).trans
    ((mul_le_mul_of_nonneg_left (hf _ a₁.dim).1 (sq_nonneg _)).trans ht)

theorem code_agree (ha : Abundant P F (old X)) (ht : Half F (Main P F (old X)) S₀)
    (hc : c ∈ a₁.pairs S₀) (hc' : c' ∈ a₁.pairs S₀) (hz : exp (0.1*X) ≤ Z)
    (he : a₁.code Z (rotation c) = a₁.code Z (rotation c'))
    (hi : (packet (a₁.variableSet Z (rotation c)) 1).val =
      (packet (a₁.variableSet Z (rotation c')) 1).val) :
    rates F (rotation c) = rates F (rotation c') := by
  have h : a₁.baseIdeal Z (rotation c) = a₁.baseIdeal Z (rotation c') :=
    congrArg Prod.fst he
  have hh := a₁.rotation_profile ha ht hc hz
  rw [h] at hh
  exact profile_same a₁.ctx.nonreal hh (a₁.rotation_profile ha ht hc' hz) hi

theorem short_profile (ha : 0.1 ≤ a) (hb : a ≤ 1) :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ : Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
      ∀ {S : Finset Comparison}, S ⊆ a₁.pairs S₀ →
      (∀ c ∈ S, price (a₁.variableSet (exp (a*X)) (rotation c)) ≤ exp X) →
      SmallList X S := by
  have he : ∀ᶠ X : ℝ in atTop, big 1.03 X * (big 1.01 X * big 0.001 X) ≤ big 1.1 X := by
    tower_bound
  filter_upwards [code_limits (a:=a) (d:=1.02) (b:=1.03) (by linarith)
      (by norm_num) (by linarith) (by norm_num),
    old_top.eventually abundant,count_packets,flag_cost,he] with X hl hab hp hf he P F a₁ S₀ ht S hs hh
  have hz : exp (0.1*X) ≤ exp (a*X) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha a₁.pos)
  have hk := hl a₁ hs
  rw [image_image] at hk
  refine le_trans (image_by rotation hk (mul_nonneg (big_pos' ..).le (big_pos' ..).le) ?_) he
  intro V hv hv'
  refine image_by rotation (hp F a₁.dim V (fun c => a₁.variableSet (exp (a*X)) (rotation c))
    (fun _ h => hh _ (hv h))) (big_pos' ..).le ?_
  intro U hu hu'
  refine le_trans (order_flag_size (F:=F) ?_ ?_ ?_) (hf _ a₁.dim).2
  · intro u h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    have hm := a₁.angle (hs (hv (hu hc)))
    exact ⟨hm.field,hm.ne⟩
  · intro u h v h'
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h'
    exact code_agree (hab a₁.ctx) ht (hs (hv (hu hc))) (hs (hv (hu hq))) hz
      (hv' _ (hu hc) _ (hu hq)) (hu' _ hc _ hq)
  intro u h v h'
  obtain ⟨c,hc,rfl⟩ := mem_image.mp h
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h'
  exact congrArg Prod.snd (hv' _ (hu hc) _ (hu hq))

end Rebox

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

abbrev midMark (X : ℝ) := exp (0.1*X)

theorem weighted_profiles :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ : Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
      exp (0.8*X) ≤ delta F.K →
      ∀ {S : Finset Comparison}, S ⊆ a₁.pairs S₀ →
      (∀ c ∈ S, exp X ≤ price (a₁.variableSet (midMark X) (rotation c))) →
      (∑ u ∈ S.image rotation, exp (-price (a₁.variableSet (midMark X) u))) ≤ dust 0.4 X := by
  have he : ∀ᶠ X : ℝ in atTop, exp (0.005*X)*highMark X ≤ big 0.01 X := by
    unfold highMark; tower_bound
  have hj : ∀ᶠ X : ℝ in atTop, big 0.14 X * dust 0.5 X ≤ dust 0.4 X := by tower_bound
  filter_upwards [Descent.weighted,old_top.eventually abundant,code_limits (a:=0.1) (d:=0.12)
    (b:=0.14) (by norm_num) (by norm_num) (by norm_num) (by norm_num),he,hj,
    big_bound (by norm_num : (0:ℝ)<0.01) 30000]
    with X hw ha hc he hj hm P F a₁ S₀ ht hd S hs hh
  have h₁ : (F.degree:ℝ) ≤ exp (0.001*X) :=
    a₁.dim.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) a₁.pos))
  have h₂ : delta F.K ≤ big 0.01 X := a₁.ctx.room.disc.trans (by
    rw [old,show (3:ℝ)*(10000*X) = 30000*X by ring]; exact hm)
  have h₃ : ((F.degree*expLen X:ℕ):ℝ) ≤ exp (0.005*X) := by
    rw [Nat.cast_mul]
    refine (mul_le_mul a₁.dim (len_le X) (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]; linarith [a₁.pos]
  refine le_trans (sum_group (hc a₁ hs) (dust_pos ..).le ?_) hj
  intro y _ V hv hy
  refine hw F h₁ a₁.ctx.nonreal hd h₂ _ h₃ V y.1.val (a₁.variableSet (midMark X)) ?_ ?_ ?_ ?_
  · intro u hu v hv'
    exact congrArg Prod.snd ((hy u hu).trans (hy v hv').symm)
  · intro u hu
    have h : a₁.baseIdeal (midMark X) u = y.1 := congrArg Prod.fst (hy u hu)
    rw [← h]
    obtain ⟨c,hc,rfl⟩ := mem_image.mp (hv hu)
    exact a₁.rotation_profile (ha a₁.ctx) ht (hs hc) le_rfl
  · intro u hu
    obtain ⟨c,hc,rfl⟩ := mem_image.mp (hv hu)
    exact a₁.variable_count _ (hs hc)
  intro u hu
  obtain ⟨c,hc,rfl⟩ := mem_image.mp (hv hu)
  exact ⟨hh _ hc,(a₁.variable_price _ (hs hc)).trans he⟩

theorem WindowData.priced (a₁ : WindowData P F X) (hc : c ∈ a₁.pairs S₀) :
    countReturns P (rotation c) ≤
      volumeLoss X * P.card * exp (-price (a₁.variableSet Z (rotation c))) := by
  have ha := a₁.angle hc
  have hp : price (a₁.variableSet Z (rotation c)) ≤ exp (1400000*X) := by
    refine (a₁.variable_price _ hc).trans ?_
    rw [highMark,← exp_add,exp_le_exp]; linarith [a₁.pos]
  let V := returns P (rotation c)
  have hr : V.card = (V.image (rotation c * ·)).card :=
    (card_image_of_injective _ (mul_right_injective₀ ha.ne)).symm
  rw [countReturns,hr]
  refine a₁.difference_limit (fun p h => (a₁.ordinary_iff.mp (a₁.in_variable.mp h).1).1) hp
    (image_subset_iff.mpr fun x h => (mem_filter.mp h).2.2) ?_
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨hx',hn,_⟩ := mem_filter.mp hx
  refine ⟨mul_ne_zero ha.ne hn,fun p h => ?_⟩
  obtain ⟨hs,_,ho⟩ := a₁.in_variable.mp h
  rw [step_mul ha.field (a₁.diff_field hx') ha.ne hn]
  exact ho.trans (le_add_of_nonneg_right (a₁.natural hx' hn (a₁.ordinary_iff.mp hs).1))

end Rebox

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

theorem large_short :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ : Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
      exp (0.8*X) ≤ delta F.K → Short P F X (a₁.safe S₀) := by
  have h : ∀ᶠ X : ℝ in atTop, volumeLoss X * dust 0.4 X ≤ dust 0.15 X := by
    unfold volumeLoss Initial.budget; tower_bound
  filter_upwards [weighted_profiles,short_profile (a:=0.1) le_rfl (by norm_num),h]
    with X hw hs h P F a₁ S₀ ht hd
  let S := a₁.pairs S₀
  let A := S.filter fun c => price (a₁.variableSet (midMark X) (rotation c)) ≤ exp X
  have ha : A ⊆ a₁.pairs S₀ := filter_subset ..
  refine ⟨A,ha,hs a₁ ht ha (fun _ h => (mem_filter.mp h).2),?_⟩
  have he := hw a₁ ht hd (sdiff_subset : S \ A ⊆ a₁.pairs S₀)
    (fun c hc => le_of_not_ge fun hp =>
      (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1,hp⟩))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he
    (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
  rw [Finset.mul_sum]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
  exact a₁.priced (mem_sdiff.mp hc).1

theorem large_case :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (_a₁ : WindowData P F X),
      exp (0.8*X) ≤ delta F.K →
      Bounds.Yields P F X (1 - exp (-0.03*X)) := by
  filter_upwards [large_short,high_data,model_transfer] with X hs hh hm P F a₁ hd
  obtain ⟨T,ht⟩ := Terminal.select F (L P.card) (exp (100*old X))
  exact hm a₁ ht (hh a₁ ht (hs a₁ ht hd))

end Rebox

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
