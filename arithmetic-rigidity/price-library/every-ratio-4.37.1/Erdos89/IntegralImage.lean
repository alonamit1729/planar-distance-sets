module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.ScaleTuple

@[expose] public section

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

theorem Capped.nonneg (h : Capped F x H) : 0 ≤ H :=
  (norm_nonneg _).trans (h.bound h.mem F.K.subtype)

theorem Capped.add (h : Capped F x H) (k : Capped F y J) : Capped F (x+y) (H+J) := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := k
  refine ⟨a+b,rfl,fun σ => ?_⟩
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (ha σ) (hb σ))

theorem Capped.sub (h : Capped F x H) (k : Capped F y J) : Capped F (x-y) (H+J) := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := k
  refine ⟨a-b,rfl,fun σ => ?_⟩
  rw [map_sub]
  exact (norm_sub_le _ _).trans (add_le_add (ha σ) (hb σ))

theorem Capped.mul (h : Capped F x H) (k : Capped F y J) : Capped F (x*y) (H*J) := by
  have hp := h.nonneg
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := k
  refine ⟨a*b,rfl,fun σ => ?_⟩
  rw [map_mul,norm_mul]
  exact mul_le_mul (ha σ) (hb σ) (norm_nonneg _) hp

theorem Capped.int (z : ℤ) : Capped F (z:ℂ) |(z:ℝ)| :=
  ⟨(z:F.K),by simp,fun σ => by simp⟩

theorem Capped.sum {α : Type} {s : Finset α} {a : α → ℂ}
    (h : ∀ i ∈ s, Capped F (a i) H) : Capped F (∑ i ∈ s, a i) (s.card*H) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,fun σ => by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ H]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Capped.prod {α : Type} {s : Finset α} {a : α → ℂ}
    (h : ∀ i ∈ s, Capped F (a i) H) : Capped F (∏ i ∈ s, a i) (H^s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,fun σ => by simp⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

def Whole (F : StableField) (x : ℂ) (H : ℝ) : Prop :=
  IsIntegral ℤ x ∧ Capped F x H

theorem Whole.sum {α : Type} {s : Finset α} {a : α → ℂ}
    (h : ∀ i ∈ s, Whole F (a i) H) : Whole F (∑ i ∈ s, a i) (s.card*H) :=
  ⟨IsIntegral.sum a fun i hi => (h i hi).1,Capped.sum fun i hi => (h i hi).2⟩

theorem Whole.prod {α : Type} {s : Finset α} {a : α → ℂ}
    (h : ∀ i ∈ s, Whole F (a i) H) : Whole F (∏ i ∈ s, a i) (H^s.card) :=
  ⟨IsIntegral.prod a fun i hi => (h i hi).1,Capped.prod fun i hi => (h i hi).2⟩

theorem Whole.mul (h : Whole F x H) (k : Whole F y J) : Whole F (x*y) (H*J) :=
  ⟨h.1.mul k.1,h.2.mul k.2⟩

theorem Whole.sub (h : Whole F x H) (k : Whole F y J) : Whole F (x-y) (H+J) :=
  ⟨h.1.sub k.1,h.2.sub k.2⟩

theorem Whole.mono (h : Whole F x H) (he : H ≤ J) : Whole F x J :=
  ⟨h.1,h.2.mono he⟩

theorem Whole.linear (hv : ∀ i, Whole F (β i) H) {a : ι → ℤ} (ha : Sized a X) :
    Whole F (form β a) (Fintype.card ι*(X*H)) := by
  rw [← card_univ]
  apply Whole.sum
  intro i _
  exact Whole.mul ⟨isIntegral_intCast _, (Capped.int _).mono (ha i)⟩ (hv i)
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open scoped Topology
namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}

theorem scaled_form (a : ι → ℤ) (m : ℕ) :
    form (fun i => (m:ℂ)*v i) a = (m:ℂ)*form v a := by
  simp only [form,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm ..

theorem Valid.scale (h : m₀.Valid y₀ v) (hm : 0 < m) :
    m₀.Valid y₀ (fun i => (m:ℂ)*v i) := by
  intro x hx
  rw [scaled_form,scaled_form,(h x hx).2,mul_left_comm _ (y₀ x)]
  exact ⟨mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (h x hx).1,rfl⟩

theorem Valid.clear (h : m₀.Valid y₀ v) (hv : ∀ i, Whole F (v i) H)
    (hh : Fintype.card ι*(X*H) ≤ J) (hj : 1 ≤ J) (hk : (Q.image m₀.den).card ≤ k) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ p ∈ Q, Whole F (z * y₀ p) (J^k) := by
  let D := Q.image m₀.den
  let z := ∏ a ∈ D, form v a
  have hz : z ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (h x hx).1
  refine ⟨z,hz,fun x hx => ?_⟩
  have hd : m₀.den x ∈ D := mem_image_of_mem _ hx
  have hp : Whole F (∏ a ∈ D.erase (m₀.den x), form v a) (J^(D.erase (m₀.den x)).card) := by
    apply Whole.prod
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_of_mem_erase ha)
    exact (Whole.linear hv (m₀.den_le _ hp)).mono hh
  have hu := hp.mul ((Whole.linear hv (m₀.num_le _ hx)).mono hh)
  have he : (D.erase (m₀.den x)).card + 1 ≤ k := by
    rw [card_erase_of_mem hd,Nat.sub_add_cancel (card_pos.mpr ⟨_,hd⟩)]
    exact hk
  rw [(h x hx).2,mul_comm (y₀ x),← mul_assoc,prod_erase_mul _ _ hd,← pow_succ] at hu
  exact hu.mono (pow_le_pow_right₀ hj he)

def tupleCost (r n : ℕ) (X : ℝ) : ℝ :=
  rootBound r n X ^ (r*2) * (2*(rootBound r n X+1))

def perForm (r n : ℕ) (X : ℝ) := 1 + r*(X*tupleCost r n X)

theorem rootBound_nonneg (r n : ℕ) (X : ℝ) : 0 ≤ rootBound r n X := by
  have := energyCost_nonneg (r:ℝ) n X (by positivity)
  unfold rootBound Elim.matrixCost
  positivity

theorem tupleCost_nonneg (r n : ℕ) (X : ℝ) : 0 ≤ tupleCost r n X := by
  have := rootBound_nonneg r n X
  unfold tupleCost
  positivity

theorem perForm_one (r n : ℕ) (hX : 0 ≤ X) : 1 ≤ perForm r n X := by
  have := tupleCost_nonneg r n X
  exact le_add_of_nonneg_right (by positivity)

theorem Anchored.clear (h : m₀.Anchored I v p t) (h₀ : m₀.Valid y₀ v) (hX : 0 ≤ X)
    (hf : ∀ x ∈ Q, y₀ x ∈ F.K) (hk : (Q.image m₀.den).card ≤ k) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ x ∈ Q, Whole F (z * y₀ x) ((perForm (Fintype.card ι) Q.card X)^k) := by
  have hm : ∀ i, v i ∈ F.K := h.rigid.mem h.good h.pins fun x hx => (h₀.out hx).symm ▸ hf x hx
  obtain ⟨m,hm,hs⟩ := scale_tuple h.roots (rootBound_nonneg ..) hm
  exact (h₀.scale hm).clear hs (le_add_of_nonneg_left zero_le_one) (perForm_one _ _ hX) hk


end Model
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

def Minimal (P : Finset ℂ) (F : StableField) : Prop :=
  ∀ E : Subfield ℂ, Over P E → F.K ≤ E

theorem minimal_field (h : Over P (coord P H)) (ha : FieldModel P R) :
    ∃ F : StableField, (F.degree:ℝ) ≤ R ∧ Minimal P F ∧ Over P F.K := by
  obtain ⟨G,hg,⟨g⟩⟩ := ha
  have hg' : Over P G.K := ⟨g.u,g.v,g.hu,g.image⟩
  let f : coord P H →ₗ[ℚ] G.K := (Subfield.inclusion (coord_le hg')).toRatAlgHom.toLinearMap
  have hf : Function.Injective f := (Subfield.inclusion (coord_le (H := H) hg')).injective
  letI : FiniteDimensional ℚ (coord P H) := FiniteDimensional.of_injective f hf
  letI : NumberField (coord P H) := {}
  refine ⟨⟨coord P H,stable_coord⟩,?_,fun E he => coord_le he,h⟩
  exact (Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective hf)).trans hg

/-- For `n ≥ 2` the ratio bound `exp (W n / 100)` of `Scale.Regime` is at least `1`. -/
theorem one_le_exp_W {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.exp (W n / 100) := by
  apply Real.one_le_exp
  apply div_nonneg _ (by norm_num)
  unfold W
  apply Real.log_nonneg
  have h4 : (4:ℝ) ≤ 2 * (n:ℝ) := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold L
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact Real.exp_one_lt_d9.le.trans (by linarith)

def Ready (n : ℕ) : Prop :=
  2 ≤ n ∧ Model.Enough n ∧ ∀ P : Finset ℂ, P.card = n → ratio P ≤ Real.exp (W n / 100) →
    ∃ F : StableField, (F.degree:ℝ) ≤ 100 * W n ^ 2 ∧ Minimal P F ∧ Over P F.K

theorem ready : ∀ᶠ n in atTop, Ready n := by
  obtain ⟨C,hc,hC⟩ := Motion.sparse_count
  filter_upwards [eventually_ge_atTop 2,Model.enough,Scale.eventually_large C (by linarith)]
    with n hn ha hs
  refine ⟨hn,ha,?_⟩
  rintro P rfl hp
  have hr : Scale.Regime P (W P.card / 100) C :=
    ⟨hs,hp,hC⟩
  exact minimal_field hr.over (ha P rfl hp)

def normalize (p t x : ℂ) := (t-p)⁻¹ * x + (-(t-p)⁻¹*p)

theorem normalize_eq (p t x : ℂ) : normalize p t x = (x-p)/(t-p) := by
  rw [normalize,div_eq_inv_mul,mul_sub,neg_mul,← sub_eq_add_neg]

theorem normalize_mem {E : Subfield ℂ} (ho : Over P E) (hp : p ∈ P) (ht : t ∈ P) (hx : x ∈ P) :
    normalize p t x ∈ E := by
  obtain ⟨u,v,hu,h⟩ := ho
  have hy := E.div_mem (E.sub_mem (h _ hx) (h _ hp)) (E.sub_mem (h _ ht) (h _ hp))
  rwa [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,← mul_sub,← mul_sub,
    mul_div_mul_left _ _ hu,← normalize_eq] at hy

theorem affine_dist (u v x y : ℂ) : dist (u*x+v) (u*y+v) = ‖u‖ * dist x y := by
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_right_eq_sub,← mul_sub,norm_mul]

theorem affine_preserves (u v : ℂ) : Model.Preserves P (fun x => u*x + v) := by
  intro c hc
  rw [affine_dist,affine_dist,show dist c.1.1 c.1.2 = dist c.2.1 c.2.2 from
    (mem_comparisons.mp hc).2.2]

theorem affine_inj (h : x ≠ 0) (v : ℂ) : Function.Injective (fun p => x*p+v) := by
  exact fun _ _ he => mul_left_cancel₀ h (add_right_cancel he)

theorem Minimal.affine (h : Minimal P F) (hu : x ≠ 0) (v : ℂ) :
    Minimal (P.image fun p => x*p + v) F := by
  rintro E ⟨a,b,ha,he⟩
  refine h E ⟨a*x,a*v+b,mul_ne_zero ha hu,fun p hp => ?_⟩
  simpa [mul_add,mul_assoc,add_assoc] using he _ (mem_image_of_mem _ hp)
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

def Low (P : Finset ℂ) (B : ℝ) :=
  ∃ (F : StableField) (u v : ℂ), u ≠ 0 ∧ (F.degree:ℝ) ≤ 100 * W P.card^2 ∧ Minimal P F ∧
    ∀ x ∈ P, Whole F (u*x+v) B

theorem Low.mono (h : Low P X) (he : X ≤ Y) : Low P Y := by
  obtain ⟨F,u,v,hu,hf,hm,h⟩ := h
  exact ⟨F,u,v,hu,hf,hm,fun x hx => (h x hx).mono he⟩

def chartHeight (r n m k : ℕ) := (Model.perForm r n (6 * (4 * (m:ℝ)^8)^3))^k

theorem Chart.low (a : Chart P ι) (h : Q ⊆ P) (hx : x ∈ P)
    (ha : (a.A.card:ℝ)^2 ≤ H) (hh : 2 ≤ H)
    (hr : ∀ p ∈ Q, a.Recovers H (a.label p-a.label x))
    (hq : ratio Q ≤ Real.exp (W Q.card / 100))
    (hd : Ready Q.card) :
    Low Q (chartHeight (Fintype.card (Params ι)) Q.card P.card a.A.card) := by
  obtain ⟨hn,hen,hf⟩ := hd
  obtain ⟨F,hf,hm,ho⟩ := hf Q rfl hq
  obtain ⟨p,hp,t,ht,hpt⟩ := one_lt_card.mp hn
  have hu : (t-p)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hpt.symm)
  have hz : normalize p t p = 0 := by rw [normalize_eq,sub_self,zero_div]
  have hi : normalize p t t = 1 := by rw [normalize_eq,div_self (sub_ne_zero.mpr hpt.symm)]
  obtain ⟨m,hk,hv⟩ := a.linear_model h hx (card_pos.mpr ⟨_,hx⟩) ha hh hr
    (t-p)⁻¹ (-(t-p)⁻¹*p)
  obtain ⟨v,I,hv,hw⟩ := Model.anchored hq hen (affine_inj hu _).injOn
    (affine_preserves _ _) hp ht hz hi hv
  obtain ⟨z,hz,hclear⟩ := hv.clear hw (by unfold Chart.size; positivity)
    (fun _ hy => normalize_mem ho hp ht hy) hk
  refine ⟨F,z*(t-p)⁻¹,z*(-(t-p)⁻¹*p),mul_ne_zero hz hu,hf,hm,fun y hy => ?_⟩
  rw [mul_assoc,← mul_add]
  exact hclear y hy

theorem image_difference (P : Finset ℂ) (u v : ℂ) :
    let V := P.image (fun x => u*x+v)
    V - V = (P-P).image (fun x => u*x) := by
  ext y
  constructor
  · intro hy
    obtain ⟨_,ha,_,hb,rfl⟩ := mem_sub.mp hy
    obtain ⟨a,h₁,rfl⟩ := mem_image.mp ha
    obtain ⟨b,h₂,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨_,mem_sub.mpr ⟨a,h₁,b,h₂,rfl⟩,by ring⟩
  · intro hy
    obtain ⟨_,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
    exact mem_sub.mpr ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,by ring⟩

theorem scaled_ratio (P : Finset ℂ) {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    ratio (P.image fun x => u*x + v) ≤ ratio P := by
  rw [ratio,ratio,card_image_of_injective _ (affine_inj hu v)]
  gcongr
  exact Model.not_more (affine_preserves _ _)
end Erdos89.Progress

end
