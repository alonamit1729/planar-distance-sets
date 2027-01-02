module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.FractionalModel
public import Erdos89.DegreeBound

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

open scoped Topology
namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}

def Pins (Q : Finset ℂ) (v : ι → ℂ) (I : Finset ι) :=
  ∀ i ∈ I, ∃ n : ℕ, n ≤ Q.card ∧ v i = n

def Homogeneous (m₀ : Model Q ι X) (y₀ : ℂ → ℂ) (w : ι → ℂ) :=
  ∀ p ∈ Q, form w (m₀.num p) = y₀ p * form w (m₀.den p)

def Rigid (m₀ : Model Q ι X) (y₀ : ℂ → ℂ) (I : Finset ι) :=
  ∀ w, m₀.Homogeneous y₀ w → (∀ i ∈ I, w i = 0) → w = 0

theorem form_shift (v w : ι → ℂ) (t : ℂ) (f : ι → ℤ) :
    form (fun i => v i + t*w i) f = form v f + t*form w f := by
  simp only [form,mul_add,sum_add_distrib,mul_sum]
  exact congrArg (fun z => _ + z) (sum_congr rfl fun _ _ => by ring)

theorem form_difference (u v : ι → ℂ) (f : ι → ℤ) :
    form (u-v) f = form u f - form v f := by
  simp [form,mul_sub,sum_sub_distrib]

theorem adjust (h : m₀.Valid y₀ v) (hw : m₀.Homogeneous y₀ w) {j : ι} (hj : w j ≠ 0) :
    ∃ t : ℂ, m₀.Valid y₀ (fun i => v i + t*w i) ∧ ∃ n : ℕ, n ≤ Q.card ∧ v j + t*w j = n := by
  let avoid := fun p => v j + (-form v (m₀.den p) / form w (m₀.den p)) * w j
  have hi : (Q.image avoid).card < ((range (Q.card+1)).image (Nat.cast : ℕ → ℂ)).card := by
    rw [card_image_of_injective _ Nat.cast_injective,card_range]
    exact Nat.lt_succ_of_le card_image_le
  obtain ⟨x,hx,ha⟩ := exists_mem_notMem_of_card_lt_card hi
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
  let t := ((n:ℂ) - v j) / w j
  have he : v j + t*w j = n := by unfold t; rw [div_mul_cancel₀ _ hj,add_sub_cancel]
  refine ⟨t,?_,n,Nat.le_of_lt_succ (mem_range.mp hn),he⟩
  intro p hp
  obtain ⟨h₁,h₂⟩ := h p hp
  rw [form_shift,form_shift]
  refine ⟨?_,by rw [h₂,hw p hp]; ring⟩
  intro hz
  have hn : form w (m₀.den p) ≠ 0 := fun h => h₁ (by simpa [h] using hz)
  apply ha
  exact mem_image.mpr ⟨p,hp,by
    unfold avoid
    rw [show -form v (m₀.den p) / form w (m₀.den p) = t from
      (div_eq_iff hn).mpr (by linear_combination -hz),he]⟩

theorem pin (h : ∃ v, m₀.Valid y₀ v) :
    ∃ v I, m₀.Valid y₀ v ∧ Pins Q v I ∧ m₀.Rigid y₀ I := by
  let A := univ.filter fun I : Finset ι => ∃ v, m₀.Valid y₀ v ∧ Pins Q v I
  obtain ⟨v,hv⟩ := h
  have h₀ : ∅ ∈ A := mem_filter.mpr ⟨mem_univ _,v,hv,by simp [Pins]⟩
  obtain ⟨I,hI,hmax⟩ := exists_max_image A card ⟨∅,h₀⟩
  obtain ⟨v,hv,hp⟩ := (mem_filter.mp hI).2
  refine ⟨v,I,hv,hp,?_⟩
  intro w hw he
  by_contra hne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  have hJ : j ∉ I := fun hj' => hj (he j hj')
  obtain ⟨t,ht,hn⟩ := adjust hv hw hj
  have h' : insert j I ∈ A := by
    refine mem_filter.mpr ⟨mem_univ _,_,ht,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact hn
    · simpa only [he i hi,mul_zero,add_zero] using hp i hi
  have := hmax _ h'
  rw [card_insert_of_notMem hJ] at this
  omega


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

open scoped Topology
namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}

theorem Rigid.unique (h : m₀.Rigid y₀ I)
    (hv : m₀.Homogeneous y₀ v) (hw : m₀.Homogeneous y₀ w) (he : ∀ i ∈ I, v i = w i) :
    v = w := by
  apply sub_eq_zero.mp
  apply h
  · intro p hp
    rw [form_difference,form_difference,hw p hp,hv p hp,mul_sub]
  · exact fun i hi => sub_eq_zero.mpr (he i hi)

theorem retract (L : Subfield ℂ) :
    ∃ f : ℂ →+ ℂ, (∀ x, f x ∈ L) ∧ (∀ x ∈ L, f x = x) ∧
      ∀ x ∈ L, ∀ y, f (x*y) = x*f y := by
  let g := Algebra.linearMap L ℂ
  have hi : Function.Injective g := FaithfulSMul.algebraMap_injective L ℂ
  obtain ⟨h,hh⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let f := g.comp h
  refine ⟨f.toAddMonoidHom,fun x => (h x).property,?_,?_⟩
  · intro x hx
    let x' : L := ⟨x,hx⟩
    have he : h (g x') = x' := DFunLike.congr_fun hh x'
    change g (h (g x')) = _
    rw [he]
    rfl
  · intro x hx y
    exact f.map_smul (⟨x,hx⟩ : L) y

theorem form_map (f : ℂ →+ ℂ) (v : ι → ℂ) (u : ι → ℤ) :
    form (fun i => f (v i)) u = f (form v u) := by
  unfold form
  rw [map_sum]
  exact sum_congr rfl fun i _ => by simp only [← zsmul_eq_mul,map_zsmul]

theorem Rigid.mem (h : m₀.Rigid y₀ I) (hv : m₀.Valid y₀ v) (hp : Pins Q v I)
    {L : Subfield ℂ} (hy : ∀ p ∈ Q, y₀ p ∈ L) : ∀ i, v i ∈ L := by
  obtain ⟨f,hm,hf,hg⟩ := retract L
  have he : (fun i => f (v i)) = v := by
    refine h.unique ?_ (fun p hp => (hv p hp).2) ?_
    · intro p hP
      rw [form_map,form_map,(hv p hP).2,hg _ (hy p hP)]
    · intro i hi
      apply hf
      obtain ⟨n,_,hn⟩ := hp i hi
      rw [hn]
      rw [← map_natCast L.subtype]
      exact (n:L).property
  intro i
  rw [← congrFun he i]
  exact hm _

theorem Rigid.algebraic (h : m₀.Rigid y₀ I) (hv : m₀.Valid y₀ v) (hp : Pins Q v I)
    (hy : ∀ p ∈ Q, y₀ p ∈ F.K) : ∀ i, IsAlgebraic ℚ (v i) := by
  intro i
  let u : F.K := ⟨_,h.mem hv hp hy i⟩
  exact IsAlgebraic.algebraMap (A := ℂ) (IsAlgebraic.of_finite ℚ u)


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

open scoped Topology
namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}

def row (a : ι → ℤ) : (ι → ℂ) →L[ℂ] ℂ :=
  ∑ i, (a i : ℂ) • (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)

@[simp] theorem row_apply (a : ι → ℤ) (v : ι → ℂ) : row a v = form v a := by
  simp [row,form]

theorem form_cont (a : ι → ℤ) : Continuous (fun v => form v a) := by
  simpa only [← row_apply] using (row a).continuous

def matrix (m : Model Q ι X) (I : Finset ι) (y : ℂ → ℂ) :
    (ι → ℂ) →L[ℂ] ((Q → ℂ) × (I → ℂ)) :=
  (ContinuousLinearMap.pi (fun p : Q => row (m.num p) - y p • row (m.den p))).prod
    (ContinuousLinearMap.pi (fun i : I => ContinuousLinearMap.proj i.val))

theorem matrix_apply (m : Model Q ι X) (I : Finset ι) (y : ℂ → ℂ) (v : ι → ℂ) :
    matrix m I y v = (fun p : Q => form v (m.num p) - y p * form v (m.den p),fun i : I => v i) := by
  ext <;> simp [matrix]

theorem matrix_cont (m : Model Q ι X) (I : Finset ι) : Continuous (m.matrix I) := by
  rw [continuous_clm_apply]
  intro w
  simp only [matrix_apply]
  fun_prop

theorem matrix_inj :
    Function.Injective (m₀.matrix I y₀) ↔ m₀.Rigid y₀ I := by
  rw [injective_iff_map_eq_zero]
  simp only [matrix_apply,Prod.mk_eq_zero,funext_iff,Pi.zero_apply,sub_eq_zero,
    Subtype.forall,Rigid,Homogeneous,and_imp]

theorem Rigid.nearby (hr : m₀.Rigid y₀ I) :
    ∀ᶠ y in 𝓝 y₀, m₀.Rigid y I := by
  have h := ContinuousLinearMap.isOpen_injective.preimage (matrix_cont m₀ I)
  exact (h.eventually_mem (x := y₀) (matrix_inj.mpr hr)).mono fun _ hy => matrix_inj.mp hy

def output (m : Model Q ι X) (v : ι → ℂ) (p : ℂ) :=
  if p ∈ Q then form v (m.num p) / form v (m.den p) else 0

theorem Valid.out (h : m₀.Valid y₀ v) (hp : p ∈ Q) : m₀.output v p = y₀ p := by
  rw [output,if_pos hp,(h p hp).2,mul_div_cancel_right₀ _ (h p hp).1]

theorem Valid.self (h : m₀.Valid y₀ v) : m₀.Valid (m₀.output v) v :=
  fun p hp => by rw [h.out hp]; exact h _ hp

theorem Valid.cont (h : m₀.Valid y₀ v) : ContinuousAt m₀.output v := by
  apply continuousAt_pi.mpr
  intro p
  by_cases hp : p ∈ Q
  · simp only [output,if_pos hp]
    exact (form_cont _).continuousAt.div (form_cont _).continuousAt (h p hp).1
  · simp only [output,if_neg hp]
    exact continuousAt_const

theorem Valid.nearby (h : m₀.Valid y₀ v) :
    ∀ᶠ w in 𝓝 v, m₀.Valid (m₀.output w) w := by
  apply (eventually_all_finset Q).mpr
  intro p hp
  filter_upwards [(form_cont _).continuousAt.eventually_ne (h p hp).1] with w hw
  exact ⟨hw,by rw [output,if_pos hp,div_mul_cancel₀ _ hw]⟩

theorem Valid.rigid (h : m₀.Valid y₀ v) (hr : m₀.Rigid y₀ I) : m₀.Rigid (m₀.output v) I := by
  intro w hw
  exact hr w (fun p hp => by rw [hw p hp,h.out hp])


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

open scoped Topology
namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}

def Preserves (Q : Finset ℂ) (f : ℂ → ℂ) :=
  ∀ c ∈ Motion.all Q, dist (f c.1.1) (f c.1.2) = dist (f c.2.1) (f c.2.2)

def Enough (n : ℕ) :=
  ∀ Q : Finset ℂ, Q.card = n → ratio Q ≤ Real.exp (W n / 100) → FieldModel Q (100*(W n)^2)

theorem enough : ∀ᶠ n in atTop, Enough n := degree_bound_exp

theorem not_more (he : Preserves Q y₀) :
    distinctDistances (Q.image y₀) ≤ distinctDistances Q := by
  let f := fun s : Segment => dist (y₀ s.1) (y₀ s.2)
  have h : distanceSet (Q.image y₀) ⊆ Q.offDiag.image f := by
    intro t ht
    obtain ⟨⟨z,w⟩,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨hz,hw,hne⟩ := mem_offDiag.mp hs
    obtain ⟨x,hx,hz⟩ := mem_image.mp hz
    obtain ⟨y,hy,hw⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,fun h => hne
      (hz.symm.trans ((congrArg _ h).trans hw))⟩,by simp [f,hz,hw]⟩
  apply le_trans (card_le_card h)
  have hs (s) (hs : s ∈ Q.offDiag.image f) : ∃ p ∈ Q.offDiag, f p = s := mem_image.mp hs
  choose! g hg hf using hs
  apply card_le_card_of_injOn (fun s => lengthOf (g s))
  · exact fun s h => mem_image.mpr ⟨_,hg s h,rfl⟩
  · intro x hx y hy he'
    have e : (g x,g y) ∈ Motion.all Q := mem_comparisons.mpr ⟨hg _ hx,hg _ hy,he'⟩
    exact (hf x hx).symm.trans ((he _ e).trans (hf y hy))

theorem field_of_preserves (hq : ratio Q ≤ Real.exp (W Q.card / 100)) (ha : Enough Q.card)
    (hi : Set.InjOn y₀ (Q : Set ℂ)) (he : Preserves Q y₀)
    (hp : p ∈ Q) (ht : t ∈ Q) (hz : y₀ p = 0) (ho : y₀ t = 1) :
    ∃ F : StableField, (F.degree : ℝ) ≤ 100*(W Q.card)^2 ∧ ∀ x ∈ Q, y₀ x ∈ F.K := by
  have hc := card_image_iff.mpr hi
  have hr : ratio (Q.image y₀) ≤ Real.exp (W Q.card / 100) := by
    apply le_trans _ hq
    unfold ratio
    rw [hc]
    gcongr
    exact not_more he
  obtain ⟨F,hF,⟨a⟩⟩ := ha _ hc hr
  have h (x) (hx : x ∈ Q) := a.image (y₀ x) (mem_image_of_mem _ hx)
  have hv := h _ hp
  rw [hz,mul_zero,zero_add] at hv
  have hu := F.K.sub_mem (h _ ht) hv
  rw [ho,mul_one,add_sub_cancel_right] at hu
  refine ⟨F,hF,fun x hx => ?_⟩
  have hs := F.K.div_mem (F.K.sub_mem (h x hx) hv) hu
  rwa [add_sub_cancel_right,mul_div_cancel_left₀ _ a.hu] at hs

theorem Valid.inj_nearby (h : m₀.Valid y₀ v) (hi : Set.InjOn y₀ (Q : Set ℂ)) :
    ∀ᶠ w in 𝓝 v, Set.InjOn (m₀.output w) (Q : Set ℂ) := by
  have h' : ∀ᶠ w in 𝓝 v, ∀ p ∈ Q.offDiag, m₀.output w p.1 ≠ m₀.output w p.2 := by
    apply (eventually_all_finset _).mpr
    intro s hs
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hs
    have h₀ : m₀.output v s.1 - m₀.output v s.2 ≠ 0 := by
      rw [h.out hx,h.out hy]
      exact sub_ne_zero.mpr (hi.ne hx hy hne)
    have ht := continuousAt_pi.mp h.cont
    exact ((ht s.1 |>.sub (ht s.2)).eventually_ne h₀).mono fun _ h => sub_ne_zero.mp h
  exact h'.mono fun _ hw x hx y hy he => by_contra fun hn =>
    hw (x,y) (mem_offDiag.mpr ⟨hx,hy,hn⟩) he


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

open scoped Topology
namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}

/-- A choice of parameter values with all free entries fixed, in a
configuration normalized at two points. -/
structure Anchored (m : Model Q ι X) (I : Finset ι) (v : ι → ℂ) (p t : ℂ) : Prop where
  ratio_le : ratio Q ≤ Real.exp (W Q.card / 100)
  size : Enough Q.card
  first : p ∈ Q
  second : t ∈ Q
  good : m.Valid (m.output v) v
  inj : Set.InjOn (m.output v) (Q : Set ℂ)
  pins : Pins Q v I
  rigid : m.Rigid (m.output v) I
  zero : m.output v p = 0
  one : m.output v t = 1
  equal : Preserves Q (m.output v)

theorem anchored (hq : ratio Q ≤ Real.exp (W Q.card / 100)) (ha : Enough Q.card)
    (hi : Set.InjOn y₀ (Q : Set ℂ)) (he : Preserves Q y₀)
    (hp : p ∈ Q) (ht : t ∈ Q) (hz : y₀ p = 0) (ho : y₀ t = 1)
    (hv : ∃ v, m₀.Valid y₀ v) :
    ∃ v I, m₀.Anchored I v p t ∧ m₀.Valid y₀ v := by
  obtain ⟨v,I,h,hf,hr⟩ := pin hv
  refine ⟨v,I,⟨hq,ha,hp,ht,h.self,?_,hf,h.rigid hr,(h.out hp).trans hz,
    (h.out ht).trans ho,?_⟩,h⟩
  · intro x hx y hy ht
    exact hi hx hy ((h.out hx).symm.trans (ht.trans (h.out hy)))
  · intro c hc
    obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hc
    obtain ⟨h₃,h₄,_⟩ := mem_offDiag.mp h₁
    obtain ⟨h₅,h₆,_⟩ := mem_offDiag.mp h₂
    rw [h.out h₃,h.out h₄,h.out h₅,h.out h₆]
    exact he c hc

theorem Anchored.field (h : m₀.Anchored I v p t) :
    ∃ F : StableField, (F.degree : ℝ) ≤ 100*(W Q.card)^2 ∧
      (∀ x ∈ Q, m₀.output v x ∈ F.K) ∧ ∀ i, v i ∈ F.K := by
  obtain ⟨F,hF,h₁⟩ := field_of_preserves h.ratio_le h.size h.inj h.equal h.first h.second h.zero h.one
  exact ⟨F,hF,h₁,h.rigid.mem h.good h.pins h₁⟩

def Constraints (m : Model Q ι X) (I : Finset ι) (v : ι → ℂ) (p t : ℂ) (w : ι → ℂ) :=
  (∀ i ∈ I, w i = v i) ∧ m.output w p = 0 ∧ m.output w t = 1 ∧ Preserves Q (m.output w)

theorem Anchored.nearby (h : m₀.Anchored I v p t) :
    ∀ᶠ w in 𝓝 v, m₀.Valid (m₀.output w) w ∧
      (m₀.Constraints I v p t w → ∀ i, IsAlgebraic ℚ (w i)) := by
  filter_upwards [h.good.nearby,h.good.inj_nearby h.inj,h.good.cont.eventually h.rigid.nearby]
    with w hv hi hr
  refine ⟨hv,?_⟩
  rintro ⟨hw,h₀,h₁,he⟩
  obtain ⟨F,_,hF⟩ := field_of_preserves h.ratio_le h.size hi he h.first h.second h₀ h₁
  exact Rigid.algebraic hr hv (fun i hi => by rw [hw i hi]; exact h.pins i hi) hF


end Model
end Erdos89.Progress

end
