module

public import Erdos89.LocalDigits

@[expose] public section

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

/-- An affine copy of either complex coordinate inside the field. -/
structure Axis (P : Finset ℂ) (F : StableField) (b : Bool) where
  atPt : ℂ → F.K
  ratio : ℂ
  nz : ratio ≠ 0
  sub : ∀ x ∈ P, ∀ y ∈ P, ((atPt x - atPt y : F.K) : ℂ) = ratio * twist b (x-y)

def asField (F : StableField) (z : ℂ) : F.K := if h : z ∈ F.K then ⟨z,h⟩ else 0

theorem asField_coe (h : x ∈ F.K) : ((asField F x : F.K) : ℂ) = x := by
  rw [asField,dif_pos h]

theorem twist_mul (b : Bool) (x y : ℂ) : twist b (x*y) = twist b x * twist b y := by
  cases b <;> simp [twist]

def side (o b : Bool) := if o then !b else b

theorem twist_xor (b o : Bool) (x : ℂ) : twist (side o b) (twist o x) = twist b x := by
  cases b <;> cases o <;> simp [twist,side]

namespace Axis
variable (X : Axis P F b) (Y : Axis P F (side o b))

def original (a : Realization P F) (b : Bool) : Axis P F b where
  atPt x := asField F (twist b (a.u*x+a.v))
  ratio := twist b a.u
  nz := by cases b <;> simp [twist,a.hu]
  sub := by
    intro x hx y hy
    have hh (t) (ht : t ∈ P) : twist b (a.u*t+a.v) ∈ F.K := by
      cases b
      · exact a.image t ht
      · exact F.stable _ (a.image t ht)
    change (asField F _ : ℂ) - (asField F _ : ℂ) = _
    rw [asField_coe (hh _ hx),asField_coe (hh _ hy),← twist_sub,
      add_sub_add_right_eq_sub,← mul_sub,twist_mul]

def adjust (u w : F.K) (hu : u ≠ 0) : Axis P F b where
  atPt x := u * X.atPt x + w
  ratio := u * X.ratio
  nz := mul_ne_zero (by exact_mod_cast hu) X.nz
  sub := by
    intro x hx y hy
    rw [add_sub_add_right_eq_sub,← mul_sub]
    change (u:ℂ) * ((X.atPt x - X.atPt y : F.K) : ℂ) = _
    rw [X.sub _ hx _ hy,mul_assoc]

theorem inj : Set.InjOn X.atPt P := by
  intro x hx y hy he
  have h := X.sub x hx y hy
  rw [he,sub_self] at h
  have hh : twist b (x-y) = 0 := (mul_eq_zero.mp h.symm).resolve_left X.nz
  exact sub_eq_zero.mp ((twist_iso b).injective (hh.trans (by cases b <;> simp [twist])))

def delta (s : Segment) := X.atPt s.2 - X.atPt s.1

theorem delta_ne {s : Segment} (hs : s ∈ P.offDiag) : X.delta s ≠ 0 :=
  sub_ne_zero.mpr (X.inj.ne (mem_offDiag.mp hs).2.1 (mem_offDiag.mp hs).1
    (mem_offDiag.mp hs).2.2.symm)

def factor (g : Motion) : ℂ := Y.ratio / X.ratio * twist (side o b) g.u

theorem scale_eq (hx : x ∈ dom o P g) (hy : y ∈ dom o P g) :
    ((Y.atPt (send o g x) - Y.atPt (send o g y) : F.K) : ℂ) =
    X.factor Y g * ((X.atPt x - X.atPt y : F.K) : ℂ) := by
  rw [Y.sub _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2,
    X.sub _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1]
  unfold send Motion.act factor
  rw [add_sub_add_right_eq_sub,← mul_sub,← twist_sub,twist_mul,twist_xor]
  field_simp [X.nz]

theorem valid (hg : 2 ≤ Spin.freq o P g) : X.factor Y g ∈ F.K := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hg
  have h := X.scale_eq Y hx hy
  have hx' := (mem_filter.mp hx).1
  have hy' := (mem_filter.mp hy).1
  have hn : ((X.atPt x - X.atPt y : F.K) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr (X.inj.ne hx' hy' hne))
  rw [← (div_eq_iff hn).mpr h]
  exact F.K.div_mem (Subtype.property _) (Subtype.property _)

def slope (g : Motion) : F.K := asField F (X.factor Y g)

theorem slope_coe (hg : 2 ≤ Spin.freq o P g) : (X.slope Y g : ℂ) = X.factor Y g :=
  asField_coe (X.valid Y hg)

theorem scale (hg : 2 ≤ Spin.freq o P g) (hx : x ∈ dom o P g) (hy : y ∈ dom o P g) :
    Y.atPt (send o g x) - Y.atPt (send o g y) = X.slope Y g * (X.atPt x - X.atPt y) := by
  apply Subtype.ext
  change ((Y.atPt _ - Y.atPt _ : F.K) : ℂ) = (X.slope Y g : ℂ) * ((X.atPt x - X.atPt y : F.K) : ℂ)
  rw [X.slope_coe Y hg,X.scale_eq Y hx hy]

end Axis

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

namespace Axis
variable (X : Axis P F b) (Y : Axis P F (side o b))

theorem moved (hz : z ∈ all P) :
    Y.delta z.2 = X.slope Y (move o z) * X.delta z.1 := by
  have h := X.scale Y (freq_two o hz) (snd_mem o hz) (fst_mem o hz)
  rw [send_snd o hz,send_fst] at h
  exact h

theorem slope_ne (hz : z ∈ all P) : X.slope Y (move o z) ≠ 0 := by
  intro he
  have h := X.moved Y hz
  rw [he,zero_mul] at h
  exact Y.delta_ne (mem_comparisons.mp hz).2.1 h

theorem prod_factor (X' : Axis P F (!b)) (Y' : Axis P F (side o (!b))) (hg : ‖g.u‖ = 1) :
    X.factor Y g * X'.factor Y' g = Y.ratio/X.ratio * (Y'.ratio/X'.ratio) := by
  have he : side o (!b) = !(side o b) := by cases b <;> cases o <;> rfl
  have hh : twist (side o b) g.u * twist (side o (!b)) g.u = 1 := by
    rw [he,twist_neg,Complex.mul_conj,Complex.normSq_eq_norm_sq,twist_norm,hg]
    norm_num
  unfold factor
  rw [mul_mul_mul_comm,hh,mul_one]

theorem prod_slope (X' : Axis P F (!b)) (Y' : Axis P F (side o (!b))) (hg : ‖g.u‖ = 1)
    (hg' : 2 ≤ Spin.freq o P g) :
    ((X.slope Y g * X'.slope Y' g : F.K) : ℂ) = Y.ratio/X.ratio * (Y'.ratio/X'.ratio) := by
  change (X.slope Y g : ℂ) * (X'.slope Y' g : ℂ) = _
  rw [X.slope_coe Y hg',X'.slope_coe Y' hg',X.prod_factor Y X' Y' hg]

theorem product_same (X' : Axis P F (!b)) (Y' : Axis P F (side o (!b))) (hz : z ∈ all P)
    (hw : w ∈ all P) :
    X.slope Y (move o z) * X'.slope Y' (move o z) =
    X.slope Y (move o w) * X'.slope Y' (move o w) := by
  apply Subtype.ext
  exact (X.prod_slope Y X' Y' (unit_move _ hz) (freq_two _ hz)).trans
    (X.prod_slope Y X' Y' (unit_move _ hw) (freq_two _ hw)).symm

def anchor (P : Finset ℂ) (o : Bool) (g : Motion) :=
  if h : (dom o P g).Nonempty then h.choose else 0

def trans (g : Motion) :=
  Y.atPt (send o g (anchor P o g)) - X.slope Y g * X.atPt (anchor P o g)

theorem formula (hg : 2 ≤ Spin.freq o P g) (hx : x ∈ dom o P g) :
    Y.atPt (send o g x) = X.slope Y g * X.atPt x + X.trans Y g := by
  have ha : anchor P o g ∈ dom o P g := by
    have hh : (dom o P g).Nonempty := ⟨x,hx⟩
    rw [anchor,dif_pos hh]
    exact hh.choose_spec
  have he := X.scale Y hg hx ha
  unfold trans
  linear_combination he

variable (Y : Axis P F b)

abbrev coeff := X.slope (o := false) Y
abbrev shift := X.trans (o := false) Y

theorem opposite_coeff (hz : z ∈ all P) :
    X.coeff Y (ofPair (opposite z)) = - X.coeff Y (ofPair z) := by
  have h₁ := X.moved (o := false) Y hz |>.symm
  have h₂ := X.moved (o := false) Y (opposite_mem hz) |>.symm
  apply mul_right_cancel₀ (X.delta_ne (mem_comparisons.mp hz).1)
  rw [neg_mul]
  change X.coeff Y (ofPair (opposite z)) * X.delta z.1 = Y.delta (opposite z).2 at h₂
  change X.coeff Y (ofPair z) * X.delta z.1 = Y.delta z.2 at h₁
  rw [h₂,h₁]
  exact (neg_sub _ _).symm

theorem coeff_unit (hz : z ∈ all P) (hs : val p (X.delta z.1) = 1)
    (ht : val p (Y.delta z.2) = 1) : val p (X.coeff Y (ofPair z)) = 1 := by
  have h : Y.delta z.2 = X.coeff Y (ofPair z) * X.delta z.1 := X.moved (o := false) Y hz
  rw [h,map_mul,hs,mul_one] at ht
  exact ht

end Axis

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

namespace Axis
variable (X Y : Axis P F b)

theorem first (hz : z ∈ all P) :
    Y.atPt z.2.1 = X.coeff Y (ofPair z) * X.atPt z.1.1 + X.shift Y (ofPair z) := by
  have h := X.formula (o := false) Y (freq_two _ hz) (fst_mem _ hz)
  rw [send_fst] at h
  exact h

theorem last (hz : z ∈ all P) :
    Y.atPt z.2.2 = X.coeff Y (ofPair z) * X.atPt z.1.2 + X.shift Y (ofPair z) := by
  have h := X.formula (o := false) Y (freq_two _ hz) (snd_mem _ hz)
  rw [send_snd _ hz] at h
  exact h

def labels (p : Place F.K) (n : ℕ) := code p n ∘ X.atPt

def linear (p : Place F.K) (g : Motion) := action p (X.coeff Y g)

def tag (p : Place F.K) (g : Motion) := red p (X.coeff Y g)

structure UnitPair (p : Place F.K) (A : Finset Comparison) : Prop where
  sub : A ⊆ all P
  src : ∀ z ∈ A, val p (X.delta z.1) = 1
  tgt : ∀ z ∈ A, val p (Y.delta z.2) = 1

namespace UnitPair
variable {X Y : Axis P F b} (h : X.UnitPair Y p A)

include h in
theorem unit (hz : z ∈ A) : val p (X.coeff Y (ofPair z)) = 1 :=
  X.coeff_unit Y (h.sub hz) (h.src z hz) (h.tgt z hz)

include h in
theorem unit' (hg : g ∈ A.image ofPair) : val p (X.coeff Y g) = 1 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  exact h.unit hz

def affine (h : X.UnitPair Y p A) (n : ℕ) :
    Affine A (X.labels p n) (Y.labels p n) where
  linear := X.linear Y p
  shift := code p n ∘ X.shift Y
  first := by
    intro z hz
    simp only [linear,labels,Function.comp_apply,X.first Y (h.sub hz),
      map_add,code_scale (h.unit hz)]
  last := by
    intro z hz
    simp only [linear,labels,Function.comp_apply,X.last Y (h.sub hz),
      map_add,code_scale (h.unit hz)]
  across := by
    intro z hz
    have he := X.first Y (opposite_mem (h.sub hz))
    rw [X.opposite_coeff Y (h.sub hz),neg_mul] at he
    change code p n (Y.atPt (opposite z).2.1) = _
    rw [he,map_add,map_neg,code_scale (h.unit hz)]
    rfl
  cross := by
    intro z hz
    have he := X.last Y (opposite_mem (h.sub hz))
    rw [X.opposite_coeff Y (h.sub hz),neg_mul] at he
    change code p n (Y.atPt (opposite z).2.2) = _
    rw [he,map_add,map_neg,code_scale (h.unit hz)]
    rfl
  same := by
    intro z hz w hw he
    have hh := congrArg (X.coeff Y) he
    rw [X.opposite_coeff Y (h.sub hz),X.opposite_coeff Y (h.sub hw),neg_inj] at hh
    rw [linear,linear,hh]

include h

theorem travel (hu : U ⊆ P) (n : ℕ) :
    transports (A.image ofPair) U P (X.labels p n) (Y.labels p n) (X.linear Y p) := by
  intro g hg x hx hx' y hy hy'
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  have he : Y.atPt ((ofPair z).act x) - Y.atPt ((ofPair z).act y) =
      X.coeff Y (ofPair z) * (X.atPt x - X.atPt y) :=
    X.scale (o := false) Y (freq_two false (h.sub hz))
      (mem_filter.mpr ⟨hu hx,hx'⟩) (mem_filter.mpr ⟨hu hy,hy'⟩)
  simp only [linear,labels,Function.comp_apply,← map_sub,he,code_scale (h.unit hz)]

theorem determined :
    Local.determined A (X.labels p 1) (Y.labels p 1) (X.tag Y p) := by
  intro z hz w hw h₁ h₂ h₃ h₄
  have hs : red p (X.delta z.1) = red p (X.delta w.1) := by
    apply (one_res (h.src _ hz).le (h.src _ hw).le).mp
    unfold labels at h₁ h₂
    simp only [Function.comp_apply] at h₁ h₂
    rw [delta,delta,map_sub,map_sub,h₁,h₂]
  have ht : red p (Y.delta z.2) = red p (Y.delta w.2) := by
    apply (one_res (h.tgt _ hz).le (h.tgt _ hw).le).mp
    unfold labels at h₃ h₄
    simp only [Function.comp_apply] at h₃ h₄
    rw [delta,delta,map_sub,map_sub,h₃,h₄]
  have hh (z) (hz : z ∈ A) :
      red p (Y.delta z.2) = X.tag Y p (ofPair z) * red p (X.delta z.1) := by
    rw [show Y.delta z.2 = X.coeff Y (ofPair z) * X.delta z.1 from
      X.moved (o := false) Y (h.sub hz)]
    exact red_mul (h.unit hz).le (h.src _ hz).le
  rw [hh _ hz,hh _ hw,hs] at ht
  exact mul_right_cancel₀ (red_ne (h.src _ hw)) ht

end UnitPair
end Axis

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

namespace Axis
variable (X : Axis P F b)

def residue (p : Place F.K) (x : ℂ) := red p (X.atPt x)
def inside (p : Place F.K) (U : Finset ℂ) := ∀ x ∈ U, val p (X.atPt x) ≤ 1
def units (p : Place F.K) (D : Finset Segment) := ∀ s ∈ D, val p (X.delta s) = 1
structure Normal (p : Place F.K) (U V : Finset ℂ) : Prop where
  bounded : X.inside p (U ∪ V)
  cut : X.units p (U ×ˢ V)

variable {X} {Y : Axis P F b}

theorem inside.labels_iff (h : X.inside p U) (hx : x ∈ U) (hy : y ∈ U) :
    X.labels p 1 x = X.labels p 1 y ↔ X.residue p x = X.residue p y :=
  one_res (h _ hx) (h _ hy)

theorem inside.count (h : X.inside p U) :
    (U.image (X.labels p 1)).card = (U.image (X.residue p)).card := by
  have hi : Set.InjOn (digit p) (U.image (X.labels p 1)) := by
    intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    apply (h.labels_iff ha hb).mpr
    exact (code_one (h a ha)).symm.trans (he.trans (code_one (h b hb)))
  rw [← card_image_of_injOn hi,image_image]
  exact congrArg card (image_congr (fun x hx => code_one (h _ hx)))

theorem inside.size (_h : X.inside p U) :
    (U.image (X.residue p)).card ≤ Ideal.absNorm p.asIdeal := by
  let _ := Fintype.ofFinite (Res p)
  rw [← card_res, Nat.card_eq_fintype_card]
  exact card_le_univ _

theorem Normal.scalar (h : X.Normal p U V) (hu : U ⊆ P) (hv : V ⊆ P)
    (he : ((U.image (X.residue p)).card:ℝ) ≤ B)
    (ht : ∀ i ∈ I, ∃ Y : Axis P F b, Y.units p (G i)) :
    ScalarData P U V I G H B (X.labels p) (step p) := by
  refine ⟨fun i => funext (fun x => code_step p i (X.atPt x)), separate p X.inj, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [labels,Function.comp_apply,code_base,cls_zero]
    exact h.bounded x hx
  · rw [inside.count (X := X) (p := p) (U := U)
        (fun _ hx => h.bounded _ (mem_union_left _ hx))]
    exact he
  · intro n i hi A ha hs hg
    obtain ⟨Y,hh⟩ := ht _ hi
    have a : X.UnitPair Y p A :=
      ⟨ha.direct.all,fun _ hx => h.cut _ (hs _ hx),fun _ hx => hh _ (hg _ hx)⟩
    exact ⟨_,⟨a.affine n⟩⟩
  · intro i hi A ha hs hg
    obtain ⟨Y,hh⟩ := ht _ hi
    have a : X.UnitPair Y p A :=
      ⟨ha.direct.all,fun _ hx => h.cut _ (hs _ hx),fun _ hx => hh _ (hg _ hx)⟩
    refine ⟨Y.labels p,X.linear Y p,(fun g x => if step p x = 0 then X.linear Y p g x else 0),
      (a.affine 1).link ha.direct.all,?_,a.travel (union_subset hu hv),fun _ hg => action_commutes (a.unit' hg),?_⟩
    · intro z hz w hw h₁ h₂ h₃ h₄
      have hh := action_agrees (a.unit hz) (a.unit hw) (a.determined _ hz _ hw h₁ h₂ h₃ h₄)
      funext x
      dsimp only
      split
      · exact hh x (by assumption)
      · rfl
    · intro z hz w hw he x hx
      simpa only [hx,if_true,AddMonoidHom.id_apply] using congrFun he x

theorem Normal.characteristic (a : Bed P U V I G C H K Q Z) (r : Reserves K Z B M k m)
    (h : X.Normal p U V)
    (hc : ∀ x ∈ U, ∀ y ∈ U, X.residue p x = X.residue p y)
    (ht : ∀ i ∈ I, ∃ Y : Axis P F b, Y.units p (G i)) :
    (prime p:ℝ) < M^50 := by
  have hh : X.inside p U := fun _ hx => h.bounded _ (mem_union_left _ hx)
  have he : ((U.image (X.residue p)).card:ℝ) ≤ B := by
    have h₁ : (U.image (X.residue p)).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      exact hc _ hu _ hv
    exact le_trans (by exact_mod_cast h₁ : ((U.image (X.residue p)).card:ℝ) ≤ 1)
      (by linarith [r.base,r.ge])
  exact (h.scalar (H := H) a.side₁ a.side₂ he ht).characteristic a r
    (digit_order p) (fun _ hx _ hy => (hh.labels_iff hx hy).mpr (hc _ hx _ hy))

end Axis

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {β : Type} [DecidableEq β] [Fintype β]
    {places : β → Place F.K} {colors : β → Bool} {e : β × Bool → ℕ}

abbrev Axes (P : Finset ℂ) (F : StableField) (colors : β → Bool) :=
  (j : β × Bool) → Axis P F (side j.2 (colors j.1))

namespace Axes
variable (h : Function.Injective (prime ∘ places)) (X Y : Axes P F colors)

def levels : (system places h).Tower := fun j => (X j).labels (places j.1)

def vector (g : Motion) : β × Bool → F.K := fun j => (X j).coeff (Y j) g

def tags (g : Motion) : (system places h).Scalars := fun j =>
  (X j).tag (Y j) (places j.1) g

variable {X Y} (a : ∀ j, (X j).UnitPair (Y j) (places j.1) A)

def changeAt (a : ∀ j, (X j).UnitPair (Y j) (places j.1) A) (e : β × Bool → ℕ) :
    Affine A (jointDepth _ (levels h X) e) (jointDepth _ (levels h Y) e) where
  linear g := diagonal h (vector X Y g)
  shift g j := ((a j).affine (e j)).shift g
  first z hz := funext fun j => ((a j).affine (e j)).first z hz
  last z hz := funext fun j => ((a j).affine (e j)).last z hz
  across z hz := funext fun j => ((a j).affine (e j)).across z hz
  cross z hz := funext fun j => ((a j).affine (e j)).cross z hz
  same := by
    intro z hz w hw he
    apply AddEquiv.ext
    intro x
    funext j
    exact DFunLike.congr_fun (((a j).affine (e j)).same z hz w hw he) (x j)

include a h in
theorem pair (hz : z ∈ A) (hw : w ∈ A) (i : β) :
    tags h X Y (ofPair z) (i,false) * tags h X Y (ofPair z) (i,true) =
    tags h X Y (ofPair w) (i,false) * tags h X Y (ofPair w) (i,true) := by
  change red (places i) _ * red (places i) _ = red (places i) _ * red (places i) _
  rw [← red_mul ((a (i,false)).unit hz).le ((a (i,true)).unit hz).le,
    ← red_mul ((a (i,false)).unit hw).le ((a (i,true)).unit hw).le]
  exact congrArg (red (places i)) ((X (i,false)).product_same (o := false) (Y (i,false))
    (X (i,true)) (Y (i,true)) ((a (i,false)).sub hz) ((a (i,false)).sub hw))

theorem lowest (X : Axes P F colors) (he : ∀ i, 1 ≤ e i) (x : ℂ) (j : β × Bool) :
    drop ((system places h).step j.1) (e j - 1) (jointDepth _ (levels h X) e x j) =
      (X j).labels (places j.1) 1 x :=
  depth_first (Y := (X j).labels (places j.1)) (p := step (places j.1))
    (fun i => funext (fun y => code_step (places j.1) i ((X j).atPt y))) x (he j)

theorem groundAt (X : Axes P F colors) (he : ∀ i, 1 ≤ e i)
    (hu : ∀ j, val (places j.1) ((X j).atPt x) ≤ 1) :
    ground _ e (jointDepth _ (levels h X) e x) := by
  intro i
  have hh := lowest h X he x (i,false)
  apply (congrArg (step (places i)) hh).trans
  change step (places i) (code (places i) (0+1) _) = 0
  rw [code_step,code_base,cls_zero]
  exact hu (i,false)

theorem readAt (X : Axes P F colors) (he : ∀ i, 1 ≤ e i)
    (hu : ∀ j, val (places j.1) ((X j).atPt x) ≤ 1) (i : β) :
    baseDigit _ e (jointDepth _ (levels h X) e x) i =
      (X (i,false)).residue (places i) x :=
  (congrArg (digit (places i)) (lowest h X he x (i,false))).trans (code_one (hu (i,false)))

end Axes

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {β : Type} [DecidableEq β] [Fintype β]
    {places : β → Place F.K} {colors : β → Bool} {e : β × Bool → ℕ}

namespace Axes

variable (h : Function.Injective (prime ∘ places)) {X Y : Axes P F colors}

def reading (he : ∀ i, 1 ≤ e i) (a : ∀ j, (X j).UnitPair (Y j) (places j.1) A)
    (hu : U ∪ V ⊆ P) (hx : ∀ j, (X j).inside (places j.1) (U ∪ V))
    (hs : ∀ z ∈ A, z.1 ∈ U ×ˢ V) :
    Reading (system places h) P (U ∪ V) (jointDepth _ (levels h X) e) e A where
  Y := jointDepth _ (levels h Y) e
  act := changeAt h a e
  coeff := tags h X Y
  diag g hg := diagonals h (u := vector X Y g) (fun j => (a j).unit' hg)
  pair _ hz _ hw := pair h a hz hw
  travel := by
    intro g hg x h₁ h₂ y h₃ h₄
    exact funext fun j => (a j).travel hu (e j) g hg x h₁ h₂ y h₃ h₄
  under := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp (hs z hz)
    exact ⟨groundAt h X he (fun j => hx j _ (mem_union_left _ h₁)),
      groundAt h X he (fun j => hx j _ (mem_union_right _ h₂))⟩
  apart := by
    intro z hz i
    obtain ⟨h₁,h₂⟩ := mem_product.mp (hs z hz)
    have ha j := hx j _ (mem_union_left _ h₁)
    have hb j := hx j _ (mem_union_right _ h₂)
    rw [readAt h X he ha, readAt h X he hb]
    exact fun eq => ((a (i,false)).src z hz).not_lt
      ((red_iff (hb (i,false)) (ha (i,false))).mp eq.symm)

theorem joint (hu : U ⊆ P) (hv : V ⊆ P)
    (hx : ∀ j, (X j).Normal (places j.1) U V)
    (hc : ∀ i, (Ideal.absNorm (places i).asIdeal : ℝ) ≤ B)
    (ht : ∀ i ∈ I, ∃ Y : Axes P F colors, ∀ j, (Y j).units (places j.1) (G i)) :
    JointData (system places h) P U V I G H B (levels h X) := by
  constructor
  · intro j
    have hs : (X j).inside (places j.1) U := fun _ hm =>
      (hx j).bounded _ (mem_union_left _ hm)
    have hr : ∀ i ∈ I, ∃ Y : Axis P F (side j.2 (colors j.1)), Y.units (places j.1) (G i) := by
      intro i hi
      obtain ⟨Y,hy⟩ := ht _ hi
      exact ⟨Y j,hy j⟩
    convert! (hx j).scalar (H := H) hu hv ((Nat.cast_le.mpr hs.size).trans (hc j.1)) hr using 1
  · intro e he i hi A ha hs hg
    obtain ⟨Y,hy⟩ := ht _ hi
    have a : ∀ j, (X j).UnitPair (Y j) (places j.1) A := fun j =>
      ⟨ha.direct.all,fun _ hz => (hx j).cut _ (hs _ hz),fun _ hz => hy j _ (hg _ hz)⟩
    exact ⟨reading h he a (union_subset hu hv) (fun j => (hx j).bounded) hs⟩

def pattern (places : β → Place F.K) (X : Axes P F colors) (x : ℂ) : (i : β) → Res (places i) :=
  fun i => (X (i,false)).residue (places i) x

theorem test (a : Bed P U V I G C H K Q Z) (r : JointRoom (system places h) K Q Z B M k m)
    (hx : ∀ j, (X j).Normal (places j.1) U V)
    (hc : ∀ i, (Ideal.absNorm (places i).asIdeal : ℝ) ≤ B)
    (ht : ∀ i ∈ I, ∃ Y : Axes P F colors, ∀ j, (Y j).units (places j.1) (G i)) :
    (∏ i, (prime (places i):ℝ)) ≤ M^9204 * (U.image (pattern places X)).card := by
  have hh := (joint (H := H) h a.side₁ a.side₂ hx hc ht).test a r
  have he : ((U.image (initials _ (levels h X))).card:ℝ) ≤ (U.image (pattern places X)).card := by
    rw [← mul_one (((U.image (pattern places X)).card):ℝ)]
    apply Spatial.image_by _ le_rfl (by norm_num)
    intro D hd eq
    have : (D.image (initials _ (levels h X))).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx' y hy'
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx'
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy'
      funext i
      exact ((hx (i,false)).bounded.labels_iff (mem_union_left _ (hd hu))
        (mem_union_left _ (hd hv))).mpr (congrFun (eq _ hu _ hv) i)
    exact_mod_cast this
  have hm := r.mpos
  have hl := hh.trans (mul_le_mul_of_nonneg_left he (by positivity))
  rw [Digits.moduli,Nat.cast_prod] at hl
  exact hl

end Axes

end Erdos89.FinitePlace

end
