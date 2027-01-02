module

public import Erdos89.FourOrbit

@[expose] public section

/-!
# Embedding indices for each chosen orbit
-/

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion Layers
namespace Places

variable {P S : Finset ℂ} {K : Subfield ℂ} {q C δ : ℝ} {hK : Stable K}
    {U A : Finset (K →+* ℂ)} {j : Fin 4} {f : Lift P K}
    {a : A → Coordinate P} {G : Motion → Prop} {g : Motion}

variable (h : Chosen P q δ hK U A j f a S G)

namespace Chosen


def one (i : U) : A := ⟨i, h.included _ i.property (self hK i.val)⟩
def two (i : U) : A := ⟨post i.val,h.included _ i.property (by simp [orbit])⟩
def three (i : U) : A := ⟨pre hK i.val,h.included _ i.property (by simp [orbit])⟩
def four (i : U) : A := ⟨post (pre hK i.val),h.included _ i.property (by simp [orbit])⟩

def first (i : U) : Finset A := {h.one i,h.two i}
def second (i : U) : Finset A := {h.three i,h.four i}
def indices (i : U) : Finset A :=
  if j = 1 then h.first i else h.first i ∪ h.second i

theorem supported (i : U) (l : A) (hl : l ∈ h.first i ∪ h.second i) :
    l.val ∈ orbit hK i.val := by
  simp only [first,second,mem_union,mem_insert,mem_singleton] at hl
  rcases hl with (rfl|rfl)|rfl|rfl <;> simp [one,two,three,four,orbit]

theorem within (i : U) : h.indices i ⊆ h.first i ∪ h.second i := by
  unfold indices
  split
  · exact subset_union_left
  exact Subset.rfl

theorem apart (i i' : U) (hn : i ≠ i') :
    Disjoint (h.first i ∪ h.second i) (h.first i' ∪ h.second i') :=
  disjoint_left.mpr fun _ hl hl' =>
    disjoint_left.mp (h.separate i.property i'.property (fun e => hn (Subtype.ext e)))
      (h.supported i _ hl) (h.supported i' _ hl')

theorem disjoint (i i' : U) (hn : i ≠ i') :
    Disjoint (h.indices i) (h.indices i') := (h.apart i i' hn).mono (h.within i) (h.within i')

theorem outside (t : U → ℕ) (i : U) {l : A} (hl : l ∈ h.first i ∪ h.second i) :
    l ∉ past t h.indices (t i) := by
  intro e
  obtain ⟨i',hi',hh⟩ := in_past.mp e
  exact disjoint_left.mp (h.apart i i' (by rintro rfl;exact lt_irrefl _ hi')) hl (h.within _ hh)

include h in
theorem formula (i : A) : ∃ r : ℝ, 0 < r ∧ ∀ x y,
    (a i).val x - (a i).val y = i.val (f.val x-f.val y)/r := by
  obtain ⟨r,hr,c,hc⟩ := h.affine i
  refine ⟨r,hr,fun x y => ?_⟩
  rw [hc,hc,← sub_div,sub_sub_sub_cancel_right,map_sub]

include h in
theorem pairing {l k : A} (he : k.val = post l.val) : Pair a l k := by
  obtain ⟨r,hr,hr'⟩ := h.formula l
  obtain ⟨s,hs,hs'⟩ := h.formula k
  have hr0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hs0 := Complex.ofReal_ne_zero.mpr hs.ne'
  refine ⟨s/r,div_ne_zero hs0 hr0,?_⟩
  intro x y
  rw [hr',hs',he,map_div₀,Complex.conj_ofReal]
  change conj (l.val _) / (r:ℂ) = (s:ℂ)/r*(conj (l.val _)/s)
  field_simp

include h in
theorem real_index {l : A} (he : post l.val = l.val) : RealIndex a l := by
  obtain ⟨r,hr,hr'⟩ := h.formula l
  refine ⟨fun x y => ?_,fun g => by rw [h.sim.mul];exact real_multiplier he _⟩
  rw [hr',map_div₀,Complex.conj_ofReal]
  change post l.val _ / _ = _
  rw [he]

include h in
theorem eigen {l k : A} (he : k.val = post l.val) : EigenPair a G l k := by
  intro g _
  rw [h.sim.mul,h.sim.mul,he,post_multiplier]

theorem reciprocal (i : U) : Reciprocal a G (h.one i) (h.three i) := by
  intro g hg
  rw [h.sim.mul,h.sim.mul]
  exact pre_multiplier hK i.val (h.sim.state.family.mid g hg).1

theorem reflects (t : U → ℕ) (m : ℕ) : Reflects a (past t h.indices m) := by
  apply reflects_of_pairs
  intro l hl
  obtain ⟨i,hi,hl⟩ := in_past.mp hl
  have h₁ (l) (hm : l ∈ h.first i) : l ∈ past t h.indices m := by
    apply in_past.mpr
    refine ⟨i,hi,?_⟩
    unfold indices;split
    · exact hm
    exact mem_union_left _ hm
  have hm : l ∈ h.first i ∨ (l ∈ h.second i ∧ j ≠ 1) := by
    unfold indices at hl
    split at hl <;> grind
  rcases hm with hl|⟨hl,hj⟩
  · simp only [first,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact ⟨h.two i,h₁ _ (by simp [first]),h.pairing rfl⟩
    exact ⟨h.one i,h₁ _ (by simp [first]),(h.pairing rfl).symm⟩
  have h₂ (l) (hm : l ∈ h.second i) : l ∈ past t h.indices m :=
    in_past.mpr ⟨i,hi,by rw [indices,if_neg hj];exact mem_union_right _ hm⟩
  simp only [second,mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl
  · exact ⟨h.four i,h₂ _ (by simp [second]),h.pairing rfl⟩
  exact ⟨h.three i,h₂ _ (by simp [second]),(h.pairing rfl).symm⟩

end Chosen
end Places
end Erdos89.Scale

end

/-!
# Four uniform families of bounded layers
-/

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion Layers
namespace Places

variable {P S : Finset ℂ} {K : Subfield ℂ} {q C δ : ℝ} {hK : Stable K}
    {U A : Finset (K →+* ℂ)} {j : Fin 4} {f : Lift P K}
    {a : A → Coordinate P} {G : Motion → Prop} {g : Motion}

variable (h : Chosen P q δ hK U A j f a S G)

namespace Chosen


theorem pair_data (t : U → ℕ) (i : U) (hn : post i.val ≠ i.val) :
    PairData a G (past t h.indices (t i)) (h.one i) (h.two i) ∧
    PairData a G (past t h.indices (t i)) (h.three i) (h.four i) := by
  have hn' : post (pre hK i.val) ≠ pre hK i.val := by
    intro e
    apply hn
    simpa only [pre_post,pre_pre] using congrArg (pre hK) e
  exact ⟨⟨h.outside t i (by simp [first]),h.outside t i (by simp [first]),
      fun e => hn (congrArg Subtype.val e.symm),h.pairing rfl,h.eigen rfl⟩,
    ⟨h.outside t i (by simp [second]),h.outside t i (by simp [second]),
      fun e => hn' (congrArg Subtype.val e.symm),h.pairing rfl,h.eigen rfl⟩⟩

theorem one_slope (i : U) : (a (h.one i)).slope = multiplier i.val := h.sim.mul _

theorem real_ready (hN : Large P.card q C) (t : U → ℕ) (i : U) (hg : G g)
    (hw : Witness a q g) (hj : j = 0) :
    ((∀ g, ((a (h.one i)).slope g).im = 0) ∧
    Ready a S G q 240 (past t h.indices (t i)) (h.indices i)
      (fun g => blocks (line ((a (h.one i)).slope g)) (line ((a (h.three i)).slope g)))) := by
  have he := h.same _ i.property
  simp [Kind,hj] at he
  have hr : RealIndex a (h.one i) := h.real_index he
  have hr' : RealIndex a (h.three i) :=
    h.real_index (show post (pre hK i.val) = pre hK i.val by rw [← pre_post,he])
  have he₁ : h.two i = h.one i := Subtype.ext he
  have he₂ : h.four i = h.three i := Subtype.ext (congrArg (pre hK) he)
  have hi : h.indices i = {h.one i,h.three i} := by
    rw [indices,if_neg (by simp [hj]),first,second,he₁,he₂]
    simp
  rw [hi]
  refine ⟨hr.2,?_⟩
  convert real_orbit hN h.sim.state (h.reflects t (t i))
    (h.outside t i (by simp [first])) (h.outside t i (by simp [second]))
    hr hr' (h.reciprocal i) (fun e => h.free _ (congrArg Subtype.val e.symm)) hg hw using 1
  ext; simp

variable (s : Chosen P q (exp (-level q 1000)) hK U A j f a S G)

theorem compact_ready (hN : Large P.card q C) (t : U → ℕ) (i : U) (hg : G g)
    (hw : Witness a q g) (hj : j = 1) :
    (∀ g, G g → |‖(a (s.one i)).slope g‖-1| ≤ exp (-level q 1000)) ∧
    Ready a S G q 240 (past t s.indices (t i)) (s.indices i)
      (fun g => plane ((a (s.one i)).slope g)) := by
  have he := s.same _ i.property
  simp [Kind,hj] at he
  rw [← s.one_slope] at he
  rw [show s.indices i = s.first i by rw [indices,if_pos hj]]
  refine ⟨he.2,?_⟩
  convert compact_orbit hN s.sim.state (s.reflects t (t i)) (s.pair_data t i he.1).1 hg hw he.2 using 1
  ext; simp [first]

theorem near_ready (hN : Large P.card q C) (t : U → ℕ) (i : U) (hg : G g)
    (hw : Witness a q g) (hj : j = 2) :
    ∃ B, Ready a S G q 240 (past t s.indices (t i)) (s.indices i) B ∧
      ∀ g, G g → |((a (s.one i)).slope g).im| ≤ exp (-level q 1000) ∧
        AlmostReal q ((a (s.one i)).slope g) ((a (s.three i)).slope g) (B g) := by
  have he := s.same _ i.property
  simp [Kind,hj] at he
  rw [← s.one_slope] at he
  obtain ⟨hl,hk⟩ := s.pair_data t i he.1
  obtain ⟨B,hb,hb'⟩ := near_orbit hN s.sim.state (s.reflects t (t i)) hl hk
    (s.reciprocal i) hg hw he.2.2
  have hi : s.indices i = s.first i ∪ s.second i := by rw [indices,if_neg (by simp [hj])]
  rw [hi,first,second]
  refine ⟨B,?_,fun g hg => ⟨he.2.2 _ hg,hb' _ hg⟩⟩
  convert hb using 1
  ext; simp

theorem separated_ready (hN : Large P.card q C) (t : U → ℕ) (i : U)
    (hj : j = 3) :
    Ready a S G q 2090 (past t s.indices (t i)) (s.indices i)
      (fun g => blocks (plane ((a (s.one i)).slope g)) (plane ((a (s.three i)).slope g))) := by
  have he := s.same _ i.property
  simp [Kind,hj] at he
  rw [← s.one_slope] at he
  obtain ⟨hl,hk⟩ := s.pair_data t i he.1
  obtain ⟨g,hg,hg'⟩ := he.2.1
  obtain ⟨w,hw,hw'⟩ := he.2.2
  have hi : s.indices i = s.first i ∪ s.second i := by rw [indices,if_neg (by simp [hj])]
  rw [hi]
  convert separated_orbit hN s.sim.state (s.reflects t (t i)) hl hk (s.reciprocal i)
    hg hw hg'.le hw'.le using 1
  ext; simp [first,second]

end Chosen
end Places
end Erdos89.Scale

end

/-!
# Assembly of the four chart types

The shape records the actual matrices, including the order of the two
axes of the nearly real planes. It also records the spectral constraints
for every retained motion.
-/

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion Layers
namespace Places

variable {P S : Finset ℂ} {K : Subfield ℂ} {q C δ : ℝ} {hK : Stable K}
    {U A : Finset (K →+* ℂ)} {j : Fin 4} {f : Lift P K}
    {a : A → Coordinate P} {G : Motion → Prop} {g : Motion}


variable {γ β : Type} {t : γ → ℕ} {p : ℝ}
    {c d : γ → Motion → ℂ} {B : γ → Motion → β → β → ℂ}


inductive Shape (q : ℝ) (G : Motion → Prop) (c d : γ → Motion → ℂ) :
    {β : Type} → ℝ → (γ → Motion → β → β → ℂ) → Prop where
  | real (hr : ∀ i g, (c i g).im = 0) :
      Shape q G c d 250 (fun i g => blocks (line (c i g)) (line (d i g)))
  | compact (hc : ∀ i g, G g → |‖c i g‖-1| ≤ exp (-level q 1000)) :
      Shape q G c d 250 (fun i g => plane (c i g))
  | near {B : γ → Motion → Bool ⊕ Bool → Bool ⊕ Bool → ℂ}
      (hn : ∀ i g, G g → |(c i g).im| ≤ exp (-level q 1000) ∧
        AlmostReal q (c i g) (d i g) (B i g)) :
      Shape q G c d 250 B
  | separated : Shape q G c d 2100 (fun i g => blocks (plane (c i g)) (plane (d i g)))

theorem Shape.bounds (h : Shape q G c d p B) : 250 ≤ p ∧ p ≤ 2100 := by
  cases h <;> norm_num

theorem Shape.dim [ft : Fintype β] (h : Shape q G c d p B) :
    Fintype.card β = 2 ∨ Fintype.card β = 4 := by
  rw [← Nat.card_eq_fintype_card]
  clear ft
  cases h <;> simp [Nat.card_eq_fintype_card,Fintype.card_sum]

theorem Shape.axes (h : Shape q G c d p B) : Nonempty β := by
  cases h <;> infer_instance

namespace Chosen

variable (h : Chosen P q (exp (-level q 1000)) hK U A j f a S G)

def slope (i : U) := (a (h.one i)).slope
def other (i : U) := (a (h.three i)).slope

theorem witness (hr : Regime P q C) (hs : Simultaneous P q A a S G) :
    ∃ g, G g ∧ Witness a q g := by
  obtain ⟨R,hR,hg,hb⟩ := hs.rich hr
  exact hs.state.family.gaps hr.toLarge hs.size
    (hr.level_range (by norm_num) (by norm_num)) hR hg hb

theorem ready (hr : Regime P q C) (t : U → ℕ) :
    ∃ (β : Type) (_ : Fintype β) (p : ℝ) (B : U → Motion → β → β → ℂ),
      Shape q G h.slope h.other p B ∧
      ∀ i, Ready a S G q (p-10) (past t h.indices (t i)) (h.indices i) (B i) := by
  obtain ⟨g,hg,hw⟩ := witness hr h.sim
  rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega with hj|hj|hj|hj
  · have hv (i) := h.real_ready hr.toLarge t i hg hw hj
    refine ⟨Unit ⊕ Unit,inferInstance,250,_,Shape.real (fun i => (hv i).1),?_⟩
    rw [show (250:ℝ)-10 = 240 by norm_num]
    exact fun i => (hv i).2
  · have hv (i) := h.compact_ready hr.toLarge t i hg hw hj
    refine ⟨Bool,inferInstance,250,_,Shape.compact (fun i => (hv i).1),?_⟩
    rw [show (250:ℝ)-10 = 240 by norm_num]
    exact fun i => (hv i).2
  · choose B hm hd using fun i => h.near_ready hr.toLarge t i hg hw hj
    refine ⟨Bool ⊕ Bool,inferInstance,250,B,Shape.near hd,?_⟩
    rw [show (250:ℝ)-10 = 240 by norm_num]
    exact hm
  refine ⟨Bool ⊕ Bool,inferInstance,2100,_,Shape.separated,?_⟩
  rw [show (2100:ℝ)-10 = 2090 by norm_num]
  exact fun i => h.separated_ready hr.toLarge t i hj

end Chosen
end Places
end Erdos89.Scale

end

/-!
# The real grid obtained from excessive field degree

All auxiliary choices used for conditioning the embeddings have now
disappeared. We retain the exact affine action on matches, the ordered
motion matrices, and the bound on the population of every terminal cell.
-/

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion Layers
namespace Places

variable {P S : Finset ℂ} {K : Subfield ℂ} {q C δ : ℝ} {hK : Stable K}
    {U A : Finset (K →+* ℂ)} {j : Fin 4} {f : Lift P K}
    {a : A → Coordinate P} {G : Motion → Prop} {g : Motion}


variable {γ β : Type} {t : γ → ℕ} {p : ℝ}
    {c d : γ → Motion → ℂ} {B : γ → Motion → β → β → ℂ}


theorem Shape.mono (h : Shape q G c d p B) {H : Motion → Prop}
    (hs : ∀ g, H g → G g) : Shape q H c d p B := by
  cases h with
  | real hr => exact .real hr
  | compact hc => exact .compact fun i g hg => hc i g (hs _ hg)
  | near hn => exact .near fun i g hg => hn i g (hs _ hg)
  | separated => exact .separated

end Places

open Places

structure RealGrid (P : Finset ℂ) (q : ℝ) where
  γ : Type
  β : Type
  [finγ : Fintype γ]
  [finβ : Fintype β]
  number : Fintype.card γ = Places.count P.card
  size : Size q (γ × β)
  order : γ → ℕ
  inj : Function.Injective order
  lt : ∀ i, order i < Fintype.card γ
  p : ℝ
  T : ℝ
  resolution : T = level q (p+200)
  E : Finset ℂ
  sub : E ⊆ P
  many : 3*P.card ≤ 4*E.card
  loss : ((P \ E).card:ℝ) ≤ 2 * exp (-q) * P.card
  A : Finset Motion
  mid : ∀ g ∈ A, Middle P (middle q) g
  supply : ∃ v, Supply E (fun g => g ∈ A) (expense q P) v ∧ Limit P q v
  z : ℂ → γ × β → ℝ
  M : Motion → Module.End ℝ (γ × β → ℝ)
  acts : ∀ g ∈ A, Axes.Acts E z z g (M g).toAddMonoidHom (distortion q)
  diameter : ∀ x ∈ E, ∀ y ∈ E, ‖z x-z y‖ ≤ exp (T / level q 100)
  population : ∀ t : γ × β → ℤ, ((E.filter fun x => stamps z T x = t).card:ℝ) ≤
    exp (2*(T/level q 60) - Fintype.card (γ × β) * T) * P.card
  c : γ → Motion → ℂ
  d : γ → Motion → ℂ
  B : γ → Motion → β → β → ℂ
  band : ∀ i g, g ∈ A → Band q (c i g) ∧ Band q (d i g)
  inv : ∀ i g, g ∈ A → d i g = (c i g)⁻¹
  shape : Shape q (fun g => g ∈ A) c d p B
  stair : Stair order (fun g => g ∈ A) B M (exp (-level q 140))

attribute [instance] RealGrid.finγ RealGrid.finβ

theorem Chart.acts_sub {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {T : ℝ} {E : Finset ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ} (h : Chart a I z M e G q T S)
    (hs : E ⊆ P) (hg : G g) :
    Axes.Acts E z z g (M g).toAddMonoidHom (distortion q) := by
  refine ⟨(distortion_pos _).le,h.upper _ hg,h.lower _ hg,?_⟩
  intro x hx y hy
  change z x.2-z y.2 = M g (z x.1-z y.1)
  apply h.injective
  intro i hi
  have hu : matchesOf (E ×ˢ E) g ⊆ matchesOf (P ×ˢ P) g :=
    filter_subset_filter _ (product_subset_product hs hs)
  rw [h.lifts _ hi,h.linear _ hg _ hi,h.lifts _ hi,(a i).rel g _ (hu hx) _ (hu hy)]

theorem real_grid_loss {E : Finset ℂ} (h : Large P.card q C) (he : E ⊆ S) (hs : S ⊆ P)
    (h₁ : ((P \ S).card:ℝ) ≤ exp (-q) * P.card)
    (h₂ : ((S \ E).card:ℝ) ≤ exp (-10*q) * P.card) :
    ((P \ E).card:ℝ) ≤ 2 * exp (-q) * P.card := by
  have hn : (P \ E).card = (P \ S).card + (S \ E).card := by
    have := card_sdiff_add_card_eq_card he
    have := card_sdiff_add_card_eq_card hs
    have := card_sdiff_add_card_eq_card (he.trans hs)
    omega
  rw [hn,Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_right (exp_le_exp.mpr (show -10*q ≤ -q by linarith [h.size]))
    (Nat.cast_nonneg (α:=ℝ) P.card)]

theorem Regime.real_grid (hr : Regime P q C) (hd : ¬FieldModel P (100 * W P.card ^ 2)) :
    Nonempty (RealGrid P q) := by
  obtain ⟨U,A,j,f,a,S,G,h⟩ := Places.choose hr hd (exp (-level q 1000))
  let t (i : U) := (Fintype.equivFin U i).val
  have ht : Function.Injective t := Fin.val_injective.comp (Fintype.equivFin U).injective
  have ht' (i) : t i < Fintype.card U := (Fintype.equivFin U i).isLt
  have hc : Fintype.card U = Places.count P.card := (Fintype.card_coe U).trans h.number
  have : Nonempty U := Fintype.card_pos_iff.mp (by rw [hc];exact (count_bounds hr.toLarge).1)
  obtain ⟨β,ft,p,B,hb,hw⟩ := h.ready hr t
  have : Nonempty β := hb.axes
  choose w hw' using fun i => (hw i).1
  obtain ⟨z,M,e,hc',hm⟩ := make_chart hr.toLarge h.sim.size h.sim.state
    hb.bounds.1 hb.bounds.2 ht ht' h.disjoint hw' (fun i => (hw i).2)
  obtain ⟨E,F,hh,_,he⟩ := h.sim.terminal hr hc'
  have hs := h.sim.state.family.sub
  have hp := hh.sub.trans hs
  exact ⟨⟨U,β,hc,hc'.size,t,ht,ht',p,_,rfl,E,hp,hh.many,
    real_grid_loss hr.toLarge hh.sub hs h.sim.loss hh.loss,F,
    fun g hg => h.sim.state.family.mid _ (hh.good _ hg),⟨_,hh.supply,hh.limit⟩,
    z,M,fun g hg => hc'.acts_sub hp (hh.good _ hg),
    fun x hx y hy => hc'.bound x (hh.sub hx) y (hh.sub hy),he,
    h.slope,h.other,B,fun i g hg => ⟨h.sim.state.family.band _ (hh.good _ hg) _,
      h.sim.state.family.band _ (hh.good _ hg) _⟩,fun i g hg => h.reciprocal i g (hh.good _ hg),
    hb.mono hh.good,⟨fun g hg => hm.close _ (hh.good _ hg),
      fun g hg => hm.lower _ (hh.good _ hg)⟩⟩⟩

end Erdos89.Scale

end
