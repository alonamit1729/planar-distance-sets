module

public import Erdos89.PairLists

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

def hit (o : Bool) (A B : Finset ℂ) (g : Motion) :=
  A.filter fun x => send o g x ∈ B

def num (o : Bool) (A B : Finset ℂ) (g : Motion) : ℝ := (hit o A B g).card

lemma num_self (o : Bool) (A : Finset ℂ) (g : Motion) :
    num o A A g = Spatial.mass o A g := rfl
lemma num_nn (o : Bool) (A B : Finset ℂ) (g : Motion) : 0 ≤ num o A B g := Nat.cast_nonneg _
lemma num_mono (ha : A ⊆ D) (hb : B ⊆ E) (o : Bool) (g : Motion) :
    num o A B g ≤ num o D E g :=
  Nat.cast_le.mpr (card_le_card fun _ h => mem_filter.mpr
    ⟨ha (mem_filter.mp h).1,hb (mem_filter.mp h).2⟩)

lemma num_pop (o : Bool) (A B : Finset ℂ) (g : Motion) :
    num o A B g = pop (A.image (twist o) ×ˢ B) g := by
  apply congrArg Nat.cast
  refine card_bij (fun x _ => (twist o x,send o g x)) ?_ ?_ ?_
  · intro x hx
    exact mem_matchesOf.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩,rfl⟩
  · exact fun _ _ _ _ he => (twist_iso o).injective (Prod.mk.inj he).1
  · rintro ⟨a,b⟩ hab
    obtain ⟨h,h'⟩ := mem_matchesOf.mp hab
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨x,hx,ha⟩ := mem_image.mp ha
    change twist o x = a at ha
    change g.act a = b at h'
    subst a b
    exact ⟨x,mem_filter.mpr ⟨hx,hb⟩,rfl⟩

def back (o : Bool) (g : Motion) : Motion :=
  ⟨twist o g.u⁻¹,twist o (-g.u⁻¹*g.v)⟩

lemma back_unit (o : Bool) (hg : ‖g.u‖ = 1) : ‖(back o g).u‖ = 1 := by
  simp [back,hg]
lemma back_send (o : Bool) (g : Motion) (x : ℂ) :
    send o (back o g) x = Spatial.inverse o g x := by
  cases o <;> simp [back,Spatial.inverse,send,twist,act] <;> ring
lemma back_left (o : Bool) (hg : ‖g.u‖ = 1) (x : ℂ) : send o (back o g) (send o g x) = x := by
  rw [back_send,Spatial.undo o hg]
lemma back_right (o : Bool) (hg : ‖g.u‖ = 1) (x : ℂ) : send o g (send o (back o g) x) = x := by
  have he : g.u ≠ 0 := norm_ne_zero_iff.mp (by rw [hg]; norm_num)
  rw [back_send]
  simp [Spatial.inverse,send,act,he]
lemma back_inj (o : Bool) (hu : ∀ g ∈ G, ‖g.u‖ = 1) : Set.InjOn (back o) ↑G := by
  intro g hg h hh he
  have he' (x) : send o h x = send o g x := by
    have h₁ := back_left o (hu g hg) x
    rw [he] at h₁
    exact (congrArg (send o h) h₁.symm).trans (back_right _ (hu h hh) _)
  have hv := he' 0
  have hw := he' 1
  have hs : twist o 0 = 0 ∧ twist o 1 = 1 := by cases o <;> simp [twist]
  simp [send,act,hs] at hv hw
  have he₁ : g.u = h.u := by linear_combination hv - hw
  cases g; cases h; congr; exact hv.symm

lemma back_num (o : Bool) (A B : Finset ℂ) (hg : ‖g.u‖ = 1) :
    num o A B (back o g) = num o B A g := by
  apply congrArg Nat.cast
  apply card_bij' (fun x _ => send o (back o g) x) (fun x _ => send o g x)
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,by rw [back_right _ hg]; exact (mem_filter.mp hx).1⟩
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,by rw [back_left _ hg]; exact (mem_filter.mp hx).1⟩
  · exact fun _ _ => back_right _ hg _
  · exact fun _ _ => back_left _ hg _
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

/-- The same intermediate range of motions is used throughout a run of tests. -/
structure Board (P U : Finset ℂ) (C Z w H : ℝ) (o : Bool) (G : Finset Motion) : Prop where
  sparse : SparseCount C
  one : 1 ≤ C
  base : 1024 ≤ Z
  far : Z^1024 ≤ w
  room : w^80 ≤ (P.card:ℝ)
  start : w^40 ≤ H
  sub : U ⊆ P
  unit : ∀ g ∈ G, ‖g.u‖ = 1
  lo : ∀ g ∈ G, H ≤ num o U U g
  hi : ∀ g ∈ G, num o U U g ≤ P.card / w^40

namespace Board
variable (v : Board P U C Z w H o G)
include v

lemma cp : 0 < C := zero_lt_one.trans_le v.one
lemma zp : 0 < Z := by linarith [v.base]
lemma z1 : 1 ≤ Z := by linarith [v.base]
lemma zw : Z ≤ w := (le_self_pow₀ v.z1 (by decide)).trans v.far
lemma wp : 0 < w := v.zp.trans_le v.zw
lemma w1 : 1 ≤ w := v.z1.trans v.zw
lemma n1 : 1 ≤ (P.card:ℝ) := (one_le_pow₀ v.w1).trans v.room
lemma np : 0 < (P.card:ℝ) := zero_lt_one.trans_le v.n1
lemma lpos : 0 < L P.card := lt_of_lt_of_le (by norm_num) (log_scale v.n1)
lemma hp : 0 < H := (pow_pos v.wp _).trans_le v.start
lemma scale_pos : 0 < Local.scale P C := by
  have := v.cp; have := v.lpos; have := v.np
  unfold Local.scale; positivity

lemma zpow {k : ℕ} (h : k ≤ 1024) : Z^k ≤ w := (pow_le_pow_right₀ v.z1 h).trans v.far

lemma reverse : Board P U C Z w H o (G.image (back o)) := by
  refine ⟨v.sparse,v.one,v.base,v.far,v.room,v.start,v.sub,?_,?_,?_⟩
  · intro g hg
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
    exact back_unit _ (v.unit _ hu)
  · intro g hg
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
    rw [back_num _ _ _ (v.unit _ hu)]
    exact v.lo _ hu
  · intro g hg
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
    rw [back_num _ _ _ (v.unit _ hu)]
    exact v.hi _ hu

lemma subset {F : Finset Motion} (h : F ⊆ G) : Board P U C Z w H o F :=
  ⟨v.sparse,v.one,v.base,v.far,v.room,v.start,v.sub,fun _ hg => v.unit _ (h hg),
    fun _ hg => v.lo _ (h hg),fun _ hg => v.hi _ (h hg)⟩

lemma pool_log : L (pool o P).card ≤ 2*L P.card := by
  have hh : (P.card:ℝ) ≤ (pool o P).card := Nat.cast_le.mpr (card_le_card subset_union_left)
  have hl := v.n1
  have he : ((pool o P).card:ℝ) ≤ 2*P.card := by exact_mod_cast pool_size o P
  unfold L
  rw [two_mul (log _),← log_mul (by positivity) (by positivity)]
  exact log_le_log (by linarith) (by nlinarith)

lemma band_log : 1 + log (P.card/w^40) - log (w^40) ≤ 4*L P.card := by
  have hn := v.np
  have hw := v.wp
  have hw' := one_le_pow₀ v.w1 (n:=40)
  have hh : P.card/w^40 ≤ 2*(P.card:ℝ) :=
    (div_le_self hn.le hw').trans (by linarith)
  have ht := log_le_log (by positivity) hh
  change log _ ≤ L P.card at ht
  linarith [log_nonneg hw',log_scale v.n1]

lemma band_ok : 2 ≤ w^40 ∧ w^40 ≤ P.card / w^40 := by
  have hw := v.wp
  exact ⟨(show 2 ≤ w by linarith [v.base,v.zw]).trans (le_self_pow₀ v.w1 (by decide)),
    (le_div_iff₀ (by positivity)).mpr (by rw [← pow_add]; exact v.room)⟩

end Board
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

namespace Board
variable (v : Board P U C Z w H o G)
include v

lemma incidence {J : Finset Segment} (hJ : J ⊆ pool o P ×ˢ pool o P)
    (hm : 0 < M) (hm' : M ≤ w^40) (hj : (J.card:ℝ) ≤ (P.card/M)^2)
    (hg : ∀ g ∈ G, w^40 ≤ pop J g ∧ pop J g ≤ P.card/w^40) :
    ∑ g ∈ G, pop J g ^ 2 ≤ (128 * C * L P.card * (P.card/M)) * J.card := by
  obtain ⟨hw,hk⟩ := v.band_ok
  have hb := (v.sparse.band v.cp.le hJ v.unit hw hk hg).1
  have hc := v.cp
  have hn := v.np
  have hp := v.wp
  have hl := v.lpos
  have h₁ : P.card/w^40 ≤ P.card/M := div_le_div_of_nonneg_left hn.le hm hm'
  have h₂ : (pool o P).card/w^40 ≤ 2*(P.card/M) := by
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) (by exact_mod_cast pool_size o P) hm hm'
  have h₃ : √(J.card:ℝ) ≤ P.card/M := sqrt_le_iff.mpr ⟨by positivity,hj⟩
  have h₄ : P.card/w^40 + (pool o P).card/w^40 + √(J.card:ℝ) ≤ 4*(P.card/M) := by
    linarith
  apply hb.trans
  calc
    _ ≤ 8*(C*(P.card/w^40 + (pool o P).card/w^40 + √(J.card:ℝ))*J.card) *
        (4*L P.card) := mul_le_mul_of_nonneg_left v.band_log (by positivity)
    _ ≤ 8*(C*(4*(P.card/M))*J.card)*(4*L P.card) := by gcongr
    _ = _ := by ring

lemma energy : ∑ g ∈ G, num o U U g ^ 2 ≤ 128*Local.scale P C := by
  let J := U.image (twist o) ×ˢ U
  have hJ : J ⊆ pool o P ×ˢ pool o P :=
    product_subset_product (Spatial.pool_sub _ v.sub) (v.sub.trans subset_union_left)
  have hh : (J.card:ℝ) ≤ (P.card:ℝ)^2 := by
    unfold J
    rw [card_product,card_image_of_injective _ (twist_iso o).injective,Nat.cast_mul,sq]
    have he : (U.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card v.sub)
    gcongr
  have hb := v.incidence hJ (by norm_num : (0:ℝ) < 1) (one_le_pow₀ v.w1)
    (by rwa [div_one]) (fun g hg => by
      unfold J
      rw [← num_pop]
      exact ⟨v.start.trans (v.lo _ hg),v.hi _ hg⟩)
  simp_rw [num_pop]
  apply hb.trans
  have hc := v.cp; have hl := v.lpos
  rw [div_one]
  exact le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
    (le_of_eq (by unfold Local.scale; ring))

lemma local_energy (hE : E ⊆ U) :
    ∑ g ∈ G, num o E E g ^ 2 ≤ 128*Local.scale P C :=
  le_trans (sum_le_sum (fun g _ => pow_le_pow_left₀ (num_nn ..) (num_mono hE hE o g) _)) v.energy

lemma singletons : (∑ g ∈ G, num o U U g) * H ≤ 128*Local.scale P C := by
  rw [sum_mul]
  refine le_trans (sum_le_sum ?_) v.energy
  exact fun g hg => by rw [sq]; exact mul_le_mul_of_nonneg_left (v.lo g hg) (num_nn ..)

end Board
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

def Captures (o : Bool) (E : Finset ℂ) (J : Finset Segment) (g : Motion) :=
  ∀ x ∈ hit o E E g, (x,send o g x) ∈ J

lemma num_eq_lines {J : Finset Segment} (hJ : J ⊆ E ×ˢ E)
    (hg : Captures o E J g) :
    pop (J.image (Spatial.flipX o)) g = num o E E g :=
  Spatial.cluster_pop hJ hg

theorem Board.one_list (v : Board P U C Z w H o G) (he : E ⊆ U)
    {J : Finset Segment} (hJ : J ⊆ E ×ˢ E) (hj : (J.card:ℝ) ≤ (P.card:ℝ)^2/w^80)
    (hg : ∀ g ∈ G, Captures o E J g ∧ w^40 ≤ num o E E g) :
    ∑ g ∈ G, num o E E g ^ 2 ≤ (128*C*L P.card*(P.card/w^40))*J.card := by
  let D := J.image (Spatial.flipX o)
  have hd : D ⊆ pool o P ×ˢ pool o P := Spatial.cluster_sub o
    (hJ.trans (product_subset_product (he.trans v.sub) (he.trans v.sub)))
  have hc : D.card = J.card := card_image_of_injective _ (Spatial.flip_inj _)
  have hh (g) (h : g ∈ G) : pop D g = num o E E g := num_eq_lines hJ (hg g h).1
  rw [← hc,← sum_congr rfl (f:=fun g => pop D g ^ 2) (fun g h => congrArg (· ^ 2) (hh g h))]
  refine v.incidence hd (pow_pos v.wp _) le_rfl ?_ ?_
  · rw [hc,div_pow,← pow_mul]
    exact hj
  · intro g h
    rw [hh _ h]
    exact ⟨(hg _ h).2,(num_mono he he _ _).trans (v.hi _ h)⟩

lemma sum_cover {α β : Type*} {A : Finset α} {I : Finset β} (q : α → β → Prop)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (h : ∀ a ∈ A, ∃ i ∈ I, q a i) :
    ∑ a ∈ A, p a ≤ ∑ i ∈ I, ∑ a ∈ A.filter (fun a => q a i), p a := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨i,hi,he⟩ := h _ ha
  refine le_trans (le_of_eq (if_pos he).symm) (single_le_sum (f:=fun x => if q a x then p a else 0) ?_ hi)
  exact fun _ _ => by split <;> simp [hp]

theorem Board.lists (v : Board P U C Z w H o G) (he : E ⊆ U)
    (hL : Lists E P.card w L₀) (hg : ∀ g ∈ G, ∃ J ∈ L₀, Captures o E J g)
    (hm : ∀ g ∈ G, w^40 ≤ num o E E g) :
    ∑ g ∈ G, num o E E g ^ 2 ≤ 128*Local.scale P C/w^38 := by
  refine le_trans (sum_cover (fun g J => Captures o E J g) (fun _ => sq_nonneg _) hg) ?_
  have hh (J) (hj : J ∈ L₀) := (v.subset (filter_subset (Captures o E J) _)).one_list he
    (hL.sub _ hj) (hL.small _ hj) (fun g h => ⟨(mem_filter.mp h).2,hm _ (mem_filter.mp h).1⟩)
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum]
  have hl := v.lpos; have hc := v.cp; have hw := v.wp
  refine (mul_le_mul_of_nonneg_left hL.total (by positivity)).trans ?_
  unfold Local.scale
  exact le_of_eq (by field_simp)
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

namespace Board
variable (v : Board P U C Z w H o G)
include v

lemma light {p : Motion → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ g ∈ G, p g ≤ b * num o U U g) :
    ∑ g ∈ G, p g ≤ b * (128*Local.scale P C/H) := by
  refine (sum_le_sum hp).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ v.hp).mpr v.singletons) hb

lemma all_lists (he : E ⊆ U) (hH : w^50 ≤ H)
    (hL : Lists E P.card w L₀) (hg : ∀ g ∈ G, ∃ J ∈ L₀, Captures o E J g) :
    ∑ g ∈ G, num o E E g ^ 2 ≤ 256*Local.scale P C/w^10 := by
  let q := fun g => w^40 ≤ num o E E g
  have hh := (v.subset (filter_subset q G)).lists he hL
    (fun _ h => hg _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have hw := v.wp
  have hb : ∑ g ∈ G.filter (fun g => ¬q g), num o E E g ^ 2 ≤
      w^40 * (128*Local.scale P C/H) := by
    apply (v.subset (filter_subset _ _)).light (by positivity)
    intro g h
    rw [sq]
    exact mul_le_mul (le_of_not_ge (mem_filter.mp h).2) (num_mono he he o g)
      (num_nn ..) (by positivity)
  rw [← sum_filter_add_sum_filter_not G q]
  refine (add_le_add hh hb).trans ?_
  have hs := v.scale_pos
  calc
    _ ≤ 128*Local.scale P C/w^10 + w^40*(128*Local.scale P C/w^50) := by
      gcongr
      · exact v.w1
      · decide
    _ = _ := by field_simp; ring

omit v in
lemma weight_cs {a b : Motion → ℝ} {u t : ℝ} (ha : ∑ g ∈ G, a g^2 ≤ u)
    (hb : ∑ g ∈ G, b g^2 ≤ t)  :
    (∑ g ∈ G, a g*b g)^2 ≤ u*t :=
  (sum_mul_sq_le_sq_mul_sq G a b).trans (mul_le_mul ha hb (sum_nonneg fun _ _ => sq_nonneg _)
    ((sum_nonneg fun _ _ => sq_nonneg _).trans ha))

lemma relative_cs {a b : Motion → ℝ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : ∑ g ∈ G, a g^2 ≤ 256*Local.scale P C*x^2)
    (hb : ∑ g ∈ G, b g^2 ≤ 256*Local.scale P C*y^2) :
    ∑ g ∈ G, a g*b g ≤ 256*Local.scale P C*x*y := by
  have hs := v.scale_pos
  have hh := weight_cs ha hb
  apply le_of_sq_le_sq _ (by positivity)
  exact hh.trans (le_of_eq (by ring))

end Board
end Erdos89.Classes

end
