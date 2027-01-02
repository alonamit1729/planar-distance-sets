module

public import Erdos89.Crowded

@[expose] public section

noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

open Finset Spin

variable {S : Finset Segment} {d : ℕ}

def wedge (v w : ℂ) : ℝ := v.im*w.re - v.re*w.im
def Tube (p : Segment) (x : ℂ) (b : ℝ) : Prop :=
  |wedge (vec p) (x - p.1)| ≤ b * ‖vec p‖

def massStrip (E : Finset ℂ) (p : Segment) (b : ℝ) :=
  (E.filter fun x => Tube p x b).card

def Thick (E : Finset ℂ) (r a : ℝ) (p : Segment) : Prop :=
  p ∈ E.offDiag ∧ (E.card:ℝ) * (4*r) ≤ a * massStrip E p (r/8)

theorem tube_mark {p : Segment} (hr : 0 < r) (ha : r ≤ a)
    (ht : Thick E r a p) (h : |(vec p).re| ≤ |(vec p).im|) :
    ∃ w, Mark E r a p.1 p.2 w := by
  have hm := (Complex.norm_le_abs_re_add_abs_im (vec p)).trans
    (show _ ≤ 2*|(vec p).im| by linarith only [h])
  have hp : 0 < |(vec p).im| := by linarith [norm_pos_iff.mpr (vec_ne_zero ht.1)]
  let t := -(vec p).re/(vec p).im
  let w : Param := (t,-(p.1.re+t*p.1.im))
  have he (x : ℂ) : proj x w * (vec p).im = wedge (vec p) (x - p.1) := by
    simp only [proj,w,t,wedge,Complex.sub_re,Complex.sub_im]
    field_simp [abs_pos.mp hp]
    ring
  have hx : proj p.1 w = 0 := by simp [proj,w]
  have hy : proj p.2 w = 0 := (mul_eq_zero.mp (show proj p.2 w * (vec p).im = 0 by
    rw [he]; unfold wedge vec; ring)).resolve_right (abs_pos.mp hp)
  have hu := mem_offDiag.mp ht.1
  refine ⟨w,?_,mem_filter.mpr ⟨hu.1,by rw [hx,abs_zero]; positivity⟩,
    mem_filter.mpr ⟨hu.2.1,by rw [hy,abs_zero]; positivity⟩,ht.2.trans ?_⟩
  · change |t| ≤ 1
    unfold t
    rw [abs_div,abs_neg,div_le_iff₀ hp,one_mul]
    exact h
  · apply mul_le_mul_of_nonneg_left _ (hr.trans_le ha).le
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,?_⟩
    apply le_of_mul_le_mul_right _ hp
    rw [← abs_mul, he]
    exact hx'.trans (by nlinarith only [mul_le_mul_of_nonneg_left hm hr.le])

def turn (p : Segment) : Segment := (p.1 * Complex.I,p.2 * Complex.I)

theorem turn_inj : Function.Injective turn := fun _ _ h => Prod.ext
  (mul_right_cancel₀ Complex.I_ne_zero (Prod.mk.inj h).1)
  (mul_right_cancel₀ Complex.I_ne_zero (Prod.mk.inj h).2)

theorem turn_thick {p : Segment} (hr : 0 < r) (ha : r ≤ a) (ht : Thick E r a p) :
    Thick (E.image (· * Complex.I)) r a (turn p) := by
  have hi : Function.Injective (fun x : ℂ => x*Complex.I) :=
    fun _ _ => mul_right_cancel₀ Complex.I_ne_zero
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp ht.1
  refine ⟨mem_offDiag.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy,hi.ne hn⟩,?_⟩
  rw [card_image_of_injective _ hi]
  apply ht.2.trans
  apply mul_le_mul_of_nonneg_left _ (hr.trans_le ha).le
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn _ _ hi.injOn
  intro x h
  obtain ⟨hx,he⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem_image_of_mem _ hx,?_⟩
  change Tube (turn p) (x*Complex.I) _
  have ev : vec (turn p) = vec p * Complex.I := (sub_mul ..).symm
  unfold Tube
  rw [ev,norm_mul,Complex.norm_I,mul_one,
    show x*Complex.I - (turn p).1 = (x-p.1)*Complex.I by rw [sub_mul]; rfl,
    show wedge (vec p * Complex.I) ((x-p.1)*Complex.I) = wedge (vec p) (x-p.1) by
      simp only [wedge,Complex.mul_I_re,Complex.mul_I_im]; ring]
  exact he

end Erdos89.Shade

end

noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

open Finset Spin

variable {S : Finset Segment} {d : ℕ}

def energy (E : Finset ℂ) (r a : ℝ) :=
  ∑ x ∈ E, ∑ y ∈ E, toll a (max r ‖y-x‖)

theorem turn_energy (E : Finset ℂ) (r a : ℝ) :
    energy (E.image (· * Complex.I)) r a = energy E r a := by
  have hi : Function.Injective (fun x : ℂ => x*Complex.I) :=
    fun _ _ => mul_right_cancel₀ Complex.I_ne_zero
  rw [energy,energy,sum_image hi.injOn]
  apply sum_congr rfl
  intro x _
  rw [sum_image hi.injOn]
  simp only [← sub_mul,norm_mul,Complex.norm_I,mul_one]

theorem thick_cost (hr : 0 < r) (hr' : r ≤ 1) (ha : r ≤ a) (he : ∀ x ∈ E, ‖x‖ ≤ 2)
    (ht : ∀ p ∈ S, Thick E r a p) : (S.card:ℝ) ≤ 60000000*energy E r a := by
  let P (p : Segment) := |(vec p).re| ≤ |(vec p).im|
  let A := S.filter P
  let T := S.filter fun p => ¬P p
  have h₁ : (A.card:ℝ) ≤ 30000000*energy E r a := crowded hr hr' ha he
    (fun p hp => tube_mark hr ha (ht p (mem_filter.mp hp).1) (mem_filter.mp hp).2)
  have h₂ : (T.card:ℝ) ≤ 30000000*energy E r a := by
    rw [← turn_energy,← card_image_of_injective _ turn_inj]
    apply crowded hr hr' ha
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      simpa using he x hx
    intro p hp
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp'
    apply tube_mark hr ha (turn_thick hr ha (ht _ hp))
    rw [show vec (turn p) = vec p * Complex.I from (sub_mul ..).symm,
      Complex.mul_I_re,Complex.mul_I_im,abs_neg]
    exact le_of_not_ge h
  have eq : A.card + T.card = S.card := card_filter_add_card_filter_not ..
  rw [← eq,Nat.cast_add]
  linarith

theorem toll_nonneg (ha : 0 ≤ a) (hr : 0 < r) : 0 ≤ toll a r := by
  unfold toll; positivity

theorem toll_anti (ha : 0 ≤ a) (hr : 0 < r) (h : r ≤ u) : toll a u ≤ toll a r := by
  unfold toll; gcongr

theorem energy_le (E : Finset ℂ) (hr : 0 < r) (ha : 0 ≤ a) (hv : 0 < v) (h : v ≤ r) :
    energy E r a ≤ (E.card:ℝ) / r + ∑ p ∈ E.offDiag, toll a (max v (lengthOf p)) := by
  let f (p : Segment) := toll a (max r (lengthOf p))
  have e : energy E r a = ∑ p ∈ E ×ˢ E, f p := by
    rw [sum_product,energy]; simp only [f,lengthOf,dist_eq_norm,norm_sub_rev]
  rw [e,← diag_union_offDiag, sum_union (disjoint_diag_offDiag _)]
  apply add_le_add
  · apply le_trans (b := ∑ _ ∈ E.diag, (1:ℝ)/r)
    · apply sum_le_sum
      intro p _
      exact (min_le_left ..).trans (one_div_le_one_div_of_le hr (le_max_left ..))
    rw [sum_const,nsmul_eq_mul,diag_card,mul_one_div]
  · apply sum_le_sum
    intro p _
    exact toll_anti ha (hv.trans_le (le_max_left _ _)) (max_le_max h le_rfl)

end Erdos89.Shade

end

noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

open Finset Spin

variable {S : Finset Segment} {d : ℕ}

theorem wedge_norm (x y : ℂ) : ‖y*conj x - conj y*x‖ = 2*|wedge x y| := by
  have he : y*conj x - conj y*x = -2*Complex.I*(wedge x y:ℂ) := by
    apply Complex.ext <;> simp [wedge,Complex.mul_re,Complex.mul_im]; ring
  rw [he,norm_mul,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  norm_num

theorem wedge_twist (i : Bool) (x y : ℂ) :
    |wedge (twist i x) (twist i y)| = |wedge x y| := by
  cases i
  · rfl
  simp only [twist,if_true]
  rw [show wedge (conj x) (conj y) = -wedge x y by simp [wedge]; ring,abs_neg]

variable {p : Comparison} {P : Finset ℂ} {i : Bool} {m : ℕ}

theorem agree_tube (hr : p ∈ All P) (i : Bool) (x : ℂ) :
    ‖send i (move i p) x - send (!i) (move (!i) p) x‖ * ‖vec p.1‖ =
      2*|wedge (vec p.1) (x-p.1.1)| := by
  let u := (move i p).u
  let v := (move (!i) p).u
  let a := twist i (vec p.1)
  let b := twist i (x-p.1.1)
  have he : u*a = v*conj a := by
    rw [show u*a = vec p.2 from (send_vec i hr).symm,send_vec (!i) hr,twist_neg]
  have hd : send i (move i p) x - send (!i) (move (!i) p) x = u*b-v*conj b := by
    have hm := (send_fst i p).trans (send_fst (!i) p).symm
    simp only [send,Motion.act,twist_neg] at hm ⊢
    dsimp only [u,v,b]
    rw [twist_sub,map_sub]
    linear_combination hm
  have ht : ‖vec p.1‖ = ‖conj a‖ := by simp [a]
  rw [hd,ht,← norm_mul, show (u*b - v*conj b)*conj a = u*(b*conj a - conj b*a) by
    linear_combination conj b * he,norm_mul,show ‖u‖ = 1 from unit_move i hr,one_mul,
    wedge_norm,wedge_twist]

theorem strip_subset (hr : p ∈ All P) (hw : 24/(d:ℝ) ≤ r) :
    strip i P p d ⊆ (dom (!i) P (move (!i) p)).filter fun x => Tube p.1 x (r/8) := by
  intro x hx
  obtain ⟨hm,hc⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hm,?_⟩
  have h : 6/(d:ℝ) ≤ 2*(r/8) := by simp only [div_eq_mul_inv] at hw ⊢; linarith only [hw]
  unfold Tube
  linarith only [agree_tube hr i x,mul_le_mul_of_nonneg_right (hc.trans h) (norm_nonneg (vec p.1))]

theorem thick_of_strip (hr : p ∈ All P) (hw : 24/(d:ℝ) ≤ r) (ha : 0 < a)
    (hm : m ≤ (strip i P p d).card)
    (he : (Spin.freq (!i) P (move (!i) p):ℝ)*(4*r) ≤ a*m) :
    Thick (dom (!i) P (move (!i) p)) r a p.1 := by
  exact ⟨mem_offDiag.mpr ⟨fst_mem _ hr,snd_mem _ hr,(mem_offDiag.mp (mem_comparisons.mp hr).1).2.2⟩,
    he.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm.trans
      (Finset.card_le_card (strip_subset hr hw)))) ha.le)⟩

end Erdos89.Shade

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

variable {v a l C η F : ℝ}

open Shade

def fiber (i : Bool) (A : Finset Comparison) (g : Motion) :=
  A.filter fun r => move i r = g

theorem mem_fiber : r ∈ fiber i A g ↔ r ∈ A ∧ move i r = g := mem_filter

theorem source_fiber (ha : A ⊆ All P) (hi : r ∈ fiber i A g) :
    r.1 ∈ (dom i P g).offDiag := by
  obtain ⟨hr,rfl⟩ := mem_fiber.mp hi
  exact mem_offDiag.mpr ⟨fst_mem i (ha hr),snd_mem i (ha hr),
    (mem_offDiag.mp (mem_comparisons.mp (ha hr)).1).2.2⟩

theorem source_inj (ha : A ⊆ All P) (i : Bool) (g : Motion) :
    Set.InjOn Prod.fst (↑(fiber i A g) : Set Comparison) := by
  intro r hr z hz e
  obtain ⟨hr,he⟩ := mem_fiber.mp hr
  obtain ⟨hz,hg⟩ := mem_fiber.mp hz
  exact move_ext i (ha hr) (ha hz) (he.trans hg.symm) (congrArg Prod.fst e) (congrArg Prod.snd e)

def twin (i : Bool) (g : Motion) (p : Segment) : Segment :=
  (send i g p.1,send i g p.2)

theorem twin_mem {p : Segment} (hp : p ∈ (dom i P g).offDiag) (hg : ‖g.u‖ = 1) :
    (p,twin i g p) ∈ fiber i (All P) g := by
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hp
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have hm : (p,twin i g p) ∈ All P :=
    mem_comparisons.mpr ⟨mem_offDiag.mpr ⟨hx,hy,hne⟩,mem_offDiag.mpr
      ⟨hx',hy',((Motion.isometry hg).comp (twist_iso i)).injective.ne hne⟩,
      (send_dist _ hg _ _).symm⟩
  exact mem_fiber.mpr ⟨hm, Motion.eq_of_agree ((twist_iso i).injective.ne hne)
    (send_fst i _) (send_snd i hm)⟩

theorem fiber_source (P : Finset ℂ) (i : Bool) (hg : ‖g.u‖ = 1) :
    (fiber i (All P) g).image Prod.fst = (dom i P g).offDiag := by
  ext p
  exact ⟨fun h => by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    exact source_fiber Subset.rfl hr, fun h => mem_image.mpr ⟨_,twin_mem h hg,rfl⟩⟩

theorem fiber_count (P : Finset ℂ) (i : Bool) (hg : ‖g.u‖ = 1) :
    (fiber i (All P) g).card = freq i P g * (freq i P g - 1) := by
  rw [← card_image_iff.mpr (source_inj (P := P) Subset.rfl i g),fiber_source P i hg,
    offDiag_card, Nat.mul_sub, Nat.mul_one, freq]

theorem fiber_sq (P : Finset ℂ) (i : Bool) (hg : ‖g.u‖ = 1) (h : 2 ≤ freq i P g) :
    (freq i P g:ℝ)^2 ≤ 2*(fiber i (All P) g).card := by
  rw [fiber_count P i hg]
  exact_mod_cast (show freq i P g ^ 2 ≤ 2*(freq i P g*(freq i P g-1)) by
    rw [sq]
    nlinarith only [Nat.mul_le_mul_left (freq i P g) (show freq i P g ≤ 2*(freq i P g-1) by omega)])

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

variable {v a l C η F : ℝ}

open Shade

def tollSum (A : Finset Comparison) (v a : ℝ) :=
  ∑ r ∈ A, toll a (max v (lengthOf r.1))

theorem fiber_toll (P : Finset ℂ) (i : Bool) (hg : ‖g.u‖ = 1) (v a : ℝ) :
    tollSum (fiber i (All P) g) v a =
      ∑ p ∈ (dom i P g).offDiag, toll a (max v (lengthOf p)) := by
  rw [← fiber_source P i hg, sum_image (source_inj (P := P) Subset.rfl i g)]
  rfl

theorem fiberwise_toll (P : Finset ℂ) (i : Bool) (v a : ℝ) :
    ∑ g ∈ (All P).image (move i), tollSum (fiber i (All P) g) v a =
      tollSum (All P) v a :=
  sum_fiberwise_of_maps_to (fun _ hr => mem_image_of_mem (move i) hr) _

/-- Sum the projection estimate over reversing or direct motions.
Scale l divided by the multiplicity is the fine width. -/
theorem unhappy_fiber (ha : A ⊆ All P) (hp : ∀ y ∈ P, ‖y‖ ≤ 2)
    (hv : 0 < v) (hl : 0 < l) (ha' : 0 < a) (hm : l ≤ U)
    (hU : 4*l ≤ a*U) (hb : k'*v ≤ l)
    (hd : (k':ℝ)*(24/d) ≤ l)
    (hA : ∀ r ∈ A, U < (strip i P r d).card ∧ freq (!i) P (move (!i) r) ≤ k')
    (hg : ‖g.u‖ = 1) :
    ((fiber (!i) A g).card:ℝ) ≤ 60000000 *
      (2*((fiber (!i) (All P) g).card:ℝ) / l + tollSum (fiber (!i) (All P) g) v a) := by
  rw [fiber_toll P (!i) hg]
  rcases eq_empty_or_nonempty (fiber (!i) A g) with he|⟨r,hr⟩
  · rw [he,card_empty,Nat.cast_zero]
    have h : 0 ≤ ∑ p ∈ (dom (!i) P g).offDiag, toll a (max v (lengthOf p)) :=
      sum_nonneg fun _ _ => toll_nonneg ha'.le (hv.trans_le (le_max_left ..))
    positivity
  obtain ⟨hr',he⟩ := mem_fiber.mp hr
  let m : ℝ := freq (!i) P g
  have h2 : 2 ≤ freq (!i) P g := he ▸ freq_two (!i) (ha hr')
  have hm' : 0 < m := by dsimp only [m]; positivity
  have hk : m ≤ k' := by
    unfold m; rw [← he]; exact_mod_cast (hA r hr').2
  have h₀ : l ≤ m := hm.trans (Nat.cast_le.mpr (by
    rw [← he]
    exact (hA r hr').1.le.trans (card_filter_le ..)))
  have hv' : v ≤ l/m := (le_div_iff₀ hm').mpr (by nlinarith)
  have hw : 24/(d:ℝ) ≤ l/m := (le_div_iff₀ hm').mpr (by
    nlinarith [show 0 ≤ 24/(d:ℝ) by positivity])
  have hw' : l/m ≤ a := by
    rw [div_le_iff₀ hm']
    have hu : (U:ℝ) ≤ m := by
      unfold m; rw [← he]; exact_mod_cast (hA r hr').1.le.trans (card_filter_le ..)
    nlinarith
  have ht : ∀ p ∈ (fiber (!i) A g).image Prod.fst, Thick (dom (!i) P g) (l/m) a p := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    obtain ⟨hz,ez⟩ := mem_fiber.mp hz
    have hh : (freq (!i) P (move (!i) z):ℝ)*(4*(l/m)) ≤ a*U := by
      rw [ez,show (freq (!i) P g:ℝ) = m from rfl]
      convert hU using 1; try rfl
      field_simp
    exact ez ▸ thick_of_strip (ha hz) hw ha' (hA z hz).1.le hh
  rw [← card_image_iff.mpr (source_inj ha (!i) g)]
  have he' : ∀ y ∈ dom (!i) P g, ‖y‖ ≤ 2 := fun y hy => hp _ (mem_filter.mp hy).1
  apply (thick_cost (div_pos hl hm') ((div_le_one hm').mpr h₀) hw' he' ht).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (energy_le _ (div_pos hl hm') ha'.le hv hv').trans
  apply add_le_add_left
  change m / (l/m) ≤ _
  rw [div_div_eq_mul_div,← sq]
  exact div_le_div_of_nonneg_right (fiber_sq P _ hg h2) hl.le

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

variable {v a l C η F : ℝ}

theorem unhappy (ha : A ⊆ All P) (hp : ∀ y ∈ P, ‖y‖ ≤ 2)
    (hv : 0 < v) (hl : 0 < l) (ha' : 0 < a) (hm : l ≤ U)
    (hU : 4*l ≤ a*U) (hb : k'*v ≤ l) (hd : (k':ℝ)*(24/d) ≤ l)
    (hA : ∀ r ∈ A, U < (strip i P r d).card ∧ freq (!i) P (move (!i) r) ≤ k') :
    (A.card:ℝ) ≤ 60000000 * (2*((All P).card:ℝ)/l + tollSum (All P) v a) := by
  let G := (All P).image (move (!i))
  have hu (g : Motion) (hg : g ∈ G) : ‖g.u‖ = 1 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact unit_move _ hz
  have hf {S : Finset Comparison} (h : S ⊆ All P) :
      (S.card:ℝ) = ∑ g ∈ G, ((fiber (!i) S g).card:ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (s := S) (t := G)
      (f := move (!i)) (fun _ hr => mem_image_of_mem _ (h hr))
  rw [hf ha,hf Subset.rfl, ← fiberwise_toll P (!i), mul_sum,sum_div,
    ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun g hg => unhappy_fiber ha hp hv hl ha' hm hU hb hd hA (hu g hg)

def Cuts (C : ℕ) : Prop :=
  ∀ {P : Finset ℂ} {A : Finset Comparison} {i : Bool} {d b B U n : ℕ}, P.card ≤ n →
    (∀ y ∈ P, ‖y‖ ≤ 1) → 0 < d → b*d ≤ n → U ≤ b → CutSet A P i d b B U →
    A.card ≤ C*(B+1)*(Nat.log 2 U+1)*n^3

theorem cuts : ∃ C, Cuts C := strip_cut

theorem Cuts.double {D : ℕ} (hD : Cuts D) (ha : A ⊆ All P) (hn : P.card ≤ n)
    (hp : ∀ y ∈ P, ‖y‖ ≤ 1) (hv : 0 < v) (hl : 0 < l) (ha' : 0 < a) (hm : l ≤ U)
    (hU : 4*l ≤ a*U) (hb : k'*v ≤ l) (hd : (k':ℝ)*(24/d) ≤ l)
    (hd' : 0 < d) (hbd : b*d ≤ n) (hu : U ≤ b)
    (hc : ∀ r ∈ A, LineCap P B r.1)
    (h : ∀ r ∈ A, freq i P (move i r) ≤ b ∧ freq (!i) P (move (!i) r) ≤ k') :
    (A.card:ℝ) ≤ (D:ℝ)*(B+1)*((Nat.log 2 U:ℝ)+1)*n^3 +
      60000000 * (2*((All P).card:ℝ)/l + tollSum (All P) v a) := by
  let T (r : Comparison) := (strip i P r d).card ≤ U
  have hT : CutSet (A.filter T) P i d b B U :=
    ⟨(filter_subset ..).trans ha,fun r hr => hc r (mem_filter.mp hr).1,
      fun r hr => (h r (mem_filter.mp hr).1).1,fun _ hr => (mem_filter.mp hr).2⟩
  rw [← card_filter_add_card_filter_not (s:=A) T,Nat.cast_add]
  apply add_le_add
  · exact_mod_cast hD hn hp hd' hbd hu hT
  · exact unhappy (i := i) ((filter_subset ..).trans ha) (fun y hy => (hp y hy).trans (by norm_num))
      hv hl ha' hm hU hb hd fun r hr =>
        ⟨lt_of_not_ge (mem_filter.mp hr).2,(h r (mem_filter.mp hr).1).2⟩

end Erdos89.Spin

end
