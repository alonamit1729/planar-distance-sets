module

public import Erdos89.PlaneBlocked

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale.Physical
open Motion Spatial

variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}

def natural (P : Finset ℂ) : Coordinate P where
  val x := x
  inj _ _ _ _ he := he
  slope := Motion.u
  rel g p hp t ht := by
    rw [← (mem_matchesOf.mp hp).2,← (mem_matchesOf.mp ht).2]
    simp [Motion.act,mul_sub]

def reflect (a : Coordinate P) : Coordinate P where
  val x := conj (a.val x)
  inj _ hx _ hy he := a.inj hx hy ((starRingEnd ℂ).injective he)
  slope g := conj (a.slope g)
  rel g p hp t ht := by rw [← map_sub,a.rel _ _ hp _ ht,map_mul,map_sub]

def pair (a : Coordinate P) (i : Bool) := if i then a else reflect a

theorem unit_size (h : Large n q C) : Size q Unit := by
  refine ⟨by positivity,?_⟩
  simpa using Real.one_le_exp_iff.mpr (show 0 ≤ q/10000 by linarith [h.size])

theorem pair_size (h : Large n q C) : Size q Bool := by
  refine ⟨by positivity,?_⟩
  rw [Fintype.card_bool,Nat.cast_ofNat]
  linarith [Real.add_one_le_exp (q/10000),h.size]

theorem magnitude (h : Large n q C) (hx : ‖x‖ = 1) : Band q x := by
  have hp : 0 < firstLevel q := by unfold firstLevel; have := h.posq; positivity
  unfold Band
  rw [hx,one_mul]
  exact ⟨Real.one_le_exp (by positivity),Real.one_le_exp (by positivity)⟩

theorem simple (h : Large P.card q C) (ha : Normalized a q S) (he : a.slope = Motion.u) :
    Family P q (fun _ : Unit => a) S (Middle P (middle q)) where
  sub := ha.sub
  bounded _ := ha.bounded
  disk _ := ha.disk
  slopes _ := ha.slopes
  mid _ hg := hg
  sep _ _ _ _ _ := rfl
  band g hg _ := magnitude h (by rw [he]; exact hg.1)

theorem normalized_reflect (ha : Normalized a q S) : Normalized (reflect a) q S where
  sub := ha.sub
  loss := ha.loss
  bounded x hx := by simpa [reflect] using ha.bounded x hx
  disk r hr c := by
    apply lt_of_le_of_lt _ (ha.disk r hr (conj c))
    apply Nat.cast_le.mpr
    exact card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,by
      rw [← Complex.norm_conj (a.val x - conj c),map_sub,starRingEnd_self_apply]
      exact (mem_filter.mp hx).2⟩
  slopes r hr u hu G hg := by
    refine ha.slopes r hr (conj u) (by simpa) _ (fun g h => ⟨(hg g h).1,?_⟩)
    have hh := (hg g h).2
    unfold Close at hh ⊢
    rw [← Complex.norm_conj (a.slope g / conj u - 1),map_sub,map_div₀,map_one,starRingEnd_self_apply]
    exact hh

theorem pair_family (h : Large P.card q C) (ha : Normalized a q S)
    (he : a.slope = Motion.u)
    (hm : ∀ g, G g → Middle P (middle q) g ∧ g.u ≠ conj g.u) :
    Family P q (pair a) S G := by
  have h₁ (i) : Normalized (pair a i) q S := by
    cases i
    · exact normalized_reflect ha
    · exact ha
  refine ⟨ha.sub,fun i => (h₁ i).bounded,fun i => (h₁ i).disk,fun i => (h₁ i).slopes,
    fun g hg => (hm g hg).1,?_,?_⟩
  · intro g hg i j h'
    have h₀ := (hm g hg).2
    cases i <;> cases j <;> simp [pair,reflect,he,h₀,h₀.symm] at *
  · intro g hg i
    apply magnitude h
    cases i <;> simp [pair,reflect,he,(hm g hg).1.1]

end Erdos89.Scale.Physical

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale.Physical
open Motion Spatial

variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}

theorem sq_gap {z : ℂ} (hu : ‖z‖ = 1) : ‖z^2-1‖ = ‖z - conj z‖ := by
  have hh : z*conj z = 1 := by rw [Complex.mul_conj,← Complex.sq_norm,hu]; norm_num
  rw [sq,← hh,← mul_sub,norm_mul,hu,one_mul]

theorem discard_real (h : Large P.card q C) (ha : Normalized a q S) (he : a.slope = Motion.u)
    {R : Finset Comparison} (hr : R ⊆ all S)
    (hg : ∀ z ∈ R, Middle P (middle q) (ofPair z) ∧
      ¬(Middle P (middle q) (ofPair z) ∧ (ofPair z).u ≠ conj (ofPair z).u)) :
    (R.card:ℝ) ≤ toll P := by
  by_contra! h₀
  have hr' : ∀ z ∈ R, Middle P (middle q) (ofPair z) ∧
      (ofPair z).u = conj (ofPair z).u := fun z hz =>
    ⟨(hg z hz).1,Classical.byContradiction fun h' => (hg z hz).2 ⟨(hg z hz).1,h'⟩⟩
  let G := fun g : Motion => Middle P (middle q) g ∧ g.u = conj g.u
  have hf := (simple h ha he).mono (G':=G) (Subset.rfl : S ⊆ S) (fun _ h => h.1)
  obtain ⟨g,hg',hgap⟩ := hf.gaps h (unit_size h)
    (h.level_range (j:=1) (by norm_num) (by norm_num)) hr hr' h₀
  have ht := hgap ()
  rw [he,sq_gap hg'.1.1,sub_eq_zero.mpr hg'.2,norm_zero] at ht
  exact (exp_pos _).not_gt ht

structure Data (P S : Finset ℂ) (a : Coordinate P) (q : ℝ) (G : Motion → Prop) : Prop where
  affine : ∃ d c : ℂ, d ≠ 0 ∧ ∀ x, a.val x = d*x+c
  slope : a.slope = Motion.u
  loss : ((P \ S).card:ℝ) ≤ exp (-q)*P.card
  state : State (pair a) univ q S G (totalCost P q (Fintype.card Bool))

theorem get_data (h : Regime P q C) : ∃ S a G, Data P S a q G := by
  obtain ⟨b,S,hb,he,r,hr,c,hv⟩ := h.normalize h.ratio_le h.incidences (natural P)
  change b.slope = Motion.u at he
  let G := fun g : Motion => Middle P (middle q) g ∧ g.u ≠ conj g.u
  have hG : Supply S G (expense q P) (exp (24*q)*toll P) := by
    have h₁ : 0 ≤ expense q P := by unfold expense; positivity
    have hs := (h.outside h.incidences).mono hb.sub (fun _ h => h) h₁ le_rfl
    have hs' := hs.prune (G':=G) (fun _ => discard_real h.toLarge hb he)
    apply hs'.mono Subset.rfl (fun _ h => h) le_rfl
    unfold toll
    rw [← add_one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    cap_bound
    rw [max_eq_left (by linarith [h.size] : 0 ≤ 10*q)]
    linarith [h.size]
  have hl := hb.loss.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (by linarith [h.size] : -6*q ≤ -5*q)) (Nat.cast_nonneg _))
  have hd := pair_size h.toLarge
  obtain ⟨U,-,hu,H,-,hH⟩ := h.flag hd (pair_family h.toLarge hb he (G:=G) fun _ t => t)
    hl hG univ
  rw [card_univ] at hH
  refine ⟨U,b,H,⟨(r:ℂ)⁻¹,-c/r,by exact inv_ne_zero (by exact_mod_cast hr.ne'),?_⟩,
    he,hu.trans (mul_le_mul_of_nonneg_right (h.point_loss hd _) (Nat.cast_nonneg _)),hH⟩
  intro x
  rw [hv]
  change (x-c)/↑r = _
  ring

end Erdos89.Scale.Physical

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale.Physical
open Motion Spatial

variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}

def projector (j : Bool) : Board →ₗ[ℝ] ℂ :=
  if j then unpack else Complex.conjAe.toLinearEquiv.toLinearMap.comp unpack

def planeZ (a : Coordinate P) (x : ℂ) := pack (a.val x)

def action (g : Motion) := turn g.u

def readCoef (l : Board →ₗ[ℝ] ℝ) : ℂ :=
  (l (pack 1) - l (pack Complex.I)*Complex.I)/2

def coeff (l : Board →ₗ[ℝ] ℝ) (i : Bool) : ℂ :=
  if i then readCoef l else conj (readCoef l)

theorem read_formula (l : Board →ₗ[ℝ] ℝ) (x : Board) :
    readRow projector (coeff l) x = l x := by
  obtain ⟨x,rfl⟩ : ∃ z, pack z = x := ⟨unpack x,pack_unpack _⟩
  unfold readRow dotProduct
  rw [Fintype.sum_bool]
  change readCoef l * unpack (pack x) + conj (readCoef l)*conj (unpack (pack x)) =
    (l (pack x) : ℂ)
  have he : l (pack x) = x.re*l (pack 1)+x.im*l (pack Complex.I) := by
    rw [rect_decomp,map_add,map_smul,map_smul]; rfl
  rw [he,unpack_pack]
  simp only [readCoef,map_div₀,map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat]
  nth_rw 1 [← Complex.re_add_im x]
  rw [show conj x = (x.re:ℂ) - x.im*Complex.I by simp [Complex.ext_iff]]
  push_cast
  ring_nf
  simp [Complex.I_sq]

theorem read_big {l : Board →L[ℝ] ℝ} (hl : ‖l‖ = 1) :
    1 ≤ 4 * ‖readCoef l.toLinearMap‖ := by
  rw [← hl]
  apply l.opNorm_le_bound (by positivity)
  intro x
  rw [← Complex.norm_real]
  change ‖((l.toLinearMap x : ℝ) : ℂ)‖ ≤ _
  rw [← read_formula]
  unfold readRow dotProduct
  rw [Fintype.sum_bool]
  change ‖readCoef l.toLinearMap * unpack x +
    conj (readCoef l.toLinearMap) * conj (unpack x)‖ ≤ _
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  linarith only [mul_le_mul_of_nonneg_left (unpack_le x) (norm_nonneg (readCoef l.toLinearMap))]

theorem full_row (f : Bool → ℂ) : f ∈ rows univ :=
  fun i hi => False.elim (hi (mem_univ i))

theorem encoding (a : Coordinate P) (he : a.slope = Motion.u) (G : Motion → Prop) :
    Encoding (pair a) univ (planeZ a) action projector G where
  complete l := ⟨_,full_row _,read_formula l⟩
  lifts i _ x y := by
    cases i
    · change conj (unpack (pack (a.val x) - pack (a.val y))) = conj (a.val x) - conj (a.val y)
      rw [map_sub,unpack_pack,unpack_pack,map_sub]
    · change unpack (pack (a.val x) - pack (a.val y)) = _
      rw [map_sub,unpack_pack,unpack_pack]
      rfl
  linear g _ i _ x := by
    cases i
    · change conj (unpack (turn g.u x)) = conj (a.slope g) * conj (unpack x)
      rw [he,unpack_turn,map_mul]
    · change unpack (turn g.u x) = a.slope g * unpack x
      rw [he,unpack_turn]

end Erdos89.Scale.Physical

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale.Physical
open Motion Spatial

variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}

theorem Data.limit (_d : Data P S a q G) (h : Regime P q C) :
    Limit P q (totalCost P q (Fintype.card Bool) + 2*toll P) := by
  have h₀ := h.total_cost (pair_size h.toLarge) univ
  rw [card_univ] at h₀
  apply le_trans _ h₀
  gcongr
  · unfold toll; positivity
  · norm_num

theorem Data.retained (d : Data P S a q G) (h : Regime P q C) :
    15*P.card ≤ 16*S.card := h.retained d.state.family.sub d.loss

theorem Data.spin (d : Data P S a q G) (h : Regime P q C) :
    ∃ g, G g ∧ exp (-804*level q 1) < ‖g.u-conj g.u‖ := by
  have hs : Limit P q (totalCost P q (Fintype.card Bool)) :=
    le_trans (le_add_of_nonneg_right (by unfold toll; positivity)) (d.limit h)
  obtain ⟨R,hr,hg,hb⟩ := d.state.supply.rich h hs d.state.family.sub
    (by have := d.retained h; omega)
  obtain ⟨g,hg,ht⟩ := d.state.family.gaps h.toLarge (pair_size h.toLarge)
    (h.level_range (j:=1) (by norm_num) (by norm_num)) hr hg hb
  refine ⟨g,hg,?_⟩
  have h₁ : exp (-804*level q 1) < ‖a.slope g^2-1‖ := ht true
  rwa [d.slope,sq_gap (d.state.family.mid _ hg).1] at h₁

theorem Data.far (d : Data P S a q G) (h : Regime P q C) :
    ∃ x ∈ S, ∃ y ∈ S, 1 < exp (400*level q 1)*‖a.val x - a.val y‖ := by
  have hs := d.retained h
  have hp := h.pos
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < S.card by omega)
  have hx : (P.card:ℝ) ≤ 2*S.card := by exact_mod_cast (by omega : P.card ≤ 2*S.card)
  have he : 2*exp (-level q 1) ≤ 1 := by
    conv_rhs => rw [← exp_zero]
    cap_bound
    linarith [h.level_ge (le_refl (1:ℝ)),h.size]
  have hd := d.state.family.disk true _ (h.level_range (j:=1) (by norm_num) (by norm_num))
    (a.val y)
  by_contra! h'
  simp only [pair,if_true] at hd
  rw [filter_true_of_mem (fun x hm => h' x hm y hy)] at hd
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) P.card)]

theorem residual_size (d : Data P S a q G) (h : Regime P q C)
    (hg : G g) (hx : x ∈ S) (hy : y ∈ S) (l : Board →L[ℝ] ℝ) (hl : ‖l‖ = 1) :
    ‖g.u-conj g.u‖ * ‖a.val x-a.val y‖ ≤
      4 * (actionBound q * osc (pair a) S (coeff l.toLinearMap)) := by
  let f := coeff l.toLinearMap
  let r := Scale.residual (pair a) g false f
  have hc := (le_osc (pair a) r hx hy).trans
    (d.state.action h.toLarge g hg f (full_row f) false)
  have he (z : ℂ) : along (pair a) r z =
      readCoef l.toLinearMap * (g.u-conj g.u) * a.val z := by
    simp [along,dotProduct,r,Scale.residual,moved,pair,reflect,f,coeff,d.slope]
    ring
  rw [he,he,← mul_sub,norm_mul,norm_mul] at hc
  apply le_trans (le_mul_of_one_le_left (by positivity) (read_big hl))
  linarith only [hc]

theorem Data.thick (d : Data P S a q G) (h : Regime P q C)
    (l : Board →L[ℝ] ℝ) (hl : ‖l‖ = 1) :
    ∃ x ∈ S, ∃ y ∈ S, exp (-level q 170) ≤ |l (planeZ a x - planeZ a y)| := by
  obtain ⟨g,hg,h₁⟩ := d.spin h
  obtain ⟨x,hx,y,hy,h₂⟩ := d.far h
  have hc := residual_size d h hg hx hy l hl
  by_contra! h₀
  have ho : osc (pair a) S (coeff l.toLinearMap) ≤ exp (-level q 170) := by
    apply osc_le (exp_pos _).le
    intro x hx y hy
    rw [← (encoding _ d.slope G).along (full_row _),read_formula,Complex.norm_real,Real.norm_eq_abs]
    exact (h₀ x hx y hy).le
  have hd : exp (400*level q 1)*(4*(actionBound q*exp (-level q 170))) ≤
      exp (-804*level q 1) := by
    unfold actionBound; cap_bound
    linarith [h.step (show (16:ℝ)+1 ≤ 170 by norm_num),
      h.level_mono (show (1:ℝ) ≤ 16 by norm_num),h.level_ge (le_refl (1:ℝ)),h.size]
  have hh := hc.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ho
    (show 0 ≤ actionBound q from (exp_pos _).le)) (by norm_num))
  have h₃ := (mul_le_mul_of_nonneg_left hh (exp_pos (400*level q 1)).le).trans hd
  linarith only [h₁,h₃,mul_lt_mul_of_pos_left h₂ ((exp_pos _).trans h₁)]

end Erdos89.Scale.Physical

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale.Physical
open Motion Spatial

variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}

theorem Data.chart (d : Data P S a q G) (h : Regime P q C)
    (ht : level q 400 ≤ T) (ht' : T ≤ level q 9000) :
    Chart (pair a) univ (planeZ a) action projector G q T S where
  toEncoding := encoding _ d.slope G
  size := pair_size h.toLarge
  index := univ_nonempty
  low := ht
  high := ht'
  bound x hx y hy := by
    have hd (z) (hz : z ∈ S) : ‖planeZ a z‖ ≤ exp (400*firstLevel q) :=
      (pack_le _).trans (d.state.family.bounded true z hz)
    apply ((norm_sub_le ..).trans (add_le_add (hd x hx) (hd y hy))).trans
    cap_bound
    rw [max_self,le_div_iff₀ (level_pos ..)]
    have hh : 400*firstLevel q+1 ≤ level q 1 := by
      linarith [h.first_small,h.tall (le_refl (1:ℝ))]
    refine le_trans (mul_le_mul_of_nonneg_right hh (level_pos ..).le) ?_
    rw [← level_add]
    exact (h.level_mono (by norm_num)).trans ht
  thick := d.thick h
  upper g hg x := by
    apply (turn_le _ x).trans
    rw [(d.state.family.mid _ hg).1]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold distortion
    linarith [one_le_exp (level_pos q 1).le]
  lower g hg x := by
    have h₁ := unpack_le (action g x)
    rw [action,unpack_turn,norm_mul,(d.state.family.mid _ hg).1,one_mul] at h₁
    apply ((via_unpack x).trans h₁).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold distortion
    linarith [one_le_exp (level_pos q 1).le]
  close g _ k _ ht x := by
    have h₀ : ‖g.u-k.u‖ ≤ exp (-level q 90) := by
      simpa [pair,d.slope] using ht true (mem_univ _)
    rw [action,action,turn_sub]
    apply (turn_le _ x).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply le_trans (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 2))
    cap_bound
    linarith [h.step (show (89:ℝ)+1 ≤ 90 by norm_num),h.level_ge (show (1:ℝ) ≤ 89 by norm_num),h.size]

theorem Data.pop (d : Data P S a q G) (h : Regime P q C)
    (ht : level q 400 ≤ T) (ht' : T ≤ level q 9000) :
    ∃ E ⊆ S, ((S \ E).card:ℝ) ≤ exp (-10*q)*P.card ∧ ∀ t : Label,
      ((E.filter fun x => label (exp T)⁻¹ (a.val x) = t).card:ℝ) ≤ exp (-1.9*T)*P.card := by
  have c := d.chart h ht ht'
  obtain ⟨E,A,he⟩ := c.grid h d.state.family (by have := d.retained h; omega)
    d.state.supply (d.limit h)
  refine ⟨E,he.sub,he.loss,fun t => ?_⟩
  have hh := c.population he h d.state.family (pair_size h.toLarge) d.state.detect t
  have hs (x) : stamps (planeZ a) T x = label (exp T)⁻¹ (a.val x) := stamp_plane T _
  simp only [hs,Fintype.card_bool,Nat.cast_ofNat] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [exp_le_exp]
  have h₂ : T/level q 60 ≤ T/20 := div_le_div_of_nonneg_left ((level_pos ..).le.trans ht)
    (by norm_num) (by linarith [h.tall (show (1:ℝ) ≤ 60 by norm_num)])
  linarith


end Erdos89.Scale.Physical

end
