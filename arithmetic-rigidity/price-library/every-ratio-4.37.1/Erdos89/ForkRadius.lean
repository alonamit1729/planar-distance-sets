module

public import Erdos89.RegularStamps

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}
variable {e : Bool}

abbrev Fork := Comparison × Comparison

def baseKey (i j : Bool) (g : Motion) (v : ℝ) (z : Comparison) :=
  (idAt v false z,hue i j g v z)
def forks (i j : Bool) (g : Motion) (v F m : ℝ) (A : Finset Comparison) :=
  comparisons (live i j g v F m A) (baseKey i j g v)

def ends (v : ℝ) (d : Fork) := (idAt v true d.1,idAt v true d.2)
def diff (v : ℝ) (d : Fork) := (ends v d).1 - (ends v d).2
def grouping (i j : Bool) (g : Motion) (v : ℝ) (d : Fork) :=
  (stamp i j g v d.1,stamp i j g v d.2)
def key (i j : Bool) (g : Motion) (v : ℝ) (d : Fork) :=
  (grouping i j g v d,diff v d)

variable {T : Finset Fork} {d d' : Fork}

theorem fork_in (h : d ∈ forks i j g v F m A) :
    d.1 ∈ A ∧ d.2 ∈ A ∧ idAt v false d.1 = idAt v false d.2 ∧
    hue i j g v d.1 = hue i j g v d.2 := by
  obtain ⟨h₁,h₂,he⟩ := mem_comparisons.mp h
  exact ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1,Prod.mk.inj he⟩

namespace Scene
variable (H : Scene P n Z F m i j g A)
include H

theorem fork_lower :
    factor (Z^100)⁻¹ (i ^^ j)*m^3/F^301 ≤ ((forks i j g (Z^100)⁻¹ F m A).card:ℝ) := by
  let v := (Z^100)⁻¹
  let b' := factor v (i ^^ j)
  let U := live i j g v F m A
  let L := labels P v
  let C := A.image (hue i j g v)
  let T := forks i j g v F m A
  have ht := H.cluster
  have hm := one_pos.trans_le ht.min
  have hf := ht.Fpos
  have hb : 0 < b' := factor_pos ht.tiny _
  have he : (U.card:ℝ)^2 ≤ (L.card:ℝ)*C.card*T.card := by
    have hh : ∀ z ∈ U, baseKey i j g v z ∈ L ×ˢ C := fun z hz =>
      mem_product.mpr ⟨H.id_mem _ (mem_filter.mp hz).1,mem_image_of_mem _ (mem_filter.mp hz).1⟩
    have h := comparisons_cs hh
    rw [card_product] at h
    exact_mod_cast h
  have ha : (m^2/F^126)^2 ≤ m*F^48*(44/b')*T.card := by
    apply (pow_le_pow_left₀ (by positivity) H.live_size 2).trans
    apply he.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul ht.label_cap H.hue_count
      (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < m*F^48*(44/b') by positivity)
  apply le_trans _ ha
  change m*F^48*(44/b')*(b'*m^3/F^301) ≤ _
  field_simp
  linarith [ht.wide]

theorem group_bound (hd : T ⊆ forks i j g (Z^100)⁻¹ F m A) :
    ((T.image (grouping i j g (Z^100)⁻¹)).card:ℝ) ≤
      factor (Z^100)⁻¹ (i ^^ j)*m^2*F^2300 := by
  let v := (Z^100)⁻¹
  let f := stamp i j g v
  let q := factor v (i ^^ j)
  have ht := H.cluster
  have hm := one_pos.trans_le ht.min
  have hf := ht.Fpos
  have hq : 0 < q := factor_pos ht.tiny _
  have he : ((T.image fun d => f d.1).card:ℝ) ≤ m*F^800 := by
    apply le_trans _ (H.stamps ht H.scale)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro a ha
    obtain ⟨d,h,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (fork_in (hd h)).1
  apply (image_by (grouping i j g v) he (by positivity : 0 ≤ q*m*F^1500) ?_).trans
  · change _ ≤ q*m^2*F^2300; exact le_of_eq (by ring)
  intro D hD hh
  rw [show D.image (grouping i j g v) = D.image (fun d => (f d.1,f d.2)) from rfl]
  have hi : Set.InjOn (Prod.snd : Stamp × Stamp → Stamp) (D.image (fun d => (f d.1,f d.2))) := by
    intro p hp a ha h
    obtain ⟨d,h₁,rfl⟩ := mem_image.mp hp
    obtain ⟨d',h₂,rfl⟩ := mem_image.mp ha
    exact Prod.ext (hh d h₁ d' h₂) h
  rw [← card_image_iff.mpr hi,image_image]
  change ((D.image (f ∘ Prod.snd)).card:ℝ) ≤ _
  rw [← image_image]
  apply H.per_hue
  · intro z hz
    obtain ⟨d,h,rfl⟩ := mem_image.mp hz
    exact (mem_comparisons.mp (hd (hD h))).2.1
  intro z hz w hw
  obtain ⟨d,h,rfl⟩ := mem_image.mp hz
  obtain ⟨d',h',rfl⟩ := mem_image.mp hw
  exact (fork_in (hd (hD h))).2.2.2.symm.trans ((congrArg Prod.fst (hh d h d' h')).trans
    (fork_in (hd (hD h'))).2.2.2)

end Scene

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}
variable {e : Bool}


variable {T : Finset Fork} {d d' : Fork}

theorem delta_count {α : Type*} {T : Finset α} (x y : α → ℂ)
    (hv : 0 < v) {k : ℕ} (he : ∀ i ∈ T, ∀ j ∈ T, ‖(x i-y i)-(x j-y j)‖ ≤ k*v) :
    ((T.image fun i => label v (x i) - label v (y i)).card:ℝ) ≤ (2*((k:ℝ)+2)+1)^2 := by
  suffices hh : ((T.image fun i => label v (x i) - label v (y i)).card:ℝ)
      ≤ gridCount Bool (k+2) by simpa [gridCount] using hh
  apply grid_card
  intro a ha b hb p
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  rw [← Pi.sub_apply,show label v (x i)-label v (y i)-(label v (x j)-label v (y j)) =
    label v (x i)+label v (y j)-(label v (x j)+label v (y i)) by abel,Pi.sub_apply]
  apply (Axes.plane.sum_gap ..).trans
  rw [← smul_add,← smul_add,← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hv,
    Nat.cast_add,Nat.cast_ofNat]
  gcongr
  rw [inv_mul_le_iff₀ hv,mul_comm,show x i+y j-(x j+y i) = x i-y i-(x j-y j) by ring]
  exact he i hi j hj

def spanY (d : Fork) := d.1.1.2 - d.2.1.2
def spanV (i j : Bool) (g : Motion) (d : Fork) :=
  (switcher i j g d.1).v - (switcher i j g d.2).v

namespace Scene

variable (H : Scene P n Z F m i j g A)
include H

theorem almost (h : d ∈ forks i j g (Z^100)⁻¹ F m A) :
    ‖spanY d - spanV i j g d‖ ≤ 3*(Z^100)⁻¹ := by
  obtain ⟨h₁,h₂,he,h₃⟩ := fork_in h
  let v := (Z^100)⁻¹
  have ha := H.swap h₁
  have hb := H.swap h₂
  have hv := H.cluster.tiny
  have ht := arc_diam hv ha.unit hb.unit h₃
  have hx : ‖d.1.1.1-d.2.1.1‖ ≤ 2*v := label_diam hv he
  have hp : ‖d.2.1.1‖ ≤ 1 := H.cluster.unit _ (endpt_mem (e:=false) (H.good h₂))
  let a := switcher i j g d.1
  let b := switcher i j g d.2
  let t := i ^^ j
  have e : spanY d - spanV i j g d =
      a.u*twist t (d.1.1.1-d.2.1.1) + (a.u-b.u)*twist t d.2.1.1 := by
    unfold spanY spanV a b t
    rw [← ha.left,← hb.left,twist_sub]
    unfold send act; ring
  rw [e]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,twist_norm,twist_norm,show ‖a.u‖ = 1 from ha.unit]
  have he' : ‖a.u-b.u‖*‖d.2.1.1‖ ≤ v :=
    (mul_le_of_le_one_right (norm_nonneg _) hp).trans ht
  change _ ≤ 3*v
  linarith

theorem group_diam (hd : d ∈ forks i j g (Z^100)⁻¹ F m A)
    (hd' : d' ∈ forks i j g (Z^100)⁻¹ F m A)
    (he : grouping i j g (Z^100)⁻¹ d = grouping i j g (Z^100)⁻¹ d') :
    ‖spanY d-spanY d'‖ ≤ 10*(Z^100)⁻¹ := by
  let v := (Z^100)⁻¹
  let f := switcher i j g
  let s := spanV i j g
  have h₁ : ‖(f d.1).v-(f d'.1).v‖ ≤ 2*v :=
    label_diam H.cluster.tiny (congrArg (fun p => p.1.2) he)
  have h₂ : ‖(f d.2).v-(f d'.2).v‖ ≤ 2*v :=
    label_diam H.cluster.tiny (congrArg (fun p => p.2.2) he)
  have hh : ‖s d-s d'‖ ≤ 4*v := by
    rw [show s d-s d' = ((f d.1).v-(f d'.1).v)-((f d.2).v-(f d'.2).v) by
      unfold s spanV f; ring]
    exact (norm_sub_le ..).trans (by linarith)
  change _ ≤ 10*v
  have ha : ‖spanY d-s d‖ ≤ 3*v := H.almost hd
  have hb : ‖spanY d'-s d'‖ ≤ 3*v := H.almost hd'
  linarith [norm_sub_le_norm_sub_add_norm_sub (spanY d) (s d) (spanY d'),
    norm_sub_le_norm_sub_add_norm_sub (s d) (s d') (spanY d'),norm_sub_rev (s d') (spanY d')]

end Scene

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}
variable {e : Bool}


variable {T : Finset Fork} {d d' : Fork}

theorem Scene.key_bound (H : Scene P n Z F m i j g A)
    (hd : T ⊆ forks i j g (Z^100)⁻¹ F m A) :
    ((T.image (key i j g (Z^100)⁻¹)).card:ℝ) ≤
      factor (Z^100)⁻¹ (i ^^ j)*m^2*F^2302 := by
  let v := (Z^100)⁻¹
  have ht := H.cluster
  have hf := ht.Fpos
  have hm := one_pos.trans_le ht.min
  let c := factor v (i ^^ j)
  have hc : 0 < c := factor_pos ht.tiny _
  apply (image_by (key i j g v) (H.group_bound hd) (by norm_num : (0:ℝ) ≤ 625) ?_).trans
  · change c*m^2*F^2300*625 ≤ c*m^2*F^2302
    field_simp
    nlinarith [ht.wide]
  intro B hb hh
  have hi : Set.InjOn (Prod.snd : (Stamp × Stamp) × Label → Label)
      (B.image (key i j g v)) := by
    intro a ha l hl he
    obtain ⟨d,h,rfl⟩ := mem_image.mp ha
    obtain ⟨d',h',rfl⟩ := mem_image.mp hl
    exact Prod.ext (hh d h d' h') he
  rw [← card_image_iff.mpr hi,image_image]
  apply (delta_count (T:=B) (k:=10) (fun d => d.1.1.2) (fun d => d.2.1.2) ht.tiny ?_).trans
    (by norm_num)
  intro d h d' h'
  norm_num
  exact H.group_diam (hd (hb h)) (hd (hb h')) (hh _ h _ h')

def turnClass (i j : Bool) (g : Motion) (v : ℝ) (d : Fork) := hue i j g v d.1
def targetId (v : ℝ) (d : Fork) := idAt v true d.1

theorem Scene.fork_inj (H : Scene P n Z F m i j g A)
    (hd : T ⊆ forks i j g (Z^100)⁻¹ F m A)
    (he : ∀ d ∈ T, ∀ d' ∈ T, ends (Z^100)⁻¹ d = ends (Z^100)⁻¹ d') :
    Set.InjOn (Prod.fst : Fork → Comparison) T := by
  intro d h d' h' hh
  obtain ⟨_,h₂,h₃,_⟩ := fork_in (hd h)
  obtain ⟨_,h₂',h₃',_⟩ := fork_in (hd h')
  exact Prod.ext hh (H.id_eq h₂ h₂'
    (h₃.symm.trans ((congrArg (idAt (Z^100)⁻¹ false) hh).trans h₃'))
    (congrArg Prod.snd (he d h d' h')))

theorem Scene.pair_bound (H : Scene P n Z F m i j g A)
    (hd : T ⊆ forks i j g (Z^100)⁻¹ F m A)
    (he : ∀ d ∈ T, ∀ d' ∈ T, ends (Z^100)⁻¹ d = ends (Z^100)⁻¹ d')
    (hh : ∀ d ∈ T, ∀ d' ∈ T, turnClass i j g (Z^100)⁻¹ d = turnClass i j g (Z^100)⁻¹ d') :
    (T.card:ℝ) ≤ factor (Z^100)⁻¹ (i ^^ j)*m*F^450 := by
  rw [← card_image_iff.mpr (H.fork_inj hd he)]
  apply H.degree (e:=true)
  · rintro z hz
    obtain ⟨d,h,rfl⟩ := mem_image.mp hz
    exact (fork_in (hd h)).1
  · intro x hx y hy
    obtain ⟨d,h,rfl⟩ := mem_image.mp hx
    obtain ⟨d',h',rfl⟩ := mem_image.mp hy
    exact hh d h d' h'
  intro x hx y hy
  obtain ⟨d,h,rfl⟩ := mem_image.mp hx
  obtain ⟨d',h',rfl⟩ := mem_image.mp hy
  exact congrArg Prod.fst (he d h d' h')

theorem Scene.repeat_bound (H : Scene P n Z F m i j g A)
    (hd : T ⊆ forks i j g (Z^100)⁻¹ F m A)
    (he : ∀ d ∈ T, ∀ d' ∈ T, ends (Z^100)⁻¹ d = ends (Z^100)⁻¹ d')
    (hh : ∀ d ∈ T, ∀ d' ∈ T, key i j g (Z^100)⁻¹ d = key i j g (Z^100)⁻¹ d') :
    (T.card:ℝ) ≤ 169 := by
  rw [← card_image_iff.mpr (H.fork_inj hd he)]
  apply H.single (e:=true)
  · rintro z hz
    obtain ⟨d,h,rfl⟩ := mem_image.mp hz
    exact (fork_in (hd h)).1
  · intro x hx y hy
    obtain ⟨d,h,rfl⟩ := mem_image.mp hx
    obtain ⟨d',h',rfl⟩ := mem_image.mp hy
    exact congrArg (fun p => p.1.1) (hh d h d' h')
  intro x hx y hy
  obtain ⟨d,h,rfl⟩ := mem_image.mp hx
  obtain ⟨d',h',rfl⟩ := mem_image.mp hy
  exact congrArg Prod.fst (he d h d' h')

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}
variable {e : Bool}


variable {T : Finset Fork} {d d' : Fork}

theorem Scene.span_error (H : Scene P n Z F m i j g A)
    (hd : d ∈ forks i j g (Z^100)⁻¹ F m A) :
    ‖residual (i ^^ j) (switcher i j g d.1).u (spanY d)‖ ≤ 6*(Z^100)⁻¹ := by
  let v := (Z^100)⁻¹
  let f := switcher i j g
  let t := i ^^ j
  have ht := H.cluster
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fork_in hd
  have ha := H.swap h₁
  have hb := H.swap h₂
  have hp : ‖vec d.2.1‖ ≤ 2 := by
    rw [norm_vec]
    exact seg_short ht.unit (mem_product.mpr
      ⟨endpt_mem (e:=false) (H.good h₂),endpt_mem (e:=true) (H.good h₂)⟩)
  have hh : ‖residual t (f d.1).u (vec d.2.1)‖ ≤ 2*v := by
    have h := res_change (t:=i ^^ j) (arc_diam ht.tiny ha.unit hb.unit h₄) hp ht.tiny
    rwa [hb.res,norm_zero,zero_add] at h
  have hc : ‖spanY d - (vec d.1.1 - vec d.2.1)‖ ≤ 2*v := by
    rw [show spanY d - (vec d.1.1 - vec d.2.1) = d.1.1.1 - d.2.1.1 by unfold spanY vec; ring]
    exact label_diam ht.tiny h₃
  apply (residual_lip ha.unit (i ^^ j) (spanY d) (vec d.1.1 - vec d.2.1)).trans
  rw [residual_add,ha.res,zero_sub,norm_neg]
  change ‖residual t (f d.1).u (vec d.2.1)‖ + _ ≤ 6*v
  linarith

theorem ends_near (hv : 0 < v) (he : ends v d = bothLabels v (x,y)) :
    ‖x-y-spanY d‖ ≤ 4*v := by
  have h₁ : ‖d.1.1.2-x‖ ≤ 2*v := label_diam hv (congrArg Prod.fst he)
  have h₂ : ‖d.2.1.2-y‖ ≤ 2*v := label_diam hv (congrArg Prod.snd he)
  rw [norm_sub_rev,show spanY d - (x-y) = (d.1.1.2-x)-(d.2.1.2-y) by unfold spanY; ring]
  exact (norm_sub_le ..).trans (by linarith)

theorem Scene.fork_radius (H : Scene P n Z F m i j g A)
    (hd : T ⊆ forks i j g (Z^100)⁻¹ F m A)
    (he : ∀ d ∈ T, ends (Z^100)⁻¹ d = bothLabels (Z^100)⁻¹ (x,y))
    (hxy : ‖x-y‖ ≤ 2) :
    (T.card:ℝ) ≤ (500/(max (Z^100)⁻¹ ‖x-y‖)) *
      (factor (Z^100)⁻¹ (i ^^ j)*m*F^450) := by
  let v := (Z^100)⁻¹
  let f (d : Fork) := (switcher i j g d.1).u
  let t := i ^^ j
  let r := max v ‖x-y‖
  have ht := H.cluster
  have hv : 0 < v := ht.tiny
  have hr : 0 < r := hv.trans_le (le_max_left ..)
  have hh (d) (h : d ∈ T) : ‖f d‖ = 1 := (H.swap (fork_in (hd h)).1).unit
  have hb (d) (h : d ∈ T) : ‖residual t (f d) (x-y)‖ ≤ 14*v := by
    apply (residual_lip (hh d h) t (x-y) (spanY d)).trans
    have h₁ : ‖residual t (f d) (spanY d)‖ ≤ 6*v := H.span_error (hd h)
    have h₂ : ‖x-y-spanY d‖ ≤ 4*v := ends_near hv (he d h)
    linarith
  have ha : ((T.image (turnClass i j g v)).card:ℝ) ≤ 500/r := by
    apply (arc_size (T:=T) f hv (by positivity : 0 ≤ 28/r) ?_).trans
    · have hr' : r ≤ 2 := max_le (ht.disk.trans (by norm_num)) hxy
      field_simp
      linarith
    intro d h d' h'
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    unfold r
    rw [mul_max_of_nonneg _ _ (norm_nonneg _)]
    apply max_le
    · have hle : ‖f d-f d'‖ ≤ 2 :=
        (norm_sub_le ..).trans (by rw [hh d h,hh d' h']; norm_num)
      exact mul_le_mul_of_nonneg_right (hle.trans (by norm_num)) hv.le
    exact (residual_gap t _).trans (by linarith [hb d h,hb d' h'])
  have := factor_pos hv t
  have := ht.Fpos
  have := one_pos.trans_le ht.min
  apply count_by (f:=turnClass i j g v) (fun _ h => mem_image_of_mem _ h) ha
    (by change 0 ≤ factor v t*m*F^450; positivity)
  exact fun _ hs hh => H.pair_bound (hs.trans hd)
    (fun _ h _ h' => (he _ (hs h)).trans (he _ (hs h')).symm) hh

end Erdos89.Spatial

end
