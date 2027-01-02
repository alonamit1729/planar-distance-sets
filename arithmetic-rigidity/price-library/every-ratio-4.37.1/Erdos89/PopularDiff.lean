module

public import Erdos89.ForkRadius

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


variable {T : Finset Fork} {d d' : Fork}

def apart (F : ℝ) := (F^4000)⁻¹
def rent (v F d : ℝ) := if d ≤ apart F + 4*v then 1 / max v d else 0

theorem apart_pos (hf : 0 < F) : 0 < apart F := by unfold apart; positivity

theorem Traffic.apart_big (ht : Traffic P n Z F) (hz : F^400 ≤ Z) :
    8*(Z^100)⁻¹ ≤ apart F := by
  have hf := ht.Fpos
  have h₀ := ht.pos
  have h₁ : 1 ≤ F := by linarith [ht.wide]
  unfold apart
  field_simp
  calc
    _ ≤ F*F^4000 := by
      have h₂ : 8 ≤ F := by linarith [ht.wide]
      gcongr
    _ ≤ (F^400)^100 := by rw [← pow_succ',← pow_mul]; exact pow_le_pow_right₀ h₁ (by decide)
    _ ≤ _ := by gcongr

theorem rent_nonneg (hv : 0 < v) (F d : ℝ) : 0 ≤ rent v F d := by
  unfold rent; split <;> positivity

theorem rent_decay (hf : 0 < F) (hv : 0 < v) (h : 8*v ≤ apart F) (d : ℝ) :
    rent v F d * (max v d)^(1.75:ℝ) ≤ 2*(F^3000)⁻¹ := by
  unfold rent
  split
  case isFalse => rw [zero_mul]; positivity
  rename_i he
  have ht : 0 < max v d := by positivity
  have hm : max v d ≤ 2*apart F := max_le (by linarith) (by linarith)
  rw [show (1.75:ℝ) = 1+0.75 by norm_num,rpow_add ht,rpow_one,
    ← mul_assoc,one_div,inv_mul_cancel₀ ht.ne',one_mul]
  apply (rpow_le_rpow ht.le hm (by norm_num : (0:ℝ) ≤ 0.75)).trans
  rw [mul_rpow (by norm_num) (apart_pos hf).le,apart,inv_rpow (by positivity),
    ← rpow_natCast_mul hf.le,show (↑(4000:ℕ):ℝ)*0.75 = ↑(3000:ℕ) by norm_num,rpow_natCast]
  exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le (by norm_num)
    (by norm_num : (0.75:ℝ) ≤ 1)).trans (rpow_one _).le) (by positivity)

theorem Traffic.rent_sum (ht : Traffic P n Z F) (hz : F^400 ≤ Z) :
    ∑ p ∈ P ×ˢ P, rent (Z^100)⁻¹ F ‖p.1-p.2‖ ≤ 64*n^2*F^2*(F^3000)⁻¹ := by
  let v := (Z^100)⁻¹
  have hf := ht.Fpos
  have hv : 0 < v := ht.tiny
  have h₀ := ht.apart_big hz
  have hn := ht.npos
  have hr := ht.pos
  have hl := log_scale_nonneg n
  have hh (x : ℂ) (hx : x ∈ P) :
      ∑ y ∈ P, rent v F ‖x-y‖ ≤ 32*L n*(n*F)*(2*(F^3000)⁻¹) := by
    simp_rw [norm_sub_rev x]
    have hv' : 1 ≤ v*n :=
      (le_inv_mul_iff₀ (by positivity)).mpr (by simpa using ht.powN (j:=100) (by decide))
    exact decay_sum (f:=fun y => ‖y-x‖) (Nat.cast_pos.mp hn) hv hv'
      (by positivity) (by positivity) (by norm_num : (0:ℝ) ≤ 1.75) (by norm_num)
      (fun y hy => (norm_sub_le ..).trans (by linarith [ht.unit _ hx,ht.unit _ hy]))
      (fun _ _ => rent_nonneg hv _ _) (fun _ _ => rent_decay hf hv h₀ _) (ht.spread x)
  rw [sum_product]
  apply (sum_le_card_nsmul P _ _ hh).trans
  rw [nsmul_eq_mul]
  calc
    _ ≤ (n:ℝ)*(32*F*(n*F)*(2*(F^3000)⁻¹)) := by
      have := ht.card
      have := ht.logs
      gcongr
    _ = _ := by ring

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

namespace Scene
variable (H : Scene P n Z F m i j g A)
include H

theorem lift_ends (hd : d ∈ forks i j g (Z^100)⁻¹ F m A) :
    ((n:ℝ)/(m*F^48))^2 ≤ (((P ×ˢ P).filter (fun p =>
      ends (Z^100)⁻¹ d = bothLabels (Z^100)⁻¹ p)).card:ℝ) := by
  let v := (Z^100)⁻¹
  have ht := H.cluster
  have hf := ht.Fpos
  have hm := one_pos.trans_le ht.min
  have he : zone P v (ends v d) ⊆ (P ×ˢ P).filter (fun p => ends v d = bothLabels v p) := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,Prod.ext h₁.symm h₂.symm⟩
  apply le_trans _ (Nat.cast_le.mpr (card_le_card he))
  rw [zone_area,sq]
  exact mul_le_mul (ht.bounds _ (H.id_mem true (fork_in hd).1)).1
    (ht.bounds _ (H.id_mem true (fork_in hd).2.1)).1 (by positivity) (people_nn ..)

theorem rent_fiber (hd : T ⊆ forks i j g (Z^100)⁻¹ F m A)
    (hs : ∀ d ∈ T, ‖spanY d‖ ≤ apart F) (hp : p ∈ P ×ˢ P) :
    ((T.filter (fun d => ends (Z^100)⁻¹ d = bothLabels (Z^100)⁻¹ p)).card:ℝ) ≤
      rent (Z^100)⁻¹ F ‖p.1-p.2‖ * (500*(factor (Z^100)⁻¹ (i ^^ j)*m*F^450)) := by
  let v := (Z^100)⁻¹
  let U := T.filter (fun d => ends v d = bothLabels v p)
  have ht := H.cluster
  have hf := ht.Fpos
  have hm := one_pos.trans_le ht.min
  have hv := factor_pos ht.tiny (i ^^ j)
  obtain he|⟨d,h⟩ := U.eq_empty_or_nonempty
  · change (U.card:ℝ) ≤ _
    rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (rent_nonneg ht.tiny _ _) (by positivity)
  have hh : ‖p.1-p.2‖ ≤ apart F + 4*(Z^100)⁻¹ := by
    have ha := ends_near (x:=p.1) (y:=p.2) ht.tiny (mem_filter.mp h).2
    have hb := (abs_norm_sub_norm_le ..).trans ha
    linarith [abs_le.mp hb,hs d (mem_filter.mp h).1]
  rw [rent,if_pos hh]
  have hx := seg_short ht.unit hp
  rw [lengthOf,dist_eq_norm] at hx
  apply (H.fork_radius (T:=U) ((filter_subset ..).trans hd)
    (fun _ h => (mem_filter.mp h).2) hx).trans_eq
  ring

theorem near_sum (hd : T ⊆ forks i j g (Z^100)⁻¹ F m A)
    (hs : ∀ d ∈ T, ‖spanY d‖ ≤ apart F) :
    (T.card:ℝ) ≤ factor (Z^100)⁻¹ (i ^^ j)*m^3/F^303 := by
  let v := (Z^100)⁻¹
  let c := factor v (i ^^ j)
  have ht := H.cluster
  have hf := ht.Fpos
  have hn := ht.npos
  have hm := one_pos.trans_le ht.min
  have hc : 0 < c := factor_pos ht.tiny _
  have hh := sum_le_sum (s:=T) (fun d h => H.lift_ends (hd h))
  have heq :
      (∑ d ∈ T, (((P ×ˢ P).filter fun p => ends (Z^100)⁻¹ d = bothLabels (Z^100)⁻¹ p).card:ℝ)) =
        ∑ p ∈ P ×ˢ P, ((T.filter fun d => ends (Z^100)⁻¹ d = bothLabels (Z^100)⁻¹ p).card:ℝ) := by
    simp only [card_filter,Nat.cast_sum]; rw [sum_comm]
  rw [sum_const,nsmul_eq_mul,heq] at hh
  have he := hh.trans (sum_le_sum fun _ h => H.rent_fiber hd hs h)
  rw [← sum_mul] at he
  apply le_of_mul_le_mul_right _ (show 0 < ((n:ℝ)/(m*F^48))^2 by positivity)
  apply he.trans
  change _ * (500*(c*m*F^450)) ≤ c*m^3/F^303 * _
  apply (mul_le_mul_of_nonneg_right (ht.rent_sum H.scale) (by positivity)).trans
  field_simp
  have h₁ : 100^3 ≤ F^2149 :=
    (pow_le_pow_left₀ (by norm_num) ht.wide 3).trans
      (pow_le_pow_right₀ (by linarith [ht.wide]) (by decide))
  linarith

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

def longForks (i j : Bool) (g : Motion) (v F m : ℝ) (A : Finset Comparison) :=
  (forks i j g v F m A).filter (fun d => apart F < ‖spanY d‖)
def kept (i j : Bool) (g : Motion) (v F m : ℝ) (A : Finset Comparison) :=
  frequent (longForks i j g v F m A) (key i j g v) (m/F^3000)

theorem kept_in (h : d ∈ kept i j g v F m A) :
    d ∈ forks i j g v F m A ∧ apart F < ‖spanY d‖ :=
  mem_filter.mp (mem_filter.mp h).1

namespace Scene
variable (H : Scene P n Z F m i j g A)
include H

theorem kept_card :
    factor (Z^100)⁻¹ (i ^^ j)*m^3/F^303 ≤ ((kept i j g (Z^100)⁻¹ F m A).card:ℝ) := by
  let v := (Z^100)⁻¹
  let c := factor v (i ^^ j)
  let U := forks i j g v F m A
  let B := longForks i j g v F m A
  let R := U.filter fun d => ¬ apart F < ‖spanY d‖
  let K := kept i j g v F m A
  have ht := H.cluster
  have hf := ht.Fpos
  have hm := one_pos.trans_le ht.min
  have hc : 0 < c := factor_pos ht.tiny _
  have he : (B.card:ℝ)+R.card = U.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=U) (fun d => apart F < ‖spanY d‖)
  have hh : c*m^3/F^301 ≤ U.card := H.fork_lower
  have h₁ : (R.card:ℝ) ≤ c*m^3/F^303 := H.near_sum (filter_subset ..)
    (fun _ hd => le_of_not_gt (mem_filter.mp hd).2)
  have hk : ((B.image (key i j g v)).card:ℝ) ≤ c*m^2*F^2302 := H.key_bound (filter_subset ..)
  have h₂ : (B.card:ℝ) ≤ K.card + c*m^3/F^303 := by
    apply (frequent_card B (key i j g v) (by positivity : 0 ≤ m/F^3000)).trans
    apply add_le_add le_rfl
    apply (mul_le_mul_of_nonneg_right hk (by positivity)).trans
    field_simp
    exact one_le_pow₀ (by linarith [ht.wide])
  have h₃ : 3*(c*m^3/F^303) ≤ c*m^3/F^301 := by field_simp; nlinarith [ht.wide]
  change c*m^3/F^303 ≤ (K.card:ℝ)
  linarith

theorem kept_overlap (hd : d ∈ kept i j g (Z^100)⁻¹ F m A)
    (he : ends (Z^100)⁻¹ d = bothLabels (Z^100)⁻¹ (x,y)) :
    apart F/2 ≤ ‖x-y‖ := by
  have hh := H.cluster.apart_big H.scale
  have hs := (kept_in hd).2
  have hx := (abs_norm_sub_norm_le ..).trans (ends_near H.cluster.tiny he)
  linarith [abs_le.mp hx]

theorem kept_pairs :
    m^2/F^5000 ≤ (((kept i j g (Z^100)⁻¹ F m A).image (ends (Z^100)⁻¹)).card:ℝ) := by
  let v := (Z^100)⁻¹
  let c := factor v (i ^^ j)
  let K := kept i j g v F m A
  have ht := H.cluster
  have hf := ht.Fpos
  have hm := one_pos.trans_le ht.min
  have hc : 0 < c := factor_pos ht.tiny _
  have hv : 0 < v := ht.tiny
  have hu : (K.card:ℝ) ≤ (K.image (ends v)).card*(c*m*F^4452) := by
    apply occupancy le_rfl (by positivity)
    intro d h
    let x := d.1.1.2
    let y := d.2.1.2
    let T := K.filter fun b => ends v b = ends v d
    have he : ∀ b ∈ T, ends v b = bothLabels v (x,y) := fun _ h => (mem_filter.mp h).2
    obtain ⟨h₁,h₂,-⟩ := fork_in (kept_in h).1
    have hx : ‖x‖ ≤ 1 := ht.unit _ (endpt_mem (e:=true) (H.good h₁))
    have hy : ‖y‖ ≤ 1 := ht.unit _ (endpt_mem (e:=true) (H.good h₂))
    have hh : apart F/2 ≤ max v ‖x-y‖ :=
      (H.kept_overlap (x:=x) (y:=y) h rfl).trans (le_max_right ..)
    apply (H.fork_radius (T:=T) (fun _ h => (kept_in (mem_filter.mp h).1).1) he
      ((norm_sub_le ..).trans (by linarith))).trans
    apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
      (by norm_num : (0:ℝ) ≤ 500) (half_pos (apart_pos hf)) hh) (by
        change 0 ≤ c*m*F^450; positivity)).trans
    change 500/(apart F/2)*(c*m*F^450) ≤ c*m*F^4452
    unfold apart
    field_simp
    nlinarith [ht.wide]
  apply le_of_mul_le_mul_right _ (show 0 < c*m*F^4452 by positivity)
  apply le_trans _ (H.kept_card.trans hu)
  change _ ≤ c*m^3/F^303
  field_simp
  exact one_le_pow₀ (by linarith [ht.wide])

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

def deltaOf {G : Type*} [Sub G] (p : G × G) := p.1 - p.2

theorem Scene.end_mem (H : Scene P n Z F m i j g A)
    (hd : d ∈ forks i j g (Z^100)⁻¹ F m A) :
    ends (Z^100)⁻¹ d ∈ labels P (Z^100)⁻¹ ×ˢ labels P (Z^100)⁻¹ :=
  mem_product.mpr ⟨H.id_mem _ (fork_in hd).1,H.id_mem _ (fork_in hd).2.1⟩

theorem Scene.diff_pop (H : Scene P n Z F m i j g A)
    (hd : d ∈ kept i j g (Z^100)⁻¹ F m A) :
    m/F^3002 ≤ ((atKey (labels P (Z^100)⁻¹ ×ˢ labels P (Z^100)⁻¹)
      deltaOf (diff (Z^100)⁻¹ d)).card:ℝ) := by
  let v := (Z^100)⁻¹
  let f := key i j g v
  let T := atKey (longForks i j g v F m A) f (f d)
  let L := labels P v
  let B := atKey (L ×ˢ L) deltaOf (diff v d)
  have ht : T ⊆ forks i j g v F m A := (filter_subset ..).trans (filter_subset ..)
  have hk (a) (ha : a ∈ T) : f a = f d := (mem_filter.mp ha).2
  have hs : ∀ a ∈ T, ends v a ∈ B := fun a ha =>
    mem_filter.mpr ⟨H.end_mem (ht ha),congrArg Prod.snd (hk _ ha)⟩
  have he : (T.card:ℝ) ≤ B.card*(169:ℝ) := by
    apply count_by hs le_rfl (by norm_num)
    exact fun U hu hh => H.repeat_bound (hu.trans ht) hh
      (fun _ h _ h' => (hk _ (hu h)).trans (hk _ (hu h')).symm)
  have hm := one_pos.trans_le H.cluster.min
  have hf := H.cluster.Fpos
  have h₁ : m/F^3000 ≤ (T.card:ℝ) := (mem_filter.mp hd).2
  apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 169)
  apply le_trans _ (h₁.trans he)
  field_simp
  nlinarith [H.cluster.wide]

theorem Scene.diff_graph (H : Scene P n Z F m i j g A) :
    ∃ R ⊆ labels P (Z^100)⁻¹ ×ˢ labels P (Z^100)⁻¹,
      m^2/F^5000 ≤ (R.card:ℝ) ∧ ((R.image deltaOf).card:ℝ) ≤ m*F^3100 := by
  let v := (Z^100)⁻¹
  let R := (kept i j g v F m A).image (ends v)
  let L := labels P v
  refine ⟨R,?_,H.kept_pairs,?_⟩
  · intro a ha
    obtain ⟨d,h,rfl⟩ := mem_image.mp ha
    exact H.end_mem (kept_in h).1
  have hx : (R.image deltaOf).card*(m/F^3002) ≤ ((L ×ˢ L).card:ℝ) := by
    apply count_popular (f:=deltaOf)
    intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    obtain ⟨d,h,rfl⟩ := mem_image.mp hr
    exact H.diff_pop h
  have hm := one_pos.trans_le H.cluster.min
  have hf := H.cluster.Fpos
  have hl : (L.card:ℝ) ≤ m*F^48 := H.cluster.label_cap
  apply le_of_mul_le_mul_right _ (show 0 < m/F^3002 by positivity)
  apply hx.trans
  rw [card_product,Nat.cast_mul]
  apply le_trans (b:=m*F^48*(m*F^48)) (by gcongr)
  field_simp
  exact one_le_pow₀ (by linarith [H.cluster.wide])

theorem Cluster.diff_graph (ht : Cluster P n Z F m) (q : Quota n b F) (hz : F^400 ≤ Z)
    (hf : Few P n b) (hs : Dense P n b 16) :
    ∃ R ⊆ labels P (Z^100)⁻¹ ×ˢ labels P (Z^100)⁻¹,
      m^2/F^5000 ≤ (R.card:ℝ) ∧ ((R.image deltaOf).card:ℝ) ≤ m*F^3100 := by
  obtain ⟨i,j,g,A,h,ha⟩ := ht.free_sample q hz hf hs
  exact (Scene.mk h ht hz ha).diff_graph


end Erdos89.Spatial

end
