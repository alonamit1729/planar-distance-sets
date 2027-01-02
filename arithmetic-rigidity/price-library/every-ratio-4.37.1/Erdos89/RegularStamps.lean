module

public import Erdos89.SwapBudget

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

theorem Traffic.shade (ht : Traffic P n Z F) (hr : (Z^100)⁻¹ ≤ r) :
    Shade.energy P r (F^400)⁻¹ ≤ 32*L n*n^2*F*(F^20)⁻¹ := by
  have hz := ht.pos
  have hf := ht.Fpos
  have h₀ := scale_spread ht.one (by linarith [ht.wide]) ht.card ht.spread
  have hv := inv_pos.mpr (pow_pos hz 165)
  have hh := (inv_anti₀ (by positivity) (ht.powbig (by decide : 100 ≤ 165))).trans hr
  have hF : ((F^400)⁻¹)^(0.05:ℝ) = (F^20)⁻¹ := by
    rw [inv_rpow (by positivity),← rpow_natCast_mul hf.le]; norm_num
  have hl := log_scale_nonneg n
  have hs (x : ℂ) (hx : x ∈ P) :
      ∑ y ∈ P, Shade.toll (F^400)⁻¹ (max r ‖y-x‖) ≤
        32*L n*(n*F)*(F^20)⁻¹ := by
    have hn : 1 ≤ (Z^165)⁻¹*n :=
      (le_inv_mul_iff₀ (by positivity)).mpr (by simpa using ht.powN (j:=165) (by decide))
    refine decay_sum (f:=fun y => ‖y-x‖) (Nat.cast_pos.mp ht.npos) hv hn (by positivity)
      (by positivity) (by norm_num : (0:ℝ) ≤ 1.05) (by norm_num) ?_ ?_ ?_ (h₀ x)
    · intro y hy
      exact (norm_sub_le ..).trans (by linarith [ht.unit _ hx,ht.unit _ hy])
    · exact fun _ _ => Shade.toll_nonneg (by positivity)
        ((ht.tiny.trans_le hr).trans_le (le_max_left ..))
    intro y hy
    have h₁ := hv.trans_le (le_max_left (Z^165)⁻¹ ‖y-x‖)
    apply le_trans _ ((toll_decay (by positivity : 0 < (F^400)⁻¹) h₁).trans_eq hF)
    exact mul_le_mul_of_nonneg_right (Shade.toll_anti (by positivity) h₁
      (max_le_max hh le_rfl)) (by positivity)
  apply (sum_le_card_nsmul P _ _ hs).trans
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht.card) (by positivity)).trans_eq (by ring)

def free (P : Finset ℂ) (v F : ℝ) (p : Segment) :=
  ¬ Shade.Thick P (128*v) (F^400)⁻¹ p

theorem Traffic.unfree (ht : Traffic P n Z F) (q : Quota n b F) (hz : F^400 ≤ Z) :
    ((P.offDiag.filter fun p => ¬free P (Z^100)⁻¹ F p).card:ℝ) ≤ (n:ℝ)^2/b := by
  have hf := ht.Fpos
  have hb := q.pos
  have hn := ht.npos
  have hv := ht.tiny
  have ha : 128*(Z^100)⁻¹ ≤ (F^400)⁻¹ := by
    have := ht.pos
    field_simp
    calc
      _ ≤ Z*Z := by
        have he : 128 ≤ Z := by linarith [q.ratio,q.big,ht.large]
        gcongr
      _ ≤ _ := by rw [← sq]; exact ht.powbig (by decide)
  have ha' := ha.trans (inv_le_one_of_one_le₀ (one_le_pow₀ q.oneF))
  apply (Shade.thick_cost (S:=P.offDiag.filter fun p => ¬free P (Z^100)⁻¹ F p) (by positivity) ha' ha (fun _ h => (ht.unit _ h).trans (by norm_num))
    (fun _ h => of_not_not (mem_filter.mp h).2)).trans
  apply (mul_le_mul_of_nonneg_left (ht.shade (by linarith : (Z^100)⁻¹ ≤ 128*(Z^100)⁻¹))
    (by norm_num : (0:ℝ) ≤ 60000000)).trans
  have hl := log_scale_nonneg n
  have hh : (1920000000:ℝ) ≤ F^17 :=
    (show (1920000000:ℝ) ≤ 100^5 by norm_num).trans
      ((pow_le_pow_left₀ (by norm_num) ht.wide _).trans (pow_le_pow_right₀ q.oneF (by decide)))
  apply le_trans (b:=60000000*(32*F*n^2*F*(F^20)⁻¹))
  · have := ht.logs; gcongr
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) hb q.ratio)
  field_simp
  linarith

theorem Cluster.free_sample (ht : Cluster P n Z F m) (q : Quota n b F) (hz : F^400 ≤ Z)
    (hf : Few P n b) (hs : Dense P n b 16) :
    ∃ i j g A, Sample P n Z F m i j g A ∧ ∀ z ∈ A, free P (Z^100)⁻¹ F z.1 := by
  let S := P.offDiag.filter (free P (Z^100)⁻¹ F)
  have hh : (n:ℝ)^2/b ≤ S.card := by
    have hb := q.pos
    have hn := q.npos
    have h₁ : (P.card:ℝ) ≤ (n:ℝ)^2/b := by
      apply (Nat.cast_le.mpr ht.card).trans
      field_simp
      simpa using q.powN (j:=1) (by decide)
    have h₂ : (P.card:ℝ)^2 = P.card + (S.card:ℝ) +
        ((P.offDiag.filter fun p => ¬free P (Z^100)⁻¹ F p).card:ℝ) := by
      have he := card_filter_add_card_filter_not (s:=P.offDiag) (free P (Z^100)⁻¹ F)
      have hi := congrArg card (diag_union_offDiag P)
      rw [card_union_of_disjoint (disjoint_diag_offDiag _),diag_card,card_product] at hi
      exact_mod_cast (show P.card^2 = P.card + S.card +
        (P.offDiag.filter fun p => ¬free P (Z^100)⁻¹ F p).card by rw [sq,add_assoc]; exact hi.symm.trans (congrArg (P.card+·) he.symm))
    have h₃ : 16*((n:ℝ)^2/b) ≤ (P.card:ℝ)^2 := by
      rw [← mul_div_assoc,div_le_iff₀ hb,mul_comm _ (b:ℝ)]; exact hs
    linarith [ht.unfree q hz,show 0 ≤ (n:ℝ)^2/b by positivity]
  obtain ⟨i,j,g,A,hA,h⟩ := ht.sample q hz hf ((filter_subset ..).trans
    (show P.offDiag ⊆ P ×ˢ P by rw [← product_sdiff_diag]; exact sdiff_subset)) hh
  exact ⟨i,j,g,A,hA,fun _ hz => (mem_filter.mp (h _ hz)).2⟩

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

theorem res_change {a b : ℂ} (hi : ‖a-b‖ ≤ v) (hx : ‖x‖ ≤ 2) (hv : 0 < v) :
    ‖residual t a x‖ ≤ ‖residual t b x‖ + 2*v := by
  rw [show residual t a x = residual t b x + (a-b)*twist t x by unfold residual; ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,twist_norm]
  exact add_le_add le_rfl ((mul_le_mul hi hx (norm_nonneg _) hv.le).trans_eq (mul_comm ..))

theorem residual_tube (H : SwapAt true g p) (hv : 0 < v)
    (hr : ‖residual true g.u (x-p.1)‖ ≤ 10*v) : Shade.Tube p x (128*v/8) := by
  have hu : g.u*conj (vec p) = -vec p := H.reverse
  let z := x - p.1
  have he : residual true g.u z * conj (vec p) =
      z*conj (vec p) - conj z * vec p := by
    change (g.u * conj z + z)*_ = _
    linear_combination conj z * hu
  have hw := congrArg norm he
  rw [norm_mul,Complex.norm_conj,Shade.wedge_norm] at hw
  unfold Shade.Tube
  change |Shade.wedge (vec p) z| ≤ _
  have hl : ‖residual true g.u z‖ ≤ 10*v := hr
  linarith [mul_le_mul_of_nonneg_right hl (norm_nonneg (vec p)),
    mul_nonneg hv.le (norm_nonneg (vec p))]

def endpt (e : Bool) (p : Segment) := if e then p.2 else p.1
def idAt (v : ℝ) (e : Bool) (z : Comparison) := label v (endpt e z.1)
def factor (v : ℝ) (t : Bool) : ℝ := if t then v else 1

theorem endpt_mem {e : Bool} (hz : z ∈ All P) : endpt e z.1 ∈ P := by
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (mem_comparisons.mp hz).1
  cases e
  · exact hx
  exact hy

theorem SwapAt.other (H : SwapAt t g p) (e : Bool) :
    send t g (endpt e p) = endpt (!e) p := by
  cases e
  · exact H.left
  exact H.right

theorem SwapAt.end_eq (H : SwapAt t g p) (e : Bool) :
    residual t g.u (x-endpt e p) = residual t g.u (x-p.1) := by
  cases e
  · rfl
  change residual t g.u (x-p.2) = _
  rw [show x-p.2 = (x-p.1)-vec p by rw [vec]; ring,residual_add,H.res,sub_zero]

theorem axis_strip {q : Segment} (H : SwapAt true g p) (H' : SwapAt true h q)
    (hv : 0 < v) (ha : arc v g.u = arc v h.u) (e : Bool)
    (hd : ‖vec q‖ ≤ 2) (h₁ : label v (endpt e p) = label v (endpt e q))
    (h₂ : label v x = label v (endpt (!e) q)) :
    Shade.Tube p x (128*v/8) := by
  let y := endpt (!e) q - endpt e q
  have hy : ‖y‖ ≤ 2 := by
    cases e
    · exact hd
    exact (norm_sub_rev q.1 q.2).le.trans hd
  have he : residual true h.u y = 0 := by
    rw [show y = send true h (endpt e q) - endpt e q by rw [H'.other]]
    exact H'.res_any _
  have ht := res_change (t:=true) (arc_diam hv H.unit H'.unit ha) hy hv
  rw [he,norm_zero] at ht
  have hb : ‖x-endpt e p-y‖ ≤ 4*v := by
    rw [show x-endpt e p-y = (x-endpt (!e) q)-(endpt e p-endpt e q) by unfold y; ring]
    exact (norm_sub_le ..).trans (by linarith [label_diam hv h₁,label_diam hv h₂])
  apply residual_tube H hv
  rw [← H.end_eq e]
  linarith [residual_lip H.unit true (x-endpt e p) y]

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

def hue (i j : Bool) (g : Motion) (v : ℝ) (z : Comparison) :=
  arc v (switcher i j g z).u

structure Scene (P : Finset ℂ) (n : ℕ) (Z F m : ℝ) (i j : Bool) (g : Motion)
    (A : Finset Comparison) : Prop extends Sample P n Z F m i j g A where
  cluster : Cluster P n Z F m
  scale : F^400 ≤ Z
  clear : ∀ z ∈ A, free P (Z^100)⁻¹ F z.1

theorem factor_pos (hv : 0 < v) (i : Bool) : 0 < factor v i := by
  cases i <;> simp [factor,hv]

namespace Scene

variable (H : Scene P n Z F m i j g A)
include H

theorem id_mem (e : Bool) (hz : z ∈ A) : idAt (Z^100)⁻¹ e z ∈ labels P (Z^100)⁻¹ :=
  mem_image_of_mem _ (endpt_mem (H.good hz))

theorem id_eq (hz : z ∈ A) (hw : z' ∈ A)
    (he : idAt (Z^100)⁻¹ e z = idAt (Z^100)⁻¹ e z')
    (he' : idAt (Z^100)⁻¹ (!e) z = idAt (Z^100)⁻¹ (!e) z') : z = z' := by
  apply H.inj hz hw
  cases e
  · exact Prod.ext he he'
  exact Prod.ext he' he

theorem hue_count :
    ((A.image (hue i j g (Z^100)⁻¹)).card:ℝ) ≤ 44/factor (Z^100)⁻¹ (i ^^ j) := by
  let v := (Z^100)⁻¹
  have hv : 0 < v := H.cluster.tiny
  by_cases he : (i ^^ j) = true
  · rw [factor,if_pos he]
    apply (arc_size _ hv (by positivity : 0 ≤ 2/v) ?_).trans
    · change 16*(2/v)+12 ≤ 44/v
      field_simp
      linarith [show v ≤ 1 from H.cluster.disk]
    intro z hz y hy
    rw [div_mul_cancel₀ _ hv.ne']
    exact (norm_sub_le ..).trans (by rw [(H.swap hz).unit,(H.swap hy).unit]; norm_num)
  rw [factor,if_neg he]
  have ht := Bool.eq_false_iff.mpr he
  have hs : A.image (hue i j g v) ⊆ {arc v (-1)} := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    rw [mem_singleton,hue,(H.swap hz).direct ht]
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  norm_num

theorem degree (hd : D ⊆ A)
    (hs : ∀ z ∈ D, ∀ w ∈ D, hue i j g (Z^100)⁻¹ z = hue i j g (Z^100)⁻¹ w)
    (ha : ∀ z ∈ D, ∀ w ∈ D, idAt (Z^100)⁻¹ e z = idAt (Z^100)⁻¹ e w) :
    (D.card:ℝ) ≤ factor (Z^100)⁻¹ (i ^^ j)*m*F^450 := by
  let v := (Z^100)⁻¹
  let T := D.image (idAt v (!e))
  have ht := H.cluster
  have hf := ht.Fpos
  have hn := ht.npos
  have hm := one_pos.trans_le ht.min
  have hv : 0 < v := ht.tiny
  have hc : T.card = D.card := card_image_iff.mpr fun z hz w hw =>
    H.id_eq (hd hz) (hd hw) (ha z hz w hw)
  have he : T ⊆ labels P v := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact H.id_mem _ (hd hz)
  rw [← hc]
  by_cases hi : (i ^^ j) = true
  case neg =>
    rw [factor,if_neg hi,one_mul]
    apply (Nat.cast_le.mpr (card_le_card he)).trans
    apply ht.label_cap.trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [ht.wide]) (by decide)) hm.le
  rw [factor,if_pos hi]
  obtain he'|⟨z,hz⟩ := D.eq_empty_or_nonempty
  · simp only [T,he',image_empty,card_empty,Nat.cast_zero]; positivity
  have hh (x) (hx : x ∈ P) (ha' : label v x ∈ T) :
      x ∈ P.filter fun x => Shade.Tube z.1 x (128*v/8) := by
    obtain ⟨w,hw,he⟩ := mem_image.mp ha'
    have h₁ := H.swap (hd hz)
    have h₂ := H.swap (hd hw)
    rw [hi] at h₁ h₂
    have h₃ : ‖vec w.1‖ ≤ 2 := by
      rw [norm_vec]
      obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (mem_comparisons.mp (H.good (hd hw))).1
      exact seg_short ht.unit (mem_product.mpr ⟨hx,hy⟩)
    exact mem_filter.mpr ⟨hx,axis_strip h₁ h₂ hv (hs _ hz _ hw) e h₃ (ha _ hz _ hw) he.symm⟩
  have hb : (F^400)⁻¹*(Shade.massStrip P z.1 (128*v/8):ℝ) ≤ P.card*(4*(128*v)) :=
    le_of_not_ge (fun hl => H.clear _ (hd hz)
      ⟨(mem_comparisons.mp (H.good (hd hz))).1,hl⟩)
  have hu := ht.lift_labels he hh
  have h₄ : (F^400)⁻¹*(T.card*(n/(m*F^48):ℝ)) ≤ n*(4*(128*v)) :=
    (mul_le_mul_of_nonneg_left hu (by positivity)).trans
      (hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht.card) (by positivity)))
  change (T.card:ℝ) ≤ v*m*F^450
  have hp : 512 ≤ F^2 := by nlinarith [ht.wide]
  field_simp at h₄
  apply le_trans h₄
  field_simp
  linarith only [hp]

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

section Generic

variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
  {T : Finset α} {f : α → β} {d M : ℝ}

def atKey (T : Finset α) (f : α → β) (a : β) := T.filter fun x => f x = a
def frequent (T : Finset α) (f : α → β) (d : ℝ) :=
  T.filter fun x => d ≤ ((atKey T f (f x)).card:ℝ)

theorem frequent_sub (T : Finset α) (f : α → β) (d : ℝ) : frequent T f d ⊆ T :=
  filter_subset ..

theorem frequent_mono {U : Finset α} (hu : U ⊆ T) : frequent U f d ⊆ frequent T f d := by
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hu hx,he.trans (Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ hu)))⟩

theorem frequent_card (T : Finset α) (f : α → β) (hd : 0 ≤ d) :
    (T.card:ℝ) ≤ (frequent T f d).card + (T.image f).card*d := by
  let S := frequent T f d
  let B := T \ S
  have hh : (B.card:ℝ) ≤ (T.image f).card*d := by
    have h : B ⊆ T := sdiff_subset
    apply occupancy (Nat.cast_le.mpr (card_le_card (image_mono f h))) hd
    intro x hx
    have ht : ((atKey T f (f x)).card:ℝ) ≤ d :=
      le_of_not_ge fun he => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨h hx,he⟩)
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))).trans ht
  have he : (T.card:ℝ) ≤ (B.card:ℝ)+S.card :=
    by exact_mod_cast (card_le_card_sdiff_add_card (s:=T) (t:=S))
  exact he.trans ((add_le_add hh le_rfl).trans_eq (add_comm ..))

theorem count_popular {U : Finset β} (h : ∀ y ∈ U, d ≤ ((atKey T f y).card:ℝ)) :
    U.card*d ≤ (T.card:ℝ) := by
  let S := T.filter fun x => f x ∈ U
  have hs : ∀ x ∈ S, f x ∈ U := fun x hx => (mem_filter.mp hx).2
  rw [← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum h).trans
  apply le_trans _ (Nat.cast_le.mpr (card_le_card (show S ⊆ T from filter_subset ..)))
  rw [card_eq_sum_card_fiberwise hs,Nat.cast_sum]
  exact sum_le_sum fun a ha => Nat.cast_le.mpr (card_le_card fun x hx =>
    mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.symm ▸ ha⟩,
      (mem_filter.mp hx).2⟩)

theorem count_by {I : Finset β} (h : ∀ x ∈ T, f x ∈ I) (hi : (I.card:ℝ) ≤ d)
    (hm : 0 ≤ M)
    (ht : ∀ B ⊆ T, (∀ x ∈ B, ∀ y ∈ B, f x = f y) → (B.card:ℝ) ≤ M) :
    (T.card:ℝ) ≤ d*M := by
  have he : T.image f ⊆ I := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact h x hx
  exact occupancy ((Nat.cast_le.mpr (card_le_card he)).trans hi) hm fun x _ =>
    ht _ (filter_subset ..) (fun _ ha _ hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

theorem image_by (g : α → γ) (h : ((T.image f).card:ℝ) ≤ d) (hm : 0 ≤ M)
    (ht : ∀ B ⊆ T, (∀ x ∈ B, ∀ y ∈ B, f x = f y) → ((B.image g).card:ℝ) ≤ M) :
    ((T.image g).card:ℝ) ≤ d*M := by
  obtain ⟨U,hu,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn (f:=g) (T : Set α) (T.image g)
    (fun _ h => by simpa using h)
  rw [← he,card_image_iff.mpr hi]
  refine count_by (f:=f) (fun x hx => mem_image_of_mem _ (hu hx)) h hm fun B hb hs => ?_
  rw [← card_image_iff.mpr (hi.mono hb)]
  exact ht _ (fun _ h => hu (hb h)) hs

end Generic

theorem Scene.single (H : Scene P n Z F m i j g A) (hd : D ⊆ A)
    (hs : ∀ z ∈ D, ∀ w ∈ D, stamp i j g (Z^100)⁻¹ z = stamp i j g (Z^100)⁻¹ w)
    (ha : ∀ z ∈ D, ∀ w ∈ D, idAt (Z^100)⁻¹ e z = idAt (Z^100)⁻¹ e w) :
    (D.card:ℝ) ≤ 169 := by
  let v := (Z^100)⁻¹
  have hv := H.cluster.tiny
  have hin : Set.InjOn (idAt v (!e)) D := fun _ hz _ hw =>
    H.id_eq (hd hz) (hd hw) (ha _ hz _ hw)
  rw [← card_image_iff.mpr hin]
  apply (cells_few (T:=D) (m:=5) (fun z => endpt (!e) z.1) hv ?_).trans (by norm_num)
  intro z hz w hw
  have h₁ := H.swap (hd hz)
  have h₂ := H.swap (hd hw)
  have ht := tag_near (i ^^ j) hv h₁.unit h₂.unit
    (H.cluster.unit _ (endpt_mem (e:=e) (H.good (hd hz)))) (hs _ hz _ hw)
  rw [h₁.other] at ht
  have he := send_dist (i ^^ j) h₂.unit (endpt e z.1) (endpt e w.1)
  rw [dist_eq_norm,dist_eq_norm,h₂.other] at he
  norm_num
  exact (norm_sub_le_norm_sub_add_norm_sub _ (send (i ^^ j) (switcher i j g w) (endpt e z.1))
    _).trans (by linarith [label_diam hv (ha _ hz _ hw)])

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

abbrev Stamp := Arc × Label
def live (i j : Bool) (g : Motion) (v F m : ℝ) (A : Finset Comparison) :=
  frequent A (stamp i j g v) (m/F^1000)

namespace Scene
variable (H : Scene P n Z F m i j g A)
include H

theorem live_size :
    m^2/F^126 ≤ ((live i j g (Z^100)⁻¹ F m A).card:ℝ) := by
  have ht := H.cluster
  have hm := one_pos.trans_le ht.min
  have hf := ht.Fpos
  have h₀ := frequent_card A (stamp i j g (Z^100)⁻¹) (by positivity : 0 ≤ m/F^1000)
  have h₁ := H.stamps ht H.scale
  have h₂ : m*F^800*(m/F^1000) ≤ m^2/F^126 := by
    field_simp
    exact one_le_pow₀ (by linarith [ht.wide])
  have h₃ : 2*(m^2/F^126) ≤ m^2/F^125 := by field_simp; linarith [ht.wide]
  unfold live
  linarith only [h₀,H.many,h₂,h₃,mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ m/F^1000 by positivity)]

theorem per_hue (hd : D ⊆ live i j g (Z^100)⁻¹ F m A)
    (hs : ∀ z ∈ D, ∀ w ∈ D, hue i j g (Z^100)⁻¹ z = hue i j g (Z^100)⁻¹ w) :
    ((D.image (stamp i j g (Z^100)⁻¹)).card:ℝ) ≤ factor (Z^100)⁻¹ (i ^^ j)*m*F^1500 := by
  let v := (Z^100)⁻¹
  let f := stamp i j g v
  let U := D.image f
  let T := A.filter (fun z => f z ∈ U)
  have he : T ⊆ A := filter_subset ..
  have ht := H.cluster
  have hm := one_pos.trans_le ht.min
  have hf := ht.Fpos
  have hv := factor_pos ht.tiny (i ^^ j)
  have hh (z w) (hz : z ∈ T) (hw : w ∈ T) : hue i j g v z = hue i j g v w := by
    obtain ⟨z',hz',ez⟩ := mem_image.mp (mem_filter.mp hz).2
    obtain ⟨w',hw',ew⟩ := mem_image.mp (mem_filter.mp hw).2
    exact (congrArg Prod.fst ez).symm.trans ((hs _ hz' _ hw').trans (congrArg Prod.fst ew))
  have hc : (T.card:ℝ) ≤ m*F^48*(factor v (i ^^ j)*m*F^450) := by
    apply count_by (f:=idAt v false) (fun _ hz => H.id_mem _ (he hz)) ht.label_cap
      (by change 0 ≤ factor (Z^100)⁻¹ (i ^^ j)*m*F^450; positivity)
    intro B hB h
    exact H.degree (hB.trans he) (fun _ hz _ hw => hh _ _ (hB hz) (hB hw)) h
  have h₁ : U.card*(m/F^1000) ≤ (T.card:ℝ) := by
    apply count_popular (f:=f)
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    apply (mem_filter.mp (hd hz)).2.trans
    apply Nat.cast_le.mpr
    apply card_le_card
    intro w hw
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    have h₀ : f w ∈ U := mem_image.mpr ⟨z,hz,he.symm⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hw,h₀⟩,he⟩
  apply le_of_mul_le_mul_right _ (show 0 < m/F^1000 by positivity)
  apply (h₁.trans hc).trans
  have hv' : 0 < factor v (i ^^ j) := hv
  change _ ≤ factor v (i ^^ j)*m*F^1500*(m/F^1000)
  field_simp
  exact one_le_pow₀ (by linarith [ht.wide])

end Scene

end Erdos89.Spatial

end
