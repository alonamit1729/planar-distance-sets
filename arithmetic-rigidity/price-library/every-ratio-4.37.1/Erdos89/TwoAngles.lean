module

public import Erdos89.LumpCover

@[expose] public section

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

theorem Traffic.reach_size (ht : Traffic P n Z F) (hu : F ≤ u) (hZ : u ≤ Z)
    (i : Bool) (g : Motion) :
    Real.sqrt (reach i P (u^10)⁻¹ g).card ≤ n/u^4 := by
  have hf := ht.Fpos
  have hu₀ := ht.Fpos.trans_le hu
  have hu₁ := (show (1:ℝ) ≤ 100 by norm_num).trans (ht.wide.trans hu)
  have hh : 8*F ≤ u^2 := by nlinarith [ht.wide]
  have hh' : 8 ≤ u^10 := by
    apply le_trans _ (pow_le_pow_right₀ hu₁ (show 1 ≤ 10 by decide))
    rw [pow_one]; linarith [ht.wide]
  let r := 8*(u^10)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := by unfold r; rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]; simpa
  have h₀ : (Z^100)⁻¹ ≤ r := by
    apply le_trans (b:=(u^10)⁻¹)
    · exact one_div_le_one_div_of_le (by positivity) (by
        apply le_trans _ (ht.powbig (show 10 ≤ 100 by decide)); gcongr)
        |>.trans_eq (one_div _) |>.trans' (le_of_eq (one_div _).symm)
    · unfold r; linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ n * ((n:ℝ)*F*r) := by
      apply count_by (f:=Prod.fst) (I:=P) (fun _ hp =>
        (mem_product.mp (mem_filter.mp hp).1).1) (Nat.cast_le.mpr ht.card) (by positivity)
      intro B hB he
      obtain h|⟨p,hp⟩ := B.eq_empty_or_nonempty
      · rw [h,card_empty,Nat.cast_zero]; positivity
      have hi : Set.InjOn Prod.snd (B : Set Segment) := fun _ hx _ hy e =>
        Prod.ext (he _ hx _ hy) e
      have hs : B.image Prod.snd ⊆ disk P (send i g p.1) r := by
        intro y hy
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
        obtain ⟨ha',hf⟩ := mem_filter.mp (hB ha)
        rw [he _ ha _ hp] at hf
        exact mem_filter.mpr ⟨(mem_product.mp ha').2,by rw [norm_sub_rev]; exact hf⟩
      rw [← card_image_iff.mpr hi]
      refine (Nat.cast_le.mpr (card_le_card hs)).trans ((ht.spread _ r h₀).trans ?_)
      apply mul_le_mul_of_nonneg_left _ (by have := ht.Fpos; positivity)
      simpa using Real.rpow_le_rpow_of_exponent_ge hr hr' (show (1:ℝ) ≤ 1.75 by norm_num)
    _ ≤ _ := by
      unfold r
      calc
        _ = ((n:ℝ)^2/u^10)*(8*F) := by ring
        _ ≤ ((n:ℝ)^2/u^10)*u^2 := by gcongr
        _ = _ := by field_simp

theorem Separated.reach_sum (hG : Separated v G) (hp : ∀ x ∈ P, ‖x‖ ≤ 1)
    (hn : P.card ≤ n) (i : Bool)
    (ha : ((G.image fun g => arc v g.u).card:ℝ) ≤ u^2) :
    ∑ g ∈ G, ((reach i P v g).card:ℝ) ≤ 1369*u^2*n^2 := by
  unfold reach
  rw [swap_counts]
  apply le_trans (b:=∑ _ ∈ P ×ˢ P, u^2 * 1369)
  · apply sum_le_sum
    intro p h
    refine count_by (f:=fun g => arc v g.u)
      (fun g hg => mem_image_of_mem (fun g : Motion => arc v g.u) (mem_filter.mp hg).1) ha (by norm_num) ?_
    intro B hB he
    have hs := hG.mono (hB.trans (filter_subset ..))
    have hi : Set.InjOn (fun g : Motion => label v g.v) B := fun _ hx _ hy e =>
      hs.sep hx hy (Prod.ext (he _ hx _ hy) e)
    rw [← card_image_iff.mpr hi]
    exact hs.translations (hp _ (mem_product.mp h).1) he (fun _ hx => (mem_filter.mp (hB hx)).2)
  · rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
    have hh : (P.card:ℝ) ≤ n := by exact_mod_cast hn
    calc
      _ ≤ (n:ℝ)*n*(u^2*1369) := by gcongr
      _ = _ := by ring

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

theorem ScaleOK.angle_product (ht : ScaleOK n Z F) (hZ : u ≤ Z) (hu : 0 < u) :
    2*(n:ℝ)/((n:ℝ)/Z^96) ≤ 2*(n/u^4) := by
  have hn := ht.npos
  have hz := ht.pos
  calc
    _ = 2*Z^96 := by field_simp
    _ ≤ _ := by
      rw [mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2),le_div_iff₀ (by positivity)]
      exact le_trans (by gcongr : Z^96*u^4 ≤ Z^96*Z^4) (by
        rw [← pow_add]; exact ht.powN (by decide))

theorem ScaleOK.angle_logs (ht : ScaleOK n Z F) (hu : F ≤ u) :
    1 + log (n/u^4) - log (n/Z^96) ≤ 4*L n := by
  have hz := ht.pos
  have hn := ht.npos
  have hu₀ := ht.Fpos.trans_le hu
  have h₁ : 1 ≤ u := by linarith [ht.wide]
  have hl : n/u^4 ≤ n := div_le_self (Nat.cast_nonneg _) (one_le_pow₀ h₁)
  have hm : 1 ≤ (n:ℝ)/Z^96 := le_trans (by linarith [ht.min_mass]) ht.good_mass
  have hk : 1/2 ≤ L n := log_scale (by
    simpa using ht.powN (j:=0) (by decide))
  have hl' : log n ≤ L n := Real.log_le_log hn (show (n:ℝ) ≤ 2*n by linarith)
  linarith [Real.log_le_log (by positivity) hl,Real.log_nonneg hm]

theorem Traffic.angle_band (ht : Traffic P n Z F) (hc : SparseCount C) (hc' : 0 ≤ C)
    (hu : F ≤ u) (hZ : u ≤ Z)
    (hs : ∀ g ∈ G, ‖g.u‖ = 1 ∧ n/Z^96 ≤ mass i P g ∧ mass i P g ≤ n/u^4)
    (hh : h ∈ G) (he : ∀ g ∈ G, tag (u^10)⁻¹ g = tag (u^10)⁻¹ h) :
    ∑ g ∈ G, mass i P g ^ 2 ≤
      128*C*L n*(n/u^4) * ((reach i P (u^10)⁻¹ h).card:ℝ) := by
  have hu₀ := ht.Fpos.trans_le hu
  have hv : 0 < (u^10)⁻¹ := by positivity
  let E := reach i P (u^10)⁻¹ h
  let Q := E.image (flipX i)
  have hQ : Q ⊆ pool i P ×ˢ pool i P := cluster_sub i (filter_subset ..)
  have hs' (g) (hg : g ∈ G) : pop Q g = mass i P g := by
    apply cluster_pop (filter_subset ..)
    intro x hx
    have hm := mem_filter.mp hx
    exact reach_exact hv (hs g hg).1 (hs h hh).1 ht.unit (he g hg) hm.1 hm.2 rfl rfl
  have h₁ := (hs h hh).2.1.trans (hs h hh).2.2
  have hb := (hc.band hc' hQ (fun g hg => (hs g hg).1) (ht.min_mass.trans ht.good_mass)
    h₁ (fun g hg => by rw [hs' g hg]; exact (hs g hg).2)).1
  rw [sum_congr rfl (g:=fun g => mass i P g ^ 2) (fun g hg => by rw [hs' g hg])] at hb
  have hq : Q.card = E.card := card_image_of_injective _ (flip_inj i)
  rw [hq] at hb
  apply hb.trans
  have hl := log_scale_nonneg n
  have hp : ((pool i P).card:ℝ) ≤ 2*n := by
    exact_mod_cast (pool_size i P).trans (Nat.mul_le_mul_left 2 ht.card)
  have hz := ht.pos
  have hn := ht.npos
  have hw : 0 ≤ 1 + log (n/u^4) - log (n/Z^96) := by
    linarith [Real.log_le_log (by positivity) h₁]
  calc
    _ ≤ 8*(C*(n/u^4 + 2*(n/u^4) + n/u^4)*E.card)*(4*L n) := by
      apply mul_le_mul _ (ht.angle_logs hu) hw (by positivity)
      have hsq : Real.sqrt E.card ≤ n/u^4 := ht.reach_size hu hZ i h
      have hh' := ht.angle_product hZ hu₀
      gcongr
      exact le_trans (by gcongr) hh'
    _ = _ := by change _ = _ * (E.card:ℝ); ring

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

theorem Traffic.high_angle (ht : Traffic P n Z F) (q : Quota n b F)
    (hc : SparseCount C) (hc' : 0 ≤ C) (hcb : C ≤ b)
    (hu : F ≤ u) (hZ : u ≤ Z) (hl : log u ≤ b)
    (hs : ∀ g ∈ G, ‖g.u‖ = 1 ∧ n/u^4 ≤ mass i P g) :
    ∑ g ∈ G, mass i P g ^ 2 ≤ 160*b^2*n^3 := by
  let E := P ×ˢ P
  let Q := E.image (flipX i)
  have hQ : Q ⊆ pool i P ×ˢ pool i P := cluster_sub i Subset.rfl
  have hs' (g) : pop Q g = mass i P g := cluster_pop Subset.rfl
    (fun _ hx => mem_product.mpr (mem_filter.mp hx))
  have hu₀ := ht.Fpos.trans_le hu
  have hu₁ : 1 ≤ u := by linarith [ht.wide]
  have hn := ht.npos
  have hz := ht.pos
  have h₁ : n/u^4 ≤ n := div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hu₁)
  have h₂ : 2 ≤ n/u^4 := by
    apply (ht.min_mass.trans ht.good_mass).trans
    apply div_le_div_of_nonneg_left hn.le (by positivity)
    exact le_trans (by gcongr) (ht.powbig (show 4 ≤ 96 by decide))
  have hp : (P.card:ℝ) ≤ n := by exact_mod_cast ht.card
  have hb := (hc.band hc' hQ (fun g hg => (hs g hg).1) h₂ h₁
    (fun g hg => by rw [hs']; exact ⟨(hs g hg).2,(mass_ub ..).trans hp⟩)).1
  rw [sum_congr rfl (g:=fun g => mass i P g ^ 2) (fun g _ => by rw [hs'])] at hb
  apply hb.trans
  have hp' : ((pool i P).card:ℝ) ≤ 2*n := by
    exact_mod_cast (pool_size i P).trans (Nat.mul_le_mul_left 2 ht.card)
  have hw : 0 ≤ 1 + log n - log (n/u^4) := by
    linarith [Real.log_le_log (by positivity) h₁]
  have hw' : 1 + log n - log (n/u^4) ≤ 5*b := by
    rw [log_div hn.ne' (by positivity),log_pow]
    norm_num
    linarith [q.one]
  have hq : (Q.card:ℝ) ≤ (n:ℝ)^2 := by
    rw [show Q.card = E.card from card_image_of_injective _ (flip_inj i),card_product,Nat.cast_mul,← sq]
    gcongr
  have hsqrt := Real.sqrt_le_iff.mpr ⟨hn.le,hq⟩
  have hlow : ((pool i P).card:ℝ)/(n/u^4) ≤ 2*n := by
    apply le_trans _ hp'
    exact div_le_self (by positivity) (by linarith)
  calc
    _ ≤ 8*((b:ℝ)*(n+2*n+(n:ℝ))*(n:ℝ)^2)*(5*b) := by
      apply mul_le_mul _ hw' hw (by positivity)
      gcongr
    _ = _ := by ring

theorem Traffic.few_angles (ht : Traffic P n Z F) (q : Quota n b F)
    (hu : F ≤ u) (hZ : u ≤ Z) (hl : log u ≤ b)
    (hs : ∀ g ∈ G, ‖g.u‖ = 1 ∧ n/Z^96 ≤ mass i P g)
    (ha : ((G.image fun g => arc (u^10)⁻¹ g.u).card:ℝ) ≤ u^2) :
    ∑ g ∈ G, mass i P g ^ 2 ≤ 200000*b^2*n^3 := by
  obtain ⟨C,h₁,hc,hcb,_⟩ := q.sparse
  have hc' : 0 ≤ C := by linarith
  have hu₀ := ht.Fpos.trans_le hu
  have hn := ht.npos
  have hb := q.pos
  rw [← sum_filter_add_sum_filter_not G (fun g => n/u^4 ≤ mass i P g)]
  apply le_trans (b:=160*b^2*(n:ℝ)^3 + 180000*b^2*(n:ℝ)^3)
  case a =>
    apply add_le_add
    · exact ht.high_angle q hc hc' hcb hu hZ hl
        (fun g hg => ⟨(hs g (mem_filter.mp hg).1).1,(mem_filter.mp hg).2⟩)
    let T := G.filter fun g => ¬n/u^4 ≤ mass i P g
    let v := (u^10)⁻¹
    obtain ⟨R,hr,hi,he⟩ := sum_reps T (tag v) (fun g => mass i P g^2)
    have hR := hr.trans (filter_subset ..)
    have hsep : Separated v R := ⟨by unfold v; positivity,fun g h => (hs g (hR h)).1,hi⟩
    have hm : ((R.image fun g => arc v g.u).card:ℝ) ≤ u^2 :=
      (Nat.cast_le.mpr (card_le_card (image_mono _ hR))).trans ha
    have hl' := log_scale_nonneg n
    rw [he]
    calc
      _ ≤ ∑ h ∈ R, 128*C*L n*(n/u^4)*((reach i P v h).card:ℝ) := by
        apply sum_le_sum
        intro h hh
        refine ht.angle_band hc hc' hu hZ ?_ (mem_filter.mpr ⟨hr hh,rfl⟩) ?_
        · intro g hg
          obtain ⟨hg',hlt⟩ := mem_filter.mp (mem_filter.mp hg).1
          exact ⟨(hs g hg').1,(hs g hg').2,le_of_not_ge hlt⟩
        · exact fun _ hg => (mem_filter.mp hg).2
      _ ≤ 128*C*L n*(n/u^4)*(1369*u^2*n^2) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hsep.reach_sum ht.unit ht.card i hm) (by positivity)
      _ = 175232*C*(L n/u^2)*n^3 := by field_simp; ring
      _ ≤ 180000*(b:ℝ)*(b:ℝ)*n^3 := by
        have h₀ : 1 ≤ u := by linarith [ht.wide]
        have hw : L n/u^2 ≤ b := by
          apply le_trans _ q.one
          rw [div_le_iff₀ (by positivity),one_mul]
          exact ht.logs.trans (hu.trans (by nlinarith))
        gcongr; norm_num
      _ = _ := by ring
  linarith only [show 0 ≤ (b:ℝ)^2*n^3 by positivity]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

def matched (P : Finset ℂ) (v : ℝ) (i : Bool) (g : Motion) (X Y : Finset Label) :=
  X.filter fun a => ∃ x ∈ P, label v x = a ∧ label v (send i g x) ∈ Y

theorem Covered.number_sq (hc : Covered P n b Z F m I) :
    ((I ×ˢ I).card:ℝ) ≤ F^40096 := by
  rw [card_product,Nat.cast_mul,show 40096 = 20048+20048 by decide,pow_add]
  exact mul_self_le_mul_self (by positivity) hc.number

theorem Covered.assign (hc : Covered P n b Z F m I)
    (hg : ‖g.u‖ = 1) (hb : Big i P n Z F g) :
    ∃ p ∈ I ×ˢ I, m/F^50000 ≤ (matched P (Z^100)⁻¹ i g p.1 p.2).card := by
  let v := (Z^100)⁻¹
  let D := labels (dom i P g) v
  let f := fun p : Finset Label × Finset Label => matched P v i g p.1 p.2
  have hf := hc.cluster.Fpos
  have hm := one_pos.trans_le hc.cluster.min
  have hd : D ⊆ (I ×ˢ I).biUnion f := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    obtain ⟨X,hX,ha⟩ := mem_biUnion.mp (hc.cover (mem_image_of_mem _ hx))
    obtain ⟨Y,hY,hb⟩ := mem_biUnion.mp (hc.cover (mem_image_of_mem _ hy))
    exact mem_biUnion.mpr ⟨(X,Y),mem_product.mpr ⟨hX,hY⟩,
      mem_filter.mpr ⟨ha,x,hx,rfl,hb⟩⟩
  have hl : m/F^62 ≤ (D.card:ℝ) := hc.cluster.sites hg hb
  have hd' : D.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hl))
  obtain ⟨a,ha⟩ := hd'
  obtain ⟨p,hp,-⟩ := mem_biUnion.mp (hd ha)
  refine exists_le_of_sum_le (f:=fun _ => m/F^50000) (g:=fun p => ((f p).card:ℝ))
    ⟨p,hp⟩ ?_
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum]
  apply le_trans _ (Nat.cast_le.mpr ((card_le_card hd).trans card_biUnion_le))
  apply le_trans _ hl
  apply le_trans (mul_le_mul_of_nonneg_right hc.number_sq (by positivity))
  have h₁ : 1 ≤ F := by linarith [hc.cluster.wide]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = m * F^(40096+62) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by decide)) hm.le

theorem Covered.many_angles (hc : Covered P n b Z F m I) (q : Quota n b F) (hz : F^400 ≤ Z)
    (hu : F ≤ u) (hZ : u ≤ Z) (hl : log u ≤ b) :
    ∃ i, ∃ G : Finset Motion, u^2 < ((G.image fun g : Motion => arc (u^10)⁻¹ g.u).card:ℝ) ∧
      ∀ g ∈ G, ‖g.u‖ = 1 ∧ ∃ p ∈ I ×ˢ I,
        m/F^50000 ≤ (matched P (Z^100)⁻¹ i g p.1 p.2).card := by
  have hd : (n:ℝ)^2 / b ≤ ((P ×ˢ P).card:ℝ) := by
    rw [card_product,Nat.cast_mul,← sq,div_le_iff₀ q.pos]
    have hs := hc.dense
    unfold Dense at hs
    nlinarith
  obtain ⟨A,-,ha,hp,hs⟩ := q.both hc.cluster.toTraffic hz hc.few Subset.rfl hd
  obtain ⟨i,B,hb,he,ht⟩ := some_way (fun i z => Big i P n Z F (move i z))
    (D:=A) (fun z h => (hp z h).1)
  let G := B.image (move i)
  have hg (g) (h : g ∈ G) : ‖g.u‖ = 1 ∧ Big i P n Z F g := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact ⟨unit_move i (ha (hb hz)),he _ hz⟩
  refine ⟨i,G,?_,fun g h => ⟨(hg g h).1,hc.assign (hg g h).1 (hg g h).2⟩⟩
  by_contra! h
  have hm := (compare_sum (hb.trans ha) i).trans
    (hc.cluster.few_angles q hu hZ hl (fun g h' => ⟨(hg g h').1,(hg g h').2.1.le⟩) h)
  have hx : (1000:ℝ)^3 ≤ (b:ℝ)^3 := pow_le_pow_left₀ (by norm_num) q.big _
  have hn := q.npos
  have hbp := q.pos
  have h₁ : (9000:ℝ) < (b:ℝ)^3 := by linarith
  linarith only [hs,ht,hm,mul_lt_mul_of_pos_right h₁ (by positivity : 0 < (b:ℝ)^2*n^3)]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

structure AnglePair (P : Finset ℂ) (Z F m u : ℝ) (X Y : Finset Label) (i : Bool)
    (g h : Motion) : Prop where
  left : Lump F m X
  right : Lump F m Y
  first : ‖g.u‖ = 1
  second : ‖h.u‖ = 1
  gaps : (u^10)⁻¹ ≤ ‖g.u-h.u‖ ∧ ‖g.u-h.u‖ ≤ u⁻¹
  hit : m/F^50000 ≤ (matched P (Z^100)⁻¹ i g X Y).card
  hit' : m/F^50000 ≤ (matched P (Z^100)⁻¹ i h X Y).card

theorem Covered.two_angles (hc : Covered P n b Z F m I) (q : Quota n b F)
    (hu : F^50000 ≤ u) (hZ : u ≤ Z) (hl : log u ≤ b) :
    ∃ X Y i g h, AnglePair P Z F m u X Y i g h := by
  have h₁ := q.oneF
  have hpow {j k : ℕ} (h : j ≤ k) := pow_le_pow_right₀ h₁ h
  have hf : F ≤ u := by simpa using (hpow (show 1 ≤ 50000 by decide)).trans hu
  obtain ⟨i,G,hg,hs⟩ := hc.many_angles q ((hpow (show 400 ≤ 50000 by decide)).trans
    (hu.trans hZ)) hf hZ hl
  have hu₀ := q.posF.trans_le hf
  have hunit := fun g h => (hs g h).1
  choose! p hp hx using fun g h => (hs g h).2
  let f := fun g : Motion => arc u⁻¹ g.u
  let k := fun g : Motion => arc (u^10)⁻¹ g.u
  have ha : ((G.image f).card:ℝ) ≤ 16*(2*u)+12 := by
    refine arc_size Motion.u (by positivity) (by positivity) ?_
    intro g hg h hh
    apply (norm_sub_le ..).trans
    rw [hunit _ hg,hunit _ hh,mul_assoc,mul_inv_cancel₀ hu₀.ne']
    norm_num
  by_contra! he
  apply not_le_of_gt hg
  have ht : ((G.image k).card:ℝ) ≤ (16*(2*u)+12) * (F^40096 * (16*1+12)) := by
    apply image_by k ha (by positivity)
    intro B hB h₁
    have hB' : ((B.image p).card:ℝ) ≤ F^40096 := (Nat.cast_le.mpr (card_le_card
      (image_subset_iff.mpr fun g h => hp g (hB h)))).trans hc.number_sq
    apply image_by k hB' (by norm_num)
    intro D hD h₂
    apply arc_size Motion.u (by positivity) (by norm_num)
    intro g hg' h hh'
    have h₃ := hB (hD hg')
    have h₄ := hB (hD hh')
    have hd := arc_diam (inv_pos.mpr hu₀) (hunit g h₃) (hunit h h₄)
      (h₁ _ (hD hg') _ (hD hh'))
    rw [one_mul]
    by_contra! h₅
    have h₆ := mem_product.mp (hp g h₃)
    refine he (p g).1 (p g).2 i g h
      ⟨(hc.lumps _ h₆.1).1,(hc.lumps _ h₆.2).1,hunit g h₃,hunit h h₄,
        ⟨h₅.le,hd⟩,hx g h₃,?_⟩
    rw [h₂ _ hg' _ hh']
    exact hx h h₄
  apply ht.trans
  have hF := hc.cluster.wide
  have hh : 1232 * F^40096 ≤ u := by
    calc
      _ ≤ F^2 * F^40096 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact (hpow (by decide)).trans hu
  calc
    _ ≤ (44*u) * (F^40096 * (16*1+12)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = u*(1232*F^40096) := by ring
    _ ≤ _ := by rw [sq]; gcongr


end Erdos89.Spatial

end
