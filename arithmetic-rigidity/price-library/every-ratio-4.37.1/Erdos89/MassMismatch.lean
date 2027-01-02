module

public import Erdos89.LowAndMiddle

public import Erdos89.RichLines

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

open Beck

theorem joined_le (hp : p ∈ P.offDiag) :
    P.filter (Spin.Joined p) ⊆ sectionOf P conj (Beck.join conj p) := by
  have ht := Beck.join_hits hp (conj : ℂ → ℂ)
  obtain ⟨ha,hb,_⟩ := mem_offDiag.mp ht
  let g := Beck.join conj p
  have h₁ : g.u*p.1+g.v = conj p.1 := (mem_section.mp ha).2
  have h₂ : g.u*p.2+g.v = conj p.2 := (mem_section.mp hb).2
  intro x hx
  obtain ⟨hx,t,he⟩ := mem_filter.mp hx
  have he' : x = (t:ℂ)*(p.2-p.1)+p.1 := sub_eq_iff_eq_add.mp he
  apply mem_section.mpr
  refine ⟨hx,?_⟩
  change g.u*x+g.v = conj x
  rw [he',map_add,map_mul,map_sub,Complex.conj_ofReal]
  linear_combination (1-(t:ℂ))*h₁ + t*h₂

theorem section_sq {a : ℂ} (hx : x ∈ sectionOf P conj g)
    (ha : a ∈ sectionOf P conj g) :
    g.u*(x-a)^2 = ((dist x a:ℝ):ℂ)^2 := by
  have h₁ := (mem_section.mp hx).2
  have h₂ := (mem_section.mp ha).2
  unfold act at h₁ h₂
  rw [dist_eq_norm,← Complex.ofReal_pow,Complex.sq_norm,← Complex.mul_conj,map_sub]
  linear_combination (x-a)*h₁ - (x-a)*h₂

theorem section_size (P : Finset ℂ) (g : Motion) :
    (sectionOf P conj g).card ≤ 2*distinctDistances P + 2 := by
  let T := sectionOf P conj g
  obtain he | ⟨a,ha⟩ := T.eq_empty_or_nonempty
  · exact le_trans (le_of_eq (show T.card = 0 by simp [he])) (Nat.zero_le _)
  have he : T.image (fun x => dist x a) ⊆ insert 0 (distanceSet P) := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    by_cases h : x = a
    · simp [h]
    exact mem_insert_of_mem (mem_distanceSet.mpr
      ⟨x,(mem_section.mp hx).1,a,(mem_section.mp ha).1,h,rfl⟩)
  have ht : ((T.image (fun x => dist x a)).card:ℝ) ≤ (distinctDistances P:ℝ)+1 :=
    by exact_mod_cast (card_le_card he).trans (card_insert_le ..)
  have hs : (T.card:ℝ) ≤ (distinctDistances P+1:ℝ)*2 := by
    refine occupancy ht (by norm_num) fun x hx => ?_
    have hd : T.filter (fun y => dist y a = dist x a) ⊆ {x,a+a-x} := by
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      rw [mem_insert,mem_singleton]
      by_cases hu : g.u = 0
      · apply Or.inl
        apply (starRingEnd ℂ).injective
        have h₁ := (mem_section.mp hx).2
        have h₂ := (mem_section.mp hy).2
        simp only [act,hu,zero_mul,zero_add] at h₁ h₂
        exact h₂.symm.trans h₁
      have hh : (y-a)^2 = (x-a)^2 := by
        apply mul_left_cancel₀ hu
        rw [section_sq hy ha,section_sq hx ha,he]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
      · exact Or.inl (sub_left_inj.mp h)
      exact Or.inr (by linear_combination h)
    exact_mod_cast (card_le_card hd).trans ((card_insert_le ..).trans (by simp :
      ({a+a-x}:Finset ℂ).card+1 ≤ 2))
  have : T.card ≤ (distinctDistances P+1)*2 := by exact_mod_cast hs
  exact this.trans_eq (by ring)

theorem line_saving (P : Finset ℂ) {b : ℕ} (hb : 0 < b) :
    ((P.offDiag.filter fun p => ¬ LineCap P (8*b) p).card:ℝ) ≤
      192*P.card^2/b + (2*distinctDistances P+2:ℝ)*(P.card*(b:ℝ)) := by
  obtain he | hp := P.eq_empty_or_nonempty
  · simp [he]
  have hs := rich_pairs hp hb (section_size P)
  push_cast at hs
  apply le_trans _ hs
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,(lt_of_not_ge h).le.trans (card_le_card (joined_le hp))⟩

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}

def Few (P : Finset ℂ) (n b : ℕ) := (distinctDistances P:ℝ)*b^10 ≤ n

theorem Few.sub (h : Few P n b) (he : E ⊆ P) : Few E n b :=
  le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (distinctDistances_mono he))
    (pow_nonneg (Nat.cast_nonneg _) _)) h

structure Quota (n b : ℕ) (F : ℝ) : Prop where
  big : (1000:ℝ) ≤ b
  small : (b:ℝ)^10 ≤ n
  ratio : (b:ℝ) ≤ F
  slow : log F ≤ b
  sparse : ∃ C : ℝ, 1 ≤ C ∧ SparseCount C ∧ C ≤ b ∧ (1024*credit+64)*C ≤ b
  low : ∃ M, 1 ≤ M ∧ LowCost M ∧ M ≤ b

namespace Quota

variable (q : Quota n b F)
include q

theorem one : (1:ℝ) ≤ b := by linarith [q.big]
theorem pos : 0 < (b:ℝ) := one_pos.trans_le q.one
theorem posF : 0 < F := q.pos.trans_le q.ratio
theorem oneF : 1 ≤ F := q.one.trans q.ratio
theorem powN {j : ℕ} (h : j ≤ 10) : (b:ℝ)^j ≤ n :=
  (pow_le_pow_right₀ q.one h).trans q.small
theorem npos : 0 < (n:ℝ) := lt_of_lt_of_le (pow_pos q.pos _) q.small

def remove (P : Finset ℂ) (b : ℕ) :=
  P.diag ∪ P.offDiag.filter fun p => ¬ LineCap P (8*b^2) p

theorem remove_le (hp : P.card ≤ n) (hf : Few P n b) :
    ((remove P b).card:ℝ) ≤ 200*n^2/(b:ℝ)^2 := by
  have hb := q.pos
  have hd : ((distinctDistances P:ℝ)+1)*b^4 ≤ 2*n := by
    have h₀ := (pow_le_pow_right₀ q.one (by decide : 4 ≤ 10))
    have he := (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (distinctDistances P))).trans hf
    linarith [q.powN (j:=4) (by decide)]
  have hn := q.npos
  apply (Nat.cast_le.mpr (card_union_le ..)).trans
  rw [Nat.cast_add,diag_card]
  apply (add_le_add (Nat.cast_le.mpr hp) (line_saving P
    (b:=b^2) (pow_pos (Nat.cast_pos.mp hb) _))).trans
  rw [Nat.cast_pow]
  apply le_trans (b:=(n:ℝ)+(192*n^2/(b:ℝ)^2+(2*distinctDistances P+2:ℝ)*(n*(b:ℝ)^2)))
  · gcongr
  rw [le_div_iff₀ (by positivity)]
  field_simp
  linarith [q.powN (j:=2) (by decide)]

theorem trim (hp : P.card ≤ n) (hf : Few P n b) (hs : S ⊆ P ×ˢ P)
    (hS : (n:ℝ)^2/b ≤ S.card) :
    ∃ T ⊆ S, T ⊆ P.offDiag ∧ (∀ p ∈ T, LineCap P (8*b^2) p) ∧
      (n:ℝ)^2/(2*b) ≤ T.card := by
  have hb := q.pos
  have hn := q.npos
  let T := S \ remove P b
  have hh (p) (h : p ∈ T) : p ∈ P.offDiag ∧ LineCap P (8*b^2) p := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp h
    have ho : p ∈ P.offDiag := by
      rw [← product_sdiff_diag]; exact mem_sdiff.mpr ⟨hs h,fun he => h' (mem_union_left _ he)⟩
    exact ⟨ho,of_not_not (fun he => h' (mem_union_right _ (mem_filter.mpr ⟨ho,he⟩)))⟩
  refine ⟨T,sdiff_subset,fun p h => (hh p h).1,fun p h => (hh p h).2,?_⟩
  have ht : (S.card:ℝ) ≤ T.card + ((remove P b).card:ℝ) := by
    exact_mod_cast (card_le_card_sdiff_add_card (s:=S) (t:=remove P b))
  have hl : 200*n^2/(b:ℝ)^2 ≤ (n:ℝ)^2/(2*b) := by
    field_simp; linarith [q.big]
  have hx : (n:ℝ)^2/b = 2*((n:ℝ)^2/(2*b)) := by field_simp
  linarith [q.remove_le hp hf]

end Quota

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}

theorem Quota.lots (q : Quota n b F) (hf : Few P n b) (hs : S ⊆ P.offDiag)
    (hS : (n:ℝ)^2/(2*b) ≤ S.card) :
    100*b^5*n^3 ≤ ((comparisons S lengthOf).card:ℝ) := by
  have hn := q.npos
  have hb := q.pos
  have hc : (S.card:ℝ)^2 ≤ distinctDistances P*((comparisons S lengthOf).card:ℝ) := by
    exact_mod_cast comparisons_cs (f:=lengthOf) (B:=distanceSet P)
      (fun _ h => mem_image_of_mem _ (hs h))
  have hh := (pow_le_pow_left₀ (by positivity) hS 2).trans hc
  apply le_of_mul_le_mul_left _ hn
  calc
    _ ≤ ((n:ℝ)^2/(2*b))^2*b^10 := by
      have hq : 400 ≤ (b:ℝ)^3 := by
        linarith [le_self_pow₀ q.one (by decide : (3:ℕ) ≠ 0),q.big]
      field_simp; linarith
    _ ≤ (distinctDistances P:ℝ)*((comparisons S lengthOf).card:ℝ)*b^10 :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = (distinctDistances P:ℝ)*b^10*((comparisons S lengthOf).card:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (by positivity)

theorem Quota.invalid (q : Quota n b F) (ht : Traffic P n Z F) (hz : F^400 ≤ Z)
    (ha : A ⊆ All P) (hb : ∀ z ∈ A, LineCap P (8*b^2) z.1)
    (hs : ∀ z ∈ A, ¬ Valid P n Z F z) :
    (A.card:ℝ) ≤ 20*b^4*n^3 := by
  obtain ⟨C,hC,hc,hc₁,hc₂⟩ := q.sparse
  obtain ⟨M,hM,hm,hm'⟩ := q.low
  apply (ht.invalid hc (by linarith) hz hm ha hb hs).trans
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hl := Real.log_nonneg q.oneF
  have h₁ : 8*(b:ℝ)^2+1 ≤ 9*(b:ℝ)^2 := by linarith [one_le_pow₀ (n:=2) q.one]
  have h₂ : 1+log F ≤ 2*b := by linarith [q.one,q.slow]
  calc
    _ ≤ (b:ℝ)*(9*b^2)*(2*b)+2*b := by gcongr
    _ ≤ _ := by linarith [le_self_pow₀ q.one (by decide : (4:ℕ) ≠ 0)]

def Pass (P : Finset ℂ) (n : ℕ) (Z F : ℝ) (z : Comparison) :=
  Valid P n Z F z ∧ Valid P n Z F (opposite z)

theorem Quota.both (q : Quota n b F) (ht : Traffic P n Z F) (hz : F^400 ≤ Z)
    (hf : Few P n b) (hs : S ⊆ P ×ˢ P) (hS : (n:ℝ)^2/b ≤ S.card) :
    ∃ A ⊆ comparisons S lengthOf, A ⊆ All P ∧
      (∀ z ∈ A, Pass P n Z F z) ∧ 50*b^5*n^3 ≤ (A.card:ℝ) := by
  obtain ⟨T,hts,hT,hB,hT'⟩ := q.trim ht.card hf hs hS
  let R := comparisons T lengthOf
  let I := R.filter fun z => ¬ Valid P n Z F z
  let J := R.filter fun z => ¬ Valid P n Z F (opposite z)
  let A := R.filter (Pass P n Z F)
  have hr : R ⊆ All P := comparisons_mono hT _
  have hh (z) (h : z ∈ R) := hB z.1 (mem_comparisons.mp h).1
  have hi : (I.card:ℝ) ≤ 20*b^4*n^3 :=
    q.invalid ht hz ((filter_subset ..).trans hr) (fun _ h => hh _ (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2)
  have hj : (J.card:ℝ) ≤ 20*b^4*n^3 := by
    rw [← card_image_of_injective _ opposite_injective]
    apply q.invalid ht hz
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact opposite_mem (hr (mem_filter.mp hz).1)
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact hh z (mem_filter.mp hz).1
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hz).2
  have hs' : R ⊆ A ∪ I ∪ J := by
    intro z h
    simp only [A,I,J,mem_union,mem_filter,h,true_and]
    unfold Pass
    tauto
  have he : (R.card:ℝ) ≤ (A.card:ℝ)+I.card+J.card := by
    exact_mod_cast (card_le_card hs').trans ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) _))
  refine ⟨A,(filter_subset ..).trans (comparisons_mono hts _),(filter_subset ..).trans hr,
    fun _ h => (mem_filter.mp h).2,?_⟩
  have h₀ : (b:ℝ)^4*n^3 ≤ (b:ℝ)^5*n^3 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q.one (by decide)) (by positivity)
  have h₁ : 100*b^5*n^3 ≤ (R.card:ℝ) := q.lots hf hT hT'
  linarith only [hi,hj,he,h₀,h₁,mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) b) 5)
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3)]
end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}

def foot (t : Bool) (l : Link) := if t then l.1 else l.2
def home (i t : Bool) (g : Motion) (x : ℂ) := if t then x else send i g x

theorem foot_mark (i t : Bool) (g : Motion) (v : ℝ) (x : ℂ) :
    foot t (mark i v g x) = label v (home i t g x) := by cases t <;> rfl

theorem home_dist (i t : Bool) (hg : ‖g.u‖ = 1) (x y : ℂ) :
    ‖home i t g x - home i t g y‖ = ‖x-y‖ := by
  cases t
  · simpa [dist_eq_norm,home] using send_dist i hg x y
  rfl

theorem foot_mem (t : Bool) {l : Link} (hl : l ∈ links i P v g) :
    foot t l ∈ labels P v := by
  cases t
  · exact (mem_product.mp (link_mem hl)).2
  exact (mem_product.mp (link_mem hl)).1

theorem footprint (hv : 0 < v) (hg : ‖g.u‖ = 1) (i t : Bool) (P : Finset ℂ)
    (a : Label) :
    (((links i P v g).filter fun l => foot t l = a).card:ℝ) ≤ 49 := by
  let T := (dom i P g).filter fun x => label v (home i t g x) = a
  let S := (links i P v g).filter fun l => foot t l = a
  have hin : Set.InjOn (foot (!t)) S := by
    intro p hp q hq he
    have hh := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    cases t
    · exact Prod.ext he hh
    exact Prod.ext hh he
  have hsu : S.image (foot (!t)) ⊆ T.image (fun x => label v (home i (!t) g x)) := by
    intro a ha
    obtain ⟨l,hl,rfl⟩ := mem_image.mp ha
    obtain ⟨hl,hf⟩ := mem_filter.mp hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    rw [foot_mark] at hf ⊢
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hf⟩)
  rw [← card_image_iff.mpr hin]
  apply (Nat.cast_le.mpr (card_le_card hsu)).trans
  apply (cells_few (T:=T) (m:=2) (home i (!t) g) hv ?_).trans (by norm_num)
  intro x hx y hy
  have hh := label_diam hv ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  rw [home_dist i t hg] at hh
  rw [home_dist i (!t) hg]
  exact_mod_cast hh

theorem foot_weight (hv : 0 < v) (hg : ‖g.u‖ = 1) (i t : Bool) (P : Finset ℂ)
    (w : Label → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∑ l ∈ links i P v g, w (foot t l) ≤ 49 * ∑ a ∈ labels P v, w a := by
  rw [← sum_fiberwise_of_maps_to (s:=links i P v g) (g:=foot t)
    (fun _ h => foot_mem t h),mul_sum]
  refine sum_le_sum fun a ha => ?_
  apply le_trans (b:=∑ _ ∈ (links i P v g).filter fun l => foot t l = a, w a)
  · exact le_of_eq (sum_congr rfl fun l hl => congrArg w (mem_filter.mp hl).2)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (footprint hv hg i t P a) (hw _)

theorem Traffic.label_count (ht : Traffic P n Z F) :
    ((labels P (Z^100)⁻¹).card:ℝ) ≤ Z^177 := by
  have hn := ht.npos
  have hz := ht.pos
  have hh := sum_le_sum ht.heavy
  rw [people_sum,sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ (show 0 < n/Z^177 by positivity)
  exact hh.trans ((Nat.cast_le.mpr ht.card).trans_eq (by field_simp))

theorem Traffic.link_count (ht : Traffic P n Z F) (hg : ‖g.u‖ = 1) (i : Bool) :
    ((links i P (Z^100)⁻¹ g).card:ℝ) ≤ 49*Z^177 := by
  have hh := foot_weight ht.tiny hg i true P (fun _ => 1) (fun _ => zero_le_one)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ht.label_count (by norm_num))

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}

def ratioOK (F a b : ℝ) := a ≤ F*b ∧ b ≤ F*a

theorem ratioOK.common {a b c : ℝ} (hf : 0 ≤ F) (ha : ratioOK F a c)
    (hb : ratioOK F b c) : ratioOK (F^2) a b := by
  rw [sq]
  exact ⟨ha.1.trans ((mul_le_mul_of_nonneg_left hb.2 hf).trans_eq (mul_assoc ..).symm),
    hb.1.trans ((mul_le_mul_of_nonneg_left ha.2 hf).trans_eq (mul_assoc ..).symm)⟩

theorem root_discount {a b : ℝ} (hf : 0 < F) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : ¬ratioOK (F^24) a b) : √(a*b) ≤ (a+b)/F^12 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [div_pow,le_div_iff₀ (by positivity),← pow_mul,show (12:ℕ)*2 = 24 by decide]
  unfold ratioOK at hh
  by_cases he : a ≤ F^24*b
  · have hh' : F^24*a < b := lt_of_not_ge (fun h => hh ⟨he,h⟩)
    nlinarith [mul_nonneg ha hb,mul_le_mul_of_nonneg_left hh'.le hb]
  have hn : F^24*b < a := lt_of_not_ge he
  nlinarith [mul_nonneg ha hb,mul_le_mul_of_nonneg_left hn.le ha]

theorem Traffic.discount (ht : Traffic P n Z F) (hg : ‖g.u‖ = 1)
    {T : Finset Link} (he : T ⊆ links i P (Z^100)⁻¹ g)
    (hw : ∀ l ∈ T, ¬ratioOK (F^24) (people P (Z^100)⁻¹ l.1) (people P (Z^100)⁻¹ l.2)) :
    gross P (Z^100)⁻¹ T ≤ n/F^7 := by
  let v := (Z^100)⁻¹
  have hf := ht.Fpos
  have hh (t : Bool) : ∑ l ∈ T, people P v (foot t l) ≤ 49*n := by
    have ha := foot_weight ht.tiny hg i t P (people P v) (people_nn P v)
    rw [people_sum] at ha
    exact (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => people_nn ..)).trans
      (ha.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht.card) (by norm_num)))
  apply (sum_le_sum fun l hl => root_discount hf (people_nn ..) (people_nn ..) (hw l hl)).trans
  rw [← sum_div,sum_add_distrib]
  apply (div_le_div_of_nonneg_right (add_le_add (hh true) (hh false)) (by positivity :
    0 ≤ F^12)).trans
  have hn := ht.npos
  field_simp
  have hw' : 100 ≤ F^5 := ht.wide.trans (le_self_pow₀ (by linarith [ht.wide]) (by decide))
  linarith

theorem Traffic.thin (ht : Traffic P n Z F) (hg : ‖g.u‖ = 1)
    (hb : Big i P n Z F g)
    {T : Finset Link} (he : T ⊆ links i P (Z^100)⁻¹ g)
    (hw : gross P (Z^100)⁻¹ T ≤ n/F^7) :
    ∑ l ∈ T, attend i P (Z^100)⁻¹ g l ≤ 2*mass i P g/F^3 := by
  have hn := ht.npos
  have hz := ht.pos
  have hf := ht.Fpos
  have hk : Z^234 ≤ mass i P g := by
    apply le_trans _ hb.1.le
    rw [le_div_iff₀ (by positivity),← pow_add]
    exact ht.size
  have hk' := mass_nn i P g
  have ha : 2*(T.card:ℝ) ≤ mass i P g/F^3 := by
    rw [le_div_iff₀ (by positivity)]
    have hr := (Nat.cast_le.mpr (card_le_card he)).trans (ht.link_count hg i)
    have h₁ : 98 ≤ Z^54 := by linarith [ht.high (j:=54) (by decide)]
    calc
      _ ≤ 2*(49*Z^177)*Z^3 := by have := ht.large; gcongr
      _ = Z^180*98 := by ring
      _ ≤ Z^180*Z^54 := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact hk
  have hx : √(tax i P (Z^100)⁻¹ g*gross P (Z^100)⁻¹ T) ≤ mass i P g/F^3 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact (mul_le_mul hb.2 hw (gross_nn ..) (by positivity)).trans_eq (by field_simp)
  apply (attend_bound he).trans
  exact (add_le_add ha hx).trans_eq (by ring)

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}

theorem spin_sum (i : Bool) (ha : A ⊆ All P) :
    ∑ g ∈ A.image (move i), mass i P g ^2 ≤ 2*((All P).card:ℝ) := by
  let H := (All P).image (move i)
  have hG : A.image (move i) ⊆ H := image_mono _ ha
  apply (sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => sq_nonneg _)).trans
  rw [card_eq_sum_card_fiberwise (s:=All P) (t:=H) (f:=move i)
    (fun _ h => mem_image_of_mem _ h),Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro g hg
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  exact fiber_sq P i (unit_move i hz) (freq_two i hz)

theorem marked_spin {d : ℝ} (ha : A ⊆ All P) (i : Bool) (hd : 0 ≤ d)
    (h : ∀ g ∈ A.image (move i),
      ((fiber i A g).card:ℝ) ≤ d*mass i P g ^2) :
    (A.card:ℝ) ≤ d*(2*((All P).card:ℝ)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (spin_sum i ha) hd)
  rw [card_eq_sum_card_fiberwise (s:=A) (t:=A.image (move i)) (f:=move i)
    (fun _ h => mem_image_of_mem _ h),Nat.cast_sum,mul_sum]
  exact sum_le_sum h

theorem marked_foot {d : ℝ} (ha : A ⊆ All P) (i t : Bool) (hd : 0 ≤ d)
    (h : ∀ g ∈ A.image (move i),
      (((fiber i A g).image (Spin.End t)).card:ℝ) ≤ d*mass i P g) :
    (A.card:ℝ) ≤ d*(2*((All P).card:ℝ)) := by
  apply marked_spin ha i hd
  intro g hg
  let S := fiber i A g
  let B := S.image (Spin.End t)
  have hB : S.image Prod.fst ⊆
      (if t then dom i P g ×ˢ B else B ×ˢ dom i P g) := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    have hh := mem_product.mp (fiber_first ha i g (mem_image_of_mem _ hz))
    cases t
    · exact mem_product.mpr ⟨mem_image_of_mem (Spin.End false) hz,hh.2⟩
    exact mem_product.mpr ⟨hh.1,mem_image_of_mem (Spin.End true) hz⟩
  have hc : S.card ≤ B.card * (dom i P g).card := by
    rw [← card_image_iff.mpr (source_inj ha i g)]
    apply le_trans (card_le_card hB)
    split <;> simp [card_product,mul_comm]
  rw [sq,← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h g hg) (mass_nn ..))
  unfold mass Spin.freq
  exact_mod_cast hc

def skew (P : Finset ℂ) (v F : ℝ) (l : Link) :=
  ¬ ratioOK (F^24) (people P v l.1) (people P v l.2)

theorem skew_dom (ht : Traffic P n Z F) (hg : ‖g.u‖ = 1)
    (hb : Big i P n Z F g) :
    (((dom i P g).filter (fun x => skew P (Z^100)⁻¹ F (mark i (Z^100)⁻¹ g x))).card:ℝ) ≤
      2*mass i P g/F^3 := by
  let v := (Z^100)⁻¹
  let T := (links i P v g).filter (skew P v F)
  have he : T ⊆ links i P v g := filter_subset ..
  let D := (dom i P g).filter fun x => skew P v F (mark i v g x)
  have hf : ∀ x ∈ D, mark i v g x ∈ T := fun x hx =>
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  apply le_trans _ (ht.thin hg hb he (ht.discount hg he (fun _ hl => (mem_filter.mp hl).2)))
  rw [card_eq_sum_card_fiberwise hf,Nat.cast_sum]
  exact sum_le_sum fun _ _ =>
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (show D ⊆ dom i P g from filter_subset ..)))

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}

theorem both_ways {α : Type*} {D : Finset α} (p : Bool → α → Prop)
    (h : ∀ x ∈ D, ∃ t, p t x)
    (ht : ∀ t B, B ⊆ D → (∀ x ∈ B, p t x) → (B.card:ℝ) ≤ M) :
    (D.card:ℝ) ≤ 2*M := by
  rw [two_mul,← card_filter_add_card_filter_not (s:=D) (p true),Nat.cast_add]
  apply add_le_add (ht true _ (filter_subset ..) (fun _ hx => (mem_filter.mp hx).2))
  apply ht false _ (filter_subset ..)
  intro x hx
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  obtain ⟨t,ht⟩ := h _ hx
  cases t
  · exact ht
  exact (hn ht).elim

def order (t : Bool) (z : Comparison) := if t then opposite z else z

theorem order_inj (t : Bool) : Function.Injective (order t) := by
  cases t
  · exact fun _ _ e => e
  exact opposite_injective

theorem order_mem (t : Bool) (ha : z ∈ All P) : order t z ∈ All P := by
  cases t
  · exact ha
  exact opposite_mem ha

theorem Pass.order_ok (h : Pass P n Z F z) (t : Bool) :
    Valid P n Z F (order t z) := by
  cases t
  · exact h.1
  exact h.2

theorem end_inside (i t : Bool) (ha : z ∈ All P) :
    Spin.End t z ∈ dom i P (move i z) := by
  cases t
  · exact fst_mem i ha
  exact snd_mem i ha

theorem end_order (i t : Bool) (ha : z ∈ All P) :
    send i (move i (order t z)) (Spin.End t (order t z)) = z.2.1 := by
  cases t
  · exact send_fst i z
  exact send_snd i (opposite_mem ha)

def bias (P : Finset ℂ) (v F : ℝ) (t : Bool) (z : Comparison) :=
  skew P v F (label v (Spin.End t z),label v z.2.1)

theorem skew_cost (ht : Traffic P n Z F)
    (ha : A ⊆ All P) (hs : ∀ z ∈ A, Pass P n Z F z)
    (t : Bool) (hw : ∀ z ∈ A, bias P (Z^100)⁻¹ F t z) :
    (A.card:ℝ) ≤ 2*(2/F^3*(2*((All P).card:ℝ))) := by
  apply both_ways (fun i z => Big i P n Z F (move i (order t z)))
    (fun z hz => (hs z hz).order_ok t)
  intro i B hB hb
  have h' : B.image (order t) ⊆ All P := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact order_mem _ (ha (hB hy))
  have hf := ht.Fpos
  rw [← card_image_of_injective _ (order_inj t)]
  apply marked_foot h' i t (by positivity)
  intro g hg
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  rw [div_mul_eq_mul_div]
  apply le_trans _ (skew_dom ht (unit_move _ (h' (mem_image_of_mem _ hz))) (hb z hz))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
  obtain ⟨hr,he⟩ := mem_fiber.mp hr
  obtain ⟨w,hW,rfl⟩ := mem_image.mp hr
  rw [← he]
  refine mem_filter.mpr ⟨end_inside _ _ (order_mem _ (ha (hB hW))),?_⟩
  rw [mark,end_order i t (ha (hB hW))]
  have h₀ := hw _ (hB hW)
  cases t <;> exact h₀

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}

theorem Quota.energy (q : Quota n b F) (hn : P.card ≤ n) :
    ((All P).card:ℝ) ≤ 16*b*n^3*L n := by
  obtain ⟨C,hC,hc,hc',_⟩ := q.sparse
  have hp : 0 ≤ C := by linarith
  apply (hc.energy_le hp P).trans
  have hl := large_log hn
  have := log_scale_nonneg P.card
  gcongr

def similar (P : Finset ℂ) (v F : ℝ) (x y : ℂ) :=
  ratioOK (F^48) (people P v (label v x)) (people P v (label v y))

def misses (P : Finset ℂ) (v F : ℝ) :=
  (P ×ˢ P).filter fun p => ¬similar P v F p.1 p.2

theorem Traffic.uneven (ht : Traffic P n Z F) (hf : Few P n b)
    (q : Quota n b F) (hz : F^400 ≤ Z) :
    ((misses P (Z^100)⁻¹ F).card:ℝ) < (n:ℝ)^2/b := by
  by_contra! he
  obtain ⟨A,ha,ha',hs,hm⟩ := q.both ht hz hf (filter_subset ..) he
  have hd (z) (h : z ∈ A) : ∃ t, bias P (Z^100)⁻¹ F t z := by
    by_contra! h'
    have h₀ := (mem_filter.mp (mem_comparisons.mp (ha h)).1).2
    apply h₀
    rw [similar,show F^48 = (F^24)^2 by ring]
    exact ratioOK.common (by positivity) (of_not_not (h' false)) (of_not_not (h' true))
  have hc := both_ways _ hd (fun t B hB hu =>
    skew_cost ht (hB.trans ha') (fun _ h => hs _ (hB h)) t hu)
  have hb := q.pos
  have hn := q.npos
  have hF := q.posF
  have hL := ht.logs
  have h₁ : (b:ℝ)*L n ≤ F^3 := by
    apply le_trans (b:= F^2)
    · rw [sq]; exact mul_le_mul q.ratio hL (log_scale_nonneg _) hF.le
    exact pow_le_pow_right₀ q.oneF (by decide)
  have h₂ : (A.card:ℝ) ≤ 256*n^3 := by
    apply hc.trans
    calc
      _ ≤ 2*(2*(2/F^3*(2*(16*b*n^3*L n)))) := by have := q.energy ht.card; gcongr
      _ ≤ _ := by field_simp; linarith
  have h₃ : 1000 ≤ (b:ℝ)^5 := q.big.trans (le_self_pow₀ q.one (by decide))
  linarith [mul_le_mul_of_nonneg_right h₃ (pow_nonneg hn.le 3),pow_pos hn 3]

theorem near_weight {α : Type*} (D : Finset α) (p : α → α → Prop) (w : ℝ)
    (hD : D.Nonempty) (h : (((D ×ˢ D).filter fun x => ¬p x.1 x.2).card:ℝ) ≤ D.card*w) :
    ∃ x ∈ D, ((D.filter fun y => ¬p x y).card:ℝ) ≤ w := by
  by_contra! he
  have hh := sum_lt_sum_of_nonempty hD he
  rw [sum_const,nsmul_eq_mul] at hh
  simp only [card_filter,Nat.cast_sum,sum_product] at h hh
  exact h.not_gt hh

end Erdos89.Spatial

end
