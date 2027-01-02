module

public import Erdos89.ChooseStep

@[expose] public section

/-!
# Weighted incidences for a family of middle motions

We use a positive floor, and write the weights as cubes. This gives the
4/3 estimate with integer powers and a square root. The logarithmic loss
depends only on the ratio of the largest weight to the floor.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Motion

variable {P : Finset ℂ} {A : Finset Motion} {F : Finset Segment} {H C b v : ℝ}
    {N : ℕ} {g : Motion} {u : Segment → ℝ}


theorem SparseCount.indicator (h : SparseCount C) (hc : 0 ≤ C)
    (hh : 2 ≤ H) (hn : 0 < P.card) (ha : ∀ g ∈ A, Middle P H g)
    (hf : F ⊆ P ×ˢ P) :
    (∑ g ∈ A, pop F g ^ 2) ≤ 64*C*L P.card * ((√F.card)^3 + P.card^3/H) := by
  have hs := h.selected hc hh ha (I:={()}) (fun _ => F)
    (fun _ _ => hf) (fun _ => ()) (by simp)
  rw [sum_singleton] at hs
  apply hs.trans
  have hH : 0 < H := by linarith
  have hL := log_scale (show (1:ℝ) ≤ P.card by exact_mod_cast hn)
  have hL' : 0 ≤ L P.card := by linarith
  have hp := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hf)
  rw [card_product,Nat.cast_mul] at hp
  have hu := mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ 32*C*L P.card*(P.card/H))
  have hv := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ 8*C*P.card^3/H)
  rw [pow_succ (√(F.card:ℝ)) 2,Real.sq_sqrt (by positivity)]
  simp only [div_eq_mul_inv] at hu hv ⊢
  linarith only [hu,hv,show 0 ≤ C*L P.card*P.card^3*H⁻¹ by positivity,
    show 0 ≤ C*L P.card*F.card*√F.card by positivity]

def fourth (P : Finset ℂ) (u : Segment → ℝ) := ∑ a ∈ P ×ˢ P, (u a)^4

def above (P : Finset ℂ) (u : Segment → ℝ) (v : ℝ) :=
  (P ×ˢ P).filter fun a => v ≤ u a

theorem fourth_nonneg (P : Finset ℂ) (u : Segment → ℝ) : 0 ≤ fourth P u :=
  sum_nonneg fun _ _ => by positivity

theorem part_fourth (hf : F ⊆ P ×ˢ P) (hv : 0 ≤ v) (hu : ∀ a ∈ F, v ≤ u a) :
    v^6 * (√F.card)^3 ≤ (√(fourth P u))^3 := by
  have hl : v^2*√F.card ≤ √(fourth P u) := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt (by positivity),mul_comm,← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun a => (u a)^4) hf
      (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro a ha
    rw [← pow_mul]
    exact pow_le_pow_left₀ hv (hu a ha) 4
  simpa only [mul_pow,← pow_mul] using pow_le_pow_left₀ (by positivity) hl 3

theorem floor_fourth (hb : 0 < b) (hu : ∀ a ∈ P ×ˢ P, b ≤ u a)
    (hh : exp (6*(N:ℝ)) ≤ H) (hv : v ≤ b*exp N) (hp : 0 ≤ v) :
    v^6 * (P.card^3/H) ≤ (√(fourth P u))^3 := by
  have hH := (exp_pos ..).trans_le hh
  apply le_trans _ (part_fourth Subset.rfl hb.le hu)
  rw [card_product,Nat.cast_mul,← sq,sqrt_sq (by positivity)]
  calc
    _ ≤ (b * exp N)^6 * (P.card^3/H) := by gcongr
    _ = b^6 * P.card^3 * (exp (6*(N:ℝ))/H) := by
      rw [mul_pow,← exp_nat_mul]; push_cast; ring
    _ ≤ b^6 * (P.card:ℝ)^3 * 1 := by
      exact mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hh hH.le) (by positivity)
    _ = _ := mul_one _

theorem SparseCount.layer (h : SparseCount C) (hc : 0 ≤ C)
    (hh : 2 ≤ H) (hn : 0 < P.card) (ha : ∀ g ∈ A, Middle P H g)
    (hb : 0 < b) (hu : ∀ a ∈ P ×ˢ P, b ≤ u a)
    (he : exp (6*(N:ℝ)) ≤ H) (hv : v ≤ b*exp N) (hp : 0 ≤ v) :
    (∑ g ∈ A, ((3*v)^3 * pop (above P u v) g)^2) ≤
      10^5*C*L P.card*(√(fourth P u))^3 := by
  have hs : above P u v ⊆ P ×ˢ P := filter_subset ..
  have hl := log_scale_nonneg P.card
  have hu' := part_fourth hs hp (u:=u) (fun _ ha => (mem_filter.mp ha).2)
  have hv' := floor_fourth hb hu he hv hp
  simp_rw [mul_pow ((3*v)^3)]
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (h.indicator hc hh hn ha hs) (sq_nonneg _)).trans
  linarith only [mul_le_mul_of_nonneg_left hu' (show 0 ≤ C*L P.card by positivity),
    mul_le_mul_of_nonneg_left hv' (show 0 ≤ C*L P.card by positivity),
    show 0 ≤ C*L P.card*(√(fourth P u))^3 by positivity]

end Erdos89.Motion

end

/-!
# Summing the weight ranges
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Motion

variable {P : Finset ℂ} {A : Finset Motion} {F : Finset Segment} {H C b v : ℝ}
    {N : ℕ} {g : Motion} {u : Segment → ℝ}


theorem exists_level (hb : 0 < b) (hl : b ≤ v) (hu : v ≤ b*exp N) :
    ∃ i ∈ range (N+1), b*exp (i:ℝ) ≤ v ∧ v ≤ 3*(b*exp (i:ℝ)) := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero,exp_zero,mul_one] at hu
    exact ⟨0,by simp,by simpa,by simp; linarith⟩
  | succ N ih =>
    by_cases he : v ≤ b*exp N
    · obtain ⟨i,hi,h⟩ := ih he
      exact ⟨i,range_mono (by omega : N+1 ≤ N+1+1) hi,h⟩
    refine ⟨N,mem_range.mpr (by omega),le_of_not_ge he,hu.trans ?_⟩
    rw [Nat.cast_succ,exp_add,← mul_assoc,mul_comm (3:ℝ)]
    gcongr
    linarith [Real.exp_one_lt_d9]

def cubic (P : Finset ℂ) (u : Segment → ℝ) (g : Motion) :=
  ∑ a ∈ matchesOf (P ×ˢ P) g, (u a)^3

theorem cubic_bound (hb : 0 < b) (hu : ∀ a ∈ P ×ˢ P, b ≤ u a ∧ u a ≤ b*exp N)
    (g : Motion) :
    cubic P u g ≤ ∑ i ∈ range (N+1),
      (3*(b*exp (i:ℝ)))^3 * pop (above P u (b*exp i)) g := by
  let F := matchesOf (P ×ˢ P) g
  let V := fun i : ℕ => b*exp (i:ℝ)
  let d := fun (i : ℕ) (a : Segment) => if V i ≤ u a then (3*V i)^3 else 0
  calc
    cubic P u g ≤ ∑ a ∈ F, ∑ i ∈ range (N+1), d i a := by
      apply sum_le_sum
      intro a ha
      obtain ⟨hl,hr⟩ := hu a (mem_matchesOf.mp ha).1
      obtain ⟨i,hi,hv,hv'⟩ := exists_level hb hl hr
      apply le_trans _ (single_le_sum (f:=fun j => d j a) ?_ hi)
      · rw [show d i a = (3*V i)^3 from if_pos hv]
        exact pow_le_pow_left₀ (hb.le.trans hl) hv' 3
      intro j _
      unfold d V
      split <;> positivity
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      unfold d
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      have he : F.filter (fun a => V i ≤ u a) = matchesOf (above P u (V i)) g := by
        ext a
        simp only [F,above,matchesOf,mem_filter]
        tauto
      rw [he]
      rfl

def fee (n N : ℕ) (C : ℝ) := ((N:ℝ)+1)^2 * 10^5*C*L n

/-- The weighted 4/3 incidence bound with a fixed positive floor. -/
theorem SparseCount.weighted (h : SparseCount C) (hc : 0 ≤ C)
    (hh : 2 ≤ H) (hn : 0 < P.card) (ha : ∀ g ∈ A, Middle P H g)
    (hb : 0 < b) (hu : ∀ a ∈ P ×ˢ P, b ≤ u a ∧ u a ≤ b*exp N)
    (he : exp (6*(N:ℝ)) ≤ H) :
    (∑ g ∈ A, cubic P u g ^ 2) ≤ fee P.card N C * (√(fourth P u))^3 := by
  let d := fun (g : Motion) (i : ℕ) =>
    (3*(b*exp (i:ℝ)))^3 * pop (above P u (b*exp i)) g
  have ht (g : Motion) : 0 ≤ cubic P u g := by
    apply sum_nonneg
    exact fun a ha => pow_nonneg (hb.le.trans (hu a (mem_matchesOf.mp ha).1).1) _
  calc
    _ ≤ ∑ g ∈ A, (((range (N+1)).card:ℝ) * ∑ i ∈ range (N+1), d g i ^ 2) :=
      sum_le_sum fun g _ =>
        (pow_le_pow_left₀ (ht g) (cubic_bound hb hu g) 2).trans sq_sum_le_card_mul_sum_sq
    _ = ((N:ℝ)+1) * ∑ i ∈ range (N+1), ∑ g ∈ A, d g i ^ 2 := by
      rw [← mul_sum,card_range,Nat.cast_add,Nat.cast_one,sum_comm]
    _ ≤ ((N:ℝ)+1) * ∑ _i ∈ range (N+1),
        10^5*C*L P.card*(√(fourth P u))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro i hi
      exact h.layer hc hh hn ha hb (fun _ ha => (hu _ ha).1) he
        (mul_le_mul_of_nonneg_left (exp_monotone
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hi)))) hb.le) (by positivity)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,fee]
      ring

end Erdos89.Motion

end

/-!
# Coding inequalities on a tree

The normalization at a vertex can be different for every conditioning
label. At a motion vertex the available code length is a logarithm of a
weighted sum over its matches. At the preceding vertex it is bounded by
the weighted incidence theorem.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89

variable {Ω α β γ δ : Type*}

namespace Law

variable (p : Law Ω) {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {W : Ω → δ}
    {x : Ω} {i : α} {r : ℝ}



theorem code {B : ℝ} {F : α → ℝ} (hB : 0 < B)
    (hf : ∀ i ∈ p.values X, 0 < F i) (hb : ∑ i ∈ p.values X, F i ≤ B) :
    p.ent X + p.avg (fun x => log (F (X x))) ≤ log B := by
  have h := p.coding hB hf hb
  rw [avg_neg] at h
  linarith

theorem subcode {F : α → β → ℝ} {K : β → ℝ}
    (hf : ∀ x ∈ p.space, 0 < F (X x) (Y x))
    (hb : ∀ j ∈ p.values Y, ∑ i ∈ p.after X Y j, F i j ≤ K j) :
    p.cond X Y + p.avg (fun x => log (F (X x) (Y x))) ≤
      p.avg (fun x => log (K (Y x))) := by
  have hk (j) (hj : j ∈ p.values Y) : 0 < K j := by
    obtain ⟨x,hx,rfl⟩ := p.mem_values.mp hj
    have hv (i) (hi : i ∈ p.after X Y (Y x)) : 0 < F i (Y x) := by
      obtain ⟨y,hy,he,rfl⟩ := p.mem_after.mp hi
      rw [← he]
      exact hf y hy
    exact (sum_pos hv ⟨X x,p.mem_after.mpr ⟨_,hx,rfl,rfl⟩⟩).trans_le (hb _ hj)
  have h := p.cond_coding (X:=X) (Y:=Y) (F:=fun i j => F i j / K j) zero_lt_one
    (fun x hx => div_pos (hf _ hx) (hk _ (p.val_mem _ hx)))
    (fun j hj => by rw [← sum_div]; exact (div_le_one (hk _ hj)).mpr (hb _ hj))
  have he : p.avg (fun x => -log (F (X x) (Y x) / K (Y x))) =
      p.avg (fun x => log (K (Y x))) - p.avg (fun x => log (F (X x) (Y x))) := by
    rw [← avg_sub]
    apply p.avg_congr
    intro x hx
    rw [log_div (hf _ hx).ne' (hk _ (p.val_mem _ hx)).ne']
    abel
  rw [log_one,zero_add,he] at h
  linarith

theorem cond_sum {F : β → ℝ}
    (hf : ∀ j ∈ p.values Y, ((p.after X Y j).card:ℝ) ≤ F j) :
    p.cond X Y ≤ p.avg (fun x => log (F (Y x))) := by
  simpa only [log_one,avg_const,add_zero] using
    p.subcode (X:=X) (Y:=Y) (F:=fun _ _ => 1) (K:=F) (by simp)
      (by intro j hj; simpa using hf _ hj)

theorem cond_inter (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    p.cond X (joint Y Z) + p.cond Z Y = p.cond X Y + p.cond Z (joint X Y) := by
  have h := p.ent_congr (X:=joint X (joint Y Z)) (Y:=joint Z (joint X Y))
    (by simp only [joint,Prod.mk.injEq]; tauto)
  unfold cond
  rw [p.ent_swap Y Z] at *
  linarith

/-- A sum of two conditional entropy costs is bounded by the moment of
the family of codes. -/
theorem moment_code {F : α → β → γ → ℝ} {M : β → γ → ℝ}
    {K : γ → ℝ}
    (hp : ∀ x ∈ p.space, 0 < F (X x) (Y x) (Z x))
    (hf : ∀ j ∈ p.values (joint Y Z), ∑ i ∈ p.after X (joint Y Z) j, F i j.1 j.2 ≤ M j.1 j.2)
    (hm : ∀ x ∈ p.space, 0 < M (Y x) (Z x))
    (hs : ∀ k ∈ p.values Z, ∑ j ∈ p.after Y Z k, (M j k)^2 ≤ K k) :
    2*p.cond X (joint Y Z) + p.cond Y Z +
      2*p.avg (fun x => log (F (X x) (Y x) (Z x))) ≤ p.avg (fun x => log (K (Z x))) := by
  have h₁ := p.subcode (X:=X) (Y:=joint Y Z)
    (F:=fun i j => F i j.1 j.2) (K:=fun j => M j.1 j.2) hp hf
  have h₂ := p.subcode (X:=Y) (Y:=Z) (F:=fun j k => (M j k)^2)
    (fun x hx => pow_pos (hm _ hx) _) hs
  simp only [log_pow,Nat.cast_ofNat,avg_mul] at h₂
  simp only [joint] at h₁ ⊢
  linarith

end Law
end Erdos89

end

/-!
# A finite entropy inequality for testing the incidence sum
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Motion
open Law

variable {Ω ι : Type*} {P : Finset ℂ} {H C b B : ℝ} {N : ℕ}
    {p : Law Ω} {G : Ω → Motion} {X : Ω → Segment} {I : Ω → ι}
    {u : ι → Segment → ℝ}


theorem test_positive (hn : 0 < P.card) (hb : 0 < b)
    (hu : ∀ i ∈ p.values I, ∀ a ∈ P ×ˢ P, b ≤ u i a ∧ u i a ≤ b*exp N)
    (i) (hi : i ∈ p.values I) : 0 < fourth P (u i) := by
  have h := card_pos.mp hn
  exact sum_pos (fun _ ha => pow_pos (hb.trans_le (hu i hi _ ha).1) _)
    (h.product h)

theorem submatch_cube (hb : 0 < b)
    (hu : ∀ i ∈ p.values I, ∀ a ∈ P ×ˢ P, b ≤ u i a ∧ u i a ≤ b*exp N)
    (hx : ∀ x ∈ p.space, X x ∈ matchesOf (P ×ˢ P) (G x))
    (j) (hj : j ∈ p.values (joint G I)) :
    ∑ a ∈ p.after X (joint G I) j, (u j.2 a)^3 ≤ cubic P (u j.2) j.1 := by
  have hi : j.2 ∈ p.values I := by
    obtain ⟨x,hx,rfl⟩ := p.mem_values.mp hj
    exact p.val_mem _ hx
  apply sum_le_sum_of_subset_of_nonneg _ (fun a ha _ =>
    pow_nonneg (hb.le.trans (hu _ hi _ (mem_matchesOf.mp ha).1).1) _)
  intro a ha
  obtain ⟨x,hx',rfl,rfl⟩ := p.mem_after.mp ha
  exact hx x hx'

theorem SparseCount.test_match (h : SparseCount C) (hc : 0 < C)
    (hh : 2 ≤ H) (hn : 0 < P.card) (ha : ∀ x ∈ p.space, Middle P H (G x))
    (he : exp (6*(N:ℝ)) ≤ H) (hb : 0 < b)
    (hu : ∀ i ∈ p.values I, ∀ a ∈ P ×ˢ P, b ≤ u i a ∧ u i a ≤ b*exp N)
    (hx : ∀ x ∈ p.space, X x ∈ matchesOf (P ×ˢ P) (G x)) :
    2*p.cond X (joint G I) + p.cond G I +
      2*p.avg (fun x => log ((u (I x) (X x))^3)) ≤
      log (fee P.card N C) + (3/2)*p.avg (fun x => log (fourth P (u (I x)))) := by
  let K := fun i => fee P.card N C * (√(fourth P (u i)))^3
  have hl : 0 < L P.card := by
    linarith [log_scale (show (1:ℝ) ≤ P.card by exact_mod_cast hn)]
  have hv : 0 < fee P.card N C := by unfold fee; positivity
  have hp (x) (hx' : x ∈ p.space) : 0 < u (I x) (X x) :=
    hb.trans_le (hu _ (p.val_mem _ hx') _ (mem_matchesOf.mp (hx _ hx')).1).1
  have hm (x) (hx' : x ∈ p.space) : 0 < cubic P (u (I x)) (G x) :=
    sum_pos (fun _ h => pow_pos
      (hb.trans_le (hu _ (p.val_mem _ hx') _ (mem_matchesOf.mp h).1).1) _) ⟨_,hx _ hx'⟩
  have hf (i) (hi : i ∈ p.values I) :
      ∑ g ∈ p.after G I i, (cubic P (u i) g)^2 ≤ K i := by
    apply h.weighted hc.le hh hn _ hb (hu i hi) he
    intro g hg
    obtain ⟨x,hx',-,rfl⟩ := p.mem_after.mp hg
    exact ha x hx'
  apply le_trans (p.moment_code (X:=X) (Y:=G) (Z:=I) (F:=fun a _ i => (u i a)^3)
    (M:=fun g i => cubic P (u i) g) (K:=K) (fun x hx' => pow_pos (hp _ hx') _)
      (submatch_cube hb hu hx) hm hf)
  rw [← p.avg_mul,← p.avg_const (log (fee P.card N C)),← p.avg_add]
  apply p.avg_mono
  intro x hx'
  have hw := test_positive hn hb hu _ (p.val_mem _ hx')
  unfold K
  rw [log_mul hv.ne' (by positivity),log_pow,log_sqrt hw.le]
  push_cast
  linarith

/-- Incidence forces a lower bound on the conditional entropy of the
output of any channel at the sampled match. -/
theorem SparseCount.test (h : SparseCount C) (hc : 0 < C)
    (hh : 2 ≤ H) (hn : 0 < P.card) (ha : ∀ x ∈ p.space, Middle P H (G x))
    (he : exp (6*(N:ℝ)) ≤ H) (hb : 0 < b)
    (hu : ∀ i ∈ p.values I, ∀ a ∈ P ×ˢ P, b ≤ u i a ∧ u i a ≤ b*exp N)
    (hx : ∀ x ∈ p.space, X x ∈ matchesOf (P ×ˢ P) (G x))
    (hB : 0 < B) (hs : ∑ i ∈ p.values I, fourth P (u i) ≤ B) :
    p.ent G + 2*p.cond X G + p.ent I/2 +
      2*(p.cond I (joint X G) + p.avg (fun x => log ((u (I x) (X x))^3))) ≤
        p.cond I G + log (fee P.card N C) + (3/2)*log B := by
  have h₁ := h.test_match hc hh hn ha he hb hu hx
  have h₂ := p.code hB (test_positive hn hb hu) hs
  have h₃ := p.cond_inter X G I
  linarith only [h₁,h₂,h₃,p.chain G I,p.chain I G,p.ent_swap G I]

end Erdos89.Motion

end

/-!
# Entropy of one of the matches

We use the second moment for the motion and the opposite match. No
assumption of independence of the two matches is needed.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Motion
open Law

variable {Ω ι : Type*} {P : Finset ℂ} {H C b B : ℝ} {N : ℕ}
    {p : Law Ω} {G : Ω → Motion} {X : Ω → Segment} {I : Ω → ι}
    {u : ι → Segment → ℝ}

variable {Z : Ω → Comparison}

theorem SparseCount.enlarge (h : SparseCount C) {C' : ℝ} (hc : C ≤ C') :
    SparseCount C' := by
  intro p e he g t n ht htn hn h' hg hf
  apply (h p e he g t n ht htn hn h' hg hf).trans
  have : 0 ≤ n := by linarith
  gcongr

theorem match_bound (hz : ∀ x ∈ p.space, Z x ∈ all P) :
    p.ent Z ≤ p.ent (ofPair ∘ Z) + p.cond (left ∘ Z) (ofPair ∘ Z) +
      p.avg (fun x => log (Motion.mass P (ofPair (Z x)))) := by
  let F := joint (left ∘ Z) (ofPair ∘ Z)
  have he : p.ent Z ≤ p.ent (joint (right ∘ Z) F) := by
    apply p.ent_mono
    intro x _ y _ h
    simp only [F,joint,Function.comp_apply,Prod.mk.injEq,left,right] at h
    exact Prod.ext (Prod.ext h.2.1.1 h.1.1) (Prod.ext h.2.1.2 h.1.2)
  have hk := p.cond_sum (X:=right ∘ Z) (Y:=F) (F:=fun j => Motion.mass P j.2)
  apply he.trans
  rw [p.chain,show p.ent F = _ from p.chain (left ∘ Z) (ofPair ∘ Z)]
  apply add_le_add le_rfl
  apply hk
  intro j _
  rw [← pop_full]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro a ha
  obtain ⟨x,hx,rfl,rfl⟩ := p.mem_after.mp ha
  exact right_mem (hz x hx)

theorem SparseCount.match_entropy (h : SparseCount C) (hc : 0 < C)
    (hh : 2 ≤ H) (hn : 0 < P.card) (hz : ∀ x ∈ p.space, Z x ∈ all P)
    (ha : ∀ x ∈ p.space, Middle P H (ofPair (Z x))) :
    2*p.ent Z - log (16*C*P.card^3*L P.card) ≤
      p.ent (ofPair ∘ Z) + 2*p.cond (left ∘ Z) (ofPair ∘ Z) := by
  let G := ofPair ∘ Z
  have hm (g) (hg : g ∈ p.values G) : Middle P H g := by
    obtain ⟨x,hx,rfl⟩ := p.mem_values.mp hg
    exact ha x hx
  have hv (g) (hg : g ∈ p.values G) : 2 ≤ Motion.mass P g :=
    hh.trans (((middle_num hh (hm g hg)).1).trans (hm g hg).2.1)
  have hl : 0 < L P.card := by
    linarith [log_scale (show (1:ℝ) ≤ P.card by exact_mod_cast hn)]
  have he := h.second hc.le (fun _ hg => (hm _ hg).unit) hv
  have hd := p.code (X:=G) (F:=fun g => Motion.mass P g ^ 2) (by positivity)
    (fun g hg => pow_pos (by linarith [hv _ hg]) _) he
  simp only [log_pow,Nat.cast_ofNat,avg_mul,G,Function.comp_apply] at hd
  linarith only [hd,match_bound hz]

/-- A single inequality containing both the unweighted cost of the other
match and the weighted estimate at the observed output. -/
theorem SparseCount.channel (h : SparseCount C) (hc : 0 < C)
    (hh : 2 ≤ H) (hn : 0 < P.card) (hz : ∀ x ∈ p.space, Z x ∈ all P)
    (ha : ∀ x ∈ p.space, Middle P H (ofPair (Z x)))
    (he : exp (6*(N:ℝ)) ≤ H) (hb : 0 < b)
    (hu : ∀ i ∈ p.values I, ∀ a ∈ P ×ˢ P, b ≤ u i a ∧ u i a ≤ b*exp N)
    (hB : 0 < B) (hs : ∑ i ∈ p.values I, fourth P (u i) ≤ B) :
    2*p.ent Z + p.ent I/2 +
      2*(p.cond I Z + p.avg (fun x => log ((u (I x) (left (Z x)))^3))) ≤
        p.cond I (ofPair ∘ Z) + log (fee P.card N C) +
          log (16*C*P.card^3*L P.card) + (3/2)*log B := by
  have ht := h.test (G:=ofPair ∘ Z) (X:=left ∘ Z) hc hh hn ha he hb hu
    (fun x hx => left_mem (hz x hx)) hB hs
  have hd := p.cond_mono (Y:=Z) (Z:=joint (left ∘ Z) (ofPair ∘ Z)) I
    (fun _ _ _ _ e => by simp only [joint,Function.comp_apply,e])
  simp only [Function.comp_apply] at ht
  linarith only [ht,hd,h.match_entropy hc hh hn hz ha]

end Erdos89.Motion

end
