module

public import Erdos89.RealGrid

@[expose] public section

/-!
# A uniform sample of comparisons with light match marginals

The RealGrid result bounds the population of every terminal cell.
Thus the point distribution need not be estimated in total variation.
Starting from any sufficiently large family, delete comparisons
whose first match has very high multiplicity.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Scale
open Motion

variable {P S E : Finset ℂ} {R U : Finset Comparison} {q C v H : ℝ}
    {A : Finset Motion} {z : Comparison} {g : Motion}


def heavyMatches (P : Finset ℂ) (q : ℝ) (R : Finset Comparison) :=
  (P ×ˢ P).filter fun a => exp (1000*q)*P.card < ((R.filter (fun z => left z = a)).card:ℝ)

theorem heavy_size (hr : Regime P q C) (hR : R ⊆ all P) :
    ((heavyMatches P q R).card:ℝ) ≤ (exp (-200*q)^2 * P.card)^2 := by
  let T := heavyMatches P q R
  have hb : T.card * (exp (1000*q)*P.card) ≤ (R.card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (sum_le_sum fun a ha => (mem_filter.mp (show a ∈ heavyMatches P q R from ha)).2.le)
    rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    exact Nat.cast_le.mpr (card_le_card (filter_subset ..))
  have hn : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hr.pos
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hR)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < exp (1000*q)*P.card)
  apply hb.trans
  apply (hu.trans (hr.incidences.energy_le hr.const.nonneg _)).trans
  rw [hr.log]
  have he : 16*C*exp (100*q) ≤ exp (-200*q)^4 * exp (1000*q) := by
    rw [← exp_nat_mul,← exp_add]
    have hc := hr.const
    cap_bound
    linarith [hr.size]
  convert mul_le_mul_of_nonneg_right he (pow_nonneg hn.le 3) using 1 <;> ring

theorem heavy_count (hr : Regime P q C) (hR : R ⊆ all P)
    (hG : ∀ z ∈ R, Middle P (middle q) (ofPair z)) :
    ((R.filter (fun z => left z ∈ heavyMatches P q R)).card:ℝ) ≤ toll P / 2 := by
  let T := heavyMatches P q R
  have ht : T ⊆ P ×ˢ P := filter_subset .. 
  have hc : T.card ≤ P.card^2 := by simpa [sq] using card_le_card ht
  let U := R.filter fun z => left z ∈ T
  have hu : U ⊆ R := filter_subset .. 
  have hb := hr.incidences.marked hr.const.nonneg hr.middle_ge (hu.trans hR)
    (fun _ hz => hG _ (hu hz)) (I:={Unit.unit}) (fun _ => T)
    (fun _ _ => ht) (fun _ => ()) (fun _ hz => ⟨by simp,(mem_filter.mp hz).2⟩)
    (by simpa) hr.Hδ (exp_pos _).le (fun _ _ => heavy_size hr hR)
  apply hb.trans
  rw [hr.log,toll]
  have he : 32 * exp (-200*q)*C * exp (100*q) ≤ 1/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    apply le_trans _ exp_zero.le
    have hc' := hr.const
    cap_bound
    linarith [hr.size]
  convert mul_le_mul_of_nonneg_right he (pow_nonneg (Nat.cast_nonneg P.card) 3) using 1 <;> ring

/-- The comparison set itself carries the uniform probability measure. -/
structure Sample (P E : Finset ℂ) (q : ℝ) (A : Finset Motion) (R : Finset Comparison) : Prop where
  all_mem : R ⊆ all E
  motions : ∀ z ∈ R, ofPair z ∈ A
  large : toll P / 2 < R.card
  light : ∀ a, ((R.filter (fun z => left z = a)).card:ℝ) ≤ exp (1000*q) * P.card

theorem trim (hr : Regime P q C) (hp : E ⊆ P) (hR : R ⊆ all E)
    (hG : ∀ z ∈ R, ofPair z ∈ A) (hm : ∀ g ∈ A, Middle P (middle q) g)
    (hb : toll P < R.card) : ∃ U, Sample P E q A U := by
  let U := R.filter (fun z => left z ∉ heavyMatches P q R)
  have hu : U ⊆ R := filter_subset .. 
  refine ⟨U,hu.trans hR,fun _ hz => hG _ (hu hz),?_,?_⟩
  · have hR' := hR.trans (comparisons_mono (offDiag_mono hp) _)
    have hh := heavy_count hr hR' (fun _ hz => hm _ (hG _ hz))
    have ht := congrArg (Nat.cast (R:=ℝ))
      (card_filter_add_card_filter_not (s:=R) (fun z => left z ∈ heavyMatches P q R))
    rw [Nat.cast_add] at ht
    unfold U
    linarith
  intro a
  by_cases h : ∃ z ∈ U, left z = a
  · obtain ⟨z,hz,rfl⟩ := h
    have hl := (mem_matchesOf.mp (left_mem (hR (hu hz)))).1
    refine (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu))).trans (le_of_not_gt ?_)
    intro he
    exact (mem_filter.mp hz).2 (mem_filter.mpr ⟨product_subset_product hp hp hl,he⟩)
  push Not at h
  rw [filter_false_of_mem h,card_empty,Nat.cast_zero]
  positivity

theorem RealGrid.sample (D : RealGrid P q) (hr : Regime P q C) :
    ∃ R, Sample P D.E q D.A R := by
  obtain ⟨v,hs,hv⟩ := D.supply
  obtain ⟨R,hR,hA,hb⟩ := hs.rich hr hv D.sub (by have := D.many;omega)
  exact trim hr D.sub hR hA D.mid hb

end Erdos89.Scale

end

/-!
# Probability on finite supports

The weights are strictly positive on the stated support.
Values away from it are never used.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89

variable {Ω α β γ δ : Type*}

structure Law (Ω : Type*) where
  space : Finset Ω
  wt : Ω → ℝ
  pos : ∀ x ∈ space, 0 < wt x
  total : ∑ x ∈ space, wt x = 1

namespace Law


def uniform (s : Finset Ω) (h : s.Nonempty) : Law Ω where
  space := s
  wt _ := (s.card:ℝ)⁻¹
  pos _ _ := inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr h))
  total := by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (card_pos.mpr h).ne')]

variable (p : Law Ω) {f g : Ω → ℝ} {X : Ω → α} {x : Ω}

def avg (f : Ω → ℝ) := ∑ x ∈ p.space, p.wt x * f x

def values (X : Ω → α) := p.space.image X

def fiber (X : Ω → α) (i : α) := p.space.filter (fun x => X x = i)

def mass (X : Ω → α) (i : α) := ∑ x ∈ p.fiber X i, p.wt x

theorem nonempty : p.space.Nonempty := by
  by_contra! he
  have hh := p.total
  simp [he] at hh

theorem avg_mono (h : ∀ x ∈ p.space, f x ≤ g x) : p.avg f ≤ p.avg g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h _ hx) (p.pos x hx).le

theorem avg_congr (h : ∀ x ∈ p.space, f x = g x) : p.avg f = p.avg g :=
  sum_congr rfl fun x hx => by rw [h _ hx]

theorem avg_const (r : ℝ) : p.avg (fun _ => r) = r := by rw [avg,← sum_mul,p.total,one_mul]

theorem avg_le {r : ℝ} (h : ∀ x ∈ p.space, f x ≤ r) : p.avg f ≤ r :=
  (p.avg_mono h).trans_eq (p.avg_const _)

theorem le_avg {r : ℝ} (h : ∀ x ∈ p.space, r ≤ f x) : r ≤ p.avg f :=
  (p.avg_const _).symm.trans_le (p.avg_mono h)

theorem avg_nonneg (h : ∀ x ∈ p.space, 0 ≤ f x) : 0 ≤ p.avg f := p.le_avg h

theorem avg_add (f g : Ω → ℝ) :
    p.avg (fun x => f x + g x) = p.avg f + p.avg g := by simp only [avg,mul_add,sum_add_distrib]

theorem avg_neg (f : Ω → ℝ) :
    p.avg (fun x => -f x) = -p.avg f := by simp only [avg,mul_neg,sum_neg_distrib]

theorem avg_sub (f g : Ω → ℝ) :
    p.avg (fun x => f x - g x) = p.avg f - p.avg g := by simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (r : ℝ) (f : Ω → ℝ) :
    p.avg (fun x => r * f x) = r * p.avg f := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm .. 

theorem avg_div (r : ℝ) (f : Ω → ℝ) :
    p.avg (fun x => f x / r) = p.avg f / r := by simp only [avg,← mul_div_assoc,sum_div]

theorem avg_sum (s : Finset α) (f : Ω → α → ℝ) :
    p.avg (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, p.avg (fun x => f x i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem mem_values {i : α} : i ∈ p.values X ↔ ∃ x ∈ p.space, X x = i := mem_image

theorem mem_fiber {i : α} : x ∈ p.fiber X i ↔ x ∈ p.space ∧ X x = i := mem_filter

theorem val_mem (X : Ω → α) (hx : x ∈ p.space) : X x ∈ p.values X :=
  mem_image_of_mem _ hx

theorem fiber_mem (X : Ω → α) (hx : x ∈ p.space) : x ∈ p.fiber X (X x) :=
  mem_filter.mpr ⟨hx,rfl⟩

theorem mass_nonneg (X : Ω → α) (i : α) : 0 ≤ p.mass X i :=
  sum_nonneg fun _ h => (p.pos _ (p.mem_fiber.mp h).1).le

theorem mass_pos {i : α} (hi : i ∈ p.values X) : 0 < p.mass X i := by
  obtain ⟨x,hx,rfl⟩ := p.mem_values.mp hi
  exact sum_pos (fun _ h => p.pos _ (p.mem_fiber.mp h).1) ⟨x,p.fiber_mem X hx⟩

theorem observed (X : Ω → α) (hx : x ∈ p.space) : 0 < p.mass X (X x) :=
  p.mass_pos (p.val_mem X hx)

theorem sum_fibers (X : Ω → α) (f : Ω → ℝ) :
    ∑ i ∈ p.values X, ∑ x ∈ p.fiber X i, f x = ∑ x ∈ p.space, f x :=
  sum_fiberwise_of_maps_to (fun _ hx => p.val_mem X hx) f

theorem mass_total (X : Ω → α) : ∑ i ∈ p.values X, p.mass X i = 1 :=
  (p.sum_fibers X p.wt).trans p.total

theorem avg_factors (X : Ω → α) (f : α → ℝ) :
    p.avg (fun x => f (X x)) = ∑ i ∈ p.values X, p.mass X i * f i := by
  rw [avg,← p.sum_fibers X]
  apply sum_congr rfl
  intro i _
  rw [mass,sum_mul]
  exact sum_congr rfl fun x hx => by rw [(p.mem_fiber.mp hx).2]

theorem uniform_mass {s : Finset Ω} (h : s.Nonempty) (X : Ω → α) (i : α) :
    (uniform s h).mass X i = ((s.filter fun x => X x = i).card:ℝ) / s.card := by
  simp only [mass,fiber,uniform,sum_const,nsmul_eq_mul,div_eq_mul_inv]

theorem log_mean {B : ℝ} (hB : 0 < B) (hf : ∀ x ∈ p.space, 0 < f x)
    (hb : p.avg f ≤ B) : p.avg (fun x => log (f x)) ≤ log B := by
  have hh : p.avg (fun x => log (f x)-log B) ≤ p.avg (fun x => f x / B - 1) := by
    apply p.avg_mono
    intro x hx
    rw [← log_div (hf _ hx).ne' hB.ne']
    exact log_le_sub_one_of_pos (div_pos (hf _ hx) hB)
  rw [avg_sub,avg_const,avg_sub,avg_const,avg_div] at hh
  linarith [(div_le_one hB).mpr hb]

end Law
end Erdos89

end

/-!
# Entropy on a finite support and the coding bound
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89

variable {Ω α β γ δ : Type*}

namespace Law

variable (p : Law Ω) {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {W : Ω → δ}
    {x : Ω} {i : α} {r : ℝ}


def joint (X : Ω → α) (Y : Ω → β) := fun x => (X x,Y x)

def ent (X : Ω → α) : ℝ := p.avg (fun x => -log (p.mass X (X x)))

def cond (X : Ω → α) (Y : Ω → β) : ℝ := p.ent (joint X Y) - p.ent Y

def info (X : Ω → α) (Y : Ω → β) : ℝ := p.ent X + p.ent Y - p.ent (joint X Y)

def Determines (X : Ω → α) (Y : Ω → β) :=
  ∀ x ∈ p.space, ∀ y ∈ p.space, X x = X y → Y x = Y y

theorem fiber_joint (X : Ω → α) (Y : Ω → β) (i : α) (j : β) :
    p.fiber (joint X Y) (i,j) = (p.fiber X i).filter (fun x => Y x = j) := by
  ext x
  simp [fiber,joint,and_assoc]

theorem mass_subset {j : β} (hs : p.fiber X i ⊆ p.fiber Y j) : p.mass X i ≤ p.mass Y j :=
  sum_le_sum_of_subset_of_nonneg hs (fun _ h _ => (p.pos _ (p.mem_fiber.mp h).1).le)

theorem ent_mono (h : p.Determines X Y) : p.ent Y ≤ p.ent X := by
  apply p.avg_mono
  intro x hx
  apply neg_le_neg
  apply log_le_log (p.observed X hx)
  apply p.mass_subset
  intro y hy
  obtain ⟨hy,he⟩ := p.mem_fiber.mp hy
  exact p.mem_fiber.mpr ⟨hy,h y hy x hx he⟩

theorem ent_congr (h : ∀ x ∈ p.space, ∀ y ∈ p.space, X x = X y ↔ Y x = Y y) :
    p.ent X = p.ent Y :=
  le_antisymm (p.ent_mono (fun _ ha _ hb => (h _ ha _ hb).mpr))
    (p.ent_mono (fun _ ha _ hb => (h _ ha _ hb).mp))

theorem ent_map (X : Ω → α) (g : α → β) : p.ent (fun x => g (X x)) ≤ p.ent X :=
  p.ent_mono fun _ _ _ _ h => congrArg g h

theorem ent_const (i : α) : p.ent (fun _ => i) = 0 := by
  have he : p.mass (fun _ => i) i = 1 := by simp [mass,fiber,p.total]
  simp only [ent,he,log_one,neg_zero,avg_const]

theorem ent_nonneg (X : Ω → α) : 0 ≤ p.ent X :=
  (p.ent_const ()).symm.trans_le (p.ent_map X fun _ => ())

theorem ent_swap (X : Ω → α) (Y : Ω → β) : p.ent (joint X Y) = p.ent (joint Y X) :=
  p.ent_congr (by simp [joint,and_comm])

theorem ent_assoc (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    p.ent (joint (joint X Y) Z) = p.ent (joint X (joint Y Z)) :=
  p.ent_congr (by simp [joint,and_assoc])

theorem cond_nonneg (X : Ω → α) (Y : Ω → β) : 0 ≤ p.cond X Y :=
  sub_nonneg.mpr (p.ent_mono fun _ _ _ _ h => congrArg Prod.snd h)

theorem chain (X : Ω → α) (Y : Ω → β) : p.ent (joint X Y) = p.ent Y + p.cond X Y :=
  by rw [cond,add_sub_cancel]

theorem chain_cond (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    p.cond (joint X Y) Z = p.cond Y Z + p.cond X (joint Y Z) := by
  simp only [cond,ent_assoc]
  abel

theorem cond_avg (X : Ω → α) (Y : Ω → β) :
    p.cond X Y = p.avg (fun x => log (p.mass Y (Y x)) - log (p.mass (joint X Y) (X x,Y x))) := by
  rw [cond,avg_sub,ent,ent,avg_neg,avg_neg]
  unfold joint
  abel

/-- Cross entropy with respect to a finite reference of total mass at most B. -/
theorem coding {B : ℝ} {F : α → ℝ} (hB : 0 < B)
    (hf : ∀ i ∈ p.values X, 0 < F i) (hb : ∑ i ∈ p.values X, F i ≤ B) :
    p.ent X ≤ log B + p.avg (fun x => -log (F (X x))) := by
  let u (i : α) := F i / p.mass X i
  have hu (i) (hi : i ∈ p.values X) : 0 < u i := div_pos (hf _ hi) (p.mass_pos hi)
  have ht : p.avg (fun x => u (X x)) ≤ B := by
    rw [avg_factors]
    apply le_trans _ hb
    exact sum_le_sum fun i hi => le_of_eq (mul_div_cancel₀ _ (p.mass_pos hi).ne')
  have hv := p.log_mean hB (fun x hx => hu _ (p.val_mem _ hx)) ht
  have he : p.avg (fun x => log (u (X x))) = p.avg (fun x => log (F (X x))) + p.ent X := by
    rw [ent,← avg_add]
    apply p.avg_congr
    intro x hx
    exact log_div (hf _ (p.val_mem X hx)).ne' (p.observed X hx).ne'
  rw [he] at hv
  rw [avg_neg]
  linarith

theorem ent_bound (X : Ω → α) : p.ent X ≤ log (p.values X).card := by
  obtain ⟨x,hx⟩ := p.nonempty
  have hn : 0 < ((p.values X).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,p.val_mem _ hx⟩)
  simpa [avg_const] using p.coding (X:=X) (F:=fun _ => 1) hn (by simp) (by simp)

theorem ent_lower (h : ∀ x ∈ p.space, p.mass X (X x) ≤ exp (-r)) : r ≤ p.ent X := by
  apply p.le_avg
  intro x hx
  exact le_neg.mpr ((log_le_iff_le_exp (p.observed _ hx)).mpr (h _ hx))

end Law
end Erdos89

end

/-!
# Conditional coding, monotonicity, and marginal information
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89

variable {Ω α β γ δ : Type*}

namespace Law

variable (p : Law Ω) {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {W : Ω → δ}
    {x : Ω} {i : α} {r : ℝ}


def after (X : Ω → α) (Y : Ω → β) (j : β) := (p.fiber Y j).image X

theorem mem_after {j : β} :
    i ∈ p.after X Y j ↔ ∃ x ∈ p.space, Y x = j ∧ X x = i := by
  simp only [after,mem_image,mem_fiber,and_assoc]

theorem after_sub (X : Ω → α) (Y : Ω → β) (j) : p.after X Y j ⊆ p.values X :=
  image_subset_image (filter_subset ..)

theorem sub_after {j : β} {k : γ} (h : p.fiber Y j ⊆ p.fiber Z k) (X : Ω → α) :
    p.after X Y j ⊆ p.after X Z k := image_subset_image h

theorem after_fiber (X : Ω → α) (Y : Ω → β) (j : β) :
    (p.values (joint X Y)).filter (fun a => a.2 = j) =
      (p.after X Y j).image (fun i => (i,j)) := by
  ext ⟨i,l⟩
  simp only [mem_filter,mem_values,joint,Prod.mk.injEq,mem_image,mem_after]
  aesop

theorem total_after (X : Ω → α) (Y : Ω → β) (j : β) :
    ∑ i ∈ p.after X Y j, p.mass (joint X Y) (i,j) = p.mass Y j := by
  simp only [mass]
  have he (i) : p.fiber (joint X Y) (i,j) = (p.fiber Y j).filter fun x => X x = i := by
    ext x
    simp [joint,fiber,and_comm,and_assoc]
  simp_rw [he]
  exact sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem _ hx) _

theorem by_second (X : Ω → α) (Y : Ω → β) (F : α → β → ℝ) :
    ∑ a ∈ p.values (joint X Y), F a.1 a.2 =
      ∑ j ∈ p.values Y, ∑ i ∈ p.after X Y j, F i j := by
  have hm : ∀ a ∈ p.values (joint X Y), Prod.snd a ∈ p.values Y := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := p.mem_values.mp ha
    exact p.val_mem _ hx
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro j _
  rw [p.after_fiber, sum_image (fun i _ l _ h => (Prod.mk.inj h).1)]

theorem cond_coding {F : α → β → ℝ} {B : ℝ} (hB : 0 < B)
    (hf : ∀ x ∈ p.space, 0 < F (X x) (Y x))
    (hb : ∀ j ∈ p.values Y, ∑ i ∈ p.after X Y j, F i j ≤ B) :
    p.cond X Y ≤ log B + p.avg (fun x => -log (F (X x) (Y x))) := by
  let G (a : α × β) := F a.1 a.2 * p.mass Y a.2
  have hg : ∑ a ∈ p.values (joint X Y), G a ≤ B := by
    unfold G
    rw [p.by_second X Y (fun i j => F i j * p.mass Y j)]
    apply le_trans _ (show ∑ j ∈ p.values Y, B*p.mass Y j = B by
      rw [← mul_sum,p.mass_total,mul_one]).le
    apply sum_le_sum
    intro j hj
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hb j hj) (p.mass_nonneg _ _)
  have ht (a) (ha : a ∈ p.values (joint X Y)) : 0 < G a := by
    obtain ⟨x,hx,rfl⟩ := p.mem_values.mp ha
    exact mul_pos (hf x hx) (p.observed _ hx)
  have he : p.avg (fun x => -log (G (joint X Y x))) =
      p.avg (fun x => -log (F (X x) (Y x))) + p.ent Y := by
    rw [ent,← avg_add]
    apply p.avg_congr
    intro x hx
    simp only [G,joint,log_mul (hf _ hx).ne' (p.observed Y hx).ne',neg_add]
  have hu := p.coding hB ht hg
  rw [he] at hu
  unfold cond
  linarith

theorem cond_card {B : ℝ} (hB : 0 < B)
    (hb : ∀ j ∈ p.values Y, ((p.after X Y j).card:ℝ) ≤ B) :
    p.cond X Y ≤ log B := by
  simpa [avg_const] using p.cond_coding (X:=X) (Y:=Y) (F:=fun _ _ => 1)
    hB (by simp) (fun j hj => by simpa using hb j hj)

theorem cond_le (X : Ω → α) (Y : Ω → β) : p.cond X Y ≤ p.ent X := by
  have ht (j) (_ : j ∈ p.values Y) : ∑ i ∈ p.after X Y j, p.mass X i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (p.after_sub _ _ _) (fun _ _ _ => p.mass_nonneg _ _)).trans_eq
      (p.mass_total X)
  simpa [ent] using p.cond_coding (X:=X) (Y:=Y) (F:=fun i _ => p.mass X i)
    zero_lt_one (fun _ hx => p.observed _ hx) ht

theorem subadd (X : Ω → α) (Y : Ω → β) : p.ent (joint X Y) ≤ p.ent X + p.ent Y :=
  sub_le_iff_le_add.mp (p.cond_le _ _)

theorem info_nonneg (X : Ω → α) (Y : Ω → β) : 0 ≤ p.info X Y :=
  sub_nonneg.mpr (p.subadd ..)

theorem info_swap (X : Ω → α) (Y : Ω → β) : p.info X Y = p.info Y X := by
  rw [info,info,p.ent_swap,add_comm]

theorem cond_mono (X : Ω → α) (h : p.Determines Y Z) : p.cond X Y ≤ p.cond X Z := by
  obtain ⟨g,hg⟩ : ∃ g : β → γ, ∀ x ∈ p.space, Z x = g (Y x) := by
    obtain ⟨x,hx⟩ := p.nonempty
    have : Nonempty Ω := ⟨x⟩
    choose! f hf he using fun i hi => (p.mem_values (X:=Y) (i:=i)).mp hi
    exact ⟨fun i => Z (f i),fun y hy =>
      h y hy _ (hf _ (p.val_mem Y hy)) (he _ (p.val_mem Y hy)).symm⟩
  let F (i : α) (j : β) := p.mass (joint X Z) (i,g j) / p.mass Z (g j)
  have hf (x) (hx : x ∈ p.space) : 0 < F (X x) (Y x) := by
    unfold F
    rw [← hg _ hx]
    exact div_pos (p.observed (joint X Z) hx) (p.observed Z hx)
  have ht (j) (hj : j ∈ p.values Y) : ∑ i ∈ p.after X Y j, F i j ≤ 1 := by
    obtain ⟨x,hx,rfl⟩ := p.mem_values.mp hj
    unfold F
    rw [← sum_div,← hg _ hx,div_le_one (p.observed Z hx),← p.total_after X Z (Z x)]
    have hs : p.fiber Y (Y x) ⊆ p.fiber Z (Z x) := by
      intro y hy
      obtain ⟨hy,he⟩ := p.mem_fiber.mp hy
      exact p.mem_fiber.mpr ⟨hy,h _ hy _ hx he⟩
    exact sum_le_sum_of_subset_of_nonneg (p.sub_after hs X) (fun _ _ _ => p.mass_nonneg _ _)
  apply (p.cond_coding zero_lt_one hf ht).trans_eq
  rw [log_one,zero_add,p.cond_avg]
  apply p.avg_congr
  intro x hx
  unfold F
  rw [← hg _ hx,log_div (show p.mass (joint X Z) (X x,Z x) ≠ 0 from (p.observed (joint X Z) hx).ne') (p.observed Z hx).ne',neg_sub]

end Law
end Erdos89

end

/-!
# Entropy of binned observations
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89

variable {Ω α β γ δ : Type*}

namespace Law

variable (p : Law Ω) {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {W : Ω → δ}
    {x : Ω} {i : α} {r : ℝ}


theorem info_cond (X : Ω → α) (Y : Ω → β) : p.info X Y = p.ent X - p.cond X Y := by
  unfold info cond
  abel

theorem info_mono (h : p.Determines X Z) (h' : p.Determines Y W) :
    p.info Z W ≤ p.info X Y := by
  calc
    _ ≤ p.info Z Y := by
      rw [p.info_cond,p.info_cond]
      exact sub_le_sub_left (p.cond_mono _ h') _
    _ ≤ _ := by
      rw [p.info_swap,p.info_swap X,p.info_cond,p.info_cond]
      exact sub_le_sub_left (p.cond_mono _ h) _

theorem joint_lower (h : p.Determines X Z) (h' : p.Determines Y W) :
    p.ent Z + p.ent W - p.info X Y ≤ p.ent (joint Z W) := by
  have := p.info_mono h h'
  unfold info at *
  linarith

theorem cond_eq (X : Ω → α) (h : p.Determines Y Z) (h' : p.Determines Z Y) :
    p.cond X Y = p.cond X Z := le_antisymm (p.cond_mono X h) (p.cond_mono X h')

theorem cond_refine (h : p.Determines X Y) : p.cond X Y = p.ent X - p.ent Y := by
  rw [cond]
  congr 1
  apply p.ent_congr
  intro x hx y hy
  exact ⟨fun he => congrArg Prod.fst he,fun he => Prod.ext he (h _ hx _ hy he)⟩

theorem cond_join (h : p.Determines X Y) (Z : Ω → γ) :
    p.cond X (joint Y Z) = p.cond X Z - p.cond Y Z := by
  have he : p.ent (joint (joint X Y) Z) = p.ent (joint X Z) := by
    apply p.ent_congr
    intro x hx y hy
    simp only [joint,Prod.mk.injEq]
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,h _ hx _ hy e.1⟩,e.2⟩⟩
  rw [cond,cond,cond,← p.ent_assoc,he]
  abel

theorem ent_upper {s : Finset α} (h : ∀ x ∈ p.space, X x ∈ s) : p.ent X ≤ log s.card := by
  obtain ⟨x,hx⟩ := p.nonempty
  apply (p.ent_bound _).trans
  apply log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨_,p.val_mem X hx⟩))
  apply Nat.cast_le.mpr (card_le_card _)
  intro i hi
  obtain ⟨x,hx,rfl⟩ := p.mem_values.mp hi
  exact h _ hx

theorem cond_upper {s : β → Finset α}
    (h : ∀ x ∈ p.space, X x ∈ s (Y x)) (hb : ∀ j ∈ p.values Y, ((s j).card:ℝ) ≤ exp r) :
    p.cond X Y ≤ r := by
  apply le_trans _ (log_exp r).le
  apply p.cond_card (exp_pos _)
  intro j hj
  apply le_trans _ (hb j hj)
  apply Nat.cast_le.mpr (card_le_card _)
  intro i hi
  obtain ⟨x,hx,rfl,rfl⟩ := p.mem_after.mp hi
  exact h _ hx

theorem ent_cost (h : ∀ j ∈ p.values Y, ((p.after X Y j).card:ℝ) ≤ exp r) :
    p.ent X ≤ p.ent Y + r := by
  have hu := p.ent_mono (Y:=X) (X:=joint X Y) fun _ _ _ _ e => congrArg Prod.fst e
  rw [p.chain] at hu
  exact hu.trans (add_le_add le_rfl ((p.cond_card (exp_pos _) h).trans_eq (log_exp _)))

theorem ent_uniform {s : Finset Ω} (hs : s.Nonempty) :
    (uniform s hs).ent id = log s.card := by
  have hh : ∀ x ∈ (uniform s hs).space, -log ((uniform s hs).mass id (id x)) = log s.card := by
    intro x hx
    have he : s.filter (fun y => id y = id x) = {x} := by
      exact filter_eq' _ _ |>.trans (if_pos (show x ∈ s from hx))
    rw [uniform_mass,he,card_singleton,Nat.cast_one,one_div,log_inv,neg_neg]
  exact ((uniform s hs).avg_congr hh).trans ((uniform s hs).avg_const _)

theorem from_fibers {s : Finset Ω} (hs : s.Nonempty) (X : Ω → α)
    (h : ∀ i, ((s.filter fun x => X x = i).card:ℝ) ≤ exp r) :
    log s.card - r ≤ (uniform s hs).ent X := by
  apply (uniform s hs).ent_lower
  intro x hx
  rw [uniform_mass,neg_sub,exp_sub,exp_log (Nat.cast_pos.mpr (card_pos.mpr hs))]
  exact div_le_div_of_nonneg_right (h _) (Nat.cast_nonneg _)

end Law
end Erdos89

end

/-!
# Entropy of a matched pair in the real grid
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Scale
open Motion

variable {P S E : Finset ℂ} {R U : Finset Comparison} {q C v H : ℝ}
    {A : Finset Motion} {z : Comparison} {g : Motion}


open Law

theorem adjust_filter {α : Type*} {t : Finset α} {p : α → Prop}
    {d₁ d₂ : DecidablePred p} {b : ℝ} (h : ((@Finset.filter _ p d₁ t).card:ℝ) ≤ b) :
    ((@Finset.filter _ p d₂ t).card:ℝ) ≤ b := by
  rw [Subsingleton.elim d₂ d₁]
  exact h

namespace Sample

variable (s : Sample P E q A R)

include s in
theorem nonempty : R.Nonempty := by
  have hh : 0 ≤ toll P / 2 := by unfold toll; positivity
  exact card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (hh.trans_lt s.large))

def law := Law.uniform R s.nonempty

def source (z : Comparison) := z.1.1
def target (z : Comparison) := z.2.1

include s in
theorem left_mem (hz : z ∈ R) : left z ∈ E ×ˢ E :=
  (mem_matchesOf.mp (Motion.left_mem (s.all_mem hz))).1

include s in
theorem full (hr : Large P.card q C) : 3 * log P.card - q ≤ log R.card := by
  have hn : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hr.pos
  have hh : 0 < toll P / 2 := by unfold toll; positivity
  apply le_trans _ (log_le_log hh s.large.le)
  rw [toll,log_div (by positivity) (by norm_num),log_pow]
  push_cast
  linarith [hr.size,Real.log_two_lt_d9]

theorem pair (hr : Large P.card q C) : 2 * log P.card - 1001*q ≤ s.law.ent left := by
  have hn : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hr.pos
  apply le_trans _ (from_fibers (r:=1000*q+log P.card) s.nonempty left ?_)
  · linarith [s.full hr]
  intro a
  rw [exp_add,exp_log hn]
  exact adjust_filter (s.light a)

theorem dependence (hr : Large P.card q C) (he : E ⊆ P) :
    s.law.info source target ≤ 1001*q := by
  have h₁ : s.law.ent source ≤ log P.card :=
    s.law.ent_upper fun _ hz => he (mem_product.mp (s.left_mem hz)).1
  have h₂ : s.law.ent target ≤ log P.card :=
    s.law.ent_upper fun _ hz => he (mem_product.mp (s.left_mem hz)).2
  have h₃ : 2 * log P.card - 1001*q ≤ s.law.ent (joint source target) := s.pair hr
  unfold Law.info
  linarith

variable {α : Type*}

theorem entropy_of_cells (hr : Large P.card q C) (X : ℂ → α) {d : ℝ}
    (hb : ∀ a, ((E.filter fun x => X x = a).card:ℝ) ≤ exp (-d) * P.card) :
    2*d - 1001*q ≤ s.law.ent (joint (X ∘ source) (X ∘ target)) := by
  let Y := joint (X ∘ source) (X ∘ target)
  have hn : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hr.pos
  have he : ∀ j ∈ s.law.values Y,
      ((s.law.after left Y j).card:ℝ) ≤ exp (2*(-d+log P.card)) := by
    rintro ⟨a,b⟩ _
    have hs : s.law.after left Y (a,b) ⊆
        (E.filter fun x => X x = a) ×ˢ (E.filter fun x => X x = b) := by
      intro m hm
      obtain ⟨z,hz,hy,rfl⟩ := s.law.mem_after.mp hm
      have hh := mem_product.mp (s.left_mem hz)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hh.1,(Prod.mk.inj hy).1⟩,
        mem_filter.mpr ⟨hh.2,(Prod.mk.inj hy).2⟩⟩
    apply (Nat.cast_le.mpr (card_le_card hs)).trans
    rw [card_product,Nat.cast_mul,two_mul,exp_add,exp_add,exp_log hn]
    exact mul_le_mul (hb _) (hb _) (Nat.cast_nonneg _) (by positivity)
  have hh := (s.pair hr).trans (s.law.ent_cost he)
  change _ ≤ s.law.ent Y
  linarith

end Sample

open Sample

theorem RealGrid.pair_entropy (D : RealGrid P q) (hr : Large P.card q C)
    (s : Sample P D.E q D.A R) :
    2 * Fintype.card (D.γ × D.β) * D.T - 4*(D.T/level q 60) - 1001*q ≤
      s.law.ent (joint (stamps D.z D.T ∘ source) (stamps D.z D.T ∘ Sample.target)) := by
  have hv := s.entropy_of_cells hr (stamps D.z D.T)
    (d:=Fintype.card (D.γ × D.β) * D.T - 2*(D.T/level q 60))
    (fun a => by
      rw [neg_sub]
      exact adjust_filter (D.population a))
  linarith

end Erdos89.Scale

end
