module

public import Erdos89.PureShift

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

theorem inject_sum {α β : Type*} [DecidableEq β] {A : Finset α} {B : Finset β}
    (e : α → β) (he : Set.MapsTo e ↑A ↑B) (hi : Set.InjOn e ↑A) (f : β → ℝ)
    (h : ∀ x, 0 ≤ f x) : ∑ x ∈ A, f (e x) ≤ ∑ x ∈ B, f x := by
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr he) (fun _ _ _ => h _)

/-- Right multiplication by translations averages an arbitrary nonnegative
    payoff on B into the bounded product set. -/
theorem Control.average (w : Control H B z K T n)
    (hk : 1+k ≤ total n (Fintype.card ι)) (hD : ∀ t ∈ D, trans t ∈ H^k)
    (p : Moves F → ℝ) (hp : ∀ g, 0 ≤ p g) (hm : 0 ≤ M)
    (hs : ∀ g, ∑ t ∈ D, p (g * (trans t)⁻¹) ≤ M) :
    D.card * (∑ g ∈ B, p g) ≤ B.card * T * M := by
  have hh (t) (ht : t ∈ D) : (∑ g ∈ B, p g) ≤ ∑ u ∈ H^(1+k), p (z*u*(trans t)⁻¹) := by
    have he : Set.MapsTo (fun g => z⁻¹*g*trans t) ↑B ↑(H^(1+k)) := by
      intro g hg
      rw [pow_add,pow_one]
      exact mul_mem_mul (w.c.sub g hg) (hD t ht)
    have hi : Function.Injective (fun g => z⁻¹*g*trans t) :=
      fun _ _ h => mul_left_cancel (mul_right_cancel h)
    have h := inject_sum _ he hi.injOn (fun u => p (z*u*(trans t)⁻¹)) (fun _ => hp _)
    simp only [← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] at h
    exact h
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum hh).trans ?_
  rw [sum_comm]
  have hc := sum_le_card_nsmul (H^(1+k))
    (fun g => ∑ t ∈ D, p (z*g*(trans t)⁻¹)) M (fun _ _ => hs _)
  rw [nsmul_eq_mul] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (w.size _ hk) hm)

def absCorr (b a : Space F → ℝ) (g : Moves F) := corr (fun x => |b x|) (fun x => |a x|) g

lemma absCorr_nn (b a : Space F → ℝ) (g : Moves F) : 0 ≤ absCorr b a g :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

lemma le_absCorr (b a : Space F → ℝ) (g : Moves F) : |corr b a g| ≤ absCorr b a g := by
  unfold corr
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => (abs_mul _ _).le)

lemma sum_absCorr (b a : Space F → ℝ) (g : Moves F)
    (hs : ∀ x, ∑ t ∈ D, |a (x+t)| ≤ M) :
    ∑ t ∈ D, absCorr b a (g * (trans t)⁻¹) ≤ M * mass b := by
  have he (t : Space F) : absCorr b a (g * (trans t)⁻¹) =
      ∑ x, |a (g⁻¹ • x + t)| * |b x| := by
    unfold absCorr
    rw [← corr_inv]
    simp only [mul_inv_rev, inv_inv, corr, mul_smul, trans_act]
  simp_rw [he]
  rw [sum_comm]
  unfold mass
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hs _) (abs_nonneg _)

theorem Control.shift_count (w : Control H B z K T n)
    (hk : 1+k ≤ total n (Fintype.card ι)) (hD : ∀ t ∈ D, trans t ∈ H^k)
    (hs : ∀ x, ∑ t ∈ D, |f (x+t)| ≤ M) (hm : 0 ≤ M)
    (hf : mass f ≤ r*T) (hr : 0 < r) (hb : B ⊆ rich (Moves F) f r T)
    (hp : 0 < (B.card:ℝ)) :
    (D.card:ℝ) ≤ T^3*M := by
  have ht : 0 < T := by linarith [w.scale]
  have h := w.average hk hD (absCorr f f) (absCorr_nn _ _) (M:=M*(r*T))
    (by positivity) (fun g => (sum_absCorr f f g hs).trans
      (mul_le_mul_of_nonneg_left hf hm))
  have h' : B.card * (r/T) ≤ ∑ g ∈ B, absCorr f f g := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun g hg => (mem_rich.mp (hb hg)).trans
      ((le_abs_self _).trans (le_absCorr _ _ _))
  apply le_of_mul_le_mul_right _ (show 0 < (B.card:ℝ)*(r/T) by positivity)
  refine (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)).trans (h.trans ?_)
  apply le_of_eq
  field_simp

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {U V : Finset F} {x y a b : F}

def base (F : Type*) [Field F] [Fintype F] := univ.filter (fun x : F => x ∈ (⊥ : Subfield F))

lemma in_base : x ∈ base F ↔ x ∈ (⊥ : Subfield F) := by simp [base]

lemma base_card (F : Type*) [Field F] [Fintype F] : (base F).card = ringChar F := by
  let : Fact (Nat.Prime (ringChar F)) := ⟨CharP.prime_ringChar _⟩
  have he : (↥(base F)) ≃ (⊥ : Subfield F) :=
    Equiv.subtypeEquiv (Equiv.refl F) (fun _ => in_base)
  rw [← Fintype.card_coe,← Nat.card_eq_fintype_card,Nat.card_congr he]
  exact Subfield.card_bot F _

lemma base_nat (hx : x ∈ (⊥ : Subfield F)) : ∃ k : ℕ, (k : F) = x := by
  let p := ringChar F
  let : Fact (Nat.Prime p) := ⟨CharP.prime_ringChar _⟩
  let : Algebra (ZMod p) F := ZMod.algebra F p
  rw [Subfield.bot_eq_of_zMod_algebra p] at hx
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a.val,by rw [← map_natCast (algebraMap (ZMod p) F),ZMod.natCast_zmod_val]⟩

lemma subfield_square {E : Subfield F} (hx : x ∈ E) (hne : x ∉ (⊥ : Subfield F))
    (h : ∀ y ∈ E, y ∈ V) : (ringChar F)^2 ≤ V.card := by
  rw [← base_card,sq,← card_product]
  let P := (⊥ : Subfield F)
  have he : ∀ a ∈ base F, a ∈ E := fun _ ha => (show P ≤ E from bot_le) (in_base.mp ha)
  refine card_le_card_of_injOn (mix x) ?_ ?_
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact h _ (E.add_mem (he _ ha) (E.mul_mem hx (he _ hb)))
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq hm
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨hc,hd⟩ := mem_product.mp hq
    change a + x*b = c + x*d at hm
    by_cases he' : b = d
    · rw [he'] at hm
      exact Prod.ext (add_right_cancel hm) he'
    · have hh : x = (c-a)/(b-d) := (eq_div_iff (sub_ne_zero.mpr he')).mpr
        (by linear_combination hm)
      apply False.elim
      apply hne
      rw [hh]
      exact P.div_mem (P.sub_mem (in_base.mp hc) (in_base.mp ha))
        (P.sub_mem (in_base.mp hb) (in_base.mp hd))

def line (x : F) := (base F).image fun a => a*x
def Ray (U : Finset F) := ∃ x : F, x ≠ 0 ∧ U = line x

lemma mem_line : a ∈ line x ↔ ∃ c ∈ (⊥ : Subfield F), c*x = a := by
  simp only [line,mem_image,in_base]

lemma Ray.card (h : Ray U) : U.card = ringChar F := by
  obtain ⟨x,hx,rfl⟩ := h
  exact (card_image_of_injOn (mul_left_injective₀ hx).injOn).trans (base_card _)

lemma Ray.zero (h : Ray U) : 0 ∈ U := by
  obtain ⟨x,_,rfl⟩ := h
  exact mem_line.mpr ⟨0,zero_mem _,zero_mul _⟩

lemma Ray.sub (h : Ray U) (hx : x ∈ U) (hy : y ∈ U) : x-y ∈ U := by
  obtain ⟨t,_,rfl⟩ := h
  obtain ⟨a,ha,rfl⟩ := mem_line.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_line.mp hy
  exact mem_line.mpr ⟨a-b,sub_mem ha hb,sub_mul _ _ _⟩

lemma Ray.mul (h : Ray U) (ha : a ∈ (⊥ : Subfield F)) (hx : x ∈ U) : a*x ∈ U := by
  obtain ⟨t,_,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := mem_line.mp hx
  exact mem_line.mpr ⟨_,mul_mem ha hb,mul_assoc _ _ _⟩

lemma Ray.det (h : Ray U) (hx : x ∈ U) (hx' : x ≠ 0)
    (hy : y ∈ U) : y/x ∈ (⊥ : Subfield F) := by
  obtain ⟨t,ht,rfl⟩ := h
  obtain ⟨a,ha,rfl⟩ := mem_line.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_line.mp hy
  rw [mul_div_mul_right _ _ ht]
  exact Subfield.div_mem _ hb ha

lemma Ray.unique (hu : Ray U) (hv : Ray V) (hx : x ∈ U) (hy : x ∈ V) (hn : x ≠ 0) : U = V := by
  refine eq_of_subset_of_card_le ?_ (by rw [hu.card,hv.card])
  intro y h
  simpa only [div_mul_cancel₀ _ hn] using hv.mul (hu.det hx hn h) hy

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

def SliceBound (f : Space F → ℝ) (i : ι) (M : ℝ) :=
  ∀ x, ∑ y : F i, |f (x + Pi.single i y)| ≤ M

lemma Solo.single (h : Solo i t) : Pi.single i (t i) = t := by
  ext j
  by_cases hj : j = i
  · subst j; rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj,h _ (Ne.symm hj)]

lemma SliceBound.sum (h : SliceBound f i M)
    (hD : ∀ t ∈ D, Solo i t) (x : Space F) : ∑ t ∈ D, |f (x+t)| ≤ M := by
  refine le_trans ?_ (h x)
  have hi : Set.InjOn (fun t : Space F => t i) ↑D := by
    intro u hu v hv he
    exact (hD u hu).single.symm.trans ((congrArg (Pi.single i) he).trans (hD v hv).single)
  have hh := inject_sum _ (fun _ _ => mem_univ _) hi
    (fun y => |f (x+Pi.single i y)|) (fun _ => abs_nonneg _)
  refine le_trans (le_of_eq ?_) hh
  exact sum_congr rfl fun t ht => by rw [(hD t ht).single]

lemma total_ge (n m : ℕ) : 1 + extent n m ≤ total n m := by
  unfold total
  rw [mul_add,mul_one]; omega

structure Strong (H B : Finset (Moves F)) (z : Moves F) (K T : ℝ) (n : ℕ)
    (f : Space F → ℝ) (r : ℝ) : Prop extends Control H B z K T n where
  richB : B ⊆ rich (Moves F) f r T
  pos : 0 < r
  many : 0 < (B.card:ℝ)
  weightBound : mass f ≤ r*T

lemma Strong.section_count (w : Strong H B z K T n f r) (i : ι) (b : Bool)
    (hm : 0 ≤ M) (hs : b = true → SliceBound f i M) (ha : b = false → mass f ≤ M) :
    ((sectionAt H (extent n (Fintype.card ι)) i b).card:ℝ) ≤ T^3*M := by
  refine w.toControl.shift_count (total_ge _ _) (fun t ht =>
    mem_shifts.mp (mem_filter.mp ht).1) ?_ hm w.weightBound w.pos w.richB w.many
  intro x
  by_cases h : b = false
  · refine le_trans ?_ (ha h)
    exact inject_sum (fun t => x+t) (fun _ _ => mem_univ _)
      (add_right_injective x).injOn (fun u => |f u|) (fun _ => abs_nonneg _)
  · have h' : b = true := by simp_all only [Bool.not_eq_false]
    exact (hs h').sum (D:=sectionAt H (extent n (Fintype.card ι)) i b) (fun t ht => (mem_filter.mp ht).2 h') x

lemma Strong.prime_slopes (w : Strong H B z K T n f r) (hi : Active H T i)
    (b : Bool) (e : b = true → Separates H T n)
    (hu : ((sectionAt H (extent n (Fintype.card ι)) i b).card:ℝ) < (ringChar (F i):ℝ)^2)
    (hg : g ∈ H) : (g i).slope ∈ (⊥ : Subfield (F i)) := by
  obtain ⟨E,v,hv,hh,_,ha⟩ := w.toControl.access hi b e
  by_contra hn
  let D := sectionAt H (extent n (Fintype.card ι)) i b
  have hs : ∀ a ∈ E, a ∈ D.image (fun t => t i / v) := by
    intro a h
    obtain ⟨t,ht,ht'⟩ := ha a h
    exact mem_image.mpr ⟨t,ht,by rw [ht',mul_div_cancel_right₀ _ hv]⟩
  have h := (subfield_square (hh _ hg) hn hs).trans card_image_le
  exact (not_le.mpr hu) (by exact_mod_cast h)

structure Direction (H : Finset (Moves F)) (n : ℕ) (i : ι) (V : Finset (F i)) : Prop where
  line : Ray V
  move : ∀ y ∈ V, trans (Pi.single i y : Space F) ∈ H^(extent n (Fintype.card ι))
  prime : ∀ g ∈ H, (g i).slope ∈ (⊥ : Subfield (F i))

theorem Strong.direction (w : Strong H B z K T n f r) (hi : Active H T i)
    (e : Separates H T n) (hm : 0 ≤ M) (hs : SliceBound f i M)
    (hp : T^3*M < (ringChar (F i):ℝ)^2) :
    ∃ V, Direction H n i V := by
  obtain ⟨E,v,hv,_,_,ha⟩ := w.toControl.access hi true (fun _ => e)
  have hu := (w.section_count i true hm (fun _ => hs) (by simp)).trans_lt hp
  refine ⟨line v,⟨v,hv,rfl⟩,?_,fun _ => w.prime_slopes hi true (fun _ => e) hu⟩
  intro y hy
  obtain ⟨c,hc,rfl⟩ := mem_line.mp hy
  obtain ⟨t,ht,ht'⟩ := ha c ((show (⊥ : Subfield (F i)) ≤ E from bot_le) hc)
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  rw [← ht',(he rfl).single]
  exact mem_shifts.mp ht

end Erdos89.Symmetry

end
