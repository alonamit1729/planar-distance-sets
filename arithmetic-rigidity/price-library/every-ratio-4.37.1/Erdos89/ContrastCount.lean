module

public import Erdos89.FilterLoss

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

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

/-- Ignore coordinates in I and keep the coordinates outside I. -/
def Agrees (I : Finset ι) (x y : Space F) := ∀ i ∉ I, x i = y i
def look (I : Finset ι) (b : Space F → ℝ) (x : Space F) :=
  ∑ y with Agrees I x y, b y
def probed (I : Finset ι) (a b : Space F → ℝ) (g : Moves F) :=
  dot a (look I (pull g b))

def moduli (F : ι → Type*) [∀ i, Field (F i)] (I : Finset ι) : ℝ :=
  ∏ i ∈ I, (ringChar (F i):ℝ)

lemma moduli_pos (F : ι → Type*) [∀ i, Field (F i)] [∀ i, Fintype (F i)] (I : Finset ι) :
    0 < moduli F I := prod_pos (fun i _ => prime_pos (F i))

lemma agrees_empty : Agrees ∅ x y ↔ x = y := by simp [Agrees,funext_iff]
lemma look_empty (a : Space F → ℝ) : look ∅ a = a := by
  ext x
  simp [look,sum_filter,agrees_empty]
lemma probed_empty (a b : Space F → ℝ) (g : Moves F) :
    probed ∅ a b g = corr b a g := by
  rw [probed,look_empty,dot_symm]
  rfl

lemma look_nonneg (hb : ∀ y, 0 ≤ b y) (I : Finset ι) (x : Space F) : 0 ≤ look I b x :=
  sum_nonneg fun _ _ => hb _
lemma probed_nonneg (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y)
    (I : Finset ι) (g : Moves F) : 0 ≤ probed I a b g :=
  sum_nonneg fun _ _ => mul_nonneg (ha _) (look_nonneg (fun y => hb (g • y)) _ _)

lemma agrees_shift (hi : i ∉ I) (t : F i) :
    Agrees I (x+Pi.single i t) y ↔ Agrees (insert i I) x y ∧ t = y i-x i := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_,?_⟩
    · simp only [mem_insert,not_or] at hj
      simpa [Pi.single_eq_of_ne hj.1] using h j hj.2
    · have he := h i hi
      rw [Pi.add_apply,Pi.single_eq_same] at he
      exact eq_sub_of_add_eq' he
  · rintro ⟨h,rfl⟩ j hj
    by_cases he : j = i
    · subst j; simp
    · rw [Pi.add_apply,Pi.single_eq_of_ne he,add_zero]
      exact h j (by simp [he,hj])

lemma look_wide (hi : i ∉ I) (b : Space F → ℝ) (x : Space F) :
    wide i (look I b) x = look (insert i I) b x / (ringChar (F i):ℝ) := by
  simp only [wide,look,sum_filter,agrees_shift hi]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  by_cases h : Agrees (insert i I) x y <;> simp [h]

lemma wide_adjoint (i : ι) (a b : Space F → ℝ) :
    dot (wide i a) b = dot a (wide i b) := by
  unfold dot wide
  simp only [div_mul_eq_mul_div,mul_div_assoc',sum_mul,mul_sum,← sum_div]
  rw [sum_comm,sum_comm (s:=(univ : Finset (Space F))) (t:=(univ : Finset (F i)))]
  congr 1
  apply Fintype.sum_equiv (Equiv.neg (F i))
  intro t
  apply Fintype.sum_equiv (Equiv.addRight (Pi.single i t))
  intro x
  simp [Pi.single_neg]

lemma probed_wide (hi : i ∉ I) (a b : Space F → ℝ) (g : Moves F) :
    probed I (wide i a) b g = probed (insert i I) a b g / (ringChar (F i):ℝ) := by
  rw [probed,wide_adjoint,probed]
  simp only [dot,look_wide hi,mul_div_assoc',sum_div]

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

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

def err (a f : Space F → ℝ) (x : Space F) := |f x-a x|

lemma abs_est (a f : Space F → ℝ) (ha : ∀ x, 0 ≤ a x) (x : Space F) : |f x| ≤ err a f x + a x := by
  rw [err]
  have h := abs_sub_abs_le_abs_sub (f x) (a x)
  rw [abs_of_nonneg (ha x)] at h
  linarith

lemma point_error (hR : ∀ V ∈ R, Ray V) (ha : ∀ x, 0 ≤ a x)
    (f : Space F → ℝ) (x : Space F) :
    err a (cut i R f) x ≤ err a f x + ((R.card/(ringChar (F i):ℝ))*
      (err a f x + a x) + wide i (err a f + a) x) := by
  let v := err a f + a
  have hv (y) : |f y| ≤ v y := abs_est a f ha y
  have hm (U : Finset (F i)) : |mean i U f x| ≤ mean i U v x := by
    apply (mean_abs _ _ _ _).trans
    exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => hv _) (Nat.cast_nonneg _)
  change |f x - (∑ U ∈ R, mean i U f x) - a x| ≤ _
  rw [sub_right_comm]
  apply (abs_sub _ _).trans
  exact add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _ => hm _).trans
    (fan_bound hR (fun y => (abs_nonneg _).trans (hv y)) _)))

lemma probed_add (I : Finset ι) (a f b : Space F → ℝ) (g : Moves F) :
    probed I (a+f) b g = probed I a b g + probed I f b g := by
  simp only [probed,dot,Pi.add_apply,add_mul,sum_add_distrib]

lemma probed_mono (h : ∀ x, a x ≤ f x) (hb : ∀ x, 0 ≤ b x) (I : Finset ι) (g : Moves F) :
    probed I a b g ≤ probed I f b g := by
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x) ?_
  exact look_nonneg (fun y => hb (g • y)) _ _

lemma probed_cut (hR : ∀ V ∈ R, Ray V) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hi : i ∉ I) (f : Space F → ℝ) (g : Moves F) :
    probed I (err a (cut i R f)) b g ≤
      probed I (err a f) b g +
      (R.card/(ringChar (F i):ℝ) * (probed I (err a f) b g + probed I a b g) +
        (probed (insert i I) (err a f) b g + probed (insert i I) a b g) /
          (ringChar (F i):ℝ)) := by
  let c := (R.card:ℝ)/(ringChar (F i):ℝ)
  refine le_trans (probed_mono (f:=err a f + ((fun x => c*((err a f + a) x)) +
    wide i (err a f + a))) (point_error hR ha f) hb I g) ?_
  rw [probed_add,probed_add I _ (wide _ _),probed_wide hi,probed_add (insert i I),
    ← probed_add I]
  exact le_of_eq (by simp only [probed,dot,c,mul_sum,mul_assoc])

lemma probed_err (ha : ∀ x, 0 ≤ b x) (a f : Space F → ℝ) (g : Moves F) :
    corr b a g ≤ corr b f g + probed ∅ (err a f) b g := by
  rw [probed_empty,corr,corr,corr,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by unfold err; linarith [neg_le_abs (f x-a x)]) (ha _)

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

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

variable {d : ℝ}

def Contrast (d : ℝ) (a b : Space F → ℝ) (g : Moves F) :=
  ∀ I : Finset ι, I.Nonempty → probed I a b g ≤ moduli F I * (corr b a g/d)

def Close (J : Finset ι) (a f : Space F → ℝ) (d : ℝ) :=
  ∀ b : Space F → ℝ, (∀ x, 0 ≤ b x) → ∀ g : Moves F, Contrast d a b g →
  ∀ I : Finset ι, Disjoint I J → probed I (err a f) b g ≤
    moduli F I * (5^J.card * (corr b a g/d))

lemma corr_pos (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (g : Moves F) :
    0 ≤ corr b a g := sum_nonneg fun _ _ => mul_nonneg (hb _) (ha _)

lemma close_nil (ha : ∀ x, 0 ≤ a x) (hd : 1 ≤ d) : Close ∅ a a d := by
  intro b hb g _ I _
  have hh := corr_pos ha hb g
  have hh' := moduli_pos F I
  have hp : 0 < d := by linarith
  simp only [probed,dot,err,sub_self,abs_zero,zero_mul,sum_const_zero]
  positivity

lemma Contrast.normal (hg : Contrast d a b g)
    (hd : 1 ≤ d) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (I : Finset ι) :
    probed I a b g ≤ moduli F I * corr b a g := by
  rcases I.eq_empty_or_nonempty with h | h
  · subst I
    simp [probed_empty,moduli]
  · exact (hg I h).trans (mul_le_mul_of_nonneg_left
      (div_le_self (corr_pos ha hb _) hd) (moduli_pos F _).le)

lemma Close.next (h : Close J a f d) (ha : ∀ x, 0 ≤ a x) (hd : 1 ≤ d)
    (hR : ∀ V ∈ R, Ray V) (hr : R.card/(ringChar (F i):ℝ) ≤ 1/d) (hi : i ∉ J) :
    Close (insert i J) a (cut i R f) d := by
  intro b hb g hg I hI
  rw [disjoint_insert_right] at hI
  obtain ⟨hi',hI⟩ := hI
  have h' := h b hb g hg
  let W := 5^J.card * (corr b a g/d)
  let q := moduli F I
  have hq := moduli_pos F I
  have hv := corr_pos ha hb g
  have hd' : 0 < d := by linarith
  have hw : corr b a g/d ≤ W := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hw' : 0 ≤ W := le_trans (by positivity) hw
  have he : q * (corr b a g/d) ≤ q*W := mul_le_mul_of_nonneg_left hw hq.le
  have ht : moduli F (insert i I) = (ringChar (F i):ℝ)*q := prod_insert hi'
  have hh : (probed (insert i I) (err a f) b g + probed (insert i I) a b g) /
      (ringChar (F i):ℝ) ≤ q*W + q*W := by
    rw [div_le_iff₀ (prime_pos _)]
    refine le_trans (add_le_add (h' _ (disjoint_insert_left.mpr ⟨hi,hI⟩))
      (hg _ (insert_nonempty _ _))) ?_
    rw [ht]
    change _ * q * W + _ ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left he (prime_pos (F i)).le]
  have hs : R.card/(ringChar (F i):ℝ) * (probed I (err a f) b g + probed I a b g) ≤
      q*W + q*W := by
    rw [mul_add]
    refine add_le_add ?_ ?_
    · exact (mul_le_mul_of_nonneg_left (h' _ hI) (by positivity)).trans
        (mul_le_of_le_one_left (mul_nonneg hq.le hw') (hr.trans (one_div_le_one_div_of_le
          (by norm_num) hd |>.trans (by norm_num))))
    · refine (mul_le_mul hr (hg.normal hd ha hb I) (probed_nonneg ha hb _ _)
        (by positivity)).trans (le_trans (le_of_eq ?_) he)
      unfold q
      ring
  refine (probed_cut hR ha hb hi' f g).trans ?_
  rw [card_insert_of_notMem hi,pow_succ']
  apply le_trans (add_le_add (h' _ hI) (add_le_add hs hh))
  unfold q W
  exact le_of_eq (by ring)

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

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

variable {d : ℝ}

namespace Filtering
variable (u : Filtering a r P A Z L)
include u

lemma partial_amp (I : Finset ι) : amp Z I.card ≤ L := by
  have hz := u.zpos
  refine le_trans ?_ u.enough
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀
    (by linarith [u.scale])) (card_le_univ _)) hz.le

lemma overhead (hd : 1 ≤ d) (hL : d ≤ L) (i : ι) :
    (selected a r Z i).card/(ringChar (F i):ℝ) ≤ 1/d := by
  rw [div_le_div_iff₀ (prime_pos _) (by linarith),one_mul]
  have h : 1 ≤ L := by linarith
  exact (mul_le_mul (u.rank i) hL (by linarith) (by linarith)).trans
    (by rw [← sq]; exact (pow_le_pow_right₀ h (by decide : 2 ≤ 18)).trans (u.prime i))

theorem construct (hd : 1 ≤ d) (hL : d ≤ L) (I : Finset ι) :
    ∃ f : Space F → ℝ, Close I a f d ∧ Caps f r P (amp Z I.card) ∧
      sqMass f ≤ r*A^2 + I.card * (r/Z^10) ∧
      ∀ j U, Ray U → (j ∈ I ∨ U ∉ selected a r Z j) →
       sqMass (mean j U f) ≤ r/Z^9 + I.card*(r/Z^10) := by
  have hr := u.pos
  have hz := u.zpos
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨a,close_nil u.nonneg hd,?_,?_,?_⟩
    · simpa [amp] using u.input.up u.pos u.height u.cheap
    · simpa using u.input.energy u.prior
    · intro j U hu h
      have h' : U ∉ selected a r Z j := h.resolve_left (notMem_empty _)
      simp only [card_empty,Nat.cast_zero,zero_mul,add_zero]
      exact le_of_not_ge fun h => h' (mem_filter.mpr ⟨mem_univ _,hu,h⟩)
  | @insert i I hi ih =>
    obtain ⟨f,hc,hf,he,hq⟩ := ih
    let R := selected a r Z i
    have hR : ∀ U ∈ R, Ray U := fun _ => selected_ray
    have hf' := hf.up u.pos u.height (u.partial_amp I)
    refine ⟨cut i R f,hc.next u.nonneg hd hR (u.overhead hd hL _) hi,?_,?_,?_⟩
    · refine (hf.cut hR).up u.pos u.height ?_
      unfold amp
      rw [card_insert_of_notMem hi,pow_succ (Z^13),← mul_assoc]
      exact mul_le_mul_of_nonneg_left (u.growth i) (by positivity)
    · rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      exact (u.increase hf' _).trans (by linarith only [he])
    · intro j U hU hh
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      by_cases hv : j ∈ I ∨ U ∉ selected a r Z j
      · rw [mean_cut]
        exact (u.increase (hf'.average hU) _).trans (by linarith only [hq j U hU hv])
      push Not at hv
      have e : j = i := (mem_insert.mp (hh.resolve_right (not_not.mpr hv.2))).resolve_right hv.1
      subst j
      exact (u.hits hf' hv.2).trans (by
        rw [add_mul,one_mul,← add_assoc]
        exact le_add_of_nonneg_left (by positivity))

end Filtering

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

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

variable {d : ℝ}

namespace Filtering
variable (u : Filtering a r P A Z L)
include u

theorem finish (hd : 2*(5:ℝ)^Fintype.card ι ≤ d) (hL : d ≤ L) :
    ∃ f : Space F → ℝ, Caps f r P L ∧ sqMass f ≤ r*(A^2+1) ∧ Quiet f r Z ∧
      ∀ b : Space F → ℝ, (∀ x, 0 ≤ b x) → ∀ g : Moves F, Contrast d a b g →
        corr b a g / 2 ≤ corr b f g := by
  have hd' : 1 ≤ d := by
    have : 1 ≤ (5:ℝ)^Fintype.card ι := one_le_pow₀ (by norm_num)
    linarith
  obtain ⟨f,hc,hf,he,hq⟩ := u.construct hd' hL univ
  have hz := u.zpos
  have hz' := u.scale
  have hr := u.pos
  have hh : (univ : Finset ι).card * (r/Z^10) ≤ r/Z^9 := by
    rw [card_univ]
    refine (mul_le_mul_of_nonneg_right u.dim (by positivity)).trans ?_
    exact le_of_eq (by field_simp)
  refine ⟨f,hf.up hr u.height (u.partial_amp _),?_,?_,?_⟩
  · have hh' := hh.trans (div_le_self hr.le (one_le_pow₀ (by linarith)))
    linarith
  · intro i U hu
    apply (hq i U hu (Or.inl (mem_univ _))).trans
    refine (add_le_add le_rfl hh).trans ?_
    field_simp
    linarith
  · intro b hb g hg
    have hh' := hc b hb g hg ∅ (by simp)
    simp only [moduli,prod_empty,one_mul,card_univ] at hh'
    have hh₁ := corr_pos u.nonneg hb g
    have hh₂ : 5^Fintype.card ι * (corr b a g/d) ≤ corr b a g/2 := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
      linarith only [mul_le_mul_of_nonneg_right hd hh₁]
    linarith only [hh',hh₂,probed_err hb a f g]

end Filtering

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

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

variable {d : ℝ}

variable {l : ℕ}

theorem Costs.contrast_count (u : Costs (Fintype.card ι) n l P T L Z K L r)
    (v : Filtering a r P A Z L) (hb : ∀ x, 0 ≤ b x)
    (hb' : sqMass b ≤ r*K) (hA : A^2+1 ≤ K)
    (hd : 2*(5:ℝ)^Fintype.card ι ≤ d) (hd' : d ≤ L)
    (hS : ∀ g ∈ S, 2*(r/K) ≤ corr b a g ∧ Contrast d a b g)
    (hp : ∀ i, T^4 < (ringChar (F i):ℝ))
    (hchar : Function.Injective (fun i => ringChar (F i))) :
    (S.card:ℝ) ≤ r*T^(82+2*Fintype.card ι) := by
  obtain ⟨f,hf,he,hq,hh⟩ := v.finish hd hd'
  refine u.quiet_count hf (he.trans (mul_le_mul_of_nonneg_left hA v.pos.le)) hb' ?_ hp hchar hq
  intro g hg
  obtain ⟨h₁,h₂⟩ := hS _ hg
  exact (show r/K ≤ corr b a g / 2 by linarith).trans (hh _ hb _ h₂)

end Erdos89.Symmetry

end
