module

public import Erdos89.ForcedResidues

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ps : ι → Place F.K}
    {axes : ι → Pair P F} {c : ι → Bool} {m : ℕ}

def Single (E : Finset ℂ) (T : Pair P F) (p : Place F.K) (k B : ℝ) :=
  ∀ b D, D ⊆ E → (∀ x ∈ D, ∀ y ∈ D, (T b).residue p x = (T b).residue p y) →
    (D.card:ℝ)*k ≤ B

lemma Single.sub (h : Single E T p R M) (ha : A ⊆ E) : Single A T p R M :=
  fun b D hd => h b _ (hd.trans ha)

lemma Single.weaken (h : Single E T p R M) (hr : r ≤ R) (hm : M ≤ N) :
    Single E T p r N :=
  fun b D hd hx => (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans ((h b D hd hx).trans hm)

lemma Single.bin_size (h : Single E T p (w^100) (N*Z^500)) (hz : 1 ≤ Z)
    (hw : Z^1024 ≤ w) (hn : 0 ≤ N) (b : Bool) (a : Res p) :
    ((bin E ((T b).residue p) a).card:ℝ) ≤ N/w^80 := by
  have hw' := (one_le_pow₀ hz).trans hw
  have hh := h b _ (bin_sub E ((T b).residue p) a) (fun _ hx _ hy =>
    (mem_bin.mp hx).2.trans (mem_bin.mp hy).2.symm)
  have hs : Z^500 ≤ w^20 := (pow_le_pow_right₀ hz (by decide)).trans
    (hw.trans (le_self_pow₀ hw' (by decide)))
  apply (le_div_iff₀ (by positivity : 0 < w^80)).mpr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < w^20)
  rw [mul_assoc,← pow_add]
  exact hh.trans (mul_le_mul_of_nonneg_left hs hn)

abbrev Fields (ps : ι → Place F.K) := fun i => Res (ps i)

def vec (axes : ι → Pair P F) (ps : ι → Place F.K) (c : ι → Bool) (x : ℂ) :
    Space (Fields ps) := fun i => (axes i (c i)).residue (ps i) x

def turn (o : Bool) (c : ι → Bool) : ι → Bool := fun i => side o (c i)

def SplitAt (U : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K) (o : Bool)
    (g : Motion) := Movable o U g ∧ ¬ ∀ i, Straight (axes i) (ps i) o g

lemma split_exceptions (hu : U ⊆ P) (he : E ⊆ U) (hz : 1 ≤ Z)
    (hw : Z^1024 ≤ w) (hn : 0 ≤ N)
    (hc : (Fintype.card ι:ℝ)*2 ≤ Z/1024)
    (hi : ∀ i, U ⊆ (axes i).common (ps i) P)
    (hs : ∀ i, Single E (axes i) (ps i) (w^100) (N*Z^500)) (o : Bool) :
    Exceptions o E N Z w (SplitAt U axes ps o) := by
  refine ⟨ι × Bool,inferInstance,(fun j => Res (ps j.1)),
    (fun j => (axes j.1 j.2).residue (ps j.1)),
    (fun j => (axes j.1 (side o (!j.2))).residue (ps j.1)),?_,
    (fun j => (hs j.1).bin_size hz hw hn j.2),
    (fun j => (hs j.1).bin_size hz hw hn _),?_⟩
  · simpa using hc
  · rintro g ⟨hg,hh⟩
    obtain ⟨i,ht⟩ := not_forall.mp hh
    obtain ⟨b,hb⟩ := tilt_force hg hu he (hi i) ht
    exact ⟨(i,b),hb⟩

lemma vec_affine (h : Movable o U g) (hu : U ⊆ P) (he : E ⊆ U)
    (hi : ∀ i, U ⊆ (axes i).common (ps i) P)
    (ht : ∀ i, Straight (axes i) (ps i) o g) (c : ι → Bool) :
    ∃ ρ : Moves (Fields ps), Aligns o E E (vec axes ps c) (vec axes ps (turn o c)) g (ρ • ·) := by
  choose ρ _ hρ using fun i => (ht i).affine h hu (hi i) (c i)
  exact ⟨ρ,fun x hx => funext fun i => hρ i _ (hit_sub he hx)⟩
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ps : ι → Place F.K}
    {axes : ι → Pair P F} {c : ι → Bool} {m : ℕ}

lemma vec_target (h : Movable o U g) (hu : U ⊆ P) (he : E ⊆ U)
    (hi : ∀ i, U ⊆ (axes i).common (ps i) P) (ha : A ⊆ E)
    (hc : Constant (vec axes ps c) A univ) :
    ∃ c', Forced o A E g (vec axes ps c') := by
  have hh (i) : ∃ b, Forced o A E g ((axes i b).residue (ps i)) := by
    by_cases ht : Straight (axes i) (ps i) o g
    · obtain ⟨ρ,_,hρ⟩ := ht.affine h hu (hi i) (c i)
      refine ⟨side o (c i),?_⟩
      rcases A.eq_empty_or_nonempty with h₀|⟨y,hy⟩
      · exact ⟨0,by simp [hit,h₀]⟩
      refine ⟨ρ • (vec axes ps c y i),fun x hx => ?_⟩
      have ht' := hρ x (mem_filter.mpr ⟨he (ha (mem_filter.mp hx).1),he (mem_filter.mp hx).2⟩)
      exact ht'.trans (congrArg (ρ • ·) (hc x (mem_filter.mp hx).1 y hy i (mem_univ i)))
    · obtain ⟨b,_,a,hb⟩ := tilt_force h hu he (hi i) ht
      exact ⟨_,a,fun x hx => hb _ (mem_filter.mpr ⟨ha (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)⟩
  unfold Forced at hh
  choose c' a ha' using hh
  exact ⟨c',a,fun _ hx => funext fun i => ha' i _ hx⟩

def duplex (T : Pair P F) (p : Place F.K) (c : Bool) (x : ℂ) : Space (Twin (Res p)) :=
  fun b => (T (side c b)).residue p x

lemma side_pair (o c b : Bool) : side o (side c b) = side (side o c) b := by
  cases o <;> cases c <;> cases b <;> rfl

lemma opposite (c b : Bool) : side c (!b) = !(side c b) := by
  cases c <;> cases b <;> rfl

lemma same_side (c b : Bool) : side c (side c b) = b := by
  cases c <;> cases b <;> rfl

lemma Straight.dual (ht : Straight T p o g) (h : Movable o U g) (hu : U ⊆ P)
    (he : E ⊆ U) (hi : U ⊆ T.common p P) (c : Bool) :
    ∃ ρ : Moves (Twin (Res p)), Reciprocal ρ ∧
      Aligns o E E (duplex T p c) (duplex T p (side o c)) g (ρ • ·) := by
  choose ρ hs hρ using fun b => ht.affine h hu hi (side c b)
  refine ⟨ρ,?_,?_⟩
  · change (ρ false).slope * (ρ true).slope = 1
    rw [hs,hs,← red_mul (ht _).le (ht _).le,
      show side c true = !(side c false) from opposite c false,mult_pair T h hu,red_one]
  · intro x hx
    apply funext
    intro b
    have hy := hρ b _ (hit_sub he hx)
    rw [side_pair] at hy
    exact hy

lemma Aligns.forces {ι : Type} [Fintype ι] {V : ι → Type}
    {X Y : ℂ → Space V} {σ : Space V → Space V} (h : Aligns o E E X Y g σ)
    (ha : A ⊆ E) (hne : A.Nonempty) (hc : Constant X A univ) :
    Forced o A E g Y := by
  obtain ⟨y,hy⟩ := hne
  refine ⟨σ (X y),fun x hx => ?_⟩
  exact (h _ (mem_filter.mpr ⟨ha (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)).trans
    (congrArg σ (funext fun i => hc x (mem_filter.mp hx).1 y hy i (mem_univ _)))
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

variable {m : ℕ}

/-- Numerical conditions common to all tests in a single interval. -/
structure Window (m : ℕ) (N Z w H M : ℝ) : Prop where
  dim : 2 ≤ m
  base : 2048 ≤ Z
  far : Z^1024 ≤ w
  large : w^100 ≤ M
  size : M ≤ N
  reserve : M*Z^202 ≤ H
  dims : (m:ℝ)*2 ≤ Z/1024
  parts : (2:ℝ)^m ≤ Z/1024
  weight : (2:ℝ)*5^m ≤ Z
  powers : ((2:ℝ)*5^m)^m ≤ Z
  ready : Adequate (2*m) (Z^1024) (w^100)

namespace Window
variable (a : Window m N Z w H M)
include a

lemma z1 : 1 ≤ Z := by linarith [a.base]
lemma zp : 0 < Z := zero_lt_one.trans_le a.z1
lemma zpow {n : ℕ} (h : n ≤ 1024) : Z^n ≤ w :=
  (pow_le_pow_right₀ a.z1 h).trans a.far
lemma zw : Z ≤ w := (le_self_pow₀ a.z1 (by decide)).trans a.far
lemma w1 : 1 ≤ w := a.z1.trans a.zw
lemma wp : 0 < w := zero_lt_one.trans_le a.w1
lemma mp : 0 < M := (pow_pos a.wp _).trans_le a.large
lemma np : 0 < N := a.mp.trans_le a.size
lemma fee : 10 ≤ Z^1024 :=
  le_trans (by linarith [a.base] : 10 ≤ Z) (le_self_pow₀ a.z1 (by decide))
lemma room : w^80 ≤ N :=
  (pow_le_pow_right₀ a.w1 (by decide)).trans (a.large.trans a.size)
lemma start : w^50 ≤ H :=
  (pow_le_pow_right₀ a.w1 (by decide)).trans (a.large.trans
    ((le_mul_of_one_le_right a.mp.le (one_le_pow₀ a.z1)).trans a.reserve))
lemma budget (h : r ≤ M*Z^2) : r*Z^200 ≤ H := by
  apply le_trans (mul_le_mul_of_nonneg_right h (pow_nonneg a.zp.le _))
  rw [mul_assoc,← pow_add]
  exact a.reserve
lemma sufficient (h : r ≤ M) : r*Z^200 ≤ H :=
  a.budget (h.trans (le_mul_of_one_le_right a.mp.le (one_le_pow₀ a.z1)))
lemma high (h : r ≤ w^210) : r ≤ (w^100)^(2*m) := by
  rw [← pow_mul]
  exact h.trans (pow_le_pow_right₀ a.w1 (by have := a.dim; omega))
lemma label_count {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ m) :
    (Fintype.card (ι → Bool):ℝ) ≤ Z/1024 := by
  rw [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans a.parts
lemma defects {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ m) :
    (Fintype.card ι:ℝ)*2 ≤ Z/1024 :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num : (0:ℝ) ≤ 2)).trans a.dims
lemma massFloor (hr : 0 < r) (h : N/r*w^100 ≤ N*Z^500) : w^100 ≤ r*Z^500 := by
  have hn := a.np
  rw [div_mul_eq_mul_div,div_le_iff₀ hr,mul_assoc] at h
  rw [mul_comm r]
  exact le_of_mul_le_mul_left h hn
lemma thin (hr : 0 < r) (h : w^100 ≤ r*Z^500) : w^80 ≤ r := by
  have hw := a.wp
  apply le_of_mul_le_mul_right _ (pow_pos hw 20)
  rw [← pow_add]
  exact h.trans (mul_le_mul_of_nonneg_left ((a.zpow (by decide)).trans
    (le_self_pow₀ a.w1 (by decide))) hr.le)

end Window
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ps : ι → Place F.K}
    {axes : ι → Pair P F} {c : ι → Bool} {m : ℕ}

structure Joint (U E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (m : ℕ) (Z w H M : ℝ) : Prop where
  window : Window m P.card Z w H M
  hu : U ⊆ P
  he : E ⊆ U
  nonempty : Nonempty ι
  dim : Fintype.card ι ≤ m
  floor : ∀ i, w^100 ≤ (prime (ps i):ℝ)
  diff : Function.Injective (fun i => prime (ps i))
  top : 2 ≤ Fintype.card ι → ∀ i, (prime (ps i):ℝ) ≤ w^200
  integ : ∀ i, U ⊆ (axes i).common (ps i) P
  single : ∀ i, Single E (axes i) (ps i) (w^100) (P.card*Z^500)
  proper : ∀ c J, J ≠ univ → Limited E (vec axes ps c) J (moduli (Fields ps) J) (P.card*Z^500)

namespace Joint
variable (a : Joint U E axes ps m Z w H M)
include a

lemma floor_mass (h : Top E (vec axes ps) P.card r) : w^100 ≤ r*Z^500 := by
  obtain ⟨c,A,_,hc,heq⟩ := h.major
  obtain ⟨i⟩ := a.nonempty
  apply a.window.massFloor h.pos
  rw [← heq]
  exact a.single i (c i) _ ‹A ⊆ E› (fun x hx y hy => hc x hx y hy i (mem_univ _))

lemma measures (h : Top E (vec axes ps) P.card r) (c : ι → Bool) :
    Measures E (vec axes ps c) P.card r (w^100) (Z^500) := by
  refine ⟨Nat.cast_le.mpr (card_le_card (a.he.trans a.hu)),h.full c,?_,a.proper c⟩
  intro i A ha hc
  exact a.single i (c i) _ ha (fun x hx y hy => hc x hx y hy i (mem_singleton_self _))

lemma cover (h : Top E (vec axes ps) P.card r)
    (hb : r*Z^500 ≤ moduli (Fields ps) univ) (ht : r ≤ (w^100)^(2*m))
    (c d : ι → Bool) :
    Covered E (vec axes ps c) (vec axes ps d) P.card r (Z^200) w := by
  have W := a.window
  have hz := W.zp
  have hs : Z^200*((2:ℝ)*5^m)^Fintype.card ι ≤ Z^300 := by
    calc
      _ ≤ Z^200*Z := by
        refine mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ ?_ a.dim).trans W.powers) (by positivity)
        exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
      _ = Z^201 := by ring
      _ ≤ _ := pow_le_pow_right₀ W.z1 (by decide)
  letI : ∀ i, Fintype (Fields ps i) := fun i => Fintype.ofFinite _
  apply Family.cover (A:=Z^1024) (B:=Z^500) (Q:=Z^300) (d:=2*5^m) (b:=2*m)
  refine ⟨W.np,h.pos,by positivity,one_le_pow₀ W.z1,W.fee,pow_le_pow_right₀ W.z1 (by decide),
    W.w1,Nat.mul_le_mul_left 2 a.dim,W.zpow (by decide),?_,?_,hs,pow_le_pow_right₀ W.z1 (by decide),
    ?_,W.weight.trans (le_self_pow₀ W.z1 (by decide)),a.floor_mass h,hb,a.floor,a.diff,ht,?_,
    W.ready,a.measures h c,a.measures h d⟩
  · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) a.dim).trans
      (W.parts.trans ((by linarith : Z/1024 ≤ Z).trans W.zw))
  · exact hs.trans_lt (pow_lt_pow_right₀ (by linarith [W.base]) (by decide))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) a.dim) (by norm_num)
  · intro hh i
    rw [← pow_mul]
    exact a.top hh i

end Joint
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ps : ι → Place F.K}
    {axes : ι → Pair P F} {c : ι → Bool} {m : ℕ}

lemma Window.count_vec (a : Window m N Z w H M) (h : Fintype.card ι ≤ m) :
    (Fintype.card (ι → Bool):ℝ) ≤ Z/1024 := by
  rw [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans a.parts

theorem Joint.step (a : Joint U E axes ps m Z w H M)
    (hR : 0 ≤ R) (hm : R ≤ M) (hq : R ≤ moduli (Fields ps) univ)
    (ht : R ≤ (w^100)^(2*m))
    (h : ¬ ∀ c, Limited E (vec axes ps c) univ R (P.card*Z^500)) :
    Step P U E Z w H := by
  let _ : ∀ i, Fintype (Fields ps i) := fun i => Fintype.ofFinite _
  have W := a.window
  have hz := W.zp
  obtain ⟨r,hmax,hr⟩ := take_largest W.np (by positivity : 0 < Z^500) hR h
  have hr' := (le_mul_of_one_le_right hmax.pos.le (one_le_pow₀ (n:=500) W.z1)).trans hr.le
  have ex := split_exceptions a.hu a.he W.z1 W.far W.np.le (W.defects a.dim) a.integ a.single
  refine Top.step (F:=Fields ps) (τ:=ι → Bool) (S:=vec axes ps) (H:=H) (w:=w) hmax W.np a.he W.base W.start (W.sufficient (hr'.trans hm))
    (W.count_vec (ι:=ι) a.dim) ?_ ?_
  · intro i o
    have cov := a.cover hmax (hr.le.trans hq) (hr'.trans ht) i (turn o i)
    refine ⟨_,(fun _ => True),_,cov.restrict _,ex o,fun g hg => ?_⟩
    by_cases hs : ∀ j, Straight (axes j) (ps j) o g
    · obtain ⟨ρ,hρ⟩ := vec_affine hg a.hu a.he a.integ hs i
      exact .inr ⟨ρ,trivial,hρ⟩
    · exact .inl ⟨hg,hs⟩
  · exact fun i A ha hi _ o => ⟨_,ex o,fun _ hg => .inr (vec_target hg a.hu a.he a.integ ha hi)⟩

lemma Single.vec_unit (h : ∀ c, Limited E
    (vec (fun _ : Unit => T) (fun _ => p) c) univ R N) : Single E T p R N := by
  intro b A ha hh
  exact h (fun _ => b) A ha (fun x hx y hy _ _ => hh _ hx _ hy)

theorem single_step (a : Window m P.card Z w H M)
    (hu : U ⊆ P) (he : E ⊆ U) (hi : U ⊆ T.common p P)
    (hp : w^100 ≤ (prime p:ℝ)) (hs : Single E T p (w^100) (P.card*Z^500))
    (h : ¬ Single E T p (min (prime p:ℝ) (min (w^200) M)) (P.card*Z^500)) :
    Step P U E Z w H := by
  have h' : Joint U E (fun _ : Unit => T) (fun _ => p) m Z w H M := by
    refine ⟨a,hu,he,inferInstance,by simpa using (show 1 ≤ m by have := a.dim; omega),
      fun _ => hp,fun _ _ _ => Subsingleton.elim ..,by simp,fun _ => hi,fun _ => hs,?_⟩
    intro c J hj D hd _
    have h0 : J = ∅ := by
      by_contra h'
      obtain ⟨i,hi'⟩ := nonempty_iff_ne_empty.mpr h'
      exact hj (eq_univ_of_forall fun j => Subsingleton.elim i j ▸ hi')
    rw [h0,moduli,prod_empty,mul_one]
    exact (Nat.cast_le.mpr (card_le_card (hd.trans (he.trans hu)))).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ a.z1))
  have hw := a.wp
  have := a.mp
  refine h'.step (R:=min (prime p:ℝ) (min (w^200) M)) (by positivity) ((min_le_right _ _).trans (min_le_right ..))
    ?_ ?_ (fun hv => h (Single.vec_unit hv))
  · simpa [moduli,Fields,prime] using
      (min_le_left (prime p:ℝ) (min (w^200) M))
  · exact a.high ((min_le_right _ _).trans ((min_le_left _ _).trans
      (pow_le_pow_right₀ a.w1 (by decide))))
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ps : ι → Place F.K}
    {axes : ι → Pair P F} {c : ι → Bool} {m : ℕ}

structure DoubleTest (U E : Finset ℂ) (T : Pair P F) (p : Place F.K)
    (m : ℕ) (Z w H M : ℝ) : Prop where
  window : Window m P.card Z w H M
  hu : U ⊆ P
  he : E ⊆ U
  floor : w^100 ≤ (prime p:ℝ)
  top : (prime p:ℝ) ≤ w^200
  ceiling : (prime p:ℝ) ≤ M
  integ : U ⊆ T.common p P
  single : Single E T p (prime p) (P.card*Z^500)

namespace DoubleTest
variable (a : DoubleTest U E T p m Z w H M)
include a

lemma mass (h : Top E (duplex T p) P.card r) : w^80 ≤ r := by
  obtain ⟨c,A,ha,hc,heq⟩ := h.major
  apply a.window.thin h.pos
  apply a.window.massFloor h.pos
  rw [← heq]
  exact a.single.weaken a.floor le_rfl (side c false) A ha
    (fun x hx y hy => hc x hx y hy false (mem_univ _))

lemma short (hr : r ≤ prime p*Z^2) : r ≤ w^210 := by
  refine hr.trans ((mul_le_mul a.top (a.window.zpow (by decide)) (sq_nonneg Z)
    (pow_nonneg a.window.wp.le _)).trans ?_)
  rw [← pow_succ]
  exact pow_le_pow_right₀ a.window.w1 (by decide)

lemma sliced (hr : r ≤ prime p*Z^2) (c i : Bool) :
    Limited E (duplex T p c) (univ.erase i) r (P.card*Z^1024) := by
  intro D hd heq
  have h := a.single (side c (!i)) D hd (fun x hx y hy => heq x hx y hy (!i) (by cases i <;> simp))
  calc
    _ ≤ D.card * ((prime p:ℝ)*Z^2) := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
    _ ≤ (P.card * Z^500)*Z^2 := by rw [← mul_assoc]; gcongr
    _ ≤ _ := by
      rw [mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.window.z1 (by decide))
        (Nat.cast_nonneg _)

lemma bounds (h : Top E (duplex T p) P.card r) (hr : r ≤ prime p*Z^2) (c : Bool) :
    Bounds E (duplex T p c) P.card r (w^100) (Z^1024) := by
  refine ⟨Nat.cast_le.mpr (card_le_card (a.he.trans a.hu)),h.full c,?_,?_⟩
  · intro i D hd hd'
    exact a.single.weaken a.floor (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ a.window.z1 (by decide : 500 ≤ 1024)) (Nat.cast_nonneg _))
      (side c i) D hd (fun x hx y hy => hd' x hx y hy i (mem_singleton_self _))
  · intro i
    let _ := Fintype.ofFinite (Res p)
    apply (a.sliced hr c i).weaken (Subset.refl _) le_rfl
    have hz := a.window.zp
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
      ((one_le_pow₀ a.window.w1).trans a.floor)) (Nat.cast_nonneg _)

lemma cover (h : Top E (duplex T p) P.card r) (hr : r ≤ prime p*Z^2) (c d : Bool) :
    RestrictedCover E (duplex T p c) (duplex T p d) P.card r (Z^200) w Reciprocal := by
  have W := a.window; have hz := W.zp
  let _ := Fintype.ofFinite (Res p)
  exact twin_cover W.np h.pos W.w1 W.fee (by positivity) (pow_le_pow_right₀ W.z1 (by decide))
    (W.ready 2 (by have := W.dim; omega) _ h.pos (W.high (a.short hr)))
    a.floor (a.mass h) (hr.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ W.z1 (by decide)) (Nat.cast_nonneg _)))
    (a.bounds h hr c) (a.bounds h hr d) (a.sliced hr c)

end DoubleTest
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ps : ι → Place F.K}
    {axes : ι → Pair P F} {c : ι → Bool} {m : ℕ}

def Both (E : Finset ℂ) (T : Pair P F) (p : Place F.K) (Z : ℝ) :=
  ∀ c, Limited E (duplex T p c) univ (prime p*Z^2) P.card

lemma Both.sub (h : Both E T p Z) (ha : A ⊆ E) : Both A T p Z := by
  let _ := Fintype.ofFinite (Res p)
  exact fun c => (h c).sub ha

theorem DoubleTest.step (a : DoubleTest U E T p m Z w H M) (h : ¬ Both E T p Z) :
    Step P U E Z w H := by
  have W := a.window
  have hz := W.zp
  let _ := Fintype.ofFinite (Res p)
  have hbad : ¬ ∀ c, Limited E (duplex T p c) univ (prime p*Z^2) (P.card*(1:ℝ)) := by
    rw [mul_one]; exact h
  obtain ⟨r,hmax,hr⟩ := take_largest W.np zero_lt_one (by positivity) hbad
  rw [mul_one] at hr
  have hH := W.budget (hr.le.trans (mul_le_mul_of_nonneg_right a.ceiling (sq_nonneg _)))
  have hi : (Fintype.card Bool:ℝ) ≤ Z/1024 := by
    rw [Fintype.card_bool,Nat.cast_ofNat]; linarith [W.base]
  let q := fun o g => Movable o U g ∧ ¬ Straight T p o g
  have hex (o) : Exceptions o E P.card Z w (q o) := by
    have hs := (a.single.weaken a.floor le_rfl).bin_size W.z1 W.far W.np.le
    exact ⟨Bool,inferInstance,(fun _ => Res p),(fun b => (T b).residue p),
      (fun b => (T (side o (!b))).residue p),hi,hs,(fun _ => hs _),
      fun _ hg => tilt_force hg.1 a.hu a.he a.integ hg.2⟩
  refine hmax.step W.np a.he W.base W.start hH hi ?_ ?_
  · intro i o
    refine ⟨_,_,_,a.cover hmax hr.le i (side o i),hex o,fun g hg => ?_⟩
    by_cases ht : Straight T p o g
    · exact .inr (ht.dual hg a.hu a.he a.integ i)
    · exact .inl ⟨hg,ht⟩
  · intro i A ha hc heq o
    refine ⟨_,hex o,fun g hg => ?_⟩
    have hr' := hmax.pos
    by_cases ht : Straight T p o g
    · obtain ⟨ρ,_,hh⟩ := ht.dual hg a.hu a.he a.integ i
      exact .inr ⟨_,hh.forces ha (card_pos.mp (Nat.cast_pos.mp
        (heq.symm ▸ div_pos W.np hr'))) hc⟩
    · refine .inl ⟨⟨hg,ht⟩,?_⟩
      rw [heq]
      exact le_trans (div_mul_cancel₀ (P.card:ℝ) hr'.ne').symm.le
        (mul_le_mul_of_nonneg_left (a.short hr.le) (div_pos W.np hr').le)
end Erdos89.Classes

end
