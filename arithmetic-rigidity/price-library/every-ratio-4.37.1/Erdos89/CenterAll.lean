module

public import Erdos89.GuardCount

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

inductive Test (r P : ℝ) (X : Finset (Space F)) : ℝ → Prop
  | any : Test r P X r
  | one (h : ∀ x ∈ X, ∀ y ∈ X, x = y) : Test r P X 1
  | fix (i : ι) (h : ∀ x ∈ X, ∀ y ∈ X, x i = y i) : Test r P X (r/P)
  | rest (i : ι) (h : ∀ x ∈ X, ∀ y ∈ X, ∀ j, i ≠ j → x j = y j) :
      Test r P X (ringChar (F i))

def Caps (a : Space F → ℝ) (r P A : ℝ) :=
  ∀ X M, Test r P X M → blockMass a X ≤ M*A

def pull (g : Moves F) (a : Space F → ℝ) (x : Space F) := a (g • x)

lemma block_nn (a : Space F → ℝ) (X : Finset (Space F)) : 0 ≤ blockMass a X :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma Test.move (h : Test r P X M) (g : Moves F) : Test r P (X.image (g • ·)) M := by
  cases h with
  | any => exact .any
  | one h =>
    apply Test.one
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [h _ ha _ hb]
  | fix i h =>
    apply Test.fix
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [act_coord,act_coord,h _ ha _ hb]
  | rest i h =>
    apply Test.rest
    intro x hx y hy j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [act_coord,act_coord,h _ ha _ hb j hj]

lemma Test.nn (h : Test r P X M) (hr : 0 < r) (hp : 0 < P) : 0 ≤ M := by
  cases h <;> positivity

lemma Caps.up (h : Caps a r P A) (hr : 0 < r) (hp : 0 < P) (ha : A ≤ C) : Caps a r P C :=
  fun _ _ ht => (h _ _ ht).trans (mul_le_mul_of_nonneg_left ha (ht.nn hr hp))

lemma Caps.move (h : Caps a r P A) (g : Moves F) : Caps (pull g a) r P A := by
  intro X M ht
  have he := h _ _ (ht.move g)
  unfold blockMass at he
  rw [sum_image (show Function.Injective (fun x : Space F => g • x) from (MulAction.toPerm g).injective).injOn] at he
  exact he

lemma Caps.total (h : Caps a r P A) : mass a ≤ r*A := h univ r .any

lemma Caps.bound (h : Caps a r P A) (x : Space F) : |a x| ≤ A := by
  simpa [blockMass] using h {x} 1 (.one (by simp))

lemma Caps.slice (h : Caps a r P A) (i : ι) : SliceBound a i (ringChar (F i)*A) := by
  intro x
  let e := fun y : F i => x+Pi.single i y
  have hi : Function.Injective e := (add_right_injective x).comp (Pi.single_injective i)
  have he := h (univ.image e) _ (.rest i (by
    intro a ha b hb j hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp hb
    simp [e,Pi.single_eq_of_ne hj.symm]))
  unfold blockMass at he
  rw [sum_image hi.injOn] at he
  exact he

lemma mass_sq (a : Space F → ℝ) (h : ∀ x, |a x| ≤ M) : sqMass a ≤ mass a * M := by
  unfold mass
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

lemma Caps.energy (h : Caps a r P A) (ha : 0 ≤ A) : sqMass a ≤ r*A^2 := by
  rw [sq,← mul_assoc]
  exact (mass_sq _ h.bound).trans (mul_le_mul_of_nonneg_right h.total ha)

lemma Caps.thin (h : Caps a r P A) (hr : 0 < r) (ht : 10 ≤ T)
    (hd : (Fintype.card ι:ℝ) ≤ T) (hp : T^9 ≤ P) (ha : A ≤ T) :
    Thin a r T := by
  have ht' : 0 < T := by linarith
  have hh := h.up hr (lt_of_lt_of_le (by positivity) hp) ha
  refine ⟨ht,hd,hr,hh.total,hh.bound,fun i c => ?_⟩
  refine le_trans (hh _ _ (.fix i (fun _ hx _ hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))) ?_
  calc
    _ ≤ r/T^9*T := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hr.le
      (by positivity) hp) ht'.le
    _ = _ := by field_simp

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

def mean (i : ι) (V : Finset (F i)) (f : Space F → ℝ) (x : Space F) :=
  (∑ t ∈ V, f (x+Pi.single i t)) / V.card

def cut (i : ι) (R : Finset (Finset (F i))) (a : Space F → ℝ) (x : Space F) :=
  a x - ∑ U ∈ R, mean i U a x

lemma Ray.pos (h : Ray D₀) : 0 < (D₀.card:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨0,h.zero⟩)

lemma mean_abs (i : ι) (D₀ : Finset (F i)) (f : Space F → ℝ) (x : Space F) :
    |mean i D₀ f x| ≤ mean i D₀ (fun x => |f x|) x := by
  simp only [mean,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

lemma Caps.average (h : Caps a r P A) (h₀ : Ray D₀) : Caps (mean i D₀ a) r P A := by
  intro X M ht
  unfold blockMass
  refine (sum_le_sum (fun x _ => mean_abs _ _ _ x)).trans ?_
  unfold Symmetry.mean
  rw [← sum_div,sum_comm,div_le_iff₀ h₀.pos,mul_comm (M*A),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun t _ => ?_
  have hh := (h.move (trans (Pi.single i t))) _ _ ht
  simpa only [blockMass,pull,trans_act] using hh

lemma Caps.cut (h : Caps a r P A) (hR : ∀ U ∈ R, Ray U) :
    Caps (cut i R a) r P (A*(1+R.card)) := by
  intro X M ht
  have h₁ (x : Space F) :
      |Symmetry.cut i R a x| ≤ |a x| + ∑ U ∈ R, |mean i U a x| :=
    (abs_sub _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
  unfold blockMass
  refine (sum_le_sum fun x _ => h₁ x).trans ?_
  rw [sum_add_distrib,sum_comm (s:=X) (t:=R)]
  have he : (∑ U ∈ R, ∑ x ∈ X, |mean i U a x|) ≤ R.card * (M*A) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun U hU => h.average (hR _ hU) _ _ ht
  exact (add_le_add (h _ _ ht) he).trans (by apply le_of_eq; ring)

lemma mean_comm (U : Finset (F i)) (W : Finset (F j)) (a : Space F → ℝ) :
    mean i U (mean j W a) = mean j W (mean i U a) := by
  ext x
  simp only [mean,← sum_div]
  rw [div_right_comm,sum_comm]
  simp only [add_right_comm]

lemma mean_cut (U : Finset (F i)) (Q : Finset (Finset (F j))) (a : Space F → ℝ) :
    mean i U (cut j Q a) = cut j Q (mean i U a) := by
  ext x
  unfold cut
  simp_rw [← mean_comm U]
  simp only [mean,sum_sub_distrib,sub_div]
  rw [sum_comm (s:=U) (t:=Q),sum_div Q]

lemma mean_invariant (hv : Ray D₀) {v : F i} (h : v ∈ D₀) (a : Space F → ℝ) (x : Space F) :
    mean i D₀ a (x+Pi.single i v) = mean i D₀ a x := by
  have hh : D₀.image (fun z => v+z) = D₀ := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_)
      (by rw [card_image_of_injOn (add_right_injective _).injOn])
    intro z hz
    simpa using hv.sub h (hv.sub hv.zero hz)
  unfold mean
  congr 1
  conv_rhs => rw [← hh, sum_image (add_right_injective v).injOn]
  simp only [Pi.single_add,add_assoc]

lemma mean_mean (hv : Ray D₀) (a : Space F → ℝ) :
    mean i D₀ (mean i D₀ a) = mean i D₀ a := by
  ext x
  rw [mean,sum_congr rfl (fun _ h => mean_invariant hv h a x),sum_const,nsmul_eq_mul,
    mul_div_cancel_left₀ _ hv.pos.ne']

lemma center_iff (hv : Ray D₀) : Center a i D₀ ↔ mean i D₀ a = 0 := by
  simp only [Center,funext_iff,mean,Pi.zero_apply,div_eq_zero_iff,hv.pos.ne',or_false]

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

def dot (a b : Space F → ℝ) := ∑ x, a x*b x

lemma dot_self (a : Space F → ℝ) : dot a a = sqMass a := by simp [dot,sqMass,sq]

lemma dot_symm (a b : Space F → ℝ) : dot a b = dot b a :=
  sum_congr rfl fun _ _ => mul_comm _ _

lemma mean_adjoint (hv : Ray D₀) (a b : Space F → ℝ) :
    dot (mean i D₀ a) b = dot a (mean i D₀ b) := by
  have hn : D₀.image Neg.neg = D₀ := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_)
      (by rw [card_image_of_injOn neg_injective.injOn])
    exact fun x hx => by simpa using hv.sub hv.zero hx
  unfold dot mean
  simp only [div_mul_eq_mul_div,mul_div_assoc',sum_mul,mul_sum,← sum_div]
  rw [sum_comm,sum_comm (s:=(univ : Finset (Space F))) (t:=D₀)]
  congr 1
  conv_rhs => rw [← hn,sum_image neg_injective.injOn]
  refine sum_congr rfl fun t _ => ?_
  apply Fintype.sum_equiv (Equiv.addRight (Pi.single i t))
  intro x
  simp [Pi.single_neg]

lemma mean_project (hv : Ray D₀) (a : Space F → ℝ) :
    dot a (mean i D₀ a) = sqMass (mean i D₀ a) := by
  rw [← dot_self,mean_adjoint hv,mean_mean hv]

lemma remove_square (a b : Space F → ℝ) :
    sqMass (fun x => a x-b x) = sqMass a - 2 * dot a b + sqMass b := by
  unfold sqMass dot
  rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma energy_drop (hv : Ray D₀) (a : Space F → ℝ) :
    sqMass (cut i {D₀} a) = sqMass a - sqMass (mean i D₀ a) := by
  have he : cut i {D₀} a = fun x => a x - mean i D₀ a x := by ext; simp [cut]
  rw [he,remove_square,mean_project hv]
  ring

lemma mean_drop (hv : Ray D₀) (a : Space F → ℝ) : sqMass (mean i D₀ a) ≤ sqMass a := by
  linarith [sqMass_nn (cut i {D₀} a),energy_drop hv a]

lemma drop_le (hv : Ray D₀) (a : Space F → ℝ) : sqMass (cut i {D₀} a) ≤ sqMass a := by
  rw [energy_drop hv]
  exact sub_le_self _ (sqMass_nn _)

lemma drop_center (hv : Ray D₀) (a : Space F → ℝ) : Center (cut i {D₀} a) i D₀ := by
  rw [center_iff hv,mean_cut]
  ext x
  simp [cut,mean_mean hv]

lemma Center.cut_further {Q : Finset (Finset (F j))} (hv : Ray D₀)
    (h : Center a i D₀) : Center (cut j Q a) i D₀ := by
  rw [center_iff hv,mean_cut,(center_iff hv).mp h]
  ext
  simp [cut,mean]

lemma sqMass_move (g : Moves F) (f : Space F → ℝ) : sqMass (pull g f) = sqMass f :=
  perm_sum g (fun x => f x ^ 2)

lemma dot_bound (a b : Space F → ℝ) (h : ∀ x, |b x| ≤ M) : dot a b ≤ mass a * M := by
  unfold mass
  rw [sum_mul]
  refine sum_le_sum fun x _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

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

lemma tilt_diff (g : Moves F) (x : Space F) (i : ι) (t : F i) :
    g • (x+Pi.single i t) = g • x + Pi.single i ((g i).slope*t) := by
  ext j
  by_cases hj : j = i
  · subst j
    rw [act_coord,Pi.add_apply,Pi.single_eq_same,Pi.add_apply,act_coord,Pi.single_eq_same,
      Aff1.smul_def,Aff1.smul_def]
    ring
  · rw [act_coord,Pi.add_apply,Pi.single_eq_of_ne hj,Pi.add_apply,Pi.single_eq_of_ne hj,
      act_coord,add_zero,add_zero]

lemma Ray.tilt (hv : Ray D₀) (g : Moves F) :
    Ray (D₀.image fun t => (g i).slope*t) := by
  obtain ⟨v,hv,rfl⟩ := hv
  refine ⟨_,mul_ne_zero (g i).slope_ne hv,?_⟩
  unfold line
  rw [image_image]
  exact image_congr (fun _ _ => by simp [mul_left_comm])

lemma mean_tilt (D₀ : Finset (F i)) (g : Moves F) (a : Space F → ℝ) :
    mean i D₀ (pull g a) =
      pull g (mean i (D₀.image fun t => (g i).slope*t) a) := by
  have hh := (mul_right_injective₀ (g i).slope_ne).injOn (s:=↑D₀)
  ext x
  simp only [pull,mean,card_image_of_injOn hh,sum_image hh,tilt_diff]

def SmallMean (f : Space F → ℝ) (i : ι) (D₀ : Finset (F i)) (r Z : ℝ) : Prop :=
  sqMass (mean i D₀ f) ≤ r/Z^8

def Quiet (f : Space F → ℝ) (r Z : ℝ) : Prop :=
  ∀ i U, Ray U → SmallMean f i U r Z

lemma Quiet.pullback (h : Quiet a r Z) (g : Moves F) : Quiet (pull g a) r Z := by
  intro i U hU
  unfold SmallMean
  rw [mean_tilt,sqMass_move]
  exact h _ _ (hU.tilt g)

lemma SmallMean.further {U : Finset (F j)} (h : SmallMean a i D₀ r Z) (hu : Ray U) :
    SmallMean (cut j {U} a) i D₀ r Z := by
  unfold SmallMean
  rw [mean_cut]
  exact (drop_le hu _).trans h

lemma loss_corr (ha : sqMass a ≤ r*Z) (hb : sqMass b ≤ r/Z^8)
    (hr : 0 < r) (hz : 10 ≤ Z) (g : Moves F) : corr b a g ≤ r/Z^3 := by
  have hz' : 0 < Z := by linarith
  have hh : corr b a g ^ 2 ≤ (r/Z^3)^2 := by
    refine (corr_cs _ _ _).trans ((mul_le_mul hb ha (sqMass_nn _) (by positivity)).trans ?_)
    calc
      _ ≤ r/Z^8 * (r*Z^2) := by gcongr; nlinarith
      _ = _ := by field_simp
  nlinarith [show 0 < r/Z^3 by positivity]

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

/-- Simultaneous centering, with uniform loss tested against every small vector. -/
theorem center_all (I : Finset ι) (hv : ∀ i ∈ I, Ray (V i))
    (hc : Caps f r P A) (hr : 0 < r) (hz : 10 ≤ Z)
    (he : sqMass f ≤ r*Z) (hq : ∀ i ∈ I, SmallMean f i (V i) r Z) :
    ∃ a : Space F → ℝ, Caps a r P (A*2^I.card) ∧ sqMass a ≤ r*Z ∧
      (∀ i ∈ I, Center a i (V i)) ∧
      (∀ b : Space F → ℝ, sqMass b ≤ r*Z → ∀ g : Moves F,
        corr f b g ≤ corr a b g + I.card*(r/Z^3)) ∧
      (∀ j U, Ray U → SmallMean f j U r Z → SmallMean a j U r Z) := by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨f,by simpa using hc,he,by simp,by simp,fun _ _ _ => id⟩
  | @insert i I hi ih =>
    obtain ⟨hv',hv⟩ := (forall_mem_insert _ _ _).mp hv
    obtain ⟨hq',hq⟩ := (forall_mem_insert _ _ _).mp hq
    obtain ⟨a,ha,he',h₁,h₂,h₃⟩ := ih hv hq
    let d := cut i {V i} a
    refine ⟨d,?_,(drop_le hv' _).trans he',?_,?_,
      fun j U hu h => (h₃ j U hu h).further hv'⟩
    · have hh := ha.cut (R:={V i}) (by simpa using hv')
      rw [card_insert_of_notMem hi,pow_succ,← mul_assoc]
      simpa only [card_singleton,Nat.cast_one,one_add_one_eq_two] using hh
    · exact (forall_mem_insert _ _ _).mpr ⟨drop_center hv' _,fun j hj =>
        Center.cut_further (hv _ hj) (h₁ _ hj)⟩
    · intro b hb g
      have hh := loss_corr hb (h₃ i (V i) hv' hq') hr hz g
      have hd : corr d b g = corr a b g - corr (mean i (V i) a) b g := by
        simp only [d,corr,cut,sum_singleton,sub_mul,sum_sub_distrib]
      rw [hd,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      linarith [h₂ b hb g]

lemma corr_pull (f : Space F → ℝ) (z g : Moves F) :
    corr (pull z f) f (z⁻¹*g) = corr f f g := by
  simp only [corr,pull,← mul_smul,mul_inv_cancel_left]

structure Prepared (f : Space F → ℝ) (r P A Z : ℝ) : Prop where
  pos : 0 < r
  floor : 10 ≤ Z
  dim : (Fintype.card ι:ℝ) ≤ Z
  cap : Caps f r P A
  energy : sqMass f ≤ r*Z

theorem Prepared.guard (u : Prepared f r P A Z)
    (w : Control H B z K T n) (d : Bands H I V c T n) (hb : B ⊆ rich (Moves F) f r Z)
    (hq : I.Nonempty → Quiet f r Z)
    (ha : 0 ≤ A) (hA : A*2^Fintype.card ι ≤ T) (ht : Z^2 ≤ T) (hp : T^9 ≤ P) :
    ∃ a b, Guard H B z K T n I V c a b r := by
  have hv (i) (hi : i ∈ I) := (d.on i hi).line
  obtain ⟨a,ca,ea,ha',ma,_⟩ := center_all I hv u.cap u.pos u.floor u.energy
    (fun i hi => hq ⟨i,hi⟩ _ _ (hv _ hi))
  have he : sqMass (pull z f) ≤ r*Z := by rw [sqMass_move]; exact u.energy
  obtain ⟨b,cb,eb,hb',mb,_⟩ := center_all I hv (u.cap.move z) u.pos u.floor he
    (fun i hi => (hq ⟨i,hi⟩).pullback z _ _ (hv _ hi))
  have ht' : Z ≤ T := by nlinarith [u.floor]
  have hd := u.dim.trans ht'
  have h₁ : A*2^I.card ≤ T := le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (card_le_univ I)) ha) hA
  have hr := u.pos
  have h₂ := mul_le_mul_of_nonneg_left ht' hr.le
  refine ⟨a,b,w,d,ca.thin hr w.scale hd hp h₁,cb.thin hr w.scale hd hp h₁,
    ha',hb',ea.trans h₂,eb.trans h₂,?_⟩
  intro g hg
  have h₃ := mb f u.energy (z⁻¹*g)
  rw [corr_pull] at h₃
  have h₄ := ma b eb (z⁻¹*g)⁻¹
  rw [corr_inv,corr_inv] at h₄
  have h₅ := mem_rich.mp (hb hg)
  have hz := u.floor
  have hz' : 0 < Z := by linarith
  have hi : (I.card:ℝ) ≤ Z := (Nat.cast_le.mpr (card_le_univ _)).trans u.dim
  have h₆ : r/T + 2*(I.card*(r/Z^3)) ≤ r/Z := by
    calc
      _ ≤ r/Z^2 + 2*(Z*(r/Z^3)) := by gcongr
      _ ≤ _ := by field_simp; linarith
  linarith only [h₃,h₄,h₅,h₆]

end Erdos89.Symmetry

end
