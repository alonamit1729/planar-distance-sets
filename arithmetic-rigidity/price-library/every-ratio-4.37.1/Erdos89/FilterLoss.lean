module

public import Erdos89.CountQuiet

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

lemma prime_pos (F : Type*) [Field F] [Fintype F] : 0 < (ringChar F:ℝ) :=
  Nat.cast_pos.mpr (CharP.prime_ringChar _).pos

lemma Ray.add_unique {U W : Finset (F i)} (hu : Ray U) (hw : Ray W) (he : U ≠ W) :
    Set.InjOn (fun p : F i × F i => p.1+p.2) ↑(U ×ˢ W) := by
  rintro ⟨a,b⟩ hp ⟨x,y⟩ hq hh
  change a+b=x+y at hh
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp hq
  have hd : a-x = y-b := by linear_combination hh
  have h : a-x = 0 := by
    by_contra h
    exact he (hu.unique hw (hu.sub ha hx) (hd.symm ▸ hw.sub hy hb) h)
  exact Prod.ext (sub_eq_zero.mp h) (sub_eq_zero.mp (hd.symm.trans h)).symm

lemma Caps.cross {U W : Finset (F i)} (h : Caps a r P A) (hu : Ray U) (hw : Ray W)
    (he : U ≠ W) (x : Space F) :
    |mean i U (mean i W a) x| ≤ A/(ringChar (F i):ℝ) := by
  have hp := prime_pos (F i)
  have hh : (∑ u ∈ U, ∑ w ∈ W, |a (x+Pi.single i u+Pi.single i w)|) ≤
      ringChar (F i)*A := by
    refine le_trans ?_ (h.slice i x)
    have hh := inject_sum _ (fun _ _ => mem_univ _) (hu.add_unique hw he)
      (fun t => |a (x+Pi.single i t)|) (fun _ => abs_nonneg _)
    simpa only [sum_product,Pi.single_add,add_assoc] using hh
  simp only [mean,← sum_div,hu.card,hw.card,abs_div,Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [div_le_iff₀ hp,mul_comm A]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans hh)
  exact fun _ _ => abs_sum_le_sum_abs _ _

lemma Caps.cross_dot {U W : Finset (F i)} (h : Caps a r P A) (hu : Ray U) (hw : Ray W)
    (he : U ≠ W) (ha : 0 ≤ A) :
    dot (mean i U a) (mean i W a) ≤ r*A^2 / (ringChar (F i):ℝ) := by
  rw [mean_adjoint hu]
  refine (dot_bound _ _ (h.cross hu hw he)).trans ?_
  refine (mul_le_mul_of_nonneg_right h.total (div_nonneg ha (Nat.cast_nonneg _))).trans ?_
  exact le_of_eq (by ring)

lemma Caps.cross_row {U : Finset (F i)} (h : Caps a r P A)
    (hR : ∀ W ∈ R, Ray W) (hu : U ∈ R) (ha : 0 ≤ A) (hr : 0 < r) :
    ∑ W ∈ R, dot (mean i U a) (mean i W a) ≤ sqMass (mean i U a) +
      R.card * (r*A^2 / (ringChar (F i):ℝ)) := by
  have hh : (∑ W ∈ R, if U = W then sqMass (mean i U a) else 0) =
      sqMass (mean i U a) := by rw [sum_ite_eq,if_pos hu]
  rw [← hh,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun W hw => ?_
  by_cases he : U = W
  · subst W
    rw [if_pos rfl,dot_self]
    exact le_add_of_nonneg_right (by positivity)
  · rw [if_neg he,zero_add]
    exact h.cross_dot (hR _ hu) (hR _ hw) he ha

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

lemma dot_many (a : Space F → ℝ) (R : Finset (Finset (F i))) (hR : ∀ U ∈ R, Ray U) :
    dot a (fun x => ∑ U ∈ R, mean i U a x) = ∑ U ∈ R, sqMass (mean i U a) := by
  simp only [dot,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ h => mean_project (hR _ h) a

lemma energy_many (f : Finset (F i) → Space F → ℝ) (R : Finset (Finset (F i))) :
    sqMass (fun x => ∑ U ∈ R, f U x) = ∑ U ∈ R, ∑ W ∈ R, dot (f U) (f W) := by
  simp only [sqMass,dot,sq,sum_mul,mul_sum]
  simp_rw [sum_comm (s:=R) (t:=(univ : Finset (Space F)))]
  exact sum_congr rfl fun _ _ => sum_comm

lemma Caps.cut_gain (h : Caps a r P A) (hR : ∀ U ∈ R, Ray U)
    (ha : 0 ≤ A) (hr : 0 < r) :
    sqMass (Symmetry.cut i R a) + (∑ U ∈ R, sqMass (mean i U a)) ≤
      sqMass a + R.card^2 * (r*A^2 / (ringChar (F i):ℝ)) := by
  have hh := sum_le_sum fun U hu => h.cross_row hR hu ha hr
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_assoc,← sq] at hh
  unfold Symmetry.cut
  rw [remove_square,dot_many a R hR,energy_many]
  linarith only [hh]

lemma selected_formula {U : Finset (F i)} (hR : ∀ U ∈ R, Ray U)
    (hu : U ∈ R) (a : Space F → ℝ) (x : Space F) :
    mean i U (Symmetry.cut i R a) x = -∑ W ∈ R.erase U, mean i U (mean i W a) x := by
  rw [mean_cut,cut,← add_sum_erase _ _ hu,mean_mean (hR _ hu),sub_add_cancel_left]
  exact congrArg Neg.neg (sum_congr rfl fun _ _ => congrFun (mean_comm _ _ _) _)

lemma Caps.selected (h : Caps a r P A) (hR : ∀ U ∈ R, Ray U)
    (hu : D₀ ∈ R) (ha : 0 ≤ A) (x : Space F) :
    |mean i D₀ (Symmetry.cut i R a) x| ≤ R.card * (A/(ringChar (F i):ℝ)) := by
  rw [selected_formula hR hu,abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (U) (hU : U ∈ R.erase D₀) :=
    h.cross (hR _ hu) (hR _ (mem_erase.mp hU).2) (mem_erase.mp hU).1.symm x
  refine (sum_le_card_nsmul _ _ _ he).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _)))
    (by positivity)

lemma Caps.selected_energy (h : Caps a r P A) (hR : ∀ U ∈ R, Ray U)
    (hu : D₀ ∈ R) (ha : 0 ≤ A) :
    sqMass (mean i D₀ (Symmetry.cut i R a)) ≤
      r * (A*(1+R.card)) * (R.card * (A/(ringChar (F i):ℝ))) :=
  (mass_sq _ (h.selected hR hu ha)).trans (mul_le_mul_of_nonneg_right
    (((h.cut hR).average (hR _ hu)).total) (by positivity))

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

def wide (i : ι) (a : Space F → ℝ) (x : Space F) :=
  (∑ t : F i, a (x+Pi.single i t)) / (ringChar (F i):ℝ)

lemma fan_sum {U : Type*} [Field U] [Fintype U] [DecidableEq U]
    {R : Finset (Finset U)} (hR : ∀ V ∈ R, Ray V) (w : U → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ V ∈ R, ∑ t ∈ V, w t ≤ R.card * w 0 + ∑ t, w t := by
  have hh : (∑ V ∈ R, ∑ t ∈ V, w t) =
      ∑ V ∈ R, (w 0 + ∑ t ∈ V.erase 0, w t) :=
    sum_congr rfl fun _ h => (add_sum_erase _ _ (hR _ h).zero).symm
  rw [hh,sum_add_distrib,sum_const,nsmul_eq_mul]
  apply add_le_add le_rfl
  let D := R.sigma fun V => V.erase 0
  rw [sum_sigma' R (fun V => V.erase 0) (fun _ t => w t)]
  apply inject_sum (A:=D) Sigma.snd (fun _ _ => mem_univ _) _ w hw
  rintro ⟨V,x⟩ hx ⟨W,y⟩ hy h
  change x = y at h
  subst y
  obtain ⟨hv,hx⟩ := mem_sigma.mp hx
  obtain ⟨hw,hy⟩ := mem_sigma.mp hy
  obtain ⟨hx₀,hx⟩ := mem_erase.mp hx
  obtain ⟨_,hy⟩ := mem_erase.mp hy
  have he := (hR _ hv).unique (hR _ hw) hx hy hx₀
  change V = W at he
  subst W; rfl

lemma fan_bound (hR : ∀ V ∈ R, Ray V) (ha : ∀ x, 0 ≤ a x) (x : Space F) :
    ∑ U ∈ R, mean i U a x ≤ (R.card/(ringChar (F i):ℝ))*a x + wide i a x := by
  simp only [mean,wide]
  rw [sum_congr rfl (fun U h => by rw [(hR U h).card]),← sum_div,
    div_mul_eq_mul_div,← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simpa only [Pi.single_zero,add_zero] using fan_sum hR (fun t => a (x+Pi.single i t))
    (fun _ => ha _)

lemma wide_bound (h : Caps a r P A) (i : ι) (x : Space F) : wide i a x ≤ A := by
  unfold wide
  rw [div_le_iff₀ (prime_pos _),mul_comm]
  exact (sum_le_sum fun y _ => le_abs_self _).trans (h.slice i x)

def selected (a : Space F → ℝ) (r Z : ℝ) (i : ι) :=
  (univ : Finset (Finset (F i))).filter fun U => Ray U ∧ r/Z^9 ≤ sqMass (mean i U a)

lemma selected_ray (h : D₀ ∈ selected a r Z i) : Ray D₀ := (mem_filter.mp h).2.1

lemma selected_total (h : Caps a r P A) (ha : ∀ x, 0 ≤ a x)
    (hA : 0 ≤ A) (Z : ℝ) (i : ι) :
    (selected a r Z i).card * (r/Z^9) ≤
      r*A * (((selected a r Z i).card/(ringChar (F i):ℝ))*A + A) := by
  let R := selected a r Z i
  let q := fun x => ∑ U ∈ R, mean i U a x
  let M := (R.card/(ringChar (F i):ℝ))*A + A
  have hm : 0 ≤ M := by unfold M; positivity
  have hh (x) : q x ≤ M := by
    refine (fan_bound (R:=R) (fun _ => selected_ray) ha x).trans (add_le_add ?_
      (wide_bound h _ _))
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h.bound _)) (by positivity)
  have hb : dot a q ≤ r*A*M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.total hm)
    unfold mass
    rw [sum_mul]
    exact sum_le_sum fun x _ => (mul_le_mul_of_nonneg_left (hh _) (ha x)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) hm)
  unfold q at hb
  rw [dot_many a R (fun _ => selected_ray)] at hb
  rw [← nsmul_eq_mul,← sum_const]
  exact le_trans (sum_le_sum fun _ h => (mem_filter.mp h).2.2) hb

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

lemma selected_size (h : Caps a r P Z) (ha : ∀ x, 0 ≤ a x)
    (hr : 0 < r) (hz : 10 ≤ Z) (hp : Z^12 ≤ (ringChar (F i):ℝ)) :
    ((selected a r Z i).card:ℝ) ≤ Z^12 := by
  have hz' : 0 < Z := by linarith
  let N := ((selected a r Z i).card:ℝ)
  have h₁ : 0 ≤ N := Nat.cast_nonneg _
  have h₂ : N * (r/Z^9) ≤ r*Z*(N/Z^12*Z+Z) := by
    refine (selected_total h ha hz'.le Z i).trans ?_
    dsimp [N]; gcongr
  have he : N*Z ≤ N + Z^12 := by
    field_simp at h₂
    linarith only [h₂]
  change N ≤ _
  nlinarith

def amp (Z : ℝ) (m : ℕ) := Z * (Z^13)^m

structure Filtering (a : Space F → ℝ) (r P A Z L : ℝ) : Prop where
  pos : 0 < r
  height : 0 < P
  scale : 10 ≤ Z
  input : Caps a r P A
  nonneg : ∀ x, 0 ≤ a x
  prior : 0 ≤ A
  cheap : A ≤ Z
  dim : (Fintype.card ι:ℝ) ≤ Z
  large : Z^13 ≤ L
  enough : amp Z (Fintype.card ι) ≤ L
  many : (10:ℝ)^(2*Fintype.card ι) ≤ L
  prime : ∀ i, L^18 ≤ (ringChar (F i):ℝ)

namespace Filtering
variable (u : Filtering a r P A Z L)
include u

lemma zpos : 0 < Z := by linarith [u.scale]
lemma zl : Z ≤ L := le_trans (le_self_pow₀ (by linarith [u.scale]) (by decide)) u.large
lemma lpos : 0 < L := u.zpos.trans_le u.zl

lemma count (i : ι) : ((selected a r Z i).card:ℝ) ≤ Z^12 := by
  refine selected_size (u.input.up u.pos u.height u.cheap) u.nonneg u.pos u.scale
    (le_trans ?_ (u.prime i))
  exact (pow_le_pow_right₀ (by linarith [u.scale]) (by decide : 12 ≤ 18)).trans
    (pow_le_pow_left₀ u.zpos.le u.zl _)

lemma growth (i : ι) : 1 + ((selected a r Z i).card:ℝ) ≤ Z^13 := by
  rw [pow_succ]
  nlinarith [u.count i,u.scale,one_le_pow₀ (by linarith [u.scale] : (1:ℝ) ≤ Z) (n:=12)]

lemma degree (i : ι) : 1 + ((selected a r Z i).card:ℝ) ≤ L := (u.growth i).trans u.large
lemma rank (i : ι) : ((selected a r Z i).card:ℝ) ≤ L := by linarith [u.degree i]

lemma error (i : ι) : r*L^4 / (ringChar (F i):ℝ) ≤ r/Z^10 := by
  have hr := u.pos
  have hl := u.lpos
  have hz := u.zpos
  calc
    _ ≤ r*L^4/L^18 := div_le_div_of_nonneg_left (by positivity) (by positivity) (u.prime i)
    _ = r/L^14 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left hr.le (by positivity)
      ((pow_le_pow_right₀ (by linarith [u.scale]) (by decide : 10 ≤ 14)).trans
        (pow_le_pow_left₀ hz.le u.zl _))

lemma increase (h : Caps b r P L) (i : ι) :
    sqMass (cut i (selected a r Z i) b) ≤ sqMass b + r/Z^10 := by
  have hr := u.pos
  have hl := u.lpos
  have hh := h.cut_gain (R:=selected a r Z i) (fun _ => selected_ray) hl.le hr
  refine le_trans (le_add_of_nonneg_right (sum_nonneg (fun _ _ => sqMass_nn _))) (hh.trans ?_)
  apply add_le_add le_rfl
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (u.rank i) 2) (by positivity)) ?_
  exact le_trans (le_of_eq (by ring)) (u.error i)

lemma hits (h : Caps b r P L) (hu : D₀ ∈ selected a r Z i) :
    sqMass (mean i D₀ (cut i (selected a r Z i) b)) ≤ r/Z^10 := by
  have hr := u.pos
  have hl := u.lpos
  refine (h.selected_energy (fun _ => selected_ray) hu hl.le).trans ?_
  calc
    _ ≤ r * (L*L) * (L * (L/(ringChar (F i):ℝ))) := by
      gcongr
      · exact u.degree i
      · exact u.rank i
    _ = r*L^4/(ringChar (F i):ℝ) := by ring
    _ ≤ _ := u.error i

end Filtering

end Erdos89.Symmetry

end
