module

public import Erdos89.DoubleDigit

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

set_option linter.unusedSectionVars false
variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

open Erdos89.Local.Digits

/-- Data read at source depths for one rectangle pair. -/
structure Reading (d : Digits β) (P U : Finset ℂ) (X : ℂ → d.Space)
    (e : β × Bool → ℕ) (A : Finset Comparison) where
  Y : ℂ → d.Space
  act : Affine A X Y
  coeff : Motion → d.Scalars
  diag : ∀ g ∈ A.image ofPair, Diagonal d (act.linear g) (coeff g)
  pair : ∀ z ∈ A, ∀ w ∈ A, ∀ i,
    coeff (ofPair z) (i,false) * coeff (ofPair z) (i,true) =
    coeff (ofPair w) (i,false) * coeff (ofPair w) (i,true)
  travel : transports (A.image ofPair) U P X Y act.linear
  under : ∀ z ∈ A, ground d e (X z.1.1) ∧ ground d e (X z.1.2)
  apart : ∀ z ∈ A, ∀ i, baseDigit d e (X z.1.1) i ≠ baseDigit d e (X z.1.2) i

namespace Reading
variable (a : Reading d P U X e A) {z₀ : Comparison}

def turn (z₀ z : Comparison) :=
  relative (a.act.linear (ofPair z₀)) (a.act.linear (ofPair z))

def angles (z₀ z : Comparison) := a.coeff (ofPair z)/a.coeff (ofPair z₀)

theorem unit (hz : z ∈ A) :
    Diagonal d (a.act.linear (ofPair z)) (a.coeff (ofPair z)) :=
  a.diag _ (mem_image_of_mem _ hz)

theorem rel (h : z₀ ∈ A) (hz : z ∈ A) :
    Diagonal d (a.turn z₀ z) (a.angles z₀ z) := (a.unit h).relative (a.unit hz)

theorem opp (h : z₀ ∈ A) (hz : z ∈ A) : reciprocal d (a.angles z₀ z) :=
  reciprocal_of_pair (a.unit h) (a.unit hz) (a.pair _ h _ hz)

theorem agree {w} (h : z₀ ∈ A) (hz : z ∈ A) (hw : w ∈ A)
    (he : sameOn d (a.angles z₀) J z w) :
    ∀ i ∈ J, ∀ t, a.coeff (ofPair z) (i,t) = a.coeff (ofPair w) (i,t) := by
  intro i hi t
  have he' := reciprocal.both (a.opp h hz) (a.opp h hw) he i hi t
  exact (div_left_inj' ((a.unit h).unit (i,t))).mp he'

def tag (J : Finset β) (g : Motion) : (i : J) → d.R i :=
  fun i => a.coeff g (i,false)

theorem agree_tag {w} (h : z₀ ∈ A) (hz : z ∈ A) (hw : w ∈ A)
    (he : a.tag J (ofPair z) = a.tag J (ofPair w)) :
    ∀ i ∈ J, ∀ t, a.coeff (ofPair z) (i,t) = a.coeff (ofPair w) (i,t) := by
  apply a.agree h hz hw
  intro i hi
  simp only [angles,Pi.div_apply]
  rw [show a.coeff (ofPair z) (i,false) = a.coeff (ofPair w) (i,false) from
    congrFun he ⟨i,hi⟩]

def project (J : Finset β) :
    Affine A ((d.atFirst e J) ∘ X) ((d.atFirst e J) ∘ a.Y) where
  linear := a.act.linear
  shift := (d.atFirst e J) ∘ a.act.shift
  first := by
    intro z hz
    have h : commutes (d.atFirst e J) (a.act.linear (ofPair z)) := (a.unit hz).all _ _
    simp only [Function.comp_apply,a.act.first _ hz,map_add,h _]
  last := by
    intro z hz
    have h : commutes (d.atFirst e J) (a.act.linear (ofPair z)) := (a.unit hz).all _ _
    simp only [Function.comp_apply,a.act.last _ hz,map_add,h _]
  across := by
    intro z hz
    have h : commutes (d.atFirst e J) (a.act.linear (ofPair z)) := (a.unit hz).all _ _
    simp only [Function.comp_apply,a.act.across _ hz,map_add,map_neg,h _]
  cross := by
    intro z hz
    have h : commutes (d.atFirst e J) (a.act.linear (ofPair z)) := (a.unit hz).all _ _
    simp only [Function.comp_apply,a.act.cross _ hz,map_add,map_neg,h _]
  same := a.act.same

end Reading

namespace Reading
variable (a : Reading d P U X e A)

theorem determined (J : Finset β) :
    Local.determined A ((d.atFirst e J) ∘ X) ((d.atFirst e J) ∘ a.Y) (a.tag J) := by
  intro z hz w hw h₁ h₂ h₃ h₄
  let p := d.atFirst e J
  let l := p (X z.1.1) - p (X z.1.2)
  have eq : a.act.linear (ofPair z) l = a.act.linear (ofPair w) l := by
    let f := a.project J
    change f.linear (ofPair z) (((d.atFirst e J) ∘ X) z.1.1 -
      ((d.atFirst e J) ∘ X) z.1.2) =
      f.linear (ofPair w) (((d.atFirst e J) ∘ X) z.1.1 - ((d.atFirst e J) ∘ X) z.1.2)
    have h := congrArg₂ (· - ·) h₃ h₄
    rw [f.first _ hz, f.last _ hz, f.first _ hw, f.last _ hw, h₁,h₂,
      add_sub_add_right_eq_sub, add_sub_add_right_eq_sub] at h
    rw [map_sub,map_sub,h₁,h₂]
    exact h
  obtain ⟨hu,hv⟩ := a.under _ hz
  have hl : bottom d l := by
    intro j
    change d.step j.1 (p (X z.1.1) j - p (X z.1.2) j) = 0
    rw [map_sub,hu.bottom J j,hv.bottom J j,sub_self]
  funext i
  have hn : d.digit i (l (i,false)) ≠ 0 := by
    change d.digit i (p (X z.1.1) (i,false) - p (X z.1.2) (i,false)) ≠ 0
    dsimp only [p]
    rw [d.read_sub i (hu.bottom J (i,false)) (hv.bottom J (i,false)), base_eq i.property,base_eq i.property]
    exact sub_ne_zero.mpr (a.apart _ hz i)
  apply mul_right_cancel₀ hn
  exact ((a.unit hz).digit l hl (i,false)).symm.trans
    ((congrArg (fun x : d.Space => d.digit i (x (i,false))) eq).trans
      ((a.unit hw).digit l hl (i,false)))

variable {a : Reading d P (U ∪ V) X e A} {j : β × Bool → ℕ}

theorem cost (a : Reading d P (U ∪ V) X e A) (r : Bed P U V I F C H K Q Z)
    (c : Chosen P U V U' V' K Z M B H k m X T E R) (g : Good P H A)
    (hf : ∀ z ∈ A, z.1 ∈ U' ×ˢ V') (hs : S ⊆ A)
    (b : Burst T M (d.parent j J) (d.child j J) (N^2)) (hn : 0 < N) (hn' : N ≤ B)
    (he : ∀ z ∈ S, ∀ w ∈ S, ∀ i ∈ J, ∀ t,
      a.coeff (ofPair z) (i,t) = a.coeff (ofPair w) (i,t)) :
    (S.card : ℝ) * N ≤ 256 * M^21 * scale P C := by
  have hsub := image_mono (f := ofPair) hs
  refine b.cost r.toRegular (g.mono hs) c.cloud ?_ (a.travel.mono hsub
    (union_subset_union c.sub₁ c.sub₂) (Subset.refl _)) ?_ hn (c.scale.cutoff r hn') ?_
  · intro z hz
    obtain ⟨hz₁,hz₂⟩ := mem_product.mp (hf _ (hs hz))
    exact mem_product.mpr ⟨mem_union_left _ hz₁, mem_union_right _ hz₂⟩
  · exact ⟨fun g hg => ((a.diag _ (hsub hg)).permit _ _).1,
           fun g hg => ((a.diag _ (hsub hg)).permit _ _).2⟩
  · intro z hz w hw
    exact (a.unit (hs hz)).agree (a.unit (hs hw)) (he z hz w hw) _

end Reading

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

set_option linter.unusedSectionVars false
variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

variable {j : β × Bool → ℕ} {z₀ : Comparison} {D : Finset Comparison}
    {f : Comparison → d.Scalars}

/-- Joint data remaining after the choice of depths and of frequent labels. -/
structure Trial (d : Digits β) (P U V U' V' : Finset ℂ) (I : Finset α)
    (F : α → Finset Segment) (C H K Q Z B M : ℝ) (k m : ℕ)
    (X : ℂ → d.Space) (e j : β × Bool → ℕ) (T E : Finset d.Space) (R : ℝ) : Prop where
  bed : Bed P U V I F C H K Q Z
  chosen : Chosen P U V U' V' K Z M B H k m X T E R
  size : 2 * Fintype.card β ≤ m
  signs : (4:ℝ) ^ Fintype.card β ≤ M
  primes : d.moduli univ ≤ 2 ^ m
  dirs : Directions d j E
  under : ∀ x ∈ T, ground d e x
  read : ∀ i ∈ I, ∀ A, Both P H A → (∀ z ∈ A, z.1 ∈ U' ×ˢ V') →
    (∀ z ∈ A, z.2 ∈ F i) → Nonempty (Reading d P (U ∪ V) X e A)

namespace Digits

def value (d : Digits β) (J : Finset β) := (d.moduli J : ℝ)

theorem val_pos (d : Digits β) (J : Finset β) : 0 < d.value J :=
  Nat.cast_pos.mpr (d.moduli_pos _)

theorem val_mono (d : Digits β) (hj : J ⊆ L) : d.value J ≤ d.value L :=
  Nat.cast_le.mpr (d.moduli_le hj)

theorem val_mul (d : Digits β) (hj : J ⊆ L) :
    d.value (L \ J) * d.value J = d.value L := by
  unfold value moduli
  rw [← Nat.cast_mul,prod_sdiff hj]

end Digits

namespace Trial

variable (t : Trial d P U V U' V' I F C H K Q Z B M k m X e j T E R)

include t
theorem inc (J : Finset β) : Nonempty (Increments d T j J) :=
  t.dirs.increments t.chosen.cloud.nonempty t.chosen.long t.chosen.scale.pos
    ((Nat.mul_le_mul_left _ (card_le_univ J)).trans t.size)
    ((d.moduli_le (subset_univ _)).trans t.primes)

theorem top (J : Finset β) : d.value J ≤ B := by
  apply (d.val_mono (subset_univ J)).trans
  apply le_trans _ t.chosen.scale.spanSmall
  unfold Digits.value
  exact_mod_cast t.primes

theorem single (a : Reading d P (U ∪ V) X e A) (g : Good P H A)
    (hf : ∀ z ∈ A, z.1 ∈ U' ×ˢ V') (hs : S ⊆ A)
    (he : ∀ z ∈ S, ∀ w ∈ S, ∀ i ∈ J, ∀ b,
      a.coeff (ofPair z) (i,b) = a.coeff (ofPair w) (i,b))
    (hn : 0 < N) (hn' : N^2 ≤ d.value J) :
    (S.card : ℝ) ≤ 256 * M^21 * scale P C / N := by
  have h := d.val_pos J
  have h' : 1 ≤ d.value J := by
    unfold Digits.value
    have hc : 1 ≤ d.moduli J := d.moduli_pos J
    exact_mod_cast hc
  have hl : N ≤ √(d.value J) := (Real.le_sqrt hn.le h.le).mpr hn'
  apply (le_div_iff₀ hn).mpr
  apply le_trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  obtain ⟨u⟩ := t.inc J
  refine a.cost t.bed t.chosen g hf hs (j := j) (J := J) ?_ (by positivity) ?_ he
  · rw [sq_sqrt h.le]
    exact u.one t.chosen.cloud
  · exact (sqrt_le_iff.mpr ⟨h.le,le_self_pow₀ h' (by decide)⟩).trans (t.top J)

theorem tags (a : Reading d P (U ∪ V) X e A) (g : Good P H A)
    (hf : ∀ z ∈ A, z.1 ∈ U' ×ˢ V') (hs : S ⊆ A)
    (he : ∀ z ∈ S, ∀ w ∈ S, a.tag J (ofPair z) = a.tag J (ofPair w))
    (hn : 0 < N) (hn' : N^2 ≤ d.value J) :
    (S.card : ℝ) ≤ 256 * M^21 * scale P C / N :=
  t.single a g hf hs (fun _ hz _ hw => a.agree_tag (hs hz) (hs hz) (hs hw) (he _ hz _ hw))
    hn hn'

end Trial

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

set_option linter.unusedSectionVars false
variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

variable {j : β × Bool → ℕ} {z₀ : Comparison} {D : Finset Comparison}
    {f : Comparison → d.Scalars}

def defects (d : Digits β) (v : d.Scalars) : Finset β :=
  univ.filter fun i => v (i,false) = v (i,true)

def signsAt (d : Digits β) (v : d.Scalars) : β → Bool :=
  fun i => decide (v (i,false) = 1)

theorem def_sq (hr : reciprocal d v) {i} (hi : i ∈ defects d v) :
    v (i,false) = 1 ∨ v (i,false) = -1 := by
  apply sq_eq_one_iff.mp
  rw [sq]
  exact ((congrArg (v (i,false) * ·) (mem_filter.mp hi).2)).trans (hr i)

theorem def_sign (hv : reciprocal d v) (hw : reciprocal d w) (h : defects d v = defects d w)
    (he : signsAt d v = signsAt d w) {i} (hi : i ∈ defects d v) :
    v (i,false) = w (i,false) := by
  have hh : v (i,false) = 1 ↔ w (i,false) = 1 := by
    simpa [signsAt] using congrFun he i
  by_cases h₁ : v (i,false) = 1
  · exact h₁.trans (hh.mp h₁).symm
  exact ((def_sq hv hi).resolve_left h₁).trans
    ((def_sq hw (h ▸ hi)).resolve_left (mt hh.mpr h₁)).symm

theorem defect_arith {s r : ℝ} (hm : 1024 ≤ M) (hs : 0 ≤ s)
    (h : s < M * r) : M * (256*M^21*s/M^30) < r := by
  have hp : 0 < M := by linarith
  apply lt_of_mul_lt_mul_left _ hp.le
  apply lt_of_le_of_lt _ h
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hh : 256*M^23 ≤ M^30 := calc
    _ ≤ M*M^23 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = M^24 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  linarith only [mul_le_mul_of_nonneg_right hh hs]

namespace Trial

variable (t : Trial d P U V U' V' I F C H K Q Z B M k m X e j T E R)
include t

theorem split (a : Reading d P (U ∪ V) X e A) (g : Good P H A)
    (hf : ∀ z ∈ A, z.1 ∈ U' ×ˢ V') (h₀ : z₀ ∈ A) (hs : S ⊆ A)
    (ha : scale P C < M * S.card) :
    ∃ z ∈ S, d.value (defects d (a.angles z₀ z)) ≤ M^60 := by
  by_contra! hh
  let B₀ := (univ : Finset β).powerset ×ˢ (univ : Finset (β → Bool))
  let key (z : Comparison) := (defects d (a.angles z₀ z),signsAt d (a.angles z₀ z))
  have hc : (B₀.card : ℝ) ≤ M := by
    unfold B₀
    rw [card_product, card_powerset,card_univ,card_univ,Fintype.card_fun,Fintype.card_bool,
      ← mul_pow]
    norm_num
    exact t.signs
  have hp := t.chosen.scale.mpos
  have hn := scale_nn P t.bed.pos
  apply (defect_arith t.chosen.scale.huge hn ha).not_ge
  refine le_trans (cover_cost (I := B₀) (fun i z => key z = i)
    (fun z _ => ⟨key z,mem_product.mpr ⟨mem_powerset.mpr (subset_univ _),mem_univ _⟩,rfl⟩) ?_)
    (mul_le_mul_of_nonneg_right hc (by positivity))
  intro i hi D hd he
  rcases D.eq_empty_or_nonempty with rfl|⟨z,hz⟩
  · simp only [card_empty,Nat.cast_zero]; positivity
  have hs₁ := hd.trans hs
  apply t.single a g hf hs₁ (J := defects d (a.angles z₀ z)) _ (by positivity)
  · rw [← pow_mul]
    exact (hh z (hd hz)).le
  intro x hx y hy
  have hk := (he x hx).trans (he y hy).symm
  apply a.agree h₀ (hs₁ hx) (hs₁ hy)
  intro j' hj'
  apply def_sign (a.opp h₀ (hs₁ hx)) (a.opp h₀ (hs₁ hy)) (congrArg Prod.fst hk)
    (congrArg Prod.snd hk)
  exact (show defects d (a.angles z₀ z) = defects d (a.angles z₀ x)
    from congrArg Prod.fst ((he z hz).trans (he x hx).symm)) ▸ hj'

end Trial

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

set_option linter.unusedSectionVars false
variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

variable {j : β × Bool → ℕ} {z₀ : Comparison} {D : Finset Comparison}
    {f : Comparison → d.Scalars}

theorem val_sdiff (d : Digits β) (J L : Finset β) : d.value J ≤ d.value (J \ L) * d.value L := by
  calc
    _ = d.value (J \ (J ∩ L)) * d.value (J ∩ L) := (d.val_mul inter_subset_left).symm
    _ ≤ _ := by
      rw [show J \ (J ∩ L) = J \ L by ext; simp]
      exact mul_le_mul_of_nonneg_left (d.val_mono inter_subset_right) (d.val_pos _).le

theorem atom_arith {s r : ℝ} (hm : 1024 ≤ M) (hs : 0 ≤ r) (h : s < M * r) :
    256*M^21*s*M^60 ≤ M^200*r := by
  have hp : 0 < M := by linarith
  calc
    _ ≤ M*M^21*(M*r)*M^60 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_left h.le (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
          (by positivity)) (by positivity))
    _ = M^83*r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by decide)) hs

namespace Trial

variable (t : Trial d P U V U' V' I F C H K Q Z B M k m X e j T E R)
include t

theorem law (a : Reading d P (U ∪ V) X e A) (g : Good P H A)
    (hf : ∀ z ∈ A, z.1 ∈ U' ×ˢ V') (h₀ : z₀ ∈ A) (hs : S ⊆ A)
    (ha : scale P C < M * S.card) (hm : ∀ z ∈ S, Mixed T M (a.turn z₀ z)) :
    CollisionLaw S T (M^200) univ (a.turn z₀) (d.atFirst e)
      (sameOn d (a.angles z₀)) d.value := by
  obtain ⟨z,hz,hsmall⟩ := t.split a g hf h₀ hs ha
  let L := defects d (a.angles z₀ z)
  have hbig := t.chosen.scale.huge
  have hp := t.chosen.scale.mpos
  have h₁ : 1 ≤ M := by linarith
  have h₂ : M ≤ M^200 := le_self_pow₀ h₁ (by decide)
  refine ⟨h₁.trans h₂,?_,⟨z,hz⟩,t.chosen.cloud.nonempty,fun _ _ => d.val_pos _,
    fun _ _ _ hj => d.val_mul hj,?_,?_,?_,?_⟩
  · rw [card_univ]
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 4) _).trans
      (t.signs.trans h₂)
  · intro J _
    exact (t.chosen.cloud.ties _).trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))
  · intro J _ w hw
    exact (t.chosen.cloud.project (hm _ hw) _).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ h₁ (by decide)) (Nat.cast_nonneg _))
  · intro J _ D hd he
    obtain ⟨u⟩ := t.inc (J \ L)
    have hn : ∀ i ∈ J \ L, a.angles z₀ z (i,false) ≠ a.angles z₀ z (i,true) := by
      intro i hi hh
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hh⟩)
    have b := u.two (a.rel h₀ (hs hz)) (hm z hz) hn
    have h' := hd.trans hs
    have he' := a.cost t.bed t.chosen g hf h' b (d.val_pos _) (t.top (J \ L))
      (fun _ hx _ hy => a.agree h₀ (h' hx) (h' hy)
        (fun i hi => he _ hx _ hy i (mem_sdiff.mp hi).1))
    calc
      _ ≤ D.card * (d.value (J \ L) * M^60) := mul_le_mul_of_nonneg_left
        ((val_sdiff d J L).trans (mul_le_mul_of_nonneg_left hsmall (d.val_pos _).le))
        (Nat.cast_nonneg _)
      _ = D.card * d.value (J \ L) * M^60 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right he' (by positivity)).trans
        (atom_arith hbig (Nat.cast_nonneg _) ha)
  · intro J _
    exact split_proj (fun _ hw => a.rel h₀ (hs hw)) t.under J

end Trial

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

set_option linter.unusedSectionVars false
variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

variable {j : β × Bool → ℕ} {z₀ : Comparison} {D : Finset Comparison}
    {f : Comparison → d.Scalars}

variable {s r : ℝ}

theorem Reserves.bigger_room (a : Bed P U V I F C H K Q Z)
    (h : Reserves K Z B M k m) (hr : r ≤ K) :
    2*(Z^2*r)*Z^6 ≤ H := by
  have hp := h.zpos
  have ht : 2*Z^8 ≤ K := by
    apply le_trans _ ((h.pow (show (9:ℕ) ≤ 1000 by decide)).trans h.top)
    rw [pow_succ' Z 8]
    exact mul_le_mul_of_nonneg_right (by linarith [h.base]) (by positivity)
  calc
    _ = r*(2*Z^8) := by ring
    _ ≤ K*K := mul_le_mul hr ht (by positivity) h.kpos.le
    _ ≤ _ := by rw [← sq]; exact a.room

theorem Reserves.first_cost (h : Reserves K Z B M k m) (hs : 0 ≤ s) (hr : 0 < r) :
    (Z^2*r*Z^8)^4 * (256*M^21*s/(M^25*r^4)) + 192*Z⁻¹*s ≤ 1024*Z⁻¹*s := by
  have hp := h.mpos
  have hz := h.zpos
  have hm : 1 ≤ M := by linarith [h.huge]
  have ht : Z^40 * M^21*Z ≤ M^25 :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (h.zle (by decide)) (by positivity))
      h.medium hz.le (by positivity)).trans ((by ring : M*M^21*M = M^23).le.trans
        (pow_le_pow_right₀ hm (by decide)))
  have he : (Z^2*r*Z^8)^4 * (256*M^21*s/(M^25*r^4)) ≤ 256*Z⁻¹*s := by
    rw [← mul_div_assoc,← div_eq_mul_inv,div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) hz]
    linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg hs (pow_nonneg hr.le 4))]
  linarith only [he,mul_nonneg (inv_nonneg.mpr hz.le) hs]

theorem Bed.weighted {ι : Type*} [DecidableEq ι] {Y : ℂ → ι}
    (a : Bed P U V I F C H K Q Z) (h : U' ⊆ U) (hl : U.card ≤ 4*U'.card)
    (hr : 0 < r) (he : ((U'.image Y).card : ℝ) ≤ r) :
    ∃ W ⊆ U', U.card ≤ 256 * W.card ∧ ∀ x ∈ W, weighty P Y (Z^2*r) x := by
  let p := weighty P Y (Z^2*r)
  let W := U'.filter p
  let D := U' \ W
  have hz := a.base
  have hp : 0 < Z := by linarith
  have hd : D ⊆ U' := sdiff_subset
  have ht : (D.card:ℝ) * (Z^2*r) ≤ r * P.card := by
    refine le_trans (sum_loads ((hd.trans h).trans a.side₁) (by positivity) ?_)
      (mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (card_le_card (image_mono Y hd))).trans he) (by positivity))
    intro x hx
    have hh := mem_sdiff.mp hx
    exact le_of_not_ge (fun hh' => hh.2 (mem_filter.mpr ⟨hh.1,hh'⟩))
  have h₁ : (D.card:ℝ) * Z^2 ≤ P.card :=
    le_of_mul_le_mul_right (by nlinarith only [ht]) hr
  have h₂ : (D.card:ℝ) * Z * 2 ≤ U.card := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [a.big₁,h₁]
  have h₃ : 8 * D.card ≤ U.card := by
    have : (8:ℝ) * D.card ≤ U.card := by
      linarith only [h₂,mul_le_mul_of_nonneg_right (by linarith : 4 ≤ Z) (Nat.cast_nonneg D.card)]
    exact_mod_cast this
  have h₄ : D.card + W.card = U'.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  exact ⟨W,filter_subset _ _,by omega,fun _ hx => (mem_filter.mp hx).2⟩

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

set_option linter.unusedSectionVars false
variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

variable {j : β × Bool → ℕ} {z₀ : Comparison} {D : Finset Comparison}
    {f : Comparison → d.Scalars}

namespace Trial

variable (t : Trial d P U V U' V' I F C H K Q Z B M k m X e j T E R)
include t

theorem support (J : Finset β) :
    d.value J ≤ M^200 * ((T.image (d.atFirst e J)).card:ℝ)^8 := by
  let p := d.atFirst e J
  let r : ℝ := (T.image p).card
  have hr : 0 < r := Nat.cast_pos.mpr (card_pos.mpr (t.chosen.cloud.nonempty.image p))
  have he : ((U'.image (p ∘ X)).card : ℝ) ≤ r := by
    rw [← image_image]
    exact Nat.cast_le.mpr (card_le_card (image_mono p
      ((image_mono X subset_union_left).trans t.chosen.cloud.cover)))
  have a := t.bed
  have c := t.chosen
  have h := c.scale
  have hm := h.mpos
  have hz := h.zpos
  have hp := scale_nn P a.pos
  have hK : r ≤ K := (Nat.cast_le.mpr card_image_le).trans c.cloud.size
  obtain ⟨W,hw,hl,hh⟩ := a.weighted c.sub₁ c.large₁ hr he
  obtain ⟨i,hi,A,ha,hs,ht,hA⟩ := a.fire h.toRoom (hw.trans c.sub₁) c.sub₂ hl
    (by have := c.large₂; omega)
  have hu := fun z hz' => product_subset_product hw (Subset.refl V') (hs z hz')
  obtain ⟨b⟩ := t.read _ hi _ ha hu ht
  by_contra! hg
  apply hA.not_ge
  apply le_trans _ (h.first_cost hp hr)
  apply tag_cost a.toRegular ha ((b.project J).link ha.direct.all) (b.determined J)
    (by linarith [a.base]) (by positivity) (h.bigger_room a hK)
    (fun _ hx => hh _ (mem_product.mp (hs _ hx)).1) (by positivity)
  intro D hd he'
  refine t.tags b ha.direct hu hd he' (by positivity) (le_trans ?_ hg.le)
  rw [mul_pow,← pow_mul,← pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [h.huge]) (by decide))
    (by positivity)

theorem projected :
    d.value univ ≤ M^9200 * (T.image (d.atFirst e univ)).card := by
  have c := t.chosen
  obtain ⟨i,hi,A,ha,hs,ht,hA⟩ := t.bed.fire c.scale.toRoom c.sub₁ c.sub₂
    (by have := c.large₁; omega) (by have := c.large₂; omega)
  obtain ⟨b⟩ := t.read _ hi _ ha hs ht
  obtain ⟨z₀,h₀,D,hd,he,hm⟩ := c.mixing t.bed.toRegular ha.direct hA
    (fun _ hx => mem_union_left _ (mem_product.mp (hs _ hx)).1)
    (b.travel.mono Subset.rfl (union_subset_union c.sub₁ c.sub₂) Subset.rfl)
  have h := (t.law b ha.direct hs h₀ hd he hm).bound (fun J _ => t.support J)
  rw [← pow_mul] at h
  exact h

end Trial

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

set_option linter.unusedSectionVars false
variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

variable {j : β × Bool → ℕ} {z₀ : Comparison} {D : Finset Comparison}
    {f : Comparison → d.Scalars}

theorem Cloud.on_projection {W : Finset ℂ} (c : Cloud P U X T K M) (p : d.Space →+ d.Space)
    (hw : W ⊆ U) (h : W.Nonempty) :
    (W.card:ℝ) * (T.image p).card ≤ M^2 * P.card * (W.image (p ∘ X)).card := by
  have hm : 0 < M := by linarith [c.large]
  have ht := Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr c.nonempty)
  obtain ⟨D,hd,hb,he⟩ := Additive.pool (p ∘ X) (h.image (p ∘ X))
    (D := W) (fun _ hx => mem_image_of_mem _ hx)
  have h₀ : D.image X ⊆ T := (image_mono X (hd.trans hw)).trans c.cover
  have h₁ : ∀ x ∈ D.image X, ∀ y ∈ D.image X, p x = p y := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
    exact he a ha b hb'
  have h₂ : ((T.image p).card : ℝ) * (D.image X).card ≤ M*T.card := by
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr ((Additive.diff_fiber p h₁).trans
      (card_le_card (sub_subset_sub Subset.rfl h₀)))).trans c.diff
  have h₃ : (D.card:ℝ) * (T.image p).card ≤ M^2 * P.card := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [mul_le_mul_of_nonneg_right h₂ (mul_nonneg hm.le (Nat.cast_nonneg P.card)),
      mul_le_mul_of_nonneg_right (c.condense (hd.trans hw) Subset.rfl)
        (Nat.cast_nonneg (T.image p).card)]
  have h₄ := Nat.cast_le (α := ℝ) |>.mpr hb
  rw [Nat.cast_mul] at h₄
  linarith only [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (W.image (p ∘ X)).card),
    mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg (T.image p).card)]

namespace Trial

variable (t : Trial d P U V U' V' I F C H K Q Z B M k m X e j T E R)
include t

theorem on_left (p : d.Space →+ d.Space) :
    ((T.image p).card : ℝ) ≤ M^4 * (U.image (p ∘ X)).card := by
  have hn := t.bed.npos
  have hz := t.chosen.scale.zpos
  have hm := t.chosen.scale.mpos
  have hu : (P.card:ℝ) ≤ 2*Z*U'.card := by
    have hl : (U.card:ℝ) ≤ 4 * U'.card := by exact_mod_cast t.chosen.large₁
    linarith only [mul_le_mul_of_nonneg_left hl hz.le,t.bed.big₁]
  have hp : 0 < (U'.card:ℝ) := pos_of_mul_pos_right (hn.trans_le hu) (by positivity)
  have hr : 2 * Z * M^2 ≤ M^4 := calc
    _ ≤ M * M * M^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith [t.chosen.scale.huge]) t.chosen.scale.medium hz.le hm.le)
      (by positivity)
    _ = M^4 := by ring
  have hh := t.chosen.cloud.on_projection p subset_union_left
    (card_pos.mp (Nat.cast_pos.mp hp))
  apply le_of_mul_le_mul_left _ hp
  apply le_trans hh
  calc
    _ ≤ M^2*(2*Z*U'.card)*(U.image (p ∘ X)).card := by
      gcongr
      exact t.chosen.sub₁
    _ = U'.card * (2*Z*M^2) * (U.image (p ∘ X)).card := by ring
    _ ≤ _ := by rw [mul_assoc (U'.card:ℝ)]; gcongr

theorem value_left :
    d.value univ ≤ M^9204 * (U.image ((d.atFirst e univ) ∘ X)).card := by
  have hm := t.chosen.scale.mpos
  exact t.projected.trans ((mul_le_mul_of_nonneg_left (t.on_left _) (by positivity :
    0 ≤ M^9200)).trans (by rw [← mul_assoc,← pow_add]))

end Trial

end Erdos89.Local

end
