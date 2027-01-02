module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio-4.37.1) for Lean 4.37.1 and its Mathlib (2027-01-02).

public import Erdos89.JointTest

public import Erdos89.Conjugation

@[expose] public section

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

/-- Use the valuation subring in the field itself. Completion is unnecessary. -/
abbrev val (v : Place 𝕜) := v.valuation 𝕜
abbrev O (v : Place 𝕜) := (val v).valuationSubring
abbrev Res (v : Place 𝕜) := IsLocalRing.ResidueField (O v)

theorem integer (v : Place 𝕜) (x : 𝓞 𝕜) : val v (algebraMap _ 𝕜 x) ≤ 1 :=
  (v.valuation_of_algebraMap x).le.trans (v.intValuation_le_one _)

def inc (v : Place 𝕜) : 𝓞 𝕜 →+* O v :=
  (algebraMap (𝓞 𝕜) 𝕜).codRestrict (O v) (fun x => integer v x)

theorem residue_eq {a b : O v} :
    IsLocalRing.residue _ a = IsLocalRing.residue _ b ↔ val v ((a:𝕜)-b) < 1 := by
  rw [← sub_eq_zero,← map_sub,IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff 𝕜 (val v)]
  rfl

def reduce (v : Place 𝕜) : (𝓞 𝕜 ⧸ v.asIdeal) →+* Res v :=
  Ideal.Quotient.lift _ ((IsLocalRing.residue (O v)).comp (inc v)) (by
    intro a ha
    rw [RingHom.comp_apply,IsLocalRing.residue_eq_zero_iff,
      Valuation.mem_maximalIdeal_iff 𝕜 (val v)]
    exact (v.valuation_lt_one_iff_mem a).mpr ha)

theorem onto (v : Place 𝕜) : Function.Surjective (reduce v) := by
  intro r
  obtain ⟨a,rfl⟩ := IsLocalRing.residue_surjective r
  have ha : val v a ≤ 1 := a.property
  obtain ⟨x,hx⟩ := v.exists_valuation_sub_lt_of_integer ha 1
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  change IsLocalRing.residue _ (inc v x) = IsLocalRing.residue _ a
  rw [residue_eq]
  exact hx

theorem card_res (v : Place 𝕜) : Nat.card (Res v) = Ideal.absNorm v.asIdeal := by
  let _ : v.asIdeal.IsMaximal := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  rw [Ideal.absNorm_eq_natCard]
  exact Nat.card_congr (Equiv.ofBijective _ ⟨(reduce v).injective, onto v⟩).symm

instance resFinite (v : Place 𝕜) : Finite (Res v) :=
  Nat.finite_of_card_ne_zero (by rw [card_res]; exact mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)

abbrev prime (v : Place 𝕜) := ringChar (Res v)

theorem natPrime (v : Place 𝕜) : Nat.Prime (prime v) :=
  CharP.char_is_prime (Res v) _

/-- Reduction with a default outside the valuation subring. -/
def red (v : Place 𝕜) (x : 𝕜) : Res v :=
  if h : val v x ≤ 1 then IsLocalRing.residue _ (⟨x,h⟩ : O v) else 0

theorem red_eq (hx : val v x ≤ 1) :
    red v x = IsLocalRing.residue _ (⟨x,hx⟩ : O v) := dif_pos hx

theorem red_zero_iff (hx : val v x ≤ 1) : red v x = 0 ↔ val v x < 1 := by
  rw [red_eq hx,IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

theorem red_ne (hx : val v x = 1) : red v x ≠ 0 :=
  mt (red_zero_iff hx.le).mp hx.not_lt

theorem red_iff (hx : val v x ≤ 1) (hy : val v y ≤ 1) :
    red v x = red v y ↔ val v (x-y) < 1 := by
  rw [red_eq hx,red_eq hy,residue_eq]

theorem red_add (hx : val v x ≤ 1) (hy : val v y ≤ 1) :
    red v (x+y) = red v x + red v y := by
  rw [red_eq ((Valuation.map_add _ _ _).trans (max_le hx hy)),red_eq hx,red_eq hy,← map_add]
  rfl

theorem red_mul (hx : val v x ≤ 1) (hy : val v y ≤ 1) :
    red v (x*y) = red v x * red v y := by
  rw [red_eq (show val v (x*y) ≤ 1 by rw [map_mul]; exact mul_le_one₀ hx zero_le hy),
      red_eq hx,red_eq hy]
  exact map_mul (IsLocalRing.residue (O v)) (⟨x,hx⟩ : O v) (⟨y,hy⟩ : O v)

@[simp] theorem red_zero (v : Place 𝕜) : red v 0 = 0 := by
  rw [red_eq (show val v 0 ≤ 1 by simp)]
  exact map_zero (IsLocalRing.residue (O v))

@[simp] theorem red_one (v : Place 𝕜) : red v 1 = 1 := by
  rw [red_eq (map_one (val v)).le]
  exact map_one (IsLocalRing.residue (O v))

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

def uniform (v : Place 𝕜) : 𝕜 := algebraMap _ 𝕜 v.intValuation_exists_uniformizer.choose

theorem val_uniform (v : Place 𝕜) : val v (uniform v) = WithZero.exp (-1 : ℤ) :=
  (v.valuation_of_algebraMap _).trans v.intValuation_exists_uniformizer.choose_spec

theorem upos (v : Place 𝕜) : 0 < val v (uniform v) :=
  (val_uniform v).symm ▸ WithZero.exp_pos

theorem une (v : Place 𝕜) : uniform v ≠ 0 := (val v).ne_zero_iff.mp (upos v).ne'

theorem ult (v : Place 𝕜) : val v (uniform v) < 1 := by
  rw [val_uniform,← WithZero.exp_zero (M := ℤ),WithZero.exp_lt_exp]
  decide

theorem val_lt_one : val v x < 1 ↔ val v x ≤ val v (uniform v) := by
  by_cases h : val v x = 0
  · rw [h]; exact iff_of_true zero_lt_one (upos v).le
  rw [val_uniform,← WithZero.exp_log h,← WithZero.exp_zero (M := ℤ),
    WithZero.exp_lt_exp,WithZero.exp_le_exp]
  omega

theorem val_uniform_mul : val v (uniform v*x) < 1 ↔ val v x ≤ 1 := by
  rw [val_lt_one,map_mul, mul_le_iff_le_one_right (upos v)]

abbrev lattice (v : Place 𝕜) := (O v).toSubring.toAddSubgroup
abbrev Coset (v : Place 𝕜) := 𝕜 ⧸ lattice v
def cls (v : Place 𝕜) : 𝕜 →+ Coset v := QuotientAddGroup.mk' _

theorem reps (v : Place 𝕜) : Function.Surjective (cls v) :=
  QuotientAddGroup.mk'_surjective _

@[simp] theorem cls_zero : cls v x = 0 ↔ val v x ≤ 1 :=
  QuotientAddGroup.eq_zero_iff _

theorem cls_eq : cls v x = cls v y ↔ val v (x-y) ≤ 1 := by
  rw [← sub_eq_zero,← map_sub,cls_zero]

def times (h : val v u ≤ 1) : Coset v →+ Coset v :=
  QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft u) (by
    intro x hx
    change val v (u*x) ≤ 1
    rw [map_mul]
    exact mul_le_one₀ h zero_le hx)

@[simp] theorem times_cls (h : val v u ≤ 1) (x : 𝕜) :
    times h (cls v x) = cls v (u*x) := rfl

def step (v : Place 𝕜) := times (ult v).le

@[simp] theorem step_cls (v : Place 𝕜) (x : 𝕜) :
    step v (cls v x) = cls v (uniform v*x) := rfl

theorem times_commute (h : val v u ≤ 1) (x : Coset v) :
    step v (times h x) = times h (step v x) := by
  obtain ⟨x,rfl⟩ := reps v x
  simp only [step_cls,times_cls,mul_left_comm (uniform v) u]

def repr (v : Place 𝕜) (x : Coset v) : 𝕜 := (reps v x).choose

@[simp] theorem cls_repr (v : Place 𝕜) (x : Coset v) : cls v (repr v x) = x :=
  (reps v x).choose_spec

def digit (v : Place 𝕜) (x : Coset v) : Res v := red v (uniform v * repr v x)

theorem digit_cls (hx : val v (uniform v*x) ≤ 1) :
    digit v (cls v x) = red v (uniform v*x) := by
  have hr : val v (uniform v * repr v (cls v x)) ≤ 1 := by
    rw [← cls_zero,← step_cls,cls_repr,step_cls,cls_zero]
    exact hx
  apply (red_iff hr hx).mpr
  rw [← mul_sub,val_uniform_mul,← cls_eq,cls_repr]

@[simp] theorem digit_zero (v : Place 𝕜) : digit v 0 = 0 := by
  simpa using digit_cls (v := v) (x := 0) (by simp)

theorem digit_add (v : Place 𝕜) (a b : Coset v) (ha : step v a = 0) (hb : step v b = 0) :
    digit v (a+b) = digit v a + digit v b := by
  obtain ⟨x,rfl⟩ := reps v a
  obtain ⟨y,rfl⟩ := reps v b
  rw [step_cls,cls_zero] at ha hb
  rw [← map_add,digit_cls (by rw [mul_add]; exact (Valuation.map_add _ _ _).trans (max_le ha hb)),digit_cls ha,digit_cls hb,mul_add,red_add ha hb]

theorem faithful (v : Place 𝕜) (a : Coset v) (ha : step v a = 0) (h : digit v a = 0) :
    a = 0 := by
  obtain ⟨x,rfl⟩ := reps v a
  rw [step_cls,cls_zero] at ha
  rwa [digit_cls ha,red_zero_iff ha,val_uniform_mul,← cls_zero] at h

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

theorem val_ne (h : val v u = 1) : u ≠ 0 :=
  (val v).ne_zero_iff.mp (h.trans_ne one_ne_zero)

theorem times_bijective (h : val v u = 1) : Function.Bijective (times h.le) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨x,rfl⟩ := reps v a
    rwa [times_cls,cls_zero,map_mul,h,one_mul,← cls_zero] at ha
  · intro a
    obtain ⟨x,rfl⟩ := reps v a
    exact ⟨cls v (x/u),by rw [times_cls,mul_div_cancel₀ _ (val_ne h)]⟩

def action (v : Place 𝕜) (u : 𝕜) : Coset v ≃+ Coset v :=
  if hu : val v u = 1 then AddEquiv.ofBijective _ (times_bijective hu) else AddEquiv.refl _

theorem action_apply (hu : val v u = 1) (a : Coset v) :
    action v u a = times hu.le a := by rw [action,dif_pos hu]; rfl

theorem action_cls (hu : val v u = 1) (x : 𝕜) :
    action v u (cls v x) = cls v (u*x) := by rw [action_apply hu,times_cls]

theorem action_commutes (hu : val v u = 1) : commutes (step v) (action v u) := by
  intro a
  rw [action_apply hu,action_apply hu,times_commute]

theorem action_digit (hu : val v u = 1) {a : Coset v} (ha : step v a = 0) :
    digit v (action v u a) = red v u * digit v a := by
  obtain ⟨x,rfl⟩ := reps v a
  rw [step_cls,cls_zero] at ha
  have h : val v (uniform v*(u*x)) ≤ 1 := by
    rw [mul_left_comm,map_mul,hu,one_mul]
    exact ha
  rw [action_cls hu,digit_cls h,digit_cls ha,mul_left_comm,red_mul hu.le ha]

theorem digit_eq {a b : Coset v} (ha : step v a = 0) (hb : step v b = 0)
    (he : digit v a = digit v b) : a = b := by
  apply sub_eq_zero.mp
  apply faithful v _ (by rw [map_sub,ha,hb,sub_self])
  have ht := digit_add v (a-b) b (by rw [map_sub,ha,hb,sub_self]) hb
  rw [sub_add_cancel,he] at ht
  exact (add_right_cancel (ht.symm.trans (zero_add _).symm))

theorem action_agrees (hu : val v u = 1) (hw : val v w = 1) (he : red v u = red v w) :
    agrees (step v) (AddMonoidHom.id _) (action v u) (action v w) := by
  intro a ha
  change action v u a = action v w a
  apply digit_eq
  · rw [action_commutes hu _,ha,map_zero]
  · rw [action_commutes hw _,ha,map_zero]
  · rw [action_digit hu ha,action_digit hw ha,he]

def code (v : Place 𝕜) (i : ℕ) : 𝕜 →+ Coset v :=
  (cls v).comp (AddMonoidHom.mulRight (uniform v ^ i)⁻¹)

theorem code_eq (v : Place 𝕜) (i : ℕ) (x : 𝕜) :
    code v i x = cls v (x/uniform v^i) := by rw [div_eq_mul_inv]; rfl

theorem code_step (v : Place 𝕜) (i : ℕ) (x : 𝕜) :
    step v (code v (i+1) x) = code v i x := by
  rw [code_eq,code_eq,step_cls,pow_succ']
  congr 1
  have h := une v
  field_simp

theorem code_scale (hu : val v u = 1) (i : ℕ) (x : 𝕜) :
    code v i (u*x) = action v u (code v i x) := by
  rw [code_eq,code_eq,action_cls hu,mul_div_assoc]

@[simp] theorem code_base (v : Place 𝕜) (x : 𝕜) : code v 0 x = cls v x := by simp [code_eq]

theorem code_one (hx : val v x ≤ 1) : digit v (code v 1 x) = red v x := by
  rw [code_eq,pow_one,digit_cls (by rw [mul_div_cancel₀ _ (une v)];exact hx),
    mul_div_cancel₀ _ (une v)]

theorem one_iff : code v 1 x = code v 1 y ↔ val v (x-y) < 1 := by
  rw [← sub_eq_zero,← map_sub,code_eq,pow_one,cls_zero,Valuation.map_div,
    div_le_one₀ (upos _),val_lt_one]

theorem one_res (hx : val v x ≤ 1) (hy : val v y ≤ 1) :
    code v 1 x = code v 1 y ↔ red v x = red v y := one_iff.trans (red_iff hx hy).symm

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Filter

theorem deep_ne (v : Place 𝕜) (hx : x ≠ 0) : ∀ᶠ i in atTop, code v i x ≠ 0 := by
  have h := (val v).ne_zero_iff.mpr hx
  filter_upwards [eventually_ge_atTop ((val v x).log.natAbs + 1)] with i hi
  rw [code_eq,Ne,cls_zero,Valuation.map_div, map_pow,
    div_le_one₀ (pow_pos (upos _) _),val_uniform,← WithZero.exp_nsmul,← WithZero.exp_log h,
    WithZero.exp_le_exp,nsmul_eq_mul]
  omega

theorem separate {α : Type*} {P : Finset α} {X : α → 𝕜} (v : Place 𝕜)
    (hx : Set.InjOn X P) :
    ∀ᶠ i : ℕ in atTop, Set.InjOn (code v i ∘ X) P := by
  suffices h : ∀ᶠ i : ℕ in atTop, ∀ x ∈ P, ∀ y ∈ P, code v i (X x) = code v i (X y) → x = y
    from h.mono fun _ hi _ ha _ hb => hi _ ha _ hb
  apply (eventually_all_finset P).mpr
  intro x ha
  apply (eventually_all_finset P).mpr
  intro y hb
  by_cases h : x = y
  · exact Eventually.of_forall fun _ _ => h
  filter_upwards [deep_ne v (sub_ne_zero.mpr (mt (hx ha hb) h))] with i hi
  rw [map_sub,Ne,sub_eq_zero] at hi
  exact fun e => (hi e).elim

theorem digit_order (v : Place 𝕜) : primeOrder (step v) (prime v) := by
  let d : Digits Unit :=
    { G := fun _ => Coset v
      R := fun _ => Res v
      p := fun _ => prime v
      prime := fun _ => natPrime v
      inj := fun _ _ _ => Subsingleton.elim _ _
      step := fun _ => step v
      digit := fun _ => digit v
      zero := fun _ => digit_zero v
      add := fun _ => digit_add v
      faithful := fun _ => faithful v }
  exact d.order ()

variable {β : Type} [DecidableEq β] [Fintype β]

def system (V : β → Place 𝕜) (h : Function.Injective (prime ∘ V)) : Digits β where
  G i := Coset (V i)
  R i := Res (V i)
  p i := prime (V i)
  prime i := natPrime (V i)
  inj := h
  step i := step (V i)
  digit i := digit (V i)
  zero i := digit_zero (V i)
  add i := digit_add (V i)
  faithful i := faithful (V i)

def diagonal {V : β → Place 𝕜} (h : Function.Injective (prime ∘ V)) (u : β × Bool → 𝕜) :
    (system V h).Space ≃+ (system V h).Space :=
  AddEquiv.piCongrRight (Ms := fun i : β × Bool => Coset (V i.1))
    (Ns := fun i : β × Bool => Coset (V i.1)) (fun i => action (V i.1) (u i))

theorem diagonals {V : β → Place 𝕜} (h : Function.Injective (prime ∘ V)) {u : β × Bool → 𝕜}
    (hu : ∀ i, val (V i.1) (u i) = 1) :
    Diagonal (system V h) (diagonal h u) (fun i => red (V i.1) (u i)) := by
  constructor
  · intro S e a
    funext i
    change (if S i then drop (step (V i.1)) (e i) (action (V i.1) (u i) (a i)) else 0) =
      action (V i.1) (u i) (if S i then drop (step (V i.1)) (e i) (a i) else 0)
    split
    · exact (action_commutes (hu i)).iter _ _
    · exact (map_zero _).symm
  · exact fun i => red_ne (hu i)
  · exact fun _ ha i => action_digit (hu i) (ha i)

end Erdos89.FinitePlace

end
