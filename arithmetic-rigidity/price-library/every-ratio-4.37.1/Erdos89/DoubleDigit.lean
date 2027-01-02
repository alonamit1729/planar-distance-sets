module

public import Erdos89.ZeroPattern

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

set_option linter.unusedSectionVars false
variable {β : Type} [DecidableEq β] [Fintype β]

/-- An additive tower at each of several distinct rational primes.
The first digit map is used only on the kernel of dropping one digit. -/
structure Digits (β : Type) where
  G : β → Type
  R : β → Type
  [group : ∀ i, AddCommGroup (G i)]
  [field : ∀ i, Field (R i)]
  p : β → ℕ
  prime : ∀ i, (p i).Prime
  inj : Function.Injective p
  [char : ∀ i, CharP (R i) (p i)]
  step : ∀ i, G i →+ G i
  digit : ∀ i, G i → R i
  zero : ∀ i, digit i 0 = 0
  add : ∀ i x y, step i x = 0 → step i y = 0 → digit i (x+y) = digit i x + digit i y
  faithful : ∀ i x, step i x = 0 → digit i x = 0 → x = 0

attribute [instance] Digits.group Digits.field Digits.char

abbrev Digits.Space (d : Digits β) := (j : β × Bool) → d.G j.1
abbrev Digits.Scalars (d : Digits β) := (j : β × Bool) → d.R j.1

namespace Digits
variable (d : Digits β)

def moduli (J : Finset β) : ℕ := ∏ i ∈ J, d.p i

theorem moduli_pos (J : Finset β) : 0 < d.moduli J :=
  prod_pos (fun i _ => (d.prime i).pos)

theorem moduli_le {I J : Finset β} (h : I ⊆ J) : d.moduli I ≤ d.moduli J :=
  prod_le_prod_of_subset_of_one_le h (fun i _ _ => (d.prime i).pos)

theorem read_mul (i : β) {x : d.G i} (hx : d.step i x = 0) (n : ℕ) :
    d.digit i (n • x) = n * d.digit i x := by
  induction n with
  | zero => rw [zero_smul,d.zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [succ_nsmul,d.add _ _ _ (by rw [map_nsmul,hx,smul_zero]) hx,ih,Nat.cast_succ,add_mul,one_mul]

theorem read_sub (i : β) {x y : d.G i} (hx : d.step i x = 0) (hy : d.step i y = 0) :
    d.digit i (x-y) = d.digit i x - d.digit i y := by
  rw [eq_sub_iff_add_eq,← d.add _ _ _ (by rw [map_sub,hx,hy,sub_self]) hy,sub_add_cancel]

theorem equal (i : β) {x y : d.G i} (hx : d.step i x = 0) (hy : d.step i y = 0) :
    d.digit i x = d.digit i y ↔ x = y := by
  constructor
  · intro e
    exact sub_eq_zero.mp (d.faithful _ _ (by rw [map_sub,hx,hy,sub_self])
      (by rw [d.read_sub i hx hy,e,sub_self]))
  exact congrArg _

theorem order (i : β) : primeOrder (d.step i) (d.p i) := by
  intro x hx hn a b ha hb he
  have e := congrArg (d.digit i) he
  rw [d.read_mul _ hx,d.read_mul _ hx] at e
  exact CharP.natCast_injOn_Iio (d.R i) (d.p i) (show a < d.p i from ha)
    (show b < d.p i from hb) (mul_right_cancel₀ (fun h => hn (d.faithful _ _ hx h)) e)

def cut (S : β × Bool → Prop) (e : β × Bool → ℕ) : d.Space →+ d.Space where
  toFun x j := if S j then drop (d.step j.1) (e j) (x j) else 0
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp [ite_add_ite]

def atFirst (e : β × Bool → ℕ) (J : Finset β) :=
  d.cut (fun j => j.1 ∈ J ∧ j.2 = false) (fun j => e j - 1)

def child (e : β × Bool → ℕ) (J : Finset β) :=
  d.cut (fun j => j.1 ∈ J) e

def parent (e : β × Bool → ℕ) (J : Finset β) :=
  d.cut (fun j => j.1 ∈ J) (fun j => e j+1)

theorem child_refines (e : β × Bool → ℕ) (J : Finset β) :
    refines (d.child e J) (d.parent e J) := by
  intro x y h
  ext j
  have he := congrFun h j
  by_cases hj : j.1 ∈ J
  · simp [child,parent,cut,hj,drop_succ] at he ⊢
    rw [he]
  simp [parent,cut,hj]

end Digits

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

open Erdos89.Local.Digits

def bottom (d : Digits β) (x : d.Space) := ∀ j, d.step j.1 (x j) = 0

def reciprocal (d : Digits β) (v : d.Scalars) := ∀ i, v (i,false) * v (i,true) = 1

structure Diagonal (d : Digits β) (φ : d.Space ≃+ d.Space) (v : d.Scalars) : Prop where
  all : ∀ S e, commutes (d.cut S e) φ
  unit : ∀ j, v j ≠ 0
  digit : ∀ x, bottom d x → ∀ j, d.digit j.1 (φ x j) = v j * d.digit j.1 (x j)

theorem Diagonal.bottom_iff (h : Diagonal d φ v) :
    bottom d (φ x) ↔ bottom d x := by
  have hh (x : d.Space) : d.cut (fun _ => True) (fun _ => 1) x = 0 ↔ bottom d x := by
    rw [funext_iff]
    simp only [cut,AddMonoidHom.coe_mk,ZeroHom.coe_mk,if_true,Pi.zero_apply,bottom]
    rfl
  rw [← hh,← hh,h.all,φ.map_eq_zero_iff]

theorem Diagonal.relative (h : Diagonal d φ v) (h' : Diagonal d ψ w) :
    Diagonal d (Local.relative φ ψ) (w/v) := by
  have he : ∀ x, φ (Local.relative φ ψ x) = ψ x := fun x => φ.apply_symm_apply _
  constructor
  · intro T e x
    apply φ.injective
    rw [← h.all,he,he,h'.all]
  · exact fun j => div_ne_zero (h'.unit j) (h.unit j)
  · intro x hx j
    have h₀ : bottom d (Local.relative φ ψ x) :=
      h.bottom_iff.mp (by rw [he]; exact h'.bottom_iff.mpr hx)
    have h₁ := h.digit _ h₀ j
    rw [he,h'.digit _ hx] at h₁
    rw [Pi.div_apply,div_mul_eq_mul_div,eq_div_iff (h.unit j),mul_comm]
    exact h₁.symm

theorem reciprocal_of_pair (h : Diagonal d φ v) (h' : Diagonal d ψ w)
    (he : ∀ i, v (i,false) * v (i,true) = w (i,false) * w (i,true)) :
    reciprocal d (w/v) := by
  intro i
  simp only [Pi.div_apply,div_mul_div_comm,he]
  exact div_self (mul_ne_zero (h'.unit _) (h'.unit _))

theorem bottom.of_parent (hx : d.parent e J x = 0) : bottom d (d.child e J x) := by
  intro j
  have hh := congrFun hx j
  by_cases hj : j.1 ∈ J
  · simpa [parent,child,cut,hj,drop_succ] using hh
  simp [child,cut,hj]

theorem bottom.eq (hx : bottom d x) (hy : bottom d y)
    (he : ∀ j, d.digit j.1 (x j) = d.digit j.1 (y j)) : x = y :=
  funext fun j => (d.equal _ (hx j) (hy j)).mp (he j)

theorem Diagonal.agree (h : Diagonal d φ v) (h' : Diagonal d ψ w)
    (he : ∀ i ∈ J, ∀ t, v (i,t) = w (i,t)) (e) :
    agrees (d.parent e J) (d.child e J) φ ψ := by
  intro x hx
  have he' := bottom.of_parent hx
  have h₀ := h.bottom_iff.mpr he'
  have h₁ := h'.bottom_iff.mpr he'
  have hu : φ (d.child e J x) = ψ (d.child e J x) := by
    apply h₀.eq h₁
    rintro ⟨i,t⟩
    rw [h.digit _ he',h'.digit _ he']
    by_cases hi : i ∈ J
    · rw [he _ hi]
    · simp [child,cut,hi,d.zero]
  unfold child at *
  rw [h.all,h'.all,hu]

theorem reciprocal.both (hv : reciprocal d v) (hw : reciprocal d w)
    (he : ∀ i ∈ J, v (i,false) = w (i,false)) :
    ∀ i ∈ J, ∀ t, v (i,t) = w (i,t) := by
  intro i hi t
  cases t
  · exact he _ hi
  have hn : w (i,false) ≠ 0 := left_ne_zero_of_mul_eq_one (hw i)
  exact mul_left_cancel₀ hn (by rw [← he i hi,hv,he i hi,hw])

theorem Diagonal.permit (h : Diagonal d φ v) (e) (J : Finset β) :
    keeps φ (d.parent e J) ∧ keeps φ (d.child e J) :=
  ⟨(h.all _ _).keeps,(h.all _ _).keeps⟩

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

open Erdos89.Local.Digits

def baseDigit (d : Digits β) (e : β × Bool → ℕ) (x : d.Space) (i : β) :=
  d.digit i (drop (d.step i) (e (i,false) - 1) (x (i,false)))

def ground (d : Digits β) (e : β × Bool → ℕ) (x : d.Space) :=
  ∀ i, d.step i (drop (d.step i) (e (i,false)-1) (x (i,false))) = 0

theorem ground.bottom (hx : ground d e x) (J : Finset β) :
    Local.bottom d (d.atFirst e J x) := by
  rintro ⟨i,t⟩
  by_cases h : i ∈ J ∧ t = false
  · obtain ⟨hi,rfl⟩ := h
    simpa [atFirst,cut,hi] using hx i
  · simp [atFirst,cut,h]

theorem base_eq {i : β} (hi : i ∈ J) (e : β × Bool → ℕ) (x : d.Space) :
    d.digit i (d.atFirst e J x (i,false)) = baseDigit d e x i := by
  simp [atFirst,cut,baseDigit,hi]

theorem ground.proj (hx : ground d e x) (hy : ground d e y) :
    d.atFirst e J x = d.atFirst e J y ↔
    ∀ i ∈ J, baseDigit d e x i = baseDigit d e y i := by
  constructor
  · intro h i hi
    rw [← base_eq hi,← base_eq hi,h]
  · intro h
    apply (hx.bottom J).eq (hy.bottom J)
    rintro ⟨i,t⟩
    by_cases h' : i ∈ J ∧ t = false
    · obtain ⟨hi,rfl⟩ := h'
      exact (base_eq hi _ _).trans ((h i hi).trans (base_eq hi _ _).symm)
    · simp [atFirst,cut,h']

theorem Diagonal.read (h : Diagonal d φ v) (hx : ground d e x) (hy : ground d e y)
    {i : β} (hi : i ∈ J) :
    d.digit i (d.atFirst e J (x-φ y) (i,false)) =
      baseDigit d e x i - v (i,false)*baseDigit d e y i := by
  have hu := h.bottom_iff.mpr (hy.bottom J)
  have he : d.atFirst e J (φ y) = φ (d.atFirst e J y) := h.all _ _ _
  rw [map_sub,he,Pi.sub_apply,d.read_sub i (hx.bottom J (i,false)) (hu (i,false)),
    h.digit _ (hy.bottom J) (i,false),base_eq hi,base_eq hi]

def sameOn (d : Digits β) (f : Comparison → d.Scalars) (J : Finset β)
    (z w : Comparison) := ∀ i ∈ J, f z (i,false) = f w (i,false)

def vanishSet (d : Digits β) (e : β × Bool → ℕ) (J : Finset β) (w : d.Space × d.Space) :=
  J.filter fun i => baseDigit d e w.1 i = baseDigit d e w.2 i

variable {f : Comparison → d.Scalars} {r : Comparison → d.Space ≃+ d.Space}

theorem collide_eq (hh : ∀ z ∈ S, Diagonal d (r z) (f z)) (ht : ∀ x ∈ T, ground d e x)
    {z} (hz : z ∈ tuples S T (d.atFirst e J) r) {i} (hi : i ∈ J) :
    baseDigit d e z.2.1.1 i - baseDigit d e z.2.1.2 i =
      f z.1 (i,false)*(baseDigit d e z.2.2.1 i - baseDigit d e z.2.2.2 i) := by
  obtain ⟨hm,he⟩ := mem_filter.mp hz
  simp only [mem_product] at hm
  have h := hh _ hm.1
  have h₀ := congrArg (fun x : d.Space => d.digit i (x (i,false))) he
  rw [h.read (ht _ hm.2.1.1) (ht _ hm.2.2.1) hi,h.read (ht _ hm.2.1.2) (ht _ hm.2.2.2) hi] at h₀
  linear_combination h₀

theorem split_proj (hh : ∀ z ∈ S, Diagonal d (r z) (f z))
    (ht : ∀ x ∈ T, ground d e x) (J : Finset β) :
    Nonempty (SplitCollision S T r (d.atFirst e) (sameOn d f) J) := by
  refine ⟨⟨vanishSet d e J,fun _ => filter_subset ..,?_,?_⟩⟩
  · intro z hz
    have hm := (mem_filter.mp hz).1
    simp only [mem_product] at hm
    refine ⟨mem_filter.mpr ⟨mem_product.mpr hm.2.1,
        ((ht _ hm.2.1.1).proj (ht _ hm.2.1.2)).mpr ?_⟩,
      mem_filter.mpr ⟨mem_product.mpr hm.2.2,
        ((ht _ hm.2.2.1).proj (ht _ hm.2.2.2)).mpr (fun _ hi => (mem_filter.mp hi).2)⟩⟩
    intro i hi
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    exact sub_eq_zero.mp ((collide_eq hh ht hz hi').trans (by rw [he,sub_self,mul_zero]))
  · intro z hz w hw he i hi
    obtain ⟨hi',hn⟩ := mem_sdiff.mp hi
    have hn' : baseDigit d e z.2.2.1 i - baseDigit d e z.2.2.2 i ≠ 0 :=
      sub_ne_zero.mpr fun h => hn (mem_filter.mpr ⟨hi',h⟩)
    have hw' := collide_eq hh ht hw hi'
    rw [← he] at hw'
    exact mul_right_cancel₀ hn' ((collide_eq hh ht hz hi').symm.trans hw')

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

namespace Digits

abbrev Word (d : Digits β) (J : Finset β) := (i : J) → Fin (d.p i)

theorem word_count (d : Digits β) (J : Finset β) : Fintype.card (d.Word J) = d.moduli J := by
  simp only [Word,Fintype.card_pi,Fintype.card_fin,moduli]
  exact (prod_subtype J (p:=fun i => i ∈ J) (by simp) d.p).symm

def coef (d : Digits β) {J : Finset β} (c : d.Word J) (i : J) :=
  (c i).val * d.moduli (J.erase i.val)

theorem coef_lt (d : Digits β) {J : Finset β} (c : d.Word J) (i : J) :
    d.coef c i < d.moduli J :=
  (Nat.mul_lt_mul_of_pos_right (c i).isLt (d.moduli_pos _)).trans_eq (mul_prod_erase J d.p i.property)

theorem coef_away (d : Digits β) {J : Finset β} (c : d.Word J) {i j : J} (hne : j ≠ i) :
    (d.coef c j : d.R i) = 0 := by
  rw [CharP.cast_eq_zero_iff _ (d.p i)]
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem d.p (mem_erase.mpr
    ⟨fun h => hne (Subtype.ext h.symm),i.property⟩)) _

theorem coef_here (d : Digits β) {J : Finset β} {c c' : d.Word J} {i : J}
    (he : (d.coef c i : d.R i) = d.coef c' i) : c i = c' i := by
  have hp : (d.moduli (J.erase i.val) : d.R i) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff _ (d.p i),moduli,
      (Nat.prime_iff.mp (d.prime i)).dvd_finsetProd_iff]
    rintro ⟨a,ha,h⟩
    exact (mem_erase.mp ha).1
      (d.inj ((Nat.prime_dvd_prime_iff_eq (d.prime _) (d.prime _)).mp h).symm)
  unfold coef at he
  rw [Nat.cast_mul,Nat.cast_mul] at he
  exact Fin.ext (CharP.natCast_injOn_Iio (d.R i) (d.p i) (show (c i).val < _ from (c i).isLt)
    (show (c' i).val < _ from (c' i).isLt) (mul_right_cancel₀ hp he))

def wordSum (d : Digits β) {J : Finset β} (u : β → d.Space) (c : d.Word J) : d.Space :=
  ∑ i : J, d.coef c i • u i

variable {u : β → d.Space}

theorem read_sum (d : Digits β) {e : β × Bool → ℕ} {J : Finset β} {u : β → d.Space}
    (hc : ∀ i, d.parent e J (u i) = 0)
    (c : d.Word J) (i : J) (t : Bool) :
    d.child e J (d.wordSum u c) (i,t) = d.coef c i • d.child e J (u i) (i,t) := by
  rw [wordSum,map_sum,Finset.sum_apply,sum_eq_single_of_mem i (mem_univ _)]
  · rw [map_nsmul,Pi.smul_apply]
  · intro j _ hj
    rw [map_nsmul,Pi.smul_apply]
    have hh : d.step i (d.child e J (u j) (i,t)) = 0 := bottom.of_parent (hc j) (i,t)
    apply d.faithful i
    · rw [map_nsmul,hh,smul_zero]
    rw [d.read_mul _ hh,d.coef_away c hj,zero_mul]

theorem sum_parent (d : Digits β) {e : β × Bool → ℕ} {J : Finset β} {u : β → d.Space}
    (hc : ∀ i, d.parent e J (u i) = 0) (c : d.Word J) :
    d.parent e J (d.wordSum u c) = 0 := by
  simp only [wordSum,map_sum,map_nsmul,hc,smul_zero,sum_const_zero]

end Digits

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

def killed (d : Digits β) (e : β × Bool → ℕ) (E : Finset d.Space) :=
  ∀ x ∈ E-E, ∀ j, drop (d.step j.1) (e j + 1) (x j) = 0

def lit (d : Digits β) (e : β × Bool → ℕ) (x : d.Space) (j : β × Bool) :=
  drop (d.step j.1) (e j) (x j) ≠ 0

structure Directions (d : Digits β) (e : β × Bool → ℕ) (E : Finset d.Space) : Prop where
  killed : Local.killed d e E
  active : ∀ j, ∃ x ∈ E-E, lit d e x j

theorem Directions.both (h : Directions d e E) (i : β) :
    ∃ x ∈ E-E, ∃ y ∈ E-E, ∀ t, lit d e (x+y) (i,t) := by
  obtain ⟨x,hx,he⟩ := h.active (i,false)
  obtain ⟨y,hy,hf⟩ := h.active (i,true)
  have h₀ : 0 ∈ E-E := by
    obtain ⟨a,ha,-⟩ := mem_sub.mp hx
    exact mem_sub.mpr ⟨a,ha,a,ha,sub_self _⟩
  by_cases hh : lit d e x (i,true)
  · exact ⟨x,hx,0,h₀,by rw [add_zero]; rintro (_|_) <;> assumption⟩
  by_cases hh' : lit d e y (i,false)
  · exact ⟨y,hy,0,h₀,by rw [add_zero]; rintro (_|_) <;> assumption⟩
  refine ⟨x,hx,y,hy,?_⟩
  unfold lit at *
  simp only [not_not,ne_eq] at hh hh'
  rintro (_|_) <;> simp only [Pi.add_apply,map_add,hh,hh',add_zero,zero_add] <;> assumption

structure Increments (d : Digits β) (T : Finset d.Space) (e : β × Bool → ℕ)
    (J : Finset β) where
  seq : d.Word J → d.Space
  into : ∀ c, seq c ∈ block T
  zero : ∀ c, d.parent e J (seq c) = 0
  base : (i : J) → Bool → d.R i
  nonzero : ∀ i t, base i t ≠ 0
  read : ∀ c (i : J) t, d.digit i (d.child e J (seq c) (i,t)) = (d.coef c i:d.R i)*base i t

theorem word_in_block {u v : β → d.Space} (hu : ∀ i, u i ∈ E-E) (hv : ∀ i, v i ∈ E-E)
    (ht : T.Nonempty) (hl : Additive.steps T (Additive.halo T) E (Additive.tolerance m) m)
    (hm : 1 ≤ m) (hj : 2*J.card ≤ m) (hp : d.moduli J ≤ 2^m)
    (c : d.Word J) :
    d.wordSum (fun i => u i + v i) c ∈ block T := by
  let f := fun z : J × Bool => if z.2 then v z.1 else u z.1
  have he := hl.long ht hm (I:=univ) (g:=f) (c:=fun z => d.coef c z.1)
    (by simp [Fintype.card_prod]; omega)
    (fun z _ => by unfold f; split; exact hv _; exact hu _)
    (fun z _ => (d.coef_lt c z.1).trans_le hp)
  rw [Fintype.sum_prod_type] at he
  simpa [block,Digits.wordSum,f,Fintype.sum_bool,smul_add,add_comm] using he

theorem Directions.increments (h : Directions d e E)
    (ht : T.Nonempty) (hl : Additive.steps T (Additive.halo T) E (Additive.tolerance m) m)
    (hm : 1 ≤ m) (hj : 2*J.card ≤ m) (hp : d.moduli J ≤ 2^m) :
    Nonempty (Increments d T e J) := by
  choose u hu v hv he using h.both
  let w := fun i => u i + v i
  have h₀ (i) : d.parent e J (w i) = 0 := by
    ext j
    dsimp [w,Digits.parent,Digits.cut]
    split
    · rw [map_add,h.killed _ (hu _),h.killed _ (hv _),zero_add]
    · rfl
  let b := fun (i : J) (t : Bool) => d.digit i (d.child e J (w i) (i,t))
  refine ⟨⟨d.wordSum w,word_in_block hu hv ht hl hm hj hp,d.sum_parent h₀,b,?_,?_⟩⟩
  · intro i t hz
    have hh := d.faithful i _ (bottom.of_parent (h₀ i) (i,t)) hz
    have hx := he i t
    apply hx
    simpa [Digits.child,Digits.cut,i.property,w] using hh
  · intro c i t
    rw [d.read_sum h₀]
    exact d.read_mul _ (bottom.of_parent (h₀ i) (i,t)) _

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

variable {χ : ℂ → d.Space}

theorem Increments.one (u : Increments d T e J)
    (c : Cloud P U χ T K M) : Burst T M (d.parent e J) (d.child e J) (d.moduli J) := by
  have he : Function.Injective (d.child e J ∘ u.seq) := by
    intro x y h
    change d.child e J (u.seq x) = d.child e J (u.seq y) at h
    funext i
    have hh := u.read x i false
    rw [h,u.read] at hh
    exact d.coef_here (mul_right_cancel₀ (u.nonzero i false) hh.symm)
  refine ⟨d.child_refines e J,AddEquiv.refl _,c.mixed_one,univ.image u.seq,?_,?_,?_,?_⟩
  · exact image_subset_iff.mpr fun x _ => block.subset c.nonempty _ (u.into x)
  · rw [card_image_of_injective _ (Function.Injective.of_comp he),card_univ,d.word_count]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact u.zero y
  · intro x hx y hy h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [he h]

/-- Away from the two roots of unity of order dividing two,
the two scalar actions give independent directions. -/
theorem two_by_two {F : Type*} [Field F] {v w a b c f : F}
    (hne : v ≠ w) (h₁ : a+v*b = c+v*f) (h₂ : a+w*b = c+w*f) :
    a = c ∧ b = f := by
  have he : (v-w)*(b-f) = 0 := by linear_combination h₁-h₂
  have h := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne))
  exact ⟨add_right_cancel (h ▸ h₁ : a+v*f = c+v*f),h⟩

def Increments.combo (u : Increments d T e J) (φ : d.Space ≃+ d.Space)
    (z : d.Word J × d.Word J) := u.seq z.1 + φ (u.seq z.2)

theorem Increments.read_combo (u : Increments d T e J)
    (h : Diagonal d φ v) (z : d.Word J × d.Word J) (i : J) (t : Bool) :
    d.digit i (d.child e J (u.combo φ z) (i,t)) =
    ((d.coef z.1 i : d.R i) + v (i,t)*(d.coef z.2 i : d.R i)) * u.base i t := by
  have h₀ := bottom.of_parent (u.zero z.1)
  have h₁ := bottom.of_parent (u.zero z.2)
  have h₂ : d.child e J (φ (u.seq z.2)) = φ (d.child e J (u.seq z.2)) := h.all _ _ _
  rw [combo,map_add,h₂,Pi.add_apply,d.add i _ _ (h₀ (i,t)) (h.bottom_iff.mpr h₁ (i,t)),
    h.digit _ h₁ (i,t),u.read,u.read,add_mul,mul_assoc]

theorem Increments.two (u : Increments d T e J) (h : Diagonal d φ v)
    (h₀ : Mixed T M φ) (h₁ : ∀ i ∈ J, v (i,false) ≠ v (i,true)) :
    Burst T M (d.parent e J) (d.child e J) ((d.moduli J:ℝ)^2) := by
  have he : Function.Injective (d.child e J ∘ u.combo φ) := by
    intro x y he
    change d.child e J (u.combo φ x) = d.child e J (u.combo φ y) at he
    have hh (i : J) (t : Bool) :
        (d.coef x.1 i : d.R i)+v (i,t)*d.coef x.2 i = (d.coef y.1 i : d.R i)+v (i,t)*d.coef y.2 i := by
      have hx := u.read_combo h x i t
      rw [he,u.read_combo h] at hx
      exact mul_right_cancel₀ (u.nonzero i t) hx.symm
    have h₃ (i : J) := two_by_two (h₁ i i.property) (hh i false) (hh i true)
    exact Prod.ext (funext fun i => d.coef_here (h₃ i).1) (funext fun i => d.coef_here (h₃ i).2)
  refine ⟨d.child_refines e J,φ,h₀,univ.image (u.combo φ),?_,?_,?_,?_⟩
  · exact image_subset_iff.mpr fun z _ => add_mem_add (u.into z.1)
      (mem_image_of_mem _ (u.into z.2))
  · rw [card_image_of_injective _ (Function.Injective.of_comp he),card_univ,
      Fintype.card_prod,d.word_count,Nat.cast_mul,sq]
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [combo,map_add, u.zero,(h.permit e J).1 _ |>.mpr (u.zero z.2),add_zero]
  · intro x hx y hy h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [he h]

end Erdos89.Local

end
