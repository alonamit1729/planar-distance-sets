module

public import Erdos89.LowerProjection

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

/-- Joint coordinates, seen at a possibly different depth in each tower. -/
abbrev Digits.Tower (d : Digits β) := (i : β × Bool) → ℕ → ℂ → d.G i.1

def jointDepth (d : Digits β) (X : d.Tower) (e : β × Bool → ℕ) (x : ℂ) : d.Space :=
  fun i => X i (e i) x

def initials (d : Digits β) (X : d.Tower) (x : ℂ) : (i : β) → d.G i :=
  fun i => X (i,false) 1 x

structure JointData (d : Digits β) (P U V : Finset ℂ) (I : Finset α) (F : α → Finset Segment)
    (H B : ℝ) (X : d.Tower) : Prop where
  scalar : ∀ i, ScalarData P U V I F H B (X i) (d.step i.1)
  read : ∀ e, (∀ i, 1 ≤ e i) → ∀ i ∈ I, ∀ A, Both P H A → (∀ z ∈ A, z.1 ∈ U ×ˢ V) →
    (∀ z ∈ A, z.2 ∈ F i) → Nonempty (Reading d P (U ∪ V) (jointDepth d X e) e A)

structure JointRoom (d : Digits β) (K Q Z B M : ℝ) (k m : ℕ) : Prop
    extends Reserves K Z B M k m where
  size : 2 * Fintype.card β ≤ m
  signs : (4:ℝ) ^ Fintype.card β ≤ M
  primes : d.moduli univ ≤ 2 ^ m
  sample : 8 * (Fintype.card (β × Bool) : ℝ) ≤ Q
  pack : B * (B^257)^Fintype.card (β × Bool) ≤ K

theorem choose_dirs (ht : ∀ x ∈ E, ∀ i, drop (d.step i.1) (e i) (x i) = 0)
    (hv : ∀ i, ∃ x ∈ E-E, x i ≠ 0) : ∃ j, Directions d j E := by
  let Q (i : β × Bool) (r : ℕ) := ∃ x ∈ E-E, drop (d.step i.1) r (x i) ≠ 0
  let j (i) := Nat.findGreatest (Q i) (e i)
  refine ⟨j,?_,?_⟩
  · intro x hx i
    by_cases h : j i + 1 ≤ e i
    · exact of_not_not fun h' => Nat.findGreatest_is_greatest (P := Q i)
        (Nat.lt_succ_self (j i)) h ⟨x,hx,h'⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
    refine drop_vanish (n := e i) ?_ (by omega)
    change drop _ _ (a i - b i) = 0
    rw [map_sub,ht a ha i,ht b hb i,sub_self]
  · intro i
    have h : Q i 0 := hv i
    exact Nat.findGreatest_spec (Nat.zero_le (e i)) h

theorem depth_first {ι : Type*} [AddCommGroup ι] {Y : ℕ → ℂ → ι} {p : ι →+ ι}
    (h : ∀ i, p ∘ Y (i+1) = Y i) (x : ℂ) (he : 1 ≤ n) :
    drop p (n-1) (Y n x) = Y 1 x := by
  induction n,he using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hh : drop p 1 (Y (n+1) x) = Y n x := congrFun (h n) x
    rw [show n+1-1 = n-1+1 by omega,drop_add,hh,ih]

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

namespace JointData

variable {X : d.Tower} (s : JointData d P U V I F H B X)
include s

theorem proj (he : ∀ i, 1 ≤ e i) :
    (U.image ((d.atFirst e univ) ∘ jointDepth d X e)).card ≤ (U.image (initials d X)).card := by
  let f : ((i : β) → d.G i) → d.Space := fun x i => if i.2 then 0 else x i.1
  have hh : (d.atFirst e univ) ∘ jointDepth d X e = f ∘ initials d X := by
    funext x i
    rcases i with ⟨i,b⟩
    cases b
    · simpa [Digits.atFirst,Digits.cut,jointDepth,initials,f] using
        depth_first (s.scalar (i,false)).step x (he (i,false))
    · simp [Digits.atFirst,Digits.cut,f]
  rw [hh,← image_image]
  exact card_image_le

theorem trial (a : Bed P U V I F C H K Q Z) (h : JointRoom d K Q Z B M k m) :
    ∃ e, (∀ i, 1 ≤ e i) ∧ ∃ U' V' j T E R,
      Trial d P U V U' V' I F C H K Q Z B M k m (jointDepth d X e) e j T E R := by
  obtain ⟨e,he,hd⟩ := simultaneous_depths (G := fun i : β × Bool => d.G i.1)
    a h.toRoom X (fun i => d.step i.1) (fun i => (s.scalar i).ladder)
  let Y := jointDepth d X e
  have hb : compatible P H (U ×ˢ V) Y I F := by
    intro i hi A ha hu hv
    obtain ⟨b⟩ := s.read e he _ hi _ ha hu hv
    exact ⟨_,⟨b.act⟩⟩
  have hp := h.bpos
  have h₀ := joint_support (G := fun i : β × Bool => d.G i.1) (X := Y)
    a h.toRoom h.sample hd
  obtain ⟨U',V',T,E,R,c⟩ := a.choose_labels h.toReserves hb h₀ (by positivity) h.pack
  have ht : ∀ x ∈ T, ∀ i, drop (d.step i.1) (e i) (x i) = 0 := by
    intro x hx i
    rw [c.whole] at hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact depth_vanish (s.scalar i).step u
      ((s.scalar i).base _ (union_subset_union c.sub₁ c.sub₂ hu)) _
  have hv : ∀ i, ∃ x ∈ E-E, x i ≠ 0 := fun i =>
    c.visible a (Pi.evalAddMonoidHom (fun i : β × Bool => d.G i.1) i) (hd i)
  obtain ⟨j,hj⟩ := choose_dirs (fun _ hx => ht _ (c.subset hx)) hv
  refine ⟨e,he,U',V',j,T,E,R,a,c,h.size,h.signs,h.primes,hj,?_,?_⟩
  · intro x hx i
    rw [← drop_succ,Nat.sub_add_cancel (he (i,false))]
    exact ht _ hx (i,false)
  · intro i hi A ha hu hw
    exact s.read e he _ hi _ ha (fun _ hx => product_subset_product c.sub₁ c.sub₂
      (hu _ hx)) hw

/-- A joint test in a list of distinct residue characteristics.
The alphabet on the designated side must cover the product up to a fixed loss. -/
theorem test (a : Bed P U V I F C H K Q Z) (h : JointRoom d K Q Z B M k m) :
    (d.moduli univ : ℝ) ≤ M^9204 * (U.image (initials d X)).card := by
  obtain ⟨e,he,U',V',j,T,E,R,t⟩ := s.trial a h
  have hm := h.mpos
  exact t.value_left.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (s.proj he))
    (by positivity))

end JointData

end Erdos89.Local

end
