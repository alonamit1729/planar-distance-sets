module

public import Erdos89.HeavyRows

@[expose] public section

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

namespace Axis
variable (X : Axis P F b)

def shell (p : Place F.K) (x : ℂ) := (val p (X.atPt x)).log

theorem shell_val (hx : 1 < val p (X.atPt x)) :
    val p (X.atPt x) = WithZero.exp (X.shell p x) :=
  (WithZero.exp_log (zero_lt_one.trans hx).ne').symm

theorem outer {s : Segment} (h₁ : 1 < val p (X.atPt s.1)) (h₂ : val p (X.atPt s.2) ≤ 1) :
    val p (X.delta s) = val p (X.atPt s.1) :=
  (val p).map_sub_eq_of_lt_right (h₂.trans_lt h₁)

theorem outer_mark (hz : z ∈ all P) (h₁ : 1 < val p (X.atPt z.1.1))
    (h₂ : val p (X.atPt z.1.2) ≤ 1) (h₃ : 1 < val p (X.atPt z.2.1))
    (h₄ : val p (X.atPt z.2.2) ≤ 1) :
    X.shell p z.2.1 - X.shell p z.1.1 = (val p (X.coeff X (ofPair z))).log := by
  have he : X.delta z.2 = X.coeff X (ofPair z) * X.delta z.1 :=
    X.moved (o := false) X hz
  have hh := congrArg (val p) he
  rw [map_mul,X.outer h₁ h₂,X.outer h₃ h₄] at hh
  have hn : val p (X.coeff X (ofPair z)) ≠ 0 :=
    (val p).ne_zero_iff.mpr (X.slope_ne (o := false) X hz)
  rw [shell,shell,hh,WithZero.log_mul hn (zero_lt_one.trans h₁).ne',add_sub_cancel_right]

theorem constant_outer (hu : U.Nonempty) (hu' : ∀ x ∈ U, 1 < val p (X.atPt x))
    (hv : X.inside p V) (hc : ∀ x ∈ U, X.shell p x = q) :
    ∃ W : Axis P F b, W.Normal p V U ∧ ∀ x ∈ V, ∀ y ∈ V, W.residue p x = W.residue p y := by
  obtain ⟨x,hx⟩ := hu
  have hp := hu' x hx
  have hp' := zero_lt_one.trans hp
  have hn : X.atPt x ≠ 0 := (val p).ne_zero_iff.mp hp'.ne'
  let W := X.adjust (X.atPt x)⁻¹ 0 (inv_ne_zero hn)
  have hc' (y) (hy : y ∈ U) : val p (X.atPt y) = val p (X.atPt x) := by
    rw [X.shell_val (hu' _ hy),X.shell_val hp,hc _ hx,hc _ hy]
  have h₁ (y) (hy : y ∈ V) : val p (W.atPt y) < 1 := by
    change val p ((X.atPt x)⁻¹*X.atPt y + 0) < 1
    rw [add_zero,map_mul,map_inv₀,inv_mul_lt_iff₀ hp',mul_one]
    exact (hv y hy).trans_lt hp
  have h₂ (y) (hy : y ∈ U) : val p (W.atPt y) = 1 := by
    change val p ((X.atPt x)⁻¹*X.atPt y + 0) = 1
    rw [add_zero,map_mul,map_inv₀,hc' _ hy,inv_mul_cancel₀ hp'.ne']
  refine ⟨W,⟨?_,?_⟩,?_⟩
  · intro y hy
    exact (mem_union.mp hy).elim (fun h => (h₁ y h).le) (fun h => (h₂ y h).le)
  · intro s hs
    obtain ⟨ha,hb⟩ := mem_product.mp hs
    exact ((val p).map_sub_eq_of_lt_left ((h₁ _ ha).trans_eq (h₂ _ hb).symm)).trans (h₂ _ hb)
  · intro y hy z hz
    exact ((red_zero_iff (h₁ _ hy).le).mpr (h₁ _ hy)).trans
      ((red_zero_iff (h₁ _ hz).le).mpr (h₁ _ hz)).symm

end Axis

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

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

/-- Rows in this collection have disjoint length sets. Each row has
one coordinate in which one side lies strictly outside the other's ball. -/
structure Exterior (P : Finset ℂ) (F : StableField) (I : Finset α)
    (U V : α → Finset ℂ) (M : ℝ) : Prop where
  sep : Separate P I U V
  out : ∀ i ∈ I, ∃ (p : Place F.K) (b : Bool) (X : Axis P F b),
    M^50 ≤ (prime p:ℝ) ∧ (∀ x ∈ U i, 1 < val p (X.atPt x)) ∧ X.inside p (V i)

variable {ι : Type*} [DecidableEq ι] {f : α → ℂ → ι}

theorem shell_split (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (s : Separate P I U' V') (hi : (I.card:ℝ) ≤ Y^8)
    (hb : ∀ i ∈ I, (((U' i).image (f i)).card : ℝ) ≤ Y^80)
    (hf : ∀ i ∈ I, ∃ (p : Place F.K) (b : Bool), M^50 ≤ (prime p:ℝ) ∧
      ∀ j ∈ (U' i).image (f i), ∃ X : Axis P F b,
      X.Normal p (V' i) ((U' i).filter (fun x => f i x = j)) ∧
      ∀ x ∈ V' i, ∀ y ∈ V' i, X.residue p x = X.residue p y) :
    R * ∑ i ∈ I, (((U' i).card:ℝ)*(V' i).card) < (P.card:ℝ)^2 := by
  let T := fun i => (U' i).image (f i)
  let L := I.sigma (α := fun _ => ι) T
  let W := fun j : (Σ _ : α, ι) => (U' j.1).filter (fun x => f j.1 x = j.2)
  let D := fun j : (Σ _ : α, ι) => V' j.1
  have hc : (L.card : ℝ) ≤ J := by
    rw [show L.card = ∑ i ∈ I, (T i).card from card_sigma _ _,Nat.cast_sum]
    apply le_trans (sum_le_card_nsmul _ _ _ hb)
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ Y^80)).trans
      (by rw [← pow_add]; exact a.toJ (by decide))
  have hw : ∀ j, W j ⊆ U' j.1 := fun _ => filter_subset _ _
  have ho : (L:Set (Σ _ : α, ι)).PairwiseDisjoint W := by
    rintro ⟨i,x⟩ hi ⟨j,y⟩ hj hne
    by_cases h : i = j
    · subst j
      apply disjoint_left.mpr
      intro u hx hy
      have hxy : x = y := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
      exact hne (by rw [hxy])
    · exact (s.disj (mem_sigma.mp hi).1 (mem_sigma.mp hj).1 h).mono (hw _) (hw _)
  have h₁ : ∀ j ∈ L, W j ⊆ P :=
    fun j hj => (hw j).trans (s.sub _ (mem_sigma.mp hj).1)
  have h₂ : ∀ j ∈ L, D j ⊆ P := fun j hj => s.sub' _ (mem_sigma.mp hj).1
  have he : (∑ j ∈ L, ((D j).card:ℝ)*(W j).card) =
      ∑ i ∈ I, ((U' i).card:ℝ)*(V' i).card := by
    rw [sum_sigma]
    apply sum_congr rfl
    intro i _
    dsimp only [D,W,T]
    rw [← mul_sum,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,
      filter_true_of_mem (fun _ hx => mem_image_of_mem _ hx),mul_comm]
  rw [← he]
  apply small_family (F := F) a r hc (fun _ hx _ hy he =>
    disjoint_product.mpr (Or.inr (ho hx hy he))) h₂ h₁
  intro i hi
  obtain ⟨p,b,hp,hh⟩ := hf _ (mem_sigma.mp hi).1
  obtain ⟨X,hx,hc⟩ := hh _ (mem_sigma.mp hi).2
  refine ⟨p,b,X,hp,hx,hc,?_⟩
  intro j hj
  by_cases he : i.1 = j.1
  · obtain ⟨A,ha,_⟩ := hh _ (he.symm ▸ (mem_sigma.mp hj).2 :
      j.2 ∈ (U' i.1).image (f i.1))
    refine ⟨A,fun _ _ _ ht => ha.cut _ ?_⟩
    change _ ∈ (V' j.1) ×ˢ (U' j.1).filter (fun x => f j.1 x = j.2) at ht
    rw [← he] at ht
    exact ht
  · refine ⟨X,fun z hz hu hv => (he ?_).elim⟩
    apply s.key _ (mem_sigma.mp hi).1 _ (mem_sigma.mp hj).1 _ (backwards_mem hz)
    · exact mem_product.mpr ⟨hw _ (mem_product.mp hu).2,(mem_product.mp hu).1⟩
    · exact mem_product.mpr ⟨hw _ (mem_product.mp hv).2,(mem_product.mp hv).1⟩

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

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

theorem Exterior.area (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (h : Exterior P F I U' V' M) (hi : (I.card:ℝ) ≤ N) :
    R * ∑ i ∈ I, (((U' i).card:ℝ)*(V' i).card) < 3 * (P.card:ℝ)^2 := by
  have hr : ∀ i ∈ I, ∃ f : ℂ → ℤ,
      (∃ m : Motion → ℤ, ∀ z ∈ all P, z.1 ∈ U' i ×ˢ V' i → z.2 ∈ U' i ×ˢ V' i →
        f z.2.1 - f z.1.1 = m (ofPair z)) ∧
      ∃ (p : Place F.K) (b : Bool), M^50 ≤ (prime p:ℝ) ∧
        ∀ W ⊆ U' i, W.Nonempty → (∀ x ∈ W, ∀ y ∈ W, f x = f y) →
        ∃ X : Axis P F b, X.Normal p (V' i) W ∧
          ∀ x ∈ V' i, ∀ y ∈ V' i, X.residue p x = X.residue p y := by
    intro i hi
    obtain ⟨p,b,X,hp,hu,hv⟩ := h.out i hi
    refine ⟨X.shell p,⟨fun g => (val p (X.coeff X g)).log,?_⟩,p,b,hp,?_⟩
    · intro z hz h₁ h₂
      exact X.outer_mark hz (hu _ (mem_product.mp h₁).1) (hv _ (mem_product.mp h₁).2)
        (hu _ (mem_product.mp h₂).1) (hv _ (mem_product.mp h₂).2)
    · intro W hw hn he
      obtain ⟨x,hx⟩ := hn
      exact X.constant_outer ⟨x,hx⟩ (fun _ hy => hu _ (hw hy)) hv (fun y hy => he y hy x hx)
  choose! f hf hs using hr
  obtain ⟨L,hl,hc,he⟩ := h.sep.reduce a hi f hf
  let D := fun i => (U' i).filter (weighty P (f i) (Y^80))
  have hd (i) : D i ⊆ U' i := filter_subset _ _
  have H₁ := h.sep.trim hl (fun i _ => hd i)
  have h₂ : ∀ i ∈ L, (((D i).image (f i)).card:ℝ) ≤ Y^80 := by
    intro i hx
    apply le_trans _ (occupied_card a.nonempty (f i) (pow_nonneg a.yp.le 80))
    apply Nat.cast_le.mpr
    refine card_le_card (image_subset_iff.mpr (fun x hx' => ?_))
    exact (mem_filter.mp hx').2.mem (h.sep.sub i (hl hx) (hd _ hx'))
  have hh : R * ∑ i ∈ L, ((D i).card:ℝ)*(V' i).card < (P.card:ℝ)^2 := by
    apply shell_split a r H₁ hc h₂
    intro i hi
    obtain ⟨p,b,hp,hx⟩ := hs _ (hl hi)
    refine ⟨p,b,hp,?_⟩
    intro j hj
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hj
    exact hx _ ((filter_subset _ _).trans (hd _)) ⟨x,mem_filter.mpr ⟨hx',rfl⟩⟩
      (fun _ hy _ hz => (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
  apply he.trans_lt
  change R * ∑ i ∈ L, ((D i).card:ℝ)*(V' i).card + 2*(P.card:ℝ)^2 < _
  linarith only [hh]

theorem isolated_area (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (X : Axis P F b) (hp : M^50 ≤ (prime p:ℝ)) (hu : U ⊆ P) (hv : V ⊆ P)
    (hu' : ∀ x ∈ U, 1 < val p (X.atPt x)) (hv' : X.inside p V) :
    R * (U.card:ℝ) * V.card < 3*(P.card:ℝ)^2 := by
  have h : Exterior P F {()} (fun _ => U) (fun _ => V) M :=
    ⟨⟨fun _ _ => hu,fun _ _ => hv,
      fun _ _ _ _ h => (h (Subsingleton.elim _ _)).elim,fun _ _ _ _ _ _ _ _ =>
        Subsingleton.elim _ _⟩,
      fun _ _ => ⟨p,b,X,hp,hu',hv'⟩⟩
  have hh := h.area a r (by simpa using a.large.trans (a.budget r.toRoom))
  simpa [mul_assoc] using hh

end Erdos89.FinitePlace

end
