module

public import Application.OrbitFlagAction
public import Application.CompactQuotient
public import Application.NearRealQuotient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Common quotient coordinates for the four orbit classes

Witness motions may act on different orbits at different indices. Choose
one change per quotient using the witnesses on the large family, and
prove simultaneous estimates for all motions on the retained family.
-/

public section
open Real PiLp
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2400000

variable {E F κ J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Field F] {m : ℕ}

/-- Triangular coordinates, together with one common expanding change
on each quotient. The last argument tests the transported action on
that quotient. -/
@[expose] def ConditionedFlag (t : E →ₗ[ℝ] (κ → ℂ)) (σ : κ ↪ (F →+* ℂ))
    (a : J → F) (G' : Finset J) (C : ℝ) {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (test : Fin m → J → (X → X) → Prop) : Prop :=
  ∃ (A : Fin m → Submodule ℝ E) (U : E ≃ₗᵢ[ℝ] PiLp 2 fun i => A i)
      (S : ∀ i, A i ≃ₗ[ℝ] X),
    (∀ i x, ‖x‖ ≤ ‖S i x‖ ∧ ‖S i x‖ ≤ C * ‖x‖) ∧
    ∀ j ∈ G', ∀ N : E →L[ℝ] E, (∀ x l, t (N x) l = σ l (a j) * t x l) →
      ∃ B : ∀ i j, A j →L[ℝ] A i,
        (∀ i j, i < j → B i j = 0) ∧
        (∀ x i, U (N x) i = ∑ j, B i j (U x j)) ∧
        ∀ i, test i j (fun x => S i (B i i ((S i).symm x)))

variable [FiniteDimensional ℝ E]
  {t : E →ₗ[ℝ] (κ → ℂ)} {τ : F ≃+* F} {f : Fin m → F →+* ℂ}
  {σ : κ ↪ (F →+* ℂ)} {a : J → F} {G G' : Finset J} {W Q : ℝ}

/-- Select similarities locally. Only the witness operators use the
early norm bound. The resulting identities hold for every realization
of every retained multiplier. -/
private theorem condition_flag {P : Type} [Ring P] [Algebra ℝ P] {d : ℂ → P}
    (hb : OrthogonalBlocks t τ f σ d)
    (ht : ∀ j, τ (a j) = (a j)⁻¹)
    (hm : ∀ j ∈ G, ∃ N : E →L[ℝ] E,
      ‖N‖ ≤ exp (2*W^400) ∧ ∀ x l, t (N x) l = σ l (a j) * t x l)
    {C : ℝ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {test : Fin m → J → (X → X) → Prop}
    (h : ∀ (i : Fin m) (V : Submodule ℝ E) (g : V ≃ₗ[ℝ] P),
      (∀ j ∈ G, ∃ M : V →L[ℝ] V, ‖M‖ ≤ exp (2*W^400) ∧
        ∀ x, g (M x) = d (f i (a j)) * g x) →
      ∃ S : V ≃ₗ[ℝ] X, (∀ x, ‖x‖ ≤ ‖S x‖ ∧ ‖S x‖ ≤ C * ‖x‖) ∧
        ∀ j ∈ G', ∀ M : V →L[ℝ] V, (∀ x, g (M x) = d (f i (a j)) * g x) →
        test i j (fun x => S (M (S.symm x)))) :
    ConditionedFlag t σ a G' C test := by
  obtain ⟨A,U,g,_,_,hblock⟩ := hb
  have ha (i : Fin m) (j) (hj : j ∈ G) :
      ∃ M : A i →L[ℝ] A i, ‖M‖ ≤ exp (2*W^400) ∧
        ∀ x, g i (M x) = d (f i (a j)) * g i x := by
    obtain ⟨N,hN,hn⟩ := hm j hj
    obtain ⟨B,hB,_,hd,_⟩ := hblock _ (ht j) N hn
    exact ⟨B i i,(hB i i).trans hN,hd i⟩
  choose S hS hact using fun i => h i (A i) (g i) (ha i)
  refine ⟨A,U,S,hS,?_⟩
  intro j hj N hn
  obtain ⟨B,_,hB,hd,hU⟩ := hblock _ (ht j) N hn
  exact ⟨B,hB,hU,fun i => hact i j hj (B i i) (hd i)⟩

/-- Real orbits use the square gap on the retained comparisons. -/
theorem OrthogonalBlocks.condition_real
    (hb : OrthogonalBlocks t τ f σ (fun z => (z.re,(z⁻¹).re)))
    (ht : ∀ j, τ (a j) = (a j)⁻¹)
    (hm : ∀ j ∈ G, ∃ N : E →L[ℝ] E,
      ‖N‖ ≤ exp (2*W^400) ∧ ∀ x l, t (N x) l = σ l (a j) * t x l)
    (hw : 10000 ≤ W) (hr : ∀ j i, (f i (a j)).im = 0)
    (hl : ∀ j ∈ G, ∀ i, f i (a j) ≠ 0 ∧ |log ‖f i (a j)‖| ≤ 2071*W^3)
    (hwit : ∃ j ∈ G, ∀ i, exp (-W^500) ≤ ‖f i (a j)^2 - 1‖) (G' : Finset J) :
    ConditionedFlag t σ a G' (exp (21*W^500)) (m := m)
      (fun i j (B : BlockCol ℝ → BlockCol ℝ) => ∀ x, B x = Reciprocal.action (f i (a j)).re x) := by
  refine condition_flag hb ht hm ?_
  intro i V g act
  obtain ⟨k,hk,hgap⟩ := hwit
  obtain ⟨M,hM,h⟩ := act k hk
  have he (j) : ((f i (a j)).re : ℂ) = f i (a j) :=
    Complex.ext rfl ((Complex.ofReal_im _).trans (hr j i).symm)
  have hv (j) : ((f i (a j))⁻¹).re = (f i (a j)).re⁻¹ := by
    rw [← Complex.ofReal_re ((f i (a j)).re⁻¹),Complex.ofReal_inv,he]
  obtain ⟨hz,hu⟩ := hl k hk i
  have hn : (f i (a k)).re ≠ 0 := by
    intro hc
    exact hz ((he k).symm.trans (by rw [hc,Complex.ofReal_zero]))
  have hp := hgap i
  rw [← he k,← Complex.ofReal_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real] at hp
  rw [← he k,Complex.norm_real] at hu
  obtain ⟨S,hS,hact⟩ := exists_real_quotient hw g M (z := (f i (a k)).re) hM
    (fun x => by rw [h,hv]; rfl) hn hu hp
  refine ⟨S,hS,?_⟩
  intro j _ N hN x
  change S (N (S.symm x)) = _
  rw [hact N (f i (a j)).re (fun y => by rw [hN,hv]; rfl), S.apply_symm_apply]

/-- The two separated-orbit witnesses need only be in the larger
family. Neither needs to survive the final pruning. -/
theorem OrthogonalBlocks.condition_separated
    (hb : OrthogonalBlocks t τ f σ (fun z => (z,z⁻¹)))
    (ht : ∀ j, τ (a j) = (a j)⁻¹)
    (hm : ∀ j ∈ G, ∃ N : E →L[ℝ] E,
      ‖N‖ ≤ exp (2*W^400) ∧ ∀ x l, t (N x) l = σ l (a j) * t x l)
    (hw : 10000 ≤ W) (hq : W^500 ≤ Q)
    (hl : ∀ j ∈ G, ∀ i, f i (a j) ≠ 0 ∧ |log ‖f i (a j)‖| ≤ 2071*W^3)
    (hwit : ∀ i, (∃ j ∈ G, exp (-Q) < |‖f i (a j)‖ - 1|) ∧
      (∃ j ∈ G, exp (-Q) < |(f i (a j)).im| ∧ exp (-(2*Q)) ≤ |((f i (a j))⁻¹).im|))
    (G' : Finset J) :
    ConditionedFlag t σ a G' (exp (21*Q)) (m := m)
      (fun i j (B : BlockCol ℂ → BlockCol ℂ) => ∀ x, B x = Reciprocal.action (f i (a j)) x) := by
  refine condition_flag hb ht hm ?_
  intro i V g act
  obtain ⟨⟨k,hk,hgap⟩,⟨l,hl',hi,hi'⟩⟩ := hwit i
  obtain ⟨M,hM,h⟩ := act k hk
  obtain ⟨N,hN,h'⟩ := act l hl'
  obtain ⟨hz,hu⟩ := hl k hk i
  obtain ⟨S,hS,hact⟩ := exists_separated_quotient hw hq g M N hM hN h h'
    hz hu hgap.le hi.le hi'
  refine ⟨S,hS,?_⟩
  intro j _ B hB x
  change S (B (S.symm x)) = _
  rw [hact B (f i (a j)) hB,S.apply_symm_apply]

/-- The compact reference action in the real reciprocal column space.
The basis and operation are those of the existing endpoint chart. -/
noncomputable def compactOperator (z : ℂ) : BlockCol ℝ →L[ℝ] BlockCol ℝ :=
  ((PointBlock.compact (fun _ : Unit => 0) (fun _ : Unit => z)
    (le_refl 1)).comparisonMap ()).toContinuousLinearMap

/-- The radial approximation acts isometrically. -/
theorem norm_compactOperator (z : ℂ) (x : BlockCol ℝ) : ‖compactOperator z x‖ = ‖x‖ :=
  PointBlock.norm_comparisonMap_compact (fun _ : Unit => 0) (fun _ : Unit => z)
    (le_refl 1) () x

/-- The compact chart is controlled by a witness on the larger set.
Only the retained motions have to be close to rotations. -/
theorem OrthogonalBlocks.condition_compact
    (hb : OrthogonalBlocks t τ f σ id)
    (ht : ∀ j, τ (a j) = (a j)⁻¹)
    (hm : ∀ j ∈ G, ∃ N : E →L[ℝ] E,
      ‖N‖ ≤ exp (2*W^400) ∧ ∀ x l, t (N x) l = σ l (a j) * t x l)
    (hw : 10000 ≤ W)
    (hwit : ∃ j ∈ G, ∀ i, exp (-(2*W^500)) < |(f i (a j)).im|)
    (hg : ∀ j ∈ G', ∀ i, f i (a j) ≠ 0 ∧ |‖f i (a j)‖-1| ≤ exp (-Q)) :
    ConditionedFlag t σ a G' (exp (W^510)) (m := m)
      (fun i j (B : BlockCol ℝ → BlockCol ℝ) => ∀ x,
        ‖B x - compactOperator (f i (a j)) x‖ ≤ exp (-Q)*‖x‖) := by
  refine condition_flag hb ht hm ?_
  intro i V g act
  obtain ⟨k,hk,hi⟩ := hwit
  obtain ⟨M,hM,h⟩ := act k hk
  obtain ⟨S,hS,hact⟩ := exists_compact_quotient hw g M (f i (a k)) hM h (hi i).le
  refine ⟨S,hS,?_⟩
  intro j hj B hB x
  obtain ⟨hz,hu⟩ := hg j hj i
  have ha := hact (fun _ : Unit => 0) (fun _ : Unit => f i (a j)) (le_refl 1)
    () B hB hz hu (S.symm x)
  rw [S.apply_symm_apply] at ha
  exact ha

/-- Nearly real orbits give two successive real blocks. Only the
one diagonal or upper entry tested by a single input block is charged. -/
theorem OrthogonalBlocks.condition_near_real
    (hb : OrthogonalBlocks t τ f σ (fun z => (z,z⁻¹)))
    (ht : ∀ j, τ (a j) = (a j)⁻¹)
    (hm : ∀ j ∈ G, ∃ N : E →L[ℝ] E,
      ‖N‖ ≤ exp (2*W^400) ∧ ∀ x l, t (N x) l = σ l (a j) * t x l)
    (hw : 10000 ≤ W) (hq : 0 ≤ Q)
    (hl : ∀ j ∈ G, ∀ i, f i (a j) ≠ 0 ∧ |log ‖f i (a j)‖| ≤ 2071*W^3)
    (hwit : ∃ j ∈ G, ∀ i, exp (-(2*W^500)) < |‖f i (a j)‖-1|)
    (hg : ∀ j ∈ G', ∀ i, |(f i (a j)).im| ≤ exp (-Q) ∧
      ‖(f i (a j))⁻¹ - (((f i (a j)).re⁻¹:ℝ):ℂ)‖ ≤ exp (-Q/2)) :
    let V := PiLp 2 (fun _ : Fin 2 => BlockCol ℝ)
    ConditionedFlag t σ a G' (exp (21*W^500)) (m := m)
      (fun i j (B : V → V) => ∀ p q : Fin 2, p ≤ q → ∀ v : BlockCol ℝ,
        let x : V := single 2 q v
        ‖B x p - Reciprocal.action (f i (a j)).re (x p)‖ ≤ exp (-Q/2)*‖v‖) := by
  intro V
  refine condition_flag hb ht hm ?_
  intro i P g act
  obtain ⟨k,hk,hi⟩ := hwit
  obtain ⟨M,hM,h⟩ := act k hk
  obtain ⟨hz,hu⟩ := hl k hk i
  obtain ⟨S,hS,hact⟩ := exists_near_real_quotient hw g M hM h hz hu (hi i).le
  refine ⟨S,hS,?_⟩
  intro j hj B hB p q hpq v
  exact (hact B (f i (a j)) Q hB hq (hg j hj i).1 (hg j hj i).2 p q v).2 hpq

end PriceEntropy
