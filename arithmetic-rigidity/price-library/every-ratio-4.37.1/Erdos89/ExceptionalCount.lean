module

public import Erdos89.RosterPayment

@[expose] public section

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

open Project Erdos89.FinitePlace PrimeCount
variable {p₀ : Place F.K}

/-- A size at which the single-rotation overlap lemma still applies. -/
def testLevel (u : ℂ) (b : ℝ) := max b ((bin u:ℝ)/2)

theorem test_upper (hu : Limited F u H) (hb : b ≤ H) : testLevel u b ≤ H :=
  max_le hb (by linarith [bin_le u, log_den_le hu, limited_lower hu])

theorem test_fail (hb : 10 ≤ b) (hs : ¬Limited F u b) :
    ¬Limited F u (testLevel u b) := by
  intro he
  by_cases h : (bin u:ℝ)/2 ≤ b
  · rw [testLevel,max_eq_left h] at he
    exact hs he
  rw [testLevel,max_eq_right (le_of_not_ge h)] at he
  linarith [bin_le u,log_den_le he]

theorem test_saving (u : ℂ) (b : ℝ) :
    b/8 + (bin u:ℝ)/16 ≤ testLevel u b/4 := by
  unfold testLevel
  linarith [le_max_left b ((bin u:ℝ)/2), le_max_right b ((bin u:ℝ)/2)]

theorem mix_fee (hz : 0 ≤ X) (hp : 0 ≤ N)
    (hx : X ≤ exp (d-b/8-(bin u:ℝ)/16)*N)
    (hc : X * (rest m u:ℝ)^2 ≤ exp d * N) :
    X ≤ exp (d-b/32) * N * fee m u := by
  have hn : (0:ℝ) < rest m u := by exact_mod_cast rest_pos .. 
  have he : weight (rest m u)^4 = (((rest m u:ℝ)^2)^3)⁻¹ := by
    rw [weight,← Real.rpow_mul_natCast hn.le,← pow_mul]
    norm_num
  apply le_of_pow_le_pow_left₀ (show (4:ℕ) ≠ 0 by decide)
    (mul_nonneg (mul_nonneg (exp_pos _).le hp) (fee_nonneg ..))
  rw [fee,mul_pow,mul_pow,mul_pow,he,← mul_assoc]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ = X * (X * (rest m u:ℝ)^2)^3 := by ring
    _ ≤ (exp (d-b/8-(bin u:ℝ)/16)*N) * (exp d*N)^3 := by gcongr
    _ = _ := by
      rw [mul_pow,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul]
      rw [mul_mul_mul_comm, mul_right_comm (exp _) (N^4), ← exp_add, ← exp_add]
      congr 1 <;> ring_nf
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

/-- Parameters for the exceptional-displacement estimate. The small-prime
orders are measured in the ambient field G. -/
structure Setup (P U : Finset ℂ) (F : StableField) (ι : Type) [Fintype ι] [DecidableEq ι]
    (H K a Z b : ℝ) where
  chart : Chart P ι
  pivot : Project.Model F chart.β chart.M a Z
  o : ι
  long : o ∉ short chart.M Z
  k : ℕ
  small : Additive.Small P k
  doubling : (k:ℝ) ≤ K
  rank : (Fintype.card ι:ℝ) ≤ K
  offsets : (chart.A.card:ℝ) ≤ exp K
  size : (chart.U.card:ℝ) ≤ exp K * P.card
  G : StableField
  J : ℝ
  Y : ℝ
  roster : Roster G U H J K Y
  height : ∀ u ∈ U, Limited F u H
  level : 10 ≤ b
  cut : b ≤ H
  wide : H ≤ Z
  enough : 21 ≤ a
  enough' : H+9 ≤ a
  solving : H + (shiftCost F H+(shiftCost F H+5))+1 ≤ a
  factor : F.degree*pivotPrice (Fintype.card ι) a Z ≤ Y
  price : projPrice F (Fintype.card ι) a Z ≤ Y

namespace Setup
variable (q : Setup P U F ι H K a Z b)

def line := Ray F q.chart.β q.chart.M a Z q.o

def label (x : ℂ) := (q.chart.label x,q.pivot.tag (q.chart.coeff x))

def accepts (d : ℂ × (ι → F.K)) :=
  q.line ∧ ∃ h : Express F q.chart.β q.chart.M (shiftCost F H) d.1,
    h.shift.center q.pivot + d.2 = 0

def paired (x y : ℂ) := q.accepts (q.label x - q.label y)

def fails (z v : ℂ) :=
  ∃ x ∈ rect q.chart.M 4, v = z + form q.chart.β x ∧ ¬q.accepts (z,q.pivot.tag x)

structure Exceptional (z t u v : ℂ) : Prop where
  rot : u ∈ U
  high : ¬Limited F u b
  source : v ∈ P-P
  target : u*v ∈ P-P
  excluded : q.fails z v
  partner : Rep q.chart.β q.chart.M t (u*v)

theorem Exceptional.rep {q : Setup P U F ι H K a Z b} (h : q.Exceptional z t u v) :
    Rep q.chart.β q.chart.M z v := by
  obtain ⟨x,hx,he,_⟩ := h.excluded
  exact ⟨x,rect_four.mp hx,he⟩

include q

theorem K_one : 1 ≤ K := by
  exact le_trans (by exact_mod_cast q.small.pos : (1:ℝ) ≤ q.k) q.doubling

theorem H_nonneg : 0 ≤ H := q.roster.Hpos
theorem Z_nonneg : 0 ≤ Z := q.H_nonneg.trans q.wide
theorem a_nonneg : 0 ≤ a := (by norm_num : (0:ℝ) ≤ 21).trans q.enough
theorem b_nonneg : 0 ≤ b := (by norm_num : (0:ℝ) ≤ 10).trans q.level

theorem shift_bound : shiftCost F H+5 ≤ a := by
  have := q.H_nonneg
  have hs : 0 ≤ shiftCost F H := by unfold shiftCost initialCost; positivity
  linarith [q.solving]

theorem wide_all {i : ι} (hi : i ∉ short q.chart.M Z) : exp H ≤ q.chart.M i :=
  (exp_le_exp.mpr q.wide).trans (le_of_not_gt (mt mem_short.mpr hi))

theorem test_width (h : u ∈ U) : exp (testLevel u b/4) ≤ q.chart.M q.o := by
  refine (exp_le_exp.mpr ?_).trans (q.wide_all q.long)
  linarith [test_upper (q.height _ h) q.cut,q.H_nonneg]

end Setup


end Project
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Setup
variable (q : Setup P U F ι H K a Z b) {A₀ : Finset (ℂ × ℂ)} {v₀ : ι → F.K}

theorem fixed (hu : u ∈ U) (hh : ¬Limited F u b)
    (hv : ∀ v ∈ V, q.Exceptional z t u v) :
    (V.card:ℝ) ≤ exp (53*K-b/8-(bin u:ℝ)/16)*P.card := by
  have he := diff_overlap q.small (chart_run q.chart q.o)
    (V := V) (v := 0) (fun v h => (hv v h).source)
    (fun v h => by rw [add_zero]; exact (hv v h).target)
    (q.height _ hu).mem (nz_of_unit (q.roster.unit _ hu))
    (q.level.trans (le_max_left ..)) (q.test_width hu) (test_fail q.level hh)
  refine he.trans ?_
  gcongr exp ?_ * _
  have hs := test_saving u b
  unfold testLevel at hs
  linarith [q.doubling]

theorem off_line (hr : ¬q.line) (hu : u ∈ U) (hv : ∀ v ∈ V, q.Exceptional z t u v) :
    (V.card:ℝ) * (rest q.pivot.badInteger u:ℝ)^2 ≤ exp (53*K)*P.card := by
  have hh := q.height u hu
  have hw : ∀ i ∉ short q.chart.M Z, den u ≤ q.chart.M i := by
    intro i hi
    exact_mod_cast (den_spec hh).2.trans (q.wide_all hi)
  have he := q.pivot.packing q.long (q.chart.proper.nonzero q.o) hr hh q.enough'
    (den_pos u) (den_clear hh) hw (fun n => q.pivot.den_le hh)
    (fun v h => ⟨(hv v h).rep,(hv v h).partner⟩ : ∀ v ∈ V,
      Rep q.chart.β q.chart.M z v ∧ Rep q.chart.β q.chart.M t (u*v))
  have hs := rect_bound q.chart.proper (by decide : 0 < 5)
  have he' : (V.card:ℝ) * (rest q.pivot.badInteger u:ℝ)^2 ≤ (rect q.chart.M 5).card :=
    by exact_mod_cast he
  refine he'.trans (hs.trans ((mul_le_mul_of_nonneg_left q.size (exp_pos _).le).trans ?_))
  rw [← mul_assoc,← exp_add]
  gcongr
  norm_num; linarith [q.rank,q.K_one]

theorem many_directions (hr : ¬q.line)
    (ha : ∀ x ∈ A₀, q.Exceptional z t x.1 x.2) :
    (A₀.card:ℝ) ≤ exp (200*K-b/32)*P.card := by
  have hm := q.pivot.bad_pos
  have hy := (log_le_iff_le_exp (by exact_mod_cast hm)).mpr
    ((q.pivot.bad_bound q.a_nonneg q.Z_nonneg).trans (exp_le_exp.mpr q.factor))
  refine (q.roster.pay hm hy (by positivity : 0 ≤ exp (53*K-b/32)*P.card)
    (fun x h => (ha x h).rot) ?_).trans ?_
  · intro u hu V hn hv
    obtain ⟨v,hv'⟩ := hn
    exact mix_fee (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (q.fixed hu (ha _ (hv _ hv')).high (fun v h => ha _ (hv _ h)))
      (q.off_line hr hu (fun v h => ha _ (hv _ h)))
  rw [mul_right_comm,← exp_add]
  gcongr
  linarith [q.K_one]


end Setup

end Project
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Setup
variable (q : Setup P U F ι H K a Z b) {A₀ : Finset (ℂ × ℂ)} {v₀ : ι → F.K}

theorem rejected_class
    (s₀ : Shift F q.chart.β q.chart.M (shiftCost F H) z)
    (t₀ : Shift F q.chart.β q.chart.M (shiftCost F H) t)
    (hn : v₀ ≠ 0)
    (ha : ∀ x ∈ A₀, q.Exceptional z t x.1 x.2 ∧ s₀.Has q.pivot v₀ x.2) :
    (A₀.card:ℝ) ≤ exp (160*K-b/32)*q.pivot.pieces.card := by
  rcases A₀.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp; positivity
  obtain ⟨m,hm,hM,hc⟩ := s₀.common_integer t₀ q.pivot q.a_nonneg q.Z_nonneg
    (by linarith [q.solving,q.H_nonneg]) hn (ha x hx).2
  have hy := (log_le_iff_le_exp (by exact_mod_cast hm)).mpr
    (hM.trans (exp_le_exp.mpr q.price))
  refine (q.roster.pay hm hy (by positivity : 0 ≤ exp (150*K-b/32)*q.pivot.pieces.card)
    (fun x h => (ha x h).1.rot) ?_).trans ?_
  · intro u hu V hv hg
    obtain ⟨v,hv⟩ := hv
    obtain ⟨he,hf⟩ := ha (u,v) (hg v hv)
    have hl := q.height u hu
    have h₁ := hc u _ (s₀.partners t₀ q.pivot hl q.solving hf he.partner)
    have h₂ := rest_one (den_dvd_clear hl h₁)
    rw [fee,h₂, weight,Nat.cast_one,Real.one_rpow,mul_one,mul_right_comm,← exp_add]
    have hh := s₀.overlap q.pivot q.long q.chart.proper q.enough
      (by linarith [q.solving]) hl (nz_of_unit (q.roster.unit _ hu))
      (q.level.trans (le_max_left ..)) (q.test_width hu) (test_fail q.level he.high)
      (fun v h => ⟨(ha (u,v) (hg v h)).2,(ha (u,v) (hg v h)).1.partner⟩) t₀
    refine hh.trans ?_
    gcongr exp ?_ * _
    have hs := test_saving u b
    unfold testLevel at hs
    linarith [q.rank,q.K_one,q.level,Nat.cast_nonneg (α := ℝ) (bin u)]
  rw [mul_right_comm,← exp_add]
  gcongr
  linarith [q.K_one]


end Setup

end Project
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Setup
variable (q : Setup P U F ι H K a Z b) {A₀ : Finset (ℂ × ℂ)} {v₀ : ι → F.K}

theorem rejected_twin (hl : q.line)
    (ht : Twin F q.chart.β q.chart.M H z t)
    (ha : ∀ x ∈ A₀, q.Exceptional z t x.1 x.2) :
    (A₀.card:ℝ) ≤ exp (200*K-b/32)*P.card := by
  obtain ⟨hz,ht⟩ := ht.solve
  let s₀ := hz.shift
  let t₀ := ht.shift
  choose! f hf hv he using fun x h => (ha x h).excluded
  have h1 : ∀ x ∈ A₀, q.pivot.tag (f x) ∈ q.pivot.tags :=
    fun x h => q.pivot.tags_mem (hf x h)
  refine (Spatial.count_by (f := fun x => q.pivot.tag (f x)) h1 le_rfl
    (by positivity : 0 ≤ exp (160*K-b/32)*q.pivot.pieces.card) ?_).trans ?_
  · intro A hA hh
    rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp; positivity
    have hn : s₀.point q.pivot (f x) ≠ 0 :=
      fun e => he x (hA hx) ⟨hl,hz,e⟩
    apply q.rejected_class s₀ t₀ hn
    intro y hy
    exact ⟨ha y (hA hy), f y, rect_four.mp (hf y (hA hy)),hv y (hA hy),
      congrArg (s₀.center q.pivot + ·) (hh y hy x hx)⟩
  rw [mul_left_comm]
  have h2 := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card q.pivot.pieces_sub))
    (Nat.cast_nonneg (α := ℝ) q.pivot.tags.card)).trans (q.pivot.piece_bound q.enough q.chart.proper)
  refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left q.size
    (exp_pos _).le)) (exp_pos _).le).trans ?_
  rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add]
  gcongr
  linarith [q.rank,q.K_one]

theorem single_rotation (ht : ¬Twin F q.chart.β q.chart.M H z t)
    (ha : ∀ x ∈ A₀, q.Exceptional z t x.1 x.2) :
    (A₀.card:ℝ) ≤ exp (200*K-b/32)*P.card := by
  rcases A₀.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp; positivity
  have hw : ∀ y ∈ A₀, Witness F q.chart.β q.chart.M H z t y.1 :=
    fun y hy => ⟨q.height _ (ha y hy).rot,y.2,(ha y hy).rep,(ha y hy).partner⟩
  have he : ∀ y ∈ A₀, y.1 = x.1 :=
    fun y hy => Classical.byContradiction fun h => ht ⟨y.1,x.1,h,hw y hy,hw x hx⟩
  have hi : Set.InjOn Prod.snd (A₀ : Set (ℂ × ℂ)) :=
    fun y hy v hv h => Prod.ext ((he y hy).trans (he v hv).symm) h
  rw [← card_image_of_injOn hi]
  refine (q.fixed (ha _ hx).rot (ha _ hx).high (z := z) (t := t) ?_).trans ?_
  · intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    rw [← he y hy]
    exact ha y hy
  gcongr exp ?_ * _
  linarith [q.K_one,q.level,Nat.cast_nonneg (α := ℝ) (bin x.1)]

theorem rejected (ha : ∀ x ∈ A₀, q.Exceptional z t x.1 x.2) :
    (A₀.card:ℝ) ≤ exp (200*K-b/32)*P.card := by
  by_cases hl : q.line
  · by_cases ht : Twin F q.chart.β q.chart.M H z t
    · exact q.rejected_twin hl ht ha
    exact q.single_rotation ht ha
  exact q.many_directions hl ha


end Setup

end Project
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Setup
variable (q : Setup P U F ι H K a Z b) {A₀ : Finset (ℂ × ℂ)} {v₀ : ι → F.K}

def change (s : Segment) := q.chart.label s.2-q.chart.label s.1
def diff (s : Segment) := q.chart.coeff s.2-q.chart.coeff s.1

theorem offset_mem (h : s ∈ P ×ˢ P) : q.change s ∈ q.chart.A-q.chart.A :=
  mem_sub.mpr ⟨_,q.chart.mem _ (mem_product.mp h).2,_,q.chart.mem _ (mem_product.mp h).1,rfl⟩

theorem offset_bound : ((q.chart.A-q.chart.A).card:ℝ) ≤ exp (2*K) := by
  rw [two_mul, exp_add]
  have hh : ((q.chart.A-q.chart.A).card:ℝ) ≤ (q.chart.A.card:ℝ)*q.chart.A.card :=
    by exact_mod_cast card_sub_le
  exact hh.trans (mul_self_le_mul_self (Nat.cast_nonneg _) q.offsets)

theorem diff_mem (h : s ∈ P ×ˢ P) : q.diff s ∈ rect q.chart.M 4 := by
  apply rect_four.mpr
  intro i
  rw [diff, Pi.sub_apply, Int.cast_sub]
  refine (abs_sub _ _).trans ?_
  linarith [q.chart.bound _ (mem_product.mp h).1 i, q.chart.bound _ (mem_product.mp h).2 i]

theorem change_eq (h : s ∈ P ×ˢ P) :
    vec s = q.change s + form q.chart.β (q.diff s) := by
  rw [change,diff,form_sub,vec]
  linear_combination q.chart.value _ (mem_product.mp h).2 - q.chart.value _ (mem_product.mp h).1

theorem labels (s : Segment) :
    q.label s.2 - q.label s.1 = (q.change s, q.pivot.tag (q.diff s)) := by
  rw [diff, Pivot.tag_sub]
  rfl

theorem paired_good (h : s ∈ P ×ˢ P) (hp : q.paired s.2 s.1) : q.pivot.Good (vec s) := by
  rw [paired,q.labels] at hp
  obtain ⟨hl,he,he'⟩ := hp
  rw [q.change_eq h]
  exact he.shift.good q.pivot q.shift_bound (rect_four.mp (q.diff_mem h)) he'

theorem not_paired (h : s ∈ P ×ˢ P) (hp : ¬q.paired s.2 s.1) :
    q.fails (q.change s) (vec s) := by
  rw [paired, q.labels] at hp
  exact ⟨_,q.diff_mem h,q.change_eq h,hp⟩


end Setup

end Project
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Setup
variable (q : Setup P U F ι H K a Z b) {A₀ : Finset (ℂ × ℂ)} {v₀ : ι → F.K}

def counted (u v : ℂ) := ∃ z ∈ q.chart.A-q.chart.A, ∃ t ∈ q.chart.A-q.chart.A, q.Exceptional z t u v

theorem exceptional_count (h : ∀ x ∈ A₀, q.counted x.1 x.2) :
    (A₀.card:ℝ) ≤ exp (204*K-b/32)*P.card := by
  choose! f hf g hg he using show ∀ x ∈ A₀,
    ∃ z ∈ q.chart.A-q.chart.A, ∃ t ∈ q.chart.A-q.chart.A, q.Exceptional z t x.1 x.2 from h
  refine (Spatial.count_by hf q.offset_bound
    (by positivity : 0 ≤ exp (2*K)*(exp (200*K-b/32)*P.card)) ?_).trans ?_
  · intro B hB hh
    refine Spatial.count_by (f := g) (fun x hx => hg x (hB hx)) q.offset_bound (by positivity) ?_
    intro A hA hi
    rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp; positivity
    apply q.rejected (z := f x) (t := g x)
    intro y hy
    rw [hh _ (hA hx) _ (hA hy),hi _ hx _ hy]
    exact he y (hB (hA hy))
  rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add]
  exact le_of_eq (by ring_nf)

theorem register {s' : Segment} (hs : s ∈ P ×ˢ P) (ht : s' ∈ P ×ˢ P)
    (hu : u ∈ U) (hh : ¬Limited F u b) (he : u*vec s = vec s')
    (hp : ¬q.paired s.2 s.1) : q.counted u (vec s) := by
  refine ⟨_,q.offset_mem hs,_,q.offset_mem ht,hu,hh,?_,?_,q.not_paired hs hp,?_⟩
  · exact mem_sub.mpr ⟨_,(mem_product.mp hs).2,_,(mem_product.mp hs).1,rfl⟩
  · rw [he]
    exact mem_sub.mpr ⟨_,(mem_product.mp ht).2,_,(mem_product.mp ht).1,rfl⟩
  rw [he]
  exact ⟨_,rect_four.mp (q.diff_mem ht),q.change_eq ht⟩

#print axioms exceptional_count


end Setup

end Project
end Erdos89.Rotation

end
