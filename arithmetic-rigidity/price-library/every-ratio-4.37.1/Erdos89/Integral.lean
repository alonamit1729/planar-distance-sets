module

public import Erdos89.Hermite
public import Erdos89.Balancing

@[expose] public section

/-!
# Reduction to dense subsets of one fixed integral lattice

The definition of a box allows a different denominator for each point.
At the last step all denominators are bounded, and we can use the same
multiple on every point. This preserves the cardinality and every
equality and inequality between distances.
-/

noncomputable section
open Finset Filter NumberField
open scoped Classical nonZeroDivisors

namespace Erdos89

def StableField.evalC (F : StableField) : 𝓞 F.K →+* ℂ :=
  F.K.subtype.comp (algebraMap (𝓞 F.K) F.K)

theorem StableField.evalC_injective (F : StableField) : Function.Injective F.evalC :=
  F.K.subtype.injective.comp NumberField.RingOfIntegers.coe_injective

/-- Multiplication by a nonzero complex number followed by translation. -/
def direct (u v : ℂ) (x : ℂ) := u*x + v

theorem direct_injective {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    Function.Injective (direct u v) :=
  fun _ _ e => mul_left_cancel₀ hu (add_right_cancel e)

theorem dist_direct (u v x y : ℂ) :
    dist (direct u v x) (direct u v y) = ‖u‖ * dist x y := by
  rw [dist_eq_norm,dist_eq_norm,direct,direct,add_sub_add_right_eq_sub,← mul_sub,norm_mul]

theorem distanceSet_direct {u : ℂ} (hu : u ≠ 0) (v : ℂ) (P : Finset ℂ) :
    distanceSet (P.image (direct u v)) = (distanceSet P).image (‖u‖ * ·) := by
  ext d
  constructor
  · intro h
    obtain ⟨z,hz,w,hw,hne,rfl⟩ := mem_distanceSet.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨dist x y,
      mem_distanceSet.mpr ⟨x,hx,y,hy,fun e => hne (congrArg _ e),rfl⟩,
      (dist_direct u v x y).symm⟩
  · intro h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_distanceSet.mp hr
    exact mem_distanceSet.mpr ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,
      (direct_injective hu v).ne hne,dist_direct u v x y⟩

theorem distinctDistances_direct {u : ℂ} (hu : u ≠ 0) (v : ℂ) (P : Finset ℂ) :
    distinctDistances (P.image (direct u v)) = distinctDistances P := by
  unfold distinctDistances
  rw [distanceSet_direct hu]
  exact card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ (norm_ne_zero_iff.mpr hu) h)

theorem ratio_direct {u : ℂ} (hu : u ≠ 0) (v : ℂ) (P : Finset ℂ) :
    ratio (P.image (direct u v)) = ratio P := by
  unfold ratio
  rw [distinctDistances_direct hu,card_image_of_injective _ (direct_injective hu v)]

/-- All the conjugates lie in a common disk, with size measured by |A|^(1/d). -/
def Balanced {K : Type} [Field K] [NumberField K] (A : Finset (𝓞 K)) (C : ℝ) : Prop :=
  ∀ x ∈ A, ∀ σ : K →+* ℂ, ‖σ x‖ ≤ C * scale (Module.finrank ℚ K) A.card

def IntegralBound (F : StableField) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ A : Finset (𝓞 F.K), A.card = n → Balanced A C → c ≤ ratio (A.image F.evalC)

section
variable {F : StableField} {P : Finset ℂ} {T : ℝ}

/-- Size of the initial multiplier allowed by the box volume. -/
def balancingCost (F : StableField) (T : ℝ) := geomFactor F.K * Real.exp T + 1

theorem balancingCost_one_le (F : StableField) (T : ℝ) : 1 ≤ balancingCost F T :=
  le_add_of_nonneg_left (mul_nonneg (geomFactor_nonneg _) (Real.exp_pos _).le)

theorem BoxData.multiplier (b : BoxData P F T) (hp : 0 < P.card) :
    ∃ a ∈ b.lattice⁻¹, a ≠ 0 ∧ ∀ σ : F.K →+* ℂ,
      ‖σ a‖ * b.R σ < balancingCost F T * scale F.degree P.card := by
  have hC := balancingCost_one_le F T
  have hn : 0 < (FractionalIdeal.absNorm b.lattice : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg b.lattice)
      (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp b.nonzero))
  have hscale := scale_pos F.degree hp
  have hC' : 0 < balancingCost F T := zero_lt_one.trans_le hC
  refine exists_small_multiplier b.lattice b.nonzero b.R b.pos b.paired
    (mul_pos hC' hscale) ?_
  change _ < _ ^ F.degree * _
  rw [mul_pow,scale_pow F.degree_pos]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left b.volume (geomFactor_nonneg F.K))
  calc
    _ = geomFactor F.K * Real.exp T * P.card * (FractionalIdeal.absNorm b.lattice : ℝ) := by ring
    _ < _ := by
      apply mul_lt_mul_of_pos_right _ hn
      apply mul_lt_mul_of_pos_right _ (Nat.cast_pos.mpr hp)
      exact lt_of_lt_of_le (lt_add_one _) (le_self_pow₀ hC F.degree_pos.ne')

def commonDenom (T : ℝ) : ℕ := (⌈Real.exp T⌉₊).factorial

theorem commonDenom_pos (T : ℝ) : 0 < commonDenom T := Nat.factorial_pos _

theorem BoxData.integral (b : BoxData P F T) {a : F.K} (ha : a ∈ b.lattice⁻¹)
    (x : ℂ) (hx : x ∈ P) :
    ∃ y : 𝓞 F.K, (y : F.K) =
      (commonDenom T : F.K) * (a * (⟨b.u*x+b.v,b.image x hx⟩ : F.K)) := by
  obtain ⟨m,hm,hmt,hmem⟩ := b.clears x hx
  have h := FractionalIdeal.mul_mem_mul ha hmem
  rw [inv_mul_cancel₀ b.nonzero] at h
  obtain ⟨z,hz⟩ := (FractionalIdeal.mem_one_iff (𝓞 F.K)⁰).mp h
  have hm' : m ≤ ⌈Real.exp T⌉₊ := by exact_mod_cast hmt.trans (Nat.le_ceil _)
  obtain ⟨k,hk⟩ : m ∣ commonDenom T := Nat.dvd_factorial hm hm'
  refine ⟨k * z,?_⟩
  rw [RingOfIntegers.coe_eq_algebraMap,map_mul,map_natCast,hz,hk,Nat.cast_mul]
  ring

/-- The cost is independent of the number of points. -/
def integralCost (F : StableField) (T : ℝ) :=
  (commonDenom T : ℝ) * balancingCost F T

theorem integralCost_one_le (F : StableField) (T : ℝ) : 1 ≤ integralCost F T :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast (commonDenom_pos T : 1 ≤ commonDenom T))
    (balancingCost_one_le _ _)

/-- Change a box to integral coordinates by a similarity, without dropping points. -/
theorem BoxData.balance (b : BoxData P F T) (hp : 0 < P.card) :
    ∃ A : Finset (𝓞 F.K), A.card = P.card ∧ Balanced A (integralCost F T) ∧
      ratio (A.image F.evalC) = ratio P := by
  obtain ⟨a,ha,h0,hsmall⟩ := b.multiplier hp
  choose f hf using (fun z : P => b.integral ha z.val z.property)
  let A := P.attach.image f
  let w : ℂ := commonDenom T * (a : ℂ)
  have hw : w ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (commonDenom_pos T).ne')
    (F.K.subtype.injective.ne <| h0)
  have hu := mul_ne_zero hw b.hu
  have he (z : P) : F.evalC (f z) = direct (w*b.u) (w*b.v) z := by
    change ((f z : F.K) : ℂ) = _
    rw [hf z]
    have hc : ((commonDenom T : F.K) : ℂ) = (commonDenom T : ℂ) :=
      map_natCast F.K.subtype _
    simp only [Subfield.coe_mul, hc, direct,w]
    ring
  have hinj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    apply direct_injective hu (w*b.v)
    rw [← he,← he,e]
  have hc : A.card = P.card := by
    unfold A
    rw [card_image_of_injective _ hinj,card_attach]
  refine ⟨A,hc,?_,?_⟩
  · intro y hy σ
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    rw [hf x, map_mul, map_mul, map_natCast, norm_mul, norm_mul, Complex.norm_natCast,hc]
    unfold integralCost
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_left (b.bounded x.val x.property σ)
      (norm_nonneg _)).trans (hsmall σ).le
  · have heq : A.image F.evalC = P.image (direct (w*b.u) (w*b.v)) := by
      ext z
      constructor
      · intro hz
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
        obtain ⟨x,_,rfl⟩ := mem_image.mp hy
        exact mem_image.mpr ⟨_,x.property,(he x).symm⟩
      · intro hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact mem_image.mpr ⟨_,mem_image_of_mem f (mem_attach P ⟨x,hx⟩),he _⟩
    rw [heq,ratio_direct hu]

end

theorem IntegralBound.to_field_box {F : StableField} (h : IntegralBound F) (T : ℝ) :
    FieldBoxBound F T := by
  obtain ⟨c,hc,h'⟩ := h (integralCost F T) (integralCost_one_le F T)
  refine ⟨c,hc,?_⟩
  filter_upwards [h',eventually_gt_atTop 0] with n hn hpos
  rintro P hp ⟨b⟩
  obtain ⟨A,ha,hb,heq⟩ := b.balance (hp.symm ▸ hpos)
  rw [← heq]
  exact hn A (ha.trans hp) hb

theorem fixed_box_of_integral (h : ∀ F : StableField, IntegralBound F) :
    FixedBoxBound :=
  fixed_box_of_fields fun F T _ => (h F).to_field_box T

end Erdos89
