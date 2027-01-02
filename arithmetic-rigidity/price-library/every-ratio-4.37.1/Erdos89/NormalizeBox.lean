module

-- Modified by Alon Amit’s PriceC48 campaign for fixed distance coefficients (2027-01-01).

public import Erdos89.PrimeAbundance

@[expose] public section

noncomputable section
open Finset Real Filter NumberField
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

namespace Erdos89.Rotation.Signal.Wide.Terminal.Rebox

open Erdos89.Progress Growth Descent Initial
set_option maxHeartbeats 800000

variable {P V : Finset ℂ} {t H T : ℝ} {F : StableField} {m n : ℕ}

/-! ## Normalizing an admissible box

We keep the small denominator at each point. Only the multiplier on the
inverse ideal is common to the whole set. The volume estimate controls
all conjugates after this similarity. -/

theorem geom_bound (F : StableField) :
    geomFactor F.K ≤ exp (delta F.K / 2 + 2*(F.degree:ℝ)) := by
  have hi : (1 : Ideal (𝓞 F.K)) ≠ 0 := one_ne_zero
  have h := minkowski_log hi
  have he : FractionalIdeal.absNorm (frac hi).val =
      (Ideal.absNorm (1 : Ideal (𝓞 F.K)):ℚ) := FractionalIdeal.coeIdeal_absNorm _
  rw [bound_toReal,he,logN,map_one,Nat.cast_one,Rat.cast_one,one_mul,
    Nat.cast_one,log_one,zero_add] at h
  exact h.le

theorem balancing_rate :
    ∀ᶠ t : ℝ in atTop, ∀ (F : StableField), (F.degree:ℝ) ≤ t^3 →
      delta F.K ≤ exp t → balancingCost F (exp t) ≤ exp (exp (2*t)) := by
  have hh : ∀ᶠ t : ℝ in atTop, 1 + 2*exp (1*t) + 2*t^3 ≤ exp (2*t) := by rate_bound
  filter_upwards [hh,eventually_ge_atTop 0] with t h ht F hd hδ
  rw [one_mul] at h
  let s := exp t/2 + 2*t^3 + exp t
  have hs : 1 ≤ exp s := one_le_exp_iff.mpr (by unfold s; positivity)
  have ha : geomFactor F.K * exp (exp t) ≤ exp s := by
    unfold s
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right ((geom_bound F).trans (exp_le_exp.mpr (by linarith only [hd,hδ])))
      (exp_pos _).le
  calc
    _ ≤ exp 1 * exp s := by
      unfold balancingCost
      linarith only [ha,hs,mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos s).le]
    _ ≤ _ := by rw [← exp_add,exp_le_exp]; unfold s; linarith [exp_pos t]

theorem balanced_cap (hn : 0 < n) (hc : balancingCost F T ≤ exp H) :
    balancingCost F T * Erdos89.scale F.degree n ≤ radius F H (L n) := by
  rw [radius,exp_add,Erdos89.scale,rpow_def_of_pos (Nat.cast_pos.mpr hn)]
  apply mul_le_mul hc _ (exp_pos _).le (exp_pos _).le
  rw [exp_le_exp,stretch,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (log_le_L hn) (by positivity)

theorem clears_one (b : BoxData P F T) {a : F.K} (ha : a ∈ b.lattice⁻¹)
    (x : ℂ) (hx : x ∈ P) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp T ∧
      IsIntegral ℤ ((m:ℂ) * ((a:ℂ)*(b.u*x+b.v))) := by
  obtain ⟨m,hm,hmt,hmem⟩ := b.clears x hx
  have h := FractionalIdeal.mul_mem_mul ha hmem
  rw [inv_mul_cancel₀ b.nonzero] at h
  obtain ⟨z,hz⟩ := (FractionalIdeal.mem_one_iff (𝓞 F.K)⁰).mp h
  refine ⟨m,hm,hmt,?_⟩
  have hc : IsIntegral ℤ (F.evalC z) :=
    (RingOfIntegers.isIntegral_coe z).map (RingHom.toIntAlgHom F.K.subtype)
  have he : F.evalC z = (m:ℂ) * ((a:ℂ)*(b.u*x+b.v)) := by
    change F.K.subtype (algebraMap (𝓞 F.K) F.K z) = _
    rw [hz,map_mul,map_mul,map_natCast,mul_left_comm]
    rfl
  rwa [← he]

theorem normalize (b : BoxData P F T) (hp : 0 < P.card)
    (hh : 100 ≤ H) (hd : (F.degree:ℝ) ≤ H) (ht : T ≤ H)
    (hc : balancingCost F T ≤ exp H) :
    ∃ u v : ℂ, u ≠ 0 ∧ Nonempty (Room (Progress.copy P u v) F H) := by
  obtain ⟨a,ha,hne,hsmall⟩ := b.multiplier hp
  let u := (a:ℂ)*b.u
  let v := (a:ℂ)*b.v
  have hu : u ≠ 0 := mul_ne_zero (F.K.subtype.injective.ne hne) b.hu
  let A := Progress.copy P u v
  have he (x : ℂ) : u*x+v = (a:ℂ)*(b.u*x+b.v) := by unfold u v; ring
  have hclear : ∀ y ∈ A, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp H ∧ IsIntegral ℤ ((m:ℂ)*y) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [he]
    obtain ⟨m,hm,hm',hi⟩ := clears_one b ha x hx
    exact ⟨m,hm,hm'.trans (exp_le_exp.mpr ht),hi⟩
  choose! m hm hle hi using hclear
  refine ⟨u,v,hu,⟨hh,hd,b.discr.trans ht,m,hm,hle,hi,?_⟩⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [he,copy_card P hu]
  refine ⟨a * (⟨b.u*x+b.v,b.image x hx⟩:F.K),rfl,fun σ => ?_⟩
  rw [map_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_left (b.bounded _ hx σ) (norm_nonneg _)).trans
    ((hsmall σ).le.trans (balanced_cap hp hc))

/-- The logarithmic parameter in the improvement and terminal estimates. -/
def exponent : ℝ := 1/100000000000000

structure Start (P : Finset ℂ) (F : StableField) (t : ℝ) where
  room : Room P F (exp (2*t))
  many : 4 ≤ P.card
  space : exp (100000000000000*t) ≤ L P.card
  deg : (F.degree:ℝ) ≤ t^3
  nonreal : Nonreal F
  large : 100 ≤ t

theorem admissible_space (ha : Admissible P exponent t) :
    exp (100000000000000*t) ≤ L P.card := by
  rw [← le_log_iff_exp_le (L_pos (by have := ha.1; omega))]
  have h := ha.2.1
  unfold exponent W at h
  linarith only [h]

theorem normalize_admissible :
    ∀ᶠ t : ℝ in atTop, ∀ P : Finset ℂ, Admissible P exponent t → ratio P ≤ exp (0.000001*t) →
      ∃ (u v : ℂ) (F : StableField), u ≠ 0 ∧ Nonempty (Start (Progress.copy P u v) F t) := by
  have h₁ : ∀ᶠ t : ℝ in atTop, t^3 ≤ exp (2*t) := by rate_bound
  filter_upwards [balancing_rate,h₁,eventually_ge_atTop 100]
    with t hc h₁ ht P ha hp
  have hs := admissible_space ha
  obtain ⟨hn,_,F,hd,⟨b⟩⟩ := ha
  have hz : 0 < P.card := by omega
  have h₂ : 100000000000000*t + 1 ≤ 2*(P.card:ℝ) - 1 :=
    ((add_one_le_exp _).trans hs).trans (log_le_sub_one_of_pos (by positivity))
  have h₄ : 4 ≤ P.card := by exact_mod_cast (show (4:ℝ) ≤ P.card by linarith)
  obtain ⟨u,v,hu,⟨rm⟩⟩ := normalize b hz (by linarith [add_one_le_exp (2*t)])
    (hd.trans h₁) (exp_le_exp.mpr (by linarith)) (hc _ hd b.discr)
  have he := copy_card P hu v
  have hq : Nonreal F := by
    intro realF
    have cr := real_distances realF (P := Progress.copy P u v)
      (fun _ h => rm.field h) (card_pos.mp (by omega))
    have hr := (div_le_iff₀ (show (0:ℝ) < (Progress.copy P u v).card by
      rw [he]; exact_mod_cast hz)).mp (show
        (distinctDistances (Progress.copy P u v):ℝ)*√(L (Progress.copy P u v).card) /
          (Progress.copy P u v).card ≤ exp (0.000001*t) from (scaled_ratio P hu v).trans hp)
    rw [he] at cr hr
    have hs' : 2 * exp (0.000001*t) ≤ √(L P.card) := by
      apply le_sqrt_of_sq_le
      refine le_trans ?_ hs
      rw [mul_pow, sq (exp _), ← exp_add]
      have four : (2:ℝ)^2 ≤ exp 4 := by linarith [add_one_le_exp (4:ℝ)]
      exact (mul_le_mul_of_nonneg_right four (exp_pos _).le).trans
        (by rw [← exp_add,exp_le_exp]; linarith)
    have hc' : (P.card:ℝ) < 2*distinctDistances (Progress.copy P u v) := by
      exact_mod_cast (show P.card < 2*distinctDistances (Progress.copy P u v) by omega)
    have hl := mul_lt_mul_of_pos_left hc' (exp_pos (0.000001*t))
    linarith only [hl,hr,mul_le_mul_of_nonneg_left hs'
      (Nat.cast_nonneg (α:=ℝ) (distinctDistances (Progress.copy P u v)))]
  exact ⟨u,v,F,hu,⟨rm,he.symm ▸ h₄,by rwa [he],hd,hq,ht⟩⟩

theorem half_log (hn : 1 ≤ n) (hm : 1 ≤ m) (h : n ≤ 2*m) : L n ≤ L m + 1 := by
  apply (L_mono hn h).trans
  rw [L,L,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity),add_comm]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem half_stretch (F : StableField) (h : L n ≤ L m + 1) :
    stretch F (L n) ≤ stretch F (L m) + 1 := by
  rw [stretch,stretch]
  have hd := dim_one F
  have hd' : 0 < (F.degree:ℝ) := by linarith
  rw [div_le_iff₀ hd',add_mul,div_mul_cancel₀ _ hd'.ne']
  linarith

theorem grow_exp {x y : ℝ} (hx : 0 ≤ x) (hy : 1+x ≤ y) : 1 + exp x ≤ exp y := by
  apply le_trans _ (exp_le_exp.mpr hy)
  rw [exp_add]
  have := mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos x).le
  linarith [one_le_exp_iff.mpr hx]

theorem Start.conditions (s : Start P F t) (hs : V ⊆ P) (hv : P.card ≤ 2*V.card)
    (hr : ratio V ≤ exp (0.000001*t)) : Nonempty (Conditions V F t) := by
  have hn := s.many
  have ht := s.large
  have hl := half_log (by omega : 1 ≤ P.card) (by omega : 1 ≤ V.card) hv
  have hh : 1 + exp (2*t) ≤ exp (3*t) :=
    grow_exp (by linarith) (by linarith)
  have he : exp (2*t) ≤ exp (3*t) := by linarith
  let r := s.room
  have rm : Room V F (exp (3*t)) := {
    min := r.min.trans he
    dim := r.dim.trans he
    disc := r.disc.trans he
    den := r.den
    pos := fun _ h => r.pos _ (hs h)
    den_le := fun _ h => (r.den_le _ (hs h)).trans (exp_le_exp.mpr he)
    ok := fun _ h => r.ok _ (hs h)
    cap := fun _ h => (r.cap _ (hs h)).mono (by
      rw [radius,radius,exp_le_exp]
      linarith only [hh,half_stretch F hl]) }
  refine ⟨rm,by omega,?_,hr,s.deg,s.nonreal⟩
  have hw : 1 + exp (1000000000000*t) ≤ exp (100000000000000*t) :=
    grow_exp (by linarith) (by linarith)
  linarith only [hw,s.space,hl]

end Erdos89.Rotation.Signal.Wide.Terminal.Rebox

open Erdos89.Rotation.Signal.Wide.Terminal.Rebox
namespace Erdos89

/-- The high sieve supplies D. In fact it already gives a power of T
in place of the exponential loss allowed in the terminal assertion. -/
theorem terminal_bound : Erdos89.Terminal exponent := by
  have he : ∀ᶠ t : ℝ in atTop, 111*t ≤ exp (110*t) := by rate_bound
  filter_upwards [normalize_admissible,Rotation.Signal.Wide.Terminal.box_terminal,he,
    eventually_ge_atTop 0] with t hn hh he ht P ha
  by_cases hr : ratio P ≤ 1
  · obtain ⟨u,v,F,hu,⟨s⟩⟩ := hn P ha (hr.trans (one_le_exp_iff.mpr (by positivity)))
    have hq : ratio (Progress.copy P u v) = ratio P := ratio_direct hu _ _
    obtain ⟨ctx⟩ := s.conditions Subset.rfl (by omega) (hq.le.trans (hr.trans (one_le_exp_iff.mpr (by positivity))))
    rw [← hq]
    apply le_trans _ (hh ctx)
    rw [exp_le_exp,neg_mul,neg_le_neg_iff,← exp_nat_mul]
    push_cast
    exact he
  exact (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans (le_of_not_ge hr)

end Erdos89
