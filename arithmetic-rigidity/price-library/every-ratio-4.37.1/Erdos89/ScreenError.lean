module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.PacketTrials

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

open Growth
variable {f g₀ : ℝ → ℝ} {j₀ : ℝ → ℕ}

/-- A bound on the exponential growth of the logarithm. -/
def High (f : ℝ → ℝ) (a : ℝ) := 0 ≤ a ∧ ∀ b, a < b → ∀ᶠ x in atTop, |f x| ≤ big b x

def dust (a x : ℝ) := exp (-exp (a*x))

theorem dust_pos (a x : ℝ) : 0 < dust a x := exp_pos _
theorem dust_inv (a x : ℝ) : dust a x = (big a x)⁻¹ := exp_neg _
theorem big_pos' (a x : ℝ) : 0 < big a x := exp_pos _
theorem big_one' (a x : ℝ) : 1 ≤ big a x := one_le_exp_iff.mpr (exp_pos _).le
theorem dust_anti {x : ℝ} (hx : 0 ≤ x) (hab : a ≤ b) : dust b x ≤ dust a x := by
  rw [dust_inv,dust_inv]
  simpa only [one_div] using one_div_le_one_div_of_le (big_pos' ..) (big_mono hx hab)

namespace High
theorem simple (hf : Rate f a) : High f 0 := by
  refine ⟨le_rfl,fun b hb => ?_⟩
  filter_upwards [hf (a+1) (by linarith),big_bound hb (a+1)] with x hx he using hx.trans he

theorem grow (a : ℝ) : High (big a) (max 0 a) := by
  refine ⟨le_max_left ..,fun b hb => ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [abs_of_pos (big_pos' ..)]
  exact big_mono hx ((le_max_right ..).trans hb.le)

theorem le (hf : High f a) (hab : a < b) : ∀ᶠ x in atTop, f x ≤ big b x :=
  (hf.2 _ hab).mono fun _ h => (le_abs_self _).trans h

theorem exp' (hf : Rate f a) : High (fun x => exp (f x)) (max 0 a) := by
  refine ⟨le_max_left ..,fun b hb => ?_⟩
  filter_upwards [hf.le ((le_max_right ..).trans_lt hb)] with x hx
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr hx

theorem add (hf : High f a) (hg : High g₀ b) : High (fun x => f x + g₀ x) (max a b) := by
  refine ⟨hf.1.trans (le_max_left ..),fun c hc => ?_⟩
  obtain ⟨d,h₁,h₂⟩ := exists_between hc
  filter_upwards [hf.2 d ((le_max_left ..).trans_lt h₁), hg.2 d ((le_max_right ..).trans_lt h₁),
    big_pow h₂ 2,big_ge (hf.1.trans_lt ((le_max_left ..).trans_lt h₁)) 2] with x hx hy hp hd
  exact (abs_add_le ..).trans ((add_le_add hx hy).trans ((by nlinarith : big d x + big d x ≤
    big d x ^ 2).trans hp))

theorem mul (hf : High f a) (hg : High g₀ b) : High (fun x => f x * g₀ x) (max a b) := by
  refine ⟨hf.1.trans (le_max_left ..),fun c hc => ?_⟩
  obtain ⟨d,h₁,h₂⟩ := exists_between hc
  filter_upwards [hf.2 d ((le_max_left ..).trans_lt h₁), hg.2 d ((le_max_right ..).trans_lt h₁),
    big_pow h₂ 2] with x hx hy hp
  rw [abs_mul]
  rw [sq] at hp
  exact (mul_le_mul hx hy (abs_nonneg _) (big_pos' ..).le).trans hp

theorem pow (hf : High f a) (n : ℕ) : High (fun x => f x ^ n) a := by
  refine ⟨hf.1,fun c hc => ?_⟩
  obtain ⟨b,h₁,h₂⟩ := exists_between hc
  filter_upwards [hf.2 b h₁,big_pow h₂ n] with x hx hp
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) hx _).trans hp

theorem npow (hf : High f a) (hg : Rate (fun x => (j₀ x:ℝ)) b) :
    High (fun x => f x ^ j₀ x) (max 0 (a+b)) := by
  refine ⟨le_max_left ..,fun c hc => ?_⟩
  obtain ⟨d,h₁,h₂⟩ := exists_between (show a < c-b by linarith [le_max_right 0 (a+b)])
  filter_upwards [hf.2 d h₁,(hg.mul (Rate.power d)).le (show b+d < c by linarith)]
    with x hx hy
  rw [abs_pow]
  refine (pow_le_pow_left₀ (abs_nonneg _) hx _).trans ?_
  rw [big,← exp_nat_mul]
  exact exp_le_exp.mpr hy

theorem ceil (hf : High f a) : High (fun x => (⌈f x⌉₊:ℝ)) a := by
  refine ⟨hf.1,fun b hb => ?_⟩
  have hs := hf.add (simple (Rate.const 1))
  filter_upwards [hs.le (show max a 0 < b by rw [max_eq_left hf.1]; exact hb)] with x hx
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  by_cases hn : 0 ≤ f x
  · exact (Nat.ceil_lt_add_one hn).le.trans hx
  rw [Nat.ceil_eq_zero.mpr (le_of_not_ge hn),Nat.cast_zero]
  exact (big_pos' ..).le

end High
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

open Growth
variable {f g₀ : ℝ → ℝ} {j₀ : ℝ → ℕ}

theorem High.division (hf : High f a) (hba : a < b) (hbc : e < b) :
    ∀ᶠ x in atTop, f x / big b x ≤ dust e x := by
  have ht := (hf.mul (High.grow e)).le (b := b) (by
    exact max_lt hba (max_lt (hf.1.trans_lt hba) hbc))
  filter_upwards [ht] with x hx
  rw [dust_inv,div_le_iff₀ (big_pos' ..),le_inv_mul_iff₀ (big_pos' ..),mul_comm]
  exact hx

theorem High.times (hf : High f a) (hba : a < b) (hbc : e < b) :
    ∀ᶠ x in atTop, f x * dust b x ≤ dust e x := by
  simpa only [dust_inv,← div_eq_mul_inv] using hf.division hba hbc

theorem High.div_ceil (hf : High f a) (hba : a < b) (hbc : e < b) :
    ∀ᶠ x in atTop, f x / (⌈big b x⌉₊:ℝ) ≤ dust e x := by
  filter_upwards [hf.division hba hbc] with x hx
  have hp := big_pos' b x
  have hc := Nat.le_ceil (big b x)
  rw [div_le_iff₀ (hp.trans_le hc)]
  exact ((div_le_iff₀ hp).mp hx).trans (mul_le_mul_of_nonneg_left hc (dust_pos ..).le)

theorem high_use (hf : High f a) : High f a := hf
theorem rate_use (hf : Rate f a) : Rate f a := hf

macro "plain_rate" : tactic =>
  `(tactic| (repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))
macro "high_term" : tactic =>
  `(tactic|
    (repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple
     all_goals (try push_cast)
     all_goals plain_rate))
macro "high_bound" : tactic =>
  `(tactic|
    (first | apply High.le | apply High.div_ceil | apply High.division | apply High.times
     high_term
     all_goals (try norm_num)
     all_goals (try simp only [max_lt_iff])
     all_goals (try simp (disch := linarith) only [max_eq_left,max_eq_right])
     all_goals (try (repeat' apply And.intro) <;> linarith)))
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}

variable {Δ : ι₀ → Type} [∀ i, AddCommGroup (Δ i)] [∀ i, Fintype (Δ i)]
    {res : ∀ i, ℂ → Δ i} {I : Finset ι₀}

variable {V' U' : Finset ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

-- X = log R. The sieving loss lies between two close double exponentials.
def amp (a X : ℝ) := ⌈big a X⌉₊
def mesh (a X : ℝ) := ⌈big (a+0.002) X⌉₊
def cutoff (a X : ℝ) (n : ℕ) := n * dust (a+0.008) X
def budget (X : ℝ) := exp (33*exp (0.00001*X))
def expLen (X : ℝ) := ⌊exp (0.004*X)⌋₊
def tariff (X : ℝ) := exp (expLen X * exp (0.001*X))

theorem len_le (X : ℝ) : (expLen X:ℝ) ≤ exp (0.004*X) := Nat.floor_le (exp_pos _).le
theorem amp_one (a X : ℝ) : 1 ≤ (amp a X:ℝ) := (big_one' _ _).trans (Nat.le_ceil _)
theorem mesh_pos (a X : ℝ) : 0 < mesh a X := Nat.ceil_pos.mpr (big_pos' ..)

theorem early_cost (ha : 0.07 ≤ a) :
    ∀ᶠ X in atTop, 10 * (budget X)^2 * tariff X / amp a X ≤ dust (a-0.01) X := by
  have hr : ∀ᶠ X in atTop, 10 * (budget X)^2 * exp (exp (0.004*X)*exp (0.001*X)) /
      amp a X ≤ dust (a-0.01) X := by
    unfold amp budget
    high_bound
  filter_upwards [hr] with X hX
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (Nat.cast_nonneg _)) hX
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (len_le X) (exp_pos _).le)

theorem trim_cost (ha : 0.07 ≤ a) :
    ∀ᶠ X in atTop, ∀ r : ℕ, (r:ℝ) ≤ exp (0.00001*X) →
      (2*(mesh a X:ℝ))^(2*r) * (2*budget X) * big 0.00001 X ≤ big (a+0.008) X := by
  apply uniform_nat (by norm_num)
  intro r hr
  unfold mesh budget
  high_bound
  rw [max_eq_right (by linarith : 0 ≤ a+1/500)]
  constructor <;> linarith

theorem mesh_limit (ha : 0.07 ≤ a) (hb : a ≤ 0.5) :
    ∀ᶠ X in atTop, 3 * amp a X ≤ mesh a X ∧
      32*(amp a X:ℝ)^2 * exp (0.00001*X) ≤ mesh a X ∧ (mesh a X:ℝ)^2 ≤ big 10 X := by
  have h1 : ∀ᶠ X in atTop, 3 * (amp a X:ℝ) ≤ big (a+0.002) X := by unfold amp; high_bound
  have h2 : ∀ᶠ X in atTop, 32*(amp a X:ℝ)^2 * exp (0.00001*X) ≤ big (a+0.002) X :=
    by unfold amp; high_bound
  have h3 : ∀ᶠ X in atTop, (mesh a X:ℝ)^2 ≤ big 10 X := by unfold mesh; high_bound
  filter_upwards [h1,h2,h3] with X h h' h''
  exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _), h'.trans (Nat.le_ceil _),h''⟩


end Initial

end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

def tiny : ℝ := 0.00001

structure Scene (P : Finset ℂ) (F : StableField) (b X : ℝ)
    extends Prepared P F (exp (0.00001*X)) where
  o : Fin r
  long : big 10 X ≤ chart.M o
  generate : ∀ E : Subfield ℂ, (∀ i, big 0.4 X ≤ chart.M i → chart.β i / chart.β o ∈ E) → F.K ≤ E
  deg : (F.degree:ℝ) ≤ exp (0.00001*X)
  scale : W P.card = b*X
  large : 1000 < b
  pos : 1 ≤ X
  card : 2 ≤ P.card
  few : ratio P ≤ exp (0.01*X)
  nonreal : Nonreal F

namespace Scene
variable (s₀ : Scene P F b X)

def axis := s₀.chart.β s₀.o
def part (a : ℝ) := window s₀.chart.β s₀.chart.M (mesh a X)
def seed (a : ℝ) := inner s₀.chart.β s₀.chart.M (mesh a X)

theorem axis_ne : s₀.axis ≠ 0 := s₀.chart.proper.nonzero _
theorem axis_in : s₀.axis ∈ integral F :=
  whole_in (s₀.chart.coeff_whole s₀.whole _)

include s₀

theorem inP : ∀ x ∈ P, x ∈ integral F := fun _ hx => whole_in (s₀.whole _ hx)

theorem xp : 0 ≤ X := zero_le_one.trans s₀.pos

theorem log_size : L P.card = exp (b*X) := by
  rw [← s₀.scale,W,exp_log]
  unfold L
  apply Real.log_pos
  have hp := s₀.card
  have h : 2 ≤ (P.card:ℝ) := by exact_mod_cast hp
  linarith

theorem total : 2 * (P.card:ℝ) = big b X := by
  rw [big,← s₀.log_size,L,exp_log]
  have := s₀.card
  have h : 0 < P.card := by omega
  positivity

theorem near_whole (hx : x ∈ s₀.part a) :
    Whole F x (8*exp (big 0.00001 X)) :=
  s₀.chart.whole s₀.whole ((core_mono _ (trim_le _ _)).trans s₀.chart.proper.image.subset hx)

theorem segment_whole (hx : x ∈ P-P) :
    Whole F x (exp (big 0.00001 X) + exp (big 0.00001 X)) := by
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_sub.mp hx
  exact (s₀.whole _ hv).sub (s₀.whole _ hw)

end Scene

structure Screen (s₀ : Scene P F b X) (a : ℝ) : Prop where
  reg : Regime (integral F) P s₀.chart.U (s₀.part a) (s₀.seed a) (amp a X) (budget X)
    (cutoff a X P.card)
  trials : ∀ (𝒯 : Finset (Finset (Place F.K))), (∀ T ∈ 𝒯,
    Allowed F s₀.axis (amp a X) (expLen X) T) → ∀ m, 0 < m →
      Trials (integral F) (label F m) 𝒯 (s₀.part a) (s₀.seed a) (amp a X) (tariff X)
  price : 10 * (budget X)^2 * tariff X / amp a X ≤ dust (a-0.01) X


end Initial

end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

theorem support_cost :
    ∀ᶠ X in atTop, 2 * exp (0.00001*X) * (Real.log 16 + big 0.00001 X) + 1 ≤ big 0.001 X := by
  high_bound

theorem ready_screen (ha : 0.07 ≤ a) (hb : a ≤ 0.5) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (s₀ : Scene P F b X), Screen s₀ a := by
  filter_upwards [early_cost ha,mesh_limit ha hb,trim_cost ha,support_cost] with X he hm ht hc
  intro P F b s
  have hu : (Fintype.card (Fin s.r):ℝ) ≤ exp (0.00001*X) := by
    rw [Fintype.card_fin]; exact s.rank
  have hy : (2*(mesh a X:ℝ))^(2*s.r) * (2*budget X*cutoff a X P.card) ≤ s.chart.U.card := by
    have h₁ : (P.card:ℝ) ≤ big 0.00001 X * s.chart.U.card := s.size
    unfold cutoff
    rw [dust_inv]
    calc
      _ = ((2*(mesh a X:ℝ))^(2*s.r) * (2*budget X)) * P.card / big (a+0.008) X := by ring
      _ ≤ _ := by
        rw [div_le_iff₀ (big_pos' ..)]
        have hb₀ : 0 ≤ budget X := (exp_pos _).le
        refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
        rw [← mul_assoc,mul_comm (s.chart.U.card:ℝ)]
        exact mul_le_mul_of_nonneg_right (ht s.r s.rank) (Nat.cast_nonneg _)
  have hmesh : mesh a X ^ 2 ≤ s.chart.M s.o := by exact_mod_cast hm.2.2.trans s.long
  refine ⟨trim_regime s.chart s.small s.doubling hu s.inP (mesh_pos _ _) (amp_one ..) hm.1
    ((mul_le_mul_of_nonneg_left hu (by positivity)).trans hm.2.1)
    (by rw [Fintype.card_fin]; exact hy),?_,he⟩
  intro 𝒯 h𝒯 m hm
  refine packet_trials (fun x hx => s.near_whole hx) ?_ (exp_pos _).le h𝒯
    s.axis_in s.axis_ne (inner_step _ (mesh_pos _ _) hmesh) hm
  rw [show 8*exp (big 0.00001 X) + 8*exp (big 0.00001 X) = 16 * exp (big 0.00001 X) by ring,
    Real.log_mul (by norm_num) (exp_pos _).ne',log_exp]
  have h₀ : 0 ≤ log 16 := Real.log_nonneg (by norm_num)
  have h₁ := big_pos' 0.00001 X
  exact (add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.deg
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity)) 1).trans hc


end Initial

end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

def eligible (s₀ : Scene P F b X) (a : ℝ) (T : Finset (Place F.K)) :=
  Allowed F s₀.axis (amp a X) (expLen X) T

def fills (s₀ : Scene P F b X) (a : ℝ) (m : ℕ) (T : Finset (Place F.K)) :=
  (s₀.part a).image (label F m T) = univ

def cost (F : StableField) (T : Finset (Place F.K)) (U V : Finset ℂ) :=
  discrepancy (label F 1 T) U V

theorem Screen.error (h : Screen s₀ a) (he : ∀ T ∈ 𝒯, eligible s₀ a T)
    (hq : ∀ T ∈ 𝒯, exp (Descent.price T) ≤ cutoff a X P.card) (hu : U ⊆ P) (hv : V ⊆ P) :
    ∑ T ∈ 𝒯, cost F T U V ≤ dust (a-0.01) X * (P.card:ℝ)^2 := by
  have hg := h.trials 𝒯 he 1 (by decide)
  refine (h.reg.congruence_sum hg ?_ hu hv).trans (mul_le_mul_of_nonneg_right h.price (sq_nonneg _))
  exact fun T hT => by rw [res_q,packet_size,Nat.cast_one,one_mul]; exact hq T hT

theorem Screen.bad (h : Screen s₀ a) (he : ∀ T ∈ 𝒯, eligible s₀ a T)
    (hm : 0 < m) (hf : ∀ T ∈ 𝒯, ¬ fills s₀ a m T)
    (hc : ∀ T ∈ 𝒯, pop (label F m T) P ≤ cutoff a X P.card) :
    ∑ T ∈ 𝒯, ((hits (label F m T) P P).card:ℝ) ≤ dust (a-0.01) X * (P.card:ℝ)^2 := by
  refine (h.reg.bad_mass (h.trials 𝒯 he m hm) hf hc).trans
    (mul_le_mul_of_nonneg_right (le_trans ?_ h.price) (sq_nonneg _))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
    (exp_pos _).le) (Nat.cast_nonneg _)

theorem Screen.rich (h : Screen s₀ a) (he : fills s₀ a m T₀) :
    exp (m * Descent.price T₀) ≤ budget X * pop (label F m T₀) P := by
  rw [← packet_size,← res_q]
  exact h.reg.good_pop (admits_residue _) he

theorem Screen.classes (h : Screen s₀ a) (hv : V ⊆ P)
    (hc : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∀ p ∈ T₀, (m:ℤ) ≤ step F (x-y) p) :
    (V.card:ℝ) * pop (label F m T₀) P ≤ budget X * P.card := by
  refine h.reg.classes (admits_residue _) hv ?_
  intro x hx y hy
  by_cases he : x = y
  · rw [he]
  exact (label_eq (s₀.inP _ (hv hx)) (s₀.inP _ (hv hy)) he).mpr (hc _ hx _ hy he)

theorem Screen.pay (h : Screen s₀ a) (he : fills s₀ a m T₀) (hv : V ⊆ P-P)
    (hc : ∀ x ∈ V, x ≠ 0 → ∀ p ∈ T₀, (m:ℤ) ≤ step F x p) :
    (V.card:ℝ) ≤ budget X^2 * P.card * exp (-(m:ℝ) * Descent.price T₀) := by
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),← packet_size,← res_q]
  refine h.reg.displacements (admits_residue _) he hv ?_
  intro x hx
  by_cases hn : x = 0
  · rw [hn,(admits_residue _).zero]
  exact (label_zero (whole_in (s₀.segment_whole (hv hx))) hn).mpr (hc _ hx hn)


end Initial

end Signal
end Erdos89.Rotation

end
