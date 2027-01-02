module

-- Modified by Alon Amit’s PriceC48 campaign for fixed distance coefficients (2027-01-01).
-- Modified again in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.GroupingBox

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

open Growth Project Passing
namespace Bounds
variable {ω ε C₀ c₀ ξ : ℝ}

def error (x : ℝ) := exp (-exp (0.27*x))

def coarse (P : Finset ℂ) (D : Finset Segment) (ω C x : ℝ) :=
  Upper P D ω C (error x*error x)

def fine (P : Finset ℂ) (D : Finset Segment) (ω x : ℝ) :=
  Upper P D ω (big 0.11 x) (exp (-exp (20*x)))

def middlePrice (x : ℝ) :=
  big 0.11 x * exp (204*exp (0.11*x)-exp (0.2*x)/32) +
    exp (-exp (20*x)) * (1+exp (Setup.labelPrice (exp (0.11*x)) (exp (8*x)))) * big 3 x

theorem middle_price : ∀ᶠ x : ℝ in atTop, middlePrice x ≤ 3 := by
  have h1 : ∀ᶠ x : ℝ in atTop, 6560*exp (0.11*x) ≤ exp (0.2*x) := by rate_bound
  have h2 : ∀ᶠ x : ℝ in atTop, Setup.labelPrice (exp (0.11*x)) (exp (8*x)) +
      exp (3*x) ≤ exp (20*x) := by unfold Setup.labelPrice; rate_bound
  filter_upwards [h1,h2] with x h1 h2
  have hh : 0 ≤ Setup.labelPrice (exp (0.11*x)) (exp (8*x)) :=
    by unfold Setup.labelPrice; positivity
  unfold middlePrice big
  rw [mul_add, mul_one, add_mul,← exp_add,← exp_add,← exp_add,← exp_add]
  exact (add_le_add (exp_le_one_iff.mpr (by linarith))
    (add_le_add (exp_le_one_iff.mpr (by linarith))
      (exp_le_one_iff.mpr (by linarith)))).trans (by norm_num)

theorem small_price (hc : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.001*x) →
      tailCost C (error x*error x) (exp (0.22*x))
        ((F.degree+1)*(exp (0.2*x)+101)) ≤ C+2 := by
  have h1 : ∀ᶠ x : ℝ in atTop,
      (exp (0.001*x)+1)*(exp (0.2*x)+101) ≤ exp (0.22*x) := by rate_bound
  filter_upwards [h1,eventually_ge_atTop (0:ℝ)] with x h1 hx F hF
  have hh : (F.degree+1)*(exp (0.2*x)+101) ≤ exp (0.22*x) := by
    apply le_trans _ h1; gcongr
  have he : exp (0.22*x) ≤ exp (0.27*x) := by gcongr; norm_num
  unfold tailCost error
  rw [add_mul,mul_assoc,← exp_add,mul_assoc 2,← exp_add,← exp_add]
  exact add_le_add (mul_le_of_le_one_right hc (exp_le_one_iff.mpr (by linarith)))
    (mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (by linarith [exp_pos (0.27*x)])))


end Bounds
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

open Growth Project Passing
namespace Bounds
variable {ω ε C₀ c₀ ξ : ℝ}

theorem short_price :
    ∀ᶠ x : ℝ in atTop, tailCost (big 0.11 x) (exp (-exp (20*x))) (exp (4*x))
      (exp (3*x)) ≤ 3 := by
  have h1 : ∀ᶠ x : ℝ in atTop, exp (0.11*x)+exp (3*x) ≤ exp (4*x) := by rate_bound
  have h2 : ∀ᶠ x : ℝ in atTop, exp (3*x) ≤ exp (20*x) := by rate_bound
  filter_upwards [h1,h2] with x h1 h2
  unfold tailCost big
  rw [add_mul,← exp_add,← exp_add,mul_assoc 2,← exp_add]
  exact (add_le_add (exp_le_one_iff.mpr (by linarith))
    (mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (by linarith)))).trans
    (by norm_num)

theorem rot_count : ∀ᶠ x : ℝ in atTop, ∀ G : StableField, (G.degree:ℝ) ≤ exp (0.001*x) →
    ∀ U : Finset ℂ, (∀ u ∈ U, Limited G u (exp (2*x))) → (U.card:ℝ) ≤ big 3 x := by
  have h1 : ∀ᶠ x : ℝ in atTop, (exp (0.001*x)+1)*(exp (2*x)+101) ≤ exp (3*x) := by rate_bound
  filter_upwards [h1] with x h G hd U hu
  refine (count_estimate hu (exp_pos _).le).trans (exp_le_exp.mpr ?_)
  apply le_trans _ h
  gcongr

structure Terms (C C₀ x : ℝ) : Prop where
  count : ∀ G : StableField, (G.degree:ℝ) ≤ exp (0.001*x) →
    ∀ U : Finset ℂ, (∀ u ∈ U, Limited G u (exp (2*x))) → (U.card:ℝ) ≤ big 3 x
  many : ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.001*x) →
      tailCost C (error x*error x) (exp (0.22*x))
        ((F.degree+1)*(exp (0.2*x)+101)) ≤ C+2
  few : tailCost (big 0.11 x) (exp (-exp (20*x))) (exp (4*x)) (exp (3*x)) ≤ 3
  med : middlePrice x ≤ 3
  total : 8*C*C₀*(1+exp (0.22*x))+(C+2)+3+3+exp (0.22*x) ≤ exp (0.24*x)

theorem terms (hc : 0 ≤ C) (C₀ : ℝ) : ∀ᶠ x : ℝ in atTop, Terms C C₀ x := by
  have h1 : ∀ᶠ x : ℝ in atTop, 8*C*C₀*(1+exp (0.22*x))+(C+2)+3+3+exp (0.22*x) ≤ exp (0.24*x) :=
    by rate_bound
  filter_upwards [rot_count,small_price hc,short_price,middle_price,h1] with x ha hb hd he hf
  exact ⟨ha,hb,hd,he,hf⟩


end Bounds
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

open Growth Project Passing
namespace Bounds
variable {ω ε C₀ c₀ ξ : ℝ}

variable {A₀ : Finset Comparison}

theorem unused_bound (term : Terms C C₀ X) (info : Information P S G X)
    (hu : fine P D ω X) (hω : 0 ≤ ω)
    (hs : A₀ ⊆ S) (hd : ∀ c ∈ A₀, c.1 ∈ D)
    (hh : ∀ c ∈ A₀, rotation c ∉ significant P S X) :
    (A₀.card:ℝ) ≤ ω*3*(P.card:ℝ)^3 := by
  have he := term.count G info.degree (S.image rotation) (by
    intro u h; obtain ⟨c,hc,rfl⟩ := mem_image.mp h; exact info.height _ hc)
  have ht := comparisons_few hu hω (exp_pos _).le (exp_pos _).le (hs.trans info.sub) hd
    (fun c h => mem_image_of_mem rotation (hs h)) (fun c h => used_of_mem (hs h) (hh c h)) he
  exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left term.few hω) (by positivity))

theorem medium_bound (term : Terms C C₀ X) (info : Information P S G X)
    (q : Grouping P (significant P S X) F ι X)
    (hu : fine P D ω X) (hω : 0 ≤ ω)
    (hs : A₀ ⊆ S) (hd : ∀ c ∈ A₀, c.1 ∈ D)
    (hh : ∀ c ∈ A₀, rotation c ∈ significant P S X ∧
      ¬Limited F (rotation c) (exp (0.2*X)) ∧ ¬q.paired c.1.2 c.1.1) :
    (A₀.card:ℝ) ≤ ω*3*(P.card:ℝ)^3 := by
  have he := term.count G info.degree (significant P S X)
    (fun _ h => used_limited info.height (exp_pos _).le h)
  have ht := q.middle_cost hu hω (exp_pos _).le (exp_pos _).le (hs.trans info.sub) hd hh
  refine ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hω) (by positivity))
  apply le_trans _ term.med
  unfold middlePrice
  gcongr

theorem low_bound (term : Terms C C₀ X) (info : Information P S G X)
    (hh : SparseCount C₀) (hc₀ : 0 ≤ C₀) (hn : 2 ≤ P.card) (hf : (F.degree:ℝ) ≤ exp (0.001*X))
    (hu : coarse P D ω C X) (hω : 0 ≤ ω) (hc : 0 ≤ C)
    (hs : A₀ ⊆ S) (hd : ∀ c ∈ A₀, c.1 ∈ D)
    (hl : ∀ c ∈ A₀, Limited F (rotation c) (exp (0.2*X))) :
    (A₀.card:ℝ) ≤ ω*(8*C*C₀*(1+exp (0.22*X))+(C+2))*(P.card:ℝ)^3 := by
  refine (comparisons_small hh hc₀ hn hu hω (mul_self_nonneg _) hc
    (hs.trans info.sub) hd (exp_pos (0.22*X)).le (exp_pos _).le hl).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (term.many _ hf)) hω) (by positivity)


end Bounds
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

open Growth Project Passing
namespace Bounds
variable {ω ε C₀ c₀ ξ : ℝ}

theorem split_cost {A₀ : Finset Comparison} (p : Comparison → Prop)
    (h : ∀ B ⊆ A₀, (∀ c ∈ B, p c) → (B.card:ℝ) ≤ C)
    (h' : ∀ B ⊆ A₀, (∀ c ∈ B, ¬p c) → (B.card:ℝ) ≤ H) :
    (A₀.card:ℝ) ≤ C+H := by
  rw [← card_filter_add_card_filter_not (s := A₀) p,Nat.cast_add]
  exact add_le_add (h _ (filter_subset ..) (fun _ h => (mem_filter.mp h).2))
    (h' _ (filter_subset ..) (fun _ h => (mem_filter.mp h).2))

theorem combined_cost (term : Terms C C₀ X) (info : Information P S G X)
    (q : Grouping P (significant P S X) F ι X) (hf : (F.degree:ℝ) ≤ exp (0.001*X))
    (hh : SparseCount C₀) (hc₀ : 0 ≤ C₀) (hn : 2 ≤ P.card)
    (hu : coarse P D ω C X) (hv : fine P D ω X) (hω : 0 ≤ ω) (hc : 0 ≤ C)
    {A₀ : Finset Comparison} (hs : A₀ ⊆ S) (hd : ∀ c ∈ A₀, c.1 ∈ D)
    (hp : ∀ c ∈ A₀, ¬q.paired c.1.2 c.1.1) :
    (A₀.card:ℝ)+ω*exp (0.22*X)*(P.card:ℝ)^3 ≤ ω*exp (0.24*X)*(P.card:ℝ)^3 := by
  have h : (A₀.card:ℝ) ≤ ω*(8*C*C₀*(1+exp (0.22*X))+(C+2))*(P.card:ℝ)^3 +
      (ω*3*(P.card:ℝ)^3 + ω*3*(P.card:ℝ)^3) := by
    apply split_cost (fun c => Limited F (rotation c) (exp (0.2*X)))
    · intro B hb
      exact low_bound term info hh hc₀ hn hf hu hω hc (hb.trans hs) (fun _ h => hd _ (hb h))
    intro B hb hf'
    apply split_cost (fun c => rotation c ∈ significant P S X)
    · intro A ha hh'
      exact medium_bound term info q hv hω (ha.trans (hb.trans hs)) (fun _ h => hd _ (hb (ha h)))
        (fun c h => ⟨hh' c h,hf' c (ha h),hp c (hb (ha h))⟩)
    intro A ha
    exact unused_bound term info hv hω (ha.trans (hb.trans hs)) (fun _ h => hd _ (hb (ha h)))
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left term.total hω)
    (by positivity : 0 ≤ (P.card:ℝ)^3)
  linarith only [ht,h]

def Control (P : Finset ℂ) (S : Finset Comparison) (E : Finset Segment) (ω X : ℝ) :=
  ∀ A ⊆ E, (A.card:ℝ)^2 ≤ (distinctDistances P:ℝ) * exp (0.04*X) *
    (((S ∩ (A ×ˢ A)).card:ℝ) + ω*exp (0.22*X)*(P.card:ℝ)^3)


end Bounds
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

open Growth Project Passing
namespace Bounds
variable {ω ε C₀ c₀ ξ : ℝ}

theorem dist_budget (hp : ratio P ≤ exp (0.01*X)) (hn : 2 ≤ P.card) (hω : 0 ≤ ω)
    (hw : exp (0.41*X) ≤ ω*√(L P.card)) :
    (distinctDistances P:ℝ)*exp (0.4*X) ≤ P.card*ω := by
  have hn' : (0:ℝ) < P.card := by exact_mod_cast (show 0 < P.card by omega)
  rw [ratio,div_le_iff₀ hn'] at hp
  have h : ((distinctDistances P:ℝ)*exp (0.4*X))*exp (0.01*X) ≤ (P.card*ω)*exp (0.01*X) :=
    calc ((distinctDistances P:ℝ)*exp (0.4*X))*exp (0.01*X)
        = (distinctDistances P:ℝ)*exp (0.41*X) := by
          rw [mul_assoc,← exp_add,show (0.4:ℝ)*X+0.01*X = 0.41*X by ring]
      _ ≤ (distinctDistances P:ℝ)*(ω*√(L P.card)) :=
          mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
      _ = ω*((distinctDistances P:ℝ)*√(L P.card)) := by ring
      _ ≤ ω*(exp (0.01*X)*P.card) := mul_le_mul_of_nonneg_left hp hω
      _ = (P.card*ω)*exp (0.01*X) := by ring
  exact le_of_mul_le_mul_right h (exp_pos _)

theorem mass_cs (hd : (distinctDistances P:ℝ)*exp (0.4*X) ≤ P.card*ω) (hω : 0 ≤ ω)
    (hc : (E.card:ℝ)^2 ≤ (distinctDistances P:ℝ)*exp (0.04*X)*Y)
    (hy : Y ≤ ω*exp (0.24*X)*(P.card:ℝ)^3) :
    (E.card:ℝ) ≤ ω*exp (-0.06*X)*(P.card:ℝ)^2 := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (distinctDistances P:ℝ)*exp (0.04*X)*(ω*exp (0.24*X)*(P.card:ℝ)^3) :=
      hc.trans (mul_le_mul_of_nonneg_left hy (by positivity))
    _ = (distinctDistances P:ℝ)*exp (0.4*X)*(ω*exp (-0.06*X)^2*(P.card:ℝ)^3) := by
      have hh : exp (0.04*X)*exp (0.24*X) = exp (0.4*X)*exp (-0.06*X)^2 := by
        rw [← exp_nat_mul,← exp_add,← exp_add]; congr 1; ring
      linear_combination (distinctDistances P:ℝ)*ω*(P.card:ℝ)^3 * hh
    _ ≤ _ := by
      exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans (le_of_eq (by ring))

theorem loss (term : Terms C C₀ X) (info : Information P S G X)
    (q : Grouping P (significant P S X) F ι X) (hf : (F.degree:ℝ) ≤ exp (0.001*X))
    (hh : SparseCount C₀) (hc₀ : 0 ≤ C₀) (hn : 2 ≤ P.card)
    (hu : coarse P D ω C X) (hv : fine P D ω X) (hω : 0 ≤ ω) (hc : 0 ≤ C)
    (hE : E ⊆ D) (hp : (distinctDistances P:ℝ)*exp (0.4*X) ≤ P.card*ω)
    (he : Control P S E ω X) :
    hits E q.holes ≤ ω*exp (-0.06*X)*(P.card:ℝ)^2 := by
  refine mass_cs hp hω (he (E ∩ q.holes) inter_subset_left) ?_
  apply combined_cost term info q hf hh hc₀ hn hu hv hω hc inter_subset_left
  · intro c h
    exact hE (mem_inter.mp (mem_product.mp (mem_inter.mp h).2).1).1
  intro c h
  exact (q.mem_holes.mp (mem_inter.mp (mem_product.mp (mem_inter.mp h).2).1).2).2


end Bounds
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

open Growth Project Passing
namespace Bounds
variable {ω ε C₀ c₀ ξ : ℝ}

theorem reduce_weak {q : Setup P U F ι H K a Z b}
    (hd : D ⊆ P ×ˢ P) (he : E ⊆ D) (hω : 0 < ω) (hc : 0 < C)
    (hu : Upper P D ω C ε) (hε : 0 ≤ ε)
    (hn : ω*c₀*(P.card:ℝ)^2 ≤ E.card) (hl : hits E q.holes ≤ ω*ξ*(P.card:ℝ)^2)
    (ht : ξ + ε*(1+exp K) ≤ c₀/2) :
    c₀/(2*C)*(P.card:ℝ)^2 ≤ q.links.card := by
  have hg : hits E q.links ≤ hits D q.links := Nat.cast_le.mpr
    (card_le_card (inter_subset_inter he (Subset.refl _)))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hω
  have h1 := q.hits_add (he.trans hd)
  have h2 := q.count_links hu hω.le hε
  have h3 := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ ω*(P.card:ℝ)^2)
  linarith only [hn,h1,h2,h3,hg,hl]

theorem lost_hits {q : Setup P U F ι H K a Z b} (hd : D ⊆ P ×ˢ P) (he : E ⊆ D)
    (hn : (D.card:ℝ) ≤ E.card + ω*N*(P.card:ℝ)^2)
    (hl : hits E q.holes ≤ ω*ξ*(P.card:ℝ)^2) :
    hits D q.holes ≤ ω*(N+ξ)*(P.card:ℝ)^2 := by
  have hg : hits E q.links ≤ hits D q.links := Nat.cast_le.mpr
    (card_le_card (inter_subset_inter he (Subset.refl _)))
  linarith only [hg,hn,hl,q.hits_add hd,q.hits_add (he.trans hd)]

theorem reduce_strong {q : Setup P U F ι H K a Z b}
    (hd : D ⊆ P ×ˢ P) (he : E ⊆ D) (hω : 0 < ω) (hc : 0 ≤ C) (hc₀ : 0 < c₀)
    (hu : Upper P D ω C (δ*δ)) (hv : Lower P D ω c₀ (δ*δ)) (hδ : 0 ≤ δ) (hd' : δ ≤ 1)
    (hn : (D.card:ℝ) ≤ E.card + ω*N*(P.card:ℝ)^2)
    (hl : hits E q.holes ≤ ω*ξ*(P.card:ℝ)^2)
    (ht : 2*(N+ξ)+δ*(C*exp K+exp K+5) ≤ c₀*d) :
    (1-d)*(P.card:ℝ)^2 ≤ q.links.card := by
  have h1 := q.count_holes hu hv hω.le hc hc₀.le hδ hd'
  have h2 := lost_hits hd he hn hl
  have h3 := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ ω*(P.card:ℝ)^2)
  have h4 : (q.holes.card:ℝ) ≤ d*(P.card:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos hω hc₀)
    linarith only [h1,h2,h3]
  linarith only [h4,q.links_add]


end Bounds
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

open Growth Project Passing
namespace Bounds
variable {ω ε C₀ c₀ ξ : ℝ}

theorem error_pos (x : ℝ) : 0 < error x := exp_pos _
theorem error_le (x : ℝ) : error x ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le)

theorem error_rate (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, error x*(C*big 0.11 x + big 0.11 x + 5) ≤ exp (-0.04*x) := by
  have ht : ∀ᶠ x : ℝ in atTop, 2*exp (0.11*x)+0.04*x ≤ exp (0.27*x) := by rate_bound
  filter_upwards [ht,big_ge (by norm_num : (0:ℝ)<0.11) (C+6)] with x hx hc
  have h := big_one 0.11 x
  have hb : C*big 0.11 x+big 0.11 x+5 ≤ big 0.11 x * big 0.11 x := by nlinarith
  refine (mul_le_mul_of_nonneg_left hb (error_pos x).le).trans ?_
  rw [error,big,← exp_add,← exp_add,exp_le_exp]
  linarith only [hx]

theorem decay (h : 0 < C) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, exp (-b*x) ≤ C := by
  filter_upwards [grows hb C⁻¹] with x hx
  rwa [neg_mul,exp_neg,inv_le_comm₀ (exp_pos _) h]

theorem weak_rate (hc : 0 < C) (hd : 0 < c₀) :
    ∀ᶠ x : ℝ in atTop,
      exp (-0.06*x)+error x*error x*(1+big 0.11 x) ≤ c₀/2 ∧
      exp (-exp (0.11*x)) ≤ c₀/(2*C) := by
  filter_upwards [decay (by positivity : 0 < c₀/4) (by norm_num : (0:ℝ)<0.04),
    decay (by positivity : 0 < c₀/4) (by norm_num : (0:ℝ)<0.06),
    error_rate 0,big_ge (by norm_num : (0:ℝ)<0.11) (c₀/(2*C))⁻¹] with x h1 h2 h3 h4
  constructor
  · have he : error x*error x*(1+big 0.11 x) ≤ exp (-0.04*x) := by
      apply le_trans _ h3
      exact mul_le_mul (mul_le_of_le_one_right (error_pos x).le (error_le x))
        (by linarith) (by unfold big; positivity) (error_pos x).le
    linarith
  rwa [exp_neg,inv_le_comm₀ (exp_pos _) (by positivity)]

theorem strong_rate (C : ℝ) (hd : 0 < c₀) :
    ∀ᶠ x : ℝ in atTop,
      2*(exp (-0.04*x)+exp (-0.06*x)) +
        error x*(C*big 0.11 x + big 0.11 x + 5) ≤ c₀*exp (-0.03*x) ∧
      exp (-exp (0.11*x)) ≤ 1-exp (-0.03*x) := by
  filter_upwards [decay (by positivity : 0 < c₀/5) (by norm_num : (0:ℝ)<0.01),
    decay (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<0.03),
    error_rate C,big_ge (by norm_num : (0:ℝ)<0.11) 2,eventually_ge_atTop 0]
    with x h1 h2 h3 h4 hx
  constructor
  · have he := mul_le_mul_of_nonneg_right h1 (exp_pos (-0.03*x)).le
    rw [← exp_add,show -0.01*x + -0.03*x = -0.04*x by ring] at he
    have hh : exp (-0.06*x) ≤ exp (-0.04*x) := exp_le_exp.mpr (by linarith)
    linarith
  rw [exp_neg]
  have he := one_div_le_one_div_of_le (by norm_num) h4
  rw [one_div,big,one_div] at he
  linarith


end Bounds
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

open Growth Project Passing
namespace Bounds
variable {ω ε C₀ c₀ ξ : ℝ}

/-- Input for the rotation step. S consists of the retained comparisons
after exceptional ratios have been removed. -/
structure Data (P : Finset ℂ) (G : StableField) (X ω C : ℝ) (D E : Finset Segment)
    (S : Finset Comparison) : Prop where
  n : 2 ≤ P.card
  budget : (distinctDistances P:ℝ)*exp (0.4*X) ≤ P.card*ω
  large : big 9 X < P.card
  layout : ∃ Y, Y ≤ exp (0.11*X) ∧ Nonempty (Layout P Y)
  pos : 0 < ω
  passing : exp (0.4*X) ≤ ω*√(L P.card)
  pairs : D ⊆ P ×ˢ P
  retain : E ⊆ D
  basic : coarse P D ω C X
  soft : fine P D ω X
  orders : Information P S G X
  colors : Control P S E ω X

def Yields (P : Finset ℂ) (G : StableField) (X ρ : ℝ) :=
  ∃ Q ⊆ P, ρ*P.card ≤ Q.card ∧
    ∃ F, F.K ≤ G.K ∧ F.degree ≤ G.degree ∧ Nonempty (BoxData Q F (exp (20*X)))

def Transfer (C X : ℝ) := ∀ (P : Finset ℂ) (G : StableField) (ω : ℝ) (D E : Finset Segment)
    (S : Finset Comparison), Data P G X ω C D E S →
    ∃ r : ℕ, ∃ F : StableField, ∃ q : Grouping P (significant P S X) F (Fin r) X,
      hits E q.holes ≤ ω*exp (-0.06*X)*(P.card:ℝ)^2 ∧
      ∀ ρ : ℝ, exp (-exp (0.11*X)) ≤ ρ → ρ*(P.card:ℝ)^2 ≤ q.links.card → Yields P G X ρ

theorem transfer (hc : 0 ≤ C) : ∀ᶠ x in atTop, Transfer C x := by
  obtain ⟨C₀,hc₀,hh⟩ := Motion.sparse_count
  filter_upwards [box_ready,build_setup,terms hc C₀] with x h1 h2 h3
  intro P G ω D E S data
  obtain ⟨Y,hY,⟨l⟩⟩ := data.layout
  obtain ⟨F,hf,hd,hs,⟨q⟩⟩ := h2 P S G Y data.orders hY data.large l
  have he := (Nat.cast_le.mpr hd).trans data.orders.degree
  refine ⟨l.r,F,q,loss h3 data.orders q he hh (by linarith) data.n data.basic data.soft
    data.pos.le hc data.retain data.budget data.colors,?_⟩
  intro ρ hr hp
  obtain ⟨Q,hQ,hc,hQ'⟩ := h1 P _ F (Fin l.r) q he hs ρ hr hp
  exact ⟨Q,hQ,hc,F,hf,hd,hQ'⟩


end Bounds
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

open Growth Project Passing
namespace Bounds
variable {ω ε C₀ c₀ ξ : ℝ}

/-- The positive proportion form of the rotation-to-box step. -/
theorem first (hc : 0 < C) (hd : 0 < c₀) :
    ∀ᶠ x in atTop, ∀ (P : Finset ℂ) (G : StableField) (ω : ℝ) (D E : Finset Segment)
      (S : Finset Comparison), Data P G x ω C D E S →
      ω*c₀*(P.card:ℝ)^2 ≤ E.card → Yields P G x (c₀/(2*C)) := by
  filter_upwards [transfer hc.le,weak_rate hc hd] with x ht hr P G ω D E S data hn
  obtain ⟨_,_,q,hl,hq⟩ := ht P G ω D E S data
  exact hq _ hr.2 (reduce_weak data.pairs data.retain data.pos hc data.basic
    (mul_self_nonneg _) hn hl hr.1)

/-- The near-full form of the rotation-to-box step. -/
theorem improve (hc : 0 < C) (hd : 0 < c₀) :
    ∀ᶠ x in atTop, ∀ (P : Finset ℂ) (G : StableField) (ω : ℝ) (D E : Finset Segment)
      (S : Finset Comparison), Data P G x ω C D E S →
      Lower P D ω c₀ (error x*error x) →
      (D.card:ℝ) ≤ E.card + ω*exp (-0.04*x)*(P.card:ℝ)^2 →
      Yields P G x (1-exp (-0.03*x)) := by
  filter_upwards [transfer hc.le,strong_rate C hd] with x ht hr P G ω D E S data hv hn
  obtain ⟨_,_,q,hl,hq⟩ := ht P G ω D E S data
  exact hq _ hr.2 (reduce_strong data.pairs data.retain data.pos hc.le hd data.basic hv
    (error_pos x).le (error_le x) hn hl hr.1)

#print axioms first
#print axioms improve


end Bounds
end Erdos89.Rotation

end
