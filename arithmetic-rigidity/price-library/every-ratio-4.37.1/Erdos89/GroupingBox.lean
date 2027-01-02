module

public import Erdos89.SignificantSet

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

theorem uniform_param {α : Type*} {P₀ : ℝ → α → Prop}
    (size : α → ℝ) (hsize : ∀ i, 0 ≤ size i) (ha : 0 < a)
    (h : ∀ f : ℝ → α, Rate (fun x => size (f x)) a → ∀ᶠ x in atTop, P₀ x (f x)) :
    ∀ᶠ x in atTop, ∀ i, size i ≤ exp (a*x) → P₀ x i := by
  rcases isEmpty_or_nonempty α with he|hc
  · exact Eventually.of_forall fun _ i => isEmptyElim i
  let c := Classical.choice hc
  have ht (x : ℝ) : ∃ i, (size i ≤ exp (a*x) ∨ i = c) ∧
      (P₀ x i → ∀ j, size j ≤ exp (a*x) → P₀ x j) := by
    by_cases hc : ∀ j, size j ≤ exp (a*x) → P₀ x j
    · exact ⟨c,Or.inr rfl,fun _ => hc⟩
    push Not at hc
    obtain ⟨j,hj,hk⟩ := hc
    exact ⟨j,Or.inl hj,fun h => (hk h).elim⟩
  choose f hf hg using ht
  have hr : Rate (fun x => size (f x)) a := by
    intro b hb
    filter_upwards [grows (ha.trans hb) (size c), eventually_ge_atTop 0] with x hx hx'
    rw [abs_of_nonneg (hsize _)]
    rcases hf x with h|h
    · exact h.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le hx'))
    · rwa [h]
  exact (h f hr).mono fun x hx => hg x hx

theorem uniform_field {P₀ : ℝ → StableField → Prop} (ha : 0 < a)
    (h : ∀ f : ℝ → StableField, Rate (fun x => ((f x).degree:ℝ)) a → ∀ᶠ x in atTop, P₀ x (f x)) :
    ∀ᶠ x in atTop, ∀ i : StableField, (i.degree:ℝ) ≤ exp (a*x) → P₀ x i :=
  uniform_param _ (fun _ => Nat.cast_nonneg _) ha h

theorem uniform_nat {P₀ : ℝ → ℕ → Prop} (ha : 0 < a)
    (h : ∀ f : ℝ → ℕ, Rate (fun x => (f x:ℝ)) a → ∀ᶠ x in atTop, P₀ x (f x)) :
    ∀ᶠ x in atTop, ∀ i : ℕ, (i:ℝ) ≤ exp (a*x) → P₀ x i :=
  uniform_param _ (fun _ => Nat.cast_nonneg _) ha h

macro "bounded_rate" : tactic =>
  `(tactic|
    (first | apply Rate.le | apply Rate.lt | apply Rate.subpower
     repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _
                   | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add
     all_goals (try norm_num)
     all_goals (try linarith)))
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

theorem small_prices :
    ∀ᶠ x : ℝ in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.001*x) →
      ∀ r : ℕ, (r:ℝ) ≤ exp (0.11*x) →
      let H := exp (2*x)
      let a := exp (5*x)
      let Z := exp (8*x)
      H+(shiftCost F H+(shiftCost F H+5))+1 ≤ a ∧
      F.degree*pivotPrice r a Z ≤ exp (12*x) ∧
      projPrice F r a Z ≤ exp (12*x) ∧
      (r:ℝ)*F.degree+1 ≤ a ∧
      frameCost F (F.degree*H) ≤ exp (20*x) := by
  apply uniform_field (by norm_num)
  intro F hf
  apply uniform_nat (by norm_num)
  intro r hr
  dsimp
  unfold shiftCost initialCost projPrice reducedPrice pivotPrice frameCost
  simp only [eventually_and]
  constructor
  · bounded_rate
  constructor
  · bounded_rate
  constructor
  · bounded_rate
  constructor <;> bounded_rate

theorem volume_bound :
    ∀ᶠ x : ℝ in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.001*x) →
      ∀ r : ℕ, (r:ℝ) ≤ exp (0.11*x) → ∀ k : ℕ, (k:ℝ) ≤ exp (0.11*x) →
      rayPrice F r k (exp (2*x)) (exp (4*x)) (exp (5*x)) (exp (8*x)) + exp (0.11*x)
        ≤ exp (20*x) := by
  apply uniform_field (by norm_num)
  intro F hf
  apply uniform_nat (by norm_num)
  intro r hr
  apply uniform_nat (by norm_num)
  intro k hk
  unfold rayPrice volumePrice rayInput enlargement rounding reducedPrice pivotPrice frameCost
    wordPrice unionPrice
  bounded_rate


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

theorem order_bounds :
    ∀ᶠ x : ℝ in atTop, ∀ G : StableField, (G.degree:ℝ) ≤ exp (0.001*x) →
      orderLimit G (exp (2*x)) ≤ big 0.11 x ∧
      alphLimit G (exp (12*x)+exp (2*x)) (exp (2*x)) ≤ exp (20*x) ∧
      (G.degree:ℝ)*(20*x)*128 ≤ exp (0.012*x) := by
  apply uniform_field (by norm_num)
  intro G hg
  have h1 : ∀ᶠ x in atTop,
      (2*(((G x).degree+1)*exp (2*x)+2)+1)*(2*exp 1+1) ≤ exp (3*x) := by bounded_rate
  have h2 : ∀ᶠ x in atTop, ((G x).degree:ℝ)*(3*x) ≤ exp (0.11*x) := by bounded_rate
  have h3 : ∀ᶠ x in atTop, alphLimit (G x) (exp (12*x)+exp (2*x)) (exp (2*x)) ≤ exp (20*x) := by
    unfold alphLimit
    bounded_rate
  have h4 : ∀ᶠ x in atTop, ((G x).degree:ℝ)*(20*x)*128 ≤ exp (0.012*x) := by bounded_rate
  filter_upwards [h1,h2,h3,h4] with x h1 h2 h3 h4
  refine ⟨?_,h3,h4⟩
  rw [orderLimit, ← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) h1 _).trans
    (by rw [← exp_nat_mul]; exact exp_le_exp.mpr h2)

theorem roster_bounds :
    ∀ᶠ x : ℝ in atTop, ∀ G : StableField, (G.degree:ℝ) ≤ exp (0.001*x) →
      ∀ U : Finset ℂ, (∀ u ∈ U, Limited G u (exp (2*x))) → (∀ u ∈ U, ‖u‖ = 1) →
      ((U.image (early G (exp (0.012*x)))).card:ℝ) ≤ big 0.11 x →
      Roster G U (exp (2*x)) (exp (0.012*x)) (exp (0.11*x)) (exp (12*x)) := by
  have he : ∀ᶠ x : ℝ in atTop, (exp (2*x)+1)*totalWeight ≤ big 0.11 x := by
    unfold big
    apply Rate.subpower _ (by norm_num : (0:ℝ) < 0.11)
    rate_term
  filter_upwards [order_bounds,he,eventually_ge_atTop 0] with x hx he hx' G hG U hu hv hh
  obtain ⟨h₁,h₂,h₃⟩ := hx G hG
  exact ⟨hu,hv,(exp_pos _).le,exp_pos _,(exp_pos _).le,hh,
    ⟨20*x,by positivity,h₂,h₃⟩,h₁,he⟩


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

abbrev Grouping (P U : Finset ℂ) (F : StableField) (ι : Type) [Fintype ι] [DecidableEq ι] (X : ℝ) :=
  Project.Setup P U F ι (exp (2*X)) (exp (0.11*X)) (exp (5*X)) (exp (8*X)) (exp (0.2*X))

abbrev significant (P : Finset ℂ) (S : Finset Comparison) (X : ℝ) := used P S (exp (4*X))

structure Information (P : Finset ℂ) (S : Finset Comparison) (G : StableField) (X : ℝ) : Prop where
  degree : (G.degree:ℝ) ≤ exp (0.001*X)
  sub : S ⊆ Motion.all P
  height : ∀ c ∈ S, Limited G (rotation c) (exp (2*X))
  early_bound : ((S.image (early G (exp (0.012*X)) ∘ rotation)).card:ℝ) + 1 ≤ big 0.11 X

theorem build_setup :
    ∀ᶠ x : ℝ in atTop, ∀ (P : Finset ℂ) (S : Finset Comparison) (G : StableField) (Y : ℝ),
      Information P S G x → Y ≤ exp (0.11*x) → big 9 x < P.card → ∀ l : Layout P Y,
      ∃ F, F.K ≤ G.K ∧ F.degree ≤ G.degree ∧
        Source P (significant P S x) F (exp (2*x)) (exp (4*x)) ∧
        Nonempty (Grouping P (significant P S x) F (Fin l.r) x) := by
  have ha : ∀ᶠ x : ℝ in atTop, exp (2*x)+9 ≤ exp (5*x) := by rate_bound
  have hh : ∀ᶠ x : ℝ in atTop, exp (0.11*x)*(101+exp (8*x)) ≤ exp (9*x) := by rate_bound
  filter_upwards [small_prices,roster_bounds,grows (by norm_num : (0:ℝ)<0.2) 10,
    grows (by norm_num : (0:ℝ)<5) 21,ha,hh,eventually_ge_atTop (0:ℝ)]
    with x h1 h2 h3 h4 h5 h6 hx P S G Y info hy hp l
  obtain ⟨F,hF,hd,hs⟩ := used_field info.sub (exp_pos (4*x)).le info.height (exp_pos _).le
  have hG := (Nat.cast_le.mpr hd).trans info.degree
  have hn : 0 ≤ Y := (Nat.cast_nonneg _).trans l.rank
  obtain ⟨o,ho⟩ := l.wide hn (exp_pos (8*x)).le (lt_of_le_of_lt
    (exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hy (by positivity)).trans h6)) hp)
  obtain ⟨p₀⟩ := Project.model F l.chart.β l.chart.M (exp (5*x)) (exp (8*x))
  have hr := l.rank.trans hy
  obtain ⟨h7,h8,h9,_⟩ := h1 F hG l.r hr
  have ht := h2 G info.degree _ (fun u h => used_limited info.height (exp_pos _).le h)
    (fun _ h => used_unit info.sub h) ((used_early P S G _ (exp (4*x))).trans info.early_bound)
  refine ⟨F,hF,hd,hs,⟨⟨l.chart,p₀,o,mt mem_short.mp (not_lt.mpr ho),l.k,l.small,
    l.doubling.trans hy,?_,l.cover.trans (exp_le_exp.mpr hy),
    l.upper.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hy) (Nat.cast_nonneg _)),
    G,_,_,ht,hs.height,h3,?_,?_,h4,h5,h7,?_,?_⟩⟩⟩
  · rwa [Fintype.card_fin]
  · gcongr; norm_num
  · gcongr; norm_num
  · rwa [Fintype.card_fin]
  · rwa [Fintype.card_fin]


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

def BoxReady (X : ℝ) := ∀ (P U : Finset ℂ) (F : StableField) (ι : Type)
      [Fintype ι] [DecidableEq ι] (q : Grouping P U F ι X), (F.degree:ℝ) ≤ exp (0.001*X) →
      Source P U F (exp (2*X)) (exp (4*X)) → ∀ ρ : ℝ, exp (-exp (0.11*X)) ≤ ρ →
      ρ*(P.card:ℝ)^2 ≤ q.links.card →
      ∃ Q ⊆ P, ρ*P.card ≤ Q.card ∧ Nonempty (BoxData Q F (exp (20*X)))

theorem box_ready : ∀ᶠ x : ℝ in atTop, BoxReady x := by
  filter_upwards [small_prices,volume_bound,eventually_ge_atTop (0:ℝ)] with x h1 h2 hx
  intro P U F ι _ _ q hd hs ρ hr hp
  obtain ⟨_,_,_,ht,hf⟩ := h1 F hd _ q.rank
  have hv := h2 F hd _ q.rank _ q.doubling
  refine q.box ((exp_pos _).trans_le hr) hp hs (exp_pos _).le ?_ hf ?_ ?_
  · refine ht.trans ?_
    refine le_trans ?_ (add_one_le_exp _)
    unfold reducedPrice pivotPrice
    have : 0 ≤ (Fintype.card ι:ℝ)*(Fintype.card ι+(exp (5*x) + exp (8*x))) := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  · gcongr; norm_num
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith


end Bounds
end Erdos89.Rotation

end
