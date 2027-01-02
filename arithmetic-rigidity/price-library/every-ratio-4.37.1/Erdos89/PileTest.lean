module

public import Erdos89.ThinMatches

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : ℂ → α} {Y : ℂ → β} {x y : ℂ} {a : α} {b : β}

lemma rep_mono (ha : A ⊆ D) (hb : B ⊆ E) (o : Bool) (g : Motion) :
    rep o A B g ≤ rep o D E g := by
  have h := num_mono ha hb o g
  by_cases hm : 2 ≤ num o A B g
  · simpa [rep,hm,hm.trans h] using h
  · simpa [rep,hm] using rep_nn o D E g

def Light (P U E A : Finset ℂ) (Z w H : ℝ) :=
  ∀ {C o G}, Board P U C Z w H o G →
    ∑ g ∈ G, num o A E g * num o E E g ≤ pay P C A.card/Z

def Movable (o : Bool) (U : Finset ℂ) (g : Motion) :=
  ‖g.u‖ = 1 ∧ 2 ≤ num o U U g

namespace Board
variable (v : Board P U C Z w H o G)
include v

lemma movable (hg : g ∈ G) : Movable o U g :=
  ⟨v.unit _ hg,v.band_ok.1.trans (v.start.trans (v.lo _ hg))⟩

lemma heavy_bad (ha : A ⊆ E) (he : E ⊆ U) (hp : (P.card:ℝ)/Z^4 ≤ A.card)
    (hx : ∀ a, ((bin E X a).card:ℝ) ≤ P.card/w^80)
    (hy : ∀ b, ((bin E Y b).card:ℝ) ≤ P.card/w^80)
    (hg : ∀ g ∈ G, FixedInput o E g X ∧ Forced o E E g Y) :
    work o G A E ≤ 256*pay P C A.card/Z^2 := by
  have hs := v.scale_pos; have hz := v.zp
  refine v.heavy_cs ha he hp ((sum_le_sum (fun g _ => pow_le_pow_left₀
    (rep_nn ..) (rep_mono ha (Subset.refl E) o g) 2)).trans
    ((v.nonunit_full he hx hy hg).trans ?_))
  exact div_le_div₀ (by positivity) (by gcongr; norm_num) (by positivity)
    ((v.zpow (by decide)).trans (le_self_pow₀ v.w1 (by decide)))

lemma heavy_good (ha : A ⊆ E) (he : E ⊆ U) (hp : (P.card:ℝ)/Z^4 ≤ A.card)
    (hH : w^50 ≤ H) (hL : Lists E P.card w L₀)
    (hg : ∀ g ∈ G, ∃ J ∈ L₀, Captures o E J g) :
    work o G A E ≤ 256*pay P C A.card/Z^2 := by
  have hs := v.scale_pos; have hz := v.zp
  refine v.heavy_cs ha he hp ((sum_le_sum (fun g _ => pow_le_pow_left₀
    (rep_nn ..) ((rep_le ..).trans (num_mono ha (Subset.refl E) o g)) 2)).trans
    ((v.all_lists he hH hL hg).trans ?_))
  exact div_le_div₀ (by positivity) (by gcongr; norm_num) (by positivity)
    ((v.zpow (by decide)).trans (le_self_pow₀ v.w1 (by decide)))

lemma replace_rep (ha : A ⊆ E) (he : E ⊆ U) :
    ∑ g ∈ G, num o A E g * num o E E g ≤ work o G A E + 2 * ∑ g ∈ G, num o U U g := by
  unfold work
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  have h := num_mono he he o g
  by_cases hm : 2 ≤ num o E E g
  · calc
      _ ≤ (rep o A E g + 2) * num o E E g :=
        mul_le_mul_of_nonneg_right (num_le_rep ..) (num_nn ..)
      _ ≤ _ := by rw [add_mul,show rep o E E g = num o E E g by simp [rep,hm]]; gcongr
  · have hh := (num_mono ha (Subset.refl E) o g).trans (le_of_not_ge hm)
    exact (mul_le_mul hh h (num_nn ..) (by norm_num)).trans
      (le_add_of_nonneg_left (mul_nonneg (rep_nn ..) (rep_nn ..)))

lemma cases_bound {δ : Type*} {I : Finset δ} (q : Motion → δ → Prop)
    (h : ∀ g ∈ G, ∃ i ∈ I, q g i)
    (h' : ∀ i ∈ I, ∀ {G' : Finset Motion}, Board P U C Z w H o G' →
      (∀ g ∈ G', q g i) → work o G' A E ≤ 256*pay P C A.card/Z^2) :
    work o G A E ≤ I.card * (256*pay P C A.card/Z^2) := by
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_cover q (fun _ => mul_nonneg (rep_nn ..) (rep_nn ..)) h).trans
    (sum_le_sum fun i hi => ?_)
  exact h' i hi (v.subset (filter_subset _ _)) fun g hg => (mem_filter.mp hg).2

end Board
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

namespace Board
variable (v : Board P U C Z w H o G)
include v

lemma split_work (q q' : Motion → Prop) (h : ∀ g ∈ G, q g ∨ q' g) {u t : ℝ}
    (hq : ∀ {D}, Board P U C Z w H o D → (∀ g ∈ D, q g) → work o D A E ≤ u)
    (hq' : ∀ {D}, Board P U C Z w H o D → (∀ g ∈ D, q' g) → work o D A E ≤ t) :
    work o G A E ≤ u+t := by
  unfold work
  rw [← sum_filter_add_sum_filter_not G q]
  exact add_le_add (hq (v.subset (filter_subset _ _)) fun _ hg => (mem_filter.mp hg).2)
    (hq' (v.subset (filter_subset _ _)) fun g hg =>
      (h g (mem_filter.mp hg).1).resolve_left (mem_filter.mp hg).2)

lemma cheap (ha : A ⊆ E) (he : E ⊆ U) (hH : P.card*Z^2 ≤ A.card*H)
    (h : work o G A E ≤ (Z/512)*(256*pay P C A.card/Z^2)) :
    ∑ g ∈ G, num o A E g * num o E E g ≤ pay P C A.card/Z := by
  have hz := v.zp; have hh := v.hp; have hs := v.scale_pos
  have hC := v.cp; have hl := v.lpos
  have hq : Local.scale P C * Z^2 ≤ pay P C A.card * H := by
    rw [← pay_id]
    unfold pay
    rw [mul_assoc,mul_assoc (C*L P.card*(P.card:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left hH (by positivity)
  have hu := (le_div_iff₀ hh).mpr v.singletons
  refine (v.replace_rep ha he).trans ((add_le_add h
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))).trans ?_)
  have he' : 2*(128*Local.scale P C/H) ≤ pay P C A.card/(2*Z) := by
    field_simp
    have he := mul_le_mul_of_nonneg_left (show 512*Z ≤ Z^2 by nlinarith [v.base]) hs.le
    linarith
  refine (add_le_add le_rfl he').trans ?_
  exact le_of_eq (by field_simp; ring)

lemma small_total {δ : Type*} {I : Finset δ} (q : Motion → δ → Prop)
    (h : ∀ g ∈ G, ∃ i ∈ I, q g i) (hi : (I.card:ℝ) ≤ Z/1024)
    (h' : ∀ i ∈ I, ∀ {G' : Finset Motion}, Board P U C Z w H o G' →
      (∀ g ∈ G', q g i) → work o G' A E ≤ 256*pay P C A.card/Z^2) :
    work o G A E ≤ (Z/1024)*(256*pay P C A.card/Z^2) := by
  have := v.pay_nn (Nat.cast_nonneg A.card)
  exact (v.cases_bound q h h').trans (mul_le_mul_of_nonneg_right hi (by positivity))


end Board
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {X Y : ℂ → Space F} {Good : Moves F → Prop}
    {q : Motion → Prop}

def Exceptions (o : Bool) (E : Finset ℂ) (N Z w : ℝ) (q : Motion → Prop) : Prop :=
  ∃ (δ : Type) (_ : Fintype δ) (V : δ → Type) (S T : ∀ i, ℂ → V i),
    (Fintype.card δ:ℝ) ≤ Z/1024 ∧
    (∀ i a, ((bin E (S i) a).card:ℝ) ≤ N/w^80) ∧
    (∀ i a, ((bin E (T i) a).card:ℝ) ≤ N/w^80) ∧
    ∀ g, q g → ∃ i, FixedInput o E g (S i) ∧ Forced o E E g (T i)

lemma Exceptions.bound (hq : Exceptions o E P.card Z w q)
    (v : Board P U C Z w H o G) (ha : A ⊆ E) (he : E ⊆ U)
    (hp : (P.card:ℝ) ≤ A.card*w^210)
    (hg : ∀ g ∈ G, q g) :
    work o G A E ≤ Z/1024 * (256*pay P C A.card/Z^2) := by
  obtain ⟨δ,inst,V,S,T,hi,hS,hT,h⟩ := hq
  refine v.small_total (I:=univ)
    (fun g i => FixedInput o E g (S i) ∧ Forced o E E g (T i)) ?_
    (by simpa using hi) ?_
  · simpa only [mem_univ,true_and] using fun g h' => h g (hg g h')
  · intro i _ G' v' h'
    exact v'.nonunit_pair ha he hp (hS i) (hT i) h'

lemma RestrictedCover.estimate (h : RestrictedCover E X Y P.card r (Z^200) w Good)
    (v : Board P U C Z w H o G) (ha : A ⊆ E) (he : E ⊆ U)
    (hZ : 2048 ≤ Z) (hr : 0 < r) (hH : r*Z^200 ≤ H) (hw : w^50 ≤ H)
    (hp : (P.card:ℝ)/Z^4 ≤ A.card)
    (hs : ((A.image X).card:ℝ) ≤ r*Z^10)
    (hg : ∀ g ∈ G, ∃ ρ : Moves F, Good ρ ∧ Aligns o E E X Y g (ρ • ·)) :
    work o G A E ≤ Z/1024 * (256*pay P C A.card/Z^2) := by
  obtain ⟨L₀,hL,hh⟩ := h
  let u := fun g => ∃ J ∈ L₀, Captures o E J g
  let t := fun g => ∃ σ, Aligns o A E X Y g σ ∧
    ((relation E X Y σ).card:ℝ) ≤ (P.card:ℝ)^2/(r*Z^200)
  have hov (g) (h' : g ∈ G) : u g ∨ t g := by
    obtain ⟨ρ,hρ,heq⟩ := hg g h'
    rcases le_total ((P.card:ℝ)^2/(r*Z^200)) ((fit E X Y ρ univ).card:ℝ) with hm|hm
    · obtain ⟨J,hJ,hsub⟩ := hh ρ hρ hm
      left; refine ⟨J,hJ,fun x hx => hsub ?_⟩
      rw [fit_all,compatible_empty]
      exact ⟨mem_product.mpr (mem_filter.mp hx),(heq x hx).symm⟩
    right; refine ⟨(ρ • ·),fun x hx => heq x (mem_filter.mpr
      ⟨ha (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩),?_⟩
    rw [fit_all] at hm
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hm
    exact fun _ h' => compatible_empty.mpr (mem_filter.mp h')
  have h1 : 2 ≤ Z/1024 := by linarith [hZ]
  have := v.pay_nn (Nat.cast_nonneg A.card)
  refine (v.split_work u t hov (fun v' h' => v'.heavy_good ha he hp hw hL h')
    fun v' h' => v'.low_work ha he hr hH hp hs h').trans ?_
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {X Y : ℂ → Space F} {Good : Moves F → Prop}
    {q : Motion → Prop}

def Lifted (o : Bool) (U E : Finset ℂ) (X : ℂ → Space F) (N r Z w : ℝ) : Prop :=
  ∃ (Y : ℂ → Space F) (Good : Moves F → Prop) (q : Motion → Prop),
    RestrictedCover E X Y N r (Z^200) w Good ∧ Exceptions o E N Z w q ∧
    ∀ g, Movable o U g → q g ∨ ∃ ρ : Moves F, Good ρ ∧ Aligns o E E X Y g (ρ • ·)

lemma split_price (p z : ℝ) : z/1024*p + z/1024*p = z/512*p := by ring

theorem pile_light (he : E ⊆ U) (hZ : 2048 ≤ Z) (hr : 0 < r)
    (hH : r*Z^200 ≤ H) (hw : w^50 ≤ H)
    (hp : (P.card:ℝ)/Z^4 ≤ (pile E X (P.card/r) Z).card)
    (h : ∀ o, Lifted o U E X P.card r Z w) :
    Light P U E (pile E X (P.card/r) Z) Z w H := by
  intro C o G v
  let A := pile E X (P.card/r) Z
  have ha : A ⊆ E := filter_subset .. 
  have hz := v.zp
  have hv : P.card*Z^2 ≤ A.card*H := by
    calc
      _ = ((P.card:ℝ)/Z^4)*Z^6 := by field_simp
      _ ≤ (A.card:ℝ)*H := mul_le_mul hp ((v.zpow (by decide)).trans
        ((le_self_pow₀ v.w1 (by decide)).trans hw)) (by positivity) (Nat.cast_nonneg _)
  have hp' : (P.card:ℝ) ≤ A.card*w^210 :=
    ((div_le_iff₀ (by positivity : 0 < Z^4)).mp hp).trans
      (mul_le_mul_of_nonneg_left ((v.zpow (by decide)).trans
        (le_self_pow₀ v.w1 (by decide))) (Nat.cast_nonneg _))
  have hs := pile_card hr hz v.np (v.size he) X
  obtain ⟨Y,Good,q,hcov,hex,hg⟩ := h o
  apply v.cheap ha he hv
  rw [← split_price]
  exact v.split_work q _ (fun g hg' => hg g (v.movable hg'))
    (fun v' hq => hex.bound v' ha he hp' hq)
    (fun v' hq => hcov.estimate v' ha he hZ hr hH hw hp hs hq)

variable {τ : Type*} [Fintype τ] {S : τ → ℂ → Space F}

def Routes (o : Bool) (U E A : Finset ℂ) (S : τ → ℂ → Space F) (N Z w : ℝ) : Prop :=
  ∃ q, Exceptions o E N Z w q ∧
    ∀ g, Movable o U g →
      (q g ∧ N ≤ A.card*w^210) ∨ ∃ i, Forced o A E g (S i)

theorem bin_light (he : E ⊆ U) (ha : A ⊆ E)
    (hH : P.card*Z^2 ≤ A.card*H) (hi : (Fintype.card τ:ℝ) ≤ Z/1024)
    (hb : ∀ i a, ((bin E (S i) a).card:ℝ) ≤ A.card)
    (hp : ∀ i, ((pile E (S i) A.card Z).card:ℝ) ≤ P.card/Z^4)
    (h : ∀ o, Routes o U E A S P.card Z w) :
    Light P U E A Z w H := by
  intro C o G v
  obtain ⟨q,hex,hg⟩ := h o
  apply v.cheap ha he hH
  rw [← split_price]
  apply v.split_work (fun g => q g ∧ (P.card:ℝ) ≤ A.card*w^210)
    (fun g => ∃ i, Forced o A E g (S i)) (fun g hg' => hg g (v.movable hg'))
  · intro D v' hq
    rcases D.eq_empty_or_nonempty with h0|⟨g,hg⟩
    · have := v.pay_nn (Nat.cast_nonneg A.card); have := v.zp
      simp only [work,h0,sum_empty]; positivity
    exact hex.bound v' ha he (hq _ hg).2 (fun g h' => (hq g h').1)
  · intro D v' hq
    apply v'.small_total (I:=univ) (fun g i => Forced o A E g (S i))
    · simpa only [mem_univ,true_and] using hq
    · simpa using hi
    · exact fun i _ {_} v'' hh => v''.small_forced ha he (hb i) (hp i) hh
end Erdos89.Classes

end
