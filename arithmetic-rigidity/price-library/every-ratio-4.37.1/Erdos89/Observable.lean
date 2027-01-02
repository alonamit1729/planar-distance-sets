module

public import Erdos89.Recondition

@[expose] public section

/-!
# Observing a new row through a detectable prefix
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}


variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

def cutoff (q : ℝ) (N : ℕ) := exp (-4*q)*N

theorem Large.cutoff_gt (h : Large N q C) : 1 < cutoff q N := by
  rw [cutoff,h.card,← exp_add,one_lt_exp_iff]
  linarith [h.ge,h.big]

theorem Large.cutoff_small (h : Large N q C) (hs : N ≤ 2*S.card) :
    cutoff q N ≤ S.card := by
  have hs' : (N:ℝ) ≤ 2*S.card := by exact_mod_cast hs
  have ht : 2*exp (-4*q) ≤ 1 := by rw [← exp_zero];cap_bound;linarith [h.size]
  unfold cutoff
  linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg N : (0:ℝ) ≤ _)]

theorem Large.product (h : Large N q C) (hs : cutoff q N ≤ S.card)
    (hu : cutoff q N ≤ U.card) :
    exp (-11*q)*N^2 < ((S ×ˢ U).card:ℝ) := by
  rw [card_product,Nat.cast_mul]
  apply lt_of_lt_of_le _ (mul_le_mul hs hu (zero_le_one.trans h.cutoff_gt.le)
    (Nat.cast_nonneg _))
  rw [← sq,cutoff,mul_pow,← Real.exp_nat_mul]
  apply mul_lt_mul_of_pos_right _ (by exact pow_pos (Nat.cast_pos.mpr h.pos) _)
  rw [exp_lt_exp];push_cast;linarith [h.size]

theorem Supply.observer (hs : Supply S G (expense q P) v) (h : Regime P q C)
    (hv : Limit P q v) (hp : S ⊆ P) (hu : U ⊆ S) (hh : cutoff q P.card ≤ U.card) :
    ∃ g, G g ∧ Visible P U q g := by
  by_contra! hn
  apply (h.product hh hh).not_ge
  apply hs.small h hp hv h.limit_toll (product_subset_product hu hu)
  intro R hr ht
  apply h.rare (hr.trans (comparisons_mono (offDiag_mono hp) _))
  intro z hz
  obtain ⟨h₁,h₂,hg⟩ := ht z hz
  exact ⟨mem_product.mpr ⟨(mem_product.mp h₁).2,(mem_product.mp h₂).2⟩,hn _ hg⟩

theorem Visible.domain_probe (h : Visible P U q g) (hg : G g) (hu : U ⊆ S) :
    Probe P S G q (domain U g) := by
  have hl : matchesOf (U ×ˢ U) g ⊆ matchesOf (domain U g ×ˢ S) g := by
    intro t ht
    obtain ⟨ht,he⟩ := mem_matchesOf.mp ht
    obtain ⟨hx,hy⟩ := mem_product.mp ht
    exact mem_matchesOf.mpr ⟨mem_product.mpr ⟨mem_domain.mpr ⟨hx,he.symm ▸ hy⟩,hu hy⟩,he⟩
  rw [Visible,← pop_full U] at h
  exact Or.inr ⟨g,hg,h.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card hl)) (exp_pos _).le)⟩

theorem osc_residual (hp : U ⊆ P) (f : ι → ℂ) (g : Motion) (i : ι) :
    osc a (domain U g) (residual a g i f) ≤ (1+‖(a i).slope g‖) * osc a U f := by
  have hn := osc_nonneg a U f
  have hm (x) (hx : x ∈ domain U g) : (x,g.act x) ∈ matchesOf (P ×ˢ P) g := by
    obtain ⟨hx,hy⟩ := mem_domain.mp hx
    exact mem_matchesOf.mpr ⟨mem_product.mpr ⟨hp hx,hp hy⟩,rfl⟩
  apply osc_le (by positivity)
  intro x hx y hy
  have he := along_residual (f:=f) (a:=a) (i:=i) (hm _ hx) (hm _ hy)
  obtain ⟨hx,hx'⟩ := mem_domain.mp hx
  obtain ⟨hy,hy'⟩ := mem_domain.mp hy
  rw [he,add_mul,one_mul]
  exact norm_sub_le_of_le (le_osc _ _ hx' hy') ((norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (le_osc _ _ hx hy) (norm_nonneg _)))

theorem State.observe (hs : State a I q S G v) (h : Large N q C)
    (hg : G g) (hu : U ⊆ S) (hv : Visible P U q g)
    (hf : f ∈ rows (insert i I)) :
    osc a S (residual a g i f) ≤ exp (2*level q 14)*osc a U f := by
  have hh := hs.detect _ ((filter_subset _ _).trans hu)
    (hv.domain_probe hg hu) _ (rows_residual (g:=g) (a:=a) hf)
  apply (hh.trans (mul_le_mul_of_nonneg_left
    (osc_residual (hu.trans hs.family.sub) _ _ _) (exp_pos _).le)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (osc_nonneg ..)
  have ht : Cap ‖(a i).slope g‖ (level q 1) :=
    ⟨norm_nonneg _,((hs.family.band _ hg i).relax h).1⟩
  unfold detection
  cap_bound
  rw [max_eq_right (level_pos ..).le]
  linarith [h.size,h.level_ge (show (1:ℝ) ≤ 1 by norm_num),
    h.step (show (1:ℝ)+1 ≤ 14 by norm_num)]


theorem State.independent (hs : State a I q S G v) (h : Regime P q C)
    (hv : Limit P q v) (hu : U ⊆ S) (hh : cutoff q P.card ≤ U.card) (i : ι) :
    Faithful a U (insert i I) := by
  obtain ⟨g,hg,hg'⟩ := hs.supply.observer h hv hs.family.sub hu hh
  have hp : 1 < U.card := by exact_mod_cast (h.cutoff_gt.trans_le hh)
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hp
  intro b hb he
  have ht := hs.observe h.toLarge hg hu hg' hb
  rw [he,mul_zero] at ht
  have hr := hs.faithful _ (rows_residual (a:=a) (g:=g) hb)
    (ht.antisymm (osc_nonneg ..))
  have hu' (j) (hj : j ≠ i) : b j = 0 := by
    have hn : (a j).slope g ≠ (a i).slope g := fun e => hj (hs.family.sep _ hg e)
    have hj' := congrFun hr j
    simp only [residual,moved,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hj'
    rw [mul_comm _ (b j),← mul_sub] at hj'
    exact (mul_eq_zero.mp hj').resolve_right (sub_ne_zero.mpr hn)
  have hv' : b = Pi.single i (b i) := by
    ext1 j
    by_cases hj : j = i
    · subst j; simp
    rw [hu' _ hj,Pi.single_eq_of_ne hj]
  have hz := (le_osc a b hx hy).trans he.le
  have h₀ := norm_le_zero_iff.mp hz
  conv_lhs at h₀ => rw [hv']
  simp only [along,single_dotProduct,← mul_sub] at h₀
  have hi := (mul_eq_zero.mp h₀).resolve_right
    (sub_ne_zero.mpr fun h' => hxy ((a i).inj (hs.family.sub (hu hx)) (hs.family.sub (hu hy)) h'))
  exact funext fun j => by by_cases hj : j = i;exact hj.symm ▸ hi;exact hu' j hj

end Erdos89.Scale
