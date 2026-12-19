import Mathlib
import ArithmeticRigidity.PartII.NormKneserAux

/-!
# Part II, Section 3: local norm types, the measure, and the norm Kneser inequality

Formalization of `\section{Local norm types, the measure, and the norm Kneser inequality}`
(label `ds:sec:NK`) of `hexagon/part2.tex`.

## Model

The paper works with Haar measure on the profinite rings `Λ` (local factors), `G = ∏ Λ_i`, and
with the measure `ν` on `∏ ℤ_{p_i}`. All sets that occur are compact open subsets `X` of `G` (finite
unions of cosets of `∏ p_i^{k_i} Λ_i`) and their images `N(X)`, which are compact. We use the
level-by-level description:

* a compact open `X ⊂ G` is a finite subset of `Lam L k = ∏ Λ_i / p_i^{k_i}`; its Haar measure is
  `haarL L k X = #X / #(Lam L k)`;
* `Λ / p^K = (ℤ/p^K)²`, with the norm `xy` (split) or `a² + t·ab + n·b²` (inert, ramified;
  `Λ = ℤ_p[θ]`, `θ² = tθ - n`, `t, n ∈ ℤ`), see `LocalFactor`, `LocalFactor.Valid`;
* the measure of the compact set `N(X)` is the infimum over finer levels of the weight of its
  image, `nuNorm L k X`; one class modulo `p^K` has `ν`-weight `1 / (λ(N(Λ)) p^K)`, with
  `λ(N(Λ)) = 1, p/(p+1), 1/2` (`LocalFactor.density`).

No measure theory on `ℤ_p` is used; the statements are equivalent to those of the paper because
`N(X)` is compact. The abstract finite object is `NormFactor` (a finite abelian group, a map `N`,
weights), with the two properties `TwoSet` (Lemma `ds:lem:L`) and `OneSet` (Theorem `ds:thm:NK`).

## Statements (paper label → Lean name)

* `ds:lem:local` → `lem_local_a_split`, `lem_local_a`, `lem_local_b` (= `fibre_bound`),
  `lem_local_c`, `lem_local_b_consequence` (all proved; the counting of solutions of quadratic
  congruences modulo `p^K` is in `NormKneserAux.lean`), `lem_local_b_pushforward` (proved by the
  squeeze `LocalFactor.card_mul_le_preimage`).
* `ds:lem:L` → `LocalFactor.lem_L`; the split case is proved in full (`split_card`, for any finite
  ring whose divisibility is total), the inert and ramified cases from `lem_local_b`.
* `ds:thm:NK` → `thm_NK_level` (every level), `thm_NK` (with `ν` as an infimum); the induction is
  `NormFactor.layerCake`, `NormFactor.OneSet.prod`, `NormFactor.oneSet_pi` (proved).
* `ds:cor:NK` → `cor_NK` (local form).
* `ds:prop:equality` → here `prop_equality_a`, `prop_equality_c_gauss`,
  `prop_equality_c_sqrt_neg_two` (proved); in `Equality.lean` (all proved) `prop_equality_a_ideal`,
  `prop_equality_b_mp`, `prop_equality_b`, `prop_equality_b_normClosed`, `prop_equality_b_ideal`
  (distinct primes), `prop_equality_c_inert`, `prop_equality_c_ramified_odd`,
  `prop_equality_c_example`.
* `ds:lem:Linf` → `lem_Linf_of_BM` (proved from `BrunnMinkowskiPlane`, the Brunn–Minkowski
  inequality for compact sets in the plane, which is not in Mathlib), `lem_Linf` (its only gap is
  `BrunnMinkowskiPlane`), `lem_Linf_second`, `lem_Linf_min`.
* `ds:thm:NKinf` → `thm_NKinf_level`, `thm_NKinf` (proved from `lem_Linf`).

## ISSUES

No statement of Section 3 was found to be false. Points where the text had to be made precise, or
where the proof in the paper needs a word more:

1. `ds:prop:equality`(b), last sentence, is formalized with the hypothesis that the primes are
   pairwise distinct, as in the paper (Remark `ds:rem:repeated`: false without it).
2. `ds:prop:equality`(b), proof: "`H = N⁻¹(N(H))`, since both sets are compact open". That
   `N⁻¹(N(H))` is open is not automatic for a closed set; it holds because, the factors being
   domains, `N⁻¹(N(H))` is the union of the open subgroups `uH` over the tuples `u` of units of
   norm one. The statement is unaffected (`NormClosed`).
3. "Ideal" of `G = ∏ Λ_i` is formalized as: subgroup stable under the idempotents of the factors
   and under a `ℤ_{p_i}`-algebra generator of each factor (`IsIdeal`). "Generated as a
   `ℤ_p`-algebra by units of norm 1" is formalized as: some `a + bθ` of norm 1 has `b` a unit
   (`LocalFactor.GenByNormOne`); the two are equivalent for a free algebra of rank 2.
4. The local factors are parametrised by integers `t, n` (every quadratic extension of `ℚ_p` has
   an integral generator with integer minimal polynomial). "Ramified" is: some shift of
   `x² - tx + n` is Eisenstein at `p`.
5. `ds:lem:local`(a) is stated as `λ(N(Λ)) p^K ≤ #(N(Λ) mod p^K) ≤ λ(N(Λ)) p^K + 2`, and (b) as the
   bound `p^K / λ(N(Λ))` for the fibres of the norm modulo `p^K`; both were checked numerically for
   small `p, K` (inert, ramified, including `p = 2`), as were `lem_local_c` and the example in (c).
6. The proof of the split case of `ds:lem:L` given here does not rescale by `p^j`: it picks a
   difference of first coordinates that divides all the others and counts with the kernel and
   image of multiplication by it. The mathematics is the paper's.
7. `ds:cor:NK` is stated for the product of the local factors at the primes dividing `m`. The
   identification of `𝒪/m` with this product (Chinese remainder theorem; at a split prime a choice
   of a root of the minimal polynomial) is not done here.
-/

open Finset

namespace ArithmeticRigidity.PartII.NormKneser

noncomputable section

structure NormFactor where
  Λ : Type
  T : Type
  [instGroup : AddCommGroup Λ]
  [instFintypeΛ : Fintype Λ]
  [instDecEqΛ : DecidableEq Λ]
  [instFintypeT : Fintype T]
  [instDecEqT : DecidableEq T]
  N : Λ → T
  w : T → ℝ
  w_nonneg : ∀ s, 0 ≤ w s

attribute [instance] NormFactor.instGroup NormFactor.instFintypeΛ NormFactor.instDecEqΛ
  NormFactor.instFintypeT NormFactor.instDecEqT

namespace NormFactor

variable (F : NormFactor)

def haar (X : Finset F.Λ) : ℝ := (X.card : ℝ) / Fintype.card F.Λ

def nu (E : Finset F.T) : ℝ := ∑ s ∈ E, F.w s

def normDiff (X Y : Finset F.Λ) : Finset F.T := (X ×ˢ Y).image fun z => F.N (z.1 - z.2)

def TwoSet : Prop :=
  ∀ X Y : Finset F.Λ, X.Nonempty → Y.Nonempty → min (F.haar X) (F.haar Y) ≤ F.nu (F.normDiff X Y)

def OneSet : Prop := ∀ X : Finset F.Λ, X.Nonempty → F.haar X ≤ F.nu (F.normDiff X X)

variable {F}

theorem TwoSet.oneSet (h : F.TwoSet) : F.OneSet := fun X hX => by
  simpa using h X X hX hX

theorem haar_nonneg (X : Finset F.Λ) : 0 ≤ F.haar X := by unfold haar; positivity

theorem haar_le_one (X : Finset F.Λ) : F.haar X ≤ 1 := by
  unfold haar
  have h : (0 : ℝ) < Fintype.card F.Λ := by exact_mod_cast Fintype.card_pos
  rw [div_le_one h]
  exact_mod_cast Finset.card_le_univ X

theorem nu_nonneg (E : Finset F.T) : 0 ≤ F.nu E := Finset.sum_nonneg fun s _ => F.w_nonneg s

theorem nu_mono {E E' : Finset F.T} (h : E ⊆ E') : F.nu E ≤ F.nu E' :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun s _ _ => F.w_nonneg s

theorem mem_normDiff {X Y : Finset F.Λ} {t : F.T} :
    t ∈ F.normDiff X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, F.N (x - y) = t := by
  simp only [normDiff, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, h⟩; exact ⟨x, hx, y, hy, h⟩
  · rintro ⟨x, hx, y, hy, h⟩; exact ⟨x, y, ⟨hx, hy⟩, h⟩

/-- Finite layer-cake form of the induction step. -/
theorem layerCake (hF : F.OneSet) : ∀ (m : ℕ) (g : F.Λ → ℝ) (h : F.T → ℝ),
    (univ.filter fun a => g a ≠ 0).card ≤ m → (∀ a, 0 ≤ g a) → (∀ s, 0 ≤ h s) →
    (∀ a a', min (g a) (g a') ≤ h (F.N (a - a'))) →
    (∑ a, g a) / Fintype.card F.Λ ≤ ∑ s, F.w s * h s := by
  intro m
  induction m with
  | zero =>
    intro g h hm hg hh _
    have h0 : ∀ a, g a = 0 := by
      intro a
      by_contra hne
      have : a ∈ univ.filter fun a => g a ≠ 0 := by simp [hne]
      have := Finset.card_pos.mpr ⟨a, this⟩
      omega
    simp only [h0, sum_const_zero, zero_div]
    exact Finset.sum_nonneg fun s _ => mul_nonneg (F.w_nonneg s) (hh s)
  | succ m ih =>
    intro g h hm hg hh hgh
    set A := univ.filter fun a => g a ≠ 0 with hA
    by_cases hAe : A = ∅
    · have h0 : ∀ a, g a = 0 := by
        intro a
        by_contra hne
        have : a ∈ A := by simp [hA, hne]
        simp [hAe] at this
      simp only [h0, sum_const_zero, zero_div]
      exact Finset.sum_nonneg fun s _ => mul_nonneg (F.w_nonneg s) (hh s)
    · have hAne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hAe
      obtain ⟨a0, ha0, hmin⟩ := A.exists_min_image g hAne
      set τ := g a0 with hτ
      have hτpos : 0 < τ := by
        have : g a0 ≠ 0 := by simpa [hA] using ha0
        exact lt_of_le_of_ne (hg a0) (Ne.symm this)
      have hgA : ∀ a, a ∉ A → g a = 0 := by
        intro a ha
        by_contra hne
        exact ha (by simp [hA, hne])
      set E := F.normDiff A A with hE
      set g' : F.Λ → ℝ := fun a => g a - (if a ∈ A then τ else 0) with hg'
      set h' : F.T → ℝ := fun s => h s - (if s ∈ E then τ else 0) with hh'
      have hg'0 : ∀ a, 0 ≤ g' a := by
        intro a
        by_cases ha : a ∈ A
        · simp only [hg', ha, ite_true]; linarith [hmin a ha]
        · simp only [hg', ha, ite_false]; linarith [hg a]
      have hEτ : ∀ s ∈ E, τ ≤ h s := by
        intro s hs
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_normDiff.mp hs
        exact le_trans (le_min (hmin x hx) (hmin y hy)) (hgh x y)
      have hh'0 : ∀ s, 0 ≤ h' s := by
        intro s
        by_cases hs : s ∈ E
        · simp only [hh', hs, ite_true]; linarith [hEτ s hs]
        · simp only [hh', hs, ite_false]; linarith [hh s]
      have hgh' : ∀ a a', min (g' a) (g' a') ≤ h' (F.N (a - a')) := by
        intro a a'
        by_cases ha : a ∈ A
        · by_cases ha' : a' ∈ A
          · have hs : F.N (a - a') ∈ E := mem_normDiff.mpr ⟨a, ha, a', ha', rfl⟩
            simp only [hg', hh', ha, ha', hs, ite_true]
            rw [min_sub_sub_right]
            linarith [hgh a a']
          · have : g' a' = 0 := by simp [hg', ha', hgA a' ha']
            rw [this]
            exact le_trans (min_le_right _ _) (hh'0 _)
        · have : g' a = 0 := by simp [hg', ha, hgA a ha]
          rw [this]
          exact le_trans (min_le_left _ _) (hh'0 _)
      have hsupp : (univ.filter fun a => g' a ≠ 0).card ≤ m := by
        have hsub : (univ.filter fun a => g' a ≠ 0) ⊆ A.erase a0 := by
          intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha
          have haA : a ∈ A := by
            by_contra hna
            exact ha (by simp [hg', hna, hgA a hna])
          refine mem_erase.mpr ⟨?_, haA⟩
          rintro rfl
          exact ha (by simp [hg', haA, hτ])
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem ha0] at this
        omega
      have ih' := ih g' h' hsupp hg'0 hh'0 hgh'
      have hsum1 : ∑ a, g' a = ∑ a, g a - τ * A.card := by
        simp only [hg', Finset.sum_sub_distrib, Finset.sum_ite_mem, univ_inter, sum_const,
          nsmul_eq_mul]
        ring
      have hsum2 : ∑ s, F.w s * h' s = ∑ s, F.w s * h s - τ * F.nu E := by
        simp only [hh', mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_mem,
          univ_inter, nu]
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun s _ => mul_comm _ _
      have hone := hF A hAne
      unfold haar at hone
      rw [hsum1, hsum2] at ih'
      have hc : (0 : ℝ) < Fintype.card F.Λ := by exact_mod_cast Fintype.card_pos
      have : τ * (A.card / Fintype.card F.Λ) ≤ τ * F.nu E :=
        mul_le_mul_of_nonneg_left hone hτpos.le
      rw [sub_div] at ih'
      have e1 : τ * (A.card : ℝ) / Fintype.card F.Λ = τ * (A.card / Fintype.card F.Λ) := by ring
      linarith

/-- The product of two norm factors. -/
def prod (F G : NormFactor) : NormFactor where
  Λ := F.Λ × G.Λ
  T := F.T × G.T
  N z := (F.N z.1, G.N z.2)
  w s := F.w s.1 * G.w s.2
  w_nonneg s := mul_nonneg (F.w_nonneg _) (G.w_nonneg _)

theorem OneSet.prod {G : NormFactor} (hF : F.OneSet) (hG : G.TwoSet) : (F.prod G).OneSet := by
  classical
  intro X hX
  change Finset (F.Λ × G.Λ) at X
  set E : Finset (F.T × G.T) := (F.prod G).normDiff X X with hE
  let Xf : F.Λ → Finset G.Λ := fun a => univ.filter fun y => ((a, y) : F.Λ × G.Λ) ∈ X
  let Ef : F.T → Finset G.T := fun s => univ.filter fun t => ((s, t) : F.T × G.T) ∈ E
  have hgh : ∀ a a', min (G.haar (Xf a)) (G.haar (Xf a')) ≤ G.nu (Ef (F.N (a - a'))) := by
    intro a a'
    by_cases h1 : (Xf a).Nonempty
    · by_cases h2 : (Xf a').Nonempty
      · refine le_trans (hG _ _ h1 h2) (nu_mono ?_)
        intro t ht
        obtain ⟨y, hy, y', hy', rfl⟩ := mem_normDiff.mp ht
        simp only [Xf, mem_filter, mem_univ, true_and] at hy hy'
        simp only [Ef, mem_filter, mem_univ, true_and, hE]
        exact mem_normDiff.mpr ⟨(a, y), hy, (a', y'), hy', rfl⟩
      · rw [not_nonempty_iff_eq_empty] at h2
        rw [h2]
        refine le_trans (min_le_right _ _) ?_
        simpa [haar] using nu_nonneg _
    · rw [not_nonempty_iff_eq_empty] at h1
      rw [h1]
      refine le_trans (min_le_left _ _) ?_
      simpa [haar] using nu_nonneg _
  have key := layerCake hF _ (fun a => G.haar (Xf a)) (fun s => G.nu (Ef s)) le_rfl
    (fun a => haar_nonneg _) (fun s => nu_nonneg _) hgh
  have hcard : (X.card : ℝ) = ∑ a, ((Xf a).card : ℝ) := by
    have : X.card = ∑ a, (Xf a).card := by
      have h0 : X.card = ∑ z : F.Λ × G.Λ, if z ∈ X then 1 else 0 := by
        rw [Finset.sum_ite_mem, univ_inter]; simp
      rw [h0, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact (Finset.card_filter _ _).symm
    exact_mod_cast this
  have hnu : (F.prod G).nu E = ∑ s, F.w s * G.nu (Ef s) := by
    have : (F.prod G).nu E = ∑ e : F.T × G.T, if e ∈ E then F.w e.1 * G.w e.2 else 0 := by
      rw [Finset.sum_ite_mem, univ_inter]; rfl
    rw [this, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [nu, Ef, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  rw [hnu]
  refine le_trans (le_of_eq ?_) key
  have hprod : (Fintype.card (F.prod G).Λ : ℝ) = Fintype.card F.Λ * Fintype.card G.Λ := by
    have : Fintype.card (F.prod G).Λ = Fintype.card F.Λ * Fintype.card G.Λ := Fintype.card_prod _ _
    exact_mod_cast this
  simp only [haar]
  rw [hprod]
  change (X.card : ℝ) / (↑(Fintype.card F.Λ) * ↑(Fintype.card G.Λ)) = _
  rw [hcard, ← Finset.sum_div]
  have hc : (0 : ℝ) < Fintype.card F.Λ := by exact_mod_cast Fintype.card_pos
  have hc' : (0 : ℝ) < Fintype.card G.Λ := by exact_mod_cast Fintype.card_pos
  field_simp

end NormFactor

/-! ## Finite chain rings and the split case of Lemma `ds:lem:L` -/

section Chain

variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R]

theorem card_fibre_mul (d z0 : R) :
    (univ.filter fun z : R => d * z = d * z0).card = (univ.filter fun z : R => d * z = 0).card := by
  refine Finset.card_bij (fun z _ => z - z0) ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [mul_sub, hz, sub_self]
  · intro a _ b _ h
    exact sub_left_injective h
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    exact ⟨b + z0, by simp [mul_add, hb], by simp⟩

theorem card_range_mul_card_ker (d : R) :
    (univ.image fun z : R => d * z).card * (univ.filter fun z : R => d * z = 0).card
      = Fintype.card R := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_image (fun z : R => d * z) univ]
  rw [Finset.sum_const_nat (m := (univ.filter fun z : R => d * z = 0).card)]
  intro t ht
  obtain ⟨z0, -, rfl⟩ := Finset.mem_image.mp ht
  exact card_fibre_mul d z0

theorem card_le_ker_mul_image (d : R) (S : Finset R) :
    S.card ≤ (univ.filter fun z : R => d * z = 0).card * (S.image fun z : R => d * z).card := by
  refine Finset.card_le_mul_card_image S _ ?_
  intro t ht
  obtain ⟨z0, -, rfl⟩ := Finset.mem_image.mp ht
  rw [← card_fibre_mul d z0]
  exact Finset.card_le_card fun z hz => by
    simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.2

/-- The fibre of a subset of `R × R` over a first coordinate. -/
def fib (X : Finset (R × R)) (x : R) : Finset R := univ.filter fun y => (x, y) ∈ X

/-- The set of products `(x - x')(y - y')`: the norms of `X - Y` for the split factor. -/
def mulDiff (X Y : Finset (R × R)) : Finset R :=
  (X ×ˢ Y).image fun z => (z.1.1 - z.2.1) * (z.1.2 - z.2.2)

theorem mulDiff_comm (X Y : Finset (R × R)) : mulDiff X Y = mulDiff Y X := by
  ext t
  simp only [mulDiff, mem_image, mem_product, Prod.exists]
  constructor <;>
  · rintro ⟨a, b, c, d, ⟨h1, h2⟩, rfl⟩
    exact ⟨c, d, a, b, ⟨h2, h1⟩, by ring⟩

theorem card_eq_sum_fib (X : Finset (R × R)) : X.card = ∑ x, (fib X x).card := by
  simp only [fib, Finset.card_filter]
  rw [← Fintype.sum_prod_type (f := fun z : R × R => if z ∈ X then 1 else 0)]
  simp

/-- The core of the split case: a fibre of maximal size over `xs`, a point `(x', y')` of `Y`
such that `xs - x'` divides `a - xs` for every first coordinate `a` of `X`. -/
theorem split_core (X Y : Finset (R × R)) (xs x' y' : R)
    (hmax : ∀ x, (fib X x).card ≤ (fib X xs).card) (hY : (x', y') ∈ Y)
    (hdiv : ∀ a b, (a, b) ∈ X → (xs - x') ∣ (a - xs)) :
    X.card ≤ Fintype.card R * (mulDiff X Y).card := by
  set d := xs - x' with hd
  set κ := (univ.filter fun z : R => d * z = 0).card
  set ρ := (univ.image fun z : R => d * z).card
  set S := fib X xs
  -- first coordinates of X
  have hA : (X.image Prod.fst).card ≤ ρ := by
    have : X.image Prod.fst ⊆ (univ.image fun z : R => d * z).image (fun u => u + xs) := by
      intro a ha
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨c, hc⟩ := hdiv a b hab
      refine Finset.mem_image.mpr ⟨d * c, Finset.mem_image.mpr ⟨c, mem_univ _, rfl⟩, ?_⟩
      rw [← hc]; simp
    exact le_trans (Finset.card_le_card this) Finset.card_image_le
  have h1 : X.card ≤ ρ * S.card := by
    rw [card_eq_sum_fib X]
    have hz : ∀ x, x ∉ X.image Prod.fst → (fib X x).card = 0 := by
      intro x hx
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      simp only [fib, mem_filter, mem_univ, true_and] at hy
      exact hx (Finset.mem_image.mpr ⟨(x, y), hy, rfl⟩)
    rw [← Finset.sum_subset (Finset.subset_univ (X.image Prod.fst)) (fun x _ hx => hz x hx)]
    calc ∑ x ∈ X.image Prod.fst, (fib X x).card ≤ ∑ _x ∈ X.image Prod.fst, S.card :=
          Finset.sum_le_sum fun x _ => hmax x
      _ = (X.image Prod.fst).card * S.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ρ * S.card := Nat.mul_le_mul_right _ hA
  have h2 : S.card ≤ κ * (mulDiff X Y).card := by
    have e : (S.image fun y => y - y').card = S.card :=
      Finset.card_image_of_injective _ sub_left_injective
    rw [← e]
    refine le_trans (card_le_ker_mul_image d _) (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
    simp only [S, fib, mem_filter, mem_univ, true_and] at hy
    exact Finset.mem_image.mpr ⟨((xs, y), (x', y')), Finset.mem_product.mpr ⟨hy, hY⟩, rfl⟩
  calc X.card ≤ ρ * S.card := h1
    _ ≤ ρ * (κ * (mulDiff X Y).card) := Nat.mul_le_mul_left _ h2
    _ = Fintype.card R * (mulDiff X Y).card := by
        rw [← mul_assoc, card_range_mul_card_ker]

theorem exists_dvd_all (hchain : ∀ a b : R, a ∣ b ∨ b ∣ a) (D : Finset R) (hD : D.Nonempty) :
    ∃ d0 ∈ D, ∀ e ∈ D, d0 ∣ e := by
  induction D using Finset.induction_on with
  | empty => exact absurd hD (by simp)
  | insert a D _ ih =>
    by_cases hDe : D.Nonempty
    · obtain ⟨d0, hd0, hall⟩ := ih hDe
      rcases hchain a d0 with h | h
      · refine ⟨a, mem_insert_self _ _, fun e he => ?_⟩
        rcases mem_insert.mp he with rfl | he
        · exact dvd_rfl
        · exact h.trans (hall e he)
      · refine ⟨d0, mem_insert_of_mem hd0, fun e he => ?_⟩
        rcases mem_insert.mp he with rfl | he
        · exact h
        · exact hall e he
    · rw [not_nonempty_iff_eq_empty] at hDe
      subst hDe
      exact ⟨a, by simp, by simp⟩

/-- Lemma `ds:lem:L`, split case, for a finite chain ring `R` (such as `ℤ/p^K`):
`min(#X, #Y) ≤ #R · #{(x - x')(y - y')}`. -/
theorem split_card (hchain : ∀ a b : R, a ∣ b ∨ b ∣ a) (X Y : Finset (R × R))
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    min X.card Y.card ≤ Fintype.card R * (mulDiff X Y).card := by
  set P := X.image Prod.fst ∪ Y.image Prod.fst with hP
  set D := (P ×ˢ P).image (fun u => u.1 - u.2) with hD
  have hAP : ∀ a b, (a, b) ∈ X → a ∈ P := fun a b h =>
    mem_union_left _ (Finset.mem_image.mpr ⟨(a, b), h, rfl⟩)
  have hBP : ∀ a b, (a, b) ∈ Y → a ∈ P := fun a b h =>
    mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), h, rfl⟩)
  have hDmem : ∀ u u', u ∈ P → u' ∈ P → u - u' ∈ D := fun u u' h h' =>
    Finset.mem_image.mpr ⟨(u, u'), Finset.mem_product.mpr ⟨h, h'⟩, rfl⟩
  obtain ⟨⟨xa, ya⟩, hxa⟩ := hX
  obtain ⟨⟨xb, yb⟩, hxb⟩ := hY
  have hDne : D.Nonempty := ⟨_, hDmem xa xa (hAP _ _ hxa) (hAP _ _ hxa)⟩
  obtain ⟨d0, hd0, hall⟩ := exists_dvd_all hchain D hDne
  -- maximal fibres
  obtain ⟨xs, -, hxs⟩ := Finset.exists_max_image univ (fun x => (fib X x).card) ⟨xa, mem_univ _⟩
  obtain ⟨xt, -, hxt⟩ := Finset.exists_max_image univ (fun x => (fib Y x).card) ⟨xb, mem_univ _⟩
  have hxsA : ∃ y, (xs, y) ∈ X := by
    have : 0 < (fib X xs).card :=
      lt_of_lt_of_le (Finset.card_pos.mpr ⟨ya, by simp [fib, hxa]⟩) (hxs xa (mem_univ _))
    obtain ⟨y, hy⟩ := Finset.card_pos.mp this
    exact ⟨y, by simpa [fib] using hy⟩
  have hxtB : ∃ y, (xt, y) ∈ Y := by
    have : 0 < (fib Y xt).card :=
      lt_of_lt_of_le (Finset.card_pos.mpr ⟨yb, by simp [fib, hxb]⟩) (hxt xb (mem_univ _))
    obtain ⟨y, hy⟩ := Finset.card_pos.mp this
    exact ⟨y, by simpa [fib] using hy⟩
  obtain ⟨ys, hys⟩ := hxsA
  obtain ⟨yt, hyt⟩ := hxtB
  by_cases c1 : ∃ x' y', (x', y') ∈ Y ∧ (xs - x') ∣ d0
  · obtain ⟨x', y', hy', hdvd⟩ := c1
    refine le_trans (min_le_left _ _) (split_core X Y xs x' y' (fun x => hxs x (mem_univ _)) hy' ?_)
    intro a b hab
    exact hdvd.trans (hall _ (hDmem _ _ (hAP _ _ hab) (hAP _ _ hys)))
  by_cases c2 : ∃ x y, (x, y) ∈ X ∧ (xt - x) ∣ d0
  · obtain ⟨x, y, hy, hdvd⟩ := c2
    rw [mulDiff_comm]
    refine le_trans (min_le_right _ _) (split_core Y X xt x y (fun x => hxt x (mem_univ _)) hy ?_)
    intro a b hab
    exact hdvd.trans (hall _ (hDmem _ _ (hBP _ _ hab) (hBP _ _ hyt)))
  exfalso
  push_neg at c1 c2
  -- M = {e : d0 ∣ e, ¬ e ∣ d0} is closed under subtraction
  have hsub : ∀ e1 e2 : R, (d0 ∣ e1 ∧ ¬ e1 ∣ d0) → (d0 ∣ e2 ∧ ¬ e2 ∣ d0) →
      (d0 ∣ e1 - e2 ∧ ¬ (e1 - e2) ∣ d0) := by
    intro e1 e2 h1 h2
    refine ⟨dvd_sub h1.1 h2.1, fun h => ?_⟩
    rcases hchain e1 e2 with h12 | h21
    · exact h1.2 ((dvd_sub dvd_rfl h12).trans h)
    · exact h2.2 ((dvd_sub h21 dvd_rfl).trans h)
  have mB : ∀ b y, (b, y) ∈ Y → (d0 ∣ xs - b ∧ ¬ (xs - b) ∣ d0) := fun b y h =>
    ⟨hall _ (hDmem _ _ (hAP _ _ hys) (hBP _ _ h)), c1 b y h⟩
  have mA : ∀ a y, (a, y) ∈ X → (d0 ∣ xt - a ∧ ¬ (xt - a) ∣ d0) := fun a y h =>
    ⟨hall _ (hDmem _ _ (hBP _ _ hyt) (hAP _ _ h)), c2 a y h⟩
  have mA' : ∀ a y, (a, y) ∈ X → (d0 ∣ xs - a ∧ ¬ (xs - a) ∣ d0) := fun a y h => by
    have := hsub _ _ (mA a y h) (mA xs ys hys)
    simpa using this
  have mB' : ∀ b y, (b, y) ∈ Y → (d0 ∣ xt - b ∧ ¬ (xt - b) ∣ d0) := fun b y h => by
    have := hsub _ _ (mB b y h) (mB xt yt hyt)
    simpa using this
  have hall' : ∀ u u', u ∈ P → u' ∈ P → (d0 ∣ u - u' ∧ ¬ (u - u') ∣ d0) := by
    intro u u' hu hu'
    have key : ∀ v, v ∈ P → (d0 ∣ xs - v ∧ ¬ (xs - v) ∣ d0) := by
      intro v hv
      rcases mem_union.mp hv with h | h
      · obtain ⟨⟨a, y⟩, hay, rfl⟩ := Finset.mem_image.mp h
        exact mA' a y hay
      · obtain ⟨⟨b, y⟩, hby, rfl⟩ := Finset.mem_image.mp h
        exact mB b y hby
    have := hsub _ _ (key u' hu') (key u hu)
    simpa using this
  obtain ⟨⟨u, u'⟩, huu, rfl⟩ := Finset.mem_image.mp hd0
  obtain ⟨hu, hu'⟩ := Finset.mem_product.mp huu
  exact (hall' u u' hu hu').2 dvd_rfl

end Chain

theorem zmod_assoc_pow (p K : ℕ) [Fact p.Prime] (a : ZMod (p ^ K)) :
    ∃ v : ℕ, a ∣ (p : ZMod (p ^ K)) ^ v ∧ (p : ZMod (p ^ K)) ^ v ∣ a := by
  have hp : p.Prime := Fact.out
  haveI : NeZero (p ^ K) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases ha : a = 0
  · have h0 : ((p : ZMod (p ^ K)) ^ K) = 0 := by
      have := ZMod.natCast_self (p ^ K)
      push_cast at this; exact this
    refine ⟨K, ?_, ?_⟩ <;> rw [h0, ha]
  · have hval : a.val ≠ 0 := by
      intro h; exact ha ((ZMod.val_eq_zero a).mp h)
    obtain ⟨v, m, hm, hvm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hval p hp.ne_one
    have hu : IsUnit (m : ZMod (p ^ K)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm).symm
    have ha' : a = (p : ZMod (p ^ K)) ^ v * m := by
      have := ZMod.natCast_zmod_val a
      rw [hvm] at this
      push_cast at this
      exact this.symm
    rw [ha']
    exact ⟨v, (hu.mul_right_dvd).mpr dvd_rfl, Dvd.intro _ rfl⟩

theorem zmod_chain (p K : ℕ) [Fact p.Prime] (a b : ZMod (p ^ K)) : a ∣ b ∨ b ∣ a := by
  obtain ⟨v, hv1, hv2⟩ := zmod_assoc_pow p K a
  obtain ⟨w, hw1, hw2⟩ := zmod_assoc_pow p K b
  rcases le_total v w with h | h
  · exact Or.inl (hv1.trans ((pow_dvd_pow _ h).trans hw2))
  · exact Or.inr (hw1.trans ((pow_dvd_pow _ h).trans hv2))

/-! ## Transport along isomorphisms and finite products -/

namespace NormFactor

theorem OneSet.of_equiv {F G : NormFactor} (e : F.Λ ≃+ G.Λ) (eT : F.T ≃ G.T)
    (hN : ∀ z, G.N (e z) = eT (F.N z)) (hw : ∀ s, G.w (eT s) = F.w s) (hF : F.OneSet) :
    G.OneSet := by
  intro X hX
  set X' : Finset F.Λ := X.image e.symm with hX'def
  have hX' : X'.Nonempty := hX.image _
  have h1 : F.haar X' = G.haar X := by
    unfold haar
    rw [Finset.card_image_of_injective _ e.symm.injective, Fintype.card_congr e.toEquiv]
  have h2 : G.normDiff X X = (F.normDiff X' X').image eT := by
    ext t
    constructor
    · intro ht
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_normDiff.mp ht
      refine Finset.mem_image.mpr ⟨F.N (e.symm x - e.symm y), mem_normDiff.mpr
        ⟨e.symm x, Finset.mem_image_of_mem _ hx, e.symm y, Finset.mem_image_of_mem _ hy, rfl⟩, ?_⟩
      rw [← hN]; simp
    · intro ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_normDiff.mp hs
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
      exact mem_normDiff.mpr ⟨x0, hx0, y0, hy0, by rw [← hN]; simp⟩
  have h3 : G.nu (G.normDiff X X) = F.nu (F.normDiff X' X') := by
    rw [h2]; unfold nu
    rw [Finset.sum_image (fun a _ b _ h => eT.injective h)]
    exact Finset.sum_congr rfl fun s _ => hw s
  rw [← h1, h3]; exact hF X' hX'

/-- The product of finitely many norm factors: `G = ∏ Λ_i`, `N = (N_i)`, `ν = ∏ ν_i`. -/
def pi {r : ℕ} (F : Fin r → NormFactor) : NormFactor where
  Λ := ∀ i, (F i).Λ
  T := ∀ i, (F i).T
  N z i := (F i).N (z i)
  w s := ∏ i, (F i).w (s i)
  w_nonneg s := Finset.prod_nonneg fun i _ => (F i).w_nonneg _

/-- The induction of Theorem `ds:thm:NK`: the one-set inequality on a finite product follows from
the two-set inequality (Lemma `ds:lem:L`) on each factor. -/
theorem oneSet_pi : ∀ {r : ℕ} (F : Fin r → NormFactor), (∀ i, (F i).TwoSet) → (pi F).OneSet
  | 0, F, _ => by
    intro X hX
    obtain ⟨x, hx⟩ := hX
    have ht : (pi F).N (x - x) ∈ (pi F).normDiff X X := mem_normDiff.mpr ⟨x, hx, x, hx, rfl⟩
    calc (pi F).haar X ≤ 1 := haar_le_one _
      _ = (pi F).w ((pi F).N (x - x)) := by simp [pi]
      _ ≤ _ := Finset.single_le_sum (fun s _ => (pi F).w_nonneg s) ht
  | r + 1, F, h => by
    have ih := oneSet_pi (fun i : Fin r => F i.succ) (fun i => h _)
    have hp := ih.prod (h 0)
    let e : ((∀ i : Fin r, (F i.succ).Λ) × (F 0).Λ) ≃+ (∀ i, (F i).Λ) :=
      { toFun := fun z => Fin.cons (α := fun i => (F i).Λ) z.2 z.1
        invFun := fun f => (fun i => f i.succ, f 0)
        left_inv := fun z => by simp
        right_inv := fun f => by
          funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        map_add' := fun x y => by
          funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    let eT : ((∀ i : Fin r, (F i.succ).T) × (F 0).T) ≃ (∀ i, (F i).T) :=
      { toFun := fun z => Fin.cons (α := fun i => (F i).T) z.2 z.1
        invFun := fun f => (fun i => f i.succ, f 0)
        left_inv := fun z => by simp
        right_inv := fun f => by
          funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    refine OneSet.of_equiv (F := (pi fun i : Fin r => F i.succ).prod (F 0)) (G := pi F) e eT ?_ ?_ hp
    · intro z
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    · intro s
      show ∏ i, (F i).w (Fin.cons (α := fun i => (F i).T) s.2 s.1 i)
        = (∏ i : Fin r, (F i.succ).w (s.1 i)) * (F 0).w s.2
      rw [Fin.prod_univ_succ, mul_comm]
      rfl

end NormFactor

theorem card_preimage_mul {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (f : G →+ H) (hf : Function.Surjective f) (X : Finset H) :
    (univ.filter fun z => f z ∈ X).card * Fintype.card H = X.card * Fintype.card G := by
  set κ := (univ.filter fun z => f z = 0).card with hκ
  have hfib : ∀ h, (univ.filter fun z => f z = h).card = κ := by
    intro h
    obtain ⟨z0, rfl⟩ := hf h
    refine Finset.card_bij (fun z _ => z - z0) ?_ ?_ ?_
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      rw [map_sub, hz, sub_self]
    · intro a _ b _ h
      exact sub_left_injective h
    · intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb
      exact ⟨b + z0, by simp [hb], by simp⟩
  have hG : Fintype.card G = Fintype.card H * κ := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := univ)
      (fun _ _ => mem_univ _)]
    simp [hfib]
  have hX : (univ.filter fun z => f z ∈ X).card = X.card * κ := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := univ.filter fun z => f z ∈ X) (t := X)
      (fun z hz => (mem_filter.mp hz).2)]
    rw [Finset.sum_const_nat]
    intro h hh
    rw [← hfib h]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun hz => hz.2
    · exact fun hz => ⟨hz ▸ hh, hz⟩
  rw [hX, hG]; ring

/-! ## Local factors (Section 3.1 of Part II) -/

/-- The three kinds of local factor of Section `ds:sec:NK`, "Local factors". -/
inductive Kind
  | split
  | inert
  | ramified
  deriving DecidableEq

/-- A local factor `(Λ, N, ν)` of Section `ds:sec:NK`, given by a prime `p`, its kind, and (for
the inert and ramified kinds) integers `t, n` such that `Λ = ℤ_p[θ]`, `θ² = tθ - n`, so that
`N(a + bθ) = a² + t·ab + n·b²`. For the split kind `Λ = ℤ_p × ℤ_p`, `N(x, y) = xy`, and `t, n`
are not used. -/
structure LocalFactor where
  p : ℕ
  [hp : Fact p.Prime]
  kind : Kind
  t : ℤ
  n : ℤ

attribute [instance] LocalFactor.hp

namespace LocalFactor

variable (L : LocalFactor)

instance (K : ℕ) : NeZero (L.p ^ K) := ⟨pow_ne_zero _ L.hp.out.ne_zero⟩

/-- The data describe a local factor of the stated kind: for `inert`, `x² - tx + n` is irreducible
modulo `p` (then `ℤ_p[θ]` is the ring of integers of the unramified quadratic extension); for
`ramified`, some shift `f(x + c)` is an Eisenstein polynomial (then `ℤ_p[θ] = ℤ_p[θ - c]` is the
ring of integers of a ramified quadratic extension, and every such ring arises). -/
def Valid : Prop :=
  match L.kind with
  | .split => True
  | .inert => ∀ x : ZMod L.p, x ^ 2 - (L.t : ZMod L.p) * x + (L.n : ZMod L.p) ≠ 0
  | .ramified => ∃ c : ℤ, (L.p : ℤ) ∣ 2 * c - L.t ∧ (L.p : ℤ) ∣ c ^ 2 - L.t * c + L.n ∧
      ¬ (L.p : ℤ) ^ 2 ∣ c ^ 2 - L.t * c + L.n

/-- `λ(N(Λ))`, the Haar measure of the set of norms: Lemma `ds:lem:local`(a). -/
def density : ℝ :=
  match L.kind with
  | .split => 1
  | .inert => (L.p : ℝ) / (L.p + 1)
  | .ramified => 1 / 2

theorem density_pos : 0 < L.density := by
  have : (0 : ℝ) < L.p := by exact_mod_cast L.hp.out.pos
  unfold density
  split <;> positivity

/-- The norm on `Λ / p^K Λ = (ℤ/p^K)²`, with values in `ℤ/p^K`. -/
def norm (K : ℕ) (z : ZMod (L.p ^ K) × ZMod (L.p ^ K)) : ZMod (L.p ^ K) :=
  match L.kind with
  | .split => z.1 * z.2
  | _ => z.1 ^ 2 + (L.t : ZMod (L.p ^ K)) * z.1 * z.2 + (L.n : ZMod (L.p ^ K)) * z.2 ^ 2

/-- Multiplication by a generator of `Λ` as a `ℤ_p`-algebra, on `Λ / p^K Λ`: the idempotent
`(1, 0)` in the split case, `θ` otherwise. An additive subgroup of `Λ / p^K` is an ideal if and
only if it is stable under this map. -/
def theta (K : ℕ) (z : ZMod (L.p ^ K) × ZMod (L.p ^ K)) : ZMod (L.p ^ K) × ZMod (L.p ^ K) :=
  match L.kind with
  | .split => (z.1, 0)
  | _ => (-(L.n : ZMod (L.p ^ K)) * z.2, z.1 + (L.t : ZMod (L.p ^ K)) * z.2)

/-- The local factor at level `K`: `Λ / p^K Λ → ℤ / p^K`, where every class of `ℤ/p^K` has
`ν`-weight `1 / (λ(N(Λ)) p^K)`. For a compact open `Z ⊂ Λ` of level `k`, `ν(N(Z))` is the
infimum over `K ≥ k` of the weight of the image of `N(Z)` in `ℤ/p^K` (the set `N(Z)` is compact). -/
def level (K : ℕ) : NormFactor where
  Λ := ZMod (L.p ^ K) × ZMod (L.p ^ K)
  T := ZMod (L.p ^ K)
  N := L.norm K
  w := fun _ => 1 / (L.density * (L.p : ℝ) ^ K)
  w_nonneg := fun _ => by
    have := L.density_pos
    have : (0 : ℝ) < L.p := by exact_mod_cast L.hp.out.pos
    positivity

theorem card_level (K : ℕ) : (Fintype.card (L.level K).Λ : ℝ) = (L.p : ℝ) ^ K * (L.p : ℝ) ^ K := by
  have : Fintype.card (L.level K).Λ = L.p ^ K * L.p ^ K := by
    show Fintype.card (ZMod (L.p ^ K) × ZMod (L.p ^ K)) = _
    rw [Fintype.card_prod, ZMod.card]
  rw [this]; push_cast; ring

theorem nu_level (K : ℕ) (E : Finset (L.level K).T) :
    (L.level K).nu E = E.card / (L.density * (L.p : ℝ) ^ K) := by
  unfold NormFactor.nu
  show ∑ _s ∈ E, 1 / (L.density * (L.p : ℝ) ^ K) = _
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Lemma `ds:lem:local`(a), split case: the norm is onto, so `λ(N(Λ)) = 1`. -/
theorem lem_local_a_split (h : L.kind = .split) (K : ℕ) : Function.Surjective (L.norm K) := by
  intro s
  refine ⟨(s, 1), ?_⟩
  simp [norm, h]

/-- The bound of Lemma `ds:lem:local`(b) (see `lem_local_b`), placed here because
`lem_local_a` uses it. The counting is done in `NormKneserAux.lean` (`inert_fibre_bound`,
`ramified_fibre_bound`). -/
theorem fibre_bound (hv : L.Valid) (h : L.kind ≠ .split) (K : ℕ) (s : ZMod (L.p ^ K)) :
    ((univ.filter fun z => L.norm K z = s).card : ℝ) * L.density ≤ (L.p : ℝ) ^ K := by
  have hp0 : (0 : ℝ) < L.p := by exact_mod_cast L.hp.out.pos
  have hk : L.kind = .inert ∨ L.kind = .ramified := by
    cases hkk : L.kind <;> simp_all
  have e : (univ.filter fun z => L.norm K z = s) = univ.filter fun z : ZMod (L.p ^ K) × ZMod (L.p ^ K) =>
      z.1 ^ 2 + (L.t : ZMod (L.p ^ K)) * z.1 * z.2 + (L.n : ZMod (L.p ^ K)) * z.2 ^ 2 = s := by
    refine Finset.filter_congr fun z _ => ?_
    rcases hk with hk | hk <;> simp only [norm, hk]
  rw [e]
  rcases hk with hk | hk
  · have hv' : ∀ x : ZMod L.p, x ^ 2 - (L.t : ZMod L.p) * x + (L.n : ZMod L.p) ≠ 0 := by
      simpa only [Valid, hk] using hv
    have key := NormKneserAux.inert_fibre_bound L.p L.t L.n hv' K s
    have key' : (L.p : ℝ) * ((univ.filter fun z : ZMod (L.p ^ K) × ZMod (L.p ^ K) =>
        z.1 ^ 2 + (L.t : ZMod (L.p ^ K)) * z.1 * z.2 + (L.n : ZMod (L.p ^ K)) * z.2 ^ 2 = s).card : ℝ)
        ≤ ((L.p : ℝ) + 1) * (L.p : ℝ) ^ K := by exact_mod_cast key
    have hd : L.density = (L.p : ℝ) / (L.p + 1) := by simp only [density, hk]
    rw [hd, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  · obtain ⟨c, h1, h2, h3⟩ : ∃ c : ℤ, (L.p : ℤ) ∣ 2 * c - L.t ∧ (L.p : ℤ) ∣ c ^ 2 - L.t * c + L.n ∧
        ¬ (L.p : ℤ) ^ 2 ∣ c ^ 2 - L.t * c + L.n := by
      simpa only [Valid, hk] using hv
    have key := NormKneserAux.ramified_fibre_bound L.p L.t L.n c h1 h2 h3 K s
    have key' : ((univ.filter fun z : ZMod (L.p ^ K) × ZMod (L.p ^ K) =>
        z.1 ^ 2 + (L.t : ZMod (L.p ^ K)) * z.1 * z.2 + (L.n : ZMod (L.p ^ K)) * z.2 ^ 2 = s).card : ℝ)
        ≤ 2 * (L.p : ℝ) ^ K := by exact_mod_cast key
    have hd : L.density = 1 / 2 := by simp only [density, hk]
    rw [hd]
    linarith

/-- Lemma `ds:lem:local`(a): `λ(N(Λ))` is `1`, `p/(p+1)`, `1/2` in the split, inert, ramified
case. As `N(Λ)` is closed, `λ(N(Λ))` is the limit of `#(N(Λ) mod p^K) / p^K`; the statement
gives this with an explicit error term. -/
theorem lem_local_a (hv : L.Valid) (K : ℕ) :
    L.density * (L.p : ℝ) ^ K ≤ (univ.image (L.norm K)).card ∧
      ((univ.image (L.norm K)).card : ℝ) ≤ L.density * (L.p : ℝ) ^ K + 2 := by
  -- The lower bound follows from the bound for the fibres (`fibre_bound`); the upper bounds are
  -- `NormKneserAux.inert_image_bound`, `NormKneserAux.ramified_image_bound`.
  have hp0 : (0 : ℝ) < L.p := by exact_mod_cast L.hp.out.pos
  have hpK : (0 : ℝ) < (L.p : ℝ) ^ K := by positivity
  have hd0 := L.density_pos
  by_cases h : L.kind = .split
  · have himg : univ.image (L.norm K) = univ :=
      Finset.image_univ_of_surjective (L.lem_local_a_split h K)
    have hdens : L.density = 1 := by simp [density, h]
    rw [himg, hdens, Finset.card_univ, ZMod.card]
    push_cast
    constructor <;> linarith
  refine ⟨?_, ?_⟩
  · have hsum : (univ : Finset (ZMod (L.p ^ K) × ZMod (L.p ^ K))).card
        = ∑ t ∈ univ.image (L.norm K), (univ.filter fun z => L.norm K z = t).card :=
      Finset.card_eq_sum_card_image _ _
    have hcard : ((univ : Finset (ZMod (L.p ^ K) × ZMod (L.p ^ K))).card : ℝ)
        = (L.p : ℝ) ^ K * (L.p : ℝ) ^ K := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card]; push_cast; ring
    have hle : ((univ : Finset (ZMod (L.p ^ K) × ZMod (L.p ^ K))).card : ℝ) * L.density
        ≤ ((univ.image (L.norm K)).card : ℝ) * (L.p : ℝ) ^ K := by
      rw [hsum]
      push_cast
      rw [Finset.sum_mul, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun t _ => L.fibre_bound hv h K t
    rw [hcard] at hle
    have : (L.p : ℝ) ^ K * (L.density * (L.p : ℝ) ^ K)
        ≤ (L.p : ℝ) ^ K * ((univ.image (L.norm K)).card : ℝ) := by linarith
    exact le_of_mul_le_mul_left this hpK
  · have hk : L.kind = .inert ∨ L.kind = .ramified := by
      cases hkk : L.kind <;> simp_all
    have e : univ.image (L.norm K) = univ.image fun z : ZMod (L.p ^ K) × ZMod (L.p ^ K) =>
        z.1 ^ 2 + (L.t : ZMod (L.p ^ K)) * z.1 * z.2 + (L.n : ZMod (L.p ^ K)) * z.2 ^ 2 := by
      refine Finset.image_congr fun z _ => ?_
      rcases hk with hk | hk <;> simp only [norm, hk]
    rw [e]
    rcases hk with hk | hk
    · have hv' : ∀ x : ZMod L.p, x ^ 2 - (L.t : ZMod L.p) * x + (L.n : ZMod L.p) ≠ 0 := by
        simpa only [Valid, hk] using hv
      have key := NormKneserAux.inert_image_bound L.p L.t L.n hv' K
      have key' : ((L.p : ℝ) + 1) * ((univ.image fun z : ZMod (L.p ^ K) × ZMod (L.p ^ K) =>
          z.1 ^ 2 + (L.t : ZMod (L.p ^ K)) * z.1 * z.2 + (L.n : ZMod (L.p ^ K)) * z.2 ^ 2).card : ℝ)
          ≤ (L.p : ℝ) ^ (K + 1) + ((L.p : ℝ) + 1) := by exact_mod_cast key
      have hd : L.density = (L.p : ℝ) / (L.p + 1) := by simp only [density, hk]
      have hq : L.density * (L.p : ℝ) ^ K = (L.p : ℝ) ^ (K + 1) / (L.p + 1) := by
        rw [hd, pow_succ]; ring
      rw [hq]
      have : ((univ.image fun z : ZMod (L.p ^ K) × ZMod (L.p ^ K) =>
          z.1 ^ 2 + (L.t : ZMod (L.p ^ K)) * z.1 * z.2 + (L.n : ZMod (L.p ^ K)) * z.2 ^ 2).card : ℝ)
          ≤ (L.p : ℝ) ^ (K + 1) / (L.p + 1) + 1 := by
        rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
        linarith
      linarith
    · obtain ⟨c, h1, h2, h3⟩ : ∃ c : ℤ, (L.p : ℤ) ∣ 2 * c - L.t ∧ (L.p : ℤ) ∣ c ^ 2 - L.t * c + L.n ∧
          ¬ (L.p : ℤ) ^ 2 ∣ c ^ 2 - L.t * c + L.n := by
        simpa only [Valid, hk] using hv
      have key := NormKneserAux.ramified_image_bound L.p L.t L.n c h1 h2 h3 K
      have key' : 2 * ((univ.image fun z : ZMod (L.p ^ K) × ZMod (L.p ^ K) =>
          z.1 ^ 2 + (L.t : ZMod (L.p ^ K)) * z.1 * z.2 + (L.n : ZMod (L.p ^ K)) * z.2 ^ 2).card : ℝ)
          ≤ (L.p : ℝ) ^ K + 4 := by exact_mod_cast key
      have hd : L.density = 1 / 2 := by simp only [density, hk]
      rw [hd]
      linarith

/-- Lemma `ds:lem:local`(b), the bound that is used: in the inert and the ramified case every
fibre of the norm `Λ/p^K → ℤ/p^K` has at most `p^K / λ(N(Λ))` elements. (Equivalent to
`ν(N(Z)) ≥ |Z|` for all compact `Z`, see `lem_local_b_consequence`.) -/
theorem lem_local_b (hv : L.Valid) (h : L.kind ≠ .split) (K : ℕ) (s : ZMod (L.p ^ K)) :
    ((univ.filter fun z => L.norm K z = s).card : ℝ) * L.density ≤ (L.p : ℝ) ^ K := by
  exact L.fibre_bound hv h K s

/-- The squeeze behind Lemma `ds:lem:local`(b): in the inert and the ramified case, for a set `T`
of norms modulo `p^K`, `λ(N(Λ)) #N⁻¹(T) ≤ #T p^K ≤ λ(N(Λ)) #N⁻¹(T) + 2 p^K`. (Every fibre has at
most `p^K / λ(N(Λ))` elements, `lem_local_b`, there are at most `λ(N(Λ)) p^K + 2` norms,
`lem_local_a`, and the fibres have `p^{2K}` elements in all; so the fibres fall short of
`p^K / λ(N(Λ))` by at most `2 p^K / λ(N(Λ))` in total.) -/
theorem card_mul_le_preimage (hv : L.Valid) (h : L.kind ≠ .split) (K : ℕ)
    (T : Finset (ZMod (L.p ^ K))) (hT : T ⊆ univ.image (L.norm K)) :
    L.density * ((univ.filter fun z => L.norm K z ∈ T).card : ℝ) ≤ (T.card : ℝ) * (L.p : ℝ) ^ K ∧
    (T.card : ℝ) * (L.p : ℝ) ^ K
      ≤ L.density * ((univ.filter fun z => L.norm K z ∈ T).card : ℝ) + 2 * (L.p : ℝ) ^ K := by
  have hp0 : (0 : ℝ) < L.p := by exact_mod_cast L.hp.out.pos
  have hpK : (0 : ℝ) < (L.p : ℝ) ^ K := by positivity
  have hd0 := L.density_pos
  set F : ZMod (L.p ^ K) → ℝ := fun t => ((univ.filter fun z => L.norm K z = t).card : ℝ) with hF
  have hpre : ∀ T' : Finset (ZMod (L.p ^ K)),
      ((univ.filter fun z => L.norm K z ∈ T').card : ℝ) = ∑ t ∈ T', F t := by
    intro T'
    have h1 := Finset.card_eq_sum_card_fiberwise (f := L.norm K)
      (s := univ.filter fun z => L.norm K z ∈ T') (t := T') (fun z hz => (mem_filter.mp hz).2)
    rw [h1]; push_cast
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [hF]
    have : ((univ.filter fun z => L.norm K z ∈ T').filter fun z => L.norm K z = t)
        = univ.filter fun z => L.norm K z = t := by
      ext z; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hz => hz.2, fun hz => ⟨hz ▸ ht, hz⟩⟩
    rw [this]
  have hg : ∀ t, 0 ≤ (L.p : ℝ) ^ K - L.density * F t := fun t => by
    have := L.fibre_bound hv h K t
    simp only [hF]; linarith
  have hI : ∑ t ∈ univ.image (L.norm K), ((L.p : ℝ) ^ K - L.density * F t)
      ≤ 2 * (L.p : ℝ) ^ K := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← hpre]
    have huniv : (univ.filter fun z => L.norm K z ∈ univ.image (L.norm K)) = univ := by
      ext z; simp
    have hc : (Fintype.card (ZMod (L.p ^ K) × ZMod (L.p ^ K)) : ℝ)
        = (L.p : ℝ) ^ K * (L.p : ℝ) ^ K := L.card_level K
    rw [huniv, Finset.card_univ, hc]
    have := mul_le_mul_of_nonneg_right (L.lem_local_a hv K).2 hpK.le
    linarith
  have hTs : ∑ t ∈ T, ((L.p : ℝ) ^ K - L.density * F t) ≤ 2 * (L.p : ℝ) ^ K :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hT fun t _ _ => hg t) hI
  have hT0 : 0 ≤ ∑ t ∈ T, ((L.p : ℝ) ^ K - L.density * F t) :=
    Finset.sum_nonneg fun t _ => hg t
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← hpre] at hTs hT0
  constructor <;> linarith

/-- Reduction `Λ / p^{j+k} → Λ / p^k`. -/
def redK (k j : ℕ) :
    ZMod (L.p ^ (j + k)) × ZMod (L.p ^ (j + k)) →+ ZMod (L.p ^ k) × ZMod (L.p ^ k) :=
  AddMonoidHom.prodMap
    (ZMod.castHom (pow_dvd_pow L.p (Nat.le_add_left k j)) (ZMod (L.p ^ k))).toAddMonoidHom
    (ZMod.castHom (pow_dvd_pow L.p (Nat.le_add_left k j)) (ZMod (L.p ^ k))).toAddMonoidHom

theorem redK_surjective (k j : ℕ) : Function.Surjective (L.redK k j) := by
  intro y
  obtain ⟨a, ha⟩ := ZMod.ringHom_surjective
    (ZMod.castHom (pow_dvd_pow L.p (Nat.le_add_left k j)) (ZMod (L.p ^ k))) y.1
  obtain ⟨b, hb⟩ := ZMod.ringHom_surjective
    (ZMod.castHom (pow_dvd_pow L.p (Nat.le_add_left k j)) (ZMod (L.p ^ k))) y.2
  exact ⟨(a, b), Prod.ext ha hb⟩

theorem norm_redK (k j : ℕ) (z : ZMod (L.p ^ (j + k)) × ZMod (L.p ^ (j + k))) :
    L.norm k (L.redK k j z)
      = ZMod.castHom (pow_dvd_pow L.p (Nat.le_add_left k j)) (ZMod (L.p ^ k)) (L.norm (j + k) z) := by
  unfold norm
  cases L.kind <;> simp [redK, -ZMod.castHom_apply]

/-- Lemma `ds:lem:local`(b), first sentence: in the inert and the ramified case the image of the
Haar measure of `Λ` under `N` is `ν`. On a residue class `s` modulo `p^k`: the Haar measure of
`N⁻¹(s + p^k ℤ_p)` equals the `ν`-measure of `(s + p^k ℤ_p) ∩ N(Λ)`, which is the limit over `K` of
the weight of the norms modulo `p^K` that reduce to `s`. (Proved by the squeeze
`card_mul_le_preimage`; the exact sizes of the fibres are not needed.) -/
theorem lem_local_b_pushforward (hv : L.Valid) (h : L.kind ≠ .split) (k : ℕ) (s : ZMod (L.p ^ k)) :
    Filter.Tendsto
      (fun K : ℕ => (((univ.image (L.norm K)).filter
        fun t => (ZMod.cast t : ZMod (L.p ^ k)) = s).card : ℝ) / (L.density * (L.p : ℝ) ^ K))
      Filter.atTop
      (nhds (((univ.filter fun z => L.norm k z = s).card : ℝ) / ((L.p : ℝ) ^ k * (L.p : ℝ) ^ k))) := by
  have hp0 : (0 : ℝ) < L.p := by exact_mod_cast L.hp.out.pos
  have hp1 : (1 : ℝ) < L.p := by exact_mod_cast L.hp.out.one_lt
  have hd0 := L.density_pos
  have hpk : (0 : ℝ) < (L.p : ℝ) ^ k := by positivity
  rw [← Filter.tendsto_add_atTop_iff_nat k]
  set c : ℝ := ((univ.filter fun z => L.norm k z = s).card : ℝ) / ((L.p : ℝ) ^ k * (L.p : ℝ) ^ k)
    with hc
  have key : ∀ j : ℕ,
      c ≤ (((univ.image (L.norm (j + k))).filter
        fun t => (ZMod.cast t : ZMod (L.p ^ k)) = s).card : ℝ) / (L.density * (L.p : ℝ) ^ (j + k)) ∧
      (((univ.image (L.norm (j + k))).filter
        fun t => (ZMod.cast t : ZMod (L.p ^ k)) = s).card : ℝ) / (L.density * (L.p : ℝ) ^ (j + k))
        ≤ c + 2 / (L.density * (L.p : ℝ) ^ (j + k)) := by
    intro j
    have hpK : (0 : ℝ) < (L.p : ℝ) ^ (j + k) := by positivity
    set T := (univ.image (L.norm (j + k))).filter
      fun t => (ZMod.cast t : ZMod (L.p ^ k)) = s with hTdef
    obtain ⟨A1, A2⟩ := L.card_mul_le_preimage hv h (j + k) T (Finset.filter_subset _ _)
    have hpre : (univ.filter fun z => L.norm (j + k) z ∈ T)
        = univ.filter fun z => L.redK k j z ∈ univ.filter fun z => L.norm k z = s := by
      ext z
      simp only [hTdef, mem_filter, mem_univ, true_and, mem_image, exists_apply_eq_apply,
        L.norm_redK k j z, ZMod.castHom_apply]
    have hcard := card_preimage_mul (L.redK k j) (L.redK_surjective k j)
      (univ.filter fun z => L.norm k z = s)
    rw [← hpre, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card] at hcard
    have hcard' : ((univ.filter fun z => L.norm (j + k) z ∈ T).card : ℝ)
        = c * ((L.p : ℝ) ^ (j + k) * (L.p : ℝ) ^ (j + k)) := by
      have : ((univ.filter fun z => L.norm (j + k) z ∈ T).card : ℝ)
          * ((L.p : ℝ) ^ k * (L.p : ℝ) ^ k)
          = ((univ.filter fun z => L.norm k z = s).card : ℝ)
            * ((L.p : ℝ) ^ (j + k) * (L.p : ℝ) ^ (j + k)) := by exact_mod_cast hcard
      rw [hc]; field_simp; linarith
    rw [hcard'] at A1 A2
    constructor
    · rw [le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ hpK
      linarith
    · rw [div_le_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ hpK
      have e : (c + 2 / (L.density * (L.p : ℝ) ^ (j + k))) * (L.density * (L.p : ℝ) ^ (j + k))
          = c * (L.density * (L.p : ℝ) ^ (j + k)) + 2 := by field_simp
      rw [e]; linarith
  have hlim : Filter.Tendsto (fun j : ℕ => c + 2 / (L.density * (L.p : ℝ) ^ (j + k))) Filter.atTop
      (nhds c) := by
    have h1 : Filter.Tendsto (fun j : ℕ => 2 / (L.density * (L.p : ℝ) ^ (j + k))) Filter.atTop
        (nhds 0) :=
      tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop hd0
        ((tendsto_pow_atTop_atTop_of_one_lt hp1).comp (Filter.tendsto_add_atTop_nat k)))
    simpa using tendsto_const_nhds.add h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun j => (key j).1) (fun j => (key j).2)

/-- Lemma `ds:lem:local`(b), consequence: `ν(N(Z)) ≥ |Z|` in the inert and the ramified case. -/
theorem lem_local_b_consequence (hv : L.Valid) (h : L.kind ≠ .split) (K : ℕ)
    (Z : Finset (L.level K).Λ) : (L.level K).haar Z ≤ (L.level K).nu (Z.image (L.level K).N) := by
  have hd := L.density_pos
  have hpK : (0 : ℝ) < (L.p : ℝ) ^ K := by
    have : (0 : ℝ) < L.p := by exact_mod_cast L.hp.out.pos
    positivity
  rw [nu_level, NormFactor.haar, card_level]
  have hcard : (Z.card : ℝ) ≤ ((Z.image (L.level K).N).card : ℝ) * ((L.p : ℝ) ^ K / L.density) := by
    have h1 : Z.card = ∑ t ∈ Z.image (L.level K).N, (Z.filter fun z => (L.level K).N z = t).card :=
      Finset.card_eq_sum_card_image _ _
    rw [h1]
    push_cast
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [le_div_iff₀ hd]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hd.le) (L.lem_local_b hv h K t)
    exact_mod_cast Finset.card_le_card fun z hz =>
      Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hz).2⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right hcard (mul_nonneg hd.le hpK.le)
  calc (Z.card : ℝ) * (L.density * (L.p : ℝ) ^ K) ≤ _ := this
    _ = _ := by field_simp

/-- Lemma `ds:lem:local`(c): in the split case `ν = λ` (see `lem_local_a_split`; the weight of a
class modulo `p^K` is `p^{-K}`), and the image of Haar measure under `N` has density
`(v_p(s) + 1)(1 - 1/p)` at `s ≠ 0`: the fibre of `N : (ℤ/p^K)² → ℤ/p^K` over `s = p^e u`, `e < K`,
has `(e + 1)(p - 1)p^{K-1}` elements, out of `p^{2K}`, against `λ`-weight `p^{-K}`. -/
theorem lem_local_c (h : L.kind = .split) (K e : ℕ) (he : e < K) (u : (ZMod (L.p ^ K))ˣ) :
    (univ.filter fun z => L.norm K z = (L.p : ZMod (L.p ^ K)) ^ e * u).card
      = (e + 1) * (L.p - 1) * L.p ^ (K - 1) := by
  -- The counting is done in `NormKneserAux.lean` (`split_fibre_card`).
  have hfil : (univ.filter fun z => L.norm K z = (L.p : ZMod (L.p ^ K)) ^ e * u)
      = univ.filter fun z : ZMod (L.p ^ K) × ZMod (L.p ^ K) =>
        z.1 * z.2 = (L.p : ZMod (L.p ^ K)) ^ e * u := by
    refine Finset.filter_congr fun z _ => ?_
    simp only [norm, h]
  rw [hfil]
  exact NormKneserAux.split_fibre_card L.p K e he u

/-- Lemma `ds:lem:L` at level `K`: `ν(N(X - Y)) ≥ min(|X|, |Y|)`. The split case is proved in
full (`split_card`); the inert and ramified cases use `lem_local_b`. -/
theorem lem_L (hv : L.Valid) (K : ℕ) : (L.level K).TwoSet := by
  intro X Y hX hY
  by_cases h : L.kind = .split
  · have hpK : (0 : ℝ) < (L.p : ℝ) ^ K := by
      have : (0 : ℝ) < L.p := by exact_mod_cast L.hp.out.pos
      positivity
    have key := split_card (zmod_chain L.p K) X Y hX hY
    have hE : (L.level K).normDiff X Y = mulDiff X Y := by
      unfold NormFactor.normDiff mulDiff
      refine Finset.image_congr fun z _ => ?_
      show L.norm K _ = _
      simp only [norm, h]
      rfl
    have hdens : L.density = 1 := by simp [density, h]
    rw [nu_level, hE, hdens, one_mul]
    have key' : (min X.card Y.card : ℝ) ≤ (L.p : ℝ) ^ K * (mulDiff X Y).card := by
      have : Fintype.card (ZMod (L.p ^ K)) = L.p ^ K := ZMod.card _
      rw [this] at key
      exact_mod_cast key
    have hmin : min ((L.level K).haar X) ((L.level K).haar Y)
        = (min X.card Y.card : ℝ) / ((L.p : ℝ) ^ K * (L.p : ℝ) ^ K) := by
      simp only [NormFactor.haar, card_level]
      rw [min_div_div_right (by positivity)]
    rw [hmin, div_le_div_iff₀ (by positivity) hpK]
    calc (min X.card Y.card : ℝ) * (L.p : ℝ) ^ K
        ≤ ((L.p : ℝ) ^ K * (mulDiff X Y).card) * (L.p : ℝ) ^ K :=
          mul_le_mul_of_nonneg_right key' hpK.le
      _ = _ := by ring_nf; rfl
  · obtain ⟨y0, hy0⟩ := hY
    refine le_trans (min_le_left _ _) ?_
    have h1 := L.lem_local_b_consequence hv h K (X.image fun x => x - y0)
    have h2 : (L.level K).haar (X.image fun x => x - y0) = (L.level K).haar X := by
      unfold NormFactor.haar
      rw [Finset.card_image_of_injective _ sub_left_injective]
    rw [h2] at h1
    refine le_trans h1 (NormFactor.nu_mono ?_)
    intro t ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact NormFactor.mem_normDiff.mpr ⟨x, hx, y0, hy0, rfl⟩

end LocalFactor

/-! ## The inequality (Section 3.3) -/

/-- Theorem `ds:thm:NK` at finite level: for local factors `Λ_1, …, Λ_r` (primes not necessarily
distinct) and levels `K_i`, every nonempty `X ⊂ ∏ Λ_i / p_i^{K_i}` satisfies
`ν_K(N(X - X)) ≥ |X|`. -/
theorem thm_NK_level {r : ℕ} (L : Fin r → LocalFactor) (hv : ∀ i, (L i).Valid) (K : Fin r → ℕ) :
    (NormFactor.pi fun i => (L i).level (K i)).OneSet :=
  NormFactor.oneSet_pi _ fun i => (L i).lem_L (hv i) (K i)

/-! ## The measure `ν` of a set of norms, as an infimum over levels -/

theorem sum_comp_mul {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (f : G →+ H) (hf : Function.Surjective f) (φ : H → ℝ) :
    (∑ z, φ (f z)) * Fintype.card H = (∑ h, φ h) * Fintype.card G := by
  have hfib : ∀ h, ((univ.filter fun z => f z = h).card : ℝ) * Fintype.card H
      = Fintype.card G := by
    intro h
    have := card_preimage_mul f hf {h}
    simp only [Finset.mem_singleton, Finset.card_singleton, one_mul] at this
    exact_mod_cast this
  rw [← Finset.sum_fiberwise (s := univ) (g := f) (f := fun z => φ (f z)), Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  have h1 : ∑ z ∈ univ.filter (fun z => f z = h), φ (f z)
      = (univ.filter fun z => f z = h).card * φ h := by
    rw [Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [h1]
  linear_combination (φ h) * hfib h

section Tower

variable {r : ℕ} (L : Fin r → LocalFactor)

/-- `G / level k = ∏_i Λ_i / p_i^{k_i} Λ_i`, for `G = ∏_i Λ_i` as in Section `ds:sec:NK`, "The
inequality". Every compact open subset of `G` is the preimage of a subset of some `Lam L k`. -/
abbrev Lam (k : Fin r → ℕ) : Type := ∀ i : Fin r, ZMod ((L i).p ^ k i) × ZMod ((L i).p ^ k i)

/-- `∏_i ℤ / p_i^{k_i}`. -/
abbrev Tgt (k : Fin r → ℕ) : Type := ∀ i : Fin r, ZMod ((L i).p ^ k i)

/-- The norm `N = (N_i)_i` at level `k`. -/
def normL (k : Fin r → ℕ) (z : Lam L k) : Tgt L k := fun i => (L i).norm (k i) (z i)

/-- The `ν`-weight of one class of `∏ ℤ / p_i^{k_i}`. -/
def weight (k : Fin r → ℕ) : ℝ := ∏ i, 1 / ((L i).density * ((L i).p : ℝ) ^ k i)

theorem weight_nonneg (k : Fin r → ℕ) : 0 ≤ weight L k :=
  Finset.prod_nonneg fun i _ => by
    have := (L i).density_pos
    have : (0 : ℝ) < (L i).p := by exact_mod_cast (L i).hp.out.pos
    positivity

/-- The local factors at level `k` as one `NormFactor`. -/
def tower (k : Fin r → ℕ) : NormFactor := NormFactor.pi fun i => (L i).level (k i)

/-- Reduction from level `k + j` to level `k`. -/
def red (k : Fin r → ℕ) (j : ℕ) : Lam L (fun i => k i + j) →+ Lam L k where
  toFun z i :=
    (ZMod.castHom (pow_dvd_pow (L i).p (Nat.le_add_right (k i) j)) (ZMod ((L i).p ^ k i)) (z i).1,
     ZMod.castHom (pow_dvd_pow (L i).p (Nat.le_add_right (k i) j)) (ZMod ((L i).p ^ k i)) (z i).2)
  map_zero' := by funext i; simp
  map_add' x y := by funext i; exact Prod.ext (map_add _ _ _) (map_add _ _ _)

theorem red_surjective (k : Fin r → ℕ) (j : ℕ) : Function.Surjective (red L k j) := by
  intro y
  have h1 : ∀ i, ∃ a : ZMod ((L i).p ^ (k i + j)), ZMod.castHom
      (pow_dvd_pow (L i).p (Nat.le_add_right (k i) j)) (ZMod ((L i).p ^ k i)) a = (y i).1 :=
    fun i => ZMod.ringHom_surjective _ _
  have h2 : ∀ i, ∃ a : ZMod ((L i).p ^ (k i + j)), ZMod.castHom
      (pow_dvd_pow (L i).p (Nat.le_add_right (k i) j)) (ZMod ((L i).p ^ k i)) a = (y i).2 :=
    fun i => ZMod.ringHom_surjective _ _
  choose a ha using h1
  choose b hb using h2
  refine ⟨fun i => (a i, b i), ?_⟩
  funext i
  exact Prod.ext (ha i) (hb i)

/-- The preimage at level `k + j` of a set of level `k`. -/
def lift (k : Fin r → ℕ) (j : ℕ) (Z : Finset (Lam L k)) : Finset (Lam L fun i => k i + j) :=
  univ.filter fun z => red L k j z ∈ Z

theorem mem_lift (k : Fin r → ℕ) (j : ℕ) (Z : Finset (Lam L k)) (z : Lam L fun i => k i + j) :
    z ∈ lift L k j Z ↔ red L k j z ∈ Z := by
  simp [lift]

/-- Haar measure of the compact open subset of `G` defined by `Z` at level `k`. -/
def haarL (k : Fin r → ℕ) (Z : Finset (Lam L k)) : ℝ := (Z.card : ℝ) / Fintype.card (Lam L k)

/-- `ν(N(Z̃))` for the compact open set `Z̃ ⊂ G = ∏ Λ_i` defined by `Z` at level `k`, where
`ν = ∏ ν_i` and `ν_i` is Haar measure of `ℤ_{p_i}` restricted to `N(Λ_i)` and normalised. The set
`N(Z̃)` is compact, so its measure is the infimum over `j` of the measure of its neighbourhood of
level `k + j`: the number of classes of `N(Z̃)` modulo `p_i^{k_i + j}` times the weight of a class.
(This is the level-by-level form of the Haar measure used in the paper; no measure theory on
`ℤ_p` is needed.) -/
def nuNorm (k : Fin r → ℕ) (Z : Finset (Lam L k)) : ℝ :=
  ⨅ j : ℕ, (((lift L k j Z).image (normL L _)).card : ℝ) * weight L (fun i => k i + j)

theorem haarL_lift (k : Fin r → ℕ) (j : ℕ) (Z : Finset (Lam L k)) :
    haarL L _ (lift L k j Z) = haarL L k Z := by
  have h := card_preimage_mul (red L k j) (red_surjective L k j) Z
  have h' : ((lift L k j Z).card : ℝ) * Fintype.card (Lam L k)
      = Z.card * Fintype.card (Lam L fun i => k i + j) := by
    exact_mod_cast h
  have c1 : (0 : ℝ) < Fintype.card (Lam L k) := by exact_mod_cast Fintype.card_pos
  have c2 : (0 : ℝ) < Fintype.card (Lam L fun i => k i + j) := by exact_mod_cast Fintype.card_pos
  unfold haarL
  rw [div_eq_div_iff c2.ne' c1.ne']
  exact h'

theorem nu_tower (k : Fin r → ℕ) (E : Finset (tower L k).T) :
    (tower L k).nu E = (E.card : ℝ) * weight L k := by
  unfold NormFactor.nu
  show ∑ _s ∈ E, weight L k = _
  rw [Finset.sum_const, nsmul_eq_mul]

open scoped Pointwise in
/-- **Theorem `ds:thm:NK` (norm Kneser inequality).** For local factors `Λ_1, …, Λ_r` (the primes
need not be distinct) and every nonempty compact open `X ⊂ G = ∏ Λ_i` (given at some level `k`),
`ν(N(X - X)) ≥ |X|`. -/
theorem thm_NK (hv : ∀ i, (L i).Valid) (k : Fin r → ℕ) (X : Finset (Lam L k)) (hX : X.Nonempty) :
    haarL L k X ≤ nuNorm L k (X - X) := by
  refine le_ciInf fun j => ?_
  obtain ⟨x, hx⟩ := hX
  obtain ⟨x', rfl⟩ := red_surjective L k j x
  have hne : (lift L k j X).Nonempty := ⟨x', by simp [lift, hx]⟩
  have h : (tower L fun i => k i + j).haar (lift L k j X) ≤ (tower L fun i => k i + j).nu
      ((tower L fun i => k i + j).normDiff (lift L k j X) (lift L k j X)) :=
    thm_NK_level L hv (fun i => k i + j) (lift L k j X) hne
  rw [nu_tower] at h
  rw [← haarL_lift L k j X]
  refine le_trans h ?_
  refine mul_le_mul_of_nonneg_right ?_ (weight_nonneg L _)
  have hsub : (tower L fun i => k i + j).normDiff (lift L k j X) (lift L k j X)
      ⊆ (lift L k j (X - X)).image (normL L _) := by
    intro t ht
    obtain ⟨a, ha, b, hb, hab⟩ := NormFactor.mem_normDiff.mp ht
    change Lam L (fun i => k i + j) at a b
    have ha' : red L k j a ∈ X := (mem_lift L k j X a).mp ha
    have hb' : red L k j b ∈ X := (mem_lift L k j X b).mp hb
    have hab' : red L k j (a - b) ∈ X - X := by
      rw [show red L k j (a - b) = red L k j a - red L k j b from map_sub (red L k j) a b]
      exact Finset.sub_mem_sub ha' hb'
    exact Finset.mem_image.mpr ⟨a - b, (mem_lift L k j _ _).mpr hab', hab⟩
  exact_mod_cast Finset.card_le_card hsub

open scoped Pointwise in
/-- **Corollary `ds:cor:NK`**, in local form. For `𝒪` the ring of integers of an imaginary
quadratic field and `m = ∏ p_i^{k_i}`, `𝒪/m = ∏ 𝒪_{p_i}/p_i^{k_i}` (Chinese remainder theorem), and
`μ_m(B) = ν_m(N(B̃))` is `nuNorm L k B` for the local factors `L i = 𝒪_{p_i}`; `|A|/m²` is
`haarL L k A`. -/
theorem cor_NK (hv : ∀ i, (L i).Valid) (k : Fin r → ℕ) (A : Finset (Lam L k)) (hA : A.Nonempty) :
    haarL L k A ≤ nuNorm L k (A - A) :=
  thm_NK L hv k A hA

/-! ## Equality (Section `ds:sec:equality`) -/

/-- `H` (at level `k`) is an open subgroup of `G`. -/
def IsSubgroup (k : Fin r → ℕ) (H : Finset (Lam L k)) : Prop :=
  (0 : Lam L k) ∈ H ∧ ∀ x ∈ H, ∀ y ∈ H, x - y ∈ H

/-- `X` is a coset of `H`. -/
def IsCoset (k : Fin r → ℕ) (X H : Finset (Lam L k)) : Prop := ∃ c : Lam L k, X = H.image fun h => c + h

/-- `ν(N(H)) = |H|`. -/
def Saturated (k : Fin r → ℕ) (H : Finset (Lam L k)) : Prop := nuNorm L k H = haarL L k H

/-- `H = N⁻¹(N(H))` for the compact open subset `H̃` of `G` defined by `H`: every class `z ∉ H`
of level `k` has, at some finer level, no norm in common with `H̃` (compactness of `N(H̃)`). -/
def NormClosed (k : Fin r → ℕ) (H : Finset (Lam L k)) : Prop :=
  ∀ z : Lam L k, z ∉ H → ∃ j : ℕ,
    Disjoint ((lift L k j {z}).image (normL L _)) ((lift L k j H).image (normL L _))

/-- `H` is an (open) ideal of the ring `G = ∏ Λ_i`: a subgroup stable under the idempotents of the
factors and under multiplication by a generator of each `Λ_i` over `ℤ_{p_i}`. (A subgroup of level
`k` is a `ℤ`-module, and `ℤ` is dense in each `ℤ_{p_i}`; it need not be stable under the
idempotents when a prime is repeated, see Remark `ds:rem:repeated`.) -/
def IsIdeal (k : Fin r → ℕ) (H : Finset (Lam L k)) : Prop :=
  IsSubgroup L k H ∧ ∀ i : Fin r, ∀ z ∈ H,
    (Pi.single i (z i) : Lam L k) ∈ H ∧ (Pi.single i ((L i).theta (k i) (z i)) : Lam L k) ∈ H

/-- `Λ` is generated as a `ℤ_p`-algebra by its units of norm `1` (inert and ramified kinds):
equivalently some element `a + bθ` of norm `1` has `b` a unit. -/
def LocalFactor.GenByNormOne (M : LocalFactor) : Prop :=
  ∃ a b : ℤ_[M.p], a ^ 2 + (M.t : ℤ_[M.p]) * a * b + (M.n : ℤ_[M.p]) * b ^ 2 = 1 ∧ IsUnit b

open scoped Pointwise in
/-- Proposition `ds:prop:equality`(a), first sentence. -/
theorem prop_equality_a (k : Fin r → ℕ) (X H : Finset (Lam L k)) (hH : IsSubgroup L k H)
    (hX : IsCoset L k X H) (hsat : Saturated L k H) : nuNorm L k (X - X) = haarL L k X := by
  obtain ⟨c, rfl⟩ := hX
  have hXX : (H.image fun h => c + h) - (H.image fun h => c + h) = H := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hz
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      have := hH.2 a' ha' b' hb'
      simpa using this
    · intro hz
      refine Finset.mem_sub.mpr ⟨c + z, Finset.mem_image_of_mem _ hz, c + 0,
        Finset.mem_image_of_mem _ hH.1, by simp⟩
  rw [hXX, hsat]
  unfold haarL
  rw [Finset.card_image_of_injective _ (add_right_injective c)]

end Tower

/-- Proposition `ds:prop:equality`(c): `ℤ_2[i]` is generated by the unit `i` of norm `1`. -/
theorem prop_equality_c_gauss : (⟨2, .ramified, 0, 1⟩ : LocalFactor).GenByNormOne :=
  ⟨0, 1, by simp, isUnit_one⟩

/-- Proposition `ds:prop:equality`(c): the hypothesis fails for `ℤ_2[√-2]`. -/
theorem prop_equality_c_sqrt_neg_two : ¬ (⟨2, .ramified, 0, 2⟩ : LocalFactor).GenByNormOne := by
  rintro ⟨a, b, h, hb⟩
  change ℤ_[2] at a b
  have h' : a ^ 2 + 2 * b ^ 2 = 1 := by simpa using h
  obtain ⟨c, hc⟩ := hb.exists_right_inv
  have h8 := congrArg (PadicInt.toZModPow (p := 2) 3) h'
  have hc8 := congrArg (PadicInt.toZModPow (p := 2) 3) hc
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat] at h8 hc8
  generalize PadicInt.toZModPow 3 a = x at h8
  generalize PadicInt.toZModPow 3 b = y at h8 hc8
  generalize PadicInt.toZModPow 3 c = z at hc8
  revert x y z
  decide

/-! ## The archimedean place -/

open MeasureTheory

/-- `{|w - w'|² : w ∈ W, w' ∈ W'}`. -/
def distSq (W W' : Set ℂ) : Set ℝ := (fun z : ℂ × ℂ => ‖z.1 - z.2‖ ^ 2) '' (W ×ˢ W')

theorem isCompact_distSq {W W' : Set ℂ} (hW : IsCompact W) (hW' : IsCompact W') :
    IsCompact (distSq W W') :=
  (hW.prod hW').image (by fun_prop)

open scoped Pointwise in
/-- The Brunn–Minkowski inequality in the plane, for compact sets:
`√|A + B| ≥ √|A| + √|B|`. Classical; not in Mathlib. -/
def BrunnMinkowskiPlane : Prop :=
  ∀ A B : Set ℂ, IsCompact A → IsCompact B → A.Nonempty → B.Nonempty →
    Real.sqrt (volume A).toReal + Real.sqrt (volume B).toReal
      ≤ Real.sqrt (volume (A + B)).toReal

/-- The map `w ↦ |w|²` sends the area measure of `ℂ` to `π` times Lebesgue measure on `[0, ∞)`;
here only the inequality that is used. -/
theorem volume_preimage_normSq_le (E : Set ℝ) (hE : MeasurableSet E) :
    volume {z : ℂ | ‖z‖ ^ 2 ∈ E} ≤ ENNReal.ofReal Real.pi * volume E := by
  have hS : MeasurableSet {z : ℂ | ‖z‖ ^ 2 ∈ E} :=
    (show Measurable fun z : ℂ => ‖z‖ ^ 2 by fun_prop) hE
  set G : ℝ → ENNReal := fun r => ENNReal.ofReal r * E.indicator 1 (r ^ 2) with hG
  have hGm : Measurable G :=
    ENNReal.measurable_ofReal.mul ((measurable_one.indicator hE).comp (measurable_id.pow_const 2))
  have h1 : volume {z : ℂ | ‖z‖ ^ 2 ∈ E}
      = ∫⁻ p in polarCoord.target, G p.1 * (1 : ℝ → ENNReal) p.2 := by
    rw [← lintegral_indicator_one hS, ← Complex.lintegral_comp_polarCoord_symm]
    refine lintegral_congr fun p => ?_
    simp only [hG, smul_eq_mul, Pi.one_apply, mul_one]
    congr 1
    have : (Complex.polarCoord.symm p ∈ {z : ℂ | ‖z‖ ^ 2 ∈ E}) ↔ p.1 ^ 2 ∈ E := by
      rw [Set.mem_setOf_eq, Complex.norm_polarCoord_symm, sq_abs]
    by_cases hp : p.1 ^ 2 ∈ E
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (this.mpr hp)]; rfl
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (fun h => hp (this.mp h))]
  have h2 : ∫⁻ p in polarCoord.target, G p.1 * (1 : ℝ → ENNReal) p.2
      = (∫⁻ r in Set.Ioi 0, G r) * ENNReal.ofReal (2 * Real.pi) := by
    rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_mul hGm.aemeasurable measurable_one.aemeasurable]
    congr 1
    simp only [Pi.one_apply, lintegral_one, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Ioo]
    congr 1; ring
  have h3 : ∫⁻ x in (fun r : ℝ => r ^ 2) '' Set.Ioi 0, E.indicator 1 x
      = ∫⁻ r in Set.Ioi 0, ENNReal.ofReal |2 * r| * E.indicator 1 (r ^ 2) :=
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun x _ => by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt)
      (fun x hx y hy hxy => by
        simp only [Set.mem_Ioi] at hx hy
        exact (sq_eq_sq₀ hx.le hy.le).mp hxy) _
  have h4 : ∫⁻ r in Set.Ioi 0, ENNReal.ofReal |2 * r| * E.indicator 1 (r ^ 2)
      = 2 * ∫⁻ r in Set.Ioi 0, G r := by
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [Set.mem_Ioi] at hr
    simp only [hG]
    rw [abs_of_pos (by linarith), ENNReal.ofReal_mul (by norm_num)]
    simp [mul_assoc]
  have h5 : ∫⁻ x in (fun r : ℝ => r ^ 2) '' Set.Ioi 0, E.indicator 1 x ≤ volume E := by
    refine le_trans (setLIntegral_le_lintegral _ _) ?_
    rw [lintegral_indicator_one hE]
  rw [h1, h2, ENNReal.ofReal_mul (by norm_num)]
  calc (∫⁻ r in Set.Ioi 0, G r) * (ENNReal.ofReal 2 * ENNReal.ofReal Real.pi)
      = ENNReal.ofReal Real.pi * (2 * ∫⁻ r in Set.Ioi 0, G r) := by
        rw [ENNReal.ofReal_ofNat]; ring
    _ ≤ ENNReal.ofReal Real.pi * volume E := by
        rw [← h4, ← h3]; exact mul_le_mul_right h5 _

open scoped Pointwise in
/-- **Lemma `ds:lem:Linf`**, first inequality, from the Brunn–Minkowski inequality in the
plane. -/
theorem lem_Linf_of_BM (hBM : BrunnMinkowskiPlane) {W W' : Set ℂ} (hW : IsCompact W)
    (hW' : IsCompact W') (hne : W.Nonempty) (hne' : W'.Nonempty) :
    1 / Real.pi * (Real.sqrt (volume W).toReal + Real.sqrt (volume W').toReal) ^ 2
      ≤ (volume (distSq W W')).toReal := by
  have hpi := Real.pi_pos
  have hE := isCompact_distSq hW hW'
  have hZ : IsCompact (W + -W') := hW.add hW'.neg
  have hsub : W + -W' ⊆ {z : ℂ | ‖z‖ ^ 2 ∈ distSq W W'} := by
    rintro z ⟨w, hw, v, hv, rfl⟩
    refine ⟨(w, -v), ⟨hw, by simpa using hv⟩, ?_⟩
    simp [sub_eq_add_neg]
  have h1 : volume (W + -W') ≤ ENNReal.ofReal Real.pi * volume (distSq W W') :=
    le_trans (measure_mono hsub) (volume_preimage_normSq_le _ hE.measurableSet)
  have h2 : (volume (W + -W')).toReal ≤ Real.pi * (volume (distSq W W')).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE.measure_lt_top.ne) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpi.le] at this
  have h3 := hBM W (-W') hW hW'.neg hne hne'.neg
  rw [Measure.measure_neg] at h3
  have h4 : (Real.sqrt (volume W).toReal + Real.sqrt (volume W').toReal) ^ 2
      ≤ (volume (W + -W')).toReal := by
    have := pow_le_pow_left₀ (by positivity) h3 2
    rwa [Real.sq_sqrt ENNReal.toReal_nonneg] at this
  rw [one_div, inv_mul_le_iff₀ hpi]
  linarith

/-- **Lemma `ds:lem:Linf`**, first inequality. Proved from the Brunn–Minkowski inequality in the
plane in `lem_Linf_of_BM`; the only gap is `BrunnMinkowskiPlane`. -/
theorem lem_Linf {W W' : Set ℂ} (hW : IsCompact W) (hW' : IsCompact W') (hne : W.Nonempty)
    (hne' : W'.Nonempty) :
    1 / Real.pi * (Real.sqrt (volume W).toReal + Real.sqrt (volume W').toReal) ^ 2
      ≤ (volume (distSq W W')).toReal := by
  -- PART-II: ds:lem:Linf, CLASSICAL: Brunn–Minkowski in the plane
  -- (`lem_Linf_of_BM` applied to a proof of `BrunnMinkowskiPlane`, which is not in Mathlib)
  have hBM : BrunnMinkowskiPlane := by
    sorry
  exact lem_Linf_of_BM hBM hW hW' hne hne'

/-- Lemma `ds:lem:Linf`, second inequality. -/
theorem lem_Linf_second {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    4 / Real.pi * min x y ≤ 1 / Real.pi * (Real.sqrt x + Real.sqrt y) ^ 2 := by
  have hpi := Real.pi_pos
  have hm : 0 ≤ min x y := le_min hx hy
  have h1 : Real.sqrt (min x y) ≤ Real.sqrt x := Real.sqrt_le_sqrt (min_le_left _ _)
  have h2 : Real.sqrt (min x y) ≤ Real.sqrt y := Real.sqrt_le_sqrt (min_le_right _ _)
  have h3 : Real.sqrt (min x y) ^ 2 = min x y := Real.sq_sqrt hm
  have h0 := Real.sqrt_nonneg (min x y)
  have h4 : 4 * min x y ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by nlinarith
  calc 4 / Real.pi * min x y = 1 / Real.pi * (4 * min x y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- **Lemma `ds:lem:Linf`**, with the minimum. -/
theorem lem_Linf_min {W W' : Set ℂ} (hW : IsCompact W) (hW' : IsCompact W') (hne : W.Nonempty)
    (hne' : W'.Nonempty) :
    4 / Real.pi * min (volume W).toReal (volume W').toReal ≤ (volume (distSq W W')).toReal :=
  le_trans (lem_Linf_second ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (lem_Linf hW hW' hne hne')

/-- Theorem `ds:thm:NKinf` at a finite level: the induction step of Theorem `ds:thm:NK` with the
new factor `ℂ`. Here `F` is any norm factor with the one-set inequality (for the paper: `𝒪̂_M`
at some level, by `thm_NK_level`), `X = ⋃_a W_a × {a}`, and the right-hand side is the
`Leb × ν`-measure of `{(|w - w'|², N(a - a'))}`. -/
theorem thm_NKinf_level (F : NormFactor) (hF : F.OneSet) (W : F.Λ → Set ℂ)
    (hW : ∀ a, IsCompact (W a)) :
    4 / Real.pi * ((∑ a, (volume (W a)).toReal) / Fintype.card F.Λ)
      ≤ ∑ s, F.w s *
        (volume (⋃ a, ⋃ a', ⋃ (_ : F.N (a - a') = s), distSq (W a) (W a'))).toReal := by
  have hcomp : ∀ s, IsCompact (⋃ a, ⋃ a', ⋃ (_ : F.N (a - a') = s), distSq (W a) (W a')) :=
    fun s => isCompact_iUnion fun a => isCompact_iUnion fun a' => isCompact_iUnion fun _ =>
      isCompact_distSq (hW a) (hW a')
  have key := NormFactor.layerCake hF _ (fun a => 4 / Real.pi * (volume (W a)).toReal)
    (fun s => (volume (⋃ a, ⋃ a', ⋃ (_ : F.N (a - a') = s), distSq (W a) (W a'))).toReal) le_rfl
    (fun a => by have := Real.pi_pos; positivity) (fun s => ENNReal.toReal_nonneg) ?_
  · rw [← Finset.mul_sum] at key
    rw [← mul_div_assoc]
    exact key
  · intro a a'
    have hpi := Real.pi_pos
    by_cases h1 : (W a).Nonempty
    · by_cases h2 : (W a').Nonempty
      · rw [← mul_min_of_nonneg _ _ (by positivity)]
        refine le_trans (lem_Linf_min (hW a) (hW a') h1 h2) ?_
        refine ENNReal.toReal_mono (hcomp _).measure_lt_top.ne (measure_mono ?_)
        intro x hx
        exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨a', Set.mem_iUnion.mpr ⟨rfl, hx⟩⟩⟩
      · rw [Set.not_nonempty_iff_eq_empty] at h2
        refine le_trans (min_le_right _ _) ?_
        simp [h2]
    · rw [Set.not_nonempty_iff_eq_empty] at h1
      refine le_trans (min_le_left _ _) ?_
      simp [h1]

/-- **Theorem `ds:thm:NKinf` (norm Kneser inequality with the archimedean place).** Let
`X = ⋃_a W_a × ã ⊂ ℂ × G`, `G = ∏ Λ_i`, where `a` runs over the classes of level `k` and the `W_a`
are compact. Then `(Leb × ν){(|w - w'|², N(a - a'))} ≥ (4/π) (Leb × Haar)(X)`. The set on the left
is compact, and its measure is the infimum over `j` of the measure of its neighbourhood of level
`k + j`, which is the sum below. (In the paper `G = 𝒪̂_M`; the factors `𝒪_p`, `p ∤ M`, do not
change either side.) -/
theorem thm_NKinf {r : ℕ} (L : Fin r → LocalFactor) (hv : ∀ i, (L i).Valid) (k : Fin r → ℕ)
    (W : Lam L k → Set ℂ) (hW : ∀ a, IsCompact (W a)) :
    4 / Real.pi * ((∑ a, (volume (W a)).toReal) / Fintype.card (Lam L k))
      ≤ ⨅ j : ℕ, ∑ s : Tgt L (fun i => k i + j), weight L (fun i => k i + j) *
        (volume (⋃ a : Lam L (fun i => k i + j), ⋃ a' : Lam L (fun i => k i + j),
          ⋃ (_ : normL L _ (a - a') = s),
            distSq (W (red L k j a)) (W (red L k j a')))).toReal := by
  refine le_ciInf fun j => ?_
  have h := thm_NKinf_level (tower L fun i => k i + j) (thm_NK_level L hv _)
    (fun a => W (red L k j a)) (fun a => hW _)
  have hs := sum_comp_mul (red L k j) (red_surjective L k j) (fun a => (volume (W a)).toReal)
  have c1 : (0 : ℝ) < Fintype.card (Lam L k) := by exact_mod_cast Fintype.card_pos
  have c2 : (0 : ℝ) < Fintype.card (Lam L fun i => k i + j) := by exact_mod_cast Fintype.card_pos
  have hsum : (∑ a : Lam L (fun i => k i + j), (volume (W (red L k j a))).toReal)
      / Fintype.card (Lam L fun i => k i + j)
      = (∑ a, (volume (W a)).toReal) / Fintype.card (Lam L k) := by
    rw [div_eq_div_iff c2.ne' c1.ne']
    exact hs
  rw [← hsum]
  exact h

end

end ArithmeticRigidity.PartII.NormKneser
