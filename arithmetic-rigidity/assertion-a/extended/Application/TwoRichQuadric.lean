module

public import Application.PlanarIncidence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A quadratic surface contains few Elekes–Sharir lines

We double both horizontal coordinates, as in `matchLine`. Regard the horizontal
coordinate and its conjugate as independent after complexification. At height
`I` a line from x to y has coordinates `(2*x, 2*conj y)`, and at height `-I`
the roles are reversed. A nonzero quadratic slice gives a grid zero count.
If both slices vanish, the equation is independent of the horizontal
coordinates and its real zero set cannot contain a whole line.
-/

@[expose] public section

open Finset Complex
open scoped ComplexConjugate

namespace PriceEntropy

/-- A polynomial of total degree at most two in the horizontal coordinate,
its formal conjugate and the height. On real space use `quadricValue q w (conj w) s`. -/
def quadricValue {R : Type*} [CommRing R] (q : Fin 10 → R) (w v s : R) : R :=
  q 0 * w^2 + q 1 * w * v + q 2 * v^2 + (q 3 + q 4 * s) * w +
    (q 5 + q 6 * s) * v + q 7 + q 8 * s + q 9 * s^2

/-- A cap on lines contained in any quadratic zero set that does not
contain all real points. Complex coefficients are allowed. -/
def QuadricCap (L : Finset (ℂ × ℂ)) (N : ℝ) : Prop :=
  ∀ q : Fin 10 → ℂ, (∃ (w : ℂ) (s : ℝ), quadricValue q w (conj w) s ≠ 0) →
    ∀ J ⊆ L, (∀ l ∈ J, ∀ s : ℝ,
      let w := l.1 + (s : ℂ) * l.2
      quadricValue q w (conj w) s = 0) → (J.card : ℝ) ≤ N

private theorem quadratic_zero {f : ℂ → ℂ}
    (h : ∃ a b c : ℂ, ∀ u, f u = a * u^2 + b * u + c)
    {p q r : ℂ} (hp : f p = 0) (hq : f q = 0) (hr : f r = 0)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : ∀ u, f u = 0 := by
  obtain ⟨a,b,c,h⟩ := h
  rw [h] at hp hq hr
  have h₁ : a * (p + q) + b = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hpq)
    linear_combination hp - hq
  have h₂ : a * (p + r) + b = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hpr)
    linear_combination hp - hr
  have ha : a = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hqr)
    linear_combination h₁ - h₂
  subst a
  simp only [zero_mul, zero_add] at h₁
  subst b
  simp only [zero_mul, zero_add] at hp
  intro u
  simp [h,hp]

private theorem card_quadric_fiber {X : Type*} (A : Finset X) (x : X → ℂ)
    (hx : Set.InjOn x A) (f : ℂ → ℂ)
    (h : ∃ a b c : ℂ, ∀ u, f u = a * u^2 + b * u + c)
    (hn : ∃ u, f u ≠ 0) (hz : ∀ p ∈ A, f (x p) = 0) : A.card ≤ 2 := by
  by_contra! he
  obtain ⟨p,q,r,hp,hq,hr,h₁,h₂,h₃⟩ := two_lt_card_iff.mp he
  obtain ⟨u,hu⟩ := hn
  exact hu (quadratic_zero h (hz p hp) (hz q hq) (hz r hr)
    (fun e => h₁ (hx hp hq e)) (fun e => h₂ (hx hp hr e)) (fun e => h₃ (hx hq hr e)) u)

variable {X : Type*} [Fintype X] [DecidableEq X] {z : X → ℂ}

private theorem card_grid_zeros (D : Finset (X × X)) (q : Fin 10 → ℂ) (s : ℂ)
    (hn : ∃ u v, quadricValue q u v s ≠ 0)
    (x y : X → ℂ) (hx : Function.Injective x) (hy : Function.Injective y)
    (hz : ∀ p ∈ D, quadricValue q (x p.1) (y p.2) s = 0) :
    D.card ≤ 4 * Fintype.card X := by
  obtain ⟨u,v,hu⟩ := hn
  let T := univ.filter fun p => quadricValue q (x p) v s = 0
  have ht : T.card ≤ 2 := by
    refine card_quadric_fiber T x hx.injOn (fun w => quadricValue q w v s)
      ?_ ⟨u,hu⟩ (fun _ hp => (mem_filter.mp hp).2)
    refine ⟨q 0, q 1 * v + q 3 + q 4 * s, quadricValue q 0 v s, fun w => ?_⟩
    unfold quadricValue
    ring
  let B := D \ (T ×ˢ univ)
  have hb : B.card ≤ Fintype.card X * 2 := by
    rw [card_eq_sum_card_fiberwise
      (show Set.MapsTo Prod.fst (B : Set (X × X)) (univ : Finset X) from fun _ _ => mem_univ _)]
    refine le_trans (sum_le_sum (g := fun _ => 2) ?_) (by simp)
    intro i _
    let U := B.filter fun p => p.1 = i
    rcases U.eq_empty_or_nonempty with he | ⟨p,hp⟩
    · change U.card ≤ 2
      rw [he,card_empty]
      exact Nat.zero_le _
    have hi : i ∉ T := by
      intro hi
      exact (mem_sdiff.mp (mem_filter.mp hp).1).2 (mem_product.mpr
        ⟨(mem_filter.mp hp).2.symm ▸ hi,mem_univ _⟩)
    have hv : quadricValue q (x i) v s ≠ 0 :=
      fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    refine card_quadric_fiber U (fun p => y p.2) ?_ (fun w => quadricValue q (x i) w s)
      ?_ ⟨v,hv⟩ ?_
    · intro p hp r hr he
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm) (hy he)
    · refine ⟨q 2,q 1 * x i + q 5 + q 6 * s,quadricValue q (x i) 0 s,fun w => ?_⟩
      unfold quadricValue
      ring
    · intro r hr
      rw [← (mem_filter.mp hr).2]
      exact hz _ (mem_sdiff.mp (mem_filter.mp hr).1).1
  have hc : (D ∩ (T ×ˢ univ)).card ≤ 2 * Fintype.card X := by
    refine (card_le_card inter_subset_right).trans ?_
    rw [card_product,card_univ]
    exact Nat.mul_le_mul_right _ ht
  exact (card_sdiff_add_card_inter D (T ×ˢ univ)).symm.trans_le
    ((Nat.add_le_add hb hc).trans_eq (by ring))

private theorem slice_nonzero {q : Fin 10 → ℂ}
    (hn : ∃ (w : ℂ) (s : ℝ), quadricValue q w (conj w) s ≠ 0)
    (hz : ∀ s : ℝ, ∃ u v, quadricValue q u v s = 0) :
    (∃ u v, quadricValue q u v I ≠ 0) ∨ (∃ u v, quadricValue q u v (-I) ≠ 0) := by
  by_contra! he
  obtain ⟨w,s,hw⟩ := hn
  obtain ⟨u,v,hv⟩ := hz s
  let F := fun t => quadricValue q w (conj w) t - quadricValue q u v t
  let a := q 4 * (w-u) + q 6 * (conj w - v)
  have hf (t : ℂ) : F t = F 0 + t * a := by unfold F a quadricValue; ring
  have hi : F I = 0 := by simp [F,he.1]
  have hj : F (-I) = 0 := by simp [F,he.2]
  rw [hf] at hi hj
  have ha : a = 0 := by
    apply mul_left_cancel₀ I_ne_zero
    linear_combination (hi - hj) / 2
  rw [ha,mul_zero,add_zero] at hi
  have heq : F s = 0 := by rw [hf,ha,mul_zero,add_zero,hi]
  exact hw ((sub_eq_zero.mp heq).trans hv)

private theorem extend_line {q : Fin 10 → ℂ} {l : ℂ × ℂ}
    (h : ∀ s : ℝ, let w := l.1 + (s : ℂ) * l.2
                  quadricValue q w (conj w) s = 0) (s : ℂ) :
    quadricValue q (l.1 + s * l.2) (conj l.1 + s * conj l.2) s = 0 := by
  let F := fun t => quadricValue q (l.1 + t * l.2) (conj l.1 + t * conj l.2) t
  have hz (t : ℝ) : F t = 0 := by
    simpa only [F,map_add,map_mul,conj_ofReal] using h t
  have hq : ∃ a b c : ℂ, ∀ t, F t = a * t^2 + b * t + c := by
    refine ⟨q 0 * l.2^2 + q 1 * l.2 * conj l.2 + q 2 * (conj l.2)^2 +
        q 4 * l.2 + q 6 * conj l.2 + q 9,
      2 * q 0 * l.1 * l.2 + q 1 * (l.1 * conj l.2 + l.2 * conj l.1) +
        2 * q 2 * conj l.1 * conj l.2 + q 3 * l.2 + q 4 * l.1 +
        q 5 * conj l.2 + q 6 * conj l.1 + q 8,
      F 0,fun t => ?_⟩
    unfold F quadricValue
    ring
  exact quadratic_zero hq (hz 0) (hz 1) (hz (-1)) (by norm_num) (by norm_num)
    (by norm_num) s

private theorem match_slices {x y : ℂ} {q : Fin 10 → ℂ}
    (h : ∀ s : ℝ, let w := (matchLine x y).1 + (s : ℂ) * (matchLine x y).2
                  quadricValue q w (conj w) s = 0) :
    quadricValue q (2 * x) (2 * conj y) I = 0 ∧
    quadricValue q (2 * y) (2 * conj x) (-I) = 0 := by
  have hi := extend_line (l := matchLine x y) h I
  have hj := extend_line (l := matchLine x y) h (-I)
  simp only [matchLine,map_add,map_mul,map_sub,conj_I,← mul_assoc,neg_mul,mul_neg,
    I_mul_I,neg_neg] at hi hj
  constructor
  · convert hi using 2 <;> ring
  · convert hj using 2 <;> ring

/-- The Elekes–Sharir lines of a configuration of `n` distinct points have
at most `4n` lines on every proper quadratic zero set. Both rulings are
included and smoothness is unnecessary. -/
theorem quadricCap_matchLines (hz : Function.Injective z) (E : Finset (X × X)) :
    QuadricCap (E.image fun p => matchLine (z p.1) (z p.2)) (4 * Fintype.card X) := by
  intro q hn J hJ hj
  rcases J.eq_empty_or_nonempty with he | ⟨l,hl⟩
  · rw [he,card_empty,Nat.cast_zero]
    positivity
  let f := fun p : X × X => matchLine (z p.1) (z p.2)
  let D := E.filter fun p => f p ∈ J
  have hsub : J ⊆ D.image f := by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (hJ hw)
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hw⟩,rfl⟩
  have hD (p) (hp : p ∈ D) := match_slices (x := z p.1) (y := z p.2)
    (hj _ (mem_filter.mp hp).2)
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)).trans ?_
  have hx : Function.Injective (fun p => 2 * z p) :=
    fun _ _ e => hz (mul_left_cancel₀ two_ne_zero e)
  have hy : Function.Injective (fun p => 2 * conj (z p)) :=
    fun _ _ e => hz ((starRingEnd ℂ).injective (mul_left_cancel₀ two_ne_zero e))
  have hcnt : D.card ≤ 4 * Fintype.card X := by
    rcases slice_nonzero hn (fun s => ⟨_,_,hj l hl s⟩) with hi|hi
    · exact card_grid_zeros D q I hi _ _ hx hy (fun p hp => (hD p hp).1)
    · rw [← card_image_of_injective D Prod.swap_injective]
      refine card_grid_zeros _ q (-I) hi _ _ hx hy ?_
      intro p hp
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
      exact (hD r hr).2
  exact_mod_cast hcnt


/-- A bound on lines in every proper quadratic zero set in ordinary
real coordinates. No irreducibility or smoothness is required. -/
def RealQuadricCap (L : Finset (ℂ × ℂ)) (N : ℝ) : Prop :=
  ∀ q : Fin 10 → ℝ, (∃ x y s, quadricValue q x y s ≠ 0) →
    ∀ J ⊆ L, (∀ l ∈ J, ∀ s : ℝ,
      let w := l.1 + (s : ℂ) * l.2
      quadricValue q w.re w.im s = 0) → (J.card : ℝ) ≤ N

private theorem real_quadric_lift (q : Fin 10 → ℝ) :
    ∃ p : Fin 10 → ℂ, ∀ (w : ℂ) (s : ℝ), quadricValue p w (conj w) s =
      ((quadricValue q w.re w.im s : ℝ) : ℂ) := by
  let c := fun i => (q i : ℂ)
  let p : Fin 10 → ℂ := ![(c 0 - c 1 * I + c 2 * I^2) / 4,
    (c 0 - c 2 * I^2) / 2, (c 0 + c 1 * I + c 2 * I^2) / 4,
    (c 3 - c 5 * I) / 2, (c 4 - c 6 * I) / 2, (c 3 + c 5 * I) / 2,
    (c 4 + c 6 * I) / 2, c 7, c 8, c 9]
  refine ⟨p, fun w s => ?_⟩
  have hr : (w.re : ℂ) = (w + conj w)/2 := by
    rw [eq_div_iff two_ne_zero]
    apply Complex.ext <;> simp
    ring
  have hi : (w.im : ℂ) = ((conj w - w)*I)/2 := by
    rw [eq_div_iff two_ne_zero]
    apply Complex.ext <;> simp
    ring
  unfold quadricValue
  simp only [ofReal_add,ofReal_mul,ofReal_pow,hr,hi]
  simp [p,c,div_pow,mul_pow]
  ring

/-- A complex-coordinate cap controls all real quadrics by the substitution
`x = (w + conj w)/2`, `y = (conj w - w)*I/2`. -/
theorem QuadricCap.toReal {L : Finset (ℂ × ℂ)} {N : ℝ} (h : QuadricCap L N) :
    RealQuadricCap L N := by
  intro q hn J hJ hj
  obtain ⟨p,hp⟩ := real_quadric_lift q
  refine h p ?_ J hJ ?_
  · obtain ⟨x,y,s,hs⟩ := hn
    refine ⟨⟨x,y⟩,s,?_⟩
    rw [hp]
    exact ofReal_ne_zero.mpr hs
  · intro l hl s
    dsimp only
    rw [hp]
    exact ofReal_eq_zero.mpr (hj l hl s)

end PriceEntropy
