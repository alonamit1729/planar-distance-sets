/-
Section 12.3 of Price's manuscript (Hexagon 2612.03581v1): the collision argument, for vectors
of first residues.

"12.3. A collision argument. Take any sublist `J` with one entry per prime. Write `E` for that
projection of `X = X_ρ` to first residues and `r_I = |π_I E|` for `I ⊆ J`, `r_∅ = 1`. The
support of `s_I` has size at most `S^{O_C(1)} r_I²`. [...] Consequently `q_I ≤ S^{O_C(1)} r_I²`
(12.5). Choose `J₀ ⊆ J` maximizing `q_{J₀}/r_{J₀}`. Draw `a, a′, z, z′` independently uniformly
from `π_{J₀}E`, independently of `s`. Then
`S^{−O_C(1)}/r_{J₀} ≤ Pr{a − a′ = s_{J₀}(z − z′)} ≤ ∑_{I ⊆ J₀} S^{O_C(1)}/(r_I² q_{J₀∖I})`.
For the lower bound, conditional on `s`, use the collision probability of `a − s_{J₀}z`, whose
support has size `≤ S^{O_C(1)} r_{J₀}` by §11.5 and (11.7). For the upper bound use the exact
zero set `I` of `z − z′`, on which `a − a′` must vanish too. Each vanishing constraint has
probability at most `S^{O_C(1)}/r_I` by subtracting representatives from a largest fiber on
`π_{J₀}E`, as in (11.6). On the complement the scalar vector is prescribed, so (12.4) applies.
Absorbing `2^b ≤ S`, some `I ⊆ J₀` satisfies
`r_I² q_{J₀∖I} ≤ S^{O_C(1)} r_{J₀} ≤ S^{O_C(1)} r_I q_{J₀∖I}` by maximality. Hence
`r_I ≤ S^{O_C(1)}` and `q_I ≤ S^{O_C(1)}` by (12.5). It follows from the first inequality that
`q_{J₀}/r_{J₀} ≤ S^{O_C(1)}`. Maximality gives `r_J ≥ q_J S^{−O_C(1)}`." (Section 12.3)

THIS FILE (Claude) proves the argument for vectors `e ∈ ∏_i F_i` with entries in fields, with the
probabilities written as counts: the law of `s` is the uniform law on a finite set `M`, and
`σ m` is the vector of first residues of `s` for `m ∈ M`. All the powers `S^{O_C(1)}` are one
constant `K ≥ 1`, and `q_I = ∏_{i ∈ I} p_i` for any positive weights `p_i`.
* `restrTo I`: the vector on the coordinates of `I`, and `0` elsewhere (the projection `π_I`),
  an additive map.
* `card_fiber_mul_card_image_le`: subtracting representatives from a fiber: a fiber of an
  additive map `π` on `D`, times `|π D|`, is at most `|D − D|` (the proof of (11.6)).
* `card_pairs_mul_card_image_le`: the pairs of `D` with equal image number at most
  `|D − D| |D| / |π D|`.
* `sq_card_le_card_image_mul_pairs`: Cauchy–Schwarz for a collision count.
* `prod_le_of_support`: (12.5) from (12.4) and the size of the support of `s_I`.
* `collision_lower`, `collision_upper`: the two bounds for the probability of
  `a − a′ = s(z − z′)`, as counts.
* `collision_bound`: **the collision argument**: if each atom of `σ` on every sublist `I` has
  probability at most `K/q_I` (12.4), `q_I ≤ K r_I²` (12.5), `|π_I E − π_I E| ≤ K r_I` and
  `|π_I E − σ_m π_I E| ≤ K r_I` for every `m` (Section 11.5 and (11.7)), then
  `q_J ≤ 8^{|J|} K^{13} |E|` for the whole list `J`.
-/
import ArithmeticRigidity.Defs

open Finset
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

section Fibers

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]

/-- **Subtracting representatives from a fiber** (the proof of (11.6)): for an additive map `π`
and a finite set `D`, a fiber of `π` on `D` times `|π D|` is at most `|D − D|`. -/
theorem card_fiber_mul_card_image_le (π : G →+ H) (D : Finset G) (t : H) :
    #(D.filter fun d => π d = t) * #(D.image π) ≤ #(D - D) := by
  have hrep : ∀ u ∈ D.image π, ∃ d ∈ D, π d = u := fun u hu => by
    obtain ⟨d, hd, hdu⟩ := mem_image.1 hu
    exact ⟨d, hd, hdu⟩
  choose! rep hrepD hrepπ using hrep
  rw [← card_product]
  refine card_le_card_of_injOn (fun x => x.1 - rep x.2) ?_ ?_
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_product.1 hx
    exact sub_mem_sub (mem_filter.1 h1).1 (hrepD _ h2)
  · intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := mem_product.1 hx
    obtain ⟨hy1, hy2⟩ := mem_product.1 hy
    have hπ : π (x.1 - rep x.2) = π (y.1 - rep y.2) := congrArg π hxy
    rw [map_sub, map_sub, (mem_filter.1 hx1).2, (mem_filter.1 hy1).2, hrepπ _ hx2,
      hrepπ _ hy2] at hπ
    have h2 : x.2 = y.2 := sub_right_injective hπ
    have hxy' : x.1 - rep y.2 = y.1 - rep y.2 := by
      have := hxy
      simp only at this
      rw [h2] at this
      exact this
    exact Prod.ext (sub_left_injective hxy') h2

/-- **The pairs of `D` with equal image under `π`** number at most `|D − D| |D| / |π D|`. -/
theorem card_pairs_mul_card_image_le (π : G →+ H) (D : Finset G) :
    #((D ×ˢ D).filter fun x => π x.1 = π x.2) * #(D.image π) ≤ #(D - D) * #D := by
  have h : #((D ×ˢ D).filter fun x => π x.1 = π x.2) =
      ∑ a ∈ D, #(D.filter fun d => π d = π a) := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun a _ => ?_
    rw [card_filter]
    refine sum_congr rfl fun d _ => ?_
    by_cases had : π a = π d
    · rw [ite_eq_left had, ite_eq_left had.symm]
    · rw [ite_eq_right had, ite_eq_right (Ne.symm had)]
  rw [h, sum_mul]
  calc ∑ a ∈ D, #(D.filter fun d => π d = π a) * #(D.image π) ≤ ∑ _a ∈ D, #(D - D) :=
        sum_le_sum fun a _ => card_fiber_mul_card_image_le π D (π a)
    _ = #(D - D) * #D := by rw [sum_const, smul_eq_mul, mul_comm]

end Fibers

/-- **Cauchy–Schwarz for a collision count**: `|A|² ≤ |φ(A)| · #{(x, y) ∈ A² : φ x = φ y}`. -/
theorem sq_card_le_card_image_mul_pairs {γ β : Type*} [DecidableEq γ] [DecidableEq β]
    (A : Finset γ) (φ : γ → β) :
    #A ^ 2 ≤ #(A.image φ) * #((A ×ˢ A).filter fun x => φ x.1 = φ x.2) := by
  have h1 : #A = ∑ b ∈ A.image φ, #(A.filter fun a => φ a = b) := card_eq_sum_card_image φ A
  have h2 : #((A ×ˢ A).filter fun x => φ x.1 = φ x.2) =
      ∑ b ∈ A.image φ, #(A.filter fun a => φ a = b) ^ 2 := by
    have h3 : #((A ×ˢ A).filter fun x => φ x.1 = φ x.2) =
        ∑ a ∈ A, #(A.filter fun d => φ d = φ a) := by
      rw [card_filter, sum_product]
      refine sum_congr rfl fun a _ => ?_
      rw [card_filter]
      refine sum_congr rfl fun d _ => ?_
      by_cases had : φ a = φ d
      · rw [ite_eq_left had, ite_eq_left had.symm]
      · rw [ite_eq_right had, ite_eq_right (Ne.symm had)]
    rw [h3, ← sum_fiberwise_of_maps_to (g := φ) (t := A.image φ)
      (fun a ha => mem_image_of_mem φ ha)]
    refine sum_congr rfl fun b _ => ?_
    have h4 : ∀ a ∈ A.filter (fun a => φ a = b),
        #(A.filter fun d => φ d = φ a) = #(A.filter fun a => φ a = b) := by
      intro a ha
      rw [(mem_filter.1 ha).2]
    rw [sum_congr rfl h4, sum_const, smul_eq_mul, sq]
  rw [h1, h2]
  exact sq_sum_le_card_mul_sum_sq

section Vectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, DecidableEq (F i)]

/-- The vector on the coordinates of `I`, and `0` elsewhere: the projection `π_I` of the
manuscript, as an additive map. -/
def restrTo (I : Finset ι) : (∀ i, F i) →+ (∀ i, F i) where
  toFun e i := if i ∈ I then e i else 0
  map_zero' := by
    funext i
    by_cases hi : i ∈ I <;> simp [hi]
  map_add' a b := by
    funext i
    by_cases hi : i ∈ I <;> simp [hi]

omit [Fintype ι] [∀ i, DecidableEq (F i)] in
theorem restrTo_apply (I : Finset ι) (e : ∀ i, F i) (i : ι) :
    restrTo I e i = if i ∈ I then e i else 0 := rfl

omit [Fintype ι] [∀ i, DecidableEq (F i)] in
theorem restrTo_restrTo {I J : Finset ι} (h : I ⊆ J) (e : ∀ i, F i) :
    restrTo I (restrTo J e) = restrTo I e := by
  funext i
  simp only [restrTo_apply]
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left (h hi)]
  · rw [ite_eq_right hi, ite_eq_right hi]

omit [∀ i, DecidableEq (F i)] in
theorem restrTo_univ (e : ∀ i, F i) : restrTo univ e = e := by
  funext i
  simp [restrTo_apply]

omit [Fintype ι] [∀ i, DecidableEq (F i)] in
theorem restrTo_mul (I : Finset ι) (a e : ∀ i, F i) : restrTo I (a * e) = a * restrTo I e := by
  funext i
  simp only [restrTo_apply, Pi.mul_apply]
  by_cases hi : i ∈ I <;> simp [hi]

theorem image_restrTo_restrTo {I J : Finset ι} (h : I ⊆ J) (E : Finset (∀ i, F i)) :
    (E.image (restrTo J)).image (restrTo I) = E.image (restrTo I) := by
  rw [image_image]
  congr 1
  funext e
  exact restrTo_restrTo h e

theorem image_restrTo_univ (E : Finset (∀ i, F i)) : E.image (restrTo univ) = E := by
  have h : (restrTo univ : (∀ i, F i) → ∀ i, F i) = id := funext restrTo_univ
  rw [h, image_id]

/-- **(12.5) from (12.4)**: if each atom of the law of `σ` on `I` has probability at most `K/q`
and `σ` takes `R` values on `I`, then `q ≤ K R`. -/
theorem prod_le_of_support {α : Type*} {M : Finset α} (hM : M.Nonempty) (σ : α → ∀ i, F i)
    (I : Finset ι) {q K : ℝ} (hq : 0 < q)
    (hatom : ∀ v : ∀ i, F i,
      (#(M.filter fun m => restrTo I (σ m) = restrTo I v) : ℝ) ≤ K * #M / q) :
    q ≤ K * #(M.image fun m => restrTo I (σ m)) := by
  have h1 : #M = ∑ v ∈ M.image (fun m => restrTo I (σ m)),
      #(M.filter fun m => restrTo I (σ m) = v) := card_eq_sum_card_image _ M
  have h2 : ∀ v ∈ M.image (fun m => restrTo I (σ m)),
      (#(M.filter fun m => restrTo I (σ m) = v) : ℝ) ≤ K * #M / q := by
    intro v hv
    obtain ⟨m₀, -, rfl⟩ := mem_image.1 hv
    exact hatom (σ m₀)
  have hM0 : (0 : ℝ) < #M := by exact_mod_cast hM.card_pos
  have h3 : (#M : ℝ) ≤ #(M.image fun m => restrTo I (σ m)) * (K * #M / q) := by
    have e1 : (#M : ℝ) = ∑ v ∈ M.image (fun m => restrTo I (σ m)),
        (#(M.filter fun m => restrTo I (σ m) = v) : ℝ) := by
      rw [← Nat.cast_sum, ← h1]
    calc (#M : ℝ) = ∑ v ∈ M.image (fun m => restrTo I (σ m)),
          (#(M.filter fun m => restrTo I (σ m) = v) : ℝ) := e1
      _ ≤ ∑ _v ∈ M.image (fun m => restrTo I (σ m)), K * #M / q := sum_le_sum h2
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have h4 : (#M : ℝ) * q ≤ K * #(M.image fun m => restrTo I (σ m)) * #M := by
    have := mul_le_mul_of_nonneg_right h3 hq.le
    have e : (#(M.image fun m => restrTo I (σ m)) : ℝ) * (K * #M / q) * q =
        K * #(M.image fun m => restrTo I (σ m)) * #M := by
      rw [mul_assoc, div_mul_cancel₀ _ hq.ne']
      ring
    rw [e] at this
    exact this
  exact le_of_mul_le_mul_right (by linarith) hM0

omit [DecidableEq ι] in
/-- **The lower bound of the collision argument**: for the vector `w`, the quadruples of `E₀`
with `a − a′ = w(z − z′)` number at least `|E₀|⁴/(K |E₀|)` when `|E₀ − wE₀| ≤ K |E₀|`
(Cauchy–Schwarz on the values of `a − wz`). -/
theorem collision_lower (E₀ : Finset (∀ i, F i)) (w : ∀ i, F i) {K : ℝ}
    (hmix : (#(E₀ - E₀.image (w * ·)) : ℝ) ≤ K * #E₀) :
    (#E₀ : ℝ) ^ 4 ≤ K * #E₀ * #(((E₀ ×ˢ E₀) ×ˢ (E₀ ×ˢ E₀)).filter fun x =>
      x.1.1 - x.1.2 = w * (x.2.1 - x.2.2)) := by
  have h := sq_card_le_card_image_mul_pairs (E₀ ×ˢ E₀) (fun x => x.1 - w * x.2)
  have himg : (E₀ ×ˢ E₀).image (fun x => x.1 - w * x.2) ⊆ E₀ - E₀.image (w * ·) := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hd
    obtain ⟨h1, h2⟩ := mem_product.1 hx
    exact sub_mem_sub h1 (mem_image_of_mem _ h2)
  have hc : (#((E₀ ×ˢ E₀).image fun x => x.1 - w * x.2) : ℝ) ≤ K * #E₀ :=
    (Nat.cast_le.2 (card_le_card himg)).trans hmix
  -- the collision set, reordered
  have hbij : #(((E₀ ×ˢ E₀) ×ˢ (E₀ ×ˢ E₀)).filter fun x =>
      (fun x => x.1 - w * x.2) x.1 = (fun x => x.1 - w * x.2) x.2) =
      #(((E₀ ×ˢ E₀) ×ˢ (E₀ ×ˢ E₀)).filter fun x => x.1.1 - x.1.2 = w * (x.2.1 - x.2.2)) := by
    refine card_bij' (fun x _ => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
      (fun x _ => ((x.1.1, x.2.1), (x.1.2, x.2.2))) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      obtain ⟨⟨ha, hz⟩, ⟨ha', hz'⟩⟩ := And.intro (mem_product.1 (mem_product.1 hx1).1)
        (mem_product.1 (mem_product.1 hx1).2)
      refine mem_filter.2 ⟨mem_product.2 ⟨mem_product.2 ⟨ha, ha'⟩, mem_product.2 ⟨hz, hz'⟩⟩, ?_⟩
      simp only at hx2 ⊢
      rw [mul_sub]
      linear_combination hx2
    · intro x hx
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      obtain ⟨⟨ha, ha'⟩, ⟨hz, hz'⟩⟩ := And.intro (mem_product.1 (mem_product.1 hx1).1)
        (mem_product.1 (mem_product.1 hx1).2)
      refine mem_filter.2 ⟨mem_product.2 ⟨mem_product.2 ⟨ha, hz⟩, mem_product.2 ⟨ha', hz'⟩⟩, ?_⟩
      simp only at hx2 ⊢
      rw [mul_sub] at hx2
      linear_combination hx2
    · intro x _
      rfl
    · intro x _
      rfl
  have h' : ((#E₀ : ℝ) * #E₀) ^ 2 ≤ (#((E₀ ×ˢ E₀).image fun x => x.1 - w * x.2) : ℝ) *
      #(((E₀ ×ˢ E₀) ×ˢ (E₀ ×ˢ E₀)).filter fun x => x.1.1 - x.1.2 = w * (x.2.1 - x.2.2)) := by
    rw [← hbij]
    rw [card_product] at h
    exact_mod_cast h
  calc (#E₀ : ℝ) ^ 4 = ((#E₀ : ℝ) * #E₀) ^ 2 := by ring
    _ ≤ _ := h'
    _ ≤ K * #E₀ * #(((E₀ ×ˢ E₀) ×ˢ (E₀ ×ˢ E₀)).filter fun x =>
          x.1.1 - x.1.2 = w * (x.2.1 - x.2.2)) :=
        mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)

/-- The coordinates of `J₀` where `z = z′`, for a quadruple `((a, a′), (z, z′))`: the exact zero
set of `z − z′` in `J₀`. -/
def zeroSet (J₀ : Finset ι) (x : ((∀ i, F i) × (∀ i, F i)) × ((∀ i, F i) × (∀ i, F i))) :
    Finset ι :=
  J₀.filter fun i => x.2.1 i = x.2.2 i

omit [Fintype ι] [DecidableEq ι] [∀ i, Field (F i)] in
theorem mem_zeroSet {J₀ : Finset ι} {x : ((∀ i, F i) × (∀ i, F i)) × ((∀ i, F i) × (∀ i, F i))}
    {i : ι} : i ∈ zeroSet J₀ x ↔ i ∈ J₀ ∧ x.2.1 i = x.2.2 i := mem_filter

/-- **The upper bound of the collision argument**: summed over `m ∈ M`, the quadruples
`((a, a′), (z, z′))` of `E₀` with `a − a′ = σ_m(z − z′)` number at most
`∑_{I ⊆ J₀} P_I² c_I`, where `P_I` counts the pairs of `E₀` equal on `I` and `c_I` bounds each
atom of `σ` on `J₀ ∖ I`. On the exact zero set `I` of `z − z′` also `a − a′` vanishes, and on
`J₀ ∖ I` the vector `σ_m = (a − a′)/(z − z′)` is prescribed. -/
theorem collision_upper {α : Type*} (M : Finset α) (σ : α → ∀ i, F i) (J₀ : Finset ι)
    (E₀ : Finset (∀ i, F i)) (c : Finset ι → ℝ)
    (hatom : ∀ I ⊆ J₀, ∀ v : ∀ i, F i,
      (#(M.filter fun m => restrTo (J₀ \ I) (σ m) = restrTo (J₀ \ I) v) : ℝ) ≤ c I) :
    (∑ m ∈ M, (#(((E₀ ×ˢ E₀) ×ˢ (E₀ ×ˢ E₀)).filter fun x =>
      x.1.1 - x.1.2 = σ m * (x.2.1 - x.2.2)) : ℝ)) ≤
    ∑ I ∈ J₀.powerset,
      (#((E₀ ×ˢ E₀).filter fun y => restrTo I y.1 = restrTo I y.2) : ℝ) ^ 2 * c I := by
  obtain ⟨T, hT⟩ : ∃ T : Finset (((∀ i, F i) × (∀ i, F i)) × ((∀ i, F i) × (∀ i, F i))),
      T = (E₀ ×ˢ E₀) ×ˢ (E₀ ×ˢ E₀) := ⟨_, rfl⟩
  rw [← hT]
  have hc0 : ∀ I ⊆ J₀, 0 ≤ c I := fun I hI => (Nat.cast_nonneg _).trans (hatom I hI 0)
  -- exchange the two sums
  have h1 : (∑ m ∈ M, (#(T.filter fun x => x.1.1 - x.1.2 = σ m * (x.2.1 - x.2.2)) : ℝ)) =
      ∑ x ∈ T, (#(M.filter fun m => x.1.1 - x.1.2 = σ m * (x.2.1 - x.2.2)) : ℝ) := by
    have : ∑ m ∈ M, #(T.filter fun x => x.1.1 - x.1.2 = σ m * (x.2.1 - x.2.2)) =
        ∑ x ∈ T, #(M.filter fun m => x.1.1 - x.1.2 = σ m * (x.2.1 - x.2.2)) := by
      simp only [card_filter]
      exact sum_comm
    exact_mod_cast this
  -- one quadruple
  have h2 : ∀ x ∈ T, (#(M.filter fun m => x.1.1 - x.1.2 = σ m * (x.2.1 - x.2.2)) : ℝ) ≤
      if restrTo (zeroSet J₀ x) x.1.1 = restrTo (zeroSet J₀ x) x.1.2 then c (zeroSet J₀ x)
        else 0 := by
    intro x _
    have hZ : zeroSet J₀ x ⊆ J₀ := filter_subset _ _
    by_cases hres : restrTo (zeroSet J₀ x) x.1.1 = restrTo (zeroSet J₀ x) x.1.2
    · rw [ite_eq_left hres]
      refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (hatom (zeroSet J₀ x) hZ
        (fun i => (x.1.1 i - x.1.2 i) / (x.2.1 i - x.2.2 i)))
      intro m hm
      obtain ⟨hmM, hm⟩ := mem_filter.1 hm
      refine mem_filter.2 ⟨hmM, ?_⟩
      funext i
      rw [restrTo_apply, restrTo_apply]
      by_cases hi : i ∈ J₀ \ zeroSet J₀ x
      · rw [ite_eq_left hi, ite_eq_left hi]
        obtain ⟨hiJ, hiZ⟩ := mem_sdiff.1 hi
        have hne : x.2.1 i - x.2.2 i ≠ 0 := by
          intro h0
          exact hiZ (mem_zeroSet.2 ⟨hiJ, sub_eq_zero.1 h0⟩)
        have hmi := congrFun hm i
        simp only [Pi.sub_apply, Pi.mul_apply] at hmi
        show σ m i = (x.1.1 i - x.1.2 i) / (x.2.1 i - x.2.2 i)
        rw [hmi, mul_div_assoc, div_self hne, mul_one]
      · rw [ite_eq_right hi, ite_eq_right hi]
    · rw [ite_eq_right hres]
      have hempty : M.filter (fun m => x.1.1 - x.1.2 = σ m * (x.2.1 - x.2.2)) = ∅ := by
        refine filter_eq_empty_iff.2 fun m _ hm => hres ?_
        funext i
        rw [restrTo_apply, restrTo_apply]
        by_cases hi : i ∈ zeroSet J₀ x
        · rw [ite_eq_left hi, ite_eq_left hi]
          have hzi := (mem_zeroSet.1 hi).2
          have hmi := congrFun hm i
          simp only [Pi.sub_apply, Pi.mul_apply, hzi, sub_self, mul_zero] at hmi
          exact sub_eq_zero.1 hmi
        · rw [ite_eq_right hi, ite_eq_right hi]
      rw [hempty, card_empty, Nat.cast_zero]
  rw [h1]
  calc ∑ x ∈ T, (#(M.filter fun m => x.1.1 - x.1.2 = σ m * (x.2.1 - x.2.2)) : ℝ)
      ≤ ∑ x ∈ T, (if restrTo (zeroSet J₀ x) x.1.1 = restrTo (zeroSet J₀ x) x.1.2 then
          c (zeroSet J₀ x) else 0) := sum_le_sum h2
    _ = ∑ I ∈ J₀.powerset, ∑ x ∈ T.filter (fun x => zeroSet J₀ x = I),
          (if restrTo (zeroSet J₀ x) x.1.1 = restrTo (zeroSet J₀ x) x.1.2 then
            c (zeroSet J₀ x) else 0) := by
        rw [sum_fiberwise_of_maps_to]
        intro x _
        exact mem_powerset.2 (filter_subset _ _)
    _ ≤ ∑ I ∈ J₀.powerset,
          (#((E₀ ×ˢ E₀).filter fun y => restrTo I y.1 = restrTo I y.2) : ℝ) ^ 2 * c I := by
        refine sum_le_sum fun I hI => ?_
        have hIJ := mem_powerset.1 hI
        have hprod : T.filter (fun x => restrTo I x.1.1 = restrTo I x.1.2 ∧
            restrTo I x.2.1 = restrTo I x.2.2) =
            ((E₀ ×ˢ E₀).filter fun y => restrTo I y.1 = restrTo I y.2) ×ˢ
              ((E₀ ×ˢ E₀).filter fun y => restrTo I y.1 = restrTo I y.2) := by
          ext x
          simp only [hT, mem_filter, mem_product]
          tauto
        calc ∑ x ∈ T.filter (fun x => zeroSet J₀ x = I),
              (if restrTo (zeroSet J₀ x) x.1.1 = restrTo (zeroSet J₀ x) x.1.2 then
                c (zeroSet J₀ x) else 0)
            = ∑ x ∈ T.filter (fun x => zeroSet J₀ x = I),
                (if restrTo I x.1.1 = restrTo I x.1.2 then c I else 0) := by
              refine sum_congr rfl fun x hx => ?_
              rw [(mem_filter.1 hx).2]
          _ ≤ ∑ x ∈ T.filter (fun x => zeroSet J₀ x = I),
                (if restrTo I x.1.1 = restrTo I x.1.2 ∧ restrTo I x.2.1 = restrTo I x.2.2 then
                  c I else 0) := by
              refine sum_le_sum fun x hx => ?_
              have hZI := (mem_filter.1 hx).2
              have hz : restrTo I x.2.1 = restrTo I x.2.2 := by
                funext i
                rw [restrTo_apply, restrTo_apply]
                by_cases hi : i ∈ I
                · rw [ite_eq_left hi, ite_eq_left hi]
                  rw [← hZI] at hi
                  exact (mem_zeroSet.1 hi).2
                · rw [ite_eq_right hi, ite_eq_right hi]
              by_cases ha : restrTo I x.1.1 = restrTo I x.1.2
              · rw [ite_eq_left ha, ite_eq_left ⟨ha, hz⟩]
              · rw [ite_eq_right ha, ite_eq_right fun h => ha h.1]
          _ ≤ ∑ x ∈ T, (if restrTo I x.1.1 = restrTo I x.1.2 ∧
                restrTo I x.2.1 = restrTo I x.2.2 then c I else 0) := by
              refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => ?_
              split_ifs
              · exact hc0 I hIJ
              · exact le_rfl
          _ = (#(T.filter fun x => restrTo I x.1.1 = restrTo I x.1.2 ∧
                restrTo I x.2.1 = restrTo I x.2.2) : ℝ) * c I := by
              rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
          _ = (#((E₀ ×ˢ E₀).filter fun y => restrTo I y.1 = restrTo I y.2) : ℝ) ^ 2 * c I := by
              rw [hprod, card_product, Nat.cast_mul, sq]

/-- **The collision argument of Section 12.3**: suppose each atom of `σ` on every sublist `I` has
probability at most `K/q_I` under the uniform law on `M` ((12.4)), `q_I ≤ K r_I²` ((12.5)),
`|π_I E − π_I E| ≤ K r_I` and `|π_I E − σ_m π_I E| ≤ K r_I` for every `m ∈ M` (Section 11.5
and (11.7)), where `r_I = |π_I E|` and `q_I = ∏_{i ∈ I} p_i`. Then `q_J ≤ 8^{|J|} K^{13} |E|`
for the whole list `J`: `r_J ≥ q_J S^{−O_C(1)}`. -/
theorem collision_bound {α : Type*} {E : Finset (∀ i, F i)} (hE : E.Nonempty) {M : Finset α}
    (hM : M.Nonempty) (σ : α → ∀ i, F i) (p : ι → ℝ) (hp : ∀ i, 0 < p i) {K : ℝ} (hK : 1 ≤ K)
    (hatom : ∀ (I : Finset ι) (v : ∀ i, F i),
      (#(M.filter fun m => restrTo I (σ m) = restrTo I v) : ℝ) ≤ K * #M / ∏ i ∈ I, p i)
    (hq : ∀ I : Finset ι, ∏ i ∈ I, p i ≤ K * (#(E.image (restrTo I)) : ℝ) ^ 2)
    (hdiff : ∀ I : Finset ι,
      (#(E.image (restrTo I) - E.image (restrTo I)) : ℝ) ≤ K * #(E.image (restrTo I)))
    (hmix : ∀ m ∈ M, ∀ I : Finset ι,
      (#(E.image (restrTo I) - (E.image (restrTo I)).image (σ m * ·)) : ℝ) ≤
        K * #(E.image (restrTo I))) :
    ∏ i, p i ≤ 8 ^ Fintype.card ι * K ^ 13 * #E := by
  -- notation
  obtain ⟨r, hr⟩ : ∃ r : Finset ι → ℝ, ∀ I, r I = (#(E.image (restrTo I)) : ℝ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q : Finset ι → ℝ, ∀ I, q I = ∏ i ∈ I, p i := ⟨_, fun _ => rfl⟩
  have hr1 : ∀ I, 1 ≤ r I := fun I => by
    rw [hr]
    exact Nat.one_le_cast.2 (Nat.succ_le_of_lt (hE.image _).card_pos)
  have hq0 : ∀ I, 0 < q I := fun I => by
    rw [hq']
    exact prod_pos fun i _ => hp i
  have hK0 : 0 < K := by linarith
  have hM0 : (0 : ℝ) < #M := by exact_mod_cast hM.card_pos
  -- `J₀` maximizing `q/r`
  obtain ⟨J₀, -, hJ₀⟩ := exists_max_image (univ : Finset (Finset ι)) (fun I => q I / r I)
    ⟨∅, mem_univ _⟩
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : Finset (∀ i, F i), E₀ = E.image (restrTo J₀) := ⟨_, rfl⟩
  have hE₀r : (#E₀ : ℝ) = r J₀ := by rw [hE₀, hr]
  -- pairs of `E₀` equal on `I ⊆ J₀`
  have hpairs : ∀ I ⊆ J₀, (#((E₀ ×ˢ E₀).filter fun y => restrTo I y.1 = restrTo I y.2) : ℝ) ≤
      K * r J₀ ^ 2 / r I := by
    intro I hI
    have h := card_pairs_mul_card_image_le (restrTo I) E₀
    have himg : E₀.image (restrTo I) = E.image (restrTo I) := by
      rw [hE₀]
      exact image_restrTo_restrTo hI E
    rw [himg] at h
    have h' : (#((E₀ ×ˢ E₀).filter fun y => restrTo I y.1 = restrTo I y.2) : ℝ) * r I ≤
        #(E₀ - E₀) * #E₀ := by
      rw [hr]
      exact_mod_cast h
    have hd : (#(E₀ - E₀) : ℝ) ≤ K * r J₀ := by
      rw [hE₀, hr]
      exact hdiff J₀
    rw [le_div_iff₀ (by linarith [hr1 I])]
    calc _ ≤ (#(E₀ - E₀) : ℝ) * #E₀ := h'
      _ ≤ K * r J₀ * r J₀ := by
          rw [hE₀r]
          exact mul_le_mul_of_nonneg_right hd (by linarith [hr1 J₀])
      _ = K * r J₀ ^ 2 := by ring
  -- the lower bound, for each `m`
  have hlow : ∀ m ∈ M, r J₀ ^ 3 / K ≤ (#(((E₀ ×ˢ E₀) ×ˢ (E₀ ×ˢ E₀)).filter fun x =>
      x.1.1 - x.1.2 = σ m * (x.2.1 - x.2.2)) : ℝ) := by
    intro m hm
    have hmix' : (#(E₀ - E₀.image (σ m * ·)) : ℝ) ≤ K * #E₀ := by
      rw [hE₀]
      exact hmix m hm J₀
    have h := collision_lower E₀ (σ m) hmix'
    rw [hE₀r] at h
    have hr0 : 0 < r J₀ := by linarith [hr1 J₀]
    rw [div_le_iff₀ hK0]
    have h2 : r J₀ * r J₀ ^ 3 ≤ r J₀ * ((#(((E₀ ×ˢ E₀) ×ˢ (E₀ ×ˢ E₀)).filter fun x =>
        x.1.1 - x.1.2 = σ m * (x.2.1 - x.2.2)) : ℝ) * K) := by linarith
    exact le_of_mul_le_mul_left h2 hr0
  -- the upper bound
  have hup := collision_upper M σ J₀ E₀ (fun I => K * #M / q (J₀ \ I)) (fun I _ v => by
    rw [hq']
    exact hatom (J₀ \ I) v)
  -- combine: some `I ⊆ J₀` has `r_I² q_{J₀∖I} ≤ 2^{|J₀|} K⁴ r_{J₀}`
  obtain ⟨u, hu⟩ : ∃ u : Finset ι → ℝ, ∀ I, u I = (K * r J₀ ^ 2 / r I) ^ 2 *
      (K * #M / q (J₀ \ I)) := ⟨_, fun _ => rfl⟩
  have hu0 : ∀ I, 0 ≤ u I := fun I => by
    rw [hu]
    have := hq0 (J₀ \ I)
    have := hr1 I
    positivity
  have hsum : (#M : ℝ) * (r J₀ ^ 3 / K) ≤ ∑ I ∈ J₀.powerset, u I := by
    calc (#M : ℝ) * (r J₀ ^ 3 / K) = ∑ _m ∈ M, r J₀ ^ 3 / K := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ M, (#(((E₀ ×ˢ E₀) ×ˢ (E₀ ×ˢ E₀)).filter fun x =>
            x.1.1 - x.1.2 = σ m * (x.2.1 - x.2.2)) : ℝ) := sum_le_sum hlow
      _ ≤ _ := hup
      _ ≤ ∑ I ∈ J₀.powerset, u I := by
          refine sum_le_sum fun I hI => ?_
          rw [hu]
          have hc : 0 ≤ K * #M / q (J₀ \ I) := by
            have := hq0 (J₀ \ I)
            positivity
          refine mul_le_mul_of_nonneg_right ?_ hc
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hpairs I (mem_powerset.1 hI)) 2
  obtain ⟨I, hI, hImax⟩ := exists_max_image J₀.powerset u ⟨∅, empty_mem_powerset J₀⟩
  have hIJ : I ⊆ J₀ := mem_powerset.1 hI
  have hsum2 : ∑ I' ∈ J₀.powerset, u I' ≤ 2 ^ #J₀ * u I := by
    calc ∑ I' ∈ J₀.powerset, u I' ≤ ∑ _I' ∈ J₀.powerset, u I := sum_le_sum hImax
      _ = 2 ^ #J₀ * u I := by rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring
  -- in terms of `a = r_I`, `b = q_{J₀∖I}`, `R = r_{J₀}`
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = r I := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = q (J₀ \ I) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = r J₀ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2 ^ #J₀ := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := ha ▸ hr1 I
  have hb0 : 0 < b := hb ▸ hq0 _
  have hR1 : 1 ≤ R := hR ▸ hr1 J₀
  have hN1 : 1 ≤ N := by rw [hN]; exact one_le_pow₀ (by norm_num)
  have ha0 : a ≠ 0 := (lt_of_lt_of_le one_pos ha1).ne'
  have hb0' : b ≠ 0 := hb0.ne'
  have huI : u I = K ^ 3 * R ^ 4 * #M / (a ^ 2 * b) := by
    rw [hu, ← ha, ← hb, ← hR]
    field_simp
  have hkey : a ^ 2 * b ≤ N * K ^ 4 * R := by
    have h1 : (#M : ℝ) * (R ^ 3 / K) ≤ N * (K ^ 3 * R ^ 4 * #M / (a ^ 2 * b)) := by
      rw [← huI, hN, hR]
      exact hsum.trans hsum2
    have hab : 0 < a ^ 2 * b := by positivity
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hK0 hab] at h1
    have hMR : 0 < (#M : ℝ) * R ^ 3 := by positivity
    have h2 : (#M * R ^ 3) * (a ^ 2 * b) ≤ (#M * R ^ 3) * (N * K ^ 4 * R) := by linarith
    exact le_of_mul_le_mul_left h2 hMR
  -- maximality
  have hqJ₀ : q J₀ = b * q I := by
    rw [hb]
    simp only [hq']
    exact (prod_sdiff hIJ).symm
  have hmaxI : q I / a ≤ q J₀ / R := by
    rw [ha, hR]
    exact hJ₀ I (mem_univ _)
  have hRab : R ≤ a * b := by
    rw [hqJ₀, div_le_div_iff₀ (by linarith) (by linarith)] at hmaxI
    have hqI := hq0 I
    have h2 : q I * R ≤ q I * (a * b) := by linarith
    exact le_of_mul_le_mul_left h2 hqI
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = N * K ^ 4 := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by
    rw [hT]
    have : 1 ≤ K ^ 4 := one_le_pow₀ hK
    nlinarith
  have haT : a ≤ T := by
    have h2 : (a * b) * a ≤ (a * b) * T := by
      have := hkey
      rw [← hT] at this
      nlinarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hqI : q I ≤ K * T ^ 2 := by
    have h2 : q I ≤ K * a ^ 2 := by
      rw [hq', ha, hr]
      exact hq I
    have h3 : a ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by linarith) haT 2
    nlinarith
  have hbT : b ≤ T * R := by
    have h2 : a ^ 2 * b ≤ T * R := by rw [hT]; exact hkey
    have h3 : b ≤ a ^ 2 * b := by nlinarith
    linarith
  have hqJ₀R : q J₀ ≤ K * T ^ 3 * R := by
    rw [hqJ₀]
    have hqI0 := hq0 I
    calc b * q I ≤ (T * R) * (K * T ^ 2) := mul_le_mul hbT hqI hqI0.le (by positivity)
      _ = K * T ^ 3 * R := by ring
  -- the whole list
  have hmax_univ : q univ / r univ ≤ q J₀ / R := by
    rw [hR]
    exact hJ₀ univ (mem_univ _)
  have hruniv : r univ = #E := by rw [hr, image_restrTo_univ]
  rw [hruniv, div_le_div_iff₀ (by exact_mod_cast hE.card_pos) (by linarith)] at hmax_univ
  have hT3 : T ^ 3 ≤ 8 ^ Fintype.card ι * K ^ 12 := by
    rw [hT, hN]
    have h1 : (2 : ℝ) ^ #J₀ ≤ 2 ^ Fintype.card ι :=
      pow_le_pow_right₀ (by norm_num) (card_le_univ J₀)
    have h2 : (2 : ℝ) ^ #J₀ * K ^ 4 ≤ 2 ^ Fintype.card ι * K ^ 4 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    calc ((2 : ℝ) ^ #J₀ * K ^ 4) ^ 3 ≤ (2 ^ Fintype.card ι * K ^ 4) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h2 3
      _ = 8 ^ Fintype.card ι * K ^ 12 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
          congr 1
          rw [mul_comm (Fintype.card ι) 3, pow_mul]
          norm_num
  have hE1 : (0 : ℝ) < #E := by exact_mod_cast hE.card_pos
  have hfin : q univ * R ≤ K * T ^ 3 * R * #E := by nlinarith
  have hfin2 : q univ ≤ K * T ^ 3 * #E := by
    have h2 : R * q univ ≤ R * (K * T ^ 3 * #E) := by linarith
    exact le_of_mul_le_mul_left h2 (by linarith)
  have hq_univ : ∏ i, p i = q univ := by rw [hq']
  rw [hq_univ]
  calc q univ ≤ K * T ^ 3 * #E := hfin2
    _ ≤ K * (8 ^ Fintype.card ι * K ^ 12) * #E := by
        have := hE1.le
        have : 0 ≤ K := hK0.le
        gcongr
    _ = 8 ^ Fintype.card ι * K ^ 13 * #E := by ring

end Vectors

end ArithmeticRigidity.AssertionB
