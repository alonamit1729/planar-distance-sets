/-
The affine group of Section 14 of Price's manuscript (Hexagon 2612.03581v1) and the size bound for
the sets of strongly correlated maps in §14.2.

Section 14: "Let `F_i` be finite fields of distinct characteristics `p_i` in `[P, P^{1.1}]`,
`1 ≤ i ≤ m`. Write `R = ∏_i F_i`, `G = ∏_i Aff(F_i)`, with nonzero slopes. ... The action of `g`
on functions is `(ga)(x) = a(g^{−1}x)`."
Section 14.2: "At any fixed step the size is at most `r²P^{o(1)}`. For `j ≥ 1`, any such map has
`∑_x |f(x)f(gx)| ≥ rη_j`, and the part on any one coordinate hyperplane `x_i = c` is at most
`rP^{−1+o(1)}`. Thus pairs of matches differing in every coordinate give total product weight at
least `r²P^{−o(1)}` per map. Their two sources and two images specify the map, and the total weight
is at most `‖f‖₁⁴`. For `S_0` use `a, b` in the same way."

THIS FILE (Claude):
* `AffMap K`: the maps `z ↦ sz + t` of a field `K` with `s ≠ 0` (a unit), their group (composition)
  and action on `K`; for a family of fields, `∀ i, AffMap (F i)` is the group `G` acting on
  `R = ∀ i, F i` coordinatewise. `AffMap.eq_of_two_points`, `affPi_eq_of_two_points`: a map is
  determined by the images of two points differing in every coordinate.
* `sum_maps_le`: for such points `x, x'`, `∑_g a(gx)a(gx') ≤ ‖a‖₁²`.
* `sq_weight_le`: pairs of sources sharing a coordinate carry at most `m M∞ M₁ W` of the squared
  weight `W² = (∑_x a(x)a(gx))²`, where `a ≤ M∞` and every coordinate hyperplane carries mass at
  most `M₁`.
* `card_level_le`, `card_corSet_le`: **the size bound of §14.2**: for `θ ≥ 2mM∞M₁`, at most
  `2‖a‖₁⁴/θ²` maps have `∑_x a(x)a(gx) ≥ θ`; in particular the set `{g : ⟨gu, u⟩ ≥ β}` for
  `β ≥ θ` (apply it to `a = |u|`).
-/
import ArithmeticRigidity.AssertionB.CorrelationGrowth

open Finset

namespace ArithmeticRigidity.AssertionB

/-- An affine map `z ↦ s z + t` of a field, with nonzero slope `s`. -/
@[ext] structure AffMap (K : Type*) [Field K] where
  /-- the slope -/
  s : Kˣ
  /-- the translation -/
  t : K

namespace AffMap

variable {K : Type*} [Field K]

instance : Mul (AffMap K) := ⟨fun g h => ⟨g.s * h.s, (g.s : K) * h.t + g.t⟩⟩
instance : One (AffMap K) := ⟨⟨1, 0⟩⟩
instance : Inv (AffMap K) := ⟨fun g => ⟨g.s⁻¹, -(((g.s⁻¹ : Kˣ) : K) * g.t)⟩⟩

@[simp] theorem mul_s (g h : AffMap K) : (g * h).s = g.s * h.s := rfl
@[simp] theorem mul_t (g h : AffMap K) : (g * h).t = (g.s : K) * h.t + g.t := rfl
@[simp] theorem one_s : (1 : AffMap K).s = 1 := rfl
@[simp] theorem one_t : (1 : AffMap K).t = 0 := rfl
@[simp] theorem inv_s (g : AffMap K) : g⁻¹.s = g.s⁻¹ := rfl
@[simp] theorem inv_t (g : AffMap K) : g⁻¹.t = -(((g.s⁻¹ : Kˣ) : K) * g.t) := rfl

instance : Group (AffMap K) where
  mul_assoc a b c := by
    ext
    · simp [mul_assoc]
    · simp only [mul_t, mul_s, Units.val_mul]; ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp

instance : MulAction (AffMap K) K where
  smul g z := (g.s : K) * z + g.t
  one_smul z := by show ((1 : Kˣ) : K) * z + 0 = z; simp
  mul_smul g h z := by
    show ((g.s * h.s : Kˣ) : K) * z + ((g.s : K) * h.t + g.t) =
      (g.s : K) * ((h.s : K) * z + h.t) + g.t
    push_cast; ring

theorem smul_def (g : AffMap K) (z : K) : g • z = (g.s : K) * z + g.t := rfl

/-- Affine maps as pairs (slope, translation). -/
def equivProd : AffMap K ≃ Kˣ × K where
  toFun g := (g.s, g.t)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [DecidableEq K] : DecidableEq (AffMap K) := equivProd.decidableEq

instance [Fintype K] [DecidableEq K] : Fintype (AffMap K) := Fintype.ofEquiv _ equivProd.symm

/-- An affine map is determined by the images of two distinct points. -/
theorem eq_of_two_points {g h : AffMap K} {z z' : K} (hz : z ≠ z') (h1 : g • z = h • z)
    (h2 : g • z' = h • z') : g = h := by
  rw [smul_def, smul_def] at h1 h2
  have hs : (g.s : K) = h.s := by
    have : ((g.s : K) - h.s) * (z - z') = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 this with h0 | h0
    · exact sub_eq_zero.1 h0
    · exact absurd (sub_eq_zero.1 h0) hz
  have ht : g.t = h.t := by rw [hs] at h1; linear_combination h1
  exact AffMap.ext (Units.ext hs) ht

end AffMap

section Level

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] in
theorem affPi_eq_of_two_points {g h : ∀ i, AffMap (F i)} {x x' : ∀ i, F i}
    (hx : ∀ i, x i ≠ x' i) (h1 : g • x = h • x) (h2 : g • x' = h • x') : g = h := by
  funext i
  exact AffMap.eq_of_two_points (hx i) (by simpa using congrFun h1 i)
    (by simpa using congrFun h2 i)

/-- For points `x, x'` differing in every coordinate, `g ↦ (g x, g x')` is injective. -/
theorem sum_maps_le (a : (∀ i, F i) → ℝ) (ha : ∀ x, 0 ≤ a x) {x x' : ∀ i, F i}
    (hx : ∀ i, x i ≠ x' i) :
    ∑ g : (∀ i, AffMap (F i)), a (g • x) * a (g • x') ≤ (∑ y, a y) ^ 2 := by
  have hinj : Set.InjOn (fun g : (∀ i, AffMap (F i)) => (g • x, g • x'))
      ((univ : Finset (∀ i, AffMap (F i))) : Set (∀ i, AffMap (F i))) :=
    fun g _ h _ hgh => affPi_eq_of_two_points hx (congrArg Prod.fst hgh) (congrArg Prod.snd hgh)
  calc ∑ g : (∀ i, AffMap (F i)), a (g • x) * a (g • x')
      = ∑ p ∈ (univ : Finset (∀ i, AffMap (F i))).image (fun g => (g • x, g • x')),
          a p.1 * a p.2 := (Finset.sum_image (f := fun p => a p.1 * a p.2) hinj).symm
    _ ≤ ∑ p : (∀ i, F i) × (∀ i, F i), a p.1 * a p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun p _ _ => mul_nonneg (ha _) (ha _))
    _ = (∑ y, a y) ^ 2 := by
        rw [← Finset.univ_product_univ, Finset.sum_product, pow_two, Finset.sum_mul_sum]

/-- Pairs of sources sharing a coordinate carry at most `m Msup M₁ W` of the squared weight. -/
theorem sq_weight_le (a : (∀ i, F i) → ℝ) (ha : ∀ x, 0 ≤ a x) {Msup M₁ : ℝ}
    (hMsup : ∀ x, a x ≤ Msup)
    (hM₁ : ∀ i t, ∑ x ∈ univ.filter (fun x : ∀ i, F i => x i = t), a x ≤ M₁)
    (g : ∀ i, AffMap (F i)) :
    (∑ x, a x * a (g • x)) ^ 2 ≤
      (∑ x, ∑ x', if ∀ i, x i ≠ x' i then a x * a (g • x) * (a x' * a (g • x')) else 0) +
        Fintype.card ι * Msup * M₁ * ∑ x, a x * a (g • x) := by
  have hMsup0 : ∀ x, 0 ≤ Msup := fun x => (ha x).trans (hMsup x)
  -- the mass of sources sharing coordinate `i` with `x`
  have hline : ∀ (x : ∀ i, F i) (i : ι),
      ∑ x', (if x' i = x i then a x' * a (g • x') else 0) ≤ Msup * M₁ := by
    intro x i
    calc ∑ x', (if x' i = x i then a x' * a (g • x') else 0)
        ≤ ∑ x', (if x' i = x i then a x' * Msup else 0) :=
          Finset.sum_le_sum (fun x' _ => by
            split_ifs
            · exact mul_le_mul_of_nonneg_left (hMsup _) (ha _)
            · exact le_rfl)
      _ = Msup * ∑ x' ∈ univ.filter (fun x' : ∀ i, F i => x' i = x i), a x' := by
          rw [Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun x' _ => by split_ifs <;> ring)
      _ ≤ Msup * M₁ := mul_le_mul_of_nonneg_left (hM₁ i (x i)) (hMsup0 x)
  have hshare : ∀ x : ∀ i, F i,
      ∑ x', (if ∀ i, x i ≠ x' i then 0 else a x' * a (g • x')) ≤
        Fintype.card ι * (Msup * M₁) := by
    intro x
    calc ∑ x', (if ∀ i, x i ≠ x' i then 0 else a x' * a (g • x'))
        ≤ ∑ x', ∑ i, (if x' i = x i then a x' * a (g • x') else 0) :=
          Finset.sum_le_sum (fun x' _ => by
            split_ifs with hd
            · exact Finset.sum_nonneg (fun i _ => by
                split_ifs
                · exact mul_nonneg (ha _) (ha _)
                · exact le_rfl)
            · push Not at hd
              obtain ⟨i, hi⟩ := hd
              have hnn : ∀ j ∈ (univ : Finset ι), 0 ≤
                  (if x' j = x j then a x' * a (g • x') else 0) := fun j _ => by
                split_ifs
                · exact mul_nonneg (ha _) (ha _)
                · exact le_rfl
              have := Finset.single_le_sum hnn (Finset.mem_univ i)
              simpa [hi] using this)
      _ = ∑ i, ∑ x', (if x' i = x i then a x' * a (g • x') else 0) := Finset.sum_comm
      _ ≤ ∑ _i : ι, Msup * M₁ := Finset.sum_le_sum (fun i _ => hline x i)
      _ = Fintype.card ι * (Msup * M₁) := by rw [Finset.sum_const, Finset.card_univ]; simp
  rw [pow_two, Finset.sum_mul_sum]
  have hsplit : ∀ x x' : ∀ i, F i, a x * a (g • x) * (a x' * a (g • x')) =
      (if ∀ i, x i ≠ x' i then a x * a (g • x) * (a x' * a (g • x')) else 0) +
        a x * a (g • x) * (if ∀ i, x i ≠ x' i then 0 else a x' * a (g • x')) := by
    intro x x'
    split_ifs <;> ring
  have h2 : ∑ x, a x * a (g • x) *
      ∑ x', (if ∀ i, x i ≠ x' i then 0 else a x' * a (g • x')) ≤
      ∑ x, a x * a (g • x) * (Fintype.card ι * (Msup * M₁)) :=
    Finset.sum_le_sum (fun x _ =>
      mul_le_mul_of_nonneg_left (hshare x) (mul_nonneg (ha _) (ha _)))
  rw [← Finset.sum_mul] at h2
  calc ∑ x, ∑ x', a x * a (g • x) * (a x' * a (g • x'))
      = ∑ x, ∑ x', ((if ∀ i, x i ≠ x' i then a x * a (g • x) * (a x' * a (g • x')) else 0) +
          a x * a (g • x) * (if ∀ i, x i ≠ x' i then 0 else a x' * a (g • x'))) :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => hsplit x x'))
    _ = (∑ x, ∑ x', if ∀ i, x i ≠ x' i then a x * a (g • x) * (a x' * a (g • x')) else 0) +
          ∑ x, a x * a (g • x) * ∑ x', (if ∀ i, x i ≠ x' i then 0 else a x' * a (g • x')) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun x _ => by rw [Finset.sum_add_distrib, Finset.mul_sum])
    _ ≤ _ := by linarith

/-- **The size of a level set (§14.2)**: if `0 ≤ a ≤ Msup` and every coordinate hyperplane
carries mass at most `M₁`, at most `2‖a‖₁⁴/θ²` maps have `∑_x a(x) a(g x) ≥ θ`, for
`θ ≥ 2 m Msup M₁`: pairs of sources differing in every coordinate carry half the squared weight, and
their images determine the map. -/
theorem card_level_le (a : (∀ i, F i) → ℝ) (ha : ∀ x, 0 ≤ a x) {Msup M₁ θ : ℝ}
    (hMsup : ∀ x, a x ≤ Msup)
    (hM₁ : ∀ i t, ∑ x ∈ univ.filter (fun x : ∀ i, F i => x i = t), a x ≤ M₁)
    (hθ0 : 0 < θ) (hθ : 2 * Fintype.card ι * Msup * M₁ ≤ θ) :
    (#(univ.filter (fun g : ∀ i, AffMap (F i) => θ ≤ ∑ x, a x * a (g • x))) : ℝ) * θ ^ 2 ≤
      2 * (∑ x, a x) ^ 4 := by
  set D : (∀ i, AffMap (F i)) → ℝ := fun g =>
    ∑ x, ∑ x', if ∀ i, x i ≠ x' i then a x * a (g • x) * (a x' * a (g • x')) else 0 with hD
  have hD0 : ∀ g, 0 ≤ D g := fun g => Finset.sum_nonneg (fun x _ => Finset.sum_nonneg
    (fun x' _ => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (ha _) (ha _)) (mul_nonneg (ha _) (ha _))
      · exact le_rfl))
  set T := univ.filter (fun g : ∀ i, AffMap (F i) => θ ≤ ∑ x, a x * a (g • x)) with hT
  have hlow : ∀ g ∈ T, θ ^ 2 / 2 ≤ D g := by
    intro g hg
    have hW := (Finset.mem_filter.1 hg).2
    have hsq := sq_weight_le a ha hMsup hM₁ g
    set W := ∑ x, a x * a (g • x)
    have hMM : Fintype.card ι * Msup * M₁ * W ≤ W ^ 2 / 2 := by
      have : Fintype.card ι * Msup * M₁ ≤ W / 2 := by linarith
      have hW0 : 0 ≤ W := hθ0.le.trans hW
      nlinarith
    have : θ ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hθ0.le hW 2
    linarith
  have hsum : ∑ g, D g ≤ (∑ x, a x) ^ 4 := by
    simp only [hD]
    rw [Finset.sum_comm]
    calc ∑ x, ∑ g : (∀ i, AffMap (F i)), ∑ x',
          (if ∀ i, x i ≠ x' i then a x * a (g • x) * (a x' * a (g • x')) else 0)
        = ∑ x, ∑ x', ∑ g : (∀ i, AffMap (F i)),
          (if ∀ i, x i ≠ x' i then a x * a (g • x) * (a x' * a (g • x')) else 0) :=
          Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
      _ ≤ ∑ x, ∑ x', a x * a x' * (∑ y, a y) ^ 2 := by
          refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun x' _ => ?_))
          split_ifs with hd
          · calc ∑ g : (∀ i, AffMap (F i)), a x * a (g • x) * (a x' * a (g • x'))
                = a x * a x' * ∑ g : (∀ i, AffMap (F i)), a (g • x) * a (g • x') := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun g _ => by ring)
              _ ≤ a x * a x' * (∑ y, a y) ^ 2 :=
                  mul_le_mul_of_nonneg_left (sum_maps_le a ha hd) (mul_nonneg (ha _) (ha _))
          · simp only [Finset.sum_const_zero]
            exact mul_nonneg (mul_nonneg (ha _) (ha _)) (sq_nonneg _)
      _ = (∑ x, a x) ^ 4 := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
  have hT2 : (#T : ℝ) * (θ ^ 2 / 2) ≤ ∑ g ∈ T, D g := by
    have := Finset.card_nsmul_le_sum T D (θ ^ 2 / 2) hlow
    simpa [nsmul_eq_mul] using this
  have hT3 : ∑ g ∈ T, D g ≤ ∑ g, D g :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun g _ _ => hD0 g)
  linarith

/-- **The size bound of §14.2** for the sets `{g : ⟨gu, u⟩ ≥ β}`, `β ≥ θ ≥ 2mM∞M₁`, where `|u| ≤ M∞`
and every coordinate hyperplane carries `|u|`-mass at most `M₁`. -/
theorem card_corSet_le (u : (∀ i, F i) → ℝ) {Msup M₁ θ β : ℝ} (hMsup : ∀ x, |u x| ≤ Msup)
    (hM₁ : ∀ i t, ∑ x ∈ univ.filter (fun x : ∀ i, F i => x i = t), |u x| ≤ M₁)
    (hθ0 : 0 < θ) (hθ : 2 * Fintype.card ι * Msup * M₁ ≤ θ) (hβ : θ ≤ β) :
    (#(corSet u β : Finset (∀ i, AffMap (F i))) : ℝ) * θ ^ 2 ≤ 2 * (∑ x, |u x|) ^ 4 := by
  have hsub : (corSet u β : Finset (∀ i, AffMap (F i))) ⊆
      univ.filter (fun g : ∀ i, AffMap (F i) => θ ≤ ∑ x, |u x| * |u (g • x)|) := by
    intro g hg
    rw [corSet, Finset.mem_filter] at hg
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hβ.trans (hg.2.trans ?_)⟩
    unfold cor
    exact Finset.sum_le_sum (fun x _ => by rw [← abs_mul]; exact le_abs_self _)
  have hcard : (#(corSet u β : Finset (∀ i, AffMap (F i))) : ℝ) ≤
      #(univ.filter (fun g : ∀ i, AffMap (F i) => θ ≤ ∑ x, |u x| * |u (g • x)|)) := by
    exact_mod_cast Finset.card_le_card hsub
  have := card_level_le (fun x => |u x|) (fun x => abs_nonneg _) hMsup hM₁ hθ0 hθ
  calc (#(corSet u β : Finset (∀ i, AffMap (F i))) : ℝ) * θ ^ 2
      ≤ #(univ.filter (fun g : ∀ i, AffMap (F i) => θ ≤ ∑ x, |u x| * |u (g • x)|)) * θ ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ ≤ 2 * (∑ x, |u x|) ^ 4 := this

end Level

end ArithmeticRigidity.AssertionB
