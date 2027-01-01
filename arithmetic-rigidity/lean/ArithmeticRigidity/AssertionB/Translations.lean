/-
Section 14.3 of Price's manuscript (Hexagon 2612.03581v1), the group side: translations and
commutators in `G = ∏_i Aff(F_i)`, the covering of the translations in powers of an approximate
group, the count of maps at a coordinate outside `I`, and bounded expressions in the slopes.

Section 14.3: "Let `N` be the normal subgroup of translations, `T = H^4 ∩ N`, identifying
translations with vectors. Write `T_i` for its coordinate projection and `U_i` for the set of slopes
of elements of `H` at `i`. For any fixed `k`, `H^k ∩ N` is covered by `P^{o(1)}` translates in `N`
of `T`. Indeed cover `H^k` as above, choose one element of `N` in each translate meeting `N`, and
take differences within that translate. In particular all coordinate projections have size at most
`P^{o(1)}|T_i|`. ... At `i ∉ I`, for each input value except possibly one, an input and output pair
permits at most `P^{o(1)}` different projected maps of `x_0H`. If `|U_i| = P^{o(1)}` this is
immediate. Otherwise `|T_i| = P^{o(1)}`. Fix an element of `H` with projected affine map
`z ↦ uz + c`, `u ≠ 1`. For `z ↦ vz + d` from `H`, the commutator is a translation whose
`i`-component is `(u − 1)d − (v − 1)c`, up to sign according to order. It lies in `T_i`. A specified
pair `z, z' = vz + d` then gives `P^{o(1)}` choices unless `z = −c/(u − 1)`. The fixed left factor
`x_0` changes only the output used in this argument. ... First, polynomials of bounded expression
length in the slopes of `H`, using `0, 1, +, −, ×`, act by multiplication on `T` with images in
`H^{O(1)} ∩ N`. This is conjugation for a slope, then distribution of products and addition of
translations. It follows that for every such scalar `s` in projection `i`,
  `|T_i + sT_i| ≤ |T_i|P^{o(1)}`.                                                          (14.6)
Thus when `i ∈ I`, every such `s` is a quotient of differences of `T_i`, by a nontrivial collision
among the pairs in (14.6). The number of scalars accessible in any fixed number of steps is bounded
above by `|T_i|^4 = P^{O_m(1)}`."

THIS FILE (Claude), in the group `G = ∀ i, AffMap (F i)`:
* `transl w` (the translation by `w`), `tvec g` (the translation parts), `slopeVec g` (the slopes),
  `translSubgroup` (the subgroup `N` of translations); `transl_add`, `transl_zero`, `transl_neg`,
  `transl_tvec`, `tvec_mul_of_mem`.
* `conj_transl`: `g τ_w g⁻¹ = τ_{s·w}`, `s` the slopes of `g` ("conjugation for a slope");
  `commutator_eq_transl`: `ghg⁻¹h⁻¹` is the translation with `i`-component `(u−1)d − (v−1)c` for
  `g_i = (u, c)`, `h_i = (v, d)`; `comm_mem_pow_four`: for `g, h ∈ H` it lies in `H⁴ ∩ N`.
* `exists_transl_cover`, `card_tvec_pow_le`: **the covering**: for a symmetric `H` with
  `H H ⊆ Y H` and any subgroup `N`, `H^k ∩ N` lies in `n (H² ∩ N)` for a set `n ⊆ N` of at most
  `|Y|^{k−1}` elements; so the `i`-components of the translations in `H^k` number at most
  `|Y|^{k−1}` times those of the translations in `H²`. (The manuscript covers by translates of
  `T = H⁴ ∩ N`; `H² ∩ N` suffices, since `H⁻¹H = H²`.)
* `AffMap.card_fiber_le_slopes`, `AffMap.card_fiber_le_comm`, `card_fiber_le_of_comm`: **the count
  outside `I`**: the maps of a set taking a given input to a given output number at most its slopes;
  and, given `h₁ = (u, c)` in `H` with `u ≠ 1` and an input `x ≠ −c/(u−1)`, at most the
  `i`-components of the translations in `H⁴` (through the commutators).
* `bexpr H c`: **bounded expressions of cost `c`**: the vectors `λ` such that multiplying by `λ`
  takes every translation in `H^k` to a translation in `H^{ck}`, for every `k`. `zero_mem_bexpr`,
  `one_mem_bexpr`, `add_mem_bexpr`, `mul_mem_bexpr`, `neg_mem_bexpr`, `sub_mem_bexpr`,
  `bexpr_mono`: `0, 1` have cost `1`, costs add under `+`, multiply under `×`; `slopeVec_mem_bexpr`:
  the slopes of an element of `H` have cost `3` (conjugation).
* `card_le_of_bexpr`: **the bound replacing (14.6)**: if `H²` has a translation with nonzero
  `i`-component, the values at `i` of expressions of cost `c` are at most as many as the
  `i`-components of the translations in `H^{2c}` (multiply that translation by them).
-/
import ArithmeticRigidity.AssertionB.AffineMaps

open Finset
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

section Translations

variable {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)]

/-- The translation `x ↦ x + w` of `R = ∏_i F_i`, as an element of `∏_i Aff(F_i)`. -/
def transl (w : ∀ i, F i) : ∀ i, AffMap (F i) := fun i => ⟨1, w i⟩

/-- The translation parts of a map; for a translation, its vector. -/
def tvec (g : ∀ i, AffMap (F i)) : ∀ i, F i := fun i => (g i).t

/-- The slopes of a map, as a vector. -/
def slopeVec (g : ∀ i, AffMap (F i)) : ∀ i, F i := fun i => ((g i).s : F i)

@[simp] theorem transl_s (w : ∀ i, F i) (i : ι) : (transl w i).s = 1 := rfl
@[simp] theorem transl_t (w : ∀ i, F i) (i : ι) : (transl w i).t = w i := rfl
@[simp] theorem tvec_apply (g : ∀ i, AffMap (F i)) (i : ι) : tvec g i = (g i).t := rfl
@[simp] theorem slopeVec_apply (g : ∀ i, AffMap (F i)) (i : ι) :
    slopeVec g i = ((g i).s : F i) := rfl
@[simp] theorem tvec_transl (w : ∀ i, F i) : tvec (transl w) = w := rfl

theorem transl_add (w w' : ∀ i, F i) : transl (w + w') = transl w * transl w' := by
  funext i
  ext <;> simp [add_comm]

theorem transl_zero : transl (0 : ∀ i, F i) = 1 := by
  funext i
  ext <;> simp

theorem transl_neg (w : ∀ i, F i) : transl (-w) = (transl w)⁻¹ := by
  funext i
  ext <;> simp

/-- The subgroup `N` of translations: all slopes equal `1`. -/
def translSubgroup : Subgroup (∀ i, AffMap (F i)) where
  carrier := {g | ∀ i, (g i).s = 1}
  mul_mem' {a b} ha hb i := by simp [ha i, hb i]
  one_mem' i := by simp
  inv_mem' {a} ha i := by simp [ha i]

theorem mem_translSubgroup {g : ∀ i, AffMap (F i)} :
    g ∈ translSubgroup ↔ ∀ i, (g i).s = 1 := Iff.rfl

instance [Fintype ι] [∀ i, DecidableEq (F i)] :
    DecidablePred (· ∈ (translSubgroup : Subgroup (∀ i, AffMap (F i)))) :=
  fun g => decidable_of_iff (∀ i, (g i).s = 1) Iff.rfl

theorem transl_mem (w : ∀ i, F i) : transl w ∈ translSubgroup := fun _ => rfl

theorem transl_tvec {g : ∀ i, AffMap (F i)} (hg : g ∈ translSubgroup) : transl (tvec g) = g := by
  funext i
  ext
  · simp [hg i]
  · rfl

theorem tvec_mul_of_mem {g : ∀ i, AffMap (F i)} (hg : g ∈ translSubgroup)
    (h : ∀ i, AffMap (F i)) : tvec (g * h) = tvec g + tvec h := by
  funext i
  simp [hg i, add_comm]

/-- **Conjugation for a slope**: `g τ_w g⁻¹ = τ_{s w}`, `s` the slopes of `g`. -/
theorem conj_transl (g : ∀ i, AffMap (F i)) (w : ∀ i, F i) :
    g * transl w * g⁻¹ = transl (slopeVec g * w) := by
  funext i
  have hs : ((g i).s : F i) ≠ 0 := Units.ne_zero _
  ext
  · simp
  · simp only [Pi.mul_apply, Pi.inv_apply, AffMap.mul_t, AffMap.inv_t, AffMap.mul_s, transl_s,
      transl_t, mul_one, slopeVec_apply, Units.val_inv_eq_inv_val]
    field_simp
    ring

/-- **The commutator** of `g` and `h` is the translation with `i`-component `(u−1)d − (v−1)c` for
`g_i = (u, c)`, `h_i = (v, d)`. -/
theorem commutator_eq_transl (g h : ∀ i, AffMap (F i)) :
    g * h * g⁻¹ * h⁻¹ = transl (fun i => (((g i).s : F i) - 1) * (h i).t -
      (((h i).s : F i) - 1) * (g i).t) := by
  funext i
  have hu : ((g i).s : F i) ≠ 0 := Units.ne_zero _
  have hv : ((h i).s : F i) ≠ 0 := Units.ne_zero _
  ext
  · simp only [Pi.mul_apply, Pi.inv_apply, AffMap.mul_s, AffMap.inv_s, transl_s]
    rw [mul_comm (g i).s (h i).s, mul_assoc, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
  · simp only [Pi.mul_apply, Pi.inv_apply, AffMap.mul_t, AffMap.inv_t, AffMap.mul_s,
      AffMap.inv_s, Units.val_mul, transl_t, Units.val_inv_eq_inv_val]
    field_simp
    ring

end Translations

/-! ### The covering of the translations -/

section Cover

/-- **The covering of §14.3**: for a symmetric `H` with `H H ⊆ Y H` and a subgroup `N`, the set
`H^k ∩ N` lies in `n (H² ∩ N)` for a set `n ⊆ N` of at most `|Y|^{k−1}` elements: one element of
`N` in each translate `yH` meeting `N`, and differences within that translate. -/
theorem exists_transl_cover {G : Type*} [Group G] [DecidableEq G] {H Y : Finset G}
    (hinv : H⁻¹ = H) (hHY : H * H ⊆ Y * H) (N : Subgroup G) [DecidablePred (· ∈ N)] {k : ℕ}
    (hk : k ≠ 0) :
    ∃ n : Finset G, #n ≤ #Y ^ (k - 1) ∧ (∀ x ∈ n, x ∈ N) ∧
      (H ^ k).filter (· ∈ N) ⊆ n * (H ^ 2).filter (· ∈ N) := by
  classical
  have hcov := pow_subset_of_sq hHY hk
  let ν : G → G := fun y => if h : ∃ x ∈ H, y * x ∈ N then y * h.choose else 1
  have hν : ∀ y, ν y ∈ N := by
    intro y
    simp only [ν]
    split_ifs with h
    · exact h.choose_spec.2
    · exact N.one_mem
  refine ⟨(Y ^ (k - 1)).image ν, card_image_le.trans Finset.card_pow_le, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hx
    exact hν y
  · intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨y, hy, x, hx, rfl⟩ := Finset.mem_mul.1 (hcov ht.1)
    have hex : ∃ x ∈ H, y * x ∈ N := ⟨x, hx, ht.2⟩
    have hνy : ν y = y * hex.choose := by simp only [ν]; exact dite_eq_left hex
    refine Finset.mem_mul.2 ⟨ν y, Finset.mem_image_of_mem _ hy, (ν y)⁻¹ * (y * x), ?_,
      by group⟩
    rw [Finset.mem_filter]
    refine ⟨?_, N.mul_mem (N.inv_mem (hν y)) ht.2⟩
    rw [hνy, pow_two]
    have hxy : (y * hex.choose)⁻¹ * (y * x) = hex.choose⁻¹ * x := by group
    rw [hxy]
    refine Finset.mul_mem_mul ?_ hx
    have := Finset.inv_mem_inv hex.choose_spec.1
    rwa [hinv] at this

variable {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)]

/-- **All coordinate projections are small** (§14.3): the `i`-components of the translations in
`H^k` number at most `|Y|^{k−1}` times those of the translations in `H²`. -/
theorem card_tvec_pow_le {H Y : Finset (∀ i, AffMap (F i))} (hinv : H⁻¹ = H)
    (hHY : H * H ⊆ Y * H) {k : ℕ} (hk : k ≠ 0) (i : ι) :
    #(((H ^ k).filter (· ∈ translSubgroup)).image (fun g => (g i).t)) ≤
      #Y ^ (k - 1) * #(((H ^ 2).filter (· ∈ translSubgroup)).image (fun g => (g i).t)) := by
  obtain ⟨n, hn, hnN, hsub⟩ := exists_transl_cover hinv hHY translSubgroup hk
  calc #(((H ^ k).filter (· ∈ translSubgroup)).image (fun g => (g i).t))
      ≤ #(n.image (fun g => (g i).t) +
          ((H ^ 2).filter (· ∈ translSubgroup)).image (fun g => (g i).t)) := by
        apply card_le_card
        intro z hz
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hz
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.1 (hsub ht)
        refine mem_add.2 ⟨(a i).t, mem_image_of_mem _ ha, (b i).t, mem_image_of_mem _ hb, ?_⟩
        simp [hnN a ha i, add_comm]
    _ ≤ #(n.image (fun g => (g i).t)) *
          #(((H ^ 2).filter (· ∈ translSubgroup)).image (fun g => (g i).t)) := card_add_le
    _ ≤ #Y ^ (k - 1) * #(((H ^ 2).filter (· ∈ translSubgroup)).image (fun g => (g i).t)) :=
        Nat.mul_le_mul_right _ (card_image_le.trans hn)

end Cover

/-! ### The count outside `I` -/

section Fibers

/-- At most as many maps of a set take `x` to `y` as the set has slopes. -/
theorem AffMap.card_fiber_le_slopes {K : Type*} [Field K] [DecidableEq K]
    (H' : Finset (AffMap K)) (x y : K) :
    #(H'.filter (fun g => g • x = y)) ≤ #(H'.image (fun g => g.s)) := by
  apply card_le_card_of_injOn (fun g => g.s)
  · intro g hg
    exact mem_image_of_mem _ (mem_filter.1 hg).1
  · intro g hg g' hg' hs
    have h1 := (mem_filter.1 hg).2
    have h2 := (mem_filter.1 hg').2
    rw [AffMap.smul_def] at h1 h2
    have hs' : g.s = g'.s := hs
    refine AffMap.ext hs' ?_
    rw [hs'] at h1
    linear_combination h1 - h2

/-- **The commutator count of §14.3**: given `h₁ = (u, c)` and an input `x` with
`(u − 1)x + c ≠ 0`, the maps `(v, d)` of a set taking `x` to `y` are at most as many as the
values `(u − 1)d − (v − 1)c` over the set. -/
theorem AffMap.card_fiber_le_comm {K : Type*} [Field K] [DecidableEq K] (H' : Finset (AffMap K))
    (h₁ : AffMap K) (x y : K) (hx : ((h₁.s : K) - 1) * x + h₁.t ≠ 0) (T : Finset K)
    (hT : ∀ g ∈ H', ((h₁.s : K) - 1) * g.t - ((g.s : K) - 1) * h₁.t ∈ T) :
    #(H'.filter (fun g => g • x = y)) ≤ #T := by
  apply card_le_card_of_injOn (fun g => ((h₁.s : K) - 1) * g.t - ((g.s : K) - 1) * h₁.t)
  · intro g hg
    exact hT g (mem_filter.1 hg).1
  · intro g hg g' hg' heq
    have h1 := (mem_filter.1 hg).2
    have h2 := (mem_filter.1 hg').2
    rw [AffMap.smul_def] at h1 h2
    have heq' : ((h₁.s : K) - 1) * g.t - ((g.s : K) - 1) * h₁.t =
        ((h₁.s : K) - 1) * g'.t - ((g'.s : K) - 1) * h₁.t := heq
    have hprod : ((g.s : K) - g'.s) * (((h₁.s : K) - 1) * x + h₁.t) = 0 := by
      linear_combination (-1 : K) * heq' + ((h₁.s : K) - 1) * h1 - ((h₁.s : K) - 1) * h2
    have hs : (g.s : K) = g'.s := by
      rcases mul_eq_zero.1 hprod with h0 | h0
      · exact sub_eq_zero.1 h0
      · exact absurd h0 hx
    refine AffMap.ext (Units.ext hs) ?_
    rw [hs] at h1
    linear_combination h1 - h2

variable {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)]

/-- For `g, h ∈ H` (symmetric), the commutator `ghg⁻¹h⁻¹` is a translation in `H⁴`. -/
theorem comm_mem_pow_four {H : Finset (∀ i, AffMap (F i))} (hinv : H⁻¹ = H)
    {g h : ∀ i, AffMap (F i)} (hg : g ∈ H) (hh : h ∈ H) :
    g * h * g⁻¹ * h⁻¹ ∈ (H ^ 4).filter (· ∈ translSubgroup) := by
  refine mem_filter.2 ⟨?_, ?_⟩
  · have hg' : g⁻¹ ∈ H := by have := Finset.inv_mem_inv hg; rwa [hinv] at this
    have hh' : h⁻¹ ∈ H := by have := Finset.inv_mem_inv hh; rwa [hinv] at this
    have h4 : (4 : ℕ) = 1 + 1 + 1 + 1 := rfl
    rw [h4, pow_add, pow_add, pow_add, pow_one]
    exact Finset.mul_mem_mul (Finset.mul_mem_mul (Finset.mul_mem_mul hg hh) hg') hh'
  · rw [commutator_eq_transl]
    exact transl_mem _

/-- **The count outside `I` when `T_i` is small** (§14.3): for `h₁ ∈ H` with `h₁` at `i` equal to
`z ↦ uz + c` and an input `x` with `(u − 1)x + c ≠ 0`, the maps at `i` of elements of `H` taking
`x` to `y` are at most as many as the `i`-components of the translations in `H⁴`. -/
theorem card_fiber_le_of_comm {H : Finset (∀ i, AffMap (F i))} (hinv : H⁻¹ = H)
    {h₁ : ∀ i, AffMap (F i)} (hh₁ : h₁ ∈ H) (i : ι) (x y : F i)
    (hx : (((h₁ i).s : F i) - 1) * x + (h₁ i).t ≠ 0) :
    #((H.image (· i)).filter (fun g => g • x = y)) ≤
      #(((H ^ 4).filter (· ∈ translSubgroup)).image (fun g => (g i).t)) := by
  apply AffMap.card_fiber_le_comm _ (h₁ i) x y hx
  intro g hg
  obtain ⟨h, hh, rfl⟩ := mem_image.1 hg
  refine mem_image.2 ⟨h₁ * h * h₁⁻¹ * h⁻¹, comm_mem_pow_four hinv hh₁ hh, ?_⟩
  rw [commutator_eq_transl]
  rfl

end Fibers

/-! ### Bounded expressions in the slopes -/

section Expressions

variable {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)]
  {H : Finset (∀ i, AffMap (F i))}

/-- **Bounded expressions of cost `c`** in the slopes of `H` (§14.3): the vectors `λ` such that
multiplying by `λ` takes every translation in `H^k` to a translation in `H^{ck}`. -/
def bexpr (H : Finset (∀ i, AffMap (F i))) (c : ℕ) : Set (∀ i, F i) :=
  {l | ∀ k, ∀ t ∈ H ^ k, t ∈ translSubgroup → transl (l * tvec t) ∈ H ^ (c * k)}

theorem zero_mem_bexpr (h1 : (1 : ∀ i, AffMap (F i)) ∈ H) : (0 : ∀ i, F i) ∈ bexpr H 1 := by
  intro k t _ _
  rw [zero_mul, transl_zero]
  exact Finset.one_mem_pow h1

theorem one_mem_bexpr : (1 : ∀ i, F i) ∈ bexpr H 1 := by
  intro k t ht htN
  simp only [one_mul]
  rw [transl_tvec htN]
  exact ht

theorem add_mem_bexpr {c d : ℕ} {l l' : ∀ i, F i} (hl : l ∈ bexpr H c)
    (hl' : l' ∈ bexpr H d) : l + l' ∈ bexpr H (c + d) := by
  intro k t ht htN
  simp only [add_mul]
  rw [transl_add, pow_add]
  exact Finset.mul_mem_mul (hl k t ht htN) (hl' k t ht htN)

theorem mul_mem_bexpr {c d : ℕ} {l l' : ∀ i, F i} (hl : l ∈ bexpr H c)
    (hl' : l' ∈ bexpr H d) : l * l' ∈ bexpr H (c * d) := by
  intro k t ht htN
  have h3 := hl (d * k) _ (hl' k t ht htN) (transl_mem _)
  rw [tvec_transl] at h3
  have e1 : l * l' * tvec t = l * (l' * tvec t) := mul_assoc _ _ _
  have e2 : c * d * k = c * (d * k) := Nat.mul_assoc _ _ _
  rw [e1, e2]
  exact h3

theorem neg_mem_bexpr (hinv : H⁻¹ = H) {c : ℕ} {l : ∀ i, F i} (hl : l ∈ bexpr H c) :
    -l ∈ bexpr H c := by
  intro k t ht htN
  rw [neg_mul, transl_neg]
  have := Finset.inv_mem_inv (hl k t ht htN)
  rwa [← inv_pow, hinv] at this

theorem sub_mem_bexpr (hinv : H⁻¹ = H) {c d : ℕ} {l l' : ∀ i, F i} (hl : l ∈ bexpr H c)
    (hl' : l' ∈ bexpr H d) : l - l' ∈ bexpr H (c + d) := by
  rw [sub_eq_add_neg]
  exact add_mem_bexpr hl (neg_mem_bexpr hinv hl')

theorem bexpr_mono (h1 : (1 : ∀ i, AffMap (F i)) ∈ H) {c c' : ℕ} (hcc : c ≤ c') :
    bexpr H c ⊆ bexpr H c' := by
  intro l hl k t ht htN
  exact Finset.pow_subset_pow_right h1 (Nat.mul_le_mul_right k hcc) (hl k t ht htN)

/-- **Conjugation for a slope**: the slopes of an element of `H` form an expression of cost `3`. -/
theorem slopeVec_mem_bexpr (h1 : (1 : ∀ i, AffMap (F i)) ∈ H) (hinv : H⁻¹ = H)
    {h : ∀ i, AffMap (F i)} (hh : h ∈ H) : slopeVec h ∈ bexpr H 3 := by
  intro k t ht htN
  rw [← conj_transl, transl_tvec htN]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, Finset.mem_one] at ht
    subst ht
    rw [mul_one, mul_inv_cancel, Nat.mul_zero, pow_zero]
    exact Finset.mem_one.2 rfl
  · have hh' : h⁻¹ ∈ H := by have := Finset.inv_mem_inv hh; rwa [hinv] at this
    have hmem : h * t * h⁻¹ ∈ H ^ (1 + k + 1) := by
      rw [pow_add, pow_add, pow_one]
      exact Finset.mul_mem_mul (Finset.mul_mem_mul hh ht) hh'
    exact Finset.pow_subset_pow_right h1 (by omega) hmem

/-- **The bound replacing (14.6)**: if `H²` has a translation `t₀` with `t₀_i ≠ 0`, the values at
`i` of expressions of cost `c` are at most as many as the `i`-components of the translations in
`H^{2c}`: multiplying `t₀` by them is injective at `i`. -/
theorem card_le_of_bexpr {c : ℕ} {i : ι} {t₀ : ∀ i, AffMap (F i)} (ht₀ : t₀ ∈ H ^ 2)
    (ht₀N : t₀ ∈ translSubgroup) (ht₀i : (t₀ i).t ≠ 0) (A : Finset (F i))
    (hA : ∀ a ∈ A, ∃ l ∈ bexpr H c, l i = a) :
    #A ≤ #(((H ^ (2 * c)).filter (· ∈ translSubgroup)).image (fun g => (g i).t)) := by
  apply card_le_card_of_injOn (fun a => a * (t₀ i).t)
  · intro a ha
    obtain ⟨l, hl, rfl⟩ := hA a ha
    have hmem := hl 2 t₀ ht₀ ht₀N
    rw [Nat.mul_comm] at hmem
    exact mem_image.2 ⟨transl (l * tvec t₀), mem_filter.2 ⟨hmem, transl_mem _⟩, rfl⟩
  · intro a _ b _ hab
    exact mul_right_cancel₀ ht₀i hab

end Expressions

end ArithmeticRigidity.AssertionB
