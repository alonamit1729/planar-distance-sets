/-
Section 14.3 of Price's manuscript (Hexagon 2612.03581v1), the end: growth at a coordinate of `I`,
separation of the coordinates, translations purely at one coordinate, and the slopes in the prime
field.

Section 14.3: "Thus every element of `E_i` is represented by a bounded expression, uniformly in `P`.
For `i, j ∈ I`, `i ≠ j`, there is a bounded expression in slope tuples whose `j`-component is zero
and whose `i`-component is nonzero. Otherwise the `i`-value of an expression representing any
element of `E_j` would be well-defined, by taking differences. Taking sums and products and
subtracting their representatives would give a unital field homomorphism `E_j → E_i`, impossible
in distinct characteristics. More explicitly, fix representatives `A_t` of the members `t ∈ E_j` by
expressions in slope tuples. Among `A_0, A_1 − 1, A_{t+t'} − A_t − A_{t'}, A_{tt'} − A_tA_{t'}` some
expression must be nonzero at `i`. All are zero at `j` and have bounded length. For `j ∉ I` with
`|U_j| = P^{o(1)}`, two slope tuples give a difference with the same zero and nonzero requirements
by pigeonhole. Multiply these expressions, then multiply by a variable bounded expression taking
all values of `E_i` in projection `i`. Apply to a fixed vector of `T` nonzero at `i`. This yields
translations in `H^{O(1)}` whose `i`-values fill a nonzero multiple of `E_i`, with zero at all other
coordinates except possibly those with `|T_j| = P^{o(1)}`. At those coordinates there are only
`P^{o(1)}` joint possibilities by the covering at the start of this section. Fixing the latter
values and taking differences with a single translation yields a set `D_i` of at least
`|E_i|P^{−o(1)}` translations purely at `i`, still in a bounded power of `H`. For any such set
`D_i`, `|D_i| ≤ p_iP^{o(1)}`. In fact `BD_i` has size at most `|B|P^{o(1)}`, so at least
`|D_i|P^{−o(1)}` different maps of `B` agree up to a right translation at `i`, by counting product
representations. For a fixed `g`, summing `⟨gv|f|, |f|⟩` over all translations `v` at `i` gives at
most `‖f‖₁‖(|f|)_{[m]∖{i}}‖_∞ ≤ rp_iP^{o(1)}`. ... Since `|E_i|` is a positive power of `p_i`, it
is `p_i`. This proves the assertion about `V_i, D_i`."

THIS FILE (Claude), in `G = ∀ i, AffMap (F i)` with `H ∋ 1` symmetric and `H H ⊆ Y H`:
* `bval H c i`: the values at `i` of the bounded expressions of cost `c`; closed under `0, 1, +, ×,
  −` with the costs of `bexpr` (`zero_mem_bval`, …, `bval_mono`), and the slopes at `i` of the
  elements of `H` have cost `3` (`slope_mem_bval`).
* `stepSet_subset_bval`: a growth step multiplies the cost `c` by at most `16c²`; `growCost j` (`3`,
  then `c ↦ 16c³`) bounds the cost of the sets `growIter (slopeSet H i) j` started from
  `A₀ = U_i ∪ {0, 1}` (`slopeSet`, `growIter_subset_bval`).
* `card_growIter_le`: with a translation of `H²` nonzero at `i`, these sets have at most
  `|Y|^{2c_J}|H|` elements for `j ≤ J` (the bound replacing (14.6) and the covering);
  `exists_closed_bval`: **the growth at `i`**: if `|Y|^{2c_J}|H| < 2(|A₀|/2)^{2^J}`, some set
  `E ⊇ U_i ∪ {0, 1}` at `i`, closed under sums and products, consists of values of expressions of
  cost `c_{J+1}`.
* `exists_sep_of_char`: **separation of two coordinates of distinct characteristics**: if the
  natural numbers at `k` are values of expressions of cost `c`, an expression of cost `2c + 1`
  vanishes at `k` and not at `j` (the manuscript's field homomorphism, with the representatives of
  `0` and of `n + 1` minus those of `n` and `1`).
* `exists_sep_of_slopes`: **separation by slopes**: if `H` has fewer slopes at `k` than at `j`, the
  difference of two slope vectors (cost `6`) vanishes at `k` and not at `j`.
* `prod_mem_bexpr`: a product of `n` expressions of cost `c` has cost `cⁿ`.
* `exists_pure_transl_of_sep`: **translations purely at one coordinate**: an expression `μ`
  vanishing on the separated coordinates, a translation `t₀ ∈ H²` nonzero at `j` and a set `E` of
  values at `j` give, after a pigeonhole over the coordinates where the translations of `H²` vanish,
  a set `D` of translations of `H^{4c_Ec_μ}` purely at `j`, with `j`-components `(e − e₀)μ_jt₀_j`
  and `|E| ≤ |D| (|Y|^{2c_Ec_μ})^m`.
* `card_mul_pure_le`: **translations at one coordinate are few**: if every map of `B` has
  `∑_x u(x)u(bx) ≥ θ` and `D` consists of translations purely at `i`, then
  `|B||D|θ ≤ |BD| ‖u‖₁ M_i`, `M_i` the largest sum of `|u|` on a line in direction `i`.
* `exists_pure_transl`: **§14.3 at one coordinate of `I`**: when
  `|Y|^{4c_Ec_μ}|H| ‖u‖₁M_j (|Y|^{2c_Ec_μ})^m < p_j² θ|B|` for `B ⊆ x₀H`, the slopes of `H` at `j`
  lie in the prime field and some `D ⊆ H^{4c_Ec_μ}` of translations purely at `j`, with
  `j`-components on one line, has `p_j ≤ |D|(|Y|^{2c_Ec_μ})^m`.
* `largeCoords H Pτ`: **the coordinates `I`**: at least `Pτ` slopes and a translation of `H²`
  nonzero there; `pureCost J m = c(2c + 1)^m`, `c = growCost (J + 1)`.
* `exists_pure_transl_all`: **§14.3 at every coordinate of `I`**: if
  `|Y|^{2c_J}|H| < 2(Pτ/2)^{2^J}` and the inequality of `exists_pure_transl` holds at every `j`,
  then at each `j ∈ I` the slopes of `H` lie in the prime field and there are a direction `e_j ≠ 0`
  and translations `D_j ⊆ H^{4c}` purely at `j`, on the line `F_{p_j}e_j`, with
  `p_j ≤ |D_j|(|Y|^{2c})^m`, `c = pureCost J m`. The manuscript's subsequence limits are not
  needed: one scale `Pτ` separates `I` from the other coordinates, which have fewer than `Pτ` slopes
  or no translation of `H²` nonzero there (these are counted in §14.4).
-/
import ArithmeticRigidity.AssertionB.Translations
import ArithmeticRigidity.AssertionB.FieldGrowth

open Finset
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

/-! ### Values of bounded expressions at one coordinate -/

section Values

variable {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)]
  {H : Finset (∀ i, AffMap (F i))}

/-- The values at `i` of the bounded expressions of cost `c`. -/
def bval (H : Finset (∀ i, AffMap (F i))) (c : ℕ) (i : ι) : Set (F i) :=
  {a | ∃ l ∈ bexpr H c, l i = a}

theorem zero_mem_bval (h1 : (1 : ∀ i, AffMap (F i)) ∈ H) (i : ι) : (0 : F i) ∈ bval H 1 i :=
  ⟨0, zero_mem_bexpr h1, rfl⟩

theorem one_mem_bval (i : ι) : (1 : F i) ∈ bval H 1 i := ⟨1, one_mem_bexpr, rfl⟩

theorem add_mem_bval {c d : ℕ} {i : ι} {a b : F i} (ha : a ∈ bval H c i)
    (hb : b ∈ bval H d i) : a + b ∈ bval H (c + d) i := by
  obtain ⟨l, hl, rfl⟩ := ha
  obtain ⟨l', hl', rfl⟩ := hb
  exact ⟨l + l', add_mem_bexpr hl hl', rfl⟩

theorem mul_mem_bval {c d : ℕ} {i : ι} {a b : F i} (ha : a ∈ bval H c i)
    (hb : b ∈ bval H d i) : a * b ∈ bval H (c * d) i := by
  obtain ⟨l, hl, rfl⟩ := ha
  obtain ⟨l', hl', rfl⟩ := hb
  exact ⟨l * l', mul_mem_bexpr hl hl', rfl⟩

theorem sub_mem_bval (hinv : H⁻¹ = H) {c d : ℕ} {i : ι} {a b : F i} (ha : a ∈ bval H c i)
    (hb : b ∈ bval H d i) : a - b ∈ bval H (c + d) i := by
  obtain ⟨l, hl, rfl⟩ := ha
  obtain ⟨l', hl', rfl⟩ := hb
  exact ⟨l - l', sub_mem_bexpr hinv hl hl', rfl⟩

theorem bval_mono (h1 : (1 : ∀ i, AffMap (F i)) ∈ H) {c c' : ℕ} (hcc : c ≤ c') (i : ι) :
    bval H c i ⊆ bval H c' i := by
  rintro a ⟨l, hl, rfl⟩
  exact ⟨l, bexpr_mono h1 hcc hl, rfl⟩

theorem slope_mem_bval (h1 : (1 : ∀ i, AffMap (F i)) ∈ H) (hinv : H⁻¹ = H)
    {h : ∀ i, AffMap (F i)} (hh : h ∈ H) (i : ι) : ((h i).s : F i) ∈ bval H 3 i :=
  ⟨slopeVec h, slopeVec_mem_bexpr h1 hinv hh, rfl⟩

/-- **A growth step multiplies the cost by at most `16c²`**: the members `xp + qy` of
`stepSet A` cost `c + 8c² + 8c² + c ≤ 16c³`. -/
theorem stepSet_subset_bval (hinv : H⁻¹ = H) {c : ℕ} {i : ι} {A : Finset (F i)}
    (hA : ∀ a ∈ A, a ∈ bval H c i) : ∀ x ∈ stepSet A, x ∈ bval H (16 * c ^ 3) i := by
  have hd : ∀ x ∈ A - A, x ∈ bval H (2 * c) i := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.1 hx
    have := sub_mem_bval hinv (hA a ha) (hA b hb)
    rwa [← two_mul] at this
  have hq : ∀ x ∈ qset A, x ∈ bval H (8 * c ^ 2) i := by
    intro x hx
    obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.1 hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 hp
    obtain ⟨a', ha', b', hb', rfl⟩ := Finset.mem_mul.1 hq
    have := add_mem_bval (mul_mem_bval (hd a ha) (hd b hb)) (mul_mem_bval (hd a' ha') (hd b' hb'))
    have e : 2 * c * (2 * c) + 2 * c * (2 * c) = 8 * c ^ 2 := by ring
    rwa [e] at this
  intro x hx
  obtain ⟨p, hp, q, hq', rfl⟩ := Finset.mem_add.1 hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 hp
  obtain ⟨a', ha', b', hb', rfl⟩ := Finset.mem_mul.1 hq'
  have := add_mem_bval (mul_mem_bval (hA a ha) (hq b hb)) (mul_mem_bval (hq a' ha') (hA b' hb'))
  have e : c * (8 * c ^ 2) + 8 * c ^ 2 * c = 16 * c ^ 3 := by ring
  rwa [e] at this

/-- The costs of the growth steps at one coordinate: `3` for `A₀ = U_i ∪ {0, 1}`, then
`c ↦ 16c³`. -/
def growCost : ℕ → ℕ
  | 0 => 3
  | j + 1 => 16 * growCost j ^ 3

theorem one_le_growCost : ∀ j, 1 ≤ growCost j
  | 0 => by simp [growCost]
  | j + 1 => by
      have h := one_le_growCost j
      have h3 : 1 ≤ growCost j ^ 3 := Nat.one_le_pow _ _ (by omega)
      simp only [growCost]
      omega

theorem growCost_mono {j j' : ℕ} (hjj : j ≤ j') : growCost j ≤ growCost j' := by
  induction hjj with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i n _
    have h := one_le_growCost n
    have h3 : growCost n ≤ growCost n ^ 3 := Nat.le_self_pow (by norm_num) _
    simp only [growCost]
    omega

/-- The start of the growth at `i`: the slopes of `H` at `i` with `0` and `1`. -/
def slopeSet (H : Finset (∀ i, AffMap (F i))) (i : ι) : Finset (F i) :=
  insert 0 (insert 1 (H.image (fun h => ((h i).s : F i))))

omit [Fintype ι] in
theorem zero_mem_slopeSet (i : ι) : (0 : F i) ∈ slopeSet H i := mem_insert_self _ _

omit [Fintype ι] in
theorem one_mem_slopeSet (i : ι) : (1 : F i) ∈ slopeSet H i :=
  mem_insert_of_mem (mem_insert_self _ _)

omit [Fintype ι] in
theorem slope_mem_slopeSet {h : ∀ i, AffMap (F i)} (hh : h ∈ H) (i : ι) :
    ((h i).s : F i) ∈ slopeSet H i :=
  mem_insert_of_mem (mem_insert_of_mem (mem_image.2 ⟨h, hh, rfl⟩))

omit [Fintype ι] in
theorem card_slopes_le_card_slopeSet (i : ι) :
    #(H.image (fun h => ((h i).s : F i))) ≤ #(slopeSet H i) :=
  card_le_card (fun _ hx => mem_insert_of_mem (mem_insert_of_mem hx))

/-- The sets of the growth at `i` consist of values of expressions of cost `growCost j`. -/
theorem growIter_subset_bval (h1 : (1 : ∀ i, AffMap (F i)) ∈ H) (hinv : H⁻¹ = H) (i : ι) :
    ∀ j, ∀ x ∈ growIter (slopeSet H i) j, x ∈ bval H (growCost j) i
  | 0 => by
      intro x hx
      simp only [growIter, slopeSet, mem_insert, mem_image] at hx
      have h3 : 1 ≤ growCost 0 := one_le_growCost 0
      rcases hx with rfl | rfl | ⟨h, hh, rfl⟩
      · exact bval_mono h1 h3 i (zero_mem_bval h1 i)
      · exact bval_mono h1 h3 i (one_mem_bval i)
      · exact slope_mem_bval h1 hinv hh i
  | j + 1 => by
      intro x hx
      exact stepSet_subset_bval hinv (growIter_subset_bval h1 hinv i j) x hx

end Values

/-! ### Growth at one coordinate -/

section Growth

variable {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)]
  {H Y : Finset (∀ i, AffMap (F i))}

theorem one_le_card_of_sq (h1 : (1 : ∀ i, AffMap (F i)) ∈ H) (hHY : H * H ⊆ Y * H) :
    1 ≤ #Y := by
  have h11 : (1 : ∀ i, AffMap (F i)) ∈ H * H := by
    simpa using Finset.mul_mem_mul h1 h1
  obtain ⟨y, hy, _, _, _⟩ := Finset.mem_mul.1 (hHY h11)
  exact Finset.card_pos.2 ⟨y, hy⟩

/-- **The sizes in the growth at `i`**: with a translation `t₀ ∈ H²` nonzero at `i`, the sets
after `j ≤ J` steps have at most `|Y|^{2c_J}|H|` elements (the bound replacing (14.6), then the
covering of the translations). -/
theorem card_growIter_le (h1 : (1 : ∀ i, AffMap (F i)) ∈ H) (hinv : H⁻¹ = H)
    (hHY : H * H ⊆ Y * H) {i : ι} {t₀ : ∀ i, AffMap (F i)} (ht₀ : t₀ ∈ H ^ 2)
    (ht₀N : t₀ ∈ translSubgroup) (ht₀i : (t₀ i).t ≠ 0) {J j : ℕ} (hj : j ≤ J) :
    #(growIter (slopeSet H i) j) ≤ #Y ^ (2 * growCost J) * #H := by
  have hY := one_le_card_of_sq h1 hHY
  have hc := one_le_growCost j
  have h2 := card_le_of_bexpr ht₀ ht₀N ht₀i (growIter (slopeSet H i) j)
    (growIter_subset_bval h1 hinv i j)
  have h3 := card_tvec_pow_le hinv hHY (k := 2 * growCost j) (by omega) i
  have h4 : #(((H ^ 2).filter (· ∈ translSubgroup)).image (fun g => (g i).t)) ≤ #Y * #H := by
    calc _ ≤ #((H ^ 2).filter (· ∈ translSubgroup)) := card_image_le
      _ ≤ #(H ^ 2) := card_filter_le _ _
      _ ≤ #(Y * H) := card_le_card (by rw [pow_two]; exact hHY)
      _ ≤ #Y * #H := card_mul_le
  have h5 : #Y ^ (2 * growCost j - 1) * (#Y * #H) = #Y ^ (2 * growCost j) * #H := by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * growCost j)]
  have h6 : #Y ^ (2 * growCost j) ≤ #Y ^ (2 * growCost J) :=
    Nat.pow_le_pow_right hY (by have := growCost_mono hj; omega)
  calc #(growIter (slopeSet H i) j) ≤ _ := h2
    _ ≤ _ := h3
    _ ≤ #Y ^ (2 * growCost j - 1) * (#Y * #H) := Nat.mul_le_mul_left _ h4
    _ = #Y ^ (2 * growCost j) * #H := h5
    _ ≤ #Y ^ (2 * growCost J) * #H := Nat.mul_le_mul_right _ h6

/-- **The growth at `i`** (§14.3): if `H²` has a translation `t₀` nonzero at `i` and
`|Y|^{2c_J}|H| < 2(|A₀|/2)^{2^J}` for `A₀ = U_i ∪ {0, 1}`, some set `E ⊇ A₀` at `i`, closed under
sums and products, consists of values at `i` of expressions of cost `c_{J+1}`. -/
theorem exists_closed_bval (h1 : (1 : ∀ i, AffMap (F i)) ∈ H) (hinv : H⁻¹ = H)
    (hHY : H * H ⊆ Y * H) {i : ι} {t₀ : ∀ i, AffMap (F i)} (ht₀ : t₀ ∈ H ^ 2)
    (ht₀N : t₀ ∈ translSubgroup) (ht₀i : (t₀ i).t ≠ 0) {J : ℕ}
    (hbig : ((#Y ^ (2 * growCost J) * #H : ℕ) : ℝ) <
      2 * ((#(slopeSet H i) : ℝ) / 2) ^ (2 ^ J)) :
    ∃ E : Finset (F i), slopeSet H i ⊆ E ∧ (∀ x ∈ E, ∀ y ∈ E, x + y ∈ E ∧ x * y ∈ E) ∧
      ∀ e ∈ E, e ∈ bval H (growCost (J + 1)) i := by
  obtain ⟨E, hAE, hcl, hEsub⟩ := exists_subfield_of_growth (zero_mem_slopeSet (H := H) i)
    (one_mem_slopeSet (H := H) i) (J := J) (M := ((#Y ^ (2 * growCost J) * #H : ℕ) : ℝ))
    (fun j hj => by exact_mod_cast card_growIter_le h1 hinv hHY ht₀ ht₀N ht₀i hj) hbig
  exact ⟨E, hAE, hcl, fun e he => growIter_subset_bval h1 hinv i (J + 1) e (hEsub he)⟩

end Growth

/-! ### Separation of the coordinates -/

section Separation

variable {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)]
  {H : Finset (∀ i, AffMap (F i))}

/-- **Separation of two coordinates of distinct characteristics** (§14.3): if every natural number
at `k` is the value of an expression of cost `c`, some expression of cost `2c + 1` vanishes at `k`
and not at `j`. Otherwise the representatives `R_n` of `n` would have `R_0 = 0` and
`R_{n+1} = R_n + 1` at `j`, so `R_n = n` at `j`; as `p_k = 0` at `k`, `p_k = 0` in `F_j`. -/
theorem exists_sep_of_char (h1 : (1 : ∀ i, AffMap (F i)) ∈ H) (hinv : H⁻¹ = H) {c : ℕ}
    {j k : ι} (hpk : (ringChar (F k)).Prime) (hjk : ringChar (F j) ≠ ringChar (F k))
    (hk : ∀ n : ℕ, (n : F k) ∈ bval H c k) :
    ∃ σ ∈ bexpr H (2 * c + 1), σ k = 0 ∧ σ j ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  let R : F k → (∀ i, F i) := fun e => if h : e ∈ bval H c k then h.choose else 0
  have hR : ∀ n : ℕ, R (n : F k) ∈ bexpr H c ∧ R (n : F k) k = (n : F k) := by
    intro n
    have h := hk n
    have hRn : R (n : F k) = h.choose := by simp only [R]; exact dite_eq_left h
    rw [hRn]
    exact h.choose_spec
  have hval : ∀ n : ℕ, R (n : F k) j = (n : F j) := by
    intro n
    induction n with
    | zero =>
      have h0 := hR 0
      have hmem : R ((0 : ℕ) : F k) ∈ bexpr H (2 * c + 1) := bexpr_mono h1 (by omega) h0.1
      have := hcon _ hmem (by rw [h0.2, Nat.cast_zero])
      rw [this, Nat.cast_zero]
    | succ n ih =>
      have hn := hR n
      have hn1 := hR (n + 1)
      have hσ : R ((n + 1 : ℕ) : F k) - R (n : F k) - 1 ∈ bexpr H (2 * c + 1) := by
        have := sub_mem_bexpr hinv (sub_mem_bexpr hinv hn1.1 hn.1) (one_mem_bexpr (H := H))
        rwa [← two_mul] at this
      have hσk : (R ((n + 1 : ℕ) : F k) - R (n : F k) - 1) k = 0 := by
        simp only [Pi.sub_apply, Pi.one_apply, hn1.2, hn.2]
        push_cast
        ring
      have hσj := hcon _ hσ hσk
      simp only [Pi.sub_apply, Pi.one_apply] at hσj
      rw [show ((n + 1 : ℕ) : F j) = (n : F j) + 1 from Nat.cast_succ n]
      linear_combination hσj + ih
  have hp := hval (ringChar (F k))
  have h0 := hval 0
  rw [ringChar.Nat.cast_ringChar] at hp
  simp only [Nat.cast_zero] at h0
  rw [h0] at hp
  have hdvd : ringChar (F j) ∣ ringChar (F k) := ringChar.dvd hp.symm
  rcases (Nat.dvd_prime hpk).1 hdvd with h | h
  · exact CharP.ringChar_ne_one h
  · exact hjk h

/-- **Separation by slopes** (§14.3): if `H` has fewer slopes at `k` than at `j`, two of its
elements have equal slopes at `k` and different slopes at `j`; the difference of their slope
vectors is an expression of cost `6` vanishing at `k` and not at `j`. -/
theorem exists_sep_of_slopes (h1 : (1 : ∀ i, AffMap (F i)) ∈ H) (hinv : H⁻¹ = H) {j k : ι}
    (hlt : #(H.image (fun h => ((h k).s : F k))) < #(H.image (fun h => ((h j).s : F j)))) :
    ∃ σ ∈ bexpr H 6, σ k = 0 ∧ σ j ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hfun : ∀ h ∈ H, ∀ h' ∈ H, ((h k).s : F k) = (h' k).s → ((h j).s : F j) = (h' j).s := by
    intro h hh h' hh' hkk
    have hσ : slopeVec h - slopeVec h' ∈ bexpr H 6 :=
      sub_mem_bexpr hinv (slopeVec_mem_bexpr h1 hinv hh) (slopeVec_mem_bexpr h1 hinv hh')
    have := hcon _ hσ (by simp [hkk])
    simpa [sub_eq_zero] using this
  let φ : F k → F j := fun a =>
    if h : ∃ g ∈ H, ((g k).s : F k) = a then ((h.choose j).s : F j) else 0
  have hsub : H.image (fun h => ((h j).s : F j)) ⊆
      (H.image (fun h => ((h k).s : F k))).image φ := by
    intro b hb
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hb
    refine mem_image.2 ⟨((h k).s : F k), mem_image.2 ⟨h, hh, rfl⟩, ?_⟩
    have hex : ∃ g ∈ H, ((g k).s : F k) = (h k).s := ⟨h, hh, rfl⟩
    have hφ : φ ((h k).s : F k) = ((hex.choose j).s : F j) := by
      simp only [φ]; exact dite_eq_left hex
    rw [hφ]
    exact hfun _ hex.choose_spec.1 _ hh hex.choose_spec.2
  have := (card_le_card hsub).trans card_image_le
  omega

/-- A product of `n` expressions of cost `c` has cost `cⁿ`. -/
theorem prod_mem_bexpr {κ : Type*} (s : Finset κ)
    {σ : κ → ∀ i, F i} {c : ℕ} (hσ : ∀ k ∈ s, σ k ∈ bexpr H c) :
    ∏ k ∈ s, σ k ∈ bexpr H (c ^ #s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one_mem_bexpr (H := H))
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ']
    exact mul_mem_bexpr (hσ a (mem_insert_self a s))
      (ih (fun k hk => hσ k (mem_insert_of_mem hk)))

end Separation

/-! ### Translations purely at one coordinate -/

section Pure

variable {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)]
  {H Y : Finset (∀ i, AffMap (F i))}

/-- **Translations purely at one coordinate** (§14.3): let `μ` be an expression of cost `c_μ`
vanishing on a set `Sep` of coordinates and not at `j`, `t₀ ∈ H²` a translation nonzero at `j`,
and `E` a nonempty set of values at `j` of expressions `λ_e` of cost `c_E`, where the translations
of `H²` vanish at the coordinates outside `Sep` other than `j`. The translations `τ_{λ_e μ t₀}` lie
in `H^{2c_Ec_μ}` and take at most `|Y|^{2c_Ec_μ}` values at each of those coordinates; fixing them
by pigeonhole and taking differences with one of them, `τ_{λ_{e₀} μ t₀}`, gives a set `D` of
translations of `H^{4c_Ec_μ}` purely at `j`, with `j`-components `(e − e₀)μ_jt₀_j`, and
`|E| ≤ |D|(|Y|^{2c_Ec_μ})^m`. -/
theorem exists_pure_transl_of_sep (h1 : (1 : ∀ i, AffMap (F i)) ∈ H) (hinv : H⁻¹ = H)
    (hHY : H * H ⊆ Y * H) {j : ι} {Sep : Finset ι} {cE cμ : ℕ} (hcE : 1 ≤ cE) (hcμ : 1 ≤ cμ)
    {μ : ∀ i, F i} (hμ : μ ∈ bexpr H cμ) (hμj : μ j ≠ 0) (hμS : ∀ k ∈ Sep, μ k = 0)
    {t₀ : ∀ i, AffMap (F i)} (ht₀ : t₀ ∈ H ^ 2) (ht₀N : t₀ ∈ translSubgroup)
    (ht₀j : (t₀ j).t ≠ 0)
    (hZ : ∀ k, k ∉ Sep → k ≠ j → ∀ t ∈ H ^ 2, t ∈ translSubgroup → (t k).t = 0)
    {E : Finset (F j)} (hEne : E.Nonempty) (hE : ∀ e ∈ E, e ∈ bval H cE j) :
    ∃ e₀ ∈ E, ∃ D : Finset (∀ i, AffMap (F i)), D ⊆ H ^ (4 * (cE * cμ)) ∧
      (∀ d ∈ D, d ∈ translSubgroup ∧ (∀ k, k ≠ j → (d k).t = 0) ∧
        ∃ e ∈ E, (d j).t = (e - e₀) * (μ j * (t₀ j).t)) ∧
      #E ≤ #D * (#Y ^ (2 * (cE * cμ))) ^ Fintype.card ι := by
  classical
  have hY := one_le_card_of_sq h1 hHY
  have hE' : ∀ e ∈ E, ∃ l ∈ bexpr H cE, l j = e := hE
  choose! lam hlam hlamj using hE'
  set c := cE * cμ with hc
  have hc1 : 1 ≤ c := le_trans (by norm_num) (Nat.mul_le_mul hcE hcμ)
  set w : F j → (∀ i, F i) := fun e => lam e * μ * tvec t₀ with hw
  have hwk : ∀ e k, w e k = lam e k * μ k * (t₀ k).t := fun e k => rfl
  have hτ : ∀ e ∈ E, transl (w e) ∈ H ^ (c * 2) := fun e he =>
    (mul_mem_bexpr (hlam e he) hμ) 2 t₀ ht₀ ht₀N
  -- the coordinates outside `Sep ∪ {j}` and the values there
  set Z : Finset ι := univ.filter (fun k => k ∉ Sep ∧ k ≠ j) with hZdef
  let key : F j → (∀ i, F i) := fun e k => if k ∈ Z then w e k else 0
  let tgt : ∀ k, Finset (F k) := fun k => if k ∈ Z then
      ((H ^ (c * 2)).filter (· ∈ translSubgroup)).image (fun g => (g k).t) else {0}
  have hmaps : ∀ e ∈ E, key e ∈ Fintype.piFinset tgt := by
    intro e he
    rw [Fintype.mem_piFinset]
    intro k
    by_cases hk : k ∈ Z
    · simp only [key, tgt, hk, ↓reduceIte]
      exact mem_image.2 ⟨transl (w e), mem_filter.2 ⟨hτ e he, transl_mem _⟩, rfl⟩
    · simp only [key, tgt, hk, ↓reduceIte, mem_singleton]
  have htgt : ∀ k, #(tgt k) ≤ #Y ^ (2 * c) := by
    intro k
    by_cases hk : k ∈ Z
    · simp only [tgt, hk, ↓reduceIte]
      have hkZ := (mem_filter.1 hk).2
      have h3 := card_tvec_pow_le hinv hHY (k := c * 2) (by omega) k
      have h4 : #(((H ^ 2).filter (· ∈ translSubgroup)).image (fun g => (g k).t)) ≤ 1 := by
        apply card_le_one.2
        intro a ha b hb
        obtain ⟨g, hg, rfl⟩ := mem_image.1 ha
        obtain ⟨g', hg', rfl⟩ := mem_image.1 hb
        rw [hZ k hkZ.1 hkZ.2 g (mem_filter.1 hg).1 (mem_filter.1 hg).2,
          hZ k hkZ.1 hkZ.2 g' (mem_filter.1 hg').1 (mem_filter.1 hg').2]
      calc _ ≤ _ := h3
        _ ≤ #Y ^ (c * 2 - 1) * 1 := Nat.mul_le_mul_left _ h4
        _ ≤ #Y ^ (2 * c) := by
          rw [mul_one]; exact Nat.pow_le_pow_right hY (by omega)
    · simp only [tgt, hk, ↓reduceIte, card_singleton]
      exact Nat.one_le_pow _ _ (by omega)
  -- pigeonhole over the values outside `Sep ∪ {j}`
  have hTne : (Fintype.piFinset tgt).Nonempty :=
    ⟨key hEne.choose, hmaps _ hEne.choose_spec⟩
  obtain ⟨y, -, hymax⟩ := exists_max_image (Fintype.piFinset tgt)
    (fun y => #(E.filter (fun e => key e = y))) hTne
  have hsum : #E = ∑ y ∈ Fintype.piFinset tgt, #(E.filter (fun e => key e = y)) :=
    card_eq_sum_card_fiberwise hmaps
  have hbig : #E ≤ #(Fintype.piFinset tgt) * #(E.filter (fun e => key e = y)) := by
    rw [hsum]
    calc _ ≤ ∑ _y' ∈ Fintype.piFinset tgt, #(E.filter (fun e => key e = y)) :=
          sum_le_sum (fun y' hy' => hymax y' hy')
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hcardT : #(Fintype.piFinset tgt) ≤ (#Y ^ (2 * c)) ^ Fintype.card ι := by
    rw [Fintype.card_piFinset]
    calc ∏ k, #(tgt k) ≤ (#Y ^ (2 * c)) ^ #(univ : Finset ι) :=
          Finset.prod_le_pow_card _ _ _ (fun k _ => htgt k)
      _ = _ := by rw [card_univ]
  set E' := E.filter (fun e => key e = y) with hE'def
  have hE'pos : 0 < #E' := by
    have h0 : 0 < #E := card_pos.2 hEne
    rcases Nat.eq_zero_or_pos #E' with h | h
    · rw [h, mul_zero] at hbig; omega
    · exact h
  obtain ⟨e₀, he₀⟩ := card_pos.1 hE'pos
  have he₀E : e₀ ∈ E := (mem_filter.1 he₀).1
  have hkey₀ : key e₀ = y := (mem_filter.1 he₀).2
  have hinvτ : (transl (w e₀))⁻¹ ∈ H ^ (c * 2) := by
    have := Finset.inv_mem_inv (hτ e₀ he₀E)
    rwa [← inv_pow, hinv] at this
  have hd_eq : ∀ e, transl (w e - w e₀) = transl (w e) * (transl (w e₀))⁻¹ := by
    intro e
    rw [sub_eq_add_neg, transl_add, transl_neg]
  refine ⟨e₀, he₀E, E'.image (fun e => transl (w e - w e₀)), ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨e, he, rfl⟩ := mem_image.1 hd
    have heE : e ∈ E := (mem_filter.1 he).1
    rw [hd_eq, show 4 * c = c * 2 + c * 2 by ring, pow_add]
    exact Finset.mul_mem_mul (hτ e heE) hinvτ
  · intro d hd
    obtain ⟨e, he, rfl⟩ := mem_image.1 hd
    have heE : e ∈ E := (mem_filter.1 he).1
    have hkey : key e = y := (mem_filter.1 he).2
    refine ⟨transl_mem _, fun k hk => ?_, e, heE, ?_⟩
    · simp only [transl_t, Pi.sub_apply]
      by_cases hkS : k ∈ Sep
      · rw [hwk, hwk, hμS k hkS]; ring
      · have hkZ : k ∈ Z := mem_filter.2 ⟨mem_univ _, hkS, hk⟩
        have h2 := congrFun (hkey.trans hkey₀.symm) k
        simp only [key, hkZ, ↓reduceIte] at h2
        rw [h2, sub_self]
    · simp only [transl_t, Pi.sub_apply, hwk, hlamj e heE, hlamj e₀ he₀E]
      ring
  · rw [card_image_of_injOn]
    · calc #E ≤ #(Fintype.piFinset tgt) * #E' := hbig
        _ ≤ (#Y ^ (2 * c)) ^ Fintype.card ι * #E' := Nat.mul_le_mul_right _ hcardT
        _ = #E' * (#Y ^ (2 * c)) ^ Fintype.card ι := mul_comm _ _
    · intro e₁ he₁ e₂ he₂ heq
      have he₁E : e₁ ∈ E := (mem_filter.1 (mem_coe.1 he₁)).1
      have he₂E : e₂ ∈ E := (mem_filter.1 (mem_coe.1 he₂)).1
      have h := congrArg (fun g : ∀ i, AffMap (F i) => (g j).t) heq
      simp only [transl_t, Pi.sub_apply, hwk, hlamj e₁ he₁E, hlamj e₂ he₂E] at h
      have hne : μ j * (t₀ j).t ≠ 0 := mul_ne_zero hμj ht₀j
      have h' : e₁ * (μ j * (t₀ j).t) = e₂ * (μ j * (t₀ j).t) := by linear_combination h
      exact mul_right_cancel₀ hne h'

end Pure

/-! ### Translations at one coordinate are few -/

section Few

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

omit [Fintype ι] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] in
/-- A translation by `c` at `i` followed by `g`: `g(x + c e_i) = g x + s_i c e_i`. -/
theorem smul_add_single (g : ∀ i, AffMap (F i)) (x : ∀ i, F i) (i : ι) (c : F i) :
    (g * transl (Pi.single i c)) • x = g • x + Pi.single i (((g i).s : F i) * c) := by
  rw [mul_smul]
  funext k
  simp only [Pi.smul_apply', Pi.add_apply, AffMap.smul_def, transl_s, transl_t, Units.val_one,
    one_mul]
  by_cases hk : k = i
  · subst hk
    simp only [Pi.single_eq_same]
    ring
  · simp only [Pi.single_eq_of_ne hk, add_zero]

/-- For a fixed map `g`, the correlations `⟨g τ |u|, |u|⟩` over all the translations `τ` at `i`
sum to at most `‖u‖₁ M`, where `M` bounds the sums of `|u|` over the lines in direction `i`: at
each source `x`, the points `g(x + c e_i)` run over the line through `g x`. -/
theorem sum_cor_single_le (u : (∀ i, F i) → ℝ) {M : ℝ} {i : ι}
    (hM : ∀ v : ∀ i, F i,
      ∑ x ∈ univ.filter (fun x : ∀ i, F i => ∀ k, k ≠ i → x k = v k), |u x| ≤ M)
    (g : ∀ i, AffMap (F i)) :
    ∑ c : F i, cor (fun x => |u x|) (fun x => |u x|) (g * transl (Pi.single i c)) ≤
      (∑ x, |u x|) * M := by
  simp only [cor]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum (fun x _ => ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∑ c : F i, |u ((g * transl (Pi.single i c)) • x)|
      = ∑ c : F i, |u (g • x + Pi.single i c)| := by
        simp only [smul_add_single]
        exact Equiv.sum_comp (Units.mulLeft (g i).s) (fun c => |u (g • x + Pi.single i c)|)
    _ = ∑ y ∈ univ.filter (fun y : ∀ i, F i => ∀ k, k ≠ i → y k = (g • x) k), |u y| :=
        sum_single_eq_fiber i (fun y => |u y|) (g • x)
    _ ≤ M := hM (g • x)

/-- **Translations at one coordinate are few** (§14.3): if every map `b ∈ B` has
`∑_x u(x)u(bx) ≥ θ` and `D` consists of translations purely at `i`, then `|B||D|θ ≤ |BD| ‖u‖₁ M`,
where `M` bounds the sums of `|u|` over the lines in direction `i`: the pairs `(b, d)` with
`bd = g` have distinct `d`, with `b = g d⁻¹`, and `sum_cor_single_le` bounds the sum over all
translations at `i`. -/
theorem card_mul_pure_le (u : (∀ i, F i) → ℝ) {B D : Finset (∀ i, AffMap (F i))} {θ M : ℝ}
    {i : ι} (hB : ∀ b ∈ B, θ ≤ cor u u b)
    (hD : ∀ d ∈ D, d ∈ translSubgroup ∧ ∀ k, k ≠ i → (d k).t = 0)
    (hM : ∀ v : ∀ i, F i,
      ∑ x ∈ univ.filter (fun x : ∀ i, F i => ∀ k, k ≠ i → x k = v k), |u x| ≤ M) :
    (#B : ℝ) * #D * θ ≤ #(B * D) * ((∑ x, |u x|) * M) := by
  classical
  set v : (∀ i, F i) → ℝ := fun x => |u x| with hv
  have hcor : ∀ g : ∀ i, AffMap (F i), cor u u g ≤ cor v v g := fun g =>
    Finset.sum_le_sum (fun x _ => by simp only [hv]; rw [← abs_mul]; exact le_abs_self _)
  have hv0 : ∀ g : ∀ i, AffMap (F i), 0 ≤ cor v v g := fun g =>
    Finset.sum_nonneg (fun x _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hdform : ∀ d ∈ D, transl (Pi.single i ((d i).t)) = d := by
    intro d hd
    obtain ⟨hdN, hdi⟩ := hD d hd
    funext k
    refine AffMap.ext ?_ ?_
    · rw [transl_s]; exact ((mem_translSubgroup.1 hdN) k).symm
    · rw [transl_t]
      by_cases hk : k = i
      · subst hk; rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hk, hdi k hk]
  have hlow : (#B : ℝ) * #D * θ ≤ ∑ p ∈ B ×ˢ D, cor v v p.1 := by
    calc (#B : ℝ) * #D * θ = ∑ _p ∈ B ×ˢ D, θ := by
          rw [sum_const, card_product, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ p ∈ B ×ˢ D, cor v v p.1 :=
          sum_le_sum (fun p hp => (hB p.1 (mem_product.1 hp).1).trans (hcor _))
  have hmaps : ∀ p ∈ B ×ˢ D, p.1 * p.2 ∈ B * D :=
    fun p hp => Finset.mul_mem_mul (mem_product.1 hp).1 (mem_product.1 hp).2
  have hup : ∑ p ∈ B ×ˢ D, cor v v p.1 ≤ #(B * D) * ((∑ x, |u x|) * M) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ w ∈ B * D, ∑ p ∈ (B ×ˢ D).filter (fun p => p.1 * p.2 = w), cor v v p.1
        ≤ ∑ w ∈ B * D, ∑ c : F i, cor v v (w * transl (Pi.single i c)) := by
          refine sum_le_sum (fun w _ => ?_)
          have hfib : ∀ p ∈ (B ×ˢ D).filter (fun p => p.1 * p.2 = w),
              p.1 = w * transl (Pi.single i (-(p.2 i).t)) := by
            intro p hp
            obtain ⟨hpBD, hpw⟩ := mem_filter.1 hp
            have hd := hdform p.2 (mem_product.1 hpBD).2
            rw [← hpw, Pi.single_neg, transl_neg, hd, mul_inv_cancel_right]
          calc ∑ p ∈ (B ×ˢ D).filter (fun p => p.1 * p.2 = w), cor v v p.1
              = ∑ p ∈ (B ×ˢ D).filter (fun p => p.1 * p.2 = w),
                  cor v v (w * transl (Pi.single i (-(p.2 i).t))) :=
                sum_congr rfl (fun p hp => by rw [← hfib p hp])
            _ = ∑ c ∈ ((B ×ˢ D).filter (fun p => p.1 * p.2 = w)).image (fun p => -(p.2 i).t),
                  cor v v (w * transl (Pi.single i c)) := by
                rw [sum_image]
                intro p hp q hq hpq
                have hp' := mem_filter.1 (mem_coe.1 hp)
                have hq' := mem_filter.1 (mem_coe.1 hq)
                have h2 : p.2 = q.2 := by
                  rw [← hdform p.2 (mem_product.1 hp'.1).2, ← hdform q.2 (mem_product.1 hq'.1).2,
                    neg_inj.1 hpq]
                exact Prod.ext (by rw [hfib p (mem_coe.1 hp), hfib q (mem_coe.1 hq), h2]) h2
            _ ≤ ∑ c : F i, cor v v (w * transl (Pi.single i c)) :=
                sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun c _ _ => hv0 _)
      _ ≤ ∑ _w ∈ B * D, (∑ x, |u x|) * M :=
          sum_le_sum (fun w _ => sum_cor_single_le u hM w)
      _ = #(B * D) * ((∑ x, |u x|) * M) := by rw [sum_const, nsmul_eq_mul]
  exact hlow.trans hup

end Few

/-! ### The slopes at a coordinate of `I` lie in the prime field -/

section Prime

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
  {H Y : Finset (∀ i, AffMap (F i))}

omit [DecidableEq ι] [∀ i, Fintype (F i)] in
/-- `|B D| ≤ |Y|^c |H|` for `B ⊆ x₀ H` and `D ⊆ H^c`: `B D ⊆ x₀ H^{c+1}`. -/
theorem card_mul_le_of_subset {B D : Finset (∀ i, AffMap (F i))} {x₀ : ∀ i, AffMap (F i)}
    (hHY : H * H ⊆ Y * H) (hBH : B ⊆ x₀ • H) {c : ℕ} (hDH : D ⊆ H ^ c) :
    #(B * D) ≤ #Y ^ c * #H := by
  classical
  have hsub : B * D ⊆ x₀ • H ^ (c + 1) := by
    intro z hz
    obtain ⟨b, hb, d, hd, rfl⟩ := mem_mul.1 hz
    obtain ⟨h, hh, rfl⟩ := mem_smul_finset.1 (hBH hb)
    refine mem_smul_finset.2 ⟨h * d, ?_, ?_⟩
    · rw [pow_succ']; exact mul_mem_mul hh (hDH hd)
    · simp only [smul_eq_mul, mul_assoc]
  have hpow := pow_subset_of_sq hHY (n := c + 1) (by omega)
  rw [Nat.add_sub_cancel] at hpow
  calc #(B * D) ≤ #(x₀ • H ^ (c + 1)) := card_le_card hsub
    _ = #(H ^ (c + 1)) := card_smul_finset _ _
    _ ≤ #(Y ^ c * H) := card_le_card hpow
    _ ≤ #(Y ^ c) * #H := card_mul_le
    _ ≤ #Y ^ c * #H := Nat.mul_le_mul_right _ card_pow_le

variable [∀ i, Fact (ringChar (F i)).Prime]

/-- **§14.3 at a coordinate `j` of `I`**: let `B ⊆ x₀H` consist of maps with `⟨bu, u⟩ ≥ θ > 0`, let
`M` bound the sums of `|u|` over the lines in direction `j`, and let `μ`, `t₀`, `Sep` and a set
`E ∋ 0, 1` at `j`, closed under sums and products, of values of expressions of cost `c_E`, be as in
`exists_pure_transl_of_sep`. If `|Y|^{4c_Ec_μ}|H| ‖u‖₁M L < p_j²|B|θ`, `L = (|Y|^{2c_Ec_μ})^m`,
then `E` lies in the prime field (else `|E| ≥ p_j²`, while `|E| ≤ |D|L` and
`|D||B|θ ≤ |BD|‖u‖₁M` by `card_mul_pure_le`), so `E` is the prime field and the translations `D`,
purely at `j`, have `j`-components on the line `F_{p_j} μ_jt₀_j`, with `p_j ≤ |D|L`. -/
theorem exists_pure_transl (h1 : (1 : ∀ i, AffMap (F i)) ∈ H) (hinv : H⁻¹ = H)
    (hHY : H * H ⊆ Y * H) (u : (∀ i, F i) → ℝ) {B : Finset (∀ i, AffMap (F i))}
    {x₀ : ∀ i, AffMap (F i)} {θ M : ℝ} (hBH : B ⊆ x₀ • H) (hθ : 0 < θ)
    (hB : ∀ b ∈ B, θ ≤ cor u u b) {j : ι}
    (hM : ∀ v : ∀ i, F i,
      ∑ x ∈ univ.filter (fun x : ∀ i, F i => ∀ k, k ≠ j → x k = v k), |u x| ≤ M)
    {Sep : Finset ι} {cE cμ : ℕ} (hcE : 1 ≤ cE) (hcμ : 1 ≤ cμ)
    {μ : ∀ i, F i} (hμ : μ ∈ bexpr H cμ) (hμj : μ j ≠ 0) (hμS : ∀ k ∈ Sep, μ k = 0)
    {t₀ : ∀ i, AffMap (F i)} (ht₀ : t₀ ∈ H ^ 2) (ht₀N : t₀ ∈ translSubgroup)
    (ht₀j : (t₀ j).t ≠ 0)
    (hZ : ∀ k, k ∉ Sep → k ≠ j → ∀ t ∈ H ^ 2, t ∈ translSubgroup → (t k).t = 0)
    {E : Finset (F j)} (h0E : (0 : F j) ∈ E) (h1E : (1 : F j) ∈ E)
    (hcl : ∀ x ∈ E, ∀ y ∈ E, x + y ∈ E ∧ x * y ∈ E) (hE : ∀ e ∈ E, e ∈ bval H cE j)
    (hsmall : (#Y : ℝ) ^ (4 * (cE * cμ)) * #H * ((∑ x, |u x|) * M) *
        ((#Y : ℝ) ^ (2 * (cE * cμ))) ^ Fintype.card ι < (ringChar (F j) : ℝ) ^ 2 * (#B * θ)) :
    E ⊆ line (1 : F j) ∧ ∃ D : Finset (∀ i, AffMap (F i)), D ⊆ H ^ (4 * (cE * cμ)) ∧
      (∀ d ∈ D, d ∈ translSubgroup ∧ (∀ k, k ≠ j → (d k).t = 0) ∧
        (d j).t ∈ line (μ j * (t₀ j).t)) ∧
      ringChar (F j) ≤ #D * (#Y ^ (2 * (cE * cμ))) ^ Fintype.card ι := by
  classical
  obtain ⟨e₀, he₀, D, hDH, hDprop, hEcard⟩ := exists_pure_transl_of_sep h1 hinv hHY hcE hcμ hμ
    hμj hμS ht₀ ht₀N ht₀j hZ ⟨0, h0E⟩ hE
  have hBD := card_mul_le_of_subset hHY hBH hDH
  have hfew := card_mul_pure_le u hB (fun d hd => ⟨(hDprop d hd).1, (hDprop d hd).2.1⟩) hM
  have hM0 : 0 ≤ M := (Finset.sum_nonneg (fun x _ => abs_nonneg (u x))).trans (hM 0)
  have hu0 : 0 ≤ (∑ x, |u x|) * M :=
    mul_nonneg (Finset.sum_nonneg (fun x _ => abs_nonneg _)) hM0
  have hEline : E ⊆ line (1 : F j) := by
    intro x hx
    by_contra hxl
    have hp2 := card_sq_le_of_not_mem_line h0E h1E (fun a ha b hb => (hcl a ha b hb).1)
      (fun a ha b hb => (hcl a ha b hb).2) hx hxl
    have h1' : (ringChar (F j) : ℝ) ^ 2 ≤
        (#D : ℝ) * ((#Y : ℝ) ^ (2 * (cE * cμ))) ^ Fintype.card ι := by
      have := hp2.trans hEcard
      exact_mod_cast this
    have hBD' : (#(B * D) : ℝ) ≤ (#Y : ℝ) ^ (4 * (cE * cμ)) * #H := by exact_mod_cast hBD
    have hB0 : (0 : ℝ) ≤ #B := Nat.cast_nonneg _
    have hLnn : (0 : ℝ) ≤ ((#Y : ℝ) ^ (2 * (cE * cμ))) ^ Fintype.card ι := by positivity
    have : (ringChar (F j) : ℝ) ^ 2 * (#B * θ) ≤ (#Y : ℝ) ^ (4 * (cE * cμ)) * #H *
        ((∑ x, |u x|) * M) * ((#Y : ℝ) ^ (2 * (cE * cμ))) ^ Fintype.card ι := by
      calc (ringChar (F j) : ℝ) ^ 2 * (#B * θ)
          ≤ ((#D : ℝ) * ((#Y : ℝ) ^ (2 * (cE * cμ))) ^ Fintype.card ι) * (#B * θ) :=
            mul_le_mul_of_nonneg_right h1' (mul_nonneg hB0 hθ.le)
        _ = ((#Y : ℝ) ^ (2 * (cE * cμ))) ^ Fintype.card ι * ((#B : ℝ) * #D * θ) := by ring
        _ ≤ ((#Y : ℝ) ^ (2 * (cE * cμ))) ^ Fintype.card ι * (#(B * D) * ((∑ x, |u x|) * M)) :=
            mul_le_mul_of_nonneg_left hfew hLnn
        _ ≤ ((#Y : ℝ) ^ (2 * (cE * cμ))) ^ Fintype.card ι *
              ((#Y : ℝ) ^ (4 * (cE * cμ)) * #H * ((∑ x, |u x|) * M)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBD' hu0) hLnn
        _ = _ := by ring
    linarith
  refine ⟨hEline, D, hDH, fun d hd => ⟨(hDprop d hd).1, (hDprop d hd).2.1, ?_⟩, ?_⟩
  · obtain ⟨e, he, hde⟩ := (hDprop d hd).2.2
    obtain ⟨a, rfl⟩ := mem_line.1 (hEline he)
    obtain ⟨b, hb⟩ := mem_line.1 (hEline he₀)
    rw [hde, ← hb]
    exact mem_line.2 ⟨a - b, by rw [map_sub]; ring⟩
  · have hlineE : line (1 : F j) ⊆ E := by
      intro z hz
      obtain ⟨a, rfl⟩ := mem_line.1 hz
      have : pcast a * (1 : F j) = ((a.val : ℕ) : F j) := by
        simp only [mul_one, pcast, ZMod.castHom_apply, ZMod.natCast_val]
      rw [this]
      exact natCast_mem_of_closed h0E h1E (fun a ha b hb => (hcl a ha b hb).1) _
    have hcardE : #E = ringChar (F j) := by
      rw [Finset.Subset.antisymm hEline hlineE, card_line one_ne_zero]
    rw [← hcardE]
    exact hEcard

end Prime

/-! ### Section 14.3 at every coordinate of `I` -/

section AllCoords

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
  {H Y : Finset (∀ i, AffMap (F i))}

omit [DecidableEq ι] [∀ i, Fintype (F i)] in
/-- **The coordinates `I` of §14.3** at the scale `Pτ`: at least `Pτ` slopes of `H`, and a
translation in `H²` nonzero there. -/
noncomputable def largeCoords (H : Finset (∀ i, AffMap (F i))) (Pτ : ℝ) : Finset ι :=
  univ.filter (fun j => Pτ ≤ #(H.image (fun h => ((h j).s : F j))) ∧
    ∃ t ∈ H ^ 2, t ∈ translSubgroup ∧ (t j).t ≠ 0)

omit [DecidableEq ι] [∀ i, Fintype (F i)] in
theorem mem_largeCoords {Pτ : ℝ} {j : ι} :
    j ∈ largeCoords H Pτ ↔ Pτ ≤ #(H.image (fun h => ((h j).s : F j))) ∧
      ∃ t ∈ H ^ 2, t ∈ translSubgroup ∧ (t j).t ≠ 0 := by
  unfold largeCoords
  rw [mem_filter]
  simp only [mem_univ, true_and]

theorem three_le_growCost (J : ℕ) : 3 ≤ growCost J := by
  cases J with
  | zero => simp [growCost]
  | succ J =>
    have h := one_le_growCost J
    have h3 : 1 ≤ growCost J ^ 3 := Nat.one_le_pow _ _ (by omega)
    simp only [growCost]
    omega

/-- The cost `c_E c_μ` of §14.3 after `J + 1` growth steps with `m` coordinates: the growth costs
`c = growCost (J + 1)`, and a product of `m` separating expressions costs `(2c + 1)^m`. -/
def pureCost (J m : ℕ) : ℕ := growCost (J + 1) * (2 * growCost (J + 1) + 1) ^ m

variable [∀ i, Fact (ringChar (F i)).Prime]

/-- **Section 14.3 at every coordinate of `I`**: let `H ∋ 1` be symmetric with `H H ⊆ Y H`,
`B ⊆ x₀H` a set of maps with `⟨bu, u⟩ ≥ θ > 0`, `M_j` bounds for the sums of `|u|` on the lines in
direction `j`, and the characteristics distinct. If `|Y|^{2c_J}|H| < 2(Pτ/2)^{2^J}` and, with
`c = pureCost J m` and `L = (|Y|^{2c})^m`, `|Y|^{4c}|H| ‖u‖₁M_j L < p_j²|B|θ` for every `j`, then at
every coordinate `j ∈ I = largeCoords H Pτ` the slopes of `H` lie in the prime field, and there are
a direction `e_j ≠ 0` and a set `D_j ⊆ H^{4c}` of translations purely at `j`, with `j`-components on
the line `F_{p_j} e_j`, and `p_j ≤ |D_j| L`. (Growth at `j`; separation from the other coordinates
`k` with a translation of `H²` nonzero at `k`: by characteristics for `k ∈ I`, by slopes for
`k ∉ I`; then `exists_pure_transl`.) -/
theorem exists_pure_transl_all (h1 : (1 : ∀ i, AffMap (F i)) ∈ H) (hinv : H⁻¹ = H)
    (hHY : H * H ⊆ Y * H) (u : (∀ i, F i) → ℝ) {B : Finset (∀ i, AffMap (F i))}
    {x₀ : ∀ i, AffMap (F i)} {θ : ℝ} (M : ι → ℝ) (hBH : B ⊆ x₀ • H) (hθ : 0 < θ)
    (hB : ∀ b ∈ B, θ ≤ cor u u b)
    (hM : ∀ j (v : ∀ i, F i),
      ∑ x ∈ univ.filter (fun x : ∀ i, F i => ∀ k, k ≠ j → x k = v k), |u x| ≤ M j)
    (hchar : Function.Injective (fun i => ringChar (F i))) {Pτ : ℝ} (hPτ : 0 ≤ Pτ) {J : ℕ}
    (hbig : ((#Y ^ (2 * growCost J) * #H : ℕ) : ℝ) < 2 * (Pτ / 2) ^ (2 ^ J))
    (hsmall : ∀ j, (#Y : ℝ) ^ (4 * pureCost J (Fintype.card ι)) * #H * ((∑ x, |u x|) * M j) *
        ((#Y : ℝ) ^ (2 * pureCost J (Fintype.card ι))) ^ Fintype.card ι <
        (ringChar (F j) : ℝ) ^ 2 * (#B * θ)) :
    ∃ (e : ∀ j, F j) (D : ι → Finset (∀ i, AffMap (F i))), ∀ j ∈ largeCoords H Pτ,
      e j ≠ 0 ∧ (∀ h ∈ H, ((h j).s : F j) ∈ line (1 : F j)) ∧
      D j ⊆ H ^ (4 * pureCost J (Fintype.card ι)) ∧
      (∀ d ∈ D j, d ∈ translSubgroup ∧ (∀ k, k ≠ j → (d k).t = 0) ∧ (d j).t ∈ line (e j)) ∧
      ringChar (F j) ≤
        #(D j) * (#Y ^ (2 * pureCost J (Fintype.card ι))) ^ Fintype.card ι := by
  classical
  set I := largeCoords H Pτ with hIdef
  set m := Fintype.card ι with hm
  set c := growCost (J + 1) with hc
  have hc3 : 3 ≤ c := three_le_growCost _
  -- the growth at every coordinate of `I`
  have hgrow : ∀ j ∈ I, ∃ E : Finset (F j), slopeSet H j ⊆ E ∧
      (∀ x ∈ E, ∀ y ∈ E, x + y ∈ E ∧ x * y ∈ E) ∧ ∀ e ∈ E, e ∈ bval H c j := by
    intro j hj
    obtain ⟨hUj, t, ht, htN, htj⟩ := mem_largeCoords.1 hj
    refine exists_closed_bval h1 hinv hHY ht htN htj (hbig.trans_le ?_)
    have hle : Pτ ≤ #(slopeSet H j) :=
      hUj.trans (by exact_mod_cast card_slopes_le_card_slopeSet j)
    have h2 : Pτ / 2 ≤ (#(slopeSet H j) : ℝ) / 2 := div_le_div_of_nonneg_right hle (by norm_num)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h2 _) (by norm_num)
  choose! E hEsl hEcl hEval using hgrow
  -- separating expressions
  have hsep : ∀ j ∈ I, ∀ k, k ≠ j → (∃ t ∈ H ^ 2, t ∈ translSubgroup ∧ (t k).t ≠ 0) →
      ∃ σ ∈ bexpr H (2 * c + 1), σ k = 0 ∧ σ j ≠ 0 := by
    intro j hj k hkj hTk
    by_cases hkI : k ∈ I
    · have hnat : ∀ n : ℕ, (n : F k) ∈ bval H c k := fun n => hEval k hkI _
        (natCast_mem_of_closed (hEsl k hkI (zero_mem_slopeSet k))
          (hEsl k hkI (one_mem_slopeSet k)) (fun a ha b hb => (hEcl k hkI a ha b hb).1) n)
      exact exists_sep_of_char h1 hinv Fact.out (fun h => hkj (hchar h).symm) hnat
    · have hUk : (#(H.image (fun h => ((h k).s : F k))) : ℝ) < Pτ := by
        by_contra hge
        push Not at hge
        exact hkI (mem_largeCoords.2 ⟨hge, hTk⟩)
      have hUj := (mem_largeCoords.1 hj).1
      have hlt : #(H.image (fun h => ((h k).s : F k))) <
          #(H.image (fun h => ((h j).s : F j))) := by
        exact_mod_cast hUk.trans_le hUj
      obtain ⟨σ, hσ, hσk, hσj⟩ := exists_sep_of_slopes h1 hinv hlt
      exact ⟨σ, bexpr_mono h1 (by omega) hσ, hσk, hσj⟩
  choose! σ hσ hσk hσj using hsep
  -- the translations purely at each coordinate of `I`
  have hmain : ∀ j ∈ I, ∃ e : F j, ∃ D : Finset (∀ i, AffMap (F i)),
      e ≠ 0 ∧ (∀ h ∈ H, ((h j).s : F j) ∈ line (1 : F j)) ∧
      D ⊆ H ^ (4 * pureCost J m) ∧
      (∀ d ∈ D, d ∈ translSubgroup ∧ (∀ k, k ≠ j → (d k).t = 0) ∧ (d j).t ∈ line e) ∧
      ringChar (F j) ≤ #D * (#Y ^ (2 * pureCost J m)) ^ m := by
    intro j hj
    obtain ⟨-, t₀, ht₀, ht₀N, ht₀j⟩ := mem_largeCoords.1 hj
    set Sep := (univ.erase j).filter (fun k => ∃ t ∈ H ^ 2, t ∈ translSubgroup ∧ (t k).t ≠ 0)
      with hSep
    have hSepmem : ∀ k ∈ Sep, k ≠ j ∧ ∃ t ∈ H ^ 2, t ∈ translSubgroup ∧ (t k).t ≠ 0 := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
      exact ⟨ne_of_mem_erase hk1, hk2⟩
    set μ : ∀ i, F i := ∏ k ∈ Sep, σ j k with hμdef
    have hμ : μ ∈ bexpr H ((2 * c + 1) ^ m) := by
      have h := prod_mem_bexpr Sep (σ := σ j) (c := 2 * c + 1)
        (fun k hk => hσ j hj k (hSepmem k hk).1 (hSepmem k hk).2)
      refine bexpr_mono h1 (Nat.pow_le_pow_right (by omega) ?_) h
      rw [hm]
      exact card_le_univ _
    have hμj : μ j ≠ 0 := by
      rw [hμdef, Finset.prod_apply]
      exact prod_ne_zero_iff.2 (fun k hk => hσj j hj k (hSepmem k hk).1 (hSepmem k hk).2)
    have hμS : ∀ k ∈ Sep, μ k = 0 := by
      intro k hk
      rw [hμdef, Finset.prod_apply]
      exact prod_eq_zero hk (hσk j hj k (hSepmem k hk).1 (hSepmem k hk).2)
    have hZ : ∀ k, k ∉ Sep → k ≠ j → ∀ t ∈ H ^ 2, t ∈ translSubgroup → (t k).t = 0 := by
      intro k hkS hkj t ht htN
      by_contra hne
      exact hkS (mem_filter.2 ⟨mem_erase.2 ⟨hkj, mem_univ _⟩, ⟨t, ht, htN, hne⟩⟩)
    obtain ⟨hEline, D, hDH, hDprop, hDcard⟩ := exists_pure_transl h1 hinv hHY u hBH hθ hB
      (hM j) (Sep := Sep) (by omega : 1 ≤ c) (Nat.one_le_pow _ _ (by omega)) hμ hμj hμS ht₀
      ht₀N ht₀j hZ (hEsl j hj (zero_mem_slopeSet j)) (hEsl j hj (one_mem_slopeSet j))
      (hEcl j hj) (hEval j hj) (hsmall j)
    exact ⟨μ j * (t₀ j).t, D, mul_ne_zero hμj ht₀j,
      fun h hh => hEline (hEsl j hj (slope_mem_slopeSet hh j)), hDH, hDprop, hDcard⟩
  choose! e D hD using hmain
  exact ⟨e, D, hD⟩

end AllCoords

end ArithmeticRigidity.AssertionB
