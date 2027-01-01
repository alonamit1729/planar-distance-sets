/-
Section 14.4 of Price's manuscript (Hexagon 2612.03581v1), the free action of the slopes.

Section 14.4: "For each fixed pair `X, Y` the number of slope tuples passing this test is
`P^{o(1)}`. In fact the action on full-support frequencies is free, giving
`∑_s R(X, Y, s)² ≤ b_X² b_Y²`."

The manuscript counts by Fourier coefficients on the cosets of `V = ∏_{i ∈ I} V_i`. This file
proves the same bound in physical space, one coordinate at a time, with no Fourier analysis.

THIS FILE (Claude):
* `sum_sq_nonvertical_le`: **one coordinate**: for `N : K × K → ℝ` over a finite field `K` with
  `∑_x N(x, z) = 0` for every `z`, the sums of `N` over the non-vertical lines `z = Ax + y` of the
  plane `K × K` have `∑_{A, y} (∑_x N(x, Ax + y))² ≤ |K| ∑_{x, z} N(x, z)²`. Two points with
  different `x` lie on one such line, a point on `|K|` of them; the column sums kill the rest.
* `sum_sq_line_pairs_le`: the same on the line `𝔽_p e` of a field of characteristic `p`, with the
  slopes `A` in the prime field.
* `dirSet I e`: the vectors `w` with `w_i ∈ 𝔽_{p_i} e_i` for `i ∈ I` and `w_i = 0` off `I` (the
  space `V` of the manuscript); `sclSet I`: the vectors `σ` with `σ_i` in the prime field for
  `i ∈ I` and `σ_i = 1` off `I` (the slope tuples, with `0` allowed); `sum_dirSet_insert`,
  `sum_sclSet_insert`, `card_dirSet_insert`: one more coordinate; `card_dirSet`:
  `|V| = ∏_{i∈I} p_i`; `add_mem_dirSet`, `neg_mem_dirSet`, `sub_mem_dirSet`, `mul_mem_dirSet`:
  `V` is a group, and the slope tuples act on it.
* `free_action`: **the free action**: if `M(s, w)` has zero sums over the lines
  `s + 𝔽_{p_i} e_i` in its first variable, for every `i ∈ I`, then
  `∑_{σ ∈ sclSet I} ∑_{t ∈ V} (∑_{s ∈ V} M(s, σs + t))² ≤ |V| ∑_{s, w ∈ V} M(s, w)²`
  (by induction over `I`, with `sum_sq_line_pairs_le` at each step). For `M(s, w) = φ(s)ψ(w)` this
  is the manuscript's `∑_s R(X, Y, s)² ≤ b_X²b_Y²` in physical space.
-/
import ArithmeticRigidity.AssertionB.LineAverages

open Finset

namespace ArithmeticRigidity.AssertionB

/-- Four sums: the last two pairs of sums are exchanged. -/
theorem sum_comm_pairs {α β γ δ M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β)
    (u : Finset γ) (w : Finset δ) (G : α → β → γ → δ → M) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ w, G a b c d =
      ∑ c ∈ u, ∑ d ∈ w, ∑ a ∈ s, ∑ b ∈ t, G a b c d := by
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ w, G a b c d
        = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t, ∑ d ∈ w, G a b c d :=
          sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ a ∈ s, ∑ c ∈ u, ∑ d ∈ w, ∑ b ∈ t, G a b c d :=
          sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ d ∈ w, ∑ b ∈ t, G a b c d := Finset.sum_comm
    _ = ∑ c ∈ u, ∑ d ∈ w, ∑ a ∈ s, ∑ b ∈ t, G a b c d :=
          sum_congr rfl (fun _ _ => Finset.sum_comm)

section OneCoordinate

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
/-- Two points with different first coordinates: the non-vertical lines through the first, summed
against the second. -/
theorem sum_lines_mul_of_ne (N : K → K → ℝ) {x x' : K} (hxx : x ≠ x') :
    ∑ A, ∑ y, N x (A * x + y) * N x' (A * x' + y) = (∑ z, N x z) * ∑ z, N x' z := by
  have hd : x' - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxx)
  have h1 : ∀ A, ∑ y, N x (A * x + y) * N x' (A * x' + y) =
      ∑ z, N x z * N x' (z + A * (x' - x)) := by
    intro A
    symm
    refine Fintype.sum_equiv (Equiv.subRight (A * x)) _ _ (fun z => ?_)
    simp only [Equiv.subRight_apply]
    have e1 : A * x + (z - A * x) = z := by ring
    have e2 : A * x' + (z - A * x) = z + A * (x' - x) := by ring
    rw [e1, e2]
  have h2 : ∀ z, ∑ A, N x' (z + A * (x' - x)) = ∑ w, N x' w := by
    intro z
    have hinj : Function.Injective (fun A : K => z + A * (x' - x)) := by
      intro A A' h
      simp only [add_right_inj] at h
      exact mul_right_cancel₀ hd h
    exact Fintype.sum_bijective _ (Finite.injective_iff_bijective.1 hinj) _ _ (fun _ => rfl)
  rw [sum_congr rfl (fun A _ => h1 A), Finset.sum_comm, Finset.sum_mul]
  refine sum_congr rfl (fun z _ => ?_)
  rw [← Finset.mul_sum, h2 z]

omit [DecidableEq K] in
/-- One point: the non-vertical lines through it. -/
theorem sum_lines_mul_self (N : K → K → ℝ) (x : K) :
    ∑ A, ∑ y, N x (A * x + y) * N x (A * x + y) = Fintype.card K * ∑ z, N x z ^ 2 := by
  have h1 : ∀ A : K, ∑ y, N x (A * x + y) * N x (A * x + y) = ∑ z, N x z ^ 2 := by
    intro A
    exact Fintype.sum_equiv (Equiv.addLeft (A * x)) _ _ (fun y => by
      simp only [Equiv.coe_addLeft, sq])
  rw [sum_congr rfl (fun A _ => h1 A), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **One coordinate**: with zero column sums, the sums of `N` over the non-vertical lines of the
plane `K × K` have `∑_{A, y} (∑_x N(x, Ax + y))² ≤ |K| ∑_{x, z} N(x, z)²`. -/
theorem sum_sq_nonvertical_le (N : K → K → ℝ) (hN : ∀ z, ∑ x, N x z = 0) :
    ∑ A, ∑ y, (∑ x, N x (A * x + y)) ^ 2 ≤ Fintype.card K * ∑ x, ∑ z, N x z ^ 2 := by
  set r : K → ℝ := fun x => ∑ z, N x z with hr
  have hsum : ∑ x, r x = 0 := by
    simp only [hr]
    rw [Finset.sum_comm]
    exact sum_eq_zero (fun z _ => hN z)
  have key : ∀ x x', ∑ A, ∑ y, N x (A * x + y) * N x' (A * x' + y) =
      r x * r x' + if x = x' then Fintype.card K * ∑ z, N x z ^ 2 - r x * r x else 0 := by
    intro x x'
    by_cases hxx : x = x'
    · subst hxx
      rw [ite_eq_left_iff.2 (fun h => absurd rfl h), sum_lines_mul_self]
      ring
    · rw [ite_eq_right_iff.2 (fun h => absurd h hxx), add_zero, sum_lines_mul_of_ne N hxx]
  calc ∑ A, ∑ y, (∑ x, N x (A * x + y)) ^ 2
        = ∑ A, ∑ y, ∑ x, ∑ x', N x (A * x + y) * N x' (A * x' + y) := by
          simp only [sq, Finset.sum_mul_sum]
    _ = ∑ x, ∑ x', ∑ A, ∑ y, N x (A * x + y) * N x' (A * x' + y) := sum_comm_pairs _ _ _ _ _
    _ = ∑ x, ∑ x', (r x * r x' +
          if x = x' then Fintype.card K * ∑ z, N x z ^ 2 - r x * r x else 0) := by
          simp only [key]
    _ = (∑ x, r x) * (∑ x', r x') +
          ∑ x, (Fintype.card K * ∑ z, N x z ^ 2 - r x * r x) := by
          simp only [Finset.sum_add_distrib, Finset.sum_mul_sum, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
    _ = ∑ x, (Fintype.card K * ∑ z, N x z ^ 2 - r x * r x) := by rw [hsum, zero_mul, zero_add]
    _ ≤ ∑ x, (Fintype.card K * ∑ z, N x z ^ 2) :=
          sum_le_sum (fun x _ => sub_le_self _ (mul_self_nonneg _))
    _ = Fintype.card K * ∑ x, ∑ z, N x z ^ 2 := by rw [Finset.mul_sum]

end OneCoordinate

section Line

variable {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜] [Fact (ringChar 𝕜).Prime]

/-- **One coordinate on a line** `𝔽_p e`, with the slopes in the prime field. -/
theorem sum_sq_line_pairs_le {e : 𝕜} (he : e ≠ 0) (N : 𝕜 → 𝕜 → ℝ)
    (hN : ∀ c, ∑ a ∈ line e, N a c = 0) :
    ∑ α ∈ line (1 : 𝕜), ∑ b ∈ line e, (∑ a ∈ line e, N a (α * a + b)) ^ 2 ≤
      ringChar 𝕜 * ∑ a ∈ line e, ∑ c ∈ line e, N a c ^ 2 := by
  set N' : ZMod (ringChar 𝕜) → ZMod (ringChar 𝕜) → ℝ :=
    fun x z => N (pcast x * e) (pcast z * e) with hN'
  have hcol : ∀ z, ∑ x, N' x z = 0 := by
    intro z
    rw [← hN (pcast z * e), sum_line he]
  have hlin : ∀ A x y : ZMod (ringChar 𝕜),
      pcast A * 1 * (pcast x * e) + pcast y * e = pcast (A * x + y) * e := by
    intro A x y
    rw [map_add, map_mul]
    ring
  have hL : ∑ α ∈ line (1 : 𝕜), ∑ b ∈ line e, (∑ a ∈ line e, N a (α * a + b)) ^ 2 =
      ∑ A, ∑ y, (∑ x, N' x (A * x + y)) ^ 2 := by
    rw [sum_line one_ne_zero]
    refine sum_congr rfl (fun A _ => ?_)
    rw [sum_line he]
    refine sum_congr rfl (fun y _ => ?_)
    rw [sum_line he]
    simp only [hN', hlin]
  have hR : ∑ a ∈ line e, ∑ c ∈ line e, N a c ^ 2 = ∑ x, ∑ z, N' x z ^ 2 := by
    rw [sum_line he]
    refine sum_congr rfl (fun x _ => ?_)
    rw [sum_line he]
  rw [hL, hR]
  have h := sum_sq_nonvertical_le N' hcol
  rwa [ZMod.card] at h

/-- The line `𝔽_p e` is closed under sums. -/
theorem add_mem_line {e a b : 𝕜} (ha : a ∈ line e) (hb : b ∈ line e) : a + b ∈ line e := by
  obtain ⟨c, rfl⟩ := mem_line.1 ha
  obtain ⟨d, rfl⟩ := mem_line.1 hb
  exact mem_line.2 ⟨c + d, by rw [map_add, add_mul]⟩

/-- The line `𝔽_p e` is closed under negation. -/
theorem neg_mem_line {e a : 𝕜} (ha : a ∈ line e) : -a ∈ line e := by
  obtain ⟨c, rfl⟩ := mem_line.1 ha
  exact mem_line.2 ⟨-c, by rw [map_neg, neg_mul]⟩

/-- The line `𝔽_p e` is closed under multiplication by the prime field. -/
theorem mul_mem_line {e a b : 𝕜} (ha : a ∈ line (1 : 𝕜)) (hb : b ∈ line e) : a * b ∈ line e := by
  obtain ⟨c, rfl⟩ := mem_line.1 ha
  obtain ⟨d, rfl⟩ := mem_line.1 hb
  exact mem_line.2 ⟨c * d, by rw [map_mul]; ring⟩

end Line

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fact (ringChar (F i)).Prime]

/-- **The space `V`**: the vectors `w` with `w_i ∈ 𝔽_{p_i} e_i` for `i ∈ I` and `w_i = 0` off
`I`. -/
noncomputable def dirSet (I : Finset ι) (e : ∀ i, F i) : Finset (∀ i, F i) :=
  univ.filter (fun w => ∀ i, (i ∈ I → w i ∈ line (e i)) ∧ (i ∉ I → w i = 0))

/-- **The slope tuples**: the vectors `σ` with `σ_i` in the prime field of `F_i` for `i ∈ I` and
`σ_i = 1` off `I`. -/
noncomputable def sclSet (I : Finset ι) : Finset (∀ i, F i) :=
  univ.filter (fun σ => ∀ i, (i ∈ I → σ i ∈ line (1 : F i)) ∧ (i ∉ I → σ i = 1))

theorem mem_dirSet {I : Finset ι} {e w : ∀ i, F i} :
    w ∈ dirSet I e ↔ ∀ i, (i ∈ I → w i ∈ line (e i)) ∧ (i ∉ I → w i = 0) := by
  simp [dirSet]

theorem mem_sclSet {I : Finset ι} {σ : ∀ i, F i} :
    σ ∈ sclSet I ↔ ∀ i, (i ∈ I → σ i ∈ line (1 : F i)) ∧ (i ∉ I → σ i = 1) := by
  simp [sclSet]

theorem zero_mem_dirSet (I : Finset ι) (e : ∀ i, F i) : (0 : ∀ i, F i) ∈ dirSet I e :=
  mem_dirSet.2 (fun _ => ⟨fun _ => zero_mem_line _, fun _ => rfl⟩)

theorem dirSet_empty (e : ∀ i, F i) : dirSet (∅ : Finset ι) e = {0} := by
  ext w
  rw [mem_dirSet, Finset.mem_singleton]
  constructor
  · intro h
    funext i
    exact (h i).2 (Finset.notMem_empty i)
  · rintro rfl i
    exact ⟨fun h => absurd h (Finset.notMem_empty i), fun _ => rfl⟩

theorem sclSet_empty : sclSet (∅ : Finset ι) = ({1} : Finset (∀ i, F i)) := by
  ext σ
  rw [mem_sclSet, Finset.mem_singleton]
  constructor
  · intro h
    funext i
    exact (h i).2 (Finset.notMem_empty i)
  · rintro rfl i
    exact ⟨fun h => absurd h (Finset.notMem_empty i), fun _ => rfl⟩

theorem add_mem_dirSet {I : Finset ι} {e s t : ∀ i, F i} (hs : s ∈ dirSet I e)
    (ht : t ∈ dirSet I e) : s + t ∈ dirSet I e := by
  rw [mem_dirSet] at hs ht ⊢
  intro i
  refine ⟨fun hi => add_mem_line ((hs i).1 hi) ((ht i).1 hi), fun hi => ?_⟩
  simp [(hs i).2 hi, (ht i).2 hi]

theorem neg_mem_dirSet {I : Finset ι} {e s : ∀ i, F i} (hs : s ∈ dirSet I e) :
    -s ∈ dirSet I e := by
  rw [mem_dirSet] at hs ⊢
  intro i
  refine ⟨fun hi => neg_mem_line ((hs i).1 hi), fun hi => ?_⟩
  simp [(hs i).2 hi]

theorem sub_mem_dirSet {I : Finset ι} {e s t : ∀ i, F i} (hs : s ∈ dirSet I e)
    (ht : t ∈ dirSet I e) : s - t ∈ dirSet I e := by
  rw [sub_eq_add_neg]
  exact add_mem_dirSet hs (neg_mem_dirSet ht)

theorem mul_mem_dirSet {I : Finset ι} {e σ s : ∀ i, F i} (hσ : σ ∈ sclSet I)
    (hs : s ∈ dirSet I e) : σ * s ∈ dirSet I e := by
  rw [mem_sclSet] at hσ
  rw [mem_dirSet] at hs ⊢
  intro i
  refine ⟨fun hi => mul_mem_line ((hσ i).1 hi) ((hs i).1 hi), fun hi => ?_⟩
  simp [(hs i).2 hi]

/-- Translating by an element of `V` permutes `V`. -/
theorem sum_dirSet_add {M : Type*} [AddCommMonoid M] {I : Finset ι} {e u : ∀ i, F i}
    (hu : u ∈ dirSet I e) (G : (∀ i, F i) → M) :
    ∑ t ∈ dirSet I e, G (u + t) = ∑ t ∈ dirSet I e, G t :=
  Finset.sum_nbij' (fun t => u + t) (fun t => t - u) (fun _ ht => add_mem_dirSet hu ht)
    (fun _ ht => sub_mem_dirSet ht hu) (fun _ _ => by simp) (fun _ _ => by simp)
    (fun _ _ => rfl)

/-- **One more coordinate of `V`**: `V_{I ∪ {i₀}} = V_I + 𝔽_p e_{i₀}` at `i₀`. -/
theorem sum_dirSet_insert {M : Type*} [AddCommMonoid M] {i₀ : ι} {I : Finset ι} (hi₀ : i₀ ∉ I)
    (e : ∀ i, F i) (G : (∀ i, F i) → M) :
    ∑ s ∈ dirSet (insert i₀ I) e, G s =
      ∑ a ∈ line (e i₀), ∑ s ∈ dirSet I e, G (s + Pi.single i₀ a) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => p.2 + Pi.single i₀ p.1)
    (fun s => (s i₀, s - Pi.single i₀ (s i₀))) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a, s⟩ hp
    rw [Finset.mem_product] at hp
    obtain ⟨ha, hs⟩ := hp
    rw [mem_dirSet] at hs ⊢
    intro i
    by_cases hi : i = i₀
    · subst hi
      have h0 : s i = 0 := (hs i).2 hi₀
      refine ⟨fun _ => ?_, fun h => absurd (Finset.mem_insert_self _ _) h⟩
      simpa [h0] using ha
    · have hne : i ∈ insert i₀ I ↔ i ∈ I := by simp [hi]
      simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero, hne]
      exact hs i
  · intro s hs
    rw [mem_dirSet] at hs
    rw [Finset.mem_product]
    refine ⟨(hs i₀).1 (Finset.mem_insert_self _ _), ?_⟩
    rw [mem_dirSet]
    intro i
    by_cases hi : i = i₀
    · subst hi
      exact ⟨fun h => absurd h hi₀, fun _ => by simp⟩
    · have hne : i ∈ insert i₀ I ↔ i ∈ I := by simp [hi]
      simp only [Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero]
      rw [← hne]
      exact hs i
  · rintro ⟨a, s⟩ hp
    rw [Finset.mem_product] at hp
    have h0 : s i₀ = 0 := ((mem_dirSet.1 hp.2) i₀).2 hi₀
    simp [h0]
  · intro s _
    simp

/-- **One more slope**: `sclSet (I ∪ {i₀})` is `sclSet I` with a prime-field value at `i₀`. -/
theorem sum_sclSet_insert {M : Type*} [AddCommMonoid M] {i₀ : ι} {I : Finset ι} (hi₀ : i₀ ∉ I)
    (G : (∀ i, F i) → M) :
    ∑ σ ∈ sclSet (insert i₀ I), G σ =
      ∑ α ∈ line (1 : F i₀), ∑ σ ∈ sclSet I, G (Function.update σ i₀ α) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => Function.update p.2 i₀ p.1)
    (fun σ => (σ i₀, Function.update σ i₀ 1)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨α, σ⟩ hp
    rw [Finset.mem_product] at hp
    obtain ⟨hα, hσ⟩ := hp
    rw [mem_sclSet] at hσ ⊢
    intro i
    by_cases hi : i = i₀
    · subst hi
      refine ⟨fun _ => ?_, fun h => absurd (Finset.mem_insert_self _ _) h⟩
      simpa using hα
    · have hne : i ∈ insert i₀ I ↔ i ∈ I := by simp [hi]
      simp only [Function.update_of_ne hi, hne]
      exact hσ i
  · intro σ hσ
    rw [mem_sclSet] at hσ
    rw [Finset.mem_product]
    refine ⟨(hσ i₀).1 (Finset.mem_insert_self _ _), ?_⟩
    rw [mem_sclSet]
    intro i
    by_cases hi : i = i₀
    · subst hi
      exact ⟨fun h => absurd h hi₀, fun _ => by simp⟩
    · have hne : i ∈ insert i₀ I ↔ i ∈ I := by simp [hi]
      simp only [Function.update_of_ne hi]
      rw [← hne]
      exact hσ i
  · rintro ⟨α, σ⟩ hp
    rw [Finset.mem_product] at hp
    have h1 : σ i₀ = 1 := ((mem_sclSet.1 hp.2) i₀).2 hi₀
    simp only [Function.update_self, Function.update_idem, Prod.mk.injEq, true_and]
    rw [← h1, Function.update_eq_self]
  · intro σ _
    simp

/-- The size of `V`: one more coordinate multiplies it by `p_{i₀}`. -/
theorem card_dirSet_insert {i₀ : ι} {I : Finset ι} (hi₀ : i₀ ∉ I) {e : ∀ i, F i}
    (he : e i₀ ≠ 0) : #(dirSet (insert i₀ I) e) = ringChar (F i₀) * #(dirSet I e) := by
  rw [Finset.card_eq_sum_ones, sum_dirSet_insert hi₀ e (fun _ => 1)]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  rw [card_line he]

/-- **The size of `V`**: `v = ∏_{i ∈ I} p_i`. -/
theorem card_dirSet {I : Finset ι} {e : ∀ i, F i} (he : ∀ i ∈ I, e i ≠ 0) :
    #(dirSet I e) = ∏ i ∈ I, ringChar (F i) := by
  induction I using Finset.induction_on with
  | empty => simp [dirSet_empty]
  | insert i₀ I hi₀ ih =>
    rw [card_dirSet_insert hi₀ (he i₀ (Finset.mem_insert_self _ _)),
      ih (fun i hi => he i (Finset.mem_insert_of_mem hi)), Finset.prod_insert hi₀]

omit [Fintype ι] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
  [∀ i, Fact (ringChar (F i)).Prime] in
/-- The slope tuple with `α` at `i₀`, applied to a vector with `a` at `i₀`, then translated. -/
theorem update_mul_add_single (σ s t : ∀ i, F i) (i₀ : ι) (α a b : F i₀) (hs : s i₀ = 0)
    (ht : t i₀ = 0) :
    Function.update σ i₀ α * (s + Pi.single i₀ a) + (t + Pi.single i₀ b) =
      σ * s + t + Pi.single i₀ (α * a + b) := by
  funext i
  by_cases hi : i = i₀
  · subst hi
    simp [hs, ht]
  · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]

/-- **The free action of the slopes**: if `M(s, w)` has zero sums over the lines `s + 𝔽_{p_i}e_i`
in `s`, for every `i ∈ I`, then
`∑_{σ ∈ sclSet I} ∑_{t ∈ V} (∑_{s ∈ V} M(s, σs + t))² ≤ |V| ∑_{s, w ∈ V} M(s, w)²`. -/
theorem free_action (e : ∀ i, F i) (I : Finset ι) (he : ∀ i ∈ I, e i ≠ 0)
    (M : (∀ i, F i) → (∀ i, F i) → ℝ)
    (hM : ∀ i ∈ I, ∀ s w, ∑ a ∈ line (e i), M (s + Pi.single i a) w = 0) :
    ∑ σ ∈ sclSet I, ∑ t ∈ dirSet I e, (∑ s ∈ dirSet I e, M s (σ * s + t)) ^ 2 ≤
      #(dirSet I e) * ∑ s ∈ dirSet I e, ∑ w ∈ dirSet I e, M s w ^ 2 := by
  induction I using Finset.induction_on generalizing M with
  | empty =>
    simp [dirSet_empty, sclSet_empty]
  | insert i₀ I hi₀ ih =>
    have hIi : ∀ i ∈ I, e i ≠ 0 := fun i hi => he i (Finset.mem_insert_of_mem hi)
    have he₀ : e i₀ ≠ 0 := he i₀ (Finset.mem_insert_self _ _)
    have hV0 : ∀ s ∈ dirSet I e, s i₀ = 0 := fun s hs => ((mem_dirSet.1 hs) i₀).2 hi₀
    set N : (∀ i, F i) → (∀ i, F i) → F i₀ → F i₀ → ℝ := fun σ t a c =>
      ∑ s ∈ dirSet I e, M (s + Pi.single i₀ a) (σ * s + t + Pi.single i₀ c) with hNdef
    have hsplit : ∀ σ α, ∀ t ∈ dirSet I e, ∀ b,
        ∑ s ∈ dirSet (insert i₀ I) e, M s (Function.update σ i₀ α * s + (t + Pi.single i₀ b)) =
          ∑ a ∈ line (e i₀), N σ t a (α * a + b) := by
      intro σ α t ht b
      simp only [hNdef]
      rw [sum_dirSet_insert hi₀]
      refine sum_congr rfl (fun a _ => sum_congr rfl (fun s hs => ?_))
      rw [update_mul_add_single σ s t i₀ α a b (hV0 s hs) (hV0 t ht)]
    have hN : ∀ σ t c, ∑ a ∈ line (e i₀), N σ t a c = 0 := by
      intro σ t c
      simp only [hNdef]
      rw [Finset.sum_comm]
      exact sum_eq_zero (fun s _ => hM i₀ (Finset.mem_insert_self _ _) s _)
    have hM' : ∀ a c : F i₀, ∀ i ∈ I, ∀ s w, ∑ x ∈ line (e i),
        M (s + Pi.single i x + Pi.single i₀ a) (w + Pi.single i₀ c) = 0 := by
      intro a c i hi s w
      simp only [add_right_comm s (Pi.single i _) (Pi.single i₀ a)]
      exact hM i (Finset.mem_insert_of_mem hi) _ _
    have hcard : (#(dirSet (insert i₀ I) e) : ℝ) = ringChar (F i₀) * #(dirSet I e) := by
      rw [card_dirSet_insert hi₀ he₀]
      push_cast
      ring
    have hR : ∑ s ∈ dirSet (insert i₀ I) e, ∑ w ∈ dirSet (insert i₀ I) e, M s w ^ 2 =
        ∑ a ∈ line (e i₀), ∑ c ∈ line (e i₀), ∑ s ∈ dirSet I e, ∑ w ∈ dirSet I e,
          M (s + Pi.single i₀ a) (w + Pi.single i₀ c) ^ 2 := by
      rw [sum_dirSet_insert hi₀ e (fun s => ∑ w ∈ dirSet (insert i₀ I) e, M s w ^ 2)]
      refine sum_congr rfl (fun a _ => ?_)
      have h1 : ∀ s, ∑ w ∈ dirSet (insert i₀ I) e, M (s + Pi.single i₀ a) w ^ 2 =
          ∑ c ∈ line (e i₀), ∑ w ∈ dirSet I e, M (s + Pi.single i₀ a) (w + Pi.single i₀ c) ^ 2 :=
        fun s => sum_dirSet_insert hi₀ e (fun w => M (s + Pi.single i₀ a) w ^ 2)
      rw [sum_congr rfl (fun s _ => h1 s)]
      exact Finset.sum_comm
    calc ∑ σ ∈ sclSet (insert i₀ I), ∑ t ∈ dirSet (insert i₀ I) e,
          (∑ s ∈ dirSet (insert i₀ I) e, M s (σ * s + t)) ^ 2
          = ∑ α ∈ line (1 : F i₀), ∑ σ ∈ sclSet I, ∑ t ∈ dirSet (insert i₀ I) e,
              (∑ s ∈ dirSet (insert i₀ I) e, M s (Function.update σ i₀ α * s + t)) ^ 2 :=
            sum_sclSet_insert hi₀ _
        _ = ∑ α ∈ line (1 : F i₀), ∑ σ ∈ sclSet I, ∑ b ∈ line (e i₀), ∑ t ∈ dirSet I e,
              (∑ s ∈ dirSet (insert i₀ I) e,
                M s (Function.update σ i₀ α * s + (t + Pi.single i₀ b))) ^ 2 :=
            sum_congr rfl (fun α _ => sum_congr rfl (fun σ _ => sum_dirSet_insert hi₀ e _))
        _ = ∑ α ∈ line (1 : F i₀), ∑ σ ∈ sclSet I, ∑ b ∈ line (e i₀), ∑ t ∈ dirSet I e,
              (∑ a ∈ line (e i₀), N σ t a (α * a + b)) ^ 2 :=
            sum_congr rfl (fun α _ => sum_congr rfl (fun σ _ => sum_congr rfl (fun b _ =>
              sum_congr rfl (fun t ht => by rw [hsplit σ α t ht b]))))
        _ = ∑ σ ∈ sclSet I, ∑ t ∈ dirSet I e, ∑ α ∈ line (1 : F i₀), ∑ b ∈ line (e i₀),
              (∑ a ∈ line (e i₀), N σ t a (α * a + b)) ^ 2 := by
            refine Finset.sum_comm.trans (sum_congr rfl (fun σ _ => ?_))
            refine (sum_congr rfl (fun α _ => Finset.sum_comm)).trans ?_
            exact Finset.sum_comm
        _ ≤ ∑ σ ∈ sclSet I, ∑ t ∈ dirSet I e,
              ringChar (F i₀) * ∑ a ∈ line (e i₀), ∑ c ∈ line (e i₀), N σ t a c ^ 2 :=
            sum_le_sum (fun σ _ => sum_le_sum (fun t _ =>
              sum_sq_line_pairs_le he₀ (N σ t) (hN σ t)))
        _ = ringChar (F i₀) * ∑ σ ∈ sclSet I, ∑ t ∈ dirSet I e,
              ∑ a ∈ line (e i₀), ∑ c ∈ line (e i₀), N σ t a c ^ 2 := by
            simp only [← Finset.mul_sum]
        _ = ringChar (F i₀) * ∑ a ∈ line (e i₀), ∑ c ∈ line (e i₀),
              ∑ σ ∈ sclSet I, ∑ t ∈ dirSet I e, N σ t a c ^ 2 := by
            rw [sum_comm_pairs (sclSet I)]
        _ ≤ ringChar (F i₀) * ∑ a ∈ line (e i₀), ∑ c ∈ line (e i₀),
              #(dirSet I e) * ∑ s ∈ dirSet I e, ∑ w ∈ dirSet I e,
                M (s + Pi.single i₀ a) (w + Pi.single i₀ c) ^ 2 := by
            gcongr with a _ c _
            exact ih hIi (fun s w => M (s + Pi.single i₀ a) (w + Pi.single i₀ c)) (hM' a c)
        _ = #(dirSet (insert i₀ I) e) *
              ∑ s ∈ dirSet (insert i₀ I) e, ∑ w ∈ dirSet (insert i₀ I) e, M s w ^ 2 := by
            rw [hcard, hR]
            simp only [← Finset.mul_sum]
            ring

end Product

end ArithmeticRigidity.AssertionB
