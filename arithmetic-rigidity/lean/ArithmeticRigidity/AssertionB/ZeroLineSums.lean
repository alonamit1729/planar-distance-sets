/-
Section 14.4 of Price's manuscript (Hexagon 2612.03581v1): the function `f*`.

Section 14.4: "Put `V = ∏_{i∈I} V_i`, zero off `I`, `v = |V|`. [...] Let
`f∗ = ∏_{i∈I}(1 − E_{V_i})f`. By (14.3) the cost in correlation of using `f∗` in place of the
source `f` is at most `mrP^{−ϵ/3+o(ϵ)}`, less than half the threshold on `B`."

THIS FILE (Claude), for `f* = ∏_{i∈I} (1 − E_{V_i}) f` with `V_i = 𝔽_{p_i} e_i`, written with the
product of Section 14.1 as `removeAt (starDirs I e) univ f`:
* `starDirs I e`: the single direction `𝔽_{p_i} e_i` at `i ∈ I`, none elsewhere;
  `starDirs_subset`, `remNorm_starDirs_le`: the total weight of the product is at most `2^m`.
* `sum_line_add`: a sum over a line is unchanged by adding a point of the line;
  `sum_line_sub_avgL`: `(1 − E_V) u` has zero sums on the lines `x + V`.
* `removeAt_starDirs_line_sum`: **`f*` has zero sums on the lines `x + 𝔽_{p_i} e_i`, `i ∈ I`**.
* `sum_sq_sub_removeAt_starDirs_le`: **the cost of `f*`**:
  `‖f − f*‖₂² ≤ (2^{m+1} − 2) N² ∑_{i∈I} ‖E_{V_i} f‖₂²`, `N ≤ 2^m` the total weight (one
  coordinate at a time, with `‖a + b‖₂² ≤ 2‖a‖₂² + 2‖b‖₂²`).
* `cor_ge_of_sub`: a source close to `u` in `ℓ²` has nearly the same correlations.
* `CorrBounds.of_le`, `corrBounds_abs_removeAt'`: the bounds (14.1) for `|u|` pass to
  `|∏_{i∈s}(1 − ∑_{V∈𝒱_i} E_V) u|` with the loss multiplied by `N`, for signed `u` (the
  manuscript's "taking any of these averages preserves the bounds").
* `sum_biUnion_le_sums`: a nonnegative sum over a union of sets.
-/
import ArithmeticRigidity.AssertionB.RemovalBounds

open Finset

namespace ArithmeticRigidity.AssertionB

/-- A sum of a nonnegative function over a union of sets is at most the sum of the sums. -/
theorem sum_biUnion_le_sums {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    {φ : β → ℝ} (hφ : ∀ x, 0 ≤ φ x) : ∑ x ∈ s.biUnion t, φ x ≤ ∑ k ∈ s, ∑ x ∈ t k, φ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := φ)
    have h0 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, φ x := Finset.sum_nonneg (fun x _ => hφ x)
    linarith

/-- **A nearby source**: if `‖u − u'‖₂²‖w‖₂² ≤ c²`, then `⟨k u', w⟩ ≥ ⟨k u, w⟩ − c`. -/
theorem cor_ge_of_sub {G α : Type*} [Group G] [MulAction G α] [Fintype α] (u u' w : α → ℝ)
    (k : G) {c : ℝ} (hc : 0 ≤ c) (h : (∑ x, (u x - u' x) ^ 2) * ∑ x, w x ^ 2 ≤ c ^ 2) :
    cor u w k - c ≤ cor u' w k := by
  have hsub : cor u w k - cor u' w k = cor (fun x => u x - u' x) w k := by
    unfold cor
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  have h2 : cor (fun x => u x - u' x) w k ^ 2 ≤ c ^ 2 :=
    (cor_sq_le (fun x => u x - u' x) w k).trans h
  have h3 := (abs_le_of_sq_le_sq' h2 hc).2
  linarith

section Bounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

/-- The bounds (14.1) pass to a smaller nonnegative array. -/
theorem CorrBounds.of_le {a a' : (∀ i, F i) → ℝ} {r P X : ℝ} (h0 : ∀ x, 0 ≤ a x)
    (hle : ∀ x, a x ≤ a' x) (h : CorrBounds a' r P X) : CorrBounds a r P X := by
  obtain ⟨_, h1, h2, h3, h4⟩ := h
  exact ⟨h0, (Finset.sum_le_sum (fun x _ => hle x)).trans h1, fun x => (hle x).trans (h2 x),
    fun i t => (Finset.sum_le_sum (fun x _ => hle x)).trans (h3 i t),
    fun i v => (Finset.sum_le_sum (fun x _ => hle x)).trans (h4 i v)⟩

variable [∀ i, Fact (ringChar (F i)).Prime]

/-- **The bounds (14.1) after removing averages, for a signed source**: if `|u|` has them with the
loss `X`, then `|∏_{i∈s}(1 − ∑_{V∈𝒱_i} E_V) u|` has them with the loss `NX`. -/
theorem corrBounds_abs_removeAt' (𝒱 : ∀ i, Finset (Finset (F i)))
    (h𝒱 : ∀ i, 𝒱 i ⊆ lines (F i)) (s : Finset ι) {u : (∀ i, F i) → ℝ} {r P X : ℝ}
    (hu : CorrBounds (fun x => |u x|) r P X) (hr : 0 ≤ r) (hP : 0 < P) :
    CorrBounds (fun x => |removeAt 𝒱 s u x|) r P (remNorm 𝒱 * X) := by
  have hX : 0 ≤ X := (hu.1 0).trans (hu.2.2.1 0)
  have h := corrBounds_abs_tconv hu (fun t => |remKer 𝒱 s t|)
  have hK : ∑ t, |(fun t => |remKer 𝒱 s t|) t| ≤ remNorm 𝒱 := by
    simp only [abs_abs]
    exact sum_abs_remKer_le 𝒱 h𝒱 s
  refine CorrBounds.of_le (fun x => abs_nonneg _) (fun x => ?_)
    (h.mono hr hP (mul_le_mul_of_nonneg_right hK hX))
  refine le_trans ?_ (le_abs_self _)
  unfold removeAt tconv
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl (fun t _ => ?_)))
  rw [abs_mul]

end Bounds

section Star

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fact (ringChar (F i)).Prime]

/-- **The directions of §14.4**: the line `𝔽_{p_i} e_i` at `i ∈ I`, none elsewhere. -/
noncomputable def starDirs (I : Finset ι) (e : ∀ i, F i) (i : ι) : Finset (Finset (F i)) :=
  if i ∈ I then {line (e i)} else ∅

omit [Fintype ι] in
theorem starDirs_subset {I : Finset ι} {e : ∀ i, F i} (he : ∀ i ∈ I, e i ≠ 0) (i : ι) :
    starDirs I e i ⊆ lines (F i) := by
  unfold starDirs
  split_ifs with hi
  · rw [Finset.singleton_subset_iff]
    exact mem_lines.2 ⟨e i, he i hi, rfl⟩
  · exact Finset.empty_subset _

omit [∀ i, Fintype (F i)] in
/-- The total weight of `∏_{i∈I}(1 − E_{V_i})` is at most `2^m`. -/
theorem remNorm_starDirs_le (I : Finset ι) (e : ∀ i, F i) :
    remNorm (starDirs I e) ≤ 2 ^ Fintype.card ι := by
  unfold remNorm
  calc ∏ i, (1 + (#(starDirs I e i) : ℝ)) ≤ ∏ _i : ι, (2 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
        have h1 : #(starDirs I e i) ≤ 1 := by
          unfold starDirs
          split_ifs <;> simp
        have h1' : (#(starDirs I e i) : ℝ) ≤ 1 := by exact_mod_cast h1
        linarith
    _ = 2 ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (F i)] in
/-- A sum over the line `𝔽_p e` is unchanged by adding a point of the line. -/
theorem sum_line_add {i : ι} {e : F i} (he : e ≠ 0) {a : F i} (ha : a ∈ line e)
    (G : F i → ℝ) : ∑ z ∈ line e, G (a + z) = ∑ z ∈ line e, G z := by
  obtain ⟨c₀, rfl⟩ := mem_line.1 ha
  rw [sum_line he (fun z => G (pcast c₀ * e + z)), sum_line he G]
  exact Fintype.sum_equiv (Equiv.addLeft c₀) _ _
    (fun c => by simp only [Equiv.coe_addLeft, map_add, add_mul])

omit [Fintype ι] in
/-- `(1 − E_V) u` has zero sums on the lines `x + V`, for a direction `V = 𝔽_{p_i} e`. -/
theorem sum_line_sub_avgL {i : ι} {e : F i} (he : e ≠ 0) (u : (∀ i, F i) → ℝ)
    (x : ∀ i, F i) :
    ∑ a ∈ line e, (u (x + Pi.single i a) - avgL i (line e) u (x + Pi.single i a)) = 0 := by
  have hcard : ((#(line e) : ℕ) : ℝ) ≠ 0 := by
    rw [card_line he]
    exact_mod_cast (Fact.out : (ringChar (F i)).Prime).ne_zero
  have h : ∀ a ∈ line e, ∑ z ∈ line e, u (x + Pi.single i a + Pi.single i z) =
      ∑ z ∈ line e, u (x + Pi.single i z) := by
    intro a ha
    have := sum_line_add he ha (fun z => u (x + Pi.single i z))
    simpa [Pi.single_add, add_assoc] using this
  calc ∑ a ∈ line e, (u (x + Pi.single i a) - avgL i (line e) u (x + Pi.single i a))
      = ∑ a ∈ line e, u (x + Pi.single i a) - (#(line e) : ℝ)⁻¹ *
          ∑ a ∈ line e, ∑ z ∈ line e, u (x + Pi.single i a + Pi.single i z) := by
        simp only [avgL_apply]
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = ∑ a ∈ line e, u (x + Pi.single i a) - (#(line e) : ℝ)⁻¹ *
          ∑ _a ∈ line e, ∑ z ∈ line e, u (x + Pi.single i z) := by
        rw [Finset.sum_congr rfl h]
    _ = 0 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul,
          sub_self]

/-- **`f*` has zero line sums**: `∑_{a ∈ 𝔽_{p_i}e_i} f*(x + a) = 0` for `i ∈ I`. -/
theorem removeAt_starDirs_line_sum {I : Finset ι} {e : ∀ i, F i} (w : (∀ i, F i) → ℝ) {i : ι}
    (hi : i ∈ I) (hei : e i ≠ 0) (x : ∀ i, F i) :
    ∑ a ∈ line (e i), removeAt (starDirs I e) univ w (x + Pi.single i a) = 0 := by
  have huniv : (univ : Finset ι) = insert i (univ.erase i) :=
    (Finset.insert_erase (mem_univ i)).symm
  rw [huniv, removeAt_insert _ (Finset.notMem_erase i univ), tconv_remW]
  have hdir : starDirs I e i = {line (e i)} := by simp [starDirs, hi]
  rw [hdir, Finset.sum_singleton]
  exact sum_line_sub_avgL hei _ x

/-- **The cost of `f*`** (one coordinate at a time):
`‖w − ∏_{i∈s∩I}(1 − E_{V_i}) w‖₂² ≤ (2^{|s|+1} − 2) N² ∑_{i∈I} ‖E_{V_i} w‖₂²`. -/
theorem sum_sq_sub_removeAt_starDirs_le {I : Finset ι} {e : ∀ i, F i} (he : ∀ i ∈ I, e i ≠ 0)
    (w : (∀ i, F i) → ℝ) (s : Finset ι) :
    ∑ x, (w x - removeAt (starDirs I e) s w x) ^ 2 ≤ ((2 : ℝ) ^ (#s + 1) - 2) *
      (remNorm (starDirs I e) ^ 2 * ∑ i ∈ I, ∑ x, avgL i (line (e i)) w x ^ 2) := by
  set T := remNorm (starDirs I e) ^ 2 * ∑ i ∈ I, ∑ x, avgL i (line (e i)) w x ^ 2 with hT
  have hT0 : 0 ≤ T :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun x _ => sq_nonneg _)))
  induction s using Finset.induction_on with
  | empty => simp [removeAt_empty]
  | insert j s hj ih =>
    rw [removeAt_insert _ hj, tconv_remW, Finset.card_insert_of_notMem hj]
    by_cases hjI : j ∈ I
    · have hdir : starDirs I e j = {line (e j)} := by simp [starDirs, hjI]
      rw [hdir, Finset.sum_singleton, avgL_removeAt]
      have hB : ∑ x, removeAt (starDirs I e) s (avgL j (line (e j)) w) x ^ 2 ≤ T := by
        calc ∑ x, removeAt (starDirs I e) s (avgL j (line (e j)) w) x ^ 2
            ≤ remNorm (starDirs I e) ^ 2 * ∑ x, avgL j (line (e j)) w x ^ 2 :=
              sum_sq_removeAt_le_norm _ (starDirs_subset he) s _
          _ ≤ T := by
              rw [hT]
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              exact Finset.single_le_sum (f := fun i => ∑ x, avgL i (line (e i)) w x ^ 2)
                (fun i _ => Finset.sum_nonneg (fun x _ => sq_nonneg _)) hjI
      calc ∑ x, (w x - (removeAt (starDirs I e) s w -
            removeAt (starDirs I e) s (avgL j (line (e j)) w)) x) ^ 2
          ≤ ∑ x, (2 * (w x - removeAt (starDirs I e) s w x) ^ 2 +
              2 * removeAt (starDirs I e) s (avgL j (line (e j)) w) x ^ 2) := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            simp only [Pi.sub_apply]
            nlinarith [sq_nonneg (w x - removeAt (starDirs I e) s w x -
              removeAt (starDirs I e) s (avgL j (line (e j)) w) x)]
        _ = 2 * ∑ x, (w x - removeAt (starDirs I e) s w x) ^ 2 +
              2 * ∑ x, removeAt (starDirs I e) s (avgL j (line (e j)) w) x ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * (((2 : ℝ) ^ (#s + 1) - 2) * T) + 2 * T :=
            add_le_add (mul_le_mul_of_nonneg_left ih (by norm_num))
              (mul_le_mul_of_nonneg_left hB (by norm_num))
        _ = ((2 : ℝ) ^ (#s + 1 + 1) - 2) * T := by ring
    · have hdir : starDirs I e j = ∅ := by simp [starDirs, hjI]
      rw [hdir, Finset.sum_empty, sub_zero]
      calc ∑ x, (w x - removeAt (starDirs I e) s w x) ^ 2 ≤ ((2 : ℝ) ^ (#s + 1) - 2) * T := ih
        _ ≤ ((2 : ℝ) ^ (#s + 1 + 1) - 2) * T := by
            refine mul_le_mul_of_nonneg_right ?_ hT0
            have : (2 : ℝ) ^ (#s + 1) ≤ 2 ^ (#s + 1 + 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            linarith

end Star

end ArithmeticRigidity.AssertionB
