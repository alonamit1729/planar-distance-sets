/-
The cost of one removed group in Section 15.3 of Price's manuscript (Hexagon 2612.03581v1),
second rule, tests of one coordinate per place.

"While the desired `D₀` fails in a test, use the following rules in order, recomputing masses on
the current set `P′`. (1) If in any partition the classes of mass `> D₀S^{−200}` have total mass
at least `S^{−100}`, choose one such partition and remove the union of its indicated classes as
one group. (2) Otherwise remove a single largest class across the test's partitions." ...
"For a second-rule group of mass `α > D₀`, on unit motions every match from the group enters one
target class with mass `β_j ≤ α`. Across its partition `∑_j β_j^{3/2} ≤ α√(S^{−100}) +
√(D₀S^{−200}) ≤ 2√α S^{−100}`. Thus (15.3) bounds the sum of `e²` over `e ≥ 2` by
`O(n³LS^{−100}α²)`, and the sum of `ef` there by `O(n³LS^{−50}α)` by Cauchy–Schwarz. The same works
on nonunits in tests 1 and 2. At nonunit places take the forced target coordinates and at unit
places the images of the chosen coordinates. Every match from the group still enters a single
class of an allowed partition, with a bounded number of choices of partitions." ... "Finally
occurrences `e = 1` cost `O(n³/K_*)` per second-rule group." (Section 15.3)

THIS FILE (Claude):
* `sum_card_mul_le`: the split at `e ≥ 2`: `∑ e f ≤ √(2∑ e(e − 1)) √(∑ f²) + ∑ f`.
* `sum_card_big_zclasses`, `sum_zclasses_sqrt_le`: the classes of more than `m` points hold the
  points in such classes; `∑_E |E|√|E| ≤ √M₁ T + √m |W|` if all classes have at most `M₁` points
  and those of more than `m` points hold at most `T` points.
* `sum_sq_range_le`, `sum_range_le`, `card_range_le`: over motions in the range `k_g(P₀) ≥ K₁ ≥ 2`,
  `∑ k_g² ≤ Γ`, `∑ k_g ≤ Γ/K₁`, `#M ≤ Γ/K₁²`, `Γ = 8Cn³(4 + 6 log n)` (Guth and Katz).
* `graphZ J c`: the partition of a test of one coordinate per place, coordinate `c 𝔭` at `𝔭 ∈ J`.
  `exists_target_graph`: every match from a class of such a partition enters a single class of
  another one (images of the chosen coordinates at unit places, forced coordinates elsewhere).
* `rule2_list_cost`: the cost of a second-rule group in a test of one coordinate per place.
-/
import ArithmeticRigidity.AssertionB.RemovalOrder

open Finset NumberField IsDedekindDomain

namespace ArithmeticRigidity.AssertionB

/-- For nonnegative terms, a sum over a union of families is at most the sum of the sums. -/
theorem sum_biUnion_le_sum_sum {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h := sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := sum_nonneg fun x _ => hf x
    linarith

/-- **Repeated and single matches**: for sets `S i` and `f i ≥ 0`,
`∑_i |S i| f i ≤ √(2 ∑_i |S i|(|S i| − 1)) √(∑_i (f i)²) + ∑_i f i`. -/
theorem sum_card_mul_le {ι α : Type*} [DecidableEq α] (M : Finset ι) (S : ι → Finset α)
    (f : ι → ℝ) (hf : ∀ i ∈ M, 0 ≤ f i) :
    ∑ i ∈ M, (#(S i) : ℝ) * f i ≤
      √(2 * ∑ i ∈ M, (#(S i).offDiag : ℝ)) * √(∑ i ∈ M, f i ^ 2) + ∑ i ∈ M, f i := by
  classical
  rw [← sum_filter_add_sum_filter_not M (fun i => 2 ≤ #(S i))]
  have h1 : ∑ i ∈ M.filter (fun i => ¬ 2 ≤ #(S i)), (#(S i) : ℝ) * f i ≤ ∑ i ∈ M, f i := by
    refine le_trans (sum_le_sum fun i hi => ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hf i hi)
    have h := (mem_filter.1 hi).2
    have h' : (#(S i) : ℝ) ≤ 1 := by exact_mod_cast (by omega : #(S i) ≤ 1)
    have := hf i (mem_filter.1 hi).1
    nlinarith
  have hsq : ∑ i ∈ M.filter (fun i => 2 ≤ #(S i)), (#(S i) : ℝ) ^ 2 ≤
      2 * ∑ i ∈ M, (#(S i).offDiag : ℝ) := by
    have : ∀ i ∈ M.filter (fun i => 2 ≤ #(S i)), (#(S i) : ℝ) ^ 2 ≤
        2 * (#(S i).offDiag : ℝ) := by
      intro i hi
      have h2 : (2 : ℝ) ≤ #(S i) := by exact_mod_cast (mem_filter.1 hi).2
      rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
      nlinarith
    refine (sum_le_sum this).trans ?_
    rw [← mul_sum]
    gcongr
    exact filter_subset _ _
  have h2 : ∑ i ∈ M.filter (fun i => 2 ≤ #(S i)), (#(S i) : ℝ) * f i ≤
      √(2 * ∑ i ∈ M, (#(S i).offDiag : ℝ)) * √(∑ i ∈ M, f i ^ 2) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    gcongr
    exact filter_subset _ _
  linarith

/-- **Repeated matches on both sides**: for sets `S i ⊆ T i`,
`∑_i |S i||T i| ≤ √(2 ∑_i |S i|(|S i| − 1)) √(2 ∑_i |T i|(|T i| − 1)) + ∑_i |T i|`. -/
theorem sum_card_mul_card_le {ι α : Type*} [DecidableEq α] (M : Finset ι) (S T : ι → Finset α)
    (hST : ∀ i ∈ M, S i ⊆ T i) :
    ∑ i ∈ M, (#(S i) : ℝ) * #(T i) ≤
      √(2 * ∑ i ∈ M, (#(S i).offDiag : ℝ)) * √(2 * ∑ i ∈ M, (#(T i).offDiag : ℝ)) +
        ∑ i ∈ M, (#(T i) : ℝ) := by
  classical
  rw [← sum_filter_add_sum_filter_not M (fun i => 2 ≤ #(S i))]
  have h1 : ∑ i ∈ M.filter (fun i => ¬ 2 ≤ #(S i)), (#(S i) : ℝ) * #(T i) ≤
      ∑ i ∈ M, (#(T i) : ℝ) := by
    refine le_trans (sum_le_sum fun i hi => ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => Nat.cast_nonneg _)
    have h := (mem_filter.1 hi).2
    have h' : (#(S i) : ℝ) ≤ 1 := by exact_mod_cast (by omega : #(S i) ≤ 1)
    have : (0 : ℝ) ≤ #(T i) := Nat.cast_nonneg _
    nlinarith
  have hsq : ∀ s : Finset α, 2 ≤ #s → (#s : ℝ) ^ 2 ≤ 2 * (#s.offDiag : ℝ) := by
    intro s hs
    have h2 : (2 : ℝ) ≤ #s := by exact_mod_cast hs
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    nlinarith
  have hS : ∑ i ∈ M.filter (fun i => 2 ≤ #(S i)), (#(S i) : ℝ) ^ 2 ≤
      2 * ∑ i ∈ M, (#(S i).offDiag : ℝ) := by
    refine (sum_le_sum fun i hi => hsq _ (mem_filter.1 hi).2).trans ?_
    rw [← mul_sum]
    gcongr
    exact filter_subset _ _
  have hT : ∑ i ∈ M.filter (fun i => 2 ≤ #(S i)), (#(T i) : ℝ) ^ 2 ≤
      2 * ∑ i ∈ M, (#(T i).offDiag : ℝ) := by
    refine (sum_le_sum fun i hi => hsq _ ?_).trans ?_
    · exact (mem_filter.1 hi).2.trans (card_le_card (hST i (mem_filter.1 hi).1))
    rw [← mul_sum]
    gcongr
    exact filter_subset _ _
  have h2 : ∑ i ∈ M.filter (fun i => 2 ≤ #(S i)), (#(S i) : ℝ) * #(T i) ≤
      √(2 * ∑ i ∈ M, (#(S i).offDiag : ℝ)) * √(2 * ∑ i ∈ M, (#(T i).offDiag : ℝ)) :=
    (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
      (mul_le_mul (Real.sqrt_le_sqrt hS) (Real.sqrt_le_sqrt hT) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))
  linarith

section ClassSums

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

/-- The classes of more than `m` points hold exactly the points of `W` in such classes. -/
theorem sum_card_big_zclasses {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    (ha : ∀ q ∈ Z, a q.1 q.2 ≠ 0) (m : ℝ) :
    ∑ E ∈ (zclasses hK a W Z).filter (fun E => m < #E), #E =
      #(W.filter fun x => m < #(zcls hK a W Z x)) := by
  classical
  have hdisj : ∀ E ∈ (zclasses hK a W Z).filter (fun E => m < #E),
      ∀ E' ∈ (zclasses hK a W Z).filter (fun E => m < #E), E ≠ E' → Disjoint (id E) (id E') :=
    fun E hE E' hE' hne =>
      pairwiseDisjoint_zclasses W Z (mem_filter.1 hE).1 (mem_filter.1 hE').1 hne
  have h := card_biUnion hdisj
  simp only [id] at h
  rw [← h]
  congr 1
  ext x
  simp only [mem_biUnion, mem_filter, id]
  constructor
  · rintro ⟨E, ⟨hE, hm⟩, hx⟩
    obtain ⟨y, -, rfl⟩ := mem_image.1 hE
    refine ⟨zcls_subset W Z y hx, ?_⟩
    rwa [zcls_eq_of_mem hx]
  · rintro ⟨hx, hm⟩
    exact ⟨zcls hK a W Z x, ⟨zcls_mem_zclasses hx, hm⟩, self_mem_zcls ha hx⟩

/-- **The 3/2-moment of the classes** (Section 15.3: "Across its partition
`∑_j β_j^{3/2} ≤ α√(S^{−100}) + √(D₀S^{−200})`"): if every class has at most `M₁` points and the
points in classes of more than `m` points number at most `T`, then
`∑_E |E|√|E| ≤ √M₁ T + √m |W|`. -/
theorem sum_zclasses_sqrt_le {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    (ha : ∀ q ∈ Z, a q.1 q.2 ≠ 0) {m M₁ T : ℝ}
    (hmax : ∀ x ∈ W, (#(zcls hK a W Z x) : ℝ) ≤ M₁)
    (hT : (#(W.filter fun x => m < #(zcls hK a W Z x)) : ℝ) ≤ T) :
    ∑ E ∈ zclasses hK a W Z, (#E : ℝ) * √(#E : ℝ) ≤ √M₁ * T + √m * #W := by
  classical
  rw [← sum_filter_add_sum_filter_not (zclasses hK a W Z) (fun E => m < (#E : ℝ))]
  have hbig : ∑ E ∈ (zclasses hK a W Z).filter (fun E => m < (#E : ℝ)), (#E : ℝ) * √(#E : ℝ) ≤
      √M₁ * T := by
    have h1 : ∀ E ∈ (zclasses hK a W Z).filter (fun E => m < (#E : ℝ)),
        (#E : ℝ) * √(#E : ℝ) ≤ √M₁ * #E := by
      intro E hE
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_filter.1 hE).1
      rw [mul_comm]
      gcongr
      exact hmax x hx
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    have h2 := sum_card_big_zclasses (hK := hK) (W := W) ha m
    have h3 : ∑ E ∈ (zclasses hK a W Z).filter (fun E => m < (#E : ℝ)), (#E : ℝ) ≤ T := by
      have h4 : ((∑ E ∈ (zclasses hK a W Z).filter (fun E => m < (#E : ℝ)), #E : ℕ) : ℝ) =
          (#(W.filter fun x => m < #(zcls hK a W Z x)) : ℝ) := by rw [h2]
      rw [Nat.cast_sum] at h4
      linarith
    have : 0 ≤ √M₁ := Real.sqrt_nonneg _
    gcongr
  have hsmall : ∑ E ∈ (zclasses hK a W Z).filter (fun E => ¬ m < (#E : ℝ)), (#E : ℝ) * √(#E : ℝ) ≤
      √m * #W := by
    have h1 : ∀ E ∈ (zclasses hK a W Z).filter (fun E => ¬ m < (#E : ℝ)),
        (#E : ℝ) * √(#E : ℝ) ≤ √m * #E := by
      intro E hE
      rw [mul_comm]
      gcongr
      exact not_lt.1 (mem_filter.1 hE).2
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    have h2 : ∑ E ∈ (zclasses hK a W Z).filter (fun E => ¬ m < (#E : ℝ)), (#E : ℝ) ≤ #W := by
      have := sum_card_le_of_subset_zclasses (hK := hK) (a := a) (W := W) (Z := Z)
        (filter_subset (fun E => ¬ m < (#E : ℝ)) (zclasses hK a W Z))
      exact_mod_cast this
    have : 0 ≤ √m := Real.sqrt_nonneg _
    gcongr
  linarith

/-- The same when every class has at most `M₁ ≥ 0` points: `∑_E |E|√|E| ≤ √M₁ |W|`. -/
theorem sum_zclasses_sqrt_le_of_le {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {M₁ : ℝ} (hmax : ∀ x ∈ W, (#(zcls hK a W Z x) : ℝ) ≤ M₁) :
    ∑ E ∈ zclasses hK a W Z, (#E : ℝ) * √(#E : ℝ) ≤ √M₁ * #W := by
  have h1 : ∀ E ∈ zclasses hK a W Z, (#E : ℝ) * √(#E : ℝ) ≤ √M₁ * #E := by
    intro E hE
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hE
    rw [mul_comm]
    gcongr
    exact hmax x hx
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  have h2 : ∑ E ∈ zclasses hK a W Z, (#E : ℝ) ≤ #W := by
    exact_mod_cast sum_card_le_of_subset_zclasses (hK := hK) (a := a) (subset_refl _)
  have : 0 ≤ √M₁ := Real.sqrt_nonneg _
  gcongr

end ClassSums

section Range

variable {K : IntermediateField ℚ ℂ} {hK : ConjStable K}

/-- **Guth and Katz over the range**: for motions with `k_g(P₀) ≥ K₁ ≥ 2`, `|P₀| ≤ n`,
`∑ k_g(P₀)² ≤ 8Cn³(4 + 6 log n)`. -/
theorem sum_sq_range_le {C K₁ up : ℝ} (hC : 0 ≤ C) (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C)
    (hK₁ : 2 ≤ K₁) {P₀ : Finset K} {n : ℕ} (hn : #P₀ ≤ n) (ε : Fin 2) (M : Finset (K × K))
    (hM : ∀ g ∈ M, InRange hK P₀ ε K₁ up g) :
    ∑ g ∈ M, (#(omatch hK P₀ ε g) : ℝ) ^ 2 ≤ 8 * C * n ^ 3 * (4 + 6 * Real.log n) := by
  rcases M.eq_empty_or_nonempty with h0 | ⟨g₀, hg₀⟩
  · rw [h0, sum_empty]
    have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    positivity
  have h2 : (2 : ℝ) ≤ #P₀ := by
    have h := (hM g₀ hg₀).2.1
    have : (#(omatch hK P₀ ε g₀) : ℝ) ≤ #P₀ := by
      exact_mod_cast card_le_card (omatch_subset P₀ ε g₀)
    linarith
  have h := sum_sq_omatch_le hC hGK le_rfl P₀ h2 ε M fun g hg =>
    ⟨(hM g hg).1, hK₁.trans (hM g hg).2.1⟩
  have hnP : (#P₀ : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : Real.log (#P₀ / 2) ≤ Real.log n :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog0 : 0 ≤ Real.log (#P₀ / 2) := Real.log_nonneg (by linarith)
  calc _ ≤ 8 * C * (#P₀ : ℝ) ^ 3 * (4 + 6 * Real.log (#P₀ / 2)) := h
    _ ≤ 8 * C * n ^ 3 * (4 + 6 * Real.log n) := by gcongr

/-- `∑ k_g(P₀) ≤ Γ/K₁` over the range, from `∑ k_g(P₀)² ≤ Γ` and `k_g(P₀) ≥ K₁ > 0`. -/
theorem sum_range_le {K₁ up Γ : ℝ} (hK₁ : 0 < K₁) {P₀ : Finset K} (ε : Fin 2)
    (M : Finset (K × K)) (hM : ∀ g ∈ M, InRange hK P₀ ε K₁ up g)
    (hΓ : ∑ g ∈ M, (#(omatch hK P₀ ε g) : ℝ) ^ 2 ≤ Γ) :
    ∑ g ∈ M, (#(omatch hK P₀ ε g) : ℝ) ≤ Γ / K₁ := by
  rw [le_div_iff₀ hK₁, sum_mul]
  refine le_trans (sum_le_sum fun g hg => ?_) hΓ
  rw [sq]
  exact mul_le_mul_of_nonneg_left (hM g hg).2.1 (Nat.cast_nonneg _)

/-- `#M ≤ Γ/K₁²` over the range. -/
theorem card_range_le {K₁ up Γ : ℝ} (hK₁ : 0 < K₁) {P₀ : Finset K} (ε : Fin 2)
    (M : Finset (K × K)) (hM : ∀ g ∈ M, InRange hK P₀ ε K₁ up g)
    (hΓ : ∑ g ∈ M, (#(omatch hK P₀ ε g) : ℝ) ^ 2 ≤ Γ) :
    (#M : ℝ) ≤ Γ / K₁ ^ 2 := by
  rw [le_div_iff₀ (by positivity), card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_mul]
  refine le_trans (sum_le_sum fun g hg => ?_) hΓ
  rw [one_mul]
  have := (hM g hg).2.1
  gcongr

end Range


section Partitions

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

omit [NumberField K] in
theorem graphFn_injective (c : HeightOneSpectrum (𝓞 K) → Fin 2) :
    Function.Injective (fun 𝔭 : HeightOneSpectrum (𝓞 K) => (𝔭, c 𝔭)) :=
  fun _ _ h => congrArg Prod.fst h

/-- The partition of a test of one coordinate per place (tests 1 and 2): the coordinate `c 𝔭` at
each place `𝔭 ∈ J`. -/
def graphZ (J : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → Fin 2) :
    Finset (HeightOneSpectrum (𝓞 K) × Fin 2) :=
  J.map ⟨fun 𝔭 => (𝔭, c 𝔭), graphFn_injective c⟩

/-- The partition of test 3: both coordinates at the place `𝔭`. -/
def bothZ (𝔭 : HeightOneSpectrum (𝓞 K)) : Finset (HeightOneSpectrum (𝓞 K) × Fin 2) :=
  {𝔭} ×ˢ univ

omit [NumberField K] in
theorem mem_graphZ {J : Finset (HeightOneSpectrum (𝓞 K))} {c : HeightOneSpectrum (𝓞 K) → Fin 2}
    {q : HeightOneSpectrum (𝓞 K) × Fin 2} : q ∈ graphZ J c ↔ q.1 ∈ J ∧ q.2 = c q.1 := by
  unfold graphZ
  rw [mem_map]
  constructor
  · rintro ⟨𝔭, h𝔭, rfl⟩
    exact ⟨h𝔭, rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨q.1, h1, Prod.ext rfl h2.symm⟩

omit [NumberField K] in
theorem forall_mem_graphZ {J : Finset (HeightOneSpectrum (𝓞 K))}
    {c : HeightOneSpectrum (𝓞 K) → Fin 2} {R : HeightOneSpectrum (𝓞 K) → Fin 2 → Prop} :
    (∀ q ∈ graphZ J c, R q.1 q.2) ↔ ∀ 𝔭 ∈ J, R 𝔭 (c 𝔭) := by
  constructor
  · intro h 𝔭 h𝔭
    exact h (𝔭, c 𝔭) (mem_graphZ.2 ⟨h𝔭, rfl⟩)
  · intro h q hq
    obtain ⟨h1, h2⟩ := mem_graphZ.1 hq
    rw [h2]
    exact h q.1 h1

omit [NumberField K] in
theorem graphZ_congr {J : Finset (HeightOneSpectrum (𝓞 K))}
    {c c' : HeightOneSpectrum (𝓞 K) → Fin 2} (h : ∀ 𝔭 ∈ J, c 𝔭 = c' 𝔭) :
    graphZ J c = graphZ J c' := by
  ext q
  rw [mem_graphZ, mem_graphZ]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.trans (h q.1 h1)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.trans (h q.1 h1).symm⟩

omit [NumberField K] in
theorem graphZ_singleton (𝔭 : HeightOneSpectrum (𝓞 K)) (c : HeightOneSpectrum (𝓞 K) → Fin 2) :
    graphZ {𝔭} c = {(𝔭, c 𝔭)} := by
  ext q
  rw [mem_graphZ, mem_singleton, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1] at h2
    exact Prod.ext h1 h2
  · rintro rfl
    exact ⟨rfl, rfl⟩

omit [NumberField K] in
theorem mem_bothZ {𝔭 : HeightOneSpectrum (𝓞 K)} {q : HeightOneSpectrum (𝓞 K) × Fin 2} :
    q ∈ bothZ 𝔭 ↔ q.1 = 𝔭 := by
  rw [bothZ, mem_product, mem_singleton]
  simp only [mem_univ, and_true]

omit [NumberField K] in
theorem forall_mem_bothZ {𝔭 : HeightOneSpectrum (𝓞 K)}
    {R : HeightOneSpectrum (𝓞 K) → Fin 2 → Prop} :
    (∀ q ∈ bothZ 𝔭, R q.1 q.2) ↔ R 𝔭 0 ∧ R 𝔭 1 := by
  constructor
  · intro h
    exact ⟨h (𝔭, 0) (mem_bothZ.2 rfl), h (𝔭, 1) (mem_bothZ.2 rfl)⟩
  · rintro ⟨h0, h1⟩ q hq
    rw [mem_bothZ] at hq
    obtain ⟨q1, q2⟩ := q
    simp only at hq
    subst hq
    fin_cases q2
    · exact h0
    · exact h1

omit [NumberField K] in
theorem zshift_bothZ (ε : Fin 2) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    zshift ε (bothZ 𝔭) = bothZ 𝔭 := by
  ext q
  rw [mem_zshift, mem_bothZ, mem_bothZ]

/-- **Every match from a class enters a single class of an allowed partition** (Section 15.3:
"At nonunit places take the forced target coordinates and at unit places the images of the chosen
coordinates. Every match from the group still enters a single class of an allowed partition"):
for a class `G` of `W` for one coordinate `c₀ 𝔭` per place `𝔭 ∈ J` and a motion with `|u| = 1`,
the matches from `G` into `W` all go into one class of `W` for some choice `c'` of one coordinate
per place. -/
theorem exists_target_graphZ {J : Finset (HeightOneSpectrum (𝓞 K))} {W : Finset K}
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) (hW : ∀ x ∈ W, ∀ 𝔭 ∈ J, ∀ c, NInt hK a z₀ 𝔭 c x)
    {c₀ : HeightOneSpectrum (𝓞 K) → Fin 2} {x₀ : K} {ε : Fin 2} {g : K × K}
    (hu : ‖(g.1 : ℂ)‖ = 1) (hne : (ointo hK (zcls hK a W (graphZ J c₀) x₀) W ε g).Nonempty) :
    ∃ (c' : HeightOneSpectrum (𝓞 K) → Fin 2), ∃ E ∈ zclasses hK a W (graphZ J c'),
      ointo hK (zcls hK a W (graphZ J c₀) x₀) W ε g ⊆
        ointo hK (zcls hK a W (graphZ J c₀) x₀) E ε g := by
  classical
  obtain ⟨G, hG⟩ : ∃ G, G = zcls hK a W (graphZ J c₀) x₀ := ⟨_, rfl⟩
  rw [← hG] at hne ⊢
  have hGW : G ⊆ W := hG ▸ zcls_subset W _ x₀
  have hsub : ointo hK G W ε g ⊆ omatch hK W ε g := ointo_mono hGW subset_rfl ε g
  have hc : ∀ 𝔭, ∃ c₂ : Fin 2, 𝔭 ∈ J → ∀ w ∈ ointo hK G W ε g, ∀ w' ∈ ointo hK G W ε g,
      SameRes hK a 𝔭 c₂ (g.1 * coordHom hK ε w + g.2) (g.1 * coordHom hK ε w' + g.2) := by
    intro 𝔭
    by_cases h𝔭 : 𝔭 ∈ J
    · by_cases hun : OUnit a 𝔭 ε g.1
      · refine ⟨c₀ 𝔭 + ε, fun _ w hw w' hw' => ?_⟩
        have key := sameRes_omotion_iff (hK := hK) (t := g.2) (ha 𝔭 h𝔭) hu hun (c₀ 𝔭 + ε) w w'
        rw [fin_two_add_add] at key
        refine key.2 ?_
        have hq : (𝔭, c₀ 𝔭) ∈ graphZ J c₀ := mem_graphZ.2 ⟨h𝔭, rfl⟩
        have hw1 := (mem_ointo.1 hw).1
        have hw'1 := (mem_ointo.1 hw').1
        rw [hG] at hw1 hw'1
        have h1 : SameRes hK a 𝔭 (c₀ 𝔭) x₀ w := (mem_zcls.1 hw1).2 (𝔭, c₀ 𝔭) hq
        have h2 : SameRes hK a 𝔭 (c₀ 𝔭) x₀ w' := (mem_zcls.1 hw'1).2 (𝔭, c₀ 𝔭) hq
        exact sameRes_trans (sameRes_symm h1) h2
      · obtain ⟨c₁, c₂, h⟩ := exists_forced_pair (ha 𝔭 h𝔭) hu hun (fun x hx => hW x hx 𝔭 h𝔭)
        exact ⟨c₂, fun _ w hw w' hw' => (h w (hsub hw) w' (hsub hw')).2⟩
    · exact ⟨0, fun h => absurd h h𝔭⟩
  choose c' hc' using hc
  obtain ⟨w₀, hw₀⟩ := hne
  have hy : g.1 * coordHom hK ε w₀ + g.2 ∈ W := (mem_ointo.1 hw₀).2
  refine ⟨c', zcls hK a W (graphZ J c') (g.1 * coordHom hK ε w₀ + g.2), zcls_mem_zclasses hy,
    fun w hw => ?_⟩
  have hw' := mem_ointo.1 hw
  refine mem_ointo.2 ⟨hw'.1, mem_zcls.2 ⟨hw'.2, ?_⟩⟩
  rw [forall_mem_graphZ (R := fun 𝔭 c => SameRes hK a 𝔭 c (g.1 * coordHom hK ε w₀ + g.2)
    (g.1 * coordHom hK ε w + g.2))]
  intro 𝔭 h𝔭
  exact hc' 𝔭 h𝔭 w₀ hw₀ w hw

/-- **A unit motion sends a class into a class**: if the motion is a unit at every place of `Z`,
the matches from a class `D` of `W` for `Z` into `W` all go into one class of `W` for the target
partition `zshift ε Z`. -/
theorem exists_target_unit {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)} {W D : Finset K}
    (ha : ∀ q ∈ Z, ∀ c, a q.1 c ≠ 0) (hD : D ∈ zclasses hK a W Z) {ε : Fin 2} {g : K × K}
    (hu : ‖(g.1 : ℂ)‖ = 1) (hun : ∀ q ∈ Z, OUnit a q.1 ε g.1) {S : Finset K}
    (hS : S ⊆ ointo hK D W ε g) (hne : S.Nonempty) :
    ∃ w₀ ∈ S, S ⊆ ointo hK D (zcls hK a W (zshift ε Z) (g.1 * coordHom hK ε w₀ + g.2)) ε g := by
  obtain ⟨x, -, rfl⟩ := mem_image.1 hD
  obtain ⟨w₀, hw₀⟩ := hne
  refine ⟨w₀, hw₀, fun w hw => ?_⟩
  have h0 := mem_ointo.1 (hS hw₀)
  have h1 := mem_ointo.1 (hS hw)
  refine mem_ointo.2 ⟨h1.1, mem_zcls.2 ⟨h1.2, ?_⟩⟩
  have hun' : ∀ q ∈ zshift ε Z, OUnit a q.1 ε g.1 := fun q hq =>
    hun (q.1, q.2 + ε) (mem_zshift.1 hq)
  have ha' : ∀ q ∈ zshift ε Z, ∀ c, a q.1 c ≠ 0 := fun q hq => ha (q.1, q.2 + ε) (mem_zshift.1 hq)
  refine (forall_sameRes_omotion_iff (hK := hK) (t := g.2) ha' hu hun' w₀ w).2 ?_
  rw [zshift_zshift]
  intro q hq
  have e0 : SameRes hK a q.1 q.2 x w₀ := (mem_zcls.1 h0.1).2 q hq
  have e1 : SameRes hK a q.1 q.2 x w := (mem_zcls.1 h1.1).2 q hq
  exact sameRes_trans (sameRes_symm e0) e1

/-- **A nonunit motion has forced classes** (Section 15: "Otherwise one input residue and one
output residue are each constant on the point matches"): at a place where the motion is not a
unit, all its matches in `W` go from one class of `W` for a single coordinate into one class of
`W` for a single coordinate. -/
theorem exists_forced_classes {𝔭 : HeightOneSpectrum (𝓞 K)} {W : Finset K}
    (ha : ∀ c, a 𝔭 c ≠ 0) (hW : ∀ x ∈ W, ∀ c, NInt hK a z₀ 𝔭 c x) {ε : Fin 2} {g : K × K}
    (hu : ‖(g.1 : ℂ)‖ = 1) (hnu : ¬ OUnit a 𝔭 ε g.1) (hne : (omatch hK W ε g).Nonempty) :
    ∃ c₁ c₂ : Fin 2, ∃ D ∈ zclasses hK a W {(𝔭, c₁)}, ∃ E ∈ zclasses hK a W {(𝔭, c₂)},
      omatch hK W ε g ⊆ ointo hK D E ε g := by
  obtain ⟨c₁, c₂, h⟩ := exists_forced_pair (z₀ := z₀) ha hu hnu hW
  obtain ⟨w₀, hw₀⟩ := hne
  have hw₀' := mem_omatch.1 hw₀
  refine ⟨c₁, c₂, zcls hK a W {(𝔭, c₁)} w₀, zcls_mem_zclasses hw₀'.1,
    zcls hK a W {(𝔭, c₂)} (g.1 * coordHom hK ε w₀ + g.2), zcls_mem_zclasses hw₀'.2,
    fun w hw => ?_⟩
  have hw' := mem_omatch.1 hw
  obtain ⟨h1, h2⟩ := h w₀ hw₀ w hw
  refine mem_ointo.2 ⟨mem_zcls.2 ⟨hw'.1, ?_⟩, mem_zcls.2 ⟨hw'.2, ?_⟩⟩
  · intro q hq
    rw [mem_singleton] at hq
    subst hq
    exact h1
  · intro q hq
    rw [mem_singleton] at hq
    subst hq
    exact h2

end Partitions


section RuleTwo

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

omit [NumberField K] in
/-- **(15.3) over two families of classes**: if for every motion of `Gs` (with `|u| = 1`) the
matches counted by `F g`, when there are any, go from a member of `𝒟` into a member of `ℰ`, all
of at most `n` points, then `∑_g |F g|(|F g| − 1) ≤ c (∑_{D ∈ 𝒟} |D|^{3/2})(∑_{E ∈ ℰ} |E|^{3/2})`,
`c = C(4 + 6 log 2n)`. -/
theorem sum_offDiag_le_families {C : ℝ} {n : ℕ} (hC : 0 ≤ C)
    (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C) {𝒟 ℰ : Finset (Finset K)}
    (h𝒟 : ∀ D ∈ 𝒟, #D ≤ n) (hℰ : ∀ E ∈ ℰ, #E ≤ n) (ε : Fin 2) (Gs : Finset (K × K))
    (hGs : ∀ g ∈ Gs, ‖(g.1 : ℂ)‖ = 1) (F : K × K → Finset K)
    (hF : ∀ g ∈ Gs, (F g).Nonempty → ∃ D ∈ 𝒟, ∃ E ∈ ℰ, F g ⊆ ointo hK D E ε g) :
    ∑ g ∈ Gs, (#((F g).offDiag) : ℝ) ≤
      C * (4 + 6 * Real.log (2 * n)) * ((∑ D ∈ 𝒟, (#D : ℝ) * √(#D : ℝ)) *
        ∑ E ∈ ℰ, (#E : ℝ) * √(#E : ℝ)) := by
  classical
  have h0 : ∑ g ∈ Gs, (#((F g).offDiag) : ℝ) =
      ∑ g ∈ Gs.filter (fun g => (F g).Nonempty), (#((F g).offDiag) : ℝ) := by
    rw [sum_filter]
    refine sum_congr rfl fun g _ => ?_
    split_ifs with h
    · rfl
    · rw [not_nonempty_iff_eq_empty.1 h]
      simp
  have h1 := sum_offDiag_le_classes (hK := hK) 𝒟 ℰ ε (Gs.filter fun g => (F g).Nonempty) F
    (fun g hg => hF g (mem_filter.1 hg).1 (mem_filter.1 hg).2)
  have h1' : ∑ g ∈ Gs.filter (fun g => (F g).Nonempty), (#((F g).offDiag) : ℝ) ≤
      ∑ D ∈ 𝒟, ∑ E ∈ ℰ, ∑ g ∈ Gs.filter (fun g => (F g).Nonempty),
        (#((ointo hK D E ε g).offDiag) : ℝ) := by
    exact_mod_cast h1
  rw [h0]
  refine h1'.trans ?_
  rw [sum_mul_sum, mul_sum]
  refine sum_le_sum fun D hD => ?_
  rw [mul_sum]
  refine sum_le_sum fun E hE => ?_
  refine (sum_offDiag_ointo_le hC hGK (h𝒟 D hD) (hℰ E hE) ε _
    fun g hg => hGs g (mem_filter.1 hg).1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

/-- **Nonunit motions at a place** (Section 15.3: "nonunits at any one prescribed place
contribute `O(n³LS^{−B})` for `f ≥ 2`. Indeed both source and target have fixed single-coordinate
residues, so sum (15.3) over the pairs of possible classes, using `∑ α_i^{3/2} ≤ √(max α_i)` on
each side, allowing either forced coordinate"): if every class of `W` for one coordinate at `𝔭`
has at most `m` points, the motions with `|u| = 1` that are not units at `𝔭` satisfy
`∑_g k_g(W)(k_g(W) − 1) ≤ c (2√m |W|)²`, `c = C(4 + 6 log 2n)`. -/
theorem sum_offDiag_nonunit_le {C m : ℝ} {n : ℕ} (hC : 0 ≤ C)
    (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C) {𝔭 : HeightOneSpectrum (𝓞 K)} {W : Finset K}
    (hWn : #W ≤ n) (ha : ∀ c, a 𝔭 c ≠ 0) (hW : ∀ x ∈ W, ∀ c, NInt hK a z₀ 𝔭 c x)
    (hm : ∀ c, ∀ x ∈ W, (#(zcls hK a W {(𝔭, c)} x) : ℝ) ≤ m) (ε : Fin 2) (M : Finset (K × K))
    (hM : ∀ g ∈ M, ‖(g.1 : ℂ)‖ = 1 ∧ ¬ OUnit a 𝔭 ε g.1) :
    ∑ g ∈ M, (#((omatch hK W ε g).offDiag) : ℝ) ≤
      C * (4 + 6 * Real.log (2 * n)) * ((2 * (√m * #W)) * (2 * (√m * #W))) := by
  classical
  set 𝒟 : Finset (Finset K) := (univ : Finset (Fin 2)).biUnion fun c => zclasses hK a W {(𝔭, c)}
    with h𝒟
  have h𝒟n : ∀ D ∈ 𝒟, #D ≤ n := by
    intro D hD
    obtain ⟨c, -, hD⟩ := mem_biUnion.1 hD
    obtain ⟨x, -, rfl⟩ := mem_image.1 hD
    exact (card_le_card (zcls_subset W _ x)).trans hWn
  have hsum : ∑ D ∈ 𝒟, (#D : ℝ) * √(#D : ℝ) ≤ 2 * (√m * #W) := by
    refine (sum_biUnion_le_sum_sum _ _ _ fun D => by positivity).trans ?_
    calc ∑ c ∈ (univ : Finset (Fin 2)), ∑ D ∈ zclasses hK a W {(𝔭, c)}, (#D : ℝ) * √(#D : ℝ)
        ≤ ∑ c ∈ (univ : Finset (Fin 2)), √m * #W :=
          sum_le_sum fun c _ => sum_zclasses_sqrt_le_of_le (hm c)
      _ = 2 * (√m * #W) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have h := sum_offDiag_le_families (hK := hK) hC hGK h𝒟n h𝒟n ε M (fun g hg => (hM g hg).1)
    (fun g => omatch hK W ε g) (fun g hg hne => by
      obtain ⟨c₁, c₂, D, hD, E, hE, hsub⟩ :=
        exists_forced_classes (z₀ := z₀) ha hW (hM g hg).1 (hM g hg).2 hne
      exact ⟨D, mem_biUnion.2 ⟨c₁, mem_univ _, hD⟩, E, mem_biUnion.2 ⟨c₂, mem_univ _, hE⟩, hsub⟩)
  refine h.trans ?_
  have hc0 : 0 ≤ C * (4 + 6 * Real.log (2 * n)) := by
    have := log_two_mul_nonneg n
    positivity
  have h0 : 0 ≤ ∑ D ∈ 𝒟, (#D : ℝ) * √(#D : ℝ) := sum_nonneg fun D _ => by positivity
  gcongr

/-- **The cost of a second-rule group in a test of one coordinate per place** (Section 15.3: "For
a second-rule group of mass `α > D₀`, on unit motions every match from the group enters one target
class with mass `β_j ≤ α`. Across its partition `∑_j β_j^{3/2} ≤ √α S^{−100} + √(D₀S^{−200})` ...
Thus (15.3) bounds the sum of `e²` over `e ≥ 2` by `O(n³LS^{−100}α²)`, and the sum of `ef` there by
`O(n³LS^{−50}α)` by Cauchy–Schwarz. The same works on nonunits in tests 1 and 2. ... Every match
from the group still enters a single class of an allowed partition, with a bounded number of
choices of partitions." ... "Finally occurrences `e = 1` cost `O(n³/K_*)`"). For the removed class
`G` of `W`, a largest class over all choices of one coordinate per place of `J`, when in every
partition the classes of more than `m` points hold at most `T₁` points: with `e = l_g(G, W)`,
`f = k_g(W)`, `∑ k_g(P₀)² ≤ Γ` and `∑ k_g(P₀) ≤ Γ₁`,
`∑ e f ≤ √(2c |G|^{3/2} 2^{|J|} (√|G| T₁ + √m |W|)) √Γ + Γ₁`. -/
theorem rule2_list_cost {C T₁ m Γ Γ₁ : ℝ} {n : ℕ} (hC : 0 ≤ C)
    (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C)
    {J : Finset (HeightOneSpectrum (𝓞 K))} {P₀ W : Finset K} (hWP : W ⊆ P₀) (hP₀ : #P₀ ≤ n)
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) (hW : ∀ x ∈ W, ∀ 𝔭 ∈ J, ∀ c, NInt hK a z₀ 𝔭 c x)
    (c₀ : HeightOneSpectrum (𝓞 K) → Fin 2) (x₀ : K)
    (hmax : ∀ (c : HeightOneSpectrum (𝓞 K) → Fin 2), ∀ x ∈ W,
      #(zcls hK a W (graphZ J c) x) ≤ #(zcls hK a W (graphZ J c₀) x₀))
    (hrule : ∀ (c : HeightOneSpectrum (𝓞 K) → Fin 2),
      (#(W.filter fun x => m < #(zcls hK a W (graphZ J c) x)) : ℝ) ≤ T₁)
    (ε : Fin 2) (M : Finset (K × K)) (hu : ∀ g ∈ M, ‖(g.1 : ℂ)‖ = 1)
    (hΓ : ∑ g ∈ M, (#(omatch hK P₀ ε g) : ℝ) ^ 2 ≤ Γ)
    (hΓ₁ : ∑ g ∈ M, (#(omatch hK P₀ ε g) : ℝ) ≤ Γ₁) :
    ∑ g ∈ M, (#(ointo hK (zcls hK a W (graphZ J c₀) x₀) W ε g) : ℝ) * #(omatch hK W ε g) ≤
      √(2 * (C * (4 + 6 * Real.log (2 * n)) *
        ((#(zcls hK a W (graphZ J c₀) x₀) : ℝ) * √(#(zcls hK a W (graphZ J c₀) x₀) : ℝ) *
          (2 ^ #J * (√(#(zcls hK a W (graphZ J c₀) x₀) : ℝ) * T₁ + √m * #W))))) * √Γ + Γ₁ := by
  classical
  obtain ⟨G, hG⟩ : ∃ G, G = zcls hK a W (graphZ J c₀) x₀ := ⟨_, rfl⟩
  rw [← hG] at hmax ⊢
  have hGW : G ⊆ W := hG ▸ zcls_subset W _ x₀
  have hWn : #W ≤ n := (card_le_card hWP).trans hP₀
  have hGn : #G ≤ n := (card_le_card hGW).trans hWn
  obtain ⟨cT, hcT⟩ : ∃ cT : Finset (HeightOneSpectrum (𝓞 K)) → HeightOneSpectrum (𝓞 K) → Fin 2,
      cT = fun T 𝔭 => if 𝔭 ∈ T then 1 else 0 := ⟨_, rfl⟩
  set ℰ : Finset (Finset K) := J.powerset.biUnion fun T => zclasses hK a W (graphZ J (cT T))
    with hℰ
  have hℰn : ∀ E ∈ ℰ, #E ≤ n := by
    intro E hE
    obtain ⟨T, -, hE⟩ := mem_biUnion.1 hE
    obtain ⟨x, -, rfl⟩ := mem_image.1 hE
    exact (card_le_card (zcls_subset W _ x)).trans hWn
  have hfin2 : ∀ t : Fin 2, t ≠ 1 → 0 = t := by decide
  have hoff : ∑ g ∈ M, (#((ointo hK G W ε g).offDiag) : ℝ) ≤
      C * (4 + 6 * Real.log (2 * n)) * ((∑ D ∈ ({G} : Finset (Finset K)), (#D : ℝ) * √(#D : ℝ)) *
        ∑ E ∈ ℰ, (#E : ℝ) * √(#E : ℝ)) := by
    refine sum_offDiag_le_families (hK := hK) hC hGK
      (fun D hD => by rw [mem_singleton.1 hD]; exact hGn) hℰn ε M hu _ ?_
    intro g hg hne
    rw [hG] at hne
    obtain ⟨c', E, hE, hsub⟩ := exists_target_graphZ ha hW (hu g hg) hne
    refine ⟨G, mem_singleton_self G, E, ?_, hG ▸ hsub⟩
    refine mem_biUnion.2 ⟨J.filter fun 𝔭 => c' 𝔭 = 1, mem_powerset.2 (filter_subset _ _), ?_⟩
    have hgr : graphZ J (cT (J.filter fun 𝔭 => c' 𝔭 = 1)) = graphZ J c' := by
      refine graphZ_congr fun 𝔭 h𝔭 => ?_
      rw [hcT]
      simp only
      split_ifs with h
      · exact ((mem_filter.1 h).2).symm
      · exact hfin2 _ fun h' => h (mem_filter.2 ⟨h𝔭, h'⟩)
    rw [hgr]
    exact hE
  have hsumE : ∑ E ∈ ℰ, (#E : ℝ) * √(#E : ℝ) ≤ 2 ^ #J * (√(#G : ℝ) * T₁ + √m * #W) := by
    refine (sum_biUnion_le_sum_sum _ _ _ fun E => by positivity).trans ?_
    calc ∑ T ∈ J.powerset, ∑ E ∈ zclasses hK a W (graphZ J (cT T)), (#E : ℝ) * √(#E : ℝ)
        ≤ ∑ T ∈ J.powerset, (√(#G : ℝ) * T₁ + √m * #W) := by
          refine sum_le_sum fun T _ => sum_zclasses_sqrt_le ?_ ?_ (hrule _)
          · intro q hq
            exact ha q.1 (mem_graphZ.1 hq).1 q.2
          · intro x hx
            exact_mod_cast hmax _ x hx
      _ = 2 ^ #J * (√(#G : ℝ) * T₁ + √m * #W) := by
          rw [sum_const, card_powerset, nsmul_eq_mul]
          push_cast
          ring
  rw [sum_singleton] at hoff
  have hf : ∀ g ∈ M, (#(omatch hK W ε g) : ℝ) ≤ #(omatch hK P₀ ε g) := fun g _ => by
    exact_mod_cast card_le_card (omatch_mono hWP ε g)
  have hf2 : ∑ g ∈ M, (#(omatch hK W ε g) : ℝ) ^ 2 ≤ Γ :=
    (sum_le_sum fun g hg => by have := hf g hg; gcongr).trans hΓ
  have hf1 : ∑ g ∈ M, (#(omatch hK W ε g) : ℝ) ≤ Γ₁ := (sum_le_sum hf).trans hΓ₁
  have hmain := sum_card_mul_le M (fun g => ointo hK G W ε g)
    (fun g => (#(omatch hK W ε g) : ℝ)) (fun g _ => Nat.cast_nonneg _)
  refine hmain.trans (add_le_add (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt hf2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hf1)
  have hc0 : 0 ≤ C * (4 + 6 * Real.log (2 * n)) := by
    have := log_two_mul_nonneg n
    positivity
  have hGG : 0 ≤ (#G : ℝ) * √(#G : ℝ) := by positivity
  have h3 : C * (4 + 6 * Real.log (2 * n)) * ((#G : ℝ) * √(#G : ℝ) * ∑ E ∈ ℰ, (#E : ℝ) * √(#E : ℝ))
      ≤ C * (4 + 6 * Real.log (2 * n)) *
        ((#G : ℝ) * √(#G : ℝ) * (2 ^ #J * (√(#G : ℝ) * T₁ + √m * #W))) := by
    gcongr
  linarith

/-- **The cost of a second-rule group in test 3** (Section 15.3: "For test 3 on nonunits let
`M = S^C/p`. By test 1 and the estimate for first-rule nonunits we have `∑_{f ≥ 2} f² ≪ n³LM`.
Also a target coordinate is forced, giving `∑_{e ≥ 2} e² ≪ n³Lα^{3/2}√M` by (15.3). Thus for
`e ≥ 2` the sum of `ef` is `O(n³Lα(M³/α)^{1/4})`"; on unit motions as in tests 1 and 2). For the
removed class `G` of `W` for both coordinates at `𝔭`, a largest one, when the classes of more
than `m` points hold at most `T₁` points and every class of `W` for one coordinate at `𝔭` has at
most `m_M` points (the conclusion of test 1): with `e = l_g(G, W)`, `f = k_g(W)`,
`∑ k_g(P₀)² ≤ Γ` and `∑ k_g(P₀) ≤ Γ₁`, `∑ e f` is at most
`√(2c|G|^{3/2}(√|G| T₁ + √m |W|)) √Γ + Γ₁` (unit motions at `𝔭`) plus
`√(2c|G|^{3/2}·2√m_M |W|) √(2c(2√m_M |W|)²) + Γ₁` (nonunits). -/
theorem rule2_double_cost {C T₁ m mM Γ Γ₁ : ℝ} {n : ℕ} (hC : 0 ≤ C)
    (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C) {𝔭 : HeightOneSpectrum (𝓞 K)}
    {P₀ W : Finset K} (hWP : W ⊆ P₀) (hP₀ : #P₀ ≤ n)
    (ha : ∀ c, a 𝔭 c ≠ 0) (hW : ∀ x ∈ W, ∀ c, NInt hK a z₀ 𝔭 c x) {x₀ : K} (hx₀ : x₀ ∈ W)
    (hmax : ∀ x ∈ W, #(zcls hK a W (bothZ 𝔭) x) ≤ #(zcls hK a W (bothZ 𝔭) x₀))
    (hrule : (#(W.filter fun x => m < #(zcls hK a W (bothZ 𝔭) x)) : ℝ) ≤ T₁)
    (hone : ∀ c, ∀ x ∈ W, (#(zcls hK a W {(𝔭, c)} x) : ℝ) ≤ mM)
    (ε : Fin 2) (M : Finset (K × K)) (hu : ∀ g ∈ M, ‖(g.1 : ℂ)‖ = 1)
    (hΓ : ∑ g ∈ M, (#(omatch hK P₀ ε g) : ℝ) ^ 2 ≤ Γ)
    (hΓ₁ : ∑ g ∈ M, (#(omatch hK P₀ ε g) : ℝ) ≤ Γ₁) :
    ∑ g ∈ M, (#(ointo hK (zcls hK a W (bothZ 𝔭) x₀) W ε g) : ℝ) * #(omatch hK W ε g) ≤
      (√(2 * (C * (4 + 6 * Real.log (2 * n)) *
        ((#(zcls hK a W (bothZ 𝔭) x₀) : ℝ) * √(#(zcls hK a W (bothZ 𝔭) x₀) : ℝ) *
          (√(#(zcls hK a W (bothZ 𝔭) x₀) : ℝ) * T₁ + √m * #W)))) * √Γ + Γ₁) +
      (√(2 * (C * (4 + 6 * Real.log (2 * n)) *
        ((#(zcls hK a W (bothZ 𝔭) x₀) : ℝ) * √(#(zcls hK a W (bothZ 𝔭) x₀) : ℝ) *
          (2 * (√mM * #W))))) *
        √(2 * (C * (4 + 6 * Real.log (2 * n)) * ((2 * (√mM * #W)) * (2 * (√mM * #W))))) +
          Γ₁) := by
  classical
  obtain ⟨G, hG⟩ : ∃ G, G = zcls hK a W (bothZ 𝔭) x₀ := ⟨_, rfl⟩
  rw [← hG] at hmax ⊢
  have hGW : G ⊆ W := hG ▸ zcls_subset W _ x₀
  have hGcl : G ∈ zclasses hK a W (bothZ 𝔭) := hG ▸ zcls_mem_zclasses hx₀
  have hWn : #W ≤ n := (card_le_card hWP).trans hP₀
  have hGn : #G ≤ n := (card_le_card hGW).trans hWn
  have hc0 : 0 ≤ C * (4 + 6 * Real.log (2 * n)) := by
    have := log_two_mul_nonneg n
    positivity
  have haZ : ∀ q ∈ bothZ 𝔭, ∀ c, a q.1 c ≠ 0 := fun q hq c => by
    rw [mem_bothZ.1 hq]; exact ha c
  have haZ' : ∀ q ∈ bothZ 𝔭, a q.1 q.2 ≠ 0 := fun q hq => haZ q hq q.2
  have hf : ∀ g ∈ M, (#(omatch hK W ε g) : ℝ) ≤ #(omatch hK P₀ ε g) := fun g _ => by
    exact_mod_cast card_le_card (omatch_mono hWP ε g)
  have hf2 : ∀ M' ⊆ M, ∑ g ∈ M', (#(omatch hK W ε g) : ℝ) ^ 2 ≤ Γ := fun M' hM' =>
    ((sum_le_sum_of_subset_of_nonneg hM' fun _ _ _ => sq_nonneg _).trans
      (sum_le_sum fun g hg => by have := hf g hg; gcongr)).trans hΓ
  have hf1 : ∀ M' ⊆ M, ∑ g ∈ M', (#(omatch hK W ε g) : ℝ) ≤ Γ₁ := fun M' hM' =>
    ((sum_le_sum_of_subset_of_nonneg hM' fun _ _ _ => Nat.cast_nonneg _).trans
      (sum_le_sum hf)).trans hΓ₁
  have hEn : ∀ {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}, ∀ E ∈ zclasses hK a W Z,
      #E ≤ n := by
    intro Z E hE
    obtain ⟨x, -, rfl⟩ := mem_image.1 hE
    exact (card_le_card (zcls_subset W _ x)).trans hWn
  rw [← sum_filter_add_sum_filter_not M (fun g => OUnit a 𝔭 ε g.1)]
  refine add_le_add ?_ ?_
  · -- motions that are units at `𝔭`
    have hMu : M.filter (fun g => OUnit a 𝔭 ε g.1) ⊆ M := filter_subset _ _
    have hoff : ∑ g ∈ M.filter (fun g => OUnit a 𝔭 ε g.1), (#((ointo hK G W ε g).offDiag) : ℝ) ≤
        C * (4 + 6 * Real.log (2 * n)) *
          ((∑ D ∈ ({G} : Finset (Finset K)), (#D : ℝ) * √(#D : ℝ)) *
            ∑ E ∈ zclasses hK a W (bothZ 𝔭), (#E : ℝ) * √(#E : ℝ)) := by
      refine sum_offDiag_le_families (hK := hK) hC hGK
        (fun D hD => by rw [mem_singleton.1 hD]; exact hGn) (fun E hE => hEn E hE) ε _
        (fun g hg => hu g (hMu hg)) _ ?_
      intro g hg hne
      have hun : ∀ q ∈ bothZ 𝔭, OUnit a q.1 ε g.1 := fun q hq => by
        rw [mem_bothZ.1 hq]; exact (mem_filter.1 hg).2
      obtain ⟨w₀, hw₀, hsub⟩ :=
        exists_target_unit haZ hGcl (hu g (hMu hg)) hun subset_rfl hne
      refine ⟨G, mem_singleton_self G, _, ?_, hsub⟩
      rw [zshift_bothZ]
      exact zcls_mem_zclasses (mem_ointo.1 hw₀).2
    rw [sum_singleton] at hoff
    have hsumE := sum_zclasses_sqrt_le (hK := hK) (W := W) haZ' (M₁ := (#G : ℝ))
      (fun x hx => by exact_mod_cast hmax x hx) hrule
    have hmain := sum_card_mul_le (M.filter fun g => OUnit a 𝔭 ε g.1)
      (fun g => ointo hK G W ε g) (fun g => (#(omatch hK W ε g) : ℝ))
      (fun g _ => Nat.cast_nonneg _)
    refine hmain.trans (add_le_add (mul_le_mul (Real.sqrt_le_sqrt ?_)
      (Real.sqrt_le_sqrt (hf2 _ hMu)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (hf1 _ hMu))
    have hGG : 0 ≤ (#G : ℝ) * √(#G : ℝ) := by positivity
    have h3 : C * (4 + 6 * Real.log (2 * n)) *
        ((#G : ℝ) * √(#G : ℝ) * ∑ E ∈ zclasses hK a W (bothZ 𝔭), (#E : ℝ) * √(#E : ℝ)) ≤
        C * (4 + 6 * Real.log (2 * n)) *
          ((#G : ℝ) * √(#G : ℝ) * (√(#G : ℝ) * T₁ + √m * #W)) := by
      gcongr
    linarith
  · -- motions that are not units at `𝔭`
    have hMn : M.filter (fun g => ¬ OUnit a 𝔭 ε g.1) ⊆ M := filter_subset _ _
    set 𝒟 : Finset (Finset K) :=
      (univ : Finset (Fin 2)).biUnion fun c => zclasses hK a W {(𝔭, c)} with h𝒟
    have h𝒟n : ∀ D ∈ 𝒟, #D ≤ n := by
      intro D hD
      obtain ⟨c, -, hD⟩ := mem_biUnion.1 hD
      exact hEn D hD
    have hsum𝒟 : ∑ D ∈ 𝒟, (#D : ℝ) * √(#D : ℝ) ≤ 2 * (√mM * #W) := by
      refine (sum_biUnion_le_sum_sum _ _ _ fun D => by positivity).trans ?_
      calc ∑ c ∈ (univ : Finset (Fin 2)), ∑ D ∈ zclasses hK a W {(𝔭, c)}, (#D : ℝ) * √(#D : ℝ)
          ≤ ∑ c ∈ (univ : Finset (Fin 2)), √mM * #W :=
            sum_le_sum fun c _ => sum_zclasses_sqrt_le_of_le (hone c)
        _ = 2 * (√mM * #W) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num
    have hST : ∀ g ∈ M.filter (fun g => ¬ OUnit a 𝔭 ε g.1),
        ointo hK G W ε g ⊆ omatch hK W ε g := fun g _ => ointo_mono hGW subset_rfl ε g
    have hoffS : ∑ g ∈ M.filter (fun g => ¬ OUnit a 𝔭 ε g.1),
        (#((ointo hK G W ε g).offDiag) : ℝ) ≤
        C * (4 + 6 * Real.log (2 * n)) *
          ((∑ D ∈ ({G} : Finset (Finset K)), (#D : ℝ) * √(#D : ℝ)) *
            ∑ E ∈ 𝒟, (#E : ℝ) * √(#E : ℝ)) := by
      refine sum_offDiag_le_families (hK := hK) hC hGK
        (fun D hD => by rw [mem_singleton.1 hD]; exact hGn) h𝒟n ε _
        (fun g hg => hu g (hMn hg)) _ ?_
      intro g hg hne
      obtain ⟨c₁, c₂, D, hD, E, hE, hsub⟩ := exists_forced_classes (z₀ := z₀) ha hW
        (hu g (hMn hg)) (mem_filter.1 hg).2
        (hne.mono (hST g hg))
      refine ⟨G, mem_singleton_self G, E, mem_biUnion.2 ⟨c₂, mem_univ _, hE⟩, fun w hw => ?_⟩
      have hw' := mem_ointo.1 hw
      exact mem_ointo.2 ⟨hw'.1, (mem_ointo.1 (hsub (hST g hg hw))).2⟩
    rw [sum_singleton] at hoffS
    have hoffT := sum_offDiag_nonunit_le (hK := hK) (z₀ := z₀) hC hGK hWn ha hW hone ε
      (M.filter fun g => ¬ OUnit a 𝔭 ε g.1) fun g hg => ⟨hu g (hMn hg), (mem_filter.1 hg).2⟩
    have hmain := sum_card_mul_card_le (M.filter fun g => ¬ OUnit a 𝔭 ε g.1)
      (fun g => ointo hK G W ε g) (fun g => omatch hK W ε g)
      (fun g _ => ointo_mono hGW subset_rfl ε g)
    refine hmain.trans (add_le_add (mul_le_mul (Real.sqrt_le_sqrt ?_)
      (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (hf1 _ hMn))
    have hGG : 0 ≤ (#G : ℝ) * √(#G : ℝ) := by positivity
    have h3 : C * (4 + 6 * Real.log (2 * n)) *
        ((#G : ℝ) * √(#G : ℝ) * ∑ E ∈ 𝒟, (#E : ℝ) * √(#E : ℝ)) ≤
        C * (4 + 6 * Real.log (2 * n)) * ((#G : ℝ) * √(#G : ℝ) * (2 * (√mM * #W))) := by
      gcongr
    linarith

end RuleTwo

end ArithmeticRigidity.AssertionB
