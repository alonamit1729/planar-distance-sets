/-
Sections 21.2 and 21.3 of Price's manuscript (Hexagon 2612.03581v1): from the comparisons of the
bad segments to the heights.

"Fix one representation per point." (Section 21.2)

"Take a base point with `1 − o(1)` of the points good partners. The displacements to those
points use at most `r` long coefficients and
                   `|A − A| ∏_{j short} (4M_j + 1) ≤ exp(O(rL^τ + L^ϵ))`
residual offsets. Each has log size `≤ exp(L^γ)`. Multiply all these displacements by the
product of their clearing integers. Its log is at most `(r + exp(O(rL^τ + L^ϵ))) exp(L^γ)`. By
(21.4) all resulting log absolute values are at most this plus `O(L + log(2r) + exp(L^γ))`,
which together is `≤ exp(L^ξ)` since `τ + ϵ < ξ`. Translation by the base point and this scaling
prove the height assertion under (21.3)." (Section 21.3)

* `exists_cover_rep`: one representation per point.
* `exists_common_clearing`: one positive integer `D ≤ e^{h|F|}` clears a finite set `F` of
  elements of log size at most `h`.
* `exists_base_point`: if at most `δ n²` segments are bad, some point has at most `δ n` bad
  partners.
* `heights_of_pairs`: **the base point and the scaling**. With the conclusion of
  `exists_pair_multipliers` for every ordered pair of offsets, and the count of `card_bad_le` at
  most `δ n²`, a base point `z₀` and an integer `1 ≤ D ≤ e^{h_g (|A|² N + r)}`, `N` the number of
  short parts, make `D (z − z₀)` integral with conjugates at most `D e^{h_g} (1 + ∑ 2M_j)` for
  all but `δ n` points `z`.
-/
import ArithmeticRigidity.AssertionB.BadSegments
import ArithmeticRigidity.AssertionB.LevelBounds

open Finset Module NumberField ComplexConjugate
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

open ArithmeticRigidity

/-- One representation `z = a(z) + ∑_j x(z)_j β_j` for each point of a covered set. -/
theorem exists_cover_rep {K : Type*} [Field K] [DecidableEq K] {r : ℕ} {β : Fin r → K}
    {M : Fin r → ℕ} {P A : Finset K} (h : P ⊆ A + prog β M) :
    ∃ (ra : K → K) (rx : K → Fin r → ℤ), ∀ z ∈ P,
      ra z ∈ A ∧ rx z ∈ intBox M ∧ z = ra z + ∑ j, (rx z j : K) * β j := by
  classical
  have hex : ∀ z, ∃ p : K × (Fin r → ℤ), z ∈ P →
      p.1 ∈ A ∧ p.2 ∈ intBox M ∧ z = p.1 + ∑ j, (p.2 j : K) * β j := by
    intro z
    by_cases hz : z ∈ P
    · obtain ⟨a, ha, y, hy, rfl⟩ := mem_add.1 (h hz)
      obtain ⟨x, hx, rfl⟩ := mem_prog.1 hy
      exact ⟨(a, x), fun _ => ⟨ha, mem_intBox.2 hx, rfl⟩⟩
    · exact ⟨(0, 0), fun h' => absurd h' hz⟩
  choose p hp using hex
  exact ⟨fun z => (p z).1, fun z => (p z).2, fun z hz => hp z hz⟩

/-- **A common denominator.** One positive integer `D ≤ e^{h |F|}` clears all the elements of
a finite set `F` of elements of log size at most `h`, with `‖σ(D f)‖ ≤ D e^h`. -/
theorem exists_common_clearing {E : Type*} [Field E] [CharZero E] [DecidableEq E] (F : Finset E)
    {h : ℝ} (hF : ∀ f ∈ F, LogSize f h) :
    ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ) ≤ Real.exp h ^ #F ∧ ∀ f ∈ F, IsIntegral ℤ ((D : E) * f) ∧
      ∀ σ : E →+* ℂ, ‖σ ((D : E) * f)‖ ≤ D * Real.exp h := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp, fun f hf => absurd hf (notMem_empty f)⟩
  | insert a F ha ih =>
    obtain ⟨D₀, hD₀1, hD₀le, hD₀⟩ := ih (fun f hf => hF f (mem_insert_of_mem hf))
    obtain ⟨Da, hDa1, hDale, hDaint, hDaσ⟩ := hF a (mem_insert_self a F)
    have hDa1' : (1 : ℝ) ≤ Da := by exact_mod_cast hDa1
    have hD₀1' : (1 : ℝ) ≤ D₀ := by exact_mod_cast hD₀1
    refine ⟨Da * D₀, Nat.one_le_iff_ne_zero.2 (by positivity), ?_, fun f hf => ?_⟩
    · rw [card_insert_of_notMem ha, pow_succ]
      push_cast
      calc (Da : ℝ) * D₀ = D₀ * Da := mul_comm _ _
        _ ≤ Real.exp h ^ #F * Real.exp h :=
            mul_le_mul hD₀le hDale (by positivity) (by positivity)
    · rcases mem_insert.1 hf with rfl | hf
      · have e : ((Da * D₀ : ℕ) : E) * f = (D₀ : E) * ((Da : E) * f) := by push_cast; ring
        rw [e]
        refine ⟨IsIntegral.mul (isIntegral_natCast D₀) hDaint, fun σ => ?_⟩
        · rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul]
          calc (D₀ : ℝ) * ‖σ ((Da : E) * f)‖ ≤ D₀ * Real.exp h :=
                mul_le_mul_of_nonneg_left (hDaσ σ) (by positivity)
            _ ≤ Da * D₀ * Real.exp h := by
                have : (D₀ : ℝ) ≤ Da * D₀ := le_mul_of_one_le_left (by positivity) hDa1'
                exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      · obtain ⟨hint, hσ⟩ := hD₀ f hf
        have e : ((Da * D₀ : ℕ) : E) * f = (Da : E) * ((D₀ : E) * f) := by push_cast; ring
        rw [e]
        refine ⟨IsIntegral.mul (isIntegral_natCast Da) hint, fun σ => ?_⟩
        · rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul]
          calc (Da : ℝ) * ‖σ ((D₀ : E) * f)‖ ≤ Da * (D₀ * Real.exp h) :=
                mul_le_mul_of_nonneg_left (hσ σ) (by positivity)
            _ = Da * D₀ * Real.exp h := by ring

/-- **A base point (Section 21.3).** If at most `δ |P|²` segments are bad, some point `z₀` of
`P` has at most `δ |P|` bad partners. -/
theorem exists_base_point {α : Type*} [DecidableEq α] {P : Finset α} (hP : P.Nonempty)
    (Bd : Finset (α × α)) {δ : ℝ} (hcard : (#Bd : ℝ) ≤ δ * #P ^ 2) :
    ∃ z₀ ∈ P, (#(P.filter fun z => (z₀, z) ∈ Bd) : ℝ) ≤ δ * #P := by
  have hb : (#Bd : ℝ) ≤ #P • (δ * #P) := by
    rw [nsmul_eq_mul]
    calc (#Bd : ℝ) ≤ δ * #P ^ 2 := hcard
      _ = #P * (δ * #P) := by ring
  obtain ⟨z₀, hz₀, hle⟩ := Finset.exists_card_fiber_le_of_card_le_nsmul (f := Prod.fst) hP hb
  refine ⟨z₀, hz₀, le_trans ?_ hle⟩
  have h : #(P.filter fun z => (z₀, z) ∈ Bd) ≤ #(Bd.filter fun x => x.1 = z₀) := by
    refine card_le_card_of_injOn (fun z => (z₀, z)) (fun z hz => ?_) (fun a _ b _ hab => ?_)
    · exact mem_coe.2 (mem_filter.2 ⟨(mem_filter.1 (mem_coe.1 hz)).2, rfl⟩)
    · simpa using hab
  exact_mod_cast h

theorem abs_intCast_le_of_mem_intBox {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ℕ}
    {x : ι → ℤ} (hx : x ∈ intBox M) (j : ι) : |((x j : ℤ) : ℝ)| ≤ M j := by
  have h := mem_intBox.1 hx j
  rw [← Int.cast_abs]
  exact_mod_cast h

open scoped Classical in
/-- **From the comparisons to the heights (Sections 21.2 and 21.3).** Suppose the points of
`P` are covered as `P ⊆ A + {∑ x_j β_j : |x_j| ≤ M_j}`, and that for every ordered pair of
offsets the comparisons of bad displacements go through few multipliers outside few exceptional
displacements (the conclusion of `exists_pair_multipliers`), with a bound `δ |P|²` for the
resulting count of `card_bad_le`. Then a base point `z₀` and a positive integer
`D ≤ e^{h_g (|A|² N + r)}`, `N` the number of short parts of displacements, put all but `δ |P|`
of the points in the form `D (z − z₀)` integral with conjugates at most `D e^{h_g} (1 + ∑ 2M_j)`:
the good partners of `z₀` have offsets and long ratios of log size at most `h_g`, and `D` clears
all of them. -/
theorem heights_of_pairs {K : IntermediateField ℚ ℂ} (hK : ConjStable K) {P A : Finset K}
    {r : ℕ} {β : Fin r → K} {M : Fin r → ℕ} (Lg : Finset (Fin r)) {hg η Λmax : ℝ}
    (hg0 : 0 ≤ hg) (hcov : P ⊆ A + prog β M)
    (hpairs : ∀ s t : K, ∃ Es Et : Finset (Fin r → ℤ),
      (#Es : ℝ) ≤ η * #(intBox fun j => 2 * M j) ∧ (#Et : ℝ) ≤ η * #(intBox fun j => 2 * M j) ∧
      ∃ Λ : Finset K, (#Λ : ℝ) ≤ Λmax ∧
        ∀ x ∈ intBox (fun j => 2 * M j), x ∉ Es → ∀ y ∈ intBox (fun j => 2 * M j), y ∉ Et →
          BadDisp β Lg hg s x → BadDisp β Lg hg t y →
          disp β s t false x * conjRing K hK (disp β s t false x) =
            disp β s t true y * conjRing K hK (disp β s t true y) →
          ∃ u ∈ Λ, disp β s t true y = u * disp β s t false x ∨
            disp β s t true y = u * conjRing K hK (disp β s t false x))
    {C : ℝ} (hC : 0 ≤ C) (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C) {T δ : ℝ} (hT : 2 ≤ T)
    (hTn : T ≤ #P)
    (hbound : 2 * #(A - A) ^ 2 * η * #(intBox fun j => 2 * M j) * #P +
      √(D (P.image (algebraMap K ℂ)) * (2 * (#(A - A) ^ 2 * Λmax) * T * #P ^ 2 +
        16 * C * #P ^ 3 * (4 + 6 * Real.log (2 * #P / T)))) ≤ δ * #P ^ 2)
    (hP : P.Nonempty) :
    ∃ V ⊆ P, (1 - δ) * #P ≤ #V ∧ ∃ z₀ ∈ P, ∃ D : ℕ, 1 ≤ D ∧
      (D : ℝ) ≤ Real.exp hg ^ (#A ^ 2 * #((intBox fun j => 2 * M j).image (shortPart Lg)) + r) ∧
      ∀ z ∈ V, IsIntegral ℤ ((D : K) * (z - z₀)) ∧
        ∀ σ : K →+* ℂ, ‖σ ((D : K) * (z - z₀))‖ ≤ D * Real.exp hg * (1 + ∑ j, (2 * M j : ℝ)) := by
  obtain ⟨ra, rx, hrep⟩ := exists_cover_rep hcov
  choose Es Et hEs hEt Λ hΛ hcmp using hpairs
  set B2 := intBox fun j => 2 * M j with hB2
  set Bd := P.offDiag.filter
    (fun σ => BadDisp β Lg hg (ra σ.2 - ra σ.1) (rx σ.2 - rx σ.1)) with hBddef
  have hcard := card_bad_le hK β M hrep (BadDisp β Lg hg) Es Et Λ (fun s _ t _ => hEs s t)
    (fun s _ t _ => hEt s t) (fun s _ t _ => hΛ s t) (fun s _ t _ => hcmp s t) hC hGK hT hTn Bd
    (fun σ hσ => mem_filter.1 hσ)
  obtain ⟨z₀, hz₀, hfib⟩ := exists_base_point hP Bd (hcard.trans hbound)
  set V := P.filter (fun z => (z₀, z) ∉ Bd) with hVdef
  refine ⟨V, filter_subset _ _, ?_, z₀, hz₀, ?_⟩
  · have h1 : #(P.filter fun z => (z₀, z) ∈ Bd) + #V = #P :=
      card_filter_add_card_filter_not _
    have h2 : (#V : ℝ) = #P - #(P.filter fun z => (z₀, z) ∈ Bd) := by
      rw [← h1]
      push_cast
      ring
    rw [h2]
    linarith
  set o : K → K := fun z => (ra z - ra z₀) +
    ∑ j ∈ univ.filter (· ∉ Lg), (((rx z - rx z₀) j : ℤ) : K) * β j with ho
  set F := (V.erase z₀).biUnion (fun z => insert (o z) (Lg.image β)) with hFdef
  have hgood : ∀ z ∈ V.erase z₀, (∀ j ∈ Lg, LogSize (β j) hg) ∧ LogSize (o z) hg := by
    intro z hz
    obtain ⟨hzne, hzV⟩ := mem_erase.1 hz
    obtain ⟨hzP, hzB⟩ := mem_filter.1 hzV
    have hoff : (z₀, z) ∈ P.offDiag := mem_offDiag.2 ⟨hz₀, hzP, fun h => hzne h.symm⟩
    have hnb : ¬ BadDisp β Lg hg (ra z - ra z₀) (rx z - rx z₀) := fun hb =>
      hzB (mem_filter.2 ⟨hoff, hb⟩)
    unfold BadDisp at hnb
    exact not_not.1 hnb
  have hF : ∀ f ∈ F, LogSize f hg := by
    intro f hf
    obtain ⟨z, hz, hf⟩ := mem_biUnion.1 hf
    rcases mem_insert.1 hf with rfl | hf
    · exact (hgood z hz).2
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hf
      exact (hgood z hz).1 j hj
  obtain ⟨D, hD1, hDle, hDF⟩ := exists_common_clearing F hF
  refine ⟨D, hD1, hDle.trans ?_, ?_⟩
  · apply pow_le_pow_right₀ (Real.one_le_exp hg0)
    have hsub : F ⊆ ((V.erase z₀).image o) ∪ Lg.image β := by
      intro f hf
      obtain ⟨z, hz, hf⟩ := mem_biUnion.1 hf
      rcases mem_insert.1 hf with rfl | hf
      · exact mem_union_left _ (mem_image_of_mem _ hz)
      · exact mem_union_right _ hf
    have hO : #((V.erase z₀).image o) ≤ #A ^ 2 * #(B2.image (shortPart Lg)) := by
      have hsubO : (V.erase z₀).image o ⊆ ((A - A) ×ˢ (B2.image (shortPart Lg))).image
          (fun p => p.1 + ∑ j, (p.2 j : K) * β j) := by
        intro w hw
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
        have hzP : z ∈ P := (mem_filter.1 (mem_erase.1 hz).2).1
        refine mem_image.2 ⟨(ra z - ra z₀, shortPart Lg (rx z - rx z₀)),
          mem_product.2 ⟨sub_mem_sub (hrep z hzP).1 (hrep z₀ hz₀).1,
            mem_image_of_mem _ (sub_mem_intBox_two (hrep z hzP).2.1 (hrep z₀ hz₀).2.1)⟩, ?_⟩
        simp only [ho]
        congr 1
        rw [Finset.sum_filter]
        refine sum_congr rfl fun j _ => ?_
        simp only [shortPart]
        split_ifs <;> simp
      calc #((V.erase z₀).image o) ≤ #(((A - A) ×ˢ (B2.image (shortPart Lg))).image
            (fun p => p.1 + ∑ j, (p.2 j : K) * β j)) := card_le_card hsubO
        _ ≤ #((A - A) ×ˢ (B2.image (shortPart Lg))) := card_image_le
        _ = #(A - A) * #(B2.image (shortPart Lg)) := card_product _ _
        _ ≤ #A ^ 2 * #(B2.image (shortPart Lg)) := by
            apply Nat.mul_le_mul_right
            calc #(A - A) ≤ #A * #A := card_sub_le
              _ = #A ^ 2 := by ring
    have hLg : #(Lg.image β) ≤ r :=
      card_image_le.trans ((card_le_univ Lg).trans_eq (Fintype.card_fin r))
    calc #F ≤ #((V.erase z₀).image o ∪ Lg.image β) := card_le_card hsub
      _ ≤ #((V.erase z₀).image o) + #(Lg.image β) := card_union_le _ _
      _ ≤ _ := add_le_add hO hLg
  intro z hz
  have hS0 : (0 : ℝ) ≤ ∑ j, (2 * M j : ℝ) := by positivity
  have hDe : (0 : ℝ) ≤ D * Real.exp hg := by positivity
  by_cases hzz : z = z₀
  · subst hzz
    rw [sub_self, mul_zero]
    refine ⟨isIntegral_zero, fun σ => ?_⟩
    rw [map_zero, norm_zero]
    positivity
  have hzE : z ∈ V.erase z₀ := mem_erase.2 ⟨hzz, hz⟩
  have hzP : z ∈ P := (mem_filter.1 hz).1
  set X := rx z - rx z₀ with hXdef
  have hXbox : X ∈ B2 := sub_mem_intBox_two (hrep z hzP).2.1 (hrep z₀ hz₀).2.1
  have hsplit : ∑ j, ((X j : ℤ) : K) * β j = ∑ j ∈ univ.filter (· ∉ Lg), ((X j : ℤ) : K) * β j +
      ∑ j ∈ Lg, ((X j : ℤ) : K) * β j := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∉ Lg)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp
  have hdec : z - z₀ = o z + ∑ j ∈ Lg, ((X j : ℤ) : K) * β j := by
    rw [sub_eq_of_rep (hrep z₀ hz₀).2.2 (hrep z hzP).2.2, hsplit]
    simp only [ho]
    ring
  obtain ⟨hoint, hoσ⟩ := hDF (o z) (mem_biUnion.2 ⟨z, hzE, mem_insert_self _ _⟩)
  have hβ : ∀ j ∈ Lg, IsIntegral ℤ ((D : K) * β j) ∧
      ∀ σ : K →+* ℂ, ‖σ ((D : K) * β j)‖ ≤ D * Real.exp hg := fun j hj =>
    hDF (β j) (mem_biUnion.2 ⟨z, hzE, mem_insert_of_mem (mem_image_of_mem _ hj)⟩)
  have e : (D : K) * (z - z₀) =
      (D : K) * o z + ∑ j ∈ Lg, ((X j : ℤ) : K) * ((D : K) * β j) := by
    rw [hdec, mul_add, Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  rw [e]
  refine ⟨hoint.add (IsIntegral.sum _ fun j hj => (isIntegral_intCast _).mul (hβ j hj).1),
    fun σ => ?_⟩
  rw [map_add, map_sum]
  have hterm : ∀ j ∈ Lg, ‖σ (((X j : ℤ) : K) * ((D : K) * β j))‖ ≤
      2 * M j * (D * Real.exp hg) := by
    intro j hj
    rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast]
    have h1 := abs_intCast_le_of_mem_intBox hXbox j
    push_cast at h1
    exact mul_le_mul h1 ((hβ j hj).2 σ) (norm_nonneg _) (by positivity)
  calc ‖σ ((D : K) * o z) + ∑ j ∈ Lg, σ (((X j : ℤ) : K) * ((D : K) * β j))‖ ≤
        ‖σ ((D : K) * o z)‖ + ∑ j ∈ Lg, ‖σ (((X j : ℤ) : K) * ((D : K) * β j))‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ D * Real.exp hg + ∑ j ∈ Lg, 2 * M j * (D * Real.exp hg) :=
        add_le_add (hoσ σ) (sum_le_sum hterm)
    _ ≤ D * Real.exp hg + ∑ j, 2 * M j * (D * Real.exp hg) :=
        add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => by
          positivity)
    _ = D * Real.exp hg * (1 + ∑ j, (2 * M j : ℝ)) := by
        rw [← Finset.sum_mul]
        ring

end ArithmeticRigidity.AssertionB
