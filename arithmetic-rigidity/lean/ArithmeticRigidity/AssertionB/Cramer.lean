/-
# Cramer's rule with a cleared denominator

Linear algebra over a number field `E` for the last paragraph of Section 22.3 of Price,
*Distinct distances in the plane* (Hexagon 2612.03581v1):

> Extend a basis of these restrictions by standard vectors and invert using determinants. The
> matrices have order at most `r` and entries bounded by `H e^{R⁸}` at all embeddings. Use the
> absolute rational norm of a nonzero determinant to clear its inverse.

Throughout, `s` is a finite index set, vectors are elements of `E^s`, and a vector is
*integral* when its entries are algebraic integers.

* `norm_det_le`: a determinant of order `m` with entries whose conjugates are at most `B` has
  conjugates at most `m! B^m`.
* `det_mul_repr`: Cramer's rule for a basis `v` of `E^s`.
* `exists_clearing_of_basis`: for a basis `v` of `E^s` of integral vectors whose entries have
  conjugates at most `B`, there is an integer `1 ≤ D ≤ (m! B^m)^d`, `d = [E : ℚ]`, such that
  `D` times every coordinate in the basis `v` of every integral vector is an algebraic
  integer, with conjugates at most `(m! B^m)^d` when the entries of the vector have conjugates
  at most `B`.
* `exists_clearing_of_span`: for a set `G` of integral vectors whose entries have conjugates
  at most `B`, with span `V`: a basis of `V` taken from `G` extends by standard vectors
  `e_l`, `l ∈ I₀`, to a basis of `E^s`, and there is an integer `1 ≤ D ≤ (m! B^m)^d` with
  (a) the `e_l`, `l ∈ I₀`, are independent modulo `V`;
  (b) for every `i`, `D e_i` is congruent modulo `V` to a combination of the `e_l`, `l ∈ I₀`,
      with coefficients in `𝒪_E` whose conjugates are at most `(m! B^m)^d`;
  (c) for every integral `x ∈ V`, `D x` is a combination of elements of `G` with coefficients
      in `𝒪_E`.
-/
import ArithmeticRigidity.AssertionB.Lifting

open Finset Module NumberField

namespace ArithmeticRigidity.AssertionB

section Cramer

variable {E : Type*} [Field E] {s : Type*} [Fintype s] [DecidableEq s]

/-- The conjugates of a determinant of order `m` whose entries have conjugates at most `B`
are at most `m! B^m`. -/
theorem norm_det_le {A : Matrix s s E} {B : ℝ} (σ : E →+* ℂ) (hB : ∀ i j, ‖σ (A i j)‖ ≤ B) :
    ‖σ A.det‖ ≤ (Fintype.card s).factorial * B ^ Fintype.card s := by
  have h := Matrix.det_le (A := σ.mapMatrix A) (abv := NormedField.toAbsoluteValue ℂ) (x := B)
    (fun i j => by simpa using hB i j)
  rw [← RingHom.map_det] at h
  simpa [nsmul_eq_mul] using h

/-- **Cramer's rule** for a basis `v` of `E^s`: the determinant of `v` times the coordinate
`j` of `y` in the basis `v` is the determinant of `v` with `v_j` replaced by `y`. -/
theorem det_mul_repr (v : Basis s E (s → E)) (y : s → E) (j : s) :
    ((Pi.basisFun E s).toMatrix v).det * v.repr y j =
      (((Pi.basisFun E s).toMatrix v).updateCol j y).det := by
  set A := (Pi.basisFun E s).toMatrix v with hA
  have h1 : A.mulVec (A.cramer y) = A.det • y := Matrix.mulVec_cramer A y
  have h2 : A.mulVec (A.cramer y) = ∑ j, A.cramer y j • v j := by
    funext i
    simp [Matrix.mulVec, dotProduct, hA, Basis.toMatrix_apply, mul_comm]
  have h3 : A.det • y = ∑ j, A.cramer y j • v j := by rw [← h1, h2]
  have h4 : v.repr (A.det • y) j = v.repr (∑ j, A.cramer y j • v j) j := by rw [h3]
  rw [map_smul, smul_apply, smul_eq_mul, v.repr_sum_self] at h4
  rw [h4, Matrix.cramer_apply]

variable [NumberField E]

/-- **Clearing the inverse of a basis.** Let `v` be a basis of `E^s`, `m = |s|`, of vectors
with entries in `𝒪_E` whose conjugates are at most `B`. There is an integer
`1 ≤ D ≤ (m! B^m)^d`, `d = [E : ℚ]`, such that for every `y ∈ 𝒪_E^s` the numbers
`D · (coordinate j of y in the basis v)` are algebraic integers, and their conjugates are at
most `(m! B^m)^d` when the conjugates of the entries of `y` are at most `B`. -/
theorem exists_clearing_of_basis (v : Basis s E (s → E)) {B : ℝ}
    (hint : ∀ j i, IsIntegral ℤ (v j i)) (hB : ∀ j i (σ : E →+* ℂ), ‖σ (v j i)‖ ≤ B) :
    ∃ D : ℕ, 1 ≤ D ∧
      (D : ℝ) ≤ ((Fintype.card s).factorial * B ^ Fintype.card s) ^ finrank ℚ E ∧
      (∀ y : s → E, (∀ i, IsIntegral ℤ (y i)) → ∀ j, IsIntegral ℤ ((D : E) * v.repr y j)) ∧
      (∀ y : s → E, (∀ i, IsIntegral ℤ (y i)) → (∀ i (σ : E →+* ℂ), ‖σ (y i)‖ ≤ B) →
        ∀ j (σ : E →+* ℂ), ‖σ ((D : E) * v.repr y j)‖ ≤
          ((Fintype.card s).factorial * B ^ Fintype.card s) ^ finrank ℚ E) := by
  set A := (Pi.basisFun E s).toMatrix v with hA
  have hAapp : ∀ i j, A i j = v j i := fun i j => by
    rw [hA, Basis.toMatrix_apply, Pi.basisFun_repr]
  set Bd : ℝ := (Fintype.card s).factorial * B ^ Fintype.card s with hBd
  have hδint : IsIntegral ℤ A.det := IsIntegral.det fun i j => by
    rw [hAapp]
    exact hint j i
  have hδ0 : A.det ≠ 0 := by
    have h := (Pi.basisFun E s).isUnit_det v
    rw [Basis.det_apply] at h
    exact h.ne_zero
  have hδB : ∀ σ : E →+* ℂ, ‖σ A.det‖ ≤ Bd := fun σ =>
    norm_det_le σ fun i j => by
      rw [hAapp]
      exact hB j i σ
  obtain ⟨D, δ', hD1, hDle, hδ'int, hDeq, hδ'B⟩ := exists_cofactor hδint hδ0 hδB
  have hkey : ∀ (y : s → E) (j : s), (D : E) * v.repr y j = δ' * (A.updateCol j y).det := by
    intro y j
    rw [hDeq, mul_comm A.det δ', mul_assoc, det_mul_repr v y j]
  have hupd_int : ∀ (y : s → E) (j : s), (∀ i, IsIntegral ℤ (y i)) →
      IsIntegral ℤ (A.updateCol j y).det := fun y j hy =>
    IsIntegral.det fun i j' => by
      rw [Matrix.updateCol_apply]
      split_ifs
      · exact hy i
      · rw [hAapp]
        exact hint j' i
  have hd1 : 1 ≤ finrank ℚ E := Nat.succ_le_of_lt finrank_pos
  have hBd0 : 0 ≤ Bd := (norm_nonneg _).trans (hδB (Classical.arbitrary _))
  refine ⟨D, hD1, hDle, fun y hy j => ?_, fun y hy hyB j σ => ?_⟩
  · rw [hkey]
    exact hδ'int.mul (hupd_int y j hy)
  · rw [hkey, map_mul, norm_mul]
    have h1 : ‖σ (A.updateCol j y).det‖ ≤ Bd :=
      norm_det_le σ fun i j' => by
        rw [Matrix.updateCol_apply]
        split_ifs
        · exact hyB i σ
        · rw [hAapp]
          exact hB j' i σ
    calc ‖σ δ'‖ * ‖σ (A.updateCol j y).det‖ ≤ Bd ^ (finrank ℚ E - 1) * Bd :=
          mul_le_mul (hδ'B σ) h1 (norm_nonneg _) (pow_nonneg hBd0 _)
      _ = Bd ^ finrank ℚ E := by rw [← pow_succ, Nat.sub_add_cancel hd1]

/-- **Extending a basis of a span by standard vectors, and clearing.** Let `G` be a set of
vectors of `𝒪_E^s` whose entries have conjugates at most `B ≥ 1`, and let `V` be its span
over `E`. There are a set `I₀` of indices, finitely many elements `g_j`, `j ∈ J₁`, of `G`,
and an integer `1 ≤ D ≤ (m! B^m)^d`, where `m = |s|` and `d = [E : ℚ]`, such that
(a) the standard vectors `e_l`, `l ∈ I₀`, are linearly independent modulo `V`;
(b) for every `i` there are `a_l ∈ 𝒪_E` with conjugates at most `(m! B^m)^d` and
    `D e_i − ∑_{l ∈ I₀} a_l e_l ∈ V`;
(c) for every `x ∈ V ∩ 𝒪_E^s` there are `c_j ∈ 𝒪_E` with `D x = ∑_{j ∈ J₁} c_j g_j`. -/
theorem exists_clearing_of_span {G : Set (s → E)} {B : ℝ} (hB1 : 1 ≤ B)
    (hGint : ∀ g ∈ G, ∀ i, IsIntegral ℤ (g i))
    (hGB : ∀ g ∈ G, ∀ i (σ : E →+* ℂ), ‖σ (g i)‖ ≤ B) :
    ∃ (I₀ J₁ : Finset s) (g : s → (s → E)) (D : ℕ), (∀ j ∈ J₁, g j ∈ G) ∧ 1 ≤ D ∧
      (D : ℝ) ≤ ((Fintype.card s).factorial * B ^ Fintype.card s) ^ finrank ℚ E ∧
      (∀ t : s → E, (∑ l ∈ I₀, t l • (Pi.single l 1 : s → E)) ∈ Submodule.span E G →
        ∀ l ∈ I₀, t l = 0) ∧
      (∀ i : s, ∃ a : s → E, (∀ l, IsIntegral ℤ (a l)) ∧
        (∀ l (σ : E →+* ℂ), ‖σ (a l)‖ ≤
          ((Fintype.card s).factorial * B ^ Fintype.card s) ^ finrank ℚ E) ∧
        (D : E) • (Pi.single i 1 : s → E) - ∑ l ∈ I₀, a l • (Pi.single l 1 : s → E) ∈
          Submodule.span E G) ∧
      (∀ x ∈ Submodule.span E G, (∀ i, IsIntegral ℤ (x i)) →
        ∃ c : s → E, (∀ j, IsIntegral ℤ (c j)) ∧ (D : E) • x = ∑ j ∈ J₁, c j • g j) := by
  classical
  -- a basis `b₁` of the span taken from `G`, extended by standard vectors to a basis `b`
  obtain ⟨b₁, hb₁G, hb₁span, hb₁li⟩ := exists_linearIndependent E G
  set e : s → (s → E) := fun l => Pi.single l 1 with he
  have he_inj : Function.Injective e := fun l l' h => by
    by_contra hne
    have h1 := congrFun h l
    simp [he, hne] at h1
  obtain ⟨b, hbsub, hb₁b, hspan, hbli⟩ :=
    exists_linearIndepOn_id_extension (K := E) (s := b₁) (t := b₁ ∪ Set.range e) hb₁li
      Set.subset_union_left
  have hbli' : LinearIndependent E ((↑) : b → (s → E)) := hbli
  have htop : ⊤ ≤ Submodule.span E (Set.range ((↑) : b → (s → E))) := by
    rw [Subtype.range_coe]
    have h1 : Submodule.span E (Set.range e) ≤ Submodule.span E b :=
      Submodule.span_le.2 (Set.subset_union_right.trans hspan)
    have h2 : Submodule.span E (Set.range e) = ⊤ := by
      have h3 := (Pi.basisFun E s).span_eq
      have h4 : Set.range (Pi.basisFun E s) = Set.range e := by
        ext x
        simp [he, Pi.basisFun_apply]
      rw [← h4]
      exact h3
    rw [← h2]
    exact h1
  let b' : Basis b E (s → E) := Basis.mk hbli' htop
  have hfin : b.Finite := hbli'.setFinite
  have : Fintype b := hfin.fintype
  let eqv : s ≃ b := (Pi.basisFun E s).indexEquiv b'
  let v : Basis s E (s → E) := b'.reindex eqv.symm
  have hv : ∀ j, v j = (eqv j : s → E) := fun j => by
    simp [v, b', Basis.reindex_apply]
  have hvb : ∀ j, v j ∈ b := fun j => by
    rw [hv]
    exact (eqv j).2
  have hvcases : ∀ j, v j ∈ b₁ ∨ ∃ l, e l = v j := fun j => by
    rcases hbsub (hvb j) with h | ⟨l, hl⟩
    · exact Or.inl h
    · exact Or.inr ⟨l, hl⟩
  have hvint : ∀ j i, IsIntegral ℤ (v j i) := fun j i => by
    rcases hvcases j with h | ⟨l, hl⟩
    · exact hGint _ (hb₁G h) i
    · rw [← hl]
      simp only [he, Pi.single_apply]
      split_ifs
      · exact isIntegral_one
      · exact isIntegral_zero
  have hvB : ∀ j i (σ : E →+* ℂ), ‖σ (v j i)‖ ≤ B := fun j i σ => by
    rcases hvcases j with h | ⟨l, hl⟩
    · exact hGB _ (hb₁G h) i σ
    · rw [← hl]
      simp only [he, Pi.single_apply]
      split_ifs
      · rw [map_one, norm_one]
        exact hB1
      · rw [map_zero, norm_zero]
        linarith
  obtain ⟨D, hD1, hDle, hDint, hDB⟩ := exists_clearing_of_basis v hvint hvB
  -- the indices of the basis vectors from `G` and of the standard vectors
  set J₁ : Finset s := Finset.univ.filter fun j => v j ∈ b₁ with hJ₁
  set J₀ : Finset s := Finset.univ.filter fun j => ¬ v j ∈ b₁ with hJ₀
  set I₀ : Finset s := Finset.univ.filter fun l => e l ∈ b ∧ e l ∉ b₁ with hI₀
  have hvsurj : ∀ x ∈ b, ∃ j, v j = x := fun x hx =>
    ⟨eqv.symm ⟨x, hx⟩, by rw [hv]; simp⟩
  set jf : s → s := fun l => if h : ∃ j, v j = e l then h.choose else l with hjf
  have hjfI : ∀ l ∈ I₀, v (jf l) = e l := fun l hl => by
    have hl' := (Finset.mem_filter.1 hl).2
    have hex : ∃ j, v j = e l := hvsurj _ hl'.1
    simp only [hjf, dite_eq_left hex]
    exact hex.choose_spec
  have hjf_inj : Set.InjOn jf (I₀ : Set s) := fun l hl l' hl' h => by
    apply he_inj
    rw [← hjfI l hl, ← hjfI l' hl', h]
  have hjf_mem : ∀ l ∈ I₀, jf l ∈ J₀ := fun l hl => by
    rw [hJ₀, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hjfI l hl]
    exact (Finset.mem_filter.1 hl).2.2
  have hjf_surj : Set.SurjOn jf (I₀ : Set s) (J₀ : Set s) := fun j hj => by
    have hj' : ¬ v j ∈ b₁ := (Finset.mem_filter.1 hj).2
    rcases hvcases j with h | ⟨l, hl⟩
    · exact absurd h hj'
    · have hlI : l ∈ I₀ := by
        rw [hI₀, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [hl]
          exact hvb j
        · rw [hl]
          exact hj'
      refine ⟨l, hlI, ?_⟩
      apply v.injective
      rw [hjfI l hlI, hl]
  -- the span of `G` is spanned by the `v j` with `j ∈ J₁`
  have hspanJ : Submodule.span E G ≤ Submodule.span E (v '' (J₁ : Set s)) := by
    rw [← hb₁span]
    refine Submodule.span_mono fun x hx => ?_
    obtain ⟨j, rfl⟩ := hvsurj x (hb₁b hx)
    exact ⟨j, by simpa [hJ₁] using hx, rfl⟩
  have hrepr0 : ∀ x ∈ Submodule.span E G, ∀ j ∈ J₀, v.repr x j = 0 := fun x hx j hj => by
    have h1 := v.mem_span_image.1 (hspanJ hx)
    by_contra hne
    have h2 : j ∈ (J₁ : Set s) := h1 (Finsupp.mem_support_iff.2 hne)
    have h3 : v j ∈ b₁ := by simpa [hJ₁] using h2
    exact (Finset.mem_filter.1 hj).2 h3
  have hsplit : ∀ f : s → (s → E), ∑ j, f j = ∑ j ∈ J₁, f j + ∑ j ∈ J₀, f j := fun f =>
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => v j ∈ b₁) f).symm
  have hvG : ∀ j ∈ J₁, v j ∈ G := fun j hj => hb₁G (Finset.mem_filter.1 hj).2
  refine ⟨I₀, J₁, v, D, hvG, hD1, hDle, ?_, ?_, ?_⟩
  · -- (a)
    intro t ht l₀ hl₀
    have h1 : ∑ l ∈ I₀, t l • (Pi.single l 1 : s → E) = ∑ l ∈ I₀, t l • v (jf l) :=
      Finset.sum_congr rfl fun l hl => by rw [hjfI l hl]
    rw [h1] at ht
    have h2 := hrepr0 _ ht (jf l₀) (hjf_mem l₀ hl₀)
    rw [map_sum, _root_.sum_apply] at h2
    rw [Finset.sum_eq_single l₀] at h2
    · simpa using h2
    · intro l hl hne
      have hne' : jf l ≠ jf l₀ := fun h => hne (hjf_inj hl hl₀ h)
      simp [hne']
    · intro h
      exact absurd hl₀ h
  · -- (b)
    intro i
    have hyint : ∀ i', IsIntegral ℤ (e i i') := fun i' => by
      simp only [he, Pi.single_apply]
      split_ifs
      · exact isIntegral_one
      · exact isIntegral_zero
    have hyB : ∀ i' (σ : E →+* ℂ), ‖σ (e i i')‖ ≤ B := fun i' σ => by
      simp only [he, Pi.single_apply]
      split_ifs
      · rw [map_one, norm_one]
        exact hB1
      · rw [map_zero, norm_zero]
        linarith
    refine ⟨fun l => (D : E) * v.repr (e i) (jf l), fun l => hDint _ hyint _,
      fun l σ => hDB _ hyint hyB _ σ, ?_⟩
    have h1 : (D : E) • e i = ∑ j, ((D : E) * v.repr (e i) j) • v j := by
      conv_lhs => rw [← v.sum_repr (e i)]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_smul]
    have h2 : ∑ l ∈ I₀, ((D : E) * v.repr (e i) (jf l)) • (Pi.single l 1 : s → E) =
        ∑ j ∈ J₀, ((D : E) * v.repr (e i) j) • v j :=
      Finset.sum_nbij jf hjf_mem hjf_inj hjf_surj fun l hl => by rw [hjfI l hl]
    have h3 : (D : E) • (Pi.single i 1 : s → E) -
        ∑ l ∈ I₀, ((D : E) * v.repr (e i) (jf l)) • (Pi.single l 1 : s → E) =
        ∑ j ∈ J₁, ((D : E) * v.repr (e i) j) • v j := by
      rw [h2]
      have h4 : (D : E) • (Pi.single i 1 : s → E) = (D : E) • e i := rfl
      rw [h4, h1, hsplit]
      abel
    rw [h3]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span (hvG j hj))
  · -- (c)
    intro x hx hxint
    refine ⟨fun j => (D : E) * v.repr x j, fun j => hDint x hxint j, ?_⟩
    have h1 : (D : E) • x = ∑ j, ((D : E) * v.repr x j) • v j := by
      conv_lhs => rw [← v.sum_repr x]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_smul]
    rw [h1, hsplit]
    have h2 : ∑ j ∈ J₀, ((D : E) * v.repr x j) • v j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hrepr0 x hx j hj, mul_zero, zero_smul]
    rw [h2, add_zero]

end Cramer

end ArithmeticRigidity.AssertionB
