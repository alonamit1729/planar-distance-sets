import ArithmeticRigidity.PartII.Eis.PracharDelange

/-!
# Prachar's theorem for `ℤ[ω]` from Delange's theorem, 6: the density

`pracharTheorem_of_delange`: Delange's Tauberian theorem for the exponent `1/2`
(`Classical.DelangeTauberianHalf`, a hypothesis) implies `Eis.Classical.PracharTheorem`.

The quotient of the two limits of `PracharDelange.lean` is `φ(M)⁻¹ · k · Pfun M 1`, where `k` is
the number of exceptional characters (`1` if `3 ∤ M`, `2` if `3 ∣ M` and `c ≡ 1 (mod 3)`), and
`φ(M)⁻¹ Pfun M 1 = M⁻¹ ∏_{p ∣ M, p ≡ 2 (3)} (1 + 1/p)`. If `3 ∣ M` and `c ≢ 1 (mod 3)` there is no
norm in the class.
-/

namespace ArithmeticRigidity.PartII.Eis.Prachar

open Complex Filter Topology DirichletCharacter

/-! ### The number of exceptional characters -/

theorem isUnit_zmod_inv {M : ℕ} {a : ZMod M} (ha : IsUnit a) : IsUnit a⁻¹ :=
  IsUnit.of_mul_eq_one a (ZMod.inv_mul_of_unit a ha)

theorem excSum_of_not_dvd {M : ℕ} {c : ℤ} (hc : IsUnit (c : ZMod M)) (h3 : ¬ 3 ∣ M) :
    excSum M c = 1 := by
  classical
  unfold excSum
  have e : ∀ χ : DirichletCharacter ℂ M, exc χ = if χ = 1 then 1 else 0 := by
    intro χ
    unfold exc
    by_cases h : χ = 1
    · rw [ite_eq_left (c := IsExc χ) (Or.inl h), ite_eq_left h]
    · rw [ite_eq_right (c := IsExc χ) (fun h' => h'.elim h (fun ⟨h'', _⟩ => h3 h'')),
        ite_eq_right h]
  simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact MulChar.one_apply (isUnit_zmod_inv hc)

theorem excSum_of_dvd {M : ℕ} [NeZero M] {c : ℤ} (hcop : IsCoprime c (M : ℤ))
    (hc : IsUnit (c : ZMod M)) (h3 : 3 ∣ M) (hc3 : (3 : ℤ) ∣ c - 1) : excSum M c = 2 := by
  classical
  unfold excSum
  have hne : chi3M h3 ≠ 1 := chi3M_ne_one h3
  have e : ∀ χ : DirichletCharacter ℂ M,
      exc χ = (if χ = 1 then 1 else 0) + (if χ = chi3M h3 then 1 else 0) := by
    intro χ
    unfold exc
    by_cases h : χ = 1
    · rw [ite_eq_left (c := IsExc χ) (Or.inl h), ite_eq_left h,
        ite_eq_right (fun h' : χ = chi3M h3 => hne (h'.symm.trans h)), add_zero]
    · by_cases h' : χ = chi3M h3
      · rw [ite_eq_left (c := IsExc χ) (Or.inr ⟨h3, h'⟩), ite_eq_right h, ite_eq_left h',
          zero_add]
      · rw [ite_eq_right (c := IsExc χ) (fun h'' => h''.elim h (fun ⟨_, h4⟩ => h' h4)),
          ite_eq_right h, ite_eq_right h', add_zero]
  simp only [e, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [MulChar.one_apply (isUnit_zmod_inv hc)]
  have h1 : chi3M h3 (c : ZMod M) = 1 := by
    rw [chi3M_intCast h3 hcop]
    have : ((c : ℤ) : ZMod 3) = ((1 : ℤ) : ZMod 3) :=
      ((ZMod.intCast_eq_intCast_iff_dvd_sub 1 c 3).mpr (by exact_mod_cast hc3)).symm
    rw [this]
    simp
  have h2 : chi3M h3 ((c : ZMod M)⁻¹) = 1 := by
    have := map_mul (chi3M h3) ((c : ZMod M)⁻¹) (c : ZMod M)
    rw [ZMod.inv_mul_of_unit _ hc, map_one, h1, mul_one] at this
    exact this.symm
  rw [h2]
  norm_num

/-! ### The constant -/

/-- The value `Pfun M 1`, as a real number. -/
noncomputable def rho (M : ℕ) : ℝ :=
  ∏ p ∈ M.primeFactors, (if p % 3 = 2 then 1 - ((p : ℝ)⁻¹) ^ 2 else 1 - (p : ℝ)⁻¹)

theorem Pfun_one (M : ℕ) : Pfun M 1 = (rho M : ℂ) := by
  unfold Pfun rho
  push_cast
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Complex.cpow_neg_one]
  split_ifs <;> push_cast <;> rfl

theorem totient_inv_mul_rho {M : ℕ} (hM : 0 < M) :
    (M.totient : ℝ)⁻¹ * rho M =
      1 / (M : ℝ) * ∏ p ∈ M.primeFactors.filter (fun p => p % 3 = 2), (1 + 1 / (p : ℝ)) := by
  have h : ((M.totient : ℚ) : ℝ) =
      ((M * ∏ p ∈ M.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
    rw [Nat.totient_eq_mul_prod_factors]
  push_cast at h
  have hφ : (M.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hM).ne'
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hA : (∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact hφ h
  have hρ : rho M = (∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹)) *
      ∏ p ∈ M.primeFactors.filter (fun p => p % 3 = 2), (1 + 1 / (p : ℝ)) := by
    rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
    unfold rho
    refine Finset.prod_congr rfl fun p _ => ?_
    split_ifs
    · ring
    · ring
  rw [h, hρ, mul_inv, one_div]
  have e : ∀ A B m : ℝ, A ≠ 0 → m⁻¹ * A⁻¹ * (A * B) = m⁻¹ * B := fun A B m hA' => by
    rw [mul_assoc, ← mul_assoc A⁻¹, inv_mul_cancel₀ hA', one_mul]
  exact e _ _ _ hA

/-! ### Counting -/

theorem ncard_class_eq_sum (M : ℕ) (c : ℤ) {X : ℝ} (hX : 0 ≤ X) :
    ({n : ℕ | n ∈ normSet triLattice ∧ (n : ℝ) ≤ X ∧
        ((n : ℤ) : ZMod M) = (c : ZMod M)}.ncard : ℝ) =
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, loeC M c n := by
  classical
  have hset : {n : ℕ | n ∈ normSet triLattice ∧ (n : ℝ) ≤ X ∧
      ((n : ℤ) : ZMod M) = (c : ZMod M)} =
      ↑((Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ =>
        n ∈ normSet triLattice ∧ ((n : ℤ) : ZMod M) = (c : ZMod M)) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (mem_normSet_tri_iff_forall.mp h1).1,
        (Nat.le_floor_iff hX).mpr h2⟩, h1, h3⟩
    · rintro ⟨⟨_, h2⟩, h1, h3⟩
      exact ⟨h1, (Nat.le_floor_iff hX).mp h2, h3⟩
  rw [hset, Set.ncard_coe_finset]
  unfold loeC
  rw [Finset.sum_boole]

theorem normCount_eq_sum {X : ℝ} (hX : 0 ≤ X) :
    (normCount triLattice X : ℝ) = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, loeR n := by
  have h := ncard_class_eq_sum 1 0 hX
  have hset : {n : ℕ | n ∈ normSet triLattice ∧ (n : ℝ) ≤ X ∧
      ((n : ℤ) : ZMod 1) = ((0 : ℤ) : ZMod 1)} = {n : ℕ | n ∈ normSet triLattice ∧ (n : ℝ) ≤ X} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Subsingleton.elim _ _⟩⟩
  rw [hset] at h
  rw [normCount, h]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold loeC loeR
  by_cases h1 : n ∈ normSet triLattice
  · rw [ite_eq_left (⟨h1, Subsingleton.elim _ _⟩ :
      n ∈ normSet triLattice ∧ ((n : ℤ) : ZMod 1) = ((0 : ℤ) : ZMod 1)), ite_eq_left h1]
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]

/-- If `3 ∣ M` and `c ≢ 1 (mod 3)`, no norm is `≡ c (mod M)` (`c` prime to `M`). -/
theorem class_empty {M : ℕ} {c : ℤ} (hcop : IsCoprime c (M : ℤ)) (h3 : 3 ∣ M)
    (hc3 : ¬ (3 : ℤ) ∣ c - 1) (X : ℝ) :
    {n : ℕ | n ∈ normSet triLattice ∧ (n : ℝ) ≤ X ∧
      ((n : ℤ) : ZMod M) = (c : ZMod M)} = ∅ := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h1, -, h2⟩
  have hM : (M : ℤ) ∣ c - n := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).mp h2
  have h3' : (3 : ℤ) ∣ (M : ℤ) := by exact_mod_cast h3
  have h3c : (3 : ℤ) ∣ c - n := h3'.trans hM
  rcases mod_three_of_mem_normSet h1 with h0 | h0
  · obtain ⟨u, v, huv⟩ := hcop
    have hn : (3 : ℤ) ∣ (n : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero h0
    have hc : (3 : ℤ) ∣ c := by
      have := dvd_add h3c hn
      rwa [sub_add_cancel] at this
    have : (3 : ℤ) ∣ u * c + v * M := dvd_add (hc.mul_left u) (h3'.mul_left v)
    rw [huv] at this
    omega
  · apply hc3
    omega

/-! ### The theorem -/

/-- **Prachar's theorem for `ℤ[ω]`, from Delange's Tauberian theorem.** -/
theorem _root_.ArithmeticRigidity.PartII.Eis.pracharTheorem_of_delange
    (hD : ArithmeticRigidity.PartII.Classical.DelangeTauberianHalf) :
    ArithmeticRigidity.PartII.Eis.Classical.PracharTheorem := by
  intro M c hM hcop
  by_cases hcase : 3 ∣ M ∧ ¬ (3 : ℤ) ∣ c - 1
  · rw [ite_eq_left hcase]
    refine tendsto_const_nhds.congr fun X => ?_
    rw [class_empty hcop hcase.1 hcase.2 X]
    simp
  rw [ite_eq_right hcase]
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨g1, hg1a, hg1, r, hr, hg1r⟩ := exists_g1
  have hc : IsUnit (c : ZMod M) := by
    rw [← ZMod.coe_unitOfIsCoprime c hcop]
    exact Units.isUnit _
  set k : ℝ := if 3 ∣ M then 2 else 1 with hk
  have hk0 : k ≠ 0 := by rw [hk]; split_ifs <;> norm_num
  have hexc : excSum M c = (k : ℂ) := by
    by_cases h3 : 3 ∣ M
    · have hc3 : (3 : ℤ) ∣ c - 1 := by
        by_contra h
        exact hcase ⟨h3, h⟩
      rw [excSum_of_dvd hcop hc h3 hc3, hk, ite_eq_left h3]
      norm_num
    · rw [excSum_of_not_dvd hc h3, hk, ite_eq_right h3]
      norm_num
  have hφ : (M.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hM).ne'
  have hconst := totient_inv_mul_rho hM
  have hρ : rho M ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hconst
    have hpos : 0 < 1 / (M : ℝ) *
        ∏ p ∈ M.primeFactors.filter (fun p => p % 3 = 2), (1 + 1 / (p : ℝ)) :=
      mul_pos (by positivity) (Finset.prod_pos fun p _ => by positivity)
    rw [← hconst] at hpos
    exact lt_irrefl _ hpos
  have hval : (M.totient : ℂ)⁻¹ * excSum M c * (g1 1 * Pfun M 1) =
      (((M.totient : ℝ)⁻¹ * k * (r * rho M) : ℝ) : ℂ) := by
    rw [hexc, hg1r, Pfun_one]
    push_cast
    rfl
  have hK : (M.totient : ℂ)⁻¹ * excSum M c * (g1 1 * Pfun M 1) ≠ 0 := by
    rw [hval]
    exact_mod_cast mul_ne_zero (mul_ne_zero (inv_ne_zero hφ) hk0) (mul_ne_zero hr.ne' hρ)
  have hA := tendsto_class hD hg1a hg1 hc hK
  rw [hval, Complex.ofReal_re] at hA
  have hg10 : g1 1 ≠ 0 := by rw [hg1r]; exact_mod_cast hr.ne'
  have hB := tendsto_all hD hg1a hg1 hg10
  rw [hg1r, Complex.ofReal_re] at hB
  have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hlim := hA.div hB (div_ne_zero hr.ne' hπ)
  have htarget : (M.totient : ℝ)⁻¹ * k * (r * rho M) / Real.sqrt Real.pi / (r / Real.sqrt Real.pi) =
      k / M * ∏ p ∈ M.primeFactors.filter (fun p => p % 3 = 2), (1 + 1 / (p : ℝ)) := by
    have e : (M.totient : ℝ)⁻¹ * k * (r * rho M) / Real.sqrt Real.pi / (r / Real.sqrt Real.pi) =
        k * ((M.totient : ℝ)⁻¹ * rho M) := by
      field_simp
    rw [e, hconst]
    ring
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with X hX
  have hX0 : 0 ≤ X := by linarith
  have ht : Real.sqrt (Real.log X) / X ≠ 0 :=
    div_ne_zero (Real.sqrt_pos.mpr (Real.log_pos hX)).ne' (by linarith)
  have e : ∀ a b : ℝ, a * Real.sqrt (Real.log X) / X / (b * Real.sqrt (Real.log X) / X) = a / b :=
    fun a b => by rw [mul_div_assoc a, mul_div_assoc b, mul_div_mul_right _ _ ht]
  simp only [Pi.div_apply]
  rw [ncard_class_eq_sum M c hX0, normCount_eq_sum hX0, e]

end ArithmeticRigidity.PartII.Eis.Prachar
