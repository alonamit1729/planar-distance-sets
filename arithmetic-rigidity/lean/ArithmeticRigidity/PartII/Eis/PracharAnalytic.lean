import ArithmeticRigidity.PartII.Eis.PracharSeries

/-!
# Prachar's theorem for `ℤ[ω]` from Delange's theorem, 4: behaviour on the line `Re s = 1`

* `exists_g1`: `Floe s = (s - 1)^{-1/2} g(s)` on `Re s > 1`, with `g` analytic at every point of
  `Re s ≥ 1` and `g(1)` a positive real number.
* `exists_h`: if `χ ≠ 1` and `χ χ₃ ≠ 1`, then `Fser χ` agrees on `Re s > 1` with a function that
  is analytic at every point of `Re s ≥ 1`.
* `exists_decomp`: both cases in one statement. The exceptional characters (`IsExc`) are the
  principal character and, if `3 ∣ M`, the character induced by `χ₃`; for them
  `Fser χ = Fser 1 = Floe · Pfun M`.
-/

namespace ArithmeticRigidity.PartII.Eis.Prachar

open Complex Filter Topology DirichletCharacter

/-! ### Characters -/

theorem one_apply_eq_zero_or_one {N : ℕ} (a : ZMod N) :
    (1 : DirichletCharacter ℂ N) a = 0 ∨ (1 : DirichletCharacter ℂ N) a = 1 := by
  by_cases h : IsUnit a
  · exact Or.inr (MulChar.one_apply h)
  · exact Or.inl (MulChar.map_nonunit _ h)

/-- If `3 ∤ M`, no character `χ` modulo `M` has `χ χ₃` principal. -/
theorem psi_ne_one_of_not_dvd {M : ℕ} (hM : ¬ 3 ∣ M) (χ : DirichletCharacter ℂ M) :
    psi χ ≠ 1 := by
  intro h
  have hco : Nat.Coprime M 3 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hM)
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hco 1 2
  have e1 : (k : ZMod M) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff k 1 M).mpr hk1
  have e2 : k % 3 = 2 := hk2
  have h3 := psi_natCast χ k
  rw [h, e1, map_one, one_mul, chi3_natCast, ite_eq_right (by omega), ite_eq_left e2] at h3
  rcases one_apply_eq_zero_or_one (N := M * 3) (k : ZMod (M * 3)) with h0 | h0 <;>
    rw [h0] at h3 <;> norm_num at h3

/-- The character modulo `M` induced by `χ₃`, for `3 ∣ M`. -/
noncomputable def chi3M {M : ℕ} (h3 : 3 ∣ M) : DirichletCharacter ℂ M := changeLevel h3 chi3

theorem chi3M_natCast {M : ℕ} (h3 : 3 ∣ M) {n : ℕ} (hn : n.Coprime M) :
    chi3M h3 (n : ZMod M) = chi3 (n : ZMod 3) := by
  have hc : IsCoprime (n : ℤ) (M : ℤ) := Nat.isCoprime_iff_coprime.mpr hn
  simpa [chi3M] using changeLevel_eq_cast_of_dvd' chi3 h3 hc

theorem chi3M_intCast {M : ℕ} (h3 : 3 ∣ M) {c : ℤ} (hc : IsCoprime c (M : ℤ)) :
    chi3M h3 (c : ZMod M) = chi3 (c : ZMod 3) :=
  changeLevel_eq_cast_of_dvd' chi3 h3 hc

theorem chi3_ne_one : chi3 ≠ 1 := by
  intro h
  have h2 := chi3_natCast 2
  rw [h] at h2
  rcases one_apply_eq_zero_or_one (N := 3) ((2 : ℕ) : ZMod 3) with h0 | h0 <;>
    rw [h0] at h2 <;> norm_num at h2

theorem chi3M_ne_one {M : ℕ} [NeZero M] (h3 : 3 ∣ M) : chi3M h3 ≠ 1 := by
  intro h
  rw [chi3M, ← changeLevel_one h3] at h
  exact chi3_ne_one (changeLevel_injective h3 h)

/-- A norm is `≡ 0` or `1 (mod 3)`. -/
theorem mod_three_of_mem_normSet {n : ℕ} (hn : n ∈ normSet triLattice) :
    n % 3 = 0 ∨ n % 3 = 1 := by
  obtain ⟨-, a, b, h⟩ := mem_normSet_tri.mp hn
  have key : ∀ x y : ZMod 3, x ^ 2 - x * y + y ^ 2 = 0 ∨ x ^ 2 - x * y + y ^ 2 = 1 := by decide
  have hc : ((n : ℤ) : ZMod 3) = (a : ZMod 3) ^ 2 - a * b + (b : ZMod 3) ^ 2 := by
    rw [h]; push_cast; ring
  rw [Int.cast_natCast] at hc
  rcases key a b with h0 | h0
  · left
    rw [h0] at hc
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff n 3).mp hc)
  · right
    rw [h0] at hc
    have := (ZMod.natCast_eq_natCast_iff' n 1 3).mp (by simpa using hc)
    simpa using this

/-- A norm prime to `3` is `≡ 1 (mod 3)`. -/
theorem mod_three_of_mem_normSet_of_coprime {n : ℕ} (hn : n ∈ normSet triLattice)
    (h3 : n.Coprime 3) : n % 3 = 1 := by
  rcases mod_three_of_mem_normSet hn with h0 | h0
  · exfalso
    have h1 : 3 ∣ Nat.gcd n 3 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 3)
    rw [h3] at h1
    omega
  · exact h0

/-- The exceptional characters: the principal one and the one induced by `χ₃`. -/
def IsExc {M : ℕ} (χ : DirichletCharacter ℂ M) : Prop := χ = 1 ∨ ∃ h3 : 3 ∣ M, χ = chi3M h3

theorem loe_mul_of_isExc {M : ℕ} {χ : DirichletCharacter ℂ M} (h : IsExc χ) (n : ℕ) :
    loe n * χ (n : ZMod M) = loe n * (1 : DirichletCharacter ℂ M) (n : ZMod M) := by
  rcases h with rfl | ⟨h3, rfl⟩
  · rfl
  by_cases hn : n ∈ normSet triLattice
  swap
  · simp [loe, hn]
  by_cases hc : n.Coprime M
  · have hc3 : n.Coprime 3 := Nat.Coprime.coprime_dvd_right h3 hc
    rw [chi3M_natCast h3 hc, chi3_natCast,
      ite_eq_left (mod_three_of_mem_normSet_of_coprime hn hc3),
      MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hc)]
  · have hnu : ¬ IsUnit (n : ZMod M) := fun h' => hc ((ZMod.isUnit_iff_coprime _ _).mp h')
    rw [MulChar.map_nonunit _ hnu, MulChar.map_nonunit _ hnu]

/-- If `χ χ₃` is principal, then `χ` is induced by `χ₃`. -/
theorem isExc_of_psi_eq_one {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (h : psi χ = 1) :
    IsExc χ := by
  have h3 : 3 ∣ M := by
    by_contra h3
    exact psi_ne_one_of_not_dvd h3 χ h
  refine Or.inr ⟨h3, MulChar.ext fun u => ?_⟩
  set n : ℕ := (u : ZMod M).val with hn
  have hnu : ((n : ℕ) : ZMod M) = u := ZMod.natCast_zmod_val _
  have hc : n.Coprime M := ZMod.val_coe_unit_coprime u
  have hc3 : n.Coprime 3 := Nat.Coprime.coprime_dvd_right h3 hc
  have hu : IsUnit (n : ZMod (M * 3)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.mul_right hc hc3)
  have hp := psi_natCast χ n
  rw [h, MulChar.one_apply hu] at hp
  rw [← hnu, chi3M_natCast h3 hc]
  have hmod : n % 3 = 1 ∨ n % 3 = 2 := by
    have : n % 3 ≠ 0 := fun h0 => by
      have h1 : 3 ∣ Nat.gcd n 3 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 3)
      rw [hc3] at h1
      omega
    omega
  rw [chi3_natCast] at hp ⊢
  rcases hmod with h1 | h2
  · rw [ite_eq_left h1] at hp ⊢
    rw [mul_one] at hp
    exact hp.symm
  · rw [ite_eq_right (by omega), ite_eq_left h2] at hp ⊢
    linear_combination hp

/-! ### The pole at `s = 1` for the full series -/

open _root_.Classical in
/-- The indicator of the norms, with real values. -/
noncomputable def loeR (n : ℕ) : ℝ := if n ∈ normSet triLattice then 1 else 0

theorem loe_eq_ofReal (n : ℕ) : loe n = (loeR n : ℂ) := by
  unfold loe loeR; split_ifs <;> simp

theorem loeR_nonneg (n : ℕ) : 0 ≤ loeR n := by
  unfold loeR; split_ifs <;> norm_num

theorem Floe_ofReal {σ : ℝ} (hσ : 1 < σ) : ∃ r : ℝ, 0 ≤ r ∧ Floe (σ : ℂ) = (r : ℂ) := by
  refine ⟨∑' n : ℕ, loeR n / (n : ℝ) ^ σ,
    tsum_nonneg fun n => div_nonneg (loeR_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _), ?_⟩
  rw [Complex.ofReal_tsum]
  unfold Floe LSeries
  refine tsum_congr fun n => ?_
  have hσ0 : (σ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : σ ≠ 0)
  rw [LSeries.term_of_ne_zero' hσ0, loe_eq_ofReal]
  push_cast
  rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
  simp

theorem analyticAt_sub_one_cpow {s : ℂ} (hs : 1 < s.re) (a : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => (z - 1) ^ a) s := by
  have h1 : AnalyticAt ℂ (fun z : ℂ => z - 1) s := analyticAt_id.sub analyticAt_const
  exact h1.cpow analyticAt_const (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hs)))

theorem cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  simp [one_div]

/-- **The singularity of the norm series at `s = 1`.** -/
theorem exists_g1 : ∃ g : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ g s) ∧
    (∀ s : ℂ, 1 < s.re → Floe s = (s - 1) ^ (-(1 / 2) : ℂ) * g s) ∧
    ∃ r : ℝ, 0 < r ∧ g 1 = (r : ℂ) := by
  set χ : DirichletCharacter ℂ 1 := 1 with hχ
  have hψ : psi χ ≠ 1 := psi_ne_one_of_not_dvd (by norm_num) χ
  set Q : ℂ → ℂ := fun s =>
    LFunctionTrivChar₁ 1 s * LFunction (psi χ) s * Cfun χ s * Dfun χ s with hQ
  set F : ℂ → ℂ := fun s => Floe s * (s - 1) ^ (1 / 2 : ℂ) with hF
  have hFa : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ F s := fun s hs =>
    (Floe_analyticAt hs).mul (analyticAt_sub_one_cpow hs _)
  have hFQ : ∀ s : ℂ, 1 < s.re → F s ^ 2 = Q s := by
    intro s hs
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
    have h1 := Fser_sq χ hs
    rw [← Floe_eq_Fser] at h1
    simp only [hF, hQ, mul_pow, cpow_half_sq, h1, LFunctionTrivChar₁, Function.update_of_ne hs1,
      LFunctionTrivChar]
    ring
  have hQa : ∀ s : ℂ, s.re = 1 → AnalyticAt ℂ Q s ∧ Q s ≠ 0 := by
    intro s hs
    have hhalf : (1 / 2 : ℝ) < s.re := by rw [hs]; norm_num
    have hpos : 0 < s.re := by rw [hs]; norm_num
    refine ⟨((((differentiable_LFunctionTrivChar₁ 1).analyticAt s).mul
      ((differentiable_LFunction hψ).analyticAt s)).mul (Cfun_analyticAt χ hhalf)).mul
      (Dfun_analyticAt χ hpos), ?_⟩
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_
      (LFunction_ne_zero_of_one_le_re (psi χ) (Or.inl hψ) hs.ge)) (Cfun_ne_zero χ hhalf))
      (Dfun_ne_zero χ hpos)
    by_cases h1 : s = 1
    · rw [h1]; exact LFunctionTrivChar₁_apply_one_ne_zero 1
    · rw [LFunctionTrivChar₁, Function.update_of_ne h1]
      exact mul_ne_zero (sub_ne_zero.mpr h1)
        (LFunction_ne_zero_of_one_le_re _ (Or.inr h1) hs.ge)
  obtain ⟨G, hGa, hGF, hGQ⟩ := exists_sqrt_extension hFa hQa hFQ
  refine ⟨G, hGa, ?_, ?_⟩
  · intro s hs
    rw [hGF s hs]
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr (fun h => by rw [h] at hs; simp at hs)
    have h1 : (s - 1) ^ (-(1 / 2) : ℂ) * (s - 1) ^ (1 / 2 : ℂ) = 1 := by
      rw [cpow_neg, inv_mul_cancel₀ (cpow_ne_zero_iff.mpr (Or.inl hne))]
    simp only [hF]
    rw [mul_comm (Floe s), ← mul_assoc, h1, one_mul]
  · have hG1 : G 1 ≠ 0 := by
      have h1 := hGQ 1 (by simp)
      intro h
      rw [h] at h1
      exact (hQa 1 (by simp)).2 (by simpa using h1.symm)
    have hcl : IsClosed {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} :=
      (isClosed_eq continuous_im continuous_const).inter
        (isClosed_le continuous_const continuous_re)
    have hmem : G 1 ∈ {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := by
      have hcont : Tendsto (fun σ : ℝ => G (σ : ℂ)) (𝓝[>] 1) (𝓝 (G 1)) := by
        have h1 : ContinuousAt G ((1 : ℝ) : ℂ) := by
          simpa using (hGa 1 (by simp)).continuousAt
        have h2 : Tendsto (fun σ : ℝ => G (σ : ℂ)) (𝓝 1) (𝓝 (G 1)) := by
          simpa [Function.comp_def] using h1.tendsto.comp (Complex.continuous_ofReal.tendsto 1)
        exact h2.mono_left nhdsWithin_le_nhds
      refine hcl.mem_of_tendsto hcont ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ' : 1 < σ := hσ
      obtain ⟨r, hr, hFr⟩ := Floe_ofReal hσ'
      rw [hGF _ (by simpa using hσ')]
      simp only [hF]
      have h3 : ((σ : ℂ) - 1) ^ (1 / 2 : ℂ) = (((σ - 1) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (by linarith)]; push_cast; rfl
      rw [hFr, h3, ← Complex.ofReal_mul]
      exact ⟨Complex.ofReal_im _, by
        rw [Complex.ofReal_re]; exact mul_nonneg hr (Real.rpow_nonneg (by linarith) _)⟩
    refine ⟨(G 1).re, ?_, ?_⟩
    · rcases hmem.2.lt_or_eq with h | h
      · exact h
      · exact absurd (Complex.ext h.symm (by simpa using hmem.1)) hG1
    · exact Complex.ext (by simp) (by simpa using hmem.1)

/-! ### The other characters -/

/-- If neither `χ` nor `χ χ₃` is principal, the series `Fser χ` continues analytically to every
point of `Re s ≥ 1`. -/
theorem exists_h {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (h1 : χ ≠ 1)
    (h2 : psi χ ≠ 1) :
    ∃ H : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ H s) ∧
      ∀ s : ℂ, 1 < s.re → Fser χ s = H s := by
  obtain ⟨G, hGa, hGF, -⟩ := exists_sqrt_extension (F := Fser χ)
    (Q := fun s => LFunction χ s * LFunction (psi χ) s * Cfun χ s * Dfun χ s)
    (fun s hs => Fser_analyticAt χ hs) (fun s hs => by
      have hhalf : (1 / 2 : ℝ) < s.re := by rw [hs]; norm_num
      have hpos : 0 < s.re := by rw [hs]; norm_num
      exact ⟨((((differentiable_LFunction h1).analyticAt s).mul
        ((differentiable_LFunction h2).analyticAt s)).mul (Cfun_analyticAt χ hhalf)).mul
        (Dfun_analyticAt χ hpos),
        mul_ne_zero (mul_ne_zero (mul_ne_zero
          (LFunction_ne_zero_of_one_le_re χ (Or.inl h1) hs.ge)
          (LFunction_ne_zero_of_one_le_re (psi χ) (Or.inl h2) hs.ge)) (Cfun_ne_zero χ hhalf))
          (Dfun_ne_zero χ hpos)⟩)
    (fun s hs => Fser_sq χ hs)
  exact ⟨G, hGa, fun s hs => (hGF s hs).symm⟩

open _root_.Classical in
/-- `1` for the exceptional characters, `0` for the others. -/
noncomputable def exc {M : ℕ} (χ : DirichletCharacter ℂ M) : ℂ := if IsExc χ then 1 else 0

/-- **The decomposition of `Fser χ`** required by Delange's theorem. -/
theorem exists_decomp {M : ℕ} [NeZero M] (g1 : ℂ → ℂ)
    (hg1 : ∀ s : ℂ, 1 < s.re → Floe s = (s - 1) ^ (-(1 / 2) : ℂ) * g1 s)
    (χ : DirichletCharacter ℂ M) :
    ∃ H : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ H s) ∧ ∀ s : ℂ, 1 < s.re →
      Fser χ s = (s - 1) ^ (-(1 / 2) : ℂ) * (exc χ * (g1 s * Pfun M s)) + H s := by
  by_cases he : IsExc χ
  · refine ⟨fun _ => 0, fun s _ => analyticAt_const, fun s hs => ?_⟩
    have e1 : Fser χ s = Fser (1 : DirichletCharacter ℂ M) s :=
      LSeries_congr (fun {n} _ => loe_mul_of_isExc he n) s
    rw [e1, Fser_one M hs, hg1 s hs, exc, ite_eq_left he]
    ring
  · have h1 : χ ≠ 1 := fun h => he (Or.inl h)
    have h2 : psi χ ≠ 1 := fun h => he (isExc_of_psi_eq_one h)
    obtain ⟨H, hHa, hH⟩ := exists_h χ h1 h2
    refine ⟨H, hHa, fun s hs => ?_⟩
    rw [hH s hs, exc, ite_eq_right he]
    ring

end ArithmeticRigidity.PartII.Eis.Prachar
