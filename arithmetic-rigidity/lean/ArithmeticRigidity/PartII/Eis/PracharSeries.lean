import ArithmeticRigidity.PartII.Eis.PracharEuler

/-!
# Prachar's theorem for `ℤ[ω]` from Delange's theorem, 3: the Dirichlet series of the norms

For a Dirichlet character `χ` modulo `M`, `Fser χ s = ∑ loe n · χ n · n^{-s}`. On `Re s > 1`

`Fser χ s ² = L(s, χ) · L(s, χ χ₃) · Cfun χ s · Dfun χ s` (`Fser_sq`),

where `χ χ₃ = psi χ` is a character modulo `3M`, `Cfun χ s = ∏_{p ≡ 2 (3)} (1 - χ(p)² p^{-2s})⁻¹`
(as the sum of a completely multiplicative series) and `Dfun χ s = (1 - χ(3) 3^{-s})⁻¹`; `Cfun χ`
and `Dfun χ` are analytic and non-zero on `Re s > 1/2`. For the principal character,
`Fser 1 s = Floe s · Pfun M s` with a finite product `Pfun M` (`Fser_one`).
-/

namespace ArithmeticRigidity.PartII.Eis.Prachar

open Complex Filter Topology DirichletCharacter LSeries

/-! ### The character modulo `3` -/

/-- The non-trivial character modulo `3`, with integer values. -/
def chi3Z : MulChar (ZMod 3) ℤ where
  toFun a := match a with
    | 0 => 0
    | 1 => 1
    | 2 => -1
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' := by decide

/-- The non-trivial Dirichlet character modulo `3`. -/
noncomputable def chi3 : DirichletCharacter ℂ 3 := chi3Z.ringHomComp (Int.castRingHom ℂ)

theorem chi3_natCast (n : ℕ) :
    chi3 (n : ZMod 3) = if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0 := by
  have h : (n : ZMod 3) = ((n % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod n 3).symm
  rw [h]
  have h3 : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  simp only [chi3, MulChar.ringHomComp_apply]
  interval_cases n % 3 <;> simp [chi3Z]

/-- `χ χ₃`, as a character modulo `3M`. -/
noncomputable def psi {M : ℕ} (χ : DirichletCharacter ℂ M) : DirichletCharacter ℂ (M * 3) :=
  changeLevel (dvd_mul_right M 3) χ * changeLevel (dvd_mul_left 3 M) chi3

theorem psi_natCast {M : ℕ} (χ : DirichletCharacter ℂ M) (n : ℕ) :
    psi χ (n : ZMod (M * 3)) = χ (n : ZMod M) * chi3 (n : ZMod 3) := by
  by_cases hn : n.Coprime (M * 3)
  · have hc : IsCoprime (n : ℤ) ((M * 3 : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hn
    have h1 := changeLevel_eq_cast_of_dvd' χ (dvd_mul_right M 3) hc
    have h2 := changeLevel_eq_cast_of_dvd' chi3 (dvd_mul_left 3 M) hc
    simp only [Int.cast_natCast] at h1 h2
    rw [psi, MulChar.mul_apply, h1, h2]
  · rw [MulChar.map_nonunit _ (fun h => hn ((ZMod.isUnit_iff_coprime _ _).mp h))]
    have : ¬ n.Coprime M ∨ ¬ n.Coprime 3 := by
      by_contra h
      push Not at h
      exact hn (Nat.Coprime.mul_right h.1 h.2)
    rcases this with h | h
    · rw [MulChar.map_nonunit _ (fun h' => h ((ZMod.isUnit_iff_coprime _ _).mp h')), zero_mul]
    · rw [MulChar.map_nonunit chi3 (fun h' => h ((ZMod.isUnit_iff_coprime _ _).mp h')), mul_zero]

/-! ### The series -/

/-- `∑ loe n · χ n · n^{-s}`. -/
noncomputable def Fser {M : ℕ} (χ : DirichletCharacter ℂ M) (s : ℂ) : ℂ :=
  LSeries (fun n => loe n * χ n) s

/-- `∑ loe n · n^{-s}`. -/
noncomputable def Floe (s : ℂ) : ℂ := LSeries (fun n => loe n) s

theorem Fser_eq_tsum {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : s ≠ 0) :
    Fser χ s = ∑' n, loe n * dirichletSummandHom χ hs n := by
  unfold Fser LSeries
  refine tsum_congr fun n => ?_
  rw [LSeries.term_of_ne_zero' hs]
  simp only [dirichletSummandHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, cpow_neg]
  rw [div_eq_mul_inv, mul_assoc]

theorem Floe_eq_tsum {s : ℂ} (hs : s ≠ 0) :
    Floe s = ∑' n, loe n * riemannZetaSummandHom hs n := by
  unfold Floe LSeries
  refine tsum_congr fun n => ?_
  rw [LSeries.term_of_ne_zero' hs]
  simp only [riemannZetaSummandHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, cpow_neg]
  rw [div_eq_mul_inv]

/-! ### The factor at the inert primes -/

/-- The completely multiplicative function `n ↦ χ(n)² n^{-2s}` on the integers all of whose
prime factors are `≡ 2 (mod 3)`, and `0` elsewhere. -/
noncomputable def cHom {M : ℕ} (χ : DirichletCharacter ℂ M) (s : ℂ) : ℕ →*₀ ℂ where
  toFun n := if n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p % 3 = 2 then
    (χ (n : ZMod M)) ^ 2 * (n : ℂ) ^ (-(2 * s)) else 0
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    have hiff : (∀ p ∈ (m * n).primeFactors, p % 3 = 2) ↔
        (∀ p ∈ m.primeFactors, p % 3 = 2) ∧ ∀ p ∈ n.primeFactors, p % 3 = 2 := by
      rw [Nat.primeFactors_mul hm hn]
      simp only [Finset.mem_union]
      exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
        fun h p hp => hp.elim (h.1 p) (h.2 p)⟩
    by_cases h1 : ∀ p ∈ m.primeFactors, p % 3 = 2 <;>
      by_cases h2 : ∀ p ∈ n.primeFactors, p % 3 = 2
    · rw [ite_eq_left ⟨hmn, hiff.mpr ⟨h1, h2⟩⟩, ite_eq_left ⟨hm, h1⟩, ite_eq_left ⟨hn, h2⟩]
      rw [Nat.cast_mul, Nat.cast_mul, map_mul, natCast_mul_cpow]
      ring
    · rw [ite_eq_right (fun h => h2 (hiff.mp h.2).2),
        ite_eq_right (c := n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p % 3 = 2) (fun h => h2 h.2), mul_zero]
    · rw [ite_eq_right (fun h => h1 (hiff.mp h.2).1),
        ite_eq_right (c := m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p % 3 = 2) (fun h => h1 h.2), zero_mul]
    · rw [ite_eq_right (fun h => h2 (hiff.mp h.2).2),
        ite_eq_right (c := n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p % 3 = 2) (fun h => h2 h.2), mul_zero]

theorem cHom_apply {M : ℕ} (χ : DirichletCharacter ℂ M) (s : ℂ) (n : ℕ) :
    cHom χ s n = if n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p % 3 = 2 then
      (χ (n : ZMod M)) ^ 2 * (n : ℂ) ^ (-(2 * s)) else 0 := rfl

theorem cHom_prime {M : ℕ} (χ : DirichletCharacter ℂ M) (s : ℂ) {p : ℕ} (hp : p.Prime) :
    cHom χ s p = if p % 3 = 2 then (χ (p : ZMod M) * (p : ℂ) ^ (-s)) ^ 2 else 0 := by
  rw [cHom_apply, hp.primeFactors]
  have e : (p : ℂ) ^ (-(2 * s)) = ((p : ℂ) ^ (-s)) ^ 2 := by
    rw [← Complex.cpow_mul_nat]; congr 1; push_cast; ring
  by_cases h : p % 3 = 2
  · rw [ite_eq_left ⟨hp.ne_zero, by simpa using h⟩, ite_eq_left h, e]; ring
  · rw [ite_eq_right (fun h' => h (by simpa using h'.2)), ite_eq_right h]

theorem norm_cHom_le {M : ℕ} (χ : DirichletCharacter ℂ M) (s : ℂ) (n : ℕ) :
    ‖cHom χ s n‖ ≤ ‖(n : ℂ) ^ (-(2 * s))‖ := by
  rw [cHom_apply]
  split_ifs
  · rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (χ.norm_le_one _))
  · simp

theorem summable_cHom {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable (fun n => ‖cHom χ s n‖) := by
  have h2 : 1 < (2 * s).re := by simp; linarith
  refine (summable_riemannZetaSummand h2).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  simpa [riemannZetaSummandHom] using norm_cHom_le χ s n

/-- `∏_{p ≡ 2 (3)} (1 - χ(p)² p^{-2s})⁻¹`, as a sum. -/
noncomputable def Cfun {M : ℕ} (χ : DirichletCharacter ℂ M) (s : ℂ) : ℂ := ∑' n, cHom χ s n

theorem Cfun_ne_zero {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 / 2 < s.re) :
    Cfun χ s ≠ 0 := by
  unfold Cfun
  rw [← EulerProduct.exp_tsum_primes_log_eq_tsum (summable_cHom χ hs)]
  exact Complex.exp_ne_zero _

theorem Cfun_eq_LSeries {M : ℕ} (χ : DirichletCharacter ℂ M) (s : ℂ) :
    Cfun χ s = LSeries (fun n => cHom χ 0 n) (2 * s) := by
  unfold Cfun LSeries
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, cHom_apply, cHom_apply]
  split_ifs
  · simp [cpow_neg, div_eq_mul_inv]
  · simp

theorem Cfun_analyticAt {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 / 2 < s.re) :
    AnalyticAt ℂ (Cfun χ) s := by
  have hab : abscissaOfAbsConv (fun n => cHom χ 0 n) ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => ?_⟩
    simpa using norm_cHom_le χ 0 n
  have h2 : abscissaOfAbsConv (fun n => cHom χ 0 n) < ((2 * s).re : EReal) := by
    refine lt_of_le_of_lt hab ?_
    have : (1 : ℝ) < (2 * s).re := by simp; linarith
    exact_mod_cast this
  have h1 : AnalyticAt ℂ (LSeries (fun n => cHom χ 0 n)) (2 * s) :=
    LSeries_analyticOnNhd _ _ h2
  have h3 : AnalyticAt ℂ (fun z : ℂ => 2 * z) s := analyticAt_const.mul analyticAt_id
  have := h1.comp (f := fun z : ℂ => 2 * z) h3
  refine this.congr (Eventually.of_forall fun z => ?_)
  simp [Cfun_eq_LSeries]

/-! ### The factor at `3` -/

/-- `(1 - χ(3) 3^{-s})⁻¹`. -/
noncomputable def Dfun {M : ℕ} (χ : DirichletCharacter ℂ M) (s : ℂ) : ℂ :=
  (1 - χ ((3 : ℕ) : ZMod M) * ((3 : ℕ) : ℂ) ^ (-s))⁻¹

theorem norm_natCast_cpow_neg_lt_one {p : ℕ} (hp : 1 < p) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_natCast_cpow_of_pos (by omega)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp) (by simpa using hs)

theorem Dfun_den_ne_zero {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 0 < s.re) :
    1 - χ ((3 : ℕ) : ZMod M) * ((3 : ℕ) : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : ‖χ ((3 : ℕ) : ZMod M) * ((3 : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    calc ‖χ ((3 : ℕ) : ZMod M)‖ * ‖((3 : ℕ) : ℂ) ^ (-s)‖ ≤ 1 * ‖((3 : ℕ) : ℂ) ^ (-s)‖ :=
          mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact norm_natCast_cpow_neg_lt_one (by norm_num) hs
  rw [← sub_eq_zero.mp h, norm_one] at h1
  exact lt_irrefl _ h1

theorem Dfun_ne_zero {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 0 < s.re) :
    Dfun χ s ≠ 0 := inv_ne_zero (Dfun_den_ne_zero χ hs)

theorem analyticAt_natCast_cpow_neg {p : ℕ} (hp : p ≠ 0) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => (p : ℂ) ^ (-z)) s :=
  analyticAt_const.cpow analyticAt_id.neg (Complex.natCast_mem_slitPlane.mpr hp)

theorem Dfun_analyticAt {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (Dfun χ) s :=
  (analyticAt_const.sub (analyticAt_const.mul (analyticAt_natCast_cpow_neg (by norm_num) s))).inv
    (Dfun_den_ne_zero χ hs)

/-! ### The square of the series -/

theorem Fser_sq {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    Fser χ s ^ 2 = LFunction χ s * LFunction (psi χ) s * Cfun χ s * Dfun χ s := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_one_lt_re hs
  rw [Fser_eq_tsum χ hs0, LFunction_eq_LSeries χ hs, LFunction_eq_LSeries (psi χ) hs,
    ← tsum_dirichletSummand χ hs, ← tsum_dirichletSummand (psi χ) hs]
  refine loe_sq_identity _ _ (cHom χ s) (summable_dirichletSummand χ hs)
    (summable_dirichletSummand (psi χ) hs) (summable_cHom χ (by linarith)) ?_ ?_
  · intro p _
    simp only [dirichletSummandHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
    rw [psi_natCast, chi3_natCast]
    split_ifs <;> ring
  · intro p hp
    simp only [dirichletSummandHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
    exact cHom_prime χ s hp

/-! ### Convergence and analyticity on `Re s > 1` -/

theorem norm_loe_mul_le {M : ℕ} (χ : DirichletCharacter ℂ M) (n : ℕ) :
    ‖loe n * χ (n : ZMod M)‖ ≤ 1 := by
  rw [norm_mul]
  simpa using mul_le_mul (norm_loe_le n) (χ.norm_le_one _) (norm_nonneg _) zero_le_one

theorem Fser_summable {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => loe n * χ (n : ZMod M)) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => norm_loe_mul_le χ n) hs

theorem Fser_analyticAt {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    AnalyticAt ℂ (Fser χ) s := by
  have hab : abscissaOfAbsConv (fun n => loe n * χ (n : ZMod M)) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => norm_loe_mul_le χ n⟩
  exact LSeries_analyticOnNhd _ _ (lt_of_le_of_lt hab (by exact_mod_cast hs))

theorem Floe_eq_Fser (s : ℂ) : Floe s = Fser (1 : DirichletCharacter ℂ 1) s := by
  unfold Floe Fser
  refine LSeries_congr (fun {n} _ => ?_) s
  rw [MulChar.one_apply (isUnit_of_subsingleton _), mul_one]

theorem Floe_analyticAt {s : ℂ} (hs : 1 < s.re) : AnalyticAt ℂ Floe s := by
  have : Floe = Fser (1 : DirichletCharacter ℂ 1) := funext Floe_eq_Fser
  rw [this]
  exact Fser_analyticAt _ hs

/-! ### The principal character -/

/-- The finite product of the inverse Euler factors of `loe` at the primes dividing `M`. -/
noncomputable def Pfun (M : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ M.primeFactors, (if p % 3 = 2 then 1 - ((p : ℂ) ^ (-s)) ^ 2 else 1 - (p : ℂ) ^ (-s))

theorem one_sub_ne_zero_of_norm_lt_one {x : ℂ} (hx : ‖x‖ < 1) : 1 - x ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hx
  exact lt_irrefl _ hx

/-- The norms prime to `M`: `∑_{(n, M) = 1} loe n · n^{-s} = (∑ loe n · n^{-s}) · Pfun M s`. -/
theorem Fser_one (M : ℕ) [NeZero M] {s : ℂ} (hs : 1 < s.re) :
    Fser (1 : DirichletCharacter ℂ M) s = Floe s * Pfun M s := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_one_lt_re hs
  rw [Fser_eq_tsum _ hs0, Floe_eq_tsum hs0]
  have h1 := tendsto_loe_euler _ (summable_dirichletSummand (1 : DirichletCharacter ℂ M) hs)
  have h2 := (tendsto_loe_euler _ (summable_riemannZetaSummand hs)).mul_const (Pfun M s)
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_gt_atTop M] with n hn
  have hP : Pfun M s = ∏ p ∈ Nat.primesBelow n, (if p ∣ M then
      (if p % 3 = 2 then 1 - ((p : ℂ) ^ (-s)) ^ 2 else 1 - (p : ℂ) ^ (-s)) else 1) := by
    rw [← Finset.prod_filter]
    unfold Pfun
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_primesBelow]
    constructor
    · rintro ⟨hp, hd, h0⟩
      exact ⟨⟨lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd) hn, hp⟩, hd⟩
    · rintro ⟨⟨_, hp⟩, hd⟩
      exact ⟨hp, hd, NeZero.ne M⟩
  rw [hP, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' := (Nat.mem_primesBelow.mp hp).2
  have hx : ‖(p : ℂ) ^ (-s)‖ < 1 := norm_natCast_cpow_neg_lt_one hp'.one_lt (by linarith)
  have hx2 : ‖((p : ℂ) ^ (-s)) ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx two_ne_zero
  simp only [dirichletSummandHom, riemannZetaSummandHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
  by_cases hd : p ∣ M
  · have h0 : (1 : DirichletCharacter ℂ M) (p : ZMod M) = 0 :=
      MulChar.map_nonunit _ (fun h =>
        (Nat.Prime.coprime_iff_not_dvd hp').mp ((ZMod.isUnit_iff_coprime _ _).mp h) hd)
    rw [h0, ite_eq_left hd]
    split_ifs
    · rw [inv_mul_cancel₀ (one_sub_ne_zero_of_norm_lt_one hx2)]; simp
    · rw [inv_mul_cancel₀ (one_sub_ne_zero_of_norm_lt_one hx)]; simp
  · have h1 : (1 : DirichletCharacter ℂ M) (p : ZMod M) = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr
        ((Nat.Prime.coprime_iff_not_dvd hp').mpr hd))
    rw [h1, ite_eq_right hd, mul_one, one_mul]

theorem Pfun_analyticAt (M : ℕ) (s : ℂ) : AnalyticAt ℂ (Pfun M) s := by
  unfold Pfun
  have : (fun s : ℂ => ∏ p ∈ M.primeFactors,
      (if p % 3 = 2 then 1 - ((p : ℂ) ^ (-s)) ^ 2 else 1 - (p : ℂ) ^ (-s))) =
      ∏ p ∈ M.primeFactors, fun s : ℂ =>
        (if p % 3 = 2 then 1 - ((p : ℂ) ^ (-s)) ^ 2 else 1 - (p : ℂ) ^ (-s)) := by
    ext z; rw [Finset.prod_apply]
  rw [this]
  refine Finset.analyticAt_prod _ fun p hp => ?_
  have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
  split_ifs
  · exact analyticAt_const.sub ((analyticAt_natCast_cpow_neg hp0 s).pow 2)
  · exact analyticAt_const.sub (analyticAt_natCast_cpow_neg hp0 s)

end ArithmeticRigidity.PartII.Eis.Prachar
