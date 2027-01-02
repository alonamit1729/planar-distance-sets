import ArithmeticRigidity.PartII.Eis.LemmaRLattice

/-!
# Part II, Section 5 for `ℤ[ω]`: Lemma R from the fundamental lemma of the sieve

Port of the sieve part of `PartII/LemmaRProof.lean` to the Eisenstein integers.
-/

open Finset MeasureTheory

namespace ArithmeticRigidity.PartII.Eis.LemmaRProof

open ArithmeticRigidity ArithmeticRigidity.PartII
open ArithmeticRigidity.PartII.Eis.RedProof (dualTri u1 u2 ip_coord mem_dualTri_iff_coord
  mem_dualTri_iff)
open ArithmeticRigidity.PartII.LemmaRProof (primesIn primorialBelow gMul FundamentalLemma J
  BesselDecay JTrivial J_norm_le MertensProduct gQ sieve_range)

open _root_.Classical Eis.FibreSums

noncomputable section

/-- The density of `ℤ[ω]` times `π`: `2π/√3`, the number of Eisenstein integers per unit area
of a disc of area `π`. -/
def dens : ℝ := 2 * Real.pi / Real.sqrt 3

theorem dens_pos : 0 < dens := by unfold dens; positivity

theorem one_le_dens : 1 ≤ dens := by
  unfold dens
  have := Real.pi_gt_three
  have := sqrt3_lt_two
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem dens_eq : dens = 2 / Real.sqrt 3 * Real.pi := by unfold dens; ring


theorem one_sub_gQ_mem {Q : Finset ℕ} {p : ℕ} (hp : p ∈ Q) :
    1 - gQ Q p = (1 - 1 / (p : ℝ)) ^ 2 := by
  have : gQ Q p = 2 / (p : ℝ) - 1 / (p : ℝ) ^ 2 := by unfold gQ; split_ifs; rfl
  rw [this]; ring

theorem one_sub_gQ_not_mem {Q : Finset ℕ} {p : ℕ} (hp : p ∉ Q) : 1 - gQ Q p = 1 := by
  simp [gQ, hp]

theorem one_sub_inv_prime {p : ℕ} (hp : 2 ≤ p) :
    1 / 2 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h3 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  have h4 : 0 < 1 / (p : ℝ) := by positivity
  constructor <;> linarith

theorem gQ_bounds (Q : Finset ℕ) (p : ℕ) (hp : p.Prime) : 0 ≤ gQ Q p ∧ gQ Q p < 1 := by
  by_cases h : p ∈ Q
  · have h1 := one_sub_gQ_mem h
    obtain ⟨h2, h3⟩ := one_sub_inv_prime hp.two_le
    constructor <;> nlinarith
  · simp [gQ, h]

theorem prod_gQ {Q S : Finset ℕ} (hsub : Q ⊆ S) : ∏ p ∈ S, (1 - gQ Q p) = VQ Q := by
  rw [← Finset.prod_subset hsub (fun p _ hp => one_sub_gQ_not_mem hp)]
  exact Finset.prod_congr rfl fun p hp => one_sub_gQ_mem hp

theorem Q_sub_primesIn {Q : Finset ℕ} {w z : ℝ} (hw : w ≤ 2)
    (hQ : ∀ p ∈ Q, IsSplit p ∧ (p : ℝ) < z) : Q ⊆ primesIn w z := by
  intro p hp
  obtain ⟨hs, hz⟩ := hQ p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hs.1.two_le
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hs.1, by linarith, hz⟩
  have : p < ⌈z⌉₊ := Nat.lt_ceil.mpr hz
  omega

/-- The dimension condition with `κ = 2` for `g = gQ Q`, from Mertens' product formula. -/
theorem dim_cond {K : ℝ}
    (hM : ∀ w z : ℝ, 2 ≤ w → w < z →
      ∏ p ∈ primesIn w z, (1 - 1 / (p : ℝ))⁻¹ ≤ Real.log z / Real.log w * (1 + K / Real.log w))
    (Q : Finset ℕ) (w z : ℝ) (hw : 2 ≤ w) (hwz : w < z) :
    ∏ p ∈ primesIn w z, (1 - gQ Q p)⁻¹
      ≤ (Real.log z / Real.log w) ^ (2 : ℝ)
        * (1 + (2 * K + K ^ 2 / Real.log 2) / Real.log w) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlw : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) hw
  have hlw0 : 0 < Real.log w := by linarith
  have h1 : ∏ p ∈ primesIn w z, (1 - gQ Q p)⁻¹
      ≤ ∏ p ∈ primesIn w z, ((1 - 1 / (p : ℝ))⁻¹) ^ 2 := by
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · have hpp := (Finset.mem_filter.mp hp).2.1
      exact inv_nonneg.mpr (by have := (gQ_bounds Q p hpp).2; linarith)
    · have hpp := (Finset.mem_filter.mp hp).2.1
      obtain ⟨h2, h3⟩ := one_sub_inv_prime hpp.two_le
      by_cases h : p ∈ Q
      · rw [one_sub_gQ_mem h, inv_pow]
      · rw [one_sub_gQ_not_mem h, inv_one]
        have : 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := (one_le_inv₀ (by linarith)).mpr h3
        nlinarith
  rw [Finset.prod_pow] at h1
  have h0 : 0 ≤ ∏ p ∈ primesIn w z, (1 - 1 / (p : ℝ))⁻¹ :=
    Finset.prod_nonneg fun p hp => by
      have hpp := (Finset.mem_filter.mp hp).2.1
      obtain ⟨h2, h3⟩ := one_sub_inv_prime hpp.two_le
      exact inv_nonneg.mpr (by linarith)
  have h2 := pow_le_pow_left₀ h0 (hM w z hw hwz) 2
  refine (h1.trans h2).trans ?_
  rw [Real.rpow_two, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h3 : K ^ 2 / Real.log w ≤ K ^ 2 / Real.log 2 :=
    div_le_div_of_nonneg_left (sq_nonneg K) hl2 hlw
  have h4 : (1 + K / Real.log w) ^ 2 = 1 + (2 * K + K ^ 2 / Real.log w) / Real.log w := by
    field_simp; ring
  rw [h4]
  have := div_le_div_of_nonneg_right
    (show 2 * K + K ^ 2 / Real.log w ≤ 2 * K + K ^ 2 / Real.log 2 by linarith) hlw0.le
  linarith

/-- `V_𝒬 ≥ c/(log D)²` for `z ≤ D`, from Mertens' product formula. -/
theorem VQ_lower {K : ℝ} (hK : 0 ≤ K)
    (hM : ∀ w z : ℝ, 2 ≤ w → w < z →
      ∏ p ∈ primesIn w z, (1 - 1 / (p : ℝ))⁻¹ ≤ Real.log z / Real.log w * (1 + K / Real.log w))
    {Q : Finset ℕ} {z D : ℝ} (hQ : ∀ p ∈ Q, IsSplit p ∧ (p : ℝ) < z) (hzD : z ≤ D)
    (hD : 2 < D) :
    (Real.log 2 / (1 + K / Real.log 2)) ^ 2 / (Real.log D) ^ 2 ≤ VQ Q := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlD : Real.log 2 < Real.log D := Real.log_lt_log (by norm_num) hD
  have hsub : Q ⊆ primesIn 2 D :=
    Q_sub_primesIn le_rfl (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.trans_le hzD⟩)
  have hfac : ∀ p ∈ primesIn 2 D, 1 / 2 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := fun p hp =>
    one_sub_inv_prime (Finset.mem_filter.mp hp).2.1.two_le
  have h1 : ∏ p ∈ primesIn 2 D, (1 - 1 / (p : ℝ)) ^ 2 ≤ VQ Q := by
    unfold VQ
    rw [← Finset.prod_sdiff hsub]
    have hQnn : 0 ≤ ∏ p ∈ Q, (1 - 1 / (p : ℝ)) ^ 2 := Finset.prod_nonneg fun _ _ => sq_nonneg _
    have hle : ∏ p ∈ primesIn 2 D \ Q, (1 - 1 / (p : ℝ)) ^ 2 ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) (fun p hp => by
        obtain ⟨h2, h3⟩ := hfac p (Finset.mem_sdiff.mp hp).1
        nlinarith)
    nlinarith
  have hpos : 0 < ∏ p ∈ primesIn 2 D, (1 - 1 / (p : ℝ)) := Finset.prod_pos fun p hp => by
    have := (hfac p hp).1; linarith
  have h2 := hM 2 D le_rfl hD
  rw [Finset.prod_inv_distrib] at h2
  set B := Real.log D / Real.log 2 * (1 + K / Real.log 2) with hB
  have hBpos : 0 < B :=
    mul_pos (div_pos (by linarith) hl2) (add_pos_of_pos_of_nonneg one_pos (div_nonneg hK hl2.le))
  have h3 : B⁻¹ ≤ ∏ p ∈ primesIn 2 D, (1 - 1 / (p : ℝ)) := by
    rw [inv_le_comm₀ hBpos hpos]; exact h2
  have h4 : (Real.log 2 / (1 + K / Real.log 2)) / Real.log D = B⁻¹ := by
    have : 0 < 1 + K / Real.log 2 := add_pos_of_pos_of_nonneg one_pos (div_nonneg hK hl2.le)
    have hlD0 : 0 < Real.log D := by linarith
    rw [hB]; field_simp
  rw [Finset.prod_pow] at h1
  refine le_trans ?_ h1
  rw [← div_pow, h4]
  exact pow_le_pow_left₀ (inv_nonneg.mpr hBpos.le) h3 2

/-- `∑_{0 < N(y) ≤ Y} ρ_𝒬(y) ≤ ∑_{d ∣ P_𝒬} λ_d^+ #{0 < N(y) ≤ Y : d ∣ N(y)}`. -/
theorem sum_rho_le (lamP lamM : ℕ → ℝ) (h1 : lamP 1 = 1 ∧ lamM 1 = 1) (Q : Finset ℕ)
    (hs : ∀ n : ℕ, 1 < n → n ∣ ∏ p ∈ Q, p →
      ∑ d ∈ n.divisors, lamM d ≤ 0 ∧ 0 ≤ ∑ d ∈ n.divisors, lamP d)
    (hQ : ∀ p ∈ Q, p.Prime) (Y : ℝ) :
    ∑ᶠ y ∈ triBall Y, rho Q y
      ≤ ∑ d ∈ (∏ p ∈ Q, p).divisors,
          lamP d * (((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ) := by
  have hP : 0 < ∏ p ∈ Q, p := Finset.prod_pos fun p hp => (hQ p hp).pos
  rw [finsum_mem_eq_finite_toFinset_sum _ (triBall_fin Y)]
  have step : ∀ y ∈ (triBall_fin Y).toFinset, rho Q y ≤
      ∑ d ∈ (∏ p ∈ Q, p).divisors, if d ∣ natNorm y then lamP d else 0 := by
    intro y hy
    obtain ⟨hyL, hy0, -⟩ := (Set.Finite.mem_toFinset _).mp hy
    have hpos : 0 < natNorm y := by
      have : (0 : ℝ) < natNorm y := by rw [natNorm_eq hyL]; exact hy0
      exact_mod_cast this
    refine (rho_sandwich lamP lamM h1 Q hs hQ y hpos).2.trans (le_of_eq ?_)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, ne_eq, Nat.gcd_eq_zero_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨⟨h2, hP.ne'⟩, h1⟩
    · rintro ⟨⟨h2, -⟩, h1⟩; exact ⟨⟨h1, h2⟩, fun h => hP.ne' h.2⟩
  refine (Finset.sum_le_sum step).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-- `∑_{d ∣ P(z)} λ_d g(d) = ∑_{d ∣ P_𝒬} λ_d g(d)`, because `g` vanishes at the primes outside
`𝒬`. -/
theorem sum_gQ (lam : ℕ → ℝ) {Q : Finset ℕ} {z : ℝ} (hQ : ∀ p ∈ Q, IsSplit p ∧ (p : ℝ) < z) :
    ∑ d ∈ (primorialBelow z).divisors, lam d * gMul (gQ Q) d
      = ∑ d ∈ (∏ p ∈ Q, p).divisors, lam d * gMul (gQ Q) d := by
  have hprime : ∀ p ∈ primesIn 0 z, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hPz : primorialBelow z ≠ 0 := (Finset.prod_pos fun p hp => (hprime p hp).pos).ne'
  have hsq : Squarefree (primorialBelow z) := by
    have := Nat.squarefree_prod_primeFactors (primorialBelow z)
    rwa [show (primorialBelow z).primeFactors = primesIn 0 z from
      Nat.primeFactors_prod hprime] at this
  have hdvd : (∏ p ∈ Q, p) ∣ primorialBelow z :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Q_sub_primesIn (by norm_num) hQ)
  symm
  refine Finset.sum_subset (Nat.divisors_subset_of_dvd hPz hdvd) fun d hd hd' => ?_
  have hd1 := (Nat.mem_divisors.mp hd).1
  have hdsq : Squarefree d := Squarefree.squarefree_of_dvd hd1 hsq
  have : ∃ p ∈ d.primeFactors, p ∉ Q := by
    by_contra hcon
    push Not at hcon
    apply hd'
    rw [Nat.mem_divisors]
    refine ⟨?_, (Finset.prod_pos fun p hp => (hQ p hp).1.1.pos).ne'⟩
    rw [← Nat.prod_primeFactors_of_squarefree hdsq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hcon
  obtain ⟨p, hp, hpQ⟩ := this
  have : gMul (gQ Q) d = 0 := Finset.prod_eq_zero hp (by simp [gQ, hpQ])
  rw [this, mul_zero]

set_option maxHeartbeats 1000000 in
/-- **Part (i) of Lemma R** from the fundamental lemma of the sieve, Mertens' product formula
and the count of the lattice points with `d ∣ N(y)`. The paper's argument: `ρ_𝒬 ≤ ϑ^+`,
`∑ ϑ^+ = π Y V^+ + O(Δ² √Y + Δ³)` (the paper has `O(Δ √Y)`; any power saving suffices),
`V^+ = (1 + O(e^{-s})) V_𝒬`, `V_𝒬 ≫ (log Y)^{-2}`, `s ≥ 1/(20γ)`. -/
theorem sieveUpperBound_of (hF : FundamentalLemma) (hM : MertensProduct)
    (hN : NormDivisorCount) : SieveUpperBound := by
  obtain ⟨CF, hF⟩ := hF 2 (by norm_num)
  obtain ⟨K, hK, hM⟩ := hM
  obtain ⟨CN0, hN⟩ := hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set CN := |CN0| + 1 with hCN
  have hCNpos : 0 < CN := by have := abs_nonneg CN0; linarith
  have hCN0 : CN0 ≤ CN := by have := le_abs_self CN0; linarith
  set K' := 2 * K + K ^ 2 / Real.log 2 with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set M := (1 + K' / Real.log 2) ^ 10 with hMdef
  have hM0 : 0 ≤ M := by positivity
  set c := (Real.log 2 / (1 + K / Real.log 2)) ^ 2 with hc
  have hcpos : 0 < c := by positivity
  refine ⟨|CF| * M + 1, fun γ hγ hγ' => ?_⟩
  set δ := Real.exp (-1 / (20 * γ)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  refine ⟨max ((3 : ℝ) ^ 10) ((4 * CN / (δ * c)) ^ 10), fun Y hY z hz hzY Q hQ => ?_⟩
  have hY3 : (3 : ℝ) ^ 10 ≤ Y := (le_max_left _ _).trans hY
  have hYb : (4 * CN / (δ * c)) ^ 10 ≤ Y := (le_max_right _ _).trans hY
  have hY1 : 1 ≤ Y := by linarith [show (1 : ℝ) ≤ 3 ^ 10 by norm_num]
  have hY0 : 0 < Y := by linarith
  set D := Y ^ (1 / 10 : ℝ) with hD
  have hD0 : 0 < D := Real.rpow_pos_of_pos hY0 _
  have hD10 : D ^ 10 = Y := by
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hD3 : 3 ≤ D := by
    by_contra h
    push Not at h
    have : D ^ 10 < 3 ^ 10 := pow_lt_pow_left₀ h hD0.le (by norm_num)
    linarith
  have hDb : 4 * CN / (δ * c) ≤ D := by
    by_contra h
    push Not at h
    have : D ^ 10 < (4 * CN / (δ * c)) ^ 10 := pow_lt_pow_left₀ h hD0.le (by norm_num)
    linarith
  have hsqrt : Real.sqrt Y = D ^ 5 := by
    rw [← hD10, show D ^ 10 = (D ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hzD : z ≤ D := hzY.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))
  have hlz : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) hz
  have hlz0 : 0 < Real.log z := by linarith
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (hQ p hp).1.1
  obtain ⟨lamP, lamM, h1P, h1M, hbd, hsupp, hsign, hmain⟩ := hF D (by linarith)
  -- the fundamental lemma for `g`
  have hfl := (hmain (gQ Q) K' hK'0 (gQ_bounds Q)
    (fun w z' hw hwz _ => dim_cond hM Q w z' hw hwz) z hz (sieve_range hY1 hγ' hz hzY)).1
  rw [sum_gQ lamP hQ, prod_gQ (Q_sub_primesIn (by norm_num) hQ)] at hfl
  have hV := VQ_nonneg Q
  have hexp : Real.exp (-(Real.log D / Real.log z)) ≤ δ := by
    rw [hδ]
    apply Real.exp_le_exp.mpr
    have h1 : Real.log D = 1 / 10 * Real.log Y := Real.log_rpow hY0 _
    have h2 : Real.log z ≤ 2 * γ * Real.log Y := by
      rw [← Real.log_rpow hY0]; exact Real.log_le_log (by linarith) hzY
    have h3 : 1 / (20 * γ) ≤ Real.log D / Real.log z := by
      rw [le_div_iff₀ hlz0, h1]
      calc 1 / (20 * γ) * Real.log z ≤ 1 / (20 * γ) * (2 * γ * Real.log Y) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 1 / 10 * Real.log Y := by field_simp; ring
    have : -1 / (20 * γ) = -(1 / (20 * γ)) := by ring
    rw [this]; linarith
  have hMle : (1 + K' / Real.log z) ^ 10 ≤ M :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg hK'0 hlz0.le)) (by
      have := div_le_div_of_nonneg_left hK'0 hl2 hlz; linarith) 10
  set Sg := ∑ d ∈ (∏ p ∈ Q, p).divisors, lamP d * gMul (gQ Q) d with hSg
  have hSgle : Sg ≤ VQ Q * (1 + |CF| * M * δ) := by
    have h1 := (abs_le.mp hfl).2
    have h2 : CF * Real.exp (-(Real.log D / Real.log z)) * (1 + K' / Real.log z) ^ 10 * VQ Q
        ≤ |CF| * δ * M * VQ Q := by
      refine mul_le_mul_of_nonneg_right ?_ hV
      refine mul_le_mul ?_ hMle (pow_nonneg (add_nonneg zero_le_one (div_nonneg hK'0 hlz0.le)) _)
        (mul_nonneg (abs_nonneg _) hδ0.le)
      exact mul_le_mul (le_abs_self _) hexp (Real.exp_pos _).le (abs_nonneg _)
    linarith
  -- counting
  have hPQD : (∏ p ∈ Q, p) ∣ primorialBelow D :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Q_sub_primesIn (by norm_num)
      (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.trans_le hzD⟩))
  have hcount := sum_rho_le lamP lamM ⟨h1P, h1M⟩ Q
    (fun n hn hd => hsign n hn (hd.trans hPQD)) hQp Y
  set E := CN * (D ^ 5 * D + D ^ 2) with hE
  have hE0 : 0 ≤ E := by positivity
  have hPF : (∏ p ∈ Q, p).primeFactors = Q := Nat.primeFactors_prod hQp
  have hsqP : Squarefree (∏ p ∈ Q, p) := by
    have := Nat.squarefree_prod_primeFactors (∏ p ∈ Q, p)
    rwa [hPF] at this
  have hterm : ∀ d ∈ (∏ p ∈ Q, p).divisors,
      lamP d * (((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ)
        ≤ dens * Y * (lamP d * gMul (gQ Q) d) + (if (d : ℝ) < D then E else 0) := by
    intro d hd
    by_cases hdD : (d : ℝ) < D
    · rw [if_pos hdD]
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hmemQ : ∀ p : ℕ, p.Prime → p ∣ d → p ∈ Q := fun p hp hpd => by
        rw [← hPF]
        exact Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hdvd, (Nat.mem_divisors.mp hd).2⟩
      have hcnt := hN Y hY1 d (Squarefree.squarefree_of_dvd hdvd hsqP)
        (fun p hp hpd => (hQ p (hmemQ p hp hpd)).1.2)
      have hgm : gMul (gQ Q) d = ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2) :=
        Finset.prod_congr rfl fun p hp => by
          have := hmemQ p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
          simp [gQ, this]
      rw [hgm]
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      have hbound : |(((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ)
          - dens * Y * ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)| ≤ E := by
        refine hcnt.trans ?_
        rw [hsqrt, hE]
        have h1 : D ^ 5 * d + (d : ℝ) ^ 2 ≤ D ^ 5 * D + D ^ 2 := by
          have := mul_le_mul_of_nonneg_left hdD.le (show 0 ≤ D ^ 5 by positivity)
          nlinarith
        have h2 : 0 ≤ D ^ 5 * d + (d : ℝ) ^ 2 := by positivity
        exact (mul_le_mul_of_nonneg_right hCN0 h2).trans
          (mul_le_mul_of_nonneg_left h1 hCNpos.le)
      have hl := (hbd d).1
      have h3 := abs_le.mp ((abs_mul (lamP d) _).le.trans
        (mul_le_mul hl hbound (abs_nonneg _) zero_le_one))
      have := h3.2
      linarith
    · rw [if_neg hdD]
      have := (hsupp d (not_lt.mp hdD)).1
      rw [this]; simp
  have hsum : ∑ d ∈ (∏ p ∈ Q, p).divisors, (if (d : ℝ) < D then E else 0) ≤ 2 * D * E := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hE0
    have hsub : ((∏ p ∈ Q, p).divisors.filter fun d : ℕ => (d : ℝ) < D)
        ⊆ Finset.range ⌈D⌉₊ := by
      intro d hd
      exact Finset.mem_range.mpr (Nat.lt_ceil.mpr (Finset.mem_filter.mp hd).2)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range] at h1
    have h2 : ((⌈D⌉₊ : ℕ) : ℝ) < D + 1 := Nat.ceil_lt_add_one hD0.le
    have h3 : (((∏ p ∈ Q, p).divisors.filter fun d : ℕ => (d : ℝ) < D).card : ℝ) ≤ ⌈D⌉₊ := by
      exact_mod_cast h1
    linarith
  have htotal : ∑ᶠ y ∈ triBall Y, rho Q y ≤ dens * Y * Sg + 2 * D * E := by
    refine hcount.trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hVlow := VQ_lower hK hM hQ hzD (by linarith : (2 : ℝ) < D)
  have hlogD : Real.log D ≤ D := (Real.log_le_sub_one_of_pos hD0).trans (by linarith)
  have hlogD0 : 0 < Real.log D := Real.log_pos (by linarith)
  have hVlow' : c ≤ VQ Q * D ^ 2 := by
    have h1 : c ≤ VQ Q * (Real.log D) ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hVlow; exact hVlow
    have h2 : (Real.log D) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hlogD0.le hlogD 2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hV)
  have herr : 2 * D * E ≤ δ * VQ Q * Y := by
    have h1 : 4 * CN ≤ D * (δ * c) := by
      rwa [div_le_iff₀ (mul_pos hδ0 hcpos)] at hDb
    have h2 : 2 * D * E ≤ 4 * CN * D ^ 7 := by
      rw [hE]
      have h37 : D ^ 3 ≤ D ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have := mul_le_mul_of_nonneg_left h37 hCNpos.le
      have e : 2 * D * (CN * (D ^ 5 * D + D ^ 2)) = 2 * (CN * D ^ 7) + 2 * (CN * D ^ 3) := by ring
      rw [e]; linarith
    have h3 : 4 * CN * D ^ 7 ≤ δ * c * D ^ 8 := by
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ D ^ 7 by positivity)
      calc 4 * CN * D ^ 7 ≤ D * (δ * c) * D ^ 7 := this
        _ = δ * c * D ^ 8 := by ring
    have h4 : δ * c * D ^ 8 ≤ δ * (VQ Q * D ^ 2) * D ^ 8 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVlow' hδ0.le) (by positivity)
    calc 2 * D * E ≤ δ * (VQ Q * D ^ 2) * D ^ 8 := h2.trans (h3.trans h4)
      _ = δ * VQ Q * D ^ 10 := by ring
      _ = δ * VQ Q * Y := by rw [hD10]
  have hpi : 1 ≤ dens := one_le_dens
  have h0 : 0 ≤ δ * VQ Q * Y := mul_nonneg (mul_nonneg hδ0.le hV) hY0.le
  calc ∑ᶠ y ∈ triBall Y, rho Q y ≤ dens * Y * Sg + 2 * D * E := htotal
    _ ≤ dens * Y * (VQ Q * (1 + |CF| * M * δ)) + δ * VQ Q * Y :=
        add_le_add (mul_le_mul_of_nonneg_left hSgle (mul_nonneg dens_pos.le hY0.le)) herr
    _ ≤ dens * (1 + (|CF| * M + 1) * δ) * VQ Q * Y := by
        have : δ * VQ Q * Y ≤ dens * (δ * VQ Q * Y) := by nlinarith
        linarith

/-! ## The remainder of the sieve, and the case of large denominators -/

/-- `ϑ(y) = ∑_{d ∣ gcd(N(y), P_𝒬)} λ_d`. -/
def theta (lam : ℕ → ℝ) (Q : Finset ℕ) (y : ℂ) : ℝ :=
  ∑ d ∈ (∏ p ∈ Q, p).divisors, if d ∣ natNorm y then lam d else 0

theorem theta_sandwich (lamP lamM : ℕ → ℝ) (h1 : lamP 1 = 1 ∧ lamM 1 = 1) (Q : Finset ℕ)
    (hs : ∀ n : ℕ, 1 < n → n ∣ ∏ p ∈ Q, p →
      ∑ d ∈ n.divisors, lamM d ≤ 0 ∧ 0 ≤ ∑ d ∈ n.divisors, lamP d)
    (hQ : ∀ p ∈ Q, p.Prime) {Y : ℝ} {y : ℂ} (hy : y ∈ ballFin Y) :
    theta lamM Q y ≤ rho Q y ∧ rho Q y ≤ theta lamP Q y := by
  have hP : 0 < ∏ p ∈ Q, p := Finset.prod_pos fun p hp => (hQ p hp).pos
  obtain ⟨hyL, hy0, -⟩ := (Set.Finite.mem_toFinset _).mp hy
  have hpos : 0 < natNorm y := by
    have : (0 : ℝ) < natNorm y := by rw [natNorm_eq hyL]; exact hy0
    exact_mod_cast this
  have key : ∀ lam : ℕ → ℝ,
      theta lam Q y = ∑ d ∈ (Nat.gcd (natNorm y) (∏ p ∈ Q, p)).divisors, lam d := by
    intro lam
    unfold theta
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, ne_eq, Nat.gcd_eq_zero_iff]
    constructor
    · rintro ⟨⟨h2, -⟩, h1⟩; exact ⟨⟨h1, h2⟩, fun h => hP.ne' h.2⟩
    · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨⟨h2, hP.ne'⟩, h1⟩
  rw [key, key]
  exact rho_sandwich lamP lamM h1 Q hs hQ y hpos

theorem sum_theta (lam : ℕ → ℝ) (Q : Finset ℕ) (Y : ℝ) :
    ∑ y ∈ ballFin Y, theta lam Q y = ∑ d ∈ (∏ p ∈ Q, p).divisors,
      lam d * (((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ) := by
  unfold theta
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem sum_theta_e (lam : ℕ → ℝ) (Q : Finset ℕ) (Y : ℝ) (φ : ℂ) :
    ∑ y ∈ ballFin Y, (theta lam Q y : ℂ) * e (ip φ y)
      = ∑ d ∈ (∏ p ∈ Q, p).divisors, (lam d : ℂ) *
          ∑ y ∈ (ballFin Y).filter (fun y => d ∣ natNorm y), e (ip φ y) := by
  unfold theta
  simp only [Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- `∑_{d ∣ P_𝒬} λ_d #{0 < N(y) ≤ Y : d ∣ N(y)} = π Y ∑_d λ_d g(d) + O(Δ⁷)`, `Y = Δ^{10}`, for
weights `|λ_d| ≤ 1` supported on `d < Δ`. -/
theorem weighted_count {CN : ℝ} (hCN : 0 ≤ CN)
    (hN : ∀ Y : ℝ, 1 ≤ Y → ∀ d : ℕ, Squarefree d → (∀ p : ℕ, p.Prime → p ∣ d → p % 3 = 1) →
      |(((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ)
          - dens * Y * ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)|
        ≤ CN * (Real.sqrt Y * d + (d : ℝ) ^ 2))
    {Y D : ℝ} (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) (hD10 : D ^ 10 = Y) {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, IsSplit p) (lam : ℕ → ℝ) (hbd : ∀ d, |lam d| ≤ 1)
    (hsupp : ∀ d : ℕ, D ≤ d → lam d = 0) :
    |∑ d ∈ (∏ p ∈ Q, p).divisors,
          lam d * (((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ)
        - dens * Y * ∑ d ∈ (∏ p ∈ Q, p).divisors, lam d * gMul (gQ Q) d|
      ≤ 4 * CN * D ^ 7 := by
  have hD0 : 0 < D := by linarith
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (hQ p hp).1
  have hsqrt : Real.sqrt Y = D ^ 5 := by
    rw [← hD10, show D ^ 10 = (D ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  set E := CN * (D ^ 5 * D + D ^ 2) with hE
  have hE0 : 0 ≤ E := by positivity
  have hPF : (∏ p ∈ Q, p).primeFactors = Q := Nat.primeFactors_prod hQp
  have hsqP : Squarefree (∏ p ∈ Q, p) := by
    have := Nat.squarefree_prod_primeFactors (∏ p ∈ Q, p)
    rwa [hPF] at this
  have hterm : ∀ d ∈ (∏ p ∈ Q, p).divisors,
      |lam d * (((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ)
        - dens * Y * (lam d * gMul (gQ Q) d)| ≤ (if (d : ℝ) < D then E else 0) := by
    intro d hd
    by_cases hdD : (d : ℝ) < D
    · rw [if_pos hdD]
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hmemQ : ∀ p : ℕ, p.Prime → p ∣ d → p ∈ Q := fun p hp hpd => by
        rw [← hPF]
        exact Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hdvd, (Nat.mem_divisors.mp hd).2⟩
      have hcnt := hN Y hY1 d (Squarefree.squarefree_of_dvd hdvd hsqP)
        (fun p hp hpd => (hQ p (hmemQ p hp hpd)).2)
      have hgm : gMul (gQ Q) d = ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2) :=
        Finset.prod_congr rfl fun p hp => by
          have := hmemQ p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
          simp [gQ, this]
      rw [hgm]
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      have hbound : |(((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ)
          - dens * Y * ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)| ≤ E := by
        refine hcnt.trans ?_
        rw [hsqrt, hE]
        have h1 : D ^ 5 * d + (d : ℝ) ^ 2 ≤ D ^ 5 * D + D ^ 2 := by
          have := mul_le_mul_of_nonneg_left hdD.le (show 0 ≤ D ^ 5 by positivity)
          nlinarith
        exact mul_le_mul_of_nonneg_left h1 hCN
      have h3 := (abs_mul (lam d) _).le.trans
        (mul_le_mul (hbd d) hbound (abs_nonneg _) zero_le_one)
      rw [one_mul] at h3
      refine le_trans (le_of_eq ?_) h3
      congr 1; ring
    · rw [if_neg hdD, hsupp d (not_lt.mp hdD)]; simp
  have hsum : ∑ d ∈ (∏ p ∈ Q, p).divisors, (if (d : ℝ) < D then E else 0) ≤ 2 * D * E := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hE0
    have hsub : ((∏ p ∈ Q, p).divisors.filter fun d : ℕ => (d : ℝ) < D)
        ⊆ Finset.range ⌈D⌉₊ := by
      intro d hd
      exact Finset.mem_range.mpr (Nat.lt_ceil.mpr (Finset.mem_filter.mp hd).2)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range] at h1
    have h2 : ((⌈D⌉₊ : ℕ) : ℝ) < D + 1 := Nat.ceil_lt_add_one hD0.le
    have h3 : (((∏ p ∈ Q, p).divisors.filter fun d : ℕ => (d : ℝ) < D).card : ℝ) ≤ ⌈D⌉₊ := by
      exact_mod_cast h1
    linarith
  have h2 : 2 * D * E ≤ 4 * CN * D ^ 7 := by
    rw [hE]
    have h37 : D ^ 3 ≤ D ^ 7 := pow_le_pow_right₀ hD1 (by norm_num)
    have := mul_le_mul_of_nonneg_left h37 hCN
    have e : 2 * D * (CN * (D ^ 5 * D + D ^ 2)) = 2 * (CN * D ^ 7) + 2 * (CN * D ^ 3) := by ring
    rw [e]; linarith
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans (hsum.trans h2)

set_option maxHeartbeats 1000000 in
/-- **The sieve weights and their remainder** (`ds:eq:Vpm`, `ds:eq:thetasum`): for `Y ≥ Y₀(γ)`
the weights `λ^±` of the fundamental lemma of level `Δ = Y^{1/10}` satisfy
`ϑ^- ≤ ρ_𝒬 ≤ ϑ^+` on the disc and `∑_{0 < N(y) ≤ Y} (ϑ^+ - ϑ^-)(y) ≤ C e^{-1/(20γ)} V_𝒬 Y`. -/
theorem sieve_remainder (hF : FundamentalLemma) (hM : MertensProduct) (hN : NormDivisorCount) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 560 → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ z : ℝ, 2 ≤ z → z ≤ Y ^ (2 * γ) →
      ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p ∧ (p : ℝ) < z) → ∃ lamP lamM : ℕ → ℝ,
        (∀ d, |lamP d| ≤ 1) ∧ (∀ d : ℕ, Y ^ (1 / 10 : ℝ) ≤ d → lamP d = 0) ∧
        (∀ y ∈ ballFin Y, theta lamM Q y ≤ rho Q y ∧ rho Q y ≤ theta lamP Q y) ∧
        ∑ y ∈ ballFin Y, (theta lamP Q y - theta lamM Q y)
          ≤ C * Real.exp (-1 / (20 * γ)) * VQ Q * Y := by
  obtain ⟨CF, hF⟩ := hF 2 (by norm_num)
  obtain ⟨K, hK, hM⟩ := hM
  obtain ⟨CN0, hN⟩ := hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set CN := |CN0| + 1 with hCN
  have hCNpos : 0 < CN := by have := abs_nonneg CN0; linarith
  have hCN0 : CN0 ≤ CN := by have := le_abs_self CN0; linarith
  have hN' : ∀ Y : ℝ, 1 ≤ Y → ∀ d : ℕ, Squarefree d →
      (∀ p : ℕ, p.Prime → p ∣ d → p % 3 = 1) →
      |(((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ)
          - dens * Y * ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)|
        ≤ CN * (Real.sqrt Y * d + (d : ℝ) ^ 2) := fun Y hY d hd hp =>
    (hN Y hY d hd hp).trans (mul_le_mul_of_nonneg_right hCN0
      (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)))
  set K' := 2 * K + K ^ 2 / Real.log 2 with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set M := (1 + K' / Real.log 2) ^ 10 with hMdef
  have hM0 : 0 ≤ M := by positivity
  set c := (Real.log 2 / (1 + K / Real.log 2)) ^ 2 with hc
  have hcpos : 0 < c := by positivity
  have hpi := dens_pos
  refine ⟨2 * dens * |CF| * M + 2, by positivity, fun γ hγ hγ' => ?_⟩
  set δ := Real.exp (-1 / (20 * γ)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  refine ⟨max ((3 : ℝ) ^ 10) ((4 * CN / (δ * c)) ^ 10), fun Y hY z hz hzY Q hQ => ?_⟩
  have hY3 : (3 : ℝ) ^ 10 ≤ Y := (le_max_left _ _).trans hY
  have hYb : (4 * CN / (δ * c)) ^ 10 ≤ Y := (le_max_right _ _).trans hY
  have hY1 : 1 ≤ Y := by linarith [show (1 : ℝ) ≤ 3 ^ 10 by norm_num]
  have hY0 : 0 < Y := by linarith
  set D := Y ^ (1 / 10 : ℝ) with hD
  have hD0 : 0 < D := Real.rpow_pos_of_pos hY0 _
  have hD10 : D ^ 10 = Y := by
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hD3 : 3 ≤ D := by
    by_contra h
    push Not at h
    have : D ^ 10 < 3 ^ 10 := pow_lt_pow_left₀ h hD0.le (by norm_num)
    linarith
  have hDb : 4 * CN / (δ * c) ≤ D := by
    by_contra h
    push Not at h
    have : D ^ 10 < (4 * CN / (δ * c)) ^ 10 := pow_lt_pow_left₀ h hD0.le (by norm_num)
    linarith
  have hzD : z ≤ D := hzY.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))
  have hlz : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) hz
  have hlz0 : 0 < Real.log z := by linarith
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (hQ p hp).1.1
  have hQs : ∀ p ∈ Q, IsSplit p := fun p hp => (hQ p hp).1
  obtain ⟨lamP, lamM, h1P, h1M, hbd, hsupp, hsign, hmain⟩ := hF D (by linarith)
  have hfl := hmain (gQ Q) K' hK'0 (gQ_bounds Q)
    (fun w z' hw hwz _ => dim_cond hM Q w z' hw hwz) z hz (sieve_range hY1 hγ' hz hzY)
  rw [sum_gQ lamP hQ, sum_gQ lamM hQ, prod_gQ (Q_sub_primesIn (by norm_num) hQ)] at hfl
  have hV := VQ_nonneg Q
  have hexp : Real.exp (-(Real.log D / Real.log z)) ≤ δ := by
    rw [hδ]
    apply Real.exp_le_exp.mpr
    have h1 : Real.log D = 1 / 10 * Real.log Y := Real.log_rpow hY0 _
    have h2 : Real.log z ≤ 2 * γ * Real.log Y := by
      rw [← Real.log_rpow hY0]; exact Real.log_le_log (by linarith) hzY
    have h3 : 1 / (20 * γ) ≤ Real.log D / Real.log z := by
      rw [le_div_iff₀ hlz0, h1]
      calc 1 / (20 * γ) * Real.log z ≤ 1 / (20 * γ) * (2 * γ * Real.log Y) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 1 / 10 * Real.log Y := by field_simp; ring
    have : -1 / (20 * γ) = -(1 / (20 * γ)) := by ring
    rw [this]; linarith
  have hMle : (1 + K' / Real.log z) ^ 10 ≤ M :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg hK'0 hlz0.le)) (by
      have := div_le_div_of_nonneg_left hK'0 hl2 hlz; linarith) 10
  have hbnd : CF * Real.exp (-(Real.log D / Real.log z)) * (1 + K' / Real.log z) ^ 10 * VQ Q
      ≤ |CF| * δ * M * VQ Q := by
    refine mul_le_mul_of_nonneg_right ?_ hV
    refine mul_le_mul ?_ hMle (pow_nonneg (add_nonneg zero_le_one (div_nonneg hK'0 hlz0.le)) _)
      (mul_nonneg (abs_nonneg _) hδ0.le)
    exact mul_le_mul (le_abs_self _) hexp (Real.exp_pos _).le (abs_nonneg _)
  set SgP := ∑ d ∈ (∏ p ∈ Q, p).divisors, lamP d * gMul (gQ Q) d with hSgP
  set SgM := ∑ d ∈ (∏ p ∈ Q, p).divisors, lamM d * gMul (gQ Q) d with hSgM
  have hSg : SgP - SgM ≤ 2 * (|CF| * δ * M * VQ Q) := by
    have h1 := (abs_le.mp hfl.1).2
    have h2 := (abs_le.mp hfl.2).1
    linarith
  have hD1 : 1 ≤ D := by linarith
  have hcP := abs_le.mp (weighted_count hCNpos.le hN' hY1 hD1 hD10 hQs lamP
    (fun d => (hbd d).1) (fun d hd => (hsupp d hd).1))
  have hcM := abs_le.mp (weighted_count hCNpos.le hN' hY1 hD1 hD10 hQs lamM
    (fun d => (hbd d).2) (fun d hd => (hsupp d hd).2))
  have hVlow := VQ_lower hK hM hQ hzD (by linarith : (2 : ℝ) < D)
  have hlogD : Real.log D ≤ D := (Real.log_le_sub_one_of_pos hD0).trans (by linarith)
  have hlogD0 : 0 < Real.log D := Real.log_pos (by linarith)
  have hVlow' : c ≤ VQ Q * D ^ 2 := by
    have h1 : c ≤ VQ Q * (Real.log D) ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hVlow; exact hVlow
    have h2 : (Real.log D) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hlogD0.le hlogD 2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hV)
  have herr : 4 * CN * D ^ 7 ≤ δ * VQ Q * Y := by
    have h1 : 4 * CN ≤ D * (δ * c) := by
      rwa [div_le_iff₀ (mul_pos hδ0 hcpos)] at hDb
    have h3 : 4 * CN * D ^ 7 ≤ δ * c * D ^ 8 := by
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ D ^ 7 by positivity)
      calc 4 * CN * D ^ 7 ≤ D * (δ * c) * D ^ 7 := this
        _ = δ * c * D ^ 8 := by ring
    have h4 : δ * c * D ^ 8 ≤ δ * (VQ Q * D ^ 2) * D ^ 8 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVlow' hδ0.le) (by positivity)
    calc 4 * CN * D ^ 7 ≤ δ * (VQ Q * D ^ 2) * D ^ 8 := h3.trans h4
      _ = δ * VQ Q * D ^ 10 := by ring
      _ = δ * VQ Q * Y := by rw [hD10]
  have hPQD : (∏ p ∈ Q, p) ∣ primorialBelow D :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Q_sub_primesIn (by norm_num)
      (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.trans_le hzD⟩))
  refine ⟨lamP, lamM, fun d => (hbd d).1, fun d hd => (hsupp d hd).1,
    fun y hy => theta_sandwich lamP lamM ⟨h1P, h1M⟩ Q
      (fun n hn hd => hsign n hn (hd.trans hPQD)) hQp hy, ?_⟩
  rw [Finset.sum_sub_distrib, sum_theta, sum_theta]
  have hfin : dens * Y * (SgP - SgM) ≤ dens * Y * (2 * (|CF| * δ * M * VQ Q)) :=
    mul_le_mul_of_nonneg_left hSg (mul_nonneg hpi.le hY0.le)
  have h1 := hcP.2
  have h2 := hcM.1
  nlinarith

/-- Mertens' theorem for the split primes, in product form:
`∏_{p < z, p ≡ 1 (3)} (1 - 1/p)² ≥ c/log z` for `z ≥ 2` (the paper: "by Mertens' theorem
`V_𝒬 ≥ ∏_{p < z, p ≡ 1 (3)} (1 - 1/p)² ≫ 1/log z`"). It follows from the upper bound
`∑_{p ≤ x, p ≡ 1 (3)} 1/p ≤ ½ log log x + C` (`HRProof.MertensOneModThree`), see
`mertensSplitProduct_of` below. -/
def MertensSplitProduct : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ, 2 ≤ z →
    c / Real.log z ≤ ∏ p ∈ splitBelow z, (1 - 1 / (p : ℝ)) ^ 2

theorem log_one_sub_ge {t : ℝ} (h1 : t ≤ 1 / 2) :
    -t - 2 * t ^ 2 ≤ Real.log (1 - t) := by
  have hpos : 0 < 1 - t := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hpos)
  rw [← sub_nonneg]
  have : 1 - (1 - t)⁻¹ - (-t - 2 * t ^ 2) = t ^ 2 * (1 - 2 * t) / (1 - t) := by
    field_simp; ring
  rw [this]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hpos.le

/-- `MertensSplitProduct` from Mertens' theorem for the primes `≡ 1 (mod 3)` (upper bound),
the classical hypothesis `HRProof.MertensOneModThree` of `ReductionProofs.lean`. -/
theorem mertensSplitProduct_of (h : HRProof.MertensOneModThree) : MertensSplitProduct := by
  obtain ⟨C, hC⟩ := h
  refine ⟨Real.exp (-2 * C - 4), Real.exp_pos _, fun z hz => ?_⟩
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hmem : ∀ p ∈ splitBelow z, IsSplit p ∧ (p : ℝ) < z := fun p hp =>
    (Finset.mem_filter.mp hp).2
  have hfac : ∀ p ∈ splitBelow z,
      Real.exp (-2 * (1 / (p : ℝ)) - 4 * ((p : ℝ) ^ 2)⁻¹) ≤ (1 - 1 / (p : ℝ)) ^ 2 := by
    intro p hp
    obtain ⟨h2, h3⟩ := one_sub_inv_prime (hmem p hp).1.1.two_le
    have ht0 : 0 ≤ 1 / (p : ℝ) := by positivity
    have hlog := log_one_sub_ge (t := 1 / (p : ℝ)) (by linarith)
    have hpos : 0 < (1 - 1 / (p : ℝ)) ^ 2 := by positivity
    rw [← Real.exp_log hpos, Real.log_pow]
    apply Real.exp_le_exp.mpr
    have e1 : ((p : ℝ) ^ 2)⁻¹ = (1 / (p : ℝ)) ^ 2 := by rw [one_div, inv_pow]
    rw [e1]
    push_cast
    linarith
  have hprod := Finset.prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) hfac
  rw [← Real.exp_sum] at hprod
  refine le_trans ?_ hprod
  have h1 : ∑ p ∈ splitBelow z, 1 / (p : ℝ) ≤ 1 / 2 * Real.log (Real.log z) + C := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (hC z hz)
    intro p hp
    obtain ⟨hs, hpz⟩ := hmem p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor hpz.le⟩, hs.1, hs.2⟩
  have h2 : ∑ p ∈ splitBelow z, ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
    have hsub : splitBelow z ⊆ Finset.Ioc 1 (⌈z⌉₊ + 1) := by
      intro p hp
      have h5 := (hmem p hp).1.1.two_le
      have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) ?_
    have := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 1) (n := ⌈z⌉₊ + 1) one_ne_zero (by omega)
    have hinv : (0 : ℝ) ≤ ((⌈z⌉₊ + 1 : ℕ) : ℝ)⁻¹ := by positivity
    simp only [Nat.cast_one, inv_one] at this
    linarith
  have hsum : -2 * C - 4 - Real.log (Real.log z)
      ≤ ∑ p ∈ splitBelow z, (-2 * (1 / (p : ℝ)) - 4 * ((p : ℝ) ^ 2)⁻¹) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  calc Real.exp (-2 * C - 4) / Real.log z
      = Real.exp (-2 * C - 4 - Real.log (Real.log z)) := by
        conv_rhs => rw [Real.exp_sub, Real.exp_log hlz]
    _ ≤ _ := Real.exp_le_exp.mpr hsum

/-- **Sums of type I** (`ds:eq:typeI` with `N(q) > (log Y)³`): for coefficients `|λ_d| ≤ 1`
supported on `d < Δ = Y^{1/10}`, a set `𝒬` of split primes, and `φ = a/q + β` as in
`ds:eq:dirichlet` with `N(q) > (log Y)³`,
`|∑_{d ∣ P_𝒬} λ_d ∑_{0 < N(y) ≤ Y, d ∣ N(y)} e(⟨φ, y⟩)| ≤ C Y/(log Y)²`.
In the paper the inner sum is `∑_{α ∈ A(d)} ε_α T_α(φ)` and the left side is at most
`∑_{N(α) < Δ²} |T_α(φ)| ≪ Y log Y/N(q) + Y^{3/4}`. No sieve enters. Not proved here. -/
def TypeIBound : Prop :=
  ∃ C Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ lam : ℕ → ℝ, (∀ d, |lam d| ≤ 1) →
    (∀ d : ℕ, Y ^ (1 / 10 : ℝ) ≤ d → lam d = 0) →
    ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p) → ∀ φ a q : ℂ, Approx Y φ a q →
      Real.log Y ^ 3 < N q →
      ‖∑ d ∈ (∏ p ∈ Q, p).divisors, (lam d : ℂ) *
          ∑ y ∈ (ballFin Y).filter (fun y => d ∣ natNorm y), e (ip φ y)‖
        ≤ C * (Y / Real.log Y ^ 2)

set_option maxHeartbeats 1000000 in
/-- **The case of large denominators** (`ds:eq:rhoT`, `ds:eq:caseI`) from the fundamental
lemma, Mertens' theorem and the bound for the sums of type I. -/
theorem largeDenominatorBound_of (hF : FundamentalLemma) (hM : MertensProduct)
    (hMs : MertensSplitProduct) (hT : TypeIBound) : LargeDenominatorBound := by
  obtain ⟨CR, hCR0, hR⟩ := sieve_remainder hF hM (normDivisorCount_of localNormCount)
  obtain ⟨c, hc, hMs⟩ := hMs
  obtain ⟨CT, YT, hT⟩ := hT
  refine ⟨CR + |CT|, fun γ hγ hγ' => ?_⟩
  obtain ⟨YR, hR⟩ := hR γ hγ hγ'
  set δ := Real.exp (-1 / (20 * γ)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  refine ⟨max (max YR YT) (max 3 (Real.exp (1 / (c * δ)))),
    fun Y hY z hz hzY Q hQ φ a q hap hbig => ?_⟩
  have hYR : YR ≤ Y := ((le_max_left _ _).trans (le_max_left _ _)).trans hY
  have hYT : YT ≤ Y := ((le_max_right _ _).trans (le_max_left _ _)).trans hY
  have hY3 : 3 ≤ Y := ((le_max_left _ _).trans (le_max_right _ _)).trans hY
  have hYe : Real.exp (1 / (c * δ)) ≤ Y := ((le_max_right _ _).trans (le_max_right _ _)).trans hY
  have hY0 : 0 < Y := by linarith
  have hlogY : 1 / (c * δ) ≤ Real.log Y := by
    rw [← Real.log_exp (1 / (c * δ))]; exact Real.log_le_log (Real.exp_pos _) hYe
  have hlogY0 : 0 < Real.log Y := Real.log_pos (by linarith)
  obtain ⟨lamP, lamM, hbd, hsupp, hsand, hrem⟩ := hR Y hYR z hz hzY Q hQ
  have hV := VQ_nonneg Q
  have hVlow : c / Real.log Y ≤ VQ Q := by
    have hsub : Q ⊆ splitBelow z := by
      intro p hp
      obtain ⟨hs, hz'⟩ := hQ p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hs, hz'⟩
      have : p < ⌈z⌉₊ := Nat.lt_ceil.mpr hz'
      omega
    have h1 : ∏ p ∈ splitBelow z, (1 - 1 / (p : ℝ)) ^ 2 ≤ VQ Q := by
      unfold VQ
      rw [← Finset.prod_sdiff hsub]
      have hQnn : 0 ≤ ∏ p ∈ Q, (1 - 1 / (p : ℝ)) ^ 2 := Finset.prod_nonneg fun _ _ => sq_nonneg _
      have hle : ∏ p ∈ splitBelow z \ Q, (1 - 1 / (p : ℝ)) ^ 2 ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) (fun p hp => by
          have hs := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1
          obtain ⟨h2, h3⟩ := one_sub_inv_prime hs.1.two_le
          nlinarith)
      nlinarith
    have hzY' : z ≤ Y := hzY.trans (by
      calc Y ^ (2 * γ) ≤ Y ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = Y := Real.rpow_one Y)
    have hlz : 0 < Real.log z := Real.log_pos (by linarith)
    have h2 : c / Real.log Y ≤ c / Real.log z :=
      div_le_div_of_nonneg_left hc.le hlz (Real.log_le_log (by linarith) hzY')
    exact h2.trans ((hMs z hz).trans h1)
  rw [finsum_mem_eq_finite_toFinset_sum _ (triBall_fin Y)]
  change ‖∑ y ∈ ballFin Y, (rho Q y : ℂ) * e (ip φ y)‖ ≤ _
  have hsplit : ∑ y ∈ ballFin Y, (rho Q y : ℂ) * e (ip φ y)
      = ∑ y ∈ ballFin Y, (theta lamP Q y : ℂ) * e (ip φ y)
        - ∑ y ∈ ballFin Y, ((theta lamP Q y - rho Q y : ℝ) : ℂ) * e (ip φ y) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    push_cast; ring
  have h2 : ‖∑ y ∈ ballFin Y, ((theta lamP Q y - rho Q y : ℝ) : ℂ) * e (ip φ y)‖
      ≤ CR * δ * VQ Q * Y := by
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun y hy => ?_) hrem)
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [(hsand y hy).2])]
    linarith [(hsand y hy).1]
  have h1 : ‖∑ y ∈ ballFin Y, (theta lamP Q y : ℂ) * e (ip φ y)‖ ≤ |CT| * δ * VQ Q * Y := by
    rw [sum_theta_e]
    refine (hT Y hYT lamP hbd hsupp Q (fun p hp => (hQ p hp).1) φ a q hap hbig).trans ?_
    have hkey : Y / Real.log Y ^ 2 ≤ δ * VQ Q * Y := by
      have ha : 1 / Real.log Y ≤ δ * c := by
        rw [div_le_iff₀ hlogY0]
        have := (div_le_iff₀ (mul_pos hc hδ0)).mp hlogY
        linarith
      have hb : 1 / Real.log Y ^ 2 ≤ δ * VQ Q := by
        calc 1 / Real.log Y ^ 2 = (1 / Real.log Y) * (1 / Real.log Y) := by ring
          _ ≤ (δ * c) * (1 / Real.log Y) :=
              mul_le_mul_of_nonneg_right ha (one_div_pos.mpr hlogY0).le
          _ = δ * (c / Real.log Y) := by ring
          _ ≤ δ * VQ Q := mul_le_mul_of_nonneg_left hVlow hδ0.le
      calc Y / Real.log Y ^ 2 = (1 / Real.log Y ^ 2) * Y := by ring
        _ ≤ δ * VQ Q * Y := mul_le_mul_of_nonneg_right hb hY0.le
    calc CT * (Y / Real.log Y ^ 2) ≤ |CT| * (Y / Real.log Y ^ 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self _)
            (div_nonneg hY0.le (sq_nonneg _))
      _ ≤ |CT| * (δ * VQ Q * Y) := mul_le_mul_of_nonneg_left hkey (abs_nonneg _)
      _ = |CT| * δ * VQ Q * Y := by ring
  rw [hsplit]
  calc ‖∑ y ∈ ballFin Y, (theta lamP Q y : ℂ) * e (ip φ y)
        - ∑ y ∈ ballFin Y, ((theta lamP Q y - rho Q y : ℝ) : ℂ) * e (ip φ y)‖
      ≤ ‖∑ y ∈ ballFin Y, (theta lamP Q y : ℂ) * e (ip φ y)‖
        + ‖∑ y ∈ ballFin Y, ((theta lamP Q y - rho Q y : ℝ) : ℂ) * e (ip φ y)‖ := norm_sub_le _ _
    _ ≤ |CT| * δ * VQ Q * Y + CR * δ * VQ Q * Y := add_le_add h1 h2
    _ = (CR + |CT|) * δ * VQ Q * Y := by ring

/-! ## The case of small denominators: the sieve part

The primes of `𝒬` that divide `ℓ = N(q)` are not sieved (`𝒬₁`); the sieve is applied to
`𝒬' = 𝒬 ∖ 𝒬₁`. The paper treats `ρ_{𝒬₁}` through the residue classes `𝓡` modulo `ℓ`; here
`ρ_{𝒬₁}` is expanded by inclusion and exclusion over the subsets of `𝒬₁`, which gives the same
main term `V_{𝒬₁}` and an error `O(Δ⁷ ℓ³)`. -/

theorem prod_one_sub_eq (s : Finset ℕ) (x : ℕ → ℝ) :
    ∏ i ∈ s, (1 - x i) = ∑ t ∈ s.powerset, (-1) ^ t.card * ∏ i ∈ t, x i := by
  rw [Finset.prod_sub]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp

theorem prod_ite_dvd (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) (n : ℕ) :
    ∏ p ∈ t, (if p ∣ n then (1 : ℝ) else 0) = if (∏ p ∈ t, p) ∣ n then 1 else 0 := by
  by_cases h : ∀ p ∈ t, p ∣ n
  · rw [if_pos (Finset.prod_primes_dvd n (fun p hp => (ht p hp).prime) h)]
    exact Finset.prod_eq_one fun p hp => if_pos (h p hp)
  · push Not at h
    obtain ⟨p, hp, hpn⟩ := h
    rw [if_neg (fun hd => hpn ((Finset.dvd_prod_of_mem _ hp).trans hd))]
    exact Finset.prod_eq_zero hp (if_neg hpn)

/-- `ρ_𝒬(y) = ∑_{t ⊆ 𝒬} (-1)^{|t|} 1_{∏ t ∣ N(y)}`. -/
theorem rho_expand (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (y : ℂ) :
    rho Q y = ∑ t ∈ Q.powerset,
      (-1) ^ t.card * (if (∏ p ∈ t, p) ∣ natNorm y then (1 : ℝ) else 0) := by
  have h1 : rho Q y = ∏ p ∈ Q, (1 - (if p ∣ natNorm y then (1 : ℝ) else 0)) := by
    unfold rho
    by_cases h : ∀ p ∈ Q, ¬ p ∣ natNorm y
    · rw [if_pos h]
      exact (Finset.prod_eq_one fun p hp => by rw [if_neg (h p hp)]; ring).symm
    · rw [if_neg h]
      push Not at h
      obtain ⟨p, hp, hpn⟩ := h
      exact (Finset.prod_eq_zero hp (by rw [if_pos hpn]; ring)).symm
  rw [h1, prod_one_sub_eq]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [prod_ite_dvd t (fun p hp => hQ p (Finset.mem_powerset.mp ht hp))]

theorem rho_nonneg (Q : Finset ℕ) (y : ℂ) : 0 ≤ rho Q y := by
  unfold rho; split_ifs <;> norm_num

set_option maxHeartbeats 1000000 in
/-- `∑_y ρ_{𝒬₁}(y) ϑ_{λ,𝒬'}(y) = π Y V_{𝒬₁} ∑_{d ∣ P_{𝒬'}} λ_d g(d) + O(Δ⁷ ℓ³)`, for weights
`|λ_d| ≤ 1` supported on `d < Δ`, `Y = Δ^{10}`, when the products of the subsets of `𝒬₁` and
the number of these subsets are at most `ℓ`. -/
theorem weighted_count2 {CN : ℝ} (hCN : 0 ≤ CN)
    (hN : ∀ Y : ℝ, 1 ≤ Y → ∀ d : ℕ, Squarefree d → (∀ p : ℕ, p.Prime → p ∣ d → p % 3 = 1) →
      |(((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ)
          - dens * Y * ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)|
        ≤ CN * (Real.sqrt Y * d + (d : ℝ) ^ 2))
    {Y D ℓ : ℝ} (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) (hD10 : D ^ 10 = Y) (hℓ1 : 1 ≤ ℓ)
    {Q' Q₁ : Finset ℕ} (hQ' : ∀ p ∈ Q', IsSplit p) (hQ₁ : ∀ p ∈ Q₁, IsSplit p)
    (hdisj : Disjoint Q' Q₁) (hℓ : ∀ t ⊆ Q₁, ((∏ p ∈ t, p : ℕ) : ℝ) ≤ ℓ)
    (hcard : ((Q₁.powerset.card : ℕ) : ℝ) ≤ ℓ)
    (lam : ℕ → ℝ) (hbd : ∀ d, |lam d| ≤ 1) (hsupp : ∀ d : ℕ, D ≤ d → lam d = 0) :
    |∑ y ∈ ballFin Y, rho Q₁ y * theta lam Q' y
        - dens * Y * (VQ Q₁ * ∑ d ∈ (∏ p ∈ Q', p).divisors, lam d * gMul (gQ Q') d)|
      ≤ 4 * CN * D ^ 7 * ℓ ^ 3 := by
  have hD0 : 0 < D := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hQ'p : ∀ p ∈ Q', p.Prime := fun p hp => (hQ' p hp).1
  have hQ₁p : ∀ p ∈ Q₁, p.Prime := fun p hp => (hQ₁ p hp).1
  have hsqrt : Real.sqrt Y = D ^ 5 := by
    rw [← hD10, show D ^ 10 = (D ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hPF : (∏ p ∈ Q', p).primeFactors = Q' := Nat.primeFactors_prod hQ'p
  have hsqP : Squarefree (∏ p ∈ Q', p) := by
    have := Nat.squarefree_prod_primeFactors (∏ p ∈ Q', p)
    rwa [hPF] at this
  set E := CN * (D ^ 5 * (D * ℓ) + (D * ℓ) ^ 2) with hE
  have hE0 : 0 ≤ E := by positivity
  have hmemQ : ∀ d ∈ (∏ p ∈ Q', p).divisors, ∀ p : ℕ, p.Prime → p ∣ d → p ∈ Q' :=
    fun d hd p hp hpd => by
      rw [← hPF]
      exact Nat.mem_primeFactors.mpr
        ⟨hp, hpd.trans (Nat.mem_divisors.mp hd).1, (Nat.mem_divisors.mp hd).2⟩
  have hcop : ∀ d ∈ (∏ p ∈ Q', p).divisors, ∀ t ∈ Q₁.powerset,
      Nat.Coprime d (∏ p ∈ t, p) := by
    intro d hd t ht
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hpQ₁ := Finset.mem_powerset.mp ht hp
    have hpp := hQ₁p p hpQ₁
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpp]
    intro hpd
    exact Finset.disjoint_left.mp hdisj (hmemQ d hd p hpp hpd) hpQ₁
  have hstepa : ∑ y ∈ ballFin Y, rho Q₁ y * theta lam Q' y
      = ∑ d ∈ (∏ p ∈ Q', p).divisors, ∑ t ∈ Q₁.powerset, lam d * ((-1) ^ t.card *
          (((ballFin Y).filter fun y => (d * ∏ p ∈ t, p) ∣ natNorm y).card : ℝ)) := by
    have hpt : ∀ y ∈ ballFin Y, rho Q₁ y * theta lam Q' y
        = ∑ d ∈ (∏ p ∈ Q', p).divisors, ∑ t ∈ Q₁.powerset,
            (if (d * ∏ p ∈ t, p) ∣ natNorm y then lam d * (-1) ^ t.card else 0) := by
      intro y _
      rw [rho_expand Q₁ hQ₁p y]
      unfold theta
      rw [Finset.sum_mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun t ht => ?_
      have hc := hcop d hd t ht
      by_cases h1 : d ∣ natNorm y
      · by_cases h2 : (∏ p ∈ t, p) ∣ natNorm y
        · rw [if_pos h1, if_pos h2, if_pos (hc.mul_dvd_of_dvd_of_dvd h1 h2)]; ring
        · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 ((dvd_mul_left _ _).trans h))]; ring
      · rw [if_neg h1, if_neg (fun h => h1 ((dvd_mul_right _ _).trans h))]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hterm : ∀ d ∈ (∏ p ∈ Q', p).divisors, ∀ t ∈ Q₁.powerset,
      |lam d * ((-1) ^ t.card *
            (((ballFin Y).filter fun y => (d * ∏ p ∈ t, p) ∣ natNorm y).card : ℝ))
          - dens * Y * ((lam d * gMul (gQ Q') d) * ((-1) ^ t.card * ∏ p ∈ t, gQ Q₁ p))|
        ≤ (if (d : ℝ) < D then E else 0) := by
    intro d hd t ht
    by_cases hdD : (d : ℝ) < D
    · rw [if_pos hdD]
      have hdvd := (Nat.mem_divisors.mp hd).1
      have htQ := Finset.mem_powerset.mp ht
      have htp : ∀ p ∈ t, p.Prime := fun p hp => hQ₁p p (htQ hp)
      have hc := hcop d hd t ht
      have hsqd : Squarefree d := Squarefree.squarefree_of_dvd hdvd hsqP
      have hPFt : (∏ p ∈ t, p).primeFactors = t := Nat.primeFactors_prod htp
      have hsqt : Squarefree (∏ p ∈ t, p) := by
        have := Nat.squarefree_prod_primeFactors (∏ p ∈ t, p)
        rwa [hPFt] at this
      have hsq : Squarefree (d * ∏ p ∈ t, p) := (Nat.squarefree_mul hc).mpr ⟨hsqd, hsqt⟩
      have hsplit : ∀ p : ℕ, p.Prime → p ∣ d * ∏ p ∈ t, p → p % 3 = 1 := by
        intro p hp hpd
        rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
        · exact (hQ' p (hmemQ d hd p hp h)).2
        · have hmem : p ∈ (∏ p ∈ t, p).primeFactors := Nat.mem_primeFactors.mpr
            ⟨hp, h, (Finset.prod_pos fun q hq => (htp q hq).pos).ne'⟩
          rw [hPFt] at hmem
          exact (hQ₁ p (htQ hmem)).2
      have hcnt := hN Y hY1 _ hsq hsplit
      have hgm : ∏ p ∈ (d * ∏ p ∈ t, p).primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)
          = gMul (gQ Q') d * ∏ p ∈ t, gQ Q₁ p := by
        rw [hc.primeFactors_mul, Finset.prod_union hc.disjoint_primeFactors, hPFt]
        congr 1
        · unfold gMul
          exact (Finset.prod_congr rfl fun p hp => by
            have := hmemQ d hd p (Nat.prime_of_mem_primeFactors hp)
              (Nat.dvd_of_mem_primeFactors hp)
            simp [gQ, this]).symm
        · exact (Finset.prod_congr rfl fun p hp => by simp [gQ, htQ hp]).symm
      rw [hgm] at hcnt
      have h0 : (0 : ℝ) ≤ ((d * ∏ p ∈ t, p : ℕ) : ℝ) := Nat.cast_nonneg _
      have hdm : ((d * ∏ p ∈ t, p : ℕ) : ℝ) ≤ D * ℓ := by
        have h1 := hℓ t htQ
        rw [Nat.cast_mul]
        exact mul_le_mul hdD.le h1 (Nat.cast_nonneg _) hD0.le
      have hbound : |(((ballFin Y).filter fun y => (d * ∏ p ∈ t, p) ∣ natNorm y).card : ℝ)
          - dens * Y * (gMul (gQ Q') d * ∏ p ∈ t, gQ Q₁ p)| ≤ E := by
        refine hcnt.trans ?_
        rw [hsqrt, hE]
        have h1 : D ^ 5 * ((d * ∏ p ∈ t, p : ℕ) : ℝ) + ((d * ∏ p ∈ t, p : ℕ) : ℝ) ^ 2
            ≤ D ^ 5 * (D * ℓ) + (D * ℓ) ^ 2 := by
          have a1 := mul_le_mul_of_nonneg_left hdm (show 0 ≤ D ^ 5 by positivity)
          have a2 := pow_le_pow_left₀ h0 hdm 2
          linarith
        exact mul_le_mul_of_nonneg_left h1 hCN
      have habs : |lam d * (-1) ^ t.card| ≤ 1 := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]; exact hbd d
      have h3 := (abs_mul (lam d * (-1) ^ t.card) _).le.trans
        (mul_le_mul habs hbound (abs_nonneg _) zero_le_one)
      rw [one_mul] at h3
      refine le_trans (le_of_eq ?_) h3
      congr 1; ring
    · rw [if_neg hdD, hsupp d (not_lt.mp hdD)]; simp
  have hmainsum : ∑ d ∈ (∏ p ∈ Q', p).divisors, ∑ t ∈ Q₁.powerset,
        dens * Y * ((lam d * gMul (gQ Q') d) * ((-1) ^ t.card * ∏ p ∈ t, gQ Q₁ p))
      = dens * Y * (VQ Q₁ * ∑ d ∈ (∏ p ∈ Q', p).divisors, lam d * gMul (gQ Q') d) := by
    have hV : VQ Q₁ = ∑ t ∈ Q₁.powerset, (-1) ^ t.card * ∏ p ∈ t, gQ Q₁ p := by
      rw [← prod_gQ (Q := Q₁) (S := Q₁) (Finset.Subset.refl _), prod_one_sub_eq]
    calc ∑ d ∈ (∏ p ∈ Q', p).divisors, ∑ t ∈ Q₁.powerset,
          dens * Y * ((lam d * gMul (gQ Q') d) * ((-1) ^ t.card * ∏ p ∈ t, gQ Q₁ p))
        = dens * Y * ∑ d ∈ (∏ p ∈ Q', p).divisors, ∑ t ∈ Q₁.powerset,
            (lam d * gMul (gQ Q') d) * ((-1) ^ t.card * ∏ p ∈ t, gQ Q₁ p) := by
          simp only [Finset.mul_sum]
      _ = dens * Y * ((∑ d ∈ (∏ p ∈ Q', p).divisors, lam d * gMul (gQ Q') d)
            * ∑ t ∈ Q₁.powerset, (-1) ^ t.card * ∏ p ∈ t, gQ Q₁ p) := by
          rw [Finset.sum_mul_sum]
      _ = _ := by rw [hV]; ring
  have hsum : ∑ d ∈ (∏ p ∈ Q', p).divisors, (if (d : ℝ) < D then E else 0) ≤ 2 * D * E := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hE0
    have hsub : ((∏ p ∈ Q', p).divisors.filter fun d : ℕ => (d : ℝ) < D)
        ⊆ Finset.range ⌈D⌉₊ := by
      intro d hd
      exact Finset.mem_range.mpr (Nat.lt_ceil.mpr (Finset.mem_filter.mp hd).2)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range] at h1
    have h2 : ((⌈D⌉₊ : ℕ) : ℝ) < D + 1 := Nat.ceil_lt_add_one hD0.le
    have h3 : (((∏ p ∈ Q', p).divisors.filter fun d : ℕ => (d : ℝ) < D).card : ℝ) ≤ ⌈D⌉₊ := by
      exact_mod_cast h1
    linarith
  have hsumE : ∑ d ∈ (∏ p ∈ Q', p).divisors, ∑ _t ∈ Q₁.powerset,
      (if (d : ℝ) < D then E else 0) ≤ 2 * D * ℓ * E := by
    have h1 : ∀ d ∈ (∏ p ∈ Q', p).divisors, ∑ _t ∈ Q₁.powerset, (if (d : ℝ) < D then E else 0)
        = (Q₁.powerset.card : ℝ) * (if (d : ℝ) < D then E else 0) := fun d _ => by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have hnn : 0 ≤ ∑ d ∈ (∏ p ∈ Q', p).divisors, (if (d : ℝ) < D then E else 0) :=
      Finset.sum_nonneg fun d _ => by split_ifs <;> [exact hE0; exact le_rfl]
    calc (Q₁.powerset.card : ℝ) * ∑ d ∈ (∏ p ∈ Q', p).divisors, (if (d : ℝ) < D then E else 0)
        ≤ ℓ * (2 * D * E) := mul_le_mul hcard hsum hnn hℓ0.le
      _ = 2 * D * ℓ * E := by ring
  have key : (∑ d ∈ (∏ p ∈ Q', p).divisors, ∑ t ∈ Q₁.powerset, lam d * ((-1) ^ t.card *
          (((ballFin Y).filter fun y => (d * ∏ p ∈ t, p) ∣ natNorm y).card : ℝ)))
      - (∑ d ∈ (∏ p ∈ Q', p).divisors, ∑ t ∈ Q₁.powerset,
          dens * Y * ((lam d * gMul (gQ Q') d) * ((-1) ^ t.card * ∏ p ∈ t, gQ Q₁ p)))
      = ∑ d ∈ (∏ p ∈ Q', p).divisors, ∑ t ∈ Q₁.powerset, (lam d * ((-1) ^ t.card *
          (((ballFin Y).filter fun y => (d * ∏ p ∈ t, p) ∣ natNorm y).card : ℝ))
          - dens * Y * ((lam d * gMul (gQ Q') d) * ((-1) ^ t.card * ∏ p ∈ t, gQ Q₁ p))) := by
    simp only [Finset.sum_sub_distrib]
  rw [hstepa, ← hmainsum, key]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun d hd => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun t ht => hterm d hd t ht)).trans ?_
  refine hsumE.trans ?_
  rw [hE]
  have h37 : D ^ 3 ≤ D ^ 7 := pow_le_pow_right₀ hD1 (by norm_num)
  have hl23 : ℓ ^ 2 ≤ ℓ ^ 3 := pow_le_pow_right₀ hℓ1 (by norm_num)
  have e : 2 * D * ℓ * (CN * (D ^ 5 * (D * ℓ) + (D * ℓ) ^ 2))
      = 2 * (CN * (D ^ 7 * ℓ ^ 2)) + 2 * (CN * (D ^ 3 * ℓ ^ 3)) := by ring
  rw [e]
  have a1 : D ^ 7 * ℓ ^ 2 ≤ D ^ 7 * ℓ ^ 3 := mul_le_mul_of_nonneg_left hl23 (by positivity)
  have a2 : D ^ 3 * ℓ ^ 3 ≤ D ^ 7 * ℓ ^ 3 := mul_le_mul_of_nonneg_right h37 (by positivity)
  have b1 := mul_le_mul_of_nonneg_left a1 hCN
  have b2 := mul_le_mul_of_nonneg_left a2 hCN
  linarith

/-- **The case of small denominators without the sieve** (`ds:eq:classes`, `ds:eq:classmain`,
the complete sum `c_𝓡(a/q)`): for coefficients `|λ_d| ≤ 1` supported on `d < Δ = Y^{1/10}`, a
set `𝒬` of split primes and `φ = a/q + β` as in `ds:eq:dirichlet` with `ℓ = N(q) ≤ (log Y)³`,
with `𝒬₁ = {p ∈ 𝒬 : p ∣ ℓ}` and `𝒬' = 𝒬 ∖ 𝒬₁`,
`|∑_{0 < N(y) ≤ Y} ρ_{𝒬₁}(y) ϑ_{λ,𝒬'}(y) e(⟨φ, y⟩)| ≤
V_{𝒬₁} N(q)^{-1/2} |J(β, Y)| |∑_{d ∣ P_{𝒬'}} λ_d g(d)| + C Y^{49/50}`.
In the paper the left side is `∑_{ξ ∈ 𝓡} e(⟨a/q, ξ⟩) ∑_{y ≡ ξ (ℓ)} ϑ(y) e(⟨β, y⟩)`, each inner sum
is `J(β, Y) ℓ⁻² ∑_d λ_d g(d) + O(Δ(√Y + Y|β|)/ℓ + Δ²)`, `|𝓡|/ℓ² = V_{𝒬₁}` and
`|c_𝓡(a/q)|/|𝓡| ≤ N(q)^{-1/2}`. No sieve enters. Not proved here. -/
def SmallTypeI : Prop :=
  ∃ C Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ lam : ℕ → ℝ, (∀ d, |lam d| ≤ 1) →
    (∀ d : ℕ, Y ^ (1 / 10 : ℝ) ≤ d → lam d = 0) →
    ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p) → ∀ φ a q : ℂ, Approx Y φ a q →
      N q ≤ Real.log Y ^ 3 →
      ‖∑ y ∈ ballFin Y, ((rho (Q.filter fun p => p ∣ natNorm q) y
            * theta lam (Q.filter fun p => ¬ p ∣ natNorm q) y : ℝ) : ℂ) * e (ip φ y)‖
        ≤ 2 / Real.sqrt 3 *
            (VQ (Q.filter fun p => p ∣ natNorm q) * (N q) ^ (-(1 / 2 : ℝ)) * ‖J (φ - a / q) Y‖
              * |∑ d ∈ (∏ p ∈ Q.filter fun p => ¬ p ∣ natNorm q, p).divisors,
                  lam d * gMul (gQ (Q.filter fun p => ¬ p ∣ natNorm q)) d|)
          + C * Y ^ (49 / 50 : ℝ)

set_option maxHeartbeats 2000000 in
/-- **The case of small denominators** (`ds:eq:smallq` with the bound for the complete sum) from
the fundamental lemma, Mertens' theorem and the sieve-free estimate `SmallTypeI`. -/
theorem smallDenominatorBound_of (hF : FundamentalLemma) (hM : MertensProduct)
    (hMs : MertensSplitProduct) (hSm : SmallTypeI) : SmallDenominatorBound := by
  obtain ⟨CF, hF⟩ := hF 2 (by norm_num)
  obtain ⟨K, hK, hM⟩ := hM
  obtain ⟨CN0, hN⟩ := normDivisorCount_of localNormCount
  obtain ⟨c₂, hc₂, hMs⟩ := hMs
  obtain ⟨CS, YS, hSm⟩ := hSm
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set CN := |CN0| + 1 with hCN
  have hCNpos : 0 < CN := by have := abs_nonneg CN0; linarith
  have hCN0 : CN0 ≤ CN := by have := le_abs_self CN0; linarith
  have hN' : ∀ Y : ℝ, 1 ≤ Y → ∀ d : ℕ, Squarefree d →
      (∀ p : ℕ, p.Prime → p ∣ d → p % 3 = 1) →
      |(((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ)
          - dens * Y * ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)|
        ≤ CN * (Real.sqrt Y * d + (d : ℝ) ^ 2) := fun Y hY d hd hp =>
    (hN Y hY d hd hp).trans (mul_le_mul_of_nonneg_right hCN0
      (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)))
  set K' := 2 * K + K ^ 2 / Real.log 2 with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set M := (1 + K' / Real.log 2) ^ 10 with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hpi := dens_pos
  refine ⟨3 * dens * |CF| * M + 3, fun γ hγ hγ' => ?_⟩
  set δ := Real.exp (-1 / (20 * γ)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδc : 0 < δ * c₂ := mul_pos hδ0 hc₂
  set B := (4 * 10 ^ 20 * CN + 100 * |CS|) / (δ * c₂) + 3 with hB
  have hB3 : 3 ≤ B := by
    have : 0 ≤ (4 * 10 ^ 20 * CN + 100 * |CS|) / (δ * c₂) := by positivity
    linarith
  refine ⟨max YS (B ^ 100), fun Y hY z hz hzY Q hQ φ a q hap hsmall => ?_⟩
  have hYS : YS ≤ Y := (le_max_left _ _).trans hY
  have hYB : B ^ 100 ≤ Y := (le_max_right _ _).trans hY
  have hY1 : 1 ≤ Y := (one_le_pow₀ (by linarith)).trans hYB
  have hY0 : 0 < Y := by linarith
  set W := Y ^ (1 / 100 : ℝ) with hW
  have hW0 : 0 < W := Real.rpow_pos_of_pos hY0 _
  have hW100 : W ^ 100 = Y := by
    rw [hW, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hWB : B ≤ W := by
    have hB0 : 0 ≤ B := by linarith
    have h1 : (B ^ 100) ^ (1 / 100 : ℝ) ≤ Y ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg hB0 _) hYB (by norm_num)
    have h2 : (B ^ 100) ^ (1 / 100 : ℝ) = B := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB0]; norm_num
    rw [h2] at h1
    exact h1
  have hW3 : 3 ≤ W := hB3.trans hWB
  have hW1 : 1 ≤ W := by linarith
  set D := Y ^ (1 / 10 : ℝ) with hD
  have hD0 : 0 < D := Real.rpow_pos_of_pos hY0 _
  have hD10 : D ^ 10 = Y := by
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hDW : D = W ^ 10 := by
    rw [hD, hW, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hD3 : 3 ≤ D := by
    rw [hDW]; exact hW3.trans (le_self_pow₀ hW1 (by norm_num))
  have hD1 : 1 ≤ D := by linarith
  have hY49 : Y ^ (49 / 50 : ℝ) = W ^ 98 := by
    rw [hW, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hzD : z ≤ D := hzY.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))
  have hlz : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) hz
  have hlz0 : 0 < Real.log z := by linarith
  have hY3 : 3 ≤ Y := by
    rw [← hW100]; exact hW3.trans (le_self_pow₀ hW1 (by norm_num))
  have hlogY0 : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlogY : Real.log Y ≤ 100 * W := by
    have e1 : Real.log Y = 100 * Real.log W := by
      rw [hW, Real.log_rpow hY0]; ring
    rw [e1]
    have := Real.log_le_sub_one_of_pos hW0
    linarith
  have hV := VQ_nonneg Q
  -- the lower bound for `V_𝒬`
  have hVlow : c₂ / Real.log Y ≤ VQ Q := by
    have hsub : Q ⊆ splitBelow z := by
      intro p hp
      obtain ⟨hs, hz'⟩ := hQ p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hs, hz'⟩
      have : p < ⌈z⌉₊ := Nat.lt_ceil.mpr hz'
      omega
    have h1 : ∏ p ∈ splitBelow z, (1 - 1 / (p : ℝ)) ^ 2 ≤ VQ Q := by
      unfold VQ
      rw [← Finset.prod_sdiff hsub]
      have hQnn : 0 ≤ ∏ p ∈ Q, (1 - 1 / (p : ℝ)) ^ 2 := Finset.prod_nonneg fun _ _ => sq_nonneg _
      have hle : ∏ p ∈ splitBelow z \ Q, (1 - 1 / (p : ℝ)) ^ 2 ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) (fun p hp => by
          have hs := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1
          obtain ⟨h2, h3⟩ := one_sub_inv_prime hs.1.two_le
          nlinarith)
      nlinarith
    have hzY' : z ≤ Y := hzY.trans (by
      calc Y ^ (2 * γ) ≤ Y ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = Y := Real.rpow_one Y)
    have h2 : c₂ / Real.log Y ≤ c₂ / Real.log z :=
      div_le_div_of_nonneg_left hc₂.le hlz0 (Real.log_le_log (by linarith) hzY')
    exact h2.trans ((hMs z hz).trans h1)
  have hV100 : c₂ ≤ VQ Q * (100 * W) := by
    have h1 : c₂ ≤ VQ Q * Real.log Y := by rwa [div_le_iff₀ hlogY0] at hVlow
    exact h1.trans (mul_le_mul_of_nonneg_left hlogY hV)
  -- `δ c₂ W⁹⁹ ≤ 100 δ V_𝒬 Y`
  have hbase : δ * c₂ * W ^ 99 ≤ δ * VQ Q * Y * 100 := by
    calc δ * c₂ * W ^ 99 ≤ δ * (VQ Q * (100 * W)) * W ^ 99 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV100 hδ0.le) (by positivity)
      _ = δ * VQ Q * W ^ 100 * 100 := by ring
      _ = δ * VQ Q * Y * 100 := by rw [hW100]
  have hBW1 : 4 * 10 ^ 20 * CN ≤ W * (δ * c₂) := by
    have h1 : (4 * 10 ^ 20 * CN) / (δ * c₂) ≤ B := by
      rw [hB, add_div]
      have : 0 ≤ 100 * |CS| / (δ * c₂) := by positivity
      linarith
    have h2 := h1.trans hWB
    rwa [div_le_iff₀ hδc] at h2
  have hBW2 : 100 * |CS| ≤ W * (δ * c₂) := by
    have h1 : (100 * |CS|) / (δ * c₂) ≤ B := by
      rw [hB, add_div]
      have : 0 ≤ 4 * 10 ^ 20 * CN / (δ * c₂) := by positivity
      linarith
    have h2 := h1.trans hWB
    rwa [div_le_iff₀ hδc] at h2
  -- the denominator
  have hap' : Approx Y φ a q := hap
  obtain ⟨ha, hq, hq0, -, -, -⟩ := hap
  have hℓN : (natNorm q : ℝ) = N q := natNorm_eq hq
  have hNq1 : 1 ≤ N q := gauss_one_le_N hq hq0
  have hℓpos : 0 < natNorm q := by
    have : (0 : ℝ) < natNorm q := by rw [hℓN]; linarith
    exact_mod_cast this
  set Q₁ := Q.filter fun p => p ∣ natNorm q with hQ₁
  set Q' := Q.filter fun p => ¬ p ∣ natNorm q with hQ'
  have hQ₁s : ∀ p ∈ Q₁, IsSplit p := fun p hp => (hQ p (Finset.mem_filter.mp hp).1).1
  have hQ's : ∀ p ∈ Q', IsSplit p := fun p hp => (hQ p (Finset.mem_filter.mp hp).1).1
  have hQ'z : ∀ p ∈ Q', IsSplit p ∧ (p : ℝ) < z := fun p hp => hQ p (Finset.mem_filter.mp hp).1
  have hQ'p : ∀ p ∈ Q', p.Prime := fun p hp => (hQ's p hp).1
  have hdisj : Disjoint Q' Q₁ := by
    rw [Finset.disjoint_left]
    intro p hp hp1
    exact (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hp1).2
  have hVsplit : VQ Q₁ * VQ Q' = VQ Q := by
    unfold VQ
    exact Finset.prod_filter_mul_prod_filter_not Q _ _
  have hV1 := VQ_nonneg Q₁
  have hV' := VQ_nonneg Q'
  have hρsplit : ∀ y, rho Q y = rho Q₁ y * rho Q' y := by
    intro y
    by_cases h : ∀ p ∈ Q, ¬ p ∣ natNorm y
    · have e0 : rho Q y = 1 := if_pos h
      have e1 : rho Q₁ y = 1 := if_pos (fun p hp => h p (Finset.mem_filter.mp hp).1)
      have e2 : rho Q' y = 1 := if_pos (fun p hp => h p (Finset.mem_filter.mp hp).1)
      rw [e0, e1, e2]; ring
    · have e0 : rho Q y = 0 := if_neg h
      push Not at h
      obtain ⟨p, hp, hpn⟩ := h
      by_cases hpl : p ∣ natNorm q
      · have e1 : rho Q₁ y = 0 :=
          if_neg (fun h' => h' p (Finset.mem_filter.mpr ⟨hp, hpl⟩) hpn)
        rw [e0, e1]; ring
      · have e2 : rho Q' y = 0 :=
          if_neg (fun h' => h' p (Finset.mem_filter.mpr ⟨hp, hpl⟩) hpn)
        rw [e0, e2]; ring
  have hℓt : ∀ t ⊆ Q₁, ((∏ p ∈ t, p : ℕ) : ℝ) ≤ N q := by
    intro t ht
    have hdvd : (∏ p ∈ t, p) ∣ natNorm q :=
      Finset.prod_primes_dvd (natNorm q) (fun p hp => (hQ₁s p (ht hp)).1.prime)
        (fun p hp => (Finset.mem_filter.mp (ht hp)).2)
    rw [← hℓN]
    exact_mod_cast Nat.le_of_dvd hℓpos hdvd
  have hcardℓ : ((Q₁.powerset.card : ℕ) : ℝ) ≤ N q := by
    rw [Finset.card_powerset]
    have h1 : 2 ^ Q₁.card ≤ ∏ p ∈ Q₁, p :=
      Finset.pow_card_le_prod Q₁ (fun p => p) 2 (fun p hp => (hQ₁s p hp).1.two_le)
    have h2 := hℓt Q₁ (Finset.Subset.refl _)
    have h3 : ((2 ^ Q₁.card : ℕ) : ℝ) ≤ ((∏ p ∈ Q₁, p : ℕ) : ℝ) := by exact_mod_cast h1
    exact h3.trans h2
  -- the fundamental lemma for `𝒬'`
  obtain ⟨lamP, lamM, h1P, h1M, hbd, hsupp, hsign, hmain⟩ := hF D (by linarith)
  have hfl := hmain (gQ Q') K' hK'0 (gQ_bounds Q')
    (fun w z' hw hwz _ => dim_cond hM Q' w z' hw hwz) z hz (sieve_range hY1 hγ' hz hzY)
  rw [sum_gQ lamP hQ'z, sum_gQ lamM hQ'z, prod_gQ (Q_sub_primesIn (by norm_num) hQ'z)] at hfl
  have hexp : Real.exp (-(Real.log D / Real.log z)) ≤ δ := by
    rw [hδ]
    apply Real.exp_le_exp.mpr
    have h1 : Real.log D = 1 / 10 * Real.log Y := Real.log_rpow hY0 _
    have h2 : Real.log z ≤ 2 * γ * Real.log Y := by
      rw [← Real.log_rpow hY0]; exact Real.log_le_log (by linarith) hzY
    have h3 : 1 / (20 * γ) ≤ Real.log D / Real.log z := by
      rw [le_div_iff₀ hlz0, h1]
      calc 1 / (20 * γ) * Real.log z ≤ 1 / (20 * γ) * (2 * γ * Real.log Y) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 1 / 10 * Real.log Y := by field_simp; ring
    have : -1 / (20 * γ) = -(1 / (20 * γ)) := by ring
    rw [this]; linarith
  have hMle : (1 + K' / Real.log z) ^ 10 ≤ M :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg hK'0 hlz0.le)) (by
      have := div_le_div_of_nonneg_left hK'0 hl2 hlz; linarith) 10
  have hbnd : CF * Real.exp (-(Real.log D / Real.log z)) * (1 + K' / Real.log z) ^ 10 * VQ Q'
      ≤ |CF| * δ * M * VQ Q' := by
    refine mul_le_mul_of_nonneg_right ?_ hV'
    refine mul_le_mul ?_ hMle (pow_nonneg (add_nonneg zero_le_one (div_nonneg hK'0 hlz0.le)) _)
      (mul_nonneg (abs_nonneg _) hδ0.le)
    exact mul_le_mul (le_abs_self _) hexp (Real.exp_pos _).le (abs_nonneg _)
  set SgP := ∑ d ∈ (∏ p ∈ Q', p).divisors, lamP d * gMul (gQ Q') d with hSgP
  set SgM := ∑ d ∈ (∏ p ∈ Q', p).divisors, lamM d * gMul (gQ Q') d with hSgM
  have hX0 : 0 ≤ |CF| * δ * M * VQ Q' := by positivity
  have hSgPabs : |SgP| ≤ VQ Q' * (1 + |CF| * M * δ) := by
    have h1 := abs_le.mp hfl.1
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  have hSg : SgP - SgM ≤ 2 * (|CF| * δ * M * VQ Q') := by
    have h1 := (abs_le.mp hfl.1).2
    have h2 := (abs_le.mp hfl.2).1
    linarith
  -- the remainder
  set Err := 4 * CN * D ^ 7 * (N q) ^ 3 with hErrdef
  have hcP := abs_le.mp (weighted_count2 hCNpos.le hN' hY1 hD1 hD10 hNq1 hQ's hQ₁s hdisj hℓt
    hcardℓ lamP (fun d => (hbd d).1) (fun d hd => (hsupp d hd).1))
  have hcM := abs_le.mp (weighted_count2 hCNpos.le hN' hY1 hD1 hD10 hNq1 hQ's hQ₁s hdisj hℓt
    hcardℓ lamM (fun d => (hbd d).2) (fun d hd => (hsupp d hd).2))
  have hNq : N q ≤ (100 * W) ^ 3 := hsmall.trans (pow_le_pow_left₀ hlogY0.le hlogY 3)
  have hErr : Err ≤ δ * VQ Q * Y := by
    have h1 : (N q) ^ 3 ≤ ((100 * W) ^ 3) ^ 3 := pow_le_pow_left₀ (by linarith) hNq 3
    have h2 : Err ≤ 4 * 10 ^ 18 * CN * W ^ 79 := by
      rw [hErrdef, hDW]
      calc 4 * CN * (W ^ 10) ^ 7 * (N q) ^ 3 ≤ 4 * CN * (W ^ 10) ^ 7 * ((100 * W) ^ 3) ^ 3 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 * 10 ^ 18 * CN * W ^ 79 := by ring
    have h4 : 4 * 10 ^ 18 * CN * W ^ 79 * 100 ≤ δ * c₂ * W ^ 99 := by
      have h8099 : W ^ 80 ≤ W ^ 99 := pow_le_pow_right₀ hW1 (by norm_num)
      have a1 := mul_le_mul_of_nonneg_right hBW1 (show 0 ≤ W ^ 79 by positivity)
      have a2 := mul_le_mul_of_nonneg_left h8099 hδc.le
      calc 4 * 10 ^ 18 * CN * W ^ 79 * 100 = 4 * 10 ^ 20 * CN * W ^ 79 := by ring
        _ ≤ W * (δ * c₂) * W ^ 79 := a1
        _ = δ * c₂ * W ^ 80 := by ring
        _ ≤ δ * c₂ * W ^ 99 := a2
    linarith
  have hCSerr : CS * Y ^ (49 / 50 : ℝ) ≤ δ * VQ Q * Y := by
    rw [hY49]
    have a1 := mul_le_mul_of_nonneg_right hBW2 (show 0 ≤ W ^ 98 by positivity)
    have a2 : CS * W ^ 98 ≤ |CS| * W ^ 98 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have a3 : 100 * |CS| * W ^ 98 ≤ δ * c₂ * W ^ 99 := by
      calc 100 * |CS| * W ^ 98 ≤ W * (δ * c₂) * W ^ 98 := a1
        _ = δ * c₂ * W ^ 99 := by ring
    linarith
  have hsand : ∀ y ∈ ballFin Y, theta lamM Q' y ≤ rho Q' y ∧ rho Q' y ≤ theta lamP Q' y :=
    fun y hy => theta_sandwich lamP lamM ⟨h1P, h1M⟩ Q'
      (fun n hn hd => hsign n hn (hd.trans (Finset.prod_dvd_prod_of_subset _ _ _
        (Q_sub_primesIn (by norm_num)
          (fun p hp => ⟨(hQ'z p hp).1, (hQ'z p hp).2.trans_le hzD⟩))))) hQ'p hy
  have hrem : ∑ y ∈ ballFin Y, rho Q₁ y * (theta lamP Q' y - rho Q' y)
      ≤ (2 * dens * |CF| * M + 2) * δ * VQ Q * Y := by
    have h1 : ∑ y ∈ ballFin Y, rho Q₁ y * (theta lamP Q' y - rho Q' y)
        ≤ ∑ y ∈ ballFin Y, rho Q₁ y * theta lamP Q' y
          - ∑ y ∈ ballFin Y, rho Q₁ y * theta lamM Q' y := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun y hy => ?_
      have := mul_le_mul_of_nonneg_left (hsand y hy).1 (rho_nonneg Q₁ y)
      linarith
    have h2 : dens * Y * (VQ Q₁ * (SgP - SgM))
        ≤ dens * Y * (VQ Q₁ * (2 * (|CF| * δ * M * VQ Q'))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSg hV1)
        (mul_nonneg hpi.le hY0.le)
    have h3 := hcP.2
    have h4 := hcM.1
    have e : dens * Y * (VQ Q₁ * (2 * (|CF| * δ * M * VQ Q')))
        = 2 * dens * |CF| * M * δ * (VQ Q₁ * VQ Q') * Y := by ring
    rw [e, hVsplit] at h2
    have e2 : dens * Y * (VQ Q₁ * (SgP - SgM))
        = dens * Y * (VQ Q₁ * SgP) - dens * Y * (VQ Q₁ * SgM) := by ring
    rw [e2] at h2
    linarith
  -- the decomposition
  rw [finsum_mem_eq_finite_toFinset_sum _ (triBall_fin Y)]
  change ‖∑ y ∈ ballFin Y, (rho Q y : ℂ) * e (ip φ y)‖ ≤ _
  have hsplit : ∑ y ∈ ballFin Y, (rho Q y : ℂ) * e (ip φ y)
      = ∑ y ∈ ballFin Y, ((rho Q₁ y * theta lamP Q' y : ℝ) : ℂ) * e (ip φ y)
        - ∑ y ∈ ballFin Y, ((rho Q₁ y * (theta lamP Q' y - rho Q' y) : ℝ) : ℂ)
            * e (ip φ y) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hρsplit y]
    push_cast; ring
  have h2 : ‖∑ y ∈ ballFin Y, ((rho Q₁ y * (theta lamP Q' y - rho Q' y) : ℝ) : ℂ)
      * e (ip φ y)‖ ≤ (2 * dens * |CF| * M + 2) * δ * VQ Q * Y := by
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun y hy => ?_) hrem)
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (rho_nonneg Q₁ y) (by linarith [(hsand y hy).2]))]
  have hr1 : (N q) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hNq1 (by norm_num)
  have hr0 : 0 ≤ (N q) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hJ := J_norm_le (φ - a / q) Y hY0.le
  have hJ0 := norm_nonneg (J (φ - a / q) Y)
  have h1 : ‖∑ y ∈ ballFin Y, ((rho Q₁ y * theta lamP Q' y : ℝ) : ℂ) * e (ip φ y)‖
      ≤ 2 / Real.sqrt 3 * (VQ Q * ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ)))
        + (dens * |CF| * M + 1) * δ * VQ Q * Y := by
    refine (hSm Y hYS lamP (fun d => (hbd d).1) (fun d hd => (hsupp d hd).1) Q
      (fun p hp => (hQ p hp).1) φ a q hap' hsmall).trans ?_
    have a1 : VQ Q₁ * (N q) ^ (-(1 / 2 : ℝ)) * ‖J (φ - a / q) Y‖ * |SgP|
        ≤ VQ Q₁ * (N q) ^ (-(1 / 2 : ℝ)) * ‖J (φ - a / q) Y‖ * (VQ Q' * (1 + |CF| * M * δ)) :=
      mul_le_mul_of_nonneg_left hSgPabs (mul_nonneg (mul_nonneg hV1 hr0) hJ0)
    have a2 : VQ Q₁ * (N q) ^ (-(1 / 2 : ℝ)) * ‖J (φ - a / q) Y‖ * (VQ Q' * (1 + |CF| * M * δ))
        = VQ Q * ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ))
          + |CF| * M * δ * VQ Q * ((N q) ^ (-(1 / 2 : ℝ)) * ‖J (φ - a / q) Y‖) := by
      rw [← hVsplit]; ring
    have hc0 : (0 : ℝ) ≤ 2 / Real.sqrt 3 := by positivity
    have a3' : (N q) ^ (-(1 / 2 : ℝ)) * ‖J (φ - a / q) Y‖ ≤ 1 * (Real.pi * Y) :=
      mul_le_mul hr1 hJ hJ0 zero_le_one
    have a3 : 2 / Real.sqrt 3 * ((N q) ^ (-(1 / 2 : ℝ)) * ‖J (φ - a / q) Y‖)
        ≤ 1 * (dens * Y) := by
      have := mul_le_mul_of_nonneg_left a3' hc0
      rw [dens_eq]; linarith
    have a4 : |CF| * M * δ * VQ Q
          * (2 / Real.sqrt 3 * ((N q) ^ (-(1 / 2 : ℝ)) * ‖J (φ - a / q) Y‖))
        ≤ |CF| * M * δ * VQ Q * (1 * (dens * Y)) :=
      mul_le_mul_of_nonneg_left a3 (by positivity)
    have a1' := mul_le_mul_of_nonneg_left a1 hc0
    rw [a2] at a1'
    have a5 : 2 / Real.sqrt 3 * (VQ Q * ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ))
          + |CF| * M * δ * VQ Q * ((N q) ^ (-(1 / 2 : ℝ)) * ‖J (φ - a / q) Y‖))
        = 2 / Real.sqrt 3 * (VQ Q * ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ)))
          + |CF| * M * δ * VQ Q
            * (2 / Real.sqrt 3 * ((N q) ^ (-(1 / 2 : ℝ)) * ‖J (φ - a / q) Y‖)) := by ring
    rw [a5] at a1'
    linarith
  rw [hsplit]
  calc ‖∑ y ∈ ballFin Y, ((rho Q₁ y * theta lamP Q' y : ℝ) : ℂ) * e (ip φ y)
        - ∑ y ∈ ballFin Y, ((rho Q₁ y * (theta lamP Q' y - rho Q' y) : ℝ) : ℂ) * e (ip φ y)‖
      ≤ ‖∑ y ∈ ballFin Y, ((rho Q₁ y * theta lamP Q' y : ℝ) : ℂ) * e (ip φ y)‖
        + ‖∑ y ∈ ballFin Y, ((rho Q₁ y * (theta lamP Q' y - rho Q' y) : ℝ) : ℂ)
            * e (ip φ y)‖ := norm_sub_le _ _
    _ ≤ (2 / Real.sqrt 3 * (VQ Q * ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ)))
          + (dens * |CF| * M + 1) * δ * VQ Q * Y)
        + (2 * dens * |CF| * M + 2) * δ * VQ Q * Y := add_le_add h1 h2
    _ = 2 / Real.sqrt 3 * (VQ Q * ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ)))
        + (3 * dens * |CF| * M + 3) * δ * VQ Q * Y := by ring

/-- **Lemma R from its ingredients**: the paper's proof of `ds:lem:R`, subsection "Conclusion",
with Dirichlet approximation in `ℤ[ω]` and the trivial bound for `J` proved. -/
theorem lemmaR_of (hI : SieveUpperBound) (hL : LargeDenominatorBound)
    (hS : SmallDenominatorBound) (hB : BesselDecay) : LemmaR :=
  lemmaR_of_aux dirichlet_eis J_norm_le hI hL hS hB

/-- The weak form, which is what Theorem E uses. -/
theorem lemmaRWeak_of (hI : SieveUpperBound) (hL : LargeDenominatorBound)
    (hS : SmallDenominatorBound) (hB : BesselDecay) : LemmaRWeak :=
  lemRWeak_of_lemR (lemmaR_of hI hL hS hB)

/-- **Lemma R from the fundamental lemma of the sieve.** Everything in the paper's proof that
involves the sieve is proved here; what remains are two classical statements about the primes
(`MertensProduct`, `MertensSplitProduct`), the Bessel bound, and the two sieve-free estimates
for exponential sums over Eisenstein integers (`TypeIBound`, `SmallTypeI`). -/
theorem lemmaR_of_fundamental (hF : FundamentalLemma) (hM : MertensProduct)
    (hMs : MertensSplitProduct) (hT : TypeIBound) (hSm : SmallTypeI) (hB : BesselDecay) :
    LemmaR :=
  lemmaR_of (sieveUpperBound_of hF hM (normDivisorCount_of localNormCount))
    (largeDenominatorBound_of hF hM hMs hT) (smallDenominatorBound_of hF hM hMs hSm) hB

/-- The same with the split-prime Mertens product taken from `HRProof.MertensOneModThree`, a
classical hypothesis that `Final.lean` already uses. -/
theorem lemmaR_of_classical (hF : FundamentalLemma) (hM : MertensProduct)
    (hM4 : HRProof.MertensOneModThree) (hT : TypeIBound) (hSm : SmallTypeI)
    (hB : BesselDecay) : LemmaR :=
  lemmaR_of_fundamental hF hM (mertensSplitProduct_of hM4) hT hSm hB

/-- The weak form `LemmaRWeak`, which is what Theorem E uses. -/
theorem lemmaRWeak_of_classical (hF : FundamentalLemma) (hM : MertensProduct)
    (hM4 : HRProof.MertensOneModThree) (hT : TypeIBound) (hSm : SmallTypeI)
    (hB : BesselDecay) : LemmaRWeak :=
  lemRWeak_of_lemR (lemmaR_of_classical hF hM hM4 hT hSm hB)

end

end ArithmeticRigidity.PartII.Eis.LemmaRProof

