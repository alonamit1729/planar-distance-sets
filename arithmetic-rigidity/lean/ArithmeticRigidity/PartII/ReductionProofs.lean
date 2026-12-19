/-
Part II, Section 2: proof of the Reduction Lemma `ds:lem:red` (`ReductionLemma`, stated in
`Reduction.lean`).

The proof is the one of the paper (Fourier analysis on the torus `ℂ/ℤ[i]`), with two small
changes that avoid measurability questions and are otherwise the same argument:

* the integral over the torus is the integral over the unit square `[0,1]²` of `ℝ × ℝ`,
  `avg f = ∫_{[0,1]²} f(x + i y)`; the only facts used are that it is linear and monotone and that
  `avg (θ ↦ e(⟨θ, w⟩)) = 1` if `w = 0` and `= 0` for the other `w ∈ ℤ[i]` (`avg_e`);
* the paper puts `e_n = ∫_{𝕋 ∖ 𝔐} |\hat 1_S|² |S_n|`. We use instead
  `e_n = ∫_𝕋 |\hat 1_S|² h_n` with the continuous function
  `h_n = max(0, (1 - |\hat μ|²) |S_n| - ε r(n))`, which vanishes on `𝔐` (by `ds:eq:muhat` and
  `|S_n| ≤ r(n)`) and is at most `|S_n|` outside `𝔐`. So `Σ_n h_n / r(n) ≤ ε 𝒩(X)` pointwise by
  `ds:eq:Ehyp`, and no measurability of the major arcs is needed. (This `e_n` is at most the
  paper's.) The realness of `S_n` is not used either: only real parts are taken.

Main result: `RedProof.reductionLemma_proof : ReductionLemma`. No `sorry`.

The second half of the file (`namespace HRProof`) is the proof of Lemma `ds:lem:HR`
(`HalberstamRichertLemma`) given in the paper, with the classical theorems it quotes as explicit
hypotheses:

  `HRProof.halberstamRichertLemma_of :
     HalberstamRichertInequality → MertensOneModFour → Classical.LandauTheorem →
       HalberstamRichertLemma`

* `HRProof.HalberstamRichertInequality`: Hall–Tenenbaum, *Divisors*, Theorem 01 (stated here);
* `HRProof.MertensOneModFour`: `Σ_{p ≤ x, p ≡ 1 (4)} 1/p ≤ ½ log log x + C` (stated here);
* `Classical.LandauTheorem` (`Classical.lean`), used only for `𝒩(X) ≫ X / √(log X)`, `X ≥ 2`.

Chebyshev's bound `θ(y) ≤ (log 4) y` and the Euler product for multiplicative functions are taken
from Mathlib. The two functions of the lemma are written as `Fa a n = ∏_{p ∣ n} a p (v_p(n))`
(`Fa_a₁`, `Fa_a₂`); `n ∈ 𝒩` iff every prime `≡ 3 (mod 4)` divides `n` to an even power
(`Nat.eq_sq_add_sq_iff`). The Euler factors are those of the paper, with the bounded factors
(the prime `2`, the inert primes, and `(1 - 1/p)^{-1} ≤ exp(1/p + 8/p²)` at split primes)
collected in `G p`. No `sorry`.
-/
import ArithmeticRigidity.PartII.Reduction
import ArithmeticRigidity.PartII.Classical
import ArithmeticRigidity.Constants

namespace ArithmeticRigidity

namespace PartII

namespace RedProof

open Complex MeasureTheory Set

/-! ## The character `e(⟨θ, z⟩)` -/

theorem e_add (s t : ℝ) : e (s + t) = e s * e t := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem e_zero : e 0 = 1 := by unfold e; simp

theorem conj_e (t : ℝ) : (starRingEnd ℂ) (e t) = e (-t) := by
  unfold e; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofNat]

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have : (2 * (Real.pi : ℂ) * t * I) = ((2 * Real.pi * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem ip_add_right (θ z w : ℂ) : ip θ (z + w) = ip θ z + ip θ w := by
  unfold ip; rw [map_add, mul_add, Complex.add_re]

theorem ip_neg_right (θ z : ℂ) : ip θ (-z) = -ip θ z := by
  unfold ip; rw [map_neg, mul_neg, Complex.neg_re]

theorem ip_zero_right (θ : ℂ) : ip θ 0 = 0 := by unfold ip; simp

theorem ip_coord (x y : ℝ) (a b : ℤ) : ip ((x : ℂ) + y * I) ((a : ℂ) + b * I) = a * x + b * y := by
  unfold ip; simp; ring

theorem continuous_ip (z : ℂ) : Continuous fun θ : ℂ => ip θ z := by
  unfold ip; fun_prop

theorem continuous_e : Continuous e := by unfold e; fun_prop

theorem continuous_e_ip (z : ℂ) : Continuous fun θ : ℂ => e (ip θ z) :=
  continuous_e.comp (continuous_ip z)

theorem continuous_e_neg_ip (z : ℂ) : Continuous fun θ : ℂ => e (-ip θ z) :=
  continuous_e.comp (continuous_ip z).neg

/-! ## The integral over the torus, as an integral over the unit square -/

/-- The unit square. -/
def usq : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- `∫_𝕋 f`, as the integral of `f(x + iy)` over `[0,1]²`. -/
noncomputable def avg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) : E :=
  ∫ p in usq, f ((p.1 : ℂ) + p.2 * I)

theorem isCompact_usq : IsCompact usq := isCompact_Icc.prod isCompact_Icc

theorem integrableOn_usq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
    (hf : Continuous f) : IntegrableOn (fun p : ℝ × ℝ => f ((p.1 : ℂ) + p.2 * I)) usq := by
  have : Continuous fun p : ℝ × ℝ => f ((p.1 : ℂ) + p.2 * I) := hf.comp (by fun_prop)
  exact this.continuousOn.integrableOn_compact isCompact_usq

theorem avg_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℂ → E}
    (hf : Continuous f) (hg : Continuous g) : avg (fun θ => f θ + g θ) = avg f + avg g :=
  integral_add (integrableOn_usq hf) (integrableOn_usq hg)

theorem avg_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℂ → E}
    (hf : Continuous f) (hg : Continuous g) : avg (fun θ => f θ - g θ) = avg f - avg g :=
  integral_sub (integrableOn_usq hf) (integrableOn_usq hg)

theorem avg_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    (s : Finset ι) {f : ι → ℂ → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    avg (fun θ => ∑ i ∈ s, f i θ) = ∑ i ∈ s, avg (f i) :=
  integral_finsetSum s fun i hi => integrableOn_usq (hf i hi)

theorem avg_const_mul (c : ℂ) (f : ℂ → ℂ) : avg (fun θ => c * f θ) = c * avg f :=
  integral_const_mul c _

theorem avg_const_mul_real (c : ℝ) (f : ℂ → ℝ) : avg (fun θ => c * f θ) = c * avg f :=
  integral_const_mul c _

theorem avg_mul_const_real (c : ℝ) (f : ℂ → ℝ) : avg (fun θ => f θ * c) = avg f * c :=
  integral_mul_const c _

theorem avg_mono {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ θ, f θ ≤ g θ) :
    avg f ≤ avg g :=
  integral_mono (integrableOn_usq hf) (integrableOn_usq hg) fun _ => h _

theorem avg_re {f : ℂ → ℂ} (hf : Continuous f) : avg (fun θ => (f θ).re) = (avg f).re :=
  Complex.reCLM.integral_comp_comm (integrableOn_usq hf)

theorem integral_exp_int (a : ℤ) :
    ∫ x in Icc (0 : ℝ) 1, Complex.exp (2 * Real.pi * I * a * x) = if a = 0 then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with h
  · simp [h]
  · have hc : (2 * Real.pi * I * a : ℂ) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have : (a : ℂ) ≠ 0 := by exact_mod_cast h
      simp [*, I_ne_zero]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * I * a * ((1 : ℝ) : ℂ)) = 1 := by
      have : (2 * Real.pi * I * a * ((1 : ℝ) : ℂ) : ℂ) = a * (2 * Real.pi * I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [h1]; simp

/-- Orthogonality of characters. -/
theorem avg_e_coord (a b : ℤ) :
    avg (fun θ => e (ip θ ((a : ℂ) + b * I))) = if a = 0 ∧ b = 0 then 1 else 0 := by
  unfold avg usq
  have h : ∀ p : ℝ × ℝ, e (ip ((p.1 : ℂ) + p.2 * I) ((a : ℂ) + b * I))
      = Complex.exp (2 * Real.pi * I * a * p.1) * Complex.exp (2 * Real.pi * I * b * p.2) := by
    intro p
    rw [ip_coord, ← Complex.exp_add]
    unfold e
    congr 1; push_cast; ring
  simp_rw [h]
  rw [Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x : ℝ => Complex.exp (2 * Real.pi * I * a * x))
      (fun y : ℝ => Complex.exp (2 * Real.pi * I * b * y)),
    integral_exp_int, integral_exp_int]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

theorem avg_e {w : ℂ} (hw : w ∈ gaussLattice) :
    avg (fun θ => e (ip θ w)) = if w = 0 then 1 else 0 := by
  obtain ⟨a, b, rfl⟩ := hw
  rw [avg_e_coord]
  have : ((a : ℂ) + b * I = 0) ↔ (a = 0 ∧ b = 0) := by
    constructor
    · intro h
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨rfl, rfl⟩; simp
  simp only [this]

theorem sub_mem_gaussLattice' {x y d : ℂ} (hx : x ∈ gaussLattice) (hy : y ∈ gaussLattice)
    (hd : d ∈ gaussLattice) : x - y + d ∈ gaussLattice := by
  obtain ⟨a, b, rfl⟩ := hx
  obtain ⟨a', b', rfl⟩ := hy
  obtain ⟨a'', b'', rfl⟩ := hd
  exact ⟨a - a' + a'', b - b' + b'', by push_cast; ring⟩

/-! ## Trigonometric polynomials -/

/-- `\hat f(θ) = Σ_{z ∈ A} c(z) e(-⟨θ, z⟩)`. -/
noncomputable def P (A : Finset ℂ) (c : ℂ → ℝ) (θ : ℂ) : ℂ := ∑ z ∈ A, (c z : ℂ) * e (-ip θ z)

theorem continuous_P (A : Finset ℂ) (c : ℂ → ℝ) : Continuous (P A c) := by
  unfold P
  exact continuous_finsetSum _ fun z _ => continuous_const.mul (continuous_e_neg_ip z)

theorem normSq_P (A : Finset ℂ) (c : ℂ → ℝ) (θ : ℂ) :
    ((‖P A c θ‖ ^ 2 : ℝ) : ℂ)
      = ∑ z ∈ A, ∑ z' ∈ A, ((c z : ℂ) * c z') * e (ip θ (z' - z)) := by
  have h : ((‖P A c θ‖ ^ 2 : ℝ) : ℂ) = P A c θ * (starRingEnd ℂ) (P A c θ) := by
    rw [Complex.mul_conj']; push_cast; rfl
  rw [h]
  unfold P
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [map_mul, conj_e, Complex.conj_ofReal, neg_neg, sub_eq_add_neg, ip_add_right, ip_neg_right,
    e_add]
  ring

/-- `∫_𝕋 |\hat f|² e(⟨θ, d⟩) = Σ_{z, z'} c(z) c(z') [z = z' + d]`. -/
theorem avg_normSq_P_mul_e {A : Finset ℂ} (hA : (A : Set ℂ) ⊆ gaussLattice) (c : ℂ → ℝ) {d : ℂ}
    (hd : d ∈ gaussLattice) :
    avg (fun θ => ((‖P A c θ‖ ^ 2 : ℝ) : ℂ) * e (ip θ d))
      = ∑ z ∈ A, ∑ z' ∈ A, if z = z' + d then ((c z : ℂ) * c z') else 0 := by
  have h : ∀ θ, ((‖P A c θ‖ ^ 2 : ℝ) : ℂ) * e (ip θ d)
      = ∑ z ∈ A, ∑ z' ∈ A, ((c z : ℂ) * c z') * e (ip θ (z' - z + d)) := by
    intro θ
    rw [normSq_P, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [ip_add_right θ (z' - z) d, e_add]; ring
  simp_rw [h]
  rw [avg_finset_sum]
  · refine Finset.sum_congr rfl fun z hz => ?_
    rw [avg_finset_sum]
    · refine Finset.sum_congr rfl fun z' hz' => ?_
      rw [avg_const_mul, avg_e (sub_mem_gaussLattice' (hA hz') (hA hz) hd)]
      have hiff : (z' - z + d = 0) ↔ (z = z' + d) :=
        ⟨fun h0 => by linear_combination -h0, fun h0 => by rw [h0]; ring⟩
      by_cases hzz : z = z' + d
      · simp [hzz]
      · simp [hzz, hiff]
    · intro z' _
      exact continuous_const.mul (continuous_e_ip _)
  · intro z _
    exact continuous_finsetSum _ fun z' _ => continuous_const.mul (continuous_e_ip _)

/-! ## The Fourier transforms of `μ`, `1_S` and `F = 1_S * μ` -/

section Main

open _root_.Classical

theorem hat_eq_P (μ : ℂ →₀ ℝ) (θ : ℂ) : hat μ θ = P μ.support μ θ := rfl

theorem norm_hat_le_one {μ : ℂ →₀ ℝ} (hμ0 : ∀ z, 0 ≤ μ z) (hμ1 : (μ.sum fun _ w => w) = 1)
    (θ : ℂ) : ‖hat μ θ‖ ≤ 1 := by
  rw [hat_eq_P]; unfold P
  calc ‖∑ z ∈ μ.support, (μ z : ℂ) * e (-ip θ z)‖
      ≤ ∑ z ∈ μ.support, ‖(μ z : ℂ) * e (-ip θ z)‖ := norm_sum_le _ _
    _ = ∑ z ∈ μ.support, μ z := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (hμ0 z)]
    _ = 1 := hμ1

/-- A finite set that contains the support of `F = 1_S * μ`. -/
noncomputable def U (S : Finset ℂ) (μ : ℂ →₀ ℝ) : Finset ℂ :=
  (S ×ˢ μ.support).image fun p => p.1 + p.2

theorem mem_U {S : Finset ℂ} {μ : ℂ →₀ ℝ} {u : ℂ} :
    u ∈ U S μ ↔ ∃ s ∈ S, ∃ w ∈ μ.support, s + w = u := by
  unfold U
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨s, w, ⟨hs, hw⟩, rfl⟩; exact ⟨s, hs, w, hw, rfl⟩
  · rintro ⟨s, hs, w, hw, rfl⟩; exact ⟨s, w, ⟨hs, hw⟩, rfl⟩

theorem U_subset {S : Finset ℂ} {μ : ℂ →₀ ℝ} (hS : (S : Set ℂ) ⊆ gaussLattice)
    (hμ : ∀ z ∈ μ.support, z ∈ gaussLattice) : (U S μ : Set ℂ) ⊆ gaussLattice := by
  intro u hu
  obtain ⟨s, hs, w, hw, rfl⟩ := mem_U.mp hu
  obtain ⟨a, b, h1⟩ := hS hs
  obtain ⟨a', b', h2⟩ := hμ w hw
  exact ⟨a + a', b + b', by rw [h1, h2]; push_cast; ring⟩

theorem smooth_eq (S : Finset ℂ) (μ : ℂ →₀ ℝ) (z : ℂ) :
    smooth S μ z = ∑ w ∈ μ.support, if z - w ∈ S then μ w else 0 := rfl

theorem smooth_eq_zero {S : Finset ℂ} {μ : ℂ →₀ ℝ} {z : ℂ} (h : z ∉ U S μ) :
    smooth S μ z = 0 := by
  rw [smooth_eq]
  refine Finset.sum_eq_zero fun w hw => ?_
  have : z - w ∉ S := fun hz => h (mem_U.mpr ⟨z - w, hz, w, hw, by ring⟩)
  simp [this]

theorem smooth_bounds {S : Finset ℂ} {μ : ℂ →₀ ℝ} (hμ0 : ∀ z, 0 ≤ μ z)
    (hμ1 : (μ.sum fun _ w => w) = 1) (z : ℂ) : 0 ≤ smooth S μ z ∧ smooth S μ z ≤ 1 := by
  rw [smooth_eq]
  constructor
  · refine Finset.sum_nonneg fun w _ => ?_
    split_ifs
    · exact hμ0 w
    · exact le_rfl
  · calc (∑ w ∈ μ.support, if z - w ∈ S then μ w else 0)
        ≤ ∑ w ∈ μ.support, μ w := by
          refine Finset.sum_le_sum fun w _ => ?_
          split_ifs
          · exact le_rfl
          · exact hμ0 w
      _ = 1 := hμ1

/-- `\hat F = \hat 1_S · \hat μ`. -/
theorem P_smooth (S : Finset ℂ) (μ : ℂ →₀ ℝ) (θ : ℂ) :
    P (U S μ) (smooth S μ) θ = P S (fun _ => 1) θ * hat μ θ := by
  rw [hat_eq_P]; unfold P
  have h1 : ∀ u ∈ U S μ, ((smooth S μ u : ℝ) : ℂ) * e (-ip θ u)
      = ∑ w ∈ μ.support, if u - w ∈ S then (μ w : ℂ) * e (-ip θ u) else 0 := by
    intro u _
    rw [smooth_eq]; push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_mul_sum, Finset.sum_comm, Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [← Finset.sum_filter]
  have hfil : (U S μ).filter (fun u => u - w ∈ S) = S.image (fun s => s + w) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, h⟩; exact ⟨u - w, h, by ring⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨mem_U.mpr ⟨s, hs, w, hw, rfl⟩, by simpa using hs⟩
  rw [hfil, Finset.sum_image (fun x _ y _ h => by simpa using h)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ip_add_right, neg_add, e_add]; push_cast; ring

theorem autoConv_smooth (S : Finset ℂ) (μ : ℂ →₀ ℝ) (d : ℂ) :
    autoConv (smooth S μ) d
      = ∑ u ∈ U S μ, ∑ u' ∈ U S μ, if u = u' + d then smooth S μ u * smooth S μ u' else 0 := by
  unfold autoConv
  rw [finsum_eq_sum_of_support_subset (s := U S μ)]
  · refine Finset.sum_congr rfl fun u _ => ?_
    have h : ∀ u', (if u = u' + d then smooth S μ u * smooth S μ u' else 0)
        = if u' = u - d then smooth S μ u * smooth S μ u' else 0 := by
      intro u'
      have hiff : (u = u' + d) ↔ (u' = u - d) :=
        ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
      by_cases hu : u = u' + d
      · rw [if_pos hu, if_pos (hiff.mp hu)]
      · rw [if_neg hu, if_neg (fun h' => hu (hiff.mpr h'))]
    rw [Finset.sum_congr rfl fun u' _ => h u', Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [smooth_eq_zero hmem, mul_zero]
  · intro u hu
    by_contra hmem
    apply hu
    show smooth S μ u * smooth S μ (u - d) = 0
    rw [smooth_eq_zero (by simpa using hmem), zero_mul]

theorem Phi_finite (n : ℕ) : (Phi gaussLattice n).Finite := by
  refine (latticeDisc_gauss_finite (Real.sqrt n)).subset ?_
  rintro d ⟨hd, hN⟩
  refine ⟨hd, ?_⟩
  rw [N_eq] at hN
  rw [← hN, Real.sqrt_sq (norm_nonneg _)]

theorem Sn_eq (n : ℕ) (θ : ℂ) :
    Sn gaussLattice n θ = ∑ d ∈ (Phi_finite n).toFinset, e (ip θ d) :=
  finsum_mem_eq_finite_toFinset_sum _ (Phi_finite n)

theorem r_eq (n : ℕ) : r gaussLattice n = (Phi_finite n).toFinset.card :=
  Set.ncard_eq_toFinset_card _ (Phi_finite n)

theorem norm_Sn_le (n : ℕ) (θ : ℂ) : ‖Sn gaussLattice n θ‖ ≤ r gaussLattice n := by
  rw [Sn_eq, r_eq]
  calc ‖∑ d ∈ (Phi_finite n).toFinset, e (ip θ d)‖
      ≤ ∑ d ∈ (Phi_finite n).toFinset, ‖e (ip θ d)‖ := norm_sum_le _ _
    _ = (Phi_finite n).toFinset.card := by simp [norm_e]

theorem continuous_Sn (n : ℕ) : Continuous (Sn gaussLattice n) := by
  have : Sn gaussLattice n = fun θ => ∑ d ∈ (Phi_finite n).toFinset, e (ip θ d) :=
    funext (Sn_eq n)
  rw [this]
  exact continuous_finsetSum _ fun d _ => continuous_e_ip d

/-- `T_n = Σ_{d ∈ Φ_n} #{(z, z') ∈ S² : z = z' + d}`. -/
theorem T_eq {S : Finset ℂ} (hS : (S : Set ℂ) ⊆ gaussLattice) (n : ℕ) :
    ((T S n : ℕ) : ℂ)
      = ∑ d ∈ (Phi_finite n).toFinset, ∑ z ∈ S, ∑ z' ∈ S, if z = z' + d then (1 : ℂ) else 0 := by
  rw [Finset.sum_comm]
  have h : ∀ z ∈ S, (∑ d ∈ (Phi_finite n).toFinset, ∑ z' ∈ S, if z = z' + d then (1 : ℂ) else 0)
      = ∑ z' ∈ S, if N (z - z') = n then (1 : ℂ) else 0 := by
    intro z hz
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' hz' => ?_
    have h1 : ∀ d, (if z = z' + d then (1 : ℂ) else 0) = if d = z - z' then (1 : ℂ) else 0 := by
      intro d
      have hiff : (z = z' + d) ↔ (d = z - z') :=
        ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
      by_cases hd : z = z' + d
      · rw [if_pos hd, if_pos (hiff.mp hd)]
      · rw [if_neg hd, if_neg (fun h' => hd (hiff.mpr h'))]
    rw [Finset.sum_congr rfl fun d _ => h1 d, Finset.sum_ite_eq']
    have h2 : (z - z' ∈ (Phi_finite n).toFinset) ↔ N (z - z') = n := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨sub_mem_gaussLattice z (hS hz) z' (hS hz'), h⟩⟩
    by_cases hN : N (z - z') = n
    · rw [if_pos hN, if_pos (h2.mpr hN)]
    · rw [if_neg hN, if_neg (fun h' => hN (h2.mp h'))]
  rw [Finset.sum_congr rfl h]
  unfold T
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  split_ifs <;> simp

/-! ## The weights -/

/-- `|\hat 1_S(θ)|²`. -/
noncomputable def Wf (S : Finset ℂ) (θ : ℂ) : ℝ := ‖P S (fun _ => 1) θ‖ ^ 2

/-- `|\hat μ(θ)|²`. -/
noncomputable def mf (μ : ℂ →₀ ℝ) (θ : ℂ) : ℝ := ‖hat μ θ‖ ^ 2

/-- `h_n = max(0, (1 - |\hat μ|²) |S_n| - ε r(n))`. -/
noncomputable def hf (μ : ℂ →₀ ℝ) (ε : ℝ) (n : ℕ) (θ : ℂ) : ℝ :=
  max 0 ((1 - mf μ θ) * ‖Sn gaussLattice n θ‖ - ε * r gaussLattice n)

theorem continuous_Wf (S : Finset ℂ) : Continuous (Wf S) := by
  unfold Wf; exact ((continuous_P _ _).norm).pow 2

theorem continuous_mf (μ : ℂ →₀ ℝ) : Continuous (mf μ) := by
  have : mf μ = fun θ => ‖P μ.support μ θ‖ ^ 2 := rfl
  rw [this]; exact ((continuous_P _ _).norm).pow 2

theorem continuous_hf (μ : ℂ →₀ ℝ) (ε : ℝ) (n : ℕ) : Continuous (hf μ ε n) := by
  unfold hf
  exact continuous_const.max
    (((continuous_const.sub (continuous_mf μ)).mul (continuous_Sn n).norm).sub continuous_const)

theorem Wf_nonneg (S : Finset ℂ) (θ : ℂ) : 0 ≤ Wf S θ := by unfold Wf; positivity

theorem mf_bounds {μ : ℂ →₀ ℝ} (hμ0 : ∀ z, 0 ≤ μ z) (hμ1 : (μ.sum fun _ w => w) = 1) (θ : ℂ) :
    0 ≤ mf μ θ ∧ mf μ θ ≤ 1 := by
  unfold mf
  have := norm_hat_le_one hμ0 hμ1 θ
  have h0 := norm_nonneg (hat μ θ)
  exact ⟨by positivity, by nlinarith⟩

/-- `∫_𝕋 |\hat 1_S|² e(⟨θ, d⟩) = #{(z, z') ∈ S² : z = z' + d}`. -/
theorem avg_Wf_mul_e {S : Finset ℂ} (hS : (S : Set ℂ) ⊆ gaussLattice) {d : ℂ}
    (hd : d ∈ gaussLattice) :
    avg (fun θ => ((Wf S θ : ℝ) : ℂ) * e (ip θ d))
      = ∑ z ∈ S, ∑ z' ∈ S, if z = z' + d then (1 : ℂ) else 0 := by
  unfold Wf
  rw [avg_normSq_P_mul_e hS _ hd]
  simp

/-- Parseval: `∫_𝕋 |\hat 1_S|² = |S|`. -/
theorem avg_Wf {S : Finset ℂ} (hS : (S : Set ℂ) ⊆ gaussLattice) : avg (Wf S) = S.card := by
  have h := avg_Wf_mul_e hS (d := 0) ⟨0, 0, by simp⟩
  have h1 : (fun θ => ((Wf S θ : ℝ) : ℂ) * e (ip θ 0)) = fun θ => ((Wf S θ : ℝ) : ℂ) := by
    funext θ; rw [ip_zero_right, e_zero, mul_one]
  rw [h1] at h
  have h2 : avg (fun θ => (((Wf S θ : ℝ) : ℂ)).re) = (avg fun θ => ((Wf S θ : ℝ) : ℂ)).re :=
    avg_re (Complex.continuous_ofReal.comp (continuous_Wf S))
  simp only [Complex.ofReal_re] at h2
  have h3 : avg (Wf S) = avg (fun θ => Wf S θ) := rfl
  rw [h3, h2, h]
  simp

/-- `∫_𝕋 |\hat F|² e(⟨θ, d⟩) = (F * F̃)(d)`, with `|\hat F|² = |\hat 1_S|² |\hat μ|²`. -/
theorem avg_Wf_mf_mul_e {S : Finset ℂ} {μ : ℂ →₀ ℝ} (hS : (S : Set ℂ) ⊆ gaussLattice)
    (hμ : ∀ z ∈ μ.support, z ∈ gaussLattice) {d : ℂ} (hd : d ∈ gaussLattice) :
    avg (fun θ => ((Wf S θ * mf μ θ : ℝ) : ℂ) * e (ip θ d))
      = ((autoConv (smooth S μ) d : ℝ) : ℂ) := by
  have h1 : ∀ θ, Wf S θ * mf μ θ = ‖P (U S μ) (smooth S μ) θ‖ ^ 2 := by
    intro θ; unfold Wf mf; rw [P_smooth, norm_mul]; ring
  simp_rw [h1]
  rw [avg_normSq_P_mul_e (U_subset hS hμ) _ hd, autoConv_smooth]
  push_cast
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
  split_ifs <;> simp

/-- The identity of the proof: `T_n - Σ_{d ∈ Φ_n} (F * F̃)(d) = ∫_𝕋 |\hat 1_S|² (1 - |\hat μ|²) S_n`
(real parts). -/
theorem T_sub_eq {S : Finset ℂ} {μ : ℂ →₀ ℝ} (hS : (S : Set ℂ) ⊆ gaussLattice)
    (hμ : ∀ z ∈ μ.support, z ∈ gaussLattice) (n : ℕ) :
    (T S n : ℝ) - ∑ᶠ d ∈ Phi gaussLattice n, autoConv (smooth S μ) d
      = avg (fun θ => Wf S θ * (1 - mf μ θ) * (Sn gaussLattice n θ).re) := by
  set G : ℂ → ℂ := fun θ => ((Wf S θ * (1 - mf μ θ) : ℝ) : ℂ) * Sn gaussLattice n θ with hG
  have cG : Continuous G :=
    (Complex.continuous_ofReal.comp ((continuous_Wf S).mul
      (continuous_const.sub (continuous_mf μ)))).mul (continuous_Sn n)
  have c1 : ∀ d : ℂ, Continuous fun θ => ((Wf S θ : ℝ) : ℂ) * e (ip θ d) := fun d =>
    (Complex.continuous_ofReal.comp (continuous_Wf S)).mul (continuous_e_ip d)
  have c2 : ∀ d : ℂ, Continuous fun θ => ((Wf S θ * mf μ θ : ℝ) : ℂ) * e (ip θ d) := fun d =>
    (Complex.continuous_ofReal.comp ((continuous_Wf S).mul (continuous_mf μ))).mul
      (continuous_e_ip d)
  have hGs : ∀ θ, G θ = ∑ d ∈ (Phi_finite n).toFinset,
      (((Wf S θ : ℝ) : ℂ) * e (ip θ d) - ((Wf S θ * mf μ θ : ℝ) : ℂ) * e (ip θ d)) := by
    intro θ
    rw [hG]
    simp only
    rw [Sn_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast; ring
  have hC : (((T S n : ℝ) - ∑ᶠ d ∈ Phi gaussLattice n, autoConv (smooth S μ) d : ℝ) : ℂ)
      = avg G := by
    have : G = fun θ => ∑ d ∈ (Phi_finite n).toFinset,
      (((Wf S θ : ℝ) : ℂ) * e (ip θ d) - ((Wf S θ * mf μ θ : ℝ) : ℂ) * e (ip θ d)) := funext hGs
    rw [this, avg_finset_sum (f := fun d θ => ((Wf S θ : ℝ) : ℂ) * e (ip θ d)
        - ((Wf S θ * mf μ θ : ℝ) : ℂ) * e (ip θ d)) _ fun d _ => (c1 d).sub (c2 d),
      finsum_mem_eq_finite_toFinset_sum _ (Phi_finite n)]
    rw [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_natCast,
      T_eq hS, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdL : d ∈ gaussLattice := ((Phi_finite n).mem_toFinset.mp hd).1
    rw [avg_sub (c1 d) (c2 d), avg_Wf_mul_e hS hdL, avg_Wf_mf_mul_e hS hμ hdL]
  have hre := avg_re cG
  rw [← hC, Complex.ofReal_re] at hre
  rw [← hre]
  congr 1
  funext θ
  rw [hG]
  simp only
  rw [Complex.re_ofReal_mul]

/-! ## The Reduction Lemma -/

/-- **Lemma `ds:lem:red` (Reduction).** -/
theorem reductionLemma_proof : ReductionLemma := by
  intro R S μ Q K ε _ hS hμ0 hμL hμ1 _ _ hε hmaj hmin
  have hSL : (S : Set ℂ) ⊆ gaussLattice := hS.trans fun z hz => hz.1
  refine ⟨smooth_bounds hμ0 hμ1, ?_⟩
  have hNorm : ∀ n θ, 0 ≤ ‖Sn gaussLattice n θ‖ := fun n θ => norm_nonneg _
  have hr0 : ∀ n, (0 : ℝ) ≤ r gaussLattice n := fun n => Nat.cast_nonneg _
  -- the pointwise bound for `Σ_n h_n / r(n)`
  have key : ∀ θ, ∑ n ∈ normsUpTo gaussLattice (4 * R ^ 2), hf μ ε n θ / r gaussLattice n
      ≤ ε * normCount gaussLattice (4 * R ^ 2) := by
    intro θ
    obtain ⟨hm0, hm1⟩ := mf_bounds hμ0 hμ1 θ
    by_cases hθ : θ ∈ majorArcs Q K (4 * R ^ 2)
    · have hz : ∀ n ∈ normsUpTo gaussLattice (4 * R ^ 2), hf μ ε n θ / r gaussLattice n = 0 := by
        intro n _
        have h1 : 1 - mf μ θ ≤ ε := hmaj θ hθ
        have h2 : (1 - mf μ θ) * ‖Sn gaussLattice n θ‖ ≤ ε * r gaussLattice n :=
          mul_le_mul h1 (norm_Sn_le n θ) (hNorm n θ) hε.le
        have : hf μ ε n θ = 0 := by
          unfold hf; exact max_eq_left (by linarith)
        rw [this, zero_div]
      rw [Finset.sum_eq_zero hz]
      positivity
    · refine le_trans (Finset.sum_le_sum fun n _ => ?_) (hmin θ hθ)
      refine div_le_div_of_nonneg_right ?_ (hr0 n)
      unfold hf
      refine max_le (hNorm n θ) ?_
      nlinarith [hNorm n θ, mul_nonneg hε.le (hr0 n)]
  refine ⟨fun n => avg (fun θ => Wf S θ * hf μ ε n θ), ?_, ?_, ?_⟩
  · intro n
    unfold avg
    exact integral_nonneg fun p => mul_nonneg (Wf_nonneg _ _) (le_max_left _ _)
  · have cWh : ∀ n, Continuous fun θ => Wf S θ * hf μ ε n θ := fun n =>
      (continuous_Wf S).mul (continuous_hf μ ε n)
    have e1 : ∀ n, avg (fun θ => Wf S θ * hf μ ε n θ) / r gaussLattice n
        = avg (fun θ => Wf S θ * hf μ ε n θ * ((r gaussLattice n : ℝ))⁻¹) := by
      intro n; rw [avg_mul_const_real, div_eq_mul_inv]
    rw [Finset.sum_congr rfl fun n _ => e1 n,
      ← avg_finset_sum (f := fun n θ => Wf S θ * hf μ ε n θ * ((r gaussLattice n : ℝ))⁻¹) _
        fun n _ => (cWh n).mul continuous_const]
    calc avg (fun θ => ∑ n ∈ normsUpTo gaussLattice (4 * R ^ 2),
            Wf S θ * hf μ ε n θ * ((r gaussLattice n : ℝ))⁻¹)
        ≤ avg (fun θ => Wf S θ * (ε * normCount gaussLattice (4 * R ^ 2))) := by
          refine avg_mono (continuous_finsetSum _ fun n _ => (cWh n).mul continuous_const)
            ((continuous_Wf S).mul continuous_const) fun θ => ?_
          have : ∑ n ∈ normsUpTo gaussLattice (4 * R ^ 2),
              Wf S θ * hf μ ε n θ * ((r gaussLattice n : ℝ))⁻¹
              = Wf S θ * ∑ n ∈ normsUpTo gaussLattice (4 * R ^ 2),
                hf μ ε n θ / r gaussLattice n := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (key θ) (Wf_nonneg _ _)
      _ = ε * S.card * normCount gaussLattice (4 * R ^ 2) := by
          rw [avg_mul_const_real, avg_Wf hSL]; ring
  · intro n _
    have hT := T_sub_eq hSL hμL n
    have hb : avg (fun θ => Wf S θ * (-(ε * r gaussLattice n)) - Wf S θ * hf μ ε n θ)
        ≤ avg (fun θ => Wf S θ * (1 - mf μ θ) * (Sn gaussLattice n θ).re) := by
      refine avg_mono
        (((continuous_Wf S).mul continuous_const).sub
          ((continuous_Wf S).mul (continuous_hf μ ε n)))
        (((continuous_Wf S).mul (continuous_const.sub (continuous_mf μ))).mul
          (Complex.continuous_re.comp (continuous_Sn n))) fun θ => ?_
      obtain ⟨hm0, hm1⟩ := mf_bounds hμ0 hμ1 θ
      have h1 : (1 - mf μ θ) * ‖Sn gaussLattice n θ‖ - ε * r gaussLattice n ≤ hf μ ε n θ :=
        le_max_right _ _
      have h2 : -‖Sn gaussLattice n θ‖ ≤ (Sn gaussLattice n θ).re :=
        (abs_le.mp (Complex.abs_re_le_norm _)).1
      have h3 : -((1 - mf μ θ) * ‖Sn gaussLattice n θ‖)
          ≤ (1 - mf μ θ) * (Sn gaussLattice n θ).re := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left (h3.trans' (neg_le_neg (sub_le_iff_le_add.mp h1)))
        (Wf_nonneg S θ)
      nlinarith [h4]
    rw [avg_sub (f := fun θ => Wf S θ * (-(ε * r gaussLattice n)))
      (g := fun θ => Wf S θ * hf μ ε n θ) ((continuous_Wf S).mul continuous_const)
      ((continuous_Wf S).mul (continuous_hf μ ε n)), avg_mul_const_real, avg_Wf hSL] at hb
    beta_reduce
    linarith

end Main

end RedProof

namespace HRProof

open Finset

/-! ## Multiplicative functions given by local weights -/

/-- The multiplicative function with local weights: `Fa a n = ∏_{p ∣ n} a p (v_p(n))`. -/
noncomputable def Fa (a : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, a p (n.factorization p)

theorem Fa_one (a : ℕ → ℕ → ℝ) : Fa a 1 = 1 := by simp [Fa]

theorem Fa_mul (a : ℕ → ℕ → ℝ) {m n : ℕ} (h : Nat.Coprime m n) :
    Fa a (m * n) = Fa a m * Fa a n := by
  by_cases hm : m = 0
  · simp [Fa, hm]
  by_cases hn : n = 0
  · simp [Fa, hn]
  simp only [Fa, hm, hn, mul_eq_zero, or_self, if_false]
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpm := Nat.mem_primeFactors.mp hp
    have hpn : ¬ p ∣ n := fun hd =>
      hpm.1.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h hpm.2.1 hd)
    rw [Nat.factorization_mul hm hn, add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpn, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpn := Nat.mem_primeFactors.mp hp
    have hpm : ¬ p ∣ m := fun hd =>
      hpn.1.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h hd hpn.2.1)
    rw [Nat.factorization_mul hm hn, add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpm, zero_add]

theorem Fa_prime_pow (a : ℕ → ℕ → ℝ) {p ν : ℕ} (hp : p.Prime) (hν : ν ≠ 0) :
    Fa a (p ^ ν) = a p ν := by
  simp [Fa, hp.ne_zero, Nat.primeFactors_prime_pow hν hp, hp.factorization_pow]

theorem Fa_nonneg {a : ℕ → ℕ → ℝ} (ha0 : ∀ p ν, 0 ≤ a p ν) (n : ℕ) : 0 ≤ Fa a n := by
  unfold Fa
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun p _ => ha0 _ _

/-! ## The two hypotheses of the Halberstam–Richert inequality -/

theorem A_bound {a : ℕ → ℕ → ℝ} (ha2 : ∀ p ν, a p ν ≤ 2) {y : ℝ}
    (hy : 0 ≤ y) :
    ∑ p ∈ (Icc 0 ⌊y⌋₊).filter Nat.Prime, Fa a p * Real.log p ≤ 2 * Real.log 4 * y := by
  calc ∑ p ∈ (Icc 0 ⌊y⌋₊).filter Nat.Prime, Fa a p * Real.log p
      ≤ ∑ p ∈ (Icc 0 ⌊y⌋₊).filter Nat.Prime, 2 * Real.log p := by
        refine sum_le_sum fun p hp => ?_
        have hpp := (mem_filter.mp hp).2
        have : Fa a p = a p 1 := by simpa using Fa_prime_pow a hpp one_ne_zero
        rw [this]
        exact mul_le_mul_of_nonneg_right (ha2 p 1)
          (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
    _ = 2 * Chebyshev.theta y := by rw [← mul_sum, Chebyshev.theta_eq_sum_Icc]
    _ ≤ 2 * Real.log 4 * y := by
        have := Chebyshev.theta_le_log4_mul_x hy
        nlinarith

theorem summable_log_div_sq : Summable fun n : ℕ => Real.log n / (n : ℝ) ^ 2 := by
  have hs : Summable fun n : ℕ => 2 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · exact div_nonneg (Real.log_natCast_nonneg n) (by positivity)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : Real.log n ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have := Real.log_le_rpow_div hn'.le (show (0 : ℝ) < 1 / 2 by norm_num)
        linarith
      have h2 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ 2 := by
        rw [← Real.rpow_add hn', show (1 / 2 : ℝ) + 3 / 2 = (2 : ℕ) by norm_num,
          Real.rpow_natCast]
      have h3 : (0 : ℝ) < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn' _
      rw [div_le_iff₀ (by positivity), ← h2]
      calc Real.log n ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := h1
        _ = 2 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
            field_simp

theorem summable_mul_half_pow : Summable fun ν : ℕ => (ν : ℝ) * (1 / 2 : ℝ) ^ ν := by
  have := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)
  simpa using this

theorem B_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℕ → ℕ → ℝ, (∀ p ν, 0 ≤ a p ν) → (∀ p ν, a p ν ≤ 2) →
    ∀ F : Finset (ℕ × ℕ), (∀ q ∈ F, q.1.Prime ∧ 2 ≤ q.2) →
      ∑ q ∈ F, Fa a (q.1 ^ q.2) * Real.log ((q.1 : ℝ) ^ q.2) / (q.1 : ℝ) ^ q.2 ≤ B := by
  set u : ℕ → ℝ := fun n => Real.log n / (n : ℝ) ^ 2 with hu
  set v : ℕ → ℝ := fun ν => (ν : ℝ) * (1 / 2 : ℝ) ^ ν with hv
  have hu0 : ∀ n, 0 ≤ u n := fun n => div_nonneg (Real.log_natCast_nonneg n) (by positivity)
  have hv0 : ∀ n, 0 ≤ v n := fun n => by simp only [hv]; positivity
  have su : Summable u := summable_log_div_sq
  have sv : Summable v := summable_mul_half_pow
  refine ⟨8 * ((∑' n, u n) * ∑' n, v n),
    mul_nonneg (by norm_num) (mul_nonneg (tsum_nonneg hu0) (tsum_nonneg hv0)), ?_⟩
  intro a ha0 ha2 F hF
  have hterm : ∀ q ∈ F, Fa a (q.1 ^ q.2) * Real.log ((q.1 : ℝ) ^ q.2) / (q.1 : ℝ) ^ q.2
      ≤ 8 * (u q.1 * v q.2) := by
    rintro ⟨p, ν⟩ hq
    obtain ⟨hp, hν⟩ := hF _ hq
    simp only at hp hν ⊢
    obtain ⟨k, rfl⟩ : ∃ k, ν = k + 2 := ⟨ν - 2, by omega⟩
    rw [Fa_prime_pow a hp (by omega), Real.log_pow]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hL : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hpk : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hp2 k
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hnum : 0 ≤ ((k + 2 : ℕ) : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) hL
    calc a p (k + 2) * (((k + 2 : ℕ) : ℝ) * Real.log p) / (p : ℝ) ^ (k + 2)
        ≤ 2 * (((k + 2 : ℕ) : ℝ) * Real.log p) / (p : ℝ) ^ (k + 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (ha2 _ _) hnum) (by positivity)
      _ ≤ 2 * (((k + 2 : ℕ) : ℝ) * Real.log p) / ((2 : ℝ) ^ k * (p : ℝ) ^ 2) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          rw [pow_add]
          exact mul_le_mul_of_nonneg_right hpk (by positivity)
      _ = 8 * (u p * v (k + 2)) := by
          simp only [hu, hv]
          rw [pow_add, one_div, inv_pow, inv_pow]
          field_simp
          ring
  calc ∑ q ∈ F, Fa a (q.1 ^ q.2) * Real.log ((q.1 : ℝ) ^ q.2) / (q.1 : ℝ) ^ q.2
      ≤ ∑ q ∈ F, 8 * (u q.1 * v q.2) := sum_le_sum hterm
    _ ≤ ∑ q ∈ F.image Prod.fst ×ˢ F.image Prod.snd, 8 * (u q.1 * v q.2) := by
        refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ =>
          mul_nonneg (by norm_num) (mul_nonneg (hu0 _) (hv0 _))
        exact mem_product.mpr ⟨mem_image_of_mem _ hq, mem_image_of_mem _ hq⟩
    _ = 8 * ((∑ n ∈ F.image Prod.fst, u n) * ∑ n ∈ F.image Prod.snd, v n) := by
        rw [← mul_sum, sum_product, sum_mul_sum]
    _ ≤ 8 * ((∑' n, u n) * ∑' n, v n) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul (su.sum_le_tsum _ fun n _ => hu0 n) (sv.sum_le_tsum _ fun n _ => hv0 n)
          (sum_nonneg fun n _ => hv0 n) (tsum_nonneg hu0)

/-! ## The Euler product bound -/

theorem local_le {a : ℕ → ℕ → ℝ} (ha0 : ∀ p ν, 0 ≤ a p ν) (ha2 : ∀ p ν, a p ν ≤ 2) {p : ℕ}
    (hp : p.Prime) (ν : ℕ) :
    0 ≤ Fa a (p ^ ν) / (p : ℝ) ^ ν ∧ Fa a (p ^ ν) / (p : ℝ) ^ ν ≤ 2 * (1 / (p : ℝ)) ^ ν := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  refine ⟨div_nonneg (Fa_nonneg ha0 _) (by positivity), ?_⟩
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · rw [pow_zero, Fa_one]; norm_num
  · rw [Fa_prime_pow a hp hν.ne']; exact ha2 _ _

theorem summable_half_geom {p : ℕ} (hp : p.Prime) :
    Summable fun ν : ℕ => 2 * (1 / (p : ℝ)) ^ ν := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left 2
  rw [div_lt_one (by linarith)]; linarith

theorem summable_local {a : ℕ → ℕ → ℝ} (ha0 : ∀ p ν, 0 ≤ a p ν) (ha2 : ∀ p ν, a p ν ≤ 2) {p : ℕ}
    (hp : p.Prime) : Summable fun ν : ℕ => Fa a (p ^ ν) / (p : ℝ) ^ ν :=
  Summable.of_nonneg_of_le (fun ν => (local_le ha0 ha2 hp ν).1)
    (fun ν => (local_le ha0 ha2 hp ν).2) (summable_half_geom hp)

theorem euler_bound {a : ℕ → ℕ → ℝ} (ha0 : ∀ p ν, 0 ≤ a p ν) (ha2 : ∀ p ν, a p ν ≤ 2) (N : ℕ)
    (E : ℕ → ℝ) (hE : ∀ p, p.Prime → ∑' ν : ℕ, Fa a (p ^ ν) / (p : ℝ) ^ ν ≤ E p) :
    ∑ n ∈ Icc 1 N, Fa a n / n ≤ ∏ p ∈ (Icc 0 N).filter Nat.Prime, E p := by
  classical
  set g : ℕ → ℝ := fun n => Fa a n / n with hg
  have hg1 : g 1 = 1 := by simp [hg, Fa_one]
  have hgmul : ∀ {m n : ℕ}, Nat.Coprime m n → g (m * n) = g m * g n := by
    intro m n h
    simp only [hg]
    rw [Fa_mul a h]; push_cast; rw [mul_div_mul_comm]
  have hgpow : ∀ {p : ℕ} (ν : ℕ), g (p ^ ν) = Fa a (p ^ ν) / (p : ℝ) ^ ν := by
    intro p ν; simp only [hg]; push_cast; rfl
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun ν : ℕ => ‖g (p ^ ν)‖) := by
    intro p hp
    refine (summable_local ha0 ha2 hp).congr fun ν => ?_
    rw [hgpow, Real.norm_of_nonneg (local_le ha0 ha2 hp ν).1]
  obtain ⟨-, hs⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hg1 hgmul hsum (Icc 0 N)
  have hmem : ∀ n ∈ Icc 1 N, n ∈ Nat.factoredNumbers (Icc 0 N) := by
    intro n hn
    rw [mem_Icc] at hn
    rw [Nat.mem_factoredNumbers']
    intro p _ hpn
    rw [mem_Icc]
    exact ⟨Nat.zero_le _, (Nat.le_of_dvd (by omega) hpn).trans hn.2⟩
  have h1 : ∑ n ∈ Icc 1 N, g n
      = ∑ m ∈ (Icc 1 N).subtype (· ∈ Nat.factoredNumbers (Icc 0 N)), g m := by
    rw [Finset.sum_subtype_eq_sum_filter, Finset.filter_true_of_mem hmem]
  calc ∑ n ∈ Icc 1 N, Fa a n / n = ∑ n ∈ Icc 1 N, g n := rfl
    _ ≤ ∏ p ∈ (Icc 0 N).filter Nat.Prime, ∑' ν : ℕ, g (p ^ ν) := by
        rw [h1]
        exact sum_le_hasSum _ (fun m _ => div_nonneg (Fa_nonneg ha0 _) (Nat.cast_nonneg _)) hs
    _ ≤ ∏ p ∈ (Icc 0 N).filter Nat.Prime, E p := by
        refine Finset.prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
        · exact tsum_nonneg fun ν => by
            rw [hgpow]; exact (local_le ha0 ha2 (mem_filter.mp hp).2 ν).1
        · simp_rw [hgpow]
          exact hE p (mem_filter.mp hp).2

/-- The local Euler factor: if `f(p^ν) p^{-ν} ≤ α [ν = 0] + β [ν = 1] + γ p^{-ν}`, then
`Σ_ν f(p^ν) p^{-ν} ≤ α + β + γ (1 - 1/p)^{-1}`. -/
theorem local_bound {a : ℕ → ℕ → ℝ} (ha0 : ∀ p ν, 0 ≤ a p ν) (ha2 : ∀ p ν, a p ν ≤ 2) {p : ℕ}
    (hp : p.Prime) (α β γ : ℝ) (h0 : 1 ≤ α + γ) (h1 : a p 1 / p ≤ β + γ / p)
    (h2 : ∀ ν, 2 ≤ ν → a p ν ≤ γ) :
    ∑' ν : ℕ, Fa a (p ^ ν) / (p : ℝ) ^ ν ≤ α + β + γ * (1 - 1 / (p : ℝ))⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr0 : (0 : ℝ) ≤ 1 / p := by positivity
  have hr1 : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hS : HasSum (fun ν : ℕ => (if ν = 0 then α else 0) + (if ν = 1 then β else 0)
      + γ * (1 / (p : ℝ)) ^ ν) (α + β + γ * (1 - 1 / (p : ℝ))⁻¹) :=
    ((hasSum_ite_eq 0 α).add (hasSum_ite_eq 1 β)).add
      ((hasSum_geometric_of_lt_one hr0 hr1).mul_left γ)
  refine hasSum_le (fun ν => ?_) (summable_local ha0 ha2 hp).hasSum hS
  rcases Nat.lt_or_ge ν 2 with hν | hν
  · interval_cases ν
    · simp [Fa_one]; linarith
    · rw [Fa_prime_pow a hp one_ne_zero]
      simp only [pow_one, one_ne_zero, if_false, if_true, zero_add]
      have : γ * (1 / (p : ℝ)) = γ / p := by ring
      rw [this]; exact h1
  · rw [Fa_prime_pow a hp (by omega), if_neg (by omega), if_neg (by omega), zero_add, zero_add,
      one_div, inv_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (h2 ν hν) (by positivity)

/-! ## The classical inputs -/

/-- **The Halberstam–Richert inequality** in the form of Hall and Tenenbaum, *Divisors*
(Cambridge Tracts 90, 1988), Theorem 01, as it is quoted in the proof of Lemma `ds:lem:HR`:
if `f ≥ 0` is multiplicative, `Σ_{p ≤ y} f(p) log p ≤ A y` for all `y ≥ 0`, and
`Σ_p Σ_{ν ≥ 2} f(p^ν) log(p^ν) / p^ν ≤ B`, then
`Σ_{n ≤ x} f(n) ≤ (A + B + 1) (x / log x) Σ_{n ≤ x} f(n)/n` for `x > 1`.
(The double series has nonnegative terms; it is bounded by `B` if and only if all its finite
partial sums are.)

Hypothesis, not proved here. -/
def HalberstamRichertInequality : Prop :=
  ∀ (f : ℕ → ℝ) (A B : ℝ), (∀ n, 0 ≤ f n) → f 1 = 1 →
    (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) →
    (∀ y : ℝ, 0 ≤ y → ∑ p ∈ (Icc 0 ⌊y⌋₊).filter Nat.Prime, f p * Real.log p ≤ A * y) →
    (∀ F : Finset (ℕ × ℕ), (∀ q ∈ F, q.1.Prime ∧ 2 ≤ q.2) →
      ∑ q ∈ F, f (q.1 ^ q.2) * Real.log ((q.1 : ℝ) ^ q.2) / (q.1 : ℝ) ^ q.2 ≤ B) →
    ∀ x : ℝ, 1 < x →
      ∑ n ∈ Icc 1 ⌊x⌋₊, f n ≤ (A + B + 1) * (x / Real.log x) * ∑ n ∈ Icc 1 ⌊x⌋₊, f n / n

/-- **Mertens' theorem for the primes `≡ 1 (mod 4)`**, upper bound:
`Σ_{p ≤ x, p ≡ 1 (4)} 1/p ≤ ½ log log x + C` (Mertens 1874 for progressions; Landau,
*Handbuch*, §110; Montgomery–Vaughan, *Multiplicative number theory I*, Exercise 4.3.4/Cor. 4.12).

Hypothesis, not proved here. -/
def MertensOneModFour : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∑ p ∈ (Icc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 4 = 1), 1 / (p : ℝ)
      ≤ 1 / 2 * Real.log (Real.log x) + C

/-! ## The product over the primes that does not depend on `𝒫` -/

/-- An upper bound for the Euler factor at `p` of the indicator function of `𝒩`. -/
noncomputable def G (p : ℕ) : ℝ :=
  Real.exp ((if p % 4 = 1 then 1 / (p : ℝ) else 0) + 8 / (p : ℝ) ^ 2)

theorem G_pos (p : ℕ) : 0 < G p := Real.exp_pos _

theorem prod_G_le (hM : MertensOneModFour) : ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 2 ≤ X →
    ∏ p ∈ (Icc 0 ⌊X⌋₊).filter Nat.Prime, G p ≤ K * Real.sqrt (Real.log X) := by
  obtain ⟨C, hC⟩ := hM
  have hs : Summable fun n : ℕ => 1 / (n : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  refine ⟨Real.exp (C + 8 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2), (Real.exp_pos _).le, fun X hX => ?_⟩
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  simp only [G]
  rw [← Real.exp_sum, Finset.sum_add_distrib, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlog,
    ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : ∑ p ∈ (Icc 0 ⌊X⌋₊).filter Nat.Prime, (if p % 4 = 1 then 1 / (p : ℝ) else 0)
      = ∑ p ∈ (Icc 0 ⌊X⌋₊).filter (fun p => p.Prime ∧ p % 4 = 1), 1 / (p : ℝ) := by
    rw [← Finset.sum_filter, Finset.filter_filter]
  have h2 : ∑ p ∈ (Icc 0 ⌊X⌋₊).filter Nat.Prime, 8 / (p : ℝ) ^ 2
      ≤ 8 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
    have : ∑ p ∈ (Icc 0 ⌊X⌋₊).filter Nat.Prime, 8 / (p : ℝ) ^ 2
        = 8 * ∑ p ∈ (Icc 0 ⌊X⌋₊).filter Nat.Prime, 1 / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; exact sum_congr rfl fun p _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun n _ => by positivity) (by norm_num)
  rw [h1]
  have := hC X hX
  linarith

/-! ## The lower bound for `𝒩(X)` from Landau's theorem -/

theorem one_le_normCount {X : ℝ} (hX : 1 ≤ X) : 1 ≤ normCount gaussLattice X := by
  unfold normCount
  refine Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
    ((Set.ncard_pos (finite_norms_le gaussLattice X)).mpr ⟨1, ?_, by simpa using hX⟩))
  exact mem_normSet_gauss.mpr ⟨le_refl 1, 1, 0, by norm_num⟩

theorem landau_lower (hL : Classical.LandauTheorem) : ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, 2 ≤ X →
    c * (X / Real.sqrt (Real.log X)) ≤ normCount gaussLattice X := by
  have hLpos : 0 < Real.pi / 4 * cSq := by
    have := cTri_pos.trans cTri_lt_cSq
    positivity
  set L := Real.pi / 4 * cSq with hLdef
  have hev := hL.eventually (lt_mem_nhds (half_lt_self hLpos))
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hev
  set X₂ := max X₁ 2 with hX₂
  have hX₂2 : (2 : ℝ) ≤ X₂ := le_max_right _ _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hl2
  refine ⟨min (L / 2) (Real.sqrt (Real.log 2) / X₂), lt_min (by linarith) (by positivity), ?_⟩
  intro X hX
  have hlog : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hsq : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log X) := Real.sqrt_le_sqrt hlog
  have hw : 0 < Real.sqrt (Real.log X) := lt_of_lt_of_le hs2 hsq
  have hXpos : 0 < X := by linarith
  have hq : 0 ≤ X / Real.sqrt (Real.log X) := by positivity
  rcases le_or_gt X₂ X with h | h
  · have h1 := hX₁ X ((le_max_left _ _).trans h)
    have h2 : L / 2 * (X / Real.sqrt (Real.log X)) ≤ normCount gaussLattice X := by
      rw [lt_div_iff₀ hXpos] at h1
      rw [← mul_div_assoc, div_le_iff₀ hw]
      exact h1.le
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hq) h2
  · have h1 : (1 : ℝ) ≤ normCount gaussLattice X := by
      exact_mod_cast one_le_normCount (by linarith : (1 : ℝ) ≤ X)
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hq) (le_trans ?_ h1)
    rw [div_mul_div_comm, div_le_one (by positivity)]
    nlinarith

/-! ## The general upper bound -/

theorem generic_bound (hHR : HalberstamRichertInequality) (hM : MertensOneModFour)
    (hL : Classical.LandauTheorem) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℕ → ℕ → ℝ) (Φ : ℕ → ℝ), (∀ p ν, 0 ≤ a p ν) → (∀ p ν, a p ν ≤ 2) →
      (∀ p, 0 ≤ Φ p) →
      (∀ p, p.Prime → ∑' ν : ℕ, Fa a (p ^ ν) / (p : ℝ) ^ ν ≤ G p * Φ p) →
      ∀ X : ℝ, 2 ≤ X → ∑ n ∈ Icc 1 ⌊X⌋₊, Fa a n
        ≤ C * normCount gaussLattice X * ∏ p ∈ (Icc 0 ⌊X⌋₊).filter Nat.Prime, Φ p := by
  obtain ⟨B, hB0, hB⟩ := B_bound
  obtain ⟨K, hK0, hK⟩ := prod_G_le hM
  obtain ⟨c, hc, hcl⟩ := landau_lower hL
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hA' : 0 ≤ 2 * Real.log 4 + B + 1 := by linarith
  refine ⟨(2 * Real.log 4 + B + 1) * K / c, by positivity, ?_⟩
  intro a Φ ha0 ha2 hΦ hloc X hX
  have h1 := hHR (Fa a) (2 * Real.log 4) B (Fa_nonneg ha0) (Fa_one a) (fun m n h => Fa_mul a h)
    (fun y hy => A_bound ha2 hy) (hB a ha0 ha2) X (by linarith)
  have h2 := euler_bound ha0 ha2 ⌊X⌋₊ (fun p => G p * Φ p) hloc
  rw [Finset.prod_mul_distrib] at h2
  have h3 := hK X hX
  have h4 := hcl X hX
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  set w := Real.sqrt (Real.log X) with hwdef
  have hw : 0 < w := Real.sqrt_pos.mpr hlog
  have hw2 : Real.log X = w ^ 2 := (Real.sq_sqrt hlog.le).symm
  rw [hw2] at h1
  set PΦ := ∏ p ∈ (Icc 0 ⌊X⌋₊).filter Nat.Prime, Φ p with hPΦ
  set PG := ∏ p ∈ (Icc 0 ⌊X⌋₊).filter Nat.Prime, G p with hPG
  have hPΦ0 : 0 ≤ PΦ := Finset.prod_nonneg fun p _ => hΦ p
  have hXpos : 0 < X := by linarith
  have h5 : ∑ n ∈ Icc 1 ⌊X⌋₊, Fa a n / n ≤ K * w * PΦ :=
    le_trans h2 (mul_le_mul_of_nonneg_right h3 hPΦ0)
  have h6 : X / w ≤ normCount gaussLattice X / c := by
    rw [le_div_iff₀ hc]; linarith
  calc ∑ n ∈ Icc 1 ⌊X⌋₊, Fa a n
      ≤ (2 * Real.log 4 + B + 1) * (X / w ^ 2) * ∑ n ∈ Icc 1 ⌊X⌋₊, Fa a n / n := h1
    _ ≤ (2 * Real.log 4 + B + 1) * (X / w ^ 2) * (K * w * PΦ) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = (2 * Real.log 4 + B + 1) * K * PΦ * (X / w) := by field_simp
    _ ≤ (2 * Real.log 4 + B + 1) * K * PΦ * (normCount gaussLattice X / c) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = (2 * Real.log 4 + B + 1) * K / c * normCount gaussLattice X * PΦ := by ring

/-! ## The two functions of Lemma `ds:lem:HR` -/

section Specific

open _root_.Classical

theorem mem_normSet_iff {n : ℕ} :
    n ∈ normSet gaussLattice ↔
      n ≠ 0 ∧ ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (n.factorization q) := by
  have h : (∀ q ∈ n.primeFactors, q % 4 = 3 → Even (n.factorization q))
      ↔ ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n) := by
    refine forall₂_congr fun q hq => ?_
    rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hq), Nat.padicValNat_def]
  rw [mem_normSet_gauss, h, ← Nat.eq_sq_add_sq_iff]
  refine and_congr Nat.one_le_iff_ne_zero ⟨?_, ?_⟩
  · rintro ⟨a, b, h⟩
    refine ⟨a.natAbs, b.natAbs, ?_⟩
    zify
    rw [h]
    simp [sq_abs]
  · rintro ⟨x, y, h⟩
    exact ⟨x, y, by exact_mod_cast h⟩

/-- Local weights of `1_𝒩(n) y^{ω_𝒫(n)}`. -/
noncomputable def a₁ (P : Set ℕ) (y : ℝ) (p ν : ℕ) : ℝ :=
  if p % 4 = 3 then (if Even ν then 1 else 0) else if p ∈ P then y else 1

/-- Local weights of `1_𝒩(n) 2^{-ω*_𝒫(n)}`. -/
noncomputable def a₂ (P : Set ℕ) (p ν : ℕ) : ℝ :=
  if p % 4 = 3 then (if Even ν then 1 else 0) else if p ∈ P ∧ ν = 1 then (2 : ℝ)⁻¹ else 1

theorem a₁_bounds (P : Set ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy2 : y ≤ 2) (p ν : ℕ) :
    0 ≤ a₁ P y p ν ∧ a₁ P y p ν ≤ 2 := by
  unfold a₁; split_ifs <;> constructor <;> norm_num <;> assumption

theorem a₂_bounds (P : Set ℕ) (p ν : ℕ) : 0 ≤ a₂ P p ν ∧ a₂ P p ν ≤ 2 := by
  unfold a₂; split_ifs <;> constructor <;> norm_num

theorem Fa_eq_zero_of_not_mem {a : ℕ → ℕ → ℝ}
    (ha : ∀ p ν, p % 4 = 3 → ¬ Even ν → a p ν = 0) {n : ℕ} (hn : n ∉ normSet gaussLattice) :
    Fa a n = 0 := by
  unfold Fa
  split_ifs with h0
  · rfl
  · rw [mem_normSet_iff] at hn
    push Not at hn
    obtain ⟨q, hq, h3, hodd⟩ := hn h0
    exact Finset.prod_eq_zero hq (ha q _ h3 (Nat.not_even_iff_odd.mpr hodd))

theorem Fa_a₁ {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1) (y : ℝ) (n : ℕ) :
    (if n ∈ normSet gaussLattice then y ^ omegaP P n else 0) = Fa (a₁ P y) n := by
  split_ifs with hn
  · obtain ⟨h0, hev⟩ := mem_normSet_iff.mp hn
    unfold Fa omegaP
    rw [if_neg h0, ← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun p hp => ?_
    unfold a₁
    by_cases h3 : p % 4 = 3
    · have hpP : p ∉ P := fun h => by have := (hP p h).2; omega
      rw [if_pos h3, if_pos (hev p hp h3), if_neg hpP]
    · rw [if_neg h3]
  · rw [Fa_eq_zero_of_not_mem (fun p ν h3 hodd => by unfold a₁; rw [if_pos h3, if_neg hodd]) hn]

theorem Fa_a₂ {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1) (n : ℕ) :
    (if n ∈ normSet gaussLattice then (2 : ℝ)⁻¹ ^ omegaStarP P n else 0) = Fa (a₂ P) n := by
  split_ifs with hn
  · obtain ⟨h0, hev⟩ := mem_normSet_iff.mp hn
    unfold Fa omegaStarP
    rw [if_neg h0, ← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun p hp => ?_
    unfold a₂
    by_cases h3 : p % 4 = 3
    · have hpP : ¬ (p ∈ P ∧ n.factorization p = 1) := fun h => by
        have := (hP p h.1).2; omega
      rw [if_pos h3, if_pos (hev p hp h3), if_neg hpP]
    · rw [if_neg h3]
  · rw [Fa_eq_zero_of_not_mem (fun p ν h3 hodd => by unfold a₂; rw [if_pos h3, if_neg hodd]) hn]

/-! ### The local factors -/

theorem inv_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    (1 - u)⁻¹ ≤ 1 + u + 2 * u ^ 2 := by
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith [mul_nonneg hu0 hu0, mul_nonneg (mul_nonneg hu0 hu0) (sub_nonneg.mpr hu)]

theorem prime_inv_bounds {p : ℕ} (hp : p.Prime) : 0 < 1 / (p : ℝ) ∧ 1 / (p : ℝ) ≤ 1 / 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hp2⟩

theorem inv_one_sub_le_G {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) :
    (1 - 1 / (p : ℝ))⁻¹ ≤ G p := by
  obtain ⟨hu0, hu⟩ := prime_inv_bounds hp
  have hinv := inv_one_sub_le hu0.le hu
  have hsq : 8 / (p : ℝ) ^ 2 = 8 * (1 / (p : ℝ)) ^ 2 := by ring
  unfold G
  rw [hsq, if_pos h1]
  have := Real.add_one_le_exp (1 / (p : ℝ) + 8 * (1 / (p : ℝ)) ^ 2)
  nlinarith [mul_nonneg hu0.le hu0.le]

/-- The Euler factor at a prime that is not in `𝒫` (weights `1_𝒩`). -/
theorem local_plain {a : ℕ → ℕ → ℝ} (ha0 : ∀ p ν, 0 ≤ a p ν) (ha2 : ∀ p ν, a p ν ≤ 2) {p : ℕ}
    (hp : p.Prime) (h3 : p % 4 = 3 → a p 1 = 0) (h1 : ∀ ν, a p ν ≤ 1) :
    ∑' ν : ℕ, Fa a (p ^ ν) / (p : ℝ) ^ ν ≤ G p := by
  obtain ⟨hu0, hu⟩ := prime_inv_bounds hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hinv := inv_one_sub_le hu0.le hu
  by_cases hp3 : p % 4 = 3
  · have hb := local_bound ha0 ha2 hp 0 (-(1 / (p : ℝ))) 1 (by norm_num)
      (by rw [h3 hp3]; simp) (fun ν _ => h1 ν)
    have hsq : 8 / (p : ℝ) ^ 2 = 8 * (1 / (p : ℝ)) ^ 2 := by ring
    unfold G
    rw [hsq, if_neg (by omega), zero_add]
    have := Real.add_one_le_exp (8 * (1 / (p : ℝ)) ^ 2)
    nlinarith [mul_nonneg hu0.le hu0.le]
  · have hb := local_bound ha0 ha2 hp 0 0 1 (by norm_num)
      (by rw [zero_add]; exact div_le_div_of_nonneg_right (h1 1) hp0.le) (fun ν _ => h1 ν)
    rw [zero_add, zero_add, one_mul] at hb
    by_cases hp1 : p % 4 = 1
    · exact hb.trans (inv_one_sub_le_G hp hp1)
    · have hp2 : p = 2 := by
        rcases hp.eq_two_or_odd with h | h
        · exact h
        · omega
      subst hp2
      refine hb.trans ?_
      unfold G
      have := Real.add_one_le_exp ((if 2 % 4 = 1 then 1 / ((2 : ℕ) : ℝ) else 0)
        + 8 / ((2 : ℕ) : ℝ) ^ 2)
      norm_num at this ⊢
      linarith

/-- The Euler factor of `1_𝒩 y^{ω_𝒫}` at `p ∈ 𝒫`. -/
theorem local_P1 {a : ℕ → ℕ → ℝ} (ha0 : ∀ p ν, 0 ≤ a p ν) (ha2 : ∀ p ν, a p ν ≤ 2) {p : ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1) {y : ℝ} (hy0 : 0 ≤ y) (ha : ∀ ν, a p ν = y) :
    ∑' ν : ℕ, Fa a (p ^ ν) / (p : ℝ) ^ ν ≤ G p * (1 - (1 - y) / p) := by
  obtain ⟨hu0, hu⟩ := prime_inv_bounds hp
  have hb := local_bound ha0 ha2 hp (1 - y) 0 y (by linarith)
    (by rw [ha 1, zero_add]) (fun ν _ => (ha ν).le)
  have hG := inv_one_sub_le_G hp hp1
  have e : (1 - y) + 0 + y * (1 - 1 / (p : ℝ))⁻¹
      = (1 - 1 / (p : ℝ))⁻¹ * (1 - (1 - y) * (1 / (p : ℝ))) := by
    have : (1 - 1 / (p : ℝ)) ≠ 0 := by linarith
    field_simp
    ring
  have hΦ : 0 ≤ 1 - (1 - y) * (1 / (p : ℝ)) := by nlinarith
  rw [e] at hb
  rw [div_eq_mul_one_div (1 - y)]
  exact hb.trans (mul_le_mul_of_nonneg_right hG hΦ)

/-- The Euler factor of `1_𝒩 2^{-ω*_𝒫}` at `p ∈ 𝒫`. -/
theorem local_P2 {a : ℕ → ℕ → ℝ} (ha0 : ∀ p ν, 0 ≤ a p ν) (ha2 : ∀ p ν, a p ν ≤ 2) {p : ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1) (ha1 : a p 1 = 2⁻¹) (ha : ∀ ν, a p ν ≤ 1) :
    ∑' ν : ℕ, Fa a (p ^ ν) / (p : ℝ) ^ ν
      ≤ G p * (1 - 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2)) := by
  obtain ⟨hu0, hu⟩ := prime_inv_bounds hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hb := local_bound ha0 ha2 hp 0 (-(1 / (2 * (p : ℝ)))) 1 (by norm_num)
    (by rw [ha1]; apply le_of_eq; field_simp; ring) (fun ν _ => ha ν)
  have hG := inv_one_sub_le_G hp hp1
  have e : (0 : ℝ) + -(1 / (2 * (p : ℝ))) + 1 * (1 - 1 / (p : ℝ))⁻¹
      = (1 - 1 / (p : ℝ))⁻¹ * (1 - 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2)) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    have hinv : (1 - 1 / (p : ℝ))⁻¹ = p / (p - 1) := by field_simp
    rw [hinv]
    field_simp
    ring
  have hΦ : 0 ≤ 1 - 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2) := by
    have h1 : 1 / (2 * (p : ℝ)) = 1 / (p : ℝ) / 2 := by field_simp
    have h2 : 0 ≤ 1 / (2 * (p : ℝ) ^ 2) := by positivity
    rw [h1]; linarith
  rw [e] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hG hΦ)

theorem sum_normsUpTo_eq {f : ℕ → ℝ} {g : ℕ → ℝ}
    (h : ∀ n, (if n ∈ normSet gaussLattice then f n else 0) = g n) (h0 : g 0 = 0) (X : ℝ) :
    ∑ n ∈ normsUpTo gaussLattice X, f n = ∑ n ∈ Icc 1 ⌊X⌋₊, g n := by
  unfold normsUpTo
  rw [Finset.sum_filter, Finset.sum_congr rfl fun n _ => h n]
  symm
  refine Finset.sum_subset (fun n hn => ?_) fun n hn hn' => ?_
  · rw [mem_Icc] at hn; rw [mem_range]; omega
  · rw [mem_range] at hn; rw [mem_Icc] at hn'
    have : n = 0 := by omega
    rw [this, h0]

theorem prod_P_eq {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1) (φ : ℕ → ℝ) (N : ℕ) :
    ∏ p ∈ (Icc 0 N).filter Nat.Prime, (if p ∈ P then φ p else 1)
      = ∏ p ∈ (Finset.range (N + 1)).filter (fun p => p ∈ P), φ p := by
  rw [← Finset.prod_filter, Finset.filter_filter]
  congr 1
  ext p
  simp only [mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨h, -, hp⟩; exact ⟨by omega, hp⟩
  · rintro ⟨h, hp⟩; exact ⟨⟨Nat.zero_le _, by omega⟩, (hP p hp).1, hp⟩

/-- **Lemma `ds:lem:HR`**, deduced as in the paper from the Halberstam–Richert inequality,
Mertens' theorem for the primes `≡ 1 (mod 4)` and Landau's theorem (the lower bound
`𝒩(X) ≫ X / √(log X)`), with Chebyshev's bound `θ(y) ≤ (log 4) y` from Mathlib. -/
theorem halberstamRichertLemma_of (hHR : HalberstamRichertInequality) (hM : MertensOneModFour)
    (hL : Classical.LandauTheorem) : HalberstamRichertLemma := by
  obtain ⟨C, -, hC⟩ := generic_bound hHR hM hL
  refine ⟨C, ?_⟩
  intro P y X hP hy0 hy2 hX
  constructor
  · have hloc : ∀ p : ℕ, p.Prime → ∑' ν : ℕ, Fa (a₁ P y) (p ^ ν) / (p : ℝ) ^ ν
        ≤ G p * (if p ∈ P then (1 - (1 - y) / p) else 1) := by
      intro p hp
      by_cases hpP : p ∈ P
      · rw [if_pos hpP]
        refine local_P1 (fun p ν => (a₁_bounds P hy0 hy2 p ν).1)
          (fun p ν => (a₁_bounds P hy0 hy2 p ν).2) hp (hP p hpP).2 hy0 fun ν => ?_
        unfold a₁
        rw [if_neg (by have := (hP p hpP).2; omega), if_pos hpP]
      · rw [if_neg hpP, mul_one]
        refine local_plain (fun p ν => (a₁_bounds P hy0 hy2 p ν).1)
          (fun p ν => (a₁_bounds P hy0 hy2 p ν).2) hp (fun h3 => ?_) fun ν => ?_
        · unfold a₁; rw [if_pos h3, if_neg (by decide)]
        · unfold a₁; rw [if_neg hpP]; split_ifs <;> norm_num
    have hΦ : ∀ p : ℕ, 0 ≤ (if p ∈ P then (1 - (1 - y) / (p : ℝ)) else 1) := by
      intro p
      split_ifs with hpP
      · obtain ⟨hu0, hu⟩ := prime_inv_bounds (hP p hpP).1
        rw [div_eq_mul_one_div]; nlinarith
      · norm_num
    have := hC (a₁ P y) _ (fun p ν => (a₁_bounds P hy0 hy2 p ν).1)
      (fun p ν => (a₁_bounds P hy0 hy2 p ν).2) hΦ hloc X hX
    rw [prod_P_eq hP] at this
    rw [sum_normsUpTo_eq (Fa_a₁ hP y) (by simp [Fa])]
    exact this
  · have hloc : ∀ p : ℕ, p.Prime → ∑' ν : ℕ, Fa (a₂ P) (p ^ ν) / (p : ℝ) ^ ν
        ≤ G p * (if p ∈ P then (1 - 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2)) else 1) := by
      intro p hp
      by_cases hpP : p ∈ P
      · rw [if_pos hpP]
        have h3 : ¬ p % 4 = 3 := by have := (hP p hpP).2; omega
        refine local_P2 (fun p ν => (a₂_bounds P p ν).1)
          (fun p ν => (a₂_bounds P p ν).2) hp (hP p hpP).2 ?_ fun ν => ?_
        · unfold a₂; rw [if_neg h3, if_pos ⟨hpP, rfl⟩]
        · unfold a₂; split_ifs <;> norm_num
      · rw [if_neg hpP, mul_one]
        refine local_plain (fun p ν => (a₂_bounds P p ν).1)
          (fun p ν => (a₂_bounds P p ν).2) hp (fun h3 => ?_) fun ν => ?_
        · unfold a₂; rw [if_pos h3, if_neg (by decide)]
        · unfold a₂; split_ifs <;> norm_num
    have hΦ : ∀ p : ℕ,
        0 ≤ (if p ∈ P then (1 - 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2)) else 1) := by
      intro p
      split_ifs with hpP
      · obtain ⟨hu0, hu⟩ := prime_inv_bounds (hP p hpP).1
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hpP).1.pos
        have h1 : 1 / (2 * (p : ℝ)) = 1 / (p : ℝ) / 2 := by field_simp
        have h2 : 0 ≤ 1 / (2 * (p : ℝ) ^ 2) := by positivity
        rw [h1]; linarith
      · norm_num
    have := hC (a₂ P) _ (fun p ν => (a₂_bounds P p ν).1)
      (fun p ν => (a₂_bounds P p ν).2) hΦ hloc X hX
    rw [prod_P_eq hP] at this
    rw [sum_normsUpTo_eq (Fa_a₂ hP) (by simp [Fa])]
    exact this

end Specific

end HRProof
end PartII
end ArithmeticRigidity
