import ArithmeticRigidity.PartII.Eis.LocalGlobalAnalytic
import ArithmeticRigidity.PartII.ReductionProofs

/-!
# Part II for `ℤ[ω]`: Lemma `ds:lem:HR` from the Halberstam–Richert inequality

Port of the second half of `PartII/ReductionProofs.lean` (`HRProof`): Lemma `ds:lem:HR` for
`𝒪 = ℤ[ω]` (`Eis.Classical.HalberstamRichertLemma`) from the Halberstam–Richert inequality
(`HRProof.HalberstamRichertInequality`, which does not mention the ring and is used as it is),
Mertens' theorem for the primes `≡ 1 (mod 3)` (`MertensOneModThree`) and Landau's theorem for
`ℤ[ω]`. Paper, Section `ds:sec:eis`: "Lemma `ds:lem:HR` holds with the Euler factor `(1 - 1/3)⁻¹`
at `p = 3`": here the factor at the ramified prime is bounded by `G 3 = exp(8/9)`, as the factor
`(1 - 1/2)⁻¹` at `p = 2` for `ℤ[i]`. The general part (`Fa`, `euler_bound`, `local_bound`, …) is
used from the `ℤ[i]` file. No `sorry`, no `axiom`.
-/

namespace ArithmeticRigidity.PartII.Eis.HRProof

open Finset
open ArithmeticRigidity.PartII.HRProof

/-- **Mertens' theorem for the primes `≡ 1 (mod 3)`**, upper bound:
`Σ_{p ≤ x, p ≡ 1 (3)} 1/p ≤ ½ log log x + C` (Mertens 1874 for progressions; Landau,
*Handbuch*, §110; Montgomery–Vaughan, *Multiplicative number theory I*, Exercise 4.3.4/Cor. 4.12).

Hypothesis, not proved here. -/
def MertensOneModThree : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∑ p ∈ (Icc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 3 = 1), 1 / (p : ℝ)
      ≤ 1 / 2 * Real.log (Real.log x) + C

/-! ## The product over the primes that does not depend on `𝒫` -/

/-- An upper bound for the Euler factor at `p` of the indicator function of `𝒩`. -/
noncomputable def G (p : ℕ) : ℝ :=
  Real.exp ((if p % 3 = 1 then 1 / (p : ℝ) else 0) + 8 / (p : ℝ) ^ 2)

theorem G_pos (p : ℕ) : 0 < G p := Real.exp_pos _

theorem prod_G_le (hM : MertensOneModThree) : ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 2 ≤ X →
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
  have h1 : ∑ p ∈ (Icc 0 ⌊X⌋₊).filter Nat.Prime, (if p % 3 = 1 then 1 / (p : ℝ) else 0)
      = ∑ p ∈ (Icc 0 ⌊X⌋₊).filter (fun p => p.Prime ∧ p % 3 = 1), 1 / (p : ℝ) := by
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

theorem one_le_normCount {X : ℝ} (hX : 1 ≤ X) : 1 ≤ normCount triLattice X := by
  unfold normCount
  refine Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
    ((Set.ncard_pos (finite_norms_le triLattice X)).mpr ⟨1, ?_, by simpa using hX⟩))
  exact mem_normSet_tri.mpr ⟨le_refl 1, 1, 0, by norm_num⟩

theorem landau_lower (hL : Eis.Classical.LandauTheorem) : ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, 2 ≤ X →
    c * (X / Real.sqrt (Real.log X)) ≤ normCount triLattice X := by
  have hLpos : 0 < Eis.Classical.bTri := by
    have := cTri_pos
    unfold Eis.Classical.bTri
    positivity
  set L := Eis.Classical.bTri with hLdef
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
    have h2 : L / 2 * (X / Real.sqrt (Real.log X)) ≤ normCount triLattice X := by
      rw [lt_div_iff₀ hXpos] at h1
      rw [← mul_div_assoc, div_le_iff₀ hw]
      exact h1.le
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hq) h2
  · have h1 : (1 : ℝ) ≤ normCount triLattice X := by
      exact_mod_cast one_le_normCount (by linarith : (1 : ℝ) ≤ X)
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hq) (le_trans ?_ h1)
    rw [div_mul_div_comm, div_le_one (by positivity)]
    nlinarith

/-! ## The general upper bound -/

theorem generic_bound (hHR : HalberstamRichertInequality) (hM : MertensOneModThree)
    (hL : Eis.Classical.LandauTheorem) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℕ → ℕ → ℝ) (Φ : ℕ → ℝ), (∀ p ν, 0 ≤ a p ν) → (∀ p ν, a p ν ≤ 2) →
      (∀ p, 0 ≤ Φ p) →
      (∀ p, p.Prime → ∑' ν : ℕ, Fa a (p ^ ν) / (p : ℝ) ^ ν ≤ G p * Φ p) →
      ∀ X : ℝ, 2 ≤ X → ∑ n ∈ Icc 1 ⌊X⌋₊, Fa a n
        ≤ C * normCount triLattice X * ∏ p ∈ (Icc 0 ⌊X⌋₊).filter Nat.Prime, Φ p := by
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
  have h6 : X / w ≤ normCount triLattice X / c := by
    rw [le_div_iff₀ hc]; linarith
  calc ∑ n ∈ Icc 1 ⌊X⌋₊, Fa a n
      ≤ (2 * Real.log 4 + B + 1) * (X / w ^ 2) * ∑ n ∈ Icc 1 ⌊X⌋₊, Fa a n / n := h1
    _ ≤ (2 * Real.log 4 + B + 1) * (X / w ^ 2) * (K * w * PΦ) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = (2 * Real.log 4 + B + 1) * K * PΦ * (X / w) := by field_simp
    _ ≤ (2 * Real.log 4 + B + 1) * K * PΦ * (normCount triLattice X / c) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = (2 * Real.log 4 + B + 1) * K / c * normCount triLattice X * PΦ := by ring

/-! ## The two functions of Lemma `ds:lem:HR` -/

section Specific

open _root_.Classical

theorem mem_normSet_iff {n : ℕ} :
    n ∈ normSet triLattice ↔
      n ≠ 0 ∧ ∀ q ∈ n.primeFactors, q % 3 = 2 → Even (n.factorization q) := by
  have h : (∀ q ∈ n.primeFactors, q % 3 = 2 → Even (n.factorization q))
      ↔ ∀ q ∈ n.primeFactors, q % 3 = 2 → Even (padicValNat q n) := by
    refine forall₂_congr fun q hq => ?_
    rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hq), Nat.padicValNat_def]
  rw [mem_normSet_tri_iff_even, h]
  exact and_congr Nat.one_le_iff_ne_zero Iff.rfl

/-- Local weights of `1_𝒩(n) y^{ω_𝒫(n)}`. -/
noncomputable def a₁ (P : Set ℕ) (y : ℝ) (p ν : ℕ) : ℝ :=
  if p % 3 = 2 then (if Even ν then 1 else 0) else if p ∈ P then y else 1

/-- Local weights of `1_𝒩(n) 2^{-ω*_𝒫(n)}`. -/
noncomputable def a₂ (P : Set ℕ) (p ν : ℕ) : ℝ :=
  if p % 3 = 2 then (if Even ν then 1 else 0) else if p ∈ P ∧ ν = 1 then (2 : ℝ)⁻¹ else 1

theorem a₁_bounds (P : Set ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy2 : y ≤ 2) (p ν : ℕ) :
    0 ≤ a₁ P y p ν ∧ a₁ P y p ν ≤ 2 := by
  unfold a₁; split_ifs <;> constructor <;> norm_num <;> assumption

theorem a₂_bounds (P : Set ℕ) (p ν : ℕ) : 0 ≤ a₂ P p ν ∧ a₂ P p ν ≤ 2 := by
  unfold a₂; split_ifs <;> constructor <;> norm_num

theorem Fa_eq_zero_of_not_mem {a : ℕ → ℕ → ℝ}
    (ha : ∀ p ν, p % 3 = 2 → ¬ Even ν → a p ν = 0) {n : ℕ} (hn : n ∉ normSet triLattice) :
    Fa a n = 0 := by
  unfold Fa
  split_ifs with h0
  · rfl
  · rw [mem_normSet_iff] at hn
    push Not at hn
    obtain ⟨q, hq, h3, hodd⟩ := hn h0
    exact Finset.prod_eq_zero hq (ha q _ h3 (Nat.not_even_iff_odd.mpr hodd))

theorem Fa_a₁ {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p % 3 = 1) (y : ℝ) (n : ℕ) :
    (if n ∈ normSet triLattice then y ^ omegaP P n else 0) = Fa (a₁ P y) n := by
  split_ifs with hn
  · obtain ⟨h0, hev⟩ := mem_normSet_iff.mp hn
    unfold Fa omegaP
    rw [if_neg h0, ← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun p hp => ?_
    unfold a₁
    by_cases h3 : p % 3 = 2
    · have hpP : p ∉ P := fun h => by have := (hP p h).2; omega
      rw [if_pos h3, if_pos (hev p hp h3), if_neg hpP]
    · rw [if_neg h3]
  · rw [Fa_eq_zero_of_not_mem (fun p ν h3 hodd => by unfold a₁; rw [if_pos h3, if_neg hodd]) hn]

theorem Fa_a₂ {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p % 3 = 1) (n : ℕ) :
    (if n ∈ normSet triLattice then (2 : ℝ)⁻¹ ^ omegaStarP P n else 0) = Fa (a₂ P) n := by
  split_ifs with hn
  · obtain ⟨h0, hev⟩ := mem_normSet_iff.mp hn
    unfold Fa omegaStarP
    rw [if_neg h0, ← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun p hp => ?_
    unfold a₂
    by_cases h3 : p % 3 = 2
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

theorem inv_one_sub_le_G {p : ℕ} (hp : p.Prime) (h1 : p % 3 = 1) :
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
    (hp : p.Prime) (h3 : p % 3 = 2 → a p 1 = 0) (h1 : ∀ ν, a p ν ≤ 1) :
    ∑' ν : ℕ, Fa a (p ^ ν) / (p : ℝ) ^ ν ≤ G p := by
  obtain ⟨hu0, hu⟩ := prime_inv_bounds hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hinv := inv_one_sub_le hu0.le hu
  by_cases hp3 : p % 3 = 2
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
    by_cases hp1 : p % 3 = 1
    · exact hb.trans (inv_one_sub_le_G hp hp1)
    · have hp2 : p = 3 := by
        have h0 : p % 3 = 0 := by omega
        exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      subst hp2
      refine hb.trans ?_
      unfold G
      have := Real.add_one_le_exp ((if 3 % 3 = 1 then 1 / ((3 : ℕ) : ℝ) else 0)
        + 8 / ((3 : ℕ) : ℝ) ^ 2)
      norm_num at this ⊢
      linarith

/-- The Euler factor of `1_𝒩 y^{ω_𝒫}` at `p ∈ 𝒫`. -/
theorem local_P1 {a : ℕ → ℕ → ℝ} (ha0 : ∀ p ν, 0 ≤ a p ν) (ha2 : ∀ p ν, a p ν ≤ 2) {p : ℕ}
    (hp : p.Prime) (hp1 : p % 3 = 1) {y : ℝ} (hy0 : 0 ≤ y) (ha : ∀ ν, a p ν = y) :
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
    (hp : p.Prime) (hp1 : p % 3 = 1) (ha1 : a p 1 = 2⁻¹) (ha : ∀ ν, a p ν ≤ 1) :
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
    (h : ∀ n, (if n ∈ normSet triLattice then f n else 0) = g n) (h0 : g 0 = 0) (X : ℝ) :
    ∑ n ∈ normsUpTo triLattice X, f n = ∑ n ∈ Icc 1 ⌊X⌋₊, g n := by
  unfold normsUpTo
  rw [Finset.sum_filter, Finset.sum_congr rfl fun n _ => h n]
  symm
  refine Finset.sum_subset (fun n hn => ?_) fun n hn hn' => ?_
  · rw [mem_Icc] at hn; rw [mem_range]; omega
  · rw [mem_range] at hn; rw [mem_Icc] at hn'
    have : n = 0 := by omega
    rw [this, h0]

theorem prod_P_eq {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p % 3 = 1) (φ : ℕ → ℝ) (N : ℕ) :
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
Mertens' theorem for the primes `≡ 1 (mod 3)` and Landau's theorem (the lower bound
`𝒩(X) ≫ X / √(log X)`), with Chebyshev's bound `θ(y) ≤ (log 4) y` from Mathlib. -/
theorem halberstamRichertLemma_of (hHR : HalberstamRichertInequality) (hM : MertensOneModThree)
    (hL : Eis.Classical.LandauTheorem) : Eis.Classical.HalberstamRichertLemma := by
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
        have h3 : ¬ p % 3 = 2 := by have := (hP p hpP).2; omega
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

end ArithmeticRigidity.PartII.Eis.HRProof
