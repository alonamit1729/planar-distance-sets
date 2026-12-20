/-
# Part IV, Lemma `nc:lem:R`, item 0: from the block sieve to ideals (`cm:lem:splitsieve`)

Paper: `hexagon/part3.tex`, proof of Lemma `cm:lem:splitsieve`, paragraphs "From sets of primes
to ideals" and "The level" (used in item 0 of the proof of Lemma `nc:lem:R`, `part4.tex`).

## Hypothesis defined here (nothing is asserted)

* **(P)** `SplitPair K`: above a split prime `𝔭` of `F` there are exactly two primes of `K`,
  both of norm `N𝔭` (`Setting.lean`, ISSUES 6: not proved in this project).

## Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`)

* `idl S = ∏_{𝔓 ∈ S} 𝔓` for a finite set of primes of `K`: `idl_injective`,
  `mem_of_idl_le` (a prime containing `idl S` belongs to `S`), `absNorm_idl`, and
  `mem_idl_mul : y ∈ idl(S)𝔞 ↔ ∀ 𝔓 ∈ S, y ∈ 𝔓𝔞` (for `y ∈ 𝔞`, `𝔞 ≠ 0`);
* `liftC`: coefficients on ideals from coefficients on sets of primes; `theta_liftC`,
  `mean_liftC` (`ϑ_a(y) = ∑_S c(S) ∏_{𝔓 ∈ S} 1_{𝔓𝔞}(y)`, `∑ a_𝔠/N𝔠 = ∑_S c(S) ∏_{𝔓 ∈ S} 1/N𝔓`);
* **`splitSieveAt_of_blocks`**: Lemma `cm:lem:splitsieve` for an arbitrary division of `𝒬` into
  blocks, with level `∏_j z_j^{2(k_j+1)}` and `ε = Λ e^Λ` (see its doc comment).

## ISSUES

1. No error found in this part of the paper. The level obtained is `∏_j z_j^{2(k_j+1)}`; for
   the block `𝒬₀` this is `w₀^{2(N₀+1)}` instead of the paper's `w₀^{2 g w₀}` (only the
   constant `D₀` changes).
2. `SplitPair` is stated with two functions `π₁, π₂ : PrimeF K → PrimeK K` (values at
   non-split primes are irrelevant).
-/
import ArithmeticRigidity.PartIV.LemRSieve
import ArithmeticRigidity.PartIV.LemRExpand

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace LemR

open PartIII Geo Sieve

noncomputable section

attribute [local instance] numberField_K numberField_F

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable (K : CField)

local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K

/-- **(P) Split primes** (`part4.tex`, Subsection `nc:sub:setting`; `Setting.lean`, ISSUES 6):
above a split prime `𝔭` of `F` there are exactly two primes `π₁ 𝔭 ≠ π₂ 𝔭` of `K`, both of norm
`N𝔭`. (Standard algebraic number theory for the quadratic extension `K/F`; not yet proved in
this project.) -/
def SplitPair : Prop :=
  ∃ π₁ π₂ : PrimeF K → PrimeK K, ∀ 𝔭 : PrimeF K, IsSplitPrime K 𝔭 →
    π₁ 𝔭 ≠ π₂ 𝔭 ∧ (∀ 𝔓 : PrimeK K, LiesOver K 𝔓 𝔭 ↔ 𝔓 = π₁ 𝔭 ∨ 𝔓 = π₂ 𝔭) ∧
    Ideal.absNorm (π₁ 𝔭).asIdeal = qv K 𝔭 ∧ Ideal.absNorm (π₂ 𝔭).asIdeal = qv K 𝔭

/-! ## Products of distinct primes -/

variable {K}

/-- `∏_{𝔓 ∈ S} 𝔓`. -/
def idl (S : Finset (PrimeK K)) : Ideal (𝓞 K.K) := ∏ 𝔓 ∈ S, 𝔓.asIdeal

theorem idl_ne_bot (S : Finset (PrimeK K)) : idl S ≠ ⊥ := by
  unfold idl
  rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
  exact fun 𝔓 _ => 𝔓.ne_bot

theorem idl_le_of_mem {S : Finset (PrimeK K)} {𝔓 : PrimeK K} (h : 𝔓 ∈ S) :
    idl S ≤ 𝔓.asIdeal :=
  Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ h)

theorem mem_of_idl_le {S : Finset (PrimeK K)} {𝔔 : PrimeK K} (h : idl S ≤ 𝔔.asIdeal) :
    𝔔 ∈ S := by
  obtain ⟨𝔓, h𝔓, hle⟩ := (Ideal.IsPrime.prod_le 𝔔.isPrime).1 h
  have : 𝔓.asIdeal = 𝔔.asIdeal := 𝔓.isMaximal.eq_of_le 𝔔.isPrime.ne_top hle
  rwa [← IsDedekindDomain.HeightOneSpectrum.ext this]

theorem idl_injective : Function.Injective (idl (K := K)) := by
  intro S S' h
  ext 𝔔
  exact ⟨fun hm => mem_of_idl_le (h ▸ idl_le_of_mem hm),
    fun hm => mem_of_idl_le (h.symm ▸ idl_le_of_mem hm)⟩

theorem idl_insert {S : Finset (PrimeK K)} {𝔓 : PrimeK K} (h : 𝔓 ∉ S) :
    idl (insert 𝔓 S) = 𝔓.asIdeal * idl S := Finset.prod_insert h

theorem isCoprime_idl {S : Finset (PrimeK K)} {𝔓 : PrimeK K} (h : 𝔓 ∉ S) :
    IsCoprime 𝔓.asIdeal (idl S) := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have : 𝔓.asIdeal = M := 𝔓.isMaximal.eq_of_le hM.ne_top (le_sup_left.trans hle)
  exact h (mem_of_idl_le (this ▸ le_sup_right.trans hle))

theorem absNorm_idl (S : Finset (PrimeK K)) :
    (Ideal.absNorm (idl S) : ℝ) = ∏ 𝔓 ∈ S, (Ideal.absNorm 𝔓.asIdeal : ℝ) := by
  unfold idl
  rw [map_prod, Nat.cast_prod]

/-- `y ∈ (∏_{𝔓 ∈ S} 𝔓) 𝔞` iff `y ∈ 𝔓𝔞` for all `𝔓 ∈ S` (for `y ∈ 𝔞`). -/
theorem mem_idl_mul {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) {y : K.K} (hy : y ∈ 𝔞) (S : Finset (PrimeK K)) :
    y ∈ ((idl S : Ideal (𝓞 K.K)) : FI) * 𝔞 ↔ ∀ 𝔓 ∈ S, y ∈ ((𝔓.asIdeal : Ideal (𝓞 K.K)) : FI) * 𝔞 := by
  induction S using Finset.induction_on with
  | empty =>
    have : (idl (∅ : Finset (PrimeK K)) : Ideal (𝓞 K.K)) = ⊤ := by
      unfold idl; rw [Finset.prod_empty, Ideal.one_eq_top]
    rw [this, FractionalIdeal.coeIdeal_top, one_mul]
    simpa using hy
  | insert 𝔓 S h ih =>
    rw [idl_insert h, mem_mul_iff_of_isCoprime h𝔞 (isCoprime_idl h), ih]
    simp

/-! ## Coefficients on ideals -/

/-- The coefficient function on ideals attached to coefficients on sets of primes. -/
def liftC (A : Finset (Finset (PrimeK K))) (c : Finset (PrimeK K) → ℝ) (𝔠 : Ideal (𝓞 K.K)) : ℝ :=
  ∑ S ∈ A, if idl S = 𝔠 then c S else 0

theorem liftC_idl {A : Finset (Finset (PrimeK K))} (c : Finset (PrimeK K) → ℝ)
    {S : Finset (PrimeK K)} (hS : S ∈ A) : liftC A c (idl S) = c S := by
  unfold liftC
  rw [Finset.sum_eq_single_of_mem S hS]
  · rw [if_pos rfl]
  · intro S' _ hne
    rw [if_neg (fun h => hne (idl_injective h))]

theorem liftC_ne_zero {A : Finset (Finset (PrimeK K))} {c : Finset (PrimeK K) → ℝ}
    {𝔠 : Ideal (𝓞 K.K)} (h : liftC A c 𝔠 ≠ 0) : ∃ S ∈ A, idl S = 𝔠 ∧ c S ≠ 0 := by
  by_contra hcon
  apply h
  unfold liftC
  refine Finset.sum_eq_zero fun S hS => ?_
  by_cases he : idl S = 𝔠
  · rw [if_pos he]
    by_contra hc
    exact hcon ⟨S, hS, he, hc⟩
  · rw [if_neg he]

theorem abs_liftC_le {A : Finset (Finset (PrimeK K))} {c : Finset (PrimeK K) → ℝ}
    (hc : ∀ S, |c S| ≤ 1) (𝔠 : Ideal (𝓞 K.K)) : |liftC A c 𝔠| ≤ 1 := by
  by_cases h : liftC A c 𝔠 = 0
  · rw [h]; simp
  · obtain ⟨S, hS, rfl, -⟩ := liftC_ne_zero h
    rw [liftC_idl c hS]
    exact hc S

theorem liftC_support {A : Finset (Finset (PrimeK K))} {c : Finset (PrimeK K) → ℝ}
    (𝔠 : Ideal (𝓞 K.K)) (h : liftC A c 𝔠 ≠ 0) : 𝔠 ∈ A.image idl := by
  obtain ⟨S, hS, rfl, -⟩ := liftC_ne_zero h
  exact Finset.mem_image_of_mem _ hS

theorem sum_liftC (A : Finset (Finset (PrimeK K))) (c : Finset (PrimeK K) → ℝ)
    (g : Ideal (𝓞 K.K) → ℝ) :
    ∑ 𝔠 ∈ A.image idl, g 𝔠 * liftC A c 𝔠 = ∑ S ∈ A, g (idl S) * c S := by
  rw [Finset.sum_image (fun _ _ _ _ h => idl_injective h)]
  exact Finset.sum_congr rfl fun S hS => by rw [liftC_idl c hS]

/-- The indicator of `𝔓𝔞`. -/
def wy (𝔞 : FI) (y : K.K) (𝔓 : PrimeK K) : ℝ :=
  if y ∈ ((𝔓.asIdeal : Ideal (𝓞 K.K)) : FI) * 𝔞 then 1 else 0

/-- `1/N𝔓`. -/
def wN (𝔓 : PrimeK K) : ℝ := 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ)

theorem theta_liftC {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (A : Finset (Finset (PrimeK K)))
    (c : Finset (PrimeK K) → ℝ) {y : K.K} (hy : y ∈ 𝔞) :
    theta K 𝔞 (liftC A c) y = ∑ S ∈ A, c S * ∏ 𝔓 ∈ S, wy 𝔞 y 𝔓 := by
  rw [theta_eq_sum 𝔞 (T := A.image idl) liftC_support y]
  have : ∀ 𝔠 : Ideal (𝓞 K.K), (if y ∈ (𝔠 : FI) * 𝔞 then liftC A c 𝔠 else 0)
      = (fun 𝔠 : Ideal (𝓞 K.K) => if y ∈ (𝔠 : FI) * 𝔞 then (1 : ℝ) else 0) 𝔠 * liftC A c 𝔠 := by
    intro 𝔠
    by_cases h : y ∈ (𝔠 : FI) * 𝔞 <;> simp [h]
  rw [Finset.sum_congr rfl fun 𝔠 _ => this 𝔠, sum_liftC]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold wy
  rw [Finset.prod_ite_zero, Finset.prod_const_one, mul_comm]
  simp only [mem_idl_mul h𝔞 hy S]

theorem mean_liftC (A : Finset (Finset (PrimeK K))) (c : Finset (PrimeK K) → ℝ) :
    ∑ᶠ 𝔠 : Ideal (𝓞 K.K), liftC A c 𝔠 / (Ideal.absNorm 𝔠 : ℝ)
      = ∑ S ∈ A, c S * ∏ 𝔓 ∈ S, wN 𝔓 := by
  rw [finsum_div_eq_sum (T := A.image idl) liftC_support]
  have : ∀ 𝔠 : Ideal (𝓞 K.K), liftC A c 𝔠 / (Ideal.absNorm 𝔠 : ℝ)
      = (fun 𝔠 : Ideal (𝓞 K.K) => 1 / (Ideal.absNorm 𝔠 : ℝ)) 𝔠 * liftC A c 𝔠 := by
    intro 𝔠; simp only []; ring
  rw [Finset.sum_congr rfl fun 𝔠 _ => this 𝔠, sum_liftC]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold wN
  rw [absNorm_idl, Finset.prod_div_distrib, Finset.prod_const_one, mul_comm]

/-! ## Weights -/

theorem hw_bounds {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ a + b - a * b ∧ a + b - a * b ≤ 1 := by
  constructor <;> nlinarith [mul_nonneg ha0 hb0, mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hb1)]

theorem hw_lt {a b : ℝ} (ha1 : a < 1) (hb1 : b < 1) : a + b - a * b < 1 := by
  nlinarith [mul_pos (sub_pos.2 ha1) (sub_pos.2 hb1)]

theorem wy_mem (𝔞 : FI) (y : K.K) (𝔓 : PrimeK K) : 0 ≤ wy 𝔞 y 𝔓 ∧ wy 𝔞 y 𝔓 ≤ 1 := by
  unfold wy; split_ifs <;> simp

theorem two_le_absNorm (𝔓 : PrimeK K) : (2 : ℝ) ≤ (Ideal.absNorm 𝔓.asIdeal : ℝ) := by
  have h0 : Ideal.absNorm 𝔓.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact 𝔓.ne_bot
  have h1 : Ideal.absNorm 𝔓.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact 𝔓.isPrime.ne_top
  have : 2 ≤ Ideal.absNorm 𝔓.asIdeal := by omega
  exact_mod_cast this

theorem wN_mem (𝔓 : PrimeK K) : 0 ≤ wN 𝔓 ∧ wN 𝔓 ≤ 1 / 2 := by
  have := two_le_absNorm 𝔓
  unfold wN
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) this⟩

theorem liesOver_unique {𝔓 : PrimeK K} {𝔭 𝔭' : PrimeF K} (h : LiesOver K 𝔓 𝔭)
    (h' : LiesOver K 𝔓 𝔭') : 𝔭 = 𝔭' :=
  IsDedekindDomain.HeightOneSpectrum.ext (h.symm.trans h')

/-! ## Products of real numbers `≥ 1` -/

theorem one_le_prod_real {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 1 ≤ f i) (s : Finset ι) :
    1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a) ih

theorem prod_le_of_subset {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 1 ≤ f i) {s t : Finset ι}
    (h : s ⊆ t) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff h]
  exact le_mul_of_one_le_left (zero_le_one.trans (one_le_prod_real hf s)) (one_le_prod_real hf _)

theorem prod_union_le {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 1 ≤ f i) (s t : Finset ι) :
    ∏ i ∈ s ∪ t, f i ≤ (∏ i ∈ s, f i) * ∏ i ∈ t, f i := by
  rw [← Finset.prod_union_inter]
  exact le_mul_of_one_le_right (zero_le_one.trans (one_le_prod_real hf _)) (one_le_prod_real hf _)

/-! ## The sieve for split primes, for given blocks -/

variable (K) in
/-- `h(𝔭) = 2/N𝔭 - 1/N𝔭²`, so that `1 - h(𝔭) = (1 - 1/N𝔭)²`. -/
def hF (𝔭 : PrimeF K) : ℝ :=
  1 / (qv K 𝔭 : ℝ) + 1 / (qv K 𝔭 : ℝ) - 1 / (qv K 𝔭 : ℝ) * (1 / (qv K 𝔭 : ℝ))

theorem P_hF (𝒬 : Finset (PrimeF K)) : Block.P (hF K) 𝒬 = sieveV K 𝒬 := by
  unfold Block.P sieveV hF
  exact Finset.prod_congr rfl fun 𝔭 _ => by ring

/-- **Lemma `cm:lem:splitsieve` for given blocks.** Let `𝒬` be a set of split primes, divided
into blocks `𝒬_j = {𝔭 ∈ 𝒬 : blk 𝔭 = j}`, `j ∈ s`, with `N𝔭 ≤ z_j` on `𝒬_j`, and let `k_j` be
even (or `≥ |𝒬_j|`). Then there are coefficients `a⁺`, `a^ℰ` with values in `{-1, 0, 1}`,
supported on squarefree products of primes above `𝒬` of norm at most `∏_j z_j^{2(k_j+1)}`, with
`ρ_𝒬 ≤ ϑ⁺ ≤ ρ_𝒬 + ℰ` on `𝔞 ∖ 0`, `V_𝒬 ≤ ∑ a⁺_𝔠/N𝔠 ≤ (1 + Λe^Λ) V_𝒬` and
`0 ≤ ∑ a^ℰ_𝔠/N𝔠 ≤ Λe^Λ V_𝒬`, where
`Λ = ∑_{j : |𝒬_j| > k_j} (∑_{𝒬_j} h)^{k_j+1} / ((k_j+1)! ∏_{𝒬_j}(1-h))`,
`h(𝔭) = 2/N𝔭 - 1/N𝔭²`. -/
theorem splitSieveAt_of_blocks (hSP : SplitPair K) {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0)
    (𝒬 : Finset (PrimeF K)) (hsplit : ∀ 𝔭 ∈ 𝒬, IsSplitPrime K 𝔭)
    (blk : PrimeF K → ℕ) (s : Finset ℕ) (k : ℕ → ℕ) (zz : ℕ → ℝ)
    (hblk : ∀ 𝔭 ∈ 𝒬, blk 𝔭 ∈ s)
    (hk : ∀ j ∈ s, Even (k j) ∨ (𝒬.filter fun 𝔭 => blk 𝔭 = j).card ≤ k j)
    (hzz1 : ∀ j ∈ s, 1 ≤ zz j) (hzz : ∀ 𝔭 ∈ 𝒬, (qv K 𝔭 : ℝ) ≤ zz (blk 𝔭))
    {D η Lam : ℝ} (hD : ∏ j ∈ s, zz j ^ (2 * (k j + 1)) ≤ D)
    (hLam : ∑ j ∈ s, (if (𝒬.filter fun 𝔭 => blk 𝔭 = j).card ≤ k j then 0 else
      (∑ 𝔭 ∈ 𝒬.filter (fun 𝔭 => blk 𝔭 = j), hF K 𝔭) ^ (k j + 1)
      / ((k j + 1).factorial : ℝ) / Block.P (hF K) (𝒬.filter fun 𝔭 => blk 𝔭 = j)) ≤ Lam)
    (hη : Lam * Real.exp Lam ≤ η) :
    ∃ aP aE : Ideal (𝓞 K.K) → ℝ, SplitSieveAt K 𝔞 𝒬 D η aP aE := by
  obtain ⟨π₁, π₂, hπ⟩ := hSP
  set ϖ : PrimeK K → Finset (PrimeF K) := fun 𝔓 => 𝒬.filter fun 𝔭 => LiesOver K 𝔓 𝔭 with hϖdef
  have hϖ : ∀ 𝔭 ∈ 𝒬, ∀ 𝔓 : PrimeK K, LiesOver K 𝔓 𝔭 → ϖ 𝔓 = {𝔭} := by
    intro 𝔭 h𝔭 𝔓 hl
    ext 𝔭'
    simp only [hϖdef, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => liesOver_unique h.2 hl, fun h => h ▸ ⟨h𝔭, hl⟩⟩
  have H : Block.Pairs π₁ π₂ ϖ 𝒬 := fun 𝔭 h𝔭 => by
    obtain ⟨hne, hiff, -, -⟩ := hπ 𝔭 (hsplit 𝔭 h𝔭)
    exact ⟨hϖ 𝔭 h𝔭 _ ((hiff _).2 (Or.inl rfl)), hϖ 𝔭 h𝔭 _ ((hiff _).2 (Or.inr rfl)), hne⟩
  set A := (Block.PP π₁ π₂ 𝒬).powerset with hAdef
  have hA : ∀ S ∈ A, ∀ 𝔓 ∈ S, ∃ 𝔭 ∈ 𝒬, LiesOver K 𝔓 𝔭 ∧ (𝔓 = π₁ 𝔭 ∨ 𝔓 = π₂ 𝔭) := by
    intro S hS 𝔓 h𝔓
    have := Finset.mem_powerset.1 hS h𝔓
    unfold Block.PP at this
    rcases Finset.mem_union.1 this with h | h
    · obtain ⟨𝔭, h𝔭, rfl⟩ := Finset.mem_image.1 h
      exact ⟨𝔭, h𝔭, ((hπ 𝔭 (hsplit 𝔭 h𝔭)).2.1 _).2 (Or.inl rfl), Or.inl rfl⟩
    · obtain ⟨𝔭, h𝔭, rfl⟩ := Finset.mem_image.1 h
      exact ⟨𝔭, h𝔭, ((hπ 𝔭 (hsplit 𝔭 h𝔭)).2.1 _).2 (Or.inr rfl), Or.inr rfl⟩
  have hN1 : ∀ 𝔓 : PrimeK K, (1 : ℝ) ≤ (Ideal.absNorm 𝔓.asIdeal : ℝ) := fun 𝔓 => by
    linarith [two_le_absNorm 𝔓]
  refine ⟨liftC A (Block.coefP ϖ blk s k), liftC A (Block.coefE ϖ blk s k), ?_, ?_, ?_, ?_⟩
  · exact fun 𝔠 => ⟨abs_liftC_le (Block.abs_coefP_le ϖ blk s k) 𝔠,
      abs_liftC_le (Block.abs_coefE_le ϖ blk s k) 𝔠⟩
  · intro 𝔠 h
    have : ∃ S ∈ A, idl S = 𝔠 ∧
        (Block.coefP ϖ blk s k S ≠ 0 ∨ Block.coefE ϖ blk s k S ≠ 0) := by
      rcases h with h | h
      · obtain ⟨S, hS, e, hc⟩ := liftC_ne_zero h
        exact ⟨S, hS, e, Or.inl hc⟩
      · obtain ⟨S, hS, e, hc⟩ := liftC_ne_zero h
        exact ⟨S, hS, e, Or.inr hc⟩
    obtain ⟨S, hS, rfl, hc⟩ := this
    have hcnt := Block.coef_support hc
    refine ⟨idl_ne_bot S, fun 𝔓 hle => ?_, ?_⟩
    · obtain ⟨𝔭, h𝔭, hl, -⟩ := hA S hS 𝔓 (mem_of_idl_le hle)
      exact ⟨𝔭, h𝔭, hl⟩
    · set T := S.biUnion ϖ with hTdef
      have hT𝒬 : T ⊆ 𝒬 := by
        intro 𝔭 h
        obtain ⟨𝔓, -, h2⟩ := Finset.mem_biUnion.1 h
        exact Finset.mem_of_mem_filter _ h2
      have hsub : S ⊆ T.image π₁ ∪ T.image π₂ := by
        intro 𝔓 h𝔓
        obtain ⟨𝔭, h𝔭, hl, hor⟩ := hA S hS 𝔓 h𝔓
        have h𝔭T : 𝔭 ∈ T := Finset.mem_biUnion.2 ⟨𝔓, h𝔓, by
          rw [hϖ 𝔭 h𝔭 𝔓 hl]; exact Finset.mem_singleton_self _⟩
        rcases hor with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h𝔭T)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h𝔭T)
      have e1 : ∏ 𝔓 ∈ T.image π₁, (Ideal.absNorm 𝔓.asIdeal : ℝ) = ∏ 𝔭 ∈ T, (qv K 𝔭 : ℝ) := by
        rw [Finset.prod_image]
        · exact Finset.prod_congr rfl fun 𝔭 h𝔭 => by
            rw [(hπ 𝔭 (hsplit 𝔭 (hT𝒬 h𝔭))).2.2.1]
        · intro 𝔭 h𝔭 𝔭' h𝔭' he
          have a := (H 𝔭 (hT𝒬 h𝔭)).1
          rw [he, (H 𝔭' (hT𝒬 h𝔭')).1] at a
          exact (Finset.singleton_injective a).symm
      have e2 : ∏ 𝔓 ∈ T.image π₂, (Ideal.absNorm 𝔓.asIdeal : ℝ) = ∏ 𝔭 ∈ T, (qv K 𝔭 : ℝ) := by
        rw [Finset.prod_image]
        · exact Finset.prod_congr rfl fun 𝔭 h𝔭 => by
            rw [(hπ 𝔭 (hsplit 𝔭 (hT𝒬 h𝔭))).2.2.2]
        · intro 𝔭 h𝔭 𝔭' h𝔭' he
          have a := (H 𝔭 (hT𝒬 h𝔭)).2.1
          rw [he, (H 𝔭' (hT𝒬 h𝔭')).2.1] at a
          exact (Finset.singleton_injective a).symm
      have s1 : ∏ 𝔭 ∈ T, (qv K 𝔭 : ℝ) ^ 2 ≤ ∏ 𝔭 ∈ T, zz (blk 𝔭) ^ 2 :=
        Finset.prod_le_prod₀ (fun 𝔭 _ => by positivity) fun 𝔭 h𝔭 =>
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hzz 𝔭 (hT𝒬 h𝔭)) 2
      have s2 : ∏ 𝔭 ∈ T, zz (blk 𝔭) ^ 2 = ∏ j ∈ s, (zz j ^ 2) ^ (Block.cnt blk T j) := by
        rw [← Finset.prod_fiberwise_of_maps_to (fun 𝔭 h => hblk 𝔭 (hT𝒬 h)) _]
        refine Finset.prod_congr rfl fun j _ => ?_
        unfold Block.cnt
        rw [Finset.prod_congr rfl (fun 𝔭 h => by rw [(Finset.mem_filter.1 h).2]),
          Finset.prod_const]
      have s3 : ∏ j ∈ s, (zz j ^ 2) ^ (Block.cnt blk T j) ≤ ∏ j ∈ s, zz j ^ (2 * (k j + 1)) :=
        Finset.prod_le_prod₀ (fun j _ => by positivity) fun j hj => by
          rw [pow_mul]
          exact pow_le_pow_right₀ (one_le_pow₀ (hzz1 j hj)) (hcnt j hj)
      calc (Ideal.absNorm (idl S) : ℝ) = ∏ 𝔓 ∈ S, (Ideal.absNorm 𝔓.asIdeal : ℝ) := absNorm_idl S
        _ ≤ ∏ 𝔓 ∈ T.image π₁ ∪ T.image π₂, (Ideal.absNorm 𝔓.asIdeal : ℝ) :=
          prod_le_of_subset hN1 hsub
        _ ≤ (∏ 𝔭 ∈ T, (qv K 𝔭 : ℝ)) * ∏ 𝔭 ∈ T, (qv K 𝔭 : ℝ) := by
          have := prod_union_le hN1 (T.image π₁) (T.image π₂)
          rwa [e1, e2] at this
        _ = ∏ 𝔭 ∈ T, (qv K 𝔭 : ℝ) ^ 2 := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun _ _ => by ring
        _ ≤ D := (s1.trans (s2.le.trans s3)).trans hD
  · intro y hy hy0
    have h0 : ∀ 𝔭, 0 ≤ Block.hw π₁ π₂ (wy 𝔞 y) 𝔭 := fun 𝔭 =>
      (hw_bounds (wy_mem 𝔞 y (π₁ 𝔭)).1 (wy_mem 𝔞 y (π₁ 𝔭)).2 (wy_mem 𝔞 y (π₂ 𝔭)).1
        (wy_mem 𝔞 y (π₂ 𝔭)).2).1
    have h1 : ∀ 𝔭, Block.hw π₁ π₂ (wy 𝔞 y) 𝔭 ≤ 1 := fun 𝔭 =>
      (hw_bounds (wy_mem 𝔞 y (π₁ 𝔭)).1 (wy_mem 𝔞 y (π₁ 𝔭)).2 (wy_mem 𝔞 y (π₂ 𝔭)).1
        (wy_mem 𝔞 y (π₂ 𝔭)).2).2
    obtain ⟨e1, e2, -⟩ := Block.expand_sieve H (wy 𝔞 y) h0 h1 blk s k hblk hk
    have hP : Block.P (Block.hw π₁ π₂ (wy 𝔞 y)) 𝒬 = sieveInd K 𝔞 𝒬 y := by
      unfold sieveInd
      by_cases hall : ∀ 𝔓 : PrimeK K, (∃ 𝔭 ∈ 𝒬, LiesOver K 𝔓 𝔭) →
          y ∉ ((𝔓.asIdeal : Ideal (𝓞 K.K)) : FI) * 𝔞
      · rw [if_pos ⟨hy0, hall⟩]
        unfold Block.P
        refine Finset.prod_eq_one fun 𝔭 h𝔭 => ?_
        have hiff := (hπ 𝔭 (hsplit 𝔭 h𝔭)).2.1
        have a1 : wy 𝔞 y (π₁ 𝔭) = 0 := if_neg (hall _ ⟨𝔭, h𝔭, (hiff _).2 (Or.inl rfl)⟩)
        have a2 : wy 𝔞 y (π₂ 𝔭) = 0 := if_neg (hall _ ⟨𝔭, h𝔭, (hiff _).2 (Or.inr rfl)⟩)
        unfold Block.hw
        rw [a1, a2]; ring
      · rw [if_neg (fun h => hall h.2)]
        push Not at hall
        obtain ⟨𝔓, ⟨𝔭, h𝔭, hl⟩, hmem⟩ := hall
        unfold Block.P
        refine Finset.prod_eq_zero h𝔭 ?_
        have hiff := (hπ 𝔭 (hsplit 𝔭 h𝔭)).2.1
        rcases (hiff 𝔓).1 hl with rfl | rfl
        · have a1 : wy 𝔞 y (π₁ 𝔭) = 1 := if_pos hmem
          unfold Block.hw
          rw [a1]; ring
        · have a2 : wy 𝔞 y (π₂ 𝔭) = 1 := if_pos hmem
          unfold Block.hw
          rw [a2]; ring
    rw [theta_liftC h𝔞 A _ hy, theta_liftC h𝔞 A _ hy, ← hP]
    exact ⟨e1, by linarith⟩
  · have h0 : ∀ 𝔭, 0 ≤ Block.hw π₁ π₂ wN 𝔭 := fun 𝔭 =>
      (hw_bounds (wN_mem (π₁ 𝔭)).1 (by linarith [(wN_mem (π₁ 𝔭)).2]) (wN_mem (π₂ 𝔭)).1
        (by linarith [(wN_mem (π₂ 𝔭)).2])).1
    have h1 : ∀ 𝔭, Block.hw π₁ π₂ wN 𝔭 < 1 := fun 𝔭 =>
      hw_lt (by linarith [(wN_mem (π₁ 𝔭)).2]) (by linarith [(wN_mem (π₂ 𝔭)).2])
    obtain ⟨e1, e2, e3⟩ := Block.expand_sieve H wN h0 (fun 𝔭 => (h1 𝔭).le) blk s k hblk hk
    have heq : ∀ 𝔭 ∈ 𝒬, Block.hw π₁ π₂ wN 𝔭 = hF K 𝔭 := by
      intro 𝔭 h𝔭
      obtain ⟨-, -, n1, n2⟩ := hπ 𝔭 (hsplit 𝔭 h𝔭)
      unfold Block.hw wN hF
      rw [n1, n2]
    have hPQ : ∀ Q' ⊆ 𝒬, Block.P (Block.hw π₁ π₂ wN) Q' = Block.P (hF K) Q' := fun Q' h =>
      Finset.prod_congr rfl fun 𝔭 h𝔭 => by rw [heq 𝔭 (h h𝔭)]
    have hSQ : ∀ Q' ⊆ 𝒬, ∑ 𝔭 ∈ Q', Block.hw π₁ π₂ wN 𝔭 = ∑ 𝔭 ∈ Q', hF K 𝔭 := fun Q' h =>
      Finset.sum_congr rfl fun 𝔭 h𝔭 => heq 𝔭 (h h𝔭)
    have hV : Block.P (Block.hw π₁ π₂ wN) 𝒬 = sieveV K 𝒬 :=
      (hPQ 𝒬 subset_rfl).trans (P_hF 𝒬)
    have hV0 : 0 ≤ sieveV K 𝒬 := hV ▸ Block.P_nonneg (fun 𝔭 => (h1 𝔭).le) 𝒬
    have hErr : ∑ S ∈ A, Block.coefE ϖ blk s k S * ∏ 𝔓 ∈ S, wN 𝔓
        ≤ sieveV K 𝒬 * (Lam * Real.exp Lam) := by
      have := Block.block_error' h0 h1 s (fun j => 𝒬.filter fun 𝔭 => blk 𝔭 = j) k hk (Lam := Lam)
        (le_of_eq_of_le (Finset.sum_congr rfl fun j _ => by
          rw [hSQ _ (Finset.filter_subset _ _), hPQ _ (Finset.filter_subset _ _)]) hLam)
      rw [Block.prod_P_filter _ blk s 𝒬 hblk, hV] at this
      rw [hAdef, Block.sum_coefE H wN blk s k hblk]
      exact this
    have hErr' : ∑ S ∈ A, Block.coefE ϖ blk s k S * ∏ 𝔓 ∈ S, wN 𝔓 ≤ η * sieveV K 𝒬 := by
      have := mul_le_mul_of_nonneg_left hη hV0
      linarith
    rw [hV] at e1 e2
    rw [mean_liftC, mean_liftC]
    exact ⟨⟨e1, by linarith⟩, e3, hErr'⟩

end

end LemR
end PartIV
end ArithmeticRigidity
