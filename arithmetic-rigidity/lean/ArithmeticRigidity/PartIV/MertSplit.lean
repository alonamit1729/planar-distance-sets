/-
# Part IV: Mertens' theorem for the split primes, reduced to Mertens' theorem for `K`

Paper: `hexagon/part4.tex`, `nc:eq:Ppr` (second formula). The paper derives
`∑_{𝔭 split, N𝔭 ≤ y} 1/N𝔭 = ½ log log y + O_K(1)` from Hecke's theorem (H) for the quadratic
character of `K/F` and Mertens' theorem (M) for `F`. Here it is reduced to ONE classical
statement, Mertens' theorem for the prime ideals of `K`.

## Hypothesis defined here (nothing is asserted)

* **(L)** `Mert.MertensK K`: `∑_{𝔓 prime of K, N𝔓 ≤ y} 1/N𝔓 = log log y + O_K(1)` for `y ≥ 3`
  (Mertens' theorem for the number field `K`: Landau 1903; M. Rosen, "A generalization of
  Mertens' theorem", J. Ramanujan Math. Soc. 14 (1999), Lemma 2.3 / Theorem 2). Only the
  boundedness of the error is used.

## Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`)

* generic number field `L`: `pL` (the rational prime below a prime), `card_pL_eq_le`,
  `sum_pL_inv_sq_le` (`∑ 1/p_𝔓² ≤ [L:ℚ] ζ(2)`);
* `below`: the prime of `F` below a prime of `K`; `below_liesOver`;
* `tau_sub_mem_of_prime_norm`: a `τ`-stable prime `𝔓` of `K` whose norm is a rational prime
  contains `τx - x` for every `x ∈ 𝒪_K` (so it is one of the finitely many primes containing a
  fixed `τx₀ - x₀ ≠ 0`);
* `sum_stable_le`: `∑ 1/N𝔓 ≤ C_K` over any finite set of `τ`-stable primes of `K`;
* **`splitMertens_of : MertensK K → Sieve.SplitMertens K`**;
* `splitSieve`, `r1Balanced`, `lemmaR`: Lemma `cm:lem:splitsieve`, `nc:eq:R1` and Lemma `nc:lem:R`
  with `SplitPair`, `BlockMertens`, `VLower` all discharged (`Asm2.splitPair`,
  `Mert.blockMertens`, `Mert.vLower`).

## ISSUES

1. The reduction shows that Mertens for `F` and Hecke's theorem are not needed separately:
   `∑_{𝔓 ⊂ 𝒪_K, N𝔓 ≤ y} 1/N𝔓 = 2 ∑_{𝔭 split, N𝔭 ≤ y} 1/N𝔭 + O_K(1)`, because a prime of `K`
   that is not above a split prime is `τ`-stable, and a `τ`-stable prime either has norm
   `p^f`, `f ≥ 2` (total contribution `≤ [K:ℚ] ζ(2)`) or is one of finitely many (ramified)
   primes. No inert/ramified classification of the primes of `F` is used.
-/
import ArithmeticRigidity.PartIV.MertField
import ArithmeticRigidity.PartIV.Asm2Split
import ArithmeticRigidity.PartIV.NKLevelStruct
import ArithmeticRigidity.PartIV.LemGFibre

open NumberField
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Mert

open PartIII Sieve

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## A general number field: the rational prime below a prime -/

section Generic

variable (L : Type*) [Field L] [NumberField L]

/-- The rational prime below `𝔓`. -/
def pL (𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) : ℕ :=
  Ideal.absNorm (𝔓.asIdeal.under ℤ)

theorem underL_eq (𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :
    𝔓.asIdeal.under ℤ = Ideal.span {(pL L 𝔓 : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

theorem nrm_pos (𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :
    0 < Ideal.absNorm 𝔓.asIdeal :=
  Nat.pos_of_ne_zero (fun h => 𝔓.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))

theorem pL_dvd_nrm (𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :
    pL L 𝔓 ∣ Ideal.absNorm 𝔓.asIdeal := by
  have h1 : ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℤ) ∈ 𝔓.asIdeal.under ℤ := by
    rw [Ideal.under_def, Ideal.mem_comap]
    have := Ideal.absNorm_mem 𝔓.asIdeal
    simpa using this
  rw [underL_eq, Ideal.mem_span_singleton] at h1
  exact_mod_cast h1

theorem pL_pos (𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) : 0 < pL L 𝔓 :=
  Nat.pos_of_dvd_of_pos (pL_dvd_nrm L 𝔓) (nrm_pos L 𝔓)

theorem underL_ne_bot (𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :
    𝔓.asIdeal.under ℤ ≠ ⊥ := by
  rw [underL_eq, Ne, Ideal.span_singleton_eq_bot]
  have := pL_pos L 𝔓
  exact_mod_cast this.ne'

theorem pL_prime (𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) : (pL L 𝔓).Prime := by
  have h1 : (𝔓.asIdeal.under ℤ).IsPrime := inferInstance
  rw [underL_eq, Ideal.span_singleton_prime (by have := pL_pos L 𝔓; exact_mod_cast this.ne')] at h1
  exact Nat.prime_iff_prime_int.2 h1

/-- `N𝔓 = p^f`. -/
theorem nrm_eq_pow (𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :
    ∃ f : ℕ, Ideal.absNorm 𝔓.asIdeal = pL L 𝔓 ^ f :=
  ⟨_, Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver 𝔓.asIdeal (𝔓.asIdeal.under ℤ)
    inferInstance (underL_ne_bot L 𝔓)⟩

/-- At most `[L:ℚ]` primes of `L` lie above a rational prime. -/
theorem card_pL_eq_le (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 L))) (n : ℕ) :
    (T.filter fun 𝔓 => pL L 𝔓 = n).card ≤ Module.finrank ℚ L := by
  rcases (T.filter fun 𝔓 => pL L 𝔓 = n).eq_empty_or_nonempty with h | ⟨𝔓₀, h𝔓₀⟩
  · rw [h]; simp
  have hn : pL L 𝔓₀ = n := (Finset.mem_filter.1 h𝔓₀).2
  set I : Ideal ℤ := 𝔓₀.asIdeal.under ℤ with hI
  have hI0 : I ≠ ⊥ := underL_ne_bot L 𝔓₀
  have : I.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hI0
  refine le_trans ?_ (Ideal.card_primesOverFinset_le_finrank (𝓞 L) ℚ L hI0)
  refine Finset.card_le_card_of_injOn
    (fun 𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 L) => 𝔓.asIdeal) (fun 𝔓 h𝔓 => ?_)
    (fun a _ b _ hab => IsDedekindDomain.HeightOneSpectrum.ext hab)
  rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hI0]
  refine ⟨𝔓.isPrime, ⟨?_⟩⟩
  rw [hI, underL_eq, underL_eq, hn, (Finset.mem_filter.1 (Finset.mem_coe.1 h𝔓)).2]

/-- `∑_{𝔓 ∈ T} 1/p_𝔓² ≤ [L:ℚ] ζ(2)`. -/
theorem sum_pL_inv_sq_le (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 L))) :
    ∑ 𝔓 ∈ T, 1 / ((pL L 𝔓 : ℕ) : ℝ) ^ 2 ≤ (Module.finrank ℚ L : ℝ) * Z2 := by
  set h : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ 2 with hh
  set S := T.image (pL L) with hS
  calc ∑ 𝔓 ∈ T, 1 / ((pL L 𝔓 : ℕ) : ℝ) ^ 2
      = ∑ n ∈ S, ∑ 𝔓 ∈ T.filter (fun 𝔓 => pL L 𝔓 = n), h (pL L 𝔓) :=
        (Finset.sum_fiberwise_of_maps_to (fun 𝔓 h𝔓 => Finset.mem_image_of_mem _ h𝔓) _).symm
    _ = ∑ n ∈ S, ((T.filter fun 𝔓 => pL L 𝔓 = n).card : ℝ) * h n := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_congr rfl (fun 𝔓 h𝔓 => by rw [(Finset.mem_filter.1 h𝔓).2] :
          ∀ 𝔓 ∈ T.filter (fun 𝔓 => pL L 𝔓 = n), h (pL L 𝔓) = h n),
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ S, (Module.finrank ℚ L : ℝ) * h n := by
        refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_pL_eq_le L T n
    _ = (Module.finrank ℚ L : ℝ) * ∑ n ∈ S, h n := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_sq_le _) (Nat.cast_nonneg _)

end Generic

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-! ## The primes of `K` of bounded norm, and the hypothesis -/

theorem finite_primesK_le (y : ℝ) :
    {𝔓 : PrimeK K | (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ y}.Finite := by
  have h := Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K.K) ⌊y⌋₊
  refine (h.preimage (f := fun 𝔓 : PrimeK K => 𝔓.asIdeal) ?_).subset ?_
  · intro a _ b _ hab
    exact IsDedekindDomain.HeightOneSpectrum.ext hab
  · intro 𝔓 h𝔓
    exact Nat.le_floor h𝔓

/-- The primes of `K` of norm at most `y`. -/
def primesKUpTo (y : ℝ) : Finset (PrimeK K) := (finite_primesK_le K y).toFinset

theorem mem_primesKUpTo {y : ℝ} {𝔓 : PrimeK K} :
    𝔓 ∈ primesKUpTo K y ↔ (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ y := by
  unfold primesKUpTo
  rw [Set.Finite.mem_toFinset]
  rfl

/-- **(L) Mertens' theorem for the prime ideals of `K`**:
`∑_{N𝔓 ≤ y} 1/N𝔓 = log log y + O_K(1)` for `y ≥ 3` (Landau 1903; Rosen 1999). -/
def MertensK : Prop :=
  ∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
    |∑ 𝔓 ∈ primesKUpTo K y, 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) - Real.log (Real.log y)| ≤ C

/-! ## The prime of `F` below a prime of `K` -/

variable {K}

/-- The prime of `F` below `𝔓`. -/
def below (𝔓 : PrimeK K) : PrimeF K where
  asIdeal := 𝔓.asIdeal.comap (inclO K)
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    intro h
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot 𝔓.ne_bot
    have h1 : relNormO K x ∈ 𝔓.asIdeal.comap (inclO K) := by
      rw [Ideal.mem_comap, ← mul_tauO]
      exact Ideal.mul_mem_right _ _ hx
    rw [h, Ideal.mem_bot] at h1
    have h2 : x * tauO K x = 0 := by rw [mul_tauO, h1, map_zero]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hx0 h3
    · exact hx0 (tauO_injective (by rw [h3, map_zero]))

theorem below_liesOver (𝔓 : PrimeK K) : LiesOver K 𝔓 (below 𝔓) := rfl

/-! ## `τ`-stable primes -/

/-- A `τ`-stable prime of `K` whose norm is a rational prime contains `τx - x` for all `x`. -/
theorem tau_sub_mem_of_prime_norm {𝔓 : PrimeK K} (hst : IsConjStablePrime K 𝔓)
    (hp : (Ideal.absNorm 𝔓.asIdeal).Prime) (x : 𝓞 K.K) : tauO K x - x ∈ 𝔓.asIdeal := by
  have hst' := (LemG.conjStable_iff 𝔓).1 hst
  have hcard : Nat.card (𝓞 K.K ⧸ 𝔓.asIdeal) = Ideal.absNorm 𝔓.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Fact (Ideal.absNorm 𝔓.asIdeal).Prime := ⟨hp⟩
  have h1 : (1 : 𝓞 K.K ⧸ 𝔓.asIdeal) ≠ 0 := by
    intro h
    have : (1 : 𝓞 K.K) ∈ 𝔓.asIdeal := Ideal.Quotient.eq_zero_iff_mem.1 h
    exact 𝔓.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)
  have hmem : Ideal.Quotient.mk 𝔓.asIdeal x ∈ AddSubgroup.zmultiples (1 : 𝓞 K.K ⧸ 𝔓.asIdeal) :=
    mem_zmultiples_of_prime_card hcard h1
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hmem
  have h2 : x - (n : 𝓞 K.K) ∈ 𝔓.asIdeal := by
    rw [← Ideal.Quotient.eq]
    rw [← hn]
    simp
  have h3 := hst' _ h2
  have e : tauO K x - x = tauO K (x - (n : 𝓞 K.K)) - (x - (n : 𝓞 K.K)) := by
    rw [map_sub, map_intCast]; ring
  rw [e]
  exact Ideal.sub_mem _ h3 h2

variable (K)

/-- **`∑ 1/N𝔓 ≤ C_K` over `τ`-stable primes of `K`.** -/
theorem sum_stable_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Finset (PrimeK K),
    (∀ 𝔓 ∈ T, IsConjStablePrime K 𝔓) → ∑ 𝔓 ∈ T, 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ C := by
  obtain ⟨x₀, hx₀⟩ := NKLevel.exists_tau_ne K
  set a : 𝓞 K.K := tauO K x₀ - x₀ with ha
  have ha0 : a ≠ 0 := sub_ne_zero.2 hx₀
  have hfin : {𝔓 : PrimeK K | 𝔓.asIdeal ∣ Ideal.span {a}}.Finite :=
    Ideal.finite_factors (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])
  set R := hfin.toFinset with hR
  set d := Module.finrank ℚ K.K with hd
  refine ⟨R.card + d * Z2, add_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) Z2_nonneg), fun T hT => ?_⟩
  have hterm : ∀ 𝔓 ∈ T, 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ)
      ≤ (if 𝔓 ∈ R then (1 : ℝ) else 0) + 1 / ((pL K.K 𝔓 : ℕ) : ℝ) ^ 2 := by
    intro 𝔓 h𝔓
    obtain ⟨f, hf⟩ := nrm_eq_pow K.K 𝔓
    have hpp := pL_prime K.K 𝔓
    have hp1 : (1 : ℝ) ≤ pL K.K 𝔓 := by exact_mod_cast hpp.one_lt.le
    have hN1 : (1 : ℝ) ≤ (Ideal.absNorm 𝔓.asIdeal : ℝ) := by
      exact_mod_cast nrm_pos K.K 𝔓
    have hsq : (0 : ℝ) ≤ 1 / ((pL K.K 𝔓 : ℕ) : ℝ) ^ 2 := by positivity
    rcases Nat.lt_or_ge f 2 with hf2 | hf2
    · have hprime : (Ideal.absNorm 𝔓.asIdeal).Prime := by
        have hf1 : f = 1 := by
          rcases Nat.eq_zero_or_pos f with h0 | h0
          · exfalso
            rw [h0, pow_zero] at hf
            exact 𝔓.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 hf)
          · omega
        rw [hf, hf1, pow_one]; exact hpp
      have hmem : 𝔓 ∈ R := by
        rw [hR, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Ideal.dvd_iff_le,
          Ideal.span_singleton_le_iff_mem]
        exact tau_sub_mem_of_prime_norm (hT 𝔓 h𝔓) hprime x₀
      rw [if_pos hmem]
      have : 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]; exact hN1
      linarith
    · have hle : ((pL K.K 𝔓 : ℕ) : ℝ) ^ 2 ≤ (Ideal.absNorm 𝔓.asIdeal : ℝ) := by
        rw [hf]
        push_cast
        exact pow_le_pow_right₀ hp1 hf2
      have : 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ 1 / ((pL K.K 𝔓 : ℕ) : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) hle
      have h0 : (0 : ℝ) ≤ (if 𝔓 ∈ R then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ (sum_pL_inv_sq_le K.K T)
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_le_card Finset.inter_subset_right

/-! ## The reduction -/

/-- **Mertens for the split primes of `F` from Mertens for the primes of `K`.** -/
theorem splitMertens_of (hM : MertensK K) : SplitMertens K := by
  obtain ⟨C, hC⟩ := hM
  obtain ⟨C₁, hC₁0, hC₁⟩ := sum_stable_le K
  obtain ⟨π₁, π₂, hπ⟩ := Asm2.splitPair K
  refine ⟨(C + C₁) / 2, fun y hy => ?_⟩
  set S := splitUpTo K y with hS
  set T := primesKUpTo K y with hT
  set g : PrimeK K → ℝ := fun 𝔓 => 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) with hg
  have hsplit : ∀ 𝔭 ∈ S, IsSplitPrime K 𝔭 := fun 𝔭 h => (mem_splitUpTo.1 h).1
  have hinj : ∀ π : PrimeF K → PrimeK K, (∀ 𝔭 ∈ S, LiesOver K (π 𝔭) 𝔭) →
      Set.InjOn π (S : Set (PrimeF K)) := fun π hπo 𝔭 h𝔭 𝔮 h𝔮 he =>
    LemR.liesOver_unique (hπo 𝔭 h𝔭) (he ▸ hπo 𝔮 h𝔮)
  have ho₁ : ∀ 𝔭 ∈ S, LiesOver K (π₁ 𝔭) 𝔭 := fun 𝔭 h =>
    ((hπ 𝔭 (hsplit 𝔭 h)).2.1 _).2 (Or.inl rfl)
  have ho₂ : ∀ 𝔭 ∈ S, LiesOver K (π₂ 𝔭) 𝔭 := fun 𝔭 h =>
    ((hπ 𝔭 (hsplit 𝔭 h)).2.1 _).2 (Or.inr rfl)
  set A := S.image π₁ ∪ S.image π₂ with hA
  have hdisj : Disjoint (S.image π₁) (S.image π₂) := by
    rw [Finset.disjoint_left]
    intro 𝔓 h1 h2
    obtain ⟨𝔭, h𝔭, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨𝔮, h𝔮, he⟩ := Finset.mem_image.1 h2
    have : 𝔮 = 𝔭 := LemR.liesOver_unique (ho₂ 𝔮 h𝔮) (he ▸ ho₁ 𝔭 h𝔭)
    rw [this] at he
    exact (hπ 𝔭 (hsplit 𝔭 h𝔭)).1 he.symm
  have hsumA : ∑ 𝔓 ∈ A, g 𝔓 = 2 * ∑ 𝔭 ∈ S, 1 / (qv K 𝔭 : ℝ) := by
    rw [hA, Finset.sum_union hdisj, Finset.sum_image (hinj π₁ ho₁),
      Finset.sum_image (hinj π₂ ho₂), two_mul]
    congr 1
    · refine Finset.sum_congr rfl fun 𝔭 h => ?_
      rw [hg]; simp only; rw [(hπ 𝔭 (hsplit 𝔭 h)).2.2.1]
    · refine Finset.sum_congr rfl fun 𝔭 h => ?_
      rw [hg]; simp only; rw [(hπ 𝔭 (hsplit 𝔭 h)).2.2.2]
  have hAT : A ⊆ T := by
    intro 𝔓 h
    rw [hT, mem_primesKUpTo]
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨𝔭, h𝔭, rfl⟩ := Finset.mem_image.1 h
      rw [(hπ 𝔭 (hsplit 𝔭 h𝔭)).2.2.1]; exact (mem_splitUpTo.1 h𝔭).2
    · obtain ⟨𝔭, h𝔭, rfl⟩ := Finset.mem_image.1 h
      rw [(hπ 𝔭 (hsplit 𝔭 h𝔭)).2.2.2]; exact (mem_splitUpTo.1 h𝔭).2
  have hstab : ∀ 𝔓 ∈ T \ A, IsConjStablePrime K 𝔓 := by
    intro 𝔓 h𝔓
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 h𝔓
    by_contra hns
    have hs : IsSplitPrime K (below 𝔓) := ⟨𝔓, below_liesOver 𝔓, hns⟩
    obtain ⟨-, hov, hn1, hn2⟩ := hπ (below 𝔓) hs
    have hmem : below 𝔓 ∈ S := by
      rw [hS, mem_splitUpTo]
      refine ⟨hs, ?_⟩
      have hle : (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ y := (mem_primesKUpTo K).1 h1
      rcases (hov 𝔓).1 (below_liesOver 𝔓) with h | h
      · rw [← hn1, ← h]; exact hle
      · rw [← hn2, ← h]; exact hle
    apply h2
    rw [hA, Finset.mem_union]
    rcases (hov 𝔓).1 (below_liesOver 𝔓) with h | h
    · exact Or.inl (Finset.mem_image.2 ⟨_, hmem, h.symm⟩)
    · exact Or.inr (Finset.mem_image.2 ⟨_, hmem, h.symm⟩)
  have hB := hC₁ (T \ A) hstab
  have hB0 : 0 ≤ ∑ 𝔓 ∈ T \ A, g 𝔓 := Finset.sum_nonneg fun 𝔓 _ => by rw [hg]; positivity
  have hdecomp : ∑ 𝔓 ∈ T, g 𝔓 = ∑ 𝔓 ∈ T \ A, g 𝔓 + ∑ 𝔓 ∈ A, g 𝔓 :=
    (Finset.sum_sdiff hAT).symm
  have hMy := abs_le.1 (hC y hy)
  rw [abs_le]
  have hB' : ∑ 𝔓 ∈ T \ A, g 𝔓 ≤ C₁ := hB
  have hTs : ∑ 𝔓 ∈ T, g 𝔓 = ∑ 𝔓 ∈ primesKUpTo K y, 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) := rfl
  constructor <;> linarith

/-! ## Consequences: Lemma R without (L) hypotheses of prime-counting type -/

local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K

/-- Lemma `cm:lem:splitsieve`, with no hypothesis. -/
theorem splitSieve' {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) : LemR.SplitSieve K 𝔞 :=
  splitSieve K (Asm2.splitPair K) h𝔞

/-- `nc:eq:R1` for balanced radii, with no hypothesis. -/
theorem r1Balanced' {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (c : ℝ) : LemR.R1Balanced K 𝔞 c :=
  r1Balanced K (Asm2.splitPair K) h𝔞 c

/-- **Lemma `nc:lem:R`** from (P) `Dichotomy`, `CaseII` only. -/
theorem lemmaR {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0)
    (hD : LemR.Dichotomy K 𝔞 (Geo.balConst K)) (hII : LemR.CaseII K 𝔞 (Geo.balConst K)) :
    LemmaR K 𝔞 :=
  lemmaR_of_blocks' K (Asm2.splitPair K) h𝔞 hD hII

end

end Mert
end PartIV
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity PartIV
#print axioms Mert.splitMertens_of
#print axioms Mert.lemmaR
end AxiomCheck
