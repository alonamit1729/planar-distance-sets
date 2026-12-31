/-
The second exceptional count of Section 22.5 of Price's manuscript (Hexagon 2612.03581v1),
"At least two long directions, zero projection": the algebra at one prime.

"For `p ∤ m₀D₀`, `j_p > 0`, use one maximizing `𝔭`. Two of the long generators are
independent modulo `𝔭` in the module `Λ₀`. Indeed the localization is a free module of rank
at least two over the discrete valuation ring, as a finitely generated torsion-free module.
Its generators span the residue vector space, and one can choose a basis among them by
taking a determinant that is a unit. […] Fixing all other long variables, each of the two
selected integers is prescribed modulo `p^{j_p}` if possible, by reading its basis
coordinate modulo `𝔭^{v_𝔭(𝔟)}`. Indeed two possible integers have difference of order at
least that exponent and `m₀D₀` is a unit."

Here no localization is formed. The statements are about a field `E` with a valuation `v`,
a vector space `V` over `E` and finitely many vectors `g_i`, `i ∈ s` (the classes of the
long standard vectors).

What is proved.

* `exists_valuation_basis`: there are an independent subfamily `g_j`, `j ∈ I`, and
  coefficients `c_{ij}` with `v(c_{ij}) ≤ 1` such that `g_i = ∑_{j ∈ I} c_{ij} g_j` for every
  `i ∈ s`; for `i ∈ I` the coefficients are those of `g_i` itself. This is "a basis among
  the generators" of the module that the `g_i` span over the valuation ring. The proof takes
  a smallest subfamily with integral coefficients; a linear relation in it would let one
  drop the member whose coefficient has the largest valuation.
* `coord_eq_of_smul_sum_eq`, `valuation_mul_le_one_of_smul_sum_eq`: if
  `μ ∑_i δ_i g_i = ∑_i η_i g_i` with `v(η_i) ≤ 1`, and `v(μ δ_i) ≤ 1` for the `i` outside
  `I`, then `v(μ δ_a) ≤ 1` for every `a ∈ I`: the coordinate at `g_a` is read off.
* `valuation_natCast_eq_one`, `pow_succ_dvd_of_valuation_le_one`: for a prime `v` of a number
  field above the rational prime `p`, an integer prime to `p` is a unit at `v`; and if
  `u p^k` is not integral at `v`, while `m u n` is, for integers `m`, `n` with `p ∤ m`, then
  `p^{k+1}` divides `n`.
* `exists_two_coordinates`: **the two selected integers.** If the `g_i` span a space of
  dimension at least 2, `u p^{k+1}` is integral at `v` and `u p^k` is not, and `p ∤ m`, there
  are two indices `a ≠ b` in `s` such that for all integers `δ_i` with
  `m u ∑_i δ_i g_i ∈ ∑_i 𝒪_E g_i`: if `p^{k+1}` divides `δ_i` for every `i` other than `a`
  and `b`, then it divides `δ_a` and `δ_b` as well.
-/
import ArithmeticRigidity.AssertionB.DenominatorSum

open Finset Module

namespace ArithmeticRigidity.AssertionB

/-! ### A basis among the generators, over a valuation ring -/

section ValuationBasis

variable {E V ι Γ₀ : Type*} [Field E] [AddCommGroup V] [Module E V]
  [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)

/-- **A basis among the generators.** Among finitely many vectors `g_i`, `i ∈ s`, of a vector
space over a field with a valuation `v` there is an independent subfamily `I` such that every
`g_i` is a combination of the `g_j`, `j ∈ I`, with coefficients of valuation at most 1. For
`i ∈ I` the coefficients are `1` at `i` and `0` elsewhere. -/
theorem exists_valuation_basis [DecidableEq ι] (g : ι → V) (s : Finset ι) :
    ∃ I ⊆ s, LinearIndepOn E g (I : Set ι) ∧ ∃ c : ι → ι → E,
      (∀ i j, v (c i j) ≤ 1) ∧ (∀ i ∈ s, g i = ∑ j ∈ I, c i j • g j) ∧
      ∀ i ∈ I, ∀ j, c i j = if j = i then 1 else 0 := by
  classical
  -- the property of a subfamily: every `g_i` is an integral combination of it
  let P : Finset ι → Prop := fun I => I ⊆ s ∧
    ∀ i ∈ s, ∃ c : ι → E, (∀ j, v (c j) ≤ 1) ∧ g i = ∑ j ∈ I, c j • g j
  have hsingle : ∀ i j : ι, v ((if j = i then 1 else 0 : E)) ≤ 1 := by
    intro i j
    by_cases h : j = i
    · rw [ite_eq_left h, map_one]
    · rw [ite_eq_right h, map_zero]
      exact zero_le_one
  have hPs : P s := by
    refine ⟨subset_rfl, fun i hi => ⟨fun j => if j = i then 1 else 0, hsingle i, ?_⟩⟩
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, one_smul]
    · intro j _ hj
      simp only [ite_eq_right hj, zero_smul]
    · intro h
      exact absurd hi h
  -- a subfamily of the smallest size with this property
  obtain ⟨I, hI, hmin⟩ := Finset.exists_min_image (s.powerset.filter P) Finset.card
    ⟨s, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 subset_rfl, hPs⟩⟩
  have hPI : P I := (Finset.mem_filter.1 hI).2
  have hmin' : ∀ I' : Finset ι, P I' → #I ≤ #I' := fun I' hP' =>
    hmin I' (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hP'.1, hP'⟩)
  -- it is independent
  have hli : LinearIndepOn E g (I : Set ι) := by
    rw [linearIndepOn_finset_iff]
    intro f hf
    by_contra hne
    push Not at hne
    obtain ⟨j₀, hj₀, hfj₀⟩ := hne
    obtain ⟨j₁, hj₁, hmax⟩ := I.exists_max_image (fun j => v (f j)) ⟨j₀, hj₀⟩
    have hf₁ : f j₁ ≠ 0 := by
      intro h
      have h1 := hmax j₀ hj₀
      rw [h, map_zero] at h1
      exact hfj₀ (v.zero_iff.1 (le_antisymm h1 zero_le))
    have hv₁ : 0 < v (f j₁) := lt_of_le_of_ne zero_le (Ne.symm (v.ne_zero_iff.2 hf₁))
    -- `g_{j₁}` is an integral combination of the others
    have hg : g j₁ = ∑ j ∈ I.erase j₁, (-(f j / f j₁)) • g j := by
      have h1 : f j₁ • g j₁ + ∑ j ∈ I.erase j₁, f j • g j = 0 := by
        rw [Finset.add_sum_erase I (fun j => f j • g j) hj₁]
        exact hf
      have h3 : f j₁ • g j₁ = -∑ j ∈ I.erase j₁, f j • g j := eq_neg_of_add_eq_zero_left h1
      have h4 : g j₁ = (f j₁)⁻¹ • (f j₁ • g j₁) := by
        rw [smul_smul, inv_mul_cancel₀ hf₁, one_smul]
      rw [h4, h3, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, neg_smul, div_eq_inv_mul]
    have hcoef : ∀ j ∈ I, v (f j / f j₁) ≤ 1 := by
      intro j hj
      rw [map_div₀]
      exact (div_le_one₀ hv₁).2 (hmax j hj)
    have hP' : P (I.erase j₁) := by
      refine ⟨(Finset.erase_subset _ _).trans hPI.1, fun i hi => ?_⟩
      obtain ⟨c, hc, hgi⟩ := hPI.2 i hi
      refine ⟨fun j => if j ∈ I.erase j₁ then c j - c j₁ * (f j / f j₁) else 0,
        fun j => ?_, ?_⟩
      · by_cases hj : j ∈ I.erase j₁
        · simp only [ite_eq_left hj]
          refine Valuation.map_sub_le _ (hc j) ?_
          rw [map_mul]
          exact mul_le_one (hc j₁) (hcoef j (Finset.mem_of_mem_erase hj))
        · simp only [ite_eq_right hj, map_zero]
          exact zero_le_one
      · rw [hgi, ← Finset.add_sum_erase I (fun j => c j • g j) hj₁, hg, Finset.smul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [ite_eq_left hj]
        rw [smul_smul, ← add_smul]
        congr 1
        ring
    have hcard := hmin' _ hP'
    rw [Finset.card_erase_of_mem hj₁] at hcard
    have hpos : 0 < #I := Finset.card_pos.2 ⟨j₁, hj₁⟩
    omega
  -- the coefficients, normalized on `I`
  choose! c hc hgc using hPI.2
  refine ⟨I, hPI.1, hli,
    fun i j => if i ∈ I then (if j = i then 1 else 0) else if i ∈ s then c i j else 0,
    fun i j => ?_, fun i hi => ?_, fun i hi j => ?_⟩
  · by_cases hi : i ∈ I
    · simp only [ite_eq_left hi]
      exact hsingle i j
    · simp only [ite_eq_right hi]
      by_cases his : i ∈ s
      · simp only [ite_eq_left his]
        exact hc i his j
      · simp only [ite_eq_right his, map_zero]
        exact zero_le_one
  · by_cases hiI : i ∈ I
    · simp only [ite_eq_left hiI]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, one_smul]
      · intro j _ hj
        simp only [ite_eq_right hj, zero_smul]
      · intro h
        exact absurd hiI h
    · simp only [ite_eq_right hiI, ite_eq_left hi]
      exact hgc i hi
  · simp only [ite_eq_left hi]

/-- Reading a coordinate. Let the `g_j`, `j ∈ I`, be independent and
`g_i = ∑_{j ∈ I} c_{ij} g_j` for `i ∈ s`. If `μ ∑_{i ∈ s} δ_i g_i = ∑_{i ∈ s} η_i g_i`, then
`μ ∑_{i ∈ s} δ_i c_{ia} = ∑_{i ∈ s} η_i c_{ia}` for every `a ∈ I`. -/
theorem coord_eq_of_smul_sum_eq (g : ι → V) {s I : Finset ι}
    (hli : LinearIndepOn E g (I : Set ι)) {c : ι → ι → E}
    (hc : ∀ i ∈ s, g i = ∑ j ∈ I, c i j • g j) {μ : E} {δ η : ι → E}
    (h : μ • ∑ i ∈ s, δ i • g i = ∑ i ∈ s, η i • g i) {a : ι} (ha : a ∈ I) :
    μ * ∑ i ∈ s, δ i * c i a = ∑ i ∈ s, η i * c i a := by
  have hexp : ∀ f : ι → E,
      ∑ i ∈ s, f i • g i = ∑ j ∈ I, (∑ i ∈ s, f i * c i j) • g j := by
    intro f
    calc ∑ i ∈ s, f i • g i = ∑ i ∈ s, ∑ j ∈ I, (f i * c i j) • g j := by
          refine Finset.sum_congr rfl fun i hi => ?_
          conv_lhs => rw [hc i hi, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _
      _ = ∑ j ∈ I, ∑ i ∈ s, (f i * c i j) • g j := Finset.sum_comm
      _ = ∑ j ∈ I, (∑ i ∈ s, f i * c i j) • g j :=
          Finset.sum_congr rfl fun j _ => (Finset.sum_smul).symm
  rw [hexp δ, hexp η, Finset.smul_sum] at h
  have h2 : ∑ j ∈ I, (μ * ∑ i ∈ s, δ i * c i j - ∑ i ∈ s, η i * c i j) • g j = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← smul_smul]
    rw [h, sub_self]
  exact sub_eq_zero.1 (linearIndepOn_finset_iff.1 hli _ h2 a ha)

/-- With a basis among the generators as in `exists_valuation_basis`: if
`μ ∑_{i ∈ s} δ_i g_i = ∑_{i ∈ s} η_i g_i` with `v(η_i) ≤ 1`, and `v(μ δ_i) ≤ 1` for the
`i ∈ s` outside `I`, then `v(μ δ_a) ≤ 1` for every `a ∈ I`. -/
theorem valuation_mul_le_one_of_smul_sum_eq [DecidableEq ι] (g : ι → V) {s I : Finset ι}
    (hIs : I ⊆ s) (hli : LinearIndepOn E g (I : Set ι)) {c : ι → ι → E}
    (hcv : ∀ i j, v (c i j) ≤ 1) (hc : ∀ i ∈ s, g i = ∑ j ∈ I, c i j • g j)
    (hcI : ∀ i ∈ I, ∀ j, c i j = if j = i then 1 else 0) {μ : E} {δ η : ι → E}
    (hη : ∀ i ∈ s, v (η i) ≤ 1) (h : μ • ∑ i ∈ s, δ i • g i = ∑ i ∈ s, η i • g i)
    (hδ : ∀ i ∈ s, i ∉ I → v (μ * δ i) ≤ 1) {a : ι} (ha : a ∈ I) : v (μ * δ a) ≤ 1 := by
  have h1 := coord_eq_of_smul_sum_eq g hli hc h ha
  have hR : v (∑ i ∈ s, η i * c i a) ≤ 1 :=
    v.map_sum_le fun i hi => by
      rw [map_mul]
      exact mul_le_one (hη i hi) (hcv i a)
  have hsplit : μ * ∑ i ∈ s, δ i * c i a =
      μ * δ a + ∑ i ∈ s.erase a, μ * δ i * c i a := by
    have hcaa : c a a = 1 := by rw [hcI a ha a, ite_eq_left rfl]
    rw [← Finset.add_sum_erase s (fun i => δ i * c i a) (hIs ha), mul_add, Finset.mul_sum, hcaa,
      mul_one]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  have hrest : v (∑ i ∈ s.erase a, μ * δ i * c i a) ≤ 1 :=
    v.map_sum_le fun i hi => by
      have hia : i ≠ a := Finset.ne_of_mem_erase hi
      have his : i ∈ s := Finset.mem_of_mem_erase hi
      by_cases hiI : i ∈ I
      · rw [hcI i hiI a, ite_eq_right (Ne.symm hia), mul_zero, map_zero]
        exact zero_le_one
      · rw [map_mul]
        exact mul_le_one (hδ i his hiI) (hcv i a)
  have h3 : μ * δ a = ∑ i ∈ s, η i * c i a - ∑ i ∈ s.erase a, μ * δ i * c i a := by
    rw [← h1, hsplit]
    ring
  rw [h3]
  exact v.map_sub_le hR hrest

end ValuationBasis

/-! ### One prime of a number field -/

section OnePrime

open NumberField IsDedekindDomain

variable {E : Type*} [Field E] [NumberField E]

/-- Natural numbers have valuation at most 1. -/
theorem valuation_natCast_le_one (v : HeightOneSpectrum (𝓞 E)) (m : ℕ) :
    v.valuation E (m : E) ≤ 1 := by
  have h1 : (m : E) = algebraMap (𝓞 E) E (m : 𝓞 E) := by rw [map_natCast]
  rw [h1]
  exact v.valuation_le_one _

/-- Integers have valuation at most 1. -/
theorem valuation_intCast_le_one (v : HeightOneSpectrum (𝓞 E)) (n : ℤ) :
    v.valuation E (n : E) ≤ 1 := by
  have h1 : (n : E) = algebraMap (𝓞 E) E (n : 𝓞 E) := by rw [map_intCast]
  rw [h1]
  exact v.valuation_le_one _

/-- An integer prime to `p` is a unit at every prime of `E` above `p`. -/
theorem valuation_intCast_eq_one {v : HeightOneSpectrum (𝓞 E)} {p : ℕ} (hp : p.Prime)
    (hpv : (p : 𝓞 E) ∈ v.asIdeal) {n : ℤ} (hn : ¬(p : ℤ) ∣ n) :
    v.valuation E (n : E) = 1 := by
  have h1 : (n : E) = algebraMap (𝓞 E) E (n : 𝓞 E) := by rw [map_intCast]
  rw [h1, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  have hmem' : ((n.natAbs : ℕ) : 𝓞 E) ∈ v.asIdeal := by
    rcases Int.natAbs_eq n with h | h
    · rw [h] at hmem
      simpa using hmem
    · rw [h] at hmem
      simpa using hmem
  have h0 : n.natAbs ≠ 0 := by
    intro h
    apply hn
    rw [Int.natAbs_eq_zero.1 h]
    exact dvd_zero _
  obtain ⟨q, hq, hqn, hqv⟩ := exists_prime_dvd_of_natCast_mem v.isPrime _ h0 hmem'
  have hpq := prime_eq_of_natCast_mem v.isPrime.ne_top hp hq hpv hqv
  apply hn
  rw [hpq]
  exact Int.natCast_dvd.2 hqn

/-- A natural number prime to `p` is a unit at every prime of `E` above `p`. -/
theorem valuation_natCast_eq_one {v : HeightOneSpectrum (𝓞 E)} {p : ℕ} (hp : p.Prime)
    (hpv : (p : 𝓞 E) ∈ v.asIdeal) {m : ℕ} (hm : ¬p ∣ m) : v.valuation E (m : E) = 1 := by
  have h := valuation_intCast_eq_one hp hpv (n := (m : ℤ)) (by exact_mod_cast hm)
  simpa using h

/-- **Two possible integers have difference of order at least that exponent.** Let `v` be a
prime of `E` above the rational prime `p`. If `u p^k` is not integral at `v`, while `m u n`
is, for integers `m` and `n` with `p ∤ m`, then `p^{k+1}` divides `n`. -/
theorem pow_succ_dvd_of_valuation_le_one {v : HeightOneSpectrum (𝓞 E)} {p : ℕ} (hp : p.Prime)
    (hpv : (p : 𝓞 E) ∈ v.asIdeal) {u : E} {k : ℕ}
    (hk : 1 < v.valuation E (u * (p : E) ^ k)) {m : ℕ} (hm : ¬p ∣ m) {n : ℤ}
    (h : v.valuation E ((m : E) * u * (n : E)) ≤ 1) : ((p : ℤ) ^ (k + 1)) ∣ n := by
  by_contra hnd
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hnd (dvd_zero _)
  -- `n = p^e t` with `p ∤ t`
  obtain ⟨e, t, ht, hnt⟩ : ∃ e : ℕ, ∃ t : ℤ, ¬(p : ℤ) ∣ t ∧ n = (p : ℤ) ^ e * t := by
    obtain ⟨e, t', ht', hnt'⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (Int.natAbs_ne_zero.2 hn0) p hp.ne_one
    rcases Int.natAbs_eq n with h1 | h1
    · refine ⟨e, (t' : ℤ), by exact_mod_cast ht', ?_⟩
      rw [h1, hnt']
      push_cast
      ring
    · refine ⟨e, -(t' : ℤ), ?_, ?_⟩
      · rw [dvd_neg]
        exact_mod_cast ht'
      · rw [h1, hnt']
        push_cast
        ring
  have hek : e ≤ k := by
    by_contra hlt
    push Not at hlt
    apply hnd
    rw [hnt]
    exact Dvd.dvd.mul_right (pow_dvd_pow _ hlt) _
  have hvp : v.valuation E (p : E) ≤ 1 := valuation_natCast_le_one v p
  have hvm : v.valuation E (m : E) = 1 := valuation_natCast_eq_one hp hpv hm
  have hvt : v.valuation E (t : E) = 1 := valuation_intCast_eq_one hp hpv ht
  have h1 : v.valuation E (u * (p : E) ^ e) ≤ 1 := by
    have h2 : (m : E) * u * (n : E) = (m : E) * (u * (p : E) ^ e) * (t : E) := by
      rw [hnt]
      push_cast
      ring
    rw [h2, map_mul, map_mul, hvm, hvt, one_mul, mul_one] at h
    exact h
  have h3 : u * (p : E) ^ k = (u * (p : E) ^ e) * (p : E) ^ (k - e) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hek]
  rw [h3, map_mul, map_pow] at hk
  have h4 : v.valuation E (u * (p : E) ^ e) * v.valuation E (p : E) ^ (k - e) ≤ 1 :=
    mul_le_one h1 (pow_le_one₀ zero_le hvp)
  exact absurd hk (not_lt.2 h4)

/-- **The two selected integers** (Section 22.5, second count). Let the vectors `g_i`,
`i ∈ s`, span a space of dimension at least 2 over the number field `E`. Let `v` be a prime
of `E` above the rational prime `p`, and suppose that `u p^{k+1}` is integral at `v`, that
`u p^k` is not, and that `p ∤ m`. Then there are two indices `a ≠ b` in `s` with the
following property. Let `δ_i` be integers such that `m u ∑_i δ_i g_i` is a combination of
the `g_i` with coefficients in `𝒪_E`. If `p^{k+1}` divides `δ_i` for every `i` other than
`a` and `b`, then it divides `δ_a` and `δ_b`. -/
theorem exists_two_coordinates {V ι : Type*} [AddCommGroup V] [Module E V] [DecidableEq ι]
    (g : ι → V) (s : Finset ι)
    (hdim : 2 ≤ finrank E (Submodule.span E (g '' (s : Set ι))))
    (v : HeightOneSpectrum (𝓞 E)) {p : ℕ} (hp : p.Prime) (hpv : (p : 𝓞 E) ∈ v.asIdeal)
    {u : E} {k : ℕ} (hk : 1 < v.valuation E (u * (p : E) ^ k))
    (hk1 : v.valuation E (u * (p : E) ^ (k + 1)) ≤ 1) {m : ℕ} (hm : ¬p ∣ m) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∀ (δ : ι → ℤ) (η : ι → E), (∀ i ∈ s, IsIntegral ℤ (η i)) →
      ((m : E) * u) • ∑ i ∈ s, (δ i : E) • g i = ∑ i ∈ s, η i • g i →
      (∀ i ∈ s, i ≠ a → i ≠ b → ((p : ℤ) ^ (k + 1)) ∣ δ i) →
      ((p : ℤ) ^ (k + 1)) ∣ δ a ∧ ((p : ℤ) ^ (k + 1)) ∣ δ b := by
  classical
  obtain ⟨I, hIs, hli, c, hcv, hc, hcI⟩ := exists_valuation_basis (v.valuation E) g s
  -- the subfamily has at least 2 members
  have hcard : 2 ≤ #I := by
    have hle : Submodule.span E (g '' (s : Set ι)) ≤ Submodule.span E (g '' (I : Set ι)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, hc i hi]
      exact Submodule.sum_mem _ fun j hj =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    have hfin : Module.Finite E (Submodule.span E (g '' (I : Set ι))) :=
      Module.Finite.span_of_finite E (Set.Finite.image g I.finite_toSet)
    have h1 := Submodule.finrank_mono hle
    have h2 : finrank E (Submodule.span E (g '' (I : Set ι))) ≤ #I := by
      have h3 := finrank_span_finset_le_card (R := E) (I.image g)
      rw [Finset.coe_image] at h3
      exact h3.trans Finset.card_image_le
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
  refine ⟨a, hIs ha, b, hIs hb, hab, fun δ η hη h hdiv => ?_⟩
  have hηv : ∀ i ∈ s, v.valuation E (η i) ≤ 1 := fun i hi =>
    valuation_le_one_of_isIntegral v (hη i hi)
  have hδ : ∀ i ∈ s, i ∉ I → v.valuation E ((m : E) * u * ((δ i : ℤ) : E)) ≤ 1 := by
    intro i hi hiI
    have hia : i ≠ a := fun h => hiI (h ▸ ha)
    have hib : i ≠ b := fun h => hiI (h ▸ hb)
    obtain ⟨t, ht⟩ := hdiv i hi hia hib
    have h2 : (m : E) * u * ((δ i : ℤ) : E) =
        (m : E) * (u * (p : E) ^ (k + 1)) * (t : E) := by
      rw [ht]
      push_cast
      ring
    rw [h2, map_mul, map_mul]
    exact mul_le_one (mul_le_one (valuation_natCast_le_one v m) hk1)
      (valuation_intCast_le_one v t)
  have key : ∀ a' ∈ I, v.valuation E ((m : E) * u * ((δ a' : ℤ) : E)) ≤ 1 := fun a' ha' =>
    valuation_mul_le_one_of_smul_sum_eq (v.valuation E) g hIs hli hcv hc hcI
      (δ := fun i => ((δ i : ℤ) : E)) hηv h hδ ha'
  exact ⟨pow_succ_dvd_of_valuation_le_one hp hpv hk hm (key a ha),
    pow_succ_dvd_of_valuation_le_one hp hpv hk hm (key b hb)⟩

end OnePrime

end ArithmeticRigidity.AssertionB
