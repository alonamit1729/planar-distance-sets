/-
# Part IV, Section `nc:sec:alg`: Lemma G (Lemma `nc:lem:fibre`(c)) in the form `nc:eq:majorant`

## Result (no hypotheses)

* `LemG.fibreMajorant K 𝔞 : Sieve.FibreMajorant K 𝔞 (2 ^ (h * (h - 1)))`, `h = classNumber K`:
  for `y ∈ 𝔞 ∖ {0}` and a finite set `𝒮` of split primes of `F`,
  `1 / r_*(N y) ≤ 2^{h(h-1)} (1/2)^{#{𝔭 ∈ 𝒮 : 𝔭 ∣ 𝔪_{N(y)}}}`.

## Proof (that of Lemma `cm:lem:G`, with the class group of `K` in place of `𝒢 = 𝒥/𝒫¹`)

* `comb`: for `φ : P → G`, `G` finite, `h ≥ 1`, the number of `T ⊆ P` all of whose class counts
  `#{x ∈ T : φ x = b}` are divisible by `h` is at least `2^{|P| - |G|(h-1)}` (reserve `h - 1`
  elements in each class; a subset of the rest is completed by reserved elements).
* `not_stable_of_split`: every prime of `K` above a split prime of `F` is not `τ`-stable.
* `exists_factor`: if `y ∈ 𝔔_𝔭 𝔞` for `𝔭 ∈ T` (primes `𝔔_𝔭` above distinct `𝔭`) and
  `∏_T 𝔔_𝔭 = (c)`, then `y = c a` with `a ∈ 𝔞`.
* `card_le_rStar`: for each such `T` the element `d_T = τ(c) a = y · τc/c` lies in `𝔞` and has
  the norm of `y` (`τc/c ∈ K¹`; the ideal `(d_T) 𝔞⁻¹ = (y) 𝔞⁻¹ ∏_T τ𝔔_𝔭/𝔔_𝔭` is integral because
  `𝔔_𝔭 ∣ (y)𝔞⁻¹`), and `d_T`, `d_{T'}` lie in different orbits of `U¹` (indeed of `𝒪_K^×`) for
  `T ≠ T'`: from `τc' · c = u τc · c'` and `c ∈ 𝔔_𝔭`, `𝔭 ∈ T ∖ T'`, the prime `𝔔_𝔭` would
  contain `τ𝔔_𝔮` (`𝔮 ∈ T`) or `𝔔_𝔮` (`𝔮 ∈ T'`).
* The product of `h_K` primes of one ideal class is principal, so `comb` with `G = Cl(K)`,
  `h = h_K` gives `r_*(N y) ≥ 2^{p - h(h-1)}`.

## ISSUES

1. No gap was found in the paper's Lemma G (`nc:lem:fibre`(c), via `cm:lem:G`). The elements
   are counted modulo `U¹`, and the modification `y ↦ y τc/c` keeps the norm and stays in `𝔞`;
   two modifications in the same `U¹`-orbit generate the same ideal, so they have the same `T`.
2. The constant here is `2^{h_K(h_K-1)}` (the class group of `K` instead of its quotient `𝒢`);
   the paper has `2^{|𝒢|²}`, `|𝒢| ≤ h_K`. `FibreMajorant K 𝔞 C_G` is used for some constant only.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.SieveWindowProof
import ArithmeticRigidity.PartIV.FibAlgebra

open NumberField
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace LemG

open PartIII Sieve

noncomputable section

attribute [local instance] numberField_K numberField_F

/-! ## Combinatorics: subsets with all class counts divisible by `h` -/

theorem nat_pad (h n : ℕ) (hh : 0 < h) : h ∣ n + (h - n % h) % h := by
  have h1 : n % h < h := Nat.mod_lt _ hh
  have h2 : n + (h - n % h) % h ≡ n % h + (h - n % h) [MOD h] :=
    Nat.ModEq.add (Nat.mod_modEq _ _).symm (Nat.mod_modEq _ _)
  rw [Nat.add_sub_cancel' h1.le] at h2
  exact (Nat.modEq_zero_iff_dvd).1 (h2.trans (by simp [Nat.ModEq]))

theorem comb {α G : Type*} [Fintype G] (φ : α → G) (h : ℕ) (hh : 0 < h)
    (P : Finset α) :
    2 ^ P.card ≤ 2 ^ (Fintype.card G * (h - 1)) *
      (P.powerset.filter fun T => ∀ b, h ∣ (T.filter fun x => φ x = b).card).card := by
  have hR : ∀ b : G, ∃ t ⊆ P.filter (fun x => φ x = b),
      t.card = min (h - 1) (P.filter (fun x => φ x = b)).card := fun b =>
    Finset.exists_subset_card_eq (min_le_right _ _)
  choose Rb hRb hRc using hR
  set R : Finset α := P.filter (fun x => x ∈ Rb (φ x)) with hRdef
  have hRcard : R.card ≤ Fintype.card G * (h - 1) := by
    have hsub : R ⊆ Finset.univ.biUnion Rb := by
      intro x hx
      exact Finset.mem_biUnion.2 ⟨φ x, Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ (h - 1) fun b _ => ?_).trans (by simp)
    rw [hRc]; exact min_le_left _ _
  have hsurj : Set.SurjOn (fun T : Finset α => T \ R)
      (P.powerset.filter fun T => ∀ b, h ∣ (T.filter fun x => φ x = b).card)
      ((P \ R).powerset : Finset (Finset α)) := by
    intro S hS
    have hS' : S ⊆ P \ R := Finset.mem_powerset.1 hS
    have hk : ∀ b : G, ∃ t ⊆ Rb b, t.card =
        if (S.filter fun x => φ x = b) = ∅ then 0
        else (h - (S.filter fun x => φ x = b).card % h) % h := by
      intro b
      refine Finset.exists_subset_card_eq ?_
      split_ifs with he
      · exact Nat.zero_le _
      · obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.1 he
        rw [Finset.mem_filter] at hx
        have hxP := Finset.mem_sdiff.1 (hS' hx.1)
        have hxn : x ∉ Rb b := fun hxR => hxP.2 (Finset.mem_filter.2 ⟨hxP.1, by rw [hx.2]; exact hxR⟩)
        have hlt : (Rb b).card < (P.filter (fun x => φ x = b)).card :=
          Finset.card_lt_card ⟨hRb b, fun hsub => hxn (hsub (Finset.mem_filter.2 ⟨hxP.1, hx.2⟩))⟩
        have h1 : (Rb b).card = h - 1 := by
          rw [hRc] at hlt ⊢
          rcases le_total (h - 1) (P.filter (fun x => φ x = b)).card with h2 | h2
          · exact min_eq_left h2
          · rw [min_eq_right h2] at hlt; exact absurd hlt (lt_irrefl _)
        rw [h1]
        have := Nat.mod_lt (h - (S.filter fun x => φ x = b).card % h) hh
        omega
    choose R' hR' hR'c using hk
    refine ⟨S ∪ P.filter (fun x => x ∈ R' (φ x)), ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.union_subset (hS'.trans Finset.sdiff_subset) (Finset.filter_subset _ _),
        fun b => ?_⟩
      have e : (S ∪ P.filter (fun x => x ∈ R' (φ x))).filter (fun x => φ x = b)
          = (S.filter fun x => φ x = b) ∪ R' b := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr (h2 ▸ h1.2)
        · rintro (h1 | h1)
          · exact ⟨Or.inl h1.1, h1.2⟩
          · have := Finset.mem_filter.1 (hRb b (hR' b h1))
            exact ⟨Or.inr ⟨this.1, by rw [this.2]; exact h1⟩, this.2⟩
      have hd : Disjoint (S.filter fun x => φ x = b) (R' b) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        rw [Finset.mem_filter] at hx
        have hxP := Finset.mem_sdiff.1 (hS' hx.1)
        exact hxP.2 (Finset.mem_filter.2 ⟨hxP.1, by rw [hx.2]; exact hR' b hx'⟩)
      rw [e, Finset.card_union_of_disjoint hd, hR'c]
      split_ifs with he
      · rw [he]; simp
      · exact nat_pad h _ hh
    · show (S ∪ P.filter (fun x => x ∈ R' (φ x))) \ R = S
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, hRdef]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd ⟨h1.1, hR' _ h1.2⟩ h2
      · intro hx
        have hxP := Finset.mem_sdiff.1 (hS' hx)
        exact ⟨Or.inl hx, fun h2 => hxP.2 (Finset.mem_filter.2 h2)⟩
  have hcard := Finset.card_le_card_of_surjOn _ hsurj
  rw [Finset.card_powerset] at hcard
  have hsd : (P \ R).card = P.card - R.card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  have hRP : R.card ≤ P.card := Finset.card_le_card (Finset.filter_subset _ _)
  calc 2 ^ P.card = 2 ^ R.card * 2 ^ (P \ R).card := by
        rw [hsd, ← pow_add]; congr 1; omega
    _ ≤ 2 ^ (Fintype.card G * (h - 1)) * _ :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hRcard) hcard

/-! ## Primes of `K` above split primes of `F` -/

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

theorem conjStable_iff (𝔓 : PrimeK K) :
    IsConjStablePrime K 𝔓 ↔ ∀ x ∈ 𝔓.asIdeal, tauO K x ∈ 𝔓.asIdeal := by
  constructor
  · intro h x hx
    obtain ⟨y, hy, he⟩ := h x hx
    have : y = tauO K x := RingOfIntegers.ext (Subtype.ext he)
    rwa [← this]
  · intro h x hx
    exact ⟨tauO K x, h x hx, rfl⟩

/-- Every prime of `K` above a split prime of `F` is not stable under `τ`. -/
theorem not_stable_of_split {𝔭 : PrimeF K} (hs : IsSplitPrime K 𝔭) {𝔓 : PrimeK K}
    (ho : LiesOver K 𝔓 𝔭) : ¬ IsConjStablePrime K 𝔓 := by
  intro hst
  rw [conjStable_iff] at hst
  obtain ⟨𝔓₀, ho₀, hns⟩ := hs
  have hle : 𝔓₀.asIdeal ≤ 𝔓.asIdeal := by
    intro z hz
    have h1 : relNormO K z ∈ 𝔓₀.asIdeal.comap (inclO K) := by
      rw [Ideal.mem_comap, ← mul_tauO]
      exact Ideal.mul_mem_right _ _ hz
    have ho₀' : 𝔓₀.asIdeal.comap (inclO K) = 𝔭.asIdeal := ho₀
    have ho' : 𝔓.asIdeal.comap (inclO K) = 𝔭.asIdeal := ho
    rw [ho₀', ← ho', Ideal.mem_comap, ← mul_tauO] at h1
    rcases 𝔓.isPrime.mem_or_mem h1 with h2 | h2
    · exact h2
    · have := hst _ h2
      rwa [tauO_tauO] at this
  have heq : 𝔓₀.asIdeal = 𝔓.asIdeal := 𝔓₀.isMaximal.eq_of_le 𝔓.isPrime.ne_top hle
  apply hns
  rw [conjStable_iff, heq]
  exact hst

theorem eq_of_le {𝔭 𝔮 : PrimeF K} {𝔓 𝔔 : PrimeK K} (h𝔓 : LiesOver K 𝔓 𝔭)
    (h𝔔 : LiesOver K 𝔔 𝔮) (hle : 𝔔.asIdeal ≤ 𝔓.asIdeal) : 𝔮 = 𝔭 := by
  have h𝔓' : 𝔓.asIdeal.comap (inclO K) = 𝔭.asIdeal := h𝔓
  have h𝔔' : 𝔔.asIdeal.comap (inclO K) = 𝔮.asIdeal := h𝔔
  have h1 : 𝔮.asIdeal ≤ 𝔭.asIdeal := by
    rw [← h𝔓', ← h𝔔']; exact Ideal.comap_mono hle
  exact IsDedekindDomain.HeightOneSpectrum.ext (𝔮.isMaximal.eq_of_le 𝔭.isPrime.ne_top h1)

theorem eq_of_le_comap {𝔭 𝔮 : PrimeF K} {𝔓 𝔔 : PrimeK K} (h𝔓 : LiesOver K 𝔓 𝔭)
    (h𝔔 : LiesOver K 𝔔 𝔮) (hle : 𝔔.asIdeal ≤ 𝔓.asIdeal.comap (tauO K)) :
    𝔮 = 𝔭 ∧ 𝔔.asIdeal = 𝔓.asIdeal.comap (tauO K) := by
  have heq : 𝔔.asIdeal = 𝔓.asIdeal.comap (tauO K) :=
    𝔔.isMaximal.eq_of_le (Ideal.comap_ne_top _ 𝔓.isPrime.ne_top) hle
  refine ⟨?_, heq⟩
  have h𝔓' : 𝔓.asIdeal.comap (inclO K) = 𝔭.asIdeal := h𝔓
  have h𝔔' : 𝔔.asIdeal.comap (inclO K) = 𝔮.asIdeal := h𝔔
  apply IsDedekindDomain.HeightOneSpectrum.ext
  rw [← h𝔓', ← h𝔔', heq]
  ext z
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, tauO_inclO]

/-! ## The construction -/

section Construction

variable (P : Finset (PrimeF K)) (Q : PrimeF K → PrimeK K) {y : K.K}

/-- If `y ∈ 𝔔_𝔭 𝔞` for all `𝔭 ∈ T` and `∏_{𝔭 ∈ T} 𝔔_𝔭 = (c)`, then `y ∈ c𝔞`. -/
theorem exists_factor (hQ : ∀ 𝔭 ∈ P, LiesOver K (Q 𝔭) 𝔭 ∧
      y ∈ ((Q 𝔭).asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞)
    (hy : y ∈ 𝔞) (hy0 : y ≠ 0) {T : Finset (PrimeF K)} (hT : T ⊆ P) {c : 𝓞 K.K}
    (hc : Ideal.span {c} = ∏ 𝔭 ∈ T, (Q 𝔭).asIdeal) : ∃ a ∈ 𝔞, y = (c : K.K) * a := by
  have h𝔞 : 𝔞 ≠ 0 := by
    rintro rfl
    exact hy0 ((FractionalIdeal.mem_zero_iff _).1 hy)
  set J : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K :=
    FractionalIdeal.spanSingleton _ y * 𝔞⁻¹ with hJ
  have hJ1 : J ≤ 1 := by
    have h1 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) y ≤ 𝔞 :=
      FractionalIdeal.spanSingleton_le_iff_mem.2 hy
    calc J ≤ 𝔞 * 𝔞⁻¹ := mul_le_mul_left h1 _
      _ = 1 := mul_inv_cancel₀ h𝔞
  obtain ⟨B, hB⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hJ1
  have hBle : ∀ 𝔭 ∈ T, B ≤ (Q 𝔭).asIdeal := by
    intro 𝔭 h𝔭
    have h1 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) y
        ≤ ((Q 𝔭).asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞 :=
      FractionalIdeal.spanSingleton_le_iff_mem.2 (hQ 𝔭 (hT h𝔭)).2
    have h2 : J ≤ ((Q 𝔭).asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) := by
      calc J ≤ ((Q 𝔭).asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞 * 𝔞⁻¹ :=
            mul_le_mul_left h1 _
        _ = _ := by rw [mul_assoc, mul_inv_cancel₀ h𝔞, mul_one]
    rw [← hB] at h2
    exact FractionalIdeal.coeIdeal_le_coeIdeal K.K |>.1 h2
  have hdvd : (∏ 𝔭 ∈ T, (Q 𝔭).asIdeal) ∣ B := by
    refine Finset.prod_dvd_of_coprime ?_ fun 𝔭 h𝔭 => Ideal.dvd_iff_le.2 (hBle 𝔭 h𝔭)
    intro 𝔭 h𝔭 𝔮 h𝔮 hne
    show IsCoprime (Q 𝔭).asIdeal (Q 𝔮).asIdeal
    rw [Ideal.isCoprime_iff_sup_eq]
    refine Ideal.IsMaximal.coprime_of_ne (Q 𝔭).isMaximal (Q 𝔮).isMaximal fun he => hne ?_
    exact eq_of_le (hQ 𝔮 (hT h𝔮)).1 (hQ 𝔭 (hT h𝔭)).1 he.le
  obtain ⟨B', hB'⟩ := hdvd
  rw [← hc] at hB'
  have hspan : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) y
      = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) (c : K.K)
        * ((B' : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞) := by
    have h1 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) y = J * 𝔞 := by
      rw [hJ, mul_assoc, inv_mul_cancel₀ h𝔞, mul_one]
    rw [h1, ← hB, hB', FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
      mul_assoc]
  have hmem : y ∈ FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) (c : K.K)
        * ((B' : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞) := by
    rw [← hspan]; exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨a, ha, hya⟩ := FractionalIdeal.mem_singleton_mul.1 hmem
  refine ⟨a, ?_, hya⟩
  have hle : (B' : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞 ≤ 𝔞 := by
    calc (B' : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞 ≤ 1 * 𝔞 :=
          mul_le_mul_left FractionalIdeal.coeIdeal_le_one _
      _ = 𝔞 := one_mul _
  exact hle ha

/-- **The fibre contains one orbit for each set `T ⊆ P` with `∏_{𝔭 ∈ T} 𝔔_𝔭` principal**
(the ideals `(d_0) ∏_{𝔭 ∈ T} τ𝔔_𝔭/𝔔_𝔭` of Lemma `nc:lem:fibre`(b)). -/
theorem card_le_rStar (hQ : ∀ 𝔭 ∈ P, LiesOver K (Q 𝔭) 𝔭 ∧ ¬ IsConjStablePrime K (Q 𝔭) ∧
      y ∈ ((Q 𝔭).asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞)
    (hy : y ∈ 𝔞) (hy0 : y ≠ 0) (𝒯 : Finset (Finset (PrimeF K)))
    (h𝒯 : ∀ T ∈ 𝒯, T ⊆ P ∧ (∏ 𝔭 ∈ T, (Q 𝔭).asIdeal).IsPrincipal) :
    𝒯.card ≤ rStar K 𝔞 (relNorm K y) := by
  have hex : ∀ T ∈ 𝒯, ∃ c : 𝓞 K.K, ∃ a : K.K,
      Ideal.span {c} = ∏ 𝔭 ∈ T, (Q 𝔭).asIdeal ∧ a ∈ 𝔞 ∧ y = (c : K.K) * a := by
    intro T hT
    obtain ⟨c, hc⟩ := (h𝒯 T hT).2
    have hc' : Ideal.span {c} = ∏ 𝔭 ∈ T, (Q 𝔭).asIdeal := by
      rw [hc]
    obtain ⟨a, ha, hya⟩ := exists_factor P Q (fun 𝔭 h𝔭 => ⟨(hQ 𝔭 h𝔭).1, (hQ 𝔭 h𝔭).2.2⟩) hy hy0
      (h𝒯 T hT).1 hc'
    exact ⟨c, a, hc', ha, hya⟩
  choose! c a hc ha hya using hex
  -- the key step: the orbit determines `T`
  have key : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, ∀ u : (𝓞 K.K)ˣ,
      tau K (c T' : K.K) * a T' = ((u : 𝓞 K.K) : K.K) * (tau K (c T : K.K) * a T) → T ⊆ T' := by
    intro T hT T' hT' u hu 𝔭 h𝔭
    by_contra hn
    have ha0 : a T ≠ 0 := by
      rintro h0; exact hy0 (by rw [hya T hT, h0, mul_zero])
    have ha0' : a T' ≠ 0 := by
      rintro h0; exact hy0 (by rw [hya T' hT', h0, mul_zero])
    have h1 : (tau K (c T' : K.K) * (c T : K.K)) * (a T * a T')
        = (((u : 𝓞 K.K) : K.K) * tau K (c T : K.K) * (c T' : K.K)) * (a T * a T') := by
      have e1 : (c T : K.K) * a T = (c T' : K.K) * a T' := by rw [← hya T hT, ← hya T' hT']
      calc (tau K (c T' : K.K) * (c T : K.K)) * (a T * a T')
          = (tau K (c T' : K.K) * a T') * ((c T : K.K) * a T) := by ring
        _ = (((u : 𝓞 K.K) : K.K) * (tau K (c T : K.K) * a T)) * ((c T' : K.K) * a T') := by
            rw [hu, e1]
        _ = _ := by ring
    have h2 := mul_right_cancel₀ (mul_ne_zero ha0 ha0') h1
    have h3 : tauO K (c T') * c T = (u : 𝓞 K.K) * tauO K (c T) * c T' :=
      RingOfIntegers.ext h2
    have hcmem : c T ∈ (Q 𝔭).asIdeal := by
      have h4 : Ideal.span {c T} ≤ (Q 𝔭).asIdeal := by
        rw [hc T hT]
        exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ h𝔭)
      exact h4 (Ideal.mem_span_singleton_self _)
    have h4 : (u : 𝓞 K.K) * tauO K (c T) * c T' ∈ (Q 𝔭).asIdeal := by
      rw [← h3]; exact Ideal.mul_mem_left _ _ hcmem
    have h𝔭P := (h𝒯 T hT).1 h𝔭
    rcases (Q 𝔭).isPrime.mem_or_mem h4 with h5 | h5
    · rcases (Q 𝔭).isPrime.mem_or_mem h5 with h6 | h6
      · exact (Q 𝔭).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h6 u.isUnit)
      · have h7 : Ideal.span {c T} ≤ (Q 𝔭).asIdeal.comap (tauO K) :=
          (Ideal.span_singleton_le_iff_mem _).2 h6
        rw [hc T hT] at h7
        obtain ⟨𝔮, h𝔮, hle⟩ := (Ideal.IsPrime.prod_le (Ideal.comap_isPrime _ _)).1 h7
        obtain ⟨e1, e2⟩ := eq_of_le_comap (hQ 𝔭 h𝔭P).1 (hQ 𝔮 ((h𝒯 T hT).1 h𝔮)).1 hle
        subst e1
        refine (hQ 𝔮 h𝔭P).2.1 ((conjStable_iff _).2 fun x hx => ?_)
        rw [e2] at hx
        exact hx
    · have h7 : Ideal.span {c T'} ≤ (Q 𝔭).asIdeal :=
        (Ideal.span_singleton_le_iff_mem _).2 h5
      rw [hc T' hT'] at h7
      obtain ⟨𝔮, h𝔮, hle⟩ := (Ideal.IsPrime.prod_le (Q 𝔭).isPrime).1 h7
      have e1 := eq_of_le (hQ 𝔭 h𝔭P).1 (hQ 𝔮 ((h𝒯 T' hT').1 h𝔮)).1 hle
      exact hn (e1 ▸ h𝔮)
  unfold rStar
  rw [Set.ncard_eq_toFinset_card _ (Geo.fibreFinite K 𝔞 (relNorm K y))]
  refine Finset.card_le_card_of_injOn (fun T => orbitU1 K (tau K (c T : K.K) * a T)) ?_ ?_
  · intro T hT
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · have := (𝔞 : Submodule (𝓞 K.K) K.K).smul_mem (tauO K (c T)) (ha T hT)
      rw [Algebra.smul_def] at this
      exact this
    · rw [relNorm_mul, relNorm_tau, ← relNorm_mul, ← hya T hT]
  · intro T hT T' hT' heq
    have heq' : orbitU1 K (tau K (c T : K.K) * a T) = orbitU1 K (tau K (c T' : K.K) * a T') := heq
    have h1 : tau K (c T' : K.K) * a T' ∈ orbitU1 K (tau K (c T : K.K) * a T) := by
      rw [heq']; exact FibAlg.mem_orbitU1_self K _
    have h2 : tau K (c T : K.K) * a T ∈ orbitU1 K (tau K (c T' : K.K) * a T') := by
      rw [← heq']; exact FibAlg.mem_orbitU1_self K _
    obtain ⟨u, -, hu⟩ := h1
    obtain ⟨v, -, hv⟩ := h2
    exact Finset.Subset.antisymm (key T hT T' hT' u hu) (key T' hT' T hT v hv)

end Construction

/-! ## Lemma G -/

variable (K 𝔞)

/-- **Lemma `nc:lem:fibre`(c) (Lemma G), in the form `nc:eq:majorant`**, with
`C_G = 2^{h(h-1)}`, `h = h_K` the class number of `K`. -/
theorem fibreMajorant :
    FibreMajorant K 𝔞 ((2 : ℝ) ^ (classNumber K.K * (classNumber K.K - 1))) := by
  intro 𝒮 h𝒮 y hy hy0
  set P := 𝒮.filter fun 𝔭 => Hits K 𝔞 y 𝔭 with hP
  set h := classNumber K.K with hh
  have hpos : 0 < rStar K 𝔞 (relNorm K y) := FibAlg.rStar_pos K 𝔞 ⟨y, hy, hy0, rfl⟩
  have hmain : 2 ^ P.card ≤ 2 ^ (h * (h - 1)) * rStar K 𝔞 (relNorm K y) := by
    rcases P.eq_empty_or_nonempty with he | ⟨𝔭₀, h𝔭₀⟩
    · rw [he, Finset.card_empty, pow_zero]
      exact Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by positivity) hpos.ne')
    · obtain ⟨𝔓₀, -, -⟩ := (Finset.mem_filter.1 h𝔭₀).2
      let Q : PrimeF K → PrimeK K := fun 𝔭 =>
        if hh : Hits K 𝔞 y 𝔭 then hh.choose else 𝔓₀
      have hQ : ∀ 𝔭 ∈ P, LiesOver K (Q 𝔭) 𝔭 ∧ ¬ IsConjStablePrime K (Q 𝔭) ∧
          y ∈ ((Q 𝔭).asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞 := by
        intro 𝔭 h𝔭
        have hhit := (Finset.mem_filter.1 h𝔭).2
        have hsp := h𝒮 𝔭 (Finset.mem_filter.1 h𝔭).1
        have hQe : Q 𝔭 = hhit.choose := dite_eq_left hhit
        rw [hQe]
        exact ⟨hhit.choose_spec.1, not_stable_of_split hsp hhit.choose_spec.1,
          hhit.choose_spec.2⟩
      let φ : PrimeF K → ClassGroup (𝓞 K.K) := fun 𝔭 =>
        ClassGroup.mk0 ⟨(Q 𝔭).asIdeal, mem_nonZeroDivisors_of_ne_zero (Q 𝔭).ne_bot⟩
      have hc := comb φ h (classNumber_pos K.K) P
      refine hc.trans (Nat.mul_le_mul (le_of_eq rfl) ?_)
      refine card_le_rStar P Q hQ hy hy0 _ fun T hT => ?_
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      refine ⟨hT.1, ?_⟩
      have h1 : ∏ 𝔭 ∈ T, φ 𝔭 = 1 := by
        have := Finset.prod_comp (s := T) (fun b : ClassGroup (𝓞 K.K) => b) φ
        rw [this]
        refine Finset.prod_eq_one fun b _ => ?_
        obtain ⟨m, hm⟩ := hT.2 b
        rw [hm, pow_mul]
        show (b ^ Fintype.card (ClassGroup (𝓞 K.K))) ^ m = 1
        rw [pow_card_eq_one, one_pow]
      have h2 : ∏ 𝔭 ∈ T, φ 𝔭 = ClassGroup.mk0 (∏ 𝔭 ∈ T,
          (⟨(Q 𝔭).asIdeal, mem_nonZeroDivisors_of_ne_zero (Q 𝔭).ne_bot⟩ :
            nonZeroDivisors (Ideal (𝓞 K.K)))) := (map_prod _ _ _).symm
      rw [h2] at h1
      have hcoe : ((∏ 𝔭 ∈ T,
          (⟨(Q 𝔭).asIdeal, mem_nonZeroDivisors_of_ne_zero (Q 𝔭).ne_bot⟩ :
            nonZeroDivisors (Ideal (𝓞 K.K))) : nonZeroDivisors (Ideal (𝓞 K.K))) : Ideal (𝓞 K.K))
          = ∏ 𝔭 ∈ T, (Q 𝔭).asIdeal := Submonoid.coe_finsetProd _ _ _
      rw [← hcoe]
      exact (ClassGroup.mk0_eq_one_iff (Subtype.prop _)).1 h1
  have hr : (0 : ℝ) < rStar K 𝔞 (relNorm K y) := by exact_mod_cast hpos
  have hmainR : (2 : ℝ) ^ P.card ≤ (2 : ℝ) ^ (h * (h - 1)) * rStar K 𝔞 (relNorm K y) := by
    exact_mod_cast hmain
  rw [one_div, inv_le_iff_one_le_mul₀ hr, one_div, inv_pow]
  rw [mul_assoc, inv_mul_eq_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

end

end LemG
end PartIV
end ArithmeticRigidity
