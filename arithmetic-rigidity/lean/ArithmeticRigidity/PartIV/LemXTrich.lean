/-
# Part IV, Lemma `nc:lem:X`: the three cases

* `conjPrime`, `over_cases`: the primes of `K` above a prime `𝔭` of `F` are `𝔓` and `τ𝔓`.
* `hits_iff`: for a prime `𝔭` of a window, `𝔭 ∣ 𝔪_{N(y)}` if and only if `y ∈ ϖ_𝔭 𝔞` or
  `y ∈ τϖ_𝔭 𝔞`.
* `trichotomy`: if `y ∈ 𝔞 ∖ {0}` and `N(y)` is not good for the window `𝒲` (`ν₁ ∉ 𝒢_𝒲`), then
  (i) `𝗉_𝒲(y) < ϰ/4`, or (ii) `𝗉_𝒲(y) > 4ϰ`, or (iii) `y ∈ 𝔢𝔞` with `𝔢 = (a)`,
  `a ∈ sqSet 𝒲 𝔭 = {ϖ², ϖτϖ, τϖ²}` for some `𝔭 ∈ 𝒲`. This contains Lemma
  `nc:lem:reduced`(a) (existence of the window factorisation `ν = m_T ν₂`, `𝔪_{ν₂}` prime to
  `𝒲`) for the norms that are not in case (iii).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.SieveWindowProof
import ArithmeticRigidity.PartIV.LemGFibre

open NumberField
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace LemX

open PartIII Sieve

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-! ## The primes of `K` above a prime of `F` -/

theorem nonempty_primeK (K : CField) : Nonempty (PrimeK K) := by
  obtain ⟨I, hbot, htop⟩ := Ring.not_isField_iff_exists_ideal_bot_lt_and_lt_top.1
    (RingOfIntegers.not_isField K.K)
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I htop.ne
  exact ⟨⟨M, hM.isPrime, fun h => by rw [h] at hIM; exact (lt_of_lt_of_le hbot hIM).false⟩⟩

/-- The conjugate prime `τ𝔓`. -/
def conjPrime (𝔓 : PrimeK K) : PrimeK K where
  asIdeal := 𝔓.asIdeal.comap (tauO K)
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    intro h
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot 𝔓.ne_bot
    have h1 : tauO K x ∈ 𝔓.asIdeal.comap (tauO K) := by
      rw [Ideal.mem_comap, tauO_tauO]; exact hx
    rw [h, Ideal.mem_bot] at h1
    exact hx0 (tauO_injective (by rw [h1, map_zero]))

theorem conjPrime_liesOver {𝔓 : PrimeK K} {𝔭 : PrimeF K} (h : LiesOver K 𝔓 𝔭) :
    LiesOver K (conjPrime 𝔓) 𝔭 := by
  have h' : 𝔓.asIdeal.comap (inclO K) = 𝔭.asIdeal := h
  show (𝔓.asIdeal.comap (tauO K)).comap (inclO K) = 𝔭.asIdeal
  rw [← h']
  ext z
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, tauO_inclO]

/-- The primes of `K` above `𝔭` are `𝔓` and `τ𝔓`. -/
theorem over_cases {𝔓 𝔓' : PrimeK K} {𝔭 : PrimeF K} (h : LiesOver K 𝔓 𝔭)
    (h' : LiesOver K 𝔓' 𝔭) :
    𝔓'.asIdeal = 𝔓.asIdeal ∨ 𝔓'.asIdeal = 𝔓.asIdeal.comap (tauO K) := by
  have ho : 𝔓.asIdeal.comap (inclO K) = 𝔭.asIdeal := h
  have ho' : 𝔓'.asIdeal.comap (inclO K) = 𝔭.asIdeal := h'
  have hsub : (𝔓'.asIdeal : Set (𝓞 K.K)) ⊆ 𝔓.asIdeal ∪ (𝔓.asIdeal.comap (tauO K)) := by
    intro z hz
    have h1 : relNormO K z ∈ 𝔓'.asIdeal.comap (inclO K) := by
      rw [Ideal.mem_comap, ← mul_tauO]
      exact Ideal.mul_mem_right _ _ hz
    rw [ho', ← ho, Ideal.mem_comap, ← mul_tauO] at h1
    rcases 𝔓.isPrime.mem_or_mem h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr h2
  rcases (Ideal.subset_union).1 hsub with h1 | h1
  · exact Or.inl (𝔓'.isMaximal.eq_of_le 𝔓.isPrime.ne_top h1)
  · exact Or.inr (𝔓'.isMaximal.eq_of_le (Ideal.comap_ne_top _ 𝔓.isPrime.ne_top) h1)

theorem comap_span (a : 𝓞 K.K) :
    (Ideal.span {a}).comap (tauO K) = Ideal.span {tauO K a} := by
  ext r
  rw [Ideal.mem_comap, tauO_mem_span]

theorem mem_span_mul {g : 𝓞 K.K} {y : K.K} :
    y ∈ ((Ideal.span {g} : Ideal (𝓞 K.K)) : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞
      ↔ ∃ w ∈ 𝔞, y = (g : K.K) * w := by
  rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.mem_singleton_mul]

theorem int_mul_mem (c : 𝓞 K.K) {w : K.K} (hw : w ∈ 𝔞) : (c : K.K) * w ∈ 𝔞 := by
  have := (𝔞 : Submodule (𝓞 K.K) K.K).smul_mem c hw
  rwa [Algebra.smul_def] at this

theorem relNorm_prod (f : PrimeF K → 𝓞 K.K) (T : Finset (PrimeF K)) :
    relNorm K ((∏ 𝔭 ∈ T, f 𝔭 : 𝓞 K.K) : K.K) = ∏ 𝔭 ∈ T, relNorm K ((f 𝔭 : 𝓞 K.K) : K.K) := by
  refine Finset.induction_on T ?_ (fun 𝔭 T h𝔭 ih => ?_)
  · rw [Finset.prod_empty, Finset.prod_empty]
    exact relNorm_one K
  · rw [Finset.prod_insert h𝔭, Finset.prod_insert h𝔭,
      show ((f 𝔭 * ∏ 𝔮 ∈ T, f 𝔮 : 𝓞 K.K) : K.K)
        = (f 𝔭 : K.K) * ((∏ 𝔮 ∈ T, f 𝔮 : 𝓞 K.K) : K.K) from rfl, relNorm_mul, ih]

/-! ## Window primes -/

section Win

variable (W : Window K)

/-- `ϖ` or `τϖ`. -/
def IsGen (𝔭 : PrimeF K) (g : 𝓞 K.K) : Prop := g = W.gen 𝔭 ∨ g = tauO K (W.gen 𝔭)

theorem relNorm_isGen {𝔭 : PrimeF K} {g : 𝓞 K.K} (hg : IsGen W 𝔭 g) :
    relNorm K ((g : 𝓞 K.K) : K.K) = W.pi 𝔭 := by
  rcases hg with rfl | rfl
  · rfl
  · show relNorm K (tau K ((W.gen 𝔭 : 𝓞 K.K) : K.K)) = _
    rw [relNorm_tau]; rfl

/-- A prime of `K` above a window prime is `(ϖ)` or `(τϖ)`. -/
theorem exists_gen {𝔭 : PrimeF K} (h𝔭 : 𝔭 ∈ W.primes) {𝔓 : PrimeK K} (h : LiesOver K 𝔓 𝔭) :
    ∃ g : 𝓞 K.K, IsGen W 𝔭 g ∧ 𝔓.asIdeal = Ideal.span {g} := by
  obtain ⟨𝔓₀, ho, heq⟩ := W.principal 𝔭 h𝔭
  rcases over_cases ho h with h1 | h1
  · exact ⟨_, Or.inl rfl, by rw [h1, heq]⟩
  · exact ⟨_, Or.inr rfl, by rw [h1, heq, comap_span]⟩

/-- `𝔭 ∣ 𝔪_{N(y)}` for a window prime: `y ∈ ϖ𝔞` or `y ∈ τϖ·𝔞`. -/
theorem hits_iff {𝔭 : PrimeF K} (h𝔭 : 𝔭 ∈ W.primes) {y : K.K} :
    Hits K 𝔞 y 𝔭 ↔ ∃ g : 𝓞 K.K, IsGen W 𝔭 g ∧ ∃ w ∈ 𝔞, y = (g : K.K) * w := by
  constructor
  · rintro ⟨𝔓, ho, hy⟩
    obtain ⟨g, hg, heq⟩ := exists_gen W h𝔭 ho
    rw [heq, mem_span_mul] at hy
    exact ⟨g, hg, hy⟩
  · rintro ⟨g, hg, hy⟩
    obtain ⟨𝔓₀, ho, heq⟩ := W.principal 𝔭 h𝔭
    rcases hg with rfl | rfl
    · exact ⟨𝔓₀, ho, by rw [heq, mem_span_mul]; exact hy⟩
    · refine ⟨conjPrime 𝔓₀, conjPrime_liesOver ho, ?_⟩
      show y ∈ ((𝔓₀.asIdeal.comap (tauO K) : Ideal (𝓞 K.K)) :
        FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞
      rw [heq, comap_span, mem_span_mul]; exact hy

/-- The generators of `𝔓², 𝔓τ𝔓, τ𝔓²`. -/
def sqSet (𝔭 : PrimeF K) : Finset (𝓞 K.K) :=
  {W.gen 𝔭 * W.gen 𝔭, W.gen 𝔭 * tauO K (W.gen 𝔭), tauO K (W.gen 𝔭) * tauO K (W.gen 𝔭)}

theorem mul_mem_sqSet {𝔭 : PrimeF K} {g g' : 𝓞 K.K} (hg : IsGen W 𝔭 g) (hg' : IsGen W 𝔭 g') :
    g * g' ∈ sqSet W 𝔭 := by
  unfold sqSet
  rcases hg with rfl | rfl <;> rcases hg' with rfl | rfl <;> simp [mul_comm]

theorem card_sqSet_le (𝔭 : PrimeF K) : (sqSet W 𝔭).card ≤ 3 := Finset.card_le_three

/-- **The three cases of the proof of Lemma `nc:lem:X`**: if `ν = N(y)` is not good, then
(i) fewer than `ϰ/4` or (ii) more than `4ϰ` primes of `𝒲` divide `𝔪_ν`, or (iii)
`y ∈ 𝔢𝔞` with `𝔢 ∈ {𝔓², 𝔓τ𝔓, τ𝔓²}` for a prime `𝔭` of the window. -/
theorem trichotomy {y : K.K} (hy : y ∈ 𝔞) (hy0 : y ≠ 0)
    (hng : ¬ Good K 𝔞 W (relNorm K y)) :
    ((W.primes.filter fun 𝔭 => Hits K 𝔞 y 𝔭).card : ℝ) < W.mass / 4 ∨
    4 * W.mass < ((W.primes.filter fun 𝔭 => Hits K 𝔞 y 𝔭).card : ℝ) ∨
    ∃ 𝔭 ∈ W.primes, ∃ a ∈ sqSet W 𝔭, ∃ w ∈ 𝔞, y = (a : K.K) * w := by
  set T := W.primes.filter fun 𝔭 => Hits K 𝔞 y 𝔭 with hT
  by_contra hcon
  rw [not_or, not_or, not_lt, not_lt] at hcon
  obtain ⟨hc1, hc2, hc3⟩ := hcon
  have hTW : T ⊆ W.primes := Finset.filter_subset _ _
  apply hng
  -- the primes above `T` dividing `(y)𝔞⁻¹` and their generators
  have hex : ∀ 𝔭 ∈ T, ∃ 𝔓 : PrimeK K, ∃ g : 𝓞 K.K, LiesOver K 𝔓 𝔭 ∧
      y ∈ (𝔓.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞 ∧
      𝔓.asIdeal = Ideal.span {g} ∧ IsGen W 𝔭 g := by
    intro 𝔭 h𝔭
    obtain ⟨𝔓, ho, hy𝔓⟩ := (Finset.mem_filter.1 h𝔭).2
    obtain ⟨g, hg, heq⟩ := exists_gen W (hTW h𝔭) ho
    exact ⟨𝔓, g, ho, hy𝔓, heq, hg⟩
  haveI : Nonempty (PrimeK K) := nonempty_primeK K
  choose! Q g hQo hQy hQg hgen using hex
  set c : 𝓞 K.K := ∏ 𝔭 ∈ T, g 𝔭 with hc
  have hcspan : Ideal.span {c} = ∏ 𝔭 ∈ T, (Q 𝔭).asIdeal := by
    rw [hc, ← Ideal.prod_span_singleton]
    exact Finset.prod_congr rfl fun 𝔭 h𝔭 => (hQg 𝔭 h𝔭).symm
  obtain ⟨y₀, hy₀, hyc⟩ := LemG.exists_factor T Q (fun 𝔭 h𝔭 => ⟨hQo 𝔭 h𝔭, hQy 𝔭 h𝔭⟩) hy hy0
    (Finset.Subset.refl T) hcspan
  have hy₀0 : y₀ ≠ 0 := by
    rintro rfl; exact hy0 (by rw [hyc, mul_zero])
  have hNc : relNorm K ((c : 𝓞 K.K) : K.K) = W.m T := by
    rw [hc, relNorm_prod]
    exact Finset.prod_congr rfl fun 𝔭 h𝔭 => relNorm_isGen W (hgen 𝔭 h𝔭)
  refine ⟨T, W.mem_G.2 ⟨hTW, hc1, hc2⟩, relNorm K y₀, ⟨y₀, hy₀, hy₀0, rfl⟩, ?_, ?_⟩
  swap
  · rw [hyc, relNorm_mul, hNc]
  intro y' hy' hy'0 hN'
  rw [sieveInd_eq, if_pos]
  refine ⟨hy'0, fun 𝔭 h𝔭 hhit => ?_⟩
  obtain ⟨g', hg', w, hw, hy'w⟩ := (hits_iff W h𝔭).1 hhit
  have hw0 : w ≠ 0 := by
    rintro rfl; exact hy'0 (by rw [hy'w, mul_zero])
  obtain ⟨hprime, -, -, -⟩ := gen_prime W h𝔭
  have hgg : ((g' : 𝓞 K.K) : K.K) * tau K ((g' : 𝓞 K.K) : K.K)
      = ((W.gen 𝔭 : 𝓞 K.K) : K.K) * tau K ((W.gen 𝔭 : 𝓞 K.K) : K.K) := by
    rw [← incl_relNorm, ← incl_relNorm, relNorm_isGen W hg']; rfl
  have heq : y₀ * tau K y₀ = ((W.gen 𝔭 : 𝓞 K.K) : K.K) * tau K ((W.gen 𝔭 : 𝓞 K.K) : K.K)
      * ((1 : 𝓞 K.K) : K.K) * (w * tau K w) := by
    calc y₀ * tau K y₀ = incl K (relNorm K y₀) := (incl_relNorm K y₀).symm
      _ = y' * tau K y' := by rw [← hN', incl_relNorm]
      _ = ((g' : 𝓞 K.K) : K.K) * tau K ((g' : 𝓞 K.K) : K.K) * (w * tau K w) := by
          rw [hy'w, map_mul]; ring
      _ = _ := by
          rw [hgg, show (((1 : 𝓞 K.K) : 𝓞 K.K) : K.K) = 1 from rfl, mul_one]
  have hcase : ∃ g'' : 𝓞 K.K, IsGen W 𝔭 g'' ∧ ∃ z ∈ 𝔞, y₀ = (g'' : K.K) * z := by
    rcases mem_or_mem_of_norm hprime hy₀ hw hw0 heq with ⟨z, hz, hyz⟩ | ⟨z, hz, hyz⟩
    · exact ⟨_, Or.inl rfl, z, hz, hyz⟩
    · exact ⟨_, Or.inr rfl, z, hz, hyz⟩
  obtain ⟨g'', hg'', z, hz, hyz⟩ := hcase
  by_cases h𝔭T : 𝔭 ∈ T
  · refine hc3 ⟨𝔭, h𝔭, g 𝔭 * g'', mul_mem_sqSet W (hgen 𝔭 h𝔭T) hg'',
      ((∏ 𝔮 ∈ T.erase 𝔭, g 𝔮 : 𝓞 K.K) : K.K) * z, int_mul_mem _ hz, ?_⟩
    have h1 : c = g 𝔭 * ∏ 𝔮 ∈ T.erase 𝔭, g 𝔮 := (Finset.mul_prod_erase T g h𝔭T).symm
    rw [hyc, hyz, h1]
    show ((g 𝔭 : 𝓞 K.K) : K.K) * ((∏ 𝔮 ∈ T.erase 𝔭, g 𝔮 : 𝓞 K.K) : K.K) * _ = 
      ((g 𝔭 : 𝓞 K.K) : K.K) * ((g'' : 𝓞 K.K) : K.K) * _
    ring
  · apply h𝔭T
    rw [hT, Finset.mem_filter]
    refine ⟨h𝔭, (hits_iff W h𝔭).2 ⟨g'', hg'', (c : K.K) * z, int_mul_mem _ hz, ?_⟩⟩
    rw [hyc, hyz]; ring

end Win

end

end LemX
end PartIV
end ArithmeticRigidity
