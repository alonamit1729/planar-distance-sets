/-
# Part IV, Lemma `nc:lem:reduced`(b), (c): the window factorisation with reduced representatives

`windowReduced : WindowReduced K 𝔞 (2 * Geo.logConst K.K)` (the hypothesis (P) of
`SieveWindow.lean`), for every `K : CField`, every fractional ideal `𝔞` and every window:
for `T ⊆ 𝒲` and `m = m_T` there is a set `𝒳_m ⊂ 𝒪_K` of `2^{|T|}` elements of norm `m`
satisfying `nc:eq:22`, such that for every `ν₂ ∈ 𝒩_𝔞` with `𝔪_{ν₂}` prime to `𝒲` the map
`(x, y) ↦ xy` is a bijection `𝒳_m × Φ_{ν₂} → Φ_{mν₂}` and `r_*(mν₂) = 2^{|T|} r_*(ν₂)`
(`nc:eq:21`).

## Proof (the paper's, written with elements where possible)

* `tau_gen_not_mem`, `gen_not_mem_of_ne`: `τϖ_𝔭 ∉ (ϖ_𝔭)` (the prime splits), and
  `ϖ_𝔮, τϖ_𝔮 ∉ (ϖ_𝔭)` for `𝔮 ≠ 𝔭`.
* `mem_or_mem_of_norm` (the divisibility step, by unique factorisation of ideals of `𝒪_K`):
  if `d, y₀ ∈ 𝔞`, `y₀ ≠ 0` and `N(d) = N(ϖ) c N(y₀)` with `c` integral, then `d ∈ ϖ𝔞` or
  `d ∈ τ(ϖ)𝔞`.
* `exists_factor` (induction on `T`): every `d ∈ 𝔞` with `N(d) = m_T N(y₀)` is `x_± y` with
  `x_± = ∏_{𝔭 ∈ T} ϖ_𝔭^{(±)}`, `y ∈ 𝔞`, `N(y) = N(y₀)`. (No condition on `ν₂` is needed for
  this half.)
* `mem_of_mul_mem`, `not_mem_of_primeTo`: if `x_± y = x_±' y'` with different signs at `𝔭`,
  then `y'` (or `y`) lies in `ϖ_𝔭 𝔞`, which is excluded when `𝔪_{ν₂}` is prime to `𝒲`.
* `𝒳_m` consists of the reduced representatives `u x_±` (`SieveUnits.reducedRep`).

## ISSUES

1. (Paper, Lemma `nc:lem:reduced`(b).) Only the existence of the `2^{|T|}` pairwise
   non-associated elements `x_±` of norm `m` is used and proved; that `Φ^𝒪_m` has no other
   orbits follows from `exists_factor` with `𝔞 = 𝒪_K`, `y₀ = 1` and is not stated separately.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.SieveEquiv

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Sieve

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-! ## `τ` on `𝒪_K` -/

theorem tauO_tauO (z : 𝓞 K.K) : tauO K (tauO K z) = z :=
  RingOfIntegers.ext (by simp)

theorem tauO_injective : Function.Injective (tauO K) := fun a b h => by
  rw [← tauO_tauO a, h, tauO_tauO]

theorem tauO_inclO (z : 𝓞 K.F) : tauO K (inclO K z) = inclO K z :=
  RingOfIntegers.ext (tau_incl K z)

theorem mul_tauO (z : 𝓞 K.K) : z * tauO K z = inclO K (relNormO K z) :=
  RingOfIntegers.ext (by
    show (z : K.K) * tau K z = incl K (relNorm K z)
    rw [incl_relNorm])

theorem tauO_mem_span {a r : 𝓞 K.K} :
    tauO K r ∈ Ideal.span {a} ↔ r ∈ Ideal.span {tauO K a} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨tauO K s, by rw [← map_mul, ← hs, tauO_tauO]⟩
  · rintro ⟨s, hs⟩
    exact ⟨tauO K s, by rw [hs, map_mul, tauO_tauO]⟩

/-! ## The generators of a window -/

section Gen

variable (W : Window K)

theorem gen_prime {𝔭 : PrimeF K} (h : 𝔭 ∈ W.primes) :
    (Ideal.span {W.gen 𝔭}).IsPrime ∧ (Ideal.span {W.gen 𝔭}).IsMaximal ∧
      (Ideal.span {W.gen 𝔭}).comap (inclO K) = 𝔭.asIdeal ∧ W.gen 𝔭 ≠ 0 := by
  obtain ⟨𝔓, hover, heq⟩ := W.principal 𝔭 h
  rw [← heq]
  refine ⟨𝔓.isPrime, 𝔓.isMaximal, hover, fun h0 => 𝔓.ne_bot ?_⟩
  rw [heq, h0]; simp

/-- A split prime: `τϖ ∉ (ϖ)`. -/
theorem tau_gen_not_mem {𝔭 : PrimeF K} (h : 𝔭 ∈ W.primes) :
    tauO K (W.gen 𝔭) ∉ Ideal.span {W.gen 𝔭} := by
  intro hmem
  obtain ⟨hprime, hmax, hover, -⟩ := gen_prime W h
  obtain ⟨𝔓', hover', hns⟩ := W.split 𝔭 h
  have hstable : ∀ x ∈ Ideal.span {W.gen 𝔭}, tauO K x ∈ Ideal.span {W.gen 𝔭} := by
    intro x hx
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.1 hx
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ hmem
  have hle : 𝔓'.asIdeal ≤ Ideal.span {W.gen 𝔭} := by
    intro z hz
    have h1 : relNormO K z ∈ 𝔓'.asIdeal.comap (inclO K) := by
      rw [Ideal.mem_comap, ← mul_tauO]
      exact Ideal.mul_mem_right _ _ hz
    have hover'' : 𝔓'.asIdeal.comap (inclO K) = 𝔭.asIdeal := hover'
    rw [hover'', ← hover, Ideal.mem_comap, ← mul_tauO] at h1
    rcases hprime.mem_or_mem h1 with h2 | h2
    · exact h2
    · have := hstable _ h2
      rwa [tauO_tauO] at this
  have heq : 𝔓'.asIdeal = Ideal.span {W.gen 𝔭} :=
    𝔓'.isMaximal.eq_of_le hprime.ne_top hle
  apply hns
  intro x hx
  refine ⟨tauO K x, ?_, rfl⟩
  rw [heq] at hx ⊢
  exact hstable x hx

/-- Different primes of the window: `ϖ_𝔮, τϖ_𝔮 ∉ (ϖ_𝔭)`. -/
theorem gen_not_mem_of_ne {𝔭 𝔮 : PrimeF K} (h𝔭 : 𝔭 ∈ W.primes) (h𝔮 : 𝔮 ∈ W.primes)
    (hne : 𝔮 ≠ 𝔭) : W.gen 𝔮 ∉ Ideal.span {W.gen 𝔭} ∧
      tauO K (W.gen 𝔮) ∉ Ideal.span {W.gen 𝔭} := by
  obtain ⟨hprime, -, hover, -⟩ := gen_prime W h𝔭
  obtain ⟨-, -, hover𝔮, -⟩ := gen_prime W h𝔮
  have key : ∀ c : 𝓞 K.K, (Ideal.span {c}).comap (inclO K) = 𝔮.asIdeal →
      c ∉ Ideal.span {W.gen 𝔭} := by
    intro c hc hmem
    have hle : Ideal.span {c} ≤ Ideal.span {W.gen 𝔭} :=
      (Ideal.span_singleton_le_iff_mem _).2 hmem
    have h1 : 𝔮.asIdeal ≤ 𝔭.asIdeal := by
      rw [← hc, ← hover]; exact Ideal.comap_mono hle
    exact hne (IsDedekindDomain.HeightOneSpectrum.ext
      (𝔮.isMaximal.eq_of_le 𝔭.isPrime.ne_top h1))
  refine ⟨key _ hover𝔮, key _ ?_⟩
  rw [← hover𝔮]
  ext z
  rw [Ideal.mem_comap, Ideal.mem_comap, ← tauO_mem_span, tauO_inclO]

end Gen

/-! ## Two lemmas on a fractional ideal and a principal prime -/

/-- If `x' y ∈ a𝔞` with `y ∈ 𝔞`, `(a)` maximal and `x' ∉ (a)`, then `y ∈ a𝔞`. -/
theorem mem_of_mul_mem {a x' : 𝓞 K.K} (hmax : (Ideal.span {a}).IsMaximal)
    (hx' : x' ∉ Ideal.span {a}) {y : K.K} (hy : y ∈ 𝔞)
    (h : ∃ z ∈ 𝔞, (x' : K.K) * y = (a : K.K) * z) : ∃ z ∈ 𝔞, y = (a : K.K) * z := by
  obtain ⟨z, hz, hxy⟩ := h
  obtain ⟨s, i, hi, hsi⟩ := hmax.exists_inv hx'
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 hi
  have hsz : (s : K.K) * z ∈ 𝔞 := by
    have := (𝔞 : Submodule (𝓞 K.K) K.K).smul_mem s hz
    rwa [Algebra.smul_def] at this
  have hty : (t : K.K) * y ∈ 𝔞 := by
    have := (𝔞 : Submodule (𝓞 K.K) K.K).smul_mem t hy
    rwa [Algebra.smul_def] at this
  refine ⟨(s : K.K) * z + (t : K.K) * y, (𝔞 : Submodule (𝓞 K.K) K.K).add_mem hsz hty, ?_⟩
  have h1 : ((s : K.K) * (x' : K.K) + (a : K.K) * (t : K.K)) = 1 := by
    have := congrArg (fun v : 𝓞 K.K => (v : K.K)) hsi
    simpa using this
  calc y = ((s : K.K) * (x' : K.K) + (a : K.K) * (t : K.K)) * y := by rw [h1, one_mul]
    _ = (s : K.K) * ((x' : K.K) * y) + (a : K.K) * ((t : K.K) * y) := by ring
    _ = _ := by rw [hxy]; ring

/-- **The divisibility step**: if `d, y₀ ∈ 𝔞`, `y₀ ≠ 0`, `(a)` is prime and
`d τ(d) = a τ(a) c y₀ τ(y₀)` with `c ∈ 𝒪_K`, then `d ∈ a𝔞` or `d ∈ τ(a)𝔞`. -/
theorem mem_or_mem_of_norm {a c : 𝓞 K.K} (hprime : (Ideal.span {a}).IsPrime)
    {d y₀ : K.K} (hd : d ∈ 𝔞) (hy₀ : y₀ ∈ 𝔞) (hy₀0 : y₀ ≠ 0)
    (heq : d * tau K d = (a : K.K) * tau K (a : K.K) * (c : K.K) * (y₀ * tau K y₀)) :
    (∃ z ∈ 𝔞, d = (a : K.K) * z) ∨ ∃ z ∈ 𝔞, d = tau K (a : K.K) * z := by
  obtain ⟨δ, hδ, hint⟩ := 𝔞.isFractional
  have hδ0 : (δ : K.K) ≠ 0 := by
    have := nonZeroDivisors.ne_zero hδ
    exact_mod_cast this
  -- the integral ideal `A = δ𝔞`
  let A : Ideal (𝓞 K.K) :=
    { carrier := {r | ∃ z ∈ 𝔞, (r : K.K) = (δ : K.K) * z}
      add_mem' := by
        rintro r r' ⟨z, hz, h⟩ ⟨z', hz', h'⟩
        refine ⟨z + z', (𝔞 : Submodule (𝓞 K.K) K.K).add_mem hz hz', ?_⟩
        rw [show ((r + r' : 𝓞 K.K) : K.K) = (r : K.K) + (r' : K.K) from rfl, h, h']; ring
      zero_mem' := ⟨0, (𝔞 : Submodule (𝓞 K.K) K.K).zero_mem, by simp⟩
      smul_mem' := by
        rintro c' r ⟨z, hz, h⟩
        refine ⟨(c' : K.K) * z, ?_, ?_⟩
        · have := (𝔞 : Submodule (𝓞 K.K) K.K).smul_mem c' hz
          rwa [Algebra.smul_def] at this
        · rw [smul_eq_mul, show ((c' * r : 𝓞 K.K) : K.K) = (c' : K.K) * (r : K.K) from rfl, h]
          ring }
  have hA : ∀ r : 𝓞 K.K, r ∈ A ↔ ∃ z ∈ 𝔞, (r : K.K) = (δ : K.K) * z := fun r => Iff.rfl
  have hlift : ∀ b ∈ 𝔞, ∃ B : 𝓞 K.K, (B : K.K) = (δ : K.K) * b := by
    intro b hb
    obtain ⟨B, hB⟩ := hint b hb
    exact ⟨B, by rw [Algebra.smul_def] at hB; exact hB⟩
  obtain ⟨D, hD⟩ := hlift d hd
  obtain ⟨Y, hY⟩ := hlift y₀ hy₀
  have hDA : D ∈ A := (hA D).2 ⟨d, hd, hD⟩
  have hYA : Y ∈ A := (hA Y).2 ⟨y₀, hy₀, hY⟩
  have hY0 : Y ≠ 0 := by
    intro h
    rw [h] at hY
    have : (δ : K.K) * y₀ = 0 := by rw [← hY]; simp
    exact (mul_ne_zero hδ0 hy₀0) this
  have hA0 : A ≠ ⊥ := fun h => hY0 (by rw [h] at hYA; exact (Ideal.mem_bot).1 hYA)
  have htA0 : Ideal.map (tauO K) A ≠ ⊥ := by
    intro h
    have : tauO K Y ∈ Ideal.map (tauO K) A := Ideal.mem_map_of_mem _ hYA
    rw [h, Ideal.mem_bot] at this
    exact hY0 (tauO_injective (by rw [this, map_zero]))
  obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem A).2 hDA)
  obtain ⟨B₀, hB₀⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem A).2 hYA)
  -- the identity of elements
  have hel : D * tauO K D = a * (tauO K a * c) * (Y * tauO K Y) := by
    have hK : (D : K.K) * tau K (D : K.K)
        = (a : K.K) * (tau K (a : K.K) * (c : K.K)) * ((Y : K.K) * tau K (Y : K.K)) := by
      rw [hD, hY, map_mul, map_mul]
      linear_combination ((δ : K.K) * tau K (δ : K.K)) * heq
    exact RingOfIntegers.ext hK
  have hmapD : Ideal.map (tauO K) (Ideal.span {D}) = Ideal.span {tauO K D} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hmapY : Ideal.map (tauO K) (Ideal.span {Y}) = Ideal.span {tauO K Y} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hid : (A * Ideal.map (tauO K) A) * (B * Ideal.map (tauO K) B)
      = (A * Ideal.map (tauO K) A) *
        (Ideal.span {a * (tauO K a * c)} * (B₀ * Ideal.map (tauO K) B₀)) := by
    have h1 : Ideal.span {D} * Ideal.span {tauO K D}
        = Ideal.span {a * (tauO K a * c)} * (Ideal.span {Y} * Ideal.span {tauO K Y}) := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
        Ideal.span_singleton_mul_span_singleton, hel]
    rw [← hmapD, ← hmapY, hB, hB₀, Ideal.map_mul, Ideal.map_mul] at h1
    calc (A * Ideal.map (tauO K) A) * (B * Ideal.map (tauO K) B)
        = A * B * (Ideal.map (tauO K) A * Ideal.map (tauO K) B) := by ring
      _ = _ := h1
      _ = _ := by ring
  have hBB := mul_left_cancel₀ (mul_ne_zero hA0 htA0) hid
  have hle : B * Ideal.map (tauO K) B ≤ Ideal.span {a} := by
    rw [hBB]
    refine Ideal.mul_le_left.trans ?_
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_singleton.2 ⟨_, rfl⟩
  -- conclusion from `B ≤ (g)`
  have concl : ∀ g : 𝓞 K.K, B ≤ Ideal.span {g} → ∃ z ∈ 𝔞, d = (g : K.K) * z := by
    intro g hg
    have h1 : D ∈ A * Ideal.span {g} := by
      have : D ∈ Ideal.span {D} := Ideal.mem_span_singleton_self D
      rw [hB] at this
      exact Ideal.mul_mono_right hg this
    obtain ⟨α, hα, hαD⟩ := Ideal.mem_mul_span_singleton.1 h1
    obtain ⟨z, hz, hαz⟩ := (hA α).1 hα
    refine ⟨z, hz, ?_⟩
    have h2 : (δ : K.K) * d = (δ : K.K) * ((g : K.K) * z) := by
      rw [← hD, ← hαD, show ((α * g : 𝓞 K.K) : K.K) = (α : K.K) * (g : K.K) from rfl, hαz]; ring
    exact mul_left_cancel₀ hδ0 h2
  rcases (hprime.mul_le).1 hle with h | h
  · exact Or.inl (concl a h)
  · right
    have h1 : B ≤ Ideal.span {tauO K a} := by
      intro r hr
      have : tauO K r ∈ Ideal.span {a} := h (Ideal.mem_map_of_mem _ hr)
      exact tauO_mem_span.1 this
    exact concl _ h1

/-! ## Products of generators with signs -/

section Prod

variable (W : Window K)

/-- `ϖ_𝔭^{(±)}`: `ϖ_𝔭` if `s 𝔭`, else `τϖ_𝔭`. -/
def gs (s : PrimeF K → Bool) (𝔭 : PrimeF K) : 𝓞 K.K :=
  if s 𝔭 then W.gen 𝔭 else tauO K (W.gen 𝔭)

/-- `x_± = ∏_{𝔭 ∈ T} ϖ_𝔭^{(±)}`. -/
def xs (s : PrimeF K → Bool) (T : Finset (PrimeF K)) : 𝓞 K.K := ∏ 𝔭 ∈ T, gs W s 𝔭

theorem relNorm_gs (s : PrimeF K → Bool) (𝔭 : PrimeF K) :
    relNorm K ((gs W s 𝔭 : 𝓞 K.K) : K.K) = W.pi 𝔭 := by
  unfold gs Window.pi
  split_ifs
  · rfl
  · rw [coe_tauO, relNorm_tau]

theorem relNorm_xs (s : PrimeF K → Bool) (T : Finset (PrimeF K)) :
    relNorm K ((xs W s T : 𝓞 K.K) : K.K) = W.m T := by
  unfold xs Window.m
  refine Finset.induction_on T ?_ (fun 𝔭 T h𝔭 ih => ?_)
  · rw [Finset.prod_empty, Finset.prod_empty]
    exact relNorm_one K
  · rw [Finset.prod_insert h𝔭, Finset.prod_insert h𝔭,
      show ((gs W s 𝔭 * ∏ 𝔮 ∈ T, gs W s 𝔮 : 𝓞 K.K) : K.K)
        = (gs W s 𝔭 : K.K) * ((∏ 𝔮 ∈ T, gs W s 𝔮 : 𝓞 K.K) : K.K) from rfl,
      relNorm_mul, relNorm_gs, ih]

theorem xs_mem {s : PrimeF K → Bool} {T : Finset (PrimeF K)} {𝔭 : PrimeF K} (h𝔭 : 𝔭 ∈ T)
    (hs : s 𝔭 = true) : xs W s T ∈ Ideal.span {W.gen 𝔭} := by
  have h1 : gs W s 𝔭 = W.gen 𝔭 := by unfold gs; rw [if_pos hs]
  rw [Ideal.mem_span_singleton, ← h1]
  exact Finset.dvd_prod_of_mem _ h𝔭

theorem xs_not_mem {s : PrimeF K → Bool} {T : Finset (PrimeF K)} (hT : T ⊆ W.primes)
    {𝔭 : PrimeF K} (h𝔭 : 𝔭 ∈ W.primes) (hs : 𝔭 ∈ T → s 𝔭 = false) :
    xs W s T ∉ Ideal.span {W.gen 𝔭} := by
  intro h
  obtain ⟨𝔮, h𝔮, hmem⟩ := ((gen_prime W h𝔭).1.prod_mem_iff).1 h
  by_cases hq : 𝔮 = 𝔭
  · subst hq
    have h1 : gs W s 𝔮 = tauO K (W.gen 𝔮) := by
      unfold gs; rw [hs h𝔮]; rfl
    rw [h1] at hmem
    exact tau_gen_not_mem W h𝔭 hmem
  · unfold gs at hmem
    split_ifs at hmem
    · exact (gen_not_mem_of_ne W h𝔭 (hT h𝔮) hq).1 hmem
    · exact (gen_not_mem_of_ne W h𝔭 (hT h𝔮) hq).2 hmem

theorem xs_ne_zero {s : PrimeF K → Bool} {T : Finset (PrimeF K)} (hT : T ⊆ W.primes) :
    xs W s T ≠ 0 := by
  unfold xs
  rw [Finset.prod_ne_zero_iff]
  intro 𝔭 h𝔭
  have h0 := (gen_prime W (hT h𝔭)).2.2.2
  unfold gs
  split_ifs
  · exact h0
  · exact fun h => h0 (tauO_injective (by rw [h, map_zero]))

/-- An element of a fibre that is prime to the window is not in `ϖ_𝔭 𝔞`. -/
theorem not_mem_of_primeTo {ν₂ : K.F} (hprime : PrimeTo K 𝔞 W ν₂) {y : K.K}
    (hy : y ∈ fibre K 𝔞 ν₂) (hy0 : y ≠ 0) {𝔭 : PrimeF K} (h𝔭 : 𝔭 ∈ W.primes) :
    ¬ ∃ z ∈ 𝔞, y = ((W.gen 𝔭 : 𝓞 K.K) : K.K) * z := by
  rintro ⟨z, hz, hyz⟩
  have h1 := hprime y hy.1 hy0 hy.2
  unfold sieveInd at h1
  obtain ⟨𝔓, hover, heq⟩ := W.principal 𝔭 h𝔭
  have hmem : ((W.gen 𝔭 : 𝓞 K.K) : K.K)
      ∈ (𝔓.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) :=
    (FractionalIdeal.mem_coeIdeal _).2 ⟨W.gen 𝔭, by rw [heq]; exact Ideal.mem_span_singleton_self _,
      rfl⟩
  have hcond : ¬ (y ≠ 0 ∧ ∀ 𝔓 : PrimeK K, (∃ 𝔭 ∈ W.primes, LiesOver K 𝔓 𝔭) →
      y ∉ (𝔓.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞) := fun hc =>
    hc.2 𝔓 ⟨𝔭, h𝔭, hover⟩ (by rw [hyz]; exact FractionalIdeal.mul_mem_mul hmem hz)
  rw [if_neg hcond] at h1
  exact zero_ne_one h1

/-- **The factorisation** (Lemma `nc:lem:reduced`(a), (c), existence): every `d ∈ 𝔞` with
`N(d) = m_T N(y₀)` is `x_± y` with `y ∈ 𝔞`, `N(y) = N(y₀)`. -/
theorem exists_factor (T : Finset (PrimeF K)) : T ⊆ W.primes → ∀ {d y₀ : K.K}, d ∈ 𝔞 →
    y₀ ∈ 𝔞 → y₀ ≠ 0 → relNorm K d = W.m T * relNorm K y₀ →
    ∃ s : PrimeF K → Bool, ∃ y ∈ 𝔞, relNorm K y = relNorm K y₀ ∧
      d = ((xs W s T : 𝓞 K.K) : K.K) * y := by
  refine Finset.induction_on T ?_ (fun 𝔭 T h𝔭 ih => ?_)
  · intro _ d y₀ hd _ _ hN
    refine ⟨fun _ => true, d, hd, ?_, ?_⟩
    · rw [hN]; unfold Window.m; rw [Finset.prod_empty, one_mul]
    · unfold xs; rw [Finset.prod_empty]
      exact (one_mul d).symm
  · intro hT d y₀ hd hy₀ hy₀0 hN
    have h𝔭W : 𝔭 ∈ W.primes := hT (Finset.mem_insert_self _ _)
    have hTW : T ⊆ W.primes := fun 𝔮 h => hT (Finset.mem_insert_of_mem h)
    obtain ⟨hprime, -, -, ha0⟩ := gen_prime W h𝔭W
    have ha0' : ((W.gen 𝔭 : 𝓞 K.K) : K.K) ≠ 0 := by exact_mod_cast ha0
    have hπ0 : W.pi 𝔭 ≠ 0 := fun h => ha0' ((relNorm_eq_zero K).1 h)
    have hm : W.m (insert 𝔭 T) = W.pi 𝔭 * W.m T := by
      unfold Window.m; exact Finset.prod_insert h𝔭
    obtain ⟨c, hc⟩ : ∃ c : 𝓞 K.K, (c : K.K) = incl K (W.m T) := by
      refine ⟨xs W (fun _ => true) T * tauO K (xs W (fun _ => true) T), ?_⟩
      show ((xs W (fun _ => true) T : 𝓞 K.K) : K.K) * tau K (xs W (fun _ => true) T : K.K) = _
      rw [← incl_relNorm, relNorm_xs]
    have hπ : ((W.gen 𝔭 : 𝓞 K.K) : K.K) * tau K ((W.gen 𝔭 : 𝓞 K.K) : K.K)
        = incl K (W.pi 𝔭) := (incl_relNorm K _).symm
    have heq : d * tau K d = ((W.gen 𝔭 : 𝓞 K.K) : K.K) * tau K ((W.gen 𝔭 : 𝓞 K.K) : K.K)
        * (c : K.K) * (y₀ * tau K y₀) := by
      calc d * tau K d = incl K (relNorm K d) := (incl_relNorm K d).symm
        _ = incl K (W.pi 𝔭) * incl K (W.m T) * incl K (relNorm K y₀) := by
            rw [hN, hm, map_mul, map_mul]
        _ = _ := by rw [← hc, incl_relNorm K y₀, ← hπ]
    have fin : ∀ b : Bool, ∀ z ∈ 𝔞,
        d = ((if b then W.gen 𝔭 else tauO K (W.gen 𝔭) : 𝓞 K.K) : K.K) * z →
        ∃ s : PrimeF K → Bool, ∃ y ∈ 𝔞, relNorm K y = relNorm K y₀ ∧
          d = ((xs W s (insert 𝔭 T) : 𝓞 K.K) : K.K) * y := by
      intro b z hz hdz
      have hNg : relNorm K ((if b then W.gen 𝔭 else tauO K (W.gen 𝔭) : 𝓞 K.K) : K.K)
          = W.pi 𝔭 := by
        cases b
        · show relNorm K (tau K ((W.gen 𝔭 : 𝓞 K.K) : K.K)) = _
          rw [relNorm_tau]; rfl
        · rfl
      have hNz : relNorm K z = W.m T * relNorm K y₀ := by
        have h1 := hN
        rw [hdz, relNorm_mul, hNg, hm, mul_assoc] at h1
        exact mul_left_cancel₀ hπ0 h1
      obtain ⟨s', y, hy, hNy, hzy⟩ := ih hTW hz hy₀ hy₀0 hNz
      refine ⟨Function.update s' 𝔭 b, y, hy, hNy, ?_⟩
      have hx : xs W (Function.update s' 𝔭 b) (insert 𝔭 T)
          = (if b then W.gen 𝔭 else tauO K (W.gen 𝔭)) * xs W s' T := by
        unfold xs
        rw [Finset.prod_insert h𝔭]
        congr 1
        · unfold gs; rw [Function.update_self]
        · refine Finset.prod_congr rfl fun 𝔮 h𝔮 => ?_
          unfold gs
          have hne : 𝔮 ≠ 𝔭 := fun h => h𝔭 (by rw [← h]; exact h𝔮)
          rw [Function.update_of_ne hne]
      rw [hx, hdz, hzy]
      show _ = ((if b then W.gen 𝔭 else tauO K (W.gen 𝔭) : 𝓞 K.K) : K.K)
        * ((xs W s' T : 𝓞 K.K) : K.K) * y
      ring
    rcases mem_or_mem_of_norm hprime hd hy₀ hy₀0 heq with ⟨z, hz, hdz⟩ | ⟨z, hz, hdz⟩
    · exact fin true z hz hdz
    · exact fin false z hz hdz

end Prod

/-! ## Lemma `nc:lem:reduced`(b), (c) -/

theorem exists_mem_diff {α : Type*} {S S' : Finset α} (h : S ≠ S') :
    ∃ p, (p ∈ S ∧ p ∉ S') ∨ (p ∈ S' ∧ p ∉ S) := by
  by_contra hall
  apply h
  ext p
  by_contra hx
  exact hall ⟨p, by tauto⟩

/-- **Lemma `nc:lem:reduced`(b), (c)** (window factorisation with reduced representatives),
with `C_Λ = 2 · Geo.logConst K`. -/
theorem windowReduced : WindowReduced K 𝔞 (2 * Geo.logConst K.K) := by
  intro W T hT
  let sg : Finset (PrimeF K) → PrimeF K → Bool := fun S 𝔭 => decide (𝔭 ∈ S)
  have hxs0 : ∀ S : Finset (PrimeF K), ((xs W (sg S) T : 𝓞 K.K) : K.K) ≠ 0 := fun S => by
    have := xs_ne_zero W (s := sg S) hT
    exact_mod_cast this
  choose u hu hsize using fun S : Finset (PrimeF K) => reducedRep K _ (hxs0 S)
  let xr : Finset (PrimeF K) → 𝓞 K.K := fun S => (u S : 𝓞 K.K) * xs W (sg S) T
  have hxr0 : ∀ S, ((xr S : 𝓞 K.K) : K.K) ≠ 0 := fun S =>
    mul_ne_zero (unit_coe_ne_zero (u S)) (hxs0 S)
  have hNxr : ∀ S, relNorm K ((xr S : 𝓞 K.K) : K.K) = W.m T := by
    intro S
    show relNorm K (((u S : 𝓞 K.K) : K.K) * ((xs W (sg S) T : 𝓞 K.K) : K.K)) = _
    rw [relNorm_mul, relNorm_xs, show relNorm K ((u S : 𝓞 K.K) : K.K) = 1 from hu S, one_mul]
  have hunit_mem : ∀ (S : Finset (PrimeF K)) (a : 𝓞 K.K),
      xr S ∈ Ideal.span {a} ↔ xs W (sg S) T ∈ Ideal.span {a} := fun S a =>
    Ideal.unit_mul_mem_iff_mem _ (u S).isUnit
  have hsep : ∀ S S' : Finset (PrimeF K), S ⊆ T → ∀ 𝔭, 𝔭 ∈ S → 𝔭 ∉ S' →
      xr S ∈ Ideal.span {W.gen 𝔭} ∧ xr S' ∉ Ideal.span {W.gen 𝔭} := by
    intro S S' hS 𝔭 h1 h2
    refine ⟨(hunit_mem S _).2 (xs_mem W (hS h1) (by simp [sg, h1])), fun h => ?_⟩
    exact xs_not_mem W hT (hT (hS h1)) (fun _ => by simp [sg, h2]) ((hunit_mem S' _).1 h)
  have hinjS : Set.InjOn xr (T.powerset : Set (Finset (PrimeF K))) := by
    intro S hS S' hS' heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hS hS'
    by_contra hne
    obtain ⟨𝔭, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_mem_diff hne
    · obtain ⟨a1, a2⟩ := hsep S S' hS 𝔭 h1 h2
      rw [heq] at a1
      exact a2 a1
    · obtain ⟨a1, a2⟩ := hsep S' S hS' 𝔭 h1 h2
      rw [← heq] at a1
      exact a2 a1
  obtain ⟨X, hXdef⟩ : ∃ X : Finset (𝓞 K.K), X = T.powerset.image xr := ⟨_, rfl⟩
  have hXmem : ∀ x ∈ X, ∃ S, S ⊆ T ∧ xr S = x := by
    intro x hx
    rw [hXdef] at hx
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨S, Finset.mem_powerset.1 hS, rfl⟩
  have hXcard : X.card = 2 ^ T.card := by
    rw [hXdef, Finset.card_image_of_injOn hinjS, Finset.card_powerset]
  refine ⟨X, hXcard, ?_, ?_⟩
  · intro x hx
    obtain ⟨S, -, rfl⟩ := hXmem x hx
    refine ⟨hNxr S, fun σ => ?_⟩
    have h := hsize S σ
    have h1 : ‖σ ((xs W (sg S) T : 𝓞 K.K) : K.K)‖ * ‖σ (tau K ((xs W (sg S) T : 𝓞 K.K) : K.K))‖
        = ‖σ (incl K (W.m T))‖ := by
      rw [← norm_mul, ← map_mul, ← incl_relNorm, relNorm_xs]
    rw [h1] at h
    exact h
  · intro ν₂ hν₂ hprime
    obtain ⟨y₀, hy₀, hy₀0, hNy₀⟩ := hν₂
    have hν₂0 : ν₂ ≠ 0 := by
      rw [← hNy₀]; exact fun h => hy₀0 ((relNorm_eq_zero K).1 h)
    -- surjectivity
    have hsurj : ∀ d ∈ fibre K 𝔞 (W.m T * ν₂), ∃ x ∈ X, ∃ y ∈ fibre K 𝔞 ν₂,
        ((x : 𝓞 K.K) : K.K) * y = d := by
      intro d hd
      obtain ⟨s, y, hy, hNy, hdy⟩ := exists_factor W T hT hd.1 hy₀ hy₀0 (by rw [hd.2, hNy₀])
      obtain ⟨S, hSdef⟩ : ∃ S : Finset (PrimeF K), S = T.filter (fun 𝔭 => s 𝔭 = true) :=
        ⟨_, rfl⟩
      have hxs : xs W s T = xs W (sg S) T := by
        unfold xs
        refine Finset.prod_congr rfl fun 𝔭 h𝔭 => ?_
        have : sg S 𝔭 = s 𝔭 := by
          simp only [sg, hSdef, Finset.mem_filter, h𝔭, true_and]
          cases s 𝔭 <;> simp
        unfold gs; rw [this]
      have hS : S ⊆ T := by rw [hSdef]; exact Finset.filter_subset _ _
      refine ⟨xr S, by rw [hXdef]; exact Finset.mem_image_of_mem _ (Finset.mem_powerset.2 hS),
        ((((u S)⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * y,
        smul_mem_fibre ((U1 K).inv_mem (hu S)) ⟨hy, hNy.trans hNy₀⟩, ?_⟩
      rw [hdy, hxs]
      show ((u S : 𝓞 K.K) : K.K) * ((xs W (sg S) T : 𝓞 K.K) : K.K)
        * (((((u S)⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * y) = _
      linear_combination (((xs W (sg S) T : 𝓞 K.K) : K.K) * y) * unit_inv_mul (u S)
    -- injectivity
    have hcontra : ∀ S S' : Finset (PrimeF K), S ⊆ T → ∀ 𝔭, 𝔭 ∈ S → 𝔭 ∉ S' →
        ∀ y ∈ fibre K 𝔞 ν₂, ∀ y' ∈ fibre K 𝔞 ν₂,
        ((xr S : 𝓞 K.K) : K.K) * y = ((xr S' : 𝓞 K.K) : K.K) * y' → False := by
      intro S S' hS 𝔭 h1 h2 y hy y' hy' heq
      obtain ⟨a1, a2⟩ := hsep S S' hS 𝔭 h1 h2
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 a1
      have hy'0 : y' ≠ 0 := fun h => hν₂0 (by rw [← hy'.2, h, relNorm_zero])
      have h𝔭W : 𝔭 ∈ W.primes := hT (hS h1)
      refine not_mem_of_primeTo W hprime hy' hy'0 h𝔭W
        (mem_of_mul_mem (gen_prime W h𝔭W).2.1 a2 hy'.1 ⟨(t : K.K) * y, ?_, ?_⟩)
      · have := (𝔞 : Submodule (𝓞 K.K) K.K).smul_mem t hy.1
        rwa [Algebra.smul_def] at this
      · rw [← heq, ht]
        show ((W.gen 𝔭 : 𝓞 K.K) : K.K) * (t : K.K) * y = _
        ring
    have hinj : ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ fibre K 𝔞 ν₂, ∀ y' ∈ fibre K 𝔞 ν₂,
        ((x : 𝓞 K.K) : K.K) * y = ((x' : 𝓞 K.K) : K.K) * y' → x = x' := by
      intro x hx x' hx' y hy y' hy' heq
      obtain ⟨S, hS, rfl⟩ := hXmem x hx
      obtain ⟨S', hS', rfl⟩ := hXmem x' hx'
      by_contra hne
      have hSS : S ≠ S' := fun h => hne (by rw [h])
      obtain ⟨𝔭, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_mem_diff hSS
      · exact hcontra S S' hS 𝔭 h1 h2 y hy y' hy' heq
      · exact hcontra S' S hS' 𝔭 h1 h2 y' hy' y hy heq.symm
    refine ⟨?_, hsurj, hinj⟩
    -- the count of orbits
    obtain ⟨Orb₂, hOrb₂⟩ : ∃ O : Set (Set K.K),
        O = {o | ∃ d ∈ fibre K 𝔞 ν₂, o = orbitU1 K d} := ⟨_, rfl⟩
    obtain ⟨Orb, hOrb⟩ : ∃ O : Set (Set K.K),
        O = {o | ∃ d ∈ fibre K 𝔞 (W.m T * ν₂), o = orbitU1 K d} := ⟨_, rfl⟩
    let F : 𝓞 K.K × Set K.K → Set K.K := fun p => (fun y => (p.1 : K.K) * y) '' p.2
    have hF : ∀ (x : 𝓞 K.K) (y : K.K), F (x, orbitU1 K y) = orbitU1 K ((x : K.K) * y) := by
      intro x y
      ext w
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v, hv, by ring⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨((v : 𝓞 K.K) : K.K) * y, ⟨v, hv, rfl⟩, by ring⟩
    have hfib : ∀ x ∈ X, ∀ y ∈ fibre K 𝔞 ν₂, ((x : 𝓞 K.K) : K.K) * y ∈ fibre K 𝔞 (W.m T * ν₂) := by
      intro x hx y hy
      obtain ⟨S, -, rfl⟩ := hXmem x hx
      refine ⟨?_, by rw [relNorm_mul, hNxr, hy.2]⟩
      have := (𝔞 : Submodule (𝓞 K.K) K.K).smul_mem (xr S) hy.1
      rwa [Algebra.smul_def] at this
    have hbij : Set.BijOn F ((X : Set (𝓞 K.K)) ×ˢ Orb₂) Orb := by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨x, o⟩ ⟨hx, ho⟩
        rw [hOrb₂] at ho
        obtain ⟨y, hy, rfl⟩ := ho
        rw [hOrb]
        exact ⟨(x : K.K) * y, hfib x hx y hy, hF x y⟩
      · rintro ⟨x, o⟩ ⟨hx, ho⟩ ⟨x', o'⟩ ⟨hx', ho'⟩ hFF
        rw [hOrb₂] at ho ho'
        obtain ⟨y, hy, rfl⟩ := ho
        obtain ⟨y', hy', rfl⟩ := ho'
        rw [hF, hF] at hFF
        have hmem : (x : K.K) * y ∈ orbitU1 K ((x' : K.K) * y') := by
          rw [← hFF]; exact Geo.mem_orbitU1_self K _
        obtain ⟨v, hv, hxy⟩ := hmem
        have hxy' : (x : K.K) * y = (x' : K.K) * (((v : 𝓞 K.K) : K.K) * y') := by
          rw [hxy]; ring
        have hvy' := smul_mem_fibre hv hy'
        have hxx : x = x' := hinj x hx x' hx' y hy _ hvy' hxy'
        subst hxx
        obtain ⟨S, -, hS⟩ := hXmem x hx
        have hx0 : (x : K.K) ≠ 0 := by rw [← hS]; exact hxr0 S
        have hyy : y = ((v : 𝓞 K.K) : K.K) * y' := mul_left_cancel₀ hx0 hxy'
        rw [hyy, orbitU1_smul hv]
      · intro o ho
        rw [hOrb] at ho
        obtain ⟨d, hd, rfl⟩ := ho
        obtain ⟨x, hx, y, hy, hxy⟩ := hsurj d hd
        exact ⟨(x, orbitU1 K y), ⟨hx, by rw [hOrb₂]; exact ⟨y, hy, rfl⟩⟩, by rw [hF, hxy]⟩
    have h1 : Orb.ncard = ((X : Set (𝓞 K.K)) ×ˢ Orb₂).ncard := by
      rw [← hbij.image_eq, hbij.injOn.ncard_image]
    have h2 : rStar K 𝔞 (W.m T * ν₂) = Orb.ncard := by rw [hOrb]; rfl
    have h3 : rStar K 𝔞 ν₂ = Orb₂.ncard := by rw [hOrb₂]; rfl
    rw [h2, h3, h1, Set.ncard_prod, Set.ncard_coe_finset, hXcard]

end
end Sieve
end PartIV
end ArithmeticRigidity
