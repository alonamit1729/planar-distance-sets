/-
# Part IV: the fibres of the local norm at a non-split prime (Lemma `cm:lem:local`(b))

Paper: `hexagon/part3.tex`, Lemma `cm:lem:local`(a), (b) (proof: "the proof of
Lemma `ds:lem:local` applies ... It uses only: in the inert case the norm maps `𝒪_{K,v}^×` onto
`𝒪_v^×`; in the ramified case the norm of a uniformiser of `K_v` is a uniformiser of `F_v` and
`N(𝒪_{K,v}^×)` has index 2 in `𝒪_v^×`").

This file proves exactly that reduction, at finite level and without measures. For a prime `𝔭`
of `F` with one prime `𝔓` of `K` above it, `𝔭𝒪_K = 𝔓^m`, `m c = 2` (`NonSplitData K 𝔭 m c`;
inert: `(m, c) = (1, 2)`, ramified: `(2, 1)`, tame or wild):

* `ncard_fibSet_unit_le`: the fibre of `N : 𝒪_K/𝔭^k𝒪_K → 𝒪_F/𝔭^k` over a unit class is no larger
  than the fibre over `1` (multiplication by an inverse);
* `NonSplitData.ncard_fibSet_step`: for `s ∈ 𝔭`, the fibre over `s` at level `k' + c` is at most
  `#(𝒪_K/𝔓)` times a fibre at level `k'` (division by a uniformiser `ϖ` of `𝔓`; `N(ϖ)` has
  `𝔭`-valuation `c`);
* `NonSplitData.ncard_fibSet_bound`, **`fibreBound_of_unit`**: `FibreBound K 𝔭 k d` for all `k`
  from `UnitFibreBound K 𝔭 k d` (the fibre over `1`) for all `k ≥ 1`, if `0 < d ≤ 1`.

`UnitFibreBound` is the finite-level form of the two facts of local class field theory quoted
above. The data `NonSplitData` are constructed in `NKLevelStruct.lean`.
No `sorry`, no axioms beyond the three standard ones.
-/
import ArithmeticRigidity.PartIV.NKLevelSplit

open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace NKLevel

open PartIII PartII.NormKneser

noncomputable section

attribute [local instance] numberField_K numberField_F

/-! ## Powers of a prime of a Dedekind domain -/

section Dedekind

variable {A : Type*} [CommRing A] [IsDedekindDomain A] (P : IsDedekindDomain.HeightOneSpectrum A)

theorem pow_le_pow_iff' {a b : ℕ} : P.asIdeal ^ a ≤ P.asIdeal ^ b ↔ b ≤ a :=
  (Ideal.pow_right_strictAnti P.asIdeal P.ne_bot P.isPrime.ne_top).le_iff_ge

/-- `x ϖ ∈ P^{j+1}`, `ϖ ∉ P²`, `ϖ ∈ P` implies `x ∈ P^j`. -/
theorem mem_pow_of_mul_unif {ϖ x : A} (hϖ : ϖ ∈ P.asIdeal) (hϖ2 : ϖ ∉ P.asIdeal ^ 2) {j : ℕ}
    (h : ϖ * x ∈ P.asIdeal ^ (j + 1)) : x ∈ P.asIdeal ^ j := by
  have h1 : P.asIdeal ∣ Ideal.span {ϖ} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hϖ
  obtain ⟨J, hJ⟩ := h1
  have hJP : ¬ P.asIdeal ∣ J := by
    intro hd
    obtain ⟨J', rfl⟩ := hd
    apply hϖ2
    have : Ideal.span {ϖ} ≤ P.asIdeal ^ 2 := by
      have e : P.asIdeal * (P.asIdeal * J') = P.asIdeal ^ 2 * J' := by ring
      rw [hJ, e]; exact Ideal.mul_le.2 fun a ha b _ => Ideal.mul_mem_right _ _ ha
    exact this (Ideal.subset_span rfl)
  have h2 : P.asIdeal ^ (j + 1) ∣ Ideal.span {ϖ} * Ideal.span {x} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
    exact h
  rw [hJ, pow_succ', mul_assoc] at h2
  have h3 : P.asIdeal ^ j ∣ J * Ideal.span {x} :=
    (mul_dvd_mul_iff_left P.ne_bot).1 h2
  have h4 : P.asIdeal ^ j ∣ Ideal.span {x} := P.prime.pow_dvd_of_dvd_mul_left j hJP h3
  rw [Ideal.dvd_iff_le] at h4
  exact h4 (Ideal.subset_span rfl)

/-- `P ⊆ (ϖ) + P^j` for `ϖ ∈ P ∖ P²`. -/
theorem le_span_unif_sup_pow {ϖ : A} (hϖ2 : ϖ ∉ P.asIdeal ^ 2) (j : ℕ) :
    P.asIdeal ≤ Ideal.span {ϖ} ⊔ P.asIdeal ^ j := by
  have h1 : Ideal.span {ϖ} ⊔ P.asIdeal ^ j ∣ P.asIdeal ^ j := Ideal.dvd_iff_le.2 le_sup_right
  obtain ⟨i, _, hass⟩ := (dvd_prime_pow P.prime j).1 h1
  rw [associated_iff_eq] at hass
  rw [hass]
  have hi : i ≤ 1 := by
    by_contra hcon
    push Not at hcon
    apply hϖ2
    have : ϖ ∈ P.asIdeal ^ i := by
      rw [← hass]; exact Ideal.mem_sup_left (Ideal.subset_span rfl)
    exact Ideal.pow_le_pow_right hcon this
  calc P.asIdeal = P.asIdeal ^ 1 := (pow_one _).symm
    _ ≤ P.asIdeal ^ i := Ideal.pow_le_pow_right hi

end Dedekind

/-! ## Counting in fibres of a surjective homomorphism -/

theorem ncard_mul_card_le {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite G]
    (f : G →+ H) (hf : Function.Surjective f) (X : Set G) :
    X.ncard * Nat.card H ≤ (f '' X).ncard * Nat.card G := by
  classical
  have hH : Finite H := Finite.of_surjective f hf
  let σ : H → G := Function.surjInv hf
  have hσ : ∀ h, f (σ h) = h := Function.surjInv_eq hf
  let e : G ≃ H × f.ker :=
    { toFun := fun g => (f g, ⟨g - σ (f g), by rw [AddMonoidHom.mem_ker, map_sub, hσ, sub_self]⟩)
      invFun := fun p => σ p.1 + p.2
      left_inv := fun g => by simp
      right_inv := fun p => by
        have h2 : f (p.2 : G) = 0 := p.2.2
        ext
        · simp [hσ, h2]
        · simp [hσ, h2] }
  have hG : Nat.card G = Nat.card H * Nat.card f.ker := by
    rw [Nat.card_congr e, Nat.card_prod]
  have hX : X.ncard ≤ (f '' X).ncard * Nat.card f.ker := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_prod]
    refine Nat.card_le_card_of_injective
      (fun x : X => ((⟨f x, Set.mem_image_of_mem f x.2⟩ : f '' X), (e x).2)) ?_
    intro x y hxy
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at hxy
    apply Subtype.ext
    apply e.injective
    exact Prod.ext hxy.1 hxy.2
  calc X.ncard * Nat.card H ≤ (f '' X).ncard * Nat.card f.ker * Nat.card H :=
        Nat.mul_le_mul_right _ hX
    _ = (f '' X).ncard * Nat.card G := by rw [hG]; ring

theorem card_quot_pow {L : Type*} [Field L] [NumberField L] (I : Ideal (𝓞 L)) (j : ℕ) :
    Nat.card (𝓞 L ⧸ I ^ j) = Nat.card (𝓞 L ⧸ I) ^ j := by
  rw [← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
    ← Ideal.absNorm_apply, map_pow]

/-! ## Fibres of the norm modulo an ideal -/

/-- The fibre of `N : 𝒪_K / I𝒪_K → 𝒪_F / I` over `s`. -/
def fibSet (K : CField) (I : Ideal (𝓞 K.F)) (s : 𝓞 K.F ⧸ I) : Set (𝓞 K.K ⧸ I.map (inclO K)) :=
  {z | normModI K I z = s}

theorem normModI_mul (K : CField) (I : Ideal (𝓞 K.F)) (z w : 𝓞 K.K ⧸ I.map (inclO K)) :
    normModI K I (z * w) = normModI K I z * normModI K I w := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [← map_mul, normModI_mk, normModI_mk, normModI_mk, relNormO_mul, map_mul]

theorem relNormO_tauO (K : CField) (z : 𝓞 K.K) : relNormO K (tauO K z) = relNormO K z := by
  apply RingOfIntegers.ext
  simp [relNorm_tau]

theorem relNormO_inclO (K : CField) (a : 𝓞 K.F) : relNormO K (inclO K a) = a ^ 2 := by
  have := relNormO_incl_mul K a 1
  rw [mul_one] at this
  rw [this]
  have : relNormO K 1 = 1 := by apply RingOfIntegers.ext; simp
  rw [this, mul_one]

/-- The fibre over a unit is no larger than the fibre over `1`. -/
theorem ncard_fibSet_unit_le (K : CField) (I : Ideal (𝓞 K.F)) (hI : I ≠ ⊥) (s0 t0 : 𝓞 K.F)
    (h : s0 * t0 - 1 ∈ I) :
    (fibSet K I (Ideal.Quotient.mk I s0)).ncard ≤ (fibSet K I 1).ncard := by
  have hfin := finite_quotK K hI
  rcases Set.eq_empty_or_nonempty (fibSet K I (Ideal.Quotient.mk I s0)) with he | ⟨z0q, hz0q⟩
  · rw [he]; simp
  obtain ⟨z0, rfl⟩ := Ideal.Quotient.mk_surjective z0q
  have hz0 : Ideal.Quotient.mk I (relNormO K z0) = Ideal.Quotient.mk I s0 := hz0q
  have hst : Ideal.Quotient.mk I s0 * Ideal.Quotient.mk I t0 = 1 := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]; exact h
  set w0 : 𝓞 K.K ⧸ I.map (inclO K) := Ideal.Quotient.mk _ (tauO K z0 * inclO K t0) with hw0
  have hNw0 : normModI K I w0 = Ideal.Quotient.mk I s0 * Ideal.Quotient.mk I t0 ^ 2 := by
    rw [hw0, normModI_mk, relNormO_mul, relNormO_tauO, relNormO_inclO, map_mul, hz0, map_pow]
  have hw0z : w0 * Ideal.Quotient.mk _ z0 = 1 := by
    rw [hw0, ← map_mul, ← map_one (Ideal.Quotient.mk (I.map (inclO K))), Ideal.Quotient.eq]
    have e : tauO K z0 * inclO K t0 * z0 - 1 = inclO K (relNormO K z0 * t0 - 1) := by
      rw [map_sub, map_mul, inclO_relNormO, map_one]; ring
    rw [e]
    apply Ideal.mem_map_of_mem
    have h1 : relNormO K z0 - s0 ∈ I := Ideal.Quotient.eq.1 hz0
    have : relNormO K z0 * t0 - 1 = (relNormO K z0 - s0) * t0 + (s0 * t0 - 1) := by ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ h1) h
  refine Set.ncard_le_ncard_of_injOn (fun z => z * w0) ?_ ?_ (Set.toFinite _)
  · intro z hz
    have hz' : normModI K I z = Ideal.Quotient.mk I s0 := hz
    show normModI K I (z * w0) = 1
    rw [normModI_mul, hz', hNw0]
    calc Ideal.Quotient.mk I s0 * (Ideal.Quotient.mk I s0 * Ideal.Quotient.mk I t0 ^ 2)
        = (Ideal.Quotient.mk I s0 * Ideal.Quotient.mk I t0) ^ 2 := by ring
      _ = 1 := by rw [hst, one_pow]
  · intro a _ b _ hab
    have hab' : a * w0 = b * w0 := hab
    calc a = a * (w0 * Ideal.Quotient.mk _ z0) := by rw [hw0z, mul_one]
      _ = (a * w0) * Ideal.Quotient.mk _ z0 := by ring
      _ = (b * w0) * Ideal.Quotient.mk _ z0 := by rw [hab']
      _ = b * (w0 * Ideal.Quotient.mk _ z0) := by ring
      _ = b := by rw [hw0z, mul_one]

/-! ## A non-split prime -/

/-- A prime `𝔭` of `F` with exactly one prime `𝔓` of `K` above it: `𝔭 𝒪_K = 𝔓^m`, `m c = 2`
(`m = 1`, `c = 2`: inert; `m = 2`, `c = 1`: ramified), `τ𝔓 = 𝔓`, and `q^c ≤ #(𝒪_K / 𝔓)`. -/
structure NonSplitData (K : CField) (𝔭 : PrimeF K) (m c : ℕ) where
  𝔓 : PrimeK K
  lies : 𝔓.asIdeal.comap (inclO K) = 𝔭.asIdeal
  stable : ∀ x ∈ 𝔓.asIdeal, tauO K x ∈ 𝔓.asIdeal
  map_eq : 𝔭.asIdeal.map (inclO K) = 𝔓.asIdeal ^ m
  mc : m * c = 2
  card_le : Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal) ^ c ≤ Nat.card (𝓞 K.K ⧸ 𝔓.asIdeal)

namespace NonSplitData

variable {K : CField} {𝔭 : PrimeF K} {m c : ℕ} (D : NonSplitData K 𝔭 m c)
include D

theorem m_pos : 0 < m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · have := D.mc; rw [h] at this; simp at this
  · exact h

theorem c_pos : 0 < c := by
  rcases Nat.eq_zero_or_pos c with h | h
  · have := D.mc; rw [h] at this; simp at this
  · exact h

theorem map_pow_eq (k : ℕ) : (𝔭.asIdeal ^ k).map (inclO K) = D.𝔓.asIdeal ^ (m * k) := by
  rw [Ideal.map_pow, D.map_eq, pow_mul]

theorem tau_mem_pow {x : 𝓞 K.K} (j : ℕ) (hx : x ∈ D.𝔓.asIdeal ^ j) :
    tauO K x ∈ D.𝔓.asIdeal ^ j := by
  have h1 : D.𝔓.asIdeal.map (tauO K) ≤ D.𝔓.asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    exact fun y hy => D.stable y hy
  have h2 : tauO K x ∈ (D.𝔓.asIdeal ^ j).map (tauO K) := Ideal.mem_map_of_mem _ hx
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono h1 j h2

/-- `f r ∈ 𝔓^{m i + 1}` implies `r ∈ 𝔭^{i+1}`. -/
theorem mem_pow_succ_of_incl {r : 𝓞 K.F} {i : ℕ} (h : inclO K r ∈ D.𝔓.asIdeal ^ (m * i + 1)) :
    r ∈ 𝔭.asIdeal ^ (i + 1) := by
  have h1 : Ideal.span {r} ⊔ 𝔭.asIdeal ^ (i + 1) ∣ 𝔭.asIdeal ^ (i + 1) :=
    Ideal.dvd_iff_le.2 le_sup_right
  obtain ⟨i0, hi0, hass⟩ := (dvd_prime_pow 𝔭.prime (i + 1)).1 h1
  rw [associated_iff_eq] at hass
  have h2 : (Ideal.span {r} ⊔ 𝔭.asIdeal ^ (i + 1)).map (inclO K) ≤ D.𝔓.asIdeal ^ (m * i + 1) := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, D.map_pow_eq]
    refine sup_le ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem]; exact h
    · refine Ideal.pow_le_pow_right ?_
      have := D.m_pos
      nlinarith
  rw [hass, D.map_pow_eq, pow_le_pow_iff'] at h2
  have hi : i0 = i + 1 := by
    have := D.m_pos
    by_contra hne
    have : i0 ≤ i := by omega
    have : m * i0 ≤ m * i := Nat.mul_le_mul_left m this
    omega
  have : r ∈ Ideal.span {r} ⊔ 𝔭.asIdeal ^ (i + 1) := Ideal.mem_sup_left (Ideal.subset_span rfl)
  rw [hass, hi] at this
  exact this

/-- `f r ∈ 𝔓^{m k}` implies `r ∈ 𝔭^k`. -/
theorem mem_pow_of_incl {r : 𝓞 K.F} {k : ℕ} (h : inclO K r ∈ D.𝔓.asIdeal ^ (m * k)) :
    r ∈ 𝔭.asIdeal ^ k := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; simp
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    apply D.mem_pow_succ_of_incl
    refine Ideal.pow_le_pow_right ?_ h
    have := D.m_pos
    nlinarith


/-- Claim A: an element whose norm is `≡ s₀ ∈ 𝔭` modulo `𝔭^{k'+c}` is `ϖ z' + y` with
`y ∈ 𝔓^{m k' + 1}`, and then `N(ϖ) N(z') ≡ s₀`. -/
theorem exists_unif_decomp {ϖ : 𝓞 K.K} (hϖ : ϖ ∈ D.𝔓.asIdeal) (hϖ2 : ϖ ∉ D.𝔓.asIdeal ^ 2)
    (k' : ℕ) {s0 : 𝓞 K.F} (hs0 : s0 ∈ 𝔭.asIdeal) {z : 𝓞 K.K}
    (hz : relNormO K z - s0 ∈ 𝔭.asIdeal ^ (k' + c)) :
    ∃ z', z - ϖ * z' ∈ D.𝔓.asIdeal ^ (m * k' + 1) ∧
      relNormO K ϖ * relNormO K z' - s0 ∈ 𝔭.asIdeal ^ (k' + c) := by
  have hc := D.c_pos
  have hm := D.m_pos
  have hmc := D.mc
  have hk1 : 𝔭.asIdeal ^ (k' + c) ≤ 𝔭.asIdeal := Ideal.pow_le_self (by omega)
  have hNz : relNormO K z ∈ 𝔭.asIdeal := by
    have : relNormO K z = (relNormO K z - s0) + s0 := by ring
    rw [this]; exact Ideal.add_mem _ (hk1 hz) hs0
  have hzP : z ∈ D.𝔓.asIdeal := by
    rw [← D.lies, Ideal.mem_comap, inclO_relNormO] at hNz
    rcases D.𝔓.isPrime.mem_or_mem hNz with h | h
    · exact h
    · have := D.stable _ h
      rwa [tauO_tauO] at this
  obtain ⟨a, y, hy, hay⟩ := Ideal.mem_span_singleton_sup.1
    (le_span_unif_sup_pow D.𝔓 hϖ2 (m * k' + 1) hzP)
  refine ⟨a, ?_, ?_⟩
  · have : z - ϖ * a = y := by rw [← hay]; ring
    rw [this]; exact hy
  · have hexp : m * (k' + c) = m * k' + 1 + 1 := by rw [mul_add, hmc]
    have hτy : tauO K y ∈ D.𝔓.asIdeal ^ (m * k' + 1) := D.tau_mem_pow _ hy
    have h1 : relTraceO K (ϖ * a * tauO K y) ∈ 𝔭.asIdeal ^ (k' + c) := by
      apply D.mem_pow_of_incl
      rw [inclO_relTraceO, hexp]
      have hw : ϖ * a * tauO K y ∈ D.𝔓.asIdeal ^ (m * k' + 1 + 1) := by
        have : ϖ * a * tauO K y = a * (tauO K y * ϖ) := by ring
        rw [this, pow_succ]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hτy hϖ)
      exact Ideal.add_mem _ hw (D.tau_mem_pow _ hw)
    have h2 : relNormO K y ∈ 𝔭.asIdeal ^ (k' + c) := by
      apply D.mem_pow_of_incl
      rw [inclO_relNormO, hexp]
      have : y * tauO K y ∈ D.𝔓.asIdeal ^ (m * k' + 1) * D.𝔓.asIdeal ^ (m * k' + 1) :=
        Ideal.mul_mem_mul hy hτy
      rw [← pow_add] at this
      exact Ideal.pow_le_pow_right (by omega) this
    have h3 : relNormO K z = relNormO K ϖ * relNormO K a + relTraceO K (ϖ * a * tauO K y)
        + relNormO K y := by
      rw [← hay, mul_comm a ϖ, relNormO_add, relNormO_mul]
    have : relNormO K ϖ * relNormO K a - s0
        = (relNormO K z - s0) - relTraceO K (ϖ * a * tauO K y) - relNormO K y := by
      rw [h3]; ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ hz h1) h2

/-- Claim B: `N(ϖ) r ∈ 𝔭^{k'+c}` implies `r ∈ 𝔭^{k'}`. -/
theorem mem_of_normUnif_mul {ϖ : 𝓞 K.K} (hϖ : ϖ ∈ D.𝔓.asIdeal) (hϖ2 : ϖ ∉ D.𝔓.asIdeal ^ 2)
    (k' : ℕ) {r : 𝓞 K.F} (h : relNormO K ϖ * r ∈ 𝔭.asIdeal ^ (k' + c)) :
    r ∈ 𝔭.asIdeal ^ k' := by
  have hmc := D.mc
  have hexp : m * (k' + c) = m * k' + 1 + 1 := by rw [mul_add, hmc]
  have h1 : inclO K (relNormO K ϖ * r) ∈ (𝔭.asIdeal ^ (k' + c)).map (inclO K) :=
    Ideal.mem_map_of_mem _ h
  rw [D.map_pow_eq, hexp, map_mul, inclO_relNormO, mul_assoc] at h1
  have hτ : tauO K ϖ ∈ D.𝔓.asIdeal := D.stable _ hϖ
  have hτ2 : tauO K ϖ ∉ D.𝔓.asIdeal ^ 2 := by
    intro hcon
    apply hϖ2
    have := D.tau_mem_pow 2 hcon
    rwa [tauO_tauO] at this
  have h2 := mem_pow_of_mul_unif D.𝔓 hϖ hϖ2 h1
  have h3 := mem_pow_of_mul_unif D.𝔓 hτ hτ2 h2
  exact D.mem_pow_of_incl h3

/-- `n = #(𝒪_K / 𝔓)`. -/
def n : ℕ := Nat.card (𝓞 K.K ⧸ D.𝔓.asIdeal)

/-- `q = #(𝒪_F / 𝔭)`. -/
def q (_D : NonSplitData K 𝔭 m c) : ℕ := Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal)

theorem card_quotK (k : ℕ) :
    Nat.card (𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K)) = D.n ^ (m * k) := by
  rw [Nat.card_congr (Ideal.quotEquivOfEq (D.map_pow_eq k)).toEquiv, card_quot_pow]
  rfl

theorem card_quotF (k : ℕ) : Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal ^ k) = D.q ^ k := by
  rw [card_quot_pow]; rfl

theorem n_pos : 0 < D.n := by
  have := finite_quotK K (pow_ne_zero 1 𝔭.ne_bot)
  have h := D.card_quotK 1
  have : 0 < Nat.card (𝓞 K.K ⧸ (𝔭.asIdeal ^ 1).map (inclO K)) := Nat.card_pos
  rw [h] at this
  exact Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_pow (by have := D.m_pos; omega)] at this; exact absurd this (lt_irrefl _)

theorem q_pos : 0 < D.q := by
  have := finite_quotF K 𝔭.ne_bot
  exact Nat.card_pos

/-- The crude bound at level `1`: a fibre over a non-unit lies in `𝔓 / 𝔭𝒪_K`. -/
theorem ncard_fibSet_one_mul_le {s0 : 𝓞 K.F} (hs0 : s0 ∈ 𝔭.asIdeal) :
    (fibSet K (𝔭.asIdeal ^ 1) (Ideal.Quotient.mk _ s0)).ncard * D.n ≤ D.n ^ (m * 1) := by
  have hfin := finite_quotK K (pow_ne_zero 1 𝔭.ne_bot)
  have hle : (𝔭.asIdeal ^ 1).map (inclO K) ≤ D.𝔓.asIdeal := by
    rw [D.map_pow_eq]; exact Ideal.pow_le_self (by have := D.m_pos; omega)
  have key := ncard_mul_card_le (Ideal.Quotient.factor hle).toAddMonoidHom
    (Ideal.Quotient.factor_surjective hle) (fibSet K (𝔭.asIdeal ^ 1) (Ideal.Quotient.mk _ s0))
  rw [D.card_quotK 1] at key
  refine le_trans key ?_
  have himg : (Ideal.Quotient.factor hle).toAddMonoidHom ''
      (fibSet K (𝔭.asIdeal ^ 1) (Ideal.Quotient.mk _ s0)) ⊆ {0} := by
    rintro _ ⟨zq, hzq, rfl⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective zq
    have hz : Ideal.Quotient.mk (𝔭.asIdeal ^ 1) (relNormO K z) = Ideal.Quotient.mk _ s0 := hzq
    have h1 : relNormO K z - s0 ∈ 𝔭.asIdeal ^ 1 := Ideal.Quotient.eq.1 hz
    rw [pow_one] at h1
    have hNz : relNormO K z ∈ 𝔭.asIdeal := by
      have : relNormO K z = (relNormO K z - s0) + s0 := by ring
      rw [this]; exact Ideal.add_mem _ h1 hs0
    have hzP : z ∈ D.𝔓.asIdeal := by
      rw [← D.lies, Ideal.mem_comap, inclO_relNormO] at hNz
      rcases D.𝔓.isPrime.mem_or_mem hNz with h | h
      · exact h
      · have := D.stable _ h
        rwa [tauO_tauO] at this
    show (Ideal.Quotient.factor hle) (Ideal.Quotient.mk _ z) = 0
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hzP
  have : ((Ideal.Quotient.factor hle).toAddMonoidHom ''
      (fibSet K (𝔭.asIdeal ^ 1) (Ideal.Quotient.mk _ s0))).ncard ≤ 1 := by
    have := Set.ncard_le_ncard himg (Set.toFinite _)
    simpa using this
  calc _ ≤ 1 * D.n ^ (m * 1) := Nat.mul_le_mul_right _ this
    _ = _ := one_mul _

/-- The recursion: for `s₀ ∈ 𝔭`, the fibre over `s₀` at level `k' + c` has at most `n` times as
many elements as some fibre at level `k'`. -/
theorem ncard_fibSet_step (k' : ℕ) {s0 : 𝓞 K.F} (hs0 : s0 ∈ 𝔭.asIdeal) :
    ∃ s' : 𝓞 K.F ⧸ 𝔭.asIdeal ^ k',
      (fibSet K (𝔭.asIdeal ^ (k' + c)) (Ideal.Quotient.mk _ s0)).ncard
        ≤ D.n * (fibSet K (𝔭.asIdeal ^ k') s').ncard := by
  classical
  have hmc := D.mc
  have hm := D.m_pos
  have hexp : m * (k' + c) = m * k' + 1 + 1 := by rw [mul_add, hmc]
  obtain ⟨ϖ, hϖ1, hϖ2⟩ := Ideal.exists_mem_pow_notMem_pow_succ D.𝔓.asIdeal D.𝔓.ne_bot
    D.𝔓.isPrime.ne_top 1
  rw [pow_one] at hϖ1
  have hϖ2' : ϖ ∉ D.𝔓.asIdeal ^ 2 := hϖ2
  have hfin := finite_quotK K (pow_ne_zero (k' + c) 𝔭.ne_bot)
  have hfin' := finite_quotK K (pow_ne_zero k' 𝔭.ne_bot)
  -- the good lifts
  let good : 𝓞 K.K → Prop := fun z' =>
    relNormO K ϖ * relNormO K z' - s0 ∈ 𝔭.asIdeal ^ (k' + c)
  -- the target class
  let s' : 𝓞 K.F ⧸ 𝔭.asIdeal ^ k' :=
    if h : ∃ z', good z' then Ideal.Quotient.mk _ (relNormO K (Classical.choose h)) else 0
  have hs' : ∀ z', good z' → Ideal.Quotient.mk (𝔭.asIdeal ^ k') (relNormO K z') = s' := by
    intro z' hz'
    have hex : ∃ z', good z' := ⟨z', hz'⟩
    have hch : good (Classical.choose hex) := Classical.choose_spec hex
    show _ = dite _ _ _
    rw [dif_pos hex, Ideal.Quotient.eq]
    apply D.mem_of_normUnif_mul hϖ1 hϖ2' k'
    have : relNormO K ϖ * (relNormO K z' - relNormO K (Classical.choose hex))
        = (relNormO K ϖ * relNormO K z' - s0)
          - (relNormO K ϖ * relNormO K (Classical.choose hex) - s0) := by ring
    rw [this]
    exact Ideal.sub_mem _ hz' hch
  refine ⟨s', ?_⟩
  set X := fibSet K (𝔭.asIdeal ^ (k' + c)) (Ideal.Quotient.mk _ s0) with hX
  have hle : (𝔭.asIdeal ^ (k' + c)).map (inclO K) ≤ D.𝔓.asIdeal ^ (m * k' + 1) := by
    rw [D.map_pow_eq, hexp]; exact Ideal.pow_le_pow_right (Nat.le_succ _)
  have key := ncard_mul_card_le (Ideal.Quotient.factor hle).toAddMonoidHom
    (Ideal.Quotient.factor_surjective hle) X
  rw [D.card_quotK, card_quot_pow, hexp] at key
  change X.ncard * D.n ^ (m * k' + 1) ≤ _ * D.n ^ (m * k' + 1 + 1) at key
  set Y := (Ideal.Quotient.factor hle).toAddMonoidHom '' X with hY
  have hXY : X.ncard ≤ D.n * Y.ncard := by
    have hn := D.n_pos
    have h1 : X.ncard * D.n ^ (m * k' + 1) ≤ (D.n * Y.ncard) * D.n ^ (m * k' + 1) := by
      calc _ ≤ Y.ncard * D.n ^ (m * k' + 1 + 1) := key
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  refine le_trans hXY (Nat.mul_le_mul_left _ ?_)
  -- every element of `Y` is `ϖ z'` with `z'` good
  have hYrep : ∀ y ∈ Y, ∃ z', y = Ideal.Quotient.mk _ (ϖ * z') ∧ good z' := by
    rintro _ ⟨zq, hzq, rfl⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective zq
    have hz : Ideal.Quotient.mk (𝔭.asIdeal ^ (k' + c)) (relNormO K z) = Ideal.Quotient.mk _ s0 := hzq
    have h1 : relNormO K z - s0 ∈ 𝔭.asIdeal ^ (k' + c) := Ideal.Quotient.eq.1 hz
    obtain ⟨z', hz'1, hz'2⟩ := D.exists_unif_decomp hϖ1 hϖ2' k' hs0 h1
    refine ⟨z', ?_, hz'2⟩
    show (Ideal.Quotient.factor hle) (Ideal.Quotient.mk _ z) = _
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
    exact hz'1
  let g : (𝓞 K.K ⧸ D.𝔓.asIdeal ^ (m * k' + 1)) → (𝓞 K.K ⧸ (𝔭.asIdeal ^ k').map (inclO K)) :=
    fun y => if h : ∃ z', y = Ideal.Quotient.mk _ (ϖ * z') ∧ good z'
      then Ideal.Quotient.mk _ (Classical.choose h) else 0
  refine Set.ncard_le_ncard_of_injOn g ?_ ?_ (Set.toFinite _)
  · intro y hy
    have hex := hYrep y hy
    show normModI K (𝔭.asIdeal ^ k') (dite _ _ _) = s'
    rw [dif_pos hex, normModI_mk]
    exact hs' _ (Classical.choose_spec hex).2
  · intro y1 hy1 y2 hy2 h12
    have hex1 := hYrep y1 hy1
    have hex2 := hYrep y2 hy2
    have h12' : (dite _ _ _ : 𝓞 K.K ⧸ (𝔭.asIdeal ^ k').map (inclO K)) = dite _ _ _ := h12
    rw [dif_pos hex1, dif_pos hex2, Ideal.Quotient.eq, D.map_pow_eq] at h12'
    rw [(Classical.choose_spec hex1).1, (Classical.choose_spec hex2).1, Ideal.Quotient.eq,
      ← mul_sub]
    have h3 : (Classical.choose hex1 - Classical.choose hex2) * ϖ
        ∈ D.𝔓.asIdeal ^ (m * k') * D.𝔓.asIdeal := Ideal.mul_mem_mul h12' hϖ1
    rw [← pow_succ, mul_comm _ ϖ] at h3
    exact h3

theorem c_le_two : c ≤ 2 := by
  have := D.mc
  have := D.m_pos
  nlinarith

omit D in
theorem exists_inv_mod_pow (k : ℕ) {s0 : 𝓞 K.F} (hs0 : s0 ∉ 𝔭.asIdeal) :
    ∃ t0, s0 * t0 - 1 ∈ 𝔭.asIdeal ^ k := by
  have h1 : Ideal.span {s0} ⊔ 𝔭.asIdeal = ⊤ := by
    by_contra hne
    have := 𝔭.isMaximal.eq_of_le hne le_sup_right
    exact hs0 (this ▸ Ideal.mem_sup_left (Ideal.subset_span rfl))
  have h2 : Ideal.span {s0} ⊔ 𝔭.asIdeal ^ k = ⊤ := Ideal.sup_pow_eq_top h1
  have h3 : (1 : 𝓞 K.F) ∈ Ideal.span {s0} ⊔ 𝔭.asIdeal ^ k := by rw [h2]; trivial
  obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.1 h3
  refine ⟨a, ?_⟩
  have : s0 * a - 1 = -b := by rw [← hab]; ring
  rw [this]; exact neg_mem hb

/-- **The fibre bound for all classes from the fibre over `1`** (the proof of
Lemma `cm:lem:local`(b), by induction on the level instead of Haar measure on `𝒪_{K,v}^×`). -/
theorem ncard_fibSet_bound (d : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hU : ∀ k, 0 < k →
      ((fibSet K (𝔭.asIdeal ^ k) 1).ncard : ℝ) * (d * (D.q : ℝ) ^ k) ≤ (D.n : ℝ) ^ (m * k)) :
    ∀ (k : ℕ) (s : 𝓞 K.F ⧸ 𝔭.asIdeal ^ k),
      ((fibSet K (𝔭.asIdeal ^ k) s).ncard : ℝ) * (d * (D.q : ℝ) ^ k) ≤ (D.n : ℝ) ^ (m * k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s
  obtain ⟨s0, rfl⟩ := Ideal.Quotient.mk_surjective s
  have hn : (0 : ℝ) < D.n := by exact_mod_cast D.n_pos
  have hq : (1 : ℝ) ≤ D.q := by exact_mod_cast D.q_pos
  have hqc : (D.q : ℝ) ^ c ≤ D.n := by exact_mod_cast D.card_le
  have hfin := finite_quotK K (pow_ne_zero k 𝔭.ne_bot)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have h1 : (fibSet K (𝔭.asIdeal ^ 0) (Ideal.Quotient.mk _ s0)).ncard
        ≤ Nat.card (𝓞 K.K ⧸ (𝔭.asIdeal ^ 0).map (inclO K)) := Set.ncard_le_card _
    rw [D.card_quotK 0] at h1
    have h1' : ((fibSet K (𝔭.asIdeal ^ 0) (Ideal.Quotient.mk _ s0)).ncard : ℝ) ≤ 1 := by
      have : (fibSet K (𝔭.asIdeal ^ 0) (Ideal.Quotient.mk _ s0)).ncard ≤ 1 := by simpa using h1
      exact_mod_cast this
    simp only [mul_zero, pow_zero, mul_one]
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul h1' hd1 hd0.le zero_le_one
      _ = 1 := one_mul 1
  by_cases hs0 : s0 ∈ 𝔭.asIdeal
  · by_cases hck : c ≤ k
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + c := ⟨k - c, by omega⟩
      obtain ⟨s', hs'⟩ := D.ncard_fibSet_step k' hs0
      have ih' := ih k' (by have := D.c_pos; omega) s'
      have hs'R : ((fibSet K (𝔭.asIdeal ^ (k' + c)) (Ideal.Quotient.mk _ s0)).ncard : ℝ)
          ≤ D.n * ((fibSet K (𝔭.asIdeal ^ k') s').ncard : ℝ) := by exact_mod_cast hs'
      have hexp : m * (k' + c) = m * k' + 1 + 1 := by rw [mul_add, D.mc]
      rw [hexp, pow_add (D.q : ℝ)]
      set a := ((fibSet K (𝔭.asIdeal ^ (k' + c)) (Ideal.Quotient.mk _ s0)).ncard : ℝ)
      set b := ((fibSet K (𝔭.asIdeal ^ k') s').ncard : ℝ)
      have hb : 0 ≤ b := by positivity
      have hqk : (0 : ℝ) ≤ (D.q : ℝ) ^ k' := by positivity
      have hqc0 : (0 : ℝ) ≤ (D.q : ℝ) ^ c := by positivity
      calc a * (d * ((D.q : ℝ) ^ k' * (D.q : ℝ) ^ c))
          ≤ (D.n * b) * (d * ((D.q : ℝ) ^ k' * (D.q : ℝ) ^ c)) :=
            mul_le_mul_of_nonneg_right hs'R (by positivity)
        _ = D.n * (b * (d * (D.q : ℝ) ^ k')) * (D.q : ℝ) ^ c := by ring
        _ ≤ D.n * (D.n : ℝ) ^ (m * k') * D.n := by
            apply mul_le_mul _ hqc hqc0 (by positivity)
            exact mul_le_mul_of_nonneg_left ih' hn.le
        _ = (D.n : ℝ) ^ (m * k' + 1 + 1) := by ring
    · have hk1 : k = 1 := by have := D.c_le_two; omega
      subst hk1
      have h1 := D.ncard_fibSet_one_mul_le hs0
      have h1R : ((fibSet K (𝔭.asIdeal ^ 1) (Ideal.Quotient.mk _ s0)).ncard : ℝ) * D.n
          ≤ (D.n : ℝ) ^ (m * 1) := by exact_mod_cast h1
      refine le_trans ?_ h1R
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hc := D.c_pos
      have hqq : (D.q : ℝ) ^ 1 ≤ (D.q : ℝ) ^ c := pow_le_pow_right₀ hq hc
      calc d * (D.q : ℝ) ^ 1 ≤ 1 * (D.q : ℝ) ^ 1 :=
            mul_le_mul_of_nonneg_right hd1 (by positivity)
        _ ≤ D.n := by rw [one_mul]; exact le_trans hqq hqc
  · obtain ⟨t0, ht0⟩ := exists_inv_mod_pow k hs0
    have h1 := ncard_fibSet_unit_le K (𝔭.asIdeal ^ k) (pow_ne_zero k 𝔭.ne_bot) s0 t0 ht0
    have h1R : ((fibSet K (𝔭.asIdeal ^ k) (Ideal.Quotient.mk _ s0)).ncard : ℝ)
        ≤ ((fibSet K (𝔭.asIdeal ^ k) 1).ncard : ℝ) := by exact_mod_cast h1
    exact le_trans (mul_le_mul_of_nonneg_right h1R (by positivity)) (hU k hk)

end NonSplitData

/-- **The fibre over `1`** at `𝔭^k` with density `d`: `FibreBound` for the class `s = 1` only.
For `d = q/(q+1)` (inert) this says that the norm maps `(𝒪_K/𝔭^k)^×` onto `(𝒪_F/𝔭^k)^×`; for
`d = 1/2` (ramified) that the norms of units have index at most `2` in `(𝒪_F/𝔭^k)^×`. -/
def UnitFibreBound (K : CField) (𝔭 : PrimeF K) (k : ℕ) (d : ℝ) : Prop :=
  (Nat.card {z : 𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K) // normModI K (𝔭.asIdeal ^ k) z = 1} : ℝ)
      * (d * Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal ^ k))
      ≤ Nat.card (𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K))

/-- `FibreBound` at all levels from `UnitFibreBound` at all levels `k ≥ 1`, at a non-split
prime. -/
theorem fibreBound_of_unit {K : CField} {𝔭 : PrimeF K} {m c : ℕ} (D : NonSplitData K 𝔭 m c)
    (d : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1) (hU : ∀ k, 0 < k → UnitFibreBound K 𝔭 k d) (k : ℕ) :
    FibreBound K 𝔭 k d := by
  intro s
  have key := D.ncard_fibSet_bound d hd0 hd1 (fun k hk => by
    have := hU k hk
    unfold UnitFibreBound at this
    have e : Nat.card {z : 𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K) //
        normModI K (𝔭.asIdeal ^ k) z = 1} = (fibSet K (𝔭.asIdeal ^ k) 1).ncard :=
      Nat.card_coe_set_eq (fibSet K (𝔭.asIdeal ^ k) 1)
    rw [D.card_quotK, D.card_quotF, e] at this
    exact_mod_cast this) k s
  have e : Nat.card {z : 𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K) //
      normModI K (𝔭.asIdeal ^ k) z = s} = (fibSet K (𝔭.asIdeal ^ k) s).ncard :=
    Nat.card_coe_set_eq (fibSet K (𝔭.asIdeal ^ k) s)
  rw [D.card_quotK, D.card_quotF, e]
  exact_mod_cast key

end

end NKLevel
end PartIV
end ArithmeticRigidity
