/-
# Part IV, Proposition `nc:prop:F`, Step 6: patterns and the local orbits of `𝒪¹_{K,p}`

Paper: `hexagon/part4.tex`, proof of Proposition `nc:prop:F`, Step 6 (lines 2745-2754): "At a
split `v ∣ M` the orbit of `d_π` is the one with valuations `(e_𝔭 - π_𝔭, π_𝔭)`, so the patterns
correspond bijectively to the choices of one orbit at each split `v ∣ M`; at inert and ramified
`v` there is one orbit (Lemma `cm:lem:local`(e))."

The adelic model (`SettingAdelic.lean`, `Loc*`) has no places `v` of `F`: `𝔞_p = 𝔞 ⊗ ℤ_p` in
`ℤ`-basis coordinates, and `𝒪¹_{K,p} = ∏_{v ∣ p} 𝒪¹_{K,v}` is the set `U1P`. The statement that
replaces the decomposition over `v ∣ p`, and that is all Step 6 needs of it, is proved here:

## Main results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* **`pat_eq_iff_orbitP`**: for `d, d' ∈ 𝔞` with the same norm `≠ 0`: `pat K M d = pat K M d'`
  (same exponents at all primes of `K` above `M`) if and only if for every rational prime
  `q ∣ M` the diagonal images of `d, d'` in `𝔞_q` lie in the same orbit of `𝒪¹_{K,q}`.
  No case distinction split/inert/ramified, and `p = 2` is not special.
* `mem_orbitP_of_count` (`⇐`): if `s = d'/d` is a unit at all `𝔓 ∣ p`, then `m s = α ∈ 𝒪_K` with
  an integer `m` prime to `p` (`exists_nat_mul_mem`), and `a = m⁻¹ α ∈ 𝒪_{K,p}` has
  `a τ(a) = 1` and `a d = d'`.
* `count_le_of_mem_orbitP` (`⇒`): an element `u ∈ U1P` is `𝒪_K`- and `ℤ_p`-linear, so
  `β d ∈ p^n 𝔞 ⇒ β d' ∈ p^n 𝔞` for `β ∈ 𝒪_K`; this forces `v_𝔓(d) ≤ v_𝔓(d')` at all `𝔓 ∣ p`
  (`count_le_of_transfer`).
* `count_sup` (`v(I + J) = min(v(I), v(J))`), `natCast_mem_iff` (`𝔓 ∣ M ⇔ 𝔓 ∣ q` for a prime
  `q ∣ M`), `isRegularP_dg` (the diagonal image of `ν ∈ 𝔫₀ ∖ {0}` in `𝔫_{0,p}` is regular).

## ISSUES

1. Not proved: the *number* of orbits in `N⁻¹(δ) ∩ 𝔞_p` (`∏_{v ∣ p split}(e_v + 1)`,
   Lemma `cm:lem:local`(e)), i.e. that every orbit in the fibre over `ν` contains the diagonal
   image of an element of `K` with the prescribed exponents. Step 6 needs it only together with
   "every pattern occurs" (line 2715); the two are combined in the hypothesis
   `PFW.OrbitsOccur` of `PFWAverage.lean`.
2. No error found in the paper at this point.
-/
import ArithmeticRigidity.PartIV.PFTypical
import ArithmeticRigidity.PartIV.LocFinal

open MeasureTheory NumberField FractionalIdeal
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace PFW

open PartIII PF

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-- `v(I + J) = min(v(I), v(J))`. -/
theorem count_sup {I J : FI K} (hI : I ≠ 0) (hJ : J ≠ 0) (v : PrimeK K) :
    count K.K v (I ⊔ J) = min (count K.K v I) (count K.K v J) := by
  have hS : I ⊔ J ≠ 0 := fun h => hI (FractionalIdeal.le_zero_iff.1 (h ▸ (le_sup_left : I ≤ I ⊔ J)))
  have h1 : count K.K v (I ⊔ J) ≤ count K.K v I := count_mono K.K v hI le_sup_left
  have h2 : count K.K v (I ⊔ J) ≤ count K.K v J := count_mono K.K v hJ le_sup_right
  refine le_antisymm (le_min h1 h2) ?_
  by_contra hcon
  rw [not_le] at hcon
  have hv : (v.asIdeal : FI K) ≠ 0 := coeIdeal_ne_zero.2 v.ne_bot
  have hSv : (I ⊔ J) * (v.asIdeal : FI K) ≠ 0 := mul_ne_zero hS hv
  have hc : ∀ w : PrimeK K, count K.K w ((I ⊔ J) * (v.asIdeal : FI K))
      = count K.K w (I ⊔ J) + if w = v then 1 else 0 := by
    intro w
    rw [count_mul K.K w hS hv]
    congr 1
    by_cases hwv : w = v
    · subst hwv; simp [count_self]
    · simp only [hwv, ite_false]
      exact count_maximal_coprime K.K w (Ne.symm hwv) |>.trans rfl
  have hle : I ⊔ J ≤ (I ⊔ J) * (v.asIdeal : FI K) := by
    refine sup_le ((le_iff_count K hI hSv).2 fun w => ?_) ((le_iff_count K hJ hSv).2 fun w => ?_)
    · rw [hc]
      by_cases hwv : w = v
      · subst hwv; simp only [ite_true]; have := lt_min_iff.1 hcon; omega
      · simp only [hwv, ite_false, add_zero]; exact count_mono K.K w hI le_sup_left
    · rw [hc]
      by_cases hwv : w = v
      · subst hwv; simp only [ite_true]; have := lt_min_iff.1 hcon; omega
      · simp only [hwv, ite_false, add_zero]; exact count_mono K.K w hJ le_sup_right
  have := count_mono K.K v hS hle
  rw [hc] at this
  simp at this

theorem inv_le_inv_of_le {I J : FI K} (hI : I ≠ 0) (hJ : J ≠ 0) (h : I ≤ J) : J⁻¹ ≤ I⁻¹ := by
  refine (le_iff_count K (inv_ne_zero hJ) (inv_ne_zero hI)).2 fun v => ?_
  rw [count_inv, count_inv]
  have := count_mono K.K v hI h
  omega

/-- A prime of `K` containing `p` has positive exponent in `(p)`. -/
theorem one_le_count_p {p : ℕ} (hp : p.Prime) (v : PrimeK K) (hv : ((p : ℕ) : 𝓞 K.K) ∈ v.asIdeal) :
    1 ≤ count K.K v (spanSingleton (𝓞 K.K)⁰ ((p : ℕ) : K.K)) := by
  have hp0 : ((p : ℕ) : K.K) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hle : spanSingleton (𝓞 K.K)⁰ ((p : ℕ) : K.K) ≤ (v.asIdeal : FI K) := by
    rw [spanSingleton_le_iff_mem]
    exact (mem_coeIdeal _).2 ⟨_, hv, by simp⟩
  have := count_mono K.K v (spanSingleton_ne_zero_iff.2 hp0) hle
  rwa [count_self] at this

/-- If `s` is a unit at all primes of `K` above `p`, then `m s ∈ 𝒪_K` for an integer `m` prime
to `p`. -/
theorem exists_nat_mul_mem {p : ℕ} (hp : p.Prime) {s : K.K} (hs : s ≠ 0)
    (h : ∀ v : PrimeK K, ((p : ℕ) : 𝓞 K.K) ∈ v.asIdeal →
      count K.K v (spanSingleton (𝓞 K.K)⁰ s) = 0) :
    ∃ (m : ℕ) (α : 𝓞 K.K), ¬ p ∣ m ∧ (α : K.K) = (m : K.K) * s := by
  set S : FI K := 1 ⊔ spanSingleton (𝓞 K.K)⁰ s with hSdef
  have hss : spanSingleton (𝓞 K.K)⁰ s ≠ 0 := spanSingleton_ne_zero_iff.2 hs
  have h1S : (1 : FI K) ≤ S := le_sup_left
  have hS : S ≠ 0 := fun h0 => one_ne_zero (FractionalIdeal.le_zero_iff.1 (h0 ▸ h1S))
  have hT1 : S⁻¹ ≤ 1 := by
    have := inv_le_inv_of_le K one_ne_zero hS h1S
    rwa [inv_one] at this
  obtain ⟨I₀, hI₀⟩ := le_one_iff_exists_coeIdeal.1 hT1
  have hI₀0 : I₀ ≠ ⊥ := by
    rintro rfl
    rw [coeIdeal_bot] at hI₀
    exact inv_ne_zero hS hI₀.symm
  have hcop : I₀ ⊔ Ideal.span {((p : ℕ) : 𝓞 K.K)} = ⊤ := by
    by_contra hne
    obtain ⟨P, hPmax, hPle⟩ := Ideal.exists_le_maximal _ hne
    have hpP : ((p : ℕ) : 𝓞 K.K) ∈ P := hPle (Ideal.mem_sup_right (Ideal.subset_span rfl))
    have hP0 : P ≠ ⊥ := by
      rintro rfl
      exact Nat.cast_ne_zero.2 hp.ne_zero ((Ideal.mem_bot).1 hpP)
    let v : PrimeK K := ⟨P, hPmax.isPrime, hP0⟩
    have hle : (I₀ : FI K) ≤ (v.asIdeal : FI K) := coeIdeal_le_coeIdeal'  _ (le_refl _) |>.2
      (le_sup_left.trans hPle)
    have hc := count_mono K.K v (by rw [hI₀]; exact inv_ne_zero hS) hle
    rw [count_self, hI₀, count_inv, hSdef, count_sup K one_ne_zero hss, count_one, h v hpP] at hc
    simp at hc
  refine ⟨Ideal.absNorm I₀, ?_⟩
  have hm : ((Ideal.absNorm I₀ : ℕ) : 𝓞 K.K) ∈ I₀ := Ideal.absNorm_mem I₀
  have hmS : ((Ideal.absNorm I₀ : ℕ) : K.K) ∈ S⁻¹ := by
    rw [← hI₀]; exact (mem_coeIdeal _).2 ⟨_, hm, by simp⟩
  have hms : ((Ideal.absNorm I₀ : ℕ) : K.K) * s ∈ (1 : FI K) := by
    have h2 : ((Ideal.absNorm I₀ : ℕ) : K.K) * s ∈ S⁻¹ * S :=
      mul_mem_mul hmS (le_sup_right (a := (1 : FI K)) (mem_spanSingleton_self _ s))
    rwa [inv_mul_cancel₀ hS] at h2
  obtain ⟨α, hα⟩ := (mem_one_iff _).1 hms
  refine ⟨α, ?_, hα⟩
  clear hα
  intro hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Finite (𝓞 K.K ⧸ I₀) := Ideal.finiteQuotientOfFreeOfNeBot I₀ hI₀0
  have hcard : p ∣ Nat.card (𝓞 K.K ⧸ I₀) := by
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hcard
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hcop ▸ Submodule.mem_top : (1 : 𝓞 K.K) ∈ _)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  have hpx : (p : ℕ) • x = 0 := by rw [← hx]; exact addOrderOf_nsmul_eq_zero x
  have hx0 : x = 0 := by
    have h1 : (Ideal.Quotient.mk I₀ (a + c * ((p : ℕ) : 𝓞 K.K))) * x = x := by
      rw [hab, map_one, one_mul]
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add, map_mul, map_natCast, mul_assoc,
      ← nsmul_eq_mul, hpx, mul_zero] at h1
    exact h1.symm
  rw [hx0, addOrderOf_zero] at hx
  exact hp.one_lt.ne hx

variable (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- If every multiple `βd`, `β ∈ 𝒪_K`, that lies in `p^n 𝔞` has `βd' ∈ p^n 𝔞`, then
`v_𝔓(d) ≤ v_𝔓(d')` at the primes `𝔓 ∣ p`. -/
theorem count_le_of_transfer {p : ℕ} (hp : p.Prime) (h𝔞 : 𝔞 ≠ 0) {d d' : K.K} (hd : d ≠ 0)
    (hd' : d' ≠ 0)
    (H : ∀ (β : 𝓞 K.K) (n : ℕ), (∃ y ∈ 𝔞, (β : K.K) * d = ((p : ℕ) : K.K) ^ n * y) →
      ∃ y' ∈ 𝔞, (β : K.K) * d' = ((p : ℕ) : K.K) ^ n * y')
    (v : PrimeK K) (hv : ((p : ℕ) : 𝓞 K.K) ∈ v.asIdeal) :
    count K.K v (spanSingleton (𝓞 K.K)⁰ d) ≤ count K.K v (spanSingleton (𝓞 K.K)⁰ d') := by
  have hp0 : ((p : ℕ) : K.K) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have he := one_le_count_p K hp v hv
  set e := count K.K v (spanSingleton (𝓞 K.K)⁰ ((p : ℕ) : K.K)) with hedef
  set A : ℕ → K.K → FI K := fun n x => spanSingleton (𝓞 K.K)⁰ (((p : ℕ) : K.K) ^ n * x⁻¹) * 𝔞
    with hA
  have hA0 : ∀ n x, x ≠ 0 → A n x ≠ 0 := fun n x hx =>
    mul_ne_zero (spanSingleton_ne_zero_iff.2 (mul_ne_zero (pow_ne_zero _ hp0) (inv_ne_zero hx))) h𝔞
  have hcA : ∀ n x, x ≠ 0 → count K.K v (A n x)
      = n * e - count K.K v (spanSingleton (𝓞 K.K)⁰ x) + count K.K v 𝔞 := by
    intro n x hx
    have h1 : spanSingleton (𝓞 K.K)⁰ (((p : ℕ) : K.K) ^ n * x⁻¹)
        = spanSingleton (𝓞 K.K)⁰ ((p : ℕ) : K.K) ^ n * (spanSingleton (𝓞 K.K)⁰ x)⁻¹ := by
      rw [map_mul, map_pow, spanSingleton_inv]
    simp only [hA]
    rw [h1, count_mul K.K v (mul_ne_zero (pow_ne_zero _ (spanSingleton_ne_zero_iff.2 hp0))
      (inv_ne_zero (spanSingleton_ne_zero_iff.2 hx))) h𝔞,
      count_mul K.K v (pow_ne_zero _ (spanSingleton_ne_zero_iff.2 hp0))
        (inv_ne_zero (spanSingleton_ne_zero_iff.2 hx)), count_pow, count_inv]
    ring
  have hmemA : ∀ n x (b : K.K), x ≠ 0 →
      (b ∈ A n x ↔ ∃ y ∈ 𝔞, b * x = ((p : ℕ) : K.K) ^ n * y) := by
    intro n x b hx
    simp only [hA]
    rw [mem_singleton_mul]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by field_simp⟩
    · rintro ⟨y, hy, h⟩
      refine ⟨y, hy, ?_⟩
      rw [eq_comm, mul_assoc, mul_comm x⁻¹, ← mul_assoc, ← h, mul_assoc, mul_inv_cancel₀ hx, mul_one]
  set n : ℕ := (count K.K v (spanSingleton (𝓞 K.K)⁰ d) - count K.K v 𝔞).toNat with hn
  have hcn : 0 ≤ count K.K v (A n d) := by
    rw [hcA n d hd]
    have h1 : count K.K v (spanSingleton (𝓞 K.K)⁰ d) - count K.K v 𝔞 ≤ (n : ℤ) := Int.self_le_toNat _
    have h2 : (n : ℤ) ≤ n * e := by nlinarith
    linarith
  set S : FI K := 1 ⊔ (A n d)⁻¹ with hSdef
  have h1S : (1 : FI K) ≤ S := le_sup_left
  have hS : S ≠ 0 := fun h0 => one_ne_zero (FractionalIdeal.le_zero_iff.1 (h0 ▸ h1S))
  have hT1 : S⁻¹ ≤ 1 := by
    have := inv_le_inv_of_le K one_ne_zero hS h1S
    rwa [inv_one] at this
  have hTA : S⁻¹ ≤ A n d := by
    have := inv_le_inv_of_le K (inv_ne_zero (hA0 n d hd)) hS le_sup_right
    rwa [inv_inv] at this
  have hTA' : S⁻¹ ≤ A n d' := by
    intro b hb
    obtain ⟨β, rfl⟩ := (mem_one_iff _).1 (hT1 hb)
    exact (hmemA n d' _ hd').2 (H β n ((hmemA n d _ hd).1 (hTA hb)))
  have hc := count_mono K.K v (inv_ne_zero hS) hTA'
  rw [count_inv, hSdef, count_sup K one_ne_zero (inv_ne_zero (hA0 n d hd)), count_one, count_inv,
    hcA n d' hd'] at hc
  rw [hcA n d hd] at hcn hc
  have : min (0 : ℤ) (-(n * e - count K.K v (spanSingleton (𝓞 K.K)⁰ d) + count K.K v 𝔞))
      = -(n * e - count K.K v (spanSingleton (𝓞 K.K)⁰ d) + count K.K v 𝔞) :=
    min_eq_right (by linarith)
  rw [this] at hc
  linarith

/-! ## The local orbits in the model and the exponents at the primes above `p` -/

open Loc

variable (p : ℕ) [hp : Fact p.Prime]

/-- `⇐`: two elements of `𝔞` with the same norm and the same exponents at all primes of `K`
above `p` lie in the same orbit of `𝒪¹_{K,p}`. -/
theorem mem_orbitP_of_count (d d' : (𝔞 : Submodule (𝓞 K.K) K.K)) (hd : (d : K.K) ≠ 0)
    (hN : relNorm K (d : K.K) = relNorm K (d' : K.K))
    (h : ∀ v : PrimeK K, ((p : ℕ) : 𝓞 K.K) ∈ v.asIdeal →
      count K.K v (spanSingleton (𝓞 K.K)⁰ (d : K.K))
        = count K.K v (spanSingleton (𝓞 K.K)⁰ (d' : K.K))) :
    dg p (basisA K 𝔞) d' ∈ orbitP K 𝔞 p (dg p (basisA K 𝔞) d) := by
  have hNd : relNorm K (d : K.K) ≠ 0 := fun h0 => hd ((relNorm_eq_zero K).1 h0)
  have hd' : (d' : K.K) ≠ 0 := fun h0 => hNd (by rw [hN, h0, relNorm_zero])
  set s : K.K := (d' : K.K) / d with hs
  have hs0 : s ≠ 0 := div_ne_zero hd' hd
  have hs1 : relNorm K s = 1 := by rw [hs, PF.relNorm_div, ← hN, div_self hNd]
  have hcs : ∀ v : PrimeK K, ((p : ℕ) : 𝓞 K.K) ∈ v.asIdeal →
      count K.K v (spanSingleton (𝓞 K.K)⁰ s) = 0 := by
    intro v hv
    have : spanSingleton (𝓞 K.K)⁰ s
        = spanSingleton (𝓞 K.K)⁰ (d' : K.K) * (spanSingleton (𝓞 K.K)⁰ (d : K.K))⁻¹ := by
      rw [hs, div_eq_mul_inv, map_mul, spanSingleton_inv]
    rw [this, count_mul K.K v (spanSingleton_ne_zero_iff.2 hd')
      (inv_ne_zero (spanSingleton_ne_zero_iff.2 hd)), count_inv, h v hv]
    ring
  obtain ⟨m, α, hpm, hα⟩ := exists_nat_mul_mem K hp.out hs0 hcs
  have hαd : α • d = (m : ℤ) • d' := by
    apply Subtype.ext
    show (α : K.K) * (d : K.K) = ((m : ℤ) • d' : (𝔞 : Submodule (𝓞 K.K) K.K))
    rw [hα, hs]
    simp only [Submodule.coe_smul_of_tower, zsmul_eq_mul, Int.cast_natCast]
    field_simp
  have hαα : α * tauO K α = ((m : ℤ) ^ 2) • (1 : 𝓞 K.K) := by
    apply RingOfIntegers.ext
    have h1 : s * tau K s = 1 := by rw [← incl_relNorm, hs1, map_one]
    show (α : K.K) * tau K (α : K.K) = _
    rw [hα, map_mul, map_natCast]
    simp only [zsmul_eq_mul, mul_one, map_intCast]
    push_cast
    linear_combination (m : K.K) ^ 2 * h1
  have hu : IsUnit ((m : ℕ) : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 hpm
  obtain ⟨u, hu⟩ := hu
  set a : RK K p := (↑u⁻¹ : ℤ_[p]) • dg p (basisK K) α with ha
  have haa : mulK K p a (conjK K p a) = oneK K p := by
    have hc : conjK K p a = (↑u⁻¹ : ℤ_[p]) • conjK K p (dg p (basisK K) α) := linExt_smul p _ _ _ _ _
    rw [hc, ha, mulK_smul_left, mulK_smul_right, conjK_diag, mulK_diag, hαα, dg_zsmul, smul_smul,
      smul_smul]
    have : (↑u⁻¹ : ℤ_[p]) * (↑u⁻¹ : ℤ_[p]) * (((m : ℤ) ^ 2 : ℤ) : ℤ_[p]) = 1 := by
      have h1 : (↑u⁻¹ : ℤ_[p]) * (m : ℤ_[p]) = 1 := by rw [← hu, Units.inv_mul]
      push_cast
      linear_combination ((↑u⁻¹ : ℤ_[p]) * (m : ℤ_[p]) + 1) * h1
    rw [this, one_smul]; rfl
  refine ⟨_, actAK_mem_U1P (𝔞 := 𝔞) haa, ?_⟩
  show dg p (basisA K 𝔞) d' = actAK K 𝔞 p a (dg p (basisA K 𝔞) d)
  rw [ha, actAK_smul_left, actAK_diag, hαd, dg_zsmul, smul_smul]
  have h1 : (↑u⁻¹ : ℤ_[p]) * (((m : ℤ)) : ℤ_[p]) = 1 := by
    rw [Int.cast_natCast, ← hu, Units.inv_mul]
  rw [h1, one_smul]

/-- `⇒`: elements of `𝔞` in the same orbit of `𝒪¹_{K,p}` have the same exponents at all
primes of `K` above `p`. -/
theorem count_le_of_mem_orbitP (h𝔞 : 𝔞 ≠ 0) (d d' : (𝔞 : Submodule (𝓞 K.K) K.K))
    (hd : (d : K.K) ≠ 0) (hd' : (d' : K.K) ≠ 0)
    (h : dg p (basisA K 𝔞) d' ∈ orbitP K 𝔞 p (dg p (basisA K 𝔞) d))
    (v : PrimeK K) (hv : ((p : ℕ) : 𝓞 K.K) ∈ v.asIdeal) :
    count K.K v (spanSingleton (𝓞 K.K)⁰ (d : K.K))
      ≤ count K.K v (spanSingleton (𝓞 K.K)⁰ (d' : K.K)) := by
  obtain ⟨u, hu, hud⟩ := h
  refine count_le_of_transfer K 𝔞 hp.out h𝔞 hd hd' ?_ v hv
  rintro β n ⟨y, hy, hβ⟩
  have h1 : β • d = ((p : ℤ) ^ n) • (⟨y, hy⟩ : (𝔞 : Submodule (𝓞 K.K) K.K)) := by
    apply Subtype.ext
    show (β : K.K) * (d : K.K) = _
    rw [hβ]
    simp
  have h2 : dg p (basisA K 𝔞) (β • d') = ((p : ℤ_[p]) ^ n) • u (dg p (basisA K 𝔞) ⟨y, hy⟩) := by
    rw [← actAK_diag, hud, ← U1P_commute hu, actAK_diag, h1, dg_zsmul, U1P_smul hu]
    push_cast; rfl
  have h3 : ∀ j, ((p : ℤ) ^ n) ∣ (basisA K 𝔞).repr (β • d') j := by
    intro j
    rw [← PadicInt.pow_p_dvd_int_iff]
    exact ⟨_, congrFun h2 j⟩
  choose c hc using h3
  refine ⟨((∑ j, c j • basisA K 𝔞 j : (𝔞 : Submodule (𝓞 K.K) K.K)) : K.K), Submodule.coe_mem _, ?_⟩
  have h4 : β • d' = ((p : ℤ) ^ n) • ∑ j, c j • basisA K 𝔞 j := by
    rw [Finset.smul_sum]
    conv_lhs => rw [← (basisA K 𝔞).sum_repr (β • d')]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc j, mul_smul]
  have := congrArg (fun z : (𝔞 : Submodule (𝓞 K.K) K.K) => (z : K.K)) h4
  simpa [Algebra.smul_def] using this

/-- For `ν ∈ 𝔫₀`, `ν ≠ 0`, the diagonal image of `ν` in `𝔫_{0,p}` is regular. -/
theorem isRegularP_dg (ν₁ : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) (hν₁ : (ν₁ : K.F) ≠ 0) :
    IsRegularP K 𝔞 p (dg p (basisN K 𝔞) ν₁) := by
  obtain ⟨m, hm, hmul⟩ := exists_int_smul_subset K 𝔞 hν₁
  have hm' : ((m : ℤ) : ℤ_[p]) ≠ 0 := by exact_mod_cast hm
  refine isRegularP_of_smul K 𝔞 p hm' fun w => ?_
  have hc : Continuous fun c : RF K p => actN K 𝔞 p c (dg p (basisN K 𝔞) ν₁) :=
    cont_actN K 𝔞 p continuous_id continuous_const
  have hclosed : IsClosed {w : NHatP K 𝔞 p | ((m : ℤ) : ℤ_[p]) • w
      ∈ Set.range fun c : RF K p => actN K 𝔞 p c (dg p (basisN K 𝔞) ν₁)} :=
    (isCompact_range hc).isClosed.preimage (continuous_const_smul _)
  have hsub : Set.range (dg p (basisN K 𝔞)) ⊆ {w : NHatP K 𝔞 p | ((m : ℤ) : ℤ_[p]) • w
      ∈ Set.range fun c : RF K p => actN K 𝔞 p c (dg p (basisN K 𝔞) ν₁)} := by
    rintro _ ⟨ν, rfl⟩
    obtain ⟨a, ha⟩ := hmul ν ν.2
    refine ⟨dg p (basisF K) a, ?_⟩
    show actN K 𝔞 p (dg p (basisF K) a) (dg p (basisN K 𝔞) ν₁) = _
    rw [actN_diag, ← dg_zsmul]
    congr 1
    apply Subtype.ext
    show (((a • ν₁ : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) : K.F))
      = ((m • ν : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) : K.F)
    have e2 : ((m • ν : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) : K.F) = (m : K.F) * ν := by
      rw [← zsmul_eq_mul]; exact AddSubgroupClass.coe_zsmul ν m
    rw [Submodule.coe_smul, Algebra.smul_def, e2]
    exact ha
  obtain ⟨c, hc'⟩ := closure_minimal hsub hclosed (denseRange_dg p (basisN K 𝔞) w)
  exact ⟨c, hc'⟩

omit hp in
/-- A prime of `K` contains `M` if and only if it contains a rational prime dividing `M`. -/
theorem natCast_mem_iff (v : PrimeK K) (M : ℕ) (hM : 1 ≤ M) :
    ((M : ℕ) : 𝓞 K.K) ∈ v.asIdeal ↔
      ∃ q : Nat.Primes, (q : ℕ) ∣ M ∧ (((q : ℕ) : ℕ) : 𝓞 K.K) ∈ v.asIdeal := by
  constructor
  · induction M using Nat.strong_induction_on with
    | _ M ih =>
      intro h
      have hM1 : M ≠ 1 := by
        rintro rfl
        exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h))
      obtain ⟨k, hk⟩ := Nat.minFac_dvd M
      have hq : (Nat.minFac M).Prime := Nat.minFac_prime hM1
      have hk0 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0, mul_zero] at hk; omega
        · exact h0
      have hmem : ((Nat.minFac M : ℕ) : 𝓞 K.K) * ((k : ℕ) : 𝓞 K.K) ∈ v.asIdeal := by
        rw [← Nat.cast_mul, ← hk]; exact h
      rcases v.isPrime.mem_or_mem hmem with h1 | h1
      · exact ⟨⟨_, hq⟩, Nat.minFac_dvd M, h1⟩
      · have hlt : k < M := by
          have := hq.two_le
          nlinarith
        obtain ⟨q, hqk, hqv⟩ := ih k hlt hk0 h1
        exact ⟨q, hqk.trans ⟨_, by rw [hk, mul_comm]⟩, hqv⟩
  · rintro ⟨q, ⟨k, rfl⟩, hq⟩
    rw [Nat.cast_mul]
    exact v.asIdeal.mul_mem_right _ hq

omit hp in
/-- **Patterns and local orbits.** Two elements of `𝔞` with the same nonzero norm have the same
pattern (exponents at the primes of `K` above `M`) if and only if, for every rational prime
`q ∣ M`, they lie in the same orbit of `𝒪¹_{K,q}` in `𝔞_q`. -/
theorem pat_eq_iff_orbitP (h𝔞 : 𝔞 ≠ 0) (M : ℕ) (hM : 1 ≤ M)
    (d d' : (𝔞 : Submodule (𝓞 K.K) K.K)) (hd : (d : K.K) ≠ 0)
    (hN : relNorm K (d : K.K) = relNorm K (d' : K.K)) :
    pat K M (d : K.K) = pat K M (d' : K.K) ↔
      ∀ q : Nat.Primes, (q : ℕ) ∣ M →
        orbitP K 𝔞 q (dg (q : ℕ) (basisA K 𝔞) d) = orbitP K 𝔞 q (dg (q : ℕ) (basisA K 𝔞) d') := by
  have hNd : relNorm K (d : K.K) ≠ 0 := fun h0 => hd ((relNorm_eq_zero K).1 h0)
  have hd' : (d' : K.K) ≠ 0 := fun h0 => hNd (by rw [hN, h0, relNorm_zero])
  constructor
  · intro h q hq
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    refine (orbitP_eq_of_mem (mem_orbitP_of_count K 𝔞 q d d' hd hN fun v hv => ?_)).symm
    have hMv : ((M : ℕ) : 𝓞 K.K) ∈ v.asIdeal := (natCast_mem_iff K v M hM).2 ⟨q, hq, hv⟩
    have := congrFun h v
    simpa only [pat, hMv, ite_true] using this
  · intro h
    funext v
    unfold pat
    split_ifs with hMv
    · obtain ⟨q, hq, hv⟩ := (natCast_mem_iff K v M hM).1 hMv
      haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
      have h1 : dg (q : ℕ) (basisA K 𝔞) d' ∈ orbitP K 𝔞 q (dg (q : ℕ) (basisA K 𝔞) d) := by
        rw [h q hq]; exact mem_orbitP_self _
      exact le_antisymm (count_le_of_mem_orbitP K 𝔞 q h𝔞 d d' hd hd' h1 v hv)
        (count_le_of_mem_orbitP K 𝔞 q h𝔞 d' d hd' hd (mem_orbitP_symm h1) v hv)
    · rfl

end
end PFW
end PartIV
end ArithmeticRigidity
