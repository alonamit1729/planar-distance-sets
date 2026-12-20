/-
# Part IV, Proposition `nc:prop:F`, Step 6: every local orbit in a norm fibre is the orbit of a
global element with a pattern of the box (local part)

Paper: `hexagon/part3.tex`, Lemma `cm:lem:local`(e) ("for `δ ∈ N(𝔞_v) ∖ {0}` the fibre
`N⁻¹(δ) ∩ 𝔞_v` is a single orbit of `𝒪¹_{K,v}` if `v` is inert or ramified; if `v` is split it
is the union of `e + 1` orbits", the orbits being classified by the valuations at the primes
above `v`); `part4.tex`, proof of Proposition `nc:prop:F`, Step 6, lines 2749-2752.

The model (`SettingAdelic.lean`, `Loc*`) is `𝔞_p = 𝔞 ⊗ ℤ_p` in `ℤ`-basis coordinates, with no
decomposition over the primes above `p` and with no inverses of `p`. The classification of the
orbits is proved here in the following form, which needs neither Hilbert 90 in `K_p` nor a case
distinction split/inert/ramified, and in which `p = 2` is not special. Fix `ν ∈ 𝔫₀`, `ν ≠ 0`,
and `x ∈ 𝔞_p` with `N(x) = ν`.

## Main results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `exists_approx`: there are `d ∈ 𝔞` and units `g, h = g⁻¹ ∈ 𝒪_{F,p}` with `N(d) = g² ν` in
  `𝔫_{0,p}` and `h d ∈ x 𝒪¹_{K,p}`. (`𝔞` is dense in `𝔞_p`; the orbits are open in the fibre,
  `Loc.exists_close`; and `N(d)/ν ∈ 1 + 4p^{n+1} 𝒪_{F,p}` is a square, `Loc.exists_sq_eq`.)
* `count_add_tau`: for such `d`, `v_𝔓(d) + v_{τ𝔓}(d) = v_𝔓(ν)` at all `𝔓 ∣ p` (so the exponents
  of `d` at the primes above `p` are a pattern of the box).
* `mem_orbitP_of_approx`: for such `d`, every `d' ∈ 𝔞` with `N(d') = ν` and
  `v_𝔓(d') = v_𝔓(d)` at all `𝔓 ∣ p` has its diagonal image in the orbit of `x`.
* `count_le_of_actAK`: if `d' = a d` in `𝔞_p` with `a ∈ 𝒪_{K,p}` (`d, d' ∈ 𝔞`), then
  `v_𝔓(d) ≤ v_𝔓(d')` at all `𝔓 ∣ p` (the generalisation of `PFW.count_le_of_mem_orbitP` from
  `𝒪¹_{K,p}` to `𝒪_{K,p}`).
* `norm_one_of_normHatP`: if `N(a y) = N(y)` is regular, `a ∈ 𝒪_{K,p}`, then `a τ(a) = 1`.
* `actA_eq_actAK`: the action of `𝒪_{F,p}` on `𝔞_p` is that of its image in `𝒪_{K,p}`.

Together: the orbits of `𝒪¹_{K,p}` in `N⁻¹(ν) ∩ 𝔞_p` are exactly the orbits of the elements of
`K` of norm `ν` whose exponents at the primes above `p` are prescribed in the box
`v_𝔓 ≥ v_𝔓(𝔞)`, `v_𝔓 + v_{τ𝔓} = v_𝔓(ν)`; distinct exponents give distinct orbits by
`PFW.pat_eq_iff_orbitP`. This is Lemma `cm:lem:local`(e), with the count, for the product over
`v ∣ p`, in the form used in Step 6. (The number `∏_{v ∣ p split}(e_v + 1)` itself, i.e. the
cardinality of the box, is not computed; Step 6 does not use it.)

## ISSUES

1. No error found in Lemma `cm:lem:local`(e) or in lines 2749-2752 of `part4.tex`.
-/
import ArithmeticRigidity.PartIV.PFWAverage
import ArithmeticRigidity.PartIV.PFCOccur

open MeasureTheory NumberField FractionalIdeal
open scoped Classical nonZeroDivisors

set_option linter.unusedSectionVars false

namespace ArithmeticRigidity
namespace PartIV
namespace PFO

open PartIII PF Loc FibAd

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
variable (p : ℕ) [hp : Fact p.Prime]

/-- The action of `𝒪_{F,p}` on `𝔞_p` is the action of its image in `𝒪_{K,p}`. -/
theorem actA_eq_actAK (c : RF K p) (x : AHatP K 𝔞 p) :
    actA K 𝔞 p c x = actAK K 𝔞 p (inclK K p c) x := by
  have := ext_dense₂ p (basisF K) (basisA K 𝔞) (f := fun c x => actA K 𝔞 p c x)
    (g := fun c x => actAK K 𝔞 p (inclK K p c) x)
    (continuous_actA K 𝔞 p)
    (cont_actAK K 𝔞 p ((continuous_inclK K p).comp continuous_fst) continuous_snd)
    fun a y => by rw [actA_diag, inclK_diag, actAK_diag]
  exact congrFun (congrFun this c) x

/-- `4 ∣ p²` in `ℤ_p`. -/
theorem four_dvd_sq : ∃ t : ℤ_[p], (p : ℤ_[p]) ^ 2 = 4 * t := by
  by_cases h2 : p = 2
  · refine ⟨1, ?_⟩
    have : (p : ℤ_[p]) = 2 := by
      have := congrArg (Nat.cast : ℕ → ℤ_[p]) h2
      exact_mod_cast this
    rw [this]
    norm_num
  · have hu : IsUnit ((4 : ℕ) : ℤ_[p]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
      refine (Nat.Prime.coprime_iff_not_dvd hp.out).2 fun hdvd => h2 ?_
      have : p ∣ 2 ^ 2 := by norm_num; exact hdvd
      exact (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 (hp.out.dvd_of_dvd_pow this)
    obtain ⟨u, hu⟩ := hu
    refine ⟨(↑u⁻¹ : ℤ_[p]) * (p : ℤ_[p]) ^ 2, ?_⟩
    have h4 : (4 : ℤ_[p]) = (u : ℤ_[p]) := by rw [hu]; norm_num
    rw [h4, ← mul_assoc, Units.mul_inv, one_mul]

variable {K 𝔞 p}

/-- **Approximation of a point of a regular fibre by a global element, up to a unit of
`𝒪_{F,p}`.** If `N(x) = δ` is regular, there are `d ∈ 𝔞` and `g, h ∈ 𝒪_{F,p}` with `h g = 1`,
`N(d) = g² δ`, and `h d` in the orbit of `x`. -/
theorem exists_approx {δ : NHatP K 𝔞 p} (hreg : IsRegularP K 𝔞 p δ) (x : AHatP K 𝔞 p)
    (hx : normHatP K 𝔞 p x = δ) :
    ∃ (d : (𝔞 : Submodule (𝓞 K.K) K.K)) (g h : RF K p), mulF K p h g = oneF K p ∧
      actA K 𝔞 p h (dg p (basisA K 𝔞) d) ∈ orbitP K 𝔞 p x ∧
      normHatP K 𝔞 p (dg p (basisA K 𝔞) d) = actN K 𝔞 p (mulF K p g g) δ := by
  obtain ⟨n, hn⟩ := exists_close hreg
  obtain ⟨j, hj⟩ := (isRegularP_iff K 𝔞 p δ).1 hreg
  obtain ⟨t, ht⟩ := four_dvd_sq p
  obtain ⟨d, hd⟩ : ∃ d : (𝔞 : Submodule (𝓞 K.K) K.K),
      dg p (basisA K 𝔞) d ∈ ballV p (n + 1 + j + 2) (redV p (n + 1 + j + 2) x) :=
    (denseRange_dg p (basisA K 𝔞)).exists_mem_open (isOpen_ballV p _ _) ⟨x, rfl⟩
  obtain ⟨w, hw⟩ := (redV_eq_iff p _ _ x).1 hd
  obtain ⟨z, hz⟩ := normHatP_add_smul K 𝔞 p ((p : ℤ_[p]) ^ (n + 1 + j + 2)) x w
  obtain ⟨π, hπe⟩ : ∃ π : ℤ_[p], π = (p : ℤ_[p]) ^ (n + 1) := ⟨_, rfl⟩
  have hπ : ‖π‖ < 1 := by
    rw [hπe, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (norm_p_lt_one p) (Nat.succ_ne_zero n)
  have h2π : ‖2 * π‖ < 1 := by
    refine lt_of_le_of_lt (norm_mul_le _ _) ?_
    calc ‖(2 : ℤ_[p])‖ * ‖π‖ ≤ 1 * ‖π‖ :=
          mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hπ
  obtain ⟨c, hc⟩ := hj (t • z)
  obtain ⟨y₀, hy₀⟩ := exists_sq_eq K p π hπ c
  obtain ⟨g, hg⟩ : ∃ g : RF K p, g = oneF K p + (2 * π) • y₀ := ⟨_, rfl⟩
  rw [← hg] at hy₀
  obtain ⟨h, hh⟩ := exists_inv K p (2 * π) h2π y₀
  rw [← hg] at hh
  have hNd : normHatP K 𝔞 p (dg p (basisA K 𝔞) d) = actN K 𝔞 p (mulF K p g g) δ := by
    rw [hw, hz, hx, hy₀, actN_add_left, actN_oneF, actN_smul_left, hc, smul_smul, smul_smul]
    congr 2
    rw [hπe, pow_add _ (n + 1 + j) 2, ht]
    ring
  refine ⟨d, g, h, hh, hn x _ hx ?_ ?_, hNd⟩
  · rw [normHatP_actA, hNd, actN_mulF, actN_mulF, ← actN_mulF K 𝔞 p h g, hh, actN_oneF,
      ← actN_mulF, hh, actN_oneF]
  · obtain ⟨W, hW⟩ : ∃ W : AHatP K 𝔞 p, dg p (basisA K 𝔞) d
        = actA K 𝔞 p h (dg p (basisA K 𝔞) d) + (2 * π) • W := by
      refine ⟨actA K 𝔞 p (mulF K p h y₀) (dg p (basisA K 𝔞) d), ?_⟩
      conv_lhs => rw [← actA_oneF K 𝔞 p (dg p (basisA K 𝔞) d), ← hh]
      rw [hg, mulF_add_right, mulF_oneF, mulF_smul_right, actA_add_left, actA_smul_left]
    rw [redV_eq_iff]
    refine ⟨(p : ℤ_[p]) ^ (j + 3) • w - (2 * (p : ℤ_[p])) • W, ?_⟩
    have h1 : actA K 𝔞 p h (dg p (basisA K 𝔞) d) = dg p (basisA K 𝔞) d - (2 * π) • W :=
      eq_sub_of_add_eq hW.symm
    rw [h1, hw, hπe, smul_sub, smul_smul, smul_smul, add_sub_assoc]
    congr 2
    · congr 1; ring
    · congr 1; ring

/-- If `N(a y) = N(y)` is regular (`𝒪_{F,p} N(y) ⊇ e 𝔫_{0,p}`), then `a τ(a) = 1`. -/
theorem norm_one_of_normHatP {x₁ : AHatP K 𝔞 p} {m : ℤ_[p]} (B : Base K 𝔞 p x₁ m)
    {y : AHatP K 𝔞 p} {e : ℤ_[p]} (he0 : e ≠ 0)
    (he : ∀ z : NHatP K 𝔞 p, ∃ c : RF K p, actN K 𝔞 p c (normHatP K 𝔞 p y) = e • z)
    {a : RK K p} (hN : normHatP K 𝔞 p (actAK K 𝔞 p a y) = normHatP K 𝔞 p y) :
    mulK K p a (conjK K p a) = oneK K p := by
  have h1 := two_smul_normHatP_actAK K 𝔞 p a y
  rw [hN] at h1
  have h2 : trK K p a a = (2 : ℤ_[p]) • oneF K p := by
    apply sub_eq_zero.1
    apply B.eq_zero_of_actN_eq_zero he0 he
    rw [actN_sub_left, ← h1, actN_smul_left, actN_oneF, sub_self]
  have h3 := congrArg (inclK K p) h2
  rw [inclK_trK, inclK_smul, inclK_oneF, mulK_comm K p (conjK K p a), ← two_smul ℤ_[p]] at h3
  exact smul_right_injective_pi p (by norm_num : (2 : ℤ_[p]) ≠ 0) h3

variable (K 𝔞 p)

/-- If `d' = a d` in `𝔞_p` with `a ∈ 𝒪_{K,p}`, then `v_𝔓(d) ≤ v_𝔓(d')` at the primes `𝔓 ∣ p`. -/
theorem count_le_of_actAK (h𝔞 : 𝔞 ≠ 0) (d d' : (𝔞 : Submodule (𝓞 K.K) K.K))
    (hd : (d : K.K) ≠ 0) (hd' : (d' : K.K) ≠ 0) (a : RK K p)
    (h : dg p (basisA K 𝔞) d' = actAK K 𝔞 p a (dg p (basisA K 𝔞) d))
    (v : PrimeK K) (hv : ((p : ℕ) : 𝓞 K.K) ∈ v.asIdeal) :
    count K.K v (spanSingleton (𝓞 K.K)⁰ (d : K.K))
      ≤ count K.K v (spanSingleton (𝓞 K.K)⁰ (d' : K.K)) := by
  refine PFW.count_le_of_transfer K 𝔞 hp.out h𝔞 hd hd' ?_ v hv
  rintro β n ⟨y, hy, hβ⟩
  have h1 : β • d = ((p : ℤ) ^ n) • (⟨y, hy⟩ : (𝔞 : Submodule (𝓞 K.K) K.K)) := by
    apply Subtype.ext
    show (β : K.K) * (d : K.K) = _
    rw [hβ]
    simp
  have h2 : dg p (basisA K 𝔞) (β • d')
      = ((p : ℤ_[p]) ^ n) • actAK K 𝔞 p a (dg p (basisA K 𝔞) ⟨y, hy⟩) := by
    rw [← actAK_diag, h, actAK_comm K 𝔞 p (dg p (basisK K) β) a, actAK_diag, h1, dg_zsmul,
      actAK_smul_right]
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

variable {K 𝔞 p}

theorem mulF_sq_inv {g h : RF K p} (hh : mulF K p h g = oneF K p) :
    mulF K p (mulF K p h h) (mulF K p g g) = oneF K p := by
  rw [mulF_assoc, ← mulF_assoc K p h g g, hh, oneF_mulF, hh]

/-- If `N(d) = g² ν` in `𝔫_{0,p}` with a unit `g`, then `d ≠ 0`. -/
theorem approx_ne_zero (ν : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) (hν : (ν : K.F) ≠ 0)
    (d : (𝔞 : Submodule (𝓞 K.K) K.K)) {g h : RF K p} (hh : mulF K p h g = oneF K p)
    (hNd : normHatP K 𝔞 p (dg p (basisA K 𝔞) d)
      = actN K 𝔞 p (mulF K p g g) (dg p (basisN K 𝔞) ν)) :
    (d : K.K) ≠ 0 := by
  intro h0
  have h1 : normHatP K 𝔞 p (dg p (basisA K 𝔞) d) = 0 := by
    have := (normHatP_spec K 𝔞 p).2 d (0 : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F))
      (by rw [h0, relNorm_zero]; rfl)
    rw [← diagAP_eq, this]
    exact dg_zero p (basisN K 𝔞)
  rw [h1] at hNd
  have h2 : dg p (basisN K 𝔞) ν = 0 := by
    have := congrArg (actN K 𝔞 p (mulF K p h h)) hNd
    rw [actN_zero_right, ← actN_mulF, mulF_sq_inv hh, actN_oneF] at this
    exact this.symm
  have := dg_injective p (basisN K 𝔞) (h2.trans (dg_zero p (basisN K 𝔞)).symm)
  exact hν (by rw [this]; rfl)

/-- **The exponents of an approximating element form a pattern of the box**: if `N(d) = g² ν` in
`𝔫_{0,p}` with a unit `g ∈ 𝒪_{F,p}`, then `v_𝔓(d) + v_{τ𝔓}(d) = v_𝔓(ν)` at all `𝔓 ∣ p`. -/
theorem count_add_tau (h𝔞 : 𝔞 ≠ 0) (ν : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) (hν : (ν : K.F) ≠ 0)
    (d : (𝔞 : Submodule (𝓞 K.K) K.K)) {g h : RF K p} (hh : mulF K p h g = oneF K p)
    (hNd : normHatP K 𝔞 p (dg p (basisA K 𝔞) d)
      = actN K 𝔞 p (mulF K p g g) (dg p (basisN K 𝔞) ν))
    (v : PrimeK K) (hv : ((p : ℕ) : 𝓞 K.K) ∈ v.asIdeal) :
    count K.K v (spanSingleton (𝓞 K.K)⁰ (d : K.K))
        + count K.K (tauPrime K v) (spanSingleton (𝓞 K.K)⁰ (d : K.K))
      = count K.K v (spanSingleton (𝓞 K.K)⁰ (incl K (ν : K.F))) := by
  have hd0 := approx_ne_zero ν hν d hh hNd
  obtain ⟨x₁, m₁, B⟩ := exists_base K 𝔞 p h𝔞
  obtain ⟨j, hj⟩ := (isRegularP_iff K 𝔞 p _).1 (PFW.isRegularP_dg K 𝔞 p ν hν)
  obtain ⟨ν', hν'⟩ : ∃ ν' : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F), (ν' : K.F) = relNorm K (d : K.K) :=
    ⟨⟨relNorm K (d : K.K), relNorm_mem_n0 K 𝔞 d.2⟩, rfl⟩
  have hNν' : normHatP K 𝔞 p (dg p (basisA K 𝔞) d) = dg p (basisN K 𝔞) ν' :=
    (normHatP_spec K 𝔞 p).2 d ν' hν'
  obtain ⟨m, hm, hmul⟩ := exists_int_smul_subset K 𝔞 hν
  obtain ⟨a, ha⟩ := hmul ν' ν'.2
  have hmK : ((m : ℤ) : K.K) ≠ 0 := Int.cast_ne_zero.2 hm
  have e1 : a • ν = m • ν' := by
    apply Subtype.ext
    have e2 : ((m • ν' : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) : K.F) = (m : K.F) * ν' := by
      rw [← zsmul_eq_mul]; exact AddSubgroupClass.coe_zsmul ν' m
    rw [Submodule.coe_smul, Algebra.smul_def, e2]
    exact ha
  have hmod : dg p (basisF K) a = (m : ℤ_[p]) • mulF K p g g := by
    apply sub_eq_zero.1
    apply B.eq_zero_of_actN_eq_zero (pow_p_ne_zero p j) hj
    rw [actN_sub_left, actN_diag, e1, dg_zsmul, actN_smul_left, ← hNd, hNν', sub_self]
  obtain ⟨D, hD⟩ : ∃ D : (𝔞 : Submodule (𝓞 K.K) K.K), D = (m : ℤ) • d := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : (𝔞 : Submodule (𝓞 K.K) K.K), D' = inclO K a • d := ⟨_, rfl⟩
  have hDc : (D : K.K) = (m : K.K) * (d : K.K) := by
    rw [hD]
    simp only [Submodule.coe_smul_of_tower, zsmul_eq_mul]
  have hD'c : (D' : K.K) = incl K (a : K.F) * (d : K.K) := by
    rw [hD']; rfl
  have haν : incl K (a : K.F) * incl K (ν : K.F) = (m : K.K) * ((d : K.K) * tau K (d : K.K)) := by
    have := congrArg (incl K) ha
    rw [map_mul, map_mul, map_intCast, hν', incl_relNorm] at this
    exact this
  have hτ0 : tau K (d : K.K) ≠ 0 := fun h0 => hd0 (by simpa using congrArg (tau K) h0)
  have hν0K : incl K (ν : K.F) ≠ 0 := fun h0 => hν (by simpa using h0)
  have ha0 : incl K (a : K.F) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at haν
    exact mul_ne_zero hmK (mul_ne_zero hd0 hτ0) haν.symm
  have h1 : dg p (basisA K 𝔞) D'
      = actAK K 𝔞 p (inclK K p (mulF K p g g)) (dg p (basisA K 𝔞) D) := by
    rw [← actA_eq_actAK, hD', ← actA_diag, hmod, actA_smul_left, hD, dg_zsmul, actA_smul_right]
  have h2 : dg p (basisA K 𝔞) D
      = actAK K 𝔞 p (inclK K p (mulF K p h h)) (dg p (basisA K 𝔞) D') := by
    rw [h1, ← actAK_mulK, ← inclK_mulF, mulF_sq_inv hh, inclK_oneF, actAK_oneK]
  have hD0 : (D : K.K) ≠ 0 := by rw [hDc]; exact mul_ne_zero hmK hd0
  have hD'0 : (D' : K.K) ≠ 0 := by rw [hD'c]; exact mul_ne_zero ha0 hd0
  have c1 := count_le_of_actAK K 𝔞 p h𝔞 D D' hD0 hD'0 _ h1 v hv
  have c2 := count_le_of_actAK K 𝔞 p h𝔞 D' D hD'0 hD0 _ h2 v hv
  rw [hDc, hD'c, PFC.count_span_mul hmK hd0, PFC.count_span_mul ha0 hd0] at c1 c2
  have c3 : count K.K v (spanSingleton (𝓞 K.K)⁰ (incl K (a : K.F) * incl K (ν : K.F)))
      = count K.K v (spanSingleton (𝓞 K.K)⁰ ((m : K.K) * ((d : K.K) * tau K (d : K.K)))) := by
    rw [haν]
  rw [PFC.count_span_mul ha0 hν0K, PFC.count_span_mul hmK (mul_ne_zero hd0 hτ0),
    PFC.count_span_mul hd0 hτ0, ← PFC.count_tau_span v hd0] at c3
  omega

/-- **The orbit of `x` is the orbit of every global element of norm `ν` with the exponents of
the approximating element.** -/
theorem mem_orbitP_of_approx (h𝔞 : 𝔞 ≠ 0) (ν : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F))
    (hν : (ν : K.F) ≠ 0) (x : AHatP K 𝔞 p) (hx : normHatP K 𝔞 p x = dg p (basisN K 𝔞) ν)
    (d : (𝔞 : Submodule (𝓞 K.K) K.K)) {g h : RF K p} (hh : mulF K p h g = oneF K p)
    (hy : actA K 𝔞 p h (dg p (basisA K 𝔞) d) ∈ orbitP K 𝔞 p x)
    (hNd : normHatP K 𝔞 p (dg p (basisA K 𝔞) d)
      = actN K 𝔞 p (mulF K p g g) (dg p (basisN K 𝔞) ν))
    (d' : (𝔞 : Submodule (𝓞 K.K) K.K)) (hN' : relNorm K (d' : K.K) = ν)
    (hc : ∀ v : PrimeK K, ((p : ℕ) : 𝓞 K.K) ∈ v.asIdeal →
      count K.K v (spanSingleton (𝓞 K.K)⁰ (d : K.K))
        = count K.K v (spanSingleton (𝓞 K.K)⁰ (d' : K.K))) :
    dg p (basisA K 𝔞) d' ∈ orbitP K 𝔞 p x := by
  have hd := approx_ne_zero ν hν d hh hNd
  have hd' : (d' : K.K) ≠ 0 := fun h0 => hν (by rw [← hN', h0, relNorm_zero])
  obtain ⟨s, hs⟩ : ∃ s : K.K, s = (d' : K.K) / d := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := by rw [hs]; exact div_ne_zero hd' hd
  have hcs : ∀ v : PrimeK K, ((p : ℕ) : 𝓞 K.K) ∈ v.asIdeal →
      count K.K v (spanSingleton (𝓞 K.K)⁰ s) = 0 := by
    intro v hv
    have : spanSingleton (𝓞 K.K)⁰ s
        = spanSingleton (𝓞 K.K)⁰ (d' : K.K) * (spanSingleton (𝓞 K.K)⁰ (d : K.K))⁻¹ := by
      rw [hs, div_eq_mul_inv, map_mul, spanSingleton_inv]
    rw [this, count_mul K.K v (spanSingleton_ne_zero_iff.2 hd')
      (inv_ne_zero (spanSingleton_ne_zero_iff.2 hd)), count_inv, hc v hv]
    ring
  obtain ⟨m, α, hpm, hα⟩ := PFW.exists_nat_mul_mem K hp.out hs0 hcs
  have hαd : α • d = (m : ℤ) • d' := by
    apply Subtype.ext
    show (α : K.K) * (d : K.K) = ((m : ℤ) • d' : (𝔞 : Submodule (𝓞 K.K) K.K))
    rw [hα, hs]
    simp only [Submodule.coe_smul_of_tower, zsmul_eq_mul, Int.cast_natCast]
    field_simp
  have hu : IsUnit ((m : ℕ) : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 hpm
  obtain ⟨u, hu⟩ := hu
  obtain ⟨a, ha⟩ : ∃ a : RK K p, a = (↑u⁻¹ : ℤ_[p]) • dg p (basisK K) α := ⟨_, rfl⟩
  have had : actAK K 𝔞 p a (dg p (basisA K 𝔞) d) = dg p (basisA K 𝔞) d' := by
    rw [ha, actAK_smul_left, actAK_diag, hαd, dg_zsmul, smul_smul]
    have h1 : (↑u⁻¹ : ℤ_[p]) * (((m : ℤ)) : ℤ_[p]) = 1 := by
      rw [Int.cast_natCast, ← hu, Units.inv_mul]
    rw [h1, one_smul]
  have hby : actAK K 𝔞 p (mulK K p a (inclK K p g)) (actA K 𝔞 p h (dg p (basisA K 𝔞) d))
      = dg p (basisA K 𝔞) d' := by
    rw [actAK_mulK, actA_eq_actAK, ← actAK_mulK K 𝔞 p (inclK K p g), ← inclK_mulF, mulF_comm, hh,
      inclK_oneF, actAK_oneK, had]
  obtain ⟨x₁, m₁, B⟩ := exists_base K 𝔞 p h𝔞
  obtain ⟨j, hj⟩ := (isRegularP_iff K 𝔞 p _).1 (PFW.isRegularP_dg K 𝔞 p ν hν)
  have hNy : normHatP K 𝔞 p (actA K 𝔞 p h (dg p (basisA K 𝔞) d)) = dg p (basisN K 𝔞) ν :=
    (normHatP_of_mem_orbitP hy).trans hx
  have hbb := norm_one_of_normHatP B (pow_p_ne_zero p j) (by rw [hNy]; exact hj)
    (a := mulK K p a (inclK K p g))
    (by rw [hby, hNy]; exact (normHatP_spec K 𝔞 p).2 d' ν hN'.symm)
  exact orbitP_subset hy ⟨_, actAK_mem_U1P hbb, hby.symm⟩

end
end PFO
end PartIV
end ArithmeticRigidity
