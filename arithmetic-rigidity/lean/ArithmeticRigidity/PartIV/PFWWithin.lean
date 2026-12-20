/-
# Part IV, Proposition `nc:prop:F`, Steps 1-6 (first half): `PF.WithinPattern`

Paper: `hexagon/part4.tex`, Step 6, lines 2724-2743.

## Main result (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* **`withinPattern_of : HeckeThick K 𝔞 → XiAvgStep K 𝔞 → Unfold K 𝔞 → Approx K 𝔞 →
  PF.WithinPattern K 𝔞`**.

Proved here (the links between the statements of `PFWGroup.lean`):
* `exists_actAK`, `kapP_spec`, `kapInf_coe`: `κ(s)` for `s ∈ K^{1,(M)}` is multiplication by `s`
  (`s = α/m` with `m` prime to `p`; `a = m⁻¹α ∈ 𝒪_{K,p}`, `a τ(a) = 1`).
* **`fibPat_sum_eq`** (first display of Step 6): `∑_{d ∈ Φ^π_ν} H(d/R, d) =
  ∑_{o ∈ Φ^π_ν/U¹} h_{𝗑_π}(κ(d_o/d_π))` (the fibre is the disjoint union of its `U¹`-orbits, the
  action is free, `H(d_π s u /R, d_π s u) = h₀(κ(s)κ(u))`: `h0_kap_mul`).
* `continuous_h0`, `hasCompactSupport_h0` (`t ∈ F_ℝ^•`; the paper's remark at line 2747),
  **`integral_h0`**: `∫_{Γ⁺} H(wγ_∞, cγ_f) dγ⁺` is the integral of `H` against
  `σ_{∞,𝐍(w)} × ∏_{p ∣ M}(orbit measure of c_p)`, i.e. `I_π` (`haarG1_map`).
* **`approx_combine`**: the reduction from the continuous function `h_𝗑` to characters: from
  `nc:eq:approx` and `nc:eq:xiavg`, `|(1/N) ∑_o h_𝗑(o) - ∫ h_𝗑| ≤ ε/4 + |Ξ₀| C_H η + ε/4`.

## Hypotheses: see `PFWGroup.lean` ((L) `HeckeThick`; (P) `XiAvgStep`, `Unfold`, `Approx`).

## ISSUES

1. No error found in lines 2724-2743. The bound obtained is `3ε/4 ≤ ε` with
   `η = ε / (4(|Ξ₀| C_H + 1))`.
-/
import ArithmeticRigidity.PartIV.PFWGroup

open MeasureTheory NumberField NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors ENNReal NNReal

namespace ArithmeticRigidity
namespace PartIV
namespace PFW

open PartIII PF FibP FibM Loc PartII.Fibres HaarOne

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-! ## `κ` on `K^{1,(M)}` -/

/-- Multiplication by `s ∈ K¹`, a unit at the primes above `p`, on `𝔞_p` is the action of an
element of `𝒪_{K,p}` of norm one. -/
theorem exists_actAK (p : ℕ) [hp : Fact p.Prime] {s : K.K} (hs1 : relNorm K s = 1)
    (hcs : UnitAt (K := K) p s) :
    ∃ a : RK K p, mulK K p a (conjK K p a) = oneK K p ∧
      ∀ y y' : (𝔞 : Submodule (𝓞 K.K) K.K), (y' : K.K) = s * y →
        actAK K 𝔞 p a (dg p (basisA K 𝔞) y) = dg p (basisA K 𝔞) y' := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [relNorm_zero] at hs1
    exact zero_ne_one hs1
  obtain ⟨m, α, hpm, hα⟩ := exists_nat_mul_mem K hp.out hs0 hcs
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
  refine ⟨a, haa, fun y y' hy => ?_⟩
  have hαd : α • y = (m : ℤ) • y' := by
    apply Subtype.ext
    show (α : K.K) * (y : K.K) = ((m : ℤ) • y' : (𝔞 : Submodule (𝓞 K.K) K.K))
    rw [hα]
    simp only [Submodule.coe_smul_of_tower, zsmul_eq_mul, Int.cast_natCast, hy]
    ring
  rw [ha, actAK_smul_left, actAK_diag, hαd, dg_zsmul, smul_smul]
  have h1 : (↑u⁻¹ : ℤ_[p]) * (((m : ℤ)) : ℤ_[p]) = 1 := by
    rw [Int.cast_natCast, ← hu, Units.inv_mul]
  rw [h1, one_smul]

/-- The defining property of `κ_p(s)` for `s ∈ K¹`, a unit at the primes above `p`. -/
theorem kapP_spec (p : ℕ) [hp : Fact p.Prime] {s : K.K} (hs1 : relNorm K s = 1)
    (hcs : UnitAt (K := K) p s) (y y' : 𝔞) (hy : (y' : K.K) = s * y) :
    actGU K 𝔞 p (diagAP K 𝔞 p y) (kapP K 𝔞 p s) = diagAP K 𝔞 p y' := by
  have h : ∃ g : GU K 𝔞 p, ∀ y y' : 𝔞, (y' : K.K) = s * y →
      actGU K 𝔞 p (diagAP K 𝔞 p y) g = diagAP K 𝔞 p y' := by
    obtain ⟨a, haa, ha⟩ := exists_actAK (𝔞 := 𝔞) p hs1 hcs
    obtain ⟨g, hg⟩ := exists_GU (actAK_mem_U1P (𝔞 := 𝔞) haa)
    exact ⟨g, fun y y' hy => (hg _).trans (ha y y' hy)⟩
  unfold kapP
  rw [dite_eq_left h]
  exact h.choose_spec y y' hy

theorem kapInf_coe {s : K.K} (hs1 : relNorm K s = 1) :
    ((kapInf K s : G1 K) : mixedSpace K.K) = mixedEmbedding K.K s := by
  unfold kapInf
  rw [dite_eq_left hs1]

/-! ## The fibre sum over one pattern as a sum over orbits (Step 6, first display) -/

theorem divR_mul (R : (K.K →+* ℂ) → ℝ) (x y : mixedSpace K.K) :
    divR K R (x * y) = divR K R x * y := by
  unfold divR
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · show x.1 w * y.1 w / _ = x.1 w / _ * y.1 w
    ring
  · show x.2 w * y.2 w / _ = x.2 w / _ * y.2 w
    ring

theorem unit_mem_K1M (M : ℕ) {u : (𝓞 K.K)ˣ} (hu : u ∈ U1 K) :
    (((u : 𝓞 K.K)) : K.K) ∈ K1M K M := by
  refine ⟨(FibAlg.mem_U1_iff K u).1 hu, fun q _ v _ => ?_⟩
  have := PF.spanSingleton_unit_mul K u 1
  rw [mul_one] at this
  rw [this, map_one, FractionalIdeal.count_one]

theorem div_mem_K1M {M : ℕ} (hM : 1 ≤ M) {ν : K.F} (hν : ν ≠ 0) {d₀ d : K.K}
    (hd₀ : d₀ ∈ fibre K 𝔞 ν) (hd : d ∈ fibre K 𝔞 ν) (hpat : pat K M d = pat K M d₀) :
    d / d₀ ∈ K1M K M := by
  have hd₀0 : d₀ ≠ 0 := fun h => hν (by rw [← hd₀.2, h, relNorm_zero])
  have hd0 : d ≠ 0 := fun h => hν (by rw [← hd.2, h, relNorm_zero])
  refine ⟨(fibre_subset (𝔞 := 𝔞) hν hd₀ hd).1, fun q hq v hv => ?_⟩
  have hMv : ((M : ℕ) : 𝓞 K.K) ∈ v.asIdeal := (natCast_mem_iff K v M hM).2 ⟨q, hq, hv⟩
  have h1 := congrFun hpat v
  simp only [pat, hMv, ite_true] at h1
  have : FractionalIdeal.spanSingleton (𝓞 K.K)⁰ (d / d₀)
      = FractionalIdeal.spanSingleton (𝓞 K.K)⁰ d
        * (FractionalIdeal.spanSingleton (𝓞 K.K)⁰ d₀)⁻¹ := by
    rw [div_eq_mul_inv, map_mul, FractionalIdeal.spanSingleton_inv]
  rw [this, FractionalIdeal.count_mul K.K v (FractionalIdeal.spanSingleton_ne_zero_iff.2 hd0)
    (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.2 hd₀0)), FractionalIdeal.count_inv,
    h1]
  ring

/-- `h₀(κ(s) κ(u)) = H(d'/R, d')` for `d' = u s d₀`. -/
theorem h0_kap_mul {M : ℕ} (hM : 1 ≤ M) {H : G K 𝔞 → ℝ} (hlev : LevelFn K 𝔞 M H)
    (R : (K.K →+* ℂ) → ℝ) (d₀ : 𝔞) {s : K.K} (hs : s ∈ K1M K M) {u : (𝓞 K.K)ˣ} (hu : u ∈ U1 K)
    (d' : 𝔞) (hd' : (d' : K.K) = ((u : 𝓞 K.K) : K.K) * (s * (d₀ : K.K))) :
    h0 hM H (divR K R (mixedEmbedding K.K (d₀ : K.K)))
        (fun p => diagAP K 𝔞 (p : Nat.Primes) d₀)
        (kap K 𝔞 M hM s * kap K 𝔞 M hM (((u : 𝓞 K.K)) : K.K))
      = H (emb K 𝔞 R d') := by
  have hu' := unit_mem_K1M (K := K) M hu
  unfold h0 emb
  have h1 : divR K R (mixedEmbedding K.K (d₀ : K.K))
        * ((kap K 𝔞 M hM s * kap K 𝔞 M hM (((u : 𝓞 K.K)) : K.K)).1 : mixedSpace K.K)
      = divR K R (mixedEmbedding K.K (d' : K.K)) := by
    show _ * (((kapInf K s : G1 K) : mixedSpace K.K)
      * ((kapInf K (((u : 𝓞 K.K)) : K.K) : G1 K) : mixedSpace K.K)) = _
    rw [kapInf_coe hs.1, kapInf_coe hu'.1, ← divR_mul, ← map_mul, ← map_mul, hd']
    congr 2
    ring
  rw [h1]
  refine levelFn_congr hlev _ _ _ fun p hp => ?_
  have hpI : p ∈ primesDvd M hM := (mem_primesDvd hM p).2 hp
  have hud : ((u : 𝓞 K.K) : K.K) * (d₀ : K.K) ∈ 𝔞 := FibAlg.unit_mul_mem K 𝔞 u d₀.2
  show extI (primesDvd M hM) _ p = diagAP K 𝔞 p d'
  unfold extI
  rw [dite_eq_left hpI]
  show actGU K 𝔞 p (diagAP K 𝔞 p d₀) (kapP K 𝔞 p s * kapP K 𝔞 p (((u : 𝓞 K.K)) : K.K)) = _
  rw [actGU_mul, kapP_spec (p : ℕ) hu'.1 (hu'.2 p hp) d₀ ⟨_, hud⟩ rfl,
    kapP_spec (p : ℕ) hs.1 (hs.2 p hp) ⟨_, hud⟩ d' (by rw [hd']; ring)]

theorem orbRep_mem {o : Set K.K} (ho : o.Nonempty) : orbRep K o ∈ o := by
  unfold orbRep
  rw [dite_eq_left ho]
  exact ho.some_mem

theorem finite_orbSet (M : ℕ) (ν : K.F) (π : PrimeK K → ℤ) : (orbSet K 𝔞 M ν π).Finite :=
  (Geo.fibreFinite K 𝔞 ν).subset fun _ ⟨d, hd, _, ho⟩ => ⟨d, hd, ho⟩

/-- Properties of the representative of an orbit in `Φ^π_ν`. -/
theorem orbRep_spec {M : ℕ} {ν : K.F} {π : PrimeK K → ℤ} {o : Set K.K}
    (ho : o ∈ orbSet K 𝔞 M ν π) :
    orbRep K o ∈ fibre K 𝔞 ν ∧ pat K M (orbRep K o) = π ∧ o = orbitU1 K (orbRep K o) := by
  obtain ⟨d, hd, hπ, rfl⟩ := ho
  have hmem : orbRep K (orbitU1 K d) ∈ orbitU1 K d := orbRep_mem ⟨d, FibAlg.mem_orbitU1_self K d⟩
  refine ⟨FibAlg.orbitU1_subset_fibre K 𝔞 hd hmem, ?_, (FibAlg.orbitU1_eq_of_mem K hmem).symm⟩
  obtain ⟨u, -, hu⟩ := hmem
  rw [hu, pat_unit_mul, hπ]

/-- **Step 6, first display** (lines 2733-2737): the sum of `H(d/R, d)` over `Φ^π_ν` is the sum
of `h_{𝗑_π}(κ(d/d_π))` over the orbits of `U¹` in `Φ^π_ν`. -/
theorem fibPat_sum_eq {M : ℕ} (hM : 1 ≤ M) {H : G K 𝔞 → ℝ} (hlev : LevelFn K 𝔞 M H)
    (hsupp : SuppInBox K 𝔞 3 H) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) {ν : K.F}
    (hν : ν ≠ 0) (d₀ : 𝔞) (hd₀ : (d₀ : K.K) ∈ fibre K 𝔞 ν) :
    ∑ᶠ d ∈ fibPat K 𝔞 M ν (pat K M (d₀ : K.K)), H (emb K 𝔞 R d)
      = ∑ᶠ o ∈ orbSet K 𝔞 M ν (pat K M (d₀ : K.K)),
          hper hM H (divR K R (mixedEmbedding K.K (d₀ : K.K)))
            (fun p => diagAP K 𝔞 (p : Nat.Primes) d₀)
            (kap K 𝔞 M hM (orbRep K o / (d₀ : K.K))) := by
  set π := pat K M (d₀ : K.K) with hπ
  set f : 𝔞 → ℝ := fun d => H (emb K 𝔞 R d) with hf
  set Orb := orbSet K 𝔞 M ν π with hOrb
  have hd₀0 : (d₀ : K.K) ≠ 0 := fun h => hν (by rw [← hd₀.2, h, relNorm_zero])
  let T := fun (o : Set K.K) => {d : 𝔞 | (d : K.K) ∈ o}
  have hfinS : ∀ p : 𝔞 → Prop, ({d : 𝔞 | p d} ∩ Function.support f).Finite :=
    fun p => finite_support_fibre hR hsupp p
  -- the pattern class is the union of the orbits
  have hunion : fibPat K 𝔞 M ν π ∩ Function.support f
      = ⋃ o ∈ Orb, (T o ∩ Function.support f) := by
    ext d
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨⟨hd, hp⟩, hs⟩
      exact ⟨orbitU1 K (d : K.K), ⟨d, hd, hp, rfl⟩, FibAlg.mem_orbitU1_self K _, hs⟩
    · rintro ⟨o, ⟨r, hr, hrπ, rfl⟩, hdo, hs⟩
      refine ⟨⟨FibAlg.orbitU1_subset_fibre K 𝔞 hr hdo, ?_⟩, hs⟩
      obtain ⟨u, -, hu⟩ := hdo
      rw [hu, pat_unit_mul, hrπ]
  have hdisj : Orb.PairwiseDisjoint fun o => T o ∩ Function.support f := by
    rintro o ⟨r, -, -, rfl⟩ o' ⟨r', -, -, rfl⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro d ⟨hd, -⟩ ⟨hd', -⟩
    exact hne ((FibAlg.orbitU1_eq_of_mem K hd).symm.trans (FibAlg.orbitU1_eq_of_mem K hd'))
  rw [← finsum_mem_inter_support, hunion,
    finsum_mem_biUnion hdisj (finite_orbSet M ν π) fun o _ => hfinS fun d => d ∈ T o]
  refine finsum_mem_congr rfl fun o ho => ?_
  rw [finsum_mem_inter_support]
  obtain ⟨hrf, hrπ, hro⟩ := orbRep_spec ho
  set r := orbRep K o with hr
  have hs : r / (d₀ : K.K) ∈ K1M K M := div_mem_K1M hM hν hd₀ hrf hrπ
  have hr𝔞 : ∀ u : U1 K, (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * r ∈ 𝔞 :=
    fun u => FibAlg.unit_mul_mem K 𝔞 u hrf.1
  let g : U1 K → 𝔞 := fun u => ⟨_, hr𝔞 u⟩
  have hr0 : r ≠ 0 := fun h => hν (by rw [← hrf.2, h, relNorm_zero])
  have hg : Function.Injective g := by
    intro u u' h
    have h1 : (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * r = (((u' : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * r :=
      congrArg Subtype.val h
    exact Subtype.ext (Units.ext (RingOfIntegers.ext (mul_right_cancel₀ hr0 h1)))
  have hT : T o = Set.range g := by
    ext d
    constructor
    · intro hd
      rw [hro] at hd
      obtain ⟨u, hu, hd⟩ := hd
      exact ⟨⟨u, hu⟩, Subtype.ext hd.symm⟩
    · rintro ⟨u, rfl⟩
      show (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * r ∈ o
      rw [hro]
      exact ⟨u, u.2, rfl⟩
  rw [hT, finsum_mem_range hg]
  unfold hper
  refine finsum_congr fun u => ?_
  refine (h0_kap_mul hM hlev R d₀ hs u.2 (g u) ?_).symm
  show (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * r = _
  rw [div_mul_cancel₀ _ hd₀0]

/-! ## The function `h₀` and its integral (Step 6, `I_π`) -/

theorem haarG1_map : (haarG1 K).map Subtype.val = haarOne K := by
  have me : MeasurableEmbedding (Subtype.val : G1 K → mixedSpace K.K) :=
    MeasurableEmbedding.subtypeVal isClosed_K1R.measurableSet
  unfold haarG1
  rw [me.map_comap, Subtype.range_coe]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  have h := (isHaarOne_haarOne K).1
  exact mem_ae_iff.2 h

instance instFMOCHaarG1 : IsFiniteMeasureOnCompacts (haarG1 K) := ⟨fun C hC => by
  have me : MeasurableEmbedding (Subtype.val : G1 K → mixedSpace K.K) :=
    MeasurableEmbedding.subtypeVal isClosed_K1R.measurableSet
  unfold haarG1
  rw [me.comap_apply]
  exact (isHaarOne_haarOne K).2.2.1 _ (hC.image continuous_subtypeVal)⟩

instance instSigmaFiniteHaarG1 : SigmaFinite (haarG1 K) := inferInstance

theorem continuous_h0 {M : ℕ} (hM : 1 ≤ M) {H : G K 𝔞 → ℝ} (hc : Continuous H)
    (w : mixedSpace K.K) (c : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)) :
    Continuous (h0 hM H w c) := by
  unfold h0
  refine hc.comp (Continuous.prodMk
    (continuous_const.mul (continuous_subtypeVal.comp continuous_fst))
    ((continuous_extI _).comp (continuous_pi fun p =>
      (continuous_actGU K 𝔞 (p : Nat.Primes) (c p)).comp
        ((continuous_apply p).comp continuous_snd))))

theorem hasCompactSupport_h0 {M : ℕ} (hM : 1 ≤ M) {H : G K 𝔞 → ℝ} (hs : SuppInBox K 𝔞 3 H)
    {w : mixedSpace K.K} (hw : normInf K w ∈ FRbullet K)
    (c : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)) :
    HasCompactSupport (h0 hM H w c) := by
  by_cases hex : ∃ γ₀ : G1 K, w * γ₀.1 ∈ boxC K 3
  swap
  · refine HasCompactSupport.intro isCompact_empty fun γ _ => ?_
    exact hs _ fun h => hex ⟨γ.1, h⟩
  obtain ⟨γ₀, hγ₀⟩ := hex
  set t := normInf K w with ht
  set B : ℝ := 1 + ∑ ρ : InfinitePlace K.F, (3 : ℝ) ^ 2 / normAtPlace ρ t with hB
  have hnn : ∀ ρ : InfinitePlace K.F, 0 ≤ (3 : ℝ) ^ 2 / normAtPlace ρ t := fun ρ =>
    div_nonneg (sq_nonneg _) (normAtPlace_nonneg _ _)
  have hB1 : 1 ≤ B := by
    rw [hB]; linarith [Finset.sum_nonneg fun ρ (_ : ρ ∈ Finset.univ) => hnn ρ]
  have hBρ : ∀ ρ : InfinitePlace K.F, ¬ IsEuclidean K ρ → (3 : ℝ) ^ 2 ≤ B * normAtPlace ρ t := by
    intro ρ hρ
    have hT : 0 < normAtPlace ρ t :=
      lt_of_le_of_ne (normAtPlace_nonneg _ _) (Ne.symm (hw.2 ρ hρ))
    have h1 : (3 : ℝ) ^ 2 / normAtPlace ρ t ≤ B := by
      have := Finset.single_le_sum (fun ρ (_ : ρ ∈ Finset.univ) => hnn ρ) (Finset.mem_univ ρ)
      rw [hB]; linarith
    calc (3 : ℝ) ^ 2 = (3 : ℝ) ^ 2 / normAtPlace ρ t * normAtPlace ρ t := by field_simp
      _ ≤ B * normAtPlace ρ t := mul_le_mul_of_nonneg_right h1 hT.le
  have hC0 : IsCompact (Subtype.val ⁻¹' K1Rbox K B : Set (G1 K)) :=
    isClosedEmbedding_val.isCompact_preimage (isCompact_K1Rbox B)
  have hC : IsCompact ((Homeomorph.mulLeft γ₀⁻¹) ⁻¹' (Subtype.val ⁻¹' K1Rbox K B : Set (G1 K))) :=
    (Homeomorph.isCompact_preimage _).2 hC0
  refine HasCompactSupport.intro (hC.prod isCompact_univ) fun γ hγ => ?_
  refine hs _ fun hbox => hγ ⟨?_, trivial⟩
  exact mem_K1Rbox_of hw γ.1.2 γ₀.2 hbox hγ₀ hB1 hBρ

/-- **`I_π`** (Step 6): `∫_{Γ⁺} H(w γ_∞, c γ_f) dγ⁺` is the integral of `H` against
`σ_{∞,𝐍(w)}` times the orbit measures of the `c_p`. -/
theorem integral_h0 {M : ℕ} (hM : 1 ≤ M) {H : G K 𝔞 → ℝ} (hc : Continuous H)
    {w : mixedSpace K.K} (hw : normInf K w ∈ FRbullet K)
    (c : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)) :
    ∫ γ, h0 hM H w c γ ∂(gamPlus K 𝔞 M hM) = Iorb M hM H (normInf K w) c := by
  have hm1 : Measurable fun γ₁ : G1 K => w * γ₁.1 :=
    (measurable_mulLeft K w).comp measurable_subtypeVal
  have hm2 : ∀ p : primesDvd M hM, Measurable (actGU K 𝔞 (p : Nat.Primes) (c p)) :=
    fun p => (continuous_actGU K 𝔞 (p : Nat.Primes) (c p)).measurable
  have e1 : sigmaInf K (normInf K w) = (haarG1 K).map fun γ₁ : G1 K => w * γ₁.1 := by
    rw [sigmaInf_eq' K hw rfl, ← haarG1_map, Measure.map_map (measurable_mulLeft K w)
      measurable_subtypeVal]
    rfl
  have e2 : (Measure.pi fun p : primesDvd M hM => orbitHaar K 𝔞 (p : Nat.Primes) (c p))
      = (Measure.pi fun p : primesDvd M hM => haarGU K 𝔞 (p : Nat.Primes)).map
        fun (g : ∀ p : primesDvd M hM, GU K 𝔞 (p : Nat.Primes)) (p : primesDvd M hM) =>
          actGU K 𝔞 (p : Nat.Primes) (c p) (g p) := by
    rw [Measure.pi_map_pi (fun p => (hm2 p).aemeasurable)]
    rfl
  have hm3 : Measurable fun (g : ∀ p : primesDvd M hM, GU K 𝔞 (p : Nat.Primes))
      (p : primesDvd M hM) => actGU K 𝔞 (p : Nat.Primes) (c p) (g p) :=
    measurable_pi_iff.2 fun p => (hm2 p).comp (measurable_pi_apply p)
  unfold Iorb gamPlus
  rw [e1, e2, Measure.map_prod_map _ _ hm1 hm3, integral_map]
  · rfl
  · exact (hm1.prodMap hm3).aemeasurable
  · exact (hc.measurable.comp (measurable_fst.prodMk
      ((continuous_extI _).measurable.comp measurable_snd))).aestronglyMeasurable

/-! ## The comparison with Haar measure (Step 6), abstractly -/

/-- From `‖a - q‖_∞ ≤ ε/4` with `q = ∑_ξ c_ξ ξ`, `|c_ξ| ≤ C_H`, `|c_1 - I| ≤ ε/4`, and the
bounds `|∑_o ξ(o)| ≤ η N` for `ξ ≠ 1`: `|(1/N) ∑_o a(o) - I| ≤ ε`. -/
theorem approx_combine {ι X : Type*} [DecidableEq X] (Of : Finset ι) (hne : Of.Nonempty)
    (Ξ₀ : Finset X) (one : X) (h1 : one ∈ Ξ₀) (a : ι → ℝ) (ch : X → ι → ℂ) (coef : X → ℂ)
    (I : ℝ) {ε η CH : ℝ} (hε : 0 ≤ ε) (hone : ∀ o, ch one o = 1)
    (hq : ∀ o ∈ Of, ‖(a o : ℂ) - ∑ ξ ∈ Ξ₀, coef ξ * ch ξ o‖ ≤ ε / 4)
    (hcoef : ∀ ξ ∈ Ξ₀, ‖coef ξ‖ ≤ CH) (hCH : 0 ≤ CH) (hc1 : ‖coef one - (I : ℂ)‖ ≤ ε / 4)
    (hxi : ∀ ξ ∈ Ξ₀, ξ ≠ one → ‖∑ o ∈ Of, ch ξ o‖ ≤ η * Of.card) (hη0 : 0 ≤ η)
    (hη : Ξ₀.card * CH * η ≤ ε / 4) :
    |(∑ o ∈ Of, a o) / Of.card - I| ≤ ε := by
  set N : ℝ := (Of.card : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast hne.card_pos
  set S : ℂ := ∑ o ∈ Of, (a o : ℂ) with hS
  have hdecomp : S - (N : ℂ) * coef one
      = ∑ o ∈ Of, ((a o : ℂ) - ∑ ξ ∈ Ξ₀, coef ξ * ch ξ o)
        + ∑ ξ ∈ Ξ₀.erase one, coef ξ * ∑ o ∈ Of, ch ξ o := by
    have e1 : ∑ o ∈ Of, ∑ ξ ∈ Ξ₀, coef ξ * ch ξ o = ∑ ξ ∈ Ξ₀, coef ξ * ∑ o ∈ Of, ch ξ o := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ξ _ => (Finset.mul_sum _ _ _).symm
    have e2 : ∑ o ∈ Of, ch one o = (N : ℂ) := by
      rw [Finset.sum_congr rfl fun o _ => hone o, Finset.sum_const, nsmul_eq_mul, mul_one, hN]
      push_cast; rfl
    rw [Finset.sum_sub_distrib, e1, ← Finset.add_sum_erase Ξ₀ _ h1, e2, hS]
    ring
  have hb1 : ‖∑ o ∈ Of, ((a o : ℂ) - ∑ ξ ∈ Ξ₀, coef ξ * ch ξ o)‖ ≤ N * (ε / 4) := by
    calc _ ≤ ∑ o ∈ Of, ‖(a o : ℂ) - ∑ ξ ∈ Ξ₀, coef ξ * ch ξ o‖ := norm_sum_le _ _
      _ ≤ ∑ _o ∈ Of, ε / 4 := Finset.sum_le_sum hq
      _ = N * (ε / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hb2 : ‖∑ ξ ∈ Ξ₀.erase one, coef ξ * ∑ o ∈ Of, ch ξ o‖ ≤ Ξ₀.card * CH * η * N := by
    calc _ ≤ ∑ ξ ∈ Ξ₀.erase one, ‖coef ξ * ∑ o ∈ Of, ch ξ o‖ := norm_sum_le _ _
      _ ≤ ∑ _ξ ∈ Ξ₀.erase one, CH * (η * N) := by
          refine Finset.sum_le_sum fun ξ hξ => ?_
          rw [norm_mul]
          exact mul_le_mul (hcoef ξ (Finset.mem_of_mem_erase hξ))
            (hxi ξ (Finset.mem_of_mem_erase hξ) (Finset.ne_of_mem_erase hξ)) (norm_nonneg _) hCH
      _ = (Ξ₀.erase one).card * (CH * (η * N)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Ξ₀.card * (CH * (η * N)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
      _ = Ξ₀.card * CH * η * N := by ring
  have hb : ‖S - (N : ℂ) * coef one‖ ≤ N * (ε / 4) + Ξ₀.card * CH * η * N := by
    rw [hdecomp]
    exact (norm_add_le _ _).trans (add_le_add hb1 hb2)
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hb' : ‖S / (N : ℂ) - coef one‖ ≤ ε / 4 + Ξ₀.card * CH * η := by
    have : S / (N : ℂ) - coef one = (S - (N : ℂ) * coef one) / (N : ℂ) := by
      field_simp
    rw [this, norm_div, Complex.norm_real, Real.norm_of_nonneg hN0.le, div_le_iff₀ hN0]
    calc _ ≤ N * (ε / 4) + Ξ₀.card * CH * η * N := hb
      _ = (ε / 4 + Ξ₀.card * CH * η) * N := by ring
  have hreal : (((∑ o ∈ Of, a o) / N - I : ℝ) : ℂ) = (S / (N : ℂ) - coef one) + (coef one - I) := by
    rw [hS]; push_cast; ring
  have habs : |(∑ o ∈ Of, a o) / N - I| = ‖(((∑ o ∈ Of, a o) / N - I : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs, hreal]
  calc _ ≤ ‖S / (N : ℂ) - coef one‖ + ‖coef one - (I : ℂ)‖ := norm_add_le _ _
    _ ≤ (ε / 4 + Ξ₀.card * CH * η) + ε / 4 := add_le_add hb' hc1
    _ ≤ ε := by linarith

variable (K 𝔞)

/-- **Steps 1, 3, 4, 5 and the first half of Step 6** of the proof of Proposition `nc:prop:F`:
`WithinPattern` from Hecke's theorem (`nc:eq:Ppsi`), `nc:eq:xiavg`, `nc:eq:unfold` and
`nc:eq:approx`. Proved here: the first display of Step 6 (`fibPat_sum_eq`), the comparison
(`approx_combine`), and the identification of `∫_{Γ⁺} h₀ dγ⁺` with `I_π` (`integral_h0`). -/
theorem withinPattern_of (hHecke : HeckeThick K 𝔞) (hX : XiAvgStep K 𝔞) (hU : Unfold K 𝔞)
    (hA : Approx K 𝔞) : WithinPattern K 𝔞 := by
  intro M H ε η₀ hM hc hlev hs hε hη₀ hη₁
  obtain ⟨Ξ₀, CH, h1Ξ, hCH, happ⟩ := hA M hM H ε η₀ hc hlev hs hε hη₀ hη₁
  set η : ℝ := ε / (4 * (Ξ₀.card * CH + 1)) with hη
  have hden : 0 < 4 * ((Ξ₀.card : ℝ) * CH + 1) := by positivity
  have hηpos : 0 < η := div_pos hε hden
  have hηle : (Ξ₀.card : ℝ) * CH * η ≤ ε / 4 := by
    rw [hη]
    have h1 : (Ξ₀.card : ℝ) * CH / ((Ξ₀.card : ℝ) * CH + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc (Ξ₀.card : ℝ) * CH * (ε / (4 * ((Ξ₀.card : ℝ) * CH + 1)))
        = ε / 4 * ((Ξ₀.card : ℝ) * CH / ((Ξ₀.card : ℝ) * CH + 1)) := by field_simp
      _ ≤ ε / 4 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε / 4 := mul_one _
  obtain ⟨Ps, k₁, hthick, hxi⟩ := hX hHecke M hM Ξ₀ η hηpos
  refine ⟨Ps, k₁, hthick, ?_⟩
  intro R ν hR hν htyp ht d₀ hd₀
  have hν0 : (ν : K.F) ≠ 0 := by
    obtain ⟨y, -, hy0, hy⟩ := hν
    rw [← hy]
    exact fun h => hy0 ((relNorm_eq_zero K).1 h)
  set π := pat K M (d₀ : K.K) with hπ
  set w := divR K R (mixedEmbedding K.K (d₀ : K.K)) with hw
  set c : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes) :=
    fun p => diagAP K 𝔞 (p : Nat.Primes) d₀ with hcdef
  have hNw : normInf K w = typeAt K R (ν : K.F) := by
    rw [hw, ← typeAt_relNorm K hR, hd₀.2]
  have hwbox : normInf K w ∈ typeBoxAway K 9 η₀ := by rw [hNw]; exact ht
  have hwb : normInf K w ∈ FRbullet K := ⟨hwbox.1.2, fun ρ hρ h0 => by
    have := hwbox.2 ρ hρ
    rw [h0] at this
    linarith⟩
  obtain ⟨coef, hq, hcoef, hc1⟩ := happ w c hwbox
  have hI : orbitInt K 𝔞 H R d₀ = intNc K 𝔞 M hM (hper hM H w c) := by
    rw [orbitInt_eq hM hc hlev, hd₀.2, ← hNw, ← integral_h0 hM hc hwb c]
    exact (hU M hM _ (continuous_h0 hM hc w c) (hasCompactSupport_h0 hM hs hwb c)).symm
  have hfin := finite_orbSet (𝔞 := 𝔞) M (ν : K.F) π
  have hN : nOrb K 𝔞 M (ν : K.F) π = hfin.toFinset.card := Set.ncard_eq_toFinset_card _ hfin
  have hne : hfin.toFinset.Nonempty :=
    ⟨orbitU1 K (d₀ : K.K), hfin.mem_toFinset.2 ⟨_, hd₀, rfl, rfl⟩⟩
  rw [fibPat_sum_eq hM hlev hs hR hν0 d₀ hd₀, hI, finsum_mem_eq_finite_toFinset_sum _ hfin, hN]
  refine approx_combine hfin.toFinset hne Ξ₀ (ncOne K 𝔞 M hM) h1Ξ _
    (fun (ξ : NcChar K 𝔞 M hM) (o : Set K.K) =>
      ((ξ.1 (kap K 𝔞 M hM (orbRep K o / (d₀ : K.K))) : Circle) : ℂ))
    coef _ hε.le (fun o => ?_) (fun o _ => hq _) hcoef hCH hc1 (fun ξ hξ hξ1 => ?_) hηpos.le hηle
  · show (((ncOne K 𝔞 M hM).1 _ : Circle) : ℂ) = 1
    simp [ncOne]
  · have := hxi ν hν htyp d₀ hd₀ ξ hξ hξ1
    rwa [finsum_mem_eq_finite_toFinset_sum _ hfin, hN] at this

end
end PFW
end PartIV
end ArithmeticRigidity
