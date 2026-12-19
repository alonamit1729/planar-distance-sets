import ArithmeticRigidity.PartII.MainProof
import ArithmeticRigidity.PartII.FibresProofs
import ArithmeticRigidity.PartII.LocalGlobalAnalytic

/-!
# Part II: assembly of the Main Theorem for `ℤ[i]`

`mainTheoremGauss_assembled :
   TheoremE → PropositionF → ReductionLemma → Classical.LandauTheorem → Classical.PracharTheorem →
   BrunnMinkowskiPlane → MainTheoremGauss`

This file proves the three bridging statements of `FibresProofs.lean` and feeds them into
`MainProof.mainTheoremGauss_of_sections`. No `sorry`, no `axiom`.

| bridge | proved here as | from |
|---|---|---|
| `RegVar` (`𝒩(tX) ∼ t𝒩(X)`) | `regVar_of_landau` | `landau_scale` |
| `ClassCount` (`ds:thm:LG`(c) in the adelic model) | `classCount_of` | `Modulus.thm_LG_c_of` (Prachar, Landau) |
| `NormKneserLevel`, and the stronger `NormKneserCompact` | `normKneserLevel_of_BM`, `normKneserCompact_of_BM` | `thm_NK` (Section 3), Brunn–Minkowski |

## The link between the adelic and the level-by-level measures

* `nuP_cls`: `ν_p(s + p^k ℤ_p) = locDens (gaussFactor p) k s`, for `ν_p = nuP p` of `Fibres.lean`
  (normalised Haar measure on `N(𝒪_p)`) and the local density of `LocalDensity.lean`. Proof:
  `N(𝒪_p) ∩ (s + p^k ℤ_p)` is the decreasing intersection of the unions of the norm classes modulo
  `p^{k+j}` above `s` (`iInter_cyl_normsAbove`; at a split prime every `p`-adic integer is a norm,
  at the other primes `N(𝒪_p)` is closed), a class modulo `p^K` has Haar measure `p^{-K}`
  (`haarZp_cls`), and `locDens_tendsto`. In particular `Haar(N(𝒪_p)) = λ(N(Λ))`, the constant
  `LocalFactor.density` (`haarZp_range_Np`).
* `nuHat_classZ`: `ν(c + mẐ) = Modulus.nuClass c`; `nuHat_tauZ_fibre`: `ν` of a class of
  `∏ ℤ/p_i^{k_i}` is `∏ locDens`. No normalisation mismatch was found between `nuHat` and
  `nuNorm`/`nuClass`, or between `typeMeasure` and the weights of `NormKneser.lean`.

## The norm Kneser inequality in the adelic model

`thm_NKinf` of `NormKneser.lean` bounds `(4/π) m(X)` by an infimum over the levels `k + j` of sums
in which every class modulo `p^{k+j}` has the weight `1/(λ(N(Λ)) p^{k+j})`, which is an upper
bound for its `ν`-measure, not its `ν`-measure. To compare with `typeMeasure` directly, the
archimedean step (`thm_NKinf_level_of_BM`, the `NormFactor.layerCake` induction) is applied here
to the norm factor `trueFactor` in which a class has its true `ν`-measure `∏ locDens`; its
one-set inequality (`trueFactor_oneSet`) follows from `thm_NK` and `nuNorm_normClass`
(`nuNorm_le_sum`). This gives, for every compact `K ⊂ G` and every `m ≥ 1` (`level_ineq`),

`(4/π) m(K) ≤ (Leb × ν)(𝐍(K - K) + {0} × mẐ)`,

and `𝐍(K - K) + {0} × M_jẐ` decreases to the compact set `𝐍(K - K)` (`normKneserCompact_of_BM`).
The invariance of `K` under `MÔ` is not needed: the statement proved is `NormKneserCompact`, and
`NormKneserLevel` is a special case. Only `Haar(MÔ) ≤ M⁻²` of `MainProofCounting.lean` is used.

## ISSUES

1. `NormKneser.thm_NKinf_level`, `thm_NKinf` depend on the `sorry` in `lem_Linf`
   (`BrunnMinkowskiPlane`); `thm_NKinf_level_of_BM` is the same proof with the hypothesis explicit.
2. The assembled theorem does not need `HeckeMertensRayClasses`, `HalberstamRichertLemma` or
   `LatticePointsInClasses`: part (c) of the local-global theorem needs only Prachar and Landau,
   and Section 7 uses the local-global theorem only through Lemma T. (Hecke and
   Halberstam–Richert enter the paper through Theorem E and Proposition F, which are hypotheses.)
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ArithmeticRigidity.PartII.Assembly

open ArithmeticRigidity.PartII.Fibres ArithmeticRigidity.PartII.FibreSums
open ArithmeticRigidity.PartII.MainProof ArithmeticRigidity.PartII.LocalGlobal
open ArithmeticRigidity.PartII.NormKneser

noncomputable section

/-! ## Bridge 1: `RegVar` from Landau's theorem -/

/-- `𝒩(tX) ∼ t 𝒩(X)` (`ds:eq:Nbounds`), from Landau's theorem. -/
theorem regVar_of_landau (hL : Classical.LandauTheorem) : RegVar :=
  fun _ ht => landau_scale hL ht

/-- The Main Theorem for `ℤ[i]`, with the two remaining bridges as hypotheses. -/
theorem mainTheoremGauss_of_bridges (hE : TheoremE) (hF : PropositionF) (hred : ReductionLemma)
    (hL : Classical.LandauTheorem) (hCC : ClassCount) (hNK : NormKneserLevel) :
    MainTheoremGauss :=
  mainTheoremGauss_of_sections hE hF (propositionN_of_normKneserLevel hNK)
    (lemmaT_of hCC (regVar_of_landau hL)) fibrePropsB_proof fibrePropsC_proof hred hL

/-! ## Bridge 2: `ClassCount` from the local-global theorem, part (c)

### The local measure `ν_p` of a residue class is the local density -/

section Local

variable (p : ℕ) [hp : Fact p.Prime]

/-- The residue class `a` modulo `p^K` in `ℤ_p`. -/
def cls (K : ℕ) (a : ZMod (p ^ K)) : Set ℤ_[p] := {x | PadicInt.toZModPow K x = a}

/-- The union of the residue classes in `S`. -/
def cyl (K : ℕ) (S : Finset (ZMod (p ^ K))) : Set ℤ_[p] := {x | PadicInt.toZModPow K x ∈ S}

theorem measurableSet_cls (K : ℕ) (a : ZMod (p ^ K)) : MeasurableSet (cls p K a) :=
  (isOpen_toZModPow_fibre K a).measurableSet

theorem haarZp_univ : haarZp p Set.univ = 1 := by
  unfold haarZp
  exact Measure.addHaarMeasure_self

theorem haarZp_cls_eq (K : ℕ) (a : ZMod (p ^ K)) : haarZp p (cls p K a) = haarZp p (cls p K 0) := by
  have : cls p K a = (fun x : ℤ_[p] => x + (((-a).val : ℕ) : ℤ_[p])) ⁻¹' cls p K 0 := by
    have hb : PadicInt.toZModPow K (((-a).val : ℕ) : ℤ_[p]) = -a := by
      rw [map_natCast, ZMod.natCast_zmod_val]
    ext x
    simp only [cls, Set.mem_ofPred_eq, Set.mem_preimage, map_add, hb]
    constructor
    · rintro rfl; ring
    · intro h; linear_combination h
  rw [this, measure_preimage_add_right]

theorem haarZp_cls (K : ℕ) (a : ZMod (p ^ K)) : haarZp p (cls p K a) = ((p : ℝ≥0∞) ^ K)⁻¹ := by
  have h := sum_measure_preimage_singleton (μ := haarZp p) (Finset.univ : Finset (ZMod (p ^ K)))
    (f := fun x : ℤ_[p] => PadicInt.toZModPow K x) (fun y _ => measurableSet_cls p K y)
  have h1 : ∀ b : ZMod (p ^ K), haarZp p ((fun x : ℤ_[p] => PadicInt.toZModPow K x) ⁻¹' {b})
      = haarZp p (cls p K 0) := fun b => haarZp_cls_eq p K b
  simp only [h1, Finset.sum_const, Finset.card_univ, ZMod.card, Finset.coe_univ, Set.preimage_univ,
    haarZp_univ, nsmul_eq_mul] at h
  rw [haarZp_cls_eq]
  refine ENNReal.eq_inv_of_mul_eq_one_left ?_
  rw [mul_comm]; exact_mod_cast h

theorem cyl_eq (K : ℕ) (S : Finset (ZMod (p ^ K))) :
    cyl p K S = (fun x : ℤ_[p] => PadicInt.toZModPow K x) ⁻¹' (S : Set (ZMod (p ^ K))) := rfl

theorem haarZp_cyl (K : ℕ) (S : Finset (ZMod (p ^ K))) :
    haarZp p (cyl p K S) = S.card * ((p : ℝ≥0∞) ^ K)⁻¹ := by
  rw [cyl_eq, ← sum_measure_preimage_singleton (μ := haarZp p) S (fun y _ => measurableSet_cls p K y)]
  have h1 : ∀ b : ZMod (p ^ K), haarZp p ((fun x : ℤ_[p] => PadicInt.toZModPow K x) ⁻¹' {b})
      = ((p : ℝ≥0∞) ^ K)⁻¹ := fun b => haarZp_cls p K b
  simp only [h1, Finset.sum_const, nsmul_eq_mul]

theorem measurableSet_cyl (K : ℕ) (S : Finset (ZMod (p ^ K))) : MeasurableSet (cyl p K S) := by
  have : cyl p K S = ⋃ a ∈ S, cls p K a := by ext x; simp [cyl, cls]
  rw [this]
  exact Finset.measurableSet_biUnion S fun a _ => measurableSet_cls p K a

/-- A norm of `𝒪_p` is a norm at every level. -/
theorem exists_norm_eq (K : ℕ) (y : Op p) :
    ∃ z, (gaussFactor p).norm K z = PadicInt.toZModPow K (Np y) := by
  by_cases h : p % 4 = 1
  · have hk : (gaussFactor p).kind = .split := by simp [gaussKind, h]
    exact (gaussFactor p).lem_local_a_split hk K _
  · exact ⟨(PadicInt.toZModPow K y.1, PadicInt.toZModPow K y.2), by
      rw [gauss_norm_nonsplit p h]; simp [Np]⟩

/-- At a non-split prime a norm at level `K` is the reduction of a norm of `𝒪_p`. -/
theorem exists_Np_eq (h : p % 4 ≠ 1) (K : ℕ) (z : ZMod (p ^ K) × ZMod (p ^ K)) :
    ∃ y : Op p, PadicInt.toZModPow K (Np y) = (gaussFactor p).norm K z :=
  ⟨(((z.1.val : ℕ) : ℤ_[p]), ((z.2.val : ℕ) : ℤ_[p])), by
    rw [gauss_norm_nonsplit p h]; simp [Np]⟩

/-- At a split prime every `p`-adic integer is a norm. -/
theorem range_Np_split (h : p % 4 = 1) (x : ℤ_[p]) : x ∈ Set.range (Np (p := p)) := by
  obtain ⟨ι, hι⟩ := exists_sqrt_neg_one p h
  have h2 : IsUnit (((2 : ℕ) : ℤ_[p])) := by
    refine natCast_isUnit_of_not_dvd p fun h2 => ?_
    have := Nat.le_of_dvd (by norm_num) h2
    have := hp.out.two_le
    have : p = 2 := by omega
    omega
  obtain ⟨u, hu⟩ := h2.exists_right_inv
  push_cast at hu
  refine ⟨((x + 1) * u, ι * (x - 1) * u), ?_⟩
  unfold Np
  linear_combination (x * (2 * u + 1) ) * hu + ((x - 1) ^ 2 * u ^ 2) * hι

theorem isClosed_range_Np : IsClosed (Set.range (Np (p := p))) :=
  (isCompact_range continuous_Np).isClosed

/-- `x` is a norm modulo `p^K`. -/
def NormMod (K : ℕ) (x : ℤ_[p]) : Prop :=
  ∃ y : Op p, PadicInt.toZModPow K (Np y) = PadicInt.toZModPow K x

theorem normMod_iff (K : ℕ) (x : ℤ_[p]) :
    NormMod p K x ↔ ∃ z, (gaussFactor p).norm K z = PadicInt.toZModPow K x := by
  constructor
  · rintro ⟨y, hy⟩
    rw [← hy]; exact exists_norm_eq p K y
  · rintro ⟨z, hz⟩
    by_cases h : p % 4 = 1
    · obtain ⟨y, rfl⟩ := range_Np_split p h x
      exact ⟨y, rfl⟩
    · obtain ⟨y, hy⟩ := exists_Np_eq p h K z
      exact ⟨y, hy.trans hz⟩

theorem NormMod.mono {K K' : ℕ} (h : K ≤ K') {x : ℤ_[p]} (hx : NormMod p K' x) : NormMod p K x := by
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, Modulus.toZModPow_eq_mono h _ _ hy⟩

theorem mem_range_Np_of_normMod {x : ℤ_[p]} (h : ∀ K, NormMod p K x) :
    x ∈ Set.range (Np (p := p)) := by
  rw [← (isClosed_range_Np p).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  obtain ⟨y, hy⟩ := h n
  refine ⟨Np y, ⟨y, rfl⟩, lt_of_le_of_lt ?_ hn⟩
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, hy, sub_self]

theorem mem_cyl_normsAbove (k j : ℕ) (s : ZMod (p ^ k)) (x : ℤ_[p]) :
    x ∈ cyl p (k + j) (normsAbove (gaussFactor p) k j s)
      ↔ NormMod p (k + j) x ∧ x ∈ cls p k s := by
  rw [normMod_iff]
  simp only [cyl, normsAbove, cls, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and]
  have : ZMod.castHom (pow_dvd_pow p (Nat.le_add_right k j)) (ZMod (p ^ k))
      (PadicInt.toZModPow (k + j) x) = PadicInt.toZModPow k x := by
    rw [← PadicInt.zmod_cast_comp_toZModPow _ _ (Nat.le_add_right k j)]; rfl
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← this]; exact h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h2]; exact this⟩

theorem iInter_cyl_normsAbove (k : ℕ) (s : ZMod (p ^ k)) :
    ⋂ j, cyl p (k + j) (normsAbove (gaussFactor p) k j s)
      = Set.range (Np (p := p)) ∩ cls p k s := by
  ext x
  simp only [Set.mem_iInter, mem_cyl_normsAbove, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨mem_range_Np_of_normMod p fun K => (h K).1.mono p (Nat.le_add_left K k), (h 0).2⟩
  · rintro ⟨⟨y, rfl⟩, h2⟩ j
    exact ⟨⟨y, rfl⟩, h2⟩

/-- `Haar(N(𝒪_p) ∩ (s + p^k ℤ_p)) = λ(N(𝒪_p)) δ_p(s)`. -/
theorem haarZp_range_inter_cls (k : ℕ) (s : ZMod (p ^ k)) :
    (haarZp p (Set.range (Np (p := p)) ∩ cls p k s)).toReal
      = (gaussFactor p).density * locDens (gaussFactor p) k s := by
  have hanti : Antitone fun j => cyl p (k + j) (normsAbove (gaussFactor p) k j s) := by
    refine antitone_nat_of_succ_le fun j x hx => ?_
    rw [mem_cyl_normsAbove] at hx ⊢
    exact ⟨hx.1.mono p (by omega), hx.2⟩
  have h1 := tendsto_measure_iInter_atTop (μ := haarZp p)
    (fun j => (measurableSet_cyl p (k + j) _).nullMeasurableSet) hanti
    ⟨0, (measure_lt_top _ _).ne⟩
  rw [iInter_cyl_normsAbove] at h1
  have h2 := (ENNReal.tendsto_toReal (measure_lt_top (haarZp p) _).ne).comp h1
  have hd := (gaussFactor p).density_pos
  have h3 := (locDens_tendsto (gaussFactor p) (gaussFactor_valid p) k s).const_mul
    (gaussFactor p).density
  refine tendsto_nhds_unique h2 (h3.congr fun j => ?_)
  simp only [Function.comp_apply, haarZp_cyl, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_pow]
  field_simp

end Local

section Local

variable (p : ℕ) [hp : Fact p.Prime]

theorem cls_zero (s : ZMod (p ^ 0)) : cls p 0 s = Set.univ := by
  have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  exact Set.eq_univ_of_forall fun x => Subsingleton.elim _ _

theorem haarZp_range_Np :
    (haarZp p (Set.range (Np (p := p)))).toReal = (gaussFactor p).density := by
  have h := haarZp_range_inter_cls p 0 0
  rwa [cls_zero, Set.inter_univ, locDens_zero, mul_one] at h

/-- **`ν_p(s + p^k ℤ_p)` is the local density** of `LocalDensity.lean`. -/
theorem nuP_cls (k : ℕ) (s : ZMod (p ^ k)) :
    (nuP p (cls p k s)).toReal = locDens (gaussFactor p) k s := by
  rw [nuP_eq, smul_apply, Measure.restrict_apply (measurableSet_cls p k s), smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, haarZp_range_Np, Set.inter_comm,
    haarZp_range_inter_cls]
  have := (gaussFactor p).density_pos
  field_simp

end Local

/-! ### The classes `c + mẐ` -/

/-- `n ∈ c + mẐ` if and only if `n ≡ c (mod m)`. -/
theorem diagZ_mem_classZ (n c m : ℕ) :
    diagZ n ∈ classZ c m ↔ ((n : ℤ) : ZMod m) = ((c : ℤ) : ZMod m) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← dvd_sub_comm]
  constructor
  · intro h
    refine int_dvd_of_padic_dvd fun q => ?_
    have := h q
    simpa [diagZ] using this
  · rintro ⟨d, hd⟩ q
    refine ⟨(d : ℤ_[(q : ℕ)]), ?_⟩
    have := congrArg (Int.cast : ℤ → ℤ_[(q : ℕ)]) hd
    push_cast at this
    simpa [diagZ] using this

section Mod

variable {r : ℕ} (Md : Modulus r)

/-- The prime `p_i` of a modulus. -/
def mPrime (i : Fin r) : Nat.Primes := ⟨Md.p i, (Md.hp i).out⟩

theorem mPrime_injective : Function.Injective (mPrime Md) := fun i j h =>
  Md.inj (congrArg (fun q : Nat.Primes => (q : ℕ)) h)

theorem m_dvd_iff (i : Fin r) (x : ℤ_[Md.p i]) (c : ℕ) :
    ((Md.m : ℕ) : ℤ_[Md.p i]) ∣ x - (c : ℤ_[Md.p i])
      ↔ x ∈ cls (Md.p i) (Md.k i) ((c : ℤ) : ZMod (Md.p i ^ Md.k i)) := by
  have hm : Md.m = Md.p i ^ Md.k i * ∏ j ∈ Finset.univ.erase i, Md.p j ^ Md.k j :=
    (Finset.mul_prod_erase Finset.univ (fun j => Md.p j ^ Md.k j) (Finset.mem_univ i)).symm
  have hu : IsUnit (((∏ j ∈ Finset.univ.erase i, Md.p j ^ Md.k j : ℕ)) : ℤ_[Md.p i]) := by
    refine natCast_isUnit_of_not_dvd (Md.p i) fun h => ?_
    obtain ⟨j, hj, hd⟩ := (Md.hp i).out.prime.exists_mem_finset_dvd h
    have h1 := (Md.hp i).out.dvd_of_dvd_pow hd
    have h2 := (Nat.prime_dvd_prime_iff_eq (Md.hp i).out (Md.hp j).out).mp h1
    exact (Finset.mem_erase.mp hj).1 (Md.inj h2).symm
  rw [hm, Nat.cast_mul, hu.mul_right_dvd, Nat.cast_pow, ← Ideal.mem_span_singleton,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
  simp [cls]

theorem classZ_eq_pi (c : ℕ) :
    classZ c Md.m = Set.pi (Finset.univ.image (mPrime Md) : Finset Nat.Primes)
      (fun q : Nat.Primes => {x : ℤ_[(q : ℕ)] | ((Md.m : ℕ) : ℤ_[(q : ℕ)]) ∣ x - ((c : ℕ) : ℤ_[(q : ℕ)])}) := by
  ext ν
  simp only [classZ, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_image, Finset.coe_univ,
    Set.image_univ, Set.mem_range]
  constructor
  · exact fun h q _ => h q
  · intro h q
    by_cases hq : (q : ℕ) ∣ Md.m
    · obtain ⟨i, hi, -⟩ := (Md.prime_dvd_m_iff q q.2).mp hq
      exact h q ⟨i, Subtype.ext hi⟩
    · exact (natCast_isUnit_of_not_dvd (q : ℕ) hq).dvd

/-- **`ν(c + mẐ) = ν_m(c + mẐ_m)`**: the adelic measure `nuHat` of `Fibres.lean` and the
level-by-level `nuClass` of `LocalGlobal.lean` agree on residue classes. -/
theorem nuHat_classZ (c : ℕ) : (nuHat (classZ c Md.m)).toReal = Md.nuClass (c : ℤ) := by
  have hm1 : 1 ≤ Md.m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hpi : nuHat (Set.pi (Finset.univ.image (mPrime Md) : Finset Nat.Primes)
      (fun q : Nat.Primes =>
        {x : ℤ_[(q : ℕ)] | ((Md.m : ℕ) : ℤ_[(q : ℕ)]) ∣ x - ((c : ℕ) : ℤ_[(q : ℕ)])}))
      = ∏ q ∈ (Finset.univ.image (mPrime Md) : Finset Nat.Primes), nuP (q : ℕ)
        {x : ℤ_[(q : ℕ)] | ((Md.m : ℕ) : ℤ_[(q : ℕ)]) ∣ x - ((c : ℕ) : ℤ_[(q : ℕ)])} :=
    Measure.infinitePi_pi (μ := fun q : Nat.Primes => nuP (q : ℕ))
      (fun q _ => (isOpen_dvd_sub (q : ℕ) hm1 _).measurableSet)
  rw [classZ_eq_pi Md, hpi,
    Finset.prod_image fun _ _ _ _ h => mPrime_injective Md h, ENNReal.toReal_prod]
  unfold Modulus.nuClass
  rw [nuNorm_normClass Md.L Md.valid Md.k]
  refine Finset.prod_congr rfl fun i _ => ?_
  have : {x : ℤ_[Md.p i] | ((Md.m : ℕ) : ℤ_[Md.p i]) ∣ x - ((c : ℕ) : ℤ_[Md.p i])}
      = cls (Md.p i) (Md.k i) ((c : ℤ) : ZMod (Md.p i ^ Md.k i)) :=
    Set.ext fun x => m_dvd_iff Md i x c
  exact (congrArg (fun S => (nuP (Md.p i) S).toReal) this).trans (nuP_cls (Md.p i) (Md.k i) _)

end Mod

/-- **Theorem `ds:thm:LG`(c) in the adelic model**, from the theorems of Prachar and Landau. -/
theorem classCount_of (hP : Classical.PracharTheorem) (hL : Classical.LandauTheorem) :
    ClassCount := by
  intro m c hm
  obtain ⟨r, Md, rfl⟩ := exists_modulus m (by omega)
  rw [nuHat_classZ]
  refine (Modulus.thm_LG_c_of hP hL Md (c : ℤ)).congr fun X => ?_
  have : countN (fun n => ((n : ℤ) : ZMod Md.m) = ((c : ℤ) : ZMod Md.m)) X
      = countClass Md.m c X := by
    unfold countN countClass
    congr 1
    ext n
    simp only [Set.mem_ofPred_eq, diagZ_mem_classZ]
  rw [this]

/-- The Main Theorem for `ℤ[i]`, with the norm Kneser inequality in the adelic model as the one
remaining bridge. -/
theorem mainTheoremGauss_of_normKneserLevel (hE : TheoremE) (hF : PropositionF)
    (hred : ReductionLemma) (hL : Classical.LandauTheorem) (hP : Classical.PracharTheorem)
    (hNK : NormKneserLevel) : MainTheoremGauss :=
  mainTheoremGauss_of_bridges hE hF hred hL (classCount_of hP hL) hNK

/-! ## Bridge 3: the norm Kneser inequality in the adelic model

### The archimedean step, from Brunn–Minkowski -/

/-- `NormKneser.thm_NKinf_level` with the Brunn–Minkowski inequality as a hypothesis (the
statement in `NormKneser.lean` goes through `lem_Linf`, which has a `sorry`). -/
theorem thm_NKinf_level_of_BM (hBM : BrunnMinkowskiPlane) (F : NormFactor) (hF : F.OneSet)
    (W : F.Λ → Set ℂ) (hW : ∀ a, IsCompact (W a)) :
    4 / Real.pi * ((∑ a, (volume (W a)).toReal) / Fintype.card F.Λ)
      ≤ ∑ s, F.w s *
        (volume (⋃ a, ⋃ a', ⋃ (_ : F.N (a - a') = s), distSq (W a) (W a'))).toReal := by
  have hcomp : ∀ s, IsCompact (⋃ a, ⋃ a', ⋃ (_ : F.N (a - a') = s), distSq (W a) (W a')) :=
    fun s => isCompact_iUnion fun a => isCompact_iUnion fun a' => isCompact_iUnion fun _ =>
      isCompact_distSq (hW a) (hW a')
  have key := NormFactor.layerCake hF _ (fun a => 4 / Real.pi * (volume (W a)).toReal)
    (fun s => (volume (⋃ a, ⋃ a', ⋃ (_ : F.N (a - a') = s), distSq (W a) (W a'))).toReal) le_rfl
    (fun a => by have := Real.pi_pos; positivity) (fun s => ENNReal.toReal_nonneg) ?_
  · rw [← Finset.mul_sum] at key
    rw [← mul_div_assoc]
    exact key
  · intro a a'
    have hpi := Real.pi_pos
    by_cases h1 : (W a).Nonempty
    · by_cases h2 : (W a').Nonempty
      · rw [← mul_min_of_nonneg _ _ (by positivity)]
        refine le_trans (le_trans (lem_Linf_second ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (lem_Linf_of_BM hBM (hW a) (hW a') h1 h2)) ?_
        refine ENNReal.toReal_mono (hcomp _).measure_lt_top.ne (measure_mono ?_)
        intro x hx
        exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨a', Set.mem_iUnion.mpr ⟨rfl, hx⟩⟩⟩
      · rw [Set.not_nonempty_iff_eq_empty] at h2
        refine le_trans (min_le_right _ _) ?_
        simp [h2]
    · rw [Set.not_nonempty_iff_eq_empty] at h1
      refine le_trans (min_le_left _ _) ?_
      simp [h1]

/-! ### The one-set inequality with the true `ν`-weights of the classes -/

section TrueWeights

variable {r : ℕ} (L : Fin r → LocalFactor)

theorem locDens_nonneg (L : LocalFactor) (k : ℕ) (s : ZMod (L.p ^ k)) : 0 ≤ locDens L k s := by
  unfold locDens
  split_ifs <;> positivity

/-- `ν(N(Z̃)) ≤ ∑_s ν(N(G) ∩ s)`, the sum over the classes `s` of level `k` met by `N(Z)`. -/
theorem nuNorm_le_sum (hv : ∀ i, (L i).Valid) (k : Fin r → ℕ) (Z : Finset (Lam L k)) :
    nuNorm L k Z ≤ ∑ s ∈ Z.image (normL L k), ∏ i, locDens (L i) (k i) (s i) := by
  have hlim : ∀ Y : Finset (Lam L k), Tendsto (fun j : ℕ =>
      (((lift L k j Y).image (normL L _)).card : ℝ) * weight L (fun i => k i + j)) atTop
      (𝓝 (nuNorm L k Y)) := fun Y =>
    tendsto_atTop_ciInf (fun a b hab => nuNorm_term_mono L k hab Y) (nuNorm_bddBelow L k Y)
  have h2 : Tendsto (fun j : ℕ => ∑ s ∈ Z.image (normL L k),
      (((lift L k j (Finset.univ.filter fun z => normL L k z = s)).image (normL L _)).card : ℝ)
        * weight L (fun i => k i + j)) atTop
      (𝓝 (∑ s ∈ Z.image (normL L k), ∏ i, locDens (L i) (k i) (s i))) :=
    tendsto_finsetSum _ fun s _ => by
      rw [← nuNorm_normClass L hv k s]; exact hlim _
  refine le_of_tendsto_of_tendsto' (hlim Z) h2 fun j => ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (weight_nonneg L _)
  have hsub : (lift L k j Z).image (normL L _) ⊆ (Z.image (normL L k)).biUnion fun s =>
      (lift L k j (Finset.univ.filter fun z => normL L k z = s)).image (normL L _) := by
    intro t ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    rw [NormKneser.mem_lift] at hz
    refine Finset.mem_biUnion.mpr ⟨normL L k (red L k j z), Finset.mem_image_of_mem _ hz, ?_⟩
    exact Finset.mem_image_of_mem _ ((NormKneser.mem_lift L k j _ z).mpr (by simp))
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- The norm factor `∏ Λ_i / p_i^{k_i} → ∏ ℤ / p_i^{k_i}` in which a class has its true
`ν`-measure. -/
def trueFactor (k : Fin r → ℕ) : NormFactor where
  Λ := Lam L k
  T := Tgt L k
  N := normL L k
  w := fun s => ∏ i, locDens (L i) (k i) (s i)
  w_nonneg := fun s => Finset.prod_nonneg fun i _ => locDens_nonneg (L i) (k i) (s i)

open scoped Pointwise in
theorem trueFactor_oneSet (hv : ∀ i, (L i).Valid) (k : Fin r → ℕ) : (trueFactor L k).OneSet := by
  intro X hX
  change Finset (Lam L k) at X
  have h1 : haarL L k X ≤ nuNorm L k (X - X) := thm_NK L hv k X hX
  refine le_trans h1 (le_trans (nuNorm_le_sum L hv k (X - X)) ?_)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ => (trueFactor L k).w_nonneg s
  intro s hs
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hz
  exact NormFactor.mem_normDiff.mpr ⟨a, ha, b, hb, rfl⟩

end TrueWeights

/-! ### Reduction of `Ô` and `Ẑ` modulo `m` -/

section Level

variable {r : ℕ} (Md : Modulus r) (ρ : Md.Roots)

/-- The component of `x ∈ Ô` at `p_i`. -/
def coordO (x : Ohat) (i : Fin r) : Op (Md.p i) := x (mPrime Md i)

/-- The component of `ν ∈ Ẑ` at `p_i`. -/
def coordZ (ν : Zhat) (i : Fin r) : ℤ_[Md.p i] := ν (mPrime Md i)

theorem coordO_sub (x y : Ohat) (i : Fin r) : coordO Md (x - y) i = coordO Md x i - coordO Md y i :=
  rfl

theorem coordZ_sub (ν ν' : Zhat) (i : Fin r) :
    coordZ Md (ν - ν') i = coordZ Md ν i - coordZ Md ν' i := rfl

theorem continuous_coordO (i : Fin r) : Continuous fun x : Ohat => coordO Md x i :=
  continuous_apply (mPrime Md i)

theorem continuous_coordZ (i : Fin r) : Continuous fun ν : Zhat => coordZ Md ν i :=
  continuous_apply (mPrime Md i)

/-- Reduction `Ô → ∏ 𝒪_{p_i}/p_i^{k_i}`, in the coordinates of `NormKneser.lean`. -/
def piO (x : Ohat) : Lam Md.L Md.k := fun i =>
  locMap (Md.p i) (ρ.ι i) (Md.k i) (redP (Md.k i) (coordO Md x i))

/-- Reduction `Ẑ → ∏ ℤ/p_i^{k_i}`. -/
def tauZ (ν : Zhat) : Tgt Md.L Md.k := fun i => PadicInt.toZModPow (Md.k i) (coordZ Md ν i)

theorem redP_sub {p : ℕ} [Fact p.Prime] (n : ℕ) (y z : Op p) :
    redP n (y - z) = redP n y - redP n z := by
  simp [redP]

theorem locMap_sub (p : ℕ) [Fact p.Prime] (ι : ℤ_[p]) (K : ℕ) (z w : ZMod (p ^ K) × ZMod (p ^ K)) :
    locMap p ι K (z - w) = locMap p ι K z - locMap p ι K w := by
  have := locMap_add p ι K (z - w) w
  rw [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm

theorem piO_sub (x y : Ohat) : piO Md ρ (x - y) = piO Md ρ x - piO Md ρ y := by
  funext i
  simp only [piO, Pi.sub_apply]
  rw [coordO_sub, redP_sub, locMap_sub]

theorem normL_piO (x : Ohat) :
    normL Md.L Md.k (piO Md ρ x) = tauZ Md (fun q => Np (x q)) := by
  funext i
  show (gaussFactor (Md.p i)).norm (Md.k i) (locMap _ _ _ _) = _
  rw [norm_locMap _ _ (ρ.sq i)]
  show _ = PadicInt.toZModPow (Md.k i) (Np (coordO Md x i))
  simp [redP, Np]

theorem m_dvd_iff0 (i : Fin r) (x : ℤ_[Md.p i]) :
    ((Md.m : ℕ) : ℤ_[Md.p i]) ∣ x ↔ PadicInt.toZModPow (Md.k i) x = 0 := by
  have hm : Md.m = Md.p i ^ Md.k i * ∏ j ∈ Finset.univ.erase i, Md.p j ^ Md.k j :=
    (Finset.mul_prod_erase Finset.univ (fun j => Md.p j ^ Md.k j) (Finset.mem_univ i)).symm
  have hu : IsUnit (((∏ j ∈ Finset.univ.erase i, Md.p j ^ Md.k j : ℕ)) : ℤ_[Md.p i]) := by
    refine natCast_isUnit_of_not_dvd (Md.p i) fun h => ?_
    obtain ⟨j, hj, hd⟩ := (Md.hp i).out.prime.exists_mem_finset_dvd h
    have h1 := (Md.hp i).out.dvd_of_dvd_pow hd
    have h2 := (Nat.prime_dvd_prime_iff_eq (Md.hp i).out (Md.hp j).out).mp h1
    exact (Finset.mem_erase.mp hj).1 (Md.inj h2).symm
  rw [hm, Nat.cast_mul, hu.mul_right_dvd, Nat.cast_pow, ← Ideal.mem_span_singleton,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker]

theorem m_dvd_all (x : Zhat) (h : ∀ i, PadicInt.toZModPow (Md.k i) (coordZ Md x i) = 0)
    (q : Nat.Primes) : ((Md.m : ℕ) : ℤ_[(q : ℕ)]) ∣ x q := by
  by_cases hq : (q : ℕ) ∣ Md.m
  · obtain ⟨i, hi, -⟩ := (Md.prime_dvd_m_iff q q.2).mp hq
    obtain rfl : mPrime Md i = q := Subtype.ext hi
    exact (m_dvd_iff0 Md i (coordZ Md x i)).mpr (h i)
  · exact (natCast_isUnit_of_not_dvd (q : ℕ) hq).dvd

theorem tauZ_eq {ν ν' : Zhat} (h : tauZ Md ν = tauZ Md ν') : ∃ η : Zhat, ν = ν' + Md.m • η := by
  have h1 := m_dvd_all Md (ν - ν') fun i => by
    have := congrFun h i
    simp only [tauZ] at this
    rw [coordZ_sub, map_sub, this, sub_self]
  choose η hη using h1
  refine ⟨η, funext fun q => ?_⟩
  have := hη q
  simp only [Pi.sub_apply] at this
  show ν q = ν' q + Md.m • η q
  rw [nsmul_eq_mul]
  linear_combination this

theorem piO_eq {x y : Ohat} (h : piO Md ρ x = piO Md ρ y) : ∃ z : Ohat, x = y + Md.m • z := by
  have hred : ∀ i, redP (Md.k i) (coordO Md x i) = redP (Md.k i) (coordO Md y i) := fun i => by
    have := congrArg (locInv (Md.p i) (ρ.ι i) (Md.k i)) (congrFun h i)
    simpa only [piO, locInv_locMap _ _ (ρ.sq i)] using this
  have h1 := m_dvd_all Md (fun q => (x q).1 - (y q).1) fun i => by
    have := congrArg Prod.fst (hred i)
    simp only [redP] at this
    show PadicInt.toZModPow (Md.k i) ((coordO Md x i).1 - (coordO Md y i).1) = 0
    rw [map_sub, this, sub_self]
  have h2 := m_dvd_all Md (fun q => (x q).2 - (y q).2) fun i => by
    have := congrArg Prod.snd (hred i)
    simp only [redP] at this
    show PadicInt.toZModPow (Md.k i) ((coordO Md x i).2 - (coordO Md y i).2) = 0
    rw [map_sub, this, sub_self]
  choose z1 hz1 using h1
  choose z2 hz2 using h2
  refine ⟨fun q => (z1 q, z2 q), funext fun q => Prod.ext ?_ ?_⟩
  · have := hz1 q
    show (x q).1 = (y q).1 + Md.m • z1 q
    rw [nsmul_eq_mul]
    linear_combination this
  · have := hz2 q
    show (x q).2 = (y q).2 + Md.m • z2 q
    rw [nsmul_eq_mul]
    linear_combination this

theorem haar_piO_fibre_le (a : Lam Md.L Md.k) :
    haarOhat (piO Md ρ ⁻¹' {a}) ≤ ((Md.m : ℝ≥0∞) ^ 2)⁻¹ := by
  have hm1 : 1 ≤ Md.m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  by_cases hne : (piO Md ρ ⁻¹' {a}).Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    have hsub : piO Md ρ ⁻¹' {a} ⊆ (fun x : Ohat => -x0 + x) ⁻¹' MO Md.m := by
      intro x hx
      obtain ⟨z, hz⟩ := piO_eq Md ρ (show piO Md ρ x = piO Md ρ x0 from hx.trans hx0.symm)
      exact ⟨z, by simp [hz]⟩
    refine (measure_mono hsub).trans (le_of_eq ?_)
    rw [← haar_MO hm1]
    unfold haarOhat
    exact measure_preimage_add _ _ _
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact bot_le

theorem isOpen_piO_fibre (a : Lam Md.L Md.k) : IsOpen (piO Md ρ ⁻¹' {a}) := by
  have : piO Md ρ ⁻¹' {a} = ⋂ i, (fun x : Ohat => coordO Md x i) ⁻¹'
      (ballP (Md.k i) (locInv (Md.p i) (ρ.ι i) (Md.k i) (a i))) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, ballP, Set.mem_ofPred_eq,
      funext_iff, piO]
    refine forall_congr' fun i => ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h, locInv_locMap _ _ (ρ.sq i)]
    · rw [h, locMap_locInv _ _ (ρ.sq i)]
  rw [this]
  exact isOpen_iInter_of_finite fun i => (isOpen_ballP _ _).preimage (continuous_coordO Md i)

theorem isClosed_piO_fibre (a : Lam Md.L Md.k) : IsClosed (piO Md ρ ⁻¹' {a}) := by
  rw [← isOpen_compl_iff]
  have : (piO Md ρ ⁻¹' {a})ᶜ = ⋃ b ∈ {b : Lam Md.L Md.k | b ≠ a}, piO Md ρ ⁻¹' {b} := by
    ext x; simp
  rw [this]
  exact isOpen_biUnion fun b _ => isOpen_piO_fibre Md ρ b

theorem isOpen_tauZ_fibre (s : Tgt Md.L Md.k) : IsOpen (tauZ Md ⁻¹' {s}) := by
  have : tauZ Md ⁻¹' {s} = ⋂ i, (fun ν : Zhat => coordZ Md ν i) ⁻¹'
      {t | PadicInt.toZModPow (Md.k i) t = s i} := by
    ext ν
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      funext_iff, tauZ]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_toZModPow_fibre _ _).preimage (continuous_coordZ Md i)

/-- Transport of a subset of `ℤ_q` along an equality of primes. -/
def castSet {q q' : Nat.Primes} (h : q = q') (S : Set ℤ_[(q : ℕ)]) : Set ℤ_[(q' : ℕ)] := h ▸ S

/-- The local condition at `q` of the class `s`. -/
def tq (s : Tgt Md.L Md.k) (q : Nat.Primes) : Set ℤ_[(q : ℕ)] :=
  {x | ∀ (i : Fin r) (h : mPrime Md i = q), x ∈ castSet h (cls (Md.p i) (Md.k i) (s i))}

theorem tq_mPrime (s : Tgt Md.L Md.k) (i : Fin r) :
    tq Md s (mPrime Md i) = cls (Md.p i) (Md.k i) (s i) := by
  ext x
  constructor
  · intro h; exact h i rfl
  · intro hx j hj
    obtain rfl := mPrime_injective Md hj
    exact hx

theorem tauZ_fibre_eq_pi (s : Tgt Md.L Md.k) :
    tauZ Md ⁻¹' {s} = Set.pi (Finset.univ.image (mPrime Md) : Finset Nat.Primes) (tq Md s) := by
  ext ν
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe]
  constructor
  · intro h q hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
    rw [tq_mPrime]
    exact congrFun h i
  · intro h
    funext i
    have := h (mPrime Md i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [tq_mPrime] at this
    exact this

/-- **`ν` of a class of level `m` in `Ẑ`** is the product of the local densities. -/
theorem nuHat_tauZ_fibre (s : Tgt Md.L Md.k) :
    (nuHat (tauZ Md ⁻¹' {s})).toReal = ∏ i, locDens (Md.L i) (Md.k i) (s i) := by
  have hpi : nuHat (Set.pi (Finset.univ.image (mPrime Md) : Finset Nat.Primes) (tq Md s))
      = ∏ q ∈ (Finset.univ.image (mPrime Md) : Finset Nat.Primes), nuP (q : ℕ) (tq Md s q) :=
    Measure.infinitePi_pi (μ := fun q : Nat.Primes => nuP (q : ℕ)) (fun q hq => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
      rw [tq_mPrime]
      exact measurableSet_cls _ _ _)
  rw [tauZ_fibre_eq_pi, hpi, Finset.prod_image fun _ _ _ _ h => mPrime_injective Md h,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tq_mPrime]
  exact nuP_cls (Md.p i) (Md.k i) _

end Level

/-! ### The inequality at a finite level -/

/-- `E + ({0} × M Ẑ)`. -/
def thickenZ (E : Set (ℝ × Zhat)) (M : ℕ) : Set (ℝ × Zhat) :=
  {x | ∃ e ∈ E, ∃ η : Zhat, x = (e.1, e.2 + M • η)}

theorem card_Lam {r : ℕ} (Md : Modulus r) :
    (Fintype.card (Lam Md.L Md.k) : ℝ) = (Md.m : ℝ) ^ 2 := by
  have : Fintype.card (Lam Md.L Md.k) = Md.m ^ 2 := by
    show Fintype.card (∀ i : Fin r, ZMod (Md.p i ^ Md.k i) × ZMod (Md.p i ^ Md.k i)) = _
    rw [pow_two]
    simp only [Fintype.card_pi, Fintype.card_prod, ZMod.card, Finset.prod_mul_distrib]
  rw [this]; push_cast; ring

/-- **Theorem `ds:thm:NKinf` in the adelic model, at level `m`**: for a compact `K ⊂ G`,
`(4/π) m(K) ≤ (Leb × ν)(𝐍(K - K) + {0} × mẐ)`. -/
theorem level_ineq (hBM : BrunnMinkowskiPlane) {r : ℕ} (Md : Modulus r) {K : Set G}
    (hK : IsCompact K) :
    ENNReal.ofReal (4 / Real.pi) * mG K
      ≤ typeMeasure (thickenZ (normHat '' Set.image2 (· - ·) K K) Md.m) := by
  obtain ⟨ρ⟩ := Md.exists_roots
  let W : Lam Md.L Md.k → Set ℂ := fun a => Prod.fst '' (K ∩ {x : G | piO Md ρ x.2 = a})
  have hW : ∀ a, IsCompact (W a) := fun a =>
    (hK.inter_right ((isClosed_piO_fibre Md ρ a).preimage continuous_snd)).image continuous_fst
  let U : Tgt Md.L Md.k → Set ℝ := fun s =>
    ⋃ a, ⋃ a', ⋃ (_ : normL Md.L Md.k (a - a') = s), distSq (W a) (W a')
  have hU : ∀ s, IsCompact (U s) :=
    fun s => isCompact_iUnion fun a => isCompact_iUnion fun a' => isCompact_iUnion fun _ =>
      isCompact_distSq (hW a) (hW a')
  have key : 4 / Real.pi * ((∑ a, (volume (W a)).toReal) / Fintype.card (Lam Md.L Md.k))
      ≤ ∑ s, (∏ i, locDens (Md.L i) (Md.k i) (s i)) * (volume (U s)).toReal :=
    thm_NKinf_level_of_BM hBM (trueFactor Md.L Md.k) (trueFactor_oneSet Md.L Md.valid Md.k) W hW
  -- the left-hand side
  have h1 : mG K ≤ ∑ a, volume (W a) * ((Md.m : ℝ≥0∞) ^ 2)⁻¹ := by
    have hsub : K ⊆ ⋃ a, W a ×ˢ (piO Md ρ ⁻¹' {a}) := fun x hx =>
      Set.mem_iUnion.mpr ⟨piO Md ρ x.2, ⟨⟨x, ⟨hx, rfl⟩, rfl⟩, rfl⟩⟩
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
      (Finset.sum_le_sum fun a _ => ?_))
    unfold mG
    rw [Measure.prod_prod]
    exact mul_le_mul_right (haar_piO_fibre_le Md ρ a) _
  -- the right-hand side
  have h2 : typeMeasure (⋃ s, U s ×ˢ (tauZ Md ⁻¹' {s}))
      = ∑ s, volume (U s) * nuHat (tauZ Md ⁻¹' {s}) := by
    rw [measure_iUnion (fun s s' hss => Set.disjoint_left.mpr
        fun x (hx : x ∈ U s ×ˢ (tauZ Md ⁻¹' {s})) (hx' : x ∈ U s' ×ˢ (tauZ Md ⁻¹' {s'})) =>
        hss (hx.2.symm.trans hx'.2))
      (fun s => (hU s).measurableSet.prod (isOpen_tauZ_fibre Md s).measurableSet), tsum_fintype]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold typeMeasure
    rw [Measure.prod_prod]
  have h3 : (⋃ s, U s ×ˢ (tauZ Md ⁻¹' {s}))
      ⊆ thickenZ (normHat '' Set.image2 (· - ·) K K) Md.m := by
    rintro ⟨t, ν⟩ hx
    obtain ⟨s, ht, hν⟩ := Set.mem_iUnion.mp hx
    obtain ⟨a, ht⟩ := Set.mem_iUnion.mp ht
    obtain ⟨a', ht⟩ := Set.mem_iUnion.mp ht
    obtain ⟨has, ht⟩ := Set.mem_iUnion.mp ht
    obtain ⟨⟨w, w'⟩, ⟨⟨g, ⟨hgK, hga⟩, hgw⟩, ⟨g', ⟨hgK', hga'⟩, hgw'⟩⟩, rfl⟩ := ht
    have hτ : tauZ Md (normHat (g - g')).2 = tauZ Md ν := by
      have h := normL_piO Md ρ (g - g').2
      rw [show (g - g').2 = g.2 - g'.2 from rfl, piO_sub] at h
      rw [show piO Md ρ g.2 = a from hga, show piO Md ρ g'.2 = a' from hga', has] at h
      exact h.symm.trans hν.symm
    obtain ⟨η, hη⟩ := tauZ_eq Md hτ.symm
    refine ⟨normHat (g - g'), ⟨g - g', ⟨g, hgK, g', hgK', rfl⟩, rfl⟩, η, Prod.ext ?_ hη⟩
    show ‖w - w'‖ ^ 2 = N (g - g').1
    rw [show (g - g').1 = g.1 - g'.1 from rfl, show g.1 = w from hgw, show g'.1 = w' from hgw']
    unfold N
    rw [Complex.normSq_eq_norm_sq]
  refine le_trans ?_ (measure_mono h3)
  rw [h2]
  have hm0 : (0 : ℝ) < (Md.m : ℝ) ^ 2 := by
    have : (0 : ℝ) < Md.m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Md.m)
    positivity
  have hL : ENNReal.ofReal (4 / Real.pi) * ∑ a, volume (W a) * ((Md.m : ℝ≥0∞) ^ 2)⁻¹
      = ENNReal.ofReal (4 / Real.pi
        * ((∑ a, (volume (W a)).toReal) / Fintype.card (Lam Md.L Md.k))) := by
    rw [card_Lam, ENNReal.ofReal_mul (by have := Real.pi_pos; positivity)]
    congr 1
    rw [div_eq_mul_inv,
      ENNReal.ofReal_mul (Finset.sum_nonneg fun a _ => ENNReal.toReal_nonneg),
      ENNReal.ofReal_sum_of_nonneg (fun a _ => ENNReal.toReal_nonneg),
      ENNReal.ofReal_inv_of_pos hm0, ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ← Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun a _ => (ENNReal.ofReal_toReal (hW a).measure_lt_top.ne).symm
  have hR : ∑ s, volume (U s) * nuHat (tauZ Md ⁻¹' {s})
      = ENNReal.ofReal (∑ s, (∏ i, locDens (Md.L i) (Md.k i) (s i)) * (volume (U s)).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => mul_nonneg
      (Finset.prod_nonneg fun i _ => locDens_nonneg _ _ _) ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← nuHat_tauZ_fibre Md s, ← ENNReal.toReal_mul,
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (hU s).measure_lt_top.ne),
      mul_comm]
  calc ENNReal.ofReal (4 / Real.pi) * mG K
      ≤ ENNReal.ofReal (4 / Real.pi) * ∑ a, volume (W a) * ((Md.m : ℝ≥0∞) ^ 2)⁻¹ :=
        mul_le_mul_right h1 _
    _ = _ := hL
    _ ≤ _ := ENNReal.ofReal_le_ofReal key
    _ = _ := hR.symm

/-! ### The limit over the levels -/

theorem isCompact_thickenZ {E : Set (ℝ × Zhat)} (hE : IsCompact E) (M : ℕ) :
    IsCompact (thickenZ E M) := by
  have : thickenZ E M = (fun q : (ℝ × Zhat) × Zhat => ((q.1.1, q.1.2 + M • q.2) : ℝ × Zhat))
      '' (E ×ˢ (Set.univ : Set Zhat)) := by
    ext x
    constructor
    · rintro ⟨e, he, η, rfl⟩; exact ⟨(e, η), ⟨he, trivial⟩, rfl⟩
    · rintro ⟨⟨e, η⟩, ⟨he, -⟩, rfl⟩; exact ⟨e, he, η, rfl⟩
  rw [this]
  exact (hE.prod isCompact_univ).image (by fun_prop)

theorem thickenZ_anti (E : Set (ℝ × Zhat)) {M M' : ℕ} (h : M ∣ M') :
    thickenZ E M' ⊆ thickenZ E M := by
  obtain ⟨c, rfl⟩ := h
  rintro x ⟨e, he, η, rfl⟩
  exact ⟨e, he, c • η, by rw [mul_smul]⟩

/-- **The norm Kneser inequality for compact subsets of `G = ℂ × Ô`** (Theorem `ds:thm:NKinf`
in the adelic model), from the level-by-level theorem of `NormKneser.lean` and the
Brunn–Minkowski inequality in the plane. -/
theorem normKneserCompact_of_BM (hBM : BrunnMinkowskiPlane) : NormKneserCompact := by
  intro K hK
  set E0 : Set (ℝ × Zhat) := normHat '' Set.image2 (· - ·) K K with hE0
  have hE0c : IsCompact E0 := isCompact_normDiff hK
  let E : ℕ → Set (ℝ × Zhat) := fun j => thickenZ E0 (Mj j)
  have hbound : ∀ j, ENNReal.ofReal (4 / Real.pi) * mG K ≤ typeMeasure (E j) := fun j => by
    obtain ⟨r, Md, hMd⟩ := exists_modulus (Mj j) (Nat.one_le_iff_ne_zero.mp (Mj_pos j))
    have := level_ineq hBM Md hK
    rwa [hMd] at this
  have hanti : Antitone E := fun i j hij => thickenZ_anti E0 (Mj_dvd hij)
  have hcomp : ∀ j, IsCompact (E j) := fun j => isCompact_thickenZ hE0c _
  have hlim := tendsto_measure_iInter_atTop (μ := typeMeasure)
    (fun n => (hcomp n).isClosed.measurableSet.nullMeasurableSet) hanti
    ⟨0, (hcomp 0).measure_lt_top.ne⟩
  have h1 : ENNReal.ofReal (4 / Real.pi) * mG K ≤ typeMeasure (⋂ n, E n) :=
    ge_of_tendsto' hlim hbound
  refine h1.trans (measure_mono fun x hx => ?_)
  rw [Set.mem_iInter] at hx
  choose e he η hη using hx
  obtain ⟨q, hq, φ, hφ, hlimq⟩ := hE0c.tendsto_subseq he
  have hzero : Tendsto (fun j : ℕ => Mj (φ j) • η (φ j)) atTop (𝓝 (0 : Zhat)) := by
    rw [tendsto_pi_nhds]
    intro p
    have hn : Tendsto (fun j : ℕ => ‖((Mj (φ j) : ℕ) : ℤ_[(p : ℕ)])‖) atTop (𝓝 0) :=
      (tendsto_norm_Mj (p : ℕ)).comp hφ.tendsto_atTop
    have aux : Tendsto (fun j : ℕ => ((Mj (φ j) : ℕ) : ℤ_[(p : ℕ)]) * η (φ j) p) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)) hn
    convert aux using 1
    funext j
    simp
  have hd : Tendsto (fun j : ℕ => (((e (φ j)).1, (e (φ j)).2 + Mj (φ j) • η (φ j)) : ℝ × Zhat))
      atTop (𝓝 q) := by
    have h2 := ((continuous_snd.tendsto q).comp hlimq).add hzero
    rw [add_zero] at h2
    exact ((continuous_fst.tendsto q).comp hlimq).prodMk_nhds h2
  have h3 : Tendsto (fun _ : ℕ => x) atTop (𝓝 q) := by
    convert hd using 1
    funext j
    exact hη (φ j)
  rw [← tendsto_nhds_unique h3 tendsto_const_nhds]
  exact hq

/-- `NormKneserLevel` (the bridge of `FibresProofs.lean`), from Brunn–Minkowski. -/
theorem normKneserLevel_of_BM (hBM : BrunnMinkowskiPlane) : NormKneserLevel :=
  fun _ K _ hK _ => normKneserCompact_of_BM hBM K hK

/-- **Proposition `ds:prop:N`**, from the Brunn–Minkowski inequality in the plane. -/
theorem propositionN_of_BM (hBM : BrunnMinkowskiPlane) : PropositionN :=
  propositionN_of_normKneserCompact (normKneserCompact_of_BM hBM)

/-- **Lemma `ds:lem:T`**, from the theorems of Prachar and Landau. -/
theorem lemmaT_of_classical (hP : Classical.PracharTheorem) (hL : Classical.LandauTheorem) :
    LemmaT :=
  lemmaT_of (classCount_of hP hL) (regVar_of_landau hL)

/-! ## The assembled theorem -/

/-- **The Main Theorem `ds:thm:main` for `𝒪 = ℤ[i]`**, from Theorem E, Proposition F, the
reduction lemma `ds:lem:red`, the theorems of Landau and Prachar and the Brunn–Minkowski
inequality in the plane. Sections 3 (norm Kneser inequality), 4 (local-global theorem, part (c)),
6 (fibre properties, Lemma T, Proposition N) and 7 of the paper are proved. -/
theorem mainTheoremGauss_assembled (hE : TheoremE) (hF : PropositionF) (hred : ReductionLemma)
    (hL : Classical.LandauTheorem) (hP : Classical.PracharTheorem)
    (hBM : BrunnMinkowskiPlane) : MainTheoremGauss :=
  mainTheoremGauss_of_sections hE hF (propositionN_of_BM hBM) (lemmaT_of_classical hP hL)
    fibrePropsB_proof fibrePropsC_proof hred hL

end

end ArithmeticRigidity.PartII.Assembly
