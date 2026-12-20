/-
Part IV, Section `nc:sub:l1`: Lemma `nc:lem:plus` and the Minkowski step of Theorem `nc:thm:l1`.

* `placeEquiv`, `prod_places`, `card_Fix` : the places of `K` are the `e` fixed places, the
  transversal `S` and `S ∘ τ`.
* `sgn`, `U1plus`, `posLatticePlus` : the signs at the real places of `S`, the group `U¹₊` and
  the lattice `Λ'₊ = pos(U¹₊)`.
* `covolume_posLatticePlus_le` : **Lemma `nc:lem:plus` (a)**, `covol(Λ'₊) ≤ 2^{l-1} covol(Λ')`
  for `l ≥ 1` (from `relIndex_units_le`, `relIndex_posLatticePlus`).
* `avoid_plus` : **Lemma `nc:lem:plus` (b)** (from `NonCM.one_le_prod_sub_one`, Lemma
  `nc:lem:avoid`).
* `regOne_ge_minkowski` : the first part of the proof of **Theorem `nc:thm:l1`**:
  `Reg¹ ≥ 2^s 2^{1-l} S^l c^s / l!` (Minkowski's theorem from Mathlib).
* `minkowskiRegulator` : the statement `NonCM.MinkowskiRegulator` of `GapNonCM.lean`.

No `sorry`. ISSUES: none. (In Lemma `nc:lem:plus` (b) the factor of a complex place is bounded
by `(|μ| + 1)² / |μ|`, without the argument `φ`, as in the paper.)
-/
import Mathlib
import ArithmeticRigidity.PartIII.RegUnits
import ArithmeticRigidity.PartIII.GapNonCMUnits

open NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem

namespace ArithmeticRigidity
namespace PartIII
namespace Reg

attribute [local instance] numberField_K numberField_F
attribute [local instance] Classical.propDecidable

/-! ## Three inequalities for `sinh` and `cosh` -/

theorem sq_sub_one_div {r : ℝ} (hr : 0 < r) :
    (r - 1) ^ 2 / r = (2 * Real.sinh (Real.log r / 2)) ^ 2 := by
  have ht : 0 < Real.exp (Real.log r / 2) := Real.exp_pos _
  have h2 : Real.exp (Real.log r / 2) ^ 2 = r := by
    rw [← Real.exp_natCast_mul]
    have : ((2 : ℕ) : ℝ) * (Real.log r / 2) = Real.log r := by push_cast; ring
    rw [this, Real.exp_log hr]
  rw [Real.sinh_eq, Real.exp_neg]
  set t := Real.exp (Real.log r / 2)
  rw [← h2]
  field_simp

theorem sq_add_one_div {r : ℝ} (hr : 0 < r) :
    (r + 1) ^ 2 / r = (2 * Real.cosh (Real.log r / 2)) ^ 2 := by
  have ht : 0 < Real.exp (Real.log r / 2) := Real.exp_pos _
  have h2 : Real.exp (Real.log r / 2) ^ 2 = r := by
    rw [← Real.exp_natCast_mul]
    have : ((2 : ℕ) : ℝ) * (Real.log r / 2) = Real.log r := by push_cast; ring
    rw [this, Real.exp_log hr]
  rw [Real.cosh_eq, Real.exp_neg]
  set t := Real.exp (Real.log r / 2)
  rw [← h2]
  field_simp

theorem concaveOn_log_sinh : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun x => Real.log (Real.sinh x)) := by
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < Real.sinh x := fun x hx => Real.sinh_pos_iff.2 hx
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x => Real.log (Real.sinh x))
      (Real.cosh x / Real.sinh x) x := fun x hx =>
    (Real.hasDerivAt_sinh x).log (hpos x hx).ne'
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioi 0) ?_ ?_ ?_
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv, div_le_div_iff₀ (hpos y hy) (hpos x hx)]
    have h := Real.sinh_nonneg_iff.2 (sub_nonneg.2 hxy)
    rw [Real.sinh_sub] at h
    linarith

/-- `∏ sinh t_i ≤ sinh(mean t)^n` for `t_i ≥ 0` (concavity of `log sinh`). -/
theorem prod_sinh_le {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → ℝ) (h0 : ∀ i, 0 ≤ t i) :
    ∏ i, Real.sinh (t i) ≤ Real.sinh ((∑ i, t i) / Fintype.card ι) ^ Fintype.card ι := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hsum : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ => h0 i
  have hR : 0 ≤ Real.sinh ((∑ i, t i) / Fintype.card ι) ^ Fintype.card ι :=
    pow_nonneg (Real.sinh_nonneg_iff.2 (div_nonneg hsum hn.le)) _
  by_cases hz : ∃ i, t i = 0
  · obtain ⟨i, hi⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, Real.sinh_zero])]
    exact hR
  · push Not at hz
    have hpos : ∀ i, 0 < t i := fun i => lt_of_le_of_ne (h0 i) (hz i).symm
    have hJ := concaveOn_log_sinh.le_map_sum (t := Finset.univ)
      (w := fun _ : ι => (1 : ℝ) / Fintype.card ι) (p := t)
      (fun i _ => by positivity) (by simp [hn.ne']) (fun i _ => hpos i)
    simp only [smul_eq_mul] at hJ
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hJ
    have hm : 0 < (∑ i, t i) / Fintype.card ι :=
      div_pos (Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty) hn
    have hs : 0 < Real.sinh ((∑ i, t i) / Fintype.card ι) := Real.sinh_pos_iff.2 hm
    have hp : 0 < ∏ i, Real.sinh (t i) :=
      Finset.prod_pos fun i _ => Real.sinh_pos_iff.2 (hpos i)
    rw [← Real.log_le_log_iff hp (pow_pos hs _), Real.log_prod (fun i _ => (Real.sinh_pos_iff.2 (hpos i)).ne'),
      Real.log_pow]
    have e : (1 : ℝ) / Fintype.card ι * ∑ i, t i = (∑ i, t i) / Fintype.card ι := by ring
    rw [e] at hJ
    have := mul_le_mul_of_nonneg_left hJ hn.le
    rwa [← mul_assoc, mul_one_div_cancel hn.ne', one_mul] at this


variable (K : CField)

/-! ## The places of `K` -/

noncomputable def placeFun :
    {w : InfinitePlace K.K // IsFix w} ⊕ (SPl K ⊕ SPl K) → InfinitePlace K.K
  | Sum.inl w => w.1
  | Sum.inr (Sum.inl σ) => σ.1
  | Sum.inr (Sum.inr σ) => tw σ.1

theorem placeFun_bijective : Function.Bijective (placeFun K) := by
  constructor
  · rintro (w | σ | σ) (w' | σ' | σ') h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact absurd w.2 (by rw [show w.1 = σ'.1 from h]; exact not_isFix_of_inS σ'.2)
    · exact absurd (isFix_tw_iff.1 (show IsFix (tw σ'.1) from (show w.1 = tw σ'.1 from h) ▸ w.2))
        (not_isFix_of_inS σ'.2)
    · exact absurd w'.2 (by rw [← show σ.1 = w'.1 from h]; exact not_isFix_of_inS σ.2)
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h)
    · exact absurd ((show σ.1 = tw σ'.1 from h) ▸ pref_of_inS σ.2) (not_pref_tw_of_inS σ'.2)
    · exact absurd (isFix_tw_iff.1 (show IsFix (tw σ.1) from (show tw σ.1 = w'.1 from h) ▸ w'.2))
        (not_isFix_of_inS σ.2)
    · exact absurd ((show tw σ.1 = σ'.1 from h) ▸ pref_of_inS σ'.2) (not_pref_tw_of_inS σ.2)
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (tw_injective h))
  · intro w
    by_cases h1 : IsFix w
    · exact ⟨Sum.inl ⟨w, h1⟩, rfl⟩
    by_cases h2 : InS w
    · exact ⟨Sum.inr (Sum.inl ⟨w, h2⟩), rfl⟩
    · have h3 : ¬ Pref w := fun h => (pref_iff.1 h).elim h1 h2
      exact ⟨Sum.inr (Sum.inr ⟨tw w, inS_tw_of_not_pref h3⟩), tw_tw w⟩

/-- The places of `K`: the fixed places, `S` and `S ∘ τ`. -/
noncomputable def placeEquiv :
    {w : InfinitePlace K.K // IsFix w} ⊕ (SPl K ⊕ SPl K) ≃ InfinitePlace K.K :=
  Equiv.ofBijective (placeFun K) (placeFun_bijective K)

theorem prod_places (f : InfinitePlace K.K → ℝ) :
    ∏ w, f w = (∏ w : {w : InfinitePlace K.K // IsFix w}, f w.1) *
      ∏ σ : SPl K, (f σ.1 * f (tw σ.1)) := by
  rw [← (placeEquiv K).prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type,
    Finset.prod_mul_distrib]
  rfl

theorem card_Fix : Fintype.card {w : InfinitePlace K.K // IsFix w} = sigE K := by
  have h := Fintype.card_congr (placeEquiv K)
  rw [Fintype.card_sum, Fintype.card_sum, card_SPl] at h
  obtain ⟨h1, h2, h3, h4⟩ := NonCM.signature_facts K
  have h5 := card_eq_nrRealPlaces_add_nrComplexPlaces K.K
  omega

/-! ## Signs and `U¹₊` -/

/-- The real places of the transversal (the Lorentzian places of `F`). -/
abbrev SRe : Type := {σ : SPl K // IsReal σ.1}

/-- The complex places of the transversal (the complex places of `F`). -/
abbrev SCx : Type := {σ : SPl K // ¬ IsReal σ.1}

theorem card_SRe : Fintype.card (SRe K) = sigL K := card_SReal K

theorem card_SCx : Fintype.card (SCx K) = sigS K := by
  rw [← card_SComplex K]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun σ => not_isReal_iff_isComplex)

variable {K}

/-- The real embedding at a real place. -/
noncomputable def rv (σ : SRe K) : K.K →+* ℝ := embedding_of_isReal σ.2

theorem abs_rv (σ : SRe K) (z : K.K) : |rv σ z| = σ.1.1 z := by
  rw [← Real.norm_eq_abs]; exact norm_embedding_of_isReal σ.2 z

theorem rv_unit_ne_zero (σ : SRe K) (u : (𝓞 K.K)ˣ) : rv σ ((u : 𝓞 K.K) : K.K) ≠ 0 := by
  rw [← abs_pos, abs_rv]
  exact Units.pos_at_place _ _

variable (K)

/-- The signs of a unit at the real places of the transversal. -/
noncomputable def sgn : (𝓞 K.K)ˣ →* (SRe K → ℤˣ) where
  toFun u σ := if 0 < rv σ ((u : 𝓞 K.K) : K.K) then 1 else -1
  map_one' := by ext σ; simp
  map_mul' u v := by
    ext σ
    have ha0 := rv_unit_ne_zero σ u
    have hb0 := rv_unit_ne_zero σ v
    simp only [Units.val_mul, map_mul, Pi.mul_apply]
    by_cases ha : 0 < rv σ ((u : 𝓞 K.K) : K.K) <;> by_cases hb : 0 < rv σ ((v : 𝓞 K.K) : K.K)
    · simp [ha, hb, mul_pos ha hb]
    · have hb' := lt_of_le_of_ne (not_lt.1 hb) hb0
      simp [ha, hb, not_lt.2 (mul_neg_of_pos_of_neg ha hb').le]
    · have ha' := lt_of_le_of_ne (not_lt.1 ha) ha0
      simp [ha, hb, not_lt.2 (mul_neg_of_neg_of_pos ha' hb).le]
    · have ha' := lt_of_le_of_ne (not_lt.1 ha) ha0
      have hb' := lt_of_le_of_ne (not_lt.1 hb) hb0
      simp [ha, hb, mul_pos_of_neg_of_neg ha' hb']

/-- `U¹₊`: the units of relative norm one that are positive at the real places of `S`. -/
noncomputable def U1plus : Subgroup (𝓞 K.K)ˣ := U1 K ⊓ (sgn K).ker

variable {K} in
theorem rv_pos_of_mem {u : (𝓞 K.K)ˣ} (hu : u ∈ U1plus K) (σ : SRe K) :
    0 < rv σ ((u : 𝓞 K.K) : K.K) := by
  have h := congrFun (MonoidHom.mem_ker.1 hu.2) σ
  by_contra hn
  have : (sgn K u) σ = -1 := if_neg hn
  rw [this, Pi.one_apply] at h
  exact absurd h (show ¬ ((-1 : ℤˣ) = 1) by decide)

theorem sq_mem_U1plus {u : (𝓞 K.K)ˣ} (hu : u ∈ U1 K) : u ^ 2 ∈ U1plus K := by
  refine ⟨pow_mem hu 2, ?_⟩
  show sgn K (u ^ 2) = 1
  rw [map_pow]
  ext σ
  simp [Int.units_sq]

/-- The lattice `Λ'₊ = pos(U¹₊)`. -/
noncomputable def posLatticePlus : Submodule ℤ (SPl K → ℝ) :=
  Submodule.map (pos K).toIntLinearMap (AddSubgroup.toIntSubmodule (U1plus K).toAddSubgroup)

variable {K} in
theorem mem_posLatticePlus {x : SPl K → ℝ} :
    x ∈ posLatticePlus K ↔ ∃ u ∈ U1plus K, pos K (Additive.ofMul u) = x := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Additive.toMul a, ha, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Additive.ofMul u, hu, rfl⟩

theorem posLatticePlus_le : posLatticePlus K ≤ posLattice K := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := mem_posLatticePlus.1 hx
  exact mem_posLattice.2 ⟨u, hu.1, rfl⟩

instance instDiscrete_posLatticePlus : DiscreteTopology (posLatticePlus K) := by
  rw [← SetLike.isDiscrete_iff_discreteTopology]
  exact (SetLike.isDiscrete_iff_discreteTopology.2 (instDiscrete_posLattice K)).mono
    (posLatticePlus_le K)

instance isZLattice_posLatticePlus : IsZLattice ℝ (posLatticePlus K) where
  span_top := by
    rw [eq_top_iff, ← span_posLattice K]
    refine Submodule.span_le.2 ?_
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_posLattice.1 hx
    have h2 : (2 : ℝ) • pos K (Additive.ofMul u) ∈
        Submodule.span ℝ (posLatticePlus K : Set (SPl K → ℝ)) := by
      refine Submodule.subset_span (mem_posLatticePlus.2 ⟨u ^ 2, sq_mem_U1plus K hu, ?_⟩)
      rw [ofMul_pow, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]; norm_num
    have := Submodule.smul_mem _ (2 : ℝ)⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at this

/-! ## Lemma `nc:lem:plus` (a): the index -/

theorem neg_one_mem_torsion : (-1 : (𝓞 K.K)ˣ) ∈ torsion K.K :=
  (CommGroup.mem_torsion _).2 (isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, by simp⟩)

theorem neg_one_notMem_U1plus (hl : 1 ≤ sigL K) : (-1 : (𝓞 K.K)ˣ) ∉ U1plus K := by
  intro h
  have hc : 0 < Fintype.card (SRe K) := by rw [card_SRe]; omega
  obtain ⟨σ⟩ := Fintype.card_pos_iff.1 hc
  have := rv_pos_of_mem h σ
  simp at this
  linarith

theorem relIndex_units_le (hl : 1 ≤ sigL K) :
    (U1plus K ⊔ torsion K.K).relIndex (U1 K) ≤ 2 ^ (sigL K - 1) := by
  have hT : U1plus K ⊔ torsion K.K ≤ U1 K := sup_le inf_le_left torsion_le_U1
  have h1 : (U1plus K).relIndex (U1 K) = Nat.card ((U1 K).map (sgn K)) := by
    unfold U1plus
    rw [Subgroup.inf_relIndex_left, Subgroup.relIndex_ker]
  have h2 : Nat.card ((U1 K).map (sgn K)) ≤ 2 ^ sigL K := by
    have h := Nat.card_le_card_of_injective (Subtype.val : (U1 K).map (sgn K) → (SRe K → ℤˣ))
      Subtype.val_injective
    rwa [Nat.card_eq_fintype_card (α := SRe K → ℤˣ), Fintype.card_fun, Fintype.card_units_int,
      card_SRe] at h
  have h3 : 0 < Nat.card ((U1 K).map (sgn K)) := Nat.card_pos
  have h4 := Subgroup.relIndex_mul_relIndex (U1plus K) (U1plus K ⊔ torsion K.K) (U1 K)
    le_sup_left hT
  have h5 : (U1plus K).relIndex (U1plus K ⊔ torsion K.K) ≠ 0 := by
    intro h0; rw [h0, zero_mul, h1] at h4; omega
  have h6 : (U1plus K).relIndex (U1plus K ⊔ torsion K.K) ≠ 1 := by
    intro h
    exact neg_one_notMem_U1plus K hl
      (Subgroup.relIndex_eq_one.1 h (Subgroup.mem_sup_right (neg_one_mem_torsion K)))
  have h7 : 2 ≤ (U1plus K).relIndex (U1plus K ⊔ torsion K.K) := by omega
  have h8 : 2 * (U1plus K ⊔ torsion K.K).relIndex (U1 K) ≤ 2 ^ sigL K := by
    calc 2 * (U1plus K ⊔ torsion K.K).relIndex (U1 K)
        ≤ (U1plus K).relIndex (U1plus K ⊔ torsion K.K) *
          (U1plus K ⊔ torsion K.K).relIndex (U1 K) := Nat.mul_le_mul_right _ h7
      _ = _ := h4
      _ = _ := h1
      _ ≤ _ := h2
  have h9 : 2 ^ sigL K = 2 * 2 ^ (sigL K - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, sigL K = m + 1 := ⟨sigL K - 1, by omega⟩
    rw [hm, pow_succ]; simp [mul_comm]
  omega

theorem relIndex_posLatticePlus :
    (posLatticePlus K).toAddSubgroup.relIndex (posLattice K).toAddSubgroup =
      (U1plus K ⊔ torsion K.K).relIndex (U1 K) := by
  rw [← AddSubgroup.relIndex_map_map_of_injective _ _ (f := (J K).toAddMonoidHom) (J_injective K)]
  have e1 : ((posLatticePlus K).toAddSubgroup).map (J K).toAddMonoidHom =
      (U1plus K).toAddSubgroup.map (logEmbedding K.K) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, hu, rfl⟩ := mem_posLatticePlus.1 hx
      exact ⟨Additive.ofMul u, hu, (J_pos hu.1).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨pos K a, mem_posLatticePlus.2 ⟨Additive.toMul a, ha, rfl⟩,
        J_pos (u := Additive.toMul a) ha.1⟩
  have e2 : ((posLattice K).toAddSubgroup).map (J K).toAddMonoidHom =
      (U1 K).toAddSubgroup.map (logEmbedding K.K) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, hu, rfl⟩ := mem_posLattice.1 hx
      exact ⟨Additive.ofMul u, hu, (J_pos hu).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨pos K a, mem_posLattice.2 ⟨Additive.toMul a, ha, rfl⟩,
        J_pos (u := Additive.toMul a) ha⟩
  rw [e1, e2, AddSubgroup.relIndex_map_map, logEmbedding_ker, ← OrderIso.map_sup,
    ← OrderIso.map_sup, ← Subgroup.relIndex_toAddSubgroup, sup_eq_left.2 torsion_le_U1]

/-- **Lemma `nc:lem:plus` (a)**: `covol(Λ'₊) ≤ 2^{l-1} covol(Λ')`. -/
theorem covolume_posLatticePlus_le (hl : 1 ≤ sigL K) :
    ZLattice.covolume (posLatticePlus K) ≤ 2 ^ (sigL K - 1) * regOne K := by
  have h := ZLattice.covolume_div_covolume_eq_relIndex (posLatticePlus K) (posLattice K)
    (posLatticePlus_le K)
  change _ / regOne K = _ at h
  rw [relIndex_posLatticePlus, div_eq_iff (regOne_pos K).ne'] at h
  rw [h]
  have := relIndex_units_le K hl
  have h' : (((U1plus K ⊔ torsion K.K).relIndex (U1 K) : ℕ) : ℝ) ≤ 2 ^ (sigL K - 1) := by
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right h' (regOne_pos K).le

/-! ## Lemma `nc:lem:plus` (b) -/

variable {K}

theorem place_sub_one_le (w : InfinitePlace K.K) (z : K.K) : w (z - 1) ≤ w z + 1 := by
  rw [← norm_embedding_eq, ← norm_embedding_eq w z, map_sub, map_one]
  calc ‖embedding w z - 1‖ ≤ ‖embedding w z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = _ := by simp

theorem tw_sub_one {u : (𝓞 K.K)ˣ} (hu : u ∈ U1 K) (w : InfinitePlace K.K) :
    tw w (((u : 𝓞 K.K) : K.K) - 1) * w ((u : 𝓞 K.K) : K.K) = w (((u : 𝓞 K.K) : K.K) - 1) := by
  rw [tw_apply, ← map_mul]
  have h := mul_conjK_of_mem_U1 hu
  have e : conjK K (((u : 𝓞 K.K) : K.K) - 1) * ((u : 𝓞 K.K) : K.K) =
      -(((u : 𝓞 K.K) : K.K) - 1) := by
    rw [map_sub, map_one]
    linear_combination h
  rw [e]
  exact w.1.map_neg _

/-- The factor of the place `σ ∈ S` in Lemma `nc:lem:plus` (b), in the coordinates of `Λ'`:
`2 sinh(|x_σ|/2)` at a real place, `(2 cosh(x_σ/4))²` at a complex place (`x_σ = 2 a_σ`). -/
noncomputable def gfac (x : SPl K → ℝ) (σ : SPl K) : ℝ :=
  if IsReal σ.1 then 2 * Real.sinh (|x σ| / 2) else (2 * Real.cosh (x σ / 4)) ^ 2

theorem gfac_nonneg (x : SPl K → ℝ) (σ : SPl K) : 0 ≤ gfac x σ := by
  unfold gfac
  split_ifs
  · exact mul_nonneg zero_le_two (Real.sinh_nonneg_iff.2 (by positivity))
  · positivity

theorem pair_le {u : (𝓞 K.K)ˣ} (hu : u ∈ U1plus K) (σ : SPl K) :
    σ.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult σ.1 * tw σ.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult (tw σ.1) ≤
      gfac (pos K (Additive.ofMul u)) σ ^ 2 := by
  rw [mult_tw (not_isFix_of_inS σ.2)]
  have hr : 0 < σ.1 ((u : 𝓞 K.K) : K.K) := Units.pos_at_place _ _
  have h1 := tw_sub_one hu.1 σ.1
  have h0 : 0 ≤ σ.1 (((u : 𝓞 K.K) : K.K) - 1) := apply_nonneg _ _
  have h0' : 0 ≤ tw σ.1 (((u : 𝓞 K.K) : K.K) - 1) := apply_nonneg _ _
  have htw : tw σ.1 (((u : 𝓞 K.K) : K.K) - 1) =
      σ.1 (((u : 𝓞 K.K) : K.K) - 1) / σ.1 ((u : 𝓞 K.K) : K.K) := by
    rw [eq_div_iff hr.ne', h1]
  by_cases hσ : IsReal σ.1
  · have hm : mult σ.1 = 1 := by simp [mult, hσ]
    have hpos := rv_pos_of_mem hu ⟨σ, hσ⟩
    have ha : σ.1 ((u : 𝓞 K.K) : K.K) = rv ⟨σ, hσ⟩ ((u : 𝓞 K.K) : K.K) := by
      rw [← abs_rv ⟨σ, hσ⟩, abs_of_pos hpos]
    have hb : σ.1 (((u : 𝓞 K.K) : K.K) - 1) = |rv ⟨σ, hσ⟩ ((u : 𝓞 K.K) : K.K) - 1| := by
      rw [← abs_rv ⟨σ, hσ⟩, map_sub, map_one]
    have hx : pos K (Additive.ofMul u) σ = Real.log (rv ⟨σ, hσ⟩ ((u : 𝓞 K.K) : K.K)) := by
      rw [pos_apply, hm, ← ha]; simp
    unfold gfac
    rw [if_pos hσ, hm, pow_one, pow_one, htw, hx, hb, ha]
    set r := rv ⟨σ, hσ⟩ ((u : 𝓞 K.K) : K.K)
    have e1 : |r - 1| * (|r - 1| / r) = (r - 1) ^ 2 / r := by
      rw [← mul_div_assoc, abs_mul_abs_self, sq]
    have e2 : (2 * Real.sinh (|Real.log r| / 2)) ^ 2 = (2 * Real.sinh (Real.log r / 2)) ^ 2 := by
      rcases abs_cases (Real.log r) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]
      · rw [h, neg_div, Real.sinh_neg]; ring
    rw [e1, e2, sq_sub_one_div hpos]
  · have hm : mult σ.1 = 2 := by simp [mult, hσ]
    have hx : pos K (Additive.ofMul u) σ / 4 = Real.log (σ.1 ((u : 𝓞 K.K) : K.K)) / 2 := by
      rw [pos_apply, hm]; push_cast; ring
    unfold gfac
    rw [if_neg hσ, hm, hx, ← sq_add_one_div hr, ← mul_pow, htw]
    set r := σ.1 ((u : 𝓞 K.K) : K.K)
    set q := σ.1 (((u : 𝓞 K.K) : K.K) - 1)
    have hq : q ≤ r + 1 := place_sub_one_le _ _
    have e : q * (q / r) = q ^ 2 / r := by rw [← mul_div_assoc, sq]
    rw [e]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hq 2) hr.le

/-- **Lemma `nc:lem:plus` (b)** (the paper's inequality is the case of the square root):
for `u ∈ U¹₊`, `u ≠ 1`, `1 ≤ (2^e ∏_{σ ∈ S} g_σ)²`. -/
theorem avoid_plus {u : (𝓞 K.K)ˣ} (hu : u ∈ U1plus K) (hne : u ≠ 1) :
    1 ≤ (2 ^ sigE K * ∏ σ, gfac (pos K (Additive.ofMul u)) σ) ^ 2 := by
  have h := NonCM.one_le_prod_sub_one K.K u hne
  rw [prod_places K (fun w => w (((u : 𝓞 K.K) : K.K) - 1) ^ mult w)] at h
  refine h.trans ?_
  rw [mul_pow, ← Finset.prod_pow]
  refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun σ _ => by positivity) fun σ _ => pair_le hu σ)
    (Finset.prod_nonneg fun σ _ => by positivity) (by positivity)
  calc ∏ w : {w : InfinitePlace K.K // IsFix w}, w.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult w.1
      ≤ ∏ _w : {w : InfinitePlace K.K // IsFix w}, (4 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_
        rw [(mult_of_isFix w.2).1]
        have h1 := place_sub_one_le w.1 ((u : 𝓞 K.K) : K.K)
        rw [place_eq_one_of_isFix hu.1 w.2] at h1
        have h0 : 0 ≤ w.1 (((u : 𝓞 K.K) : K.K) - 1) := apply_nonneg _ _
        nlinarith
    _ = (2 ^ sigE K) ^ 2 := by
        rw [Finset.prod_const, Finset.card_univ, card_Fix, ← pow_mul, mul_comm, pow_mul]
        norm_num

/-- On the body `𝔅` of the proof of Theorem `nc:thm:l1`, the product of the factors is at most
`(2 sinh(S/(2l)))^l (2 cosh(c/2))^{2s}`. -/
theorem prod_gfac_le (hl : 1 ≤ sigL K) {S c : ℝ} (x : SPl K → ℝ)
    (hS : ∑ σ : SRe K, |x σ.1| ≤ S) (hc : ∀ σ : SCx K, |x σ.1| ≤ 2 * c) :
    ∏ σ, gfac x σ ≤ (2 * Real.sinh (S / (2 * sigL K))) ^ sigL K *
      (2 * Real.cosh (c / 2)) ^ (2 * sigS K) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ : SPl K => IsReal σ.1)]
  have hne : Nonempty (SRe K) := Fintype.card_pos_iff.1 (by rw [card_SRe]; omega)
  have hlpos : (0 : ℝ) < sigL K := by exact_mod_cast hl
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun σ _ => gfac_nonneg _ _) (by
    have : 0 ≤ Real.sinh (S / (2 * sigL K)) := Real.sinh_nonneg_iff.2 (div_nonneg
      ((Finset.sum_nonneg fun σ _ => abs_nonneg _).trans hS) (by positivity))
    positivity)
  · have h1 : ∀ σ : SRe K, gfac x σ.1 = 2 * Real.sinh (|x σ.1| / 2) := fun σ => if_pos σ.2
    simp only [h1]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_SRe, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 := prod_sinh_le (fun σ : SRe K => |x σ.1| / 2) (fun σ => by positivity)
    rw [card_SRe] at h2
    refine h2.trans (pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 (div_nonneg
      (Finset.sum_nonneg fun σ _ => by positivity) hlpos.le)) (Real.sinh_le_sinh.2 ?_) _)
    rw [← Finset.sum_div, div_div]
    exact div_le_div_of_nonneg_right hS (by positivity)
  · have h1 : ∀ σ : SCx K, gfac x σ.1 = (2 * Real.cosh (x σ.1 / 4)) ^ 2 := fun σ => if_neg σ.2
    simp only [h1]
    calc ∏ σ : SCx K, (2 * Real.cosh (x σ.1 / 4)) ^ 2
        ≤ ∏ _σ : SCx K, (2 * Real.cosh (c / 2)) ^ 2 := by
          refine Finset.prod_le_prod₀ (fun σ _ => by positivity) fun σ _ => ?_
          refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ zero_le_two) 2
          rw [Real.cosh_le_cosh]
          have := hc σ
          rw [abs_div, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num),
            abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
          have hc0 : 0 ≤ c := by linarith [abs_nonneg (x σ.1)]
          rw [abs_of_nonneg hc0]
          linarith
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, card_SCx, ← pow_mul]

/-! ## The convex body and Minkowski's theorem -/

open MeasureTheory

variable (K)

/-- The body `𝔅` of the proof of Theorem `nc:thm:l1`, in the coordinates of `Λ'`. -/
def body (S c : ℝ) : Set (SPl K → ℝ) :=
  {x | ∑ σ : SRe K, |x σ.1| ≤ S ∧ ∀ σ : SCx K, |x σ.1| ≤ 2 * c}

theorem body_neg (S c : ℝ) : ∀ x ∈ body K S c, -x ∈ body K S c := by
  intro x hx
  simpa [body] using hx

theorem body_convex (S c : ℝ) : Convex ℝ (body K S c) := by
  intro x hx y hy a b ha hb hab
  have key : ∀ σ : SPl K, |(a • x + b • y) σ| ≤ a * |x σ| + b * |y σ| := by
    intro σ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x σ + b * y σ| ≤ |a * x σ| + |b * y σ| := abs_add_le _ _
      _ = a * |x σ| + b * |y σ| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  refine ⟨?_, fun σ => ?_⟩
  · calc ∑ σ : SRe K, |(a • x + b • y) σ.1| ≤ ∑ σ : SRe K, (a * |x σ.1| + b * |y σ.1|) :=
        Finset.sum_le_sum fun σ _ => key σ.1
      _ = a * ∑ σ : SRe K, |x σ.1| + b * ∑ σ : SRe K, |y σ.1| := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * S + b * S := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
        (mul_le_mul_of_nonneg_left hy.1 hb)
      _ = S := by rw [← add_mul, hab, one_mul]
  · calc |(a • x + b • y) σ.1| ≤ a * |x σ.1| + b * |y σ.1| := key σ.1
      _ ≤ a * (2 * c) + b * (2 * c) := add_le_add (mul_le_mul_of_nonneg_left (hx.2 σ) ha)
        (mul_le_mul_of_nonneg_left (hy.2 σ) hb)
      _ = 2 * c := by rw [← add_mul, hab, one_mul]

theorem volume_body (hl : 1 ≤ sigL K) {S c : ℝ} (hS : 0 ≤ S) (hc : 0 ≤ c) :
    volume (body K S c) =
      ENNReal.ofReal ((2 * S) ^ sigL K / (sigL K).factorial * (4 * c) ^ sigS K) := by
  have hne : Nonempty (SRe K) := Fintype.card_pos_iff.1 (by rw [card_SRe]; omega)
  have hmp := volume_preserving_piEquivPiSubtypeProd (fun _ : SPl K => ℝ) (fun σ => IsReal σ.1)
  have hset : body K S c = (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : SPl K => ℝ)
      (fun σ => IsReal σ.1)) ⁻¹' ({y : SRe K → ℝ | ∑ i, |y i| ≤ S} ×ˢ
        Metric.closedBall (0 : SCx K → ℝ) (2 * c)) := by
    ext x
    simp only [body, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, mem_closedBall_zero_iff,
      pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two hc), Real.norm_eq_abs]
    rfl
  have hB1 : MeasurableSet {y : SRe K → ℝ | ∑ i, |y i| ≤ S} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hv1 : volume {y : SRe K → ℝ | ∑ i, |y i| ≤ S} =
      ENNReal.ofReal S ^ sigL K * ENNReal.ofReal (2 ^ sigL K / (sigL K).factorial) := by
    have h := MeasureTheory.volume_sum_rpow_le (SRe K) (p := 1) le_rfl S
    have hs : {x : SRe K → ℝ | (∑ i, |x i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤ S} =
        {y : SRe K → ℝ | ∑ i, |y i| ≤ S} := by
      ext y; simp
    have hG1 : Real.Gamma (1 / 1 + 1) = 1 := by norm_num [Real.Gamma_two]
    have hG2 : Real.Gamma ((Fintype.card (SRe K) : ℝ) / 1 + 1) =
        ((Fintype.card (SRe K)).factorial : ℝ) := by
      rw [div_one]; exact Real.Gamma_nat_eq_factorial _
    rw [hs, hG1, hG2, mul_one, card_SRe] at h
    exact h
  have hv2 : volume (Metric.closedBall (0 : SCx K → ℝ) (2 * c)) =
      ENNReal.ofReal ((2 * (2 * c)) ^ sigS K) := by
    rw [Real.volume_pi_closedBall _ (mul_nonneg zero_le_two hc), card_SCx]
  rw [hset, hmp.measure_preimage (hB1.prod measurableSet_closedBall).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, hv1, hv2, ← ENNReal.ofReal_pow hS,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

open ZSpan in
/-- The first part of the proof of **Theorem `nc:thm:l1`**: `covol(Λ'₊) ≥ S^l (2c)^s / l!`. -/
theorem covolume_posLatticePlus_ge (hl : 1 ≤ sigL K) {S c : ℝ} (hS : 0 < S) (hc : 0 < c)
    (hcond : (2 * Real.sinh (S / (2 * sigL K))) ^ sigL K * (2 * Real.cosh (c / 2)) ^ (2 * sigS K) <
      1 / 2 ^ sigE K) :
    S ^ sigL K * (2 * c) ^ sigS K / (sigL K).factorial ≤ ZLattice.covolume (posLatticePlus K) := by
  by_contra hlt
  rw [not_le] at hlt
  have hfree := ZLattice.module_free ℝ (posLatticePlus K)
  have hfin := ZLattice.module_finite ℝ (posLatticePlus K)
  set b := Module.Free.chooseBasis ℤ (posLatticePlus K) with hb
  have fund : IsAddFundamentalDomain (posLatticePlus K).toAddSubgroup
      (fundamentalDomain (b.ofZLatticeBasis ℝ)) volume := ZLattice.isAddFundamentalDomain b volume
  have hcov := ZLattice.covolume_eq_measure_fundamentalDomain (posLatticePlus K) volume fund
  have hFfin : volume (fundamentalDomain (b.ofZLatticeBasis ℝ)) ≠ ⊤ :=
    (fundamentalDomain_isBounded _).measure_lt_top.ne
  have hμF : volume (fundamentalDomain (b.ofZLatticeBasis ℝ)) =
      ENNReal.ofReal (ZLattice.covolume (posLatticePlus K)) := by
    rw [hcov]; exact (ofReal_measureReal hFfin).symm
  have hcovpos : 0 < ZLattice.covolume (posLatticePlus K) := ZLattice.covolume_pos _ _
  have hvol : volume (fundamentalDomain (b.ofZLatticeBasis ℝ)) *
      2 ^ Module.finrank ℝ (SPl K → ℝ) < volume (body K S c) := by
    rw [hμF, volume_body K hl hS.le hc.le, Module.finrank_fintype_fun_eq_card, card_SPl,
      show (2 : ENNReal) ^ (sigL K + sigS K) = ENNReal.ofReal (2 ^ (sigL K + sigS K)) by
        rw [ENNReal.ofReal_pow zero_le_two]; simp,
      ← ENNReal.ofReal_mul hcovpos.le, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hf : (0 : ℝ) < (sigL K).factorial := by positivity
    have e : (2 * S) ^ sigL K / (sigL K).factorial * (4 * c) ^ sigS K =
        S ^ sigL K * (2 * c) ^ sigS K / (sigL K).factorial * 2 ^ (sigL K + sigS K) := by
      rw [show (4 : ℝ) * c = 2 * (2 * c) by ring, mul_pow, mul_pow 2 (2 * c), pow_add]
      ring
    rw [e]
    exact mul_lt_mul_of_pos_right hlt (by positivity)
  have hcount : Countable (posLatticePlus K).toAddSubgroup :=
    (inferInstance : Countable (posLatticePlus K))
  obtain ⟨x, hx0, hxB⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund
    (body_neg K S c) (body_convex K S c) hvol
  obtain ⟨u, hu, hux⟩ := mem_posLatticePlus.1 x.2
  have hne : u ≠ 1 := by
    rintro rfl
    apply hx0
    apply Subtype.ext
    rw [← hux]
    simp
  have h1 := avoid_plus hu hne
  rw [hux] at h1
  have h2 := prod_gfac_le hl (x : SPl K → ℝ) hxB.1 hxB.2
  have h3 : 0 ≤ ∏ σ, gfac (x : SPl K → ℝ) σ := Finset.prod_nonneg fun σ _ => gfac_nonneg _ _
  have h2e : (0 : ℝ) < 2 ^ sigE K := by positivity
  have h4 : 2 ^ sigE K * ∏ σ, gfac (x : SPl K → ℝ) σ < 1 := by
    have := lt_of_le_of_lt h2 hcond
    rw [lt_div_iff₀ h2e] at this
    linarith
  have h5 : 0 ≤ 2 ^ sigE K * ∏ σ, gfac (x : SPl K → ℝ) σ := mul_nonneg h2e.le h3
  nlinarith

/-- **Theorem `nc:thm:l1`**, the bound for the regulator: `Reg¹ ≥ 2^s 2^{1-l} S^l c^s / l!`. -/
theorem regOne_ge_minkowski (hl : 1 ≤ sigL K) {S c : ℝ} (hS : 0 < S) (hc : 0 < c)
    (hcond : (2 * Real.sinh (S / (2 * sigL K))) ^ sigL K * (2 * Real.cosh (c / 2)) ^ (2 * sigS K) <
      1 / 2 ^ sigE K) :
    2 * (2 ^ sigS K * S ^ sigL K * c ^ sigS K) / (2 ^ sigL K * (sigL K).factorial) ≤ regOne K := by
  have h1 := covolume_posLatticePlus_ge K hl hS hc hcond
  have h2 := (h1.trans (covolume_posLatticePlus_le K hl))
  have h9 : (2 : ℝ) ^ sigL K = 2 * 2 ^ (sigL K - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, sigL K = m + 1 := ⟨sigL K - 1, by omega⟩
    rw [hm, pow_succ]; simp [mul_comm]
  have hf : (0 : ℝ) < (sigL K).factorial := by positivity
  have hp : (0 : ℝ) < 2 ^ (sigL K - 1) := by positivity
  rw [h9, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hf] at h2
  calc 2 * (2 ^ sigS K * S ^ sigL K * c ^ sigS K) = 2 * (S ^ sigL K * (2 * c) ^ sigS K) := by
        rw [mul_pow]; ring
    _ ≤ 2 * (2 ^ (sigL K - 1) * regOne K * (sigL K).factorial) := by gcongr
    _ = _ := by ring

/-- **The statement `MinkowskiRegulator`** of `GapNonCM.lean` (Lemma `nc:lem:reg` (b), Lemma
`nc:lem:plus` and the Minkowski step of Theorem `nc:thm:l1`). -/
theorem minkowskiRegulator : NonCM.MinkowskiRegulator := by
  intro K hl S c hS hc hcond
  have h1 := regOne_ge_minkowski K hl hS hc hcond
  have h2 := regulator_relation K
  have h3 : (0 : ℝ) ≤ (NonCM.normUnitUnits K).index * regulator K.F :=
    mul_nonneg (Nat.cast_nonneg _) (regulator_pos K.F).le
  exact (mul_le_mul_of_nonneg_left h1 h3).trans h2

end Reg
end PartIII
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity PartIII Reg
#print axioms minkowskiRegulator
end AxiomCheck
