/-
# Part IV, `nc:eq:group` (analytic half): sums over elements of `𝔫₀` as sums over ideals of `𝒞`

Package `EQT*`; see the header of `EQTFinal.lean`. Paper: `hexagon/part4.tex`, `nc:eq:group` and
Lemma `nc:lem:G0`(b) (the function `G_{h₀}` is continuous for continuous `h₀`).

For `f : F_ℝ → ℂ` of bounded support, `Usum f (t) = ∑_{u ∈ U} f(u t)` is the function
`G_f` of `nc:eq:group` on `F_ℝ^×` (as a function of `t`, not of `(ϑ, ζ)`).

Proved here (axioms `propext`, `Classical.choice`, `Quot.sound`):
* `finite_units_move`: only finitely many units move a point of `{‖t‖ ≤ R', |N t| ≥ a'}` into
  the ball of radius `R` (the unit group acts properly on `F_ℝ^×`);
* `usum_continuousOn`: `Usum f` is continuous on `F_ℝ^×` for continuous `f` of bounded support
  (Lemma `nc:lem:G0`(b) for continuous `h₀`); `usum_unit`: it is `U`-invariant; `usum_support`;
* `nu_bridge` (**`nc:eq:group`**): `∑_{ν ∈ 𝔫₀, 𝔪_ν ∈ 𝒜} f(ν/λ) = ∑_{𝔪 ∈ 𝒜 ∩ 𝒞} (Usum f)(ν_𝔪/λ)`,
  `ν_𝔪` a generator of `𝔪 𝔫₀` (`gen`); the right side is written with
  `thetaFn Ψ x 𝔪 = Ψ(ν_𝔪/λ)` (`0` for `𝔪 ∉ 𝒞`), which for a character `ω` of `𝕋_F` is
  `EQO.thetaChar` (`thetaChar_eq_thetaFn`).
-/
import ArithmeticRigidity.PartIV.EQTRiemann

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding Metric Bornology
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQT

open PartIII EQ EQS EQO EQW

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## 1. The action of the units on `F_ℝ` -/

/-- The image of a unit in `F_ℝ`. -/
def eu (u : (𝓞 K.F)ˣ) : mixedSpace K.F := mixedEmbedding K.F ((u : 𝓞 K.F) : K.F)

/-- `G_f(t) = ∑_{u ∈ U} f(u t)`. -/
def Usum (f : mixedSpace K.F → ℂ) (t : mixedSpace K.F) : ℂ := ∑ᶠ u : (𝓞 K.F)ˣ, f (eu K u * t)

variable {K 𝔞}

theorem eu_mul (u v : (𝓞 K.F)ˣ) : eu K (u * v) = eu K u * eu K v := by
  unfold eu
  rw [Units.val_mul, ← map_mul]
  rfl

theorem norm_eu (u : (𝓞 K.F)ˣ) : mixedEmbedding.norm (eu K u) = 1 := mixedEmbedding.norm_unit u

theorem norm_eu_mul (u : (𝓞 K.F)ˣ) (t : mixedSpace K.F) :
    mixedEmbedding.norm (eu K u * t) = mixedEmbedding.norm t := by
  rw [map_mul, norm_eu, one_mul]

theorem eu_mul_mem_Om (u : (𝓞 K.F)ˣ) {t : mixedSpace K.F} (ht : t ∈ Om K) : eu K u * t ∈ Om K := by
  show mixedEmbedding.norm (eu K u * t) ≠ 0
  rw [norm_eu_mul]; exact ht

/-- **The units act properly on `F_ℝ^×`**: finitely many units move a point with `‖t‖ ≤ R'`,
`|N t| ≥ a' > 0` into the ball of radius `R`. -/
theorem finite_units_move (R R' : ℝ) {a' : ℝ} (ha : 0 < a') :
    {u : (𝓞 K.F)ˣ | ∃ t : mixedSpace K.F, ‖t‖ ≤ R' ∧ a' ≤ mixedEmbedding.norm t ∧
      ‖eu K u * t‖ ≤ R}.Finite := by
  set B : ℝ := max R' 1 with hB
  have hB1 : 1 ≤ B := le_max_right _ _
  set P₀ : ℝ := (B ^ 2) ^ Fintype.card (InfinitePlace K.F) with hP₀
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB1
  have hP₀pos : 0 < P₀ := by positivity
  set q : ℝ := a' / P₀ with hq
  have hq0 : 0 < q := div_pos ha hP₀pos
  set q' : ℝ := min q 1 with hq'
  have hq'0 : 0 < q' := lt_min hq0 one_pos
  refine (EQS.finite_units_le K.F (R / q')).subset ?_
  rintro u ⟨t, h1, h2, h3⟩ w
  have hmB : ∀ w' : InfinitePlace K.F, normAtPlace w' t ≤ B := fun w' =>
    (normAtPlace_le_norm' K.F w' t).trans (h1.trans (le_max_left _ _))
  have hprod : mixedEmbedding.norm t = normAtPlace w t ^ mult w *
      ∏ w' ∈ Finset.univ.erase w, normAtPlace w' t ^ mult w' := by
    rw [mixedEmbedding.norm_apply]
    exact (Finset.mul_prod_erase Finset.univ (fun w' => normAtPlace w' t ^ mult w')
      (Finset.mem_univ w)).symm
  have hrest0 : 0 ≤ ∏ w' ∈ Finset.univ.erase w, normAtPlace w' t ^ mult w' :=
    Finset.prod_nonneg fun w' _ => pow_nonneg (normAtPlace_nonneg _ _) _
  have hrest : ∏ w' ∈ Finset.univ.erase w, normAtPlace w' t ^ mult w' ≤ P₀ := by
    calc ∏ w' ∈ Finset.univ.erase w, normAtPlace w' t ^ mult w'
        ≤ ∏ _w' ∈ Finset.univ.erase w, B ^ 2 := by
          refine Finset.prod_le_prod₀ (fun w' _ => pow_nonneg (normAtPlace_nonneg _ _) _)
            fun w' _ => ?_
          refine (pow_le_pow_left₀ (normAtPlace_nonneg _ _) (hmB w') _).trans
            (pow_le_pow_right₀ hB1 ?_)
          unfold mult; split_ifs <;> norm_num
      _ = (B ^ 2) ^ (Finset.univ.erase w).card := Finset.prod_const _
      _ ≤ P₀ := pow_le_pow_right₀ hB2 (Finset.card_le_univ _)
  have hm0 : 0 ≤ normAtPlace w t := normAtPlace_nonneg _ _
  have hqm : q ≤ normAtPlace w t ^ mult w := by
    rw [hq, div_le_iff₀ hP₀pos]
    calc a' ≤ mixedEmbedding.norm t := h2
      _ = _ := hprod
      _ ≤ normAtPlace w t ^ mult w * P₀ := mul_le_mul_of_nonneg_left hrest (pow_nonneg hm0 _)
  have hq'm : q' ≤ normAtPlace w t := by
    by_contra hcon
    have hlt := not_le.1 hcon
    have hm1 : normAtPlace w t ≤ 1 := hlt.le.trans (min_le_right _ _)
    have := pow_le_of_le_one hm0 hm1 (mult_ne_zero (w := w))
    have := min_le_left q 1
    linarith
  have h4 : w ((u : 𝓞 K.F) : K.F) * normAtPlace w t ≤ R := by
    have := (normAtPlace_le_norm' K.F w (eu K u * t)).trans h3
    rwa [map_mul, eu, normAtPlace_apply] at this
  show w ((u : 𝓞 K.F) : K.F) ≤ R / q'
  rw [le_div_iff₀ hq'0]
  exact (mul_le_mul_of_nonneg_left hq'm (apply_nonneg _ _)).trans h4

theorem usum_support_finite {f : mixedSpace K.F → ℂ} {R : ℝ} (hR : ∀ t, f t ≠ 0 → ‖t‖ ≤ R)
    {t : mixedSpace K.F} (ht : t ∈ Om K) :
    (Function.support fun u : (𝓞 K.F)ˣ => f (eu K u * t)).Finite := by
  have h0 : 0 < mixedEmbedding.norm t :=
    lt_of_le_of_ne (mixedEmbedding.norm_nonneg _) (Ne.symm ht)
  refine (finite_units_move R ‖t‖ h0).subset fun u hu => ⟨t, le_rfl, le_rfl, hR _ hu⟩

/-- **`G_f` is continuous on `F_ℝ^×`** for continuous `f` of bounded support. -/
theorem usum_continuousOn {f : mixedSpace K.F → ℂ} (hf : Continuous f) {R : ℝ}
    (hR : ∀ t, f t ≠ 0 → ‖t‖ ≤ R) : ContinuousOn (Usum K f) (Om K) := by
  intro t₀ ht₀
  apply ContinuousAt.continuousWithinAt
  have hN0 : 0 < mixedEmbedding.norm t₀ :=
    lt_of_le_of_ne (mixedEmbedding.norm_nonneg _) (Ne.symm ht₀)
  have hfin := finite_units_move (K := K) R (‖t₀‖ + 1) (half_pos hN0)
  have hev : ∀ᶠ t in 𝓝 t₀, Usum K f t = ∑ u ∈ hfin.toFinset, f (eu K u * t) := by
    have h1 : ∀ᶠ t in 𝓝 t₀, ‖t‖ < ‖t₀‖ + 1 :=
      (isOpen_lt (_root_.continuous_norm (E := mixedSpace K.F)) continuous_const).mem_nhds
        (show ‖t₀‖ < ‖t₀‖ + 1 from lt_add_one _)
    have h2 : ∀ᶠ t in 𝓝 t₀, mixedEmbedding.norm t₀ / 2 < mixedEmbedding.norm t :=
      (isOpen_lt continuous_const (mixedEmbedding.continuous_norm K.F)).mem_nhds
        (show mixedEmbedding.norm t₀ / 2 < mixedEmbedding.norm t₀ from half_lt_self hN0)
    filter_upwards [h1, h2] with t ht1 ht2
    have hsub : Function.support (fun u : (𝓞 K.F)ˣ => f (eu K u * t)) ⊆
        (hfin.toFinset : Set (𝓞 K.F)ˣ) := by
      intro u hu
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨t, ht1.le, ht2.le, hR _ hu⟩
    exact finsum_eq_sum_of_support_subset (fun u : (𝓞 K.F)ˣ => f (eu K u * t)) hsub
  refine ContinuousAt.congr ?_ (hev.mono fun t ht => ht.symm)
  exact (continuous_finsetSum _ fun u _ =>
    hf.comp (continuous_const.mul continuous_id)).continuousAt

/-- `G_f` is `U`-invariant. -/
theorem usum_unit (f : mixedSpace K.F → ℂ) (v : (𝓞 K.F)ˣ) (t : mixedSpace K.F) :
    Usum K f (eu K v * t) = Usum K f t := by
  unfold Usum
  rw [← finsum_comp_equiv (Equiv.mulRight v) (f := fun u => f (eu K u * t))]
  refine finsum_congr fun u => ?_
  rw [Equiv.coe_mulRight, eu_mul, mul_assoc]

theorem usum_support {f : mixedSpace K.F → ℂ} {a₀ b : ℝ}
    (h : ∀ s, f s ≠ 0 → a₀ ≤ mixedEmbedding.norm s ∧ mixedEmbedding.norm s ≤ b)
    {t : mixedSpace K.F} (ht : Usum K f t ≠ 0) :
    a₀ ≤ mixedEmbedding.norm t ∧ mixedEmbedding.norm t ≤ b := by
  obtain ⟨u, hu⟩ : ∃ u : (𝓞 K.F)ˣ, f (eu K u * t) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply ht
    unfold Usum
    simp [hcon]
  have := h _ hu
  rwa [norm_eu_mul] at this

/-- `G_{f σ} = G_f σ` for a `U`-invariant `σ`. -/
theorem usum_mul_inv (f σ : mixedSpace K.F → ℂ) {t : mixedSpace K.F}
    (hσ : ∀ u : (𝓞 K.F)ˣ, σ (eu K u * t) = σ t) :
    Usum K (fun s => f s * σ s) t = Usum K f t * σ t := by
  unfold Usum
  rw [finsum_mul]
  exact finsum_congr fun u => by
    show f (eu K u * t) * σ (eu K u * t) = _
    rw [hσ u]

/-! ## 2. Generators of `𝔪 𝔫₀` -/

variable (K 𝔞)

/-- `𝔪 ∈ 𝒞`: `𝔪 𝔫₀` is principal. -/
def IsPr (𝔪 : Ideal (𝓞 K.F)) : Prop :=
  ∃ ν : K.F, (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν

/-- A generator `ν_𝔪` of `𝔪 𝔫₀` (the one chosen in `EQO.thetaChar`). -/
def gen (𝔪 : Ideal (𝓞 K.F)) : K.F :=
  if h : ∃ ν : K.F, (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν then h.choose else 0

/-- `Ψ(ν_𝔪/λ)` for `𝔪 ∈ 𝒞`, and `0` for `𝔪 ∉ 𝒞`. -/
def thetaFn (Ψ : mixedSpace K.F → ℂ) (x : ℝ) (𝔪 : Ideal (𝓞 K.F)) : ℂ :=
  if IsPr K 𝔞 𝔪 then Ψ (pt K x (gen K 𝔞 𝔪)) else 0

variable {K 𝔞}

theorem gen_spec {𝔪 : Ideal (𝓞 K.F)} (h : IsPr K 𝔞 𝔪) :
    (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ (gen K 𝔞 𝔪) := by
  have h' : ∃ ν : K.F, (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν := h
  unfold gen
  rw [dite_eq_left h']
  exact h'.choose_spec

theorem gen_ne_zero (h𝔞 : 𝔞 ≠ 0) {𝔪 : Ideal (𝓞 K.F)} (h𝔪 : 𝔪 ≠ ⊥) (h : IsPr K 𝔞 𝔪) :
    gen K 𝔞 𝔪 ≠ 0 := by
  intro h0
  have h1 := gen_spec h
  rw [h0, map_zero] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact h𝔪 (FractionalIdeal.coeIdeal_eq_zero.1 h2)
  · exact n0_ne_zero K 𝔞 h𝔞 h2

theorem pt_unit_mul (x : ℝ) (u : (𝓞 K.F)ˣ) (ν : K.F) :
    pt K x (((u : 𝓞 K.F) : K.F) * ν) = eu K u * pt K x ν := by
  rw [pt_eq, pt_eq, map_mul, mul_smul_comm]
  rfl

theorem pt_mem_Om {x : ℝ} (hx : 0 < x) {ν : K.F} (hν : ν ≠ 0) : pt K x ν ∈ Om K := by
  rw [pt_eq]
  exact smul_mem_Om (inv_pos.2 (EQ.lam_pos K hx)) (emb_mem_Om hν)

/-- For a character `ω` of `𝕋_F`: `thetaFn ω = thetaChar ω`. -/
theorem thetaChar_eq_thetaFn (h𝔞 : 𝔞 ≠ 0) {ω : mixedSpace K.F → ℂ} (hω : IsInfChar0 K ω)
    {x : ℝ} (hx : 0 < x) {𝔪 : Ideal (𝓞 K.F)} (h𝔪 : 𝔪 ≠ ⊥) :
    thetaChar K 𝔞 ω 𝔪 = thetaFn K 𝔞 ω x 𝔪 := by
  unfold thetaChar thetaFn
  by_cases h : IsPr K 𝔞 𝔪
  · have h' : ∃ ν : K.F, (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν := h
    rw [dite_eq_left h', ite_eq_left h, pt_eq,
      hω.2 _ _ (inv_pos.2 (EQ.lam_pos K hx)) (emb_mem_Om (gen_ne_zero h𝔞 h𝔪 h))]
    unfold gen
    rw [dite_eq_left h']
  · have h' : ¬ ∃ ν : K.F, (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν := h
    rw [dite_eq_right h', ite_eq_right h]

/-! ## 3. `nc:eq:group` -/

/-- **`nc:eq:group`**: `∑_{ν ∈ 𝔫₀, 𝔪_ν ∈ 𝒜} f(ν/λ) = ∑_{𝔪 ∈ 𝒜 ∩ 𝒞} G_f(ν_𝔪/λ)`. -/
theorem nu_bridge (h𝔞 : 𝔞 ≠ 0) {𝒜 : Set (Ideal (𝓞 K.F))} (h𝒜 : ∀ 𝔪 ∈ 𝒜, 𝔪 ≠ ⊥) {x : ℝ}
    (hx : 0 < x) {f : mixedSpace K.F → ℂ} {R : ℝ} (hR : ∀ t, f t ≠ 0 → ‖t‖ ≤ R) :
    ∑ᶠ ν ∈ withIdeal K 𝔞 𝒜, f (pt K x ν) = ∑ᶠ 𝔪 ∈ 𝒜, thetaFn K 𝔞 (Usum K f) x 𝔪 := by
  set P : Set (Ideal (𝓞 K.F) × (𝓞 K.F)ˣ) := {p | p.1 ∈ 𝒜 ∧ IsPr K 𝔞 p.1} with hP
  set Φ : Ideal (𝓞 K.F) × (𝓞 K.F)ˣ → K.F := fun p => ((p.2 : 𝓞 K.F) : K.F) * gen K 𝔞 p.1 with hΦ
  have hspan : ∀ p ∈ P, (p.1 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ (Φ p) := by
    rintro p ⟨hp1, hp2⟩
    rw [gen_spec hp2]
    exact (spanSingleton_eq_iff_unit (gen_ne_zero h𝔞 (h𝒜 _ hp1) hp2)).2 ⟨p.2, rfl⟩
  have himg : Φ '' P = withIdeal K 𝔞 𝒜 := by
    ext ν
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, hp.1, hspan p hp⟩
    · rintro ⟨𝔪, h𝔪, h⟩
      have hpr : IsPr K 𝔞 𝔪 := ⟨ν, h⟩
      obtain ⟨u, hu⟩ := (spanSingleton_eq_iff_unit (gen_ne_zero h𝔞 (h𝒜 _ h𝔪) hpr)).1
        ((gen_spec hpr).symm.trans h)
      exact ⟨(𝔪, u), ⟨h𝔪, hpr⟩, hu.symm⟩
  have hinj : Set.InjOn Φ P := by
    rintro ⟨𝔪, u⟩ hp ⟨𝔪', u'⟩ hp' h
    have h1 := hspan _ hp
    have h2 := hspan _ hp'
    rw [h] at h1
    have h𝔪 : 𝔪 = 𝔪' := mIdeal_unique h𝔞 h1 h2
    subst h𝔪
    have := orbit_injective (gen_ne_zero h𝔞 (h𝒜 _ hp.1) hp.2) h
    exact congrArg (Prod.mk 𝔪) this
  rw [← himg, finsum_mem_image hinj, finsum_mem_def, finsum_mem_def]
  have hfin : (Function.support (P.indicator fun p => f (pt K x (Φ p)))).Finite := by
    have hT : PlaceBounded K (closedBall (0 : mixedSpace K.F) R) :=
      placeBounded_of_bounded isBounded_closedBall
    refine Set.Finite.of_finite_image ((dilSet_finite K 𝔞 (withIdeal K 𝔞 𝒜) hx Set.univ hT).subset
      ?_) (hinj.mono fun p hp => ?_)
    · rintro ν ⟨p, hp, rfl⟩
      have hpP : p ∈ P := by
        by_contra hn
        exact hp (Set.indicator_of_notMem hn _)
      rw [Function.mem_support, Set.indicator_of_mem hpP] at hp
      rw [dilSet_withIdeal]
      exact ⟨himg ▸ Set.mem_image_of_mem Φ hpP, mem_closedBall_zero_iff.2 (hR _ hp)⟩
    · by_contra hn
      exact hp (Set.indicator_of_notMem hn _)
  rw [finsum_curry _ hfin]
  refine finsum_congr fun 𝔪 => ?_
  by_cases h1 : 𝔪 ∈ 𝒜
  · rw [Set.indicator_of_mem h1]
    unfold thetaFn
    by_cases h2 : IsPr K 𝔞 𝔪
    · rw [ite_eq_left h2]
      unfold Usum
      refine finsum_congr fun u => ?_
      have : (𝔪, u) ∈ P := ⟨h1, h2⟩
      rw [Set.indicator_of_mem this, hΦ]
      simp only
      rw [pt_unit_mul]
    · rw [ite_eq_right h2]
      have : ∀ u : (𝓞 K.F)ˣ, (P.indicator fun p => f (pt K x (Φ p))) (𝔪, u) = 0 := fun u =>
        Set.indicator_of_notMem (fun hp : (𝔪, u) ∈ P => h2 hp.2) _
      simp [this]
  · rw [Set.indicator_of_notMem h1]
    have : ∀ u : (𝓞 K.F)ˣ, (P.indicator fun p => f (pt K x (Φ p))) (𝔪, u) = 0 := fun u =>
      Set.indicator_of_notMem (fun hp : (𝔪, u) ∈ P => h1 hp.1) _
    simp [this]

end
end EQT
end PartIV
end ArithmeticRigidity
