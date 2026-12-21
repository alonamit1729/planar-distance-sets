/-
# Part IV, Step 2 of Proposition `nc:prop:onecell`: test functions on `F_ℝ` and their sums over
the orbits of the units

Paper: `hexagon/part4.tex`, the function `G_{h₀}` before `nc:eq:group`, Lemma `nc:lem:G0`(a) and the
"uniform continuity in `ζ`" of the proof of Lemma `nc:lem:weak`. See `EQVFinal.lean`.

* `TestFn q`: `q : F_ℝ → ℝ` continuous, vanishing outside a set `{r ≤ N ≤ R, ‖t‖ ≤ B}`, `r > 0`;
* `sym q t = ∑_{u ∈ U} q(u t)` (`G_{q}` as a function on `F_ℝ^×`): `U`-invariant (`sym_um`),
  continuous on `{N ≠ 0}` (`continuousOn_sym`; the sum is locally finite: `finite_units_near`);
* `exists_um_norm_le`: every `t ∈ F_ℝ^×` has a `U`-translate with `‖u t‖ ≤ C N(t)^{1/g}`
  (Dirichlet's unit theorem in the form of Mathlib's fundamental cone);
* `sym_unif`: uniform continuity of `sym q` along rays, uniformly on `{a ≤ N ≤ b}`:
  `|sym q (s t) - sym q t| ≤ ε` for `1 ≤ s ≤ 1 + δ`.

No hypotheses. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.EQTGroup

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQV

open PartIII EQ EQS EQO EQW EQT

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-- The action of a unit `u ∈ U` on `F_ℝ`. -/
def um (u : (𝓞 K.F)ˣ) (t : mixedSpace K.F) : mixedSpace K.F :=
  mixedEmbedding K.F ((u : 𝓞 K.F) : K.F) * t

variable {K}

theorem um_mul (u u' : (𝓞 K.F)ˣ) (t : mixedSpace K.F) : um K (u * u') t = um K u (um K u' t) := by
  unfold um
  rw [Units.val_mul]
  push_cast
  rw [map_mul, mul_assoc]

theorem um_one (t : mixedSpace K.F) : um K 1 t = t := by
  unfold um
  rw [Units.val_one]
  push_cast
  rw [map_one, one_mul]

theorem norm_um (u : (𝓞 K.F)ˣ) (t : mixedSpace K.F) :
    mixedEmbedding.norm (um K u t) = mixedEmbedding.norm t := by
  unfold um
  rw [map_mul, mixedEmbedding.norm_unit, one_mul]

theorem um_smul (u : (𝓞 K.F)ˣ) (c : ℝ) (t : mixedSpace K.F) : um K u (c • t) = c • um K u t := by
  unfold um
  rw [mul_smul_comm]

theorem normAtPlace_um (ρ : InfinitePlace K.F) (u : (𝓞 K.F)ˣ) (t : mixedSpace K.F) :
    normAtPlace ρ (um K u t) = ρ ((u : 𝓞 K.F) : K.F) * normAtPlace ρ t := by
  unfold um
  rw [map_mul, normAtPlace_apply]

theorem continuous_um (u : (𝓞 K.F)ˣ) : Continuous (um K u) := continuous_const.mul continuous_id

theorem um_mem_Om (u : (𝓞 K.F)ˣ) {t : mixedSpace K.F} (ht : t ∈ Om K) : um K u t ∈ Om K := by
  show mixedEmbedding.norm (um K u t) ≠ 0
  rw [norm_um]; exact ht

theorem normAtPlace_le_norm (ρ : InfinitePlace K.F) (x : mixedSpace K.F) :
    normAtPlace ρ x ≤ ‖x‖ := by
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w => normAtPlace w x) (Finset.mem_univ ρ)

/-- Finitely many units have all their absolute values at most `R`. -/
theorem finite_units_bdd (R : ℝ) :
    {u : (𝓞 K.F)ˣ | ∀ ρ : InfinitePlace K.F, ρ ((u : 𝓞 K.F) : K.F) ≤ R}.Finite := by
  have h := NumberField.Embeddings.finite_of_norm_le K.F ℂ R
  refine (h.preimage (f := fun u : (𝓞 K.F)ˣ => ((u : 𝓞 K.F) : K.F)) ?_).subset ?_
  · intro u _ u' _ huu
    exact Units.ext (RingOfIntegers.coe_injective huu)
  · intro u hu
    exact ⟨RingOfIntegers.isIntegral_coe _, (InfinitePlace.le_iff_le _ R).1 hu⟩

/-- **Local finiteness of the orbit sum**: near a point of `F_ℝ^×` only finitely many units move
a point into a bounded set. -/
theorem finite_units_near {t₀ : mixedSpace K.F} (ht₀ : t₀ ∈ Om K) (B : ℝ) :
    ∃ W : Set (mixedSpace K.F), IsOpen W ∧ t₀ ∈ W ∧
      {u : (𝓞 K.F)ˣ | ∃ t ∈ W, ‖um K u t‖ ≤ B}.Finite := by
  have hpos : ∀ ρ : InfinitePlace K.F, 0 < normAtPlace ρ t₀ := fun ρ =>
    lt_of_le_of_ne (normAtPlace_nonneg ρ t₀) (Ne.symm (mixedEmbedding.norm_ne_zero_iff.1 ht₀ ρ))
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ ρ : InfinitePlace K.F, m ≤ normAtPlace ρ t₀ := by
    refine ⟨Finset.univ.inf' Finset.univ_nonempty fun ρ => normAtPlace ρ t₀, ?_, fun ρ =>
      Finset.inf'_le _ (Finset.mem_univ ρ)⟩
    rw [Finset.lt_inf'_iff]
    exact fun ρ _ => hpos ρ
  refine ⟨⋂ ρ : InfinitePlace K.F, {t | m / 2 < normAtPlace ρ t}, ?_, ?_, ?_⟩
  · exact isOpen_iInter_of_finite fun ρ =>
      isOpen_lt continuous_const (mixedEmbedding.continuous_normAtPlace ρ)
  · exact Set.mem_iInter.2 fun ρ => lt_of_lt_of_le (half_lt_self hm0) (hm ρ)
  · refine (finite_units_bdd (K := K) (2 * |B| / m)).subset ?_
    rintro u ⟨t, ht, hB⟩ ρ
    have h1 : m / 2 < normAtPlace ρ t := Set.mem_iInter.1 ht ρ
    have h2 : ρ ((u : 𝓞 K.F) : K.F) * normAtPlace ρ t ≤ |B| := by
      rw [← normAtPlace_um]
      exact (normAtPlace_le_norm ρ _).trans (hB.trans (le_abs_self B))
    have h3 : 0 ≤ ρ ((u : 𝓞 K.F) : K.F) := apply_nonneg ρ _
    rw [le_div_iff₀ hm0]
    nlinarith

variable (K)

/-- **Test functions**: continuous functions on `F_ℝ` that vanish outside a set
`{r ≤ N ≤ R, ‖t‖ ≤ B}` with `r > 0` (continuous functions with compact support in `F_ℝ^×`). -/
def TestFn (q : mixedSpace K.F → ℝ) : Prop :=
  Continuous q ∧ ∃ r R B : ℝ, 0 < r ∧ ∀ t, q t ≠ 0 →
    r ≤ mixedEmbedding.norm t ∧ mixedEmbedding.norm t ≤ R ∧ ‖t‖ ≤ B

/-- `∑_{u ∈ U} q(u t)`: the function `G_q` of the paper, as a `U`-invariant function on `F_ℝ^×`. -/
def sym (q : mixedSpace K.F → ℝ) (t : mixedSpace K.F) : ℝ := ∑ᶠ u : (𝓞 K.F)ˣ, q (um K u t)

variable {K}

theorem sym_um (q : mixedSpace K.F → ℝ) (u₀ : (𝓞 K.F)ˣ) (t : mixedSpace K.F) :
    sym K q (um K u₀ t) = sym K q t := by
  unfold sym
  have := finsum_comp_equiv (Equiv.mulRight u₀) (f := fun u : (𝓞 K.F)ˣ => q (um K u t))
  rw [← this]
  exact finsum_congr fun u => by rw [Equiv.coe_mulRight, um_mul]

theorem sym_eq_zero {q : mixedSpace K.F → ℝ} {t : mixedSpace K.F}
    (h : ∀ u : (𝓞 K.F)ˣ, q (um K u t) = 0) : sym K q t = 0 := by
  unfold sym
  rw [finsum_congr h, finsum_zero]

/-- `sym q` vanishes where `N` is outside `[r, R]`. -/
theorem sym_support {q : mixedSpace K.F → ℝ} {r R : ℝ}
    (hq : ∀ t, q t ≠ 0 → r ≤ mixedEmbedding.norm t ∧ mixedEmbedding.norm t ≤ R)
    {t : mixedSpace K.F} (h : sym K q t ≠ 0) :
    r ≤ mixedEmbedding.norm t ∧ mixedEmbedding.norm t ≤ R := by
  by_contra hcon
  refine h (sym_eq_zero fun u => ?_)
  by_contra hne
  have := hq _ hne
  rw [norm_um] at this
  exact hcon this

theorem continuousOn_sym {q : mixedSpace K.F → ℝ} (hq : TestFn K q) :
    ContinuousOn (sym K q) (Om K) := by
  obtain ⟨hc, r, R, B, hr, hsupp⟩ := hq
  intro t₀ ht₀
  obtain ⟨W, hWo, ht₀W, hfin⟩ := finite_units_near ht₀ B
  have heq : ∀ t ∈ W, sym K q t = ∑ u ∈ hfin.toFinset, q (um K u t) := by
    intro t ht
    unfold sym
    refine finsum_eq_sum_of_support_subset _ fun u hu => ?_
    rw [Function.mem_support] at hu
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact ⟨t, ht, (hsupp _ hu).2.2⟩
  have hcont : Continuous fun t => ∑ u ∈ hfin.toFinset, q (um K u t) :=
    continuous_finsetSum _ fun u _ => hc.comp (continuous_um u)
  refine ContinuousAt.continuousWithinAt ?_
  refine hcont.continuousAt.congr ?_
  filter_upwards [hWo.mem_nhds ht₀W] with t ht
  exact (heq t ht).symm

variable (K)

/-- Every `t ∈ F_ℝ^×` has a translate by a unit with `‖u t‖ ≤ C N(t)^{1/g}`. -/
theorem exists_um_norm_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Om K, ∃ u : (𝓞 K.F)ˣ,
    ‖um K u t‖ ≤ C * mixedEmbedding.norm t ^ ((1 : ℝ) / (Module.finrank ℚ K.F : ℝ)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (fundamentalCone.isBounded_normLeOne K.F)
  refine ⟨|C|, abs_nonneg C, fun t ht => ?_⟩
  obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem (K := K.F) ht
  refine ⟨u, ?_⟩
  set y : mixedSpace K.F := u • t with hy
  have hyu : y = um K u t := by rw [hy, unitSMul_smul]; rfl
  have hy0 : 0 < mixedEmbedding.norm y := fundamentalCone.norm_pos_of_mem hu
  set c : ℝ := (mixedEmbedding.norm y) ^ (-(1 : ℝ) / (Module.finrank ℚ K.F : ℝ)) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hy0 _
  have hn : mixedEmbedding.norm (c • y) = 1 := by
    rw [mixedEmbedding.norm_smul, abs_of_pos hc0, hc, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne'), Real.rpow_neg_one,
      inv_mul_cancel₀ hy0.ne']
  have h1 : ‖c • y‖ ≤ C := hC _ ⟨fundamentalCone.smul_mem_of_mem hu hc0.ne', hn.le⟩
  rw [_root_.norm_smul, Real.norm_of_nonneg hc0.le] at h1
  have h2 : c⁻¹ = mixedEmbedding.norm t ^ ((1 : ℝ) / (Module.finrank ℚ K.F : ℝ)) := by
    rw [hc, ← Real.rpow_neg hy0.le, hyu, norm_um]
    congr 1; ring
  rw [← hyu, ← h2]
  calc ‖y‖ = c⁻¹ * (c * ‖y‖) := by field_simp
    _ ≤ c⁻¹ * C := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hc0).le
    _ ≤ c⁻¹ * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) (inv_pos.2 hc0).le
    _ = |C| * c⁻¹ := mul_comm _ _

variable {K}

/-- **Uniform continuity along rays**: for a continuous `U`-invariant function `Q` on `F_ℝ^×`,
`|Q(s t) - Q(t)| ≤ ε` for `a ≤ N(t) ≤ b`, `1 ≤ s ≤ 1 + δ`. -/
theorem unif_ray {Q : mixedSpace K.F → ℝ} (hQ : ContinuousOn Q (Om K))
    (hU : ∀ (u : (𝓞 K.F)ˣ) (t : mixedSpace K.F), Q (um K u t) = Q t) {a b : ℝ} (ha : 0 < a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : mixedSpace K.F, a ≤ mixedEmbedding.norm t → mixedEmbedding.norm t ≤ b →
      ∀ s : ℝ, 1 ≤ s → s ≤ 1 + δ → |Q (s • t) - Q t| ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := exists_um_norm_le K
  set n : ℝ := (Module.finrank ℚ K.F : ℝ) with hn
  set Kc : Set (mixedSpace K.F) := {z | ‖z‖ ≤ C * b ^ ((1 : ℝ) / n) ∧
    a ≤ mixedEmbedding.norm z ∧ mixedEmbedding.norm z ≤ b} with hKc
  have hKcc : IsCompact Kc := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_norm continuous_const).inter
        ((isClosed_le continuous_const (mixedEmbedding.continuous_norm K.F)).inter
          (isClosed_le (mixedEmbedding.continuous_norm K.F) continuous_const))
    · exact (Metric.isBounded_closedBall (x := (0 : mixedSpace K.F))
        (r := C * b ^ ((1 : ℝ) / n))).subset fun z hz => mem_closedBall_zero_iff.2 hz.1
  set S : Set (ℝ × mixedSpace K.F) := Set.Icc (1 : ℝ) 2 ×ˢ Kc with hS
  have hSc : IsCompact S := isCompact_Icc.prod hKcc
  have hF : ContinuousOn (fun p : ℝ × mixedSpace K.F => Q (p.1 • p.2)) S := by
    refine hQ.comp (continuous_fst.smul continuous_snd).continuousOn ?_
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    exact smul_mem_Om (lt_of_lt_of_le one_pos hs.1) (ne_of_gt (lt_of_lt_of_le ha hz.2.1))
  have hUC := hSc.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff_le] at hUC
  obtain ⟨δ, hδ, hδ'⟩ := hUC ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun t hta htb s hs1 hs2 => ?_⟩
  have htO : t ∈ Om K := ne_of_gt (lt_of_lt_of_le ha hta)
  obtain ⟨u, hu⟩ := hC t htO
  have hz : um K u t ∈ Kc := by
    refine ⟨hu.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mixedEmbedding.norm_nonneg t) htb (by positivity)) hC0), ?_, ?_⟩
    · rw [norm_um]; exact hta
    · rw [norm_um]; exact htb
  have h1 : (s, um K u t) ∈ S :=
    ⟨⟨hs1, hs2.trans (by linarith [min_le_right δ 1])⟩, hz⟩
  have h2 : ((1 : ℝ), um K u t) ∈ S := ⟨⟨le_rfl, by norm_num⟩, hz⟩
  have h3 := hδ' _ h1 _ h2 (by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith [min_le_left δ 1])
  rw [Real.dist_eq] at h3
  simp only [one_smul] at h3
  rwa [← um_smul, hU, hU] at h3

end
end EQV
end PartIV
end ArithmeticRigidity
