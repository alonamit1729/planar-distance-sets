/-
# Part IV, Lemma `nc:lem:weak`: the test functions `ω(ϑ) 1_{(c, d]}(ζ)` are dense
("uniform continuity in `ζ`" and (SW))

Package `EQT*`; see the header of `EQTFinal.lean`. Paper: `hexagon/part4.tex`, the last paragraph
of the proof of Lemma `nc:lem:weak` ("By (SW) and uniform continuity in `ζ`, every continuous
function on `𝕋_F × [0, 1]` is a uniform limit of finite linear combinations of the functions
`ω(ϑ) 1_{[0, ζ₀]}(ζ)`").

The product `𝕋_F × (0, ∞)` is not formed. A function on it is a `U`-invariant function `Φ` on
`F_ℝ^×`; its restriction to the norm-`s` hypersurface is the function `t ↦ Φ(nrm s t)` on `𝕋_F`,
where `nrm s t = (s/|N t|)^{1/g} t` (a `TorusFn`, hence a continuous function on `TF K` by
`EQT.exists_desc`).

Proved here (axioms `propext`, `Classical.choice`, `Quot.sound`; hypothesis (L)
`EQ.CharactersDense` in `approx`):
* `exists_normOne`: every `t ∈ F_ℝ^×` is `c u z` with `c > 0`, `u ∈ U`, and `z` in a fixed compact
  set of norm-one elements (Mathlib's fundamental cone);
* `unif`: uniform continuity in the norm variable: `|Φ(nrm s t) - Φ(nrm s' t)| ≤ η` for all `t`
  when `|s - s'| < δ`, `s, s' ∈ [a₁, b]`;
* `approx`: a continuous `U`-invariant `Φ` on `F_ℝ^×` vanishing outside `a₀ ≤ |N| ≤ b` is, up to
  `η` uniformly, `∑_k 1[s_k < |N t| ≤ s_{k+1}] ∑_{χ ∈ T_k} a_{k,χ} χ(π(t))`, `χ` continuous
  characters of `TF K` (`el c d ω` is the function `1[c < |N t| ≤ d] ω(t)`).
-/
import ArithmeticRigidity.PartIV.EQTBridge

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding Metric Bornology
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQT

open PartIII EQ EQS EQO EQW

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-- `(s/|N t|)^{1/g} t`: the point of norm `s` on the ray of `t`. -/
def nrm (s : ℝ) (t : mixedSpace K.F) : mixedSpace K.F :=
  (s / mixedEmbedding.norm t) ^ (1 / (Module.finrank ℚ K.F : ℝ)) • t

variable {K}

theorem finrank_ne : (Module.finrank ℚ K.F : ℝ) ≠ 0 := by
  have : 0 < Module.finrank ℚ K.F := Module.finrank_pos
  exact_mod_cast this.ne'

theorem rpow_inv_pow {c : ℝ} (hc : 0 ≤ c) :
    (c ^ (1 / (Module.finrank ℚ K.F : ℝ))) ^ Module.finrank ℚ K.F = c := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc, one_div_mul_cancel (finrank_ne (K := K)),
    Real.rpow_one]

theorem pow_rpow_inv {c : ℝ} (hc : 0 ≤ c) :
    (c ^ Module.finrank ℚ K.F) ^ (1 / (Module.finrank ℚ K.F : ℝ)) = c := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc, mul_one_div_cancel (finrank_ne (K := K)),
    Real.rpow_one]

theorem norm_pos_of_Om {t : mixedSpace K.F} (ht : t ∈ Om K) : 0 < mixedEmbedding.norm t :=
  lt_of_le_of_ne (mixedEmbedding.norm_nonneg _) (Ne.symm ht)

theorem norm_nrm {s : ℝ} (hs : 0 < s) {t : mixedSpace K.F} (ht : t ∈ Om K) :
    mixedEmbedding.norm (nrm K s t) = s := by
  have h0 := norm_pos_of_Om ht
  unfold nrm
  rw [mixedEmbedding.norm_smul, abs_of_nonneg (Real.rpow_nonneg (div_pos hs h0).le _),
    rpow_inv_pow (div_pos hs h0).le, div_mul_cancel₀ _ h0.ne']

theorem nrm_mem_Om {s : ℝ} (hs : 0 < s) {t : mixedSpace K.F} (ht : t ∈ Om K) :
    nrm K s t ∈ Om K := by
  show mixedEmbedding.norm (nrm K s t) ≠ 0
  rw [norm_nrm hs ht]; exact hs.ne'

theorem nrm_self {t : mixedSpace K.F} (ht : t ∈ Om K) : nrm K (mixedEmbedding.norm t) t = t := by
  unfold nrm
  rw [div_self ht, Real.one_rpow, one_smul]

theorem nrm_smul {s : ℝ} (hs : 0 ≤ s) {c : ℝ} (hc : 0 < c) (t : mixedSpace K.F) :
    nrm K s (c • t) = nrm K s t := by
  unfold nrm
  rw [mixedEmbedding.norm_smul, abs_of_pos hc, smul_smul]
  congr 1
  have h1 : s / (c ^ Module.finrank ℚ K.F * mixedEmbedding.norm t) =
      (c ^ Module.finrank ℚ K.F)⁻¹ * (s / mixedEmbedding.norm t) := by
    rw [div_mul_eq_div_div_swap, div_eq_inv_mul]
  rw [h1, Real.mul_rpow (inv_nonneg.2 (pow_nonneg hc.le _))
    (div_nonneg hs (mixedEmbedding.norm_nonneg _)), Real.inv_rpow (pow_nonneg hc.le _),
    pow_rpow_inv hc.le]
  field_simp

theorem nrm_unit (s : ℝ) (u : (𝓞 K.F)ˣ) (t : mixedSpace K.F) :
    nrm K s (eu K u * t) = eu K u * nrm K s t := by
  unfold nrm
  rw [norm_eu_mul, mul_smul_comm]

theorem nrm_of_norm_one (s : ℝ) {z : mixedSpace K.F} (hz : mixedEmbedding.norm z = 1) :
    nrm K s z = s ^ (1 / (Module.finrank ℚ K.F : ℝ)) • z := by
  unfold nrm
  rw [hz, div_one]

theorem continuousOn_nrm {s : ℝ} : ContinuousOn (nrm K s) (Om K) := by
  unfold nrm
  refine ContinuousOn.smul (ContinuousOn.rpow_const ?_ fun _ _ => Or.inr (by positivity))
    continuousOn_id
  exact continuousOn_const.div (mixedEmbedding.continuous_norm K.F).continuousOn fun t ht => ht

variable (K)

/-- A bound for the norm-one part of Mathlib's fundamental cone. -/
def coneBound : ℝ :=
  (isBounded_iff_forall_norm_le.1 (fundamentalCone.isBounded_normLeOne K.F)).choose

/-- The compact set of norm-one elements meeting every orbit of `ℝ_{>0} U`. -/
def Cs : Set (mixedSpace K.F) := {z | ‖z‖ ≤ coneBound K ∧ mixedEmbedding.norm z = 1}

variable {K}

theorem isCompact_Cs : IsCompact (Cs K) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le _root_.continuous_norm continuous_const).inter
      (isClosed_eq (mixedEmbedding.continuous_norm K.F) continuous_const)
  · exact (Metric.isBounded_closedBall (x := (0 : mixedSpace K.F)) (r := coneBound K)).subset
      fun z hz => mem_closedBall_zero_iff.2 hz.1

/-- Every `t ∈ F_ℝ^×` is `ℝ_{>0} U`-equivalent to a point of `Cs`: for a `U`-invariant `Φ`,
`Φ(nrm s t) = Φ(s^{1/g} z)` with `z ∈ Cs` independent of `s`. -/
theorem exists_normOne {Φ : mixedSpace K.F → ℂ}
    (hΦu : ∀ (u : (𝓞 K.F)ˣ) (t : mixedSpace K.F), t ∈ Om K → Φ (eu K u * t) = Φ t)
    {t : mixedSpace K.F} (ht : t ∈ Om K) :
    ∃ z ∈ Cs K, ∀ s : ℝ, 0 < s →
      Φ (nrm K s t) = Φ (s ^ (1 / (Module.finrank ℚ K.F : ℝ)) • z) := by
  obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem (K := K.F) ht
  set y : mixedSpace K.F := u • t with hy
  have hyeq : y = eu K u * t := unitSMul_smul (K := K.F) u t
  have hy0 : 0 < mixedEmbedding.norm y := fundamentalCone.norm_pos_of_mem hu
  set c : ℝ := (mixedEmbedding.norm y) ^ (-(1 : ℝ) / (Module.finrank ℚ K.F : ℝ)) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hy0 _
  have hn : mixedEmbedding.norm (c • y) = 1 := by
    rw [mixedEmbedding.norm_smul, abs_of_pos hc0, hc, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le,
      div_mul_cancel₀ _ (finrank_ne (K := K)), Real.rpow_neg_one, inv_mul_cancel₀ hy0.ne']
  have hmem : c • y ∈ Cs K :=
    ⟨(isBounded_iff_forall_norm_le.1 (fundamentalCone.isBounded_normLeOne K.F)).choose_spec _
      ⟨fundamentalCone.smul_mem_of_mem hu hc0.ne', hn.le⟩, hn⟩
  refine ⟨c • y, hmem, fun s hs => ?_⟩
  rw [← nrm_of_norm_one s hn, nrm_smul hs.le hc0, hyeq, nrm_unit, hΦu u _ (nrm_mem_Om hs ht)]

/-- **Uniform continuity in the norm variable.** -/
theorem unif {Φ : mixedSpace K.F → ℂ} (hΦc : ContinuousOn Φ (Om K))
    (hΦu : ∀ (u : (𝓞 K.F)ˣ) (t : mixedSpace K.F), t ∈ Om K → Φ (eu K u * t) = Φ t)
    {a₁ b : ℝ} (ha₁ : 0 < a₁) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s s' : ℝ, a₁ ≤ s → s ≤ b → a₁ ≤ s' → s' ≤ b → |s - s'| < δ →
      ∀ t ∈ Om K, ‖Φ (nrm K s t) - Φ (nrm K s' t)‖ < η := by
  set H : ℝ × mixedSpace K.F → ℂ :=
    fun p => Φ (p.1 ^ (1 / (Module.finrank ℚ K.F : ℝ)) • p.2) with hH
  have hmap : Continuous fun p : ℝ × mixedSpace K.F =>
      p.1 ^ (1 / (Module.finrank ℚ K.F : ℝ)) • p.2 :=
    ((Real.continuous_rpow_const (by positivity)).comp continuous_fst).smul continuous_snd
  have hHc : ContinuousOn H (Set.Icc a₁ b ×ˢ Cs K) := by
    refine hΦc.comp hmap.continuousOn ?_
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    have hs0 : 0 < s := lt_of_lt_of_le ha₁ hs.1
    show mixedEmbedding.norm (s ^ (1 / (Module.finrank ℚ K.F : ℝ)) • z) ≠ 0
    rw [mixedEmbedding.norm_smul, abs_of_nonneg (Real.rpow_nonneg hs0.le _), rpow_inv_pow hs0.le,
      hz.2, mul_one]
    exact hs0.ne'
  have huc := (isCompact_Icc.prod isCompact_Cs).uniformContinuousOn_of_continuous hHc
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, h⟩ := huc η hη
  refine ⟨δ, hδ, fun s s' h1 h2 h3 h4 hss t ht => ?_⟩
  obtain ⟨z, hz, hzeq⟩ := exists_normOne hΦu ht
  rw [hzeq s (lt_of_lt_of_le ha₁ h1), hzeq s' (lt_of_lt_of_le ha₁ h3), ← dist_eq_norm]
  refine h (s, z) ⟨⟨h1, h2⟩, hz⟩ (s', z) ⟨⟨h3, h4⟩, hz⟩ ?_
  rw [Prod.dist_eq, dist_self, Real.dist_eq]
  exact max_lt hss hδ

/-- The restriction of a `U`-invariant continuous `Φ` to the norm-`s` hypersurface is a
continuous function on `𝕋_F`. -/
theorem torusFn_nrm {Φ : mixedSpace K.F → ℂ} (hΦc : ContinuousOn Φ (Om K))
    (hΦu : ∀ (u : (𝓞 K.F)ˣ) (t : mixedSpace K.F), t ∈ Om K → Φ (eu K u * t) = Φ t)
    {s : ℝ} (hs : 0 < s) : TorusFn K fun t => Φ (nrm K s t) where
  cont := hΦc.comp continuousOn_nrm fun _ ht => nrm_mem_Om hs ht
  scal := fun c x hc _ => by
    show Φ (nrm K s (c • x)) = Φ (nrm K s x)
    rw [nrm_smul hs.le hc]
  unit := fun u x hx => by
    show Φ (nrm K s (eu K u * x)) = Φ (nrm K s x)
    rw [nrm_unit, hΦu u _ (nrm_mem_Om hs hx)]

variable (K)

/-- The test function `ω(ϑ) 1_{(c, d]}(ζ)` of Lemma `nc:lem:weak`, as a function on `F_ℝ`:
`t ↦ 1[c < |N t| ≤ d] ω(t)`. -/
def el (c d : ℝ) (ω : mixedSpace K.F → ℂ) (t : mixedSpace K.F) : ℂ :=
  (if c < mixedEmbedding.norm t ∧ mixedEmbedding.norm t ≤ d then 1 else 0) * ω t

variable {K}

/-- **Density of the test functions `χ(ϑ) 1_{(c, d]}(ζ)`** ((SW) and uniform continuity in
`ζ`). -/
theorem approx (hCD : EQ.CharactersDense) {Φ : mixedSpace K.F → ℂ} (hΦc : ContinuousOn Φ (Om K))
    (hΦu : ∀ (u : (𝓞 K.F)ˣ) (t : mixedSpace K.F), t ∈ Om K → Φ (eu K u * t) = Φ t)
    {a₀ b : ℝ} (ha₀ : 0 < a₀)
    (hΦs : ∀ t ∈ Om K, Φ t ≠ 0 → a₀ ≤ mixedEmbedding.norm t ∧ mixedEmbedding.norm t ≤ b)
    {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (s : ℕ → ℝ) (T : ℕ → Finset (TF K →* Circle)) (a : ℕ → (TF K →* Circle) → ℂ),
      (∀ k, 0 < s k) ∧ (∀ k, s k < s (k + 1)) ∧ s n = max b a₀ ∧
      (∀ k, ∀ χ ∈ T k, Continuous χ) ∧
      ∀ t ∈ Om K, ‖Φ t - ∑ k ∈ Finset.range n, ∑ χ ∈ T k,
        a k χ * el K (s k) (s (k + 1)) (fun t => ((χ (proj K t) : Circle) : ℂ)) t‖ ≤ η := by
  set a₁ : ℝ := a₀ / 2 with ha₁
  have ha₁0 : 0 < a₁ := by positivity
  set b' : ℝ := max b a₀ with hb'
  have hab : a₁ < b' := lt_of_lt_of_le (by linarith) (le_max_right b a₀)
  obtain ⟨δ, hδ, hun⟩ := unif hΦc hΦu (b := b') ha₁0 (half_pos hη)
  obtain ⟨n, hn⟩ := exists_nat_gt ((b' - a₁) / δ)
  have hn0 : (0 : ℝ) < n := lt_trans (div_pos (sub_pos.2 hab) hδ) hn
  set h : ℝ := (b' - a₁) / n with hh
  have hh0 : 0 < h := div_pos (sub_pos.2 hab) hn0
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hn
    linarith [mul_comm δ (n : ℝ)]
  set s : ℕ → ℝ := fun k => a₁ + k * h with hs
  have hs0 : ∀ k, 0 < s k := fun k => by
    have : 0 ≤ (k : ℝ) * h := by positivity
    show 0 < a₁ + k * h
    linarith
  have hmono : ∀ i j : ℕ, i ≤ j → s i ≤ s j := fun i j hij => by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    show a₁ + i * h ≤ a₁ + j * h
    nlinarith
  have hstep : ∀ k, s (k + 1) - s k = h := fun k => by
    show a₁ + ((k + 1 : ℕ) : ℝ) * h - (a₁ + k * h) = h
    push_cast; ring
  have hsn : s n = b' := by
    show a₁ + n * h = b'
    rw [hh]; field_simp; ring
  have hs0' : s 0 = a₁ := by show a₁ + ((0 : ℕ) : ℝ) * h = a₁; simp
  have hdesc := fun k : ℕ => exists_desc (torusFn_nrm hΦc hΦu (hs0 (k + 1)))
  choose p hpc hp using hdesc
  have hcd := fun k : ℕ => hCD (TF K) (p k) (hpc k) (η / 2) (half_pos hη)
  choose T a hT hTa using hcd
  refine ⟨n, s, T, a, hs0, fun k => by linarith [hstep k], hsn, hT, fun t ht => ?_⟩
  set N : ℝ := mixedEmbedding.norm t with hN
  by_cases hin : a₁ < N ∧ N ≤ b'
  · -- the index of the interval containing `N`
    have hpos : 0 < (N - a₁) / h := div_pos (sub_pos.2 hin.1) hh0
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ⌈(N - a₁) / h⌉₊ = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 hpos).ne'
    have h1 : (N - a₁) / h ≤ ((k + 1 : ℕ) : ℝ) := by rw [← hk]; exact Nat.le_ceil _
    have h2 : ((k + 1 : ℕ) : ℝ) < (N - a₁) / h + 1 := by
      rw [← hk]; exact Nat.ceil_lt_add_one hpos.le
    have hkn : k + 1 ≤ n := by
      rw [← hk, Nat.ceil_le, div_le_iff₀ hh0, hh]
      have : (n : ℝ) * ((b' - a₁) / n) = b' - a₁ := by field_simp
      linarith [hin.2]
    have hk1 : s k < N := by
      show a₁ + k * h < N
      push_cast at h2
      have : (k : ℝ) < (N - a₁) / h := by linarith
      rw [lt_div_iff₀ hh0] at this
      linarith
    have hk2 : N ≤ s (k + 1) := by
      show N ≤ a₁ + ((k + 1 : ℕ) : ℝ) * h
      rw [div_le_iff₀ hh0] at h1
      linarith
    rw [Finset.sum_eq_single k]
    · have hel : ∀ χ : TF K →* Circle,
          el K (s k) (s (k + 1)) (fun t => ((χ (proj K t) : Circle) : ℂ)) t =
            ((χ (proj K t) : Circle) : ℂ) := fun χ => by
        unfold el
        rw [ite_eq_left ⟨hk1, hk2⟩, one_mul]
      simp only [hel]
      have e1 : ‖Φ t - p k (proj K t)‖ ≤ η / 2 := by
        rw [hp k t ht]
        have := hun N (s (k + 1)) hin.1.le hin.2 ((hs0' ▸ hmono 0 (k + 1) (Nat.zero_le _)))
          (hsn ▸ hmono (k + 1) n hkn) (by
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]
            linarith [hstep k]) t ht
        rw [nrm_self ht] at this
        exact this.le
      have e2 := hTa k (proj K t)
      calc ‖Φ t - ∑ χ ∈ T k, a k χ * ((χ (proj K t) : Circle) : ℂ)‖
          = ‖(Φ t - p k (proj K t)) + (p k (proj K t) -
              ∑ χ ∈ T k, a k χ * ((χ (proj K t) : Circle) : ℂ))‖ := by congr 1; ring
        _ ≤ η / 2 + η / 2 := (norm_add_le _ _).trans (add_le_add e1 e2)
        _ = η := by ring
    · intro j _ hjk
      have hnot : ¬ (s j < N ∧ N ≤ s (j + 1)) := by
        rintro ⟨hj1, hj2⟩
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have := hmono (j + 1) k hlt
          linarith
        · have := hmono (k + 1) j hgt
          linarith
      refine Finset.sum_eq_zero fun χ _ => ?_
      unfold el
      rw [ite_eq_right hnot, zero_mul, mul_zero]
    · intro hk'
      exact absurd (Finset.mem_range.2 (by omega)) hk'
  · have hΦ0 : Φ t = 0 := by
      by_contra hne
      obtain ⟨h1, h2⟩ := hΦs t ht hne
      exact hin ⟨by linarith, h2.trans (le_max_left _ _)⟩
    rw [Finset.sum_eq_zero, hΦ0, sub_zero, norm_zero]
    · exact hη.le
    · intro j hj
      have hnot : ¬ (s j < N ∧ N ≤ s (j + 1)) := by
        rintro ⟨hj1, hj2⟩
        apply hin
        have h1 := hmono 0 j (Nat.zero_le _)
        have h2 := hmono (j + 1) n (Finset.mem_range.1 hj)
        rw [hs0'] at h1
        rw [hsn] at h2
        exact ⟨by linarith, by linarith⟩
      refine Finset.sum_eq_zero fun χ _ => ?_
      unfold el
      rw [ite_eq_right hnot, zero_mul, mul_zero]

end
end EQT
end PartIV
end ArithmeticRigidity
