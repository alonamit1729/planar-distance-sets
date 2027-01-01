/-
The choice of depths of Section 11.3 of Price's manuscript (Hexagon 2612.03581v1), for points of a
number field, in setting 1 with both coordinates at every place of a list.

"For each individual coordinate take the last depth `h` of first-side median `v ≥ e^{−8H}`. There
is such a positive depth by the hypotheses on first residues and the lower bound on side sizes.
[...] A last depth exists by injectivity and `1/n < e^{−8H}`. We claim that except on rectangles of
total area `o(S^{−0.002})`, `e^{−8H} ≤ v ≤ e^{−4H}` (11.4). In setting 1, if `v > e^{−4H}`, the
comparable parents in (11.2) number `≤ e^{4H}S^{6D}`. Their children of mass `< e^{−8H}` therefore
have negligible total mass by the alphabet bound. This contradicts the next median. [...] Now take
the joint depth given by these individual choices. Its first-side median is at least `e^{−10bH}`.
[...] Apply (11.2) at the joint depth and restrict both sides to the whole labels satisfying
(11.2). [...] On any `1 − o(1)` fraction of `A⁰`, each coordinate projection has log size at least
`3H`, by (11.2), (11.4) for the individual depths and the lower bound on the side size."
(Section 11.3)

THIS FILE (Claude).
* `natCard_resFld`, `card_resFld`, `absNorm_pos`: the residue field at `𝔭` has `N𝔭` elements.
* `exists_uniformizer`, `depthBound_one_pow`: a uniformizer, of valuation `exp(−1)`, and its
  powers.
* `card_children_le`: **the alphabet bound**: a parent at depth `h` in one coordinate at `𝔭`
  has at most `N𝔭` children at depth `h + 1`.
* `eventually_sameDepth_eq`: at large depths in one coordinate with injective normalized
  coordinate, every class is a single point.
* `dlab`: the depth label of a point in a rectangle's normalizations; `dlab_eq_iff`;
  `labelBij_dlab`, `val_motK_unit`, `labelBij_dlab_motK`: every comparison between rectangles
  gives a partial bijection of depth labels, in both target orders ("each motion gives a partial
  bijection on those labels, irrespective of the target's own depth choices").
* `eventually_depth_arith`: the numerics, for large `L`.
* `depthChoice`: **the choice of depths (11.4) and the joint depth**, from (11.2)
  (`massesComparable`): depths `h_k ≥ 1`, (11.4) for each coordinate, the joint median at least
  `e^{−10bH} n`, (11.2) at the joint depth, and at least `e^{3H}` labels of each coordinate on any
  half of the first side. Here `S = L`, `H = L^{1/200}` and the window of (11.2) is
  `T⁴ = L^{4D}`.
-/
import ArithmeticRigidity.AssertionB.DepthChoice
import ArithmeticRigidity.AssertionB.DepthClasses
import ArithmeticRigidity.AssertionB.LabelArrays

open Finset NumberField IsDedekindDomain Filter
open scoped WithZero

namespace ArithmeticRigidity.AssertionB

section Alphabet

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- **The residue field at `𝔭` has `N𝔭` elements.** -/
theorem natCard_resFld (𝔭 : HeightOneSpectrum (𝓞 K)) :
    Nat.card (resFld 𝔭) = Ideal.absNorm 𝔭.asIdeal := by
  have key : ∀ S : ValuationSubring K, HeightOneSpectrum.valuationSubringAtPrime K 𝔭 = S →
      Nat.card (IsLocalRing.ResidueField S) = Ideal.absNorm 𝔭.asIdeal := by
    intro S hS
    subst hS
    have : 𝔭.asIdeal.IsMaximal := 𝔭.isPrime.isMaximal 𝔭.ne_bot
    rw [Ideal.absNorm_eq_natCard]
    exact (Nat.card_congr (IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔭.asIdeal
      (HeightOneSpectrum.valuationSubringAtPrime K 𝔭)).toEquiv).symm
  exact key _ (HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring 𝔭)

theorem card_resFld (𝔭 : HeightOneSpectrum (𝓞 K)) :
    Fintype.card (resFld 𝔭) = Ideal.absNorm 𝔭.asIdeal := by
  rw [Fintype.card_eq_nat_card, natCard_resFld]

/-- A uniformizer at `𝔭`. -/
theorem exists_uniformizer (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ∃ π : K, 𝔭.valuation K π = depthBound 1 := by
  obtain ⟨π, hπ⟩ := 𝔭.valuation_exists_uniformizer K
  exact ⟨π, hπ⟩

omit [NumberField K] in
theorem depthBound_one_pow (h : ℕ) : depthBound 1 ^ h = depthBound h := by
  induction h with
  | zero => rw [pow_zero, Nat.cast_zero, depthBound_zero]
  | succ h ih => rw [pow_succ, ih, depthBound_mul, Nat.cast_succ]

/-- **The alphabet bound**: the points of `A ⊆ P` in the parent of `x` at depth `h` in the
coordinate `k` at `𝔭` (and depth `0` elsewhere) carry at most `N𝔭` children at depth `h + 1`. -/
theorem card_children_le {ν : Type*} [Fintype ν] [DecidableEq ν] [DecidableEq K]
    {vals : ν → Valuation K ℤᵐ⁰} {f : ν → K → K} {k : ν} {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hk : vals k = 𝔭.valuation K) {P A : Finset K} (hAP : A ⊆ P) (h : ℕ) {x : K} (hx : x ∈ P) :
    #((A.filter fun y => depthClass P vals f (Pi.single k (h : ℤ)) y =
        depthClass P vals f (Pi.single k (h : ℤ)) x).image
      (depthClass P vals f (Pi.single k ((h + 1 : ℕ) : ℤ)))) ≤ Ideal.absNorm 𝔭.asIdeal := by
  obtain ⟨π, hπ⟩ := exists_uniformizer 𝔭
  have hπ0 : π ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hπ
    exact WithZero.zero_ne_coe hπ
  have hπh : 𝔭.valuation K (π ^ h) = depthBound h := by
    rw [Valuation.map_pow, hπ, depthBound_one_pow]
  have hπh0 : 𝔭.valuation K (π ^ h) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hπ0)
  set Par := A.filter fun y => depthClass P vals f (Pi.single k (h : ℤ)) y =
    depthClass P vals f (Pi.single k (h : ℤ)) x with hPar
  -- the parent: agreement with `x` to depth `h`
  have hin : ∀ y ∈ Par, SameDepth vals f (Pi.single k (h : ℤ)) x y := by
    intro y hy
    obtain ⟨hyA, he⟩ := mem_filter.1 hy
    exact (depthClass_eq_iff hx).1 he.symm
  have hint : ∀ y ∈ Par, 𝔭.valuation K ((f k y - f k x) / π ^ h) ≤ 1 := by
    intro y hy
    have := hin y hy k
    rw [Pi.single_eq_same, hk] at this
    rw [map_div₀, hπh]
    rw [← hπh] at this ⊢
    exact div_le_one_of_le₀ this zero_le
  set φ : K → resFld 𝔭 := fun y => redAt 𝔭 ((f k y - f k x) / π ^ h) with hφ
  have hfac : ∀ y ∈ Par, ∀ y' ∈ Par, φ y = φ y' →
      depthClass P vals f (Pi.single k ((h + 1 : ℕ) : ℤ)) y =
        depthClass P vals f (Pi.single k ((h + 1 : ℕ) : ℤ)) y' := by
    intro y hy y' hy' he
    have hyP : y ∈ P := hAP (mem_filter.1 hy).1
    refine (depthClass_eq_iff hyP).2 fun k' => ?_
    by_cases hkk : k' = k
    · subst hkk
      rw [Pi.single_eq_same, hk]
      have hr := (redAt_eq_redAt_iff (hint y hy) (hint y' hy')).1 he
      have e : (f k' y - f k' x) / π ^ h - (f k' y' - f k' x) / π ^ h =
          (f k' y - f k' y') / π ^ h := by ring
      rw [e] at hr
      have h1 := le_depthBound_one hr
      have e2 : f k' y' - f k' y = -((f k' y - f k' y') / π ^ h * π ^ h) := by
        field_simp
        ring
      rw [e2, Valuation.map_neg, Valuation.map_mul, hπh]
      calc _ ≤ depthBound 1 * depthBound (h : ℤ) := mul_le_mul' h1 le_rfl
        _ = depthBound ((h + 1 : ℕ) : ℤ) := by
          rw [depthBound_mul]
          congr 1
          push_cast
          ring
    · have h1 := hin y hy k'
      have h2 := hin y' hy' k'
      rw [Pi.single_eq_of_ne hkk] at h1 h2
      rw [Pi.single_eq_of_ne hkk]
      have e : f k' y' - f k' y = (f k' y' - f k' x) - (f k' y - f k' x) := by ring
      rw [e]
      exact ((vals k').map_sub _ _).trans (max_le h2 h1)
  calc #(Par.image (depthClass P vals f (Pi.single k ((h + 1 : ℕ) : ℤ))))
      ≤ #(Par.image φ) := card_image_le_of_factor Par φ _ hfac
    _ ≤ Fintype.card (resFld 𝔭) := card_le_univ _
    _ = Ideal.absNorm 𝔭.asIdeal := card_resFld 𝔭

/-- The norm of a place of a number field is positive. -/
theorem absNorm_pos (𝔭 : HeightOneSpectrum (𝓞 K)) : 0 < Ideal.absNorm 𝔭.asIdeal := by
  rw [← card_resFld]
  exact Fintype.card_pos

omit [NumberField K] in
/-- **Classes are single points at large depths** in a coordinate in which `A` is mapped
injectively. -/
theorem eventually_sameDepth_eq {ν : Type*} [DecidableEq ν] {vals : ν → Valuation K ℤᵐ⁰}
    {f : ν → K → K} (k : ν) (A : Finset K) (hinj : Set.InjOn (f k) A) :
    ∀ᶠ h : ℕ in atTop, ∀ x ∈ A, ∀ y ∈ A, SameDepth vals f (Pi.single k (h : ℤ)) x y → y = x := by
  refine (eventually_all_finset A).2 fun x hx => (eventually_all_finset A).2 fun y hy => ?_
  by_cases hxy : y = x
  · exact Eventually.of_forall fun _ _ => hxy
  · have hne : f k y - f k x ≠ 0 := sub_ne_zero.2 fun e => hxy (hinj hy hx e)
    have hv : vals k (f k y - f k x) ≠ 0 := (Valuation.ne_zero_iff _).2 hne
    obtain ⟨γ, hγ⟩ := WithZero.ne_zero_iff_exists.1 hv
    filter_upwards [eventually_gt_atTop (Int.toNat (-(Multiplicative.toAdd γ)))] with h hh
    intro hs
    exfalso
    have h1 := hs k
    rw [Pi.single_eq_same, ← hγ] at h1
    unfold depthBound at h1
    have h2 := WithZero.coe_le_coe.1 h1
    have h3 : Multiplicative.toAdd γ ≤ -(h : ℤ) := Multiplicative.toAdd_le.2 h2
    omega

end Alphabet

section Labels

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- **The depth label** of a point in the normalizations `(a, z)` at the places of `J`, both
coordinates at each place: its class in `P` at the depths `d`. -/
noncomputable def dlab (hK : ConjStable K) (P : Finset K) (J : Finset (HeightOneSpectrum (𝓞 K)))
    (a z : HeightOneSpectrum (𝓞 K) → Fin 2 → K) (d : ↥J × Fin 2 → ℤ) (x : K) : Finset K :=
  depthClass P (fun k => k.1.1.valuation K) (fun k => ncoord hK a z k.1.1 k.2) d x

variable {hK : ConjStable K} {P : Finset K} {J : Finset (HeightOneSpectrum (𝓞 K))}
  {a z a' z' : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

theorem dlab_eq_iff {d : ↥J × Fin 2 → ℤ} {x x' : K} (hx : x ∈ P) :
    dlab hK P J a z d x = dlab hK P J a z d x' ↔
      SameDepth (fun k : ↥J × Fin 2 => k.1.1.valuation K) (fun k => ncoord hK a z k.1.1 k.2) d
        x x' :=
  depthClass_eq_iff hx

/-- **A unit linear part gives a partial bijection** of depth labels. -/
theorem labelBij_dlab (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) (ha' : ∀ 𝔭 ∈ J, ∀ c, a' 𝔭 c ≠ 0)
    (d : ↥J × Fin 2 → ℤ) {g : K × K}
    (hg : ∀ k : ↥J × Fin 2,
      k.1.1.valuation K (coordHom hK k.2 g.1 * a k.1.1 k.2 / a' k.1.1 k.2) = 1) :
    LabelBij P P (dlab hK P J a z d) (dlab hK P J a' z' d) g := by
  classical
  intro x hx x' hx' hgx hgx'
  rw [dlab_eq_iff hx, dlab_eq_iff hgx]
  exact (sameDepth_map_iff (T := fun x => g.1 * x + g.2) hg
    (fun k => ncoord_direct (ha _ k.1.2 _) (ha' _ k.1.2 _) g x)
    (fun k => ncoord_direct (ha _ k.1.2 _) (ha' _ k.1.2 _) g x')).symm

/-- **The linear parts of both target orders are units**, for a comparison between two rectangles
whose cross-differences have the valuations of their normalizing factors. -/
theorem val_motK_unit {A B A' B' : Finset K} {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2}
    (ha : a 𝔭 c ≠ 0) (ha' : a' 𝔭 c ≠ 0)
    (hx : ∀ x ∈ A, ∀ y ∈ B,
      𝔭.valuation K (coordHom hK c x - coordHom hK c y) = 𝔭.valuation K (a 𝔭 c))
    (hx' : ∀ x ∈ A', ∀ y ∈ B',
      𝔭.valuation K (coordHom hK c x - coordHom hK c y) = 𝔭.valuation K (a' 𝔭 c))
    {q : (K × K) × (K × K)} (hq : q ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B')) :
    𝔭.valuation K (coordHom hK c (motK q).1 * a 𝔭 c / a' 𝔭 c) = 1 ∧
      𝔭.valuation K (coordHom hK c (motK (q.1, q.2.swap)).1 * a 𝔭 c / a' 𝔭 c) = 1 := by
  obtain ⟨h1, h2, -⟩ := mem_cmpBetween.1 hq
  obtain ⟨hxA, hyB⟩ := mem_product.1 h1
  obtain ⟨hxA', hyB'⟩ := mem_product.1 h2
  have hxy := hx _ hxA _ hyB
  have hxy' := hx' _ hxA' _ hyB'
  have hne : q.1.1 ≠ q.1.2 := by
    intro e
    rw [e, sub_self, Valuation.map_zero] at hxy
    exact ha ((Valuation.zero_iff _).1 hxy.symm)
  constructor
  · refine val_dslope ha' hxy ?_
    rw [motK_apply_fst, motK_apply_snd hne]
    exact hxy'
  · refine val_dslope ha' hxy ?_
    have e1 : (motK (q.1, q.2.swap)).1 * q.1.1 + (motK (q.1, q.2.swap)).2 = q.2.2 :=
      motK_apply_fst (q.1, q.2.swap)
    have e2 : (motK (q.1, q.2.swap)).1 * q.1.2 + (motK (q.1, q.2.swap)).2 = q.2.1 :=
      motK_apply_snd (q := (q.1, q.2.swap)) hne
    rw [e1, e2, Valuation.map_sub_swap]
    exact hxy'

/-- **Every comparison between two rectangles gives partial bijections of depth labels** in both
target orders, at all depths. -/
theorem labelBij_dlab_motK {ρ ρ' : Finset K × Finset K} (d : ↥J × Fin 2 → ℤ)
    (hρ : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0 ∧ ∀ x ∈ ρ.1, ∀ y ∈ ρ.2,
      𝔭.valuation K (coordHom hK c x - coordHom hK c y) = 𝔭.valuation K (a 𝔭 c))
    (hρ' : ∀ 𝔭 ∈ J, ∀ c, a' 𝔭 c ≠ 0 ∧ ∀ x ∈ ρ'.1, ∀ y ∈ ρ'.2,
      𝔭.valuation K (coordHom hK c x - coordHom hK c y) = 𝔭.valuation K (a' 𝔭 c))
    {q : (K × K) × (K × K)} (hq : q ∈ cmpBetween (ρ.1 ×ˢ ρ.2) (ρ'.1 ×ˢ ρ'.2)) :
    LabelBij P P (dlab hK P J a z d) (dlab hK P J a' z' d) (motK q) ∧
      LabelBij P P (dlab hK P J a z d) (dlab hK P J a' z' d) (motK (q.1, q.2.swap)) :=
  ⟨labelBij_dlab (fun 𝔭 h𝔭 c => (hρ 𝔭 h𝔭 c).1) (fun 𝔭 h𝔭 c => (hρ' 𝔭 h𝔭 c).1) d fun k =>
      (val_motK_unit (hρ _ k.1.2 k.2).1 (hρ' _ k.1.2 k.2).1 (hρ _ k.1.2 k.2).2
        (hρ' _ k.1.2 k.2).2 hq).1,
    labelBij_dlab (fun 𝔭 h𝔭 c => (hρ 𝔭 h𝔭 c).1) (fun 𝔭 h𝔭 c => (hρ' 𝔭 h𝔭 c).1) d fun k =>
      (val_motK_unit (hρ _ k.1.2 k.2).1 (hρ' _ k.1.2 k.2).1 (hρ _ k.1.2 k.2).2
        (hρ' _ k.1.2 k.2).2 hq).2⟩

end Labels

section Numerics

/-- **The numerics of Section 11.3** for large `L`, with `H = L^{1/200}`, `T = L^D`: the first
depth, the last depth, the medians above `e^{−L^{1/10}}`, the step of setting 1, the joint median
and the projections. -/
theorem eventually_depth_arith (C D : ℝ) (m : ℕ) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧
      Real.exp (Real.sqrt (L ^ (1 / 200 : ℝ))) * Real.exp (-(8 * L ^ (1 / 200 : ℝ))) ≤
        L ^ (-C - 3) / 2 ∧
      2 < Real.exp (L - 8 * L ^ (1 / 200 : ℝ)) ∧
      8 * L ^ (1 / 200 : ℝ) ≤ L ^ (1 / 10 : ℝ) ∧
      4 * L ^ (-(1 / 200 : ℝ)) + Real.exp (Real.sqrt (L ^ (1 / 200 : ℝ))) * (L ^ D) ^ 4 *
        Real.exp (-(4 * L ^ (1 / 200 : ℝ))) ≤ 1 / 2 ∧
      2 * (m : ℝ) * (4 * L ^ (-(1 / 200 : ℝ))) ≤ 1 / 4 ∧
      (L ^ D) ^ 4 * Real.exp (-(2 * L ^ (1 / 200 : ℝ))) ≤ L ^ (-C - 3) / 4 ∧
      20 * (m : ℝ) * L ^ (1 / 200 : ℝ) ≤ L ^ (1 / 10 : ℝ) ∧
      4 * L ^ (C + 3) * (L ^ D) ^ 4 ≤ Real.exp (L ^ (1 / 200 : ℝ)) ∧
      4 * L ^ (-(1 / 200 : ℝ)) ≤ 1 / 4 := by
  have hexp : ∀ s c : ℝ, 0 < c →
      ∀ᶠ L : ℝ in atTop, L ^ s * Real.exp (-(c * L ^ (1 / 200 : ℝ))) < 1 / 4 := by
    intro s c hc
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (200 * s) c hc).comp
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200))
    filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      eventually_gt_atTop 0] with L hL hL0
    simp only [Function.comp] at hL
    rwa [← Real.rpow_mul hL0.le, show (1 / 200 : ℝ) * (200 * s) = s by ring, neg_mul] at hL
  have hsmall := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 200)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (32 * ((m : ℝ) + 1)) by positivity))
  filter_upwards [eventually_ge_atTop (2 : ℝ), hexp (C + 3) 7 (by norm_num),
    hexp (4 * D) 3 (by norm_num), hexp (4 * D + (C + 3)) 2 (by norm_num),
    hexp (C + 3 + 4 * D) 1 (by norm_num), eventually_rpow_le 16 (by norm_num : (1 / 200 : ℝ) < 1),
    eventually_rpow_le 8 (by norm_num : (1 / 200 : ℝ) < 1 / 10),
    eventually_rpow_le (20 * m) (by norm_num : (1 / 200 : ℝ) < 1 / 10), hsmall]
    with L hL2 e1 e2 e3 e4 e5 e6 e7 e8
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set H := L ^ (1 / 200 : ℝ) with hH
  have hH1 : 1 ≤ H := Real.one_le_rpow hL1 (by norm_num)
  have hsq : Real.sqrt H ≤ H := by
    calc Real.sqrt H ≤ Real.sqrt (H ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = H := Real.sqrt_sq (by linarith)
  have hT4 : (L ^ D) ^ 4 = L ^ (4 * D) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1
    push_cast
    ring
  have hLC : L ^ (-C - 3) = (L ^ (C + 3))⁻¹ := by
    rw [← Real.rpow_neg hL0.le]
    congr 1
    ring
  have hp : 0 < L ^ (C + 3) := Real.rpow_pos_of_pos hL0 _
  set x := L ^ (-(1 / 200 : ℝ)) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg hL0.le _
  have hx' : x * (32 * ((m : ℝ) + 1)) < 1 := by
    rwa [lt_div_iff₀ (by positivity)] at e8
  have hmx : 0 ≤ (m : ℝ) * x := mul_nonneg (Nat.cast_nonneg m) hx0
  have h4x : 4 * x ≤ 1 / 4 := by nlinarith
  refine ⟨hL1, ?_, ?_, e6, ?_, ?_, ?_, e7, ?_, h4x⟩
  · calc Real.exp (Real.sqrt H) * Real.exp (-(8 * H)) ≤ Real.exp (-(7 * H)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
      _ = (L ^ (C + 3))⁻¹ * (L ^ (C + 3) * Real.exp (-(7 * H))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
      _ ≤ (L ^ (C + 3))⁻¹ * (1 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hp.le)
      _ = L ^ (-C - 3) / 2 := by rw [hLC]; ring
  · have h16 : 16 * H ≤ L := by
      have h := e5
      rwa [Real.rpow_one] at h
    have h1 : 1 ≤ L - 8 * H := by linarith only [h16, hL2]
    calc (2 : ℝ) = 1 + 1 := by norm_num
      _ < Real.exp 1 := Real.add_one_lt_exp (by norm_num)
      _ ≤ Real.exp (L - 8 * H) := Real.exp_le_exp.2 h1
  · have h1 : Real.exp (Real.sqrt H) * (L ^ D) ^ 4 * Real.exp (-(4 * H)) ≤
        L ^ (4 * D) * Real.exp (-(3 * H)) := by
      rw [hT4]
      have h2 : Real.exp (Real.sqrt H) * Real.exp (-(4 * H)) ≤ Real.exp (-(3 * H)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      calc Real.exp (Real.sqrt H) * L ^ (4 * D) * Real.exp (-(4 * H))
          = L ^ (4 * D) * (Real.exp (Real.sqrt H) * Real.exp (-(4 * H))) := by ring
        _ ≤ L ^ (4 * D) * Real.exp (-(3 * H)) :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hL0.le _)
    linarith
  · nlinarith
  · calc (L ^ D) ^ 4 * Real.exp (-(2 * H))
        = (L ^ (C + 3))⁻¹ * (L ^ (4 * D + (C + 3)) * Real.exp (-(2 * H))) := by
          rw [hT4, Real.rpow_add hL0 (4 * D) (C + 3), mul_comm (L ^ (4 * D)) (L ^ (C + 3)),
            mul_assoc, ← mul_assoc (L ^ (C + 3))⁻¹, inv_mul_cancel₀ hp.ne', one_mul]
      _ ≤ (L ^ (C + 3))⁻¹ * (1 / 4) := mul_le_mul_of_nonneg_left e3.le (inv_nonneg.2 hp.le)
      _ = L ^ (-C - 3) / 4 := by rw [hLC]; ring
  · have e4' := e4
    rw [Real.rpow_add hL0, one_mul, Real.exp_neg, ← div_eq_mul_inv,
      div_lt_iff₀ (Real.exp_pos H)] at e4'
    rw [hT4]
    linarith

end Numerics

section Choice

set_option maxHeartbeats 4000000 in
open scoped Classical in
/-- **The choice of depths (11.4) and the joint depth** (Section 11.3), in setting 1 with both
coordinates at each place of a nonempty list `J` of places of norm `≤ e^{√H}`, at `S = L`,
`H = L^{1/200}`, `T = L^D`, `D ≥ 8(C + 1)`. Apart from rectangles of total area
`≤ L^{−3/200} n²` (those of (11.2)), every rectangle of area at least `L^{−C−3} n²` has depths
`h_k ≥ 1` with: each coordinate alone has a first-side median in `[e^{−8H} n, e^{−4H} n]`
(11.4); the first-side joint median `v_J` at these depths is at least `e^{−10bH} n`,
`b = 2|J|`; all but `4L^{−1/200}` of each side have joint populations within the factor `T⁴` of
`v_J` ((11.2) at the joint depth); and on any half of the first side each coordinate takes at
least `e^{3H}` labels at its own depth. -/
theorem depthChoice (Cd C D : ℝ) (hC : 1 ≤ C) (hD : 8 * (C + 1) ≤ D) (m : ℕ) :
    ∃ n₀ : ℕ, ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P →
    ∀ hK : ConjStable K, FewDistances Cd (P.image (algebraMap K ℂ)) →
    ∀ J : Finset (HeightOneSpectrum (𝓞 K)), J.Nonempty → #J ≤ m →
      (∀ 𝔭 ∈ J, Real.log (Ideal.absNorm 𝔭.asIdeal) ≤
        Real.sqrt (Real.log (2 * #P) ^ (1 / 200 : ℝ))) →
    ∀ (R : Finset (Finset K × Finset K))
      (a z : Finset K × Finset K → HeightOneSpectrum (𝓞 K) → Fin 2 → K),
      (#R : ℝ) ≤ Real.log (2 * #P) ^ C →
      (∀ ρ ∈ R, ρ.1 ⊆ P ∧ ρ.2 ⊆ P) →
      (∀ ρ ∈ R, ∀ ρ' ∈ R, ρ ≠ ρ' → Disjoint (ρ.1 ×ˢ ρ.2) (ρ'.1 ×ˢ ρ'.2)) →
      (∀ ρ ∈ R, ∀ 𝔭 ∈ J, ∀ c : Fin 2, a ρ 𝔭 c ≠ 0 ∧
        (∀ x ∈ ρ.1, NInt hK (a ρ) (z ρ) 𝔭 c x) ∧ (∀ y ∈ ρ.2, NInt hK (a ρ) (z ρ) 𝔭 c y) ∧
        ∀ x ∈ ρ.1, ∀ y ∈ ρ.2,
          𝔭.valuation K (coordHom hK c x - coordHom hK c y) = 𝔭.valuation K (a ρ 𝔭 c)) →
    ∃ Rb ⊆ R, ∑ ρ ∈ Rb, (#ρ.1 * #ρ.2 : ℝ) ≤ Real.log (2 * #P) ^ (-(3 / 200 : ℝ)) * #P ^ 2 ∧
      ∀ ρ ∈ R, ρ ∉ Rb → Real.log (2 * #P) ^ (-C - 3) * #P ^ 2 ≤ (#ρ.1 * #ρ.2 : ℝ) →
      ∃ h : ↥J × Fin 2 → ℕ, (∀ k, 1 ≤ h k) ∧
        (∀ k, ∃ v : ℝ,
          MedianOf ρ.1 (labelPop ρ.1 (dlab hK P J (a ρ) (z ρ) (Pi.single k (h k : ℤ)))) v ∧
          Real.exp (-(8 * Real.log (2 * #P) ^ (1 / 200 : ℝ))) * #P ≤ v ∧
          v ≤ Real.exp (-(4 * Real.log (2 * #P) ^ (1 / 200 : ℝ))) * #P) ∧ ∃ vJ : ℝ,
        MedianOf ρ.1 (labelPop ρ.1 (dlab hK P J (a ρ) (z ρ) fun k => (h k : ℤ))) vJ ∧
        Real.exp (-(20 * #J * Real.log (2 * #P) ^ (1 / 200 : ℝ))) * #P ≤ vJ ∧
        (#(ρ.1.filter fun x => ¬ MassIn ((Real.log (2 * #P) ^ D) ^ 4) vJ
            (labelPop ρ.1 (dlab hK P J (a ρ) (z ρ) fun k => (h k : ℤ)) x)) : ℝ) ≤
          4 * Real.log (2 * #P) ^ (-(1 / 200 : ℝ)) * #ρ.1 ∧
        (#(ρ.2.filter fun y => ¬ MassIn ((Real.log (2 * #P) ^ D) ^ 4) vJ
            (labelPop ρ.2 (dlab hK P J (a ρ) (z ρ) fun k => (h k : ℤ)) y)) : ℝ) ≤
          4 * Real.log (2 * #P) ^ (-(1 / 200 : ℝ)) * #ρ.2 ∧
        ∀ A'' ⊆ ρ.1, (#ρ.1 : ℝ) ≤ 2 * #A'' → ∀ k,
          Real.exp (3 * Real.log (2 * #P) ^ (1 / 200 : ℝ)) ≤
            #(A''.image (dlab hK P J (a ρ) (z ρ) (Pi.single k (h k : ℤ)))) := by
  obtain ⟨n₁, hn₁⟩ := massesComparable.{0, 0} Cd C D (by linarith) hD
  have hLt : Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (hLt.eventually (eventually_depth_arith C D m))
  refine ⟨max (max n₁ n₂) 1, ?_⟩
  intro K _ P hP hK hFD J hJ hJm hJN R a z hR hRP hRdisj hdata
  have hP1 : n₁ ≤ #P := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP
  have hP2 : n₂ ≤ #P := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP
  have hP0 : 1 ≤ #P := le_trans (le_max_right _ _) hP
  have hn0 : (0 : ℝ) < #P := by exact_mod_cast hP0
  obtain ⟨hL1, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩ := hn₂ #P hP2
  -- the sides of each rectangle are disjoint
  have hRP' : ∀ ρ ∈ R, ρ.1 ⊆ P ∧ ρ.2 ⊆ P ∧ Disjoint ρ.1 ρ.2 := by
    intro ρ hρ
    obtain ⟨𝔭₀, h𝔭₀⟩ := hJ
    refine ⟨(hRP ρ hρ).1, (hRP ρ hρ).2, disjoint_left.2 fun x hx1 hx2 => ?_⟩
    obtain ⟨ha0, -, -, hcross⟩ := hdata ρ hρ 𝔭₀ h𝔭₀ 0
    have h0 := hcross x hx1 x hx2
    rw [sub_self, Valuation.map_zero] at h0
    exact ha0 ((Valuation.zero_iff _).1 h0.symm)
  -- every comparison gives partial bijections of depth labels
  have hbij : ∀ (d : ↥J × Fin 2 → ℤ), ∀ ρ ∈ R, ∀ ρ' ∈ R,
      ∀ q ∈ cmpBetween (ρ.1 ×ˢ ρ.2) (ρ'.1 ×ˢ ρ'.2),
      LabelBij P P (dlab hK P J (a ρ) (z ρ) d) (dlab hK P J (a ρ') (z ρ') d) (motK q) ∧
        LabelBij P P (dlab hK P J (a ρ) (z ρ) d) (dlab hK P J (a ρ') (z ρ') d)
          (motK (q.1, q.2.swap)) := by
    intro d ρ hρ ρ' hρ' q hq
    exact labelBij_dlab_motK d
      (fun 𝔭 h𝔭 c => ⟨(hdata ρ hρ 𝔭 h𝔭 c).1, (hdata ρ hρ 𝔭 h𝔭 c).2.2.2⟩)
      (fun 𝔭 h𝔭 c => ⟨(hdata ρ' hρ' 𝔭 h𝔭 c).1, (hdata ρ' hρ' 𝔭 h𝔭 c).2.2.2⟩) hq
  obtain ⟨Rb, hRb, hRbarea, hgood⟩ := hn₁ K P hP1 hFD R hR hRP' hRdisj
    (fun d ρ => dlab hK P J (a ρ) (z ρ) d) hbij
  refine ⟨Rb, hRb, hRbarea, ?_⟩
  intro ρ hρ hρb harea
  set L := Real.log (2 * (#P : ℝ)) with hLdef
  set H := L ^ (1 / 200 : ℝ) with hHdef
  have hL0 : 0 < L := by linarith
  have hH0 : 0 ≤ H := Real.rpow_nonneg hL0.le _
  set T4 := (L ^ D) ^ 4 with hT4def
  have hT4pos : 0 < T4 := by positivity
  set ε4 := 4 * L ^ (-(1 / 200 : ℝ)) with hε4def
  have hε40 : 0 ≤ ε4 := by positivity
  set θ := Real.exp (-(8 * H)) * #P with hθdef
  set θ' := Real.exp (-(4 * H)) * #P with hθ'def
  have hθ0 : 0 < θ := by positivity
  have hθ'0 : 0 < θ' := by positivity
  have h2P : Real.exp L = 2 * #P := Real.exp_log (by positivity)
  have hθ1 : 1 < θ := by
    have e : 2 * θ = Real.exp (L - 8 * H) := by
      rw [hθdef, sub_eq_add_neg, Real.exp_add, h2P]
      ring
    linarith
  -- the side `ρ.1`
  obtain ⟨hAP, hBP⟩ := hRP ρ hρ
  have hBn : (#ρ.2 : ℝ) ≤ #P := by exact_mod_cast card_le_card hBP
  have hLC0 : 0 < L ^ (-C - 3) := Real.rpow_pos_of_pos hL0 _
  have hAlow : L ^ (-C - 3) * #P ≤ #ρ.1 := by
    have h1 : L ^ (-C - 3) * #P * #P ≤ #ρ.1 * #P := by
      calc L ^ (-C - 3) * #P * #P = L ^ (-C - 3) * #P ^ 2 := by ring
        _ ≤ #ρ.1 * #ρ.2 := harea
        _ ≤ #ρ.1 * #P := mul_le_mul_of_nonneg_left hBn (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_right h1 hn0
  have hApos : (0 : ℝ) < #ρ.1 := lt_of_lt_of_le (by positivity) hAlow
  have hAne : ρ.1.Nonempty := card_pos.1 (by exact_mod_cast hApos)
  have ha : ∀ k : ↥J × Fin 2, a ρ k.1.1 k.2 ≠ 0 := fun k => (hdata ρ hρ k.1.1 k.1.2 k.2).1
  have hint : ∀ k : ↥J × Fin 2, ∀ x ∈ ρ.1,
      k.1.1.valuation K (ncoord hK (a ρ) (z ρ) k.1.1 k.2 x) ≤ 1 :=
    fun k x hx => (nInt_iff (ha k)).1 ((hdata ρ hρ k.1.1 k.1.2 k.2).2.1 x hx)
  have hN : ∀ k : ↥J × Fin 2, (Ideal.absNorm k.1.1.asIdeal : ℝ) ≤ Real.exp (Real.sqrt H) := by
    intro k
    have hpos : (0 : ℝ) < Ideal.absNorm k.1.1.asIdeal := by exact_mod_cast absNorm_pos k.1.1
    exact (Real.log_le_iff_le_exp hpos).1 (hJN k.1.1 k.1.2)
  -- the labels of single coordinates
  set ℓs : ↥J × Fin 2 → ℕ → K → Finset K :=
    fun k h => dlab hK P J (a ρ) (z ρ) (Pi.single k (h : ℤ)) with hℓs
  -- the first depth
  have hfirst : ∀ k, MedGe ρ.1 (labelPop ρ.1 (ℓs k 1)) θ := by
    intro k
    obtain ⟨x₀, hx₀⟩ := hAne
    have hall : (ρ.1.filter fun y => ℓs k 0 y = ℓs k 0 x₀) = ρ.1 := by
      refine filter_true_of_mem fun y hy => ?_
      refine (dlab_eq_iff (hAP hy)).2 fun k' => ?_
      simp only [Nat.cast_zero, Pi.single_zero, Pi.zero_apply, depthBound_zero]
      exact ((Valuation.map_sub _ _ _).trans (max_le (hint k' x₀ hx₀) (hint k' y hy)))
    have hc : #((ρ.1.filter fun y => ℓs k 0 y = ℓs k 0 x₀).image (ℓs k 1)) ≤
        Ideal.absNorm k.1.1.asIdeal :=
      card_children_le (vals := fun k : ↥J × Fin 2 => k.1.1.valuation K)
        (f := fun k => ncoord hK (a ρ) (z ρ) k.1.1 k.2) (k := k) rfl hAP 0 (hAP hx₀)
    rw [hall] at hc
    refine medGe_of_few_labels hθ0.le hc ?_
    calc (Ideal.absNorm k.1.1.asIdeal : ℝ) * θ
        ≤ Real.exp (Real.sqrt H) * θ := mul_le_mul_of_nonneg_right (hN k) hθ0.le
      _ = Real.exp (Real.sqrt H) * Real.exp (-(8 * H)) * #P := by rw [hθdef]; ring
      _ ≤ L ^ (-C - 3) / 2 * #P := mul_le_mul_of_nonneg_right hc1 hn0.le
      _ ≤ #ρ.1 / 2 := by linarith
  -- a last depth exists
  have hex : ∀ k, ∃ h : ℕ, 1 ≤ h ∧ ¬ MedGe ρ.1 (labelPop ρ.1 (ℓs k h)) θ := by
    intro k
    have hinj : Set.InjOn (fun x => ncoord hK (a ρ) (z ρ) k.1.1 k.2 x) ρ.1 := by
      intro x _ y _ hxy
      simp only [ncoord] at hxy
      rw [div_left_inj₀ (ha k), sub_left_inj] at hxy
      exact (coordHom hK k.2).injective hxy
    obtain ⟨h, hh⟩ := ((eventually_sameDepth_eq (vals := fun k : ↥J × Fin 2 => k.1.1.valuation K)
      (f := fun k => ncoord hK (a ρ) (z ρ) k.1.1 k.2) k ρ.1 hinj).and
        (eventually_ge_atTop 1)).exists
    refine ⟨h, hh.2, not_medGe_of_singletons hAne hθ1 fun x hx y hy he => ?_⟩
    exact hh.1 x hx y hy (sameDepth_symm ((dlab_eq_iff (hAP hy)).1 he))
  have hstep : ∀ k, ∃ h : ℕ, 1 ≤ h ∧ MedGe ρ.1 (labelPop ρ.1 (ℓs k h)) θ ∧
      ¬ MedGe ρ.1 (labelPop ρ.1 (ℓs k (h + 1))) θ :=
    fun k => exists_step (fun h => MedGe ρ.1 (labelPop ρ.1 (ℓs k h)) θ) (hfirst k) (hex k)
  choose h hh1 hM hnM using hstep
  -- the medians of single coordinates and (11.2) there
  have hlow : ∀ v : ℝ, θ ≤ v → Real.exp (-(L ^ (1 / 10 : ℝ))) * #P ≤ v := by
    intro v hv
    refine le_trans ?_ hv
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hn0.le
  set vk : ↥J × Fin 2 → ℝ := fun k => (medHi ρ.1 (labelPop ρ.1 (ℓs k (h k))) : ℝ) with hvk
  have hmedk : ∀ k, MedianOf ρ.1 (labelPop ρ.1 (ℓs k (h k))) (vk k) :=
    fun k => medianOf_medHi _ hAne
  have hθv : ∀ k, θ ≤ vk k := fun k => le_medHi hAne (hM k)
  have hmassk : ∀ k, (#(ρ.1.filter fun x => ¬ MassIn T4 (vk k)
      (labelPop ρ.1 (ℓs k (h k)) x)) : ℝ) ≤ ε4 * #ρ.1 :=
    fun k => (hgood ρ hρ hρb (Pi.single k (h k : ℤ)) (vk k) (hmedk k) (hlow _ (hθv k))).1
  -- (11.4)
  have hv4 : ∀ k, vk k ≤ θ' := by
    intro k
    refine med_le_of_alphabet (ℓ := ℓs k (h k)) (ℓ' := ℓs k (h k + 1))
      (N := Ideal.absNorm k.1.1.asIdeal) hT4pos hθ0.le hθ'0 ?_ (hmassk k) (hnM k) ?_
    · intro x hx
      exact card_children_le (vals := fun k : ↥J × Fin 2 => k.1.1.valuation K)
        (f := fun k => ncoord hK (a ρ) (z ρ) k.1.1 k.2) (k := k) rfl hAP (h k) (hAP hx)
    · have e : θ / θ' = Real.exp (-(4 * H)) := by
        rw [hθdef, hθ'def, mul_div_mul_right _ _ hn0.ne', ← Real.exp_sub]
        ring_nf
      calc ε4 + (Ideal.absNorm k.1.1.asIdeal : ℝ) * T4 * θ / θ'
          = ε4 + (Ideal.absNorm k.1.1.asIdeal : ℝ) * T4 * (θ / θ') := by ring
        _ ≤ ε4 + Real.exp (Real.sqrt H) * T4 * Real.exp (-(4 * H)) := by
          rw [e]
          gcongr
          exact hN k
        _ ≤ 1 / 2 := hc4
  -- the joint median
  set ℓJ := dlab hK P J (a ρ) (z ρ) (fun k => (h k : ℤ)) with hℓJ
  set θJ := Real.exp (-(20 * #J * H)) * #P with hθJ
  have hθJ0 : 0 < θJ := by positivity
  have hcard : Fintype.card (↥J × Fin 2) = #J * 2 := by
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  have hjoint := card_small_joint_le (A := ρ.1) (fun k => ℓs k (h k)) ℓJ (w := θ / T4)
    (θJ := θJ) (δ := ε4) (by positivity) hθJ0.le
    (fun x hx y hy hall => (dlab_eq_iff (hAP hx)).2 fun k => by
      have h1 := (dlab_eq_iff (hAP hx)).1 (hall k) k
      rwa [Pi.single_eq_same] at h1)
    (fun k => by
      refine le_trans ?_ (hmassk k)
      exact_mod_cast card_le_card fun x hx => by
        obtain ⟨hxA, hlt⟩ := mem_filter.1 hx
        refine mem_filter.2 ⟨hxA, fun hmass => ?_⟩
        have h1 := hmass.1
        rw [lt_div_iff₀ hT4pos] at hlt
        linarith [hθv k])
  rw [hcard] at hjoint
  have hb1 : 1 ≤ #J * 2 := by
    have := hJ.card_pos
    omega
  have hjoint2 : (#(ρ.1.filter fun x => (labelPop ρ.1 ℓJ x : ℝ) < θJ) : ℝ) ≤ #ρ.1 / 2 := by
    have t1 : ((#J * 2 : ℕ) : ℝ) * ε4 * #ρ.1 ≤ #ρ.1 / 4 := by
      have hJm' : ((#J * 2 : ℕ) : ℝ) ≤ 2 * m := by
        push_cast
        have : (#J : ℝ) ≤ m := by exact_mod_cast hJm
        linarith
      have : ((#J * 2 : ℕ) : ℝ) * ε4 ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_right hJm' hε40).trans hc5
      nlinarith
    have t2 : (#ρ.1 / (θ / T4)) ^ (#J * 2) * θJ ≤ #ρ.1 / 4 := by
      have hA_le : #ρ.1 / (θ / T4) ≤ T4 * Real.exp (8 * H) := by
        have hAn : (#ρ.1 : ℝ) ≤ #P := by exact_mod_cast card_le_card hAP
        rw [div_le_iff₀ (by positivity), hθdef]
        calc (#ρ.1 : ℝ) ≤ #P := hAn
          _ = T4 * Real.exp (8 * H) * (Real.exp (-(8 * H)) * #P / T4) := by
            rw [show T4 * Real.exp (8 * H) * (Real.exp (-(8 * H)) * #P / T4) =
              (Real.exp (8 * H) * Real.exp (-(8 * H))) * #P * (T4 / T4) by ring,
              ← Real.exp_add, add_neg_cancel, Real.exp_zero, div_self hT4pos.ne']
            ring
      have hsmall1 : T4 * Real.exp (-(2 * H)) ≤ 1 := by
        have : L ^ (-C - 3) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
        linarith
      have e : θJ = Real.exp (-(10 * H)) ^ (#J * 2) * #P := by
        rw [hθJ, ← Real.exp_natCast_mul]
        congr 2
        push_cast
        ring
      calc (#ρ.1 / (θ / T4)) ^ (#J * 2) * θJ
          ≤ (T4 * Real.exp (8 * H)) ^ (#J * 2) * θJ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hA_le _) hθJ0.le
        _ = (T4 * Real.exp (-(2 * H))) ^ (#J * 2) * #P := by
            rw [e, ← mul_assoc, ← mul_pow, mul_assoc T4, ← Real.exp_add]
            ring_nf
        _ ≤ T4 * Real.exp (-(2 * H)) * #P :=
            mul_le_mul_of_nonneg_right (pow_le_of_le_one (by positivity) hsmall1 (by omega))
              hn0.le
        _ ≤ L ^ (-C - 3) / 4 * #P := mul_le_mul_of_nonneg_right hc6 hn0.le
        _ ≤ #ρ.1 / 4 := by linarith
    linarith
  have hMJ : MedGe ρ.1 (labelPop ρ.1 ℓJ) θJ := by
    unfold MedGe
    have h2 := card_filter_add_card_filter_not (s := ρ.1) (fun x => θJ ≤ (labelPop ρ.1 ℓJ x : ℝ))
    have e : (ρ.1.filter fun x => ¬ θJ ≤ (labelPop ρ.1 ℓJ x : ℝ)) =
        ρ.1.filter fun x => (labelPop ρ.1 ℓJ x : ℝ) < θJ := by
      ext x
      simp only [mem_filter, not_le]
    rw [e] at h2
    have h3 : (#(ρ.1.filter fun x => θJ ≤ (labelPop ρ.1 ℓJ x : ℝ)) : ℝ) +
        #(ρ.1.filter fun x => (labelPop ρ.1 ℓJ x : ℝ) < θJ) = #ρ.1 := by exact_mod_cast h2
    linarith
  set vJ := (medHi ρ.1 (labelPop ρ.1 ℓJ) : ℝ) with hvJ
  have hmedJ : MedianOf ρ.1 (labelPop ρ.1 ℓJ) vJ := medianOf_medHi _ hAne
  have hθJv : θJ ≤ vJ := le_medHi hAne hMJ
  have hlowJ : Real.exp (-(L ^ (1 / 10 : ℝ))) * #P ≤ vJ := by
    refine le_trans ?_ hθJv
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hn0.le
    have : (#J : ℝ) ≤ m := by exact_mod_cast hJm
    have : 20 * (#J : ℝ) * H ≤ 20 * m * H := by gcongr
    linarith
  obtain ⟨hA2, hB2⟩ := hgood ρ hρ hρb (fun k => (h k : ℤ)) vJ hmedJ hlowJ
  refine ⟨h, hh1, fun k => ⟨vk k, hmedk k, hθv k, hv4 k⟩, vJ, hmedJ, hθJv, hA2, hB2, ?_⟩
  -- the projections
  intro A'' hA'' hhalf k
  have hU : 0 < T4 * θ' := by positivity
  have hup : (#(ρ.1.filter fun x => T4 * θ' < labelPop ρ.1 (ℓs k (h k)) x) : ℝ) ≤ #ρ.1 / 4 := by
    refine le_trans ?_ ((hmassk k).trans ?_)
    · exact_mod_cast card_le_card fun x hx => by
        obtain ⟨hxA, hlt⟩ := mem_filter.1 hx
        refine mem_filter.2 ⟨hxA, fun hmass => ?_⟩
        have h2 := hmass.2
        have h3 := mul_le_mul_of_nonneg_left (hv4 k) hT4pos.le
        linarith
    · nlinarith
  have hproj := card_image_ge_of_upper (ℓs k (h k)) hU hA'' hhalf hup
  refine le_trans ?_ hproj
  rw [le_div_iff₀ (by positivity)]
  have key : 4 * T4 * Real.exp (-H) ≤ L ^ (-C - 3) := by
    have hp : 0 < L ^ (C + 3) := Real.rpow_pos_of_pos hL0 _
    have e1 : L ^ (-C - 3) = (L ^ (C + 3))⁻¹ := by
      rw [← Real.rpow_neg hL0.le]
      congr 1
      ring
    rw [e1, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos H), inv_mul_eq_div,
      le_div_iff₀ hp]
    linarith
  have e : Real.exp (3 * H) * Real.exp (-(4 * H)) = Real.exp (-H) := by
    rw [← Real.exp_add]
    ring_nf
  calc Real.exp (3 * H) * (4 * (T4 * θ'))
      = 4 * T4 * (Real.exp (3 * H) * Real.exp (-(4 * H))) * #P := by rw [hθ'def]; ring
    _ = 4 * T4 * Real.exp (-H) * #P := by rw [e]
    _ ≤ L ^ (-C - 3) * #P := mul_le_mul_of_nonneg_right key hn0.le
    _ ≤ #ρ.1 := hAlow

end Choice

end ArithmeticRigidity.AssertionB
