/-
Sections 14.3 and 14.4 of Price's manuscript (Hexagon 2612.03581v1) put together: from the
approximate group of §14.2 to the count of the maps.

Section 14.4: "Put `V = ∏_{i∈I} V_i`, zero off `I`, `v = |V|`. This includes `V = {0}` when `I` is
empty. The maps of `B` take `V`-cosets to `V'`-cosets for a fixed `V'`, the image directions of `V`
under the linear part of `x_0`. [...] The number of left cosets `gV` meeting `B` is at most
`|B|P^{o(1)}/v`. Indeed each contributes at least `vP^{−o(1)}` different elements to
`BD_i ⊂ x_0H^{O(1)}`. [...] As `R ≤ b_Xb_Y`, sources with any of the exceptional input coordinates
from §14.3, all at `i ∉ I`, cost at most `(r/v)P^{−1/2+o(1)}` by (14.1) for `|f|`, its supremum
bound and Cauchy–Schwarz. [...] Once these slopes are given, `X ↦ Y` specifies translations modulo
`V'` at `i ∈ I`. Off `I` the coordinates are singletons on the cosets, so §14.3 gives at most
`P^{o(1)}` possibilities for the remaining maps."

THIS FILE (Claude), in `G = ∀ i, AffMap (F i)`:
* `transl_single_eq`: a translation vanishing off `j` is the translation by its `j`-component;
  `transl_sum_mem_pow`: a sum of such translations, each in `H^n`, lies in `H^{n|s|}`.
* `card_key_fiber_le`: the maps of `B ⊆ H` with a given slope tuple on `I` and a given value at
  `z` are at most `N^m` if, at every `k ∉ I`, at most `N` maps of `H` at `k` take `z_k` to the
  given value (at `k ∈ I` the slope and the value fix the map).
* `prod_six_le`: a product inequality.
* `count_of_approxGroup`: **Sections 14.3 and 14.4**: let `H ∋ 1` be symmetric with `H H ⊆ Y H`,
  `B ⊆ x_0H` with `⟨b f, f⟩ ≥ θ` on `B`, `|f|` with the bounds (14.1) for the loss `X`,
  `‖f‖₂² ≤ Φ` and `‖E_V f‖₂² ≤ β` for every direction `V`. Under the numerical conditions of
  `exists_pure_transl_all` (growth at the scale `Pτ` after `J` steps, and the count of single
  translations) and two more (`8·8^m mβΦ ≤ θ²`: the cost of `f*`; and a bound for the
  exceptional sources), `(θ/2)⁴|B|³ ≤ 72L²(|Y|^{4cm}|H|)²(⌊Pτ⌋ + |Y|³)^m(4^mΦ)²Φ(rX)²`, with
  `c = pureCost J m` and `L = |Y|^{2cm²}`. The proof: §14.3 (`exists_pure_transl_all`) gives `I`,
  the directions `e_i` and the translations `D_i`; `x_0` is moved to the target
  (`g = f ∘ x_0`, `B' = x_0^{−1}B ⊆ H`); `f* = ∏_{i∈I}(1 − E_{V_i})f` (`ZeroLineSums.lean`);
  `D` is the set of products of the `D_i`, of size at least `v/L`; the exceptional sources are
  those with `x_k = −c_k/(u_k − 1)` at a coordinate `k ∉ I` where `H` has at least `Pτ` slopes, `u_k
  ≠ 1`; and `count_cosets` does the rest.
-/
import ArithmeticRigidity.AssertionB.ZeroLineSums
import ArithmeticRigidity.AssertionB.CosetCount
import ArithmeticRigidity.AssertionB.PureTranslations

open Finset
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

/-- A product inequality: `72 a₁a₂a₃a₄a₅a₆ ≤ 72 b₁b₂a₃b₄b₅b₆` for `0 ≤ aᵢ ≤ bᵢ`. -/
theorem prod_six_le {a1 a2 a3 a4 a5 a6 b1 b2 b4 b5 b6 : ℝ} (h1 : 0 ≤ a1) (h1' : a1 ≤ b1)
    (h2 : 0 ≤ a2) (h2' : a2 ≤ b2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4) (h4' : a4 ≤ b4) (h5 : 0 ≤ a5)
    (h5' : a5 ≤ b5) (h6 : 0 ≤ a6) (h6' : a6 ≤ b6) :
    72 * a1 * a2 * a3 * a4 * a5 * a6 ≤ 72 * b1 * b2 * a3 * b4 * b5 * b6 := by
  have hb1 : 0 ≤ b1 := h1.trans h1'
  have hb2 : 0 ≤ b2 := h2.trans h2'
  have hb4 : 0 ≤ b4 := h4.trans h4'
  have hb5 : 0 ≤ b5 := h5.trans h5'
  have k1 : 0 ≤ 72 * b1 := mul_nonneg (by norm_num) hb1
  have k2 : 0 ≤ 72 * b1 * b2 := mul_nonneg k1 hb2
  have k3 : 0 ≤ 72 * b1 * b2 * a3 := mul_nonneg k2 h3
  have k4 : 0 ≤ 72 * b1 * b2 * a3 * b4 := mul_nonneg k3 hb4
  have k5 : 0 ≤ 72 * b1 * b2 * a3 * b4 * b5 := mul_nonneg k4 hb5
  refine mul_le_mul ?_ h6' h6 k5
  refine mul_le_mul ?_ h5' h5 k4
  refine mul_le_mul ?_ h4' h4 k3
  refine mul_le_mul_of_nonneg_right ?_ h3
  refine mul_le_mul ?_ h2' h2 k1
  exact mul_le_mul_of_nonneg_left h1' (by norm_num)

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fact (ringChar (F i)).Prime]

omit [Fintype ι] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
  [∀ i, Fact (ringChar (F i)).Prime] in
/-- A translation vanishing off `j` is the translation by its `j`-component. -/
theorem transl_single_eq {d : ∀ i, AffMap (F i)} {j : ι} (hd : d ∈ translSubgroup)
    (hdj : ∀ k, k ≠ j → (d k).t = 0) : transl (Pi.single j ((d j).t)) = d := by
  funext k
  refine AffMap.ext ?_ ?_
  · rw [transl_s]
    exact ((mem_translSubgroup.1 hd) k).symm
  · rw [transl_t]
    by_cases hk : k = j
    · subst hk
      rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hk, hdj k hk]

omit [∀ i, Fintype (F i)] [∀ i, Fact (ringChar (F i)).Prime] in
/-- A sum of translations at single coordinates, each in `H^n`, lies in `H^{n|s|}`. -/
theorem transl_sum_mem_pow {H : Finset (∀ i, AffMap (F i))} {n : ℕ} (s : Finset ι)
    (w : ∀ i, F i) (hw : ∀ j ∈ s, transl (Pi.single j (w j)) ∈ H ^ n) :
    transl (∑ j ∈ s, Pi.single j (w j)) ∈ H ^ (n * #s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, transl_zero, Finset.card_empty, mul_zero, pow_zero]
    exact Finset.one_mem_one
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, transl_add, Finset.card_insert_of_notMem hj,
      show n * (#s + 1) = n + n * #s by ring, pow_add]
    exact Finset.mul_mem_mul (hw j (Finset.mem_insert_self j s))
      (ih (fun k hk => hw k (Finset.mem_insert_of_mem hk)))

omit [∀ i, Fintype (F i)] [∀ i, Fact (ringChar (F i)).Prime] in
/-- **The maps with a given key** (§14.4): the maps of `B ⊆ H` with a given slope tuple on `I`
and a given value at `z` number at most `N^m` if at every `k ∉ I` at most `N ≥ 1` maps of `H` at
`k` take `z_k` to the given value. -/
theorem card_key_fiber_le {B H : Finset (∀ i, AffMap (F i))} (hBH : B ⊆ H) (I : Finset ι)
    (z : ∀ i, F i) (κ : (∀ i, F i) × (∀ i, F i)) {N : ℕ} (hN1 : 1 ≤ N)
    (hk : ∀ k, k ∉ I → #((H.image (· k)).filter (fun g => g • z k = κ.2 k)) ≤ N) :
    #(B.filter (fun h => (slopeKey I h, h • z) = κ)) ≤ N ^ Fintype.card ι := by
  set T : ∀ k, Finset (AffMap (F k)) := fun k => (H.image (· k)).filter
    (fun g => (k ∈ I → (g.s : F k) = κ.1 k) ∧ g • z k = κ.2 k) with hT
  have hsub : B.filter (fun h => (slopeKey I h, h • z) = κ) ⊆ Fintype.piFinset T := by
    intro h hh
    rw [Finset.mem_filter] at hh
    obtain ⟨hhB, hkey⟩ := hh
    rw [Fintype.mem_piFinset]
    intro k
    rw [hT, Finset.mem_filter]
    refine ⟨Finset.mem_image_of_mem _ (hBH hhB), fun hkI => ?_, ?_⟩
    · have := congrFun (congrArg Prod.fst hkey) k
      simpa [slopeKey, hkI] using this
    · have := congrFun (congrArg Prod.snd hkey) k
      simpa using this
  have hTk : ∀ k, #(T k) ≤ N := by
    intro k
    by_cases hkI : k ∈ I
    · refine le_trans (Finset.card_le_one.2 (fun a ha b hb => ?_)) hN1
      rw [hT, Finset.mem_filter] at ha hb
      have hs : (a.s : F k) = b.s := (ha.2.1 hkI).trans (hb.2.1 hkI).symm
      have hv : a • z k = b • z k := ha.2.2.trans hb.2.2.symm
      rw [AffMap.smul_def, AffMap.smul_def, hs] at hv
      exact AffMap.ext (Units.ext hs) (add_left_cancel hv)
    · refine le_trans (Finset.card_le_card (fun g hg => ?_)) (hk k hkI)
      rw [hT, Finset.mem_filter] at hg
      exact Finset.mem_filter.2 ⟨hg.1, hg.2.2⟩
  calc #(B.filter (fun h => (slopeKey I h, h • z) = κ)) ≤ #(Fintype.piFinset T) :=
        Finset.card_le_card hsub
    _ = ∏ k, #(T k) := Fintype.card_piFinset T
    _ ≤ ∏ _k : ι, N := Finset.prod_le_prod (fun k _ => hTk k)
    _ = N ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]

/-- **Sections 14.3 and 14.4**: from the approximate group `H` and the strongly correlated maps
`B ⊆ x_0H`, the count `(θ/2)⁴|B|³ ≤ 72L²(|Y|^{4cm}|H|)²(⌊Pτ⌋ + |Y|³)^m(4^mΦ)²Φ(rX)²`, with
`c = pureCost J m` and `L = |Y|^{2cm²}`. -/
theorem count_of_approxGroup {H Y B : Finset (∀ i, AffMap (F i))} {x₀ : ∀ i, AffMap (F i)}
    (h1 : (1 : ∀ i, AffMap (F i)) ∈ H) (hinv : H⁻¹ = H) (hHY : H * H ⊆ Y * H)
    (hBH : B ⊆ x₀ • H)
    (hchar : Function.Injective (fun i => ringChar (F i))) (f : (∀ i, F i) → ℝ)
    {r P X θ Φ β Pτ : ℝ} {J : ℕ} (hr : 0 ≤ r) (hP : 0 < P)
    (hf : CorrBounds (fun x => |f x|) r P X) (hΦ : ∑ x, f x ^ 2 ≤ Φ)
    (hβ : 0 ≤ β) (hsel : ∀ i, ∀ V ∈ lines (F i), ∑ x, avgL i V f x ^ 2 ≤ β)
    (hθ : 0 < θ) (hB : ∀ b ∈ B, θ ≤ cor f f b) (hPτ : 1 < Pτ)
    (hbig : ((#Y ^ (2 * growCost J) * #H : ℕ) : ℝ) < 2 * (Pτ / 2) ^ (2 ^ J))
    (hsmall : ∀ j, (#Y : ℝ) ^ (4 * pureCost J (Fintype.card ι)) * #H *
        ((r * X) * ((ringChar (F j) : ℝ) * X)) *
        ((#Y : ℝ) ^ (2 * pureCost J (Fintype.card ι))) ^ Fintype.card ι <
        (ringChar (F j) : ℝ) ^ 2 * (#B * θ))
    (hcost : 8 * 8 ^ Fintype.card ι * Fintype.card ι * β * Φ ≤ θ ^ 2)
    (hexc : 12 * X ^ 2 * (Fintype.card ι * (2 ^ Fintype.card ι * (r * X / P))) ^ 2 *
        ((#Y : ℝ) ^ (4 * pureCost J (Fintype.card ι) * Fintype.card ι) * #H) *
        (((#Y : ℝ) ^ (2 * pureCost J (Fintype.card ι))) ^ Fintype.card ι) ^ Fintype.card ι ≤
        (θ / 2) ^ 2 * #B) :
    (θ / 2) ^ 4 * #B ^ 3 ≤ 72 *
      ((((#Y : ℝ) ^ (2 * pureCost J (Fintype.card ι))) ^ Fintype.card ι) ^ Fintype.card ι) ^ 2 *
      ((#Y : ℝ) ^ (4 * pureCost J (Fintype.card ι) * Fintype.card ι) * #H) ^ 2 *
      ((⌊Pτ⌋₊ + #Y ^ 3 : ℕ) : ℝ) ^ Fintype.card ι * (4 ^ Fintype.card ι * Φ) ^ 2 * Φ *
      (r * X) ^ 2 := by
  classical
  set m := Fintype.card ι with hm
  set c := pureCost J m with hc
  obtain ⟨hf0, hf1, hf2, hf3, hf4⟩ := hf
  have hf1' : ∑ x, |f x| ≤ r * X := hf1
  have hX : 0 ≤ X := (hf0 0).trans (hf2 0)
  have hΦ0 : 0 ≤ Φ := (Finset.sum_nonneg (fun x _ => sq_nonneg _)).trans hΦ
  -- Section 14.3
  have hsmall' : ∀ j, (#Y : ℝ) ^ (4 * c) * #H * ((∑ x, |f x|) * ((ringChar (F j) : ℝ) * X)) *
      ((#Y : ℝ) ^ (2 * c)) ^ m < (ringChar (F j) : ℝ) ^ 2 * (#B * θ) := by
    intro j
    have hpX : 0 ≤ (ringChar (F j) : ℝ) * X := mul_nonneg (Nat.cast_nonneg _) hX
    have a1 : (∑ x, |f x|) * ((ringChar (F j) : ℝ) * X) ≤ (r * X) * ((ringChar (F j) : ℝ) * X) :=
      mul_le_mul_of_nonneg_right hf1' hpX
    have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a1
      (by positivity : (0 : ℝ) ≤ (#Y : ℝ) ^ (4 * c) * #H))
      (by positivity : (0 : ℝ) ≤ ((#Y : ℝ) ^ (2 * c)) ^ m)
    exact lt_of_le_of_lt a2 (hsmall j)
  obtain ⟨e, D, hD⟩ := exists_pure_transl_all h1 hinv hHY f
    (fun j => (ringChar (F j) : ℝ) * X) hBH hθ hB (fun j v => hf4 j v) hchar
    (le_of_lt (lt_trans one_pos hPτ)) hbig hsmall'
  set I := largeCoords H Pτ with hIdef
  have he : ∀ i ∈ I, e i ≠ 0 := fun i hi => (hD i hi).1
  have hslH : ∀ h ∈ H, ∀ i ∈ I, ((h i).s : F i) ∈ line (1 : F i) :=
    fun h hh i hi => (hD i hi).2.1 h hh
  -- moving `x₀` to the target
  set B' := B.image (fun b => x₀⁻¹ * b) with hB'def
  have hB'card : #B' = #B := Finset.card_image_of_injective _ (mul_right_injective x₀⁻¹)
  have hB'H : B' ⊆ H := by
    intro h hh
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hh
    obtain ⟨h', hh', rfl⟩ := Finset.mem_smul_finset.1 (hBH hb)
    rw [smul_eq_mul, inv_mul_cancel_left]
    exact hh'
  set g : (∀ i, F i) → ℝ := fun y => f (x₀ • y) with hgdef
  have hB' : ∀ h ∈ B', θ ≤ cor f g h := by
    intro h hh
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hh
    have hcg : cor f g (x₀⁻¹ * b) = cor f f b := by
      unfold cor
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [hgdef, smul_smul, mul_inv_cancel_left]
    rw [hcg]
    exact hB b hb
  have hg2 : ∑ y, g y ^ 2 = ∑ x, f x ^ 2 := sum_sq_smul f x₀
  have hg1 : ∑ y, |g y| = ∑ x, |f x| :=
    Fintype.sum_equiv (MulAction.toPerm x₀) _ _ (fun y => rfl)
  have hgX : ∀ y, |g y| ≤ X := fun y => hf2 (x₀ • y)
  -- the function `f*`
  set fs := removeAt (starDirs I e) univ f with hfsdef
  have hfs_line : ∀ i ∈ I, ∀ x, ∑ a ∈ line (e i), fs (x + Pi.single i a) = 0 :=
    fun i hi x => removeAt_starDirs_line_sum f hi (he i hi) x
  have hR : remNorm (starDirs I e) ≤ 2 ^ m := remNorm_starDirs_le I e
  have hR1 : 1 ≤ remNorm (starDirs I e) := one_le_remNorm _
  have h4 : ((2 : ℝ) ^ m) ^ 2 = 4 ^ m := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h8 : (8 : ℝ) ^ m = 2 ^ m * 4 ^ m := by
    rw [← mul_pow]
    norm_num
  have hcostfs : ∀ h ∈ B', θ / 2 ≤ cor fs g h := by
    intro h hh
    have hsq := sum_sq_sub_removeAt_starDirs_le he f univ
    rw [Finset.card_univ] at hsq
    have hsum : ∑ i ∈ I, ∑ x, avgL i (line (e i)) f x ^ 2 ≤ m * β := by
      calc ∑ i ∈ I, ∑ x, avgL i (line (e i)) f x ^ 2 ≤ ∑ _i ∈ I, β :=
            Finset.sum_le_sum (fun i hi => hsel i _ (mem_lines.2 ⟨e i, he i hi, rfl⟩))
        _ = #I * β := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ m * β :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ I) hβ
    have hS0 : 0 ≤ ∑ i ∈ I, ∑ x, avgL i (line (e i)) f x ^ 2 :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun x _ => sq_nonneg _))
    have a0 : 0 ≤ (2 : ℝ) ^ (m + 1) - 2 := by
      have : (2 : ℝ) ≤ 2 ^ (m + 1) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have a2 : remNorm (starDirs I e) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hR 2
    have hcb : ∑ x, (f x - fs x) ^ 2 ≤ 2 * 8 ^ m * m * β := by
      calc ∑ x, (f x - fs x) ^ 2 ≤ ((2 : ℝ) ^ (m + 1) - 2) *
            (remNorm (starDirs I e) ^ 2 * ∑ i ∈ I, ∑ x, avgL i (line (e i)) f x ^ 2) := hsq
        _ ≤ (2 : ℝ) ^ (m + 1) * (((2 : ℝ) ^ m) ^ 2 * (m * β)) :=
            mul_le_mul (by linarith) (mul_le_mul a2 hsum hS0 (by positivity))
              (mul_nonneg (sq_nonneg _) hS0) (by positivity)
        _ = 2 * 8 ^ m * m * β := by rw [h4, h8]; ring
    have hprod : (∑ x, (f x - fs x) ^ 2) * ∑ y, g y ^ 2 ≤ (θ / 2) ^ 2 := by
      calc (∑ x, (f x - fs x) ^ 2) * ∑ y, g y ^ 2 ≤ (2 * 8 ^ m * m * β) * Φ :=
            mul_le_mul hcb (hg2 ▸ hΦ) (Finset.sum_nonneg (fun x _ => sq_nonneg _))
              (by positivity)
        _ ≤ (θ / 2) ^ 2 := by nlinarith [hcost]
    have hc := cor_ge_of_sub f fs g h (half_pos hθ).le hprod
    have := hB' h hh
    linarith
  have hfsB : CorrBounds (fun x => |fs x|) r P (remNorm (starDirs I e) * X) :=
    corrBounds_abs_removeAt' _ (starDirs_subset he) univ ⟨hf0, hf1, hf2, hf3, hf4⟩ hr hP
  have hfs3 : ∀ k (t : F k), ∑ x ∈ univ.filter (fun x : ∀ i, F i => x k = t), |fs x| ≤
      r * (2 ^ m * X) / P := by
    intro k t
    refine (hfsB.2.2.2.1 k t).trans ?_
    apply div_le_div_of_nonneg_right _ hP.le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR hX) hr
  have hfs2 : ∑ x, fs x ^ 2 ≤ 4 ^ m * Φ := by
    calc ∑ x, fs x ^ 2 ≤ remNorm (starDirs I e) ^ 2 * ∑ x, f x ^ 2 :=
          sum_sq_removeAt_le_norm _ (starDirs_subset he) univ f
      _ ≤ ((2 : ℝ) ^ m) ^ 2 * Φ :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hR 2) hΦ
            (Finset.sum_nonneg (fun x _ => sq_nonneg _)) (by positivity)
      _ = 4 ^ m * Φ := by rw [h4]
  -- the exceptional sources
  have hh₁ : ∀ k, ∃ h₁ ∈ H,
      (Pτ ≤ #(H.image (fun h => ((h k).s : F k))) → ((h₁ k).s : F k) ≠ 1) := by
    intro k
    by_cases hk : Pτ ≤ #(H.image (fun h => ((h k).s : F k)))
    · have h2 : 1 < #(H.image (fun h => ((h k).s : F k))) := by
        have : (1 : ℝ) < #(H.image (fun h => ((h k).s : F k))) := lt_of_lt_of_le hPτ hk
        exact_mod_cast this
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
      by_cases ha1 : a = 1
      · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hb
        rw [ha1] at hab
        exact ⟨h, hh, fun _ h' => hab h'.symm⟩
      · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 ha
        exact ⟨h, hh, fun _ => ha1⟩
    · exact ⟨1, h1, fun h => absurd h hk⟩
  choose h₁ hh₁H hh₁ne using hh₁
  set ζ : ∀ k, F k := fun k => -(h₁ k k).t / (((h₁ k k).s : F k) - 1) with hζ
  set Kset := univ.filter (fun k => k ∉ I ∧ Pτ ≤ #(H.image (fun h => ((h k).s : F k))))
    with hKset
  set E := Kset.biUnion (fun k => univ.filter (fun x : ∀ i, F i => x k = ζ k)) with hEdef
  have hE : ∀ x, ∀ s ∈ dirSet I e, (x + s ∈ E ↔ x ∈ E) := by
    intro x s hs
    have hs0 : ∀ k, k ∉ I → s k = 0 := fun k hk => ((mem_dirSet.1 hs) k).2 hk
    rw [hEdef, Finset.mem_biUnion, Finset.mem_biUnion]
    constructor
    · rintro ⟨k, hk, hxk⟩
      refine ⟨k, hk, ?_⟩
      have hkI := (Finset.mem_filter.1 hk).2.1
      rw [Finset.mem_filter] at hxk ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hxk.2, Pi.add_apply, hs0 k hkI, add_zero]
    · rintro ⟨k, hk, hxk⟩
      refine ⟨k, hk, ?_⟩
      have hkI := (Finset.mem_filter.1 hk).2.1
      rw [Finset.mem_filter] at hxk ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Pi.add_apply, hs0 k hkI, add_zero]
      exact hxk.2
  have hrXP : 0 ≤ r * (2 ^ m * X) / P :=
    div_nonneg (mul_nonneg hr (mul_nonneg (by positivity) hX)) hP.le
  have hEsum : ∑ x ∈ E, |fs x| ≤ m * (2 ^ m * (r * X / P)) := by
    calc ∑ x ∈ E, |fs x| ≤ ∑ k ∈ Kset, ∑ x ∈ univ.filter (fun x : ∀ i, F i => x k = ζ k),
          |fs x| := sum_biUnion_le_sums _ _ (fun x => abs_nonneg _)
      _ ≤ ∑ _k ∈ Kset, r * (2 ^ m * X) / P := Finset.sum_le_sum (fun k _ => hfs3 k (ζ k))
      _ = #Kset * (r * (2 ^ m * X) / P) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ m * (r * (2 ^ m * X) / P) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ Kset) hrXP
      _ = m * (2 ^ m * (r * X / P)) := by ring
  -- the maps with a given key
  have hY1 : 1 ≤ #Y := by
    obtain ⟨y, hy, _, _, _⟩ := Finset.mem_mul.1 (hHY (Finset.mul_mem_mul h1 h1))
    exact Finset.card_pos.2 ⟨y, hy⟩
  set Nk : ℕ := ⌊Pτ⌋₊ + #Y ^ 3 with hNkdef
  have hNk1 : 1 ≤ Nk := le_add_left (Nat.one_le_pow _ _ hY1)
  have hN : ∀ z, z ∉ E → ∀ κ : (∀ i, F i) × (∀ i, F i),
      #(B'.filter (fun h => (slopeKey I h, h • z) = κ)) ≤ Nk ^ m := by
    intro z hz κ
    refine card_key_fiber_le hB'H I z κ hNk1 (fun k hkI => ?_)
    by_cases hk : (#(H.image (fun h => ((h k).s : F k))) : ℝ) < Pτ
    · have hsl_eq : #((H.image (· k)).image (fun g => g.s)) =
          #(H.image (fun h => ((h k).s : F k))) := by
        have h := Finset.card_image_of_injective
          ((H.image (· k)).image (fun g : AffMap (F k) => g.s))
          (fun u v (huv : (u : F k) = v) => Units.ext huv)
        rw [← h, Finset.image_image, Finset.image_image]
        rfl
      calc #((H.image (· k)).filter (fun g => g • z k = κ.2 k))
          ≤ #((H.image (· k)).image (fun g => g.s)) := AffMap.card_fiber_le_slopes _ _ _
        _ = #(H.image (fun h => ((h k).s : F k))) := hsl_eq
        _ ≤ ⌊Pτ⌋₊ := Nat.le_floor hk.le
        _ ≤ Nk := Nat.le_add_right _ _
    · push Not at hk
      have hkZ : ∀ t ∈ H ^ 2, t ∈ translSubgroup → (t k).t = 0 := by
        intro t ht htN
        by_contra hne
        exact hkI (mem_largeCoords.2 ⟨hk, t, ht, htN, hne⟩)
      have hzk : (((h₁ k k).s : F k) - 1) * z k + (h₁ k k).t ≠ 0 := by
        intro h0
        apply hz
        rw [hEdef, Finset.mem_biUnion]
        refine ⟨k, ?_, ?_⟩
        · rw [hKset, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hkI, hk⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hu : ((h₁ k k).s : F k) - 1 ≠ 0 := sub_ne_zero.2 (hh₁ne k hk)
          show z k = -(h₁ k k).t / (((h₁ k k).s : F k) - 1)
          rw [eq_div_iff hu]
          linear_combination h0
      calc #((H.image (· k)).filter (fun g => g • z k = κ.2 k))
          ≤ #(((H ^ 4).filter (· ∈ translSubgroup)).image (fun g => (g k).t)) :=
            card_fiber_le_of_comm hinv (hh₁H k) k (z k) (κ.2 k) hzk
        _ ≤ #Y ^ (4 - 1) *
              #(((H ^ 2).filter (· ∈ translSubgroup)).image (fun g => (g k).t)) :=
            card_tvec_pow_le hinv hHY (by norm_num) k
        _ ≤ #Y ^ 3 * 1 := by
            refine Nat.mul_le_mul le_rfl ?_
            refine Finset.card_le_one.2 (fun a ha b hb => ?_)
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ha
            obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hb
            rw [Finset.mem_filter] at ht ht'
            rw [hkZ t ht.1 ht.2, hkZ t' ht'.1 ht'.2]
        _ ≤ Nk := by
            rw [mul_one]
            exact Nat.le_add_left _ _
  -- the translations `D`: products of the `D_i`
  set Dt : ∀ j, Finset (F j) := fun j => if j ∈ I then (D j).image (fun d => (d j).t) else {0}
    with hDtdef
  set DD := (Fintype.piFinset Dt).image transl with hDDdef
  have htransl_inj : Function.Injective (transl : (∀ i, F i) → ∀ i, AffMap (F i)) := by
    intro w w' hw
    funext i
    have := congrArg (fun g : ∀ i, AffMap (F i) => (g i).t) hw
    simpa using this
  have hDD : ∀ d ∈ DD, ∃ t ∈ dirSet I e, transl t = d := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hd
    refine ⟨t, ?_, rfl⟩
    rw [mem_dirSet]
    intro i
    have hti := Fintype.mem_piFinset.1 ht i
    constructor
    · intro hi
      simp only [hDtdef, hi, ite_true] at hti
      obtain ⟨d, hdD, hdt⟩ := Finset.mem_image.1 hti
      have hdt' : (d i).t = t i := hdt
      rw [← hdt']
      exact ((hD i hi).2.2.2.1 d hdD).2.2
    · intro hi
      simp only [hDtdef, hi, ite_false, Finset.mem_singleton] at hti
      exact hti
  have hDtcard : ∀ j, #(Dt j) = if j ∈ I then #(D j) else 1 := by
    intro j
    by_cases hj : j ∈ I
    · simp only [hDtdef, hj, ite_true]
      refine Finset.card_image_of_injOn (fun d hd d' hd' hdd => ?_)
      have hdd' : (d j).t = (d' j).t := hdd
      have e1 := transl_single_eq ((hD j hj).2.2.2.1 d hd).1 ((hD j hj).2.2.2.1 d hd).2.1
      have e2 := transl_single_eq ((hD j hj).2.2.2.1 d' hd').1 ((hD j hj).2.2.2.1 d' hd').2.1
      rw [← e1, ← e2, hdd']
    · simp only [hDtdef, hj, ite_false, Finset.card_singleton]
  have hDDcard : #DD = ∏ j ∈ I, #(D j) := by
    rw [hDDdef, Finset.card_image_of_injective _ htransl_inj, Fintype.card_piFinset]
    simp only [hDtcard]
    rw [Finset.prod_ite_mem univ I, Finset.univ_inter]
  set L : ℕ := (#Y ^ (2 * c)) ^ m with hLdef
  have hL1 : 1 ≤ L := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hY1)
  have hv : #(dirSet I e) ≤ #DD * L ^ m := by
    rw [card_dirSet he, hDDcard]
    calc ∏ j ∈ I, ringChar (F j) ≤ ∏ j ∈ I, (#(D j) * L) :=
          Finset.prod_le_prod (fun j hj => (hD j hj).2.2.2.2)
      _ = (∏ j ∈ I, #(D j)) * L ^ #I := by rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ (∏ j ∈ I, #(D j)) * L ^ m :=
          Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right hL1 (Finset.card_le_univ I))
  have hDD1 : 1 ≤ #DD := by
    have hv1 : 1 ≤ #(dirSet I e) := Finset.card_pos.2 ⟨0, zero_mem_dirSet I e⟩
    by_contra h0
    push Not at h0
    have : #DD = 0 := by omega
    rw [this, zero_mul] at hv
    omega
  have hDDH : DD ⊆ H ^ (4 * c * m) := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hd
    have hteq : t = ∑ j ∈ I, Pi.single j (t j) := by
      funext i
      rw [Finset.sum_apply, Finset.sum_pi_single]
      split_ifs with hi
      · rfl
      · have hti := Fintype.mem_piFinset.1 ht i
        simp only [hDtdef, hi, ite_false, Finset.mem_singleton] at hti
        exact hti
    have hmem : transl (∑ j ∈ I, Pi.single j (t j)) ∈ H ^ (4 * c * #I) := by
      refine transl_sum_mem_pow I t (fun j hj => ?_)
      have hti := Fintype.mem_piFinset.1 ht j
      simp only [hDtdef, hj, ite_true] at hti
      obtain ⟨d, hdD, hdt⟩ := Finset.mem_image.1 hti
      have hdt' : (d j).t = t j := hdt
      rw [← hdt', transl_single_eq ((hD j hj).2.2.2.1 d hdD).1 ((hD j hj).2.2.2.1 d hdD).2.1]
      exact (hD j hj).2.2.1 hdD
    rw [hteq]
    exact Finset.pow_subset_pow_right h1 (Nat.mul_le_mul_left _ (Finset.card_le_univ I)) hmem
  have hDB : #(DD * B') ≤ #Y ^ (4 * c * m) * #H := by
    calc #(DD * B') ≤ #(H ^ (4 * c * m + 1)) := by
          apply Finset.card_le_card
          rw [pow_succ]
          exact Finset.mul_subset_mul hDDH hB'H
      _ ≤ #Y ^ (4 * c * m + 1 - 1) * #H := card_pow_le_of_sq hHY (Nat.succ_ne_zero _)
      _ = #Y ^ (4 * c * m) * #H := by rw [Nat.add_sub_cancel]
  -- the count of Section 14.4
  set Lt : ℝ := (((#Y : ℝ) ^ (2 * c)) ^ m) ^ m with hLtdef
  have hLt : ((L ^ m : ℕ) : ℝ) = Lt := by
    rw [hLtdef, hLdef]
    push_cast
    rfl
  have hv' : (#(dirSet I e) : ℝ) ≤ #DD * Lt := by
    rw [← hLt]
    exact_mod_cast hv
  have hDB' : (#(DD * B') : ℝ) ≤ (#Y : ℝ) ^ (4 * c * m) * #H := by exact_mod_cast hDB
  have hE0 : 0 ≤ X * ∑ x ∈ E, |fs x| :=
    mul_nonneg hX (Finset.sum_nonneg (fun x _ => abs_nonneg _))
  have hE' : X * ∑ x ∈ E, |fs x| ≤ X * (m * (2 ^ m * (r * X / P))) :=
    mul_le_mul_of_nonneg_left hEsum hX
  have hexc' : 12 * (#(dirSet I e) : ℝ) * (X * ∑ x ∈ E, |fs x|) ^ 2 * #(DD * B') ≤
      (θ / 2) ^ 2 * #B' * #DD := by
    have a1 : 12 * (#(dirSet I e) : ℝ) ≤ 12 * (#DD * Lt) := by linarith
    have a2 : (X * ∑ x ∈ E, |fs x|) ^ 2 ≤ (X * (m * (2 ^ m * (r * X / P)))) ^ 2 :=
      pow_le_pow_left₀ hE0 hE' 2
    calc 12 * (#(dirSet I e) : ℝ) * (X * ∑ x ∈ E, |fs x|) ^ 2 * #(DD * B')
        ≤ 12 * (#DD * Lt) * (X * (m * (2 ^ m * (r * X / P)))) ^ 2 *
            ((#Y : ℝ) ^ (4 * c * m) * #H) :=
          mul_le_mul (mul_le_mul a1 a2 (sq_nonneg _) (by positivity)) hDB'
            (Nat.cast_nonneg _) (by positivity)
      _ = #DD * (12 * X ^ 2 * (m * (2 ^ m * (r * X / P))) ^ 2 *
            ((#Y : ℝ) ^ (4 * c * m) * #H) * Lt) := by ring
      _ ≤ #DD * ((θ / 2) ^ 2 * #B) := mul_le_mul_of_nonneg_left hexc (Nat.cast_nonneg _)
      _ = (θ / 2) ^ 2 * #B' * #DD := by rw [hB'card]; ring
  have hmain := count_cosets he B' DD (fun h hh i hi => hslH h (hB'H hh) i hi) hDD fs g
    hfs_line (half_pos hθ) hcostfs E hE hN hgX hexc'
  have hDDpos : (0 : ℝ) < (#DD : ℝ) ^ 2 := by
    have : (0 : ℝ) < #DD := by exact_mod_cast hDD1
    positivity
  have hfinal : (θ / 2) ^ 4 * (#B : ℝ) ^ 3 * (#DD : ℝ) ^ 2 ≤
      (72 * Lt ^ 2 * ((#Y : ℝ) ^ (4 * c * m) * #H) ^ 2 * ((Nk ^ m : ℕ) : ℝ) * (4 ^ m * Φ) ^ 2 *
        Φ * (r * X) ^ 2) * (#DD : ℝ) ^ 2 := by
    calc (θ / 2) ^ 4 * (#B : ℝ) ^ 3 * (#DD : ℝ) ^ 2
        = (θ / 2) ^ 4 * (#B' : ℝ) ^ 3 * (#DD : ℝ) ^ 2 := by rw [hB'card]
      _ ≤ 72 * (#(dirSet I e) : ℝ) ^ 2 * (#(DD * B') : ℝ) ^ 2 * ((Nk ^ m : ℕ) : ℝ) *
            (∑ x, fs x ^ 2) ^ 2 * (∑ x, g x ^ 2) * (∑ x, |g x|) ^ 2 := hmain
      _ ≤ 72 * (#DD * Lt) ^ 2 * ((#Y : ℝ) ^ (4 * c * m) * #H) ^ 2 * ((Nk ^ m : ℕ) : ℝ) *
            (4 ^ m * Φ) ^ 2 * Φ * (r * X) ^ 2 :=
          prod_six_le (sq_nonneg _) (pow_le_pow_left₀ (Nat.cast_nonneg _) hv' 2)
            (sq_nonneg _) (pow_le_pow_left₀ (Nat.cast_nonneg _) hDB' 2) (Nat.cast_nonneg _)
            (sq_nonneg _) (pow_le_pow_left₀ (Finset.sum_nonneg (fun x _ => sq_nonneg _)) hfs2 2)
            (Finset.sum_nonneg (fun x _ => sq_nonneg _)) (hg2 ▸ hΦ) (sq_nonneg _)
            (pow_le_pow_left₀ (Finset.sum_nonneg (fun x _ => abs_nonneg _)) (hg1 ▸ hf1') 2)
      _ = (72 * Lt ^ 2 * ((#Y : ℝ) ^ (4 * c * m) * #H) ^ 2 * ((Nk ^ m : ℕ) : ℝ) *
            (4 ^ m * Φ) ^ 2 * Φ * (r * X) ^ 2) * (#DD : ℝ) ^ 2 := by ring
  have hres := le_of_mul_le_mul_right hfinal hDDpos
  calc (θ / 2) ^ 4 * (#B : ℝ) ^ 3 ≤ 72 * Lt ^ 2 * ((#Y : ℝ) ^ (4 * c * m) * #H) ^ 2 *
        ((Nk ^ m : ℕ) : ℝ) * (4 ^ m * Φ) ^ 2 * Φ * (r * X) ^ 2 := hres
    _ = _ := by
        rw [hLtdef, hNkdef]
        push_cast
        rfl

end Count

end ArithmeticRigidity.AssertionB
