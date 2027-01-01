/-
Lemma 14.1 of Price's manuscript (Hexagon 2612.03581v1) with explicit exponents: Sections 14.1 to
14.4 put together, with Tao's theorem (see `TaoBSG.lean`) as a named hypothesis.

Section 14.2: "Suppose for a contradiction that the set in (14.2) has size at least `rP^δ` along a
subsequence for fixed `δ > 0`. ... Since `|S_{j+1}| ≥ |S_j|P^{−o(ϵ)}` with the stated simultaneous
control, every size is at least `rP^{δ−o(1)}`. Among `1 ≤ j < h` there is therefore a step with
  `|S_{j+1}|/|S_j| ≤ (|S_h|/|S_1|)^{1/(h−1)} ≤ P^{(2m+o(1))/(h−1)} = P^{o(1)}`.
... [Tao's theorem gives] `H`, an element `x0 ∈ G`, and `B ⊂ x0H ∩ S_j` satisfying
  `|B| ≥ rP^{δ−o(1)},   |H^k| ≤ |B|P^{o(1)}   (k ≥ 1 fixed)`.                            (14.5)"
Section 14.4, end: "To finish, let `D` be the number of retained cosets of maps. ... Thus
`|B| ≤ 2vD ≤ rP^{o(1)}`. This contradicts (14.5) and proves Lemma 14.1."

THIS FILE (Claude): the whole chain for one `P`, with every loss `P^{o(1)}` written as a power of
one number `Q` (later `Q = P^{1/D}`, so `P = Q^D`) and natural exponents:
* `one_add_pow_le_nine_eighths`: `(1 + x)^m ≤ 9/8` when `9mx ≤ 1` (the hypothesis of (14.4)).
* `pairMap`, `pairMap_smul`, `pairMap_inj`, `cor_pairMap`: a pair array `g_i = (μ_i, τ_i)` with
  nonzero slopes as an element of `G = ∏_i Aff(F_i)`; its correlation `⟨g f, b⟩` is `M(g)`.
* `sum_sq_le_of_corrBounds`: `‖u‖₂² ≤ rQ²` under (14.1) with the loss `Q`.
* `exists_removed`: **Section 14.1**: the function `f` with the loss `Q^{E+1}`, `E = m(3 + e)`,
  `‖f‖₂² ≤ 2rQ²`, `‖E_V f‖₂² ≤ 2r/Q^e` for every direction, and `⟨g f, b⟩ ≥ ηr/2` on the maps.
* `exists_approx_group`: **Section 14.2**: from at least `rQ^B` maps, Tao's theorem gives `H ∋ 1`
  symmetric with `HH ⊆ YH` and `B' ⊆ x₀H` with `⟨g f, f⟩ ≥ 4rQ²/Q^w` on `B'`, `w = 7·2^n`,
  `|Y| ≤ Q^y`, `|H| ≤ Q^{2y}|B'|` and `|S| ≤ Q^{wn+y}|B'|` (this is (14.5)).
* `count_bound`: the last step: the count of Sections 14.3 and 14.4 (`count_of_approxGroup`) on
  `B'` gives `|S| ≤ rΩ`, `Ω = 36·32^m Q^{y(4cm²+8cm+5+3m)} Q^{tm} Q^{2E} Q^{w(n+4)}`.
* `card_lt_of_exponents`: **Lemma 14.1 with explicit exponents**: if the natural exponents
  `D, e, z, n, t, J, B` satisfy eleven linear inequalities (`e2` to `e13`) and `Q` is at least an
  explicit constant, fewer than `rQ^B` maps satisfy (14.2).
Differences from the manuscript: no subsequences and no limits; every `P^{o(1)}` is an explicit
power of `Q`; the size bounds come from the count of `CosetCount.lean` rather than the count of
triples. The choice of the exponents is in `AffineCorrProof.lean`.
-/
import ArithmeticRigidity.AssertionB.CountFromGroup

open Finset
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

/-- `(1 + x)^m ≤ 9/8` when `9mx ≤ 1`: `(1 + x)^m (1 − x)^m ≤ 1` and `(1 − x)^m ≥ 1 − mx`. -/
theorem one_add_pow_le_nine_eighths {x : ℝ} {m : ℕ} (hx : 0 ≤ x) (hmx : 9 * (m * x) ≤ 1) :
    (1 + x) ^ m ≤ 9 / 8 := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; norm_num
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hpos
  have hx1 : x ≤ 1 / 9 := by nlinarith
  have hB : 1 + (m : ℝ) * (-x) ≤ (1 + -x) ^ m := one_add_mul_le_pow (by linarith) m
  have hprod : (1 + x) ^ m * (1 + -x) ^ m ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hpos' : 0 ≤ (1 + x) ^ m := by positivity
  have h89 : (8 : ℝ) / 9 ≤ (1 + -x) ^ m := by linarith
  have := mul_le_mul_of_nonneg_left h89 hpos'
  linarith

/-- **The affine maps of a pair array**: `g_i = (μ_i, τ_i)` as the map `z ↦ μ_i z + τ_i` of
`F_i` (the identity where `μ_i = 0`, which does not occur for the maps of (14.2)). -/
noncomputable def pairMap {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)]
    (g : ∀ i, F i × F i) : ∀ i, AffMap (F i) := fun i =>
  if h : (g i).1 = 0 then 1 else ⟨Units.mk0 (g i).1 h, (g i).2⟩

section Bridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (F i)] in
theorem pairMap_smul {g : ∀ i, F i × F i} (hg : ∀ i, (g i).1 ≠ 0) (x : ∀ i, F i) :
    pairMap g • x = affPair g x := by
  funext i
  simp only [Pi.smul_apply', pairMap, dite_eq_right (hg i), AffMap.smul_def, affPair, Units.val_mk0]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (F i)] in
theorem pairMap_inj {g g' : ∀ i, F i × F i} (hg : ∀ i, (g i).1 ≠ 0) (hg' : ∀ i, (g' i).1 ≠ 0)
    (h : pairMap g = pairMap g') : g = g' := by
  funext i
  have hi := congrFun h i
  simp only [pairMap, dite_eq_right (hg i), dite_eq_right (hg' i)] at hi
  have h1 := congrArg (fun k : AffMap (F i) => (k.s : F i)) hi
  have h2 := congrArg AffMap.t hi
  simp only [Units.val_mk0] at h1
  exact Prod.ext h1 h2

/-- The correlation of §14.2 at `pairMap g` is the correlation `M(g)` of (14.2). -/
theorem cor_pairMap {g : ∀ i, F i × F i} (hg : ∀ i, (g i).1 ≠ 0) (u w : (∀ i, F i) → ℝ) :
    cor u w (pairMap g) = corr univ g u w := by
  rw [corr_univ_eq]
  unfold cor
  exact Finset.sum_congr rfl (fun x _ => by rw [pairMap_smul hg])

end Bridge


section Count

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : ι → Type} [∀ i, Field (F i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

/-- `‖u‖₂² ≤ rQ²` under the bounds (14.1) with the loss `Q`. -/
theorem sum_sq_le_of_corrBounds {u : (∀ i, F i) → ℝ} {r P Q : ℝ} (hu : CorrBounds u r P Q)
    (hQ : 0 ≤ Q) : ∑ x, u x ^ 2 ≤ r * Q ^ 2 := by
  obtain ⟨h0, h1, h2, -, -⟩ := hu
  calc ∑ x, u x ^ 2 ≤ ∑ x, Q * u x :=
        Finset.sum_le_sum (fun x _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (h2 x) (h0 x))
    _ = Q * ∑ x, u x := by rw [Finset.mul_sum]
    _ ≤ Q * (r * Q) := mul_le_mul_of_nonneg_left h1 hQ
    _ = r * Q ^ 2 := by ring

variable [∀ i, Fact (ringChar (F i)).Prime]

/-- **Section 14.1 with explicit exponents**: for `P = Q^D`, the loss `Q`, `r > 0` and
`θ = r/Q^e` with `18mQ^{3+e} ≤ ...`, the function `f = ∏_i (1 − ∑_{V∈𝒱_i} E_V) a` has the bounds
(14.1) with the loss `Q^{E+1}`, `E = m(3 + e)`, `‖f‖₂² ≤ 2rQ²`, `‖E_V f‖₂² ≤ 2r/Q^e` for every
direction `V`, and `⟨g f, b⟩ ≥ ηr/2` for every map of (14.2). -/
theorem exists_removed {m : ℕ} (hm : Fintype.card ι = m) {Q r η : ℝ} {D e E : ℕ}
    (hE : E = m * (3 + e)) (hp : ∀ i, Q ^ D ≤ ringChar (F i)) (hr0 : 0 < r)
    {a b : (∀ i, F i) → ℝ} (ha : CorrBounds a r (Q ^ D) Q) (hb : CorrBounds b r (Q ^ D) Q)
    (S : Finset (∀ i, F i × F i)) (hS : ∀ g ∈ S, CorrMap a b m η r g)
    (hQ : 32 ≤ Q) (hk1 : 18 * (m : ℝ) ≤ Q) (e2 : 3 + e ≤ D) (e4 : 4 * E + 3 + e ≤ D) :
    ∃ f : (∀ i, F i) → ℝ, CorrBounds (fun x => |f x|) r (Q ^ D) (Q ^ (E + 1)) ∧
      ∑ x, f x ^ 2 ≤ 2 * r * Q ^ 2 ∧
      (∀ i, ∀ V ∈ lines (F i), ∑ x, avgL i V f x ^ 2 ≤ 2 * r / Q ^ e) ∧
      ∀ g ∈ S, η * r / 2 ≤ cor f b (pairMap g) := by
  have hQ1 : (1 : ℝ) ≤ Q := by linarith
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hk4 : (m : ℝ) ≤ Q := by linarith
  have hmc : ((Fintype.card ι : ℕ) : ℝ) = m := by rw [hm]
  have hP0 : (0 : ℝ) < Q ^ D := pow_pos hQ0 D
  have hQe : (0 : ℝ) < Q ^ e := pow_pos hQ0 e
  have hsel2 : 2 * (r * Q ^ 2 / Q ^ D) ≤ r / Q ^ e := by
    rw [le_div_iff₀ hQe]
    have h : 2 * Q ^ (2 + e) ≤ Q ^ D := by
      calc 2 * Q ^ (2 + e) ≤ Q * Q ^ (2 + e) := by gcongr; linarith
        _ = Q ^ (3 + e) := by ring
        _ ≤ Q ^ D := pow_le_pow_right₀ hQ1 e2
    calc 2 * (r * Q ^ 2 / Q ^ D) * Q ^ e = r * (2 * Q ^ (2 + e) / Q ^ D) := by ring
      _ ≤ r * 1 := by gcongr; rw [div_le_one hP0]; exact h
      _ = r := mul_one r
  obtain ⟨hcard𝒱, hfB, hf2, hfavg, hcorr⟩ := removal_of_selection ha hr0.le hP0 hp hsel2
  set 𝒱 := selDirs a (r / Q ^ e) with h𝒱def
  set f := removeAt 𝒱 univ a with hfdef
  have hV : ∀ i, (#(𝒱 i) : ℝ) ≤ 2 * Q ^ (2 + e) := by
    intro i
    have h' : (#(𝒱 i) : ℝ) * r ≤ 2 * Q ^ (2 + e) * r := by
      calc (#(𝒱 i) : ℝ) * r = (#(𝒱 i) : ℝ) * (r / Q ^ e) * Q ^ e := by
            rw [mul_assoc, div_mul_cancel₀ r hQe.ne']
        _ ≤ 2 * (r * Q ^ 2) * Q ^ e := mul_le_mul_of_nonneg_right (hcard𝒱 i) hQe.le
        _ = 2 * Q ^ (2 + e) * r := by ring
    exact le_of_mul_le_mul_right h' hr0
  have hNb : remNorm 𝒱 ≤ Q ^ E := by
    unfold remNorm
    calc ∏ i, (1 + (#(𝒱 i) : ℝ)) ≤ ∏ _i : ι, Q ^ (3 + e) :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => by
            have h1 := hV i
            have h2 : 1 ≤ Q ^ (2 + e) := one_le_pow₀ hQ1
            calc 1 + (#(𝒱 i) : ℝ) ≤ 1 + 2 * Q ^ (2 + e) := by linarith
              _ ≤ Q * Q ^ (2 + e) := by nlinarith
              _ = Q ^ (3 + e) := by ring)
      _ = Q ^ E := by rw [Finset.prod_const, Finset.card_univ, hm, ← pow_mul, hE, Nat.mul_comm]
  have hN4 : remNorm 𝒱 ^ 4 ≤ Q ^ (4 * E) := by
    calc remNorm 𝒱 ^ 4 ≤ (Q ^ E) ^ 4 :=
          pow_le_pow_left₀ (by linarith [one_le_remNorm 𝒱]) hNb 4
      _ = Q ^ (4 * E) := by rw [← pow_mul, Nat.mul_comm]
  have hβ4 : (Fintype.card ι : ℝ) * remNorm 𝒱 ^ 4 * (r * Q ^ 2 / Q ^ D) ≤ r / Q ^ e := by
    rw [hmc, le_div_iff₀ hQe]
    have h : (m : ℝ) * Q ^ (4 * E) * Q ^ 2 * Q ^ e ≤ Q ^ D := by
      calc (m : ℝ) * Q ^ (4 * E) * Q ^ 2 * Q ^ e = m * Q ^ (4 * E + 2 + e) := by ring
        _ ≤ Q * Q ^ (4 * E + 2 + e) := by gcongr
        _ = Q ^ (4 * E + 3 + e) := by ring
        _ ≤ Q ^ D := pow_le_pow_right₀ hQ1 e4
    calc (m : ℝ) * remNorm 𝒱 ^ 4 * (r * Q ^ 2 / Q ^ D) * Q ^ e
        = r * ((m * remNorm 𝒱 ^ 4 * Q ^ 2 * Q ^ e) / Q ^ D) := by ring
      _ ≤ r * 1 := by
          gcongr
          rw [div_le_one hP0]
          calc (m : ℝ) * remNorm 𝒱 ^ 4 * Q ^ 2 * Q ^ e
              ≤ m * Q ^ (4 * E) * Q ^ 2 * Q ^ e := by gcongr
            _ ≤ Q ^ D := h
      _ = r := mul_one r
  have hprod : ∏ i, (1 + (#(𝒱 i) : ℝ) / ringChar (F i)) ≤ 9 / 8 := by
    have hle : ∀ i, (#(𝒱 i) : ℝ) / ringChar (F i) ≤ 2 * Q ^ (2 + e) / Q ^ D := by
      intro i
      have hpi : (0 : ℝ) < ringChar (F i) := hP0.trans_le (hp i)
      calc (#(𝒱 i) : ℝ) / ringChar (F i) ≤ 2 * Q ^ (2 + e) / ringChar (F i) :=
            div_le_div_of_nonneg_right (hV i) hpi.le
        _ ≤ 2 * Q ^ (2 + e) / Q ^ D := div_le_div_of_nonneg_left (by positivity) hP0 (hp i)
    calc ∏ i, (1 + (#(𝒱 i) : ℝ) / ringChar (F i)) ≤ ∏ _i : ι, (1 + 2 * Q ^ (2 + e) / Q ^ D) :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => by linarith [hle i])
      _ = (1 + 2 * Q ^ (2 + e) / Q ^ D) ^ m := by rw [Finset.prod_const, Finset.card_univ, hm]
      _ ≤ 9 / 8 := one_add_pow_le_nine_eighths (by positivity) (by
          rw [show 9 * ((m : ℝ) * (2 * Q ^ (2 + e) / Q ^ D)) = 18 * m * Q ^ (2 + e) / Q ^ D by
            ring, div_le_one hP0]
          calc 18 * (m : ℝ) * Q ^ (2 + e) ≤ Q * Q ^ (2 + e) := by gcongr
            _ = Q ^ (3 + e) := by ring
            _ ≤ Q ^ D := pow_le_pow_right₀ hQ1 e2)
  refine ⟨f, hfB.mono hr0.le hP0 (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right hNb hQ0.le),
    ?_, fun i V hV' => ?_, fun g hg => ?_⟩
  · have h1 := sum_sq_le_of_corrBounds ha hQ0.le
    have h2 : r / Q ^ e ≤ r * Q ^ 2 := (div_le_self hr0.le (one_le_pow₀ hQ1)).trans
      (le_mul_of_one_le_right hr0.le (one_le_pow₀ hQ1))
    linarith [hf2, hβ4]
  · have h1 := hfavg i V hV'
    have h2 : 2 * r / Q ^ e = r / Q ^ e + r / Q ^ e := by ring
    linarith [hβ4]
  · have hgm := hS g hg
    rw [cor_pairMap hgm.1]
    have h1 := hcorr b hb.1 m hm η g hgm hprod
    have h2 := hgm.2.1
    linarith

omit [∀ i, Fact (ringChar (F i)).Prime] in
/-- **Section 14.2 with explicit exponents**: from a set `S'` of at least `rQ^B` maps with
`⟨g f, b⟩ ≥ α₀ ≥ r/(2Q)`, Tao's theorem gives a symmetric `H ∋ 1` with `HH ⊆ YH` and a set `B'`
of maps in one left coset `x₀H` with `⟨g f, f⟩ ≥ θ = 4rQ²/Q^w` on `B'`, all of size at most
`Q^y` times `|B'|`, and `|S'| ≤ Q^{wn}|L|` for the level set `L ⊇ B'`. -/
theorem exists_approx_group {C : ℝ} (hT : TaoBSGBound C) {C₀ : ℕ} (hC₀ : C ≤ C₀)
    {m : ℕ} (hm : Fintype.card ι = m) {Q r : ℝ} {D z n B E w y : ℕ}
    (hw : w = 7 * 2 ^ n) (hy : y = z * C₀ + 1) (hr0 : 0 < r) (hr : r ≤ Q ^ (2 * m * D))
    {f b : (∀ i, F i) → ℝ} (hfB : CorrBounds (fun x => |f x|) r (Q ^ D) (Q ^ (E + 1)))
    (hf2 : ∑ x, f x ^ 2 ≤ 2 * r * Q ^ 2) (hb : CorrBounds b r (Q ^ D) Q)
    (S' : Finset (∀ i, AffMap (F i))) {α₀ : ℝ} (hα₀ : r / (2 * Q) ≤ α₀)
    (hS' : ∀ g ∈ S', α₀ ≤ cor f b g) (hcard : r * Q ^ B ≤ #S')
    (hQ : 32 ≤ Q) (hQC : (C₀ : ℝ) + 1 ≤ Q) (hk4 : (m : ℝ) ≤ Q) (hn : 1 ≤ n)
    (e5 : w ≤ z) (e6 : 2 * E + w + 1 ≤ D) (e7 : 2 * m * D + 4 * E + 3 * w ≤ z * n + B) :
    ∃ (H Y L B' : Finset (∀ i, AffMap (F i))) (x₀ : ∀ i, AffMap (F i)),
      1 ∈ H ∧ H⁻¹ = H ∧ H * H ⊆ Y * H ∧ B' ⊆ x₀ • H ∧
      (∀ g ∈ B', 4 * r * Q ^ 2 / Q ^ w ≤ cor f f g) ∧
      (#Y : ℝ) ≤ Q ^ y ∧ (#H : ℝ) ≤ Q ^ y * #L ∧ (#H : ℝ) ≤ (Q ^ y) ^ 2 * #B' ∧
      (#L : ℝ) ≤ Q ^ y * #B' ∧ (#L : ℝ) ≤ Q ^ (4 * m * D + 4 * E + 2 * w) ∧ (1 : ℝ) ≤ #B' ∧
      (#S' : ℝ) ≤ Q ^ (w * n) * #L := by
  classical
  have hQ1 : (1 : ℝ) ≤ Q := by linarith
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hP0 : (0 : ℝ) < Q ^ D := pow_pos hQ0 D
  have hQw : (0 : ℝ) < Q ^ w := pow_pos hQ0 w
  have hmc : ((Fintype.card ι : ℕ) : ℝ) = m := by rw [hm]
  -- the sums of squares are positive
  have hSpos : (0 : ℝ) < #S' := lt_of_lt_of_le (by positivity) hcard
  obtain ⟨g₀, hg₀⟩ : S'.Nonempty := Finset.card_pos.1 (by exact_mod_cast hSpos)
  have hα₀0 : 0 < α₀ := lt_of_lt_of_le (by positivity) hα₀
  have hcs := cor_sq_le f b g₀
  have hcor₀ := hS' g₀ hg₀
  have hsum0 : 0 < (∑ x, f x ^ 2) * ∑ y, b y ^ 2 := by nlinarith
  have hA0 : 0 ≤ ∑ x, f x ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  obtain ⟨hΦf, hQb⟩ : 0 < ∑ x, f x ^ 2 ∧ 0 < ∑ y, b y ^ 2 := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hsum0 with h | h
    · exact h
    · linarith [h.1]
  -- the thresholds stay above `θ`
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = 4 * r * Q ^ 2 / Q ^ w := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθdef]; positivity
  have hlev : ∀ l ≤ n, θ ≤ levThr f b α₀ l := by
    intro l hl
    have hb2 := sum_sq_le_of_corrBounds hb hQ0.le
    have hγ : r * (1 / (8 * Q ^ 4)) ≤ α₀ ^ 2 / (2 * ∑ y, b y ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      calc r * (1 / (8 * Q ^ 4)) * (2 * ∑ y, b y ^ 2)
          ≤ r * (1 / (8 * Q ^ 4)) * (2 * (r * Q ^ 2)) := by gcongr
        _ = (r / (2 * Q)) ^ 2 := by field_simp; ring
        _ ≤ α₀ ^ 2 := pow_le_pow_left₀ (by positivity) hα₀ 2
    have hΦ' : ∑ x, f x ^ 2 ≤ r * (2 * Q ^ 2) := by linarith
    have h := nthr_ge hr0 (by positivity : (0 : ℝ) ≤ 1 / (8 * Q ^ 4))
      (by positivity : (0 : ℝ) < 2 * Q ^ 2) hΦf hγ hΦ' l
    show θ ≤ nthr (α₀ ^ 2 / (2 * ∑ y, b y ^ 2)) (∑ x, f x ^ 2) l
    refine le_trans ?_ h
    have hq : (1 / (8 * Q ^ 4)) / (2 * (2 * Q ^ 2)) = 1 / (32 * Q ^ 6) := by field_simp; ring
    rw [hq]
    have hQ6 : (1 : ℝ) ≤ Q ^ 6 := one_le_pow₀ hQ1
    have hq1 : 1 / Q ^ 7 ≤ 1 / (32 * Q ^ 6) := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      calc 32 * Q ^ 6 ≤ Q * Q ^ 6 := by gcongr
        _ = Q ^ 7 := by ring
    have hq2 : (1 / (32 * Q ^ 6)) ^ (2 ^ n) ≤ (1 / (32 * Q ^ 6)) ^ (2 ^ l) :=
      pow_le_pow_of_le_one (by positivity) (by rw [div_le_one (by positivity)]; linarith)
        (Nat.pow_le_pow_right (by norm_num) hl)
    have hq3 : (1 / Q ^ 7) ^ (2 ^ n) ≤ (1 / (32 * Q ^ 6)) ^ (2 ^ n) :=
      pow_le_pow_left₀ (by positivity) hq1 _
    have hq4 : (1 / Q ^ 7) ^ (2 ^ n) = 1 / Q ^ w := by rw [one_div_pow, ← pow_mul, hw]
    calc θ = r * (2 * (2 * Q ^ 2)) * (1 / Q ^ w) := by rw [hθdef]; ring
      _ ≤ r * (2 * (2 * Q ^ 2)) * (1 / (32 * Q ^ 6)) ^ (2 ^ l) := by
          rw [← hq4]; exact mul_le_mul_of_nonneg_left (hq3.trans hq2) (by positivity)
  -- every level set is small
  have hlevel : ∀ β' : ℝ, θ ≤ β' →
      (#(corSet f β' : Finset (∀ i, AffMap (F i))) : ℝ) * θ ^ 2 ≤ 2 * (r * Q ^ (E + 1)) ^ 4 := by
    intro β' hβ'
    have hside : 2 * (Fintype.card ι : ℝ) * Q ^ (E + 1) * (r * Q ^ (E + 1) / Q ^ D) ≤ θ := by
      rw [hmc, hθdef, le_div_iff₀ hQw]
      have h6 : (m : ℝ) * Q ^ (2 * E + w) ≤ Q ^ D := by
        calc (m : ℝ) * Q ^ (2 * E + w) ≤ Q * Q ^ (2 * E + w) := by gcongr
          _ = Q ^ (2 * E + w + 1) := by ring
          _ ≤ Q ^ D := pow_le_pow_right₀ hQ1 e6
      have hrQ : 0 < r * Q ^ 2 := mul_pos hr0 (pow_pos hQ0 2)
      calc 2 * (m : ℝ) * Q ^ (E + 1) * (r * Q ^ (E + 1) / Q ^ D) * Q ^ w
          = 2 * r * Q ^ 2 * ((m * Q ^ (2 * E + w)) / Q ^ D) := by ring
        _ ≤ 2 * r * Q ^ 2 * 1 := by gcongr; rw [div_le_one hP0]; exact h6
        _ ≤ 4 * r * Q ^ 2 := by linarith
    have h := card_corSet_le f hfB.2.2.1 hfB.2.2.2.1 hθ0 hside hβ'
    calc _ ≤ 2 * (∑ x, |f x|) ^ 4 := h
      _ ≤ 2 * (r * Q ^ (E + 1)) ^ 4 := by gcongr; exact hfB.2.1
  have hU' : 2 * (r * Q ^ (E + 1)) ^ 4 / θ ^ 2 = r ^ 2 * Q ^ (4 * E) * Q ^ (2 * w) / 8 := by
    rw [hθdef]; field_simp; ring
  have hU : (#(levSet f b α₀ n : Finset (∀ i, AffMap (F i))) : ℝ) ≤
      2 * (r * Q ^ (E + 1)) ^ 4 / θ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact hlevel _ (hlev n le_rfl)
  have hθΦ : 2 / Q ^ w ≤ θ / ∑ x, f x ^ 2 := by
    rw [div_le_div_iff₀ hQw hΦf, hθdef, div_mul_cancel₀ _ hQw.ne']
    linarith
  have hKθ : ∑ x, f x ^ 2 ≤ Q ^ z * θ := by
    have hwz : Q ^ w ≤ Q ^ z := pow_le_pow_right₀ hQ1 e5
    have h4 : 4 * r * Q ^ 2 = Q ^ w * θ := by rw [hθdef]; field_simp
    have hrQ : 0 < r * Q ^ 2 := mul_pos hr0 (pow_pos hQ0 2)
    calc ∑ x, f x ^ 2 ≤ 2 * r * Q ^ 2 := hf2
      _ ≤ 4 * r * Q ^ 2 := by linarith
      _ = Q ^ w * θ := h4
      _ ≤ Q ^ z * θ := mul_le_mul_of_nonneg_right hwz hθ0.le
  have hKU : 2 * (r * Q ^ (E + 1)) ^ 4 / θ ^ 2 ≤ (Q ^ z) ^ n * (#S' * (θ / ∑ x, f x ^ 2)) := by
    rw [hU']
    have h7 : r * (Q ^ (4 * E) * Q ^ (3 * w)) ≤ Q ^ (z * n + B) := by
      calc r * (Q ^ (4 * E) * Q ^ (3 * w)) ≤ Q ^ (2 * m * D) * (Q ^ (4 * E) * Q ^ (3 * w)) := by
            gcongr
        _ = Q ^ (2 * m * D + 4 * E + 3 * w) := by ring
        _ ≤ Q ^ (z * n + B) := pow_le_pow_right₀ hQ1 e7
    have h8 : r ^ 2 * Q ^ (4 * E) * Q ^ (2 * w) / 8 ≤ r * Q ^ B * (2 / Q ^ w) * Q ^ (z * n) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
      have h9 : r * Q ^ B * (2 / Q ^ w) * Q ^ (z * n) * 8 = 16 * r * Q ^ (z * n + B) / Q ^ w := by
        ring
      rw [h9, le_div_iff₀ hQw]
      have hrQ : 0 < r * Q ^ (z * n + B) := mul_pos hr0 (pow_pos hQ0 _)
      calc r ^ 2 * Q ^ (4 * E) * Q ^ (2 * w) * Q ^ w = r * (r * (Q ^ (4 * E) * Q ^ (3 * w))) := by
            ring
        _ ≤ r * Q ^ (z * n + B) := mul_le_mul_of_nonneg_left h7 hr0.le
        _ ≤ 16 * r * Q ^ (z * n + B) := by linarith
    calc r ^ 2 * Q ^ (4 * E) * Q ^ (2 * w) / 8 ≤ r * Q ^ B * (2 / Q ^ w) * Q ^ (z * n) := h8
      _ ≤ (#S' : ℝ) * (θ / ∑ x, f x ^ 2) * Q ^ (z * n) := by gcongr
      _ = (Q ^ z) ^ n * (#S' * (θ / ∑ x, f x ^ 2)) := by rw [← pow_mul]; ring
  -- Section 14.2 with Tao's theorem
  obtain ⟨k, hk, H, Y, x₀, h1H, hinv, hHY, hYc, hHc, hLc, hSL⟩ :=
    approxGroup_of_cor hT f b S' (by omega : 0 < n) hα₀0.le hS' ⟨g₀, hg₀⟩ hQb hΦf hθ0 hlev
      (one_le_pow₀ hQ1) hKθ hU hKU
  set L := (levSet f b α₀ k : Finset (∀ i, AffMap (F i))) with hLdef
  have hK1 : (1 : ℝ) ≤ Q ^ z := one_le_pow₀ hQ1
  have hCK : C * (Q ^ z) ^ C ≤ C₀ * Q ^ (z * C₀) := by
    have h1 : (Q ^ z) ^ C ≤ (Q ^ z) ^ (C₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 hC₀
    rw [Real.rpow_natCast, ← pow_mul] at h1
    calc C * (Q ^ z) ^ C ≤ C₀ * (Q ^ z) ^ C :=
          mul_le_mul_of_nonneg_right hC₀ (Real.rpow_nonneg (by positivity) C)
      _ ≤ C₀ * Q ^ (z * C₀) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have hY0 : (C₀ : ℝ) * Q ^ (z * C₀) + 1 ≤ Q ^ y := by
    have h1 : 1 ≤ Q ^ (z * C₀) := one_le_pow₀ hQ1
    calc (C₀ : ℝ) * Q ^ (z * C₀) + 1 ≤ C₀ * Q ^ (z * C₀) + Q ^ (z * C₀) := by linarith
      _ = (C₀ + 1) * Q ^ (z * C₀) := by ring
      _ ≤ Q * Q ^ (z * C₀) := by gcongr
      _ = Q ^ y := by rw [hy]; ring
  have hKc0 : (0 : ℝ) ≤ C₀ * Q ^ (z * C₀) := by positivity
  have hLB : (#L : ℝ) ≤ C₀ * Q ^ (z * C₀) * #(L ∩ x₀ • H) :=
    hLc.trans (mul_le_mul_of_nonneg_right hCK (Nat.cast_nonneg _))
  have hHL : (#H : ℝ) ≤ C₀ * Q ^ (z * C₀) * #L + 1 :=
    hHc.trans (add_le_add (mul_le_mul_of_nonneg_right hCK (Nat.cast_nonneg _)) le_rfl)
  have hLpos : (0 : ℝ) < #L :=
    lt_of_lt_of_le (mul_pos hSpos (pow_pos (div_pos hθ0 hΦf) _)) hSL
  obtain ⟨g₁, hg₁⟩ : L.Nonempty := Finset.card_pos.1 (by exact_mod_cast hLpos)
  have hθΦ1 : θ / ∑ x, f x ^ 2 ≤ 1 := by
    rw [div_le_one hΦf]
    exact (hlev k hk.le).trans ((mem_levSet.1 hg₁).trans (cor_le f g₁))
  have hB'pos : (0 : ℝ) < #(L ∩ x₀ • H) := by
    by_contra h0
    push Not at h0
    have h00 : (#(L ∩ x₀ • H) : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
    rw [h00, mul_zero] at hLB
    linarith
  have hB'1 : (1 : ℝ) ≤ #(L ∩ x₀ • H) := by
    have h : 0 < #(L ∩ x₀ • H) := by exact_mod_cast hB'pos
    exact_mod_cast h
  refine ⟨H, Y, L, L ∩ x₀ • H, x₀, h1H, hinv, hHY, Finset.inter_subset_right, ?_, by linarith,
    ?_, ?_, ?_, ?_, hB'1, ?_⟩
  · intro g hg
    rw [← hθdef]
    exact (hlev k hk.le).trans (mem_levSet.1 (Finset.mem_inter.1 hg).1)
  · have hL1 : (1 : ℝ) ≤ #L := by
      have h : 0 < #L := by exact_mod_cast hLpos
      exact_mod_cast h
    calc (#H : ℝ) ≤ C₀ * Q ^ (z * C₀) * #L + 1 := hHL
      _ ≤ C₀ * Q ^ (z * C₀) * #L + #L := by linarith
      _ = (C₀ * Q ^ (z * C₀) + 1) * #L := by ring
      _ ≤ Q ^ y * #L := by gcongr
  · calc (#H : ℝ) ≤ C₀ * Q ^ (z * C₀) * #L + 1 := hHL
      _ ≤ C₀ * Q ^ (z * C₀) * (C₀ * Q ^ (z * C₀) * #(L ∩ x₀ • H)) + #(L ∩ x₀ • H) := by
          gcongr
      _ = ((C₀ * Q ^ (z * C₀)) ^ 2 + 1) * #(L ∩ x₀ • H) := by ring
      _ ≤ (Q ^ y) ^ 2 * #(L ∩ x₀ • H) := by
          gcongr
          nlinarith [pow_le_pow_left₀ (by positivity) hY0 2]
  · exact hLB.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  · have h1 : (#L : ℝ) ≤ 2 * (r * Q ^ (E + 1)) ^ 4 / θ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; exact hlevel _ (hlev k hk.le)
    rw [hU'] at h1
    have hr2 : r ^ 2 ≤ Q ^ (4 * m * D) := by
      calc r ^ 2 ≤ (Q ^ (2 * m * D)) ^ 2 := pow_le_pow_left₀ hr0.le hr 2
        _ = Q ^ (4 * m * D) := by rw [← pow_mul]; ring_nf
    calc (#L : ℝ) ≤ r ^ 2 * Q ^ (4 * E) * Q ^ (2 * w) / 8 := h1
      _ ≤ r ^ 2 * Q ^ (4 * E) * Q ^ (2 * w) := div_le_self (by positivity) (by norm_num)
      _ ≤ Q ^ (4 * m * D) * Q ^ (4 * E) * Q ^ (2 * w) := by gcongr
      _ = Q ^ (4 * m * D + 4 * E + 2 * w) := by ring
  · have h1 : (1 / Q ^ w) ^ n ≤ (θ / ∑ x, f x ^ 2) ^ (k + 1) := by
      have h0 : 1 / Q ^ w ≤ θ / ∑ x, f x ^ 2 :=
        (div_le_div_of_nonneg_right (by norm_num) hQw.le).trans hθΦ
      calc (1 / Q ^ w) ^ n ≤ (θ / ∑ x, f x ^ 2) ^ n := pow_le_pow_left₀ (by positivity) h0 n
        _ ≤ (θ / ∑ x, f x ^ 2) ^ (k + 1) :=
            pow_le_pow_of_le_one (by positivity) hθΦ1 (by omega)
    have h2 : (#S' : ℝ) * (1 / Q ^ w) ^ n ≤ #L :=
      (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans hSL
    have h3 : (1 / Q ^ w) ^ n = 1 / Q ^ (w * n) := by rw [one_div_pow, ← pow_mul]
    rw [h3, mul_one_div, div_le_iff₀ (by positivity)] at h2
    rw [mul_comm]
    exact h2

/-- **The last step of the count**: from the bound of Sections 14.3 and 14.4 on `|B'|` and
`|S| ≤ Q^{wn}|L| ≤ Q^{wn+y}|B'|`, the bound `|S| ≤ rΩ` with
`Ω = 36·32^m Q^{y(4cm² + 8cm + 5 + 3m)} Q^{tm} Q^{2E} Q^{w(n+4)}`. -/
theorem count_bound {Q r Yc Hc Bc Sc Lc Fc : ℝ} {m c t y E w n : ℕ} (hQ1 : 1 ≤ Q) (hr0 : 0 < r)
    (hY0 : 0 ≤ Yc) (hY : Yc ≤ Q ^ y) (hH0 : 0 ≤ Hc) (hH : Hc ≤ (Q ^ y) ^ 2 * Bc) (hB1 : 1 ≤ Bc)
    (hF0 : 0 ≤ Fc) (hF : Fc ≤ 2 * Q ^ t * (Q ^ y) ^ 3) (h4 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2)
    (hcount : (4 * r * Q ^ 2 / Q ^ w / 2) ^ 4 * Bc ^ 3 ≤ 72 * (((Yc ^ (2 * c)) ^ m) ^ m) ^ 2 *
      (Yc ^ (4 * c * m) * Hc) ^ 2 * Fc ^ m * (4 ^ m * (2 * r * Q ^ 2)) ^ 2 * (2 * r * Q ^ 2) *
      (r * Q ^ (E + 1)) ^ 2)
    (hSL : Sc ≤ Q ^ (w * n) * Lc) (hLB : Lc ≤ Q ^ y * Bc) :
    Sc ≤ r * (36 * ((2 : ℝ) ^ m) ^ 5 * (Q ^ y) ^ (4 * c * m ^ 2 + 8 * c * m + 5 + 3 * m) *
      Q ^ (t * m) * Q ^ (2 * E) * Q ^ (w * (n + 4))) := by
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hQw : (0 : ℝ) < Q ^ w := pow_pos hQ0 w
  have hB0 : (0 : ℝ) < Bc := by linarith
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, R₁ = 576 * ((2 : ℝ) ^ m) ^ 5 *
      (Q ^ y) ^ (4 * c * m ^ 2 + 8 * c * m + 4 + 3 * m) * Q ^ (t * m) * r ^ 5 * Q ^ (2 * E) *
      Q ^ 8 := ⟨_, rfl⟩
  have h1 : 72 * (((Yc ^ (2 * c)) ^ m) ^ m) ^ 2 * (Yc ^ (4 * c * m) * Hc) ^ 2 * Fc ^ m ≤
      72 * ((((Q ^ y) ^ (2 * c)) ^ m) ^ m) ^ 2 * ((Q ^ y) ^ (4 * c * m) * ((Q ^ y) ^ 2 * Bc)) ^ 2 *
        (2 * Q ^ t * (Q ^ y) ^ 3) ^ m := by gcongr
  have hi : (4 * r * Q ^ 2 / Q ^ w / 2) ^ 4 * Bc ^ 3 ≤ R₁ * Bc ^ 2 := by
    refine hcount.trans ?_
    calc 72 * (((Yc ^ (2 * c)) ^ m) ^ m) ^ 2 * (Yc ^ (4 * c * m) * Hc) ^ 2 * Fc ^ m *
          (4 ^ m * (2 * r * Q ^ 2)) ^ 2 * (2 * r * Q ^ 2) * (r * Q ^ (E + 1)) ^ 2
        ≤ 72 * ((((Q ^ y) ^ (2 * c)) ^ m) ^ m) ^ 2 *
          ((Q ^ y) ^ (4 * c * m) * ((Q ^ y) ^ 2 * Bc)) ^ 2 *
          (2 * Q ^ t * (Q ^ y) ^ 3) ^ m * (4 ^ m * (2 * r * Q ^ 2)) ^ 2 * (2 * r * Q ^ 2) *
          (r * Q ^ (E + 1)) ^ 2 := by
          have h2 : 0 ≤ (4 ^ m * (2 * r * Q ^ 2)) ^ 2 * (2 * r * Q ^ 2) *
              (r * Q ^ (E + 1)) ^ 2 := by
            positivity
          have := mul_le_mul_of_nonneg_right h1 h2
          calc _ = 72 * (((Yc ^ (2 * c)) ^ m) ^ m) ^ 2 * (Yc ^ (4 * c * m) * Hc) ^ 2 * Fc ^ m *
                ((4 ^ m * (2 * r * Q ^ 2)) ^ 2 * (2 * r * Q ^ 2) * (r * Q ^ (E + 1)) ^ 2) := by ring
            _ ≤ _ := this
            _ = _ := by ring
      _ = R₁ * Bc ^ 2 := by rw [hR₁, h4]; ring
  have hiii : (2 * r * Q ^ 2 / Q ^ w) ^ 4 * Bc ≤ R₁ := by
    have h2 : (2 * r * Q ^ 2 / Q ^ w) ^ 4 * Bc * Bc ^ 2 ≤ R₁ * Bc ^ 2 := by
      calc (2 * r * Q ^ 2 / Q ^ w) ^ 4 * Bc * Bc ^ 2
          = (4 * r * Q ^ 2 / Q ^ w / 2) ^ 4 * Bc ^ 3 := by ring
        _ ≤ R₁ * Bc ^ 2 := hi
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hiv : Sc ≤ Q ^ (w * n) * (Q ^ y * Bc) :=
    hSL.trans (mul_le_mul_of_nonneg_left hLB (by positivity))
  have hvi : Sc * (16 * r ^ 4 * Q ^ 8) ≤ r * (36 * ((2 : ℝ) ^ m) ^ 5 *
      (Q ^ y) ^ (4 * c * m ^ 2 + 8 * c * m + 5 + 3 * m) * Q ^ (t * m) * Q ^ (2 * E) *
      Q ^ (w * (n + 4))) * (16 * r ^ 4 * Q ^ 8) := by
    calc Sc * (16 * r ^ 4 * Q ^ 8)
        = Sc * (2 * r * Q ^ 2 / Q ^ w) ^ 4 * Q ^ (4 * w) := by field_simp; ring
      _ ≤ Q ^ (w * n) * (Q ^ y * Bc) * (2 * r * Q ^ 2 / Q ^ w) ^ 4 * Q ^ (4 * w) := by gcongr
      _ = Q ^ (w * n) * Q ^ y * ((2 * r * Q ^ 2 / Q ^ w) ^ 4 * Bc) * Q ^ (4 * w) := by ring
      _ ≤ Q ^ (w * n) * Q ^ y * R₁ * Q ^ (4 * w) := by gcongr
      _ = _ := by rw [hR₁]; ring
  exact le_of_mul_le_mul_right hvi (by positivity)

omit [∀ i, Fact (ringChar (F i)).Prime] in
/-- **Lemma 14.1 with explicit exponents**: with `P = Q^D`, the loss `Q`, `η ≥ 1/Q`, Tao's
constant `C ≤ C₀` and natural exponents satisfying the inequalities below, fewer than `rQ^B` maps
satisfy (14.2). -/
theorem card_lt_of_exponents {C : ℝ} (hT : TaoBSGBound C) {C₀ : ℕ} (hC₀ : C ≤ C₀) {m : ℕ}
    (hm : Fintype.card ι = m) (hchar : Function.Injective (fun i => ringChar (F i)))
    {Q r η : ℝ} {D e z n t J B c E w y : ℕ} (hc : c = pureCost J m) (hE : E = m * (3 + e))
    (hw : w = 7 * 2 ^ n) (hy : y = z * C₀ + 1)
    (hp : ∀ i, Q ^ D ≤ ringChar (F i)) (hr0 : 0 < r) (hr : r ≤ Q ^ (2 * m * D))
    {a b : (∀ i, F i) → ℝ} (ha : CorrBounds a r (Q ^ D) Q) (hb : CorrBounds b r (Q ^ D) Q)
    (hη : Q⁻¹ ≤ η) (S : Finset (∀ i, F i × F i)) (hS : ∀ g ∈ S, CorrMap a b m η r g)
    (hQ : 32 ≤ Q) (hQC : (C₀ : ℝ) + 1 ≤ Q) (hQm : 36 * ((2 : ℝ) ^ m) ^ 5 * (m : ℝ) ^ 2 ≤ Q)
    (hm1 : 1 ≤ m) (hn : 1 ≤ n) (ht : 1 ≤ t)
    (e2 : 3 + e ≤ D) (e4 : 4 * E + 3 + e ≤ D) (e5 : w ≤ z) (e6 : 2 * E + w + 1 ≤ D)
    (e7 : 2 * m * D + 4 * E + 3 * w ≤ z * n + B)
    (e9 : y * (2 * growCost J + 1) + 4 * m * D + 4 * E + 2 * w ≤ (t - 1) * 2 ^ J)
    (e10 : y * (4 * c + 2 + 2 * c * m) + 2 * E + w ≤ D) (e11 : 2 * w + 1 ≤ e + 2)
    (e12 : 4 * E + y * (4 * c * m + 2 + 2 * c * m ^ 2) + 2 * w + 1 ≤ 2 * D)
    (e13 : 1 + y * (4 * c * m ^ 2 + 8 * c * m + 5 + 3 * m) + t * m + 2 * E + w * (n + 4) < B) :
    (#S : ℝ) < r * Q ^ B := by
  classical
  have : ∀ i, Fact (ringChar (F i)).Prime :=
    fun i => ⟨CharP.char_is_prime (F i) (ringChar (F i))⟩
  -- constants
  have hQ1 : (1 : ℝ) ≤ Q := by linarith
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hQ1' : (1 : ℝ) < Q := by linarith
  have hP0 : (0 : ℝ) < Q ^ D := pow_pos hQ0 D
  have hQw : (0 : ℝ) < Q ^ w := pow_pos hQ0 w
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have h25 : (1 : ℝ) ≤ (2 ^ m) ^ 5 := one_le_pow₀ h2m
  have hmsq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have h2523 : ((2 : ℝ) ^ m) ^ 3 ≤ (2 ^ m) ^ 5 := pow_le_pow_right₀ h2m (by norm_num)
  have h2522 : ((2 : ℝ) ^ m) ^ 2 ≤ (2 ^ m) ^ 5 := pow_le_pow_right₀ h2m (by norm_num)
  have hk1 : 18 * (m : ℝ) ≤ Q := by
    nlinarith [mul_le_mul h25 hmsq (by positivity) (by positivity)]
  have hk2 : 2 * ((2 : ℝ) ^ m) ^ 3 * m ≤ Q := by
    nlinarith [mul_le_mul h2523 hmsq (by positivity) (by positivity)]
  have hk3 : 3 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m) ^ 2 ≤ Q := by
    nlinarith [mul_le_mul_of_nonneg_left h2522 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)]
  have hk4 : (m : ℝ) ≤ Q := by linarith
  have hk5 : (36 : ℝ) * (2 ^ m) ^ 5 ≤ Q := by
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (1 : ℝ) ≤ (m : ℝ) ^ 2)
      (by positivity : (0 : ℝ) ≤ 36 * (2 ^ m) ^ 5)]
  have h4 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h8 : (8 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  -- Section 14.1
  obtain ⟨f, hfB, hf2, hfavg, hfS⟩ := exists_removed hm hE hp hr0 ha hb S hS hQ hk1 e2 e4
  by_contra hcon
  push Not at hcon
  -- the maps as affine maps
  set S' : Finset (∀ i, AffMap (F i)) := S.image pairMap with hS'def
  have hS'card : #S' = #S := Finset.card_image_of_injOn (fun g hg g' hg' h =>
    pairMap_inj (hS g hg).1 (hS g' hg').1 h)
  have hα₀ : r / (2 * Q) ≤ η * r / 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc r = Q⁻¹ * r * Q := by field_simp
      _ ≤ η * r * Q := by gcongr
      _ = η * r / 2 * (2 * Q) := by ring
  have hS'α : ∀ g' ∈ S', η * r / 2 ≤ cor f b g' := by
    intro g' hg'
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
    exact hfS g hg
  have hcard : r * Q ^ B ≤ #S' := by rw [hS'card]; exact hcon
  -- Section 14.2
  obtain ⟨H, Y, L, B', x₀, h1H, hinv, hHY, hB'H, hB'cor, hYle, hHL, hHB, hLB, hLle, hB'1, hSL⟩ :=
    exists_approx_group hT hC₀ hm hw hy hr0 hr hfB hf2 hb S' hα₀ hS'α hcard hQ hQC hk4 hn e5 e6 e7
  -- the hypotheses of Sections 14.3 and 14.4
  have hPτ : 1 < Q ^ t := one_lt_pow₀ hQ1' (by omega)
  have hbig : ((#Y ^ (2 * growCost J) * #H : ℕ) : ℝ) < 2 * (Q ^ t / 2) ^ (2 ^ J) := by
    push_cast
    have hQt : Q ^ (t - 1) ≤ Q ^ t / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      calc Q ^ (t - 1) * 2 ≤ Q ^ (t - 1) * Q := by gcongr; linarith
        _ = Q ^ t := by rw [← pow_succ]; congr 1; omega
    calc (#Y : ℝ) ^ (2 * growCost J) * #H ≤ (Q ^ y) ^ (2 * growCost J) * (Q ^ y * #L) := by
          gcongr
      _ ≤ (Q ^ y) ^ (2 * growCost J) * (Q ^ y * Q ^ (4 * m * D + 4 * E + 2 * w)) := by gcongr
      _ = Q ^ (y * (2 * growCost J + 1) + 4 * m * D + 4 * E + 2 * w) := by ring
      _ ≤ Q ^ ((t - 1) * 2 ^ J) := pow_le_pow_right₀ hQ1 e9
      _ < 2 * Q ^ ((t - 1) * 2 ^ J) := by linarith [pow_pos hQ0 ((t - 1) * 2 ^ J)]
      _ = 2 * (Q ^ (t - 1)) ^ (2 ^ J) := by rw [← pow_mul]
      _ ≤ 2 * (Q ^ t / 2) ^ (2 ^ J) := by gcongr
  have hsmall : ∀ j, (#Y : ℝ) ^ (4 * pureCost J (Fintype.card ι)) * #H *
      ((r * Q ^ (E + 1)) * ((ringChar (F j) : ℝ) * Q ^ (E + 1))) *
      ((#Y : ℝ) ^ (2 * pureCost J (Fintype.card ι))) ^ Fintype.card ι <
      (ringChar (F j) : ℝ) ^ 2 * (#B' * (4 * r * Q ^ 2 / Q ^ w)) := by
    intro j
    rw [hm, ← hc]
    have hpj : (0 : ℝ) < ringChar (F j) := hP0.trans_le (hp j)
    have h10 : (Q ^ y) ^ (4 * c + 2 + 2 * c * m) * Q ^ (2 * E) * Q ^ w ≤ ringChar (F j) := by
      calc (Q ^ y) ^ (4 * c + 2 + 2 * c * m) * Q ^ (2 * E) * Q ^ w
          = Q ^ (y * (4 * c + 2 + 2 * c * m) + 2 * E + w) := by ring
        _ ≤ Q ^ D := pow_le_pow_right₀ hQ1 e10
        _ ≤ ringChar (F j) := hp j
    rw [show (ringChar (F j) : ℝ) ^ 2 * (#B' * (4 * r * Q ^ 2 / Q ^ w)) =
      (ringChar (F j) : ℝ) ^ 2 * #B' * (4 * r * Q ^ 2) / Q ^ w by ring, lt_div_iff₀ hQw]
    have hpos : 0 < (ringChar (F j) : ℝ) * (#B' * r * ringChar (F j) * Q ^ 2) :=
      mul_pos hpj (mul_pos (mul_pos (mul_pos (by linarith) hr0) hpj) (pow_pos hQ0 2))
    calc (#Y : ℝ) ^ (4 * c) * #H * ((r * Q ^ (E + 1)) * ((ringChar (F j) : ℝ) * Q ^ (E + 1))) *
          ((#Y : ℝ) ^ (2 * c)) ^ m * Q ^ w
        ≤ (Q ^ y) ^ (4 * c) * ((Q ^ y) ^ 2 * #B') *
          ((r * Q ^ (E + 1)) * ((ringChar (F j) : ℝ) * Q ^ (E + 1))) *
          ((Q ^ y) ^ (2 * c)) ^ m * Q ^ w := by gcongr
      _ = ((Q ^ y) ^ (4 * c + 2 + 2 * c * m) * Q ^ (2 * E) * Q ^ w) *
          (#B' * r * ringChar (F j) * Q ^ 2) := by ring
      _ ≤ ringChar (F j) * (#B' * r * ringChar (F j) * Q ^ 2) := by gcongr
      _ < 4 * (ringChar (F j) * (#B' * r * ringChar (F j) * Q ^ 2)) := by linarith
      _ = (ringChar (F j) : ℝ) ^ 2 * #B' * (4 * r * Q ^ 2) := by ring
  have hcost : 8 * 8 ^ Fintype.card ι * (Fintype.card ι : ℝ) * (2 * r / Q ^ e) *
      (2 * r * Q ^ 2) ≤ (4 * r * Q ^ 2 / Q ^ w) ^ 2 := by
    rw [hm, h8]
    have h11 : 2 * ((2 : ℝ) ^ m) ^ 3 * m * Q ^ (2 * w) ≤ Q ^ (e + 2) := by
      calc 2 * ((2 : ℝ) ^ m) ^ 3 * m * Q ^ (2 * w) ≤ Q * Q ^ (2 * w) := by gcongr
        _ = Q ^ (2 * w + 1) := by ring
        _ ≤ Q ^ (e + 2) := pow_le_pow_right₀ hQ1 e11
    rw [div_pow, le_div_iff₀ (by positivity)]
    calc 8 * ((2 : ℝ) ^ m) ^ 3 * m * (2 * r / Q ^ e) * (2 * r * Q ^ 2) * (Q ^ w) ^ 2
        = 16 * r ^ 2 * Q ^ 2 * (2 * ((2 : ℝ) ^ m) ^ 3 * m * Q ^ (2 * w)) / Q ^ e := by ring
      _ ≤ 16 * r ^ 2 * Q ^ 2 * Q ^ (e + 2) / Q ^ e := by gcongr
      _ = (4 * r * Q ^ 2) ^ 2 := by field_simp; ring
  have hexc : 12 * (Q ^ (E + 1)) ^ 2 *
      (Fintype.card ι * (2 ^ Fintype.card ι * (r * Q ^ (E + 1) / Q ^ D))) ^ 2 *
      ((#Y : ℝ) ^ (4 * pureCost J (Fintype.card ι) * Fintype.card ι) * #H) *
      (((#Y : ℝ) ^ (2 * pureCost J (Fintype.card ι))) ^ Fintype.card ι) ^ Fintype.card ι ≤
      (4 * r * Q ^ 2 / Q ^ w / 2) ^ 2 * #B' := by
    rw [hm, ← hc]
    have h12 : 3 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m) ^ 2 * Q ^ (4 * E) *
        (Q ^ y) ^ (4 * c * m + 2 + 2 * c * m ^ 2) * Q ^ (2 * w) ≤ Q ^ (2 * D) := by
      calc 3 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m) ^ 2 * Q ^ (4 * E) *
            (Q ^ y) ^ (4 * c * m + 2 + 2 * c * m ^ 2) * Q ^ (2 * w)
          = (3 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m) ^ 2) *
            Q ^ (4 * E + y * (4 * c * m + 2 + 2 * c * m ^ 2) + 2 * w) := by ring
        _ ≤ Q * Q ^ (4 * E + y * (4 * c * m + 2 + 2 * c * m ^ 2) + 2 * w) := by gcongr
        _ = Q ^ (4 * E + y * (4 * c * m + 2 + 2 * c * m ^ 2) + 2 * w + 1) := by ring
        _ ≤ Q ^ (2 * D) := pow_le_pow_right₀ hQ1 e12
    have hR : (4 * r * Q ^ 2 / Q ^ w / 2) ^ 2 * #B' = 4 * r ^ 2 * Q ^ 4 * #B' / Q ^ (2 * w) := by
      field_simp; ring
    rw [hR, le_div_iff₀ (by positivity)]
    calc 12 * (Q ^ (E + 1)) ^ 2 * (m * (2 ^ m * (r * Q ^ (E + 1) / Q ^ D))) ^ 2 *
          ((#Y : ℝ) ^ (4 * c * m) * #H) * (((#Y : ℝ) ^ (2 * c)) ^ m) ^ m * Q ^ (2 * w)
        ≤ 12 * (Q ^ (E + 1)) ^ 2 * (m * (2 ^ m * (r * Q ^ (E + 1) / Q ^ D))) ^ 2 *
          ((Q ^ y) ^ (4 * c * m) * ((Q ^ y) ^ 2 * #B')) * (((Q ^ y) ^ (2 * c)) ^ m) ^ m *
          Q ^ (2 * w) := by gcongr
      _ = (3 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m) ^ 2 * Q ^ (4 * E) *
          (Q ^ y) ^ (4 * c * m + 2 + 2 * c * m ^ 2) * Q ^ (2 * w)) *
          (4 * r ^ 2 * Q ^ 4 * #B') / Q ^ (2 * D) := by ring
      _ ≤ Q ^ (2 * D) * (4 * r ^ 2 * Q ^ 4 * #B') / Q ^ (2 * D) := by gcongr
      _ = 4 * r ^ 2 * Q ^ 4 * #B' := by field_simp
  -- Sections 14.3 and 14.4: the count
  have hcount := count_of_approxGroup (θ := 4 * r * Q ^ 2 / Q ^ w) (Φ := 2 * r * Q ^ 2)
    (β := 2 * r / Q ^ e) (Pτ := Q ^ t) h1H hinv hHY hB'H hchar f hr0.le hP0 hfB hf2
    (by positivity) hfavg (by positivity) hB'cor hPτ hbig hsmall hcost hexc
  rw [hm, ← hc] at hcount
  have hfl : ((⌊Q ^ t⌋₊ + #Y ^ 3 : ℕ) : ℝ) ≤ 2 * Q ^ t * (Q ^ y) ^ 3 := by
    push_cast
    have h1 : (⌊Q ^ t⌋₊ : ℝ) ≤ Q ^ t := Nat.floor_le (by positivity)
    have h2 : (#Y : ℝ) ^ 3 ≤ (Q ^ y) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hYle 3
    have h3 : 1 ≤ Q ^ t := one_le_pow₀ hQ1
    have h5 : 1 ≤ (Q ^ y) ^ 3 := one_le_pow₀ (one_le_pow₀ hQ1)
    have h6 : Q ^ t + (Q ^ y) ^ 3 ≤ 2 * Q ^ t * (Q ^ y) ^ 3 := by
      nlinarith only [h3, h5, mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h5)]
    linarith only [h1, h2, h6]
  have hSS' : (#S : ℝ) = #S' := by rw [hS'card]
  have hvii := count_bound hQ1 hr0 (Nat.cast_nonneg _) hYle (Nat.cast_nonneg _) hHB hB'1
    (Nat.cast_nonneg _) hfl h4 hcount (hSS' ▸ hSL) hLB
  have hviii : 36 * ((2 : ℝ) ^ m) ^ 5 * (Q ^ y) ^ (4 * c * m ^ 2 + 8 * c * m + 5 + 3 * m) *
      Q ^ (t * m) * Q ^ (2 * E) * Q ^ (w * (n + 4)) < Q ^ B := by
    calc 36 * ((2 : ℝ) ^ m) ^ 5 * (Q ^ y) ^ (4 * c * m ^ 2 + 8 * c * m + 5 + 3 * m) *
          Q ^ (t * m) * Q ^ (2 * E) * Q ^ (w * (n + 4))
        = 36 * ((2 : ℝ) ^ m) ^ 5 * Q ^ (y * (4 * c * m ^ 2 + 8 * c * m + 5 + 3 * m) + t * m +
          2 * E + w * (n + 4)) := by ring
      _ ≤ Q * Q ^ (y * (4 * c * m ^ 2 + 8 * c * m + 5 + 3 * m) + t * m + 2 * E + w * (n + 4)) := by
          gcongr
      _ = Q ^ (1 + y * (4 * c * m ^ 2 + 8 * c * m + 5 + 3 * m) + t * m + 2 * E + w * (n + 4)) := by
          ring
      _ < Q ^ B := pow_lt_pow_right₀ hQ1' e13
  have h1 := mul_lt_mul_of_pos_left hviii hr0
  linarith

end Count

end ArithmeticRigidity.AssertionB
