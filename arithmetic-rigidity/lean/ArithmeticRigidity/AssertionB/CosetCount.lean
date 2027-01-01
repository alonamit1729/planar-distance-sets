/-
Section 14.4 of Price's manuscript (Hexagon 2612.03581v1), the count on the cosets of `V`.

Section 14.4: "Put `V = ∏_{i∈I} V_i`, zero off `I`, `v = |V|`. [...] The number of left cosets `gV`
meeting `B` is at most `|B|P^{o(1)}/v`. Indeed each contributes at least `vP^{−o(1)}` different
elements to `BD_i ⊂ x_0H^{O(1)}`. [...] Let `f* = ∏_{i∈I}(1 − E_{V_i})f`. [...] We give a counting
detail to allow very small masses on some cosets. As `R ≤ b_Xb_Y`, sources with any of the
exceptional input coordinates from §14.3, all at `i ∉ I`, cost at most `(r/v)P^{−1/2+o(1)}` by
(14.1) for `|f|`, its supremum bound and Cauchy–Schwarz. [...] For each fixed pair `X, Y` the
number of slope tuples passing this test is `P^{o(1)}`. In fact the action on full-support
frequencies is free [...]. Once these slopes are given, `X ↦ Y` specifies translations modulo `V'`
at `i ∈ I`. Off `I` the coordinates are singletons on the cosets, so §14.3 gives at most `P^{o(1)}`
possibilities for the remaining maps. [...] Thus `|B| ≤ 2vD ≤ rP^{o(1)}`. This contradicts (14.5)
and proves Lemma 14.1."

The manuscript counts by Fourier coefficients on cosets. This file counts in physical space: the
sum `∑_{h ∈ B} ∑_{t ∈ V} ⟨τ_t h f*, g⟩²` is large because of the pairs `h, τ_t h` in `B`, and small
by the free action of the slopes (`free_action`) on the cosets of `V` where `f*` has much mass
(heavy), by Cauchy–Schwarz where it has little (light), and by the supremum of `g` on the sources
with an exceptional coordinate.

THIS FILE (Claude), for maps `h` of `∏_i F_i` whose slopes at `i ∈ I` lie in the prime field:
* `slopeKey I h`: the slopes of `h` at `I` and `1` off `I`; `smul_add_dirSet`: `h(z + s) = h z +
  κ_h s` for `s ∈ V`; `transl_mul_smul`: `(τ_t h) x = h x + t`.
* `heavy_bound`: **the heavy cosets**: if `f*` has zero sums on the lines `x + 𝔽_{p_i}e_i`
  (`i ∈ I`), `W` is a union of cosets of `V` on each of which `∑ f*² ≥ vΛ`, and for `z ∈ W` at most
  `N` maps of `B` have a given slope tuple and value at `z`, then
  `Λ ∑_{h ∈ B} ∑_{t ∈ V} ⟨τ_t h f*_W, g⟩² ≤ vN‖f*‖⁴‖g‖²` (weighted Cauchy–Schwarz over the
  cosets, then `free_action`).
* `light_bound`: **the light cosets**: if `∑_{s ∈ V} f_L(x + s)² ≤ vΛ` for every `x`, then
  `∑_{t ∈ V} ⟨τ_t h f_L, g⟩² ≤ vΛ‖g‖₁²`.
* `exc_bound`: **the exceptional sources**: `∑_{t ∈ V} ⟨τ_t h f_E, g⟩² ≤ v(M‖f_E‖₁)²` for
  `|g| ≤ M`.
* `card_sq_mul_le_pairs`: **the pairs in one coset**: for translations `D` by vectors of `V`,
  `|B|²|D| ≤ |DB| ∑_{h ∈ B} #{t ∈ V : τ_t h ∈ B}` (Cauchy–Schwarz on representations, through the
  multiplicative energy).
* `sum_sq_cor_ge`: if `⟨b f*, g⟩ ≥ θ` on `B`, the pairs give `∑_h ∑_t ⟨τ_t h f*, g⟩² ≥ θ² #pairs`.
* `count_cosets`: **the count of Section 14.4**: with `N` as above for the sources off a union `E`
  of cosets of `V` (the exceptional sources), and `12v(M‖f*_E‖₁)²|DB| ≤ θ²|B||D|`,
  `θ⁴|B|³|D|² ≤ 72v²|DB|²N‖f*‖⁴‖g‖²‖g‖₁²`; so `|B| ≤ 72 (v/|D|)² (|DB|/|B|)² N‖f*‖⁴‖g‖²‖g‖₁²/θ⁴`,
  which is `r` times a loss under the bounds (14.1).
-/
import ArithmeticRigidity.AssertionB.FreeAction
import ArithmeticRigidity.AssertionB.Translations

open Finset
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

section Cosets

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fact (ringChar (F i)).Prime]

/-- **The slope tuple of a map**: its slopes at `I`, and `1` off `I`. -/
def slopeKey (I : Finset ι) (h : ∀ i, AffMap (F i)) : ∀ i, F i :=
  fun i => if i ∈ I then ((h i).s : F i) else 1

theorem slopeKey_mem_sclSet {I : Finset ι} {h : ∀ i, AffMap (F i)}
    (hsl : ∀ i ∈ I, ((h i).s : F i) ∈ line (1 : F i)) : slopeKey I h ∈ sclSet I := by
  rw [mem_sclSet]
  intro i
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · simp only [slopeKey, hi, ite_true]
    exact hsl i hi
  · simp only [slopeKey, hi, ite_false]

/-- A map on a coset of `V`: `h(z + s) = h z + κ_h s` for `s ∈ V`. -/
theorem smul_add_dirSet {I : Finset ι} {e : ∀ i, F i} (h : ∀ i, AffMap (F i)) (z : ∀ i, F i)
    {s : ∀ i, F i} (hs : s ∈ dirSet I e) : h • (z + s) = h • z + slopeKey I h * s := by
  funext i
  have hs' := (mem_dirSet.1 hs) i
  simp only [Pi.smul_apply', Pi.add_apply, Pi.mul_apply, AffMap.smul_def, slopeKey]
  by_cases hi : i ∈ I
  · simp only [hi, ite_true]
    ring
  · simp only [hi, ite_false, hs'.2 hi]
    ring

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
  [∀ i, Fact (ringChar (F i)).Prime] in
/-- A left translation: `(τ_t h) x = h x + t`. -/
theorem transl_mul_smul (t : ∀ i, F i) (h : ∀ i, AffMap (F i)) (x : ∀ i, F i) :
    (transl t * h) • x = h • x + t := by
  rw [mul_smul]
  funext i
  simp only [Pi.smul_apply', Pi.add_apply, AffMap.smul_def, transl_s, transl_t, Units.val_one,
    one_mul]

omit [∀ i, DecidableEq (F i)] [∀ i, Fact (ringChar (F i)).Prime] in
/-- Averaging over a set of shifts: `|V| ∑_x G(x) = ∑_{s ∈ V} ∑_x G(x + s)`. -/
theorem card_mul_sum_eq (V : Finset (∀ i, F i)) (G : (∀ i, F i) → ℝ) :
    (#V : ℝ) * ∑ x, G x = ∑ s ∈ V, ∑ x, G (x + s) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact sum_congr rfl (fun s _ => (sum_shift G s).symm)

/-- Sums over the coset `x + V` do not depend on the point of the coset. -/
theorem sum_dirSet_shift {I : Finset ι} {e s : ∀ i, F i} (hs : s ∈ dirSet I e)
    (G : (∀ i, F i) → ℝ) (x : ∀ i, F i) :
    ∑ s' ∈ dirSet I e, G (x + s + s') = ∑ s' ∈ dirSet I e, G (x + s') := by
  simp only [add_assoc]
  exact sum_dirSet_add hs (fun s' => G (x + s'))

/-- **The heavy cosets**: weighted Cauchy–Schwarz over the cosets of `V` where `f*` has mass at
least `vΛ`, and the free action of the slopes on each. -/
theorem heavy_bound {I : Finset ι} {e : ∀ i, F i} (he : ∀ i ∈ I, e i ≠ 0)
    (B : Finset (∀ i, AffMap (F i))) (hsl : ∀ h ∈ B, ∀ i ∈ I, ((h i).s : F i) ∈ line (1 : F i))
    (f g : (∀ i, F i) → ℝ) (hf : ∀ i ∈ I, ∀ x, ∑ a ∈ line (e i), f (x + Pi.single i a) = 0)
    (W : Finset (∀ i, F i)) (hW : ∀ x, ∀ s ∈ dirSet I e, (x + s ∈ W ↔ x ∈ W))
    {Λ : ℝ} (hΛ : 0 < Λ) (hWΛ : ∀ x ∈ W, #(dirSet I e) * Λ ≤ ∑ s ∈ dirSet I e, f (x + s) ^ 2)
    {N : ℕ} (hN : ∀ z ∈ W, ∀ κ : (∀ i, F i) × (∀ i, F i),
      #(B.filter (fun h => (slopeKey I h, h • z) = κ)) ≤ N) :
    Λ * ∑ h ∈ B, ∑ t ∈ dirSet I e,
        cor (fun x => if x ∈ W then f x else 0) g (transl t * h) ^ 2 ≤
      #(dirSet I e) * N * (∑ x, f x ^ 2) ^ 2 * ∑ x, g x ^ 2 := by
  set V := dirSet I e with hVdef
  set v : ℝ := (#V : ℝ) with hvdef
  have hv : 0 < v := by
    rw [hvdef]
    exact_mod_cast Finset.card_pos.2 ⟨0, zero_mem_dirSet I e⟩
  set fW : (∀ i, F i) → ℝ := fun x => if x ∈ W then f x else 0 with hfW
  set w : (∀ i, F i) → ℝ := fun z => ∑ s ∈ V, f (z + s) ^ 2 with hw
  have hwpos : ∀ z ∈ W, 0 < w z := fun z hz => lt_of_lt_of_le (mul_pos hv hΛ) (hWΛ z hz)
  set c : (∀ i, AffMap (F i)) → (∀ i, F i) → (∀ i, F i) → ℝ := fun h z t =>
    ∑ s ∈ V, f (z + s) * g (h • z + (slopeKey I h * s + t)) with hc
  set F2 := ∑ x, f x ^ 2 with hF2
  set G2 := ∑ x, g x ^ 2 with hG2
  -- the correlation as a sum over the cosets meeting `W`
  have step1 : ∀ h t, v * cor fW g (transl t * h) = ∑ z ∈ W, c h z t := by
    intro h t
    unfold cor
    rw [card_mul_sum_eq, Finset.sum_comm]
    have hz : ∀ z, ∑ s ∈ V, fW (z + s) * g ((transl t * h) • (z + s)) =
        if z ∈ W then c h z t else 0 := by
      intro z
      by_cases hzW : z ∈ W
      · rw [ite_eq_left_iff.2 (fun h' => absurd hzW h')]
        refine sum_congr rfl (fun s hs => ?_)
        have hzs : z + s ∈ W := (hW z s hs).2 hzW
        simp only [hfW, hzs, ite_true]
        rw [transl_mul_smul, smul_add_dirSet h z hs, add_assoc]
      · rw [ite_eq_right_iff.2 (fun h' => absurd h' hzW)]
        refine sum_eq_zero (fun s hs => ?_)
        have hzs : z + s ∉ W := fun h' => hzW ((hW z s hs).1 h')
        simp only [hfW, hzs, ite_false, zero_mul]
    rw [sum_congr rfl (fun z _ => hz z), Finset.sum_ite_mem, Finset.univ_inter]
  -- weighted Cauchy–Schwarz over the cosets
  have step2 : ∀ h t, (∑ z ∈ W, c h z t) ^ 2 ≤ (∑ z ∈ W, w z) * ∑ z ∈ W, c h z t ^ 2 / w z := by
    intro h t
    rcases W.eq_empty_or_nonempty with hWe | hWne
    · simp [hWe]
    have hpos : 0 < ∑ z ∈ W, w z := Finset.sum_pos hwpos hWne
    have h1 := Finset.sq_sum_div_le_sum_sq_div W (fun z => c h z t) hwpos
    rw [div_le_iff₀ hpos] at h1
    linarith
  -- the free action on one coset
  have step4 : ∀ z ∈ W, ∑ h ∈ B, ∑ t ∈ V, c h z t ^ 2 ≤ N * (v * w z * (v * G2)) := by
    intro z hz
    set Φ : (∀ i, F i) × (∀ i, F i) → ℝ := fun κ =>
      ∑ t ∈ V, (∑ s ∈ V, f (z + s) * g (κ.2 + (κ.1 * s + t))) ^ 2 with hΦ
    have hΦ0 : ∀ κ, 0 ≤ Φ κ := fun κ => sum_nonneg (fun _ _ => sq_nonneg _)
    have hmaps : ∀ h ∈ B, (slopeKey I h, h • z) ∈ sclSet I ×ˢ (univ : Finset (∀ i, F i)) :=
      fun h hh => Finset.mem_product.2 ⟨slopeKey_mem_sclSet (hsl h hh), Finset.mem_univ _⟩
    have hfib : ∑ h ∈ B, Φ (slopeKey I h, h • z) ≤
        N * ∑ κ ∈ sclSet I ×ˢ (univ : Finset (∀ i, F i)), Φ κ := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      refine sum_le_sum (fun κ _ => ?_)
      rw [sum_congr rfl (fun h hh => by rw [(Finset.mem_filter.1 hh).2]), Finset.sum_const,
        nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN z hz κ) (hΦ0 κ)
    have hfree : ∀ y, ∑ σ ∈ sclSet I, Φ (σ, y) ≤ v * w z * ∑ w' ∈ V, g (y + w') ^ 2 := by
      intro y
      have hM : ∀ i ∈ I, ∀ s w', ∑ a ∈ line (e i),
          f (z + (s + Pi.single i a)) * g (y + w') = 0 := by
        intro i hi s w'
        rw [← Finset.sum_mul]
        simp only [← add_assoc]
        rw [hf i hi (z + s), zero_mul]
      have h1 := free_action e I he (fun s w' => f (z + s) * g (y + w')) hM
      have h2 : ∑ s ∈ V, ∑ w' ∈ V, (f (z + s) * g (y + w')) ^ 2 =
          w z * ∑ w' ∈ V, g (y + w') ^ 2 := by
        simp only [mul_pow, hw]
        rw [Finset.sum_mul_sum]
      rw [h2] at h1
      calc ∑ σ ∈ sclSet I, Φ (σ, y) = ∑ σ ∈ sclSet I, ∑ t ∈ V,
            (∑ s ∈ V, f (z + s) * g (y + (σ * s + t))) ^ 2 := rfl
        _ ≤ v * (w z * ∑ w' ∈ V, g (y + w') ^ 2) := h1
        _ = v * w z * ∑ w' ∈ V, g (y + w') ^ 2 := by ring
    have hG : ∑ y, ∑ w' ∈ V, g (y + w') ^ 2 = v * G2 := by
      rw [Finset.sum_comm, hG2, card_mul_sum_eq]
    calc ∑ h ∈ B, ∑ t ∈ V, c h z t ^ 2 = ∑ h ∈ B, Φ (slopeKey I h, h • z) := rfl
      _ ≤ N * ∑ κ ∈ sclSet I ×ˢ (univ : Finset (∀ i, F i)), Φ κ := hfib
      _ = N * ∑ y, ∑ σ ∈ sclSet I, Φ (σ, y) := by
          rw [Finset.sum_product, Finset.sum_comm]
      _ ≤ N * ∑ y, v * w z * ∑ w' ∈ V, g (y + w') ^ 2 := by
          gcongr with y
          exact hfree y
      _ = N * (v * w z * (v * G2)) := by rw [← Finset.mul_sum, hG]
  -- all maps and translations
  set S := ∑ h ∈ B, ∑ t ∈ V, cor fW g (transl t * h) ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  have step3 : v ^ 2 * S ≤ (∑ z ∈ W, w z) * ∑ z ∈ W, (∑ h ∈ B, ∑ t ∈ V, c h z t ^ 2) / w z := by
    calc v ^ 2 * S = ∑ h ∈ B, ∑ t ∈ V, (∑ z ∈ W, c h z t) ^ 2 := by
          rw [hS, Finset.mul_sum]
          refine sum_congr rfl (fun h _ => ?_)
          rw [Finset.mul_sum]
          refine sum_congr rfl (fun t _ => ?_)
          rw [← step1 h t]
          ring
      _ ≤ ∑ h ∈ B, ∑ t ∈ V, (∑ z ∈ W, w z) * ∑ z ∈ W, c h z t ^ 2 / w z :=
          sum_le_sum (fun h _ => sum_le_sum (fun t _ => step2 h t))
      _ = (∑ z ∈ W, w z) * ∑ z ∈ W, (∑ h ∈ B, ∑ t ∈ V, c h z t ^ 2) / w z := by
          simp only [← Finset.mul_sum]
          congr 1
          simp only [Finset.sum_div]
          refine (sum_congr rfl (fun h _ => Finset.sum_comm)).trans ?_
          exact Finset.sum_comm
  have step5 : v ^ 2 * S ≤ v ^ 2 * ((∑ z ∈ W, w z) * #W * N * G2) := by
    have hterm : ∀ z ∈ W, (∑ h ∈ B, ∑ t ∈ V, c h z t ^ 2) / w z ≤ N * v * v * G2 := by
      intro z hz
      rw [div_le_iff₀ (hwpos z hz)]
      calc ∑ h ∈ B, ∑ t ∈ V, c h z t ^ 2 ≤ N * (v * w z * (v * G2)) := step4 z hz
        _ = N * v * v * G2 * w z := by ring
    have hsum : ∑ z ∈ W, (∑ h ∈ B, ∑ t ∈ V, c h z t ^ 2) / w z ≤ #W * (N * v * v * G2) := by
      calc ∑ z ∈ W, (∑ h ∈ B, ∑ t ∈ V, c h z t ^ 2) / w z ≤ ∑ z ∈ W, (N * v * v * G2) :=
            sum_le_sum hterm
        _ = #W * (N * v * v * G2) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hW0 : 0 ≤ ∑ z ∈ W, w z := sum_nonneg (fun z hz => (hwpos z hz).le)
    calc v ^ 2 * S ≤ (∑ z ∈ W, w z) * ∑ z ∈ W, (∑ h ∈ B, ∑ t ∈ V, c h z t ^ 2) / w z := step3
      _ ≤ (∑ z ∈ W, w z) * (#W * (N * v * v * G2)) := mul_le_mul_of_nonneg_left hsum hW0
      _ = v ^ 2 * ((∑ z ∈ W, w z) * #W * N * G2) := by ring
  have hS' : S ≤ (∑ z ∈ W, w z) * #W * N * G2 :=
    le_of_mul_le_mul_left step5 (by positivity)
  -- the mass of the heavy cosets
  have hwall : ∑ z ∈ W, w z ≤ v * F2 := by
    calc ∑ z ∈ W, w z ≤ ∑ z, w z :=
          Finset.sum_le_univ_sum_of_nonneg (fun z => sum_nonneg (fun _ _ => sq_nonneg _))
      _ = v * F2 := by
          rw [hF2, card_mul_sum_eq]
          exact Finset.sum_comm
  have hcardW : #W * Λ ≤ F2 := by
    have h1 : (#W : ℝ) * (v * Λ) ≤ ∑ z ∈ W, w z := by
      calc (#W : ℝ) * (v * Λ) = ∑ z ∈ W, v * Λ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ W, w z := sum_le_sum hWΛ
    have h2 : v * (#W * Λ) ≤ v * F2 := by nlinarith [h1, hwall]
    exact le_of_mul_le_mul_left h2 hv
  have hW0 : 0 ≤ ∑ z ∈ W, w z := sum_nonneg (fun z hz => (hwpos z hz).le)
  have hG0 : 0 ≤ G2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hF0 : 0 ≤ F2 := sum_nonneg (fun _ _ => sq_nonneg _)
  calc Λ * S ≤ Λ * ((∑ z ∈ W, w z) * #W * N * G2) := mul_le_mul_of_nonneg_left hS' hΛ.le
    _ = (∑ z ∈ W, w z) * (#W * Λ) * (N * G2) := by ring
    _ ≤ (v * F2) * F2 * (N * G2) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hN0 hG0)
        exact mul_le_mul hwall hcardW (by positivity) (by positivity)
    _ = v * N * F2 ^ 2 * G2 := by ring

/-- **The light cosets**: where the mass of `f_L` on every coset of `V` is at most `vΛ`,
`∑_{t ∈ V} ⟨τ_t h f_L, g⟩² ≤ vΛ‖g‖₁²`. -/
theorem light_bound {I : Finset ι} {e : ∀ i, F i} (h : ∀ i, AffMap (F i))
    (hsl : ∀ i ∈ I, ((h i).s : F i) ∈ line (1 : F i)) (fL g : (∀ i, F i) → ℝ) {Λ : ℝ}
    (hL : ∀ x, ∑ s ∈ dirSet I e, fL (x + s) ^ 2 ≤ #(dirSet I e) * Λ) :
    ∑ t ∈ dirSet I e, cor fL g (transl t * h) ^ 2 ≤ #(dirSet I e) * Λ * (∑ x, |g x|) ^ 2 := by
  set V := dirSet I e with hVdef
  set v : ℝ := (#V : ℝ) with hvdef
  have hv : 0 < v := by
    rw [hvdef]
    exact_mod_cast Finset.card_pos.2 ⟨0, zero_mem_dirSet I e⟩
  set G1 := ∑ x, |g x| with hG1
  set Gx : (∀ i, F i) → ℝ := fun x => ∑ t ∈ V, |g (h • x + t)| with hGx
  have hperm : ∀ t, ∑ x, |g (h • x + t)| = G1 := fun t =>
    Fintype.sum_bijective (fun x => (transl t * h) • x) (MulAction.bijective _) _ _
      (fun x => by rw [transl_mul_smul])
  have ha : ∀ t, cor fL g (transl t * h) ^ 2 ≤ G1 * ∑ x, |g (h • x + t)| * fL x ^ 2 := by
    intro t
    have e1 : cor fL g (transl t * h) = ∑ x, g (h • x + t) * fL x := by
      unfold cor
      refine sum_congr rfl (fun x _ => ?_)
      rw [transl_mul_smul, mul_comm]
    rw [e1, ← hperm t]
    exact sq_sum_mul_le univ (fun x => g (h • x + t)) fL
  have hb : ∑ t ∈ V, cor fL g (transl t * h) ^ 2 ≤ G1 * ∑ x, fL x ^ 2 * Gx x := by
    calc ∑ t ∈ V, cor fL g (transl t * h) ^ 2
          ≤ ∑ t ∈ V, G1 * ∑ x, |g (h • x + t)| * fL x ^ 2 := sum_le_sum (fun t _ => ha t)
      _ = G1 * ∑ x, fL x ^ 2 * Gx x := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine sum_congr rfl (fun x _ => ?_)
          rw [hGx, Finset.mul_sum]
          exact sum_congr rfl (fun t _ => by ring)
  have hc : ∀ x, ∀ s ∈ V, Gx (x + s) = Gx x := by
    intro x s hs
    simp only [hGx]
    rw [smul_add_dirSet h x hs]
    have hu : slopeKey I h * s ∈ V := mul_mem_dirSet (slopeKey_mem_sclSet hsl) hs
    rw [← sum_dirSet_add hu (fun t => |g (h • x + t)|)]
    exact sum_congr rfl (fun t _ => by rw [add_assoc])
  have hGx0 : ∀ x, 0 ≤ Gx x := fun x => sum_nonneg (fun _ _ => abs_nonneg _)
  have hsumG : ∑ x, Gx x = v * G1 := by
    simp only [hGx]
    rw [Finset.sum_comm, sum_congr rfl (fun t _ => hperm t), Finset.sum_const, nsmul_eq_mul]
  have hd : v * ∑ x, fL x ^ 2 * Gx x ≤ v * (Λ * (v * G1)) := by
    rw [card_mul_sum_eq]
    calc ∑ s ∈ V, ∑ x, fL (x + s) ^ 2 * Gx (x + s)
          = ∑ s ∈ V, ∑ x, fL (x + s) ^ 2 * Gx x :=
          sum_congr rfl (fun s hs => sum_congr rfl (fun x _ => by rw [hc x s hs]))
      _ = ∑ x, Gx x * ∑ s ∈ V, fL (x + s) ^ 2 := by
          rw [Finset.sum_comm]
          refine sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]
          exact sum_congr rfl (fun s _ => by ring)
      _ ≤ ∑ x, Gx x * (v * Λ) :=
          sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hL x) (hGx0 x))
      _ = v * (Λ * (v * G1)) := by
          rw [← Finset.sum_mul, hsumG]
          ring
  have he : ∑ x, fL x ^ 2 * Gx x ≤ Λ * (v * G1) := le_of_mul_le_mul_left hd hv
  have hG10 : 0 ≤ G1 := sum_nonneg (fun _ _ => abs_nonneg _)
  calc ∑ t ∈ V, cor fL g (transl t * h) ^ 2 ≤ G1 * ∑ x, fL x ^ 2 * Gx x := hb
    _ ≤ G1 * (Λ * (v * G1)) := mul_le_mul_of_nonneg_left he hG10
    _ = v * Λ * G1 ^ 2 := by ring

omit [∀ i, DecidableEq (F i)] [∀ i, Fact (ringChar (F i)).Prime] in
/-- **The exceptional sources**: `∑_{t ∈ V} ⟨τ_t h f_E, g⟩² ≤ v(M‖f_E‖₁)²` for `|g| ≤ M`. -/
theorem exc_bound (V : Finset (∀ i, F i)) (h : ∀ i, AffMap (F i)) (fE g : (∀ i, F i) → ℝ)
    {M : ℝ} (hg : ∀ x, |g x| ≤ M) :
    ∑ t ∈ V, cor fE g (transl t * h) ^ 2 ≤ #V * (M * ∑ x, |fE x|) ^ 2 := by
  have h1 : ∀ k : ∀ i, AffMap (F i), cor fE g k ^ 2 ≤ (M * ∑ x, |fE x|) ^ 2 := by
    intro k
    have habs : |cor fE g k| ≤ M * ∑ x, |fE x| := by
      unfold cor
      calc |∑ x, fE x * g (k • x)| ≤ ∑ x, |fE x * g (k • x)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x, |fE x| * |g (k • x)| := sum_congr rfl (fun x _ => abs_mul _ _)
        _ ≤ ∑ x, |fE x| * M :=
            sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _))
        _ = M * ∑ x, |fE x| := by rw [← Finset.sum_mul, mul_comm]
    calc cor fE g k ^ 2 = |cor fE g k| ^ 2 := (sq_abs _).symm
      _ ≤ (M * ∑ x, |fE x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc ∑ t ∈ V, cor fE g (transl t * h) ^ 2 ≤ ∑ t ∈ V, (M * ∑ x, |fE x|) ^ 2 :=
        sum_le_sum (fun t _ => h1 _)
    _ = #V * (M * ∑ x, |fE x|) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **The pairs in one coset**: if `D` consists of translations by vectors of `V`, then
`|B|²|D| ≤ |DB| ∑_{h ∈ B} #{t ∈ V : τ_t h ∈ B}`. -/
theorem card_sq_mul_le_pairs {I : Finset ι} {e : ∀ i, F i} (B D : Finset (∀ i, AffMap (F i)))
    (hD : ∀ d ∈ D, ∃ t ∈ dirSet I e, transl t = d) :
    #B ^ 2 * #D ≤ #(D * B) * ∑ h ∈ B, #((dirSet I e).filter (fun t => transl t * h ∈ B)) := by
  set V := dirSet I e with hVdef
  have hE := Finset.le_card_mul_mul_mulEnergy D B
  have hT : #(D ×ˢ ((B ×ˢ V).filter (fun p => transl p.2 * p.1 ∈ B))) =
      #D * ∑ h ∈ B, #(V.filter (fun t => transl t * h ∈ B)) := by
    rw [Finset.card_product]
    congr 1
    rw [Finset.card_filter, Finset.sum_product]
    refine sum_congr rfl (fun h _ => ?_)
    rw [Finset.card_filter]
  have hE2 : D.mulEnergy B ≤ #D * ∑ h ∈ B, #(V.filter (fun t => transl t * h ∈ B)) := by
    rw [← hT, Finset.mulEnergy]
    apply Finset.card_le_card_of_injOn (fun x => (x.1.1, (x.2.1, tvec x.1.1 - tvec x.1.2)))
    · rintro ⟨⟨d₁, d₂⟩, ⟨b₁, b₂⟩⟩ hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hx
      obtain ⟨⟨⟨hd₁, hd₂⟩, hb₁, hb₂⟩, heq⟩ := hx
      obtain ⟨t₁, ht₁, rfl⟩ := hD d₁ hd₁
      obtain ⟨t₂, ht₂, rfl⟩ := hD d₂ hd₂
      have hb : transl (t₁ - t₂) * b₁ = b₂ := by
        rw [sub_eq_neg_add, transl_add, transl_neg, mul_assoc, heq, ← mul_assoc, inv_mul_cancel,
          one_mul]
      simp only [Finset.coe_product, Finset.coe_filter, Set.mem_prod, Set.mem_ofPred_eq,
        Finset.mem_coe, Finset.mem_product, tvec_transl]
      exact ⟨hd₁, ⟨hb₁, sub_mem_dirSet ht₁ ht₂⟩, by rw [hb]; exact hb₂⟩
    · rintro ⟨⟨d₁, d₂⟩, ⟨b₁, b₂⟩⟩ hx ⟨⟨d₁', d₂'⟩, ⟨b₁', b₂'⟩⟩ hx' hxx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hx hx'
      simp only [Prod.mk.injEq] at hxx
      obtain ⟨rfl, rfl, hsub⟩ := hxx
      obtain ⟨⟨⟨_, hd₂⟩, _, _⟩, heq⟩ := hx
      obtain ⟨⟨⟨_, hd₂'⟩, _, _⟩, heq'⟩ := hx'
      obtain ⟨t₂, _, rfl⟩ := hD d₂ hd₂
      obtain ⟨t₂', _, rfl⟩ := hD d₂' hd₂'
      simp only [tvec_transl, sub_right_inj] at hsub
      subst hsub
      have hb : b₂ = b₂' := mul_left_cancel (heq.symm.trans heq')
      rw [hb]
  rcases Nat.eq_zero_or_pos #D with hD0 | hDpos
  · rw [hD0]
    simp
  · refine Nat.le_of_mul_le_mul_left ?_ hDpos
    calc #D * (#B ^ 2 * #D) = #D ^ 2 * #B ^ 2 := by ring
      _ ≤ #(D * B) * D.mulEnergy B := hE
      _ ≤ #(D * B) * (#D * ∑ h ∈ B, #(V.filter (fun t => transl t * h ∈ B))) :=
          Nat.mul_le_mul_left _ hE2
      _ = #D * (#(D * B) * ∑ h ∈ B, #(V.filter (fun t => transl t * h ∈ B))) := by ring

omit [∀ i, Fact (ringChar (F i)).Prime] in
/-- The pairs give a lower bound: if `⟨b u, g⟩ ≥ θ ≥ 0` on `B`, then
`θ² ∑_{h ∈ B} #{t ∈ V : τ_t h ∈ B} ≤ ∑_{h ∈ B} ∑_{t ∈ V} ⟨τ_t h u, g⟩²`. -/
theorem sum_sq_cor_ge (V : Finset (∀ i, F i)) (B : Finset (∀ i, AffMap (F i)))
    (u g : (∀ i, F i) → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (hB : ∀ b ∈ B, θ ≤ cor u g b) :
    θ ^ 2 * ∑ h ∈ B, (#(V.filter (fun t => transl t * h ∈ B)) : ℝ) ≤
      ∑ h ∈ B, ∑ t ∈ V, cor u g (transl t * h) ^ 2 := by
  rw [Finset.mul_sum]
  refine sum_le_sum (fun h _ => ?_)
  calc θ ^ 2 * (#(V.filter (fun t => transl t * h ∈ B)) : ℝ)
        = ∑ t ∈ V.filter (fun t => transl t * h ∈ B), θ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ t ∈ V.filter (fun t => transl t * h ∈ B), cor u g (transl t * h) ^ 2 :=
        sum_le_sum (fun t ht => pow_le_pow_left₀ hθ (hB _ (Finset.mem_filter.1 ht).2) 2)
    _ ≤ ∑ t ∈ V, cor u g (transl t * h) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => sq_nonneg _)

omit [∀ i, DecidableEq (F i)] [∀ i, Fact (ringChar (F i)).Prime] in
/-- The correlation is linear in the source. -/
theorem cor_add3 (u₁ u₂ u₃ w : (∀ i, F i) → ℝ) (k : ∀ i, AffMap (F i)) :
    cor (fun x => u₁ x + u₂ x + u₃ x) w k = cor u₁ w k + cor u₂ w k + cor u₃ w k := by
  unfold cor
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact sum_congr rfl (fun x _ => by ring)

/-- **The count of Section 14.4**: if `f*` has zero sums on the lines `x + 𝔽_{p_i} e_i`
(`i ∈ I`), `⟨b f*, g⟩ ≥ θ > 0` on `B`, the slopes of `B` at `I` lie in the prime field, `D`
consists of translations by vectors of `V`, at most `N` maps of `B` have a given slope tuple and a
given value at a source `z` off a union `E` of cosets of `V`, `|g| ≤ M` and
`12v(M‖f*_E‖₁)²|DB| ≤ θ²|B||D|`, then `θ⁴|B|³|D|² ≤ 72v²|DB|²N‖f*‖⁴‖g‖²‖g‖₁²`. -/
theorem count_cosets {I : Finset ι} {e : ∀ i, F i} (he : ∀ i ∈ I, e i ≠ 0)
    (B D : Finset (∀ i, AffMap (F i)))
    (hsl : ∀ h ∈ B, ∀ i ∈ I, ((h i).s : F i) ∈ line (1 : F i))
    (hD : ∀ d ∈ D, ∃ t ∈ dirSet I e, transl t = d)
    (f g : (∀ i, F i) → ℝ) (hf : ∀ i ∈ I, ∀ x, ∑ a ∈ line (e i), f (x + Pi.single i a) = 0)
    {θ : ℝ} (hθ : 0 < θ) (hB : ∀ b ∈ B, θ ≤ cor f g b)
    (E : Finset (∀ i, F i)) (hE : ∀ x, ∀ s ∈ dirSet I e, (x + s ∈ E ↔ x ∈ E))
    {N : ℕ} (hN : ∀ z, z ∉ E → ∀ κ : (∀ i, F i) × (∀ i, F i),
      #(B.filter (fun h => (slopeKey I h, h • z) = κ)) ≤ N)
    {M : ℝ} (hg : ∀ x, |g x| ≤ M)
    (hexc : 12 * #(dirSet I e) * (M * ∑ x ∈ E, |f x|) ^ 2 * #(D * B) ≤ θ ^ 2 * #B * #D) :
    θ ^ 4 * #B ^ 3 * #D ^ 2 ≤ 72 * #(dirSet I e) ^ 2 * #(D * B) ^ 2 * N *
      (∑ x, f x ^ 2) ^ 2 * (∑ x, g x ^ 2) * (∑ x, |g x|) ^ 2 := by
  set V := dirSet I e with hVdef
  set v : ℝ := (#V : ℝ) with hvdef
  have hv : 0 < v := by
    rw [hvdef]
    exact_mod_cast Finset.card_pos.2 ⟨0, zero_mem_dirSet I e⟩
  set F2 := ∑ x, f x ^ 2 with hF2
  set G2 := ∑ x, g x ^ 2 with hG2
  set G1 := ∑ x, |g x| with hG1
  have hF0 : 0 ≤ F2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hG20 : 0 ≤ G2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hG10 : 0 ≤ G1 := sum_nonneg (fun _ _ => abs_nonneg _)
  rcases B.eq_empty_or_nonempty with hBe | hBne
  · simp [hBe]
  rcases D.eq_empty_or_nonempty with hDe | hDne
  · simp [hDe]
  set b : ℝ := (#B : ℝ) with hbdef
  set d : ℝ := (#D : ℝ) with hddef
  set y : ℝ := (#(D * B) : ℝ) with hydef
  have hb : 0 < b := by rw [hbdef]; exact_mod_cast Finset.card_pos.2 hBne
  have hd : 0 < d := by rw [hddef]; exact_mod_cast Finset.card_pos.2 hDne
  have hy : 0 < y := by rw [hydef]; exact_mod_cast Finset.card_pos.2 (hDne.mul hBne)
  -- `g ≠ 0`
  have hG1pos : 0 < G1 := by
    rcases hG10.lt_or_eq with h | h
    · exact h
    exfalso
    obtain ⟨b₀, hb₀⟩ := hBne
    have hg0 : ∀ x, g x = 0 := by
      intro x
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => abs_nonneg (g x))).1 h.symm x
        (Finset.mem_univ x)
      exact abs_eq_zero.1 this
    have hc : cor f g b₀ = 0 := by
      unfold cor
      simp [hg0]
    linarith [hB b₀ hb₀]
  -- the threshold between heavy and light cosets
  set Λ : ℝ := θ ^ 2 * b * d / (12 * v * y * G1 ^ 2) with hΛdef
  have hΛ : 0 < Λ := by positivity
  have h7 : Λ * (12 * v * y * G1 ^ 2) = θ ^ 2 * b * d := by
    rw [hΛdef]
    exact div_mul_cancel₀ _ (by positivity)
  set w : (∀ i, F i) → ℝ := fun z => ∑ s ∈ V, f (z + s) ^ 2 with hw
  have hwinv : ∀ x, ∀ s ∈ V, w (x + s) = w x := by
    intro x s hs
    simp only [hw]
    exact sum_dirSet_shift hs (fun z => f z ^ 2) x
  set W := univ.filter (fun x => x ∉ E ∧ v * Λ ≤ w x) with hWdef
  set L := univ.filter (fun x => x ∉ E ∧ w x < v * Λ) with hLdef
  have hWinv : ∀ x, ∀ s ∈ V, (x + s ∈ W ↔ x ∈ W) := by
    intro x s hs
    simp only [hWdef, Finset.mem_filter, Finset.mem_univ, true_and, hwinv x s hs, hE x s hs]
  have hLinv : ∀ x, ∀ s ∈ V, (x + s ∈ L ↔ x ∈ L) := by
    intro x s hs
    simp only [hLdef, Finset.mem_filter, Finset.mem_univ, true_and, hwinv x s hs, hE x s hs]
  set fW : (∀ i, F i) → ℝ := fun x => if x ∈ W then f x else 0 with hfW
  set fL : (∀ i, F i) → ℝ := fun x => if x ∈ L then f x else 0 with hfL
  set fE : (∀ i, F i) → ℝ := fun x => if x ∈ E then f x else 0 with hfE
  have hsplit : ∀ x, f x = fW x + fL x + fE x := by
    intro x
    simp only [hfW, hfL, hfE, hWdef, hLdef, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : x ∈ E
    · simp [hx]
    · by_cases hwx : v * Λ ≤ w x
      · simp [hx, hwx, not_lt.2 hwx]
      · simp [hx, hwx, lt_of_not_ge hwx]
  have hcor : ∀ k : ∀ i, AffMap (F i), cor f g k = cor fW g k + cor fL g k + cor fE g k := by
    intro k
    rw [← cor_add3]
    congr 1
    funext x
    exact hsplit x
  -- the four sums
  set S := ∑ h ∈ B, ∑ t ∈ V, cor f g (transl t * h) ^ 2 with hSdef
  set SW := ∑ h ∈ B, ∑ t ∈ V, cor fW g (transl t * h) ^ 2 with hSWdef
  set SL := ∑ h ∈ B, ∑ t ∈ V, cor fL g (transl t * h) ^ 2 with hSLdef
  set SE := ∑ h ∈ B, ∑ t ∈ V, cor fE g (transl t * h) ^ 2 with hSEdef
  set P : ℝ := ∑ h ∈ B, (#(V.filter (fun t => transl t * h ∈ B)) : ℝ) with hPdef
  have h1 : S ≤ 3 * (SW + SL + SE) := by
    simp only [hSdef, hSWdef, hSLdef, hSEdef, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine sum_le_sum (fun h _ => sum_le_sum (fun t _ => ?_))
    rw [hcor]
    nlinarith [sq_nonneg (cor fW g (transl t * h) - cor fL g (transl t * h)),
      sq_nonneg (cor fL g (transl t * h) - cor fE g (transl t * h)),
      sq_nonneg (cor fW g (transl t * h) - cor fE g (transl t * h))]
  have h2 : Λ * SW ≤ v * N * F2 ^ 2 * G2 :=
    heavy_bound he B hsl f g hf W hWinv hΛ
      (fun x hx => ((Finset.mem_filter.1 hx).2).2)
      (fun z hz κ => hN z ((Finset.mem_filter.1 hz).2).1 κ)
  have h3 : SL ≤ b * (v * Λ * G1 ^ 2) := by
    have hL : ∀ x, ∑ s ∈ V, fL (x + s) ^ 2 ≤ v * Λ := by
      intro x
      by_cases hx : x ∈ L
      · have h1 : ∑ s ∈ V, fL (x + s) ^ 2 = w x := by
          refine sum_congr rfl (fun s hs => ?_)
          simp only [hfL, (hLinv x s hs).2 hx, ite_true]
        rw [h1]
        exact ((Finset.mem_filter.1 hx).2).2.le
      · have h1 : ∑ s ∈ V, fL (x + s) ^ 2 = 0 := by
          refine sum_eq_zero (fun s hs => ?_)
          have : x + s ∉ L := fun h' => hx ((hLinv x s hs).1 h')
          simp only [hfL, this, ite_false]
          ring
        rw [h1]
        positivity
    calc SL ≤ ∑ h ∈ B, v * Λ * G1 ^ 2 :=
          sum_le_sum (fun h hh => light_bound h (hsl h hh) fL g hL)
      _ = b * (v * Λ * G1 ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have h4 : SE ≤ b * (v * (M * ∑ x ∈ E, |f x|) ^ 2) := by
    have hfE1 : ∑ x, |fE x| = ∑ x ∈ E, |f x| := by
      simp only [hfE, apply_ite abs, abs_zero]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    calc SE ≤ ∑ h ∈ B, v * (M * ∑ x, |fE x|) ^ 2 :=
          sum_le_sum (fun h _ => exc_bound V h fE g hg)
      _ = b * (v * (M * ∑ x ∈ E, |f x|) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hfE1]
  have h5 : θ ^ 2 * P ≤ S := sum_sq_cor_ge V B f g hθ.le hB
  have h6 : b ^ 2 * d ≤ y * P := by
    have := card_sq_mul_le_pairs (I := I) (e := e) B D hD
    rw [hbdef, hddef, hydef, hPdef]
    exact_mod_cast this
  have hP0 : 0 ≤ P := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hSL0 : 0 ≤ SL := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  have hSE0 : 0 ≤ SE := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  have h9 : 12 * SL ≤ θ ^ 2 * P := by
    have h12 : y * (12 * SL) ≤ y * (θ ^ 2 * P) := by
      calc y * (12 * SL) ≤ y * (12 * (b * (v * Λ * G1 ^ 2))) := by gcongr
        _ = b * (Λ * (12 * v * y * G1 ^ 2)) := by ring
        _ = θ ^ 2 * (b ^ 2 * d) := by rw [h7]; ring
        _ ≤ θ ^ 2 * (y * P) := by gcongr
        _ = y * (θ ^ 2 * P) := by ring
    exact le_of_mul_le_mul_left h12 hy
  have h10 : 12 * SE ≤ θ ^ 2 * P := by
    have h12 : y * (12 * SE) ≤ y * (θ ^ 2 * P) := by
      calc y * (12 * SE) ≤ y * (12 * (b * (v * (M * ∑ x ∈ E, |f x|) ^ 2))) := by gcongr
        _ = b * (12 * v * (M * ∑ x ∈ E, |f x|) ^ 2 * y) := by ring
        _ ≤ b * (θ ^ 2 * b * d) := by gcongr
        _ = θ ^ 2 * (b ^ 2 * d) := by ring
        _ ≤ θ ^ 2 * (y * P) := by gcongr
        _ = y * (θ ^ 2 * P) := by ring
    exact le_of_mul_le_mul_left h12 hy
  have h11 : θ ^ 2 * P ≤ 6 * SW := by linarith
  have h12 : Λ * (θ ^ 2 * P) ≤ 6 * (v * N * F2 ^ 2 * G2) := by
    calc Λ * (θ ^ 2 * P) ≤ Λ * (6 * SW) := mul_le_mul_of_nonneg_left h11 hΛ.le
      _ = 6 * (Λ * SW) := by ring
      _ ≤ 6 * (v * N * F2 ^ 2 * G2) := by linarith
  have h13 : θ ^ 2 * b * d * (θ ^ 2 * P) ≤ 72 * v ^ 2 * y * N * F2 ^ 2 * G2 * G1 ^ 2 := by
    have h14 := mul_le_mul_of_nonneg_left h12 (show 0 ≤ 12 * v * y * G1 ^ 2 by positivity)
    calc θ ^ 2 * b * d * (θ ^ 2 * P) = Λ * (12 * v * y * G1 ^ 2) * (θ ^ 2 * P) := by rw [h7]
      _ = 12 * v * y * G1 ^ 2 * (Λ * (θ ^ 2 * P)) := by ring
      _ ≤ 12 * v * y * G1 ^ 2 * (6 * (v * N * F2 ^ 2 * G2)) := h14
      _ = 72 * v ^ 2 * y * N * F2 ^ 2 * G2 * G1 ^ 2 := by ring
  calc θ ^ 4 * b ^ 3 * d ^ 2 = θ ^ 4 * b * d * (b ^ 2 * d) := by ring
    _ ≤ θ ^ 4 * b * d * (y * P) := by gcongr
    _ = y * (θ ^ 2 * b * d * (θ ^ 2 * P)) := by ring
    _ ≤ y * (72 * v ^ 2 * y * N * F2 ^ 2 * G2 * G1 ^ 2) := by gcongr
    _ = 72 * v ^ 2 * y ^ 2 * N * F2 ^ 2 * G2 * G1 ^ 2 := by ring

end Cosets

end ArithmeticRigidity.AssertionB
