/-
The incidence bound (15.4) for one test, from the line sums of Section 15.2, following Section 15.1
of Price's manuscript (Hexagon 2612.03581v1).

Section 15.1: "For motions unit at every place of this test let `l_g` count point matches on `P′`
between heavy classes. In the stated ranges we claim `∑_g k_g l_g ≪ n³LS^{−500}` (15.4). This bound
is for a fixed test, partition and orientation. Use `A_g` of §5.2 on these partitions. By (15.3),
`∑ k_g² A_g ≪ n³L`. Omit `A_g > S^{1000}` or `l_g < k_g S^{−1000}` at cost `O(n³LS^{−1000})`. ...
The partial bijection of labels thus bounds singleton occurrences between heavy classes by
`o(k_g S^{−1000})`. Group the heavy classes into dyadic ranges ... so for each remaining `g` some
pair of ranges accounts for `≥ k_g S^{−1004}` repeated point matches. ... (15.5) ... For fixed mass
ranges and dyadic `k ≤ k_g < 2k` assign each motion to its reduced map or a projection thereof
specified below. ... The contribution to (15.4) from these fixed ranges, divided by `n³`, is
`≪ S^{1004}(√U₂ + (U₁/k)^{1/3} + 1/k + kU₁/n + k/n)` (15.6)."

Section 15.2 (test 1): "There are at most `2rS^{40000}` reduced affine maps satisfying (15.5). ...
Hence `U₁ ≪ S^{40000}`, `U₂ ≪ S^{40000}/√r`." (test 3): "There are `O(r^{4/3}S^{16000})` reduced
maps satisfying (15.5). ... This gives the map bound, and thus `U₁ ≪ r^{1/3}S^{16000}`,
`U₂ ≪ r^{−1/6}S^{16000}`." (test 2): "We select projections giving `U₁ ≤ R^{0.05}`,
`U₂ ≤ R^{−0.2}` for sufficiently large `A` and then sufficiently large `S`."

THIS FILE (Claude).
* `LineSums hK a P₀ W Z J n K₁ up mh X₁ X₂`: what Section 15.2 provides for one test on `W`: for
  either orientation, every pair of mass ranges `r₁, r₂ ≥ 1` holding a class, and every finite set
  of motions of the range, units at the places `J` of the test and satisfying (15.5) in the form
  `m ≥ L^{−4000}√(r₁r₂)`, a projection `Y g ⊆ zshift ε Z` for each motion such that the distinct
  line sets `Λ` have `∑|Λ| ≤ X₁n²` and `∑|Λ|^{3/2} ≤ X₂n³` (`U₁ ≤ X₁`, `U₂ ≤ X₂`).
* `MapCount`, `lineSums_of_mapCount`: **the count of reduced maps** (tests 1 and 3): if the line
  sets of the full projection number at most `N(r)`, then `LineSums` holds with
  `X₁ = N(r) 2/r`, `X₂ = N(r)(2/r)^{3/2}`, by `M_ρ ≤ 2n²/r` (`card_projLines_full_le`).
* `incBound_of_lineSums`: **(15.4) for one test**, `IncBound` of `TestPhases.lean`, from
  `LineSums`, (15.3) (Guth and Katz) and the point-line bound of Section 2.1, with the cost
  `θΓ + (n/θ₁)c n² + up·n² + N²(log₂ n + 1)·B`, `Γ = 8Cn³(4 + 6 log n)` (Guth and Katz),
  `c = C(4 + 6 log 2n)`, `N = log₂ 2n + 1` mass ranges, and for each pair of ranges and dyadic
  range of `k_g` the bound `B = 144C_I²X₂n³/θ'² + 3456C_I³X₁n³/(θ'³K₁) + 24C_I up X₁n²/θ'`,
  `θ' = θ/(2N²)`: the omitted motions (`l_g < θk_g`, `A'_g > θ₁k_g²/n`), the translations, and
  the rest by (15.5) and (15.6).
-/
import ArithmeticRigidity.AssertionB.PointLineStep

open Finset NumberField IsDedekindDomain

namespace ArithmeticRigidity.AssertionB

section Sums

variable {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K)
  (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K)

/-- **The line sums of Section 15.2 for one test** on `W` (partition `Z` at the places `J`): for
either orientation, mass ranges `r₁, r₂ ≥ 1` of the source and target partitions that hold a class,
and every finite set `G` of motions of the range `K₁ ≤ k_g(P₀) ≤ up` that are units at the places
of `J` and satisfy (15.5) in the form `m ≥ L^{−4000}√(r₁r₂)`, `m = rangeHits`, `L = log 2n`, a
projection `Y g ⊆ zshift ε Z` for each motion such that the distinct line sets `Λ` satisfy
`∑|Λ| ≤ X₁n²` and `∑|Λ|^{3/2} ≤ X₂n³`. -/
def LineSums (P₀ W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (J : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) (K₁ up mh X₁ X₂ : ℝ) : Prop :=
  ∀ (ε : Fin 2) (r₁ r₂ : ℝ) (G : Finset (K × K)), 1 ≤ r₁ → 1 ≤ r₂ →
    (massRange hK a W Z mh n r₁).Nonempty → (massRange hK a W (zshift ε Z) mh n r₂).Nonempty →
    (∀ g ∈ G, InRange hK P₀ ε K₁ up g ∧ (∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1) ∧
      Real.log (2 * n) ^ (-4000 : ℝ) * √(r₁ * r₂) ≤ rangeHits hK a W Z ε mh n r₁ r₂ g) →
    ∃ Y : K × K → Finset (HeightOneSpectrum (𝓞 K) × Fin 2), (∀ g ∈ G, Y g ⊆ zshift ε Z) ∧
      ∑ Λ ∈ G.image (fun g => projLines hK a W Z ε mh n r₁ r₂ (Y g) g), (#Λ : ℝ) ≤
        X₁ * n ^ 2 ∧
      ∑ Λ ∈ G.image (fun g => projLines hK a W Z ε mh n r₁ r₂ (Y g) g),
        (#Λ : ℝ) ^ (3 / 2 : ℝ) ≤ X₂ * n ^ 3

/-- **The count of reduced maps of Section 15.2** (tests 1 and 3) for one test on `W`: for either
orientation, mass ranges `r₁, r₂ ≥ 1` holding a class and every finite set `G` of motions of the
range that are units at the places of `J` and satisfy (15.5) in the form `m ≥ L^{−4000}√(r₁r₂)`,
the line sets of the full projection (one for each reduced map) number at most
`N(max(r₁, r₂))`. -/
def MapCount (P₀ W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (J : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) (K₁ up mh : ℝ) (Nm : ℝ → ℝ) : Prop :=
  ∀ (ε : Fin 2) (r₁ r₂ : ℝ) (G : Finset (K × K)), 1 ≤ r₁ → 1 ≤ r₂ →
    (massRange hK a W Z mh n r₁).Nonempty → (massRange hK a W (zshift ε Z) mh n r₂).Nonempty →
    (∀ g ∈ G, InRange hK P₀ ε K₁ up g ∧ (∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1) ∧
      Real.log (2 * n) ^ (-4000 : ℝ) * √(r₁ * r₂) ≤ rangeHits hK a W Z ε mh n r₁ r₂ g) →
    (#(G.image (projLines hK a W Z ε mh n r₁ r₂ (zshift ε Z))) : ℝ) ≤ Nm (max r₁ r₂)

variable {hK a}

/-- `(n²)^{3/2} = n³`. -/
theorem sq_rpow_three_halves (n : ℕ) : ((n : ℝ) ^ 2) ^ (3 / 2 : ℝ) = (n : ℝ) ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

/-- **The line sums from the count of reduced maps** (tests 1 and 3): `M_ρ ≤ 2n²/r` in the full
projection, so `U₁ ≤ N(r)·2/r` and `U₂ ≤ N(r)(2/r)^{3/2}`. -/
theorem lineSums_of_mapCount {P₀ W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {J : Finset (HeightOneSpectrum (𝓞 K))} (hZJ : ∀ q ∈ Z, q.1 ∈ J)
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) {n : ℕ} (hW : #W ≤ n) {K₁ up mh : ℝ} {Nm : ℝ → ℝ}
    (hcount : MapCount hK a P₀ W Z J n K₁ up mh Nm) {X₁ X₂ : ℝ}
    (hNm : ∀ (ε : Fin 2) (r₁ r₂ : ℝ), 1 ≤ r₁ → 1 ≤ r₂ →
      (massRange hK a W Z mh n r₁).Nonempty → (massRange hK a W (zshift ε Z) mh n r₂).Nonempty →
      Nm (max r₁ r₂) * (2 / max r₁ r₂) ≤ X₁ ∧
        Nm (max r₁ r₂) * (2 / max r₁ r₂) ^ (3 / 2 : ℝ) ≤ X₂) :
    LineSums hK a P₀ W Z J n K₁ up mh X₁ X₂ := by
  intro ε r₁ r₂ G h1 h2 hne1 hne2 hG
  refine ⟨fun _ => zshift ε Z, fun _ _ => subset_refl _, ?_⟩
  set r := max r₁ r₂ with hr
  have hr1 : 1 ≤ r := le_trans h1 (le_max_left _ _)
  have hr0 : 0 < r := by linarith
  set ℒ := G.image (projLines hK a W Z ε mh n r₁ r₂ (zshift ε Z)) with hℒ
  have hN := hcount ε r₁ r₂ G h1 h2 hne1 hne2 hG
  obtain ⟨hX₁, hX₂⟩ := hNm ε r₁ r₂ h1 h2 hne1 hne2
  have hΛ : ∀ Λ ∈ ℒ, (#Λ : ℝ) ≤ 2 / r * (n : ℝ) ^ 2 := by
    intro Λ hΛ
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hΛ
    have hu := (hG g hg).1.1
    have h := card_projLines_full_le (hK := hK) (W := W) (mh := mh) (n := n) (r₁ := r₁) (r₂ := r₂)
      hZJ ha (by linarith) (by linarith) hu (hG g hg).2.1
    have hWn : (#W : ℝ) ≤ n := by exact_mod_cast hW
    rw [← hr] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hr0]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hℒN : (#ℒ : ℝ) ≤ Nm r := hN
  have hb0 : 0 ≤ 2 / r * (n : ℝ) ^ 2 := by positivity
  have hs1 : ∑ Λ ∈ ℒ, (#Λ : ℝ) ≤ #ℒ * (2 / r * (n : ℝ) ^ 2) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hΛ
  have hs2 : ∑ Λ ∈ ℒ, (#Λ : ℝ) ^ (3 / 2 : ℝ) ≤ #ℒ * ((2 / r) ^ (3 / 2 : ℝ) * (n : ℝ) ^ 3) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun Λ hΛ' => ?_
    calc (#Λ : ℝ) ^ (3 / 2 : ℝ) ≤ (2 / r * (n : ℝ) ^ 2) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (hΛ Λ hΛ') (by norm_num)
      _ = (2 / r) ^ (3 / 2 : ℝ) * (n : ℝ) ^ 3 := by
          rw [Real.mul_rpow (by positivity) (by positivity), sq_rpow_three_halves]
  constructor
  · calc ∑ Λ ∈ ℒ, (#Λ : ℝ) ≤ #ℒ * (2 / r * (n : ℝ) ^ 2) := hs1
      _ ≤ Nm r * (2 / r * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hℒN hb0
      _ = Nm r * (2 / r) * (n : ℝ) ^ 2 := by ring
      _ ≤ X₁ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hX₁ (by positivity)
  · have hb3 : 0 ≤ (2 / r) ^ (3 / 2 : ℝ) * (n : ℝ) ^ 3 := by positivity
    calc ∑ Λ ∈ ℒ, (#Λ : ℝ) ^ (3 / 2 : ℝ) ≤ #ℒ * ((2 / r) ^ (3 / 2 : ℝ) * (n : ℝ) ^ 3) := hs2
      _ ≤ Nm r * ((2 / r) ^ (3 / 2 : ℝ) * (n : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hℒN hb3
      _ = Nm r * (2 / r) ^ (3 / 2 : ℝ) * (n : ℝ) ^ 3 := by ring
      _ ≤ X₂ * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hX₂ (by positivity)

/-- The repeated matches of one pair of ranges are incidences with the lines of any projection. -/
theorem card_repPart_le_lineInc {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {J : Finset (HeightOneSpectrum (𝓞 K))} (hZJ : ∀ q ∈ Z, q.1 ∈ J)
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) {n : ℕ} (hW : #W ≤ n) {ε : Fin 2} {mh : ℝ} {g : K × K}
    (hu : ‖(g.1 : ℂ)‖ = 1) (hun : ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1) (i j : ℕ)
    {Y : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)} (hY : Y ⊆ zshift ε Z) :
    #(repPart hK a W Z ε mh n g (i, j)) ≤
      lineInc hK ε (projLines hK a W Z ε mh n ((2 : ℝ) ^ i) ((2 : ℝ) ^ j) Y g) g := by
  have hY' : ∀ q ∈ Y, a q.1 q.2 ≠ 0 := fun q hq => ha _ (mem_zshift_place hZJ (hY hq)) _
  refine card_le_card_of_injOn (fun x => (x, g.1 * coordHom hK ε x + g.2)) ?_ ?_
  · intro x hx
    have hxo := repPart_subset_ointo hZJ ha hW hu hun i j hx
    exact mem_filter.2 ⟨mem_projLines_of_mem_ointo hY' hxo, rfl⟩
  · intro x _ x' _ h
    exact (Prod.mk.injEq _ _ _ _ ▸ h).1

/-- **(15.4) for one test from the line sums** (Section 15.1): for `W ⊆ P₀`, `|P₀| ≤ n`, a
partition `Z` at the places `J` with nonzero normalizations, and `LineSums` with `U₁ ≤ X₁`,
`U₂ ≤ X₂`, the bound `IncBound` holds with `X` at least
`θΓ + (n/θ₁)c n² + up·n² + N²(⌊log₂ n⌋ + 1)B`, where `Γ = 8Cn³(4 + 6 log n)` and
`c = C(4 + 6 log 2n)` come from Guth and Katz, `N = ⌊log₂ 2n⌋ + 1` counts the mass ranges,
`θ' = θ/(2N²)`, and `B = 144C_I²X₂n³/θ'² + 3456C_I³X₁n³/(θ'³K₁) + 24C_I up X₁n²/θ'`; the
conditions are that singletons are few (`n/m_h ≤ θK₁/2`), that
`L^{−4000} ≤ θ'²/(4θ₁)` (so that the Cauchy–Schwarz step gives (15.5)), and `4C_I ≤ θ'K₁`. -/
theorem incBound_of_lineSums {C Cpl : ℝ} (hC : 0 ≤ C) (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C)
    (hCpl : 0 ≤ Cpl) (hPL : PointLineBound Cpl) {P₀ W : Finset K} {n : ℕ} (hWP₀ : W ⊆ P₀)
    (hP₀ : #P₀ ≤ n) {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {J : Finset (HeightOneSpectrum (𝓞 K))} (hZJ : ∀ q ∈ Z, q.1 ∈ J)
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) {K₁ up mh X₁ X₂ θ θ₁ N θ' X : ℝ}
    (hsum : LineSums hK a P₀ W Z J n K₁ up mh X₁ X₂) (hK₁ : 2 ≤ K₁) (hup : 0 ≤ up)
    (hθ : 0 < θ) (hθ₁ : 0 < θ₁) (hX₁ : 0 ≤ X₁) (hX₂ : 0 ≤ X₂) (hmh : 0 < mh)
    (hN : N = Nat.log 2 (2 * n) + 1) (hθ' : θ' = θ / (2 * N ^ 2))
    (hsing : n / mh ≤ θ * K₁ / 2)
    (hrich : Real.log (2 * n) ^ (-4000 : ℝ) ≤ θ' ^ 2 / (4 * θ₁))
    (habs : 4 * Cpl ≤ θ' * K₁)
    (hX : θ * (8 * C * n ^ 3 * (4 + 6 * Real.log n)) +
        n / θ₁ * (C * (4 + 6 * Real.log (2 * n)) * n * n) + up * n ^ 2 +
        N ^ 2 * (Nat.log 2 n + 1) * (144 * Cpl ^ 2 / θ' ^ 2 * (X₂ * n ^ 3) +
          3456 * Cpl ^ 3 * n / (θ' ^ 3 * K₁) * (X₁ * n ^ 2) +
            24 * Cpl * up / θ' * (X₁ * n ^ 2)) ≤ X) :
    IncBound hK a P₀ W Z J K₁ up mh X := by
  intro ε M hM
  classical
  have hW : #W ≤ n := (card_le_card hWP₀).trans hP₀
  have hWn : (#W : ℝ) ≤ n := by exact_mod_cast hW
  have hZ : ∀ q ∈ Z, a q.1 q.2 ≠ 0 := fun q hq => ha _ (hZJ q hq) _
  have hN1 : 1 ≤ N := by
    rw [hN]
    have : (0 : ℝ) ≤ Nat.log 2 (2 * n) := Nat.cast_nonneg _
    linarith
  have hθ'pos : 0 < θ' := by rw [hθ']; positivity
  set k : K × K → ℝ := fun g => (#(omatch hK P₀ ε g) : ℝ) with hk
  set l : K × K → ℝ := fun g => (#(heavyMatches hK a W Z ε mh g) : ℝ) with hl
  change ∑ g ∈ M, k g * l g ≤ X
  have hk0 : ∀ g, 0 ≤ k g := fun g => Nat.cast_nonneg _
  have hl0 : ∀ g, 0 ≤ l g := fun g => Nat.cast_nonneg _
  have hlk : ∀ g, l g ≤ k g := by
    intro g
    have h1 : heavyMatches hK a W Z ε mh g ⊆ omatch hK P₀ ε g := by
      intro x hx
      have hx' := mem_heavyMatches.1 hx
      exact mem_omatch.2 ⟨hWP₀ hx'.1.1, hWP₀ hx'.1.2⟩
    have h2 : (#(heavyMatches hK a W Z ε mh g) : ℝ) ≤ #(omatch hK P₀ ε g) := by
      exact_mod_cast card_le_card h1
    exact h2
  set Γ := 8 * C * n ^ 3 * (4 + 6 * Real.log n) with hΓ
  have hsq : ∀ M' ⊆ M, ∑ g ∈ M', k g ^ 2 ≤ Γ := fun M' hM' =>
    sum_sq_range_le (hK := hK) hC hGK hK₁ hP₀ ε M' fun g hg => (hM g (hM' hg)).1
  -- 1. motions with few heavy matches
  rw [← sum_filter_add_sum_filter_not M (fun g => l g < θ * k g)]
  have c1 : ∑ g ∈ M.filter (fun g => l g < θ * k g), k g * l g ≤ θ * Γ := by
    calc ∑ g ∈ M.filter (fun g => l g < θ * k g), k g * l g
        ≤ ∑ g ∈ M.filter (fun g => l g < θ * k g), θ * k g ^ 2 := by
          refine sum_le_sum fun g hg => ?_
          have := (mem_filter.1 hg).2
          nlinarith [hk0 g]
      _ = θ * ∑ g ∈ M.filter (fun g => l g < θ * k g), k g ^ 2 := by rw [mul_sum]
      _ ≤ θ * Γ := mul_le_mul_of_nonneg_left (hsq _ (filter_subset _ _)) hθ.le
  set R₁ := M.filter fun g => ¬ l g < θ * k g with hR₁
  -- 2. motions with large `A'_g`
  rw [← sum_filter_add_sum_filter_not R₁
    (fun g => θ₁ * k g ^ 2 < n * cellWeight hK a W Z ε mh g)]
  have hc0 : 0 ≤ C * (4 + 6 * Real.log (2 * n)) :=
    mul_nonneg hC (by have := log_two_mul_nonneg n; linarith)
  have c2 : ∑ g ∈ R₁.filter (fun g => θ₁ * k g ^ 2 < n * cellWeight hK a W Z ε mh g),
      k g * l g ≤ n / θ₁ * (C * (4 + 6 * Real.log (2 * n)) * n * n) := by
    set R := R₁.filter (fun g => θ₁ * k g ^ 2 < n * cellWeight hK a W Z ε mh g) with hR
    have hcw := sum_cellWeight_le (hK := hK) (a := a) hC hGK hW Z ε mh R
      fun g hg => (hM g (mem_filter.1 (mem_filter.1 hg).1).1).1.1
    calc ∑ g ∈ R, k g * l g ≤ ∑ g ∈ R, k g ^ 2 :=
          sum_le_sum fun g _ => by nlinarith [hlk g, hk0 g, hl0 g]
      _ ≤ ∑ g ∈ R, n / θ₁ * cellWeight hK a W Z ε mh g := by
          refine sum_le_sum fun g hg => ?_
          have := (mem_filter.1 hg).2
          rw [div_mul_eq_mul_div, le_div_iff₀ hθ₁]
          linarith
      _ = n / θ₁ * ∑ g ∈ R, cellWeight hK a W Z ε mh g := by rw [mul_sum]
      _ ≤ n / θ₁ * (C * (4 + 6 * Real.log (2 * n)) * #W * #W) :=
          mul_le_mul_of_nonneg_left hcw (by positivity)
      _ ≤ n / θ₁ * (C * (4 + 6 * Real.log (2 * n)) * n * n) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h0 : (0 : ℝ) ≤ #W := Nat.cast_nonneg _
          calc C * (4 + 6 * Real.log (2 * n)) * #W * #W
              ≤ C * (4 + 6 * Real.log (2 * n)) * n * #W := by gcongr
            _ ≤ C * (4 + 6 * Real.log (2 * n)) * n * n := by gcongr
  set R₂ := R₁.filter fun g => ¬ θ₁ * k g ^ 2 < n * cellWeight hK a W Z ε mh g with hR₂
  -- 3. translations
  rw [← sum_filter_add_sum_filter_not R₂ (fun g => g.1 = 1)]
  have c3 : ∑ g ∈ R₂.filter (fun g => g.1 = 1), k g * l g ≤ up * n ^ 2 := by
    have ht := sum_translations_le (hK := hK) hP₀ ε (R₂.filter fun g => g.1 = 1)
      fun g hg => (mem_filter.1 hg).2
    calc ∑ g ∈ R₂.filter (fun g => g.1 = 1), k g * l g
        ≤ ∑ g ∈ R₂.filter (fun g => g.1 = 1), up * k g := by
          refine sum_le_sum fun g hg => ?_
          have hgM : g ∈ M := (mem_filter.1 (mem_filter.1 (mem_filter.1 hg).1).1).1
          have hup' : k g ≤ up := (hM g hgM).1.2.2
          nlinarith [hlk g, hk0 g, hl0 g]
      _ = up * ∑ g ∈ R₂.filter (fun g => g.1 = 1), k g := by rw [mul_sum]
      _ ≤ up * n ^ 2 := mul_le_mul_of_nonneg_left ht hup
  set R₃ := R₂.filter fun g => ¬ g.1 = 1 with hR₃
  -- 4. the rest, by (15.5) and (15.6)
  set B := 144 * Cpl ^ 2 / θ' ^ 2 * (X₂ * n ^ 3) +
    3456 * Cpl ^ 3 * n / (θ' ^ 3 * K₁) * (X₁ * n ^ 2) + 24 * Cpl * up / θ' * (X₁ * n ^ 2) with hB
  have hB0 : 0 ≤ B := by
    have hK₁0 : 0 < K₁ := by linarith
    positivity
  have hR₃M : ∀ g ∈ R₃, g ∈ M ∧ θ * k g ≤ l g ∧
      n * cellWeight hK a W Z ε mh g ≤ θ₁ * k g ^ 2 ∧ g.1 ≠ 1 := by
    intro g hg
    have h3 := mem_filter.1 hg
    have h2 := mem_filter.1 h3.1
    have h1 := mem_filter.1 h2.1
    exact ⟨h1.1, not_lt.1 h1.2, not_lt.1 h2.2, h3.2⟩
  set pairs := range (Nat.log 2 (2 * n) + 1) ×ˢ range (Nat.log 2 (2 * n) + 1) with hpairs
  set bins := range (Nat.log 2 n + 1) with hbins
  have hpcard : (#pairs : ℝ) = N ^ 2 := by
    rw [hpairs, card_product, card_range, hN]
    push_cast
    ring
  have hbcard : (#bins : ℝ) = Nat.log 2 n + 1 := by
    rw [hbins, card_range]
    push_cast
    ring
  set Gc : (ℕ × ℕ) × ℕ → Finset (K × K) := fun c => R₃.filter fun g =>
    θ' * k g ≤ #(repPart hK a W Z ε mh n g c.1) ∧ Nat.log 2 #(omatch hK P₀ ε g) = c.2 with hGc
  have hcover : R₃ ⊆ (pairs ×ˢ bins).biUnion Gc := by
    intro g hg
    obtain ⟨hgM, hθl, -, -⟩ := hR₃M g hg
    have hkK : K₁ ≤ k g := (hM g hgM).1.2.1
    have hsing' : (#(heavyCls hK a W Z mh) : ℝ) ≤ n / mh := by
      rw [le_div_iff₀ hmh]
      have := card_heavyCls_mul_le (hK := hK) (a := a) W Z mh
      linarith
    have hrep : θ * k g / 2 ≤ #(repMatches hK a W Z ε mh g) := by
      have h1 : (#(heavyMatches hK a W Z ε mh g) : ℝ) ≤
          #(repMatches hK a W Z ε mh g) + #(heavyCls hK a W Z mh) := by
        exact_mod_cast card_heavyMatches_le hZ ε mh g
      have : θ * K₁ ≤ θ * k g := mul_le_mul_of_nonneg_left hkK hθ.le
      have hθl' : θ * k g ≤ (#(heavyMatches hK a W Z ε mh g) : ℝ) := hθl
      linarith
    have hsumrep : (#(repMatches hK a W Z ε mh g) : ℝ) =
        ∑ ab ∈ pairs, (#(repPart hK a W Z ε mh n g ab) : ℝ) := by
      rw [card_repMatches_eq_sum, Nat.cast_sum]
    have hpne : pairs.Nonempty := ⟨(0, 0), by simp [hpairs]⟩
    have hle : ∑ _ab ∈ pairs, θ' * k g ≤ ∑ ab ∈ pairs, (#(repPart hK a W Z ε mh n g ab) : ℝ) := by
      rw [sum_const, nsmul_eq_mul, hpcard, ← hsumrep, hθ']
      have hN0 : N ^ 2 ≠ 0 := by positivity
      have e : N ^ 2 * (θ / (2 * N ^ 2) * k g) = θ * k g / 2 := by
        field_simp
      rw [e]
      exact hrep
    obtain ⟨ab, hab, habk⟩ := exists_le_of_sum_le hpne hle
    refine mem_biUnion.2 ⟨(ab, Nat.log 2 #(omatch hK P₀ ε g)), mem_product.2 ⟨hab, ?_⟩,
      mem_filter.2 ⟨hg, habk, rfl⟩⟩
    show Nat.log 2 #(omatch hK P₀ ε g) ∈ bins
    rw [hbins, mem_range, Nat.lt_succ_iff]
    exact Nat.log_mono_right ((card_le_card (omatch_subset (hK := hK) P₀ ε g)).trans hP₀)
  have hcell : ∀ c ∈ pairs ×ˢ bins, ∑ g ∈ Gc c, k g ^ 2 ≤ B := by
    rintro ⟨⟨i, j⟩, b⟩ -
    rcases (Gc ((i, j), b)).eq_empty_or_nonempty with h0 | ⟨g₀, hg₀⟩
    · rw [h0, sum_empty]
      exact hB0
    set G := Gc ((i, j), b) with hG
    have hGmem : ∀ g ∈ G, (g ∈ M ∧ θ * k g ≤ l g ∧
        n * cellWeight hK a W Z ε mh g ≤ θ₁ * k g ^ 2 ∧ g.1 ≠ 1) ∧
        θ' * k g ≤ #(repPart hK a W Z ε mh n g (i, j)) ∧
        Nat.log 2 #(omatch hK P₀ ε g) = b := by
      intro g hg
      have h := mem_filter.1 hg
      exact ⟨hR₃M g h.1, h.2.1, h.2.2⟩
    -- the bins
    have hbin' : ∀ g ∈ G, (2 : ℝ) ^ b ≤ k g ∧ k g < 2 * (2 : ℝ) ^ b := by
      intro g hg
      obtain ⟨⟨hgM, -⟩, -, hgb⟩ := hGmem g hg
      have hk2 : (2 : ℝ) ≤ #(omatch hK P₀ ε g) := hK₁.trans (hM g hgM).1.2.1
      have hne : #(omatch hK P₀ ε g) ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero] at hk2
        linarith
      have h1 := Nat.pow_log_le_self 2 hne
      have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) #(omatch hK P₀ ε g)
      rw [hgb] at h1 h2
      have h1' : ((2 ^ b : ℕ) : ℝ) ≤ #(omatch hK P₀ ε g) := by exact_mod_cast h1
      have h2' : (#(omatch hK P₀ ε g) : ℝ) < ((2 ^ b.succ : ℕ) : ℝ) := by exact_mod_cast h2
      have e1 : ((2 ^ b : ℕ) : ℝ) = (2 : ℝ) ^ b := by push_cast; ring
      have e2 : ((2 ^ b.succ : ℕ) : ℝ) = 2 * (2 : ℝ) ^ b := by
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        ring
      rw [e1] at h1'
      rw [e2] at h2'
      exact ⟨h1', h2'⟩
    obtain ⟨⟨hg₀M, -, -, -⟩, hg₀rep, -⟩ := hGmem g₀ hg₀
    have hk₀ : K₁ ≤ k g₀ := (hM g₀ hg₀M).1.2.1
    have hkb₀ := hbin' g₀ hg₀
    -- the two mass ranges hold a class
    have hrep₀ : 0 < (#(repPart hK a W Z ε mh n g₀ (i, j)) : ℝ) :=
      lt_of_lt_of_le (mul_pos hθ'pos (by linarith)) hg₀rep
    obtain ⟨x, hx⟩ := card_pos.1 (by exact_mod_cast hrep₀)
    have hx' := mem_ointo.1 (repPart_subset_ointo hZJ ha hW (hM g₀ hg₀M).1.1 (hM g₀ hg₀M).2 i j hx)
    have hne1 : (massRange hK a W Z mh n ((2 : ℝ) ^ i)).Nonempty := by
      obtain ⟨C', hC', -⟩ := mem_biUnion.1 hx'.1
      exact ⟨C', hC'⟩
    have hne2 : (massRange hK a W (zshift ε Z) mh n ((2 : ℝ) ^ j)).Nonempty := by
      obtain ⟨T', hT', -⟩ := mem_biUnion.1 hx'.2
      exact ⟨T', hT'⟩
    -- (15.5) for every motion of the cell
    have hprem : ∀ g ∈ G, InRange hK P₀ ε K₁ up g ∧ (∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1) ∧
        Real.log (2 * n) ^ (-4000 : ℝ) * √((2 : ℝ) ^ i * (2 : ℝ) ^ j) ≤
          rangeHits hK a W Z ε mh n ((2 : ℝ) ^ i) ((2 : ℝ) ^ j) g := by
      intro g hg
      obtain ⟨⟨hgM, -, hcw, -⟩, hgrep, -⟩ := hGmem g hg
      refine ⟨(hM g hgM).1, (hM g hgM).2, ?_⟩
      have hkpos : 0 < k g := by linarith [(hM g hgM).1.2.1]
      have hCS := sq_card_repPart_le (hK := hK) (mh := mh) hZJ ha hW (hM g hgM).1.1
        (hM g hgM).2 i j
      have hr : 0 < √((2 : ℝ) ^ i * (2 : ℝ) ^ j) := Real.sqrt_pos.2 (by positivity)
      set m := (rangeHits hK a W Z ε mh n ((2 : ℝ) ^ i) ((2 : ℝ) ^ j) g : ℝ) with hm
      have hm0 : 0 ≤ m := Nat.cast_nonneg _
      set sr := √((2 : ℝ) ^ i * (2 : ℝ) ^ j) with hsr
      have hsq : (θ' * k g) ^ 2 ≤ (#(repPart hK a W Z ε mh n g (i, j)) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hgrep 2
      have h4 : 4 * n * cellWeight hK a W Z ε mh g ≤ 4 * (θ₁ * k g ^ 2) := by linarith
      -- `(θ'k)² √r ≤ m · 4θ₁k²`
      have h5 : (θ' * k g) ^ 2 * sr ≤ m * (4 * (θ₁ * k g ^ 2)) := by
        have h6 : (#(repPart hK a W Z ε mh n g (i, j)) : ℝ) ^ 2 * sr ≤
            m * (4 * n * cellWeight hK a W Z ε mh g) := by
          have := mul_le_mul_of_nonneg_right hCS hr.le
          rwa [mul_div_assoc', div_mul_cancel₀ _ hr.ne'] at this
        calc (θ' * k g) ^ 2 * sr ≤ (#(repPart hK a W Z ε mh n g (i, j)) : ℝ) ^ 2 * sr :=
              mul_le_mul_of_nonneg_right hsq hr.le
          _ ≤ m * (4 * n * cellWeight hK a W Z ε mh g) := h6
          _ ≤ m * (4 * (θ₁ * k g ^ 2)) := mul_le_mul_of_nonneg_left h4 hm0
      have h7 : θ' ^ 2 / (4 * θ₁) * sr ≤ m := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have hk2 : 0 < k g ^ 2 := by positivity
        have e : (θ' * k g) ^ 2 * sr = (θ' ^ 2 * sr) * k g ^ 2 := by ring
        have e' : m * (4 * (θ₁ * k g ^ 2)) = (m * (4 * θ₁)) * k g ^ 2 := by ring
        rw [e, e'] at h5
        exact le_of_mul_le_mul_right h5 hk2
      calc Real.log (2 * n) ^ (-4000 : ℝ) * sr ≤ θ' ^ 2 / (4 * θ₁) * sr :=
            mul_le_mul_of_nonneg_right hrich hr.le
        _ ≤ m := h7
    obtain ⟨Y, hY, hs1, hs2⟩ := hsum ε ((2 : ℝ) ^ i) ((2 : ℝ) ^ j) G
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) hne1 hne2 hprem
    have hρmem : ∀ g ∈ G, projLines hK a W Z ε mh n ((2 : ℝ) ^ i) ((2 : ℝ) ^ j) (Y g) g ∈
        G.image (fun g => projLines hK a W Z ε mh n ((2 : ℝ) ^ i) ((2 : ℝ) ^ j) (Y g) g) :=
      fun g hg => mem_image_of_mem _ hg
    have hℒsub : ∀ Λ ∈ G.image (fun g =>
        projLines hK a W Z ε mh n ((2 : ℝ) ^ i) ((2 : ℝ) ^ j) (Y g) g), Λ ⊆ W ×ˢ W := by
      intro Λ hΛ
      obtain ⟨g, -, rfl⟩ := mem_image.1 hΛ
      exact projLines_subset _ _ _ _ _ _ _ _ _
    generalize hℒ : G.image (fun g =>
      projLines hK a W Z ε mh n ((2 : ℝ) ^ i) ((2 : ℝ) ^ j) (Y g) g) = ℒ at hs1 hs2 hρmem hℒsub
    have h2C : 2 * Cpl ≤ θ' * (2 : ℝ) ^ b := by
      have : θ' * K₁ ≤ θ' * (2 * (2 : ℝ) ^ b) :=
        mul_le_mul_of_nonneg_left (hk₀.trans hkb₀.2.le) hθ'pos.le
      linarith
    have hinc : ∀ g ∈ G, θ' * k g ≤
        lineInc hK ε (projLines hK a W Z ε mh n ((2 : ℝ) ^ i) ((2 : ℝ) ^ j) (Y g) g) g := by
      intro g hg
      obtain ⟨⟨hgM, -⟩, hgrep, -⟩ := hGmem g hg
      have h := card_repPart_le_lineInc (hK := hK) (mh := mh) hZJ ha hW (hM g hgM).1.1
        (hM g hgM).2 i j (hY g hg)
      have h' : (#(repPart hK a W Z ε mh n g (i, j)) : ℝ) ≤
          lineInc hK ε (projLines hK a W Z ε mh n ((2 : ℝ) ^ i) ((2 : ℝ) ^ j) (Y g) g) g := by
        exact_mod_cast h
      linarith
    have hbin := sum_sq_bin_le (hK := hK) hPL hCpl hW ε G ℒ
      (fun g => projLines hK a W Z ε mh n ((2 : ℝ) ^ i) ((2 : ℝ) ^ j) (Y g) g) hρmem hℒsub
      (fun g hg => ⟨(hM g (hGmem g hg).1.1).1.1, (hGmem g hg).1.2.2.2⟩) k
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ b) hθ'pos h2C
      (fun g hg => ⟨(hbin' g hg).1, (hbin' g hg).2.le⟩) hinc
    have hK₁0 : 0 < K₁ := by linarith
    have hκ1 : 1728 * Cpl ^ 3 * n / (θ' ^ 3 * (2 : ℝ) ^ b) ≤
        3456 * Cpl ^ 3 * n / (θ' ^ 3 * K₁) := by
      have hK2 : K₁ ≤ 2 * (2 : ℝ) ^ b := hk₀.trans hkb₀.2.le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h0 : 0 ≤ 1728 * Cpl ^ 3 * n * θ' ^ 3 := by positivity
      calc 1728 * Cpl ^ 3 * n * (θ' ^ 3 * K₁) = (1728 * Cpl ^ 3 * n * θ' ^ 3) * K₁ := by ring
        _ ≤ (1728 * Cpl ^ 3 * n * θ' ^ 3) * (2 * (2 : ℝ) ^ b) := mul_le_mul_of_nonneg_left hK2 h0
        _ = 3456 * Cpl ^ 3 * n * (θ' ^ 3 * (2 : ℝ) ^ b) := by ring
    have hκ2 : 24 * Cpl * (2 : ℝ) ^ b / θ' ≤ 24 * Cpl * up / θ' := by
      have : (2 : ℝ) ^ b ≤ up := hkb₀.1.trans (hM g₀ hg₀M).1.2.2
      gcongr
    have hS1 : 0 ≤ ∑ Λ ∈ ℒ, (#Λ : ℝ) := by positivity
    have t1 : 144 * Cpl ^ 2 / θ' ^ 2 * ∑ Λ ∈ ℒ, (#Λ : ℝ) ^ (3 / 2 : ℝ) ≤
        144 * Cpl ^ 2 / θ' ^ 2 * (X₂ * n ^ 3) :=
      mul_le_mul_of_nonneg_left hs2 (by positivity)
    have t2 : 1728 * Cpl ^ 3 * n / (θ' ^ 3 * (2 : ℝ) ^ b) * ∑ Λ ∈ ℒ, (#Λ : ℝ) ≤
        3456 * Cpl ^ 3 * n / (θ' ^ 3 * K₁) * (X₁ * n ^ 2) :=
      mul_le_mul hκ1 hs1 hS1 (by positivity)
    have t3 : 24 * Cpl * (2 : ℝ) ^ b / θ' * ∑ Λ ∈ ℒ, (#Λ : ℝ) ≤
        24 * Cpl * up / θ' * (X₁ * n ^ 2) :=
      mul_le_mul hκ2 hs1 hS1 (by positivity)
    rw [hB]
    linarith
  have c4 : ∑ g ∈ R₃, k g * l g ≤ N ^ 2 * (Nat.log 2 n + 1) * B := by
    calc ∑ g ∈ R₃, k g * l g ≤ ∑ g ∈ R₃, k g ^ 2 :=
          sum_le_sum fun g _ => by nlinarith [hlk g, hk0 g, hl0 g]
      _ ≤ ∑ g ∈ (pairs ×ˢ bins).biUnion Gc, k g ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => sq_nonneg _
      _ ≤ ∑ c ∈ pairs ×ˢ bins, ∑ g ∈ Gc c, k g ^ 2 :=
          sum_biUnion_le_sum_sum _ _ _ fun _ => sq_nonneg _
      _ ≤ ∑ _c ∈ pairs ×ˢ bins, B := sum_le_sum hcell
      _ = N ^ 2 * (Nat.log 2 n + 1) * B := by
          rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, hpcard, hbcard]
  linarith

end Sums

end ArithmeticRigidity.AssertionB
