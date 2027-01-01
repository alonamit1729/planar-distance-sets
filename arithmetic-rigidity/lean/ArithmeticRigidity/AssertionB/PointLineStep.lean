/-
The point-line step (15.6) of Section 15.1 of Price's manuscript (Hexagon 2612.03581v1).

Section 15.1: "Put `U₁ = ∑ M_ρ/n²`, `U₂ = ∑ M_ρ^{3/2}/n³`. The contribution to (15.4) from these
fixed ranges, divided by `n³`, is `≪ S^{1004}(√U₂ + (U₁/k)^{1/3} + 1/k + kU₁/n + k/n)` (15.6).
Indeed if `N_ρ` motions are assigned, each has `≥ kS^{−1004}` incidences with the indicated lines,
apart from translations after the possible reflection. Apply the point-line bound of §2.1 with
plane bound `n`. Multiply the summed incidences by `O(kS^{1004})`, using `N_ρ ≪ n³/k²` with
Cauchy–Schwarz and Hölder. Translations cost `O(n²k)` by their first moment."

THIS FILE (Claude). For a set `Λ` of point-pair lines `(x, y)` and motions `g = (u, t)` of
orientation `ε`, the incidences are the lines with `u σ_ε(x) + t = y` (`lineInc`); reflecting the
input by `σ_ε` turns them into incidences of the direct motion `z ↦ uz + t` with the pairs
`(σ_ε(x), y)` of the plane set `W ∪ W̄`, of at most `2n` points, where the point-line bound of
Section 2.1 (`PointLineBound`, a theorem from the public package of Assertion A) applies to the
motions with `u ≠ 1`.
* `count_le_of_incidences`: if `N` motions each have at least `τ ≥ 2C` incidences with `M` lines
  and the point-line bound holds with the constant `C` and plane bound `Q`, then
  `N ≤ c²M^{3/2} + c³QM + cM` with `c = 6C/τ`. This replaces the Cauchy–Schwarz and Hölder step
  of the manuscript by a case split for each line set.
* `card_le_of_lineInc`: the same for motions and lines of the field.
* `sum_sq_bin_le`: **(15.6) for one dyadic range** `κ ≤ k_g ≤ 2κ` of motions assigned to line
  sets `Λ` with at least `θk_g` incidences each:
  `∑ k_g² ≤ 144C²/θ² ∑ M^{3/2} + 1728C³n/(θ³κ) ∑ M + 24Cκ/θ ∑ M`.
* `sum_translations_le`: translations (`u = 1`) have `∑ k_g ≤ n²` (their first moment).
-/
import ArithmeticRigidity.AssertionB.RepeatedMatches

open Finset NumberField IsDedekindDomain

namespace ArithmeticRigidity.AssertionB

/-- `N^{1/2} N^{1/2} = N` for `N ≥ 0`. -/
theorem rpow_half_mul_self {N : ℝ} (hN : 0 ≤ N) : N ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) = N := by
  rw [← Real.rpow_add' hN (by norm_num)]
  norm_num

/-- `N^{1/3} N^{1/3} N^{1/3} = N` for `N ≥ 0`. -/
theorem rpow_third_cube {N : ℝ} (hN : 0 ≤ N) : (N ^ (1 / 3 : ℝ)) ^ 3 = N := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN]
  norm_num

/-- `N^{2/3} = (N^{1/3})²` for `N ≥ 0`. -/
theorem rpow_two_thirds {N : ℝ} (hN : 0 ≤ N) : N ^ (2 / 3 : ℝ) = (N ^ (1 / 3 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN]
  norm_num

/-- `(M^{3/4})² = M^{3/2}` for `M ≥ 0`. -/
theorem sq_rpow_three_quarters {M : ℝ} (hM : 0 ≤ M) : (M ^ (3 / 4 : ℝ)) ^ 2 = M ^ (3 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hM]
  norm_num

/-- **The count from the point-line bound**: if `τN ≤ C(N^{1/2}M^{3/4} + N^{2/3}M^{1/3}Q^{1/3} + N +
M)` with `τ ≥ 2C`, then `N ≤ c²M^{3/2} + c³QM + cM`, `c = 6C/τ`. -/
theorem count_le_of_incidences {N M Q τ C : ℝ} (hN : 0 ≤ N) (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hτ : 0 < τ) (hC : 0 ≤ C) (h2 : 2 * C ≤ τ)
    (hI : τ * N ≤ C * (N ^ (1 / 2 : ℝ) * M ^ (3 / 4 : ℝ) +
      N ^ (2 / 3 : ℝ) * M ^ (1 / 3 : ℝ) * Q ^ (1 / 3 : ℝ) + N + M)) :
    N ≤ (6 * C / τ) ^ 2 * M ^ (3 / 2 : ℝ) + (6 * C / τ) ^ 3 * (Q * M) + 6 * C / τ * M := by
  set c := 6 * C / τ with hc
  have hc0 : 0 ≤ c := by positivity
  have hcτ : c * τ = 6 * C := by rw [hc]; field_simp
  set A := N ^ (1 / 2 : ℝ) * M ^ (3 / 4 : ℝ) with hA
  set B := N ^ (2 / 3 : ℝ) * M ^ (1 / 3 : ℝ) * Q ^ (1 / 3 : ℝ) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hM32 : 0 ≤ M ^ (3 / 2 : ℝ) := by positivity
  have h3 : τ * N ≤ 2 * C * (A + B + M) := by
    have : C * N ≤ τ * N / 2 := by nlinarith
    nlinarith
  have h4 : N ≤ c * A ∨ N ≤ c * B ∨ N ≤ c * M := by
    by_contra hcon
    simp only [not_or, not_le] at hcon
    obtain ⟨hA', hB', hM'⟩ := hcon
    have hsum : c * (A + B + M) < 3 * N := by linarith
    have : c * (A + B + M) * τ < 3 * N * τ := mul_lt_mul_of_pos_right hsum hτ
    have e : c * (A + B + M) * τ = 6 * C * (A + B + M) := by rw [← hcτ]; ring
    rw [e] at this
    nlinarith
  have hQM : 0 ≤ c ^ 3 * (Q * M) := by positivity
  have hcM : 0 ≤ c * M := by positivity
  have hcM32 : 0 ≤ c ^ 2 * M ^ (3 / 2 : ℝ) := by positivity
  rcases h4 with h | h | h
  · -- `N ≤ c N^{1/2} M^{3/4}`, so `N^{1/2} ≤ c M^{3/4}` and `N ≤ c² M^{3/2}`
    have hs := rpow_half_mul_self hN
    set s := N ^ (1 / 2 : ℝ) with hsdef
    have hs0 : 0 ≤ s := by positivity
    have hle : s ≤ c * M ^ (3 / 4 : ℝ) ∨ s = 0 := by
      rcases hs0.lt_or_eq with hpos | hzero
      · left
        have : s * s ≤ s * (c * M ^ (3 / 4 : ℝ)) := by
          rw [hs]
          calc N ≤ c * A := h
            _ = s * (c * M ^ (3 / 4 : ℝ)) := by rw [hA]; ring
        exact le_of_mul_le_mul_left this hpos
      · right
        exact hzero.symm
    rcases hle with hle | hzero
    · have hsq : N ≤ c ^ 2 * M ^ (3 / 2 : ℝ) := by
        rw [← hs, ← sq_rpow_three_quarters hM]
        have : s ^ 2 ≤ (c * M ^ (3 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hs0 hle 2
        nlinarith
      linarith
    · have : N = 0 := by rw [← hs, hzero, mul_zero]
      linarith
  · -- `N ≤ c N^{2/3} M^{1/3} Q^{1/3}`, so `N^{1/3} ≤ c (MQ)^{1/3}` and `N ≤ c³QM`
    have ht := rpow_third_cube hN
    set t := N ^ (1 / 3 : ℝ) with htdef
    have ht0 : 0 ≤ t := by positivity
    have hm := rpow_third_cube hM
    have hq := rpow_third_cube hQ
    set m := M ^ (1 / 3 : ℝ) with hmdef
    set q := Q ^ (1 / 3 : ℝ) with hqdef
    have hm0 : 0 ≤ m := by positivity
    have hq0 : 0 ≤ q := by positivity
    have hB' : B = t ^ 2 * m * q := by rw [hB, rpow_two_thirds hN]
    rcases ht0.lt_or_eq with hpos | hzero
    · have hle : t ≤ c * m * q := by
        have : t ^ 2 * t ≤ t ^ 2 * (c * m * q) := by
          calc t ^ 2 * t = t ^ 3 := by ring
            _ = N := ht
            _ ≤ c * B := h
            _ = t ^ 2 * (c * m * q) := by rw [hB']; ring
        exact le_of_mul_le_mul_left this (by positivity)
      have hcube : t ^ 3 ≤ (c * m * q) ^ 3 := pow_le_pow_left₀ ht0 hle 3
      have e : (c * m * q) ^ 3 = c ^ 3 * (Q * M) := by
        rw [show (c * m * q) ^ 3 = c ^ 3 * (q ^ 3 * m ^ 3) by ring, hm, hq]
      rw [ht, e] at hcube
      linarith
    · have : N = 0 := by rw [← ht, ← hzero]; ring
      linarith
  · linarith

section Lines

variable {K : IntermediateField ℚ ℂ} (hK : ConjStable K)

/-- The incidences of the motion `g = (u, t)` of orientation `ε` with the point-pair lines `Λ`: the
pairs `(x, y)` of `Λ` with `u σ_ε(x) + t = y`. -/
noncomputable def lineInc (ε : Fin 2) (Λ : Finset (K × K)) (g : K × K) : ℕ :=
  #(Λ.filter fun m => g.1 * coordHom hK ε m.1 + g.2 = m.2)

variable {hK}

/-- **The point-line bound of Section 2.1 for lines of the field**: for motions with `|u| = 1`,
`u ≠ 1`, and lines `Λ ⊆ W × W`, `|W| ≤ n`, the incidences are at most
`C(N^{1/2}M^{3/4} + N^{2/3}M^{1/3}(2n)^{1/3} + N + M)`. -/
theorem sum_lineInc_le {Cpl : ℝ} (hPL : PointLineBound Cpl) (hCpl : 0 ≤ Cpl) {W : Finset K}
    {n : ℕ} (hW : #W ≤ n) (ε : Fin 2) (G : Finset (K × K))
    (hG : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 ∧ g.1 ≠ 1) (Λ : Finset (K × K)) (hΛ : Λ ⊆ W ×ˢ W) :
    (∑ g ∈ G, (lineInc hK ε Λ g : ℝ)) ≤
      Cpl * ((#G : ℝ) ^ (1 / 2 : ℝ) * (#Λ : ℝ) ^ (3 / 4 : ℝ) +
        (#G : ℝ) ^ (2 / 3 : ℝ) * (#Λ : ℝ) ^ (1 / 3 : ℝ) * (2 * n : ℝ) ^ (1 / 3 : ℝ) + #G + #Λ) := by
  classical
  set φ : K × K → ℂ × ℂ := fun g => ((g.1 : ℂ), (g.2 : ℂ)) with hφ
  set ψ : K × K → ℂ × ℂ := fun m => ((coordHom hK ε m.1 : ℂ), (m.2 : ℂ)) with hψ
  have hφi : Function.Injective φ := by
    intro g g' h
    simp only [hφ, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  have hψi : Function.Injective ψ := by
    intro m m' h
    simp only [hψ, Prod.mk.injEq] at h
    exact Prod.ext ((coordHom hK ε).injective (Subtype.ext h.1)) (Subtype.ext h.2)
  set Q : Finset ℂ := (W ∪ W.image (conjRing K hK)).image (fun x : K => (x : ℂ)) with hQ
  have hQcard : (#Q : ℝ) ≤ 2 * n := by
    have h1 : #Q ≤ #(W ∪ W.image (conjRing K hK)) := card_image_le
    have h2 : #(W ∪ W.image (conjRing K hK)) ≤ #W + #(W.image (conjRing K hK)) :=
      card_union_le _ _
    have h3 : #(W.image (conjRing K hK)) ≤ #W := card_image_le
    have : #Q ≤ 2 * n := by omega
    exact_mod_cast this
  have hS : ∀ s ∈ G.image φ, ‖s.1‖ = 1 ∧ s.1 ≠ 1 := by
    intro s hs
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hs
    refine ⟨(hG g hg).1, fun h => (hG g hg).2 (Subtype.ext ?_)⟩
    simpa [hφ] using h
  have hE : Λ.image ψ ⊆ Q ×ˢ Q := by
    intro e he
    obtain ⟨m, hm, rfl⟩ := mem_image.1 he
    have hm' := mem_product.1 (hΛ hm)
    refine mem_product.2 ⟨mem_image.2 ⟨coordHom hK ε m.1, ?_, rfl⟩,
      mem_image.2 ⟨m.2, mem_union_left _ hm'.2, rfl⟩⟩
    fin_cases ε
    · have e : coordHom hK 0 m.1 = m.1 := by rw [coordHom_zero]; rfl
      change coordHom hK 0 m.1 ∈ W ∪ W.image (conjRing K hK)
      rw [e]
      exact mem_union_left _ hm'.1
    · have e : coordHom hK 1 m.1 = conjRing K hK m.1 := by rw [coordHom_one]
      change coordHom hK 1 m.1 ∈ W ∪ W.image (conjRing K hK)
      rw [e]
      exact mem_union_right _ (mem_image_of_mem _ hm'.1)
  have h := hPL Q (G.image φ) (Λ.image ψ) hS hE
  rw [card_image_of_injective _ hφi, card_image_of_injective _ hψi] at h
  have hsum : (∑ s ∈ G.image φ, (#((Λ.image ψ).filter fun e => s.1 * e.1 + s.2 = e.2) : ℝ)) =
      ∑ g ∈ G, (lineInc hK ε Λ g : ℝ) := by
    rw [sum_image fun g _ g' _ h => hφi h]
    refine sum_congr rfl fun g _ => ?_
    rw [filter_image, card_image_of_injective _ hψi, lineInc]
    congr 2
    refine filter_congr fun m _ => ?_
    simp only [hφ, hψ]
    constructor
    · intro h
      apply Subtype.ext
      simpa using h
    · intro h
      have := congrArg (fun x : K => (x : ℂ)) h
      simpa using this
  rw [hsum] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hCpl)
  have hQ' : (#Q : ℝ) ^ (1 / 3 : ℝ) ≤ (2 * n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hQcard (by norm_num)
  have : (#G : ℝ) ^ (2 / 3 : ℝ) * (#Λ : ℝ) ^ (1 / 3 : ℝ) * (#Q : ℝ) ^ (1 / 3 : ℝ) ≤
      (#G : ℝ) ^ (2 / 3 : ℝ) * (#Λ : ℝ) ^ (1 / 3 : ℝ) * (2 * n : ℝ) ^ (1 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left hQ' (by positivity)
  linarith

/-- **The motions with many incidences** with one line set: if each of the motions of `G` (with
`|u| = 1`, `u ≠ 1`) has at least `τ ≥ 2C` incidences with `Λ ⊆ W × W`, `|W| ≤ n`, then
`|G| ≤ c²|Λ|^{3/2} + c³ 2n|Λ| + c|Λ|`, `c = 6C/τ`. -/
theorem card_le_of_lineInc {Cpl : ℝ} (hPL : PointLineBound Cpl) (hCpl : 0 ≤ Cpl) {W : Finset K}
    {n : ℕ} (hW : #W ≤ n) (ε : Fin 2) (G : Finset (K × K))
    (hG : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 ∧ g.1 ≠ 1) (Λ : Finset (K × K)) (hΛ : Λ ⊆ W ×ˢ W) {τ : ℝ}
    (hτ : 0 < τ) (h2 : 2 * Cpl ≤ τ) (hinc : ∀ g ∈ G, τ ≤ lineInc hK ε Λ g) :
    (#G : ℝ) ≤ (6 * Cpl / τ) ^ 2 * (#Λ : ℝ) ^ (3 / 2 : ℝ) +
      (6 * Cpl / τ) ^ 3 * (2 * n * #Λ) + 6 * Cpl / τ * #Λ := by
  have hI := sum_lineInc_le (hK := hK) hPL hCpl hW ε G hG Λ hΛ
  have hlow : τ * #G ≤ ∑ g ∈ G, (lineInc hK ε Λ g : ℝ) := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hinc
  exact count_le_of_incidences (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) hτ hCpl h2
    (hlow.trans hI)

/-- **(15.6) for one dyadic range of motions**: motions of `G` with `|u| = 1`, `u ≠ 1` and
`κ ≤ k_g ≤ 2κ`, each assigned to a line set `ρ g ∈ ℒ` (`ℒ` sets of lines in `W × W`,
`|W| ≤ n`) with at least `θk_g` incidences, where `2C ≤ θκ`, satisfy
`∑ k_g² ≤ 144C²/θ² ∑ M^{3/2} + 1728C³n/(θ³κ) ∑ M + 24Cκ/θ ∑ M` over `ℒ`, `M = |Λ|`. -/
theorem sum_sq_bin_le {Cpl : ℝ} (hPL : PointLineBound Cpl) (hCpl : 0 ≤ Cpl) {W : Finset K}
    {n : ℕ} (hW : #W ≤ n) (ε : Fin 2) (G : Finset (K × K)) (ℒ : Finset (Finset (K × K)))
    (ρ : K × K → Finset (K × K)) (hρ : ∀ g ∈ G, ρ g ∈ ℒ) (hℒ : ∀ Λ ∈ ℒ, Λ ⊆ W ×ˢ W)
    (hG : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 ∧ g.1 ≠ 1) (k : K × K → ℝ) {κ θ : ℝ} (hκ : 0 < κ)
    (hθ : 0 < θ) (h2 : 2 * Cpl ≤ θ * κ) (hbin : ∀ g ∈ G, κ ≤ k g ∧ k g ≤ 2 * κ)
    (hinc : ∀ g ∈ G, θ * k g ≤ lineInc hK ε (ρ g) g) :
    ∑ g ∈ G, k g ^ 2 ≤ 144 * Cpl ^ 2 / θ ^ 2 * ∑ Λ ∈ ℒ, (#Λ : ℝ) ^ (3 / 2 : ℝ) +
      1728 * Cpl ^ 3 * n / (θ ^ 3 * κ) * ∑ Λ ∈ ℒ, (#Λ : ℝ) +
        24 * Cpl * κ / θ * ∑ Λ ∈ ℒ, (#Λ : ℝ) := by
  classical
  have hτ : 0 < θ * κ := mul_pos hθ hκ
  set c := 6 * Cpl / (θ * κ) with hc
  have hfib : ∀ Λ ∈ ℒ, (#(G.filter fun g => ρ g = Λ) : ℝ) ≤
      c ^ 2 * (#Λ : ℝ) ^ (3 / 2 : ℝ) + c ^ 3 * (2 * n * #Λ) + c * #Λ := by
    intro Λ hΛ
    refine card_le_of_lineInc (hK := hK) hPL hCpl hW ε _ (fun g hg => hG g (mem_filter.1 hg).1) Λ
      (hℒ Λ hΛ) hτ h2 fun g hg => ?_
    have hg' := mem_filter.1 hg
    have h1 := hinc g hg'.1
    rw [hg'.2] at h1
    have h3 : θ * κ ≤ θ * k g := mul_le_mul_of_nonneg_left (hbin g hg'.1).1 hθ.le
    linarith
  have hcard : (#G : ℝ) ≤ ∑ Λ ∈ ℒ, (c ^ 2 * (#Λ : ℝ) ^ (3 / 2 : ℝ) + c ^ 3 * (2 * n * #Λ) +
      c * #Λ) := by
    rw [card_eq_sum_card_fiberwise hρ, Nat.cast_sum]
    exact sum_le_sum hfib
  have hk : ∑ g ∈ G, k g ^ 2 ≤ 4 * κ ^ 2 * #G := by
    calc ∑ g ∈ G, k g ^ 2 ≤ ∑ g ∈ G, 4 * κ ^ 2 := by
          refine sum_le_sum fun g hg => ?_
          have h1 := hbin g hg
          have h0 : 0 ≤ k g := hκ.le.trans h1.1
          nlinarith
      _ = 4 * κ ^ 2 * #G := by rw [sum_const, nsmul_eq_mul]; ring
  have e1 : 4 * κ ^ 2 * c ^ 2 = 144 * Cpl ^ 2 / θ ^ 2 := by
    rw [hc]; field_simp; ring
  have e2 : 4 * κ ^ 2 * c ^ 3 * (2 * n) = 1728 * Cpl ^ 3 * n / (θ ^ 3 * κ) := by
    rw [hc]; field_simp; ring
  have e3 : 4 * κ ^ 2 * c = 24 * Cpl * κ / θ := by
    rw [hc]; field_simp; ring
  calc ∑ g ∈ G, k g ^ 2 ≤ 4 * κ ^ 2 * #G := hk
    _ ≤ 4 * κ ^ 2 * ∑ Λ ∈ ℒ, (c ^ 2 * (#Λ : ℝ) ^ (3 / 2 : ℝ) + c ^ 3 * (2 * n * #Λ) +
          c * #Λ) := mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = 144 * Cpl ^ 2 / θ ^ 2 * ∑ Λ ∈ ℒ, (#Λ : ℝ) ^ (3 / 2 : ℝ) +
          1728 * Cpl ^ 3 * n / (θ ^ 3 * κ) * ∑ Λ ∈ ℒ, (#Λ : ℝ) +
          24 * Cpl * κ / θ * ∑ Λ ∈ ℒ, (#Λ : ℝ) := by
        rw [← e1, ← e2, ← e3, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
          ← sum_add_distrib]
        refine sum_congr rfl fun Λ _ => ?_
        ring

/-- **Translations** (Section 15.1, "Translations cost `O(n²k)` by their first moment"): the
motions with `u = 1` have at most `n²` matches on `P₀`, `|P₀| ≤ n`, in total. -/
theorem sum_translations_le {P₀ : Finset K} {n : ℕ} (hP₀ : #P₀ ≤ n) (ε : Fin 2)
    (G : Finset (K × K)) (hG : ∀ g ∈ G, g.1 = 1) :
    (∑ g ∈ G, (#(omatch hK P₀ ε g) : ℝ)) ≤ (n : ℝ) ^ 2 := by
  classical
  have h : ∑ g ∈ G, #(omatch hK P₀ ε g) ≤ #(P₀ ×ˢ P₀) := by
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun p => (p.2, p.1.1 * coordHom hK ε p.2 + p.1.2)) ?_ ?_
    · intro p hp
      rw [mem_coe, mem_sigma] at hp
      have h2 := mem_omatch.1 hp.2
      exact mem_product.2 ⟨h2.1, h2.2⟩
    · intro p hp p' hp' hpp
      rw [mem_coe, mem_sigma] at hp hp'
      simp only [Prod.mk.injEq] at hpp
      obtain ⟨h1, h2⟩ := hpp
      have hu : p.1.1 = 1 := hG _ hp.1
      have hu' : p'.1.1 = 1 := hG _ hp'.1
      rw [hu, hu', one_mul, one_mul, h1] at h2
      have ht : p.1.2 = p'.1.2 := add_left_cancel h2
      have hg : p.1 = p'.1 := Prod.ext (hu.trans hu'.symm) ht
      exact Sigma.ext hg (heq_of_eq h1)
  have h' : (∑ g ∈ G, (#(omatch hK P₀ ε g) : ℝ)) ≤ #P₀ * #P₀ := by
    rw [card_product] at h
    exact_mod_cast h
  have hn : (#P₀ : ℝ) ≤ n := by exact_mod_cast hP₀
  have h0 : (0 : ℝ) ≤ #P₀ := Nat.cast_nonneg _
  nlinarith

end Lines

end ArithmeticRigidity.AssertionB
