/-
Section 12.1 of Price's manuscript (Hexagon 2612.03581v1) for one rectangle: the directions of
Sanders's theorem, the omission of light parents on both sides, the child fractions and the
bounds (12.2) in the form the atom bound uses.

"[...] omit on each side of the rectangle parents with mass less than `S^{−E}/|π₋X|`; [...] the
fraction of a parent taken by one child is then at most `S^{O(1)}|π₋X|/|π₊X|`, and (12.2)
bounds `|π₋X|` times the number of children of the zero parent by `S^{O(1)}|π₊X|`."
(Section 12.1)

THIS FILE (Claude).
* `card_sdiff_keep_le`: the omissions cost at most `θ|A|` on the source side and `θK⁴|B|` on the
  target side (`|π₋Y| ≤ K⁴|π₋X|`).
* `kept_child_le`: on both sides, a child takes at most `λ` of its parent,
  `λ = M K|X| |π₋X| / (θ min(|A|, |B|) |π₊X|)`, when every label has at most `M` points.
* `lam_mul_le`: from (12.2), `λ N ≤ M K|X| K_t / (θ min(|A|, |B|))`.
* `rect_data`: **Section 12.1 for one rectangle**: the directions `V_i` of Sanders's theorem (from
  `exists_dirSpaces`), the kept sets `A₂^I`, `B₂^I` for every sublist `I`, the child fractions
  `λ_I`, and `λ_I ∏|V_i| ≤ c`, `λ_I ∏|V_i + s_iV_i| ≤ c` for every multiplier `s` with (11.7),
  `c = M K|X| K_s⁴K^{14} / (θ min(|A|, |B|))`.
-/
import ArithmeticRigidity.AssertionB.PairClasses

open Finset NumberField IsDedekindDomain
open scoped WithZero Pointwise

namespace ArithmeticRigidity.AssertionB

section Abstract

variable {α G H H' : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup H] [DecidableEq H]
  [AddCommGroup H'] [DecidableEq H'] [DecidableEq α]

omit [DecidableEq α] in
/-- `|Y − X| = |X − Y|`. -/
theorem card_sub_comm (X Y : Finset G) : #(Y - X) = #(X - Y) := by
  rw [← neg_sub, card_neg]

/-- **The losses of the omission of light parents** (Section 12.1): at most `θ|A|` points of the
source side and `θK⁴|B|` of the target side, when the parents of the source labels are the
threshold `N₋ = |π₋X|`. -/
theorem card_sdiff_keep_le {A B : Finset α} {ℓ : α → G} (πc : G →+ H) (πp : H →+ H')
    {θ Kx : ℝ} (hθ : 0 < θ) (hAne : A.Nonempty)
    (hXX : (#(A.image ℓ - A.image ℓ) : ℝ) ≤ Kx * #(A.image ℓ))
    (hXY : (#(A.image ℓ - B.image ℓ) : ℝ) ≤ Kx * #(A.image ℓ)) :
    (#(A \ keepPar A ℓ πc πp θ #(((A.image ℓ).image πc).image πp)) : ℝ) ≤ θ * #A ∧
      (#(B \ keepPar B ℓ πc πp θ #(((A.image ℓ).image πc).image πp)) : ℝ) ≤
        θ * Kx ^ 4 * #B := by
  have hNp : (0 : ℝ) < #(((A.image ℓ).image πc).image πp) := by
    exact_mod_cast (((hAne.image ℓ).image πc).image πp).card_pos
  constructor
  · have h := card_sdiff_keepPar_le (A := A) (ℓ := ℓ) (πc := πc) (πp := πp) hθ.le hNp
    unfold parCount at h
    have h' : (#(A \ keepPar A ℓ πc πp θ #(((A.image ℓ).image πc).image πp)) : ℝ) *
        #(((A.image ℓ).image πc).image πp) ≤ θ * #A * #(((A.image ℓ).image πc).image πp) := h
    exact le_of_mul_le_mul_right h' hNp
  · have h := card_sdiff_keepPar_le (A := B) (ℓ := ℓ) (πc := πc) (πp := πp) hθ.le hNp
    unfold parCount at h
    have h2 := card_par_snd_le πc πp (hAne.image ℓ) hXX hXY
    have h3 : (#(B \ keepPar B ℓ πc πp θ #(((A.image ℓ).image πc).image πp)) : ℝ) *
        #(((A.image ℓ).image πc).image πp) ≤
          (θ * Kx ^ 4 * #B) * #(((A.image ℓ).image πc).image πp) := by
      calc _ ≤ θ * #B * #(((B.image ℓ).image πc).image πp) := h
        _ ≤ θ * #B * (Kx ^ 4 * #(((A.image ℓ).image πc).image πp)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right h3 hNp

omit [DecidableEq α] in
/-- **The child fractions on both sides** (Section 12.1): after the omissions, a child takes at
most `λ = M K|X| N₋ / (θ min(|A|, |B|) |π₊X|)` of its parent, on the source side by the fibers
of `π₊` on `X` (`|X − X| ≤ K|X|`) and on the target side by those on `Y` (`|X − Y| ≤ K|X|`). -/
theorem kept_child_le {A B : Finset α} {ℓ : α → G} (πc : G →+ H) (πp : H →+ H')
    {θ Kx Mm : ℝ} (hθ : 0 < θ) (hKx : 0 ≤ Kx) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hXX : (#(A.image ℓ - A.image ℓ) : ℝ) ≤ Kx * #(A.image ℓ))
    (hXY : (#(A.image ℓ - B.image ℓ) : ℝ) ≤ Kx * #(A.image ℓ))
    (hmA : ∀ x ∈ A, (#(A.filter fun x' => ℓ x' = ℓ x) : ℝ) ≤ Mm)
    (hmB : ∀ y ∈ B, (#(B.filter fun y' => ℓ y' = ℓ y) : ℝ) ≤ Mm) :
    (∀ x ∈ keepPar A ℓ πc πp θ #(((A.image ℓ).image πc).image πp),
      (#((keepPar A ℓ πc πp θ #(((A.image ℓ).image πc).image πp)).filter fun x' =>
        πc (ℓ x) = πc (ℓ x')) : ℝ) ≤
      Mm * (Kx * #(A.image ℓ)) * #(((A.image ℓ).image πc).image πp) /
          (θ * min (#A : ℝ) #B * #((A.image ℓ).image πc)) *
        #((keepPar A ℓ πc πp θ #(((A.image ℓ).image πc).image πp)).filter fun x' =>
          πp (πc (ℓ x)) = πp (πc (ℓ x')))) ∧
    (∀ x ∈ keepPar B ℓ πc πp θ #(((A.image ℓ).image πc).image πp),
      (#((keepPar B ℓ πc πp θ #(((A.image ℓ).image πc).image πp)).filter fun x' =>
        πc (ℓ x) = πc (ℓ x')) : ℝ) ≤
      Mm * (Kx * #(A.image ℓ)) * #(((A.image ℓ).image πc).image πp) /
          (θ * min (#A : ℝ) #B * #((A.image ℓ).image πc)) *
        #((keepPar B ℓ πc πp θ #(((A.image ℓ).image πc).image πp)).filter fun x' =>
          πp (πc (ℓ x)) = πp (πc (ℓ x')))) := by
  have hA0 : (0 : ℝ) < #A := by exact_mod_cast hAne.card_pos
  have hB0 : (0 : ℝ) < #B := by exact_mod_cast hBne.card_pos
  have hD : (0 : ℝ) < #((A.image ℓ).image πc) := by
    exact_mod_cast ((hAne.image ℓ).image πc).card_pos
  have hm0 : 0 < min (#A : ℝ) #B := lt_min hA0 hB0
  have hMm : 0 ≤ Mm := by
    obtain ⟨x, hx⟩ := hAne
    exact le_trans (Nat.cast_nonneg _) (hmA x hx)
  have hnum : 0 ≤ Mm * (Kx * #(A.image ℓ)) * #(((A.image ℓ).image πc).image πp) := by
    have : (0 : ℝ) ≤ #(A.image ℓ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ #(((A.image ℓ).image πc).image πp) := Nat.cast_nonneg _
    positivity
  -- the fibers of `π₊` on `X` and on `Y`
  have hfibA : ∀ t : H, (#((A.image ℓ).filter fun w => πc w = t) : ℝ) *
      #((A.image ℓ).image πc) ≤ Kx * #(A.image ℓ) := fun t => by
    have h := card_fiber_mul_card_image_le πc (A.image ℓ) t
    have h' : (#((A.image ℓ).filter fun w => πc w = t) : ℝ) * #((A.image ℓ).image πc) ≤
        #(A.image ℓ - A.image ℓ) := by exact_mod_cast h
    linarith
  have hfibB : ∀ t : H, (#((B.image ℓ).filter fun w => πc w = t) : ℝ) *
      #((A.image ℓ).image πc) ≤ Kx * #(A.image ℓ) := fun t => by
    have h := card_fiber_mul_card_image_sub_le πc (B.image ℓ) (A.image ℓ) t
    rw [card_sub_comm] at h
    have h' : (#((B.image ℓ).filter fun w => πc w = t) : ℝ) * #((A.image ℓ).image πc) ≤
        #(A.image ℓ - B.image ℓ) := by exact_mod_cast h
    linarith
  -- the fraction for the smaller side dominates both
  have hfrac : ∀ s : ℝ, min (#A : ℝ) #B ≤ s →
      Mm * (Kx * #(A.image ℓ)) * #(((A.image ℓ).image πc).image πp) /
          (θ * s * #((A.image ℓ).image πc)) ≤
        Mm * (Kx * #(A.image ℓ)) * #(((A.image ℓ).image πc).image πp) /
          (θ * min (#A : ℝ) #B * #((A.image ℓ).image πc)) := fun s hs => by
    apply div_le_div_of_nonneg_left hnum (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hθ.le) hD.le
  constructor
  · intro x hx
    have h := child_frac_le hθ hA0 hD hmA hfibA hx
    exact h.trans (mul_le_mul_of_nonneg_right (hfrac _ (min_le_left _ _)) (Nat.cast_nonneg _))
  · intro x hx
    have h := child_frac_le hθ hB0 hD hmB hfibB hx
    exact h.trans (mul_le_mul_of_nonneg_right (hfrac _ (min_le_right _ _)) (Nat.cast_nonneg _))

/-- **(12.2) for the child fraction**: if `N₋ N ≤ K_t |π₊X|`, then `λ N ≤ M F K_t / (θ m)`. -/
theorem lam_mul_le {Mm F Np N D θ m Kt : ℝ} (hMF : 0 ≤ Mm * F) (hθ : 0 < θ) (hm : 0 < m)
    (hD : 0 < D) (h : Np * N ≤ Kt * D) :
    Mm * F * Np / (θ * m * D) * N ≤ Mm * F * Kt / (θ * m) := by
  have e : Mm * F * Np / (θ * m * D) * N = Mm * F / (θ * m) * (Np * N / D) := by
    field_simp
  rw [e]
  have h1 : Np * N / D ≤ Kt := by rw [div_le_iff₀ hD]; exact h
  calc Mm * F / (θ * m) * (Np * N / D) ≤ Mm * F / (θ * m) * Kt :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg hMF (by positivity))
    _ = Mm * F * Kt / (θ * m) := by ring

end Abstract

section Rect

open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {J : Finset (HeightOneSpectrum (𝓞 K))}

/-- A label of a point integral at every coordinate vanishes at depth `0`. -/
theorem vanish_jlab {a z : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {h : ↥J × Fin 2 → ℤ} {x : K}
    (hx : ∀ k : ↥J × Fin 2, k.1.1.valuation K (ncoord hK a z k.1.1 k.2 x) ≤ 1)
    (k : ↥J × Fin 2) : Vanish (k.1.1.valuation K) 0 (jlab hK J a z h x k) :=
  ⟨ncoord hK a z k.1.1 k.2 x, by rw [depthBound_zero]; exact hx k, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **Section 12.1 for one rectangle** `A × B` (source labels `X = ℓ(A)`, `Y = ℓ(B)` at depths
`h`, doubling `|X − X|, |X − Y| ≤ K|X|`, at most `M` points per label, single-coordinate
projections long enough for Sanders's theorem with the constant `C_S`): there are parent depths
`pd` below `h` and subgroups `V_i ⊆ F_i²` with nonzero first and second coordinates, and for
every sublist `I` kept sets `A₂^I ⊆ A`, `B₂^I ⊆ B` (light parents omitted, losses `θ|A|` and
`θK⁴|B|`) and a child fraction `λ_I` on both, with `λ_I ∏_{i ∈ I}|V_i| ≤ c` and
`λ_I ∏_{i ∈ I}|V_i + s_iV_i| ≤ c` for every unit multiplier `μ` with first residues
`s, s⁻¹` and (11.7) `|X − μX| ≤ K_s|X|`, where `c = M K|X| K_s⁴K^{14} / (θ min(|A|, |B|))`. -/
theorem rect_data {CS : ℝ} (hS : SandersAb CS)
    (hJ : Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) ↑J) {Mℓ : ℕ}
    (hMℓ : ∏ 𝔭 ∈ J, resChar 𝔭.asIdeal ≤ Mℓ)
    {a z : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {h : ↥J × Fin 2 → ℕ}
    {A B : Finset K} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hint : ∀ k : ↥J × Fin 2, ∀ x ∈ A, k.1.1.valuation K (ncoord hK a z k.1.1 k.2 x) ≤ 1)
    {Kx Ks Mm θ : ℝ} (hKx : 1 ≤ Kx) (hKs : 1 ≤ Ks) (hθ : 0 < θ)
    (hXX : (#(A.image (jlab hK J a z fun k => (h k : ℤ)) -
      A.image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤
        Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ))))
    (hXY : (#(A.image (jlab hK J a z fun k => (h k : ℤ)) -
      B.image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤
        Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ))))
    (hmA : ∀ x ∈ A, (#(A.filter fun x' => jlab hK J a z (fun k => (h k : ℤ)) x' =
      jlab hK J a z (fun k => (h k : ℤ)) x) : ℝ) ≤ Mm)
    (hmB : ∀ y ∈ B, (#(B.filter fun y' => jlab hK J a z (fun k => (h k : ℤ)) y' =
      jlab hK J a z (fun k => (h k : ℤ)) y) : ℝ) ≤ Mm)
    {Λ ρ : ℝ}
    (hΛ : Real.log 2 + 5 * Real.log Kx + CS * (Real.log Kx + Real.log 2) ^ 6 *
      Real.log (2 * (Real.log Kx + Real.log 2)) ≤ Λ)
    (hρ : CS * (Real.log Kx + Real.log 2) ^ 6 ≤ ρ)
    (hshort : ∀ k : ↥J × Fin 2, Real.exp Λ * (4 * (Mℓ : ℝ) + 1) ^ ρ <
      #((A.image (jlab hK J a z fun k => (h k : ℤ))).image fun w => w k)) :
    ∃ pd : ↥J × Fin 2 → ℕ, (∀ k : ↥J × Fin 2, (pd k : ℤ) + 1 ≤ h k) ∧
    ∃ V : (i : ↥J) → AddSubgroup (resFld i.1 × resFld i.1),
      (∀ i, ∃ w ∈ V i, w.1 ≠ 0) ∧ (∀ i, ∃ w ∈ V i, w.2 ≠ 0) ∧
    ∃ (A₂ B₂ : Finset ↥J → Finset K) (lam : Finset ↥J → ℝ),
      (∀ I, A₂ I ⊆ A) ∧ (∀ I, B₂ I ⊆ B) ∧
      (∀ I, (#(A \ A₂ I) : ℝ) ≤ θ * #A) ∧ (∀ I, (#(B \ B₂ I) : ℝ) ≤ θ * Kx ^ 4 * #B) ∧
      (∀ I, 0 ≤ lam I) ∧
      (∀ (I : Finset ↥J)
          (hδ : ∀ k : ↥I × Fin 2, (pd (k.1.1, k.2) : ℤ) + 1 ≤ (h (k.1.1, k.2) : ℤ)),
        ∀ x ∈ A₂ I, (#((A₂ I).filter fun x' =>
          childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x) =
            childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x')) : ℝ) ≤
        lam I * #((A₂ I).filter fun x' =>
          parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x)) =
            parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x')))) ∧
      (∀ (I : Finset ↥J)
          (hδ : ∀ k : ↥I × Fin 2, (pd (k.1.1, k.2) : ℤ) + 1 ≤ (h (k.1.1, k.2) : ℤ)),
        ∀ x ∈ B₂ I, (#((B₂ I).filter fun x' =>
          childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x) =
            childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x')) : ℝ) ≤
        lam I * #((B₂ I).filter fun x' =>
          parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x)) =
            parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x')))) ∧
      (∀ I, lam I * ∏ i ∈ I, (Nat.card (V i) : ℝ) ≤
        Mm * (Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ)))) * (Ks ^ 4 * Kx ^ 14) /
          (θ * min (#A : ℝ) #B)) ∧
      (∀ μ : ↥J × Fin 2 → K, (∀ k : ↥J × Fin 2, k.1.1.valuation K (μ k) = 1) →
        ∀ w : (i : ↥J) → resFld i.1, (∀ i : ↥J, redAt i.1 (μ (i, 0)) = w i) →
        (∀ i : ↥J, redAt i.1 (μ (i, 1)) = (w i)⁻¹) →
        (#(A.image (jlab hK J a z fun k => (h k : ℤ)) -
          (A.image (jlab hK J a z fun k => (h k : ℤ))).image
            (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) (fun k => (h k : ℤ)) μ)) : ℝ) ≤
          Ks * #(A.image (jlab hK J a z fun k => (h k : ℤ))) →
        ∀ I, lam I * ∏ i ∈ I, (Nat.card ↥(V i ⊔ (V i).map (twistHom (w i))) : ℝ) ≤
          Mm * (Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ)))) * (Ks ^ 4 * Kx ^ 14) /
            (θ * min (#A : ℝ) #B)) := by
  have hXne : (A.image (jlab hK J a z fun k => (h k : ℤ))).Nonempty := hAne.image _
  have hint' : ∀ w ∈ A.image (jlab hK J a z fun k => (h k : ℤ)), ∀ k : ↥J × Fin 2,
      Vanish (k.1.1.valuation K) 0 (w k) := by
    intro w hw k
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
    exact vanish_jlab (fun k => hint k x hx) k
  have hκ : (#(A.image (jlab hK J a z fun k => (h k : ℤ)) -
      A.image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤
        Real.exp (Real.log Kx) * #(A.image (jlab hK J a z fun k => (h k : ℤ))) := by
    rw [Real.exp_log (by linarith)]
    exact hXX
  obtain ⟨pd, hpd, V, hV1, hV2, hVc, hVt⟩ := exists_dirSpaces hS hJ hMℓ hXne hint' hκ hΛ hρ hshort
  have hA0 : (0 : ℝ) < #A := by exact_mod_cast hAne.card_pos
  have hB0 : (0 : ℝ) < #B := by exact_mod_cast hBne.card_pos
  have hm0 : 0 < min (#A : ℝ) #B := lt_min hA0 hB0
  have hMm : 0 ≤ Mm := by
    obtain ⟨x, hx⟩ := hAne
    exact le_trans (Nat.cast_nonneg _) (hmA x hx)
  have hMF : 0 ≤ Mm * (Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ)))) := by
    have : (0 : ℝ) ≤ #(A.image (jlab hK J a z fun k => (h k : ℤ))) := Nat.cast_nonneg _
    have : 0 ≤ Kx := by linarith
    positivity
  have hKt : Kx ^ 6 ≤ Ks ^ 4 * Kx ^ 14 := by
    have h1 : Kx ^ 6 ≤ Kx ^ 14 := pow_le_pow_right₀ hKx (by norm_num)
    have h2 : 1 ≤ Ks ^ 4 := one_le_pow₀ hKs
    have h3 : 0 ≤ Kx ^ 14 := by positivity
    nlinarith
  refine ⟨pd, hpd, V, hV1, hV2,
    fun I => keepPar A (jlab hK J a z fun k => (h k : ℤ))
      (childHom pd I fun k => hpd (k.1.1, k.2)) (parentHom pd I) θ
      #(((A.image (jlab hK J a z fun k => (h k : ℤ))).image
        (childHom pd I fun k => hpd (k.1.1, k.2))).image (parentHom pd I)),
    fun I => keepPar B (jlab hK J a z fun k => (h k : ℤ))
      (childHom pd I fun k => hpd (k.1.1, k.2)) (parentHom pd I) θ
      #(((A.image (jlab hK J a z fun k => (h k : ℤ))).image
        (childHom pd I fun k => hpd (k.1.1, k.2))).image (parentHom pd I)),
    fun I => Mm * (Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ)))) *
      #(((A.image (jlab hK J a z fun k => (h k : ℤ))).image
        (childHom pd I fun k => hpd (k.1.1, k.2))).image (parentHom pd I)) /
      (θ * min (#A : ℝ) #B * #((A.image (jlab hK J a z fun k => (h k : ℤ))).image
        (childHom pd I fun k => hpd (k.1.1, k.2)))),
    fun I => keepPar_subset, fun I => keepPar_subset,
    fun I => (card_sdiff_keep_le _ _ hθ hAne hXX hXY).1,
    fun I => (card_sdiff_keep_le _ _ hθ hAne hXX hXY).2,
    fun I => by positivity,
    fun I _ => (kept_child_le _ _ hθ (by linarith) hAne hBne hXX hXY hmA hmB).1,
    fun I _ => (kept_child_le _ _ hθ (by linarith) hAne hBne hXX hXY hmA hmB).2, ?_, ?_⟩
  · intro I
    have hD : (0 : ℝ) < #((A.image (jlab hK J a z fun k => (h k : ℤ))).image
        (childHom pd I fun k => hpd (k.1.1, k.2))) := by
      exact_mod_cast (hXne.image _).card_pos
    have h1 := hVc I (fun k => hpd (k.1.1, k.2))
    have h1' : ∏ i ∈ I, (Nat.card (V i) : ℝ) ≤
        #((((A.image (jlab hK J a z fun k => (h k : ℤ)) -
          A.image (jlab hK J a z fun k => (h k : ℤ))) +
          (A.image (jlab hK J a z fun k => (h k : ℤ)) -
          A.image (jlab hK J a z fun k => (h k : ℤ)))).image
            (childHom pd I fun k => hpd (k.1.1, k.2))).filter
              fun w => parentHom pd I w = 0) := by exact_mod_cast h1
    have h2 := card_par_mul_children_dsum_le (childHom pd I fun k => hpd (k.1.1, k.2))
      (parentHom pd I) hXne hXX
    have hlam0 : 0 ≤ Mm * (Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ)))) *
        #(((A.image (jlab hK J a z fun k => (h k : ℤ))).image
          (childHom pd I fun k => hpd (k.1.1, k.2))).image (parentHom pd I)) /
        (θ * min (#A : ℝ) #B * #((A.image (jlab hK J a z fun k => (h k : ℤ))).image
          (childHom pd I fun k => hpd (k.1.1, k.2)))) := by positivity
    calc _ ≤ Mm * (Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ)))) *
          #(((A.image (jlab hK J a z fun k => (h k : ℤ))).image
            (childHom pd I fun k => hpd (k.1.1, k.2))).image (parentHom pd I)) /
          (θ * min (#A : ℝ) #B * #((A.image (jlab hK J a z fun k => (h k : ℤ))).image
            (childHom pd I fun k => hpd (k.1.1, k.2)))) *
          #((((A.image (jlab hK J a z fun k => (h k : ℤ)) -
            A.image (jlab hK J a z fun k => (h k : ℤ))) +
            (A.image (jlab hK J a z fun k => (h k : ℤ)) -
            A.image (jlab hK J a z fun k => (h k : ℤ)))).image
              (childHom pd I fun k => hpd (k.1.1, k.2))).filter
                fun w => parentHom pd I w = 0) := mul_le_mul_of_nonneg_left h1' hlam0
      _ ≤ Mm * (Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ)))) * Kx ^ 6 /
          (θ * min (#A : ℝ) #B) := lam_mul_le hMF hθ hm0 hD h2
      _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hKt hMF
  · intro μ hμ w hw0 hw1 hs I
    have hD : (0 : ℝ) < #((A.image (jlab hK J a z fun k => (h k : ℤ))).image
        (childHom pd I fun k => hpd (k.1.1, k.2))) := by
      exact_mod_cast (hXne.image _).card_pos
    have h1 := hVt I (fun k => hpd (k.1.1, k.2)) hμ hw0 hw1
    have h1' : ∏ i ∈ I, (Nat.card ↥(V i ⊔ (V i).map (twistHom (w i))) : ℝ) ≤
        #(((((A.image (jlab hK J a z fun k => (h k : ℤ)) -
          A.image (jlab hK J a z fun k => (h k : ℤ))) +
          (A.image (jlab hK J a z fun k => (h k : ℤ)) -
          A.image (jlab hK J a z fun k => (h k : ℤ)))) +
          ((A.image (jlab hK J a z fun k => (h k : ℤ)) -
          A.image (jlab hK J a z fun k => (h k : ℤ))) +
          (A.image (jlab hK J a z fun k => (h k : ℤ)) -
          A.image (jlab hK J a z fun k => (h k : ℤ)))).image
            (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) (fun k => (h k : ℤ)) μ)).image
              (childHom pd I fun k => hpd (k.1.1, k.2))).filter
                fun x => parentHom pd I x = 0) := by exact_mod_cast h1
    have h2 := card_par_mul_children_twist_le (childHom pd I fun k => hpd (k.1.1, k.2))
      (parentHom pd I) (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) (fun k => (h k : ℤ)) μ)
      hXne hXX hs
    have hlam0 : 0 ≤ Mm * (Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ)))) *
        #(((A.image (jlab hK J a z fun k => (h k : ℤ))).image
          (childHom pd I fun k => hpd (k.1.1, k.2))).image (parentHom pd I)) /
        (θ * min (#A : ℝ) #B * #((A.image (jlab hK J a z fun k => (h k : ℤ))).image
          (childHom pd I fun k => hpd (k.1.1, k.2)))) := by positivity
    exact (mul_le_mul_of_nonneg_left h1' hlam0).trans (lam_mul_le hMF hθ hm0 hD h2)

end Rect

end ArithmeticRigidity.AssertionB
