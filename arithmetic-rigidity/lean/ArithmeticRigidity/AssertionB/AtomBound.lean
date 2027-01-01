/-
The atom bound (12.4) of Section 12.2 of Price's manuscript (Hexagon 2612.03581v1), for the family
of comparisons of Section 11.5 between two rectangles.

"Fix `m₀` in an atom. [...] Partition `M` into atoms by the first residues of the multipliers at
`I`. [...] For an atom `𝒜` the count (12.3) with the children of (12.2) gives
`|𝒜| ≤ S^{O_C(1)} |M| / √(∏_{i ∈ I} |V_i|)`, and the same with `V_i + s_iV_i` in place of `V_i`,
`s` the multiplier of any `m₀ ∈ 𝒜`. Lemma 5.2 then gives
`|𝒜| ≤ 4^b S^{O_C(1)} |M| / ∏_{i ∈ I} p_i` (12.4)." (Sections 12.2 and 12.3)

THIS FILE (Claude).
* `mres`: the first residue at the first coordinate of the ratio of the multipliers of a
  comparison and of the reference comparison `q₀`; `motSlope_mul`: the product of the multipliers
  at the two coordinates of a place does not depend on the comparison (`u ū = 1`);
  `redAt_inv_of_val_eq_one`, `redAt_div_of_val_eq_one`, `mres_ne_zero`.
* `val_motSlope_sub_lt`: two comparisons in one atom have multipliers with the same first residues
  at both coordinates of every place of the sublist.
* `child_frac_le`, `sqrt_atom_le`: the child fraction of a side with light parents omitted, and the
  arithmetic that turns (12.3) into `K|M|/√(∏|V_i|)`.
* `card_watom_le`: **(12.3) for one atom**; `watoms_le`: **(12.4)**: every atom of every sublist
  `I` has at most `2 · 4^{|J|} K² |M| / ∏_{i ∈ I} p_i` comparisons, by Lemma 5.2
  (`atom_bound`).
-/
import ArithmeticRigidity.AssertionB.AtomCounts
import ArithmeticRigidity.AssertionB.SandersDirections

open Finset NumberField IsDedekindDomain
open scoped WithZero Pointwise

namespace ArithmeticRigidity.AssertionB

section Numbers

variable {α G H H' : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup H] [DecidableEq H]
  [AddCommGroup H'] [DecidableEq H']

/-- **The child fraction of a side with light parents omitted** (Section 12.2, with the fiber
bound of (11.6)): `|child| ≤ (M F N_p/(θ |A| D)) |parent|`. -/
theorem child_frac_le {A : Finset α} {ℓ : α → G} {πc : G →+ H} {πp : H →+ H'} {θ Np M D F : ℝ}
    (hθ : 0 < θ) (hA : (0 : ℝ) < #A) (hD : 0 < D)
    (hmass : ∀ x ∈ A, (#(A.filter fun x' => ℓ x' = ℓ x) : ℝ) ≤ M)
    (hfib : ∀ t : H, (#((A.image ℓ).filter fun w => πc w = t) : ℝ) * D ≤ F)
    {x : α} (hx : x ∈ keepPar A ℓ πc πp θ Np) :
    (#((keepPar A ℓ πc πp θ Np).filter fun x' => πc (ℓ x) = πc (ℓ x')) : ℝ) ≤
      M * F * Np / (θ * #A * D) *
        #((keepPar A ℓ πc πp θ Np).filter fun x' => πp (πc (ℓ x)) = πp (πc (ℓ x'))) := by
  have key := card_child_mul_le hθ.le hD.le hmass hfib hx
  have hpos : 0 < θ * #A * D := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  exact key

/-- **From (12.3) to the atom bound**: if `λ W ≤ c` and `1 ≤ W ≤ K₀^{1/2}`, then
`L√λ + K₀^{−1/4} ≤ (L√c + 1)/√W`. -/
theorem sqrt_atom_le {L lam c W K₀ : ℝ} (hL : 0 ≤ L) (hW : 1 ≤ W) (hlam0 : 0 ≤ lam)
    (hlam : lam * W ≤ c) (hK₀ : 0 < K₀) (hWK : W ≤ K₀ ^ (1 / 2 : ℝ)) :
    L * Real.sqrt lam + K₀ ^ (-(1 / 4 : ℝ)) ≤ (L * Real.sqrt c + 1) / Real.sqrt W := by
  have hW0 : 0 < W := by linarith
  have hsW : 0 < Real.sqrt W := Real.sqrt_pos.2 hW0
  have h1 : Real.sqrt lam * Real.sqrt W ≤ Real.sqrt c := by
    rw [← Real.sqrt_mul hlam0]
    exact Real.sqrt_le_sqrt hlam
  have h2 : K₀ ^ (-(1 / 4 : ℝ)) * Real.sqrt W ≤ 1 := by
    have e : K₀ ^ (-(1 / 4 : ℝ)) = (Real.sqrt (K₀ ^ (1 / 2 : ℝ)))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hK₀.le, Real.rpow_neg hK₀.le]
      norm_num
    rw [e]
    have h3 : Real.sqrt W ≤ Real.sqrt (K₀ ^ (1 / 2 : ℝ)) := Real.sqrt_le_sqrt hWK
    have h4 : 0 < Real.sqrt (K₀ ^ (1 / 2 : ℝ)) := lt_of_lt_of_le hsW h3
    rw [inv_mul_le_iff₀ h4, mul_one]
    exact h3
  rw [le_div_iff₀ hsW]
  have h5 : (L * Real.sqrt lam + K₀ ^ (-(1 / 4 : ℝ))) * Real.sqrt W =
      L * (Real.sqrt lam * Real.sqrt W) + K₀ ^ (-(1 / 4 : ℝ)) * Real.sqrt W := by ring
  rw [h5]
  have h6 : L * (Real.sqrt lam * Real.sqrt W) ≤ L * Real.sqrt c := mul_le_mul_of_nonneg_left h1 hL
  linarith

end Numbers

section Residues

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- `1` reduces to `1`. -/
theorem redAt_one (𝔭 : HeightOneSpectrum (𝓞 K)) : redAt 𝔭 1 = 1 := by
  rw [redAt_of_le (by rw [Valuation.map_one])]
  exact map_one _

/-- The residue of the inverse of a unit. -/
theorem redAt_inv_of_val_eq_one {𝔭 : HeightOneSpectrum (𝓞 K)} {u : K}
    (hu : 𝔭.valuation K u = 1) : redAt 𝔭 u⁻¹ = (redAt 𝔭 u)⁻¹ := by
  have hu0 : u ≠ 0 := by
    intro e
    rw [e, Valuation.map_zero] at hu
    exact zero_ne_one hu
  have h1 : 𝔭.valuation K u⁻¹ = 1 := by rw [map_inv₀, hu, inv_one]
  have h2 := redAt_mul h1.le hu.le
  rw [inv_mul_cancel₀ hu0, redAt_one] at h2
  exact eq_inv_of_mul_eq_one_left h2.symm

/-- The residue of a ratio of units. -/
theorem redAt_div_of_val_eq_one {𝔭 : HeightOneSpectrum (𝓞 K)} {u u' : K}
    (hu : 𝔭.valuation K u = 1) (hu' : 𝔭.valuation K u' = 1) :
    redAt 𝔭 (u / u') = redAt 𝔭 u / redAt 𝔭 u' := by
  have h1 : 𝔭.valuation K u'⁻¹ = 1 := by rw [map_inv₀, hu', inv_one]
  rw [div_eq_mul_inv, redAt_mul hu.le h1.le, redAt_inv_of_val_eq_one hu', div_eq_mul_inv]

end Residues

section Pair

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {J : Finset (HeightOneSpectrum (𝓞 K))} {a a' z : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
  {h pd : ↥J × Fin 2 → ℕ}

/-- **The first residue of the multiplier of a comparison** at the first coordinate of a place,
relative to the reference comparison `q₀` (Section 12.2: "the first residues of the
multipliers"). -/
noncomputable def mres (hK : ConjStable K) (a a' : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (q₀ q : (K × K) × (K × K)) (i : ↥J) : resFld i.1 :=
  redAt i.1 (motSlope hK a a' (motK q) (i, 0) / motSlope hK a a' (motK q₀) (i, 0))

omit [NumberField K] in
/-- **The product of the multipliers at the two coordinates of a place does not depend on the
comparison**: `σ₀(u) a₀/a'₀ · σ₁(u) a₁/a'₁ = a₀a₁/(a'₀a'₁)`, since `u ū = 1`. -/
theorem motSlope_mul {q : (K × K) × (K × K)} (hne : q.1.1 ≠ q.1.2)
    (hd : ‖(q.1.1 : ℂ) - q.1.2‖ = ‖(q.2.1 : ℂ) - q.2.2‖) (i : ↥J) :
    motSlope hK a a' (motK q) (i, 0) * motSlope hK a a' (motK q) (i, 1) =
      a i.1 0 * a i.1 1 / (a' i.1 0 * a' i.1 1) := by
  have hu := mul_conj_eq_one (hK := hK) (norm_motK hne hd)
  simp only [motSlope, coordHom_zero, coordHom_one, RingHom.id_apply]
  calc (motK q).1 * a i.1 0 / a' i.1 0 * (conjRing K hK (motK q).1 * a i.1 1 / a' i.1 1) =
      ((motK q).1 * conjRing K hK (motK q).1) * (a i.1 0 * a i.1 1) / (a' i.1 0 * a' i.1 1) := by
        ring
    _ = a i.1 0 * a i.1 1 / (a' i.1 0 * a' i.1 1) := by rw [hu, one_mul]

/-- The first residue of a multiplier ratio is nonzero. -/
theorem mres_ne_zero {q₀ q : (K × K) × (K × K)} {i : ↥J}
    (hu : i.1.valuation K (motSlope hK a a' (motK q) (i, 0)) = 1)
    (hu₀ : i.1.valuation K (motSlope hK a a' (motK q₀) (i, 0)) = 1) :
    mres hK a a' q₀ q i ≠ 0 := by
  unfold mres
  refine redAt_ne_zero ?_
  rw [map_div₀, hu, hu₀, div_one]

/-- **Comparisons of one atom have multipliers with the same first residues** at both coordinates
of a place (Section 12.2; at the second coordinate through the constant product
`motSlope_mul`). -/
theorem val_motSlope_sub_lt {q₀ q q' : (K × K) × (K × K)} (i : ↥J)
    (hu₀ : i.1.valuation K (motSlope hK a a' (motK q₀) (i, 0)) = 1)
    (hu : ∀ c : Fin 2, i.1.valuation K (motSlope hK a a' (motK q) (i, c)) = 1)
    (hu' : ∀ c : Fin 2, i.1.valuation K (motSlope hK a a' (motK q') (i, c)) = 1)
    (hprod : motSlope hK a a' (motK q) (i, 0) * motSlope hK a a' (motK q) (i, 1) =
      motSlope hK a a' (motK q') (i, 0) * motSlope hK a a' (motK q') (i, 1))
    (he : mres hK a a' q₀ q i = mres hK a a' q₀ q' i) (c : Fin 2) :
    i.1.valuation K (motSlope hK a a' (motK q) (i, c) - motSlope hK a a' (motK q') (i, c)) < 1 := by
  have hne : ∀ {y : K}, i.1.valuation K y = 1 → y ≠ 0 := fun hy e => by
    rw [e, Valuation.map_zero] at hy
    exact zero_ne_one hy
  obtain ⟨μ0, hμ0⟩ : ∃ μ0, μ0 = motSlope hK a a' (motK q) (i, 0) := ⟨_, rfl⟩
  obtain ⟨μ1, hμ1⟩ : ∃ μ1, μ1 = motSlope hK a a' (motK q) (i, 1) := ⟨_, rfl⟩
  obtain ⟨ν0, hν0⟩ : ∃ ν0, ν0 = motSlope hK a a' (motK q') (i, 0) := ⟨_, rfl⟩
  obtain ⟨ν1, hν1⟩ : ∃ ν1, ν1 = motSlope hK a a' (motK q') (i, 1) := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω, ω = motSlope hK a a' (motK q₀) (i, 0) := ⟨_, rfl⟩
  have hu0 := hu 0
  have hu1 := hu 1
  have hu'0 := hu' 0
  have hu'1 := hu' 1
  rw [← hμ0] at hu0
  rw [← hμ1] at hu1
  rw [← hν0] at hu'0
  rw [← hν1] at hu'1
  rw [← hω] at hu₀
  rw [← hμ0, ← hμ1, ← hν0, ← hν1] at hprod
  unfold mres at he
  rw [← hμ0, ← hν0, ← hω] at he
  have h0 : i.1.valuation K (μ0 - ν0) < 1 := by
    have hq1 : i.1.valuation K (μ0 / ω) = 1 := by rw [map_div₀, hu0, hu₀, div_one]
    have hq2 : i.1.valuation K (ν0 / ω) = 1 := by rw [map_div₀, hu'0, hu₀, div_one]
    have hr := (redAt_eq_redAt_iff hq1.le hq2.le).1 he
    have e : μ0 - ν0 = ω * (μ0 / ω - ν0 / ω) := by
      field_simp [hne hu₀]
    rw [e, Valuation.map_mul, hu₀, one_mul]
    exact hr
  fin_cases c
  · show i.1.valuation K (motSlope hK a a' (motK q) (i, 0) -
      motSlope hK a a' (motK q') (i, 0)) < 1
    rw [← hμ0, ← hν0]
    exact h0
  · show i.1.valuation K (motSlope hK a a' (motK q) (i, 1) -
      motSlope hK a a' (motK q') (i, 1)) < 1
    rw [← hμ1, ← hν1]
    have hden : μ0 * μ1 ≠ 0 := mul_ne_zero (hne hu0) (hne hu1)
    have e : μ1 - ν1 = μ1 * ν1 * (ν0 - μ0) / (μ0 * μ1) := by
      rw [eq_div_iff hden]
      linear_combination μ1 * hprod
    rw [e, map_div₀, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul]
    simp only [hu0, hu1, hu'1, one_mul, mul_one, div_one]
    rw [Valuation.map_sub_swap]
    exact h0

open scoped Classical in
/-- **(12.3) for one atom** (Section 12.2: "For an atom the count (12.3) [...] applies"): the
comparisons of `M` whose multipliers have prescribed first residues at the places of `I` number at
most `C n³(L√λ + K₀^{−1/4})`, when every child holds at most `λ` of its parent on the kept sides
`A₂ ⊆ A`, `B₂ ⊆ B` of the source rectangle. -/
theorem card_watom_le (hJne : J.Nonempty) (I : Finset ↥J)
    (hδ : ∀ k : ↥I × Fin 2, (pd (k.1.1, k.2) : ℤ) + 1 ≤ (h (k.1.1, k.2) : ℤ))
    (ha : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0) (ha' : ∀ k : ↥J × Fin 2, a' k.1.1 k.2 ≠ 0)
    {P A B A' B' A₂ B₂ : Finset K}
    (hx : ∀ k : ↥J × Fin 2, ∀ x ∈ A, ∀ y ∈ B,
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a k.1.1 k.2))
    (hx' : ∀ k : ↥J × Fin 2, ∀ x ∈ A', ∀ y ∈ B',
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a' k.1.1 k.2))
    (hA₂ : A₂ ⊆ P) (hB₂ : B₂ ⊆ P) {lam K₀ : ℝ} (hlam : 0 ≤ lam)
    (hnA : (#(A₂.image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤ K₀ ^ (1 / 10 : ℝ))
    (hnB : (#(B₂.image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤ K₀ ^ (1 / 10 : ℝ))
    (hLK : Real.log (2 * #P) ≤ K₀ ^ (1 / 100 : ℝ)) (hCK : atomConst ≤ K₀)
    (hchA : ∀ x ∈ A₂, (#(A₂.filter fun x' =>
        childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x) =
          childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x')) : ℝ) ≤
      lam * #(A₂.filter fun x' =>
        parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x)) =
          parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x'))))
    (hchB : ∀ x ∈ B₂, (#(B₂.filter fun x' =>
        childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x) =
          childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x')) : ℝ) ≤
      lam * #(B₂.filter fun x' =>
        parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x)) =
          parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x'))))
    {M : Finset ((K × K) × (K × K))} (hM : M ⊆ cmpBetween (A ×ˢ B) (A' ×ˢ B'))
    (hM₂ : ∀ q ∈ M, q.1.1 ∈ A₂ ∧ q.1.2 ∈ B₂) (hMP : ∀ q ∈ M, q.2.1 ∈ P ∧ q.2.2 ∈ P)
    (hmid : ∀ q ∈ M, MidRange P K₀ (motK q))
    {q₀ : (K × K) × (K × K)} (hq₀ : q₀ ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B'))
    (v : (i : ↥J) → resFld i.1) :
    (#(M.filter fun m => restrTo I (mres hK a a' q₀ m) = restrTo I v) : ℝ) ≤
      atomConst * #P ^ 3 * (Real.log (2 * #P) * Real.sqrt lam + K₀ ^ (-(1 / 4 : ℝ))) := by
  have hunit : ∀ q ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B'), ∀ i : ↥J, ∀ c : Fin 2,
      i.1.valuation K (motSlope hK a a' (motK q) (i, c)) = 1 := fun q hq i c =>
    (val_motK_unit (ha (i, c)) (ha' (i, c)) (hx (i, c)) (hx' (i, c)) hq).1
  have hne : ∀ q ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B'), q.1.1 ≠ q.1.2 := by
    obtain ⟨𝔭₀, h𝔭₀⟩ := hJne
    intro q hq e
    obtain ⟨h1, -, -⟩ := mem_cmpBetween.1 hq
    obtain ⟨hxA, hyB⟩ := mem_product.1 h1
    have h2 := hx (⟨𝔭₀, h𝔭₀⟩, 0) _ hxA _ hyB
    rw [e, sub_self, Valuation.map_zero] at h2
    exact ha (⟨𝔭₀, h𝔭₀⟩, 0) ((Valuation.zero_iff _).1 h2.symm)
  set 𝒜 := M.filter fun m => restrTo I (mres hK a a' q₀ m) = restrTo I v with h𝒜def
  have h𝒜M : 𝒜 ⊆ M := filter_subset _ _
  have h𝒜 : 𝒜 ⊆ cmpBetween (A₂ ×ˢ B₂) (P ×ˢ P) := by
    intro q hq
    have hqM := h𝒜M hq
    obtain ⟨-, -, hd⟩ := mem_cmpBetween.1 (hM hqM)
    exact mem_cmpBetween.2 ⟨mem_product.2 (hM₂ q hqM), mem_product.2 (hMP q hqM), hd⟩
  have hres : ∀ q ∈ 𝒜, ∀ i ∈ I, mres hK a a' q₀ q i = v i := by
    intro q hq i hi
    have h1 := congrFun (mem_filter.1 hq).2 i
    simp only [restrTo_apply, hi, ↓reduceIte] at h1
    exact h1
  refine card_atom_le I hδ ha ha' hA₂ hB₂ hlam hnA hnB hLK hCK hchA hchB 𝒜 h𝒜
    (fun q hq => hne q (hM (h𝒜M hq))) (fun q hq => hmid q (h𝒜M hq))
    (fun q hq k => hunit q (hM (h𝒜M hq)) k.1.1 k.2) ?_
  intro q hq q' hq' k
  have hqc := hM (h𝒜M hq)
  have hq'c := hM (h𝒜M hq')
  obtain ⟨-, -, hd⟩ := mem_cmpBetween.1 hqc
  obtain ⟨-, -, hd'⟩ := mem_cmpBetween.1 hq'c
  refine val_motSlope_sub_lt k.1.1 (hunit q₀ hq₀ k.1.1 0) (hunit q hqc k.1.1)
    (hunit q' hq'c k.1.1) ?_ ?_ k.2
  · rw [motSlope_mul (hne q hqc) hd, motSlope_mul (hne q' hq'c) hd']
  · rw [hres q hq k.1.1 k.1.2, hres q' hq' k.1.1 k.1.2]

/-- Subgroups of `F_i × F_i` over a sublist: at least `1` and at most `∏_{i ∈ J} |F_i|²` in all. -/
theorem prod_card_subgroup_le (W : (i : ↥J) → AddSubgroup (resFld i.1 × resFld i.1))
    (I : Finset ↥J) :
    1 ≤ ∏ i ∈ I, (Nat.card (W i) : ℝ) ∧
      ∏ i ∈ I, (Nat.card (W i) : ℝ) ≤ ∏ i : ↥J, (Nat.card (resFld i.1) : ℝ) ^ 2 := by
  have h1 : ∀ i, 1 ≤ Nat.card (W i) := fun i => Nat.card_pos
  have h2 : ∏ i ∈ I, Nat.card (W i) ≤ ∏ i : ↥J, Nat.card (resFld i.1) ^ 2 := by
    calc ∏ i ∈ I, Nat.card (W i) ≤ ∏ i ∈ I, Nat.card (resFld i.1) ^ 2 := by
          refine prod_le_prod fun i _ => ?_
          calc Nat.card (W i) ≤ Nat.card (resFld i.1 × resFld i.1) :=
                Nat.card_le_card_of_injective (fun x : W i => (x : resFld i.1 × resFld i.1))
                  Subtype.coe_injective
            _ = Nat.card (resFld i.1) ^ 2 := by rw [Nat.card_prod, sq]
      _ ≤ ∏ i : ↥J, Nat.card (resFld i.1) ^ 2 :=
          prod_le_prod_of_subset_of_one_le (subset_univ I) fun i _ _ =>
            Nat.one_le_pow _ _ Nat.card_pos
  constructor
  · have h3 : 1 ≤ ∏ i ∈ I, Nat.card (W i) := one_le_prod fun i _ => h1 i
    exact_mod_cast h3
  · exact_mod_cast h2

open scoped Classical in
/-- **The atom bound (12.4)** (Section 12.2: "Lemma 5.2 then gives
`|𝒜| ≤ 4^b S^{O_C(1)} |M| / ∏_{i ∈ I} p_i`"): from (12.3) on the kept sides for every sublist, with
child fractions `λ_I` at most `c/∏|V_i|` and `c/∏|V_i + s_iV_i|` for the multiplier `s` of every
comparison of `M`, every atom of every sublist `I` has at most
`2 · 4^{|J|} K² |M| / ∏_{i ∈ I} p_i` comparisons, `K = C Q (L√c + 1)` when `n³ ≤ Q|M|`. -/
theorem watoms_le (hJne : J.Nonempty) (hpd : ∀ k : ↥J × Fin 2, (pd k : ℤ) + 1 ≤ h k)
    (ha : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0) (ha' : ∀ k : ↥J × Fin 2, a' k.1.1 k.2 ≠ 0)
    {P A B A' B' : Finset K}
    (hx : ∀ k : ↥J × Fin 2, ∀ x ∈ A, ∀ y ∈ B,
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a k.1.1 k.2))
    (hx' : ∀ k : ↥J × Fin 2, ∀ x ∈ A', ∀ y ∈ B',
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a' k.1.1 k.2))
    (A₂ B₂ : Finset ↥J → Finset K) (hA₂ : ∀ I, A₂ I ⊆ P) (hB₂ : ∀ I, B₂ I ⊆ P)
    {lam : Finset ↥J → ℝ} {K₀ c Q : ℝ} (hlam0 : ∀ I, 0 ≤ lam I)
    (hnA : ∀ I, (#((A₂ I).image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤ K₀ ^ (1 / 10 : ℝ))
    (hnB : ∀ I, (#((B₂ I).image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤ K₀ ^ (1 / 10 : ℝ))
    (hLK : Real.log (2 * #P) ≤ K₀ ^ (1 / 100 : ℝ)) (hCK : atomConst ≤ K₀)
    (hchA : ∀ I, ∀ x ∈ A₂ I, (#((A₂ I).filter fun x' =>
        childHom pd I (fun k => hpd (k.1.1, k.2)) (jlab hK J a z (fun k => (h k : ℤ)) x) =
          childHom pd I (fun k => hpd (k.1.1, k.2)) (jlab hK J a z (fun k => (h k : ℤ)) x')) :
            ℝ) ≤
      lam I * #((A₂ I).filter fun x' =>
        parentHom pd I (childHom pd I (fun k => hpd (k.1.1, k.2))
          (jlab hK J a z (fun k => (h k : ℤ)) x)) =
        parentHom pd I (childHom pd I (fun k => hpd (k.1.1, k.2))
          (jlab hK J a z (fun k => (h k : ℤ)) x'))))
    (hchB : ∀ I, ∀ x ∈ B₂ I, (#((B₂ I).filter fun x' =>
        childHom pd I (fun k => hpd (k.1.1, k.2)) (jlab hK J a z (fun k => (h k : ℤ)) x) =
          childHom pd I (fun k => hpd (k.1.1, k.2)) (jlab hK J a z (fun k => (h k : ℤ)) x')) :
            ℝ) ≤
      lam I * #((B₂ I).filter fun x' =>
        parentHom pd I (childHom pd I (fun k => hpd (k.1.1, k.2))
          (jlab hK J a z (fun k => (h k : ℤ)) x)) =
        parentHom pd I (childHom pd I (fun k => hpd (k.1.1, k.2))
          (jlab hK J a z (fun k => (h k : ℤ)) x'))))
    {M : Finset ((K × K) × (K × K))} (hMne : M.Nonempty)
    (hM : M ⊆ cmpBetween (A ×ˢ B) (A' ×ˢ B'))
    (hM₂ : ∀ I, ∀ q ∈ M, q.1.1 ∈ A₂ I ∧ q.1.2 ∈ B₂ I) (hMP : ∀ q ∈ M, q.2.1 ∈ P ∧ q.2.2 ∈ P)
    (hmid : ∀ q ∈ M, MidRange P K₀ (motK q))
    {q₀ : (K × K) × (K × K)} (hq₀ : q₀ ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B'))
    (V : (i : ↥J) → AddSubgroup (resFld i.1 × resFld i.1)) (hV1 : ∀ i, ∃ w ∈ V i, w.1 ≠ 0)
    (hV2 : ∀ i, ∃ w ∈ V i, w.2 ≠ 0)
    (hlamV : ∀ I, lam I * ∏ i ∈ I, (Nat.card (V i) : ℝ) ≤ c)
    (hlamW : ∀ m₀ ∈ M, ∀ I, lam I *
      ∏ i ∈ I, (Nat.card ↥(V i ⊔ (V i).map (twistHom (mres hK a a' q₀ m₀ i))) : ℝ) ≤ c)
    (hK₀ : 0 < K₀) (hres : ∏ i : ↥J, (Nat.card (resFld i.1) : ℝ) ^ 2 ≤ K₀ ^ (1 / 2 : ℝ))
    (hQ : 0 < Q) (hPM : (#P : ℝ) ^ 3 ≤ Q * #M) (I : Finset ↥J) (v : (i : ↥J) → resFld i.1) :
    (#(M.filter fun m => restrTo I (mres hK a a' q₀ m) = restrTo I v) : ℝ) ≤
      2 * 4 ^ #J * (atomConst * Q * (Real.log (2 * #P) * Real.sqrt c + 1)) ^ 2 * #M /
        ∏ i ∈ I, (resChar i.1.asIdeal : ℝ) := by
  obtain ⟨Kat, hKat⟩ : ∃ Kat, Kat = atomConst * Q * (Real.log (2 * #P) * Real.sqrt c + 1) :=
    ⟨_, rfl⟩
  rw [← hKat]
  have hP1 : (1 : ℝ) ≤ #P := by
    obtain ⟨q, hq⟩ := hMne
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (card_ne_zero_of_mem (hMP q hq).1)
  have hL0 : 0 ≤ Real.log (2 * #P) := Real.log_nonneg (by linarith)
  have hC0 : 0 < atomConst := lt_of_lt_of_le one_pos one_le_atomConst
  have hKatpos : 0 < Kat := by
    rw [hKat]
    have : 0 ≤ Real.log (2 * #P) * Real.sqrt c := mul_nonneg hL0 (Real.sqrt_nonneg _)
    positivity
  have hunit : ∀ q ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B'), ∀ i : ↥J, ∀ c : Fin 2,
      i.1.valuation K (motSlope hK a a' (motK q) (i, c)) = 1 := fun q hq i c =>
    (val_motK_unit (ha (i, c)) (ha' (i, c)) (hx (i, c)) (hx' (i, c)) hq).1
  have hgen : ∀ (W : (i : ↥J) → AddSubgroup (resFld i.1 × resFld i.1)) (I : Finset ↥J),
      lam I * ∏ i ∈ I, (Nat.card (W i) : ℝ) ≤ c → ∀ v : (i : ↥J) → resFld i.1,
      (#(M.filter fun m => restrTo I (mres hK a a' q₀ m) = restrTo I v) : ℝ) ≤
        Kat * #M / Real.sqrt (∏ i ∈ I, (Nat.card (W i) : ℝ)) := by
    intro W I hW v
    obtain ⟨hW1, hW2⟩ := prod_card_subgroup_le W I
    have key := card_watom_le hJne I (fun k => hpd (k.1.1, k.2)) ha ha' hx hx' (hA₂ I) (hB₂ I)
      (hlam0 I) (hnA I) (hnB I) hLK hCK (hchA I) (hchB I) hM (hM₂ I) hMP hmid hq₀ v
    have h2 := sqrt_atom_le hL0 hW1 (hlam0 I) hW hK₀ (hW2.trans hres)
    have h3 : 0 ≤ Real.log (2 * #P) * Real.sqrt (lam I) + K₀ ^ (-(1 / 4 : ℝ)) := by
      have := Real.rpow_nonneg hK₀.le (-(1 / 4 : ℝ))
      have := mul_nonneg hL0 (Real.sqrt_nonneg (lam I))
      linarith
    calc _ ≤ _ := key
      _ ≤ atomConst * (Q * #M) *
          ((Real.log (2 * #P) * Real.sqrt c + 1) / Real.sqrt (∏ i ∈ I, (Nat.card (W i) : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPM hC0.le) h2 h3 (by positivity)
      _ = Kat * #M / Real.sqrt (∏ i ∈ I, (Nat.card (W i) : ℝ)) := by rw [hKat]; ring
  have hfact : ∀ i : ↥J, Fact (resChar i.1.asIdeal).Prime := fun i => ⟨resChar_prime' i.1⟩
  have hchar : ∀ i : ↥J, CharP (resFld i.1) (resChar i.1.asIdeal) := fun i => charP_resFld i.1
  have hw0 : ∀ m ∈ M, ∀ i, mres hK a a' q₀ m i ≠ 0 := fun m hm i =>
    mres_ne_zero (hunit m (hM hm) i 0) (hunit q₀ hq₀ i 0)
  have key := atom_bound hMne (mres hK a a' q₀) hw0 (fun i : ↥J => resChar i.1.asIdeal) V hV1
    hV2 hKatpos (fun I v => hgen V I (hlamV I) v)
    (fun m₀ hm₀ I v => hgen (fun i => V i ⊔ (V i).map (twistHom (mres hK a a' q₀ m₀ i))) I
      (hlamW m₀ hm₀ I) v) I v
  rw [Fintype.card_coe] at key
  exact key

end Pair

end ArithmeticRigidity.AssertionB
