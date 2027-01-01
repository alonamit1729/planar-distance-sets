/-
The long directions of Section 12.1 of Price's manuscript (Hexagon 2612.03581v1) from the
theorem of Sanders, and the projected bounds that (12.2), (12.3) and (12.5) use.

"12.1. Long directions. Use the extraction (11.1). For each source label set `X = X_ρ` take the
progression of (5.3) in its finite additive group, `B = H₀ + {∑_{j=1}^k a_j z_j : a_j ∈ Z,
|a_j| ≤ M_j} ⊆ 2(X − X)`, `X ⊆ A + 2B`. [...] For the joint test let `M` be the product of all
the rational primes in the list. Call a generator long if `M_j ≥ M`. In each scalar coordinate at
least one long generator or element of `H₀` is nonzero. Otherwise its projection has log size at
most `log |A| + k log(5M) = o(H)`, contrary to Section 11. [...] If `N` distinct children at zero
parent occur in `π₊B`, then `|π₊X|/|π₋X| ≥ NS^{−O_C(1)}` (12.2). Indeed add those `N` children to a
single representative per parent in `π₊X` and apply the projected sum bound of §11.5. The same
holds using `B + sB` in place of `B` if `s` is a diagonal unit satisfying
`|X − sX| ≤ S^{O_C(1)}|X|`.
For any selection to be tested, omit on each side of the rectangle parents with mass less than
`S^{−E}/|π₋X|` [...]. By the size comparison of §11.5 this loses `o(1)` of each side even over all
sublists." (Section 12.1)

THIS FILE (Claude).
* `cov_dsum`: `2(X − X) ⊆ {0} + (2X − 2X)`.
* `card_par_mul_children_dsum_le`: **(12.2) for `B ⊆ 2(X − X)`**: the parents of `X` times the
  children with parent zero in `π₊(2(X − X))` are at most `K⁶|π₊X|` when `|X − X| ≤ K|X|`;
  `card_par_mul_children_twist_le`: **the same for `B + sB`**, at most `K_s⁴K¹⁴|π₊X|` when
  `|X − sX| ≤ K_s|X|`.
* `card_par_snd_le`: **the size comparison**: the parents of `Y` are at most `K⁴` times those of
  `X` when `|X − Y| ≤ K|X|`; `card_image_sub_snd_le`, `card_image_sub_self_le`,
  `card_image_sub_twist_le`: the projections of `X − Y`, `X − X`, `X − sX` are at most `K⁵`,
  `K³`, `K_sK⁴` times that of `X` (the projected mixed difference estimates).
* `exists_dirSpaces`: **the directions of one label set from the theorem of Sanders**
  (`SandersAb`): parent depths `pd` below the label depths, spaces `V_i` with both projections
  nonzero, and at least `∏_{i ∈ I} |V_i|` children with parent zero in `π₊(2(X − X))` and
  `∏_{i ∈ I} |V_i + s_iV_i|` in `π₊(2(X − X) + s·2(X − X))`, for every sublist `I`, when no
  coordinate of `X` has few values.
-/
import ArithmeticRigidity.AssertionB.LightParents

open Finset NumberField IsDedekindDomain
open scoped WithZero Pointwise

namespace ArithmeticRigidity.AssertionB

section Bounds

variable {G H H' : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup H] [DecidableEq H]
  [AddCommGroup H'] [DecidableEq H']

/-- Images of differences under an additive map. -/
theorem image_sub_addHom (f : G →+ G) (s t : Finset G) : (s - t).image f = s.image f - t.image f :=
  image_image₂_distrib fun a b => map_sub f a b

/-- `#({0} − F) = #F`. -/
theorem card_zero_sub_finset (F : Finset G) : #(({0} : Finset G) - F) = #F := by
  rw [singleton_zero, zero_sub, card_neg]

/-- `2(X − X)` is covered: `(X − X) + (X − X) ⊆ {0} + (2X − 2X)`. -/
theorem cov_dsum (X : Finset G) : (X - X) + (X - X) ⊆ {0} + (2 • X - 2 • X) := by
  intro w hw
  obtain ⟨u, hu, u', hu', rfl⟩ := mem_add.1 hw
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.1 hu
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_sub.1 hu'
  refine mem_add.2 ⟨0, mem_singleton_self 0, (a + c) - (b + d),
    mem_sub.2 ⟨a + c, ?_, b + d, ?_, rfl⟩, by abel⟩
  · rw [two_nsmul]
    exact add_mem_add ha hc
  · rw [two_nsmul]
    exact add_mem_add hb hd

theorem card_singleton_add_three :
    #(({0} : Finset G) + {0} + {0}) = 1 := by
  rw [singleton_add_singleton, singleton_add_singleton, card_singleton]

/-- **(12.2) for `B ⊆ 2(X − X)`** (Section 12.1: "If `N` distinct children at zero parent occur
in `π₊B`, then `|π₊X|/|π₋X| ≥ NS^{−O_C(1)}`"): the parents of `X` times the children with parent
zero in `π₊(2(X − X))` are at most `K⁶|π₊X|`. -/
theorem card_par_mul_children_dsum_le (πc : G →+ H) (πp : H →+ H') {X : Finset G}
    (hX : X.Nonempty) {Kx : ℝ} (hK : (#(X - X) : ℝ) ≤ Kx * #X) :
    (#((X.image πc).image πp) : ℝ) *
        #((((X - X) + (X - X)).image πc).filter fun c => πp c = 0) ≤
      Kx ^ 6 * #(X.image πc) := by
  have h := cov_add (cov_add (cov_self X) (cov_dsum X)) (cov_self X)
  have key := card_parents_mul_children_le_of_cov πc πp hX hK h
  rw [card_singleton_add_three, Nat.cast_one, one_mul] at key
  calc _ ≤ _ := key
    _ = Kx ^ 6 * #(X.image πc) := by norm_num

/-- **(12.2) for `B + sB`** (Section 12.1: "The same holds using `B + sB` in place of `B` if `s` is
a diagonal unit satisfying `|X − sX| ≤ S^{O_C(1)}|X|`"): at most `K_s⁴K¹⁴|π₊X|`. -/
theorem card_par_mul_children_twist_le (πc : G →+ H) (πp : H →+ H') (s : G →+ G)
    {X : Finset G} (hX : X.Nonempty) {Kx Ks : ℝ} (hK : (#(X - X) : ℝ) ≤ Kx * #X)
    (hs : (#(X - X.image s) : ℝ) ≤ Ks * #X) :
    (#((X.image πc).image πp) : ℝ) *
        #(((((X - X) + (X - X)) + ((X - X) + (X - X)).image s).image πc).filter
          fun c => πp c = 0) ≤
      Ks ^ 4 * Kx ^ 14 * #(X.image πc) := by
  obtain ⟨F, hF, hcov⟩ := exists_cover_of_card_sub_le hX hs
  have hs1 : X.image s ⊆ F + (1 • X - 1 • X) := by rwa [one_nsmul]
  have himg : ((X - X) + (X - X)).image s =
      (X.image s - X.image s) + (X.image s - X.image s) := by
    rw [image_add, image_sub_addHom]
  have hZs := cov_add (cov_sub hs1 hs1) (cov_sub hs1 hs1)
  rw [← himg] at hZs
  have h := cov_add (cov_add (cov_self X) (cov_add (cov_dsum X) hZs)) (cov_self X)
  have key := card_parents_mul_children_le_of_cov πc πp hX hK h
  have hF0 : (0 : ℝ) ≤ #F := Nat.cast_nonneg _
  have hcardF : (#(({0} : Finset G) + ({0} + ((F - F) + (F - F))) + {0}) : ℝ) ≤ Ks ^ 4 := by
    have h1 : #(({0} : Finset G) + ({0} + ((F - F) + (F - F))) + {0}) ≤ #F ^ 4 := by
      simp only [singleton_zero, zero_add, add_zero]
      calc #((F - F) + (F - F)) ≤ #(F - F) * #(F - F) := card_add_le
        _ ≤ (#F * #F) * (#F * #F) := Nat.mul_le_mul card_sub_le card_sub_le
        _ = #F ^ 4 := by ring
    calc (#(({0} : Finset G) + ({0} + ((F - F) + (F - F))) + {0}) : ℝ)
        ≤ (#F : ℝ) ^ 4 := by exact_mod_cast h1
      _ ≤ Ks ^ 4 := pow_le_pow_left₀ hF0 hF 4
  have hK0 : 0 ≤ Kx ^ 14 := by positivity
  calc _ ≤ _ := key
    _ = (#(({0} : Finset G) + ({0} + ((F - F) + (F - F))) + {0}) : ℝ) * Kx ^ 14 *
          #(X.image πc) := by norm_num
    _ ≤ Ks ^ 4 * Kx ^ 14 * #(X.image πc) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcardF hK0)
          (Nat.cast_nonneg _)

theorem card_add_singleton_zero (F : Finset G) : #(F + {0}) = #F := by
  rw [singleton_zero, add_zero]

theorem cov_of_card_sub_le {X Y : Finset G} (hX : X.Nonempty) {Kx : ℝ}
    (hXY : (#(X - Y) : ℝ) ≤ Kx * #X) :
    ∃ F : Finset G, (#F : ℝ) ≤ Kx ∧ Y ⊆ F + (1 • X - 1 • X) := by
  obtain ⟨F, hF, hcov⟩ := exists_cover_of_card_sub_le hX hXY
  exact ⟨F, hF, by rwa [one_nsmul]⟩

theorem card_image_le_of_cov' (π : G →+ H) {X U F : Finset G} (hX : X.Nonempty) {Kx Kf : ℝ}
    (hK : (#(X - X) : ℝ) ≤ Kx * #X) (hF : (#F : ℝ) ≤ Kf) {m n : ℕ}
    (h : U + X ⊆ F + (m • X - n • X)) :
    (#(U.image π) : ℝ) ≤ Kf * Kx ^ (m + n) * #(X.image π) := by
  have key := card_image_le_of_cov π hX hK h
  have hKx : 0 ≤ Kx := by
    have h1 : (0 : ℝ) < #(X - X) := by exact_mod_cast (hX.sub hX).card_pos
    have h2 : (0 : ℝ) < #X := by exact_mod_cast hX.card_pos
    by_contra hneg
    push Not at hneg
    nlinarith
  calc _ ≤ _ := key
    _ ≤ Kf * Kx ^ (m + n) * #(X.image π) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF (pow_nonneg hKx _))
          (Nat.cast_nonneg _)

/-- **The size comparison** (Section 12.1: "By the size comparison of §11.5"): the parents of `Y`
are at most `K⁴` times those of `X` when `|X − X|, |X − Y| ≤ K|X|`. -/
theorem card_par_snd_le (πc : G →+ H) (πp : H →+ H') {X Y : Finset G} (hX : X.Nonempty)
    {Kx : ℝ} (hK : (#(X - X) : ℝ) ≤ Kx * #X) (hXY : (#(X - Y) : ℝ) ≤ Kx * #X) :
    (#((Y.image πc).image πp) : ℝ) ≤ Kx ^ 4 * #((X.image πc).image πp) := by
  obtain ⟨F, hF, hY⟩ := cov_of_card_sub_le hX hXY
  have h := cov_add hY (cov_self X)
  have hF' : (#(F + {0}) : ℝ) ≤ Kx := by
    rw [singleton_zero, add_zero]
    exact hF
  have key := card_image_le_of_cov' (πp.comp πc) hX hK hF' h
  rw [AddMonoidHom.coe_comp, ← image_image, ← image_image] at key
  calc _ ≤ _ := key
    _ = Kx ^ 4 * #((X.image πc).image πp) := by ring

/-- **The projected mixed differences** (Section 12.3: "Each vector of differences has at most
`S^{O_C(1)}r_I` possible values by the projected mixed difference estimate"):
`|π(X − Y)| ≤ K⁵|πX|`. -/
theorem card_image_sub_snd_le (π : G →+ H) {X Y : Finset G} (hX : X.Nonempty) {Kx : ℝ}
    (hK : (#(X - X) : ℝ) ≤ Kx * #X) (hXY : (#(X - Y) : ℝ) ≤ Kx * #X) :
    (#((X - Y).image π) : ℝ) ≤ Kx ^ 5 * #(X.image π) := by
  obtain ⟨F, hF, hY⟩ := cov_of_card_sub_le hX hXY
  have h := cov_add (cov_sub (cov_self X) hY) (cov_self X)
  have hF' : (#(({0} - F) + {0}) : ℝ) ≤ Kx := by
    rw [card_add_singleton_zero, card_zero_sub_finset]
    exact hF
  have key := card_image_le_of_cov' π hX hK hF' h
  calc _ ≤ _ := key
    _ = Kx ^ 5 * #(X.image π) := by ring

/-- `|π(X − X)| ≤ K³|πX|`. -/
theorem card_image_sub_self_le (π : G →+ H) {X : Finset G} (hX : X.Nonempty) {Kx : ℝ}
    (hK : (#(X - X) : ℝ) ≤ Kx * #X) :
    (#((X - X).image π) : ℝ) ≤ Kx ^ 3 * #(X.image π) := by
  have h := cov_add (cov_sub (cov_self X) (cov_self X)) (cov_self X)
  have hF' : (#(({0} - {0}) + {0} : Finset G) : ℝ) ≤ 1 := by
    rw [singleton_sub_singleton, singleton_add_singleton, card_singleton, Nat.cast_one]
  have key := card_image_le_of_cov' π hX hK hF' h
  calc _ ≤ _ := key
    _ = Kx ^ 3 * #(X.image π) := by ring

/-- **The projected twisted differences** (Section 12.3, with (11.7)): `|π(X − sX)| ≤ K_sK⁴|πX|`
when `|X − sX| ≤ K_s|X|`. -/
theorem card_image_sub_twist_le (π : G →+ H) (s : G →+ G) {X : Finset G} (hX : X.Nonempty)
    {Kx Ks : ℝ} (hK : (#(X - X) : ℝ) ≤ Kx * #X) (hs : (#(X - X.image s) : ℝ) ≤ Ks * #X) :
    (#((X - X.image s).image π) : ℝ) ≤ Ks * Kx ^ 4 * #(X.image π) := by
  obtain ⟨F, hF, hsX⟩ := cov_of_card_sub_le hX hs
  have h := cov_add (cov_sub (cov_self X) hsX) (cov_self X)
  have hF' : (#(({0} - F) + {0}) : ℝ) ≤ Ks := by
    rw [card_add_singleton_zero, card_zero_sub_finset]
    exact hF
  have key := card_image_le_of_cov' π hX hK hF' h
  calc _ ≤ _ := key
    _ = Ks * Kx ^ 4 * #(X.image π) := by ring

end Bounds

section Directions

variable {K : IntermediateField ℚ ℂ} [NumberField K] {J : Finset (HeightOneSpectrum (𝓞 K))}
  {h : ↥J × Fin 2 → ℕ}

open scoped Classical in
/-- Elements of `2(X − X)` vanish at depth `0` when those of `X` do. -/
theorem vanish_of_mem_dsum
    {X : Finset ((k : ↥J × Fin 2) → K ⧸ depthSubgroup (k.1.1.valuation K) (h k))}
    (hint : ∀ w ∈ X, ∀ k : ↥J × Fin 2, Vanish (k.1.1.valuation K) 0 (w k))
    {b : (k : ↥J × Fin 2) → K ⧸ depthSubgroup (k.1.1.valuation K) (h k)}
    (hb : b ∈ (X - X) + (X - X)) (k : ↥J × Fin 2) : Vanish (k.1.1.valuation K) 0 (b k) := by
  obtain ⟨u, hu, u', hu', rfl⟩ := mem_add.1 hb
  obtain ⟨a, ha, a', ha', rfl⟩ := mem_sub.1 hu
  obtain ⟨c, hc, c', hc', rfl⟩ := mem_sub.1 hu'
  simp only [Pi.add_apply, sub_eq_add_neg]
  exact ((hint a ha k).add (hint a' ha' k).neg).add ((hint c hc k).add (hint c' hc' k).neg)

theorem one_le_prod_resChar (J : Finset (HeightOneSpectrum (𝓞 K))) :
    1 ≤ ∏ 𝔭 ∈ J, resChar 𝔭.asIdeal :=
  Nat.one_le_iff_ne_zero.2 (prod_pos fun 𝔭 _ => (resChar_prime' 𝔭).pos).ne'

open scoped Classical in
/-- **The directions of one label set from the theorem of Sanders** (Section 12.1: "For each
source label set `X = X_ρ` take the progression of (5.3) in its finite additive group [...] Call a
generator long if `M_j ≥ M`. In each scalar coordinate at least one long generator or element of
`H₀` is nonzero. Otherwise its projection has log size at most `log |A| + k log(5M) = o(H)`,
contrary to Section 11"; Section 12.2: "It is a subspace of a pair of residue fields, with both
projections nonzero. [...] The product of these spaces is attained at zero parents by `B`"):
if `|X − X| ≤ e^κ|X|` and no coordinate of `X` takes few values, there are parent depths `pd`
below the label depths and spaces `V_i` with both projections nonzero, whose products over any
sublist `I` are at most the children with parent zero in `π₊(2(X − X))`, and, with the twisted
spaces, in `π₊(2(X − X) + s·2(X − X))` for every diagonal unit `s` of first residues
`(w_i, w_i⁻¹)`. -/
theorem exists_dirSpaces {CS : ℝ} (hS : SandersAb CS)
    (hJ : Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) ↑J) {Mℓ : ℕ}
    (hM : ∏ 𝔭 ∈ J, resChar 𝔭.asIdeal ≤ Mℓ)
    {X : Finset ((k : ↥J × Fin 2) → K ⧸ depthSubgroup (k.1.1.valuation K) (h k))}
    (hX : X.Nonempty)
    (hint : ∀ w ∈ X, ∀ k : ↥J × Fin 2, Vanish (k.1.1.valuation K) 0 (w k))
    {κ Λ ρ : ℝ} (hκ : (#(X - X) : ℝ) ≤ Real.exp κ * #X)
    (hΛ : Real.log 2 + 5 * κ + CS * (κ + Real.log 2) ^ 6 * Real.log (2 * (κ + Real.log 2)) ≤ Λ)
    (hρ : CS * (κ + Real.log 2) ^ 6 ≤ ρ)
    (hshort : ∀ k : ↥J × Fin 2,
      Real.exp Λ * (4 * (Mℓ : ℝ) + 1) ^ ρ < #(X.image fun w => w k)) :
    ∃ pd : ↥J × Fin 2 → ℕ, (∀ k : ↥J × Fin 2, (pd k : ℤ) + 1 ≤ h k) ∧
      ∃ V : (i : ↥J) → AddSubgroup (resFld i.1 × resFld i.1),
        (∀ i, ∃ v ∈ V i, v.1 ≠ 0) ∧ (∀ i, ∃ v ∈ V i, v.2 ≠ 0) ∧
        (∀ (I : Finset ↥J)
          (hδ : ∀ k : ↥I × Fin 2, (pd (k.1.1, k.2) : ℤ) + 1 ≤ (h (k.1.1, k.2) : ℤ)),
          ∏ i ∈ I, Nat.card (V i) ≤
            #((((X - X) + (X - X)).image (childHom pd I hδ)).filter
              fun w => parentHom pd I w = 0)) ∧
        ∀ (I : Finset ↥J)
          (hδ : ∀ k : ↥I × Fin 2, (pd (k.1.1, k.2) : ℤ) + 1 ≤ (h (k.1.1, k.2) : ℤ))
          {μ : ↥J × Fin 2 → K}, (∀ k : ↥J × Fin 2, k.1.1.valuation K (μ k) = 1) →
          ∀ {w : (i : ↥J) → resFld i.1}, (∀ i : ↥J, redAt i.1 (μ (i, 0)) = w i) →
          (∀ i : ↥J, redAt i.1 (μ (i, 1)) = (w i)⁻¹) →
          ∏ i ∈ I, Nat.card ↥(V i ⊔ (V i).map (twistHom (w i))) ≤
            #(((((X - X) + (X - X)) + ((X - X) + (X - X)).image
              (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) (fun k => (h k : ℤ)) μ)).image
                (childHom pd I hδ)).filter fun x => parentHom pd I x = 0) := by
  obtain ⟨H₀, r, β, M, AS, hH, hsub, -, hcov, hr, hA⟩ := exists_cosetProg_of_doubling hS hX hκ
  have hM1 : 1 ≤ Mℓ := (one_le_prod_resChar J).trans hM
  -- the directions: the subgroup elements and the long generators
  set dir : ↥H₀ ⊕ Fin r → (k : ↥J × Fin 2) → K ⧸ depthSubgroup (k.1.1.valuation K) (h k) :=
    Sum.elim (fun a => a.1) (fun j => if Mℓ ≤ M j then β j else 0) with hdir
  have h0cprog : (0 : (k : ↥J × Fin 2) → K ⧸ depthSubgroup (k.1.1.valuation K) (h k)) ∈
      cprog β M := mem_cprog.2 ⟨0, fun j => by simp, by simp⟩
  have hHmem : ∀ a ∈ H₀, a ∈ H₀ + cprog β M := fun a ha =>
    mem_add.2 ⟨a, ha, 0, h0cprog, add_zero a⟩
  have hβmem : ∀ j, Mℓ ≤ M j → β j ∈ H₀ + cprog β M := by
    intro j hj
    refine mem_add.2 ⟨0, hH.1, β j, mem_cprog.2 ⟨Pi.single j 1, fun i => ?_, ?_⟩, zero_add _⟩
    · by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same, abs_one]
        exact_mod_cast hM1.trans hj
      · simp [Pi.single_eq_of_ne hij]
    · simp [Pi.single_apply]
  have hint' : ∀ z, ∀ k : ↥J × Fin 2, Vanish (k.1.1.valuation K) 0 (dir z k) := by
    intro z k
    rcases z with a | j
    · exact vanish_of_mem_dsum hint (hsub (hHmem a.1 a.2)) k
    · by_cases hj : Mℓ ≤ M j
      · simp only [hdir, Sum.elim_inr, hj, ↓reduceIte]
        exact vanish_of_mem_dsum hint (hsub (hβmem j hj)) k
      · simp only [hdir, Sum.elim_inr, hj, ↓reduceIte, Pi.zero_apply]
        exact vanish_zero 0
  -- in each coordinate some direction is nonzero
  have hnz : ∀ k : ↥J × Fin 2, ∃ z, dir z k ≠ 0 := by
    intro k
    by_contra hcon
    push Not at hcon
    have hπH : ∀ a ∈ H₀, Pi.evalAddMonoidHom
        (fun k : ↥J × Fin 2 => K ⧸ depthSubgroup (k.1.1.valuation K) (h k)) k a = 0 := by
      intro a ha
      have := hcon (Sum.inl ⟨a, ha⟩)
      simpa [hdir] using this
    have hlong : ∀ j, Mℓ ≤ M j → Pi.evalAddMonoidHom
        (fun k : ↥J × Fin 2 => K ⧸ depthSubgroup (k.1.1.valuation K) (h k)) k (β j) = 0 := by
      intro j hj
      have := hcon (Sum.inr j)
      simpa [hdir, hj] using this
    have hle := card_image_le_of_short _ β M Mℓ hπH hlong hcov
    have e : X.image (Pi.evalAddMonoidHom
        (fun k : ↥J × Fin 2 => K ⧸ depthSubgroup (k.1.1.valuation K) (h k)) k) =
        X.image fun w => w k := rfl
    rw [e] at hle
    have h1 : (#(X.image fun w => w k) : ℝ) ≤ #AS * (4 * (Mℓ : ℝ) + 1) ^ r := by
      exact_mod_cast hle
    have h2 : (#AS : ℝ) ≤ Real.exp Λ := by
      rcases Nat.eq_zero_or_pos #AS with h0 | hpos
      · rw [h0, Nat.cast_zero]
        exact (Real.exp_pos _).le
      · have hpos' : (0 : ℝ) < 2 * #AS := by positivity
        have h3 : (2 * #AS : ℝ) ≤ Real.exp Λ := by
          rw [← Real.exp_log hpos']
          exact Real.exp_le_exp.2 (hA.trans hΛ)
        have h4 : (0 : ℝ) ≤ #AS := Nat.cast_nonneg _
        linarith
    have h3 : (4 * (Mℓ : ℝ) + 1) ^ r ≤ (4 * (Mℓ : ℝ) + 1) ^ ρ := by
      rw [← Real.rpow_natCast]
      have h5 : (1 : ℝ) ≤ 4 * (Mℓ : ℝ) + 1 := by
        have : (0 : ℝ) ≤ Mℓ := Nat.cast_nonneg _
        linarith
      exact Real.rpow_le_rpow_of_exponent_le h5 (hr.trans hρ)
    have h4 := hshort k
    have h6 : (#AS : ℝ) * (4 * (Mℓ : ℝ) + 1) ^ r ≤ Real.exp Λ * (4 * (Mℓ : ℝ) + 1) ^ ρ :=
      mul_le_mul h2 h3 (by positivity) (Real.exp_pos _).le
    linarith
  -- the parent depths
  set pd := parentDepth dir with hpd_def
  have hpd : ∀ k : ↥J × Fin 2, (pd k : ℤ) + 1 ≤ h k := by
    intro k
    have : pd k < h k := parentDepth_lt hint' (hnz k)
    omega
  have hvan : ∀ z, ∀ k : ↥J × Fin 2, Vanish (k.1.1.valuation K) (pd k : ℤ) (dir z k) :=
    fun z k => vanish_parentDepth hint' z k
  -- combinations with coefficients below `Mℓ` lie in `2(X − X)`
  have hZ : ∀ N : ↥H₀ ⊕ Fin r → ℤ, (∀ z, 0 ≤ N z ∧ N z < Mℓ) →
      ∑ z, N z • dir z ∈ (X - X) + (X - X) := by
    intro N hN
    apply hsub
    rw [Fintype.sum_sum_type]
    simp only [hdir, Sum.elim_inl, Sum.elim_inr]
    refine mem_add.2 ⟨∑ a : ↥H₀, N (Sum.inl a) • a.1,
      hH.sum_mem univ fun a _ => hH.zsmul_mem a.2 _,
      ∑ j, N (Sum.inr j) • (if Mℓ ≤ M j then β j else 0),
      mem_cprog.2 ⟨fun j => if Mℓ ≤ M j then N (Sum.inr j) else 0, fun j => ?_, ?_⟩, rfl⟩
    · dsimp only
      split_ifs with hj
      · rw [abs_of_nonneg (hN _).1]
        have h1 := (hN (Sum.inr j)).2
        have h2 : (Mℓ : ℤ) ≤ M j := by exact_mod_cast hj
        omega
      · simp
    · refine sum_congr rfl fun j _ => ?_
      by_cases hj : Mℓ ≤ M j <;> simp [hj]
  refine ⟨pd, hpd, dirSpace pd dir, exists_dirSpace_fst_ne_zero hint' hnz,
    exists_dirSpace_snd_ne_zero hint' hnz, fun I hδ => card_children_ge dir hJ hM hZ hvan hpd I hδ,
    fun I hδ μ hμ w hw0 hw1 => card_children_twist_ge dir hJ hM hZ hvan hpd I hδ hμ hw0 hw1⟩

end Directions

end ArithmeticRigidity.AssertionB
