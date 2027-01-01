/-
Section 11.5 of Price's manuscript (Hexagon 2612.03581v1), its second part for one pair of
rectangles: the reference motion `g₀`, the family `M` with (11.7), and the comparability of the
projections at first residues.

"Second, after any further removal of `o(1)` of each retained side, one can choose two rectangles
`ρ, ρ′`, a family `M` of at least `n³LS^{−O_C(1)}` comparisons between these rectangles after the
removals, and a reference in-order motion `g₀` from this rectangle pair. For the in-order motion
`g` of every comparison in `M` we have the middle range and, with `X = X_ρ`,
`|X − G_{g₀}^{−1} G_g X| ≤ S^{O_C(1)}|X|` (11.7). Moreover for any sublist of coordinates the
sizes of the projections of `X_ρ` and `X_ρ′` at first residues are comparable within
`S^{O_C(1)}`. These statements refer to the label sets in (11.1) before the further removals."
"For any surviving `g` the matches from the first side of (11.1) into the other first side of
(11.1) occupy at least `S^{−O_C(1)}|X_ρ|` source labels at their own depths, and at least
`S^{−O_C(1)}|X_ρ′|` target labels at theirs. ... By the fiber bounds used in (11.6), the matches
occupy at least the corresponding `S^{−O_C(1)}` fractions of every projection to first residues.
The two occupied projections have the same size, by the affine unit correspondence. This proves
comparability. Pigeonhole a rectangle pair with `≥ n³LS^{−O_C(1)}` surviving comparisons. For a
uniform such comparison take the set `U_g` of target labels used by the first-match restriction at
source depths. These sets have size at least `r_ρS^{−O_C(1)}`, lie in a fixed set of size at most
`r_ρS^{O_C(1)}` by the target mass restriction, and lie in the respective affine images of `X_ρ`.
For two independent draws the expected intersection size is at least `r_ρS^{−O_C(1)}` by
Cauchy–Schwarz. Since each size is at most `r_ρ`, fix one draw `g₀` for which a fraction
`≥ S^{−O_C(1)}` of the comparisons have intersection with `U_{g₀}` of size at least
`r_ρS^{−O_C(1)}`, enlarging the implicit exponents. Take those comparisons as `M`. Use the
triangle estimate in (5.1) between the two affine images through their intersection, and apply
`G_{g₀}^{−1}` after removing the translations. This proves (11.7)." (Section 11.5)

THIS FILE (Claude). In an abelian group:
* `card_sub_images_mul_le`: **the triangle estimate through a common part**: if `U` lies in the
  images of `X` under `w ↦ Gw + t` and `w ↦ G₀w + t₀`, then `|GX − G₀X| |U| ≤ |X − X|²`;
* `card_sub_image_le_of_comp`: `|X − sX| ≤ |GX − G₀X|` when `G₀ ∘ s = G`, `G₀` injective;
* `card_mul_card_image_le_of_subset`: **the fiber bound**: for `Z ⊆ X` and a projection `π`,
  `|Z| |πX| ≤ |πZ| |X − X|`.
For labels at depths `h` (groups `∏_k K/ϖ^{h k}`):
* `dmul v h μ`: **the diagonal multiplication** `w ↦ (μ_k w_k)_k` (the manuscript's `G_g`);
  `labQ_motion`: a motion acting by `f′(y) = μ f(x) + τ` maps labels by `w ↦ G w + τ`;
  `dmul_dmul`, `dmul_injective`;
* `coarsen v hδ`: the projection from the depths `h` to smaller depths `δ`; `coarsen_labQ`.
For the joint labels `jlab` of two normalized rectangles, with the target read at the source
depths `h`:
* `jlab_motion`: the labels of the image of `x` are `G_g(ℓ x) + τ_g`;
* `card_image_jlab_le_of_rst`: **comparability, one direction**: if the first match of a
  comparison is restricted (`Restricted`, Section 11.4), then for all depths `δ ≤ h`,
  `|ℓ_δ(A)| ≤ 81T^{1344}|ℓ′_δ(A′)|` (at `δ` at first residues on a sublist: the projections of
  `X_ρ`, `X_ρ′` at first residues); the inverse restriction gives the other direction;
* `exists_refMotion`: **the reference motion and (11.7)**: among comparisons whose first match is
  restricted, some `q₀` and at least a fraction `1/(2T^{25})` of them, `M`, satisfy
  `|X − sX| ≤ 13122T^{2689}|X|` with `s = G_{g₀}^{−1}G_g` the diagonal unit `μ_g/μ_{g₀}`.
-/
import ArithmeticRigidity.AssertionB.LabelExtraction
import ArithmeticRigidity.AssertionB.ProjectedSums

open Finset NumberField IsDedekindDomain
open scoped WithZero Pointwise

namespace ArithmeticRigidity.AssertionB

section Abstract

variable {Λ : Type*} [AddCommGroup Λ] [DecidableEq Λ]

/-- **The triangle estimate through a common part** (Section 11.5: "Use the triangle estimate in
(5.1) between the two affine images through their intersection"): if `U` lies in the images of
`X` under `w ↦ Gw + t` and `w ↦ G₀w + t₀`, with `G`, `G₀` additive, then
`|GX − G₀X| |U| ≤ |X − X|²`. -/
theorem card_sub_images_mul_le (G G₀ : Λ →+ Λ) (t t₀ : Λ) (X U : Finset Λ)
    (hU : U ⊆ X.image fun x => G x + t) (hU₀ : U ⊆ X.image fun x => G₀ x + t₀) :
    #(X.image G - X.image G₀) * #U ≤ #(X - X) * #(X - X) := by
  have h := card_sub_mul_le_of_common hU hU₀
  have hAC : #(X.image G - X.image G₀) ≤
      #((X.image fun x => G x + t) - X.image fun x => G₀ x + t₀) := by
    refine card_le_card_of_injOn (fun w => w + (t - t₀)) ?_ ?_
    · intro w hw
      obtain ⟨u, hu, u', hu', rfl⟩ := mem_sub.1 hw
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hu'
      refine mem_sub.2 ⟨G x + t, mem_image_of_mem _ hx, G₀ y + t₀, mem_image_of_mem _ hy, ?_⟩
      show G x + t - (G₀ y + t₀) = G x - G₀ y + (t - t₀)
      abel
    · intro w _ w' _ e
      exact add_right_cancel e
  have hAA : ∀ (F : Λ →+ Λ) (s : Λ), #((X.image fun x => F x + s) - X.image fun x => F x + s) ≤
      #(X - X) := by
    intro F s
    calc #((X.image fun x => F x + s) - X.image fun x => F x + s) ≤ #((X - X).image F) := by
          refine card_le_card fun w hw => ?_
          obtain ⟨u, hu, u', hu', rfl⟩ := mem_sub.1 hw
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
          obtain ⟨y, hy, rfl⟩ := mem_image.1 hu'
          refine mem_image.2 ⟨x - y, sub_mem_sub hx hy, ?_⟩
          rw [map_sub]
          abel
      _ ≤ #(X - X) := card_image_le
  calc #(X.image G - X.image G₀) * #U
      ≤ #((X.image fun x => G x + t) - X.image fun x => G₀ x + t₀) * #U :=
        Nat.mul_le_mul_right _ hAC
    _ ≤ _ := h
    _ ≤ #(X - X) * #(X - X) := Nat.mul_le_mul (hAA G t) (hAA G₀ t₀)

/-- **Removing `G₀`** (Section 11.5: "apply `G_{g₀}^{−1}`"): if `G₀ ∘ s = G` with `G₀`
injective, then `|X − sX| ≤ |GX − G₀X|`. -/
theorem card_sub_image_le_of_comp (G G₀ s : Λ →+ Λ) (hG₀ : Function.Injective G₀)
    (hs : ∀ x, G₀ (s x) = G x) (X : Finset Λ) :
    #(X - X.image s) ≤ #(X.image G - X.image G₀) := by
  refine card_le_card_of_injOn (fun w => -G₀ w) ?_ ?_
  · intro w hw
    obtain ⟨x, hx, u, hu, rfl⟩ := mem_sub.1 hw
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
    refine mem_sub.2 ⟨G y, mem_image_of_mem _ hy, G₀ x, mem_image_of_mem _ hx, ?_⟩
    show G y - G₀ x = -G₀ (x - s y)
    rw [map_sub, hs]
    abel
  · intro w _ w' _ e
    exact hG₀ (neg_injective e)

/-- **The fiber bound** (Section 11.5: "By the fiber bounds used in (11.6), the matches occupy
at least the corresponding `S^{−O_C(1)}` fractions of every projection"): for `Z ⊆ X` and an
additive projection `π`, `|Z| |πX| ≤ |πZ| |X − X|`. -/
theorem card_mul_card_image_le_of_subset {H : Type*} [AddCommGroup H] [DecidableEq H]
    (π : Λ →+ H) {Z X : Finset Λ} (hZ : Z ⊆ X) :
    #Z * #(X.image π) ≤ #(Z.image π) * #(X - X) := by
  rw [card_eq_sum_card_image π Z, sum_mul]
  calc ∑ t ∈ Z.image π, #(Z.filter fun z => π z = t) * #(X.image π)
      ≤ ∑ _t ∈ Z.image π, #(X - X) := by
        refine sum_le_sum fun t _ => ?_
        calc #(Z.filter fun z => π z = t) * #(X.image π)
            ≤ #(X.filter fun x => π x = t) * #(X.image π) :=
              Nat.mul_le_mul_right _ (card_le_card (filter_subset_filter _ hZ))
          _ ≤ #(X - X) := card_fiber_mul_card_image_sub_le π X X t
    _ = #(Z.image π) * #(X - X) := by rw [sum_const, smul_eq_mul]

end Abstract

section Groups

variable {K : Type*} [Field K] {ν : Type*}

/-- **The diagonal multiplication** `w ↦ (μ_k w_k)_k` of the labels at the depths `h` (the
manuscript's `G_g`; `mulDepth` in each coordinate). -/
noncomputable def dmul (v : ν → Valuation K ℤᵐ⁰) (h : ν → ℤ) (μ : ν → K) :
    ((k : ν) → K ⧸ depthSubgroup (v k) (h k)) →+ ((k : ν) → K ⧸ depthSubgroup (v k) (h k)) :=
  AddMonoidHom.pi fun k => (mulDepth (v k) (h k) (μ k)).comp
    (Pi.evalAddMonoidHom (fun k => K ⧸ depthSubgroup (v k) (h k)) k)

variable {v : ν → Valuation K ℤᵐ⁰} {f f' : ν → K → K} {h : ν → ℤ}

theorem dmul_apply (μ : ν → K) (w : (k : ν) → K ⧸ depthSubgroup (v k) (h k)) (k : ν) :
    dmul v h μ w k = mulDepth (v k) (h k) (μ k) (w k) := rfl

/-- **A motion maps labels affinely** (Section 11.5: "the respective affine images of `X_ρ`"): if
`f′(y) = μ f(x) + τ` with `v μ ≤ 1` in every coordinate, the label of `y` is `G(ℓ x) + τ`. -/
theorem labQ_motion {μ τ : ν → K} (hμ : ∀ k, v k (μ k) ≤ 1) {x y : K}
    (hy : ∀ k, f' k y = μ k * f k x + τ k) :
    labQ v f' h y = dmul v h μ (labQ v f h x) +
      fun k => (τ k : K ⧸ depthSubgroup (v k) (h k)) := by
  funext k
  simp only [labQ, dmul_apply, Pi.add_apply]
  rw [mulDepth_mk (hμ k), ← QuotientAddGroup.mk_add, hy k]

/-- Diagonal multiplications compose. -/
theorem dmul_dmul {μ μ' : ν → K} (hμ : ∀ k, v k (μ k) ≤ 1) (hμ' : ∀ k, v k (μ' k) ≤ 1)
    (w : (k : ν) → K ⧸ depthSubgroup (v k) (h k)) :
    dmul v h μ (dmul v h μ' w) = dmul v h (fun k => μ k * μ' k) w := by
  funext k
  simp only [dmul_apply]
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (w k)
  have hm : v k (μ k * μ' k) ≤ 1 := by
    rw [Valuation.map_mul]
    exact (mul_le_mul' (hμ k) (hμ' k)).trans (le_of_eq (one_mul 1))
  rw [← hy, mulDepth_mk (hμ' k), mulDepth_mk (hμ k), mulDepth_mk hm, mul_assoc]

/-- A diagonal multiplication by units is injective. -/
theorem dmul_injective {μ : ν → K} (hμ : ∀ k, v k (μ k) = 1) :
    Function.Injective (dmul v h μ) := by
  intro w w' e
  funext k
  have ek := congrFun e k
  simp only [dmul_apply] at ek
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (w k)
  obtain ⟨y', hy'⟩ := QuotientAddGroup.mk_surjective (w' k)
  rw [← hy, ← hy'] at ek ⊢
  rw [mulDepth_mk (hμ k).le, mulDepth_mk (hμ k).le, QuotientAddGroup.eq,
    mem_depthSubgroup] at ek
  rw [QuotientAddGroup.eq, mem_depthSubgroup]
  rwa [← mul_neg, ← mul_add, Valuation.map_mul, hμ k, one_mul] at ek

/-- Deeper means smaller. -/
theorem depthBound_anti {h₁ h₂ : ℤ} (hh : h₁ ≤ h₂) : depthBound h₂ ≤ depthBound h₁ := by
  unfold depthBound
  exact WithZero.coe_le_coe.2 (Multiplicative.ofAdd_le.2 (by omega))

theorem depthSubgroup_anti (w : Valuation K ℤᵐ⁰) {h₁ h₂ : ℤ} (hh : h₁ ≤ h₂) :
    depthSubgroup w h₂ ≤ depthSubgroup w h₁ :=
  fun _ hy => (mem_depthSubgroup.1 hy).trans (depthBound_anti hh)

/-- **The projection to smaller depths** `δ ≤ h` (for `δ` equal to `1` on a sublist and `0`
elsewhere: the projection to first residues on that sublist). -/
noncomputable def coarsen (v : ν → Valuation K ℤᵐ⁰) {h δ : ν → ℤ} (hδ : ∀ k, δ k ≤ h k) :
    ((k : ν) → K ⧸ depthSubgroup (v k) (h k)) →+ ((k : ν) → K ⧸ depthSubgroup (v k) (δ k)) :=
  AddMonoidHom.pi fun k => (QuotientAddGroup.map (depthSubgroup (v k) (h k))
    (depthSubgroup (v k) (δ k)) (AddMonoidHom.id K)
    fun _ hy => depthSubgroup_anti (v k) (hδ k) hy).comp
    (Pi.evalAddMonoidHom (fun k => K ⧸ depthSubgroup (v k) (h k)) k)

theorem coarsen_labQ {δ : ν → ℤ} (hδ : ∀ k, δ k ≤ h k) (x : K) :
    coarsen v hδ (labQ v f h x) = labQ v f δ x := rfl

end Groups

/-- The arithmetic of the key inequality of `exists_refMotion`. -/
theorem key_arith {T v n : ℝ} (hT : T ≠ 0) (hv : v ≠ 0) :
    T ^ 25 * (n / (T ^ 8 * v)) ^ 2 = T ^ 5 * n * (T ^ 4 * n) / (v * v) := by
  field_simp

/-- The arithmetic of the end of `exists_refMotion`. -/
theorem sq_bound_arith {t d x : ℝ} (hd : 0 < d) :
    (81 * t * x) * (81 * t * x) = (13122 * (t * t * d) * x) * (x / (2 * d)) := by
  field_simp
  ring

section Joint

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {J : Finset (HeightOneSpectrum (𝓞 K))}

/-- **The labels of the image of a point** under a motion `g` between two normalizations, read at
the source depths: `ℓ′(g x) = G_g(ℓ x) + τ_g`, with `G_g` the multiplication by `motSlope` and
`τ_g` the class of `motShift`. -/
theorem jlab_motion {a z a' z' : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {h : ↥J × Fin 2 → ℤ}
    (ha : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0) (ha' : ∀ k : ↥J × Fin 2, a' k.1.1 k.2 ≠ 0)
    {g : K × K} (hg : ∀ k : ↥J × Fin 2, k.1.1.valuation K (motSlope hK a a' g k) ≤ 1) (x : K) :
    jlab hK J a' z' h (g.1 * x + g.2) =
      dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) h (motSlope hK a a' g)
          (jlab hK J a z h x) +
        fun k => (motShift hK z a' z' g k : K ⧸ depthSubgroup (k.1.1.valuation K) (h k)) := by
  rw [jlab_eq_labQ, jlab_eq_labQ]
  exact labQ_motion hg fun k => ncoord_direct (z := z) (z' := z') (ha k) (ha' k) g x

open scoped Classical in
/-- **Comparability at smaller depths, one direction** (Section 11.5: "the matches from the first
side of (11.1) into the other first side of (11.1) occupy at least `S^{−O_C(1)}|X_ρ|` source
labels at their own depths ... By the fiber bounds used in (11.6), the matches occupy at least the
corresponding `S^{−O_C(1)}` fractions of every projection to first residues. The two occupied
projections have the same size, by the affine unit correspondence."): for a comparison between two
normalized rectangles whose first match is restricted (the target read at the source depths `h`),
with the masses, the label count and `|X − X| ≤ 81T^{1332}|X|` of (11.1) on the source side `A`,
every projection to depths `δ ≤ h` satisfies `|ℓ_δ(A)| ≤ 81T^{1344}|ℓ′_δ(A′)|`. -/
theorem card_image_jlab_le_of_rst {P A B A' B' : Finset K}
    {a z a' z' : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {h : ↥J × Fin 2 → ℤ} {T v : ℝ}
    (hT : 1 ≤ T) (hv : 0 < v) (hP : 0 < #P) (hA : A ⊆ P)
    (hnA : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0 ∧ ∀ x ∈ A, ∀ y ∈ B,
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a k.1.1 k.2))
    (hnA' : ∀ k : ↥J × Fin 2, a' k.1.1 k.2 ≠ 0 ∧ ∀ x ∈ A', ∀ y ∈ B',
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a' k.1.1 k.2))
    (hmass : ∀ x ∈ A, MassIn (T ^ 4) v (labelPop A (jlab hK J a z h) x))
    (hlab : (#(A.image (jlab hK J a z h)) : ℝ) * v ≤ T ^ 4 * #A)
    (hsub : (#(A.image (jlab hK J a z h) - A.image (jlab hK J a z h)) : ℝ) ≤
      81 * T ^ 1332 * #(A.image (jlab hK J a z h)))
    {q : (K × K) × (K × K)} (hq : q ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B'))
    (hk : 0 < #(matchSet P (motK q).1 (motK q).2))
    (hR : Restricted P A A' (jlab hK J a z h) (jlab hK J a' z' h) T (motK q) q.1.1)
    {δ : ↥J × Fin 2 → ℤ} (hδ : ∀ k, δ k ≤ h k) :
    (#(A.image (jlab hK J a z δ)) : ℝ) ≤ 81 * T ^ 1344 * #(A'.image (jlab hK J a' z' δ)) := by
  have ha : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0 := fun k => (hnA k).1
  have ha' : ∀ k : ↥J × Fin 2, a' k.1.1 k.2 ≠ 0 := fun k => (hnA' k).1
  have hunit : ∀ k : ↥J × Fin 2, k.1.1.valuation K (motSlope hK a a' (motK q) k) = 1 :=
    fun k => (val_motK_unit (ha k) (ha' k) (hnA k).2 (hnA' k).2 hq).1
  set g := motK q with hgdef
  set ℓ := jlab hK J a z h with hℓ
  set X := A.image ℓ with hX
  have hT0 : 0 < T := by linarith
  have hn0 : (0 : ℝ) < #P := by exact_mod_cast hP
  -- the restricted matches occupy at least `n/(T⁸v)` source labels
  have hpb : LabelBij A A' ℓ (jlab hK J a' z' h) g := labelBij_jlab ha ha' hunit
  have hw₁ : ∀ x ∈ A, (labelPop A ℓ x : ℝ) ≤ T ^ 4 * v := fun x hx => (hmass x hx).2
  have hcard := card_rst_image_ge hT hpb hw₁ hP hk hR
  set W := A.filter fun x => g.1 * x + g.2 ∈ A' with hW
  have hWA : W ⊆ A := filter_subset _ _
  have hRW : rstMatch A A' ℓ (jlab hK J a' z' h) T g ⊆ W := by
    intro x hx
    obtain ⟨hxA, hgx, -⟩ := mem_rstMatch.1 hx
    exact mem_filter.2 ⟨hxA, hgx⟩
  set Z := W.image ℓ with hZ
  have hZX : Z ⊆ X := image_subset_image hWA
  have hZ1 : (#((rstMatch A A' ℓ (jlab hK J a' z' h) T g).image ℓ) : ℝ) ≤ #Z := by
    exact_mod_cast card_le_card (image_subset_image hRW)
  have hZn : (#P : ℝ) ≤ T ^ 8 * v * #Z := by
    calc (#P : ℝ) ≤ T ^ 4 * (T ^ 4 * v) *
          #((rstMatch A A' ℓ (jlab hK J a' z' h) T g).image ℓ) := hcard
      _ ≤ T ^ 4 * (T ^ 4 * v) * #Z := mul_le_mul_of_nonneg_left hZ1 (by positivity)
      _ = T ^ 8 * v * #Z := by ring
  have hZ0 : (0 : ℝ) < #Z := by
    by_contra h0
    push Not at h0
    have : T ^ 8 * v * (#Z : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
    linarith
  -- `r ≤ T¹² |Z|`
  have hAP : (#A : ℝ) ≤ #P := by exact_mod_cast card_le_card hA
  have hr : (#X : ℝ) ≤ T ^ 12 * #Z := by
    have h1 : (#X : ℝ) * v ≤ T ^ 4 * (T ^ 8 * v * #Z) :=
      hlab.trans (mul_le_mul_of_nonneg_left (hAP.trans hZn) (by positivity))
    have h2 : (#X : ℝ) * v ≤ (T ^ 12 * #Z) * v := by
      calc (#X : ℝ) * v ≤ T ^ 4 * (T ^ 8 * v * #Z) := h1
        _ = (T ^ 12 * #Z) * v := by ring
    exact le_of_mul_le_mul_right h2 hv
  -- the fiber bound at the depths `δ`
  set π := coarsen (fun k : ↥J × Fin 2 => k.1.1.valuation K) hδ with hπ
  have hπℓ : ∀ x, π (ℓ x) = jlab hK J a z δ x := fun x => by
    rw [hπ, hℓ, jlab_eq_labQ, jlab_eq_labQ, coarsen_labQ]
  have hXπ : X.image π = A.image (jlab hK J a z δ) := by
    rw [hX, image_image]
    exact image_congr fun x _ => hπℓ x
  have hZπ : Z.image π = W.image (jlab hK J a z δ) := by
    rw [hZ, image_image]
    exact image_congr fun x _ => hπℓ x
  have hfib := card_mul_card_image_le_of_subset π hZX
  rw [hXπ, hZπ] at hfib
  -- the affine unit correspondence at the depths `δ`
  have hpbδ : LabelBij A A' (jlab hK J a z δ) (jlab hK J a' z' δ) g :=
    labelBij_jlab ha ha' hunit
  have hcorr : #(W.image (jlab hK J a z δ)) ≤ #(A'.image (jlab hK J a' z' δ)) := by
    have e : #(W.image (jlab hK J a z δ)) =
        #(W.image fun x => jlab hK J a' z' δ (g.1 * x + g.2)) := by
      refine card_image_eq_of_iff _ _ _ fun x hx y hy => ?_
      obtain ⟨hxA, hgx⟩ := mem_filter.1 hx
      obtain ⟨hyA, hgy⟩ := mem_filter.1 hy
      exact hpbδ x hxA y hyA hgx hgy
    rw [e]
    refine card_le_card fun w hw => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
    exact mem_image_of_mem _ (mem_filter.1 hx).2
  -- the arithmetic
  have hfib' : (#Z : ℝ) * #(A.image (jlab hK J a z δ)) ≤
      #(W.image (jlab hK J a z δ)) * #(X - X) := by exact_mod_cast hfib
  have hcorr' : (#(W.image (jlab hK J a z δ)) : ℝ) ≤ #(A'.image (jlab hK J a' z' δ)) := by
    exact_mod_cast hcorr
  have hXX : (#(X - X) : ℝ) ≤ 81 * T ^ 1344 * #Z := by
    calc (#(X - X) : ℝ) ≤ 81 * T ^ 1332 * #X := hsub
      _ ≤ 81 * T ^ 1332 * (T ^ 12 * #Z) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = 81 * T ^ 1344 * #Z := by ring
  have hkey : (#Z : ℝ) * #(A.image (jlab hK J a z δ)) ≤
      (#Z : ℝ) * (81 * T ^ 1344 * #(A'.image (jlab hK J a' z' δ))) := by
    calc (#Z : ℝ) * #(A.image (jlab hK J a z δ)) ≤ #(W.image (jlab hK J a z δ)) * #(X - X) :=
          hfib'
      _ ≤ #(A'.image (jlab hK J a' z' δ)) * (81 * T ^ 1344 * #Z) :=
          mul_le_mul hcorr' hXX (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = (#Z : ℝ) * (81 * T ^ 1344 * #(A'.image (jlab hK J a' z' δ))) := by ring
  exact le_of_mul_le_mul_left hkey hZ0

open scoped Classical in
/-- **The reference motion and (11.7)** (Section 11.5: "For a uniform such comparison take the
set `U_g` of target labels used by the first-match restriction at source depths. ... fix one draw
`g₀` for which a fraction `≥ S^{−O_C(1)}` of the comparisons have intersection with `U_{g₀}` of
size at least `r_ρS^{−O_C(1)}` ... Take those comparisons as `M`. Use the triangle estimate in
(5.1) between the two affine images through their intersection, and apply `G_{g₀}^{−1}` after
removing the translations. This proves (11.7)."): for a nonempty family `𝒮` of comparisons
between two normalized rectangles whose first matches are restricted (the target read at the
source depths `h`), with the masses, the label count and `|X − X| ≤ 81T^{1332}|X|` of (11.1) on
the source side `A`, some `q₀ ∈ 𝒮` and a part `M` of at least `|𝒮|/(2T^{25})` members satisfy
`|X − sX| ≤ 13122T^{2689}|X|` for every `q ∈ M`, where `s = G_{g₀}^{−1}G_g` is the diagonal
multiplication by `μ_g/μ_{g₀}` (`μ = motSlope`). -/
theorem exists_refMotion {P A B A' B' : Finset K}
    {a z a' z' : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {h : ↥J × Fin 2 → ℤ} {T v : ℝ}
    (hT : 1 ≤ T) (hv : 0 < v) (hP : 0 < #P) (hA : A ⊆ P) (hA' : A' ⊆ P)
    (hnA : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0 ∧ ∀ x ∈ A, ∀ y ∈ B,
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a k.1.1 k.2))
    (hnA' : ∀ k : ↥J × Fin 2, a' k.1.1 k.2 ≠ 0 ∧ ∀ x ∈ A', ∀ y ∈ B',
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a' k.1.1 k.2))
    (hmass : ∀ x ∈ A, MassIn (T ^ 4) v (labelPop A (jlab hK J a z h) x))
    (hlab : (#(A.image (jlab hK J a z h)) : ℝ) * v ≤ T ^ 4 * #A)
    (hsub : (#(A.image (jlab hK J a z h) - A.image (jlab hK J a z h)) : ℝ) ≤
      81 * T ^ 1332 * #(A.image (jlab hK J a z h)))
    (𝒮 : Finset ((K × K) × (K × K))) (h𝒮 : 𝒮.Nonempty)
    (hS : ∀ q ∈ 𝒮, q ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B') ∧
      0 < #(matchSet P (motK q).1 (motK q).2) ∧
      Restricted P A A' (jlab hK J a z h) (jlab hK J a' z' h) T (motK q) q.1.1) :
    ∃ q₀ ∈ 𝒮, ∃ M ⊆ 𝒮, (#𝒮 : ℝ) ≤ 2 * T ^ 25 * #M ∧ ∀ q ∈ M,
      (#(A.image (jlab hK J a z h) - (A.image (jlab hK J a z h)).image
          (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) h
            fun k => motSlope hK a a' (motK q) k / motSlope hK a a' (motK q₀) k)) : ℝ) ≤
        13122 * T ^ 2689 * #(A.image (jlab hK J a z h)) := by
  have ha : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0 := fun k => (hnA k).1
  have ha' : ∀ k : ↥J × Fin 2, a' k.1.1 k.2 ≠ 0 := fun k => (hnA' k).1
  have hunit : ∀ q ∈ 𝒮, ∀ k : ↥J × Fin 2,
      k.1.1.valuation K (motSlope hK a a' (motK q) k) = 1 :=
    fun q hq k => (val_motK_unit (ha k) (ha' k) (hnA k).2 (hnA' k).2 (hS q hq).1).1
  set ℓ := jlab hK J a z h with hℓ
  set ℓ' := jlab hK J a' z' h with hℓ'
  set X := A.image ℓ with hX
  have hT0 : 0 < T := by linarith
  have hn0 : (0 : ℝ) < #P := by exact_mod_cast hP
  -- the used target labels `U_g` and the fixed set `V`
  obtain ⟨U, hUdef⟩ : ∃ U : (K × K) × (K × K) → Finset _, ∀ q, U q =
      (rstMatch A A' ℓ ℓ' T (motK q)).image fun x => ℓ' ((motK q).1 * x + (motK q).2) :=
    ⟨_, fun _ => rfl⟩
  set V := (A'.image ℓ').filter fun i => v / T ^ 5 ≤ #(A'.filter fun x => ℓ' x = i) with hVdef
  have hUV : ∀ q ∈ 𝒮, U q ⊆ V := by
    intro q _ i hi
    rw [hUdef] at hi
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
    obtain ⟨hxA, hgx, -, hlop⟩ := mem_rstMatch.1 hx
    refine mem_filter.2 ⟨mem_image_of_mem _ hgx, ?_⟩
    have hm := (hmass x hxA).1
    unfold Lopsided at hlop
    push Not at hlop
    have hpop : (labelPop A ℓ x : ℝ) ≤ T * labelPop A' ℓ' ((motK q).1 * x + (motK q).2) :=
      hlop.1
    rw [div_le_iff₀ (by positivity)]
    unfold labelPop at hpop
    calc v ≤ T ^ 4 * (#(A.filter fun x' => ℓ x' = ℓ x) : ℝ) := hm
      _ ≤ T ^ 4 * (T * #(A'.filter fun x' => ℓ' x' = ℓ' ((motK q).1 * x + (motK q).2))) :=
          mul_le_mul_of_nonneg_left hpop (by positivity)
      _ = _ := by ring
  -- sizes: `w₀ ≤ |U_g| ≤ r`
  obtain ⟨w₀, hw₀def⟩ : ∃ w₀ : ℝ, w₀ = (#P : ℝ) / (T ^ 8 * v) := ⟨_, rfl⟩
  have hw₀ : 0 < w₀ := by rw [hw₀def]; positivity
  have hUcard : ∀ q ∈ 𝒮, #(U q) = #((rstMatch A A' ℓ ℓ' T (motK q)).image ℓ) := by
    intro q hq
    rw [hUdef]
    symm
    refine card_image_eq_of_iff _ _ _ fun x hx y hy => ?_
    obtain ⟨hxA, hgx, -⟩ := mem_rstMatch.1 hx
    obtain ⟨hyA, hgy, -⟩ := mem_rstMatch.1 hy
    exact labelBij_jlab (X := A) (W := A') ha ha' (hunit q hq) x hxA y hyA hgx hgy
  have haU : ∀ q ∈ 𝒮, w₀ ≤ #(U q) := by
    intro q hq
    have hw₁ : ∀ x ∈ A, (labelPop A ℓ x : ℝ) ≤ T ^ 4 * v := fun x hx => (hmass x hx).2
    have hc := card_rst_image_ge hT (labelBij_jlab (X := A) (W := A') (z := z) (z' := z')
      (h := h) ha ha' (hunit q hq)) hw₁ hP (hS q hq).2.1 (hS q hq).2.2
    rw [hUcard q hq, hw₀def, div_le_iff₀ (by positivity)]
    calc (#P : ℝ) ≤ T ^ 4 * (T ^ 4 * v) * #((rstMatch A A' ℓ ℓ' T (motK q)).image ℓ) := hc
      _ = _ := by ring
  have hUr : ∀ q ∈ 𝒮, (#(U q) : ℝ) ≤ #X := by
    intro q hq
    rw [hUcard q hq]
    refine Nat.cast_le.2 (card_le_card (image_subset_image fun x hx => ?_))
    exact (mem_rstMatch.1 hx).1
  obtain ⟨q₁, hq₁⟩ := h𝒮
  have hV : V.Nonempty := by
    have h1 : (0 : ℝ) < #(U q₁) := lt_of_lt_of_le hw₀ (haU q₁ hq₁)
    obtain ⟨i, hi⟩ := card_pos.1 (Nat.cast_pos.1 h1)
    exact ⟨i, hUV q₁ hq₁ hi⟩
  obtain ⟨q₀, hq₀, hcount⟩ := exists_ref_of_sets ⟨q₁, hq₁⟩ U V hUV hV hw₀.le haU hUr
  -- the key inequality `|V| r ≤ T²⁵w₀²`
  have hV0 : (0 : ℝ) < #V := by exact_mod_cast hV.card_pos
  have hX0 : (0 : ℝ) < #X := lt_of_lt_of_le (lt_of_lt_of_le hw₀ (haU q₁ hq₁)) (hUr q₁ hq₁)
  have hVn : (#V : ℝ) * v ≤ T ^ 5 * #P := by
    have h1 := mul_card_big_labels_le A' ℓ' (v / T ^ 5)
    have h2 : (#A' : ℝ) ≤ #P := by exact_mod_cast card_le_card hA'
    have h3 : v / T ^ 5 * #V ≤ #P := h1.trans h2
    have e : (#V : ℝ) * v = T ^ 5 * (v / T ^ 5 * #V) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hrn : (#X : ℝ) * v ≤ T ^ 4 * #P := by
    have h2 : (#A : ℝ) ≤ #P := by exact_mod_cast card_le_card hA
    exact hlab.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hkey : (#V : ℝ) * #X ≤ T ^ 25 * w₀ ^ 2 := by
    have h1 : (#V : ℝ) * v * (#X * v) ≤ T ^ 5 * #P * (T ^ 4 * #P) :=
      mul_le_mul hVn hrn (by positivity) (by positivity)
    have e : T ^ 25 * w₀ ^ 2 = T ^ 5 * #P * (T ^ 4 * #P) / (v * v) := by
      rw [hw₀def]
      exact key_arith hT0.ne' hv.ne'
    rw [e, le_div_iff₀ (by positivity)]
    calc (#V : ℝ) * #X * (v * v) = #V * v * (#X * v) := by ring
      _ ≤ _ := h1
  -- the family `M`
  set M := 𝒮.filter fun q => w₀ ^ 2 / (2 * #V) ≤ #(U q ∩ U q₀) with hMdef
  refine ⟨q₀, hq₀, M, filter_subset _ _, ?_, ?_⟩
  · have h1 : (#𝒮 : ℝ) * w₀ ^ 2 ≤ #M * (2 * #V * #X) := by
      rwa [div_le_iff₀ (by positivity)] at hcount
    have h2 : (#M : ℝ) * (2 * #V * #X) ≤ #M * (2 * (T ^ 25 * w₀ ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc 2 * (#V : ℝ) * #X = 2 * (#V * #X) := by ring
        _ ≤ 2 * (T ^ 25 * w₀ ^ 2) := mul_le_mul_of_nonneg_left hkey (by norm_num)
    have h3 : (#𝒮 : ℝ) * w₀ ^ 2 ≤ (2 * T ^ 25 * #M) * w₀ ^ 2 := by
      calc (#𝒮 : ℝ) * w₀ ^ 2 ≤ #M * (2 * (T ^ 25 * w₀ ^ 2)) := h1.trans h2
        _ = (2 * T ^ 25 * #M) * w₀ ^ 2 := by ring
    exact le_of_mul_le_mul_right h3 (by positivity)
  · intro q hq
    obtain ⟨hq𝒮, hqU⟩ := mem_filter.1 hq
    -- the intersection has at least `r/(2T²⁵)` labels
    have hint : (#X : ℝ) / (2 * T ^ 25) ≤ #(U q ∩ U q₀) := by
      refine le_trans ?_ hqU
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (#X : ℝ) * (2 * #V) = 2 * (#V * #X) := by ring
        _ ≤ 2 * (T ^ 25 * w₀ ^ 2) := mul_le_mul_of_nonneg_left hkey (by norm_num)
        _ = w₀ ^ 2 * (2 * T ^ 25) := by ring
    -- the two multipliers
    obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : ↥J × Fin 2 → K, μ₀ = motSlope hK a a' (motK q₀) := ⟨_, rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ μ : ↥J × Fin 2 → K, μ = motSlope hK a a' (motK q) := ⟨_, rfl⟩
    have hu₀ : ∀ k : ↥J × Fin 2, k.1.1.valuation K (μ₀ k) = 1 := by
      rw [hμ₀]
      exact hunit q₀ hq₀
    have hu : ∀ k : ↥J × Fin 2, k.1.1.valuation K (μ k) = 1 := by
      rw [hμ]
      exact hunit q hq𝒮
    rw [← hμ₀, ← hμ]
    -- both affine images contain the intersection
    have hsub' : ∀ q' ∈ 𝒮, U q' ⊆ X.image fun w =>
        dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) h (motSlope hK a a' (motK q')) w +
          fun k => (motShift hK z a' z' (motK q') k :
            K ⧸ depthSubgroup (k.1.1.valuation K) (h k)) := by
      intro q' hq' i hi
      rw [hUdef] at hi
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
      obtain ⟨hxA, -⟩ := mem_rstMatch.1 hx
      refine mem_image.2 ⟨ℓ x, mem_image_of_mem _ hxA, ?_⟩
      rw [hℓ', jlab_motion ha ha' (fun k => (hunit q' hq' k).le) x]
    have hsubq : U q ⊆ X.image fun w =>
        dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) h μ w +
          fun k => (motShift hK z a' z' (motK q) k :
            K ⧸ depthSubgroup (k.1.1.valuation K) (h k)) := by
      rw [hμ]
      exact hsub' q hq𝒮
    have hsubq₀ : U q₀ ⊆ X.image fun w =>
        dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) h μ₀ w +
          fun k => (motShift hK z a' z' (motK q₀) k :
            K ⧸ depthSubgroup (k.1.1.valuation K) (h k)) := by
      rw [hμ₀]
      exact hsub' q₀ hq₀
    have hc := card_sub_images_mul_le (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) h μ)
      (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) h μ₀) _ _ X (U q ∩ U q₀)
      (inter_subset_left.trans hsubq) (inter_subset_right.trans hsubq₀)
    -- removing `G₀`
    have hsμ : ∀ k : ↥J × Fin 2, k.1.1.valuation K (μ k / μ₀ k) ≤ 1 := by
      intro k
      simp only [map_div₀, hu k, hu₀ k, div_one, le_refl]
    have hcomp : ∀ w, dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) h μ₀
        (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) h (fun k => μ k / μ₀ k) w) =
        dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) h μ w := by
      intro w
      have e : (fun k => μ₀ k * (μ k / μ₀ k)) = μ := by
        funext k
        have h0 : μ₀ k ≠ 0 := by
          intro e
          have := hu₀ k
          rw [e, Valuation.map_zero] at this
          exact zero_ne_one this
        field_simp
      rw [dmul_dmul (fun k => (hu₀ k).le) hsμ, e]
    have hrem := card_sub_image_le_of_comp _ _ _ (dmul_injective (hu₀)) hcomp X
    -- the arithmetic
    have hc' : (#(X.image (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) h μ) -
        X.image (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) h μ₀)) : ℝ) *
        #(U q ∩ U q₀) ≤ #(X - X) * #(X - X) := by
      exact_mod_cast hc
    have hrem' : (#(X - X.image (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) h
        fun k => μ k / μ₀ k)) : ℝ) ≤
        #(X.image (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) h μ) -
          X.image (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) h μ₀)) := by
      exact_mod_cast hrem
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (#(X - X.image (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K)
        h fun k => μ k / μ₀ k)) : ℝ) := ⟨_, rfl⟩
    rw [← hD] at hrem' ⊢
    have hXX0 : (0 : ℝ) ≤ #(X - X) := Nat.cast_nonneg _
    have hsq : (#(X - X) : ℝ) * #(X - X) ≤ (81 * T ^ 1332 * #X) * (81 * T ^ 1332 * #X) :=
      mul_le_mul hsub hsub hXX0 (hXX0.trans hsub)
    have hpow : T ^ 2689 = T ^ 1332 * T ^ 1332 * T ^ 25 := by
      rw [← pow_add, ← pow_add]
    have hfin : D * (#X / (2 * T ^ 25)) ≤
        (13122 * (T ^ 1332 * T ^ 1332 * T ^ 25) * #X) * (#X / (2 * T ^ 25)) := by
      calc D * (#X / (2 * T ^ 25)) ≤ #(X.image (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K)
            h μ) - X.image (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) h μ₀)) *
            #(U q ∩ U q₀) :=
            mul_le_mul hrem' hint (by positivity) (Nat.cast_nonneg _)
        _ ≤ (81 * T ^ 1332 * #X) * (81 * T ^ 1332 * #X) := hc'.trans hsq
        _ = (13122 * (T ^ 1332 * T ^ 1332 * T ^ 25) * #X) * (#X / (2 * T ^ 25)) :=
            sq_bound_arith (by positivity)
    rw [hpow]
    exact le_of_mul_le_mul_right hfin (by positivity)

end Joint

end ArithmeticRigidity.AssertionB
