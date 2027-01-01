/-
The first residues of Section 12.3 of Price's manuscript (Hexagon 2612.03581v1): the collision
count and the final bound (11.6) at first residues.

"Let `r_I` be the number of first residue vectors on `I` of the source labels. [...] Each vector
of differences has at most `S^{O_C(1)}r_I` possible values by the projected mixed difference
estimate, and the same on the target side by the size comparison, so the multipliers of `M` take
at most `S^{O_C(1)} r_I²` values on `I`; with (12.4), `∏_{i ∈ I} p_i ≤ S^{O_C(1)} r_I²` (12.5).
Lemma 5.3 then gives `∏_{i ∈ J} p_i ≤ 8^b S^{O_C(1)} r_J`, and (11.6) at first residues gives the
joint test." (Section 12.3)

THIS FILE (Claude).
* `resEmb`: the residue field embeds additively in `K/𝔪`, `resEmb (redAt y) = y mod 𝔪` for
  integral `y`, compatibly with multiplication by units (`resEmb_mul`).
* `image_restr_eq`, `card_restr_eq`, `card_restr_sub_eq`, `card_restr_twist_eq`: vectors of first
  residues on `I` correspond to projected labels, with their differences and twisted differences.
* `card_image_restr_le_mul`, `le_mul_card_image_of_atoms`: the count (12.5) from the values of the
  differences and the atom bound.
-/
import ArithmeticRigidity.AssertionB.AtomBound

open Finset NumberField IsDedekindDomain
open scoped WithZero Pointwise

namespace ArithmeticRigidity.AssertionB

section Emb

variable {K : IntermediateField ℚ ℂ} [NumberField K]

theorem redAt_sub {𝔭 : HeightOneSpectrum (𝓞 K)} {y y' : K} (hy : 𝔭.valuation K y ≤ 1)
    (hy' : 𝔭.valuation K y' ≤ 1) : redAt 𝔭 (y - y') = redAt 𝔭 y - redAt 𝔭 y' := by
  have hn : 𝔭.valuation K (-y') ≤ 1 := by rwa [Valuation.map_neg]
  have h1 := redAt_add hy hn
  have h2 := redAt_add hy' hn
  rw [add_neg_cancel, redAt_zero] at h2
  rw [sub_eq_add_neg, h1, sub_eq_add_neg, eq_neg_of_add_eq_zero_right h2.symm]

/-- An integral lift of a residue. -/
noncomputable def resLift (𝔭 : HeightOneSpectrum (𝓞 K)) (r : resFld 𝔭) : valRing 𝔭 :=
  Classical.choose (IsLocalRing.residue_surjective r)

theorem val_resLift_le (𝔭 : HeightOneSpectrum (𝓞 K)) (r : resFld 𝔭) :
    𝔭.valuation K (resLift 𝔭 r : K) ≤ 1 :=
  (Valuation.mem_valuationSubring_iff _ _).1 (resLift 𝔭 r).2

theorem redAt_resLift (𝔭 : HeightOneSpectrum (𝓞 K)) (r : resFld 𝔭) :
    redAt 𝔭 (resLift 𝔭 r : K) = r := by
  rw [redAt_of_le (val_resLift_le 𝔭 r)]
  exact Classical.choose_spec (IsLocalRing.residue_surjective r)

theorem depthBound_one_lt_one : depthBound 1 < 1 := by
  have h := depthBound_succ_lt 0
  rwa [zero_add, depthBound_zero] at h

/-- Integral elements with the same residue agree modulo `𝔪`. -/
theorem mk_eq_mk_of_redAt_eq {𝔭 : HeightOneSpectrum (𝓞 K)} {y y' : K}
    (hy : 𝔭.valuation K y ≤ 1) (hy' : 𝔭.valuation K y' ≤ 1) (h : redAt 𝔭 y = redAt 𝔭 y') :
    (y : K ⧸ depthSubgroup (𝔭.valuation K) 1) = y' := by
  rw [QuotientAddGroup.eq, mem_depthSubgroup]
  refine le_depthBound_one ?_
  rw [neg_add_eq_sub, Valuation.map_sub_swap]
  exact (redAt_eq_redAt_iff hy hy').1 h

/-- Integral elements that agree modulo `𝔪` have the same residue. -/
theorem redAt_eq_of_mk_eq {𝔭 : HeightOneSpectrum (𝓞 K)} {y y' : K}
    (hy : 𝔭.valuation K y ≤ 1) (hy' : 𝔭.valuation K y' ≤ 1)
    (h : (y : K ⧸ depthSubgroup (𝔭.valuation K) 1) = y') : redAt 𝔭 y = redAt 𝔭 y' := by
  rw [QuotientAddGroup.eq, mem_depthSubgroup, neg_add_eq_sub] at h
  rw [redAt_eq_redAt_iff hy hy', Valuation.map_sub_swap]
  exact lt_of_le_of_lt h depthBound_one_lt_one

/-- **The residue field in `K/𝔪`**: the additive embedding `r ↦ (lift of r) mod 𝔪`. -/
noncomputable def resEmb (𝔭 : HeightOneSpectrum (𝓞 K)) :
    resFld 𝔭 →+ K ⧸ depthSubgroup (𝔭.valuation K) 1 where
  toFun r := ((resLift 𝔭 r : K) : K ⧸ depthSubgroup (𝔭.valuation K) 1)
  map_zero' := by
    rw [← QuotientAddGroup.mk_zero]
    refine mk_eq_mk_of_redAt_eq (val_resLift_le 𝔭 0)
      (by rw [Valuation.map_zero]; exact zero_le) ?_
    rw [redAt_resLift, redAt_zero]
  map_add' r s := by
    rw [← QuotientAddGroup.mk_add]
    have hs := val_resLift_le 𝔭 s
    have hr := val_resLift_le 𝔭 r
    refine mk_eq_mk_of_redAt_eq (val_resLift_le 𝔭 (r + s))
      ((Valuation.map_add _ _ _).trans (max_le hr hs)) ?_
    rw [redAt_resLift, redAt_add hr hs, redAt_resLift, redAt_resLift]

theorem resEmb_apply (𝔭 : HeightOneSpectrum (𝓞 K)) (r : resFld 𝔭) :
    resEmb 𝔭 r = ((resLift 𝔭 r : K) : K ⧸ depthSubgroup (𝔭.valuation K) 1) := rfl

theorem resEmb_redAt {𝔭 : HeightOneSpectrum (𝓞 K)} {y : K} (hy : 𝔭.valuation K y ≤ 1) :
    resEmb 𝔭 (redAt 𝔭 y) = (y : K ⧸ depthSubgroup (𝔭.valuation K) 1) :=
  mk_eq_mk_of_redAt_eq (val_resLift_le 𝔭 _) hy (redAt_resLift 𝔭 _)

theorem resEmb_injective (𝔭 : HeightOneSpectrum (𝓞 K)) : Function.Injective (resEmb 𝔭) := by
  intro r s h
  have h1 := redAt_eq_of_mk_eq (val_resLift_le 𝔭 r) (val_resLift_le 𝔭 s) h
  rwa [redAt_resLift, redAt_resLift] at h1

/-- Multiplication by a residue is multiplication by an integral lift modulo `𝔪`. -/
theorem resEmb_mul {𝔭 : HeightOneSpectrum (𝓞 K)} {u : K} (hu : 𝔭.valuation K u ≤ 1)
    (r : resFld 𝔭) :
    resEmb 𝔭 (redAt 𝔭 u * r) = mulDepth (𝔭.valuation K) 1 u (resEmb 𝔭 r) := by
  have hr := val_resLift_le 𝔭 r
  have hur : 𝔭.valuation K (u * resLift 𝔭 r) ≤ 1 := by
    rw [Valuation.map_mul]
    exact mul_le_one hu hr
  calc resEmb 𝔭 (redAt 𝔭 u * r) = resEmb 𝔭 (redAt 𝔭 (u * resLift 𝔭 r)) := by
        rw [redAt_mul hu hr, redAt_resLift]
    _ = ((u * resLift 𝔭 r : K) : K ⧸ depthSubgroup (𝔭.valuation K) 1) := resEmb_redAt hur
    _ = mulDepth (𝔭.valuation K) 1 u ((resLift 𝔭 r : K) : K ⧸ depthSubgroup (𝔭.valuation K) 1) :=
        (mulDepth_mk hu _).symm
    _ = mulDepth (𝔭.valuation K) 1 u (resEmb 𝔭 r) := rfl

end Emb

section Transfer

variable {α α' β G Q : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup Q] [DecidableEq Q]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, DecidableEq (F i)]

/-- Images of differences under an additive map. -/
theorem image_sub_hom {G' : Type*} [AddCommGroup G'] [DecidableEq G'] (f : G →+ G')
    (s t : Finset G) : (s - t).image f = s.image f - t.image f :=
  image_image₂_distrib fun a b => map_sub f a b

variable {A B : Finset α} {ℓ : α → G} {e : α → ∀ i, F i} {I : Finset ι} {φ : G →+ Q}
  {Ψ : (∀ i, F i) →+ Q}

/-- **First residues and projected labels** take corresponding values. -/
theorem image_restr_eq (hA : ∀ x ∈ A, Ψ (restrTo I (e x)) = φ (ℓ x)) :
    ((A.image e).image (restrTo I)).image Ψ = (A.image ℓ).image φ := by
  rw [image_image, image_image, image_image]
  exact image_congr fun x hx => hA x hx

theorem card_restr_eq (hΨ : Function.Injective Ψ)
    (hA : ∀ x ∈ A, Ψ (restrTo I (e x)) = φ (ℓ x)) :
    #((A.image e).image (restrTo I)) = #((A.image ℓ).image φ) := by
  rw [← image_restr_eq hA, card_image_of_injective _ hΨ]

/-- **Differences of first residues** correspond to projected differences of labels. -/
theorem card_restr_sub_eq (hΨ : Function.Injective Ψ)
    (hA : ∀ x ∈ A, Ψ (restrTo I (e x)) = φ (ℓ x)) (hB : ∀ x ∈ B, Ψ (restrTo I (e x)) = φ (ℓ x)) :
    #((A.image e).image (restrTo I) - (B.image e).image (restrTo I)) =
      #((A.image ℓ - B.image ℓ).image φ) := by
  rw [← card_image_of_injective _ hΨ, image_sub_hom, image_sub_hom, image_restr_eq hA,
    image_restr_eq hB]

/-- **Twisted differences of first residues** correspond to projected twisted differences of
labels, when the twist `σ` of residues and the twist `τ` of labels induce one map `t`. -/
theorem card_restr_twist_eq (hΨ : Function.Injective Ψ)
    (hA : ∀ x ∈ A, Ψ (restrTo I (e x)) = φ (ℓ x)) {σ : ∀ i, F i} {τ : G →+ G} {t : Q →+ Q}
    (hτ : ∀ g, φ (τ g) = t (φ g)) (hσ : ∀ f, Ψ (σ * f) = t (Ψ f)) :
    #((A.image e).image (restrTo I) - ((A.image e).image (restrTo I)).image (σ * ·)) =
      #((A.image ℓ - (A.image ℓ).image τ).image φ) := by
  have h1 : (((A.image e).image (restrTo I)).image (σ * ·)).image Ψ =
      ((A.image ℓ).image τ).image φ := by
    ext q
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨f, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨τ (ℓ x), ⟨ℓ x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      rw [hτ, ← hA x hx, hσ]
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨σ * restrTo I (e x), ⟨restrTo I (e x), ⟨e x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rw [hσ, hA x hx, hτ]
  rw [← card_image_of_injective _ hΨ, image_sub_hom, image_sub_hom, image_restr_eq hA, h1]

/-- **The values of the multipliers on `I`** (Section 12.3: "the multipliers of `M` take at most
`S^{O_C(1)} r_I²` values on `I`"): if the multiplier vector of each comparison is a function of
the differences of first residues of its source and target pairs, it takes at most as many values
as there are pairs of such differences. -/
theorem card_image_restr_le_mul {M : Finset β} (σ : β → ∀ i, F i) (s₁ s₂ : β → α)
    (t₁ t₂ : β → α') (e' : α' → ∀ i, F i) {A' B' : Finset α'}
    (hM : ∀ m ∈ M, s₁ m ∈ A ∧ s₂ m ∈ B ∧ t₁ m ∈ A' ∧ t₂ m ∈ B')
    (Φ : (∀ i, F i) → (∀ i, F i) → ∀ i, F i)
    (hΦ : ∀ m ∈ M, restrTo I (σ m) = Φ (restrTo I (e (s₁ m)) - restrTo I (e (s₂ m)))
      (restrTo I (e' (t₁ m)) - restrTo I (e' (t₂ m)))) :
    #(M.image fun m => restrTo I (σ m)) ≤
      #((A.image e).image (restrTo I) - (B.image e).image (restrTo I)) *
        #((A'.image e').image (restrTo I) - (B'.image e').image (restrTo I)) := by
  set D := (A.image e).image (restrTo I) - (B.image e).image (restrTo I) with hD
  set D' := (A'.image e').image (restrTo I) - (B'.image e').image (restrTo I) with hD'
  have hsub : (M.image fun m => restrTo I (σ m)) ⊆ (D ×ˢ D').image fun p => Φ p.1 p.2 := by
    intro w hw
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hw
    obtain ⟨h1, h2, h3, h4⟩ := hM m hm
    refine mem_image.2 ⟨(restrTo I (e (s₁ m)) - restrTo I (e (s₂ m)),
      restrTo I (e' (t₁ m)) - restrTo I (e' (t₂ m))), mem_product.2 ⟨?_, ?_⟩, (hΦ m hm).symm⟩
    · exact sub_mem_sub (mem_image_of_mem _ (mem_image_of_mem _ h1))
        (mem_image_of_mem _ (mem_image_of_mem _ h2))
    · exact sub_mem_sub (mem_image_of_mem _ (mem_image_of_mem _ h3))
        (mem_image_of_mem _ (mem_image_of_mem _ h4))
  calc #(M.image fun m => restrTo I (σ m)) ≤ #((D ×ˢ D').image fun p => Φ p.1 p.2) :=
        card_le_card hsub
    _ ≤ #(D ×ˢ D') := card_image_le
    _ = #D * #D' := card_product D D'

/-- **(12.5) from the atom bound**: if every atom of `f` holds at most `Kₐ|M|/Π` elements, the
values of `f` number at least `Π/Kₐ`. -/
theorem le_mul_card_image_of_atoms {γ : Type*} [DecidableEq γ] {M : Finset β}
    (hM : M.Nonempty) (f : β → γ) {Pi Ka : ℝ} (hPi : 0 < Pi)
    (hatom : ∀ m₀ ∈ M, (#(M.filter fun m => f m = f m₀) : ℝ) ≤ Ka * #M / Pi) :
    Pi ≤ Ka * #(M.image f) := by
  have hM0 : (0 : ℝ) < #M := by exact_mod_cast hM.card_pos
  have h1 : (#M : ℝ) ≤ #(M.image f) * (Ka * #M / Pi) := by
    have e := card_eq_sum_card_image f M
    calc (#M : ℝ) = ∑ b ∈ M.image f, (#(M.filter fun m => f m = b) : ℝ) := by
          rw [e]; push_cast; rfl
      _ ≤ ∑ b ∈ M.image f, Ka * #M / Pi := by
          refine sum_le_sum fun b hb => ?_
          obtain ⟨m₀, hm₀, rfl⟩ := mem_image.1 hb
          exact hatom m₀ hm₀
      _ = #(M.image f) * (Ka * #M / Pi) := by rw [sum_const, nsmul_eq_mul]
  have h2 : Pi * #M ≤ Ka * #(M.image f) * #M := by
    have h3 : #(M.image f) * (Ka * #M / Pi) * Pi = Ka * #(M.image f) * #M := by
      field_simp
    nlinarith
  exact le_of_mul_le_mul_right h2 hM0

end Transfer

end ArithmeticRigidity.AssertionB
