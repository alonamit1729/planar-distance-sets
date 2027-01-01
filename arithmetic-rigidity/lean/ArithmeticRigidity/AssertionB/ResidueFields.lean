/-
Residues as elements of a field, for the map counts of Section 15.2 of Price's manuscript
(Hexagon 2612.03581v1).

Section 15: "A single large residue class gives a problem about affine lines in a finite-field
grid." "At a direct or reversing motion with at least two matches on `P₀`, write the affine action
on the new coordinates, interchanging the two inputs in the reversing case. ... Call the motion a
unit at this place if both are units. In that case it acts by affine bijections in the residues."

THIS FILE (Claude). Elsewhere first residues are compared by valuations (`SameRes`); here they
become elements of the residue field, so that incidence theorems over fields apply:
* `resFld 𝔭`: the residue field of the valuation ring of `K` at `𝔭` (the `𝔭`-integral elements);
  `ringChar_resFld`: its characteristic is `resChar 𝔭`, that of `𝓞 K/𝔭`.
* `redAt 𝔭 y`: the residue of a `𝔭`-integral `y` (`0` for the others). It is additive and
  multiplicative on integral elements (`redAt_add`, `redAt_mul`), two integral elements have the
  same residue exactly when their difference has valuation `< 1` (`redAt_eq_redAt_iff`), and a
  unit has a nonzero residue (`redAt_ne_zero`).
* `ncoord hK a z₀ 𝔭 c x = (σ_c x − z₀)/a`, the normalized coordinate, and `lab hK a z₀ 𝔭 c x`, its
  residue, the label of the point `x`. `nInt_iff`: `NInt` says that the normalized coordinate is
  integral; `lab_eq_lab_iff`: two such points have the same label exactly when they have the same
  first residue.
* `rslope`, `rshift`, `rmap`: the reduced affine map of a motion `g = (u, t)` of orientation `ε`
  from the source coordinate `e` to the target coordinate `e + ε`, as the pair (slope, intercept):
  `ncoord_omotion` writes the normalized coordinate of `g(x)` as `μ·ncoord(x) + τ` with
  `μ = σ_{e+ε}(u) a_e/a_{e+ε}`, a unit when `g` is a unit at `𝔭` (`val_rslope`), and `τ` integral
  as soon as `g` has one match between points with integral coordinates (`val_rshift_le`).
* `sameRes_iff_rmap`: for such a motion, `g(x)` has the first residue of `y` in the target
  coordinate exactly when the reduced map sends the label of `x` to the label of `y`.
-/
import ArithmeticRigidity.AssertionB.TestClasses

open Finset NumberField IsDedekindDomain

namespace ArithmeticRigidity.AssertionB

section Fields

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- The valuation ring of `K` at `𝔭`: the elements of valuation at most one. -/
noncomputable abbrev valRing (𝔭 : HeightOneSpectrum (𝓞 K)) : ValuationSubring K :=
  (𝔭.valuation K).valuationSubring

/-- The residue field of `K` at `𝔭`. -/
noncomputable abbrev resFld (𝔭 : HeightOneSpectrum (𝓞 K)) : Type :=
  IsLocalRing.ResidueField (valRing 𝔭)

/-- Equality in the residue field is decided classically. -/
noncomputable instance (𝔭 : HeightOneSpectrum (𝓞 K)) : DecidableEq (resFld 𝔭) :=
  Classical.decEq _

/-- Reduction at `𝔭`: the residue of a `𝔭`-integral element, `0` for the others. -/
noncomputable def redAt (𝔭 : HeightOneSpectrum (𝓞 K)) (y : K) : resFld 𝔭 :=
  if h : 𝔭.valuation K y ≤ 1 then
    IsLocalRing.residue (valRing 𝔭) ⟨y, (Valuation.mem_valuationSubring_iff _ _).2 h⟩
  else 0

theorem redAt_of_le {𝔭 : HeightOneSpectrum (𝓞 K)} {y : K} (h : 𝔭.valuation K y ≤ 1) :
    redAt 𝔭 y =
      IsLocalRing.residue (valRing 𝔭) ⟨y, (Valuation.mem_valuationSubring_iff _ _).2 h⟩ :=
  dite_eq_left h

/-- An element of the valuation ring is in its maximal ideal exactly when its valuation is
`< 1`. -/
theorem mem_maximalIdeal_valRing {𝔭 : HeightOneSpectrum (𝓞 K)} (b : valRing 𝔭) :
    b ∈ IsLocalRing.maximalIdeal (valRing 𝔭) ↔ 𝔭.valuation K b < 1 := by
  rw [ValuationSubring.valuation_lt_one_iff]
  exact ((Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one).symm

/-- Two integral elements have the same residue exactly when their difference has valuation
`< 1`. -/
theorem redAt_eq_redAt_iff {𝔭 : HeightOneSpectrum (𝓞 K)} {y y' : K} (hy : 𝔭.valuation K y ≤ 1)
    (hy' : 𝔭.valuation K y' ≤ 1) : redAt 𝔭 y = redAt 𝔭 y' ↔ 𝔭.valuation K (y - y') < 1 := by
  rw [redAt_of_le hy, redAt_of_le hy', ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    mem_maximalIdeal_valRing]
  rfl

theorem redAt_add {𝔭 : HeightOneSpectrum (𝓞 K)} {y y' : K} (hy : 𝔭.valuation K y ≤ 1)
    (hy' : 𝔭.valuation K y' ≤ 1) : redAt 𝔭 (y + y') = redAt 𝔭 y + redAt 𝔭 y' := by
  have h : 𝔭.valuation K (y + y') ≤ 1 := le_trans (Valuation.map_add _ _ _) (max_le hy hy')
  rw [redAt_of_le h, redAt_of_le hy, redAt_of_le hy', ← map_add]
  rfl

theorem redAt_mul {𝔭 : HeightOneSpectrum (𝓞 K)} {y y' : K} (hy : 𝔭.valuation K y ≤ 1)
    (hy' : 𝔭.valuation K y' ≤ 1) : redAt 𝔭 (y * y') = redAt 𝔭 y * redAt 𝔭 y' := by
  have h : 𝔭.valuation K (y * y') ≤ 1 := by
    rw [Valuation.map_mul]
    exact mul_le_one hy hy'
  rw [redAt_of_le h, redAt_of_le hy, redAt_of_le hy', ← map_mul]
  rfl

/-- A unit at `𝔭` has a nonzero residue. -/
theorem redAt_ne_zero {𝔭 : HeightOneSpectrum (𝓞 K)} {y : K} (h : 𝔭.valuation K y = 1) :
    redAt 𝔭 y ≠ 0 := by
  rw [redAt_of_le h.le, Ne, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_valRing]
  exact not_lt.2 h.ge

/-- The residue map of the integers, `𝓞 K → resFld 𝔭`. -/
noncomputable def intRes (𝔭 : HeightOneSpectrum (𝓞 K)) : 𝓞 K →+* resFld 𝔭 :=
  (IsLocalRing.residue (valRing 𝔭)).comp
    ((algebraMap (𝓞 K) K).codRestrict (valRing 𝔭) fun r =>
      (Valuation.mem_valuationSubring_iff _ _).2 (𝔭.valuation_le_one r))

theorem intRes_eq_zero_iff (𝔭 : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) :
    intRes 𝔭 r = 0 ↔ r ∈ 𝔭.asIdeal := by
  unfold intRes
  rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_valRing]
  exact 𝔭.valuation_lt_one_iff_mem r

/-- **The residue field has the characteristic of `𝓞 K/𝔭`**: `𝓞 K/𝔭` embeds in it. -/
theorem ringChar_resFld (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ringChar (resFld 𝔭) = resChar 𝔭.asIdeal := by
  have hker : ∀ r ∈ 𝔭.asIdeal, intRes 𝔭 r = 0 := fun r hr => (intRes_eq_zero_iff 𝔭 r).2 hr
  let φ : (𝓞 K ⧸ 𝔭.asIdeal) →+* resFld 𝔭 := Ideal.Quotient.lift 𝔭.asIdeal (intRes 𝔭) hker
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun z hz => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.Quotient.eq_zero_iff_mem, ← intRes_eq_zero_iff]
    exact hz
  have := charP_of_injective_ringHom hinj (ringChar (𝓞 K ⧸ 𝔭.asIdeal))
  exact ringChar.eq (resFld 𝔭) _

end Fields

section Labels

variable {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K)
  (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)

/-- The normalized coordinate `(σ_c x − z₀)/a` of a point at `𝔭`. -/
noncomputable def ncoord (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (x : K) : K :=
  (coordHom hK c x - z₀ 𝔭 c) / a 𝔭 c

/-- The label of a point at `𝔭` in the coordinate `c`: the residue of its normalized
coordinate. -/
noncomputable def lab (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (x : K) : resFld 𝔭 :=
  redAt 𝔭 (ncoord hK a z₀ 𝔭 c x)

/-- The slope of the reduced map of the motion `g = (u, t)` of orientation `ε` at `𝔭` from the
source coordinate `e` to the target coordinate `e + ε`: `σ_{e+ε}(u) a_e/a_{e+ε}`. -/
noncomputable def rslope (𝔭 : HeightOneSpectrum (𝓞 K)) (e ε : Fin 2) (g : K × K) : K :=
  coordHom hK (e + ε) g.1 * a 𝔭 e / a 𝔭 (e + ε)

/-- The intercept of the reduced map: `(σ_{e+ε}(u) z₀_e + σ_{e+ε}(t) − z₀_{e+ε})/a_{e+ε}`. -/
noncomputable def rshift (𝔭 : HeightOneSpectrum (𝓞 K)) (e ε : Fin 2) (g : K × K) : K :=
  (coordHom hK (e + ε) g.1 * z₀ 𝔭 e + coordHom hK (e + ε) g.2 - z₀ 𝔭 (e + ε)) / a 𝔭 (e + ε)

/-- **The reduced map** of a motion at `𝔭` as the pair (slope, intercept) of residues. -/
noncomputable def rmap (𝔭 : HeightOneSpectrum (𝓞 K)) (e ε : Fin 2) (g : K × K) :
    resFld 𝔭 × resFld 𝔭 :=
  (redAt 𝔭 (rslope hK a 𝔭 e ε g), redAt 𝔭 (rshift hK a z₀ 𝔭 e ε g))

variable {hK a z₀}

/-- `NInt` says that the normalized coordinate is integral. -/
theorem nInt_iff {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} (ha : a 𝔭 c ≠ 0) {x : K} :
    NInt hK a z₀ 𝔭 c x ↔ 𝔭.valuation K (ncoord hK a z₀ 𝔭 c x) ≤ 1 := by
  unfold NInt orderVector ncoord
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 ha)]

/-- `SameRes` says that the normalized coordinates differ by an element of valuation `< 1`. -/
theorem sameRes_iff_ncoord {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} (ha : a 𝔭 c ≠ 0)
    {x y : K} :
    SameRes hK a 𝔭 c x y ↔ 𝔭.valuation K (ncoord hK a z₀ 𝔭 c y - ncoord hK a z₀ 𝔭 c x) < 1 := by
  unfold SameRes orderVector ncoord
  rw [div_sub_div_same, sub_sub_sub_cancel_right, map_div₀,
    div_lt_one₀ ((Valuation.pos_iff _).2 ha)]

/-- **Labels and first residues**: two points with integral normalized coordinates have the same
label exactly when they have the same first residue. -/
theorem lab_eq_lab_iff {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} (ha : a 𝔭 c ≠ 0) {x y : K}
    (hx : NInt hK a z₀ 𝔭 c x) (hy : NInt hK a z₀ 𝔭 c y) :
    lab hK a z₀ 𝔭 c x = lab hK a z₀ 𝔭 c y ↔ SameRes hK a 𝔭 c x y := by
  unfold lab
  rw [redAt_eq_redAt_iff ((nInt_iff ha).1 hx) ((nInt_iff ha).1 hy), sameRes_iff_ncoord ha,
    Valuation.map_sub_swap]

omit [NumberField K] in
/-- **The affine action on normalized coordinates**: `ncoord_{e+ε}(g x) = μ ncoord_e(x) + τ`. -/
theorem ncoord_omotion {𝔭 : HeightOneSpectrum (𝓞 K)} (ha : ∀ c, a 𝔭 c ≠ 0) (e ε : Fin 2)
    (g : K × K) (x : K) :
    ncoord hK a z₀ 𝔭 (e + ε) (g.1 * coordHom hK ε x + g.2) =
      rslope hK a 𝔭 e ε g * ncoord hK a z₀ 𝔭 e x + rshift hK a z₀ 𝔭 e ε g := by
  have h1 := ha e
  have h2 := ha (e + ε)
  unfold ncoord rslope rshift
  rw [map_add, map_mul, coordHom_coordHom, fin_two_add_add]
  field_simp
  ring

/-- **The slope is a unit** when the motion is a unit at `𝔭`. -/
theorem val_rslope {𝔭 : HeightOneSpectrum (𝓞 K)} (ha : ∀ c, a 𝔭 c ≠ 0) (e : Fin 2) {ε : Fin 2}
    {g : K × K} (hu : ‖(g.1 : ℂ)‖ = 1) (hun : OUnit a 𝔭 ε g.1) :
    𝔭.valuation K (rslope hK a 𝔭 e ε g) = 1 := by
  have h := val_mul_of_oUnit (hK := hK) ha hu hun (e + ε)
  rw [fin_two_add_add] at h
  unfold rslope
  rw [map_div₀, map_mul, h, div_self ((Valuation.ne_zero_iff _).2 (ha _))]

/-- **The intercept is integral** as soon as the motion has one match between points with
integral normalized coordinates. -/
theorem val_rshift_le {𝔭 : HeightOneSpectrum (𝓞 K)} (ha : ∀ c, a 𝔭 c ≠ 0) {e ε : Fin 2}
    {g : K × K} (hu : ‖(g.1 : ℂ)‖ = 1) (hun : OUnit a 𝔭 ε g.1) {x : K}
    (hx : NInt hK a z₀ 𝔭 e x) (hgx : NInt hK a z₀ 𝔭 (e + ε) (g.1 * coordHom hK ε x + g.2)) :
    𝔭.valuation K (rshift hK a z₀ 𝔭 e ε g) ≤ 1 := by
  have h := ncoord_omotion (z₀ := z₀) (hK := hK) ha e ε g x
  have hμ := val_rslope (hK := hK) ha e hu hun
  have hτ : rshift hK a z₀ 𝔭 e ε g = ncoord hK a z₀ 𝔭 (e + ε) (g.1 * coordHom hK ε x + g.2) -
      rslope hK a 𝔭 e ε g * ncoord hK a z₀ 𝔭 e x := by
    rw [h]; ring
  rw [hτ]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ((nInt_iff (ha _)).1 hgx) ?_)
  rw [Valuation.map_mul, hμ, one_mul]
  exact (nInt_iff (ha _)).1 hx

/-- The reduced map of a unit motion has a nonzero slope. -/
theorem rmap_fst_ne_zero {𝔭 : HeightOneSpectrum (𝓞 K)} (ha : ∀ c, a 𝔭 c ≠ 0) (e : Fin 2)
    {ε : Fin 2} {g : K × K} (hu : ‖(g.1 : ℂ)‖ = 1) (hun : OUnit a 𝔭 ε g.1) :
    (rmap hK a z₀ 𝔭 e ε g).1 ≠ 0 :=
  redAt_ne_zero (val_rslope ha e hu hun)

/-- **A unit motion acts on labels by its reduced map**: if the motion is a unit at `𝔭` with
integral intercept, then for `x`, `y` with integral normalized coordinates in the source and target
coordinates, `g(x)` has the first residue of `y` exactly when `μ̄ ℓ(x) + τ̄ = ℓ(y)`. -/
theorem sameRes_iff_rmap {𝔭 : HeightOneSpectrum (𝓞 K)} (ha : ∀ c, a 𝔭 c ≠ 0) {e ε : Fin 2}
    {g : K × K} (hu : ‖(g.1 : ℂ)‖ = 1) (hun : OUnit a 𝔭 ε g.1)
    (hτ : 𝔭.valuation K (rshift hK a z₀ 𝔭 e ε g) ≤ 1) {x y : K} (hx : NInt hK a z₀ 𝔭 e x)
    (hy : NInt hK a z₀ 𝔭 (e + ε) y) :
    SameRes hK a 𝔭 (e + ε) (g.1 * coordHom hK ε x + g.2) y ↔
      (rmap hK a z₀ 𝔭 e ε g).1 * lab hK a z₀ 𝔭 e x + (rmap hK a z₀ 𝔭 e ε g).2 =
        lab hK a z₀ 𝔭 (e + ε) y := by
  have hμ := val_rslope (hK := hK) ha e hu hun
  have hx' := (nInt_iff (ha e)).1 hx
  have hμx : 𝔭.valuation K (rslope hK a 𝔭 e ε g * ncoord hK a z₀ 𝔭 e x) ≤ 1 := by
    rw [Valuation.map_mul, hμ, one_mul]
    exact hx'
  have hgx : NInt hK a z₀ 𝔭 (e + ε) (g.1 * coordHom hK ε x + g.2) := by
    rw [nInt_iff (ha _), ncoord_omotion ha]
    exact le_trans (Valuation.map_add _ _ _) (max_le hμx hτ)
  rw [← lab_eq_lab_iff (ha _) hgx hy]
  unfold lab rmap
  rw [ncoord_omotion ha, redAt_add hμx hτ, redAt_mul hμ.le hx']

end Labels

end ArithmeticRigidity.AssertionB
