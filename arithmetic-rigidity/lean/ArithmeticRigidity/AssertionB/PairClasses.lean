/-
The end of Section 12.3 of Price's manuscript (Hexagon 2612.03581v1): from the atom bound (12.4)
to the joint test at first residues for one pair of rectangles.

"Let `r_I` be the number of first residue vectors on `I` of the source labels. [...] so the
multipliers of `M` take at most `S^{O_C(1)} r_I²` values on `I`; with (12.4),
`∏_{i ∈ I} p_i ≤ S^{O_C(1)} r_I²` (12.5). Lemma 5.3 then gives `∏_{i ∈ J} p_i ≤ 8^b S^{O_C(1)} r_J`,
and (11.6) at first residues gives the joint test." (Section 12.3)

THIS FILE (Claude).
* `fres`, `sres`: the first residues of a point, and of the multiplier of a comparison relative to
  the reference comparison, at one chosen coordinate `c 𝔭` of each place.
* `lab1`, `piLab1`, `resVec`, `twist1`: labels reduced to depth `1` at the chosen coordinates,
  first residues in `K/𝔪`, and multiplication there; `resVec_restr_fres`, `piLab1_dmul`,
  `resVec_mul`: they match.
* `motSlope_eq_ratio`, `sres_restr_eq`: the multiplier is the ratio of the normalized
  differences, so its first residues are functions of those of the differences.
* `card_image_piLab1_eq`: the first residue vectors on `I` are the labels at depth `1` on the
  chosen coordinates of `I` and `0` elsewhere, where the comparability of Section 11.5 applies.
* `pair_class_le`: **(12.5), Lemma 5.3 and (11.6)**: every joint class at first residues of the
  source side has at most `8^b K^{13} M K_x |X| / ∏_{𝔭 ∈ J} p_𝔭` points.
-/
import ArithmeticRigidity.AssertionB.FirstResidues

open Finset NumberField IsDedekindDomain
open scoped WithZero Pointwise

namespace ArithmeticRigidity.AssertionB

section Concrete

open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {J : Finset (HeightOneSpectrum (𝓞 K))}

/-- The first residues of a point at the coordinates `c 𝔭`. -/
noncomputable def fres (hK : ConjStable K) (J : Finset (HeightOneSpectrum (𝓞 K)))
    (a z : HeightOneSpectrum (𝓞 K) → Fin 2 → K) (c : HeightOneSpectrum (𝓞 K) → Fin 2) (x : K) :
    (i : ↥J) → resFld i.1 :=
  fun i => lab hK a z i.1 (c i.1) x

/-- The first residues of the multiplier of a comparison at the coordinates `c 𝔭`, relative to the
reference comparison `q₀`. -/
noncomputable def sres (hK : ConjStable K) (J : Finset (HeightOneSpectrum (𝓞 K)))
    (a a' : HeightOneSpectrum (𝓞 K) → Fin 2 → K) (c : HeightOneSpectrum (𝓞 K) → Fin 2)
    (q₀ q : (K × K) × (K × K)) : (i : ↥J) → resFld i.1 :=
  fun i => redAt i.1 (motSlope hK a a' (motK q) (i, c i.1) / motSlope hK a a' (motK q₀) (i, c i.1))

variable {h : ↥J × Fin 2 → ℕ}

/-- A label reduced to depth `1` at the coordinate `c i` of the place `i`. -/
noncomputable def lab1 (c : HeightOneSpectrum (𝓞 K) → Fin 2) (hh : ∀ k : ↥J × Fin 2, 1 ≤ h k)
    (i : ↥J) :
    ((k : ↥J × Fin 2) → K ⧸ depthSubgroup (k.1.1.valuation K) (h k)) →+
      K ⧸ depthSubgroup (i.1.valuation K) 1 :=
  (QuotientAddGroup.map (depthSubgroup (i.1.valuation K) (h (i, c i.1) : ℤ))
    (depthSubgroup (i.1.valuation K) 1) (AddMonoidHom.id K)
    fun _ hy => depthSubgroup_anti (i.1.valuation K) (by exact_mod_cast hh (i, c i.1)) hy).comp
    (Pi.evalAddMonoidHom (fun k : ↥J × Fin 2 => K ⧸ depthSubgroup (k.1.1.valuation K) (h k))
      (i, c i.1))

theorem lab1_mk (c : HeightOneSpectrum (𝓞 K) → Fin 2) (hh : ∀ k : ↥J × Fin 2, 1 ≤ h k)
    (i : ↥J) {g : (k : ↥J × Fin 2) → K ⧸ depthSubgroup (k.1.1.valuation K) (h k)} {y : K}
    (hy : g (i, c i.1) = (y : K ⧸ depthSubgroup (i.1.valuation K) (h (i, c i.1) : ℤ))) :
    lab1 c hh i g = (y : K ⧸ depthSubgroup (i.1.valuation K) 1) := by
  show QuotientAddGroup.map (depthSubgroup (i.1.valuation K) (h (i, c i.1) : ℤ))
    (depthSubgroup (i.1.valuation K) 1) (AddMonoidHom.id K)
    (fun _ hy => depthSubgroup_anti (i.1.valuation K) (by exact_mod_cast hh (i, c i.1)) hy)
    (g (i, c i.1)) = _
  rw [hy]
  rfl

/-- Labels reduced to depth `1` at the chosen coordinates of the places of `I`, `0` elsewhere. -/
noncomputable def piLab1 (c : HeightOneSpectrum (𝓞 K) → Fin 2)
    (hh : ∀ k : ↥J × Fin 2, 1 ≤ h k) (I : Finset ↥J) :
    ((k : ↥J × Fin 2) → K ⧸ depthSubgroup (k.1.1.valuation K) (h k)) →+
      ((i : ↥J) → K ⧸ depthSubgroup (i.1.valuation K) 1) :=
  AddMonoidHom.pi fun i => if i ∈ I then lab1 c hh i else 0

theorem piLab1_apply (c : HeightOneSpectrum (𝓞 K) → Fin 2) (hh : ∀ k : ↥J × Fin 2, 1 ≤ h k)
    (I : Finset ↥J) (g : (k : ↥J × Fin 2) → K ⧸ depthSubgroup (k.1.1.valuation K) (h k))
    (i : ↥J) : piLab1 c hh I g i = if i ∈ I then lab1 c hh i g else 0 := by
  unfold piLab1
  by_cases hi : i ∈ I
  · simp [hi]
  · simp [hi]

/-- First residue vectors in `K/𝔪`. -/
noncomputable def resVec (J : Finset (HeightOneSpectrum (𝓞 K))) :
    ((i : ↥J) → resFld i.1) →+ ((i : ↥J) → K ⧸ depthSubgroup (i.1.valuation K) 1) :=
  AddMonoidHom.pi fun i => (resEmb i.1).comp (Pi.evalAddMonoidHom (fun i : ↥J => resFld i.1) i)

theorem resVec_apply (f : (i : ↥J) → resFld i.1) (i : ↥J) : resVec J f i = resEmb i.1 (f i) :=
  rfl

theorem resVec_injective : Function.Injective (resVec J) := fun _ _ hfg =>
  funext fun i => resEmb_injective i.1 (congrFun hfg i)

/-- Multiplication in `K/𝔪` at the chosen coordinates. -/
noncomputable def twist1 (J : Finset (HeightOneSpectrum (𝓞 K)))
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) (μ : ↥J × Fin 2 → K) :
    ((i : ↥J) → K ⧸ depthSubgroup (i.1.valuation K) 1) →+
      ((i : ↥J) → K ⧸ depthSubgroup (i.1.valuation K) 1) :=
  AddMonoidHom.pi fun i => (mulDepth (i.1.valuation K) 1 (μ (i, c i.1))).comp
    (Pi.evalAddMonoidHom (fun i : ↥J => K ⧸ depthSubgroup (i.1.valuation K) 1) i)

theorem twist1_apply (c : HeightOneSpectrum (𝓞 K) → Fin 2) (μ : ↥J × Fin 2 → K)
    (w : (i : ↥J) → K ⧸ depthSubgroup (i.1.valuation K) 1) (i : ↥J) :
    twist1 J c μ w i = mulDepth (i.1.valuation K) 1 (μ (i, c i.1)) (w i) := rfl

/-- **First residues are labels modulo `𝔪`.** -/
theorem resVec_restr_fres {a z : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) (hh : ∀ k : ↥J × Fin 2, 1 ≤ h k) (I : Finset ↥J)
    {x : K} (hx : ∀ i : ↥J, i.1.valuation K (ncoord hK a z i.1 (c i.1) x) ≤ 1) :
    resVec J (restrTo I (fres hK J a z c x)) =
      piLab1 c hh I (jlab hK J a z (fun k => (h k : ℤ)) x) := by
  funext i
  rw [resVec_apply, piLab1_apply, restrTo_apply]
  by_cases hi : i ∈ I
  · simp only [hi, ↓reduceIte]
    rw [lab1_mk c hh i (y := ncoord hK a z i.1 (c i.1) x) rfl]
    exact resEmb_redAt (hx i)
  · simp only [hi, ↓reduceIte, map_zero]

/-- **Multiplying labels, then reducing** is reducing, then multiplying. -/
theorem piLab1_dmul (c : HeightOneSpectrum (𝓞 K) → Fin 2) (hh : ∀ k : ↥J × Fin 2, 1 ≤ h k)
    (I : Finset ↥J) {μ : ↥J × Fin 2 → K} (hμ : ∀ k : ↥J × Fin 2, k.1.1.valuation K (μ k) ≤ 1)
    (g : (k : ↥J × Fin 2) → K ⧸ depthSubgroup (k.1.1.valuation K) (h k)) :
    piLab1 c hh I (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) (fun k => (h k : ℤ)) μ g) =
      twist1 J c μ (piLab1 c hh I g) := by
  funext i
  rw [twist1_apply, piLab1_apply, piLab1_apply]
  by_cases hi : i ∈ I
  · simp only [hi, ↓reduceIte]
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (g (i, c i.1))
    have h1 : dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) (fun k => (h k : ℤ)) μ g (i, c i.1) =
        ((μ (i, c i.1) * y : K) : K ⧸ depthSubgroup (i.1.valuation K) (h (i, c i.1) : ℤ)) := by
      rw [dmul_apply, ← hy]
      exact mulDepth_mk (hμ (i, c i.1)) y
    rw [lab1_mk c hh i h1, lab1_mk c hh i hy.symm, mulDepth_mk (hμ (i, c i.1))]
  · simp only [hi, ↓reduceIte, map_zero]

/-- **Multiplying first residues** is multiplying in `K/𝔪`. -/
theorem resVec_mul (c : HeightOneSpectrum (𝓞 K) → Fin 2) {μ : ↥J × Fin 2 → K}
    (hμ : ∀ k : ↥J × Fin 2, k.1.1.valuation K (μ k) ≤ 1) (f : (i : ↥J) → resFld i.1) :
    resVec J ((fun i : ↥J => redAt i.1 (μ (i, c i.1))) * f) = twist1 J c μ (resVec J f) := by
  funext i
  rw [twist1_apply, resVec_apply, resVec_apply, Pi.mul_apply]
  exact resEmb_mul (hμ (i, c i.1)) (f i)

omit [NumberField K] in
/-- **The multiplier of a comparison is the ratio of the normalized differences**:
`σ_c((x′ − y′)/(x − y)) a/a′ =`
`((σ_c x′ − z′)/a′ − (σ_c y′ − z′)/a′)/((σ_c x − z)/a − (σ_c y − z)/a)`. -/
theorem motSlope_eq_ratio {a z a' z' : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
    {q : (K × K) × (K × K)} (hne : q.1.1 ≠ q.1.2) (k : ↥J × Fin 2) (ha : a k.1.1 k.2 ≠ 0)
    (ha' : a' k.1.1 k.2 ≠ 0) :
    motSlope hK a a' (motK q) k =
      (ncoord hK a' z' k.1.1 k.2 q.2.1 - ncoord hK a' z' k.1.1 k.2 q.2.2) /
        (ncoord hK a z k.1.1 k.2 q.1.1 - ncoord hK a z k.1.1 k.2 q.1.2) := by
  have hd : coordHom hK k.2 q.1.1 - coordHom hK k.2 q.1.2 ≠ 0 := by
    rw [sub_ne_zero]
    exact fun e => hne ((coordHom hK k.2).injective e)
  have e1 : ncoord hK a' z' k.1.1 k.2 q.2.1 - ncoord hK a' z' k.1.1 k.2 q.2.2 =
      (coordHom hK k.2 q.2.1 - coordHom hK k.2 q.2.2) / a' k.1.1 k.2 := by
    simp only [ncoord]
    ring
  have e2 : ncoord hK a z k.1.1 k.2 q.1.1 - ncoord hK a z k.1.1 k.2 q.1.2 =
      (coordHom hK k.2 q.1.1 - coordHom hK k.2 q.1.2) / a k.1.1 k.2 := by
    simp only [ncoord]
    ring
  rw [e1, e2]
  simp only [motSlope, motK, map_div₀, map_sub]
  field_simp

/-- A normalized difference across a rectangle is a unit. -/
theorem val_ncoord_sub {a z : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
    {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} (ha : a 𝔭 c ≠ 0) {x y : K}
    (hxy : 𝔭.valuation K (coordHom hK c x - coordHom hK c y) = 𝔭.valuation K (a 𝔭 c)) :
    𝔭.valuation K (ncoord hK a z 𝔭 c x - ncoord hK a z 𝔭 c y) = 1 := by
  have e : ncoord hK a z 𝔭 c x - ncoord hK a z 𝔭 c y =
      (coordHom hK c x - coordHom hK c y) / a 𝔭 c := by
    simp only [ncoord]
    ring
  rw [e, map_div₀, hxy, div_self]
  exact (Valuation.ne_zero_iff _).2 ha

/-- The two sides of a comparison across two rectangles are distinct points. -/
theorem ne_of_mem_cmpBetween {a : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {A B A' B' : Finset K}
    (i : ↥J) (ha : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0)
    (hx : ∀ k : ↥J × Fin 2, ∀ x ∈ A, ∀ y ∈ B,
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) = k.1.1.valuation K (a k.1.1 k.2))
    {q : (K × K) × (K × K)} (hq : q ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B')) : q.1.1 ≠ q.1.2 := by
  intro e
  obtain ⟨h1, -, -⟩ := mem_cmpBetween.1 hq
  obtain ⟨hxA, hyB⟩ := mem_product.1 h1
  have h2 := hx (i, 0) _ hxA _ hyB
  rw [e, sub_self, Valuation.map_zero] at h2
  exact ha (i, 0) ((Valuation.zero_iff _).1 h2.symm)

/-- **At the coordinate `1` the multiplier ratio is inverted** (`μ₀μ₁` does not depend on the
comparison), so the first residues at the chosen coordinates are those at the coordinate `0`,
inverted where `c = 1`. -/
theorem sres_eq {a a' : HeightOneSpectrum (𝓞 K) → Fin 2 → K} (c : HeightOneSpectrum (𝓞 K) → Fin 2)
    {A B A' B' : Finset K} (ha : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0)
    (ha' : ∀ k : ↥J × Fin 2, a' k.1.1 k.2 ≠ 0)
    (hx : ∀ k : ↥J × Fin 2, ∀ x ∈ A, ∀ y ∈ B,
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) = k.1.1.valuation K (a k.1.1 k.2))
    (hx' : ∀ k : ↥J × Fin 2, ∀ x ∈ A', ∀ y ∈ B',
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a' k.1.1 k.2))
    {q₀ q : (K × K) × (K × K)} (hq₀ : q₀ ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B'))
    (hq : q ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B')) (i : ↥J) :
    sres hK J a a' c q₀ q i =
      if c i.1 = 0 then mres hK a a' q₀ q i else (mres hK a a' q₀ q i)⁻¹ := by
  have hunit : ∀ q ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B'), ∀ c' : Fin 2,
      i.1.valuation K (motSlope hK a a' (motK q) (i, c')) = 1 := fun q hq c' =>
    (val_motK_unit (ha (i, c')) (ha' (i, c')) (hx (i, c')) (hx' (i, c')) hq).1
  have h01 : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
  rcases h01 (c i.1) with hc | hc
  · simp only [sres, mres, hc, ↓reduceIte]
  · have hc' : c i.1 ≠ 0 := by rw [hc]; decide
    simp only [sres, mres, hc', ↓reduceIte]
    rw [hc]
    obtain ⟨-, -, hd⟩ := mem_cmpBetween.1 hq
    obtain ⟨-, -, hd₀⟩ := mem_cmpBetween.1 hq₀
    have e1 := motSlope_mul (hK := hK) (a := a) (a' := a') (ne_of_mem_cmpBetween i ha hx hq) hd i
    have e0 := motSlope_mul (hK := hK) (a := a) (a' := a') (ne_of_mem_cmpBetween i ha hx hq₀) hd₀ i
    have hu := hunit q hq 0
    have hu₀ := hunit q₀ hq₀ 0
    have hu1 := hunit q₀ hq₀ 1
    have n0 : motSlope hK a a' (motK q) (i, 0) ≠ 0 := (Valuation.ne_zero_iff _).1 (by
      rw [hu]; exact one_ne_zero)
    have n1 : motSlope hK a a' (motK q₀) (i, 0) ≠ 0 := (Valuation.ne_zero_iff _).1 (by
      rw [hu₀]; exact one_ne_zero)
    have n2 : motSlope hK a a' (motK q₀) (i, 1) ≠ 0 := (Valuation.ne_zero_iff _).1 (by
      rw [hu1]; exact one_ne_zero)
    have key : motSlope hK a a' (motK q) (i, 1) / motSlope hK a a' (motK q₀) (i, 1) =
        (motSlope hK a a' (motK q) (i, 0) / motSlope hK a a' (motK q₀) (i, 0))⁻¹ := by
      rw [inv_div, div_eq_div_iff n2 n0]
      linear_combination e1 - e0
    rw [key, redAt_inv_of_val_eq_one]
    rw [map_div₀, hu, hu₀, div_one]

/-- `restrTo I f = restrTo I g` exactly when `f` and `g` agree on `I`. -/
theorem restrTo_eq_restrTo_iff {f g : (i : ↥J) → resFld i.1} {I : Finset ↥J} :
    restrTo I f = restrTo I g ↔ ∀ i ∈ I, f i = g i := by
  constructor
  · intro e i hi
    have h1 := congrFun e i
    simp only [restrTo_apply, hi, ↓reduceIte] at h1
    exact h1
  · intro e
    funext i
    rw [restrTo_apply, restrTo_apply]
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte]
      exact e i hi
    · simp only [hi, ↓reduceIte]

/-- **Atoms of the chosen first residues are atoms of the first residues at `0`**, at the
vector inverted where `c = 1`. -/
theorem card_satom_eq {a a' : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) {q₀ : (K × K) × (K × K)}
    {M : Finset ((K × K) × (K × K))}
    (hsm : ∀ m ∈ M, ∀ i : ↥J, sres hK J a a' c q₀ m i =
      if c i.1 = 0 then mres hK a a' q₀ m i else (mres hK a a' q₀ m i)⁻¹)
    (I : Finset ↥J) (v : (i : ↥J) → resFld i.1) :
    #(M.filter fun m => restrTo I (sres hK J a a' c q₀ m) = restrTo I v) =
      #(M.filter fun m => restrTo I (mres hK a a' q₀ m) =
        restrTo I (fun i : ↥J => if c i.1 = 0 then v i else (v i)⁻¹)) := by
  refine congrArg Finset.card (filter_congr fun m hm => ?_)
  rw [restrTo_eq_restrTo_iff, restrTo_eq_restrTo_iff]
  refine forall₂_congr fun i _ => ?_
  rw [hsm m hm i]
  by_cases hc : c i.1 = 0
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte]
    exact inv_eq_iff_eq_inv

/-- The ratio of two difference vectors on `I`, over `κ`. -/
noncomputable def resRatio (κ : (i : ↥J) → resFld i.1) (I : Finset ↥J)
    (d d' : (i : ↥J) → resFld i.1) : (i : ↥J) → resFld i.1 :=
  fun i => if i ∈ I then d' i / d i / κ i else 0

/-- **The first residues of the multiplier on `I`** are those of the differences of the target
pair over those of the source pair, over those of the reference multiplier. -/
theorem sres_restr_eq {a z a' z' : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) {A B A' B' : Finset K}
    (ha : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0) (ha' : ∀ k : ↥J × Fin 2, a' k.1.1 k.2 ≠ 0)
    (hint : ∀ k : ↥J × Fin 2, ∀ x ∈ A ∪ B, k.1.1.valuation K (ncoord hK a z k.1.1 k.2 x) ≤ 1)
    (hint' : ∀ k : ↥J × Fin 2, ∀ x ∈ A' ∪ B',
      k.1.1.valuation K (ncoord hK a' z' k.1.1 k.2 x) ≤ 1)
    (hx : ∀ k : ↥J × Fin 2, ∀ x ∈ A, ∀ y ∈ B,
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) = k.1.1.valuation K (a k.1.1 k.2))
    (hx' : ∀ k : ↥J × Fin 2, ∀ x ∈ A', ∀ y ∈ B',
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a' k.1.1 k.2))
    {q₀ q : (K × K) × (K × K)} (hq₀ : q₀ ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B'))
    (hq : q ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B')) (I : Finset ↥J) :
    restrTo I (sres hK J a a' c q₀ q) =
      resRatio (fun i : ↥J => redAt i.1 (motSlope hK a a' (motK q₀) (i, c i.1))) I
        (restrTo I (fres hK J a z c q.1.1) - restrTo I (fres hK J a z c q.1.2))
        (restrTo I (fres hK J a' z' c q.2.1) - restrTo I (fres hK J a' z' c q.2.2)) := by
  obtain ⟨h1, h2, -⟩ := mem_cmpBetween.1 hq
  obtain ⟨hxA, hyB⟩ := mem_product.1 h1
  obtain ⟨hxA', hyB'⟩ := mem_product.1 h2
  funext i
  simp only [restrTo_apply, resRatio, Pi.sub_apply]
  by_cases hi : i ∈ I
  · simp only [hi, ↓reduceIte]
    have hu₀ : i.1.valuation K (motSlope hK a a' (motK q₀) (i, c i.1)) = 1 :=
      (val_motK_unit (ha (i, c i.1)) (ha' (i, c i.1)) (hx (i, c i.1)) (hx' (i, c i.1)) hq₀).1
    have hu : i.1.valuation K (motSlope hK a a' (motK q) (i, c i.1)) = 1 :=
      (val_motK_unit (ha (i, c i.1)) (ha' (i, c i.1)) (hx (i, c i.1)) (hx' (i, c i.1)) hq).1
    have hD := val_ncoord_sub (z := z) (ha (i, c i.1)) (hx (i, c i.1) _ hxA _ hyB)
    have hN := val_ncoord_sub (z := z') (ha' (i, c i.1)) (hx' (i, c i.1) _ hxA' _ hyB')
    have hne := ne_of_mem_cmpBetween i ha hx hq
    simp only [sres, fres, lab]
    rw [redAt_div_of_val_eq_one hu hu₀,
      motSlope_eq_ratio (z := z) (z' := z') hne (i, c i.1) (ha _) (ha' _),
      redAt_div_of_val_eq_one hN hD,
      redAt_sub (hint' (i, c i.1) _ (mem_union_left _ hxA'))
        (hint' (i, c i.1) _ (mem_union_right _ hyB')),
      redAt_sub (hint (i, c i.1) _ (mem_union_left _ hxA))
        (hint (i, c i.1) _ (mem_union_right _ hyB))]
  · simp only [hi, ↓reduceIte]

/-- The depths `1` at the chosen coordinates of the places of `I`, `0` elsewhere. -/
noncomputable def firstDepth (c : HeightOneSpectrum (𝓞 K) → Fin 2) (I : Finset ↥J) :
    ↥J × Fin 2 → ℤ :=
  fun k => if k.1 ∈ I ∧ k.2 = c k.1.1 then 1 else 0

/-- Joint labels agree when the normalized coordinates agree to the depths. -/
theorem jlab_eq_jlab_iff {a z : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {δ : ↥J × Fin 2 → ℤ}
    {x x' : K} :
    jlab hK J a z δ x = jlab hK J a z δ x' ↔ ∀ k : ↥J × Fin 2,
      k.1.1.valuation K (-ncoord hK a z k.1.1 k.2 x + ncoord hK a z k.1.1 k.2 x') ≤
        depthBound (δ k) := by
  simp only [jlab, funext_iff, QuotientAddGroup.eq, mem_depthSubgroup]

/-- **Labels reduced to first residues on `I`** agree exactly when the labels at the depths
`firstDepth c I` agree, for integral points. -/
theorem piLab1_eq_iff {a z : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) (hh : ∀ k : ↥J × Fin 2, 1 ≤ h k) (I : Finset ↥J)
    {x x' : K} (hx : ∀ k : ↥J × Fin 2, k.1.1.valuation K (ncoord hK a z k.1.1 k.2 x) ≤ 1)
    (hx' : ∀ k : ↥J × Fin 2, k.1.1.valuation K (ncoord hK a z k.1.1 k.2 x') ≤ 1) :
    piLab1 c hh I (jlab hK J a z (fun k => (h k : ℤ)) x) =
        piLab1 c hh I (jlab hK J a z (fun k => (h k : ℤ)) x') ↔
      jlab hK J a z (firstDepth c I) x = jlab hK J a z (firstDepth c I) x' := by
  rw [jlab_eq_jlab_iff]
  have hlab : ∀ (y : K) (i : ↥J), lab1 c hh i (jlab hK J a z (fun k => (h k : ℤ)) y) =
      (ncoord hK a z i.1 (c i.1) y : K ⧸ depthSubgroup (i.1.valuation K) 1) :=
    fun y i => lab1_mk c hh i rfl
  constructor
  · intro e
    rintro ⟨i, c'⟩
    by_cases hk : i ∈ I ∧ c' = c i.1
    · obtain ⟨hi, rfl⟩ := hk
      have h1 := congrFun e i
      rw [piLab1_apply, piLab1_apply] at h1
      simp only [hi, ↓reduceIte, hlab] at h1
      rw [QuotientAddGroup.eq, mem_depthSubgroup] at h1
      have hd : firstDepth c I (i, c i.1) = 1 := by simp [firstDepth, hi]
      rw [hd]
      exact h1
    · have hd : firstDepth c I (i, c') = 0 := by
        unfold firstDepth
        split_ifs with h2
        · exact absurd h2 hk
        · rfl
      rw [hd, depthBound_zero]
      calc _ ≤ max (i.1.valuation K (-ncoord hK a z i.1 c' x))
            (i.1.valuation K (ncoord hK a z i.1 c' x')) := Valuation.map_add _ _ _
        _ ≤ 1 := max_le (by rw [Valuation.map_neg]; exact hx (i, c')) (hx' (i, c'))
  · intro e
    funext i
    rw [piLab1_apply, piLab1_apply]
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte, hlab]
      rw [QuotientAddGroup.eq, mem_depthSubgroup]
      have h1 := e (i, c i.1)
      have hd : firstDepth c I (i, c i.1) = 1 := by simp [firstDepth, hi]
      rw [hd] at h1
      exact h1
    · simp only [hi, ↓reduceIte]

/-- **First residue vectors on `I` and labels at the depths `firstDepth c I`** are equally many,
for integral points. -/
theorem card_image_piLab1_eq {a z : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) (hh : ∀ k : ↥J × Fin 2, 1 ≤ h k) (I : Finset ↥J)
    {A : Finset K}
    (hint : ∀ k : ↥J × Fin 2, ∀ x ∈ A, k.1.1.valuation K (ncoord hK a z k.1.1 k.2 x) ≤ 1) :
    #((A.image (jlab hK J a z fun k => (h k : ℤ))).image (piLab1 c hh I)) =
      #(A.image (jlab hK J a z (firstDepth c I))) := by
  rw [image_image]
  exact card_image_eq_of_iff A _ _ fun x hx x' hx' =>
    piLab1_eq_iff c hh I (fun k => hint k x hx) (fun k => hint k x' hx')

/-- `|E_I| = |π_I X|`: first residue vectors on `I` and labels reduced to them. -/
theorem card_fres_restr_eq {a z : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) (hh : ∀ k : ↥J × Fin 2, 1 ≤ h k) (I : Finset ↥J)
    {A : Finset K}
    (hint : ∀ k : ↥J × Fin 2, ∀ x ∈ A, k.1.1.valuation K (ncoord hK a z k.1.1 k.2 x) ≤ 1) :
    #((A.image (fres hK J a z c)).image (restrTo I)) =
      #((A.image (jlab hK J a z fun k => (h k : ℤ))).image (piLab1 c hh I)) :=
  card_restr_eq resVec_injective fun x hx =>
    resVec_restr_fres c hh I fun i => hint (i, c i.1) x hx

/-- `|E_I − E′_I| ≤ K⁵|E_I|` for the first residue vectors of the two sides of a rectangle. -/
theorem card_fres_sub_le {a z : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) (hh : ∀ k : ↥J × Fin 2, 1 ≤ h k) (I : Finset ↥J)
    {A B : Finset K} (hAne : A.Nonempty)
    (hint : ∀ k : ↥J × Fin 2, ∀ x ∈ A ∪ B, k.1.1.valuation K (ncoord hK a z k.1.1 k.2 x) ≤ 1)
    {Kx : ℝ}
    (hXX : (#(A.image (jlab hK J a z fun k => (h k : ℤ)) -
      A.image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤
        Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ))))
    (hXY : (#(A.image (jlab hK J a z fun k => (h k : ℤ)) -
      B.image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤
        Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ)))) :
    (#((A.image (fres hK J a z c)).image (restrTo I) -
        (B.image (fres hK J a z c)).image (restrTo I)) : ℝ) ≤
      Kx ^ 5 * #((A.image (fres hK J a z c)).image (restrTo I)) := by
  have hA : ∀ x ∈ A, resVec J (restrTo I (fres hK J a z c x)) =
      piLab1 c hh I (jlab hK J a z (fun k => (h k : ℤ)) x) := fun x hx =>
    resVec_restr_fres c hh I fun i => hint (i, c i.1) x (mem_union_left _ hx)
  have hB : ∀ x ∈ B, resVec J (restrTo I (fres hK J a z c x)) =
      piLab1 c hh I (jlab hK J a z (fun k => (h k : ℤ)) x) := fun x hx =>
    resVec_restr_fres c hh I fun i => hint (i, c i.1) x (mem_union_right _ hx)
  rw [card_restr_sub_eq resVec_injective hA hB, card_restr_eq resVec_injective hA]
  exact card_image_sub_snd_le (piLab1 c hh I) (hAne.image _) hXX hXY

/-- `|E_I − E_I| ≤ K³|E_I|`. -/
theorem card_fres_sub_self_le {a z : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) (hh : ∀ k : ↥J × Fin 2, 1 ≤ h k) (I : Finset ↥J)
    {A : Finset K} (hAne : A.Nonempty)
    (hint : ∀ k : ↥J × Fin 2, ∀ x ∈ A, k.1.1.valuation K (ncoord hK a z k.1.1 k.2 x) ≤ 1)
    {Kx : ℝ}
    (hXX : (#(A.image (jlab hK J a z fun k => (h k : ℤ)) -
      A.image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤
        Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ)))) :
    (#((A.image (fres hK J a z c)).image (restrTo I) -
        (A.image (fres hK J a z c)).image (restrTo I)) : ℝ) ≤
      Kx ^ 3 * #((A.image (fres hK J a z c)).image (restrTo I)) := by
  have hA : ∀ x ∈ A, resVec J (restrTo I (fres hK J a z c x)) =
      piLab1 c hh I (jlab hK J a z (fun k => (h k : ℤ)) x) := fun x hx =>
    resVec_restr_fres c hh I fun i => hint (i, c i.1) x hx
  rw [card_restr_sub_eq resVec_injective hA hA, card_restr_eq resVec_injective hA]
  exact card_image_sub_self_le (piLab1 c hh I) (hAne.image _) hXX

/-- **(11.7) at first residues**: `|E_I − s E_I| ≤ K_s K⁴|E_I|` for the first residues `s` of the
multiplier ratio of a comparison. -/
theorem card_fres_twist_le {a z a' : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) (hh : ∀ k : ↥J × Fin 2, 1 ≤ h k) (I : Finset ↥J)
    {A : Finset K} (hAne : A.Nonempty)
    (hint : ∀ k : ↥J × Fin 2, ∀ x ∈ A, k.1.1.valuation K (ncoord hK a z k.1.1 k.2 x) ≤ 1)
    {q₀ q : (K × K) × (K × K)}
    (hμ : ∀ k : ↥J × Fin 2, k.1.1.valuation K
      (motSlope hK a a' (motK q) k / motSlope hK a a' (motK q₀) k) ≤ 1)
    {Kx Ks : ℝ}
    (hXX : (#(A.image (jlab hK J a z fun k => (h k : ℤ)) -
      A.image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤
        Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ))))
    (hs : (#(A.image (jlab hK J a z fun k => (h k : ℤ)) -
      (A.image (jlab hK J a z fun k => (h k : ℤ))).image
        (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) (fun k => (h k : ℤ))
          fun k => motSlope hK a a' (motK q) k / motSlope hK a a' (motK q₀) k)) : ℝ) ≤
        Ks * #(A.image (jlab hK J a z fun k => (h k : ℤ)))) :
    (#((A.image (fres hK J a z c)).image (restrTo I) -
      ((A.image (fres hK J a z c)).image (restrTo I)).image (sres hK J a a' c q₀ q * ·)) : ℝ) ≤
        Ks * Kx ^ 4 * #((A.image (fres hK J a z c)).image (restrTo I)) := by
  have hA : ∀ x ∈ A, resVec J (restrTo I (fres hK J a z c x)) =
      piLab1 c hh I (jlab hK J a z (fun k => (h k : ℤ)) x) := fun x hx =>
    resVec_restr_fres c hh I fun i => hint (i, c i.1) x hx
  have hσ : ∀ f, resVec J (sres hK J a a' c q₀ q * f) =
      twist1 J c (fun k => motSlope hK a a' (motK q) k / motSlope hK a a' (motK q₀) k)
        (resVec J f) :=
    resVec_mul (μ := fun k => motSlope hK a a' (motK q) k / motSlope hK a a' (motK q₀) k) c hμ
  rw [card_restr_twist_eq resVec_injective hA (piLab1_dmul c hh I hμ) hσ,
    card_restr_eq resVec_injective hA]
  exact card_image_sub_twist_le (piLab1 c hh I) _ (hAne.image _) hXX hs

/-- **Comparability at first residues** (Section 11.5): `|E′_I| ≤ K_c |E_I|` when the labels at
the depths `firstDepth c I` are comparable. -/
theorem card_fres_restr_cmp_le {a z a' z' : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) {h' : ↥J × Fin 2 → ℕ}
    (hh : ∀ k : ↥J × Fin 2, 1 ≤ h k) (hh' : ∀ k : ↥J × Fin 2, 1 ≤ h' k) (I : Finset ↥J)
    {A A' : Finset K}
    (hint : ∀ k : ↥J × Fin 2, ∀ x ∈ A, k.1.1.valuation K (ncoord hK a z k.1.1 k.2 x) ≤ 1)
    (hint' : ∀ k : ↥J × Fin 2, ∀ x ∈ A', k.1.1.valuation K (ncoord hK a' z' k.1.1 k.2 x) ≤ 1)
    {Kc : ℝ} (hcmp : (#(A'.image (jlab hK J a' z' (firstDepth c I))) : ℝ) ≤
      Kc * #(A.image (jlab hK J a z (firstDepth c I)))) :
    (#((A'.image (fres hK J a' z' c)).image (restrTo I)) : ℝ) ≤
      Kc * #((A.image (fres hK J a z c)).image (restrTo I)) := by
  rw [card_fres_restr_eq c hh' I hint', card_fres_restr_eq c hh I hint,
    card_image_piLab1_eq c hh' I hint', card_image_piLab1_eq c hh I hint]
  exact hcmp

/-- **(11.6) at first residues**: a joint class at first residues has at most `M K|X|/|E|`
points, when every label has at most `M` points. -/
theorem class_mul_card_le {a z : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
    (c : HeightOneSpectrum (𝓞 K) → Fin 2) (hh : ∀ k : ↥J × Fin 2, 1 ≤ h k) {A : Finset K}
    (ha : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0)
    (hint : ∀ k : ↥J × Fin 2, ∀ x ∈ A, k.1.1.valuation K (ncoord hK a z k.1.1 k.2 x) ≤ 1)
    {Kx Mm : ℝ}
    (hXX : (#(A.image (jlab hK J a z fun k => (h k : ℤ)) -
      A.image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤
        Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ))))
    (hmass : ∀ x ∈ A, (#(A.filter fun x' => jlab hK J a z (fun k => (h k : ℤ)) x' =
      jlab hK J a z (fun k => (h k : ℤ)) x) : ℝ) ≤ Mm) {x : K} (hxA : x ∈ A) :
    (#(A.filter fun x' => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x x') : ℝ) *
        #(A.image (fres hK J a z c)) ≤
      Mm * (Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ)))) := by
  have hres : ∀ y ∈ A, piLab1 c hh univ (jlab hK J a z (fun k => (h k : ℤ)) y) =
      resVec J (fres hK J a z c y) := fun y hy => by
    rw [← resVec_restr_fres c hh univ (fun i => hint (i, c i.1) y hy), restrTo_univ]
  have hsub : (A.filter fun x' => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x x') ⊆
      A.filter fun x' => piLab1 c hh univ (jlab hK J a z (fun k => (h k : ℤ)) x) =
        piLab1 c hh univ (jlab hK J a z (fun k => (h k : ℤ)) x') := by
    intro x' hx'
    obtain ⟨hx'A, hsame⟩ := mem_filter.1 hx'
    refine mem_filter.2 ⟨hx'A, ?_⟩
    rw [hres x hxA, hres x' hx'A]
    refine congrArg (resVec J) (funext fun i => ?_)
    simp only [fres]
    exact (lab_eq_lab_iff (ha (i, c i.1)) ((nInt_iff (ha (i, c i.1))).2 (hint (i, c i.1) x hxA))
      ((nInt_iff (ha (i, c i.1))).2 (hint (i, c i.1) x' hx'A))).2 (hsame i.1 i.2)
  have h1 := card_child_le_fiber (A := A) (ℓ := jlab hK J a z fun k => (h k : ℤ))
    (πc := piLab1 c hh univ) hmass (piLab1 c hh univ (jlab hK J a z (fun k => (h k : ℤ)) x))
  have h2 := card_fiber_mul_card_image_le (piLab1 c hh univ)
    (A.image (jlab hK J a z fun k => (h k : ℤ)))
    (piLab1 c hh univ (jlab hK J a z (fun k => (h k : ℤ)) x))
  have h4 : (A.image (fres hK J a z c)).image (restrTo univ) = A.image (fres hK J a z c) := by
    rw [image_image]
    exact image_congr fun y _ => restrTo_univ _
  have h3 : #((A.image (jlab hK J a z fun k => (h k : ℤ))).image (piLab1 c hh univ)) =
      #(A.image (fres hK J a z c)) := by
    rw [← card_fres_restr_eq c hh univ hint, h4]
  have hMm : 0 ≤ Mm := le_trans (Nat.cast_nonneg _) (hmass x hxA)
  have hcls := le_trans (Nat.cast_le (α := ℝ).2 (card_le_card hsub)) h1
  have h2' := Nat.cast_le (α := ℝ).2 h2
  rw [Nat.cast_mul, h3] at h2'
  calc _ ≤ (#((A.image (jlab hK J a z fun k => (h k : ℤ))).filter fun w =>
          piLab1 c hh univ w = piLab1 c hh univ (jlab hK J a z (fun k => (h k : ℤ)) x)) * Mm) *
        (#(A.image (fres hK J a z c)) : ℝ) :=
        mul_le_mul_of_nonneg_right hcls (Nat.cast_nonneg _)
    _ = Mm * (#((A.image (jlab hK J a z fun k => (h k : ℤ))).filter fun w =>
          piLab1 c hh univ w = piLab1 c hh univ (jlab hK J a z (fun k => (h k : ℤ)) x)) *
        (#(A.image (fres hK J a z c)) : ℝ)) := by ring
    _ ≤ Mm * #(A.image (jlab hK J a z fun k => (h k : ℤ)) -
          A.image (jlab hK J a z fun k => (h k : ℤ))) := mul_le_mul_of_nonneg_left h2' hMm
    _ ≤ _ := mul_le_mul_of_nonneg_left hXX hMm

/-- The constant of the collision count dominates the five constants it replaces. -/
theorem coll_const_le {Kx Ks Kc Kw : ℝ} (hKx : 1 ≤ Kx) (hKs : 1 ≤ Ks) (hKc : 1 ≤ Kc)
    (hKw : 1 ≤ Kw) :
    1 ≤ Kw * Kx ^ 10 * Kc * Ks ∧ Kw ≤ Kw * Kx ^ 10 * Kc * Ks ∧
      Kx ^ 3 ≤ Kw * Kx ^ 10 * Kc * Ks ∧ Ks * Kx ^ 4 ≤ Kw * Kx ^ 10 * Kc * Ks ∧
        Kw * Kx ^ 10 * Kc ≤ Kw * Kx ^ 10 * Kc * Ks := by
  have h10 : 1 ≤ Kx ^ 10 := one_le_pow₀ hKx
  have h3 : Kx ^ 3 ≤ Kx ^ 10 := pow_le_pow_right₀ hKx (by norm_num)
  have h4 : Kx ^ 4 ≤ Kx ^ 10 := pow_le_pow_right₀ hKx (by norm_num)
  have hA1 : 1 ≤ Kw * Kx ^ 10 := one_le_mul_of_one_le_of_one_le hKw h10
  have hA2 : 1 ≤ Kw * Kx ^ 10 * Kc := one_le_mul_of_one_le_of_one_le hA1 hKc
  have h5 : Kw * Kx ^ 10 * Kc ≤ Kw * Kx ^ 10 * Kc * Ks :=
    le_mul_of_one_le_right (by linarith) hKs
  have hB1 : Kx ^ 10 ≤ Kw * Kx ^ 10 := le_mul_of_one_le_left (by linarith) hKw
  have hB2 : Kw * Kx ^ 10 ≤ Kw * Kx ^ 10 * Kc := le_mul_of_one_le_right (by linarith) hKc
  have hC1 : Kw ≤ Kw * Kx ^ 10 := le_mul_of_one_le_right (by linarith) h10
  refine ⟨one_le_mul_of_one_le_of_one_le hA2 hKs, by linarith, by linarith, ?_, h5⟩
  have h6 : Ks * Kx ^ 4 ≤ Ks * (Kw * Kx ^ 10 * Kc) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

set_option maxHeartbeats 4000000 in
/-- **(12.5), Lemma 5.3 and (11.6) at first residues for one pair of rectangles** (Section 12.3).
Source rectangle `A × B` with labels at depths `h` in the normalization `(a, z)`, target rectangle
`A′ × B′` with labels at depths `h′` in `(a′, z′)`, comparisons `M` between them with a reference
comparison `q₀`, each place `𝔭` with a chosen coordinate `c 𝔭`. If the label sets have doubling
`K_x`, the multiplier ratios satisfy (11.7) with `K_s`, the labels at first residues are comparable
with `K_c`, the atoms of the first residues of the multiplier ratios satisfy (12.4) with `K_w`,
and every label of `A` has at most `M` points, then every joint class at first residues of `A`
has at most `8^b K^{13} M K_x |X| / ∏_{𝔭 ∈ J} p_𝔭` points, `K = K_w K_x^{10} K_c K_s`. -/
theorem pair_class_le (c : HeightOneSpectrum (𝓞 K) → Fin 2)
    {h h' : ↥J × Fin 2 → ℕ} (hh : ∀ k : ↥J × Fin 2, 1 ≤ h k) (hh' : ∀ k : ↥J × Fin 2, 1 ≤ h' k)
    {a z a' z' : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
    (ha : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0) (ha' : ∀ k : ↥J × Fin 2, a' k.1.1 k.2 ≠ 0)
    {A B A' B' : Finset K} (hAne : A.Nonempty) (hA'ne : A'.Nonempty)
    (hint : ∀ k : ↥J × Fin 2, ∀ x ∈ A ∪ B, k.1.1.valuation K (ncoord hK a z k.1.1 k.2 x) ≤ 1)
    (hint' : ∀ k : ↥J × Fin 2, ∀ x ∈ A' ∪ B',
      k.1.1.valuation K (ncoord hK a' z' k.1.1 k.2 x) ≤ 1)
    (hx : ∀ k : ↥J × Fin 2, ∀ x ∈ A, ∀ y ∈ B,
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) = k.1.1.valuation K (a k.1.1 k.2))
    (hx' : ∀ k : ↥J × Fin 2, ∀ x ∈ A', ∀ y ∈ B',
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a' k.1.1 k.2))
    {Kx Ks Kc Kw Mm : ℝ} (hKx : 1 ≤ Kx) (hKs : 1 ≤ Ks) (hKc : 1 ≤ Kc) (hKw : 1 ≤ Kw)
    (hXX : (#(A.image (jlab hK J a z fun k => (h k : ℤ)) -
      A.image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤
        Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ))))
    (hXY : (#(A.image (jlab hK J a z fun k => (h k : ℤ)) -
      B.image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤
        Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ))))
    (hX'X' : (#(A'.image (jlab hK J a' z' fun k => (h' k : ℤ)) -
      A'.image (jlab hK J a' z' fun k => (h' k : ℤ))) : ℝ) ≤
        Kx * #(A'.image (jlab hK J a' z' fun k => (h' k : ℤ))))
    (hX'Y' : (#(A'.image (jlab hK J a' z' fun k => (h' k : ℤ)) -
      B'.image (jlab hK J a' z' fun k => (h' k : ℤ))) : ℝ) ≤
        Kx * #(A'.image (jlab hK J a' z' fun k => (h' k : ℤ))))
    (hmass : ∀ x ∈ A, (#(A.filter fun x' => jlab hK J a z (fun k => (h k : ℤ)) x' =
      jlab hK J a z (fun k => (h k : ℤ)) x) : ℝ) ≤ Mm)
    {M : Finset ((K × K) × (K × K))} (hMne : M.Nonempty)
    (hM : M ⊆ cmpBetween (A ×ˢ B) (A' ×ˢ B'))
    {q₀ : (K × K) × (K × K)} (hq₀ : q₀ ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B'))
    (hmix : ∀ q ∈ M, (#(A.image (jlab hK J a z fun k => (h k : ℤ)) -
      (A.image (jlab hK J a z fun k => (h k : ℤ))).image
        (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) (fun k => (h k : ℤ))
          fun k => motSlope hK a a' (motK q) k / motSlope hK a a' (motK q₀) k)) : ℝ) ≤
        Ks * #(A.image (jlab hK J a z fun k => (h k : ℤ))))
    (hcmp : ∀ I : Finset ↥J, (#(A'.image (jlab hK J a' z' (firstDepth c I))) : ℝ) ≤
      Kc * #(A.image (jlab hK J a z (firstDepth c I))))
    (hatom : ∀ (I : Finset ↥J) (v : (i : ↥J) → resFld i.1),
      (#(M.filter fun m => restrTo I (mres hK a a' q₀ m) = restrTo I v) : ℝ) ≤
        Kw * #M / ∏ i ∈ I, (resChar i.1.asIdeal : ℝ))
    {x : K} (hxA : x ∈ A) :
    (#(A.filter fun x' => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x x') : ℝ) *
        ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) ≤
      8 ^ #J * (Kw * Kx ^ 10 * Kc * Ks) ^ 13 *
        (Mm * (Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ))))) := by
  obtain ⟨hK1, hKw', hK3, hK4, hK5⟩ := coll_const_le hKx hKs hKc hKw
  set Kcoll := Kw * Kx ^ 10 * Kc * Ks with hKcoll
  have hintA : ∀ k : ↥J × Fin 2, ∀ y ∈ A, k.1.1.valuation K (ncoord hK a z k.1.1 k.2 y) ≤ 1 :=
    fun k y hy => hint k y (mem_union_left _ hy)
  have hintA' : ∀ k : ↥J × Fin 2, ∀ y ∈ A',
      k.1.1.valuation K (ncoord hK a' z' k.1.1 k.2 y) ≤ 1 :=
    fun k y hy => hint' k y (mem_union_left _ hy)
  have hunit : ∀ q ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B'), ∀ k : ↥J × Fin 2,
      k.1.1.valuation K (motSlope hK a a' (motK q) k) = 1 := fun q hq k =>
    (val_motK_unit (ha k) (ha' k) (hx k) (hx' k) hq).1
  have hp : ∀ i : ↥J, (0 : ℝ) < (resChar i.1.asIdeal : ℝ) := fun i => by
    exact_mod_cast (resChar_prime' i.1).pos
  have hsm : ∀ m ∈ M, ∀ i : ↥J, sres hK J a a' c q₀ m i =
      if c i.1 = 0 then mres hK a a' q₀ m i else (mres hK a a' q₀ m i)⁻¹ := fun m hm i =>
    sres_eq c ha ha' hx hx' hq₀ (hM hm) i
  have hsatom : ∀ (I : Finset ↥J) (v : (i : ↥J) → resFld i.1),
      (#(M.filter fun m => restrTo I (sres hK J a a' c q₀ m) = restrTo I v) : ℝ) ≤
        Kw * #M / ∏ i ∈ I, (resChar i.1.asIdeal : ℝ) := fun I v => by
    rw [card_satom_eq c hsm I v]
    exact hatom I _
  have hMmem : ∀ m ∈ M, m.1.1 ∈ A ∧ m.1.2 ∈ B ∧ m.2.1 ∈ A' ∧ m.2.2 ∈ B' := fun m hm => by
    obtain ⟨h1, h2, -⟩ := mem_cmpBetween.1 (hM hm)
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    obtain ⟨h5, h6⟩ := mem_product.1 h2
    exact ⟨h3, h4, h5, h6⟩
  -- (12.5): the multipliers take at most `K r_I²` values on `I`
  have hq' : ∀ I : Finset ↥J, ∏ i ∈ I, (resChar i.1.asIdeal : ℝ) ≤
      Kcoll * (#((A.image (fres hK J a z c)).image (restrTo I)) : ℝ) ^ 2 := by
    intro I
    have hPi : (0 : ℝ) < ∏ i ∈ I, (resChar i.1.asIdeal : ℝ) := prod_pos fun i _ => hp i
    have h1 := le_mul_card_image_of_atoms hMne (fun m => restrTo I (sres hK J a a' c q₀ m)) hPi
      (Ka := Kw) fun m₀ _ => hsatom I (sres hK J a a' c q₀ m₀)
    have h2 := card_image_restr_le_mul (I := I) (A := A) (B := B) (e := fres hK J a z c)
      (A' := A') (B' := B') (sres hK J a a' c q₀) (fun m => m.1.1) (fun m => m.1.2)
      (fun m => m.2.1) (fun m => m.2.2) (fres hK J a' z' c) hMmem
      (resRatio (fun i : ↥J => redAt i.1 (motSlope hK a a' (motK q₀) (i, c i.1))) I)
      fun m hm => sres_restr_eq c ha ha' hint hint' hx hx' hq₀ (hM hm) I
    have h3 := card_fres_sub_le c hh I hAne hint hXX hXY
    have h4 := card_fres_sub_le c hh' I hA'ne hint' hX'X' hX'Y'
    have h5 := card_fres_restr_cmp_le c hh hh' I hintA hintA' (hcmp I)
    have hKx5 : (0 : ℝ) ≤ Kx ^ 5 := pow_nonneg (by linarith) 5
    have hr0 : (0 : ℝ) ≤ #((A.image (fres hK J a z c)).image (restrTo I)) := Nat.cast_nonneg _
    have h2' := Nat.cast_le (α := ℝ).2 h2
    rw [Nat.cast_mul] at h2'
    have hDD := mul_le_mul h3 (h4.trans (mul_le_mul_of_nonneg_left h5 hKx5)) (Nat.cast_nonneg _)
      (mul_nonneg hKx5 hr0)
    calc ∏ i ∈ I, (resChar i.1.asIdeal : ℝ) ≤
        Kw * #(M.image fun m => restrTo I (sres hK J a a' c q₀ m)) := h1
      _ ≤ Kw * ((Kx ^ 5 * #((A.image (fres hK J a z c)).image (restrTo I))) *
          (Kx ^ 5 * (Kc * #((A.image (fres hK J a z c)).image (restrTo I))))) :=
          mul_le_mul_of_nonneg_left (h2'.trans hDD) (by linarith)
      _ = (Kw * Kx ^ 10 * Kc) * (#((A.image (fres hK J a z c)).image (restrTo I)) : ℝ) ^ 2 := by
          ring
      _ ≤ Kcoll * (#((A.image (fres hK J a z c)).image (restrTo I)) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hK5 (sq_nonneg _)
  have hdiff' : ∀ I : Finset ↥J,
      (#((A.image (fres hK J a z c)).image (restrTo I) -
        (A.image (fres hK J a z c)).image (restrTo I)) : ℝ) ≤
        Kcoll * #((A.image (fres hK J a z c)).image (restrTo I)) := fun I =>
    (card_fres_sub_self_le c hh I hAne hintA hXX).trans
      (mul_le_mul_of_nonneg_right hK3 (Nat.cast_nonneg _))
  have hmix' : ∀ m ∈ M, ∀ I : Finset ↥J,
      (#((A.image (fres hK J a z c)).image (restrTo I) -
        ((A.image (fres hK J a z c)).image (restrTo I)).image (sres hK J a a' c q₀ m * ·)) : ℝ) ≤
        Kcoll * #((A.image (fres hK J a z c)).image (restrTo I)) := fun m hm I => by
    have hμ : ∀ k : ↥J × Fin 2, k.1.1.valuation K
        (motSlope hK a a' (motK m) k / motSlope hK a a' (motK q₀) k) ≤ 1 := fun k => by
      rw [map_div₀, hunit m (hM hm) k, hunit q₀ hq₀ k, div_one]
    exact (card_fres_twist_le c hh I hAne hintA hμ hXX (hmix m hm)).trans
      (mul_le_mul_of_nonneg_right hK4 (Nat.cast_nonneg _))
  have hatom' : ∀ (I : Finset ↥J) (v : (i : ↥J) → resFld i.1),
      (#(M.filter fun m => restrTo I (sres hK J a a' c q₀ m) = restrTo I v) : ℝ) ≤
        Kcoll * #M / ∏ i ∈ I, (resChar i.1.asIdeal : ℝ) := fun I v => by
    refine (hsatom I v).trans ?_
    have hPi : (0 : ℝ) < ∏ i ∈ I, (resChar i.1.asIdeal : ℝ) := prod_pos fun i _ => hp i
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKw' (Nat.cast_nonneg _)) hPi.le
  -- Lemma 5.3
  have hcoll := collision_bound (hAne.image _) hMne (sres hK J a a' c q₀)
    (fun i : ↥J => (resChar i.1.asIdeal : ℝ)) hp hK1 hatom' hq' hdiff' hmix'
  have e : ∏ i : ↥J, (resChar i.1.asIdeal : ℝ) = ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) :=
    prod_coe_sort J (fun 𝔭 => (resChar 𝔭.asIdeal : ℝ))
  rw [Fintype.card_coe, e] at hcoll
  -- (11.6)
  have hclass := class_mul_card_le c hh ha hintA hXX hmass hxA
  have hKc0 : 0 ≤ Kcoll := by linarith
  have h8 : (0 : ℝ) ≤ 8 ^ #J * Kcoll ^ 13 :=
    mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hKc0 _)
  have hc0 : (0 : ℝ) ≤ #(A.filter fun x' => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x x') :=
    Nat.cast_nonneg _
  calc (#(A.filter fun x' => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x x') : ℝ) *
        ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) ≤
      #(A.filter fun x' => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x x') *
        (8 ^ #J * Kcoll ^ 13 * #(A.image (fres hK J a z c))) :=
        mul_le_mul_of_nonneg_left hcoll hc0
    _ = 8 ^ #J * Kcoll ^ 13 * (#(A.filter fun x' => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x x') *
        #(A.image (fres hK J a z c))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hclass h8

end Concrete

end ArithmeticRigidity.AssertionB
