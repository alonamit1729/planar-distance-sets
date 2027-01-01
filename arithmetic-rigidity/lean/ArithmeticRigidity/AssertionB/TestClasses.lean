/-
Classes and motions for the tests of Section 15 of Price's manuscript (Hexagon 2612.03581v1).

Section 15: "Write `X, Y` for the two residues at any place. Mass is measured in units of `n`. At a
direct or reversing motion with at least two matches on `P₀`, write the affine action on the new
coordinates, interchanging the two inputs in the reversing case. The two multipliers are
reciprocal, since their product is the ratio of the squared lengths. Call the motion a unit at
this place if both are units. In that case it acts by affine bijections in the residues.
Otherwise one input residue and one output residue are each constant on the point matches, by
taking differences of matches." ... "The possible choices of coordinates at those places will be
called the partitions of the test. ... For any source partition use the corresponding target
partition, changing each coordinate to the other one in tests 1 and 2 for reversing motions."

"By Sections 2 and 9 we have in either orientation `#{g : k_g ≥ h} ≪ n³/h²` (`h ≥ 2`),
`∑_{l_g(D,E) ≥ 2} l_g(D, E)² ≪ n³ L (αβ)^{3/2}` (15.3), where `l_g(D, E)` counts matches from a set
of mass `α` to one of mass `β`. The second estimate follows by counting comparisons internal to
the respective sets as in §5.2. In particular this second estimate holds for any two subsets of
the original `P`." (Section 15.1)

THIS FILE (Claude). A partition is given by a finite set `Z` of pairs (place, coordinate):
* `zcls hK a W Z x`, `zclasses`: the class of `x` in `W` (the points with the first residue of `x`
  in every coordinate of `Z`), and the set of classes; distinct classes are disjoint and their
  sizes add up to `|W|`. `zshift ε Z` changes every coordinate by `ε` (the target partition of
  a motion of orientation `ε`).
* `sameRes_omotion_iff`: a unit motion of orientation `ε` maps first residues in the input
  coordinate `c + ε` to first residues in the output coordinate `c`; so a class for `zshift ε Z`
  goes into a single class for `Z`, and conversely (`zcls_omotion`).
* `exists_forced_out`, `exists_forced_pair`: at a nonunit place one input residue and one output
  residue are constant on the matches.
* `ointo hK D E ε g`: the matches of `g` from `D` into `E`. `oinv`: the inverse motion, with the
  same number of matches (`card_omatch_oinv`, `card_ointo_oinv`).
* `sum_offDiag_ointo_le`: (15.3) in either orientation, `∑_g l_g(l_g − 1) ≤ c|D||E|√(|D||E|)`,
  `c = C(4 + 6 log 2n)`, for `|D|, |E| ≤ n` (Guth and Katz, and Cauchy–Schwarz in the length).
* `sum_offDiag_le_classes`: the same summed over pairs of classes that contain all the matches.
-/
import ArithmeticRigidity.AssertionB.OrderNumerics
import ArithmeticRigidity.AssertionB.JointClasses

open Finset NumberField IsDedekindDomain
open scoped WithZero

namespace ArithmeticRigidity.AssertionB

section ZClasses

variable {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K)
  (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K)

/-- The class of `x` in `W` for a set `Z` of pairs (place, coordinate): the points of `W` with the
first residue of `x` in every coordinate of `Z`. -/
noncomputable def zcls (W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)) (x : K) :
    Finset K :=
  W.filter fun y => ∀ q ∈ Z, SameRes hK a q.1 q.2 x y

/-- The classes of `W` for `Z`. -/
noncomputable def zclasses (W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)) :
    Finset (Finset K) :=
  W.image (zcls hK a W Z)

/-- Change the coordinate of a pair (place, coordinate) by `ε`. -/
def shiftFn (ε : Fin 2) (q : HeightOneSpectrum (𝓞 K) × Fin 2) : HeightOneSpectrum (𝓞 K) × Fin 2 :=
  (q.1, q.2 + ε)

omit [NumberField K] in
theorem shiftFn_injective (ε : Fin 2) : Function.Injective (shiftFn (K := K) ε) :=
  fun q q' h => by
    simp only [shiftFn, Prod.mk.injEq] at h
    exact Prod.ext h.1 (add_right_cancel h.2)

/-- The target partition of a motion of orientation `ε`: every coordinate changed by `ε`. -/
def zshift (ε : Fin 2) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)) :
    Finset (HeightOneSpectrum (𝓞 K) × Fin 2) :=
  Z.map ⟨shiftFn ε, shiftFn_injective ε⟩

variable {hK a}

theorem mem_zcls {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)} {x y : K} :
    y ∈ zcls hK a W Z x ↔ y ∈ W ∧ ∀ q ∈ Z, SameRes hK a q.1 q.2 x y := mem_filter

theorem zcls_subset (W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)) (x : K) :
    zcls hK a W Z x ⊆ W := filter_subset _ _

theorem zcls_mono {W W' : Finset K} (h : W ⊆ W') (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (x : K) : zcls hK a W Z x ⊆ zcls hK a W' Z x := fun y hy => by
  rw [mem_zcls] at hy ⊢
  exact ⟨h hy.1, hy.2⟩

theorem sameRes_self {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} (h : a 𝔭 c ≠ 0) (x : K) :
    SameRes hK a 𝔭 c x x := by
  unfold SameRes orderVector
  rw [sub_self, Valuation.map_zero]
  exact (Valuation.pos_iff _).2 h

theorem self_mem_zcls {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    (ha : ∀ q ∈ Z, a q.1 q.2 ≠ 0) {x : K} (hx : x ∈ W) : x ∈ zcls hK a W Z x :=
  mem_zcls.2 ⟨hx, fun q hq => sameRes_self (ha q hq) x⟩

theorem zcls_eq_of_mem {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)} {x y : K}
    (hy : y ∈ zcls hK a W Z x) : zcls hK a W Z y = zcls hK a W Z x := by
  have hxy := (mem_zcls.1 hy).2
  ext w
  simp only [mem_zcls]
  constructor
  · rintro ⟨hw, h⟩
    exact ⟨hw, fun q hq => sameRes_trans (hxy q hq) (h q hq)⟩
  · rintro ⟨hw, h⟩
    exact ⟨hw, fun q hq => sameRes_trans (sameRes_symm (hxy q hq)) (h q hq)⟩

theorem zcls_mem_zclasses {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)} {x : K}
    (hx : x ∈ W) : zcls hK a W Z x ∈ zclasses hK a W Z :=
  mem_image_of_mem _ hx

/-- Distinct classes are disjoint. -/
theorem pairwiseDisjoint_zclasses (W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)) :
    (↑(zclasses hK a W Z) : Set (Finset K)).PairwiseDisjoint id := by
  intro T₁ h₁ T₂ h₂ hne
  simp only [zclasses, coe_image, Set.mem_image, mem_coe] at h₁ h₂
  obtain ⟨x₁, -, rfl⟩ := h₁
  obtain ⟨x₂, -, rfl⟩ := h₂
  refine Finset.disjoint_left.2 fun y hy₁ hy₂ => hne ?_
  exact (zcls_eq_of_mem hy₁).symm.trans (zcls_eq_of_mem hy₂)

/-- Classes have total size at most `|W|`. -/
theorem sum_card_le_of_subset_zclasses {W : Finset K}
    {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)} {𝒮 : Finset (Finset K)}
    (h𝒮 : 𝒮 ⊆ zclasses hK a W Z) : ∑ S ∈ 𝒮, #S ≤ #W := by
  have hdisj : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ≠ T → Disjoint (id S) (id T) := fun S hS T hT hne =>
    pairwiseDisjoint_zclasses W Z (h𝒮 hS) (h𝒮 hT) hne
  have h := card_biUnion hdisj
  simp only [id] at h
  rw [← h]
  refine card_le_card (biUnion_subset.2 fun S hS => ?_)
  obtain ⟨x, -, rfl⟩ := mem_image.1 (h𝒮 hS)
  exact zcls_subset W Z x

theorem fin_two_add_add (c ε : Fin 2) : c + ε + ε = c := by
  fin_cases c <;> fin_cases ε <;> rfl

omit [NumberField K] in
theorem shiftFn_shiftFn (ε : Fin 2) (q : HeightOneSpectrum (𝓞 K) × Fin 2) :
    shiftFn ε (shiftFn ε q) = q := by
  simp only [shiftFn, fin_two_add_add]

omit [NumberField K] in
theorem mem_zshift {ε : Fin 2} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {q : HeightOneSpectrum (𝓞 K) × Fin 2} : q ∈ zshift ε Z ↔ (q.1, q.2 + ε) ∈ Z := by
  change q ∈ zshift ε Z ↔ shiftFn ε q ∈ Z
  constructor
  · intro h
    obtain ⟨p, hp, hpq⟩ := mem_map.1 h
    have e : shiftFn ε p = q := hpq
    rw [← e, shiftFn_shiftFn]
    exact hp
  · intro h
    exact mem_map.2 ⟨shiftFn ε q, h, shiftFn_shiftFn ε q⟩

omit [NumberField K] in
theorem zshift_zshift (ε : Fin 2) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)) :
    zshift ε (zshift ε Z) = Z := by
  ext q
  rw [mem_zshift, mem_zshift]
  simp only [fin_two_add_add]

end ZClasses

section Motions

variable {K : IntermediateField ℚ ℂ} {hK : ConjStable K}

theorem coordHom_invol (ε : Fin 2) (w : K) : coordHom hK ε (coordHom hK ε w) = w := by
  rw [coordHom_coordHom]
  have : ε + ε = 0 := by fin_cases ε <;> rfl
  rw [this, coordHom_zero, RingHom.id_apply]

variable (hK) in
/-- The matches of the motion `w ↦ u σ_ε(w) + t`, `g = (u, t)`, from `D` into `E`. -/
noncomputable def ointo (D E : Finset K) (ε : Fin 2) (g : K × K) : Finset K :=
  D.filter fun w => g.1 * coordHom hK ε w + g.2 ∈ E

theorem mem_ointo {D E : Finset K} {ε : Fin 2} {g : K × K} {w : K} :
    w ∈ ointo hK D E ε g ↔ w ∈ D ∧ g.1 * coordHom hK ε w + g.2 ∈ E := mem_filter

theorem ointo_self (Q : Finset K) (ε : Fin 2) (g : K × K) : ointo hK Q Q ε g = omatch hK Q ε g :=
  rfl

theorem ointo_mono {D D' E E' : Finset K} (hD : D ⊆ D') (hE : E ⊆ E') (ε : Fin 2)
    (g : K × K) : ointo hK D E ε g ⊆ ointo hK D' E' ε g := fun w hw => by
  rw [mem_ointo] at hw ⊢
  exact ⟨hD hw.1, hE hw.2⟩

variable (hK) in
/-- The inverse of the motion `w ↦ u σ_ε(w) + t`: `w ↦ (σ_ε u)⁻¹ σ_ε(w) − σ_ε(t) (σ_ε u)⁻¹`. -/
noncomputable def oinv (ε : Fin 2) (g : K × K) : K × K :=
  ((coordHom hK ε g.1)⁻¹, -(coordHom hK ε g.2) * (coordHom hK ε g.1)⁻¹)

theorem oinv_apply (ε : Fin 2) {g : K × K} (hg : g.1 ≠ 0) (w : K) :
    (oinv hK ε g).1 * coordHom hK ε (g.1 * coordHom hK ε w + g.2) + (oinv hK ε g).2 = w := by
  have hg' : coordHom hK ε g.1 ≠ 0 := (map_ne_zero _).2 hg
  simp only [oinv, map_add, map_mul, coordHom_invol]
  field_simp
  ring

theorem apply_oinv (ε : Fin 2) {g : K × K} (hg : g.1 ≠ 0) (y : K) :
    g.1 * coordHom hK ε ((oinv hK ε g).1 * coordHom hK ε y + (oinv hK ε g).2) + g.2 = y := by
  simp only [oinv, map_add, map_mul, map_neg, map_inv₀, coordHom_invol]
  field_simp
  ring

theorem oinv_oinv (ε : Fin 2) {g : K × K} (hg : g.1 ≠ 0) : oinv hK ε (oinv hK ε g) = g := by
  have hg' : coordHom hK ε g.1 ≠ 0 := (map_ne_zero _).2 hg
  simp only [oinv, map_mul, map_neg, map_inv₀, coordHom_invol, inv_inv]
  ext
  · rfl
  · simp only
    field_simp

theorem oinv_fst_ne_zero (ε : Fin 2) {g : K × K} (hg : g.1 ≠ 0) : (oinv hK ε g).1 ≠ 0 :=
  inv_ne_zero ((map_ne_zero _).2 hg)

theorem norm_oinv (ε : Fin 2) {g : K × K} (hg : ‖(g.1 : ℂ)‖ = 1) :
    ‖((oinv hK ε g).1 : ℂ)‖ = 1 := by
  simp only [oinv]
  rw [IntermediateField.coe_inv, norm_inv, norm_coordHom, hg, inv_one]

/-- The matches of `g` from `D` into `E` correspond to those of its inverse from `E` into `D`. -/
theorem card_ointo_oinv (D E : Finset K) (ε : Fin 2) {g : K × K} (hg : g.1 ≠ 0) :
    #(ointo hK E D ε (oinv hK ε g)) = #(ointo hK D E ε g) := by
  classical
  refine card_bij (fun y _ => (oinv hK ε g).1 * coordHom hK ε y + (oinv hK ε g).2) ?_ ?_ ?_
  · intro y hy
    rw [mem_ointo] at hy ⊢
    refine ⟨hy.2, ?_⟩
    rw [apply_oinv ε hg]
    exact hy.1
  · intro y₁ _ y₂ _ h
    have := congrArg (fun w => g.1 * coordHom hK ε w + g.2) h
    simp only [apply_oinv ε hg] at this
    exact this
  · intro w hw
    rw [mem_ointo] at hw
    refine ⟨g.1 * coordHom hK ε w + g.2, ?_, oinv_apply ε hg w⟩
    rw [mem_ointo, oinv_apply ε hg]
    exact ⟨hw.2, hw.1⟩

theorem card_omatch_oinv (Q : Finset K) (ε : Fin 2) {g : K × K} (hg : g.1 ≠ 0) :
    #(omatch hK Q ε (oinv hK ε g)) = #(omatch hK Q ε g) :=
  card_ointo_oinv Q Q ε hg

end Motions

section Places

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {𝔭 : HeightOneSpectrum (𝓞 K)}

omit [NumberField K] in
/-- The second multiplier: `σ₁(u) a_{1+ε} (u a_ε/a₀) = a₁` for `|u| = 1`. -/
theorem conj_mul_a_mul (ha : ∀ c, a 𝔭 c ≠ 0) {ε : Fin 2} {u : K} (hu : ‖(u : ℂ)‖ = 1) :
    coordHom hK 1 u * a 𝔭 (1 + ε) * (u * a 𝔭 ε / a 𝔭 0) = a 𝔭 1 := by
  have huc : u * coordHom hK 1 u = 1 := by rw [coordHom_one]; exact mul_conj_eq_one hu
  have hsw := mul_a_swap (𝔭 := 𝔭) a ε
  rw [mul_div_assoc', div_eq_iff (ha 0)]
  calc coordHom hK 1 u * a 𝔭 (1 + ε) * (u * a 𝔭 ε)
      = (u * coordHom hK 1 u) * (a 𝔭 ε * a 𝔭 (1 + ε)) := by ring
    _ = a 𝔭 1 * a 𝔭 0 := by rw [huc, hsw, one_mul, mul_comm]

/-- At a unit place the multiplier from the normalized input coordinate `c + ε` to the
normalized output coordinate `c` has valuation one: `v(σ_c u) v(a_{c+ε}) = v(a_c)`. -/
theorem val_mul_of_oUnit (ha : ∀ c, a 𝔭 c ≠ 0) {ε : Fin 2} {u : K} (hu : ‖(u : ℂ)‖ = 1)
    (hun : OUnit a 𝔭 ε u) (c : Fin 2) :
    𝔭.valuation K (coordHom hK c u) * 𝔭.valuation K (a 𝔭 (c + ε)) =
      𝔭.valuation K (a 𝔭 c) := by
  unfold OUnit at hun
  fin_cases c
  · simp only [Fin.zero_eta, zero_add, coordHom_zero, RingHom.id_apply]
    have h : u * a 𝔭 ε = (u * a 𝔭 ε / a 𝔭 0) * a 𝔭 0 := by field_simp [ha 0]
    rw [← Valuation.map_mul, h, Valuation.map_mul, hun, one_mul]
  · simp only [Fin.mk_one]
    have h := congrArg (𝔭.valuation K) (conj_mul_a_mul (hK := hK) ha (ε := ε) hu)
    rw [Valuation.map_mul, Valuation.map_mul, hun, mul_one] at h
    exact h

/-- **A unit motion maps residues to residues** (Section 15: "In that case it acts by affine
bijections in the residues"): at a unit place the motion `w ↦ u σ_ε(w) + t`, `|u| = 1`, maps two
points with the same first residue in the coordinate `c + ε` to two points with the same first
residue in the coordinate `c`, and conversely. -/
theorem sameRes_omotion_iff (ha : ∀ c, a 𝔭 c ≠ 0) {ε : Fin 2} {u t : K}
    (hu : ‖(u : ℂ)‖ = 1) (hun : OUnit a 𝔭 ε u) (c : Fin 2) (x y : K) :
    SameRes hK a 𝔭 c (u * coordHom hK ε x + t) (u * coordHom hK ε y + t) ↔
      SameRes hK a 𝔭 (c + ε) x y := by
  unfold SameRes orderVector
  have h : coordHom hK c (u * coordHom hK ε y + t) - coordHom hK c (u * coordHom hK ε x + t) =
      coordHom hK c u * (coordHom hK (c + ε) y - coordHom hK (c + ε) x) := by
    simp only [map_add, map_mul, coordHom_coordHom]; ring
  rw [h, Valuation.map_mul, ← val_mul_of_oUnit ha hu hun c]
  have hpos : 0 < 𝔭.valuation K (coordHom hK c u) :=
    (Valuation.pos_iff _).2 ((map_ne_zero _).2 (ne_zero_of_norm_eq_one hu))
  exact mul_lt_mul_iff_right₀ hpos

/-- **A unit motion maps classes into classes**: if the motion is a unit at every place of `Z`,
two points are in the same class for `zshift ε Z` if and only if their images are in the same
class for `Z`. -/
theorem forall_sameRes_omotion_iff {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    (ha : ∀ q ∈ Z, ∀ c, a q.1 c ≠ 0) {ε : Fin 2} {u t : K} (hu : ‖(u : ℂ)‖ = 1)
    (hun : ∀ q ∈ Z, OUnit a q.1 ε u) (x y : K) :
    (∀ q ∈ Z, SameRes hK a q.1 q.2 (u * coordHom hK ε x + t) (u * coordHom hK ε y + t)) ↔
      ∀ q ∈ zshift ε Z, SameRes hK a q.1 q.2 x y := by
  constructor
  · intro h q hq
    have hq' := mem_zshift.1 hq
    have := (sameRes_omotion_iff (ha _ hq') hu (hun _ hq') (q.2 + ε) x y).1 (h _ hq')
    rwa [fin_two_add_add] at this
  · intro h q hq
    refine (sameRes_omotion_iff (ha q hq) hu (hun q hq) q.2 x y).2 ?_
    refine h (q.1, q.2 + ε) (mem_zshift.2 ?_)
    rw [fin_two_add_add]
    exact hq

/-- A contracting multiplier forces a residue of the outputs: if the inputs `w, w'` are integral
in the coordinate `c'`, the outputs differ in the coordinate `c` by `m` times the inputs'
difference in the coordinate `c'`, and `v(m) v(a_{c'}) < v(a_c)`, then the outputs have the same
first residue in the coordinate `c`. -/
theorem sameRes_of_contracting {c c' : Fin 2} {m w w' o o' : K}
    (hw : NInt hK a z₀ 𝔭 c' w) (hw' : NInt hK a z₀ 𝔭 c' w')
    (hdiff : coordHom hK c o' - coordHom hK c o = m * (coordHom hK c' w' - coordHom hK c' w))
    (hm : 𝔭.valuation K m * 𝔭.valuation K (a 𝔭 c') < 𝔭.valuation K (a 𝔭 c)) :
    SameRes hK a 𝔭 c o o' := by
  unfold SameRes orderVector
  rw [hdiff, Valuation.map_mul]
  exact lt_of_le_of_lt (mul_le_mul' le_rfl (val_sub_le_of_int hw hw')) hm

/-- **A nonunit motion forces an output residue** (Section 15: "Otherwise one input residue and one
output residue are each constant on the point matches, by taking differences of matches"): for
`|u| = 1` and a motion that is not a unit at `𝔭`, the images of its matches in a set of points
integral at `𝔭` all have the same first residue in one coordinate. -/
theorem exists_forced_out (ha : ∀ c, a 𝔭 c ≠ 0) {u t : K} (hu : ‖(u : ℂ)‖ = 1) {ε : Fin 2}
    (hnu : ¬ OUnit a 𝔭 ε u) {Q : Finset K} (hQ : ∀ x ∈ Q, ∀ c, NInt hK a z₀ 𝔭 c x) :
    ∃ c : Fin 2, ∀ w ∈ omatch hK Q ε (u, t), ∀ w' ∈ omatch hK Q ε (u, t),
      SameRes hK a 𝔭 c (u * coordHom hK ε w + t) (u * coordHom hK ε w' + t) := by
  have hpos : ∀ c, 0 < 𝔭.valuation K (a 𝔭 c) := fun c => (Valuation.pos_iff _).2 (ha c)
  set μ : K := u * a 𝔭 ε / a 𝔭 0 with hμ
  have hμa : μ * a 𝔭 0 = u * a 𝔭 ε := by rw [hμ]; field_simp [ha 0]
  unfold OUnit at hnu
  rw [← hμ] at hnu
  rcases lt_or_gt_of_ne hnu with hlt | hgt
  · -- the multiplier to the output coordinate `0` contracts
    refine ⟨0, fun w hw w' hw' => ?_⟩
    have hwQ := (mem_omatch.1 hw).1
    have hw'Q := (mem_omatch.1 hw').1
    refine sameRes_of_contracting (c' := ε) (m := u) (hQ _ hwQ ε) (hQ _ hw'Q ε) ?_ ?_
    · simp only [coordHom_zero, RingHom.id_apply]; ring
    · rw [← Valuation.map_mul, ← hμa, Valuation.map_mul]
      calc 𝔭.valuation K μ * 𝔭.valuation K (a 𝔭 0) < 1 * 𝔭.valuation K (a 𝔭 0) :=
            (mul_lt_mul_iff_left₀ (hpos 0)).2 hlt
        _ = _ := one_mul _
  · -- the multiplier to the output coordinate `1` contracts
    refine ⟨1, fun w hw w' hw' => ?_⟩
    have hwQ := (mem_omatch.1 hw).1
    have hw'Q := (mem_omatch.1 hw').1
    refine sameRes_of_contracting (c' := 1 + ε) (m := coordHom hK 1 u) (hQ _ hwQ _)
      (hQ _ hw'Q _) ?_ ?_
    · simp only [map_add, map_mul, coordHom_coordHom]; ring
    · have h := congrArg (𝔭.valuation K) (conj_mul_a_mul (hK := hK) ha (ε := ε) hu)
      rw [Valuation.map_mul, Valuation.map_mul] at h
      have hp : 0 < 𝔭.valuation K (coordHom hK 1 u) * 𝔭.valuation K (a 𝔭 (1 + ε)) := by
        rw [← Valuation.map_mul]
        exact (Valuation.pos_iff _).2
          (mul_ne_zero ((map_ne_zero _).2 (ne_zero_of_norm_eq_one hu)) (ha _))
      rw [← h]
      calc 𝔭.valuation K (coordHom hK 1 u) * 𝔭.valuation K (a 𝔭 (1 + ε))
          = 𝔭.valuation K (coordHom hK 1 u) * 𝔭.valuation K (a 𝔭 (1 + ε)) * 1 :=
            (mul_one _).symm
        _ < _ := (mul_lt_mul_iff_right₀ hp).2 hgt

/-- **Both forced residues**: at a nonunit place the matches of the motion in a set of integral
points have a common first residue in one input coordinate, and their images in one output
coordinate. -/
theorem exists_forced_pair (ha : ∀ c, a 𝔭 c ≠ 0) {g : K × K} (hu : ‖(g.1 : ℂ)‖ = 1)
    {ε : Fin 2} (hnu : ¬ OUnit a 𝔭 ε g.1) {Q : Finset K}
    (hQ : ∀ x ∈ Q, ∀ c, NInt hK a z₀ 𝔭 c x) :
    ∃ c₁ c₂ : Fin 2, ∀ w ∈ omatch hK Q ε g, ∀ w' ∈ omatch hK Q ε g,
      SameRes hK a 𝔭 c₁ w w' ∧
        SameRes hK a 𝔭 c₂ (g.1 * coordHom hK ε w + g.2) (g.1 * coordHom hK ε w' + g.2) := by
  obtain ⟨c₁, h₁⟩ := exists_forced_coord ha hu hnu hQ (t := g.2)
  obtain ⟨c₂, h₂⟩ := exists_forced_out ha hu hnu hQ (t := g.2)
  rw [Prod.mk.eta] at h₁ h₂
  exact ⟨c₁, c₂, fun w hw w' hw' => ⟨h₁ w hw w' hw', h₂ w hw w' hw'⟩⟩

end Places

section Counts

variable {K : IntermediateField ℚ ℂ} {hK : ConjStable K}

/-- The internal comparisons of a set of at most `n` points: at most `C(4 + 6 log 2n)|X|³`
(Guth and Katz). -/
theorem card_cmp_self_le_of_card_le {X : Finset K} {C : ℝ} {n : ℕ} (hC : 0 ≤ C)
    (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C) (hX : #X ≤ n) :
    (#(cmpBetween X.offDiag X.offDiag) : ℝ) ≤ C * (4 + 6 * Real.log (2 * n)) * #X ^ 3 := by
  have h := card_cmp_self_le hC (hGK (X.image (algebraMap K ℂ)))
  rcases Nat.eq_zero_or_pos #X with h0 | hpos
  · rw [card_eq_zero.1 h0]
    simp [cmpBetween]
  have hle : Real.log #X ≤ Real.log (2 * n) := by
    refine Real.log_le_log (by exact_mod_cast hpos) ?_
    have : (#X : ℝ) ≤ n := by exact_mod_cast hX
    linarith
  calc _ ≤ C * #X ^ 3 * (4 + 6 * Real.log #X) := h
    _ ≤ C * #X ^ 3 * (4 + 6 * Real.log (2 * n)) := by gcongr
    _ = _ := by ring

/-- The matches of `w ↦ u σ_ε(w) + t` from `D` into `E` are those of `z ↦ uz + t` from `σ_ε(D)`
into `E`. -/
theorem card_ointo_offDiag (D E : Finset K) (ε : Fin 2) (g : K × K) :
    #((ointo hK D E ε g).offDiag) =
      #(((D.image (coordHom hK ε)).filter fun x => g.1 * x + g.2 ∈ E).offDiag) := by
  have h : (D.image (coordHom hK ε)).filter (fun x => g.1 * x + g.2 ∈ E) =
      (ointo hK D E ε g).image (coordHom hK ε) := by
    rw [ointo, filter_image]
  rw [h, offDiag_card, offDiag_card, card_image_of_injective _ (coordHom hK ε).injective]

/-- **(15.3) in either orientation** (Guth and Katz, and Cauchy–Schwarz in the length): for
`|D|, |E| ≤ n` and motions with `|u| = 1`, `∑_g l_g(l_g − 1) ≤ c|D||E|√(|D||E|)`,
`c = C(4 + 6 log 2n)`, where `l_g` counts the matches from `D` into `E`. -/
theorem sum_offDiag_ointo_le {C : ℝ} {n : ℕ} (hC : 0 ≤ C)
    (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C) {D E : Finset K} (hD : #D ≤ n) (hE : #E ≤ n)
    (ε : Fin 2) (Gs : Finset (K × K)) (hGs : ∀ g ∈ Gs, ‖(g.1 : ℂ)‖ = 1) :
    (∑ g ∈ Gs, (#((ointo hK D E ε g).offDiag) : ℝ)) ≤
      C * (4 + 6 * Real.log (2 * n)) * (#D * #E) * √(#D * #E) := by
  set D' := D.image (coordHom hK ε) with hD'def
  have hD' : #D' = #D := card_image_of_injective _ (coordHom hK ε).injective
  have h1 := sum_offDiag_matches_le D' E Gs hGs
  have hlog : 0 ≤ 4 + 6 * Real.log (2 * n) := by
    have := log_two_mul_nonneg n
    linarith
  have h2 := card_cmp_le_of_energy (A := D') (B := E) (c := C * (4 + 6 * Real.log (2 * n)))
    (mul_nonneg hC hlog) (card_cmp_self_le_of_card_le hC hGK (hD'.le.trans hD))
    (card_cmp_self_le_of_card_le hC hGK hE)
  rw [hD'] at h2
  simp_rw [card_ointo_offDiag]
  calc (∑ g ∈ Gs, (#(((D'.filter fun x => g.1 * x + g.2 ∈ E).offDiag)) : ℝ))
      = ((∑ g ∈ Gs, #(((D'.filter fun x => g.1 * x + g.2 ∈ E).offDiag)) : ℕ) : ℝ) := by
        push_cast; rfl
    _ ≤ #(cmpBetween D'.offDiag E.offDiag) := by exact_mod_cast h1
    _ ≤ _ := h2

/-- **(15.3) summed over pairs of classes**: if for every motion `g` of `Gs` some pair `(D, E)` in
`𝒟 × ℰ` contains all the matches counted by `F g` (`F g ⊆ ointo D E g`), then
`∑_g |F g|(|F g| − 1)` is at most the sum over the pairs of the repeated counts. -/
theorem sum_offDiag_le_classes (𝒟 ℰ : Finset (Finset K)) (ε : Fin 2) (Gs : Finset (K × K))
    (F : K × K → Finset K)
    (hF : ∀ g ∈ Gs, ∃ D ∈ 𝒟, ∃ E ∈ ℰ, F g ⊆ ointo hK D E ε g) :
    ∑ g ∈ Gs, #((F g).offDiag) ≤
      ∑ D ∈ 𝒟, ∑ E ∈ ℰ, ∑ g ∈ Gs, #((ointo hK D E ε g).offDiag) := by
  calc ∑ g ∈ Gs, #((F g).offDiag)
      ≤ ∑ g ∈ Gs, ∑ D ∈ 𝒟, ∑ E ∈ ℰ, #((ointo hK D E ε g).offDiag) := by
        refine sum_le_sum fun g hg => ?_
        obtain ⟨D, hD, E, hE, hsub⟩ := hF g hg
        calc #((F g).offDiag) ≤ #((ointo hK D E ε g).offDiag) :=
              card_le_card (offDiag_mono hsub)
          _ ≤ ∑ E' ∈ ℰ, #((ointo hK D E' ε g).offDiag) :=
              single_le_sum (f := fun E' => #((ointo hK D E' ε g).offDiag))
                (fun _ _ => Nat.zero_le _) hE
          _ ≤ ∑ D' ∈ 𝒟, ∑ E' ∈ ℰ, #((ointo hK D' E' ε g).offDiag) :=
              single_le_sum (f := fun D' => ∑ E' ∈ ℰ, #((ointo hK D' E' ε g).offDiag))
                (fun _ _ => Nat.zero_le _) hD
    _ = ∑ D ∈ 𝒟, ∑ E ∈ ℰ, ∑ g ∈ Gs, #((ointo hK D E ε g).offDiag) := by
        rw [sum_comm]
        refine sum_congr rfl fun D _ => ?_
        rw [sum_comm]

end Counts

end ArithmeticRigidity.AssertionB
