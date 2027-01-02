import ArithmeticRigidity
import Statements

/-!
# The statements of `Statements.lean` are the ones that our project assumes

`ArithmeticRigidity` is our Lean project, and `Asm5.Remaining5` is its list of assumed classical theorems.
Corollary E also assumes `PartI.BernaysTheorem`. The theorem `all_iff` says that the list of
`Statements.lean` is equivalent to the two together.

The definitions are compared by unfolding: wherever `Iff.rfl` or `h` closes a goal, Lean has checked that
the copy and the original unfold to the same statement. The structures `CField` and `IsGrossen` are declared
in both places, so for them the fields are passed on one by one.
-/

open ArithmeticRigidity

/-- A field of the project, as a field of `Statements.lean`. -/
def toCopy (K : CField) : Assumed.CField := ⟨K.K, K.finite, K.conj_mem, K.not_real⟩

/-- A field of `Statements.lean`, as a field of the project. -/
def ofCopy (K : Assumed.CField) : CField := ⟨K.K, K.finite, K.conj_mem, K.not_real⟩

attribute [local instance] PartIII.numberField_K PartIII.numberField_F
attribute [local instance] Assumed.numberField_K Assumed.numberField_F

/-! ## Statements that do not mention a field `K` -/

theorem s1 : Assumed.HalberstamRichertInequality ↔ PartII.HRProof.HalberstamRichertInequality := Iff.rfl
theorem s2 : Assumed.MertensProduct ↔ PartII.LemmaRProof.MertensProduct := Iff.rfl
theorem s3 : Assumed.BesselDecay ↔ PartII.LemmaRProof.BesselDecay := Iff.rfl
theorem s4 : Assumed.Gauss.LandauTheorem ↔ PartII.Classical.LandauTheorem := Iff.rfl
theorem s5 : Assumed.Gauss.PracharTheorem ↔ PartII.Classical.PracharTheorem := Iff.rfl
theorem s6 : Assumed.Gauss.HeckeMertensRayClasses ↔ PartII.Classical.HeckeMertensRayClasses := Iff.rfl
theorem s7 : Assumed.Gauss.MertensOneModFour ↔ PartII.HRProof.MertensOneModFour := Iff.rfl
theorem s8 : Assumed.Gauss.HeckeEquidistribution ↔ PartII.PropFProof.HeckeEquidistribution :=
  ⟨fun h M χ ℓ hM hG hN => h M χ ℓ hM ⟨hG.mul, hG.periodic, hG.norm_one, hG.zero, hG.units⟩ hN,
   fun h M χ ℓ hM hG hN => h M χ ℓ hM ⟨hG.mul, hG.periodic, hG.norm_one, hG.zero, hG.units⟩ hN⟩
theorem s9 : Assumed.Gauss.GaussPrimeIdealTheorem ↔ PartII.PropFProof.GaussPrimeIdealTheorem := Iff.rfl
theorem s10 : Assumed.Eis.BernaysTheorem ↔ PartI.BernaysTheorem := Iff.rfl
theorem s10' : Assumed.Eis.BernaysTheorem ↔ PartII.Eis.Classical.LandauTheorem := Iff.rfl
theorem s11 : Assumed.Eis.PracharTheorem ↔ PartII.Eis.Classical.PracharTheorem := Iff.rfl
theorem s12 : Assumed.Eis.HeckeMertensRayClasses ↔ PartII.Eis.Classical.HeckeMertensRayClasses := Iff.rfl
theorem s13 : Assumed.Eis.MertensOneModThree ↔ PartII.Eis.HRProof.MertensOneModThree := Iff.rfl
theorem s14 : Assumed.Eis.HeckeEquidistribution ↔ PartII.Eis.PropFProof.HeckeEquidistribution :=
  ⟨fun h M χ ℓ hM hG hN => h M χ ℓ hM ⟨hG.mul, hG.periodic, hG.norm_one, hG.zero, hG.units⟩ hN,
   fun h M χ ℓ hM hG hN => h M χ ℓ hM ⟨hG.mul, hG.periodic, hG.norm_one, hG.zero, hG.units⟩ hN⟩
theorem s15 : Assumed.Eis.EisPrimeIdealTheorem ↔ PartII.Eis.PropFProof.EisPrimeIdealTheorem := Iff.rfl
theorem s17 : Assumed.Gap.XiMonotone ↔ PartIII.NonCM.XiMonotone := Iff.rfl
theorem s18 : Assumed.Gap.DedekindZetaTwoLe ↔ PartIII.NonCM.DedekindZetaTwoLe := Iff.rfl
theorem s20 : Assumed.Delange ↔ PartIV.EQ.Delange := Iff.rfl
theorem s27 : Assumed.CharacterExtension ↔ PartIV.EQ.CharacterExtension := Iff.rfl
theorem s28 : Assumed.CharactersDense ↔ PartIV.EQ.CharactersDense := Iff.rfl
theorem s29 : Assumed.CompactAbelianSeparates ↔ PartIV.PFU.CompactAbelianSeparates := Iff.rfl

/-! ## Statements about one field `K`, or about all of them -/

theorem s16 : Assumed.Gap.ChevalleyAmbiguous ↔ PartIII.NonCM.ChevalleyAmbiguous :=
  ⟨fun h K => h (toCopy K), fun h K => h (ofCopy K)⟩
theorem s19 : Assumed.Gap.DedekindRamified ↔ PartIII.DedekindRamified :=
  ⟨fun h K => h (toCopy K), fun h K => h (ofCopy K)⟩

section Number
variable (k : Type) [Field k] [NumberField k]
theorem s21 : Assumed.HeckeL k ↔ PartIV.EQ.HeckeL k := Iff.rfl
theorem s22 : Assumed.HeckeZeta k ↔ PartIV.EQ.HeckeZeta k := Iff.rfl
theorem s30 : Assumed.HeckeMertensWeak k ↔ PartIV.Hecke.HeckeMertensWeak k := Iff.rfl
end Number

theorem s23 (K : CField) : Assumed.HasseNormTheorem (toCopy K) ↔ PartIV.EQ.HasseNormTheorem K := Iff.rfl
theorem s24 (K : CField) : Assumed.LocalSymbols (toCopy K) ↔ PartIV.EQ.LocalSymbols K := Iff.rfl
theorem s25 (K : CField) : Assumed.SymbolProductFormula (toCopy K) ↔ PartIV.EQ.SymbolProductFormula K :=
  Iff.rfl
theorem s26 (K : CField) : Assumed.WeakApproximation (toCopy K) ↔ PartIV.EQ.WeakApproximation K := Iff.rfl

/-! ## A field other than `ℚ(i)` and `ℚ(ω)`

The project assumes the statements about a field `K` for all `K` other than these two, and it assumes S20, S27,
S28 and S29 in the same place. So the converse in `all_iff` needs one such field. -/

/-- Complex conjugation as a `ℚ`-algebra homomorphism. -/
noncomputable def conjQ : ℂ →ₐ[ℚ] ℂ := (Complex.conjAe.toAlgHom).restrictScalars ℚ

theorem conjQ_map_le (L : IntermediateField ℚ ℂ) (h : ∀ z ∈ L, (starRingEnd ℂ) z ∈ L) :
    L.map conjQ ≤ L := by
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz

theorem conj_mem_Qi' {z : ℂ} (hz : z ∈ Qi) : (starRingEnd ℂ) z ∈ Qi := by
  obtain ⟨p, q, rfl⟩ := PartII.exists_rat_of_mem_Qi hz
  have h1 : (Complex.I : ℂ) ∈ Qi := IntermediateField.mem_adjoin_simple_self ℚ _
  have h2 : (starRingEnd ℂ) ((p : ℂ) + q * Complex.I) = (p : ℂ) - q * Complex.I := by
    simp [sub_eq_add_neg]
  rw [h2]
  exact sub_mem (Qi.algebraMap_mem p) (mul_mem (Qi.algebraMap_mem q) h1)

/-- The field `ℚ(i, ω)`, which is neither `ℚ(i)` nor `ℚ(ω)`. -/
noncomputable def someField : CField where
  K := Qi ⊔ Qω
  finite := by
    have h1 : FiniteDimensional ℚ Qi := Module.finite_of_finrank_pos (by rw [PartIII.finrank_Qi]; norm_num)
    have h2 : FiniteDimensional ℚ Qω := Module.finite_of_finrank_pos (by rw [PartIII.finrank_Qω]; norm_num)
    exact IntermediateField.finiteDimensional_sup Qi Qω
  conj_mem := by
    intro z hz
    have h : (Qi ⊔ Qω).map conjQ ≤ Qi ⊔ Qω := by
      rw [IntermediateField.map_sup]
      exact sup_le_sup (conjQ_map_le Qi fun z hz => conj_mem_Qi' hz)
        (conjQ_map_le Qω fun z hz => conj_mem_Qω hz)
    exact h ⟨z, hz, rfl⟩
  not_real := ⟨Complex.I, (le_sup_left : Qi ≤ Qi ⊔ Qω) (IntermediateField.mem_adjoin_simple_self ℚ _),
    by simp⟩

theorem someField_ne_Qω : someField.K ≠ Qω := by
  intro h
  have h2 : FiniteDimensional ℚ Qω := Module.finite_of_finrank_pos (by rw [PartIII.finrank_Qω]; norm_num)
  have h3 : Qi ≤ Qω := le_sup_left.trans h.le
  exact PartIII.Qi_ne_Qω (IntermediateField.eq_of_le_of_finrank_eq h3
    (by rw [PartIII.finrank_Qi, PartIII.finrank_Qω]))

theorem someField_ne_Qi : someField.K ≠ Qi := by
  intro h
  have h1 : FiniteDimensional ℚ Qi := Module.finite_of_finrank_pos (by rw [PartIII.finrank_Qi]; norm_num)
  have h3 : Qω ≤ Qi := le_sup_right.trans h.le
  exact PartIII.Qi_ne_Qω (IntermediateField.eq_of_le_of_finrank_eq h3
    (by rw [PartIII.finrank_Qi, PartIII.finrank_Qω])).symm

/-! ## The whole list -/

theorem all_iff : Assumed.All ↔ Asm5.Remaining5 ∧ PartI.BernaysTheorem := by
  constructor
  · intro h
    refine ⟨⟨⟨s1.1 h.s1, s2.1 h.s2, s3.1 h.s3⟩,
      ⟨s4.1 h.s4, s5.1 h.s5, s6.1 h.s6, s7.1 h.s7, s8.1 h.s8, s9.1 h.s9⟩,
      ⟨s10'.1 h.s10, s11.1 h.s11, s12.1 h.s12, s13.1 h.s13, s14.1 h.s14, s15.1 h.s15⟩,
      ⟨s16.1 h.s16, s17.1 h.s17, s18.1 h.s18, s19.1 h.s19⟩, fun K h1 h2 => ?_⟩, s10.1 h.s10⟩
    have f := h.fields (toCopy K) h1 h2
    exact ⟨⟨s20.1 h.s20, f.s21F, f.s22F, f.s21K, f.s22K, (s23 K).1 f.s23, (s24 K).1 f.s24,
      (s25 K).1 f.s25, (s26 K).1 f.s26, s27.1 h.s27, s28.1 h.s28⟩, f.s30, s29.1 h.s29⟩
  · rintro ⟨⟨c, g, e, p, f⟩, hB⟩
    have f0 := f someField someField_ne_Qω someField_ne_Qi
    exact
      { s1 := s1.2 c.halberstamRichert, s2 := s2.2 c.mertensProduct, s3 := s3.2 c.bessel
        s4 := s4.2 g.landau, s5 := s5.2 g.prachar, s6 := s6.2 g.heckeMertens, s7 := s7.2 g.mertens4
        s8 := s8.2 g.hecke, s9 := s9.2 g.pit
        s10 := s10.2 hB, s11 := s11.2 e.prachar, s12 := s12.2 e.heckeMertens, s13 := s13.2 e.mertens3
        s14 := s14.2 e.hecke, s15 := s15.2 e.pit
        s16 := s16.2 p.chevalley, s17 := s17.2 p.xi, s18 := s18.2 p.zetaTwo, s19 := s19.2 p.dedekind
        s20 := s20.2 f0.eq.delange, s27 := s27.2 f0.eq.charExt, s28 := s28.2 f0.eq.charDense
        s29 := s29.2 f0.compactAbelian
        fields := fun K h1 h2 =>
          have t := f (ofCopy K) h1 h2
          { s21K := t.eq.heckeK, s21F := t.eq.heckeF, s22K := t.eq.zetaK, s22F := t.eq.zetaF
            s23 := (s23 (ofCopy K)).2 t.eq.hasse, s24 := (s24 (ofCopy K)).2 t.eq.symbols
            s25 := (s25 (ofCopy K)).2 t.eq.product, s26 := (s26 (ofCopy K)).2 t.eq.weakApprox
            s30 := t.heckeMertens } }

#print axioms all_iff
