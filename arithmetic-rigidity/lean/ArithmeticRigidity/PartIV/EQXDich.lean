/-
# Part IV, Lemma `nc:lem:weak`: the case distinction of part (i) (`EQW.WeakDich`)

Paper: `hexagon/part4.tex`, Lemma `nc:lem:weak`, proof of (i) ("The inner sum is `o(y/√(log y))`
unless one of the following holds …", lines 937 to 957).

## Results

* `weakDich : EQLiterature K → LemHasseB K → LemHasseC K 𝔞 → LemChar K → LemDirichlet K →
  WeakDich K` (the field `weakDich` of `Asm4.PartIVPaperSteps4`; of the literature only
  `LocalSymbols K` is used);
* `lemWeak : EQLiterature K → LemChar K → LemWeak K 𝔞`: Lemma `nc:lem:weak` on the characters of
  `𝕋_F` from the cited theorems and Lemma `nc:lem:char` alone.

Pieces: `etaHom` (`η_v` for ramified `v` as a continuous character of order two of `F_v^×`, from
(N) = `LocalSymbols`), `etaChar` (`η_Ram` as a `LocalChar` on any finite `S ⊇ Ram`),
`etaChar_eval`, `not_ram_of_unramified` (`η_Ram` unramified forces `r = 0`), `char_trivial`
("every ideal class contains ideals prime to `V`", in the form: an ideal character trivial on the
principal ideals and on the ideals prime to `P` is trivial), `isInfChar0_mul_sgn` (`ω sgn_E` is a
continuous character of `F_ℝ^×` trivial on `ℝ_{>0}`).

## Hypotheses

None of its own. `weakDich` has exactly the premises of the field; `lemWeak` has (L)
`EQLiterature K` and (P) `EQO.LemChar K`.

## ISSUES

1. Paper, lines 941 to 944 (already noted in `EQWWeak.lean`, item 2): Lemma `nc:lem:char`(ii) is
   applied to `υχ` although `χ` is a character of `I^{Ram}` only. Here `χ = chiF` (value `1` at
   the ramified primes), and the hypothesis of the lemma is only needed for `ν` prime to
   `V ∪ Ram`, where Lemma `nc:lem:hasse`(b) applies; so the argument is correct as it stands.
2. Paper, second case: "`υχ` is then trivial on all principal ideals" uses `ω sgn_E = 1` on
   `F_ℝ^×` together with Lemma `nc:lem:hasse`(c) (`χ((ν)) = sgn_E(ν)` for all `ν` when `r = 0`);
   the conclusion "`υ = χ` on `I_F`" then also uses `χ² = 1`. No gap.
3. `LemHasseC K 𝔞` is used only through its first statement, which does not depend on `𝔞`.
-/
import ArithmeticRigidity.PartIV.EQXChar
import ArithmeticRigidity.PartIV.EQCLocal
import ArithmeticRigidity.PartIV.EQEDir
import ArithmeticRigidity.PartIV.EQOHasseC
import ArithmeticRigidity.PartIV.EQORam

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQX

open PartIII EQ EQS EQO EQW

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField}

/-! ## 1. `η_v` as a continuous character of `F_v^×` of order two (ramified `v`) -/

/-- `η_v` on `F_v^×`, for a ramified prime `v`. -/
def etaHom (hLS : LocalSymbols K) (v : PrimeF K) (h : IsRamPrime K v) :
    (v.adicCompletion K.F)ˣ →* ℂˣ where
  toFun u := if IsLocalNorm K v (u : v.adicCompletion K.F) then 1 else -1
  map_one' := by
    obtain ⟨c, -, hc⟩ := ((hLS v).2.2 h).2.2
    have : IsLocalNorm K v ((1 : (v.adicCompletion K.F)ˣ) : v.adicCompletion K.F) :=
      hc _ (by simp)
    exact if_pos this
  map_mul' a b := by
    have hm := ((hLS v).2.2 h).2.1 (a : v.adicCompletion K.F) b a.ne_zero b.ne_zero
    by_cases ha : IsLocalNorm K v (a : v.adicCompletion K.F) <;>
      by_cases hb : IsLocalNorm K v (b : v.adicCompletion K.F) <;>
      simp [Units.val_mul, hm, ha, hb]

theorem etaHom_apply (hLS : LocalSymbols K) (v : PrimeF K) (h : IsRamPrime K v)
    (u : (v.adicCompletion K.F)ˣ) :
    etaHom hLS v h u = if IsLocalNorm K v (u : v.adicCompletion K.F) then 1 else -1 := rfl

theorem etaHom_sq (hLS : LocalSymbols K) (v : PrimeF K) (h : IsRamPrime K v) :
    etaHom hLS v h ^ 2 = 1 := by
  ext u
  rw [MonoidHom.pow_apply, etaHom_apply]
  split_ifs <;> simp

theorem etaHom_continuous (hLS : LocalSymbols K) (v : PrimeF K) (h : IsRamPrime K v) :
    Continuous (etaHom hLS v h) := by
  apply continuous_of_continuousAt_one
  set f := fLevel hLS v with hf
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K.F
  have hx0 : Valued.v (FinitePlace.embedding v (π ^ f)) = WithZero.exp (-(f : ℤ)) := by
    rw [EQC.val_emb, map_pow, hπ, ← WithZero.exp_nsmul]
    simp
  have hne : (Valued.v : Valuation (v.adicCompletion K.F) _).restrict
      (FinitePlace.embedding v (π ^ f)) ≠ 0 := by
    intro h
    have := congrArg MonoidWithZeroHom.ValueGroup₀.embedding h
    rw [Valuation.embedding_restrict, hx0, map_zero] at this
    exact WithZero.exp_ne_zero this
  have h1 : {y : v.adicCompletion K.F | Valued.v (y - 1) < WithZero.exp (-(f : ℤ))} ∈
      𝓝 (1 : v.adicCompletion K.F) := by
    rw [Valued.mem_nhds]
    refine ⟨Units.mk0 _ hne, fun y hy => ?_⟩
    have hy' := (Valuation.restrict_lt_iff_lt_embedding _).1 hy
    rw [Units.val_mk0, Valuation.embedding_restrict, hx0] at hy'
    exact hy'
  have hmem : {u : (v.adicCompletion K.F)ˣ |
      Valued.v ((u : v.adicCompletion K.F) - 1) < WithZero.exp (-(f : ℤ))} ∈
      𝓝 (1 : (v.adicCompletion K.F)ˣ) :=
    (Units.continuous_val.continuousAt (x := (1 : (v.adicCompletion K.F)ˣ))).preimage_mem_nhds h1
  refine ContinuousAt.congr (f := fun _ => 1) continuousAt_const ?_
  filter_upwards [hmem] with u hu
  rw [etaHom_apply]
  exact (if_pos (fLevel_spec hLS h (le_of_lt hu))).symm

/-- `η_Ram` as a local character on a finite set `S` of primes (trivial outside `Ram`). -/
def etaChar (hLS : LocalSymbols K) (S : Finset (PrimeF K)) : LocalChar K S where
  comp v := if h : IsRamPrime K v then etaHom hLS v h else 1
  cont v _ := by
    by_cases h : IsRamPrime K v
    · rw [dif_pos h]; exact etaHom_continuous hLS v h
    · rw [dif_neg h]; exact continuous_const
  finOrder v _ := by
    refine ⟨2, by norm_num, ?_⟩
    by_cases h : IsRamPrime K v
    · rw [dif_pos h]; exact etaHom_sq hLS v h
    · rw [dif_neg h]; exact one_pow (M := (v.adicCompletion K.F)ˣ →* ℂˣ) 2

theorem etaChar_eval (hLS : LocalSymbols K) {S Rf : Finset (PrimeF K)}
    (hRf : (Rf : Set (PrimeF K)) = Ram K) (hsub : Rf ⊆ S) (ν : K.Fˣ) :
    (etaChar hLS S).eval K ν = etaJ K Rf (ν : K.F) := by
  have hmem : ∀ v : PrimeF K, v ∈ Rf ↔ IsRamPrime K v := fun v => by
    have : v ∈ (Rf : Set (PrimeF K)) ↔ v ∈ Ram K := by rw [hRf]
    exact this
  unfold LocalChar.eval etaJ
  rw [← Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl fun v hv => ?_
    have h := (hmem v).1 hv
    simp only [etaChar, h, ↓reduceDIte, etaHom_apply, eta]
    have e : ((Units.map (FinitePlace.embedding v).toMonoidHom ν : (v.adicCompletion K.F)ˣ) :
        v.adicCompletion K.F) = ((ν : K.F) : v.adicCompletion K.F) := rfl
    rw [e]
    split_ifs <;> simp
  · intro v _ hv
    have h : ¬ IsRamPrime K v := fun h => hv ((hmem v).2 h)
    simp [etaChar, h]

/-- An unramified `η_Ram` forces `Ram = ∅`: `η_v` is ramified at every `v ∈ Ram`. -/
theorem not_ram_of_unramified (hLS : LocalSymbols K) {S : Finset (PrimeF K)}
    (hU : (etaChar hLS S).Unramified K) {v : PrimeF K} (hv : v ∈ S) : ¬ IsRamPrime K v := by
  intro h
  obtain ⟨u, hu1, hun⟩ := ((hLS v).2.2 h).1
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu1
  have := hU v hv (Units.mk0 u hu0) hu1
  simp only [etaChar, h, ↓reduceDIte, etaHom_apply, Units.val_mk0, hun, ite_false] at this
  have h2 := congrArg (fun z : ℂˣ => (z : ℂ)) this
  norm_num at h2

/-! ## 2. Every ideal class contains an ideal prime to a given ideal -/

/-- An ideal character that is trivial on the principal ideals and on the ideals prime to `P` is
trivial ("every ideal class contains ideals prime to `V`"). -/
theorem char_trivial {ρ : Ideal (𝓞 K.F) → ℂ} (hρ : IsIdealChar K.F ρ)
    (h1 : ∀ a : 𝓞 K.F, a ≠ 0 → ρ (Ideal.span {a}) = 1) {P : Ideal (𝓞 K.F)} (hP : P ≠ ⊥)
    (h2 : ∀ 𝔠 : Ideal (𝓞 K.F), 𝔠 ≠ ⊥ → IsCoprime 𝔠 P → ρ 𝔠 = 1) {𝔪 : Ideal (𝓞 K.F)}
    (h𝔪 : 𝔪 ≠ ⊥) : ρ 𝔪 = 1 := by
  obtain ⟨γ, hγ𝔪, hγ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔪
  have hγs : Ideal.span {γ} ≤ 𝔪 := (Ideal.span_singleton_le_iff_mem _).2 hγ𝔪
  obtain ⟨𝔟, h𝔟⟩ := Ideal.dvd_iff_le.2 hγs
  have hγs0 : Ideal.span {γ} ≠ ⊥ := by simpa using hγ0
  have h𝔟0 : 𝔟 ≠ ⊥ := by
    rintro rfl
    exact hγs0 (by rw [h𝔟]; simp)
  obtain ⟨β, hβ⟩ := IsDedekindDomain.exists_sup_span_eq (I := 𝔟 * P) (J := 𝔟) Ideal.mul_le_left
    (mul_ne_zero h𝔟0 hP)
  have hβs : Ideal.span {β} ≤ 𝔟 := by rw [← hβ]; exact le_sup_right
  obtain ⟨𝔠, h𝔠⟩ := Ideal.dvd_iff_le.2 hβs
  have hcop : P ⊔ 𝔠 = ⊤ := by
    have : 𝔟 * (P ⊔ 𝔠) = 𝔟 * 1 := by rw [Ideal.mul_sup, ← h𝔠, hβ, mul_one]
    have := mul_left_cancel₀ h𝔟0 this
    rwa [Ideal.one_eq_top] at this
  by_cases h𝔠0 : 𝔠 = ⊥
  · rw [h𝔠0, sup_bot_eq] at hcop
    exact h2 𝔪 h𝔪 (Ideal.isCoprime_iff_sup_eq.2 (by rw [hcop]; simp))
  · have hβ0 : β ≠ 0 := by
      rintro rfl
      have : 𝔟 * 𝔠 = ⊥ := by rw [← h𝔠]; simp
      rcases mul_eq_zero.1 this with h | h
      · exact h𝔟0 h
      · exact h𝔠0 h
    have e : Ideal.span {γ} * 𝔠 = 𝔪 * Ideal.span {β} := by rw [h𝔟, h𝔠, mul_assoc]
    have h3 := congrArg ρ e
    rw [hρ.1 _ _ hγs0 h𝔠0, hρ.1 _ _ h𝔪 (by simpa using hβ0), h1 γ hγ0, h1 β hβ0,
      h2 𝔠 h𝔠0 (Ideal.isCoprime_iff_sup_eq.2 (by rw [sup_comm]; exact hcop)), mul_one, mul_one] at h3
    exact h3.symm

theorem prodP_ne_bot (S : Finset (PrimeF K)) : prodP K S ≠ ⊥ := by
  unfold prodP
  rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
  exact fun v _ => v.ne_bot

/-! ## 3. `ω sgn_E` and `χ² = 1` -/

theorem chiF_mul_self (𝔪 : Ideal (𝓞 K.F)) : chiF K 𝔪 * chiF K 𝔪 = 1 := by
  rw [chiF_eq]
  refine finprod_induction (fun z : ℂ => z * z = 1) (one_mul 1) (fun x y hx hy => by
    rw [mul_mul_mul_comm, hx, hy, mul_one]) fun v => ?_
  by_cases hv : IsInertP K v
  · simp only [hv, ↓reduceIte, ← mul_pow]; norm_num
  · simp [hv]

theorem sgnEinf_smul {c : ℝ} (hc : 0 < c) (x : mixedSpace K.F) :
    sgnEinf K (c • x) = sgnEinf K x := by
  rw [sgnEinf_eq, sgnEinf_eq]
  refine Finset.prod_congr rfl fun ρ _ => ?_
  have e : (c • x).1 ρ = c * x.1 ρ := rfl
  rw [e, sign_mul, sign_pos hc, one_mul]

/-- `ω sgn_E` is a continuous character of `F_ℝ^×`, trivial on `ℝ_{>0}`. -/
theorem isInfChar0_mul_sgn {ω : mixedSpace K.F → ℂ} (hω : IsInfChar0 K ω) :
    IsInfChar0 K (fun x => ω x * sgnEinf K x) := by
  have hs := sgnEinf_isInfChar K
  refine ⟨⟨hω.1.1.mul hs.1, fun x y hx hy => ?_, fun x hx => ?_⟩, fun c x hc hx => ?_⟩
  · simp only [hω.1.2.1 x y hx hy, hs.2.1 x y hx hy]; ring
  · rw [norm_mul, hω.1.2.2 x hx, hs.2.2 x hx, mul_one]
  · simp only [hω.2 c x hc hx, sgnEinf_smul hc]

/-! ## 4. The case distinction (`EQW.WeakDich`) -/

/-- **The case distinction in the proof of Lemma `nc:lem:weak`(i)**: for `υ((ν)) = ω(ν)`, either
`υ = 1`, or `r = 0` and `υ = χ`, or `∑_{S_a} υ = o(y/√(log y))`. -/
theorem weakDich {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K} (hL : EQLiterature K)
    (hB : LemHasseB K) (hC : LemHasseC K 𝔞) (hCh : LemChar K) (hD : LemDirichlet K) :
    WeakDich K := by
  intro V a υ ω hω hυ hυω
  have hLS := hL.symbols
  set Rf : Finset (PrimeF K) := (ramCount K).1.toFinset with hRfdef
  have hRf : (Rf : Set (PrimeF K)) = Ram K := (ramCount K).1.coe_toFinset
  have hne0 : ∀ (ν : K.Fˣ) (b : 𝓞 K.F), ((b : 𝓞 K.F) : K.F) = (ν : K.F) → b ≠ 0 := by
    rintro ν b hb rfl
    exact ν.ne_zero (by rw [← hb]; rfl)
  -- Lemma `nc:lem:char`(ii) for `υ`, with the trivial local character on `V`
  have h1 := (hCh V (trivChar V)).2 υ ω hυ hω.1 (fun ν b hb _ => by
    rw [trivChar_eval, one_mul, hυω b (hne0 ν b hb), hb])
  -- Lemma `nc:lem:char`(ii) for `υ χ`, with `η_Ram` on `V ∪ Ram`
  have hρ : IsIdealChar K.F (fun 𝔪 => υ 𝔪 * chiF K 𝔪) :=
    ⟨fun 𝔪 𝔫 h𝔪 h𝔫 => by
      show υ (𝔪 * 𝔫) * chiF K (𝔪 * 𝔫) = υ 𝔪 * chiF K 𝔪 * (υ 𝔫 * chiF K 𝔫)
      rw [hυ.1 𝔪 𝔫 h𝔪 h𝔫, chiF_mul h𝔪 h𝔫]; ring,
     fun 𝔪 h𝔪 => by rw [norm_mul, hυ.2 𝔪 h𝔪, norm_chiF, mul_one]⟩
  have h2 := (hCh (V ∪ Rf) (etaChar hLS (V ∪ Rf))).2 (fun 𝔪 => υ 𝔪 * chiF K 𝔪)
    (fun x => ω x * sgnEinf K x) hρ (isInfChar0_mul_sgn hω.1) (fun ν b hb hnot => by
      have hb0 := hne0 ν b hb
      have hν0 : (ν : K.F) ≠ 0 := ν.ne_zero
      show υ (Ideal.span {b}) * chiF K (Ideal.span {b}) = _
      rw [hB Rf hRf b hb0 (fun v hv => hnot v (Finset.mem_union_right _ hv)), hυω b hb0,
        etaChar_eval hLS hRf Finset.subset_union_right ν, hb, sgnE_eq_sgnEinf hν0]
      ring)
  by_cases hN1 : IsNormPower K.F (prodP K V) υ
  · -- `υ` is trivial on `I^V`: `ω = 1`, `υ` is a class character, `υ = 1`
    left
    obtain ⟨hcop, hω1, -⟩ := h1.2 hN1
    intro 𝔪 h𝔪
    exact char_trivial hυ (fun b hb => by
      rw [hυω b hb]
      exact hω1 _ (norm_emb_ne_zero (by simpa using hb))) (prodP_ne_bot V) hcop h𝔪
  by_cases hN2 : IsNormPower K.F (prodP K (V ∪ Rf)) (fun 𝔪 => υ 𝔪 * chiF K 𝔪)
  · -- `υ χ` is trivial on `I^{V ∪ Ram}`: `r = 0`, `ω sgn_E = 1`, `υ = χ`
    right; left
    obtain ⟨hcop, hω1, hU⟩ := h2.2 hN2
    have h0 : Ram K = ∅ := by
      rw [← hRf]
      refine Finset.coe_eq_empty.2 (Finset.eq_empty_of_forall_notMem fun v hv => ?_)
      have hr : IsRamPrime K v := by
        have : v ∈ (Rf : Set (PrimeF K)) := hv
        rw [hRf] at this
        exact this
      exact not_ram_of_unramified hLS hU (Finset.mem_union_right _ hv) hr
    refine ⟨h0, fun 𝔪 h𝔪 => ?_⟩
    have hone : υ 𝔪 * chiF K 𝔪 = 1 :=
      char_trivial hρ (fun b hb => by
        have hb' : ((b : 𝓞 K.F) : K.F) ≠ 0 := by simpa using hb
        show υ (Ideal.span {b}) * chiF K (Ideal.span {b}) = 1
        rw [hυω b hb, (hC h0).1 b hb, sgnE_eq_sgnEinf hb']
        exact hω1 _ (norm_emb_ne_zero hb')) (prodP_ne_bot (V ∪ Rf)) hcop h𝔪
    calc υ 𝔪 = υ 𝔪 * (chiF K 𝔪 * chiF K 𝔪) := by rw [chiF_mul_self, mul_one]
      _ = chiF K 𝔪 := by rw [← mul_assoc, hone, one_mul]
  · -- neither is of the form `N^{it}`: Lemma `nc:lem:dirichlet`(b)
    right; right
    exact hD.2.1 V V (V ∪ Rf) a υ (Finset.Subset.refl _) Finset.subset_union_left
      (by rw [← hRf]; exact Finset.coe_subset.2 Finset.subset_union_right) h1.1 h2.1 hN1 hN2

/-! ## 5. Lemma `nc:lem:weak` on characters from the cited theorems and Lemma `nc:lem:char` -/

/-- **Lemma `nc:lem:weak`** for the test functions `ω(ϑ) 1_{[0, ζ₀]}(ζ)`, from the cited theorems
and Lemma `nc:lem:char`. -/
theorem lemWeak (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) (hL : EQLiterature K)
    (hCh : LemChar K) : LemWeak K 𝔞 :=
  have hD : LemDirichlet K := EQE.lemDirichlet_of_literature K hL
  have hB : LemHasseB K := hasseB K hL.symbols hL.product
  have hC : LemHasseC K 𝔞 := hasseC K 𝔞 hL.symbols hL.product
  EQW.lemWeak_of (tildeExists K) (weakDich hL hB hC hCh hD) (EQW.allDich hCh hD)
    (EQW.omegaDet hL.weakApprox) (chiSgn hC) (sgnNe K) hC hD

end
end EQX
end PartIV
end ArithmeticRigidity
