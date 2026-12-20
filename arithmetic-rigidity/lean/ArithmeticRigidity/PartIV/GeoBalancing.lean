/-
# Part IV: balanced radii (`nc:eq:balanced`, Section `nc:sub:units`)

`Balancing K c` of `SettingStatements.lean` is proved for an explicit constant `balConst K`
depending only on `K`: `balancing K : Balancing K (balConst K)` and
`exists_balancing K : ∃ c, Balancing K c`.

Proof (the paper's): by Dirichlet's unit theorem (Mathlib: `unitLattice_span_eq_top`,
`instZLattice_unitLattice`) the logarithmic embedding of `𝒪_K^×` is a lattice in the trace-zero
hyperplane; a vector of that hyperplane is at bounded distance from the lattice
(`ZSpan.norm_fract_le`).

No `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

## ISSUES

None. (`Balancing` is the paper's statement; the constant is `exp(#places · ∑_i ‖b_i‖)` for a
basis `b_i` of the unit lattice.)
-/
import ArithmeticRigidity.PartIV.SettingStatements
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

open NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Geo

open PartIII

noncomputable section

/-! ## Products over embeddings and over places -/

/-- A product over the embeddings of a function that is equal at conjugate embeddings is the
product over the places with multiplicities. -/
theorem prod_embeddings_eq_prod_places (L : Type*) [Field L] [NumberField L]
    (f : (L →+* ℂ) → ℝ) (hf : ∀ σ, f (ComplexEmbedding.conjugate σ) = f σ) :
    ∏ σ : L →+* ℂ, f σ = ∏ w : InfinitePlace L, f w.embedding ^ mult w := by
  classical
  rw [← Finset.prod_fiberwise (Finset.univ : Finset (L →+* ℂ)) (fun σ => mk σ) f]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← card_filter_mk_eq w, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun σ hσ => ?_
  rw [Finset.mem_filter] at hσ
  rw [← hσ.2]
  rcases embedding_mk_eq σ with h | h
  · rw [h]
  · rw [h, hf]

/-- The value of such a function at `σ` is its value at the chosen embedding of the place. -/
theorem eq_at_place (L : Type*) [Field L] [NumberField L]
    (f : (L →+* ℂ) → ℝ) (hf : ∀ σ, f (ComplexEmbedding.conjugate σ) = f σ) (σ : L →+* ℂ) :
    f σ = f (mk σ).embedding := by
  rcases embedding_mk_eq σ with h | h
  · rw [h]
  · rw [h, hf]

/-! ## Dirichlet's unit theorem: the hyperplane is at bounded distance from the units -/

/-- The constant: `#places · ∑_i ‖b_i‖` for a basis `(b_i)` of the unit lattice. -/
def logConst (L : Type*) [Field L] [NumberField L] : ℝ :=
  Fintype.card (InfinitePlace L) *
    ∑ i : Fin (rank L), ‖(Module.Basis.ofZLatticeBasis ℝ (unitLattice L) (basisUnitLattice L) :
      Module.Basis (Fin (rank L)) ℝ (logSpace L)) i‖

theorem logConst_nonneg (L : Type*) [Field L] [NumberField L] : 0 ≤ logConst L := by
  unfold logConst; positivity

/-- **Dirichlet's unit theorem, in the form used for `nc:eq:balanced`**: for every vector
`a` with `∑_w n_w a_w = 0` there is a unit `ε` with `|a_w + log|ε|_w| ≤ C_L` at every place. -/
theorem exists_unit_log_near (L : Type*) [Field L] [NumberField L] (a : InfinitePlace L → ℝ)
    (ha : ∑ w, (mult w : ℝ) * a w = 0) :
    ∃ ε : (𝓞 L)ˣ, ∀ w : InfinitePlace L, |a w + Real.log (w ((ε : 𝓞 L) : L))| ≤ logConst L := by
  classical
  set B := (basisUnitLattice L).ofZLatticeBasis ℝ (unitLattice L) with hB
  set C₀ : ℝ := ∑ i, ‖B i‖ with hC₀
  have hC₀0 : 0 ≤ C₀ := by rw [hC₀]; positivity
  let v : logSpace L := fun w => -((mult w.1 : ℝ) * a w.1)
  have hfl : ((ZSpan.floor B v : Submodule.span ℤ (Set.range B)) : logSpace L) ∈ unitLattice L := by
    have h := (ZSpan.floor B v).2
    exact (SetLike.ext_iff.1 (Module.Basis.ofZLatticeBasis_span ℝ (unitLattice L)
      (basisUnitLattice L)) _).1 h
  obtain ⟨x, -, hx⟩ := hfl
  refine ⟨x.toMul, ?_⟩
  set ε : (𝓞 L)ˣ := x.toMul with hε
  have hx' : ∀ w : {w : InfinitePlace L // w ≠ w₀},
      ((ZSpan.floor B v : Submodule.span ℤ (Set.range B)) : logSpace L) w
        = mult w.1 * Real.log (w.1 ((ε : 𝓞 L) : L)) := by
    intro w
    rw [← hx]
    rfl
  have hfr := ZSpan.norm_fract_le B v
  have h1 : ∀ w : {w : InfinitePlace L // w ≠ w₀},
      |(mult w.1 : ℝ) * (a w.1 + Real.log (w.1 ((ε : 𝓞 L) : L)))| ≤ C₀ := by
    intro w
    have h2 := (norm_le_pi_norm (ZSpan.fract B v) w).trans hfr
    rw [ZSpan.fract_apply, Pi.sub_apply, hx', Real.norm_eq_abs] at h2
    have h3 : v w - mult w.1 * Real.log (w.1 ((ε : 𝓞 L) : L))
        = -((mult w.1 : ℝ) * (a w.1 + Real.log (w.1 ((ε : 𝓞 L) : L)))) := by
      simp only [v]; ring
    rwa [h3, abs_neg] at h2
  have hcard : (1 : ℝ) ≤ Fintype.card (InfinitePlace L) := by
    exact_mod_cast Fintype.card_pos
  have hle : C₀ ≤ logConst L := by
    unfold logConst
    rw [← hB, ← hC₀]
    nlinarith
  have hmul : ∀ (w : InfinitePlace L) (t : ℝ), |(mult w : ℝ) * t| ≤ logConst L →
      |t| ≤ logConst L := by
    intro w t ht
    rw [abs_mul, abs_of_pos (by exact_mod_cast mult_pos)] at ht
    have h1 : (1 : ℝ) ≤ mult w := one_le_mult
    nlinarith [abs_nonneg t]
  intro w
  by_cases hw : w = w₀
  · -- the remaining place: the sum over all places vanishes
    have hsum : ∑ w : InfinitePlace L, (mult w : ℝ) * (a w + Real.log (w ((ε : 𝓞 L) : L))) = 0 := by
      have := sum_mult_mul_log ε
      simp only [mul_add, Finset.sum_add_distrib, ha, zero_add]
      exact this
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hsum
    have h4 : (mult (w₀ : InfinitePlace L) : ℝ) * (a w₀ + Real.log (w₀ ((ε : 𝓞 L) : L)))
        = -∑ w : {w : InfinitePlace L // w ≠ w₀},
            (mult w.1 : ℝ) * (a w.1 + Real.log (w.1 ((ε : 𝓞 L) : L))) := by linarith
    apply hmul w
    rw [hw, h4, abs_neg]
    calc |∑ w : {w : InfinitePlace L // w ≠ w₀},
            (mult w.1 : ℝ) * (a w.1 + Real.log (w.1 ((ε : 𝓞 L) : L)))|
        ≤ ∑ w : {w : InfinitePlace L // w ≠ w₀},
            |(mult w.1 : ℝ) * (a w.1 + Real.log (w.1 ((ε : 𝓞 L) : L)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w : {w : InfinitePlace L // w ≠ w₀}, C₀ := Finset.sum_le_sum fun w _ => h1 w
      _ = (Fintype.card {w : InfinitePlace L // w ≠ w₀} : ℝ) * C₀ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ logConst L := by
          unfold logConst
          rw [← hB, ← hC₀]
          refine mul_le_mul_of_nonneg_right ?_ hC₀0
          exact_mod_cast Fintype.card_subtype_le _
  · exact hmul w _ ((h1 ⟨w, hw⟩).trans hle)

/-! ## Balanced radii -/

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-- The balancing constant `c_K = exp(C)`, `C = logConst K`. -/
def balConst : ℝ := Real.exp (logConst K.K)

theorem one_le_balConst : 1 ≤ balConst K := Real.one_le_exp (logConst_nonneg K.K)

theorem degree_pos : 0 < K.degree := by
  unfold CField.degree
  exact Module.finrank_pos

theorem sum_mult_eq_degree : ∑ w : InfinitePlace K.K, (mult w : ℝ) = K.degree := by
  have h := sum_mult_eq (K := K.K)
  unfold CField.degree
  exact_mod_cast h

theorem xR_pos {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) : 0 < xR K R :=
  Finset.prod_pos fun σ _ => hR.1 σ

/-- `ϱ = x(R)^{1/2g}`. -/
def rho (R : (K.K →+* ℂ) → ℝ) : ℝ := xR K R ^ (1 / (K.degree : ℝ))

theorem rho_pos {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) : 0 < rho K R :=
  Real.rpow_pos_of_pos (xR_pos K hR) _

theorem rho_pow {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) : rho K R ^ K.degree = xR K R := by
  unfold rho
  rw [← Real.rpow_natCast, ← Real.rpow_mul (xR_pos K hR).le, one_div,
    inv_mul_cancel₀ (by exact_mod_cast (degree_pos K).ne'), Real.rpow_one]

/-- **`nc:eq:balanced`**: every `R` is `ε R'` with `ε ∈ 𝒪_K^×` and `R'` balanced, with the
constant `balConst K`. -/
theorem balancing : Balancing K (balConst K) := by
  refine ⟨one_le_balConst K, fun R hR => ?_⟩
  have hρ := rho_pos K hR
  set a : InfinitePlace K.K → ℝ := fun w => Real.log (R w.embedding / rho K R) with ha
  have hsum : ∑ w, (mult w : ℝ) * a w = 0 := by
    have h1 : ∀ w : InfinitePlace K.K, (mult w : ℝ) * a w
        = (mult w : ℝ) * Real.log (R w.embedding) - (mult w : ℝ) * Real.log (rho K R) := by
      intro w
      simp only [ha]
      rw [Real.log_div (hR.1 _).ne' hρ.ne']
      ring
    simp only [h1, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, sum_mult_eq_degree, ← Real.log_pow, rho_pow K hR, xR,
      prod_embeddings_eq_prod_places K.K R hR.2, Real.log_prod (fun w _ => by
        exact pow_ne_zero _ (hR.1 _).ne')]
    simp [Real.log_pow]
  obtain ⟨ε, hε⟩ := exists_unit_log_near K.K a hsum
  refine ⟨ε, fun σ => ?_⟩
  rw [xR_unit K ε R]
  show (balConst K)⁻¹ * rho K R ≤ ‖σ ((ε : 𝓞 K.K) : K.K)‖ * R σ ∧
    ‖σ ((ε : 𝓞 K.K) : K.K)‖ * R σ ≤ balConst K * rho K R
  have hw := hε (mk σ)
  have hσ : ‖σ ((ε : 𝓞 K.K) : K.K)‖ = (mk σ) ((ε : 𝓞 K.K) : K.K) := rfl
  have hRσ : R σ = R (mk σ).embedding := eq_at_place K.K R hR.2 σ
  have hpos : 0 < (mk σ) ((ε : 𝓞 K.K) : K.K) := by
    rw [← hσ]
    exact norm_pos_iff.2 ((map_ne_zero σ).2 (by exact_mod_cast ε.ne_zero))
  rw [hσ, hRσ]
  set y : ℝ := (mk σ) ((ε : 𝓞 K.K) : K.K) * R (mk σ).embedding / rho K R with hy
  have hy0 : 0 < y := div_pos (mul_pos hpos (hR.1 _)) hρ
  have hlog : Real.log y = a (mk σ) + Real.log ((mk σ) ((ε : 𝓞 K.K) : K.K)) := by
    simp only [hy, ha]
    rw [mul_div_assoc, Real.log_mul hpos.ne' (div_pos (hR.1 _) hρ).ne']
    ring
  rw [← hlog, abs_le] at hw
  have h1 : y ≤ balConst K := by
    rw [← Real.exp_log hy0]
    exact Real.exp_le_exp.2 hw.2
  have h2 : (balConst K)⁻¹ ≤ y := by
    rw [← Real.exp_log hy0, balConst, ← Real.exp_neg]
    exact Real.exp_le_exp.2 hw.1
  have hyeq : (mk σ) ((ε : 𝓞 K.K) : K.K) * R (mk σ).embedding = y * rho K R := by
    rw [hy]; field_simp
  rw [hyeq]
  exact ⟨mul_le_mul_of_nonneg_right h2 hρ.le, mul_le_mul_of_nonneg_right h1 hρ.le⟩

/-- There is a balancing constant. -/
theorem exists_balancing : ∃ c : ℝ, Balancing K c := ⟨balConst K, balancing K⟩

end

end Geo
end PartIV
end ArithmeticRigidity
