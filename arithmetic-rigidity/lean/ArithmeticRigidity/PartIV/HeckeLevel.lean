import ArithmeticRigidity.PartIV.HeckeStatement
import ArithmeticRigidity.PartIV.PFWWithin

/-!
# A continuous character of `Γ_f` has a level

`Hlev M hM j`: elements of `Γ_f` congruent to `1` mod `M^j` at every `p ∣ M`; `exists_level`:
a continuous `ξ : Γ_f → Circle` is trivial on some `Hlev j` (compactness and no small subgroups
of the circle). No hypotheses; no issues.
-/

open NumberField NumberField.mixedEmbedding IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace Hecke

open PartIII FibM HaarOne PFW Loc FibP

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## A subgroup of the circle near `1` is trivial -/

theorem eq_one_of_pow_near {z : ℂ} (hz : ‖z‖ = 1) (h : ∀ m : ℕ, ‖z ^ (2 ^ m) - 1‖ < 1) :
    z = 1 := by
  by_contra hne
  have hd0 : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have step : ∀ w : ℂ, ‖w‖ = 1 → ‖w - 1‖ < 1 → (3 / 2) * ‖w - 1‖ ≤ ‖w ^ 2 - 1‖ := by
    intro w hw hlt
    have e : w ^ 2 - 1 = (w + 1) * (w - 1) := by ring
    rw [e, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
      have := Complex.sq_norm w
      rw [hw, Complex.normSq_apply] at this
      nlinarith
    have h1 : ‖w + 1‖ ^ 2 = (w.re + 1) ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have h2 : ‖w - 1‖ ^ 2 = (w.re - 1) ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have h3 : ‖w - 1‖ ^ 2 < 1 := by
      have := norm_nonneg (w - 1)
      nlinarith
    by_contra hcon
    have h4 : ‖w + 1‖ < 3 / 2 := not_le.1 hcon
    have h5 : ‖w + 1‖ ^ 2 < 9 / 4 := by
      have := norm_nonneg (w + 1)
      nlinarith
    nlinarith
  have ind : ∀ m : ℕ, (3 / 2 : ℝ) ^ m * ‖z - 1‖ ≤ ‖z ^ (2 ^ m) - 1‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hn : ‖z ^ (2 ^ m)‖ = 1 := by rw [norm_pow, hz, one_pow]
      have := step _ hn (h m)
      rw [← pow_mul, ← pow_succ] at this
      calc (3 / 2 : ℝ) ^ (m + 1) * ‖z - 1‖ = 3 / 2 * ((3 / 2) ^ m * ‖z - 1‖) := by ring
        _ ≤ 3 / 2 * ‖z ^ (2 ^ m) - 1‖ := by linarith
        _ ≤ _ := this
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / ‖z - 1‖) (by norm_num : (1 : ℝ) < 3 / 2)
  have h1 := ind m
  have h2 := h m
  rw [div_lt_iff₀ hd0] at hm
  linarith

/-! ## Matrices over `ℤ_p`: entrywise bounds -/

section Mat

variable {p : ℕ} [hp : Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem norm_sum_le_of_le {κ : Type*} (s : Finset κ) (f : κ → ℤ_[p]) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (PadicInt.nonarchimedean _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem entry_mul_right_le {X : Matrix ι ι ℤ_[p]} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i k, ‖X i k‖ ≤ r) (Y : Matrix ι ι ℤ_[p]) : ∀ i k, ‖(X * Y) i k‖ ≤ r := by
  intro i k
  rw [Matrix.mul_apply]
  refine norm_sum_le_of_le _ _ hr fun l _ => ?_
  rw [norm_mul]
  calc ‖X i l‖ * ‖Y l k‖ ≤ r * 1 :=
        mul_le_mul (h i l) (PadicInt.norm_le_one _) (norm_nonneg _) hr
    _ = r := mul_one r

/-- `g ≡ 1`, `h ≡ 1` entrywise imply `gh ≡ 1`. -/
theorem entry_mul_sub_one {g h : Matrix ι ι ℤ_[p]} {r : ℝ} (hr : 0 ≤ r)
    (hg : ∀ i k, ‖(g - 1) i k‖ ≤ r) (hh : ∀ i k, ‖(h - 1) i k‖ ≤ r) :
    ∀ i k, ‖(g * h - 1) i k‖ ≤ r := by
  intro i k
  have e : g * h - 1 = (g - 1) * h + (h - 1) := by rw [sub_mul, one_mul]; abel
  rw [e, Matrix.add_apply]
  exact (PadicInt.nonarchimedean _ _).trans (max_le (entry_mul_right_le hr hg h i k) (hh i k))

end Mat

/-! ## The level of a continuous character of `Γ_f` -/

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-- The matrix of an element of `𝒪¹_{K,p}`. -/
def mat {p : ℕ} [Fact p.Prime] (g : GU K 𝔞 p) : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p] :=
  ((g : (Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])ˣ) : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])

theorem mat_mul {p : ℕ} [Fact p.Prime] (g h : GU K 𝔞 p) : mat (g * h) = mat g * mat h := rfl

theorem mat_one {p : ℕ} [Fact p.Prime] : mat (1 : GU K 𝔞 p) = 1 := rfl

theorem mat_injective {p : ℕ} [Fact p.Prime] : Function.Injective (mat (K := K) (𝔞 := 𝔞) (p := p)) :=
  fun _ _ h => Subtype.ext (Units.ext h)

theorem continuous_mat_entry {p : ℕ} [Fact p.Prime] (i k : IdxA K 𝔞) :
    Continuous fun g : GU K 𝔞 p => mat g i k := by
  have h : Continuous fun g : GU K 𝔞 p =>
      ((g : (Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])ˣ) : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p]) :=
    Units.continuous_val.comp continuous_subtype_val
  exact h.matrix_elem i k

/-- The elements of `Γ_f` that are `≡ 1` modulo `M^j`. -/
def Hlev (M : ℕ) (hM : 1 ≤ M) (j : ℕ) : Set (GamF K 𝔞 M hM) :=
  {b | ∀ (q : primesDvd M hM) (i k : IdxA K 𝔞),
    ‖(mat (b q) - 1) i k‖ ≤ ‖((M : ℕ) : ℤ_[((q : Nat.Primes) : ℕ)])‖ ^ j}

theorem one_mem_Hlev (M : ℕ) (hM : 1 ≤ M) (j : ℕ) : (1 : GamF K 𝔞 M hM) ∈ Hlev M hM j := by
  intro q i k
  have : mat ((1 : GamF K 𝔞 M hM) q) = 1 := rfl
  rw [this, sub_self, Matrix.zero_apply, norm_zero]
  positivity

theorem mul_mem_Hlev {M : ℕ} {hM : 1 ≤ M} {j : ℕ} {b c : GamF K 𝔞 M hM}
    (hb : b ∈ Hlev M hM j) (hc : c ∈ Hlev M hM j) : b * c ∈ Hlev M hM j := by
  intro q i k
  have : mat ((b * c) q) = mat (b q) * mat (c q) := rfl
  rw [this]
  exact entry_mul_sub_one (by positivity) (hb q) (hc q) i k

theorem pow_mem_Hlev {M : ℕ} {hM : 1 ≤ M} {j : ℕ} {b : GamF K 𝔞 M hM}
    (hb : b ∈ Hlev M hM j) (n : ℕ) : b ^ n ∈ Hlev M hM j := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_Hlev M hM j
  | succ n ih => rw [pow_succ]; exact mul_mem_Hlev ih hb

theorem Hlev_anti (M : ℕ) (hM : 1 ≤ M) (j : ℕ) :
    Hlev (K := K) (𝔞 := 𝔞) M hM (j + 1) ⊆ Hlev M hM j := by
  intro b hb q i k
  refine (hb q i k).trans ?_
  rw [pow_succ]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

theorem isClosed_Hlev (M : ℕ) (hM : 1 ≤ M) (j : ℕ) :
    IsClosed (Hlev (K := K) (𝔞 := 𝔞) M hM j) := by
  unfold Hlev
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun q => isClosed_iInter fun i => isClosed_iInter fun k => ?_
  refine isClosed_le ?_ continuous_const
  refine continuous_norm.comp ?_
  have h1 : Continuous fun b : GamF K 𝔞 M hM => mat (b q) i k :=
    (continuous_mat_entry i k).comp (continuous_apply q)
  have h2 : (fun b : GamF K 𝔞 M hM => (mat (b q) - 1) i k)
      = fun b : GamF K 𝔞 M hM => mat (b q) i k - (1 : Matrix (IdxA K 𝔞) (IdxA K 𝔞) _) i k := rfl
  rw [h2]
  exact h1.sub continuous_const

theorem norm_M_lt_one {M : ℕ} (hM : 1 ≤ M) (q : primesDvd M hM) :
    ‖((M : ℕ) : ℤ_[((q : Nat.Primes) : ℕ)])‖ < 1 := by
  have hq : ((q : Nat.Primes) : ℕ) ∣ M := (mem_primesDvd hM q).1 q.2
  rw [PadicInt.norm_natCast_lt_one_iff]
  exact hq

theorem iInter_Hlev {M : ℕ} {hM : 1 ≤ M} {b : GamF K 𝔞 M hM} (hb : ∀ j, b ∈ Hlev M hM j) :
    b = 1 := by
  funext q
  apply mat_injective
  have h1 : mat ((1 : GamF K 𝔞 M hM) q) = 1 := rfl
  rw [h1]
  refine Matrix.ext fun i k => ?_
  have h0 : (mat (b q) - 1) i k = 0 := by
    by_contra hne
    have hpos : 0 < ‖(mat (b q) - 1) i k‖ := norm_pos_iff.2 hne
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hpos (norm_M_lt_one hM q)
    exact absurd (hb j q i k) (not_le.2 hj)
  have h2 : (mat (b q) - 1) i k = mat (b q) i k - (1 : Matrix (IdxA K 𝔞) (IdxA K 𝔞) _) i k := rfl
  rw [h2] at h0
  exact sub_eq_zero.1 h0

/-- **A continuous character of `Γ_f` has a level**: it is trivial on the elements `≡ 1` modulo
`M^j` for some `j`. -/
theorem exists_level {M : ℕ} (hM : 1 ≤ M) (ξ : GamF K 𝔞 M hM →* Circle) (hξ : Continuous ξ) :
    ∃ j : ℕ, ∀ b ∈ Hlev M hM j, ξ b = 1 := by
  by_contra hno
  push Not at hno
  set C : Set (GamF K 𝔞 M hM) := {b | 1 ≤ ‖((ξ b : Circle) : ℂ) - 1‖} with hC
  have hCcl : IsClosed C :=
    isClosed_le continuous_const
      (continuous_norm.comp ((continuous_subtype_val.comp hξ).sub continuous_const))
  have hne : ∀ j, (Hlev M hM j ∩ C).Nonempty := by
    intro j
    obtain ⟨b, hb, hb1⟩ := hno j
    have hz : ‖((ξ b : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
    have : ¬ ∀ m : ℕ, ‖((ξ b : Circle) : ℂ) ^ (2 ^ m) - 1‖ < 1 := fun hall =>
      hb1 (Circle.ext (eq_one_of_pow_near hz hall))
    push Not at this
    obtain ⟨m, hm⟩ := this
    refine ⟨b ^ (2 ^ m), pow_mem_Hlev hb _, ?_⟩
    show 1 ≤ ‖((ξ (b ^ (2 ^ m)) : Circle) : ℂ) - 1‖
    rw [map_pow, Circle.coe_pow]
    exact hm
  obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun j => Hlev M hM j ∩ C)
    (fun j => Set.inter_subset_inter_left _ (Hlev_anti M hM j)) hne
    ((isClosed_Hlev M hM 0).inter hCcl).isCompact
    (fun j => (isClosed_Hlev M hM j).inter hCcl)
  rw [Set.mem_iInter] at hb
  have hb1 : b = 1 := iInter_Hlev fun j => (hb j).1
  have hbC : 1 ≤ ‖((ξ b : Circle) : ℂ) - 1‖ := (hb 0).2
  rw [hb1, map_one, Circle.coe_one, sub_self, norm_zero] at hbC
  linarith

end

end Hecke
end PartIV
end ArithmeticRigidity
