/-
# Part IV, Proposition `nc:prop:F`, Step 1 (local part): Hilbert 90 in `𝒪_{K,p}` with precision

Paper: `hexagon/part4.tex`, lines 2572-2582 ("for a field `K_v` this is (H90); for
`K_v = F_v × F_v` one has `(t, t⁻¹) = τu/u` with `u = (1, t)`").

The ring `R = 𝒪_{K,p} = 𝒪_K ⊗ ℤ_p` (`KDL.Rr`) is not decomposed into the completions `K_v`.
Instead, for `b ∈ R` with `b τ(b) = 1`:

* `u_λ = c + b τ(c)` with `c = 1 + λθ`, `τθ = -θ`, `λ ∈ ℤ` (`uu`), satisfies `b τ(u_λ) = u_λ`;
* the annihilators of `u_λ`, `u_μ` (`λ ≠ μ`) meet in `0` (`ker_inter`: their sum contains
  `(λ - μ) 2θ`, which is regular), so the annihilators of `u_0, …, u_n` are independent
  (`ker_indep`), and as `R ≅ ℤ_p^n` one of them is `0` (`exists_ker_trivial`, pigeonhole);
* an element with annihilator `0` divides a power of `p` (`exists_cofactor`, adjugate matrix).

Results:

* `exists_unit`: for `b τ(b) = 1` there are `u, w, m` with `b τ(u) = u`, `u w = p^m`.
* **`h90_prec`**: for `a τ(a) = 1` and `n` there are `u ∈ R` and `N` such that every
  `x ≡ u mod p^N` has `τ(x) = a' x` with `a' τ(a') = 1`, `a' ≡ a mod p^n`
  (with `N = m + n + 1`, from `KDL.h90_abs`).

No `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.KDLRing

open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace KDL

open PartIII Loc FibAd

noncomputable section

set_option linter.unusedSectionVars false

attribute [local instance] numberField_K numberField_F

variable {K : CField} {p : ℕ} [hp : Fact p.Prime]

/-! ## Regular elements -/

theorem intCast_mul (n : ℤ) (z : Rr K p) : (n : Rr K p) * z = (n : ℤ_[p]) • z := by
  rw [← zsmul_eq_mul, Int.cast_smul_eq_zsmul]

theorem int_regular {n : ℤ} (hn : n ≠ 0) {z : Rr K p} (h : (n : Rr K p) * z = 0) : z = 0 := by
  rw [intCast_mul] at h
  exact smul_right_injective_pi p (Int.cast_ne_zero.2 hn) (h.trans (smul_zero _).symm)

theorem exists_mul_eq_int {α : 𝓞 K.K} (hα : α ≠ 0) :
    ∃ (β : 𝓞 K.K) (n : ℤ), n ≠ 0 ∧ α * β = (n : 𝓞 K.K) := by
  have h1 : ((Ideal.absNorm (Ideal.span {α}) : ℕ) : 𝓞 K.K) ∈ Ideal.span {α} := Ideal.absNorm_mem _
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.1 h1
  refine ⟨β, (Ideal.absNorm (Ideal.span {α}) : ℕ), ?_, ?_⟩
  · rw [Ne, Nat.cast_eq_zero, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hα
  · rw [mul_comm, hβ]; simp

theorem dgR_regular {α : 𝓞 K.K} (hα : α ≠ 0) {z : Rr K p} (h : dgR K p α * z = 0) : z = 0 := by
  obtain ⟨β, n, hn, hαβ⟩ := exists_mul_eq_int hα
  apply int_regular hn
  have : (n : Rr K p) = dgR K p α * dgR K p β := by rw [← map_mul, hαβ, map_intCast]
  rw [this, mul_right_comm, h, zero_mul]

/-- A nonzero `θ ∈ 𝒪_K` with `τθ = -θ`. -/
theorem exists_theta (K : CField) : ∃ θ : 𝓞 K.K, θ ≠ 0 ∧ tauO K θ = -θ := by
  obtain ⟨δ, hδ, hτ⟩ := PF.exists_tau_eq_neg (K := K)
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K.K) δ
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨β, n, hn, hbβ⟩ := exists_mul_eq_int hb0
  have hbK : (algebraMap (𝓞 K.K) K.K b) ≠ 0 := fun h => hb0 (RingOfIntegers.ext (by simpa using h))
  have key : ((a * β : 𝓞 K.K) : K.K) = (n : K.K) * δ := by
    have h2 : (algebraMap (𝓞 K.K) K.K b) * (algebraMap (𝓞 K.K) K.K β) = (n : K.K) := by
      rw [← map_mul, hbβ, map_intCast]
    show algebraMap (𝓞 K.K) K.K (a * β) = _
    rw [map_mul, ← hab, ← h2]
    field_simp
  have hnK : (n : K.K) ≠ 0 := Int.cast_ne_zero.2 hn
  refine ⟨a * β, ?_, ?_⟩
  · intro h0
    rw [h0] at key
    exact (mul_ne_zero hnK hδ) (by rw [← key]; rfl)
  · apply RingOfIntegers.ext
    show tau K ((a * β : 𝓞 K.K) : K.K) = -((a * β : 𝓞 K.K) : K.K)
    rw [key, map_mul, map_intCast, hτ]; ring

/-! ## The elements `u_λ = (1 + b) + λ θ (1 - b)` -/

/-- `u_λ = c + b τ(c)` for `c = 1 + λ θ`. -/
def uu (b Θ : Rr K p) (lam : ℤ) : Rr K p := (1 + b) + (lam : Rr K p) * (Θ * (1 - b))

theorem ker_inter {b : Rr K p} {θ : 𝓞 K.K} (hθ : θ ≠ 0) {lam mu : ℤ} (h : lam ≠ mu)
    {z : Rr K p} (h1 : uu b (dgR K p θ) lam * z = 0) (h2 : uu b (dgR K p θ) mu * z = 0) :
    z = 0 := by
  unfold uu at h1 h2
  have h3 : dgR K p θ * (1 - b) * z = 0 := by
    apply int_regular (sub_ne_zero.2 h)
    push_cast
    linear_combination h1 - h2
  have h4 : (1 + b) * z = 0 := by linear_combination h1 - (lam : Rr K p) * h3
  have h5 : dgR K p θ * (((2 : ℤ) : Rr K p) * z) = 0 := by
    push_cast
    linear_combination dgR K p θ * h4 + h3
  exact int_regular (by norm_num) (dgR_regular hθ h5)

theorem ker_indep {ι : Type*} [DecidableEq ι] {b : Rr K p} {θ : 𝓞 K.K} (hθ : θ ≠ 0) (lam : ι → ℤ)
    (hinj : Function.Injective lam) (S : Finset ι) :
    ∀ w : ι → Rr K p, (∀ i ∈ S, uu b (dgR K p θ) (lam i) * w i = 0) → ∑ i ∈ S, w i = 0 →
      ∀ i ∈ S, w i = 0 := by
  induction S using Finset.induction_on with
  | empty => intro w _ _ i hi; simp at hi
  | insert j S hj ih =>
    intro w hw hsum
    rw [Finset.sum_insert hj] at hsum
    have hwj := hw j (Finset.mem_insert_self j S)
    have h1 : ∀ i ∈ S, uu b (dgR K p θ) (lam j) * w i = 0 := by
      refine ih (fun i => uu b (dgR K p θ) (lam j) * w i) (fun i hi => ?_) ?_
      · rw [mul_left_comm, hw i (Finset.mem_insert_of_mem hi), mul_zero]
      · rw [← Finset.mul_sum]
        linear_combination uu b (dgR K p θ) (lam j) * hsum - hwj
    have h2 : ∀ i ∈ S, w i = 0 := fun i hi =>
      ker_inter hθ (fun e => hj (by rw [hinj e]; exact hi)) (h1 i hi)
        (hw i (Finset.mem_insert_of_mem hi))
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [Finset.sum_eq_zero h2, add_zero] at hsum
      exact hsum
    · exact h2 i hi

theorem exists_ker_trivial (b : Rr K p) {θ : 𝓞 K.K} (hθ : θ ≠ 0) :
    ∃ lam : ℤ, ∀ z : Rr K p, uu b (dgR K p θ) lam * z = 0 → z = 0 := by
  classical
  by_contra H
  push Not at H
  choose z hz hz0 using H
  have hli : LinearIndependent ℤ_[p]
      (fun i : Fin (Fintype.card (IdxK K) + 1) => (ofR (z ((i : ℕ) : ℤ)) : IdxK K → ℤ_[p])) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := ker_indep (b := b) hθ (fun i : Fin (Fintype.card (IdxK K) + 1) => ((i : ℕ) : ℤ))
      (fun i j hij => Fin.ext (by
        have : ((i : ℕ) : ℤ) = ((j : ℕ) : ℤ) := hij
        exact_mod_cast this)) Finset.univ
      (fun i => g i • z ((i : ℕ) : ℤ)) (fun i _ => by rw [mul_smul', hz, smul_zero]) hg i
      (Finset.mem_univ i)
    by_contra hgi
    exact hz0 _ (smul_right_injective_pi p hgi (h1.trans (smul_zero _).symm))
  have h2 := hli.fintype_card_le_finrank
  simp at h2

/-- If multiplication by `u` is injective on `𝒪_{K,p}`, then `u` divides a power of `p`. -/
theorem exists_cofactor {u : Rr K p} (hu : ∀ z : Rr K p, u * z = 0 → z = 0) :
    ∃ (w : Rr K p) (m : ℕ), u * w = PP K p ^ m := by
  classical
  let L : (IdxK K → ℤ_[p]) →ₗ[ℤ_[p]] (IdxK K → ℤ_[p]) :=
    { toFun := fun z => ofR (u * toR z)
      map_add' := fun x y => mul_add u (toR x) (toR y)
      map_smul' := fun c x => mul_smul' c u (toR x) }
  set M := LinearMap.toMatrix' L with hM
  have hMv : ∀ v : IdxK K → ℤ_[p], M.mulVec v = ofR (u * toR v) := fun v => by
    rw [hM, LinearMap.toMatrix'_mulVec]; rfl
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    rw [hMv] at hv0
    exact hv (hu (toR v) hv0)
  set w0 : IdxK K → ℤ_[p] := M.adjugate.mulVec (ofR (1 : Rr K p)) with hw0
  have h1 : u * toR w0 = M.det • (1 : Rr K p) := by
    have : M.mulVec w0 = M.det • ofR (1 : Rr K p) := by
      rw [hw0, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hMv] at this
    exact this
  obtain ⟨c, k, hck⟩ : ∃ (c : ℤ_[p]ˣ) (k : ℕ), M.det = (c : ℤ_[p]) * (p : ℤ_[p]) ^ k :=
    ⟨_, _, PadicInt.unitCoeff_spec hdet⟩
  refine ⟨((↑c⁻¹ : ℤ_[p])) • toR w0, k, ?_⟩
  rw [mul_smul', h1, PP_pow, smul_smul, hck, ← mul_assoc, Units.inv_mul, one_mul]

/-- For `b τ(b) = 1` there is `u` with `b τ(u) = u` that divides a power of `p`. -/
theorem exists_unit (b : Rr K p) (hb : b * conjR K p b = 1) :
    ∃ (u w : Rr K p) (m : ℕ), b * conjR K p u = u ∧ u * w = PP K p ^ m := by
  obtain ⟨θ, hθ, hτθ⟩ := exists_theta K
  obtain ⟨lam, hlam⟩ := exists_ker_trivial (p := p) b hθ
  obtain ⟨w, m, hw⟩ := exists_cofactor hlam
  refine ⟨_, w, m, ?_, hw⟩
  have h1 : conjR K p (dgR K p θ) = -dgR K p θ := by rw [conjR_dgR, hτθ, map_neg]
  unfold uu
  simp only [map_add, map_mul, map_sub, map_one, map_intCast, h1]
  linear_combination (1 + (lam : Rr K p) * dgR K p θ) * hb

/-- **Hilbert 90 in `𝒪_{K,p}`, with precision.** For `a τ(a) = 1` and `n` there are `u` and `N`
such that every `x ≡ u` modulo `p^N` has `τ(x) = a' x` with `a' τ(a') = 1`, `a' ≡ a` modulo
`p^n`. -/
theorem h90_prec (a : Rr K p) (ha : a * conjR K p a = 1) (n : ℕ) :
    ∃ (u : Rr K p) (N : ℕ), ∀ x e : Rr K p, x = u + PP K p ^ N * e →
      ∃ a' f : Rr K p, a' * conjR K p a' = 1 ∧ a' * x = conjR K p x ∧
        a' = a + PP K p ^ n * f := by
  have hb : conjR K p a * conjR K p (conjR K p a) = 1 := by
    rw [conjR_conjR, mul_comm]; exact ha
  obtain ⟨u, w, m, hbu, huw⟩ := exists_unit _ hb
  refine ⟨u, m + n + 1, fun x e hx => ?_⟩
  obtain ⟨η₁, hη₁⟩ := exists_inv_one_sub (-(PP K p ^ n * e * w))
  have hxw : x * (w * η₁) = PP K p ^ m := by
    rw [hx]
    linear_combination η₁ * huw + PP K p ^ m * hη₁
  have hcong : x - conjR K p a * conjR K p x
      = PP K p ^ (n + 1) * PP K p ^ m * (e - conjR K p a * conjR K p e) := by
    rw [hx, map_add, map_mul, map_pow, conjR_PP]
    linear_combination (-1 : Rr K p) * hbu
  obtain ⟨η, hη⟩ := exists_inv_one_sub
    (PP K p ^ n * (e - conjR K p a * conjR K p e) * (w * η₁))
  have hη' : (1 - PP K p ^ (n + 1) * (e - conjR K p a * conjR K p e) * (w * η₁)) * η = 1 := by
    linear_combination hη
  obtain ⟨b', hb'1, hb'2, hb'3⟩ := h90_abs (conjR K p) conjR_conjR (PP_pow_regular m) hxw hcong hη'
  refine ⟨conjR K p b', PP K p * conjR K p
    (conjR K p a * η * (e - conjR K p a * conjR K p e) * (w * η₁)), ?_, ?_, ?_⟩
  · rw [conjR_conjR, mul_comm]; exact hb'1
  · have := congrArg (conjR K p) hb'2
    rwa [map_mul, conjR_conjR] at this
  · have h := congrArg (conjR K p) hb'3
    rw [map_sub, map_mul, map_pow, conjR_PP, conjR_conjR] at h
    linear_combination h

end
end KDL
end PartIV
end ArithmeticRigidity
