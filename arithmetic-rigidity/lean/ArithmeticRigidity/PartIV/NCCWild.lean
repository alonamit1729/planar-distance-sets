/-
# Part IV: the norms of units at a wildly ramified prime are not everything (index at least 2)

Paper: `hexagon/part3.tex`, Lemma `cm:lem:local`(a) and the fact (LC) it quotes in the ramified
case (`N(𝒪_{K,v}^×)` has index 2 in `𝒪_v^×`). `WildApprox.lean` proves "index at most 2" for
residue characteristic 2; this file proves the other half, "index at least 2", again without
local class field theory or completions.

Setting (as in `WildApprox.lean`): a Dedekind domain `A`, a prime `P` with finite residue field,
`2 ∈ P`, `2 ≠ 0`, `n` of exact valuation 1 and `t ∈ P` (`n = N ϖ`, `t = Tr ϖ`), and the norm form
`a² + a b t + b² n = N(a + b ϖ)`.

* **`exists_nonnorm`**: there are a level `k0` and `g0 ∉ P` such that no value of the norm form is
  `≡ g0` modulo `P^{k0}`.

Proof. Let `e = v(2)`, `m = v(t)`, and `i0 = 2e` if `m > e`, `i0 = 2m - 1` if `m ≤ e` (the break
of the ramification filtration). Write `a = 1 + α`, `f = N(a + bϖ) - 1
= α² + (2α + (1+α) b t) + b² n`. If `f ∈ P^{2j+2}` and `α, b ∈ P^j` with `2j + 2 ≤ i0`, the
middle term lies in `P^{2j+1}`, so `α² ∈ P^{2j+1}`, `α ∈ P^{j+1}`, then the middle term lies in
`P^{2j+2}`, so `b² n ∈ P^{2j+2}`, `b ∈ P^{j+1}` (`descent`: the norm is injective on the graded
pieces below the break). At the break, `f ≡ n^{i0} (c² + a₀ c)` modulo `P^{i0+1}` with `a₀ ∉ P`,
and the additive map `c ↦ c² + a₀ c` of the finite residue field is not onto (`exists_not_range`).
So `g0 = 1 + n^{i0} d`, `d` outside its range, is not a norm modulo `P^{i0+1}`.

Check: `ℚ(i)` at `2`: `ϖ = 1 + i`, `n = t = 2`, `e = m = 1`, `i0 = 1`, `k0 = 2`: the norms of
units are `≡ 1 (4)`, and `g0 ≡ 3 (4)`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.WildApprox

open NumberField IsDedekindDomain

namespace ArithmeticRigidity
namespace PartIV
namespace NCC

open NKLevel NKLevel.Wild

section Dedekind

set_option linter.unusedSectionVars false

variable {A : Type*} [CommRing A] [IsDedekindDomain A] (P : HeightOneSpectrum A)

theorem mem_of_sq_mem {x : A} {j : ℕ} (h : x ^ 2 ∈ P.asIdeal ^ (2 * j + 1)) :
    x ∈ P.asIdeal ^ (j + 1) := by
  by_contra hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (Ideal.zero_mem _)
  obtain ⟨e, he⟩ := exists_exact P hx0
  have hej : e ≤ j := by
    by_contra hcon
    exact hx (pow_le_of_le P (by omega) he.1)
  have h2 := exact_mul P he he
  rw [← pow_two] at h2
  exact h2.2 (pow_le_of_le P (by omega) h)

theorem mem_of_sq_mul_mem {x n : A} (hn : Exact P n 1) {j : ℕ}
    (h : x ^ 2 * n ∈ P.asIdeal ^ (2 * j + 2)) : x ∈ P.asIdeal ^ (j + 1) := by
  by_contra hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (Ideal.zero_mem _)
  obtain ⟨e, he⟩ := exists_exact P hx0
  have hej : e ≤ j := by
    by_contra hcon
    exact hx (pow_le_of_le P (by omega) he.1)
  have h2 := exact_mul P (exact_mul P he he) hn
  rw [← pow_two] at h2
  exact h2.2 (pow_le_of_le P (by omega) h)

theorem mem_of_exact_mul {x y : A} {i : ℕ} (hx : Exact P x i)
    (h : x * y ∈ P.asIdeal ^ (i + 1)) : y ∈ P.asIdeal := by
  by_contra hy
  have hy0 : Exact P y 0 := ⟨by simp, by simpa using hy⟩
  exact (exact_mul P hx hy0).2 h

theorem not_mem_of_exact {x : A} {i j : ℕ} (hx : Exact P x i) (hij : i < j) :
    x ∉ P.asIdeal ^ j := fun h => hx.2 (pow_le_of_le P (by omega) h)

theorem mem_one {x : A} {i : ℕ} (hi : 1 ≤ i) (h : x ∈ P.asIdeal ^ i) : x ∈ P.asIdeal := by
  have := pow_le_of_le P hi h; rwa [pow_one] at this

/-- The additive map `c ↦ c² + a₀ c` of the residue field is not onto when `a₀ ≠ 0`. -/
theorem exists_not_range [Finite (A ⧸ P.asIdeal)] {a0 : A} (ha0 : a0 ∉ P.asIdeal) :
    ∃ d : A, ∀ c : A, c ^ 2 + a0 * c - d ∉ P.asIdeal := by
  have := P.isMaximal
  let _ := Ideal.Quotient.field P.asIdeal
  let ψ : (A ⧸ P.asIdeal) → (A ⧸ P.asIdeal) := fun x => x ^ 2 + Ideal.Quotient.mk P.asIdeal a0 * x
  have hninj : ¬ Function.Injective ψ := by
    intro hinj
    have h1 : ψ (-Ideal.Quotient.mk P.asIdeal a0) = ψ 0 := by simp only [ψ]; ring
    have h2 := hinj h1
    rw [neg_eq_zero, Ideal.Quotient.eq_zero_iff_mem] at h2
    exact ha0 h2
  have hnsurj : ¬ Function.Surjective ψ := fun h => hninj (Finite.injective_iff_surjective.2 h)
  simp only [Function.Surjective, not_forall, not_exists] at hnsurj
  obtain ⟨d, hd⟩ := hnsurj
  obtain ⟨D, rfl⟩ := Ideal.Quotient.mk_surjective d
  refine ⟨D, fun c hc => hd (Ideal.Quotient.mk _ c) ?_⟩
  simp only [ψ]
  rw [← map_pow, ← map_mul, ← map_add]
  exact Ideal.Quotient.eq.2 hc

/-- Below the break the norm is injective on the graded pieces. -/
theorem descent {n t α b : A} (hn : Exact P n 1) (L : ℕ)
    (hstep : ∀ j, j < L → α ∈ P.asIdeal ^ j → b ∈ P.asIdeal ^ j →
      (2 * α + (1 + α) * b * t ∈ P.asIdeal ^ (2 * j + 1)) ∧
      (α ∈ P.asIdeal ^ (j + 1) → 2 * α + (1 + α) * b * t ∈ P.asIdeal ^ (2 * j + 2)))
    (hf : α ^ 2 + (2 * α + (1 + α) * b * t) + b ^ 2 * n ∈ P.asIdeal ^ (2 * L)) :
    ∀ j, j ≤ L → α ∈ P.asIdeal ^ j ∧ b ∈ P.asIdeal ^ j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    obtain ⟨hα, hb⟩ := ih (by omega)
    obtain ⟨hB1, hB2⟩ := hstep j (by omega) hα hb
    have hf2 : α ^ 2 + (2 * α + (1 + α) * b * t) + b ^ 2 * n ∈ P.asIdeal ^ (2 * j + 2) :=
      pow_le_of_le P (by omega) hf
    have hbn : b ^ 2 * n ∈ P.asIdeal ^ (2 * j + 1) := by
      rw [pow_two]
      exact mem_mul' P (mul_mem_pow_add P hb hb) hn.1 (by omega)
    have hα1 : α ∈ P.asIdeal ^ (j + 1) := by
      apply mem_of_sq_mem
      have e : α ^ 2 = (α ^ 2 + (2 * α + (1 + α) * b * t) + b ^ 2 * n)
          - (2 * α + (1 + α) * b * t) - b ^ 2 * n := by ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.sub_mem _ (pow_le_of_le P (by omega) hf2) hB1) hbn
    refine ⟨hα1, ?_⟩
    apply mem_of_sq_mul_mem P hn
    have e : b ^ 2 * n = (α ^ 2 + (2 * α + (1 + α) * b * t) + b ^ 2 * n)
        - (2 * α + (1 + α) * b * t) - α ^ 2 := by ring
    rw [e]
    refine Ideal.sub_mem _ (Ideal.sub_mem _ hf2 (hB2 hα1)) ?_
    rw [pow_two]
    exact mem_mul' P hα1 hα1 (by omega)

/-- **Index at least two.** In residue characteristic 2, with `n` a uniformiser and `t ∈ P`:
there are a level `k0` and `g0 ∉ P` such that no value `a² + a b t + b² n` of the norm form is
`≡ g0` modulo `P^{k0}`. -/
theorem exists_nonnorm [Finite (A ⧸ P.asIdeal)] (h2 : (2 : A) ∈ P.asIdeal) (h2ne : (2 : A) ≠ 0)
    {n t : A} (hn : Exact P n 1) (ht : t ∈ P.asIdeal) :
    ∃ (k0 : ℕ) (g0 : A), g0 ∉ P.asIdeal ∧
      ∀ a b : A, a ^ 2 + a * b * t + b ^ 2 * n - g0 ∉ P.asIdeal ^ k0 := by
  have h1P : (1 : A) ∉ P.asIdeal := fun h => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have hnj : ∀ j, Exact P (n ^ j) j := exact_pow P hn
  obtain ⟨e, he⟩ := exists_exact P h2ne
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · exact absurd (by rwa [zero_add, pow_one]) he.2
    · exact h
  by_cases htA : t ∈ P.asIdeal ^ (e + 1)
  · -- the break is `2e`
    have hex : Exact P (2 * n ^ e) (2 * e) := exact_mul' P he (hnj e) (by omega)
    obtain ⟨a0, e0, he0, hae⟩ := Ideal.exists_mul_add_mem_pow_succ P.ne_bot (n ^ (2 * e))
      (2 * n ^ e) (hnj (2 * e)).1 (hnj (2 * e)).2 hex.1
    have ha0 : a0 ∉ P.asIdeal := by
      intro h
      apply hex.2
      rw [← hae]
      exact Ideal.add_mem _ (mem_mul' P (hnj (2 * e)).1 (show a0 ∈ P.asIdeal ^ 1 by rwa [pow_one])
        le_rfl) he0
    obtain ⟨d, hd⟩ := exists_not_range P ha0
    refine ⟨2 * e + 1, 1 + n ^ (2 * e) * d, ?_, ?_⟩
    · refine not_mem_of_sub P le_rfl h1P ?_
      have : 1 + n ^ (2 * e) * d - 1 = n ^ (2 * e) * d := by ring
      rw [this, pow_one]
      exact Ideal.mul_mem_right _ _ (mem_one P (by omega) (hnj (2 * e)).1)
    intro a b hQ
    obtain ⟨α, rfl⟩ : ∃ α, a = 1 + α := ⟨a - 1, by ring⟩
    have hf : α ^ 2 + (2 * α + (1 + α) * b * t) + b ^ 2 * n - n ^ (2 * e) * d
        ∈ P.asIdeal ^ (2 * e + 1) := by
      have e1 : α ^ 2 + (2 * α + (1 + α) * b * t) + b ^ 2 * n - n ^ (2 * e) * d
          = (1 + α) ^ 2 + (1 + α) * b * t + b ^ 2 * n - (1 + n ^ (2 * e) * d) := by ring
      rw [e1]; exact hQ
    have hf0 : α ^ 2 + (2 * α + (1 + α) * b * t) + b ^ 2 * n ∈ P.asIdeal ^ (2 * e) := by
      have e1 : α ^ 2 + (2 * α + (1 + α) * b * t) + b ^ 2 * n
          = (α ^ 2 + (2 * α + (1 + α) * b * t) + b ^ 2 * n - n ^ (2 * e) * d)
            + n ^ (2 * e) * d := by ring
      rw [e1]
      exact Ideal.add_mem _ (pow_le_of_le P (by omega) hf)
        (Ideal.mul_mem_right _ _ (hnj (2 * e)).1)
    obtain ⟨hα, hb⟩ := descent P hn e (fun j hj hα hb => by
      have hbt : (1 + α) * b * t ∈ P.asIdeal ^ (2 * j + 2) := by
        rw [mul_assoc]
        exact Ideal.mul_mem_left _ _ (mem_mul' P hb htA (by omega))
      refine ⟨Ideal.add_mem _ (mem_mul' P he.1 hα (by omega)) (pow_le_of_le P (by omega) hbt),
        fun hα1 => Ideal.add_mem _ (mem_mul' P he.1 hα1 (by omega)) hbt⟩) hf0 e le_rfl
    obtain ⟨c, α', hα', hc⟩ := Ideal.exists_mul_add_mem_pow_succ P.ne_bot (n ^ e) α
      (hnj e).1 (hnj e).2 hα
    apply hd c
    apply mem_of_exact_mul P (hnj (2 * e))
    have key : n ^ (2 * e) * (c ^ 2 + a0 * c - d)
        = (α ^ 2 + (2 * α + (1 + α) * b * t) + b ^ 2 * n - n ^ (2 * e) * d)
          - (2 * (n ^ e * c) * α' + α' ^ 2) - (2 * α' + e0 * c) - (1 + α) * b * t - b ^ 2 * n := by
      subst hc
      linear_combination c * hae
    rw [key]
    refine Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.sub_mem _ hf ?_) ?_) ?_) ?_
    · refine Ideal.add_mem _ ?_ ?_
      · rw [mul_assoc]
        exact mem_mul' P he.1 (mem_mul' P (Ideal.mul_mem_right _ _ (hnj e).1) hα' le_rfl)
          (by omega)
      · rw [pow_two]; exact mem_mul' P hα' hα' (by omega)
    · exact Ideal.add_mem _ (mem_mul' P he.1 hα' (by omega)) (Ideal.mul_mem_right _ _ he0)
    · rw [mul_assoc]
      exact Ideal.mul_mem_left _ _ (mem_mul' P hb htA (by omega))
    · rw [pow_two]
      exact mem_mul' P (mul_mem_pow_add P hb hb) hn.1 (by omega)
  · -- the break is `2m - 1`, `m = v(t) ≤ e`
    have ht0 : t ≠ 0 := by rintro rfl; exact htA (Ideal.zero_mem _)
    obtain ⟨m, hm⟩ := exists_exact P ht0
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact absurd (by rwa [zero_add, pow_one]) hm.2
      · exact h
    have hme : m ≤ e := by
      by_contra hcon
      exact htA (pow_le_of_le P (by omega) hm.1)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hex : Exact P (t * n ^ m') (2 * m' + 1) := exact_mul' P hm (hnj m') (by omega)
    obtain ⟨a0, e0, he0, hae⟩ := Ideal.exists_mul_add_mem_pow_succ P.ne_bot (n ^ (2 * m' + 1))
      (t * n ^ m') (hnj (2 * m' + 1)).1 (hnj (2 * m' + 1)).2 hex.1
    have ha0 : a0 ∉ P.asIdeal := by
      intro h
      apply hex.2
      rw [← hae]
      exact Ideal.add_mem _ (mem_mul' P (hnj (2 * m' + 1)).1
        (show a0 ∈ P.asIdeal ^ 1 by rwa [pow_one]) le_rfl) he0
    obtain ⟨d, hd⟩ := exists_not_range P ha0
    refine ⟨2 * m' + 2, 1 + n ^ (2 * m' + 1) * d, ?_, ?_⟩
    · refine not_mem_of_sub P le_rfl h1P ?_
      have : 1 + n ^ (2 * m' + 1) * d - 1 = n ^ (2 * m' + 1) * d := by ring
      rw [this, pow_one]
      exact Ideal.mul_mem_right _ _ (mem_one P (by omega) (hnj (2 * m' + 1)).1)
    intro a b hQ
    obtain ⟨α, rfl⟩ : ∃ α, a = 1 + α := ⟨a - 1, by ring⟩
    have hf : α ^ 2 + (2 * α + (1 + α) * b * t) + b ^ 2 * n - n ^ (2 * m' + 1) * d
        ∈ P.asIdeal ^ (2 * m' + 2) := by
      have e1 : α ^ 2 + (2 * α + (1 + α) * b * t) + b ^ 2 * n - n ^ (2 * m' + 1) * d
          = (1 + α) ^ 2 + (1 + α) * b * t + b ^ 2 * n - (1 + n ^ (2 * m' + 1) * d) := by ring
      rw [e1]; exact hQ
    have hf0 : α ^ 2 + (2 * α + (1 + α) * b * t) + b ^ 2 * n ∈ P.asIdeal ^ (2 * m' + 1) := by
      have e1 : α ^ 2 + (2 * α + (1 + α) * b * t) + b ^ 2 * n
          = (α ^ 2 + (2 * α + (1 + α) * b * t) + b ^ 2 * n - n ^ (2 * m' + 1) * d)
            + n ^ (2 * m' + 1) * d := by ring
      rw [e1]
      exact Ideal.add_mem _ (pow_le_of_le P (by omega) hf)
        (Ideal.mul_mem_right _ _ (hnj (2 * m' + 1)).1)
    have hB : ∀ j, j ≤ m' → α ∈ P.asIdeal ^ j → b ∈ P.asIdeal ^ j →
        2 * α + (1 + α) * b * t ∈ P.asIdeal ^ (2 * j + 1) := by
      intro j hj hα hb
      refine Ideal.add_mem _ (mem_mul' P he.1 hα (by omega)) ?_
      rw [mul_assoc]
      exact Ideal.mul_mem_left _ _ (mem_mul' P hb hm.1 (by omega))
    obtain ⟨hα, hb⟩ := descent P hn m' (fun j hj hα hb => by
      refine ⟨hB j (by omega) hα hb, fun _ => ?_⟩
      refine Ideal.add_mem _ (mem_mul' P he.1 hα (by omega)) ?_
      rw [mul_assoc]
      exact Ideal.mul_mem_left _ _ (mem_mul' P hb hm.1 (by omega)))
      (pow_le_of_le P (by omega) hf0) m' le_rfl
    have hbn : b ^ 2 * n ∈ P.asIdeal ^ (2 * m' + 1) := by
      rw [pow_two]
      exact mem_mul' P (mul_mem_pow_add P hb hb) hn.1 (by omega)
    have hα1 : α ∈ P.asIdeal ^ (m' + 1) := by
      apply mem_of_sq_mem
      have e1 : α ^ 2 = (α ^ 2 + (2 * α + (1 + α) * b * t) + b ^ 2 * n)
          - (2 * α + (1 + α) * b * t) - b ^ 2 * n := by ring
      rw [e1]
      exact Ideal.sub_mem _ (Ideal.sub_mem _ hf0 (hB m' le_rfl hα hb)) hbn
    obtain ⟨c, b', hb', hc⟩ := Ideal.exists_mul_add_mem_pow_succ P.ne_bot (n ^ m') b
      (hnj m').1 (hnj m').2 hb
    apply hd c
    apply mem_of_exact_mul P (hnj (2 * m' + 1))
    have key : n ^ (2 * m' + 1) * (c ^ 2 + a0 * c - d)
        = (α ^ 2 + (2 * α + (1 + α) * b * t) + b ^ 2 * n - n ^ (2 * m' + 1) * d)
          - α ^ 2 - 2 * α - α * b * t - (b' * t + e0 * c)
          - n * (2 * (n ^ m' * c) * b' + b' ^ 2) := by
      subst hc
      linear_combination c * hae
    rw [key]
    refine Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.sub_mem _
      (Ideal.sub_mem _ hf ?_) ?_) ?_) ?_) ?_
    · rw [pow_two]; exact mem_mul' P hα1 hα1 (by omega)
    · exact mem_mul' P he.1 hα1 (by omega)
    · rw [mul_assoc]
      exact mem_mul' P hα1 (mem_mul' P hb hm.1 le_rfl) (by omega)
    · exact Ideal.add_mem _ (mem_mul' P hb' hm.1 (by omega)) (Ideal.mul_mem_right _ _ he0)
    · refine mem_mul' P hn.1 (Ideal.add_mem _ ?_ ?_) (le_refl (1 + (2 * m' + 1))) |>
        pow_le_of_le P (by omega)
      · rw [mul_assoc]
        exact Ideal.mul_mem_left _ _
          (mem_mul' P (Ideal.mul_mem_right _ _ (hnj m').1) hb' (by omega))
      · rw [pow_two]; exact mem_mul' P hb' hb' (by omega)

end Dedekind

end NCC
end PartIV
end ArithmeticRigidity
