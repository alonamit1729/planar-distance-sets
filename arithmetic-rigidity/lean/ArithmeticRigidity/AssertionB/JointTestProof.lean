/-
Proposition 12.1 of Price's manuscript (Hexagon 2612.03581v1): the joint test (12.1), from
Sanders's theorem alone (with Sections 11.4 and 11.5, proved in the project on the theorem of
Guth and Katz, itself proved in ChatGPT's Lean proof of Assertion A).

"Proposition 12.1. [...] there is a rectangle `A × B` of area at least `S^{−C−3}n²` and
`A′ ⊆ A` with `|A′| ≥ |A|/2` such that every joint first residue class of `A′` has at most
`n S^{O_C(1)} / ∏_{𝔭 ∈ J} p_𝔭` points." (Section 12, at `S = L`.)

THIS FILE (Claude).
* `cmpBetween_subset`, `sum_good_ge`, `card_filter_all_ge`, `area_kept_ge`, `kept_sides_ge`,
  `half_sides_ge`: bookkeeping of the rectangles and of the points kept (Sections 11.4, 12.1).
* `c0_le`, `joint_const_le`, `cR_le`, `class_final`: the constants of Section 12 are powers of
  `Λ₀ = L^W`, `W = 2C + 25D + E + 10`, `D = 8(C + 1)`, `E = 5328D + 1`.
* `sanders_arith`, `sanders_short`, `log_four_prod_le`, `lab_le`, `res_prod_le`: the inputs of
  Sanders's theorem and of the atom bound; `JointArith`, `eventually_jointArith`: the numerics
  of Section 12 at `L = log 2n` for all large `n`.
* `pair_final`: the end of Section 12.3 for the pair of rectangles of Section 11.5.
* `jointTest_of_sanders`: **Proposition 12.1 (the joint test (12.1)) from Sanders's theorem**
  (`SandersGroups`), with `C₀ = 627162 W`.
* `smallDifferenceSets_of_sanders`: **Proposition 18.1** from `NormalizedSet`, `StevensDeZeeuw`,
  `MurphyEtAl`, `TaoBSG` and `SandersGroups`.
-/
import ArithmeticRigidity.AssertionB.RectangleData
import ArithmeticRigidity.AssertionB.ReferencePair
import ArithmeticRigidity.AssertionB.AffineCorrProof

open Finset NumberField IsDedekindDomain Filter
open scoped WithZero Pointwise

namespace ArithmeticRigidity.AssertionB

section Bookkeeping

variable {K : IntermediateField ℚ ℂ}

/-- Comparisons between larger sets. -/
theorem cmpBetween_subset {E E' F F' : Finset (K × K)} (hE : E ⊆ E') (hF : F ⊆ F') :
    cmpBetween E F ⊆ cmpBetween E' F' := by
  intro q hq
  obtain ⟨h1, h2, hd⟩ := mem_cmpBetween.1 hq
  exact mem_cmpBetween.2 ⟨hE h1, hF h2, hd⟩

/-- **The rectangles kept**: those outside `Rb` of area at least `t` carry all the area but that
of `Rb` and at most `|R| t`. -/
theorem sum_good_ge {ι : Type*} [DecidableEq ι] {R Rb : Finset ι} (f : ι → ℝ)
    (hf : ∀ ρ, 0 ≤ f ρ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ ρ ∈ R, f ρ - ∑ ρ ∈ Rb, f ρ - #R * t ≤ ∑ ρ ∈ R.filter (fun ρ => ρ ∉ Rb ∧ t ≤ f ρ), f ρ := by
  have hsplit := sum_filter_add_sum_filter_not R (fun ρ => ρ ∉ Rb ∧ t ≤ f ρ) f
  have hbad : ∑ ρ ∈ R.filter (fun ρ => ¬(ρ ∉ Rb ∧ t ≤ f ρ)), f ρ ≤
      ∑ ρ ∈ Rb, f ρ + #R * t := by
    calc ∑ ρ ∈ R.filter (fun ρ => ¬(ρ ∉ Rb ∧ t ≤ f ρ)), f ρ ≤
        ∑ ρ ∈ R.filter (fun ρ => ¬(ρ ∉ Rb ∧ t ≤ f ρ)), ((if ρ ∈ Rb then f ρ else 0) + t) := by
          refine sum_le_sum fun ρ hρ => ?_
          have h1 := (mem_filter.1 hρ).2
          by_cases hb : ρ ∈ Rb
          · simp only [hb, ↓reduceIte]
            linarith
          · simp only [hb, ↓reduceIte, zero_add]
            have : ¬t ≤ f ρ := fun h => h1 ⟨hb, h⟩
            linarith
      _ ≤ ∑ ρ ∈ R, ((if ρ ∈ Rb then f ρ else 0) + t) := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ρ _ _ => ?_
          by_cases hb : ρ ∈ Rb
          · simp only [hb, ↓reduceIte]
            linarith [hf ρ]
          · simp only [hb, ↓reduceIte, zero_add]
            exact ht
      _ = ∑ ρ ∈ R.filter (fun ρ => ρ ∈ Rb), f ρ + #R * t := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite, sum_const_zero, add_zero]
      _ ≤ ∑ ρ ∈ Rb, f ρ + #R * t := by
          have hsub : R.filter (fun ρ => ρ ∈ Rb) ⊆ Rb := fun ρ hρ => (mem_filter.1 hρ).2
          have := sum_le_sum_of_subset_of_nonneg hsub fun ρ _ _ => hf ρ
          linarith
  linarith

/-- **The points kept**: removing at most `ε|A|` points for each of the sublists of `S` leaves at
least `(1 − |S|ε)|A|`. -/
theorem card_filter_all_ge {α ι : Type*} [DecidableEq α] {A : Finset α} (S : Finset ι)
    (A₂ : ι → Finset α) {ε : ℝ} (hA₂ : ∀ I ∈ S, (#(A \ A₂ I) : ℝ) ≤ ε * #A) :
    (1 - #S * ε) * #A ≤ #(A.filter fun x => ∀ I ∈ S, x ∈ A₂ I) := by
  have hsub : A \ A.filter (fun x => ∀ I ∈ S, x ∈ A₂ I) ⊆ S.biUnion fun I => A \ A₂ I := by
    intro x hx
    obtain ⟨hxA, hxn⟩ := mem_sdiff.1 hx
    have : ¬∀ I ∈ S, x ∈ A₂ I := fun h => hxn (mem_filter.2 ⟨hxA, h⟩)
    push Not at this
    obtain ⟨I, hI, hxI⟩ := this
    exact mem_biUnion.2 ⟨I, hI, mem_sdiff.2 ⟨hxA, hxI⟩⟩
  have h1 : (#(A \ A.filter (fun x => ∀ I ∈ S, x ∈ A₂ I)) : ℝ) ≤ #S * (ε * #A) := by
    calc (#(A \ A.filter (fun x => ∀ I ∈ S, x ∈ A₂ I)) : ℝ) ≤
        #(S.biUnion fun I => A \ A₂ I) := by exact_mod_cast card_le_card hsub
      _ ≤ ∑ I ∈ S, (#(A \ A₂ I) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _I ∈ S, ε * #A := sum_le_sum hA₂
      _ = #S * (ε * #A) := by rw [sum_const, nsmul_eq_mul]
  have h2 := card_sdiff_add_card_inter A (A.filter fun x => ∀ I ∈ S, x ∈ A₂ I)
  have h3 : A ∩ A.filter (fun x => ∀ I ∈ S, x ∈ A₂ I) = A.filter fun x => ∀ I ∈ S, x ∈ A₂ I :=
    inter_eq_right.2 (filter_subset _ _)
  rw [h3] at h2
  have h2' : (#(A \ A.filter (fun x => ∀ I ∈ S, x ∈ A₂ I)) : ℝ) +
      #(A.filter fun x => ∀ I ∈ S, x ∈ A₂ I) = #A := by exact_mod_cast h2
  nlinarith

end Bookkeeping

section Constants

/-- **The constant `c` of the atom bound** is at most `Λ₀^{30766}`. -/
theorem c0_le {Λ₀ u T θ : ℝ} (hΛ : 1 ≤ Λ₀) (hu : u ≤ Λ₀) (hT1 : 1 ≤ T)
    (hT : T ≤ Λ₀) (hN : 13122 ≤ Λ₀) (hθ : 0 < θ) (hθΛ : 1 ≤ θ * Λ₀) :
    u * T ^ 8 * (81 * T ^ 1332) ^ 15 * (13122 * T ^ 2689) ^ 4 / θ ≤ Λ₀ ^ 30766 := by
  have hT0 : 0 ≤ T := by linarith
  have hθinv : θ⁻¹ ≤ Λ₀ := by
    rw [inv_le_iff_one_le_mul₀ hθ, mul_comm]
    exact hθΛ
  have h81 : (81 : ℝ) ≤ Λ₀ := by linarith
  have e1 : u * T ^ 8 * (81 * T ^ 1332) ^ 15 * (13122 * T ^ 2689) ^ 4 / θ =
      u * T ^ 8 * (81 * T ^ 1332) ^ 15 * (13122 * T ^ 2689) ^ 4 * θ⁻¹ := by
    rw [div_eq_mul_inv]
  rw [e1]
  calc u * T ^ 8 * (81 * T ^ 1332) ^ 15 * (13122 * T ^ 2689) ^ 4 * θ⁻¹ ≤
      Λ₀ * Λ₀ ^ 8 * (Λ₀ * Λ₀ ^ 1332) ^ 15 * (Λ₀ * Λ₀ ^ 2689) ^ 4 * Λ₀ := by
        gcongr
    _ = Λ₀ ^ 30765 := by ring
    _ ≤ Λ₀ ^ 30766 := pow_le_pow_right₀ hΛ (by norm_num)

/-- **The constant of the joint test** is at most `Λ₀^{627162}`. -/
theorem joint_const_le {Λ₀ L T Q atC c₀ : ℝ} {b m : ℕ} (hΛ : 1 ≤ Λ₀) (hb : b ≤ m)
    (h8 : 2 * 8 ^ m ≤ Λ₀) (hatC0 : 0 ≤ atC) (hatC : atC ≤ Λ₀) (hL1 : 1 ≤ L) (hL : L ≤ Λ₀)
    (hT1 : 1 ≤ T) (hT : T ≤ Λ₀) (hQ0 : 0 ≤ Q) (hQ : Q ≤ Λ₀) (hN : 13122 ≤ Λ₀)
    (hc : c₀ ≤ Λ₀ ^ 30766) :
    8 ^ b * ((2 * 4 ^ b * (atC * Q * (L * Real.sqrt c₀ + 1)) ^ 2) * (81 * T ^ 1332) ^ 10 *
      (81 * T ^ 1344) * (13122 * T ^ 2689)) ^ 13 * (T ^ 8 * (81 * T ^ 1332)) ≤
        Λ₀ ^ 627162 := by
  have hΛ0 : 0 ≤ Λ₀ := by linarith
  have hT0 : 0 ≤ T := by linarith
  have h81 : (81 : ℝ) ≤ Λ₀ := by linarith
  have h2 : (2 : ℝ) ≤ Λ₀ := by linarith
  have hsq : Real.sqrt c₀ ≤ Λ₀ ^ 15383 := by
    have e : Λ₀ ^ 30766 = (Λ₀ ^ 15383) ^ 2 := by ring
    rw [e] at hc
    calc Real.sqrt c₀ ≤ Real.sqrt ((Λ₀ ^ 15383) ^ 2) := Real.sqrt_le_sqrt hc
      _ = Λ₀ ^ 15383 := Real.sqrt_sq (by positivity)
  have hLs : L * Real.sqrt c₀ + 1 ≤ Λ₀ ^ 15385 := by
    have h1 : L * Real.sqrt c₀ ≤ Λ₀ * Λ₀ ^ 15383 :=
      mul_le_mul hL hsq (Real.sqrt_nonneg _) hΛ0
    have h3 : (1 : ℝ) ≤ Λ₀ ^ 15384 := one_le_pow₀ hΛ
    have h4 : Λ₀ * Λ₀ ^ 15383 = Λ₀ ^ 15384 := by ring
    have h5 : 2 * Λ₀ ^ 15384 ≤ Λ₀ * Λ₀ ^ 15384 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h6 : Λ₀ * Λ₀ ^ 15384 = Λ₀ ^ 15385 := by ring
    linarith
  have h4b : 2 * (4 : ℝ) ^ b ≤ Λ₀ := by
    have : (4 : ℝ) ^ b ≤ 8 ^ m :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num) b).trans
        (pow_le_pow_right₀ (by norm_num) hb)
    linarith
  have h8b : (8 : ℝ) ^ b ≤ Λ₀ := by
    have : (8 : ℝ) ^ b ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hb
    have : (8 : ℝ) ^ m ≤ 2 * 8 ^ m := by
      have : (0 : ℝ) ≤ 8 ^ m := by positivity
      linarith
    linarith
  have hsLs : 0 ≤ L * Real.sqrt c₀ + 1 := by
    have := Real.sqrt_nonneg c₀
    have : 0 ≤ L := by linarith
    positivity
  calc 8 ^ b * ((2 * 4 ^ b * (atC * Q * (L * Real.sqrt c₀ + 1)) ^ 2) * (81 * T ^ 1332) ^ 10 *
        (81 * T ^ 1344) * (13122 * T ^ 2689)) ^ 13 * (T ^ 8 * (81 * T ^ 1332)) ≤
      Λ₀ * ((Λ₀ * (Λ₀ * Λ₀ * Λ₀ ^ 15385) ^ 2) * (Λ₀ * Λ₀ ^ 1332) ^ 10 *
        (Λ₀ * Λ₀ ^ 1344) * (Λ₀ * Λ₀ ^ 2689)) ^ 13 * (Λ₀ ^ 8 * (Λ₀ * Λ₀ ^ 1332)) := by
        gcongr
    _ = Λ₀ ^ 627162 := by ring

end Constants

section Numerics

/-- **The condition of Sanders's theorem** (Section 12.1, "the projections have size at least
`e^{3H}`, far more than `e^{O((log K)^7)}`"): with `κ = log(81 T^{1332})`, `T = L^D`, the
exponents `Λ` and `ρ` of `exists_dirSpaces` and `y ≥ log(4M + 1)` stay below `3L^{1/200}`. -/
theorem sanders_arith {D CS B L : ℝ} (m : ℕ) (hD : 0 ≤ D) (hCS : 0 ≤ CS) (hL : 1 ≤ L)
    (hℓ : 1 ≤ Real.log L)
    (h8 : (1 + 5 * (81 + 1332 * D) + CS * (81 + 1332 * D) ^ 6 *
      (2 * (81 + 1332 * D) + 4 + m * max B 0)) * Real.log L ^ 7 ≤ L ^ (1 / 200 : ℝ))
    (y : ℝ) (hy : y ≤ Real.log 5 + m * max B 0 * Real.log L) :
    Real.log 2 + 5 * Real.log (81 * (L ^ D) ^ 1332) +
      CS * (Real.log (81 * (L ^ D) ^ 1332) + Real.log 2) ^ 6 *
        Real.log (2 * (Real.log (81 * (L ^ D) ^ 1332) + Real.log 2)) +
      CS * (Real.log (81 * (L ^ D) ^ 1332) + Real.log 2) ^ 6 * y < 3 * L ^ (1 / 200 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have hκ : Real.log (81 * (L ^ D) ^ 1332) = Real.log 81 + 1332 * (D * Real.log L) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_rpow hL0]
    push_cast
    ring
  rw [hκ]
  have hl81 : Real.log 81 ≤ 80 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 81)
    linarith
  have hl81' : 0 ≤ Real.log 81 := Real.log_nonneg (by norm_num)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hl2' : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hl5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  have hDℓ : 0 ≤ D * Real.log L := mul_nonneg hD (by linarith)
  set ℓ := Real.log L with hℓdef
  set a := 81 + 1332 * D with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  set u := Real.log 81 + 1332 * (D * ℓ) + Real.log 2 with hu
  have hu0 : 1 / 2 ≤ u := by rw [hu]; linarith
  have hua : u ≤ a * ℓ := by
    have e : a * ℓ = 81 * ℓ + 1332 * (D * ℓ) := by rw [ha]; ring
    rw [e, hu]
    linarith
  have hκa : Real.log 81 + 1332 * (D * ℓ) ≤ a * ℓ := by linarith
  have hlogu : Real.log (2 * u) ≤ 2 * (a * ℓ) := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 * u)
    linarith
  have hlogu0 : 0 ≤ Real.log (2 * u) := Real.log_nonneg (by linarith)
  have hu6 : u ^ 6 ≤ (a * ℓ) ^ 6 := pow_le_pow_left₀ (by linarith) hua 6
  have hmB : 0 ≤ (m : ℝ) * max B 0 := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  have hy' : y ≤ (4 + m * max B 0) * ℓ := by
    have : (m : ℝ) * max B 0 * ℓ = (m * max B 0) * ℓ := rfl
    nlinarith
  have hY0 : 0 ≤ (4 + m * max B 0) * ℓ := by positivity
  have hCu : 0 ≤ CS * u ^ 6 := by positivity
  have t1 : CS * u ^ 6 * Real.log (2 * u) ≤ CS * (a * ℓ) ^ 6 * (2 * (a * ℓ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hu6 hCS) hlogu hlogu0 (by positivity)
  have t2 : CS * u ^ 6 * y ≤ CS * (a * ℓ) ^ 6 * ((4 + m * max B 0) * ℓ) :=
    calc CS * u ^ 6 * y ≤ CS * u ^ 6 * ((4 + m * max B 0) * ℓ) :=
          mul_le_mul_of_nonneg_left hy' hCu
      _ ≤ CS * (a * ℓ) ^ 6 * ((4 + m * max B 0) * ℓ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu6 hCS) hY0
  have hℓ7 : ℓ ≤ ℓ ^ 7 := le_self_pow₀ hℓ (by norm_num)
  have hℓ71 : 1 ≤ ℓ ^ 7 := one_le_pow₀ hℓ
  have t3 : Real.log 2 + 5 * (Real.log 81 + 1332 * (D * ℓ)) ≤ (1 + 5 * a) * ℓ ^ 7 := by
    have h1 : a * ℓ ≤ a * ℓ ^ 7 := mul_le_mul_of_nonneg_left hℓ7 ha0
    have e : (1 + 5 * a) * ℓ ^ 7 = ℓ ^ 7 + 5 * (a * ℓ ^ 7) := by ring
    rw [e]
    linarith
  have t4 : CS * (a * ℓ) ^ 6 * (2 * (a * ℓ)) + CS * (a * ℓ) ^ 6 * ((4 + m * max B 0) * ℓ) =
      CS * a ^ 6 * (2 * a + 4 + m * max B 0) * ℓ ^ 7 := by ring
  have t5 : (1 + 5 * a + CS * a ^ 6 * (2 * a + 4 + m * max B 0)) * ℓ ^ 7 =
      (1 + 5 * a) * ℓ ^ 7 + CS * a ^ 6 * (2 * a + 4 + m * max B 0) * ℓ ^ 7 := by ring
  have hL200 : 0 < L ^ (1 / 200 : ℝ) := by positivity
  linarith only [t1, t2, t3, t4, t5, h8, hL200]

/-- **The numerics of Section 12** at `L = log 2n`, for `D = 8(C + 1)`, `E = 5328D + 1`,
`W = 2C + 25D + E + 10`, the constant `C_S` of Sanders's theorem, the exponent `B` of the
places, at most `m` places and the constant `atC` of the comparison estimate. -/
def JointArith (C D E W CS B atC : ℝ) (m : ℕ) (L : ℝ) : Prop :=
  2 ≤ L ∧ 1 ≤ L ^ D ∧ 24 * L ^ (-(1 / 200 : ℝ)) ≤ 1 / 2 ∧ 2 ^ m * L ^ (-E) ≤ 1 / 4 ∧
  2 ^ m * (L ^ (-E) * (81 * (L ^ D) ^ 1332) ^ 4) ≤ 1 / 4 ∧
  L ^ (-(1 / 250 : ℝ)) ≤
    9 / 64 * (L ^ (-(1 / 500 : ℝ)) - 2 * L ^ (-(3 / 200 : ℝ)) - L ^ C * L ^ (-C - 3)) ∧
  L ^ C * L ^ (-C - 3) ≤ L ^ (-(1 / 500 : ℝ)) ∧
  (L ^ D) ^ 4 * Real.exp (20 * m * L ^ (1 / 200 : ℝ)) ≤
    Real.exp (L ^ (3 / 20 : ℝ)) ^ (1 / 10 : ℝ) ∧
  L ≤ Real.exp (L ^ (3 / 20 : ℝ)) ^ (1 / 100 : ℝ) ∧ atC ≤ Real.exp (L ^ (3 / 20 : ℝ)) ∧
  Real.exp (2 * m * Real.sqrt (L ^ (1 / 200 : ℝ))) ≤ Real.exp (L ^ (3 / 20 : ℝ)) ^ (1 / 2 : ℝ) ∧
  (∀ y : ℝ, y ≤ Real.log 5 + m * max B 0 * Real.log L →
    Real.log 2 + 5 * Real.log (81 * (L ^ D) ^ 1332) +
      CS * (Real.log (81 * (L ^ D) ^ 1332) + Real.log 2) ^ 6 *
        Real.log (2 * (Real.log (81 * (L ^ D) ^ 1332) + Real.log 2)) +
      CS * (Real.log (81 * (L ^ D) ^ 1332) + Real.log 2) ^ 6 * y < 3 * L ^ (1 / 200 : ℝ)) ∧
  L ≤ L ^ W ∧ L ^ D ≤ L ^ W ∧ L ^ (2 * C + 25 * D) ≤ L ^ W ∧ 2 * L ^ (C + 3) ≤ L ^ W ∧
  1 ≤ L ^ (-E) * L ^ W ∧ 2 * 8 ^ m ≤ L ^ W ∧ atC ≤ L ^ W ∧ 13122 ≤ L ^ W ∧
  (L ^ W) ^ 627162 = L ^ (W * 627162)

/-- The numerics of Section 12 hold for all large `L`. -/
theorem eventually_jointArith {C D E W CS B atC : ℝ} (m : ℕ) (hC : 1 ≤ C) (hCS : 0 ≤ CS)
    (hD : D = 8 * (C + 1)) (hE : E = 5328 * D + 1) (hW : W = 2 * C + 25 * D + E + 10) :
    ∀ᶠ L : ℝ in atTop, JointArith C D E W CS B atC m L := by
  have hD16 : 16 ≤ D := by rw [hD]; linarith
  have hE1 : 1 ≤ E := by rw [hE]; linarith
  have e1 : ∀ᶠ L : ℝ in atTop,
      max (max 2 (4 * 2 ^ m * 81 ^ 4)) (max (2 * 8 ^ m) (max atC 13122)) ≤ L :=
    eventually_ge_atTop _
  have e2 : ∀ᶠ L : ℝ in atTop, L ^ (-(1 / 200 : ℝ)) ≤ 1 / 48 :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 200)).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 48))
  have e3 := eventually_two_terms (c := 9 / 64) (c₁ := 1) (c₂ := 27 / 64) (e := 1 / 500)
    (e₁ := 1 / 250) (e₂ := 3 / 200) (by norm_num) (by norm_num) (by norm_num)
  have e4 : ∀ᶠ L : ℝ in atTop, 80 * D * Real.log L ^ 1 ≤ L ^ (3 / 20 : ℝ) :=
    eventually_mul_log_pow_le (80 * D) 1 (by norm_num)
  have e5 : ∀ᶠ L : ℝ in atTop, (400 * m) * L ^ (1 / 200 : ℝ) ≤ L ^ (3 / 20 : ℝ) :=
    eventually_rpow_le _ (by norm_num)
  have e6 : ∀ᶠ L : ℝ in atTop, 100 * Real.log L ^ 1 ≤ L ^ (3 / 20 : ℝ) :=
    eventually_mul_log_pow_le 100 1 (by norm_num)
  have e7 : ∀ᶠ L : ℝ in atTop, (4 * m) * L ^ (1 / 400 : ℝ) ≤ L ^ (3 / 20 : ℝ) :=
    eventually_rpow_le _ (by norm_num)
  have e8 : ∀ᶠ L : ℝ in atTop, (1 + 5 * (81 + 1332 * D) + CS * (81 + 1332 * D) ^ 6 *
      (2 * (81 + 1332 * D) + 4 + m * max B 0)) * Real.log L ^ 7 ≤ L ^ (1 / 200 : ℝ) :=
    eventually_mul_log_pow_le _ 7 (by norm_num)
  have e9 : ∀ᶠ L : ℝ in atTop, 1 ≤ Real.log L := Real.tendsto_log_atTop.eventually_ge_atTop 1
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9] with L h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) h1)
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLm : 4 * 2 ^ m * 81 ^ 4 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h1)
  have hL8 : 2 * 8 ^ m ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) h1)
  have hLat : atC ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h1))
  have hL13 : 13122 ≤ L :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h1))
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  -- `L^{−1} ≤ 1/(4 · 2^m · 81⁴)`
  have hinv : 2 ^ m * 81 ^ 4 * L ^ (-1 : ℝ) ≤ 1 / 4 := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hL0]
    linarith
  have hpow : ∀ x : ℝ, ∀ n : ℕ, (L ^ x) ^ n = L ^ (x * n) := fun x n => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
  have hC3 : L ^ C * L ^ (-C - 3) = L ^ (-3 : ℝ) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  have hW1 : 1 ≤ W := by rw [hW]; linarith
  have hLW : ∀ x : ℝ, x ≤ W → L ^ x ≤ L ^ W := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le hL1 hx
  refine ⟨hL2, Real.one_le_rpow hL1 (by linarith), by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun y hy => sanders_arith m (by linarith) hCS hL1 h9 h8 y hy, ?_, hLW D (by rw [hW]; linarith),
    hLW _ (by rw [hW]; linarith), ?_, ?_, ?_, ?_, ?_, hpow W 627162⟩
  · -- `2^m L^{−E} ≤ 1/4`
    have h1' : L ^ (-E) ≤ L ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h81 : (1 : ℝ) ≤ 81 ^ 4 := by norm_num
    have : 2 ^ m * L ^ (-E) ≤ 2 ^ m * 81 ^ 4 * L ^ (-1 : ℝ) := by
      have hpos : 0 ≤ L ^ (-1 : ℝ) := by positivity
      calc 2 ^ m * L ^ (-E) ≤ 2 ^ m * L ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left h1' h2m.le
        _ = 2 ^ m * 1 * L ^ (-1 : ℝ) := by ring
        _ ≤ 2 ^ m * 81 ^ 4 * L ^ (-1 : ℝ) := by gcongr
    linarith
  · -- `2^m L^{−E} (81 T^{1332})⁴ ≤ 1/4`
    have e : L ^ (-E) * (81 * (L ^ D) ^ 1332) ^ 4 = 81 ^ 4 * L ^ (-1 : ℝ) := by
      rw [mul_pow, hpow D 1332, hpow (D * (1332 : ℕ)) 4, ← mul_assoc, mul_comm (L ^ (-E)),
        mul_assoc, ← Real.rpow_add hL0]
      congr 2
      rw [hE]
      push_cast
      ring
    rw [e, ← mul_assoc]
    exact hinv
  · -- the area
    rw [hC3]
    have h1' : L ^ (-3 : ℝ) ≤ L ^ (-(3 / 200 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith
  · rw [hC3]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  · -- the label sets are small
    rw [hpow D 4, Real.rpow_def_of_pos hL0, ← Real.exp_add, ← Real.exp_mul]
    apply Real.exp_le_exp.2
    have e : Real.log L * (D * (4 : ℕ)) = (80 * D * Real.log L ^ 1) / 20 := by push_cast; ring
    rw [e]
    linarith
  · -- `L ≤ K₀^{1/100}`
    rw [← Real.exp_mul]
    calc L = Real.exp (Real.log L) := (Real.exp_log hL0).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.2
        rw [pow_one] at h6
        linarith
  · -- `atC ≤ K₀`
    have h0 : 0 ≤ L ^ (3 / 20 : ℝ) := by positivity
    calc atC ≤ L := hLat
      _ = Real.exp (Real.log L) := (Real.exp_log hL0).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.2
        rw [pow_one] at h6
        linarith
  · -- the residue fields
    rw [← Real.exp_mul]
    apply Real.exp_le_exp.2
    have e : Real.sqrt (L ^ (1 / 200 : ℝ)) = L ^ (1 / 400 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
      norm_num
    rw [e]
    linarith
  · exact le_trans (le_of_eq (Real.rpow_one L).symm) (hLW 1 hW1)
  · -- `2L^{C+3} ≤ L^W`
    have h1' : 2 * L ^ (C + 3) ≤ L * L ^ (C + 3) :=
      mul_le_mul_of_nonneg_right hL2 (by positivity)
    have h2' : L * L ^ (C + 3) = L ^ (C + 4) := by
      rw [show C + 4 = 1 + (C + 3) by ring, Real.rpow_add hL0 1 (C + 3), Real.rpow_one]
    rw [h2'] at h1'
    exact h1'.trans (hLW _ (by rw [hW]; linarith))
  · -- `1 ≤ L^{−E} L^W`
    rw [← Real.rpow_add hL0]
    exact Real.one_le_rpow hL1 (by rw [hW]; linarith)
  · exact hL8.trans (le_trans (le_of_eq (Real.rpow_one L).symm) (hLW 1 hW1))
  · exact hLat.trans (le_trans (le_of_eq (Real.rpow_one L).symm) (hLW 1 hW1))
  · exact hL13.trans (le_trans (le_of_eq (Real.rpow_one L).symm) (hLW 1 hW1))

end Numerics

section PairNumbers

/-- Both sides of a rectangle of area at least `t n²` in a set of `n` points keep at least
`tn/2` points after an extraction that loses at most half of each side. -/
theorem half_sides_ge {α : Type*} {A₀ B₀ A B : Finset α} {n t δ : ℝ} (hn : 0 < n)
    (hA₀ : (#A₀ : ℝ) ≤ n) (hB₀ : (#B₀ : ℝ) ≤ n) (harea : t * n ^ 2 ≤ (#A₀ * #B₀ : ℝ))
    (hδ : δ ≤ 1 / 2) (hA : (1 - δ) * #A₀ ≤ #A) (hB : (1 - δ) * #B₀ ≤ #B) :
    t * n / 2 ≤ #A ∧ t * n / 2 ≤ #B := by
  have hA1 : t * n ≤ #A₀ := by
    have : t * n * n ≤ #A₀ * n := by
      calc t * n * n = t * n ^ 2 := by ring
        _ ≤ #A₀ * #B₀ := harea
        _ ≤ #A₀ * n := mul_le_mul_of_nonneg_left hB₀ (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_right this hn
  have hB1 : t * n ≤ #B₀ := by
    have : t * n * n ≤ #B₀ * n := by
      calc t * n * n = t * n ^ 2 := by ring
        _ ≤ #A₀ * #B₀ := harea
        _ ≤ n * #B₀ := mul_le_mul_of_nonneg_right hA₀ (Nat.cast_nonneg _)
        _ = #B₀ * n := by ring
    exact le_of_mul_le_mul_right this hn
  have h1 : (1 / 2 : ℝ) ≤ 1 - δ := by linarith
  have h2 : (1 / 2) * (#A₀ : ℝ) ≤ (1 - δ) * #A₀ := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  have h3 : (1 / 2) * (#B₀ : ℝ) ≤ (1 - δ) * #B₀ := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  constructor <;> linarith

/-- **The constant `c` of the atom bound** (Section 12.3) from the sizes: with `M = T⁴v` points per
label, `|X|v ≤ T⁴|A| ≤ T⁴n` and sides of at least `tn/2` points,
`c = M K|X| K_s⁴K^{14} / (θ min(|A|, |B|)) ≤ u T⁸ K^{15} K_s⁴ / θ` when `ut ≥ 2`. -/
theorem cR_le {T v X a n t u Kx Ks θ mn : ℝ} (hX : X * v ≤ T ^ 4 * a)
    (ha : a ≤ n) (hn : 0 < n) (ht : 0 < t) (hmn : t * n / 2 ≤ mn) (hut : 2 ≤ u * t)
    (hKx : 0 ≤ Kx) (hθ : 0 < θ) :
    T ^ 4 * v * (Kx * X) * (Ks ^ 4 * Kx ^ 14) / (θ * mn) ≤ u * T ^ 8 * Kx ^ 15 * Ks ^ 4 / θ := by
  have hmn0 : 0 < mn := lt_of_lt_of_le (by positivity) hmn
  have hu : 0 ≤ u := by
    by_contra hneg
    push Not at hneg
    have : u * t < 0 := mul_neg_of_neg_of_pos hneg ht
    linarith
  rw [div_le_div_iff₀ (by positivity) hθ]
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = θ * Ks ^ 4 * Kx ^ 15 * T ^ 4 := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have e1 : T ^ 4 * v * (Kx * X) * (Ks ^ 4 * Kx ^ 14) * θ = G * (X * v) := by rw [hG]; ring
  have e2 : u * T ^ 8 * Kx ^ 15 * Ks ^ 4 * (θ * mn) = G * (T ^ 4 * (u * mn)) := by rw [hG]; ring
  rw [e1, e2]
  apply mul_le_mul_of_nonneg_left _ hG0
  have h1 : a ≤ u * mn := by
    have h2 : u * (t * n / 2) ≤ u * mn := mul_le_mul_of_nonneg_left hmn hu
    have h3 : 2 * n ≤ u * t * n := mul_le_mul_of_nonneg_right hut hn.le
    have e : u * (t * n / 2) = u * t * n / 2 := by ring
    linarith
  calc X * v ≤ T ^ 4 * a := hX
    _ ≤ T ^ 4 * (u * mn) := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **The last step of Section 12.3**: from `q_J ∏ p ≤ G M K|X|` with `M = T⁴v`,
`|X|v ≤ T⁴|A| ≤ T⁴n` and `G T⁸K ≤ Λ`, every class has at most `nΛ/∏ p` points. -/
theorem class_final {cl pr G Mm Kx X T v a n Λ : ℝ} (hpr : 0 < pr)
    (h1 : cl * pr ≤ G * (Mm * (Kx * X))) (hG0 : 0 ≤ G) (hMm : Mm = T ^ 4 * v) (hKx : 0 ≤ Kx)
    (hX : X * v ≤ T ^ 4 * a) (ha : a ≤ n) (hn : 0 ≤ n) (hG : G * (T ^ 8 * Kx) ≤ Λ) :
    cl ≤ n * Λ / pr := by
  rw [le_div_iff₀ hpr]
  have h2 : Mm * (Kx * X) ≤ T ^ 8 * Kx * n := by
    rw [hMm]
    have hT4 : 0 ≤ T ^ 4 * Kx := mul_nonneg (by positivity) hKx
    have e : T ^ 4 * v * (Kx * X) = (T ^ 4 * Kx) * (X * v) := by ring
    rw [e]
    calc (T ^ 4 * Kx) * (X * v) ≤ (T ^ 4 * Kx) * (T ^ 4 * a) :=
          mul_le_mul_of_nonneg_left hX hT4
      _ ≤ (T ^ 4 * Kx) * (T ^ 4 * n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by positivity)) hT4
      _ = T ^ 8 * Kx * n := by ring
  calc cl * pr ≤ G * (Mm * (Kx * X)) := h1
    _ ≤ G * (T ^ 8 * Kx * n) := mul_le_mul_of_nonneg_left h2 hG0
    _ = G * (T ^ 8 * Kx) * n := by ring
    _ ≤ Λ * n := mul_le_mul_of_nonneg_right hG hn
    _ = n * Λ := by ring


/-- **The rectangles of Section 12 carry enough area**: if the rectangles of `R` carry area
`≥ s₁N`, those of `Rb` at most `2s₂N`, `|R| t ≤ s₃N`, the family `R′` contains every rectangle
of `R` outside `Rb` of area at least `t`, and every rectangle of `R′` keeps at least `9/64` of its
area, then the kept areas sum to at least `s₄N` when `s₄ ≤ (9/64)(s₁ − 2s₂ − s₃)`. -/
theorem area_kept_ge {ι : Type*} [DecidableEq ι] {R Rb R' : Finset ι} (f g : ι → ℝ)
    (hf : ∀ ρ, 0 ≤ f ρ) (hg0 : ∀ ρ, 0 ≤ g ρ) {t s₁ s₂ s₃ s₄ N : ℝ} (ht : 0 ≤ t) (hN : 0 ≤ N)
    (hsum : s₁ * N ≤ ∑ ρ ∈ R, f ρ) (hRb : ∑ ρ ∈ Rb, f ρ ≤ 2 * s₂ * N)
    (hR : (#R : ℝ) * t ≤ s₃ * N) (hR' : ∀ ρ ∈ R, ρ ∉ Rb → t ≤ f ρ → ρ ∈ R')
    (hg : ∀ ρ ∈ R', 9 / 64 * f ρ ≤ g ρ) (h5 : s₄ ≤ 9 / 64 * (s₁ - 2 * s₂ - s₃)) :
    s₄ * N ≤ ∑ ρ ∈ R', g ρ := by
  have h1 := sum_good_ge (R := R) (Rb := Rb) f hf ht
  have hsub : R.filter (fun ρ => ρ ∉ Rb ∧ t ≤ f ρ) ⊆ R' := fun ρ hρ =>
    hR' ρ (mem_filter.1 hρ).1 (mem_filter.1 hρ).2.1 (mem_filter.1 hρ).2.2
  have h2 : ∑ ρ ∈ R.filter (fun ρ => ρ ∉ Rb ∧ t ≤ f ρ), 9 / 64 * f ρ ≤
      ∑ ρ ∈ R.filter (fun ρ => ρ ∉ Rb ∧ t ≤ f ρ), g ρ :=
    sum_le_sum fun ρ hρ => hg ρ (hsub hρ)
  have h3 : ∑ ρ ∈ R.filter (fun ρ => ρ ∉ Rb ∧ t ≤ f ρ), g ρ ≤ ∑ ρ ∈ R', g ρ :=
    sum_le_sum_of_subset_of_nonneg hsub fun ρ _ _ => hg0 ρ
  rw [← mul_sum] at h2
  have h4 : s₄ * N ≤ 9 / 64 * (s₁ - 2 * s₂ - s₃) * N := mul_le_mul_of_nonneg_right h5 hN
  nlinarith

/-- **The kept sides of a rectangle** (Sections 11.5 and 12.1): after an extraction losing at
most half of each side and the omissions of light parents for the sublists `S`, losing at most
`ε₁|A|` and `ε₂|B|` each with `|S|ε ≤ 1/4`, the points kept for all sublists (`A₁`, `B₁`) carry
at least `9/64` of the area. -/
theorem kept_sides_ge {α ι : Type*} [DecidableEq α] {A₀ B₀ A B A₁ B₁ : Finset α} (S : Finset ι)
    (A₂ B₂ : ι → Finset α) {δ ε₁ ε₂ : ℝ} (hδ : δ ≤ 1 / 2) (hA : (1 - δ) * #A₀ ≤ #A)
    (hB : (1 - δ) * #B₀ ≤ #B) (hA₂ : ∀ I ∈ S, (#(A \ A₂ I) : ℝ) ≤ ε₁ * #A)
    (hB₂ : ∀ I ∈ S, (#(B \ B₂ I) : ℝ) ≤ ε₂ * #B) (h1 : #S * ε₁ ≤ 1 / 4)
    (h2 : #S * ε₂ ≤ 1 / 4) (hA₁ : ∀ x ∈ A, (∀ I ∈ S, x ∈ A₂ I) → x ∈ A₁)
    (hB₁ : ∀ x ∈ B, (∀ I ∈ S, x ∈ B₂ I) → x ∈ B₁) :
    9 / 64 * (#A₀ * #B₀ : ℝ) ≤ #A₁ * #B₁ := by
  have hA1 := card_filter_all_ge S A₂ hA₂
  have hB1 := card_filter_all_ge S B₂ hB₂
  have hA1' : (#(A.filter fun x => ∀ I ∈ S, x ∈ A₂ I) : ℝ) ≤ #A₁ := by
    exact_mod_cast card_le_card fun x hx => hA₁ x (mem_filter.1 hx).1 (mem_filter.1 hx).2
  have hB1' : (#(B.filter fun x => ∀ I ∈ S, x ∈ B₂ I) : ℝ) ≤ #B₁ := by
    exact_mod_cast card_le_card fun x hx => hB₁ x (mem_filter.1 hx).1 (mem_filter.1 hx).2
  have hA3 : 3 / 8 * (#A₀ : ℝ) ≤ #A₁ := by
    have e1 : (3 / 4 : ℝ) * #A ≤ (1 - #S * ε₁) * #A :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have e2 : (1 / 2 : ℝ) * #A₀ ≤ (1 - δ) * #A₀ :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  have hB3 : 3 / 8 * (#B₀ : ℝ) ≤ #B₁ := by
    have e1 : (3 / 4 : ℝ) * #B ≤ (1 - #S * ε₂) * #B :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have e2 : (1 / 2 : ℝ) * #B₀ ≤ (1 - δ) * #B₀ :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  calc 9 / 64 * (#A₀ * #B₀ : ℝ) = (3 / 8 * #A₀) * (3 / 8 * #B₀) := by ring
    _ ≤ _ := mul_le_mul hA3 hB3 (by positivity) (Nat.cast_nonneg _)

/-- **The label sets are short** (Section 12.3): from `a e^x ≤ K` and `e^{−y}n ≤ v` with
`y ≤ x`, `an ≤ Kv`. -/
theorem lab_le {a x y n v K : ℝ} (hn : 0 ≤ n) (hK : 0 ≤ K)
    (h1 : a * Real.exp x ≤ K) (hv : Real.exp (-y) * n ≤ v) (hxy : y ≤ x) : a * n ≤ K * v := by
  have h2 : Real.exp (-x) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by linarith)
  have e : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h3 : a * n = a * Real.exp x * (Real.exp (-x) * n) := by
    calc a * n = a * (Real.exp x * Real.exp (-x)) * n := by rw [e, mul_one]
      _ = a * Real.exp x * (Real.exp (-x) * n) := by ring
  rw [h3]
  calc a * Real.exp x * (Real.exp (-x) * n) ≤ K * (Real.exp (-x) * n) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ K * (Real.exp (-y) * n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hn) hK
    _ ≤ K * v := mul_le_mul_of_nonneg_left hv hK

/-- **Sanders's theorem applies** (Section 12.1): `e^Λ N^ρ < e^{3H}` when `log N ≤ y` and
`Λ + ρy < 3H`. -/
theorem sanders_short {Λs ρs y N H : ℝ} (hN : 0 < N) (hy : Real.log N ≤ y) (hρ : 0 ≤ ρs)
    (h : Λs + ρs * y < 3 * H) : Real.exp Λs * N ^ ρs < Real.exp (3 * H) := by
  rw [Real.rpow_def_of_pos hN, ← Real.exp_add]
  apply Real.exp_lt_exp.2
  have : Real.log N * ρs ≤ y * ρs := mul_le_mul_of_nonneg_right hy hρ
  linarith

/-- The modulus of the digits (Section 12.1): `log(4∏_{𝔭 ∈ J} p_𝔭 + 1) ≤ log 5 + m B log L` for
at most `m` places with `p_𝔭 ≤ L^B`. -/
theorem log_four_prod_le {ι : Type*} (J : Finset ι) (p : ι → ℕ) (hp : ∀ i ∈ J, 1 ≤ p i)
    {L B : ℝ} {m : ℕ} (hL : 1 ≤ L) (hJm : #J ≤ m) (hpB : ∀ i ∈ J, (p i : ℝ) ≤ L ^ B) :
    Real.log (4 * ((∏ i ∈ J, p i : ℕ) : ℝ) + 1) ≤ Real.log 5 + m * max B 0 * Real.log L := by
  have hNeq : ((∏ i ∈ J, p i : ℕ) : ℝ) = ∏ i ∈ J, (p i : ℝ) := by push_cast; rfl
  rw [hNeq]
  have hN1 : 1 ≤ ∏ i ∈ J, (p i : ℝ) := one_le_prod₀ fun i hi => by exact_mod_cast hp i hi
  have hLB : 1 ≤ L ^ max B 0 := Real.one_le_rpow hL (le_max_right _ _)
  have hNle : ∏ i ∈ J, (p i : ℝ) ≤ (L ^ max B 0) ^ m :=
    calc ∏ i ∈ J, (p i : ℝ) ≤ ∏ _i ∈ J, L ^ max B 0 :=
          prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i hi =>
            (hpB i hi).trans (Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _))
      _ = (L ^ max B 0) ^ #J := prod_const _
      _ ≤ (L ^ max B 0) ^ m := pow_le_pow_right₀ hLB hJm
  have h5 : 4 * ∏ i ∈ J, (p i : ℝ) + 1 ≤ 5 * ∏ i ∈ J, (p i : ℝ) := by linarith
  have hlog := Real.log_le_log (by linarith) hNle
  rw [Real.log_pow, Real.log_rpow (by linarith)] at hlog
  calc Real.log (4 * ∏ i ∈ J, (p i : ℝ) + 1) ≤ Real.log (5 * ∏ i ∈ J, (p i : ℝ)) :=
        Real.log_le_log (by linarith) h5
    _ = Real.log 5 + Real.log (∏ i ∈ J, (p i : ℝ)) := Real.log_mul (by norm_num) (by linarith)
    _ ≤ Real.log 5 + m * max B 0 * Real.log L := by linarith
end PairNumbers

section Pair

open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {J : Finset (HeightOneSpectrum (𝓞 K))}

set_option maxHeartbeats 4000000 in
/-- **The end of Section 12 for the pair of rectangles of Section 11.5.** For the pair
`(A × B, A′ × B′)` extracted from rectangles `A₀ × B₀`, `A₀′ × B₀′` of `P` (the first of area at
least `tn²`), the data of Section 12.1 for the first (`pd`, `V_i`, `A₂^I`, `B₂^I`, `λ_I` with
the bounds (12.2) by `c`), the family `M` of comparisons of kept points with `n³ ≤ Q|M|` in the
middle range, (11.7) with `K_s` and comparability at first residues with `K_c`: every joint first
residue class of `A` has at most `nΛ₀^{627162}/∏_{𝔭 ∈ J} p_𝔭` points, when the constants are
below `Λ₀` as in Section 12. -/
theorem pair_final (c : HeightOneSpectrum (𝓞 K) → Fin 2) (hJne : J.Nonempty) {P : Finset K}
    (hP : 0 < #P) {T δ θ t u Λ₀ K₀ Q Kx Ks Kc : ℝ} (hT1 : 1 ≤ T) (hδ : δ ≤ 1 / 2) (hθ : 0 < θ)
    (ht : 0 < t) (hut : 2 ≤ u * t) (hKx : Kx = 81 * T ^ 1332) (hKs : Ks = 13122 * T ^ 2689)
    (hKc : Kc = 81 * T ^ 1344) (hK₀ : 0 < K₀) (hL1 : 1 ≤ Real.log (2 * #P))
    (hLK : Real.log (2 * #P) ≤ K₀ ^ (1 / 100 : ℝ)) (hCK : atomConst ≤ K₀)
    (hres : ∏ i : ↥J, (Nat.card (resFld i.1) : ℝ) ^ 2 ≤ K₀ ^ (1 / 2 : ℝ))
    (hQ1 : 1 ≤ Q) (hΛ1 : 1 ≤ Λ₀) (hLΛ : Real.log (2 * #P) ≤ Λ₀) (hTΛ : T ≤ Λ₀) (hQΛ : Q ≤ Λ₀)
    (huΛ : u ≤ Λ₀) (hθΛ : 1 ≤ θ * Λ₀) (h8Λ : 2 * 8 ^ #J ≤ Λ₀) (hatΛ : atomConst ≤ Λ₀)
    (hNΛ : 13122 ≤ Λ₀)
    {h h' pd : ↥J × Fin 2 → ℕ} (hh : ∀ k : ↥J × Fin 2, 1 ≤ h k)
    (hh' : ∀ k : ↥J × Fin 2, 1 ≤ h' k) (hpd : ∀ k : ↥J × Fin 2, (pd k : ℤ) + 1 ≤ h k)
    {a z a' z' : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
    (ha : ∀ k : ↥J × Fin 2, a k.1.1 k.2 ≠ 0) (ha' : ∀ k : ↥J × Fin 2, a' k.1.1 k.2 ≠ 0)
    {A₀ B₀ A B A₀' B₀' A' B' : Finset K} (hA₀P : A₀ ⊆ P) (hB₀P : B₀ ⊆ P) (hA₀'P : A₀' ⊆ P)
    (hB₀'P : B₀' ⊆ P) (harea : t * #P ^ 2 ≤ (#A₀ * #B₀ : ℝ))
    (hint : ∀ k : ↥J × Fin 2, ∀ x ∈ A₀ ∪ B₀, k.1.1.valuation K (ncoord hK a z k.1.1 k.2 x) ≤ 1)
    (hint' : ∀ k : ↥J × Fin 2, ∀ x ∈ A₀' ∪ B₀',
      k.1.1.valuation K (ncoord hK a' z' k.1.1 k.2 x) ≤ 1)
    (hx : ∀ k : ↥J × Fin 2, ∀ x ∈ A₀, ∀ y ∈ B₀,
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) = k.1.1.valuation K (a k.1.1 k.2))
    (hx' : ∀ k : ↥J × Fin 2, ∀ x ∈ A₀', ∀ y ∈ B₀',
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a' k.1.1 k.2))
    {v v' : ℝ} (hv : 0 < v) (hlab : T ^ 4 * #P ≤ K₀ ^ (1 / 10 : ℝ) * v)
    (hE : AddExtraction A₀ B₀ (jlab hK J a z fun k => (h k : ℤ)) T δ v A B)
    (hE' : AddExtraction A₀' B₀' (jlab hK J a' z' fun k => (h' k : ℤ)) T δ v' A' B')
    (V : (i : ↥J) → AddSubgroup (resFld i.1 × resFld i.1)) (hV1 : ∀ i, ∃ w ∈ V i, w.1 ≠ 0)
    (hV2 : ∀ i, ∃ w ∈ V i, w.2 ≠ 0) (A₂ B₂ : Finset ↥J → Finset K) (lam : Finset ↥J → ℝ)
    (hA₂ : ∀ I, A₂ I ⊆ A) (hB₂ : ∀ I, B₂ I ⊆ B) (hlam0 : ∀ I, 0 ≤ lam I)
    (hchA : ∀ (I : Finset ↥J)
          (hδ : ∀ k : ↥I × Fin 2, (pd (k.1.1, k.2) : ℤ) + 1 ≤ (h (k.1.1, k.2) : ℤ)),
        ∀ x ∈ A₂ I, (#((A₂ I).filter fun x' =>
          childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x) =
            childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x')) : ℝ) ≤
        lam I * #((A₂ I).filter fun x' =>
          parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x)) =
            parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x'))))
    (hchB : ∀ (I : Finset ↥J)
          (hδ : ∀ k : ↥I × Fin 2, (pd (k.1.1, k.2) : ℤ) + 1 ≤ (h (k.1.1, k.2) : ℤ)),
        ∀ x ∈ B₂ I, (#((B₂ I).filter fun x' =>
          childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x) =
            childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x')) : ℝ) ≤
        lam I * #((B₂ I).filter fun x' =>
          parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x)) =
            parentHom pd I (childHom pd I hδ (jlab hK J a z (fun k => (h k : ℤ)) x'))))
    (hlamV : ∀ I, lam I * ∏ i ∈ I, (Nat.card (V i) : ℝ) ≤
      T ^ 4 * v * (Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ)))) * (Ks ^ 4 * Kx ^ 14) /
        (θ * min (#A : ℝ) #B))
    (hlamW : ∀ μ : ↥J × Fin 2 → K, (∀ k : ↥J × Fin 2, k.1.1.valuation K (μ k) = 1) →
      ∀ w : (i : ↥J) → resFld i.1, (∀ i : ↥J, redAt i.1 (μ (i, 0)) = w i) →
      (∀ i : ↥J, redAt i.1 (μ (i, 1)) = (w i)⁻¹) →
      (#(A.image (jlab hK J a z fun k => (h k : ℤ)) -
        (A.image (jlab hK J a z fun k => (h k : ℤ))).image
          (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) (fun k => (h k : ℤ)) μ)) : ℝ) ≤
        Ks * #(A.image (jlab hK J a z fun k => (h k : ℤ))) →
      ∀ I, lam I * ∏ i ∈ I, (Nat.card ↥(V i ⊔ (V i).map (twistHom (w i))) : ℝ) ≤
        T ^ 4 * v * (Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ)))) * (Ks ^ 4 * Kx ^ 14) /
          (θ * min (#A : ℝ) #B))
    {M : Finset ((K × K) × (K × K))} (hM : M ⊆ cmpBetween (A ×ˢ B) (A' ×ˢ B'))
    (hM₂ : ∀ I, ∀ q ∈ M, q.1.1 ∈ A₂ I ∧ q.1.2 ∈ B₂ I)
    {q₀ : (K × K) × (K × K)} (hq₀ : q₀ ∈ cmpBetween (A ×ˢ B) (A' ×ˢ B'))
    (hPM : (#P : ℝ) ^ 3 ≤ Q * #M) (hmid : ∀ q ∈ M, MidRange P K₀ (motK q))
    (hmix : ∀ q ∈ M, (#(A.image (jlab hK J a z fun k => (h k : ℤ)) -
      (A.image (jlab hK J a z fun k => (h k : ℤ))).image
        (dmul (fun k : ↥J × Fin 2 => k.1.1.valuation K) (fun k => (h k : ℤ))
          fun k => motSlope hK a a' (motK q) k / motSlope hK a a' (motK q₀) k)) : ℝ) ≤
        Ks * #(A.image (jlab hK J a z fun k => (h k : ℤ))))
    (hcmp : ∀ I : Finset ↥J, (#(A'.image (jlab hK J a' z' (firstDepth c I))) : ℝ) ≤
      Kc * #(A.image (jlab hK J a z (firstDepth c I))))
    {x : K} (hxA : x ∈ A) :
    (#(A.filter fun x' => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x x') : ℝ) ≤
      #P * Λ₀ ^ 627162 / ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) := by
  have hn0 : (0 : ℝ) < #P := by exact_mod_cast hP
  have hT0 : 0 < T := by linarith
  have hKx1 : 1 ≤ Kx := by
    have h1 : (1 : ℝ) ≤ T ^ 1332 := one_le_pow₀ hT1
    rw [hKx]
    linarith only [h1]
  have hKs1 : 1 ≤ Ks := by
    have h1 : (1 : ℝ) ≤ T ^ 2689 := one_le_pow₀ hT1
    rw [hKs]
    linarith only [h1]
  have hKc1 : 1 ≤ Kc := by
    have h1 : (1 : ℝ) ≤ T ^ 1344 := one_le_pow₀ hT1
    rw [hKc]
    linarith only [h1]
  have hAsub := hE.fst_subset
  have hBsub := hE.snd_subset
  have hA'sub := hE'.fst_subset
  have hB'sub := hE'.snd_subset
  have hAP : A ⊆ P := hAsub.trans hA₀P
  have hBP : B ⊆ P := hBsub.trans hB₀P
  -- the comparisons
  have hMne : M.Nonempty := by
    rcases M.eq_empty_or_nonempty with hM0 | hM0
    · rw [hM0, card_empty, Nat.cast_zero, mul_zero] at hPM
      have : (0 : ℝ) < (#P : ℝ) ^ 3 := by positivity
      linarith
    · exact hM0
  have hMP : ∀ q ∈ M, q.2.1 ∈ P ∧ q.2.2 ∈ P := by
    intro q hq
    obtain ⟨-, h2, -⟩ := mem_cmpBetween.1 (hM hq)
    obtain ⟨h21, h22⟩ := mem_product.1 h2
    exact ⟨hA₀'P (hA'sub h21), hB₀'P (hB'sub h22)⟩
  have hA'ne : A'.Nonempty := by
    obtain ⟨q, hq⟩ := hMne
    obtain ⟨-, h2, -⟩ := mem_cmpBetween.1 (hM hq)
    exact ⟨q.2.1, (mem_product.1 h2).1⟩
  have hxAB : ∀ k : ↥J × Fin 2, ∀ x ∈ A, ∀ y ∈ B,
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a k.1.1 k.2) := fun k y hy y' hy' => hx k y (hAsub hy) y' (hBsub hy')
  have hxAB' : ∀ k : ↥J × Fin 2, ∀ x ∈ A', ∀ y ∈ B',
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a' k.1.1 k.2) := fun k y hy y' hy' =>
      hx' k y (hA'sub hy) y' (hB'sub hy')
  have hintAB : ∀ k : ↥J × Fin 2, ∀ x ∈ A ∪ B,
      k.1.1.valuation K (ncoord hK a z k.1.1 k.2 x) ≤ 1 := fun k y hy =>
    hint k y (union_subset_union hAsub hBsub hy)
  have hintAB' : ∀ k : ↥J × Fin 2, ∀ x ∈ A' ∪ B',
      k.1.1.valuation K (ncoord hK a' z' k.1.1 k.2 x) ≤ 1 := fun k y hy =>
    hint' k y (union_subset_union hA'sub hB'sub hy)
  -- few labels
  have hnA : ∀ I, (#((A₂ I).image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤
      K₀ ^ (1 / 10 : ℝ) := by
    intro I
    have h1 : (#((A₂ I).image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤
        #(A.image (jlab hK J a z fun k => (h k : ℤ))) := by
      exact_mod_cast card_le_card (image_subset_image (hA₂ I))
    have h2 := hE.labels_le_fst
    have h3 : (#A : ℝ) ≤ #P := by exact_mod_cast card_le_card hAP
    have h4 : T ^ 4 * (#A : ℝ) ≤ T ^ 4 * #P := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : (#(A.image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤ K₀ ^ (1 / 10 : ℝ) :=
      le_of_mul_le_mul_right (by linarith) hv
    linarith
  have hnB : ∀ I, (#((B₂ I).image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤
      K₀ ^ (1 / 10 : ℝ) := by
    intro I
    have h1 : (#((B₂ I).image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤
        #(B.image (jlab hK J a z fun k => (h k : ℤ))) := by
      exact_mod_cast card_le_card (image_subset_image (hB₂ I))
    have h2 := hE.labels_le_snd
    have h3 : (#B : ℝ) ≤ #P := by exact_mod_cast card_le_card hBP
    have h4 : T ^ 4 * (#B : ℝ) ≤ T ^ 4 * #P := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : (#(B.image (jlab hK J a z fun k => (h k : ℤ))) : ℝ) ≤ K₀ ^ (1 / 10 : ℝ) :=
      le_of_mul_le_mul_right (by linarith) hv
    linarith
  -- the twisted bound at the multipliers of the comparisons
  have hlamW' : ∀ m₀ ∈ M, ∀ I, lam I *
      ∏ i ∈ I, (Nat.card ↥(V i ⊔ (V i).map (twistHom (mres hK a a' q₀ m₀ i))) : ℝ) ≤
        T ^ 4 * v * (Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ)))) * (Ks ^ 4 * Kx ^ 14) /
          (θ * min (#A : ℝ) #B) := by
    intro m₀ hm₀ I
    have hm₀' := hM hm₀
    refine hlamW (fun k => motSlope hK a a' (motK m₀) k / motSlope hK a a' (motK q₀) k) ?_
      (mres hK a a' q₀ m₀) (fun i => rfl) ?_ (hmix m₀ hm₀) I
    · rintro ⟨i, e⟩
      have hu1 : i.1.valuation K (motSlope hK a a' (motK m₀) (i, e)) = 1 :=
        (val_motK_unit (ha (i, e)) (ha' (i, e)) (hxAB (i, e)) (hxAB' (i, e)) hm₀').1
      have hu2 : i.1.valuation K (motSlope hK a a' (motK q₀) (i, e)) = 1 :=
        (val_motK_unit (ha (i, e)) (ha' (i, e)) (hxAB (i, e)) (hxAB' (i, e)) hq₀).1
      show i.1.valuation K (motSlope hK a a' (motK m₀) (i, e) /
        motSlope hK a a' (motK q₀) (i, e)) = 1
      rw [map_div₀, hu1, hu2, div_one]
    · intro i
      have h1 := sres_eq (fun _ => 1) ha ha' hxAB hxAB' hq₀ hm₀' i
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [sres, h10, ↓reduceIte] at h1
      exact h1
  -- the atoms
  have hatom := watoms_le (pd := pd) hJne hpd ha ha' hxAB hxAB' A₂ B₂
    (fun I => (hA₂ I).trans hAP) (fun I => (hB₂ I).trans hBP) hlam0 hnA hnB hLK hCK
    (fun I => hchA I fun k => hpd (k.1.1, k.2)) (fun I => hchB I fun k => hpd (k.1.1, k.2))
    hMne hM hM₂ hMP hmid hq₀ V hV1 hV2 hlamV hlamW' hK₀ hres (by linarith) hPM
  -- the constant `c`
  obtain ⟨hAh, hBh⟩ := half_sides_ge hn0 (by exact_mod_cast card_le_card hA₀P)
    (by exact_mod_cast card_le_card hB₀P) harea hδ hE.card_fst hE.card_snd
  have hcR := cR_le (v := v) (X := #(A.image (jlab hK J a z fun k => (h k : ℤ)))) (Kx := Kx)
    (Ks := Ks)
    hE.labels_le_fst (by exact_mod_cast card_le_card hAP) hn0 ht (le_min hAh hBh) hut
    (by linarith) hθ
  have hc0 := c0_le hΛ1 huΛ hT1 hTΛ hNΛ hθ hθΛ
  rw [← hKx, ← hKs] at hc0
  have hc := hcR.trans hc0
  obtain ⟨cR, hcRdef⟩ : ∃ cR : ℝ, cR = T ^ 4 * v *
      (Kx * #(A.image (jlab hK J a z fun k => (h k : ℤ)))) * (Ks ^ 4 * Kx ^ 14) /
        (θ * min (#A : ℝ) #B) := ⟨_, rfl⟩
  rw [← hcRdef] at hatom hc
  -- the atom constant is at least `1`
  have hKw1 : 1 ≤ 2 * 4 ^ #J * (atomConst * Q * (Real.log (2 * #P) * Real.sqrt cR + 1)) ^ 2 := by
    have hat := one_le_atomConst
    have h1 : 1 ≤ Real.log (2 * #P) * Real.sqrt cR + 1 := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log (2 * #P)) (Real.sqrt_nonneg cR)
      linarith
    have h2 : 1 ≤ atomConst * Q * (Real.log (2 * #P) * Real.sqrt cR + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hat hQ1) h1
    have h3 : 1 ≤ (atomConst * Q * (Real.log (2 * #P) * Real.sqrt cR + 1)) ^ 2 := one_le_pow₀ h2
    have h4 : (1 : ℝ) ≤ 2 * 4 ^ #J := by
      have : (1 : ℝ) ≤ 4 ^ #J := one_le_pow₀ (by norm_num)
      linarith
    exact one_le_mul_of_one_le_of_one_le h4 h3
  -- (11.6) at first residues
  have hclass := pair_class_le c hh hh' ha ha' ⟨x, hxA⟩ hA'ne hintAB hintAB' hxAB hxAB'
    hKx1 hKs1 hKc1 hKw1 (by rw [hKx]; exact hE.sub_fst) (by rw [hKx]; exact hE.sub_mixed)
    (by rw [hKx]; exact hE'.sub_fst) (by rw [hKx]; exact hE'.sub_mixed)
    (fun y hy => (hE.mass_fst y hy).2) hMne hM hq₀ hmix hcmp hatom hxA
  -- the constants
  have hpr : 0 < ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) :=
    prod_pos fun 𝔭 _ => by exact_mod_cast (resChar_prime' 𝔭).pos
  have hG := joint_const_le (b := #J) (m := #J) hΛ1 le_rfl h8Λ
    (le_trans zero_le_one one_le_atomConst) hatΛ hL1 hLΛ hT1 hTΛ (by linarith) hQΛ hNΛ hc
  rw [← hKx, ← hKs, ← hKc] at hG
  have hG0 : 0 ≤ 8 ^ #J *
      (2 * 4 ^ #J * (atomConst * Q * (Real.log (2 * #P) * Real.sqrt cR + 1)) ^ 2 * Kx ^ 10 *
        Kc * Ks) ^ 13 := by
    have h1 : 0 ≤ 2 * 4 ^ #J * (atomConst * Q * (Real.log (2 * #P) * Real.sqrt cR + 1)) ^ 2 *
        Kx ^ 10 * Kc * Ks :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) 10))
        (by linarith)) (by linarith)
    positivity
  exact class_final hpr hclass hG0 rfl (by linarith) hE.labels_le_fst
    (by exact_mod_cast card_le_card hAP) hn0.le hG


/-- The residue fields of at most `m` places of norms at most `e^s` (Section 12.3):
`∏_{i ∈ J} |F_i|² ≤ e^{2ms}`. -/
theorem res_prod_le (J : Finset (HeightOneSpectrum (𝓞 K))) {s : ℝ} {m : ℕ} (hJm : #J ≤ m)
    (hs : 0 ≤ s) (hJN : ∀ 𝔭 ∈ J, Real.log (Ideal.absNorm 𝔭.asIdeal) ≤ s) :
    ∏ i : ↥J, (Nat.card (resFld i.1) : ℝ) ^ 2 ≤ Real.exp (2 * m * s) := by
  have h1 : ∀ i : ↥J, (Nat.card (resFld i.1) : ℝ) ^ 2 ≤ Real.exp (2 * s) := by
    intro i
    rw [natCard_resFld]
    have hpos : (0 : ℝ) < Ideal.absNorm i.1.asIdeal := by exact_mod_cast absNorm_pos i.1
    have h2 : (Ideal.absNorm i.1.asIdeal : ℝ) ≤ Real.exp s :=
      (Real.log_le_iff_le_exp hpos).1 (hJN i.1 i.2)
    calc (Ideal.absNorm i.1.asIdeal : ℝ) ^ 2 ≤ Real.exp s ^ 2 := pow_le_pow_left₀ hpos.le h2 2
      _ = Real.exp (2 * s) := by rw [sq, ← Real.exp_add]; ring_nf
  have h2 : (1 : ℝ) ≤ Real.exp (2 * s) := Real.one_le_exp (by linarith)
  calc ∏ i : ↥J, (Nat.card (resFld i.1) : ℝ) ^ 2 ≤ ∏ _i : ↥J, Real.exp (2 * s) :=
        prod_le_prod₀ (fun i _ => by positivity) fun i _ => h1 i
    _ = Real.exp (2 * s) ^ #J := by rw [prod_const, card_univ, Fintype.card_coe]
    _ ≤ Real.exp (2 * s) ^ m := pow_le_pow_right₀ h2 hJm
    _ = Real.exp (2 * m * s) := by rw [← Real.exp_natCast_mul]; ring_nf

omit [NumberField K] in
/-- The first depths are at most `1`. -/
theorem firstDepth_le_one (c : HeightOneSpectrum (𝓞 K) → Fin 2) (I : Finset ↥J)
    (k : ↥J × Fin 2) : firstDepth c I k ≤ 1 := by
  unfold firstDepth
  split_ifs <;> norm_num

set_option maxHeartbeats 1000000 in
/-- **Proposition 12.1 (the joint test (12.1)) from Sanders's theorem** (Section 12; with
Sections 11.4 and 11.5, all proved in the project): for every rectangle family as in (12.1),
there is a rectangle of area at least `L^{−C−3}n²` whose first side contains a set `A′` of at
least half its points in which every joint first residue class has at most
`n L^{C₀} / ∏_{𝔭 ∈ J} p_𝔭` points, `C₀ = 627162 (2C + 25D + E + 10)` with `D = 8(C + 1)` and
`E = 5328D + 1`. -/
theorem jointTest_of_sanders (hS : SandersGroups) : JointTest := by
  obtain ⟨CS, hCS0, hSab⟩ := hS
  intro Cd C hC
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 8 * (C + 1) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 5328 * D + 1 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 2 * C + 25 * D + E + 10 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have hW0 : 0 ≤ W := by rw [hW, hE]; linarith
  refine ⟨W * 627162, fun B m => ?_⟩
  obtain ⟨n₁, hn₁⟩ := labelExtraction Cd C D hC hD.ge m
  obtain ⟨n₂, hn₂⟩ := refPair Cd C D hC hD.ge m
  have hev := eventually_jointArith (W := W) (CS := CS) (B := B) (atC := atomConst) m hC hCS0
    hD hE hW
  have hLt : Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  obtain ⟨n₃, hn₃⟩ := eventually_atTop.1 (hLt.eventually hev)
  refine ⟨max (max n₁ n₂) (max n₃ 1), ?_⟩
  intro K _ P hn hK hFD J hJm hJinj hJB R a z hR hRP hRd hsum hnorm c
  have hn1 : n₁ ≤ #P := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn2 : n₂ ≤ #P := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hn3 : n₃ ≤ #P := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hP1 : 1 ≤ #P := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  obtain ⟨hL2, hT1, hδ24, hθA, hθB, harea5, hC3, hlabK, hLK, hatK, hresK, hsand, hLΛ, hTΛ, hQΛ,
    huΛ, hθΛ, h8Λ, hatΛ, hNΛ, hpowΛ⟩ := hn₃ #P hn3
  have hn0 : (0 : ℝ) < #P := by exact_mod_cast hP1
  set L := Real.log (2 * (#P : ℝ)) with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hΛ1 : 1 ≤ L ^ W := Real.one_le_rpow hL1 hW0
  rw [← hpowΛ]
  rcases J.eq_empty_or_nonempty with hJ0 | hJne
  · -- no places: a rectangle of the largest area
    subst hJ0
    have hRne : R.Nonempty := by
      rcases R.eq_empty_or_nonempty with hR0 | hR0
      · rw [hR0, sum_empty] at hsum
        have : 0 < L ^ (-(1 / 500 : ℝ)) * (#P : ℝ) ^ 2 := by positivity
        linarith
      · exact hR0
    have hsum' : ∑ _ρ ∈ R, L ^ (-C - 3) * (#P : ℝ) ^ 2 ≤ ∑ ρ ∈ R, (#ρ.1 * #ρ.2 : ℝ) := by
      rw [sum_const, nsmul_eq_mul]
      have h1 : (#R : ℝ) * (L ^ (-C - 3) * (#P : ℝ) ^ 2) ≤
          L ^ C * (L ^ (-C - 3) * (#P : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hR (by positivity)
      have h2 : L ^ C * (L ^ (-C - 3) * (#P : ℝ) ^ 2) ≤ L ^ (-(1 / 500 : ℝ)) * (#P : ℝ) ^ 2 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hC3 (by positivity)
      linarith
    obtain ⟨ρ, hρ, harea⟩ := exists_le_of_sum_le hRne hsum'
    refine ⟨ρ, hρ, harea, ρ.1, subset_refl _, by
      have := (Nat.cast_nonneg #ρ.1 : (0 : ℝ) ≤ #ρ.1)
      linarith, fun x _ => ?_⟩
    have e : ρ.1.filter (fun x' => ∀ 𝔭 ∈ (∅ : Finset (HeightOneSpectrum (𝓞 K))),
        SameRes hK (a ρ) 𝔭 (c 𝔭) x x') = ρ.1 :=
      filter_true_of_mem fun y _ 𝔭 h𝔭 => absurd h𝔭 (notMem_empty 𝔭)
    rw [e, prod_empty, div_one]
    have h1 : (#ρ.1 : ℝ) ≤ #P := by exact_mod_cast card_le_card (hRP ρ hρ).1
    have h2 : (1 : ℝ) ≤ (L ^ W) ^ 627162 := one_le_pow₀ hΛ1
    have h3 : (#P : ℝ) * 1 ≤ #P * (L ^ W) ^ 627162 := mul_le_mul_of_nonneg_left h2 hn0.le
    linarith
  -- places: Sections 11.4 to 12.3
  obtain ⟨Rb, hRbR, hRb, hgood⟩ := hn₁ K P hn1 hK hFD J hJne hJm
    (fun 𝔭 h𝔭 => (hJB 𝔭 h𝔭).2) R a z hR hRP hRd hnorm
  have hRb' : ∑ ρ ∈ Rb, (#ρ.1 * #ρ.2 : ℝ) ≤ 2 * L ^ (-(3 / 200 : ℝ)) * #P ^ 2 := hRb
  choose! hN hN1 v AE BE hv hEx hproj using hgood
  -- the rectangles kept (Section 11.4)
  obtain ⟨R', hR'def⟩ : ∃ R' : Finset (Finset K × Finset K),
      R' = R.filter (fun ρ => ρ ∉ Rb ∧ L ^ (-C - 3) * (#P : ℝ) ^ 2 ≤ (#ρ.1 * #ρ.2 : ℝ)) :=
    ⟨_, rfl⟩
  have hmem : ∀ ρ ∈ R', ρ ∈ R ∧ ρ ∉ Rb ∧ L ^ (-C - 3) * (#P : ℝ) ^ 2 ≤ (#ρ.1 * #ρ.2 : ℝ) :=
    fun ρ hρ => by
      rw [hR'def] at hρ
      exact ⟨(mem_filter.1 hρ).1, (mem_filter.1 hρ).2.1, (mem_filter.1 hρ).2.2⟩
  have hR'in : ∀ ρ ∈ R, ρ ∉ Rb → L ^ (-C - 3) * (#P : ℝ) ^ 2 ≤ (#ρ.1 * #ρ.2 : ℝ) → ρ ∈ R' :=
    fun ρ hρ hb ha => by rw [hR'def]; exact mem_filter.2 ⟨hρ, hb, ha⟩
  have hR'R : R' ⊆ R := fun ρ hρ => (hmem ρ hρ).1
  have hN1' : ∀ ρ ∈ R', ∀ k, 1 ≤ hN ρ k := fun ρ hρ =>
    hN1 ρ (hmem ρ hρ).1 (hmem ρ hρ).2.1 (hmem ρ hρ).2.2
  have hv' : ∀ ρ ∈ R', Real.exp (-(20 * #J * L ^ (1 / 200 : ℝ))) * #P ≤ v ρ := fun ρ hρ =>
    hv ρ (hmem ρ hρ).1 (hmem ρ hρ).2.1 (hmem ρ hρ).2.2
  have hEx' : ∀ ρ ∈ R', AddExtraction ρ.1 ρ.2 (jlab hK J (a ρ) (z ρ) fun k => (hN ρ k : ℤ))
      (L ^ D) (24 * L ^ (-(1 / 200 : ℝ))) (v ρ) (AE ρ) (BE ρ) := fun ρ hρ =>
    hEx ρ (hmem ρ hρ).1 (hmem ρ hρ).2.1 (hmem ρ hρ).2.2
  have hproj' : ∀ ρ ∈ R', ∀ k, Real.exp (3 * L ^ (1 / 200 : ℝ)) ≤
      #(((AE ρ).image (jlab hK J (a ρ) (z ρ) fun k => (hN ρ k : ℤ))).image fun s => s k) :=
    fun ρ hρ => hproj ρ (hmem ρ hρ).1 (hmem ρ hρ).2.1 (hmem ρ hρ).2.2
  -- the data of the rectangles of `R`
  have haR : ∀ ρ ∈ R, ∀ k : ↥J × Fin 2, a ρ k.1.1 k.2 ≠ 0 := fun ρ hρ k =>
    (hnorm ρ hρ k.1.1 k.1.2 k.2).1
  have hintR : ∀ ρ ∈ R, ∀ k : ↥J × Fin 2, ∀ x ∈ ρ.1 ∪ ρ.2,
      k.1.1.valuation K (ncoord hK (a ρ) (z ρ) k.1.1 k.2 x) ≤ 1 := by
    intro ρ hρ k x hx
    refine (nInt_iff (haR ρ hρ k)).1 ?_
    rcases mem_union.1 hx with hx1 | hx2
    · exact (hnorm ρ hρ k.1.1 k.1.2 k.2).2.1 x hx1
    · exact (hnorm ρ hρ k.1.1 k.1.2 k.2).2.2.1 x hx2
  have hxR : ∀ ρ ∈ R, ∀ k : ↥J × Fin 2, ∀ x ∈ ρ.1, ∀ y ∈ ρ.2,
      k.1.1.valuation K (coordHom hK k.2 x - coordHom hK k.2 y) =
        k.1.1.valuation K (a ρ k.1.1 k.2) := fun ρ hρ k =>
    (hnorm ρ hρ k.1.1 k.1.2 k.2).2.2.2
  -- the sides kept
  have hsides : ∀ ρ ∈ R', L ^ (-C - 3) * #P / 2 ≤ (#(AE ρ) : ℝ) ∧
      L ^ (-C - 3) * #P / 2 ≤ (#(BE ρ) : ℝ) := fun ρ hρ =>
    half_sides_ge hn0 (by exact_mod_cast card_le_card (hRP ρ (hmem ρ hρ).1).1)
      (by exact_mod_cast card_le_card (hRP ρ (hmem ρ hρ).1).2) (hmem ρ hρ).2.2 hδ24
      (hEx' ρ hρ).card_fst (hEx' ρ hρ).card_snd
  have hside0 : (0 : ℝ) < L ^ (-C - 3) * #P / 2 := by positivity
  have hAneR : ∀ ρ ∈ R', (AE ρ).Nonempty := fun ρ hρ => by
    have h1 := (hsides ρ hρ).1
    exact card_pos.1 (by exact_mod_cast (show (0 : ℝ) < #(AE ρ) by linarith))
  have hBneR : ∀ ρ ∈ R', (BE ρ).Nonempty := fun ρ hρ => by
    have h1 := (hsides ρ hρ).2
    exact card_pos.1 (by exact_mod_cast (show (0 : ℝ) < #(BE ρ) by linarith))
  -- Sanders's theorem applies to every rectangle kept (Section 12.1)
  have hMℓ : ∀ 𝔭 ∈ J, 1 ≤ resChar 𝔭.asIdeal := fun 𝔭 _ => (resChar_prime' 𝔭).one_lt.le
  have hlogM : Real.log (4 * ((∏ 𝔭 ∈ J, resChar 𝔭.asIdeal : ℕ) : ℝ) + 1) ≤
      Real.log 5 + m * max B 0 * Real.log L :=
    log_four_prod_le J (fun 𝔭 => resChar 𝔭.asIdeal) hMℓ hL1 hJm fun 𝔭 h𝔭 => (hJB 𝔭 h𝔭).1
  have hshortAll := sanders_short (by positivity) hlogM (mul_nonneg hCS0 (by positivity))
    (hsand _ le_rfl)
  have hKx1 : 1 ≤ 81 * (L ^ D) ^ 1332 := by
    have h1 : 1 ≤ (L ^ D) ^ 1332 := one_le_pow₀ hT1
    linarith only [h1]
  have hKs1 : 1 ≤ 13122 * (L ^ D) ^ 2689 := by
    have h1 : 1 ≤ (L ^ D) ^ 2689 := one_le_pow₀ hT1
    linarith only [h1]
  have hθ0 : 0 < L ^ (-E) := Real.rpow_pos_of_pos hL0 _
  have hrect := fun ρ (hρ : ρ ∈ R') => rect_data (hK := hK) hSab hJinj le_rfl
    (hAneR ρ hρ) (hBneR ρ hρ)
    (fun k x hx => hintR ρ (hmem ρ hρ).1 k x (mem_union_left _ ((hEx' ρ hρ).fst_subset hx)))
    (Kx := 81 * (L ^ D) ^ 1332) (Ks := 13122 * (L ^ D) ^ 2689) (Mm := (L ^ D) ^ 4 * v ρ)
    hKx1 hKs1 hθ0 (hEx' ρ hρ).sub_fst (hEx' ρ hρ).sub_mixed
    (fun y hy => ((hEx' ρ hρ).mass_fst y hy).2) (fun y hy => ((hEx' ρ hρ).mass_snd y hy).2)
    le_rfl le_rfl (fun k => lt_of_lt_of_le hshortAll (hproj' ρ hρ k))
  choose! pd hpd V hV1 hV2 A₂ B₂ lam hA₂ hB₂ hlossA hlossB hlam0 hchA hchB hlamV hlamW
    using hrect
  -- the points kept (Section 12.1): outside the light parents of every sublist
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : Finset K × Finset K → Finset K, ∀ ρ,
      A₁ ρ = (AE ρ).filter fun x => ∀ I ∈ (univ : Finset (Finset ↥J)), x ∈ A₂ ρ I :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : Finset K × Finset K → Finset K, ∀ ρ,
      B₁ ρ = (BE ρ).filter fun x => ∀ I ∈ (univ : Finset (Finset ↥J)), x ∈ B₂ ρ I :=
    ⟨_, fun _ => rfl⟩
  have hA₁mem : ∀ ρ, ∀ x ∈ AE ρ, (∀ I ∈ (univ : Finset (Finset ↥J)), x ∈ A₂ ρ I) →
      x ∈ A₁ ρ := fun ρ x hx hI => by rw [hA₁]; exact mem_filter.2 ⟨hx, hI⟩
  have hB₁mem : ∀ ρ, ∀ x ∈ BE ρ, (∀ I ∈ (univ : Finset (Finset ↥J)), x ∈ B₂ ρ I) →
      x ∈ B₁ ρ := fun ρ x hx hI => by rw [hB₁]; exact mem_filter.2 ⟨hx, hI⟩
  have hA₁sub : ∀ ρ, ∀ x ∈ A₁ ρ, x ∈ AE ρ ∧ ∀ I, x ∈ A₂ ρ I := fun ρ x hx => by
    rw [hA₁] at hx
    exact ⟨(mem_filter.1 hx).1, fun I => (mem_filter.1 hx).2 I (mem_univ I)⟩
  have hB₁sub : ∀ ρ, ∀ x ∈ B₁ ρ, x ∈ BE ρ ∧ ∀ I, x ∈ B₂ ρ I := fun ρ x hx => by
    rw [hB₁] at hx
    exact ⟨(mem_filter.1 hx).1, fun I => (mem_filter.1 hx).2 I (mem_univ I)⟩
  have hcard2 : (#(univ : Finset (Finset ↥J)) : ℝ) ≤ 2 ^ m := by
    rw [card_univ, Fintype.card_finset, Fintype.card_coe]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) hJm
  have h1θ : (#(univ : Finset (Finset ↥J)) : ℝ) * L ^ (-E) ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right hcard2 hθ0.le
    linarith only [this, hθA]
  have h2θ : (#(univ : Finset (Finset ↥J)) : ℝ) * (L ^ (-E) * (81 * (L ^ D) ^ 1332) ^ 4) ≤
      1 / 4 := by
    have := mul_le_mul_of_nonneg_right hcard2 (by positivity :
      (0 : ℝ) ≤ L ^ (-E) * (81 * (L ^ D) ^ 1332) ^ 4)
    linarith only [this, hθB]
  have hkeep : ∀ ρ ∈ R', 9 / 64 * (#ρ.1 * #ρ.2 : ℝ) ≤ (#(A₁ ρ) * #(B₁ ρ) : ℝ) := fun ρ hρ =>
    kept_sides_ge univ (A₂ ρ) (B₂ ρ) hδ24 (hEx' ρ hρ).card_fst (hEx' ρ hρ).card_snd
      (fun I _ => hlossA ρ hρ I) (fun I _ => hlossB ρ hρ I) h1θ h2θ (hA₁mem ρ) (hB₁mem ρ)
  have hArea : L ^ (-(1 / 250 : ℝ)) * #P ^ 2 ≤ ∑ ρ ∈ R', (#(A₁ ρ) * #(B₁ ρ) : ℝ) := by
    have hR3 : (#R : ℝ) * (L ^ (-C - 3) * (#P : ℝ) ^ 2) ≤
        L ^ C * L ^ (-C - 3) * (#P : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hR (by positivity :
        (0 : ℝ) ≤ L ^ (-C - 3) * (#P : ℝ) ^ 2)
      linarith only [this]
    exact area_kept_ge (R := R) (Rb := Rb) (R' := R') (fun ρ => (#ρ.1 * #ρ.2 : ℝ))
      (fun ρ => (#(A₁ ρ) * #(B₁ ρ) : ℝ)) (fun ρ => by positivity) (fun ρ => by positivity)
      (by positivity) (by positivity) hsum hRb' hR3
      hR'in hkeep harea5
  -- the reference pair (Section 11.5)
  have hR' : (#R' : ℝ) ≤ L ^ C := le_trans (by exact_mod_cast card_le_card hR'R) hR
  have hRP' : ∀ ρ ∈ R', ρ.1 ⊆ P ∧ ρ.2 ⊆ P := fun ρ hρ => hRP ρ (hmem ρ hρ).1
  have hRd' : ∀ ρ ∈ R', ∀ ρ' ∈ R', ρ ≠ ρ' → Disjoint (ρ.1 ×ˢ ρ.2) (ρ'.1 ×ˢ ρ'.2) :=
    fun ρ hρ ρ' hρ' => hRd ρ (hmem ρ hρ).1 ρ' (hmem ρ' hρ').1
  have hnorm' : ∀ ρ ∈ R', ∀ 𝔭 ∈ J, ∀ c : Fin 2, a ρ 𝔭 c ≠ 0 ∧ ∀ x ∈ ρ.1, ∀ y ∈ ρ.2,
      𝔭.valuation K (coordHom hK c x - coordHom hK c y) = 𝔭.valuation K (a ρ 𝔭 c) :=
    fun ρ hρ 𝔭 h𝔭 c => ⟨(hnorm ρ (hmem ρ hρ).1 𝔭 h𝔭 c).1, (hnorm ρ (hmem ρ hρ).1 𝔭 h𝔭 c).2.2.2⟩
  have hsub₁ : ∀ ρ ∈ R', A₁ ρ ⊆ AE ρ ∧ B₁ ρ ⊆ BE ρ := fun ρ _ =>
    ⟨fun x hx => (hA₁sub ρ x hx).1, fun x hx => (hB₁sub ρ x hx).1⟩
  obtain ⟨ρ, hρ, ρ', hρ', q₀, hq₀, M, hMsub, hPM, hmid, hmix, hcmpR⟩ :=
    hn₂ K P hn2 hK hFD J hJne hJm R' a z hR' hRP' hRd' hnorm' (fun ρ k => (hN ρ k : ℤ)) v
      (24 * L ^ (-(1 / 200 : ℝ))) AE BE A₁ B₁ hv' hEx' hsub₁ hArea
  -- Section 12 for the pair
  have hρm := hmem ρ hρ
  have hρ'm := hmem ρ' hρ'
  refine ⟨ρ, hρm.1, hρm.2.2, AE ρ, (hEx' ρ hρ).fst_subset, ?_, fun x hx => ?_⟩
  · have h1 := (hEx' ρ hρ).card_fst
    have h2 : (1 / 2 : ℝ) * #ρ.1 ≤ (1 - 24 * L ^ (-(1 / 200 : ℝ))) * #ρ.1 :=
      mul_le_mul_of_nonneg_right (by linarith only [hδ24]) (Nat.cast_nonneg _)
    linarith only [h1, h2]
  have hut : 2 ≤ 2 * L ^ (C + 3) * L ^ (-C - 3) := by
    rw [mul_assoc, ← Real.rpow_add hL0, show C + 3 + (-C - 3) = 0 by ring, Real.rpow_zero,
      mul_one]
  have hQ1 : 1 ≤ L ^ (2 * C + 25 * D) := Real.one_le_rpow hL1 (by linarith only [hC, hD0])
  have h8J : 2 * 8 ^ #J ≤ L ^ W := by
    have : (8 : ℝ) ^ #J ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hJm
    linarith only [this, h8Λ]
  have hres : ∏ i : ↥J, (Nat.card (resFld i.1) : ℝ) ^ 2 ≤
      Real.exp (L ^ (3 / 20 : ℝ)) ^ (1 / 2 : ℝ) :=
    (res_prod_le J hJm (Real.sqrt_nonneg _) fun 𝔭 h𝔭 => (hJB 𝔭 h𝔭).2).trans hresK
  have hJm' : 20 * (#J : ℝ) * L ^ (1 / 200 : ℝ) ≤ 20 * (m : ℝ) * L ^ (1 / 200 : ℝ) := by
    have h1 : (#J : ℝ) ≤ m := by exact_mod_cast hJm
    have h2 : 0 ≤ L ^ (1 / 200 : ℝ) := by positivity
    have h3 : 20 * (#J : ℝ) ≤ 20 * (m : ℝ) := by linarith only [h1]
    exact mul_le_mul_of_nonneg_right h3 h2
  have hlab : (L ^ D) ^ 4 * #P ≤ Real.exp (L ^ (3 / 20 : ℝ)) ^ (1 / 10 : ℝ) * v ρ :=
    lab_le hn0.le (by positivity) hlabK (hv' ρ hρ) hJm'
  have hvpos : 0 < v ρ := lt_of_lt_of_le (by positivity) (hv' ρ hρ)
  have hM : M ⊆ cmpBetween (AE ρ ×ˢ BE ρ) (AE ρ' ×ˢ BE ρ') :=
    hMsub.trans (cmpBetween_subset (product_subset_product (hsub₁ ρ hρ).1 (hsub₁ ρ hρ).2)
      (product_subset_product (hsub₁ ρ' hρ').1 (hsub₁ ρ' hρ').2))
  have hM₂ : ∀ I, ∀ q ∈ M, q.1.1 ∈ A₂ ρ I ∧ q.1.2 ∈ B₂ ρ I := by
    intro I q hq
    obtain ⟨h1, -, -⟩ := mem_cmpBetween.1 (hMsub hq)
    obtain ⟨h11, h12⟩ := mem_product.1 h1
    exact ⟨(hA₁sub ρ _ h11).2 I, (hB₁sub ρ _ h12).2 I⟩
  have hcmp : ∀ I : Finset ↥J,
      (#((AE ρ').image (jlab hK J (a ρ') (z ρ') (firstDepth c I))) : ℝ) ≤
        81 * (L ^ D) ^ 1344 * #((AE ρ).image (jlab hK J (a ρ) (z ρ) (firstDepth c I))) := by
    intro I
    refine (hcmpR (firstDepth c I) fun k => ⟨?_, ?_⟩).2
    · have h1 : (1 : ℤ) ≤ hN ρ k := by exact_mod_cast hN1' ρ hρ k
      exact (firstDepth_le_one c I k).trans h1
    · have h1 : (1 : ℤ) ≤ hN ρ' k := by exact_mod_cast hN1' ρ' hρ' k
      exact (firstDepth_le_one c I k).trans h1
  exact pair_final (T := L ^ D) (δ := 24 * L ^ (-(1 / 200 : ℝ))) (θ := L ^ (-E))
    (t := L ^ (-C - 3)) (u := 2 * L ^ (C + 3)) (Λ₀ := L ^ W) (K₀ := Real.exp (L ^ (3 / 20 : ℝ)))
    (Q := L ^ (2 * C + 25 * D)) (Kx := 81 * (L ^ D) ^ 1332) (Ks := 13122 * (L ^ D) ^ 2689)
    (Kc := 81 * (L ^ D) ^ 1344) c hJne hP1 hT1 hδ24 hθ0 (Real.rpow_pos_of_pos hL0 _) hut rfl
    rfl rfl (Real.exp_pos _) hL1 hLK hatK hres hQ1 hΛ1 hLΛ hTΛ hQΛ huΛ hθΛ h8J hatΛ hNΛ
    (hN1' ρ hρ) (hN1' ρ' hρ') (hpd ρ hρ) (haR ρ hρm.1) (haR ρ' hρ'm.1) (hRP ρ hρm.1).1
    (hRP ρ hρm.1).2 (hRP ρ' hρ'm.1).1 (hRP ρ' hρ'm.1).2 hρm.2.2 (hintR ρ hρm.1)
    (hintR ρ' hρ'm.1) (hxR ρ hρm.1) (hxR ρ' hρ'm.1) hvpos hlab (hEx' ρ hρ) (hEx' ρ' hρ')
    (V ρ) (hV1 ρ hρ) (hV2 ρ hρ) (A₂ ρ) (B₂ ρ) (lam ρ) (hA₂ ρ hρ) (hB₂ ρ hρ) (hlam0 ρ hρ)
    (hchA ρ hρ) (hchB ρ hρ) (hlamV ρ hρ) (hlamW ρ hρ) hM hM₂ hq₀ hPM
    (fun q hq => (hmid q hq).1) hmix hcmp hx


end Pair

/-- **Proposition 18.1** (`SmallDifferenceSets`) from `NormalizedSet` (Propositions 10.1 and 13.1
as Section 15 uses them), the theorems of Stevens and de Zeeuw and of Murphy, Petridis, Pham,
Rudnev and Stevens, Tao's theorem (`TaoBSG`) and Sanders's theorem (`SandersGroups`): the joint
test (12.1) is no longer a hypothesis. -/
theorem smallDifferenceSets_of_sanders (hN : NormalizedSet) (hS : StevensDeZeeuw)
    (hM : MurphyEtAl) (hT : TaoBSG) (hG : SandersGroups) : SmallDifferenceSets :=
  smallDifferenceSets_of_tao hN hS hM hT (jointTest_of_sanders hG)

end ArithmeticRigidity.AssertionB
