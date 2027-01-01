/-
Proposition 16.1 of Price's manuscript (Hexagon 2612.03581v1), "Order allocations in large
characteristics", from the named hypothesis `LargeResidueClasses` (Propositions 10.1, 13.1 and
15.1 with the consequences of Section 10.9), with the Guth–Katz theorem of this library.

Section 16, proof of Proposition 16.1: "Assign every unordered pair in `U` to the earlier of its
two groups, orienting with its first point in that group and choosing either order for a tie. Work
separately for each `j` with segments thus beginning in `U_j` ... We may restore both segment
orders since their valuations agree. There are only `O(W)` groups to combine, leaving the log
number `< L^θ` and the exceptional count as asserted."

THIS FILE (Claude):
* `segCost_nonneg`, `cmpCost_nonneg`: the two costs are nonnegative.
* `vec_total_le`: `(N + 1) · 2(2L^{|C|+10} + 1)^{N d (⌊L^{2ζ}⌋ + 2s)} ≤ exp(L^θ)` for `N` at most
  `11 log L + 1` groups, `d ≤ L^ζ`, from the inequalities `OrderArith` for large `L`.
* `largeCharacteristics_of_classes`: **Proposition 16.1** (`LargeCharacteristics`) from
  `LargeResidueClasses`, with `ζ = θ/10`, `b = 2s`, `ζs ≥ |C_p| + 1`, `A = max(A₀, 3|C_p| + 20)`
  and `δ/2` for `LargeResidueClasses`.
* `smallDifferenceSets_of_classes`: **Proposition 18.1** (`SmallDifferenceSets`) from
  `LargeResidueClasses` and the joint test (12.1) (`JointTest`).
-/
import ArithmeticRigidity.AssertionB.GroupBounds
import ArithmeticRigidity.AssertionB.GoodPlaces

open Finset Module NumberField IsDedekindDomain Filter
open scoped WithZero

namespace ArithmeticRigidity.AssertionB

/-- The cost per point of the segment exclusions is nonnegative. -/
theorem segCost_nonneg {Cp ζ : ℝ} {s : ℕ} {L : ℝ} (hL : 1 ≤ L) : 0 ≤ segCost Cp ζ s L := by
  have hL0 : 0 < L := by linarith
  have hy : 0 ≤ L ^ ζ * sigL L := mul_nonneg (Real.rpow_nonneg hL0.le _) (sigL_nonneg hL)
  have hCp : 0 ≤ L ^ Cp := Real.rpow_nonneg hL0.le _
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have t1 : 0 ≤ L ^ ζ * sigL L / L ^ (100 : ℝ) := div_nonneg hy (Real.rpow_nonneg hL0.le _)
  have t2 : 0 ≤ 2 * (L ^ Cp * (L ^ ζ * sigL L)) / L ^ (|Cp| + 10) :=
    div_nonneg (mul_nonneg (by norm_num) (mul_nonneg hCp hy)) (Real.rpow_nonneg hL0.le _)
  have t3 : 0 ≤ (11 * Real.log L + 1) *
      (L ^ Cp * (2 * (L ^ ζ * sigL L)) ^ s / ((⌊L ^ (2 * ζ)⌋₊ + 1).choose s : ℝ)) :=
    mul_nonneg (by linarith) (div_nonneg (mul_nonneg hCp
      (pow_nonneg (mul_nonneg (by norm_num) hy) s)) (Nat.cast_nonneg _))
  unfold segCost
  linarith

/-- The cost of the comparisons of a group is nonnegative. -/
theorem cmpCost_nonneg {Cb Cd CG A L : ℝ} (hCb : 0 ≤ Cb) (hL : 0 < L) :
    0 ≤ cmpCost Cb Cd CG A L := by
  unfold cmpCost
  exact add_nonneg (mul_nonneg hCb (Real.rpow_nonneg hL.le _)) (Real.sqrt_nonneg _)

/-- **The number of order vectors per length** ("There are only `O(W)` groups to combine, leaving
the log number `< L^θ`"): with at most `N + 1 ≤ 11 log L + 2` groups and `d ≤ L^ζ`,
`(N + 1) · 2(2L^{|C|+10} + 1)^{N d (⌊L^{2ζ}⌋ + 2s)} ≤ exp(L^θ)`. -/
theorem vec_total_le {Cp Cb Cd CG A ζ θ δ : ℝ} {s : ℕ} {L : ℝ}
    (ho : OrderArith Cp Cb Cd CG A ζ θ δ s L) {N d : ℕ}
    (hN : (N : ℝ) ≤ 11 * Real.log L + 1) (hd : (d : ℝ) ≤ L ^ ζ) :
    ((N : ℝ) + 1) * (2 * (2 * L ^ (|Cp| + 10) + 1) ^ (N * (d * (⌊L ^ (2 * ζ)⌋₊ + 2 * s)))) ≤
      Real.exp (L ^ θ) := by
  have hL0 : 0 < L := by linarith [ho.hL]
  have hW := ho.hW
  have hT : 0 ≤ L ^ (|Cp| + 10) := Real.rpow_nonneg hL0.le _
  have hu : 1 ≤ 2 * L ^ (|Cp| + 10) + 1 := by linarith
  have hu0 : 0 < 2 * L ^ (|Cp| + 10) + 1 := by linarith
  have hlogu : 0 ≤ Real.log (2 * L ^ (|Cp| + 10) + 1) := Real.log_nonneg hu
  have hN2 : 0 < 2 * ((N : ℝ) + 1) := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = N * (d * (⌊L ^ (2 * ζ)⌋₊ + 2 * s)) := ⟨_, rfl⟩
  rw [← hm]
  have hmR : (m : ℝ) ≤ (11 * Real.log L + 1) * (L ^ ζ * (L ^ (2 * ζ) + 2 * s)) := by
    rw [hm]
    push_cast
    have hX : (⌊L ^ (2 * ζ)⌋₊ : ℝ) ≤ L ^ (2 * ζ) := Nat.floor_le (Real.rpow_nonneg hL0.le _)
    refine mul_le_mul hN ?_ (by positivity) (by linarith)
    exact mul_le_mul hd (by linarith) (by positivity) (Real.rpow_nonneg hL0.le _)
  have key : Real.log (2 * ((N : ℝ) + 1)) + m * Real.log (2 * L ^ (|Cp| + 10) + 1) ≤
      L ^ θ := by
    have h1 : Real.log (2 * ((N : ℝ) + 1)) ≤ Real.log (2 * (11 * Real.log L + 2)) :=
      Real.log_le_log hN2 (by linarith)
    have h2 : (m : ℝ) * Real.log (2 * L ^ (|Cp| + 10) + 1) ≤
        (11 * Real.log L + 1) * (L ^ ζ * (L ^ (2 * ζ) + 2 * s)) *
          Real.log (2 * L ^ (|Cp| + 10) + 1) :=
      mul_le_mul_of_nonneg_right hmR hlogu
    calc _ ≤ _ := add_le_add h1 h2
      _ ≤ L ^ θ := ho.hvec
  calc ((N : ℝ) + 1) * (2 * (2 * L ^ (|Cp| + 10) + 1) ^ m)
      = Real.exp (Real.log (2 * ((N : ℝ) + 1)) + m * Real.log (2 * L ^ (|Cp| + 10) + 1)) := by
        rw [Real.exp_add, Real.exp_log hN2, ← Real.log_pow, Real.exp_log (pow_pos hu0 m)]
        ring
    _ ≤ Real.exp (L ^ θ) := Real.exp_le_exp.2 key

/-- **Proposition 16.1 of the manuscript** (order allocations in large characteristics),
`LargeCharacteristics`, from the named hypothesis `LargeResidueClasses` (Propositions 10.1, 13.1
and 15.1 with Section 10.9) and the Guth–Katz theorem of this library. "Put `ζ = θ/10`, take `b`
even with `ζb/2 > C + 50`, then take `A` sufficiently large for Section 15": here `b = 2s` with
`ζs ≥ |C_p| + 1` and `A = max(A₀, 3|C_p| + 20)`; each pair of `U` is counted in the group of its
earlier point (`exists_group_bound`), and the order vectors of a pair and of its reverse agree. -/
theorem largeCharacteristics_of_classes (h : LargeResidueClasses) : LargeCharacteristics := by
  intro C θ δ hθ hθ2 hδ
  obtain ⟨CG, hCG, hGK⟩ := guthKatz
  obtain ⟨Cp, hCp⟩ := h C
  have hζ : 0 < θ / 10 := by linarith
  have hζ1 : θ / 10 ≤ 1 := by linarith
  have hθζ : 3 * (θ / 10) < θ := by linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ, s = ⌈(|Cp| + 1) / (θ / 10)⌉₊ + 1 := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by omega
  have hζs : |Cp| + 1 ≤ θ / 10 * s := by
    have h1 : (|Cp| + 1) / (θ / 10) ≤ s := by
      rw [hsdef]
      push_cast
      linarith [Nat.le_ceil ((|Cp| + 1) / (θ / 10))]
    rw [div_le_iff₀ hζ] at h1
    linarith
  obtain ⟨A₀, hA₀⟩ := hCp (2 * s) (by omega)
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = max A₀ (3 * |Cp| + 20) := ⟨_, rfl⟩
  have hAA₀ : A₀ ≤ A := hAdef ▸ le_max_left _ _
  have hA : 3 * |Cp| + 20 ≤ A := hAdef ▸ le_max_right _ _
  have hA20 : 20 ≤ A := by linarith [abs_nonneg Cp]
  have hA1 : 1 ≤ A := by linarith
  obtain ⟨Cb, hCb⟩ := hA₀ A hAA₀
  obtain ⟨n₁, hn₁⟩ := hCb (δ / 2) (by linarith)
  have hev := eventually_orderArith Cp (max Cb 0) (max C 0) CG A s hζ hζ1 hθζ hζs hA20
    (le_max_right _ _) (le_max_right _ _) hCG hδ
  have hLt : Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (hLt.eventually hev)
  refine ⟨A, max n₁ n₂, ?_⟩
  intro K _ P hP hK hd hFD Λ hΛ
  have ho : OrderArith Cp (max Cb 0) (max C 0) CG A (θ / 10) θ δ s
      (Real.log (2 * (#P : ℝ))) := hn₂ #P (le_of_max_le_right hP)
  obtain ⟨a, z₀, P₀, U, ix, N, hUP₀, hP₀P, hPU, hne, hint, hiv, hix, hp1, hp2, hdbl, he152,
    hrich, he109⟩ := hn₁ K P (le_of_max_le_left hP) hK hFD Λ hΛ
  set L := Real.log (2 * (#P : ℝ)) with hLdef
  have hL0 : 0 < L := by linarith [ho.hL]
  have hn0 : (0 : ℝ) ≤ #P := Nat.cast_nonneg _
  have hmax : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → Cb * x * y ≤ max Cb 0 * x * y := fun x y hx hy =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hx) hy
  have hc : ClassesOut hK #P L Cp (max Cb 0) A (2 * s) Λ a z₀ P₀ U ix N :=
    { sub := hUP₀
      ne := hne
      int := hint
      iv := hiv
      ix_le := hix
      p1 := hp1
      p2 := hp2
      dbl := hdbl
      e152 := fun j hj ε M hM => (he152 j hj ε M hM).trans
        (hmax _ _ (pow_nonneg hn0 3) (Real.rpow_nonneg hL0.le _))
      rich := hrich.trans (hmax _ _ (pow_nonneg hn0 2) (Real.rpow_nonneg hL0.le _))
      e109 := he109.trans (hmax _ _ (pow_nonneg hn0 3) (Real.rpow_nonneg hL0.le _)) }
  -- the distances of `P₀`
  have hD : (#(P₀.offDiag.image fun σ : K × K => ‖(σ.1 : ℂ) - σ.2‖) : ℝ) ≤
      max C 0 * #P * L ^ (-1 / 2 : ℝ) := by
    have hinj : Function.Injective (algebraMap K ℂ) := (algebraMap K ℂ).injective
    have hcard : #(P.image (algebraMap K ℂ)) = #P := card_image_of_injective _ hinj
    have hsub : (P₀.offDiag.image fun σ : K × K => ‖(σ.1 : ℂ) - σ.2‖) ⊆
        distSet (P.image (algebraMap K ℂ)) := by
      intro r hr
      obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hr
      obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hσ
      refine mem_image.2 ⟨(algebraMap K ℂ σ.1, algebraMap K ℂ σ.2),
        mem_offDiag.2 ⟨mem_image_of_mem _ (hP₀P h1), mem_image_of_mem _ (hP₀P h2),
          hinj.ne h3⟩, ?_⟩
      rw [Complex.dist_eq]
      rfl
    have h1 : (#(P₀.offDiag.image fun σ : K × K => ‖(σ.1 : ℂ) - σ.2‖) : ℝ) ≤
        D (P.image (algebraMap K ℂ)) := by exact_mod_cast card_le_card hsub
    have h2 := hFD
    unfold FewDistances at h2
    rw [hcard] at h2
    have e : (Real.sqrt L)⁻¹ = L ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hL0.le]
      norm_num
    calc _ ≤ _ := h1
      _ ≤ C * #P / Real.sqrt L := h2
      _ = C * #P * L ^ (-1 / 2 : ℝ) := by rw [div_eq_mul_inv, e]
      _ ≤ max C 0 * #P * L ^ (-1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0)
            (Real.rpow_nonneg hL0.le _)
  -- the good segments of each group
  have hgood : ∀ j ∈ range (N + 1), ∃ Good ⊆ gsegs U ix j,
      (#(gsegs U ix j \ Good) : ℝ) ≤
        #(grp U ix j) * #P * segCost Cp (θ / 10) s L +
          #P ^ 2 * cmpCost (max Cb 0) (max C 0) CG A L ∧
      ∀ r : ℝ, (#((Good.filter fun σ => ‖(σ.1 : ℂ) - σ.2‖ = r).image
          fun σ (𝔭 : Λ) => orderVector K (σ.2 - σ.1) 𝔭) : ℝ) ≤
        2 * (2 * L ^ (|Cp| + 10) + 1) ^ (N * (finrank ℚ K * (⌊L ^ (2 * (θ / 10))⌋₊ + 2 * s))) :=
    fun j hj => exists_group_bound hc hLdef ho.hL ho.hW ho.hF ho.hX hs1 hA hd hΛ
      (card_le_card hP₀P) (le_max_right _ _) (le_max_right _ _) hCG hGK hD
      (Nat.lt_succ_iff.1 (mem_range.1 hj))
  choose! Good hGsub hGcnt hGvec using hgood
  obtain ⟨AllGood, hAll⟩ : ∃ T : Finset (K × K), T = (range (N + 1)).biUnion Good := ⟨_, rfl⟩
  have hixr : ∀ x ∈ U, ix x ∈ range (N + 1) := fun x hx =>
    mem_range.2 (Nat.lt_succ_of_le (hix x hx))
  have hUP : U ⊆ P := hUP₀.trans hP₀P
  refine ⟨U, hUP, U.offDiag.filter fun p => p ∈ AllGood ∨ p.swap ∈ AllGood, filter_subset _ _,
    ?_, ?_, ?_⟩
  · -- `(1 − δ) n ≤ |U|`
    have h1 := card_sdiff_add_card_eq_card hUP
    have h2 : ((#(P \ U) : ℕ) : ℝ) + #U = #P := by exact_mod_cast h1
    have h3 : 0 ≤ δ * #P := mul_nonneg hδ.le hn0
    linarith
  · -- the pairs of `U` outside the good segments
    obtain ⟨sc, hsc⟩ : ∃ x : ℝ, x = segCost Cp (θ / 10) s L := ⟨_, rfl⟩
    obtain ⟨cc, hcc⟩ : ∃ x : ℝ, x = cmpCost (max Cb 0) (max C 0) CG A L := ⟨_, rfl⟩
    rw [← hsc, ← hcc] at hGcnt
    have hsc0 : 0 ≤ sc := hsc ▸ segCost_nonneg (by linarith [ho.hL])
    have hcc0 : 0 ≤ cc := hcc ▸ cmpCost_nonneg (le_max_right _ _) hL0
    have hsub : U.offDiag \ U.offDiag.filter (fun p => p ∈ AllGood ∨ p.swap ∈ AllGood) ⊆
        (range (N + 1)).biUnion fun j =>
          (gsegs U ix j \ Good j) ∪ (gsegs U ix j \ Good j).image Prod.swap := by
      intro p hp
      obtain ⟨hpU, hpS⟩ := mem_sdiff.1 hp
      obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hpU
      have hn1 : p ∉ AllGood := fun hG => hpS (mem_filter.2 ⟨hpU, Or.inl hG⟩)
      have hn2 : p.swap ∉ AllGood := fun hG => hpS (mem_filter.2 ⟨hpU, Or.inr hG⟩)
      rw [hAll] at hn1 hn2
      rcases le_total (ix p.1) (ix p.2) with hle | hle
      · refine mem_biUnion.2 ⟨ix p.1, hixr _ h1, mem_union_left _ (mem_sdiff.2 ⟨?_, ?_⟩)⟩
        · exact mem_gsegs.2 ⟨mem_grp.2 ⟨h1, rfl⟩, mem_sfx.2 ⟨h2, hle⟩, h3⟩
        · exact fun hG => hn1 (mem_biUnion.2 ⟨_, hixr _ h1, hG⟩)
      · refine mem_biUnion.2 ⟨ix p.2, hixr _ h2, mem_union_right _ (mem_image.2
          ⟨p.swap, mem_sdiff.2 ⟨?_, ?_⟩, Prod.swap_swap p⟩)⟩
        · exact mem_gsegs.2 ⟨mem_grp.2 ⟨h2, rfl⟩, mem_sfx.2 ⟨h1, hle⟩, fun h => h3 h.symm⟩
        · exact fun hG => hn2 (mem_biUnion.2 ⟨_, hixr _ h2, hG⟩)
    have hcard : (#(U.offDiag \ U.offDiag.filter fun p => p ∈ AllGood ∨ p.swap ∈ AllGood) : ℝ)
        ≤ ∑ j ∈ range (N + 1), 2 * (#(gsegs U ix j \ Good j) : ℝ) := by
      calc (#(U.offDiag \ U.offDiag.filter fun p => p ∈ AllGood ∨ p.swap ∈ AllGood) : ℝ)
          ≤ #((range (N + 1)).biUnion fun j =>
              (gsegs U ix j \ Good j) ∪ (gsegs U ix j \ Good j).image Prod.swap) := by
            exact_mod_cast card_le_card hsub
        _ ≤ ∑ j ∈ range (N + 1),
              (#((gsegs U ix j \ Good j) ∪ (gsegs U ix j \ Good j).image Prod.swap) : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ ≤ ∑ j ∈ range (N + 1), 2 * (#(gsegs U ix j \ Good j) : ℝ) := by
            refine sum_le_sum fun j _ => ?_
            have h2 : #((gsegs U ix j \ Good j) ∪ (gsegs U ix j \ Good j).image Prod.swap) ≤
                2 * #(gsegs U ix j \ Good j) := by
              calc _ ≤ #(gsegs U ix j \ Good j) + #((gsegs U ix j \ Good j).image Prod.swap) :=
                    card_union_le _ _
                _ ≤ #(gsegs U ix j \ Good j) + #(gsegs U ix j \ Good j) :=
                    Nat.add_le_add_left card_image_le _
                _ = 2 * #(gsegs U ix j \ Good j) := by ring
            exact_mod_cast h2
    have hgrp : ∑ j ∈ range (N + 1), (#(grp U ix j) : ℝ) = #U := by
      rw [card_eq_sum_card_fiberwise (f := ix) (t := range (N + 1)) hixr, Nat.cast_sum]
      rfl
    have hsum : ∑ j ∈ range (N + 1), 2 * (#(gsegs U ix j \ Good j) : ℝ) ≤
        2 * ((#U : ℝ) * #P * sc) + 2 * (((N : ℝ) + 1) * (#P ^ 2 * cc)) := by
      calc _ ≤ ∑ j ∈ range (N + 1), 2 * ((#(grp U ix j) : ℝ) * #P * sc + #P ^ 2 * cc) :=
            sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hGcnt j hj) (by norm_num)
        _ = 2 * ((∑ j ∈ range (N + 1), (#(grp U ix j) : ℝ)) * #P * sc) +
              2 * (((N : ℝ) + 1) * (#P ^ 2 * cc)) := by
            rw [← mul_sum, sum_add_distrib, ← sum_mul, ← sum_mul, sum_const, card_range,
              nsmul_eq_mul]
            push_cast
            ring
        _ = _ := by rw [hgrp]
    have hUn : (#U : ℝ) ≤ #P := by exact_mod_cast card_le_card hUP
    have hN : (N : ℝ) ≤ 11 * Real.log L + 1 := by
      have := card_intervals_le hA1 (by rw [← hLdef]; exact ho.hW) hiv
      rw [← hLdef] at this
      exact this
    have h1 : (#U : ℝ) * #P * sc ≤ #P * #P * sc :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hUn hn0) hsc0
    have h2 : ((N : ℝ) + 1) * (#P ^ 2 * cc) ≤ (11 * Real.log L + 2) * (#P ^ 2 * cc) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (sq_nonneg _) hcc0)
    have hloss := ho.hloss
    rw [← hsc, ← hcc] at hloss
    have h3 : (#P : ℝ) ^ 2 * (sc + (11 * Real.log L + 2) * cc) ≤ #P ^ 2 * (δ / 4) :=
      mul_le_mul_of_nonneg_left hloss (sq_nonneg _)
    have h4 : 0 ≤ δ * (#P : ℝ) ^ 2 := mul_nonneg hδ.le (sq_nonneg _)
    nlinarith
  · -- the order vectors per length
    intro r
    have hsub : ((U.offDiag.filter fun p => p ∈ AllGood ∨ p.swap ∈ AllGood).filter
        fun p => ‖algebraMap K ℂ (p.2 - p.1)‖ = r).image
          (fun p (𝔭 : Λ) => orderVector K (p.2 - p.1) 𝔭) ⊆
        (range (N + 1)).biUnion fun j =>
          ((Good j).filter fun σ => ‖(σ.1 : ℂ) - σ.2‖ = r).image
            fun σ (𝔭 : Λ) => orderVector K (σ.2 - σ.1) 𝔭 := by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
      obtain ⟨hpS, hpr⟩ := mem_filter.1 hp
      obtain ⟨-, hpG⟩ := mem_filter.1 hpS
      rw [hAll] at hpG
      rcases hpG with hG | hG
      · obtain ⟨j, hj, hpj⟩ := mem_biUnion.1 hG
        refine mem_biUnion.2 ⟨j, hj, mem_image.2 ⟨p, mem_filter.2 ⟨hpj, ?_⟩, rfl⟩⟩
        rw [← hpr, map_sub, norm_sub_rev]
        rfl
      · obtain ⟨j, hj, hpj⟩ := mem_biUnion.1 hG
        refine mem_biUnion.2 ⟨j, hj, mem_image.2 ⟨p.swap, mem_filter.2 ⟨hpj, ?_⟩, ?_⟩⟩
        · rw [← hpr, map_sub]
          rfl
        · funext 𝔭
          simp only [Prod.fst_swap, Prod.snd_swap, orderVector]
          exact Valuation.map_sub_swap _ _ _
    have hN : (N : ℝ) ≤ 11 * Real.log L + 1 := by
      have := card_intervals_le hA1 (by rw [← hLdef]; exact ho.hW) hiv
      rw [← hLdef] at this
      exact this
    calc _ ≤ (#((range (N + 1)).biUnion fun j =>
            ((Good j).filter fun σ => ‖(σ.1 : ℂ) - σ.2‖ = r).image
              fun σ (𝔭 : Λ) => orderVector K (σ.2 - σ.1) 𝔭) : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ∑ j ∈ range (N + 1), (#(((Good j).filter fun σ => ‖(σ.1 : ℂ) - σ.2‖ = r).image
              fun σ (𝔭 : Λ) => orderVector K (σ.2 - σ.1) 𝔭) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _j ∈ range (N + 1), 2 * (2 * L ^ (|Cp| + 10) + 1) ^
            (N * (finrank ℚ K * (⌊L ^ (2 * (θ / 10))⌋₊ + 2 * s))) :=
          sum_le_sum fun j hj => hGvec j hj r
      _ = ((N : ℝ) + 1) * (2 * (2 * L ^ (|Cp| + 10) + 1) ^
            (N * (finrank ℚ K * (⌊L ^ (2 * (θ / 10))⌋₊ + 2 * s)))) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ Real.exp (L ^ θ) := vec_total_le ho hN hd

/-- **Proposition 18.1 of the manuscript** (`SmallDifferenceSets`) from the named hypotheses
`LargeResidueClasses` (Propositions 10.1, 13.1, 15.1 with Section 10.9) and the joint test (12.1)
(`JointTest`). -/
theorem smallDifferenceSets_of_classes (h15 : LargeResidueClasses) (hJT : JointTest) :
    SmallDifferenceSets :=
  smallDifferenceSets_of_jointTest (largeCharacteristics_of_classes h15) hJT

end ArithmeticRigidity.AssertionB
