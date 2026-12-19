import ArithmeticRigidity.PartII.Eis.LocalGlobal

/-!
# Part II for `ℤ[ω]`, Theorem `ds:thm:LG`(b): from Hecke's theorem to the sets `𝒫_u`

Port of `PartII/LocalGlobalHecke.lean` (6 units, at most 12 representations of a prime).

The algebraic counting step of the proof of Theorem `ds:thm:LG`(b) of `hexagon/part2.tex`:

* `card_units_le`: the fibres of `w ↦ w̄/w 𝒪^×` on `(𝒪/m)^×` have at least `φ/u_m` elements
  (every fibre injects into every other one by a multiplication);
* `exists_reps_finset`: a prime has at most `12` representations as `a² - ab + b²`;
* `splitMertens_of_hecke`: `HeckeMertensRayClasses` summed over the fibre of `u`.

No `sorry`, no `axiom`.
-/

open Finset

namespace ArithmeticRigidity.PartII.Eis.LocalGlobal

open ArithmeticRigidity.PartII.NormKneser

/-! ## The quotients `w̄/w` -/

section Ratio

set_option linter.unusedSectionVars false

variable (m : ℕ) [NeZero m]

theorem unit_iff (w : ZMod m × ZMod m) :
    IsUnit (w.1 ^ 2 - w.1 * w.2 + w.2 ^ 2) ↔ gnorm m w * (gnorm m w)⁻¹ = 1 :=
  ⟨fun h => ZMod.mul_inv_of_unit _ h, fun h => IsUnit.of_mul_eq_one _ h⟩

theorem gmul_comm (a b : ZMod m × ZMod m) : gmul m a b = gmul m b a := by
  ext <;> simp only [gmul] <;> ring

theorem gmul_one (a : ZMod m × ZMod m) : gmul m (1, 0) a = a := by
  ext <;> simp [gmul]

theorem gnorm_cj (a : ZMod m × ZMod m) : gnorm m (cj a) = gnorm m a := by
  simp only [gnorm, cj]; ring

theorem unit_gmul {a b : ZMod m × ZMod m} (ha : gnorm m a * (gnorm m a)⁻¹ = 1)
    (hb : gnorm m b * (gnorm m b)⁻¹ = 1) :
    gnorm m (gmul m a b) * (gnorm m (gmul m a b))⁻¹ = 1 := by
  rw [gnorm_gmul]
  exact ZMod.mul_inv_of_unit _ ((IsUnit.of_mul_eq_one _ ha).mul (IsUnit.of_mul_eq_one _ hb))

theorem unit_cj {a : ZMod m × ZMod m} (ha : gnorm m a * (gnorm m a)⁻¹ = 1) :
    gnorm m (cj a) * (gnorm m (cj a))⁻¹ = 1 := by
  rwa [gnorm_cj]

/-- `w̄/w` is multiplicative. -/
theorem ratio_gmul {a b : ZMod m × ZMod m} (ha : gnorm m a * (gnorm m a)⁻¹ = 1)
    (hb : gnorm m b * (gnorm m b)⁻¹ = 1) :
    ratio m (gmul m a b) = gmul m (ratio m a) (ratio m b) := by
  apply gmul_right_cancel m _ _ (gmul m a b) (unit_gmul m ha hb)
  rw [gmul_ratio m _ (unit_gmul m ha hb)]
  have e : gmul m (gmul m (ratio m a) (ratio m b)) (gmul m a b)
      = gmul m (gmul m (ratio m a) a) (gmul m (ratio m b) b) := by
    ext <;> simp only [gmul] <;> ring
  rw [e, gmul_ratio m a ha, gmul_ratio m b hb]
  ext <;> simp only [gmul, cj] <;> ring

/-- `(w/w̄)(w̄/w) = 1`. -/
theorem ratio_cj_mul {b : ZMod m × ZMod m} (hb : gnorm m b * (gnorm m b)⁻¹ = 1) :
    gmul m (ratio m (cj b)) (ratio m b) = (1, 0) := by
  have e : gnorm m (cj b) = gnorm m b := gnorm_cj m b
  simp only [gnorm] at hb e
  ext
  · simp only [gmul, ratio, gnorm, e]
    simp only [cj]
    linear_combination ((b.1 ^ 2 - b.1 * b.2 + b.2 ^ 2) * (b.1 ^ 2 - b.1 * b.2 + b.2 ^ 2)⁻¹ + 1) * hb
  · simp only [gmul, ratio, gnorm, e]
    simp only [cj]
    ring

/-- The fibres of `w ↦ w̄/w 𝒪^×` on the units of `𝒪/m`: the fibre of `w_b` maps injectively into
the fibre of `w_u` by the multiplication by `w_u w̄_b`. -/
theorem fibre_card_le {wu wb : ZMod m × ZMod m} (hwu : gnorm m wu * (gnorm m wu)⁻¹ = 1)
    (hwb : gnorm m wb * (gnorm m wb)⁻¹ = 1) (Fb Fu : Finset (ZMod m × ZMod m))
    (hFb : ∀ w, w ∈ Fb → gnorm m w * (gnorm m w)⁻¹ = 1 ∧ ratio m w ∈ orbit m (ratio m wb))
    (hFu : ∀ w, gnorm m w * (gnorm m w)⁻¹ = 1 → ratio m w ∈ orbit m (ratio m wu) → w ∈ Fu) :
    Fb.card ≤ Fu.card := by
  have ht : gnorm m (gmul m wu (cj wb)) * (gnorm m (gmul m wu (cj wb)))⁻¹ = 1 :=
    unit_gmul m hwu (unit_cj m hwb)
  refine Finset.card_le_card_of_injOn (fun w => gmul m (gmul m wu (cj wb)) w) ?_ ?_
  · intro w hw
    obtain ⟨h1, h2⟩ := hFb w hw
    refine hFu _ (unit_gmul m ht h1) ?_
    obtain ⟨ε, hε, hεw⟩ := Finset.mem_image.mp h2
    refine Finset.mem_image.mpr ⟨ε, hε, ?_⟩
    rw [ratio_gmul m ht h1, ratio_gmul m hwu (unit_cj m hwb), ← hεw]
    have h := ratio_cj_mul m hwb
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    simp only [gmul] at e1 e2
    generalize ratio m (cj wb) = R at e1 e2 ⊢
    generalize ratio m wb = S at e1 e2 ⊢
    generalize ratio m wu = U
    ext
    · simp only [gmul]
      linear_combination (-(ε.1 * U.1 - ε.2 * U.2)) * e1
        + (ε.1 * U.2 + ε.2 * U.1 - ε.2 * U.2) * e2
    · simp only [gmul]
      linear_combination (-((ε.1 * U.1 - ε.2 * U.2) - (ε.1 * U.2 + ε.2 * U.1 - ε.2 * U.2))) * e2
        - (ε.1 * U.2 + ε.2 * U.1 - ε.2 * U.2) * e1
  · intro w _ w' _ h
    simp only at h
    rw [gmul_comm m _ w, gmul_comm m _ w'] at h
    exact gmul_right_cancel m _ _ _ ht h

/-- `φ ≤ u_m · #(fibre of u)`: the fibres of `w ↦ w̄/w 𝒪^×` have at least `φ/u_m` elements. -/
theorem card_units_le {u : ZMod m × ZMod m} (hu : u ∈ Um m) (G F : Finset (ZMod m × ZMod m))
    (hG : ∀ w, w ∈ G → IsUnit (w.1 ^ 2 - w.1 * w.2 + w.2 ^ 2))
    (hF : ∀ w, IsUnit (w.1 ^ 2 - w.1 * w.2 + w.2 ^ 2) → ratio m w ∈ orbit m u → w ∈ F) :
    G.card ≤ uBar m * F.card := by
  classical
  obtain ⟨wu, hwu, rfl⟩ := Finset.mem_image.mp hu
  have hwu' := (Finset.mem_filter.mp hwu).2
  have hsub : G ⊆ (Ubar m).biUnion fun o => G.filter fun w => ratio m w ∈ o := by
    intro w hw
    have hw1 := (unit_iff m w).mp (hG w hw)
    refine Finset.mem_biUnion.mpr ⟨orbit m (ratio m w), ?_, Finset.mem_filter.mpr ⟨hw, ?_⟩⟩
    · exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩))
    · exact Finset.mem_image.mpr ⟨(1, 0), by simp [unitsO], gmul_one m _⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  unfold uBar
  rw [← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun o ho => ?_
  obtain ⟨ub, hub, rfl⟩ := Finset.mem_image.mp ho
  obtain ⟨wb, hwb, rfl⟩ := Finset.mem_image.mp hub
  have hwb' := (Finset.mem_filter.mp hwb).2
  refine fibre_card_le m hwu' hwb' _ _ ?_ ?_
  · intro w hw
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hw
    exact ⟨(unit_iff m w).mp (hG w h1), h2⟩
  · intro w h1 h2
    exact hF w ((unit_iff m w).mpr h1) h2

end Ratio

/-! ## Representations of a prime as a sum of two squares -/

theorem gauss_norm_one {c : EisInt} (h : c.norm = 1) :
    c = ⟨1, 0⟩ ∨ c = ⟨-1, 0⟩ ∨ c = ⟨0, 1⟩ ∨ c = ⟨0, -1⟩ ∨ c = ⟨1, 1⟩ ∨ c = ⟨-1, -1⟩ := by
  have := EisInt.eq_of_norm_eq_one h
  obtain ⟨a, b⟩ := c
  simp only at this
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- A prime `q` has at most `12` representations `q = a² + b²`. -/
theorem exists_reps_finset {q : ℕ} (hq : q.Prime) : ∃ R : Finset (ℤ × ℤ), R.card ≤ 12 ∧
    ∀ z : ℤ × ℤ, z ∈ R ↔ z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = (q : ℤ) := by
  classical
  by_cases hex : ∃ z : ℤ × ℤ, z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = (q : ℤ)
  · obtain ⟨z0, hz0⟩ := hex
    set ϖ : EisInt := ⟨z0.1, z0.2⟩ with hϖ
    have hN : ϖ.norm = q := by rw [gint_norm]; exact hz0
    have hNs : (star ϖ).norm = q := by rw [EisInt.norm_conj]; exact hN
    set U6 : Finset EisInt := {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩} with hU6
    have hU6c : U6.card ≤ 6 := Finset.card_le_six
    set T : Finset EisInt := U6.image (fun c => ϖ * c) ∪ U6.image (fun c => star ϖ * c)
      with hT
    have hTc : T.card ≤ 12 := by
      refine (Finset.card_union_le _ _).trans ?_
      have := Finset.card_image_le (s := U6) (f := fun c => ϖ * c)
      have := Finset.card_image_le (s := U6) (f := fun c => star ϖ * c)
      omega
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have key : ∀ {z π : EisInt}, z.norm = q → π.norm = q → π ∣ z →
        z ∈ U6.image (fun c => π * c) := by
      rintro z π hz hπ ⟨c, rfl⟩
      rw [EisInt.norm_mul, hπ] at hz
      have hc : c.norm = 1 := by
        have : (q : ℤ) * c.norm = q * 1 := by rw [hz, mul_one]
        exact mul_left_cancel₀ hq0 this
      refine Finset.mem_image.mpr ⟨c, ?_, rfl⟩
      rcases gauss_norm_one hc with h | h | h | h | h | h <;> simp [hU6, h]
    refine ⟨(T.image fun z : EisInt => (z.re, z.im)).filter
      (fun z => z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = (q : ℤ)), ?_, ?_⟩
    · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hTc)
    · intro z
      rw [Finset.mem_filter]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      have hZ : (⟨z.1, z.2⟩ : EisInt).norm = q := by rw [gint_norm]; exact h
      refine Finset.mem_image.mpr ⟨⟨z.1, z.2⟩, ?_, rfl⟩
      rw [hT, Finset.mem_union]
      rcases dvd_or_star_dvd (n := q) hZ hN hq dvd_rfl with hd | hd
      · exact Or.inl (key hZ hN hd)
      · exact Or.inr (key hZ hNs hd)
  · refine ⟨∅, by simp, fun z => ?_⟩
    simp only [Finset.notMem_empty, false_iff]
    exact fun h => hex ⟨z, h⟩

/-! ## The sum of Hecke's theorem over a fibre -/

section Sum

variable (m : ℕ) [NeZero m]

/-- For a prime `q`, the numbers of representations `q = a² + b²` in the classes of a set `F` of
unit classes modulo `m` have sum at most `12`, and sum `0` unless `q ∤ m` and some representation
lies in a class of `F`. -/
theorem sum_reps_le (F : Finset (ZMod m × ZMod m)) (hF : ∀ w ∈ F, IsUnit (w.1 ^ 2 - w.1 * w.2 + w.2 ^ 2))
    {q : ℕ} (hq : q.Prime) :
    (∑ w ∈ F, ({z : ℤ × ℤ | z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = (q : ℤ) ∧
        ((z.1 : ZMod m), (z.2 : ZMod m)) = w}.ncard : ℝ)) ≤ 12 ∧
    ((∑ w ∈ F, ({z : ℤ × ℤ | z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = (q : ℤ) ∧
        ((z.1 : ZMod m), (z.2 : ZMod m)) = w}.ncard : ℝ)) ≠ 0 →
      ¬ q ∣ m ∧ ∃ a b : ℤ, a ^ 2 - a * b + b ^ 2 = q ∧ ((a : ZMod m), (b : ZMod m)) ∈ F) := by
  classical
  obtain ⟨R, hR8, hR⟩ := exists_reps_finset hq
  have e : ∀ w : ZMod m × ZMod m, {z : ℤ × ℤ | z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = (q : ℤ) ∧
      ((z.1 : ZMod m), (z.2 : ZMod m)) = w}.ncard
      = (R.filter fun z => ((z.1 : ZMod m), (z.2 : ZMod m)) = w).card := by
    intro w
    rw [← Set.ncard_coe_finset]
    congr 1
    ext z
    simp [hR]
  constructor
  · have h1 : ∑ w ∈ F, (R.filter fun z => ((z.1 : ZMod m), (z.2 : ZMod m)) = w).card ≤ R.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun z : ℤ × ℤ => ((z.1 : ZMod m), (z.2 : ZMod m)))
        (s := R) (t := univ) (fun _ _ => Finset.mem_univ _)]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h2 : (∑ w ∈ F, ({z : ℤ × ℤ | z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = (q : ℤ) ∧
        ((z.1 : ZMod m), (z.2 : ZMod m)) = w}.ncard : ℝ))
        = ((∑ w ∈ F, (R.filter fun z => ((z.1 : ZMod m), (z.2 : ZMod m)) = w).card : ℕ) : ℝ) := by
      push_cast
      exact Finset.sum_congr rfl fun w _ => by rw [e w]
    rw [h2]
    exact_mod_cast h1.trans hR8
  · intro hne
    obtain ⟨w, hw, hw0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hw0' : (R.filter fun z => ((z.1 : ZMod m), (z.2 : ZMod m)) = w).card ≠ 0 := by
      rw [← e w]; exact_mod_cast hw0
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hw0')
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
    have hzq := (hR z).mp hz1
    refine ⟨?_, z.1, z.2, hzq, hz2 ▸ hw⟩
    have hu := hF w hw
    rw [← hz2] at hu
    have hu' : IsUnit ((q : ℕ) : ZMod m) := by
      have : ((z.1 : ZMod m)) ^ 2 - ((z.1 : ZMod m)) * (z.2 : ZMod m) + (z.2 : ZMod m) ^ 2 = ((q : ℕ) : ZMod m) := by
        have := congrArg (fun t : ℤ => (t : ZMod m)) hzq
        push_cast at this
        exact this
      rwa [← this]
    have hcop := (ZMod.isUnit_iff_coprime q m).mp hu'
    intro hdvd
    have := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd
    exact hq.ne_one this

/-- **Step 2 of the chain of Theorem `ds:thm:LG`(b)**: for `u ∈ U_m` and any set `S` of numbers
that contains the split primes `q ∤ m` with a prime `ϖ ∣ q` such that `g(ϖ) = u 𝒪^×`,
`∑_{q ∈ S, q ≤ x} 1/q ≥ (1/(2u_m)) log log x - C`, from Hecke's theorem. -/
theorem splitMertens_of_hecke (hH : Eis.Classical.HeckeMertensRayClasses) {u : ZMod m × ZMod m}
    (hu : u ∈ Um m) (S : ℕ → Prop) [DecidablePred S]
    (hS : ∀ q : ℕ, q.Prime → q % 3 = 1 → ¬ q ∣ m →
      (∃ a b : ℤ, a ^ 2 - a * b + b ^ 2 = q ∧ ratio m ((a : ZMod m), (b : ZMod m)) ∈ orbit m u) → S q) :
    ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
      1 / (2 * (uBar m : ℝ)) * Real.log (Real.log x) - C
        ≤ ∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter S, 1 / (q : ℝ) := by
  classical
  set F : Finset (ZMod m × ZMod m) :=
    univ.filter fun w => IsUnit (w.1 ^ 2 - w.1 * w.2 + w.2 ^ 2) ∧ ratio m w ∈ orbit m u with hFdef
  have hFu : ∀ w ∈ F, IsUnit (w.1 ^ 2 - w.1 * w.2 + w.2 ^ 2) := fun w hw => (Finset.mem_filter.mp hw).2.1
  have hC : ∀ w : ZMod m × ZMod m, ∃ C : ℝ, IsUnit (w.1 ^ 2 - w.1 * w.2 + w.2 ^ 2) → ∀ x : ℝ, 3 ≤ x →
      6 / (((Finset.univ : Finset (ZMod m × ZMod m)).filter
          fun z => IsUnit (z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2)).card : ℝ) * Real.log (Real.log x) - C
        ≤ ∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun q => q.Prime ∧ q % 3 = 1),
          ({z : ℤ × ℤ | z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = (q : ℤ) ∧
              ((z.1 : ZMod m), (z.2 : ZMod m)) = w}.ncard : ℝ) / q := by
    intro w
    by_cases hw : IsUnit (w.1 ^ 2 - w.1 * w.2 + w.2 ^ 2)
    · obtain ⟨C, hC⟩ := hH m w hw
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose C hC using hC
  set G : Finset (ZMod m × ZMod m) :=
    (Finset.univ : Finset (ZMod m × ZMod m)).filter fun z => IsUnit (z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2) with hG
  have hcard : G.card ≤ uBar m * F.card :=
    card_units_le m hu G F (fun w hw => (Finset.mem_filter.mp hw).2)
      (fun w h1 h2 => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
  have hGpos : 0 < G.card :=
    Finset.card_pos.mpr ⟨(1, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have hub : 0 < uBar m := by
    rcases Nat.eq_zero_or_pos (uBar m) with h0 | h0
    · rw [h0, zero_mul] at hcard; omega
    · exact h0
  refine ⟨(∑ w ∈ F, C w) / 12, fun x hx => ?_⟩
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog1
  set Q := (Finset.range (⌊x⌋₊ + 1)).filter (fun q => q.Prime ∧ q % 3 = 1) with hQ
  -- sum of Hecke's bounds over the fibre
  have h1 : ∑ w ∈ F, (6 / (G.card : ℝ) * Real.log (Real.log x) - C w)
      ≤ ∑ w ∈ F, ∑ q ∈ Q, ({z : ℤ × ℤ | z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = (q : ℤ) ∧
              ((z.1 : ZMod m), (z.2 : ZMod m)) = w}.ncard : ℝ) / q :=
    Finset.sum_le_sum fun w hw => hC w (hFu w hw) x hx
  rw [Finset.sum_comm] at h1
  have h2 : ∑ q ∈ Q, ∑ w ∈ F, ({z : ℤ × ℤ | z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = (q : ℤ) ∧
              ((z.1 : ZMod m), (z.2 : ZMod m)) = w}.ncard : ℝ) / q
      ≤ ∑ q ∈ Q, if S q then 12 / (q : ℝ) else 0 := by
    refine Finset.sum_le_sum fun q hqQ => ?_
    obtain ⟨-, hqp, hq4⟩ := Finset.mem_filter.mp hqQ
    obtain ⟨hle, hne⟩ := sum_reps_le m F hFu hqp
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
    rw [← Finset.sum_div]
    split_ifs with hSq
    · exact div_le_div_of_nonneg_right hle hq0.le
    · have h0 : (∑ w ∈ F, ({z : ℤ × ℤ | z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = (q : ℤ) ∧
          ((z.1 : ZMod m), (z.2 : ZMod m)) = w}.ncard : ℝ)) = 0 := by
        by_contra hcon
        obtain ⟨hqm, a, b, hab, habF⟩ := hne hcon
        exact hSq (hS q hqp hq4 hqm ⟨a, b, hab, (Finset.mem_filter.mp habF).2.2⟩)
      rw [h0, zero_div]
  have h3 : (∑ q ∈ Q, if S q then 12 / (q : ℝ) else 0)
      ≤ 12 * ∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter S, 1 / (q : ℝ) := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    have : ∑ q ∈ Q.filter S, 12 / (q : ℝ)
        ≤ ∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter S, 12 / (q : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => by positivity
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq1).1, hq2⟩
    refine this.trans (le_of_eq (Finset.sum_congr rfl fun q _ => by ring))
  have h4 : ∑ w ∈ F, (6 / (G.card : ℝ) * Real.log (Real.log x) - C w)
      = (F.card : ℝ) * (6 / (G.card : ℝ) * Real.log (Real.log x)) - ∑ w ∈ F, C w := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hG0 : (0 : ℝ) < G.card := by exact_mod_cast hGpos
  have hu0 : (0 : ℝ) < uBar m := by exact_mod_cast hub
  have hcard' : (G.card : ℝ) ≤ uBar m * F.card := by exact_mod_cast hcard
  have h5 : 1 / (2 * (uBar m : ℝ)) ≤ (F.card : ℝ) * (6 / (G.card : ℝ)) / 12 := by
    have e : (F.card : ℝ) * (6 / (G.card : ℝ)) / 12
        = ((uBar m : ℝ) * F.card / G.card) * (1 / (2 * (uBar m : ℝ))) := by
      field_simp
      ring
    rw [e]
    have : 1 ≤ (uBar m : ℝ) * F.card / G.card := (one_le_div hG0).mpr hcard'
    have h0 : (0 : ℝ) ≤ 1 / (2 * (uBar m : ℝ)) := by positivity
    nlinarith
  have h6 := mul_le_mul_of_nonneg_right h5 hL0
  have hall := (h1.trans h2).trans h3
  rw [h4] at hall
  linarith

end Sum

end ArithmeticRigidity.PartII.Eis.LocalGlobal
