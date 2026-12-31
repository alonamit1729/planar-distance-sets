/-
The incidence bound of Guth and Katz in the form that Section 22.2 of Price's manuscript
(Hexagon 2612.03581v1) uses, derived from its usual form.

The manuscript quotes the bound as equation (2.1): for `n` points of the plane, the number
of direct motions `g` with `k_g ≥ k` is `O(n³/k²)`, and so
`∑_{l ≤ k_g ≤ h} k_g² ≪ n³ log(2h/l)`. Here `k_g` is the number of points of the set that
`g` maps into the set (`matchSet` in `SmallMatches.lean`).

* `RichMotionTail Q C` is the first statement for a finite set `Q` of complex numbers and
  a constant `C`: for every real `r ≥ 2`, at most `C |Q|³ / r²` motions `z ↦ u z + t` with
  `|u| = 1` map at least `r` points of `Q` into `Q`. Guth and Katz proved that one constant
  `C` serves every finite `Q`. The theorems of this file and of the files that use it keep
  the bound as a hypothesis; `GuthKatzBound.lean` proves it (`guthKatz`), from the Lean
  package `priceEntropy24` of ChatGPT (GPT-6.3 Astra).
* `sum_sq_le_of_tail`: a family of numbers in `[l, n]` of which at most `M / r²` are at
  least `r`, for every `r ≥ l`, has sum of squares at most `M (4 + 6 log(n/l))`. The proof
  splits the range into intervals `[2^j l, 2^(j+1) l)`.
* `sum_sq_matchSet_le_of_tail`: for a set `P` in a field `K` with an embedding `ι` into the
  complex numbers, `RichMotionTail (ι P) C` gives
  `∑_g k_g² ≤ C |P|³ (4 + 6 log(|P|/l))` over any set of motions `g` with `|ι u| = 1` and
  `k_g ≥ l ≥ 2`. This is the second statement of (2.1).
* `small_height_cost_of_tail`: the cost of the rotations of small height
  (`small_height_cost` in `SmallMatches.lean`) with the hypothesis in the form
  `RichMotionTail`: at most `(1 + 6 C₁ C (R^0.21 + 1)) ω n³`.
-/
import ArithmeticRigidity.AssertionB.SmallMatches

open Finset
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

/-- **The bound of Guth and Katz for rich motions**, as a property of a finite set `Q` of
complex numbers and a constant `C`: for every real `r ≥ 2`, at most `C |Q|³ / r²` motions
`z ↦ u z + t` with `|u| = 1` map at least `r` points of `Q` into `Q`. -/
def RichMotionTail (Q : Finset ℂ) (C : ℝ) : Prop :=
  ∀ (S : Finset (ℂ × ℂ)) (r : ℝ), 2 ≤ r →
    (∀ m ∈ S, ‖m.1‖ = 1 ∧ r ≤ (#(matchSet Q m.1 m.2) : ℝ)) →
      (#S : ℝ) ≤ C * (#Q : ℝ) ^ 3 / r ^ 2

section Summation

variable {α : Type*}

/-- Summation over the intervals `[2^j l, 2^(j+1) l)`: if at most `M / r²` members of any
subfamily are at least `r`, for every `r ≥ l`, then the squares of the members in
`[l, 2^J l)` add up to at most `4 M J`. -/
theorem sum_sq_le_of_tail_dyadic (k : α → ℝ) {l M : ℝ} (hl : 0 < l) :
    ∀ (J : ℕ) (G : Finset α),
      (∀ S ⊆ G, ∀ r, l ≤ r → (∀ g ∈ S, r ≤ k g) → (#S : ℝ) ≤ M / r ^ 2) →
      (∀ g ∈ G, l ≤ k g ∧ k g < 2 ^ J * l) →
      ∑ g ∈ G, k g ^ 2 ≤ 4 * M * J
  | 0, G, _, hk => by
      have hG : G = ∅ := by
        refine eq_empty_of_forall_notMem fun g hg => ?_
        have h := hk g hg
        rw [pow_zero, one_mul] at h
        exact absurd h.2 (not_lt.2 h.1)
      rw [hG]; simp
  | J + 1, G, htail, hk => by
      classical
      set r₀ : ℝ := 2 ^ J * l with hr₀
      have hr₀l : l ≤ r₀ := by
        have h1 : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ (by norm_num)
        calc l = 1 * l := (one_mul l).symm
          _ ≤ 2 ^ J * l := mul_le_mul_of_nonneg_right h1 hl.le
      have hr₀pos : 0 < r₀ := lt_of_lt_of_le hl hr₀l
      have hlo : ∑ g ∈ G.filter (fun g => k g < r₀), k g ^ 2 ≤ 4 * M * J := by
        refine sum_sq_le_of_tail_dyadic k hl J _ ?_ ?_
        · intro S hS r hr hSr
          exact htail S (hS.trans (filter_subset _ _)) r hr hSr
        · intro g hg
          exact ⟨(hk g (mem_of_mem_filter g hg)).1, (mem_filter.1 hg).2⟩
      have hhi : ∑ g ∈ G.filter (fun g => ¬ k g < r₀), k g ^ 2 ≤ 4 * M := by
        have hcard := htail (G.filter (fun g => ¬ k g < r₀)) (filter_subset _ _) r₀ hr₀l
          (fun g hg => not_lt.1 (mem_filter.1 hg).2)
        have hterm : ∀ g ∈ G.filter (fun g => ¬ k g < r₀), k g ^ 2 ≤ 4 * r₀ ^ 2 := by
          intro g hg
          have h := hk g (mem_of_mem_filter g hg)
          have h0 : 0 ≤ k g := hl.le.trans h.1
          have h2 : k g ≤ 2 * r₀ := by
            have : (2 : ℝ) ^ (J + 1) * l = 2 * r₀ := by rw [hr₀, pow_succ]; ring
            linarith [h.2]
          calc k g ^ 2 ≤ (2 * r₀) ^ 2 := pow_le_pow_left₀ h0 h2 2
            _ = 4 * r₀ ^ 2 := by ring
        calc ∑ g ∈ G.filter (fun g => ¬ k g < r₀), k g ^ 2
            ≤ #(G.filter (fun g => ¬ k g < r₀)) • (4 * r₀ ^ 2) := sum_le_card_nsmul _ _ _ hterm
          _ = (#(G.filter (fun g => ¬ k g < r₀)) : ℝ) * (4 * r₀ ^ 2) := by rw [nsmul_eq_mul]
          _ ≤ M / r₀ ^ 2 * (4 * r₀ ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 4 * M := by field_simp
      calc ∑ g ∈ G, k g ^ 2
          = ∑ g ∈ G.filter (fun g => k g < r₀), k g ^ 2 +
              ∑ g ∈ G.filter (fun g => ¬ k g < r₀), k g ^ 2 :=
            (sum_filter_add_sum_filter_not G _ _).symm
        _ ≤ 4 * M * J + 4 * M := add_le_add hlo hhi
        _ = 4 * M * ((J + 1 : ℕ) : ℝ) := by push_cast; ring

/-- **From the tail to the sum of squares.** A family of numbers in `[l, n]` of which at
most `M / r²` are at least `r`, for every `r ≥ l`, has sum of squares at most
`M (4 + 6 log(n/l))`. -/
theorem sum_sq_le_of_tail (k : α → ℝ) {l n M : ℝ} (hl : 0 < l) (hM : 0 ≤ M) (G : Finset α)
    (htail : ∀ S ⊆ G, ∀ r, l ≤ r → (∀ g ∈ S, r ≤ k g) → (#S : ℝ) ≤ M / r ^ 2)
    (hk : ∀ g ∈ G, l ≤ k g ∧ k g ≤ n) (hln : l ≤ n) :
    ∑ g ∈ G, k g ^ 2 ≤ M * (4 + 6 * Real.log (n / l)) := by
  have hx1 : 1 ≤ n / l := (one_le_div hl).2 hln
  have hx0 : 0 < n / l := lt_of_lt_of_le one_pos hx1
  have hlog0 : 0 ≤ Real.logb 2 (n / l) := Real.logb_nonneg one_lt_two hx1
  set J : ℕ := ⌊Real.logb 2 (n / l)⌋₊ + 1 with hJ
  have hJgt : Real.logb 2 (n / l) < J := by
    rw [hJ]; push_cast; exact Nat.lt_floor_add_one _
  have hJle : (J : ℝ) ≤ Real.logb 2 (n / l) + 1 := by
    rw [hJ]; push_cast; linarith [Nat.floor_le hlog0]
  have hpow : n / l < 2 ^ J := by
    have h1 : (2 : ℝ) ^ Real.logb 2 (n / l) = n / l :=
      Real.rpow_logb two_pos (by norm_num) hx0
    have h2 : (2 : ℝ) ^ Real.logb 2 (n / l) < (2 : ℝ) ^ (J : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two hJgt
    rw [h1, Real.rpow_natCast] at h2
    exact h2
  have hn : n < 2 ^ J * l := (div_lt_iff₀ hl).1 hpow
  have hmain := sum_sq_le_of_tail_dyadic k hl J G htail
    (fun g hg => ⟨(hk g hg).1, lt_of_le_of_lt (hk g hg).2 hn⟩)
  have hlogb : Real.logb 2 (n / l) ≤ 3 / 2 * Real.log (n / l) := by
    have hlog : 0 ≤ Real.log (n / l) := Real.log_nonneg hx1
    have h2 : (2 : ℝ) / 3 < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  calc ∑ g ∈ G, k g ^ 2 ≤ 4 * M * J := hmain
    _ ≤ 4 * M * (Real.logb 2 (n / l) + 1) := mul_le_mul_of_nonneg_left hJle (by positivity)
    _ ≤ 4 * M * (3 / 2 * Real.log (n / l) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = M * (4 + 6 * Real.log (n / l)) := by ring

end Summation

section Field

variable {K : Type*} [Field K] [DecidableEq K]

/-- The point matches of a motion do not change under an embedding of the field. -/
theorem card_matchSet_image (ι : K →+* ℂ) (P : Finset K) (u t : K) :
    #(matchSet (P.image ι) (ι u) (ι t)) = #(matchSet P u t) := by
  have hinj : Function.Injective ι := ι.injective
  have h : matchSet (P.image ι) (ι u) (ι t) = (matchSet P u t).image ι := by
    ext w
    simp only [matchSet, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, y, hy, hyz⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      have : y = u * z + t := hinj (by rw [hyz, map_add, map_mul])
      rwa [← this]
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, u * z + t, hz', by rw [map_add, map_mul]⟩
  rw [h, card_image_of_injective _ hinj]

/-- **The second statement of (2.1) from the first.** Let `ι` embed `K` into the complex
numbers and let the bound of Guth and Katz hold for `ι P` with the constant `C`. Then over
any set of motions `g = (u, t)` with `|ι u| = 1` and `k_g ≥ l ≥ 2`,
`∑_g k_g² ≤ C |P|³ (4 + 6 log(|P|/l))`. -/
theorem sum_sq_matchSet_le_of_tail (ι : K →+* ℂ) {P : Finset K} {C l : ℝ} (hC : 0 ≤ C)
    (hGK : RichMotionTail (P.image ι) C) (hl : 2 ≤ l) (hln : l ≤ #P) (G : Finset (K × K))
    (hG : ∀ g ∈ G, ‖ι g.1‖ = 1 ∧ l ≤ (#(matchSet P g.1 g.2) : ℝ)) :
    ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) ^ 2 ≤
      C * (#P : ℝ) ^ 3 * (4 + 6 * Real.log (#P / l)) := by
  have hinj : Function.Injective ι := ι.injective
  have hcardP : #(P.image ι) = #P := card_image_of_injective _ hinj
  refine sum_sq_le_of_tail (fun g : K × K => (#(matchSet P g.1 g.2) : ℝ))
    (by linarith) (by positivity) G ?_ ?_ hln
  · intro S hS r hr hSr
    have hmap : Function.Injective (Prod.map ι ι) := hinj.prodMap hinj
    have h := hGK (S.image (Prod.map ι ι)) r (hl.trans hr) (by
      intro m hm
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hm
      refine ⟨(hG g (hS hg)).1, ?_⟩
      simp only [Prod.map_fst, Prod.map_snd]
      rw [card_matchSet_image]
      exact hSr g hg)
    rw [card_image_of_injective _ hmap, hcardP] at h
    exact h
  · intro g hg
    exact ⟨(hG g hg).2, by exact_mod_cast card_filter_le _ _⟩

end Field

section NumberField

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

/-- **The rotations of small height, on the theorem of Guth and Katz.** The statement of
`small_height_cost`, with the bound for `∑ k_g²` replaced by the bound of Guth and Katz for
the set `ι P`, where `ι` is an embedding of `K` into the complex numbers and the ratios in
`Us` are rotations: `|ι u| = 1`. The set must have at least `2 e^{R^0.21}` points. -/
theorem small_height_cost_of_tail (ι : K →+* ℂ) {P : Finset K} {pass : Finset (K × K)}
    {Us : Finset K} {ω C₁ C₀ ε₂ R C : ℝ} (hR : 1 ≤ R) (hC₁ : 0 ≤ C₁) (hω : 0 ≤ ω)
    (hC : 0 ≤ C)
    (hsmall : 7 * (finrank ℚ K : ℝ) ^ 2 * (R ^ (0.2 : ℝ) + 1) + C₀ * Real.log R ≤
      0.9 * R ^ (0.21 : ℝ))
    (hpass : PassBound P pass ω C₁ (R ^ C₀) 0.95 (Real.exp (-R ^ (0.32 : ℝ))) ε₂)
    (hUs : ∀ u ∈ Us, rotHeight K u ≤ R ^ (0.2 : ℝ))
    (hrot : ∀ u ∈ Us, ‖ι u‖ = 1)
    (hn : 2 * Real.exp (R ^ (0.21 : ℝ)) ≤ #P)
    (hGK : RichMotionTail (P.image ι) C) :
    ∑ u ∈ Us, (#((ratioPairs P u).filter (fun c => c.1 ∈ pass)) : ℝ) ≤
      (1 + C₁ * (6 * C) * (R ^ (0.21 : ℝ) + 1)) * (ω * (#P : ℝ) ^ 3) := by
  set ρ : ℝ := R ^ (0.21 : ℝ) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (le_trans zero_le_one hR) _
  have hn0 : (0 : ℝ) < #P := lt_of_lt_of_le (by positivity) hn
  have he : Real.exp ρ * Real.exp (-ρ) = 1 := by rw [← Real.exp_add]; simp
  have hl2 : 2 ≤ (#P : ℝ) * Real.exp (-ρ) := by
    calc (2 : ℝ) = 2 * Real.exp ρ * Real.exp (-ρ) := by rw [mul_assoc, he, mul_one]
      _ ≤ #P * Real.exp (-ρ) := mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
  have hln : (#P : ℝ) * Real.exp (-ρ) ≤ #P := by
    calc (#P : ℝ) * Real.exp (-ρ) ≤ #P * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by linarith)) hn0.le
      _ = #P := mul_one _
  have hlog : Real.log ((#P : ℝ) / (#P * Real.exp (-ρ))) = ρ := by
    have : (#P : ℝ) / (#P * Real.exp (-ρ)) = Real.exp ρ := by
      rw [Real.exp_neg]; field_simp
    rw [this, Real.log_exp]
  refine small_height_cost hR hC₁ hω hsmall hpass hUs ?_
  intro G hG
  have h := sum_sq_matchSet_le_of_tail ι hC hGK hl2 hln G
    (fun g hg => ⟨hrot g.1 (hG g hg).1, (hG g hg).2⟩)
  rw [hlog] at h
  calc ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) ^ 2
      ≤ C * (#P : ℝ) ^ 3 * (4 + 6 * ρ) := h
    _ ≤ 6 * C * (#P : ℝ) ^ 3 * (ρ + 1) := by
        have : 0 ≤ C * (#P : ℝ) ^ 3 := by positivity
        nlinarith

end NumberField

end ArithmeticRigidity.AssertionB
