/-
The incidence step of Section 2.4 of Price's manuscript (Hexagon 2612.03581v1): the point-line
theorem of Section 2.1 with the plane bound given by the target points, solved for the motions
with many matches in one part, and summed over dyadic ranges.

"Use the proof of (2.2) on each part of size `M`, now with plane bound `n min(α_i, β_j)`. This
follows by fixing either the source or the target point in the skew-line observation. In a dyadic
range of counts at this part starting at `h ≥ K₀^{1/2}/(2b)`, the sum of squares is
`O(M^{3/2} + n min(α_i, β_j)M/h + hM)`. For large `K₀` this follows by solving the incidence
estimate as before." (Section 2.4; the skew-line observation is that of Section 2.1: "For fixed
`x` two lines with different `x′` are skew, since they have different direction and cannot meet
at a given `s`. Thus a plane contains at most `n` of the lines.")

The lines and the incidence theorem come from the Lean package of Assertion A (see
`PointLineBound.lean`): `PriceEntropy.matchLine`, the line of a match,
`PriceEntropy.matchLine_plane`, the skew-line observation with the source fixed,
`PriceEntropy.SpatialBound` with `PriceEntropy.exists_spatial_bound`, the point-line theorem of
Guth and Katz in the form of Sharir and Solomon, and `PriceEntropy.motionPoint`, the point of a
rotation. This file adds the target version of the skew-line observation (the reflection
`s ↦ −s` exchanges the line of `(x, y)` and the line of `(y, x)`), and the two computations.

* `matchLine_plane_target`, `planeCap_targets`: a plane contains at most one line of matches with a
  given target, so at most as many lines of a set `E` of pairs as `E` has targets.
* `through_pairs`: the rotation `g` lies on the lines of exactly its matches in `E`.
* `le_of_incidence`: solving `r x ≤ C(x^{1/2}A + x^{2/3}B + x + D)` for `r ≥ 2C`.
* `card_rich_rotations_le`: at most `36C²M^{3/2}/r² + 216C³MT/r³ + 6CM/r` rotations have at
  least `r ≥ 2C` matches in a set of `M` pairs with `T` targets.
* `sum_sq_le_of_tail3`: the dyadic summation of such a tail.
* `sum_sq_part_le`: **the sum of squares at one part**,
  `∑_g c_g² ≤ 144C²M^{3/2}(log₂(H/h₀) + 1) + 1728C³MT/h₀ + 48CMH` over rotations whose counts lie
  in `[h₀, H]`, `h₀ ≥ 2C`.
-/
import ArithmeticRigidity.AssertionB.PointLineBound
import ArithmeticRigidity.AssertionB.RichMotions

open Finset PriceEntropy

namespace ArithmeticRigidity.AssertionB

/-! ### The plane bound by the targets -/

section Planes

/-- The reflection `(w, s) ↦ (w, −s)` of `ℂ × ℝ`. -/
noncomputable def heightFlip : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ) :=
  LinearMap.prodMap LinearMap.id (-LinearMap.id)

theorem heightFlip_apply (v : ℂ × ℝ) : heightFlip v = (v.1, -v.2) := rfl

theorem heightFlip_heightFlip (v : ℂ × ℝ) : heightFlip (heightFlip v) = v := by
  simp [heightFlip_apply]

/-- **The skew-line observation with the target fixed**: a real affine plane contains at most one
line of matches with a given target point. -/
theorem matchLine_plane_target {L : (ℂ × ℝ) →ₗ[ℝ] ℝ} (hL : L ≠ 0) {c : ℝ} {x y z : ℂ}
    (h : ∀ s : ℝ, L ((matchLine y x).1 + (s : ℂ) * (matchLine y x).2, s) = c)
    (h' : ∀ s : ℝ, L ((matchLine z x).1 + (s : ℂ) * (matchLine z x).2, s) = c) : y = z := by
  have hL' : L.comp heightFlip ≠ 0 := by
    intro h0
    apply hL
    refine LinearMap.ext fun v => ?_
    have := LinearMap.congr_fun h0 (heightFlip v)
    rwa [LinearMap.comp_apply, heightFlip_heightFlip, LinearMap.zero_apply] at this
  have key : ∀ w : ℂ, (∀ s : ℝ, L ((matchLine w x).1 + (s : ℂ) * (matchLine w x).2, s) = c) →
      ∀ s : ℝ, (L.comp heightFlip) ((matchLine x w).1 + (s : ℂ) * (matchLine x w).2, s) = c := by
    intro w hw s
    have e : heightFlip ((matchLine x w).1 + (s : ℂ) * (matchLine x w).2, s) =
        ((matchLine w x).1 + ((-s : ℝ) : ℂ) * (matchLine w x).2, -s) := by
      rw [heightFlip_apply]
      simp only [matchLine, Prod.mk.injEq, and_true]
      push_cast
      ring
    rw [LinearMap.comp_apply, e]
    exact hw (-s)
  exact matchLine_plane hL' (key y h) (key z h')

/-- The line of a match determines the match. -/
theorem matchLine_pair_injective : Function.Injective fun a : ℂ × ℂ => matchLine a.1 a.2 := by
  intro a b h
  have := matchLine_inj h
  exact Prod.ext (congrArg Prod.fst this) (congrArg Prod.snd this)

/-- **The plane bound by the targets**: at most as many lines of a finite set `E` of pairs lie in
a plane as `E` has targets. -/
theorem planeCap_targets (E : Finset (ℂ × ℂ)) :
    PlaneCap (E.image fun a => matchLine a.1 a.2) #(E.image Prod.snd) := by
  intro φ hφ c J hJ hj
  set B := E.filter fun a => matchLine a.1 a.2 ∈ J with hB_def
  have hsub : J ⊆ B.image fun a => matchLine a.1 a.2 := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (hJ hp)
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hp⟩, rfl⟩
  have hi : Set.InjOn Prod.snd (B : Set (ℂ × ℂ)) := by
    rintro ⟨x, y⟩ hy ⟨x', w⟩ hw (hx : y = w)
    subst hx
    have hy' : matchLine x y ∈ J := (mem_filter.mp hy).2
    have hw' : matchLine x' y ∈ J := (mem_filter.mp hw).2
    exact Prod.ext (matchLine_plane_target hφ (hj _ hy') (hj _ hw')) rfl
  have hB : #B ≤ #(E.image Prod.snd) := by
    rw [← card_image_of_injOn hi]
    exact card_le_card (image_subset_image (filter_subset _ _))
  exact Nat.cast_le.mpr ((card_le_card hsub).trans (card_image_le.trans hB))

/-- The rotation `z ↦ uz + t` lies on the lines of exactly its matches in `E`. -/
theorem through_pairs (E : Finset (ℂ × ℂ)) {u t : ℂ} (hu : ‖u‖ = 1) (hu1 : u ≠ 1) :
    through (E.image fun a => matchLine a.1 a.2) (motionPoint u t) =
      #(E.filter fun a => u * a.1 + t = a.2) := by
  rw [through, filter_image, card_image_of_injective _ matchLine_pair_injective]
  congr 1
  refine filter_congr fun a _ => ?_
  simp only [matchLine]
  exact motionPoint_incidence hu hu1

end Planes

/-! ### Solving the incidence bound -/

section Solve

/-- **Solving the incidence bound.** If `r x ≤ C (x^{1/2} A + x^{2/3} B + x + D)` with
`r ≥ 2C > 0`, then `x ≤ (6CA/r)² + (6CB/r)³ + 6CD/r`. -/
theorem le_of_incidence {C r x A B D : ℝ} (hC : 0 < C) (hr : 2 * C ≤ r) (hx : 0 ≤ x)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h : r * x ≤ C * (x ^ (1 / 2 : ℝ) * A + x ^ (2 / 3 : ℝ) * B + x + D)) :
    x ≤ (6 * C * A / r) ^ 2 + (6 * C * B / r) ^ 3 + 6 * C * D / r := by
  have hr0 : 0 < r := by linarith
  have t1 : 0 ≤ (6 * C * A / r) ^ 2 := sq_nonneg _
  have t2 : 0 ≤ (6 * C * B / r) ^ 3 := by positivity
  have t3 : 0 ≤ 6 * C * D / r := by positivity
  rcases hx.eq_or_lt with hx0 | hx0
  · rw [← hx0]
    positivity
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = x ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨p, hp_def⟩ : ∃ p : ℝ, p = x ^ (2 / 3 : ℝ) := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = x ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hs_def]; exact Real.rpow_pos_of_pos hx0 _
  have hp : 0 < p := by rw [hp_def]; exact Real.rpow_pos_of_pos hx0 _
  have hq : 0 < q := by rw [hq_def]; exact Real.rpow_pos_of_pos hx0 _
  have e1 : x = s * s := by rw [hs_def, ← Real.rpow_add hx0]; norm_num
  have e2 : x = p * q := by rw [hp_def, hq_def, ← Real.rpow_add hx0]; norm_num
  have e3 : x = q ^ 3 := by
    rw [hq_def, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  rw [← hs_def, ← hp_def] at h
  have hCx : 2 * C * x ≤ r * x := mul_le_mul_of_nonneg_right hr hx
  have h2 : r * x / 2 ≤ C * (s * A) + C * (p * B) + C * D := by nlinarith
  by_cases c1 : r * x / 6 ≤ C * (s * A)
  · have hsA : s * r ≤ 6 * C * A := by
      rw [e1] at c1
      by_contra hcon
      push Not at hcon
      nlinarith
    have hs' : s ≤ 6 * C * A / r := by rw [le_div_iff₀ hr0]; linarith
    have : x ≤ (6 * C * A / r) ^ 2 := by
      rw [e1, ← sq]
      exact pow_le_pow_left₀ hs.le hs' 2
    linarith
  by_cases c2 : r * x / 6 ≤ C * (p * B)
  · have hqB : q * r ≤ 6 * C * B := by
      rw [e2] at c2
      by_contra hcon
      push Not at hcon
      nlinarith
    have hq' : q ≤ 6 * C * B / r := by rw [le_div_iff₀ hr0]; linarith
    have : x ≤ (6 * C * B / r) ^ 3 := by
      rw [e3]
      exact pow_le_pow_left₀ hq.le hq' 3
    linarith
  have c3 : r * x / 6 ≤ C * D := by
    push Not at c1 c2
    linarith
  have : x ≤ 6 * C * D / r := by
    rw [le_div_iff₀ hr0]
    linarith
  linarith

/-- The three terms of `le_of_incidence` for the point-line bound. -/
theorem incidence_terms {C r M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) :
    (6 * C * M ^ (3 / 4 : ℝ) / r) ^ 2 + (6 * C * (M ^ (1 / 3 : ℝ) * T ^ (1 / 3 : ℝ)) / r) ^ 3 +
        6 * C * M / r =
      36 * C ^ 2 * M ^ (3 / 2 : ℝ) / r ^ 2 + 216 * C ^ 3 * M * T / r ^ 3 + 6 * C * M / r := by
  have e1 : (M ^ (3 / 4 : ℝ)) ^ 2 = M ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM]; norm_num
  have e2 : (M ^ (1 / 3 : ℝ)) ^ 3 = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM]; norm_num
  have e3 : (T ^ (1 / 3 : ℝ)) ^ 3 = T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT]; norm_num
  have f1 : (6 * C * M ^ (3 / 4 : ℝ) / r) ^ 2 = 36 * C ^ 2 * M ^ (3 / 2 : ℝ) / r ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, e1]; ring
  have f2 : (6 * C * (M ^ (1 / 3 : ℝ) * T ^ (1 / 3 : ℝ)) / r) ^ 3 =
      216 * C ^ 3 * M * T / r ^ 3 := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, e2, e3]; ring
  rw [f1, f2]

end Solve

/-! ### Rich rotations at one part -/

section Rich

/-- **Rotations rich in a set of pairs**, with the plane bound by the targets: if every motion of a
set `S` of rotations has at least `r ≥ 2C` matches in a finite set `E` of pairs, then
`|S| ≤ 36C²|E|^{3/2}/r² + 216C³|E||T|/r³ + 6C|E|/r`, where `T` is the set of targets of `E` and
`C ≥ 1` the constant of the point-line theorem. -/
theorem card_rich_rotations_le {C : ℝ} (hC : 1 ≤ C) (hSB : SpatialBound C)
    (E S : Finset (ℂ × ℂ)) (hS : ∀ g ∈ S, ‖g.1‖ = 1 ∧ g.1 ≠ 1) {r : ℝ} (hr : 2 * C ≤ r)
    (hrS : ∀ g ∈ S, r ≤ #(E.filter fun a => g.1 * a.1 + g.2 = a.2)) :
    (#S : ℝ) ≤ 36 * C ^ 2 * (#E : ℝ) ^ (3 / 2 : ℝ) / r ^ 2 +
      216 * C ^ 3 * #E * #(E.image Prod.snd) / r ^ 3 + 6 * C * #E / r := by
  have hr0 : 0 < r := by linarith
  rcases S.eq_empty_or_nonempty with hS0 | ⟨g₀, hg₀⟩
  · rw [hS0, card_empty, Nat.cast_zero]
    positivity
  have hT : (1 : ℝ) ≤ #(E.image Prod.snd) := by
    have h1 := hrS g₀ hg₀
    have h0 : 0 < #(E.filter fun a => g₀.1 * a.1 + g₀.2 = a.2) := by
      have : (0 : ℝ) < #(E.filter fun a => g₀.1 * a.1 + g₀.2 = a.2) := by linarith
      exact_mod_cast this
    obtain ⟨a, ha⟩ := card_pos.1 h0
    exact_mod_cast card_pos.2 ⟨a.2, mem_image_of_mem _ (mem_filter.1 ha).1⟩
  set Lines := E.image fun a => matchLine a.1 a.2 with hLines
  set pts := S.image fun g => motionPoint g.1 g.2 with hpts_def
  have hinj : Set.InjOn (fun g : ℂ × ℂ => motionPoint g.1 g.2) S := by
    intro g hg g' hg' he
    have := motionPoint_inj (hS g hg).1 (hS g' hg').1 (hS g hg).2 (hS g' hg').2 he
    exact Prod.ext (congrArg Prod.fst this) (congrArg Prod.snd this)
  have hpts : (#pts : ℝ) ≤ #S := by exact_mod_cast card_image_le
  have hL : #Lines = #E := card_image_of_injective _ matchLine_pair_injective
  have hx := hSB pts Lines #S #(E.image Prod.snd) hpts hT (planeCap_targets E)
  rw [sum_image hinj, hL] at hx
  have hlow : r * #S ≤ ∑ g ∈ S, (through Lines (motionPoint g.1 g.2) : ℝ) := by
    have : ∀ g ∈ S, r ≤ (through Lines (motionPoint g.1 g.2) : ℝ) := by
      intro g hg
      rw [hLines, through_pairs E (hS g hg).1 (hS g hg).2]
      exact hrS g hg
    calc r * #S = ∑ _g ∈ S, r := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum this
  have key := le_of_incidence (A := (#E : ℝ) ^ (3 / 4 : ℝ)) (by linarith : (0 : ℝ) < C) hr
    (Nat.cast_nonneg #S)
    (by positivity : (0 : ℝ) ≤ (#E : ℝ) ^ (1 / 3 : ℝ) * (#(E.image Prod.snd) : ℝ) ^ (1 / 3 : ℝ))
    (Nat.cast_nonneg #E) (by
      refine hlow.trans (hx.trans (le_of_eq ?_))
      ring)
  rw [incidence_terms (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at key
  exact key

end Rich

/-! ### Dyadic summation of a tail with three terms -/

section Dyadic

variable {α : Type*}

/-- Summation over the ranges `[2^s h₀, 2^{s+1} h₀)`: if at most `a/r² + c/r³ + d/r` members of
any subfamily are at least `r`, for every `r ≥ h₀`, then the squares of the members in
`[h₀, 2^J h₀)` add up to at most `4aJ + 8c/h₀ + 4dh₀(2^J − 1)`. -/
theorem sum_sq_le_of_tail3_dyadic (k : α → ℝ) {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hd : 0 ≤ d) :
    ∀ (J : ℕ) (h₀ : ℝ) (G : Finset α), 0 < h₀ →
      (∀ S ⊆ G, ∀ r, h₀ ≤ r → (∀ g ∈ S, r ≤ k g) →
        (#S : ℝ) ≤ a / r ^ 2 + c / r ^ 3 + d / r) →
      (∀ g ∈ G, h₀ ≤ k g ∧ k g < 2 ^ J * h₀) →
      ∑ g ∈ G, k g ^ 2 ≤ 4 * a * J + 8 * c / h₀ + 4 * d * h₀ * (2 ^ J - 1)
  | 0, h₀, G, hh, _, hk => by
      have hG : G = ∅ := by
        refine eq_empty_of_forall_notMem fun g hg => ?_
        have h := hk g hg
        rw [pow_zero, one_mul] at h
        exact absurd h.2 (not_lt.2 h.1)
      rw [hG, sum_empty]
      simp only [Nat.cast_zero, mul_zero, pow_zero, sub_self, zero_add]
      positivity
  | J + 1, h₀, G, hh, htail, hk => by
      classical
      have hlow : ∑ g ∈ G.filter (fun g => k g < 2 * h₀), k g ^ 2 ≤
          4 * a + 4 * c / h₀ + 4 * d * h₀ := by
        have hcard := htail (G.filter (fun g => k g < 2 * h₀)) (filter_subset _ _) h₀ le_rfl
          (fun g hg => (hk g (mem_of_mem_filter g hg)).1)
        have hterm : ∀ g ∈ G.filter (fun g => k g < 2 * h₀), k g ^ 2 ≤ 4 * h₀ ^ 2 := by
          intro g hg
          have h := hk g (mem_of_mem_filter g hg)
          have h2 := (mem_filter.1 hg).2
          have h0 : 0 ≤ k g := hh.le.trans h.1
          calc k g ^ 2 ≤ (2 * h₀) ^ 2 := pow_le_pow_left₀ h0 h2.le 2
            _ = 4 * h₀ ^ 2 := by ring
        calc ∑ g ∈ G.filter (fun g => k g < 2 * h₀), k g ^ 2
            ≤ #(G.filter (fun g => k g < 2 * h₀)) • (4 * h₀ ^ 2) := sum_le_card_nsmul _ _ _ hterm
          _ = (#(G.filter (fun g => k g < 2 * h₀)) : ℝ) * (4 * h₀ ^ 2) := by rw [nsmul_eq_mul]
          _ ≤ (a / h₀ ^ 2 + c / h₀ ^ 3 + d / h₀) * (4 * h₀ ^ 2) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 4 * a + 4 * c / h₀ + 4 * d * h₀ := by field_simp
      have hhigh : ∑ g ∈ G.filter (fun g => ¬ k g < 2 * h₀), k g ^ 2 ≤
          4 * a * J + 8 * c / (2 * h₀) + 4 * d * (2 * h₀) * (2 ^ J - 1) := by
        refine sum_sq_le_of_tail3_dyadic k ha hc hd J (2 * h₀) _ (by linarith) ?_ ?_
        · intro S hS r hr hSr
          exact htail S (hS.trans (filter_subset _ _)) r (by linarith) hSr
        · intro g hg
          have h := hk g (mem_of_mem_filter g hg)
          have h2 := (mem_filter.1 hg).2
          refine ⟨not_lt.1 h2, ?_⟩
          calc k g < 2 ^ (J + 1) * h₀ := h.2
            _ = 2 ^ J * (2 * h₀) := by ring
      calc ∑ g ∈ G, k g ^ 2
          = ∑ g ∈ G.filter (fun g => k g < 2 * h₀), k g ^ 2 +
              ∑ g ∈ G.filter (fun g => ¬ k g < 2 * h₀), k g ^ 2 :=
            (sum_filter_add_sum_filter_not G _ _).symm
        _ ≤ (4 * a + 4 * c / h₀ + 4 * d * h₀) +
              (4 * a * J + 8 * c / (2 * h₀) + 4 * d * (2 * h₀) * (2 ^ J - 1)) :=
            add_le_add hlow hhigh
        _ = 4 * a * ((J + 1 : ℕ) : ℝ) + 8 * c / h₀ + 4 * d * h₀ * (2 ^ (J + 1) - 1) := by
            field_simp
            push_cast
            ring

/-- **The dyadic summation of a tail with three terms.** A family of numbers in `[h₀, H]` of
which at most `a/r² + c/r³ + d/r` are at least `r`, for every `r ≥ h₀`, has sum of squares at
most `4a(log₂(H/h₀) + 1) + 8c/h₀ + 8dH`. -/
theorem sum_sq_le_of_tail3 (k : α → ℝ) {h₀ H a c d : ℝ} (hh : 0 < h₀) (hhH : h₀ ≤ H)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (G : Finset α)
    (htail : ∀ S ⊆ G, ∀ r, h₀ ≤ r → (∀ g ∈ S, r ≤ k g) →
      (#S : ℝ) ≤ a / r ^ 2 + c / r ^ 3 + d / r)
    (hk : ∀ g ∈ G, h₀ ≤ k g ∧ k g ≤ H) :
    ∑ g ∈ G, k g ^ 2 ≤ 4 * a * (Real.logb 2 (H / h₀) + 1) + 8 * c / h₀ + 8 * d * H := by
  have hx1 : 1 ≤ H / h₀ := (one_le_div hh).2 hhH
  have hx0 : 0 < H / h₀ := lt_of_lt_of_le one_pos hx1
  have hlog0 : 0 ≤ Real.logb 2 (H / h₀) := Real.logb_nonneg one_lt_two hx1
  set J : ℕ := ⌊Real.logb 2 (H / h₀)⌋₊ + 1 with hJ
  have hJgt : Real.logb 2 (H / h₀) < J := by
    rw [hJ]; push_cast; exact Nat.lt_floor_add_one _
  have hJle : (J : ℝ) ≤ Real.logb 2 (H / h₀) + 1 := by
    rw [hJ]; push_cast; linarith [Nat.floor_le hlog0]
  have hpow : H / h₀ < 2 ^ J := by
    have h1 : (2 : ℝ) ^ Real.logb 2 (H / h₀) = H / h₀ :=
      Real.rpow_logb two_pos (by norm_num) hx0
    have h2 : (2 : ℝ) ^ Real.logb 2 (H / h₀) < (2 : ℝ) ^ (J : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two hJgt
    rw [h1, Real.rpow_natCast] at h2
    exact h2
  have hpow' : (2 : ℝ) ^ J ≤ 2 * (H / h₀) := by
    have h1 : (2 : ℝ) ^ (⌊Real.logb 2 (H / h₀)⌋₊ : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 (H / h₀) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le hlog0)
    rw [Real.rpow_logb two_pos (by norm_num) hx0, Real.rpow_natCast] at h1
    rw [hJ, pow_succ]
    linarith
  have hn : H < 2 ^ J * h₀ := (div_lt_iff₀ hh).1 hpow
  have hmain := sum_sq_le_of_tail3_dyadic k ha hc hd J h₀ G hh htail
    (fun g hg => ⟨(hk g hg).1, lt_of_le_of_lt (hk g hg).2 hn⟩)
  have e1 : 4 * a * J ≤ 4 * a * (Real.logb 2 (H / h₀) + 1) :=
    mul_le_mul_of_nonneg_left hJle (by positivity)
  have e2 : 4 * d * h₀ * (2 ^ J - 1) ≤ 8 * d * H := by
    have h3 : h₀ * 2 ^ J ≤ 2 * H := by
      have h3' : (2 : ℝ) ^ J ≤ 2 * H / h₀ := by rw [mul_div_assoc]; exact hpow'
      have := (le_div_iff₀ hh).1 h3'
      linarith
    have h4 : 0 ≤ d * h₀ := by positivity
    nlinarith
  linarith

end Dyadic

/-! ### The sum of squares at one part -/

section OnePart

/-- **The sum of squares of the counts at one part** (Section 2.4). Let `E` be a finite set of
`M` pairs with `T` targets, and `G` a finite set of rotations each with between `h₀` and `H`
matches in `E`, where `h₀ ≥ 2C` and `C ≥ 1` is the constant of the point-line theorem. Then the
squares of these counts add up to at most `144C²M^{3/2}(log₂(H/h₀) + 1) + 1728C³MT/h₀ + 48CMH`. -/
theorem sum_sq_part_le {C : ℝ} (hC : 1 ≤ C) (hSB : SpatialBound C) (E G : Finset (ℂ × ℂ))
    (hG : ∀ g ∈ G, ‖g.1‖ = 1 ∧ g.1 ≠ 1) {h₀ H : ℝ} (hh₀ : 2 * C ≤ h₀) (hH : h₀ ≤ H)
    (hk : ∀ g ∈ G, h₀ ≤ #(E.filter fun a => g.1 * a.1 + g.2 = a.2) ∧
      (#(E.filter fun a => g.1 * a.1 + g.2 = a.2) : ℝ) ≤ H) :
    ∑ g ∈ G, (#(E.filter fun a => g.1 * a.1 + g.2 = a.2) : ℝ) ^ 2 ≤
      144 * C ^ 2 * (#E : ℝ) ^ (3 / 2 : ℝ) * (Real.logb 2 (H / h₀) + 1) +
        1728 * C ^ 3 * #E * #(E.image Prod.snd) / h₀ + 48 * C * #E * H := by
  have hh0 : 0 < h₀ := by linarith
  have h := sum_sq_le_of_tail3 (fun g : ℂ × ℂ => (#(E.filter fun a => g.1 * a.1 + g.2 = a.2) : ℝ))
    hh0 hH (a := 36 * C ^ 2 * (#E : ℝ) ^ (3 / 2 : ℝ)) (c := 216 * C ^ 3 * #E * #(E.image Prod.snd))
    (d := 6 * C * #E) (by positivity) (by positivity) (by positivity) G
    (fun S hS r hr hSr => by
      have := card_rich_rotations_le hC hSB E S (fun g hg => hG g (hS hg)) (hh₀.trans hr) hSr
      refine this.trans (le_of_eq ?_)
      ring) hk
  refine h.trans (le_of_eq ?_)
  ring

end OnePart

end ArithmeticRigidity.AssertionB
