/-
Section 11.4 of Price's manuscript (Hexagon 2612.03581v1): the restrictions on the matches of a
motion, their cost, and what they give.

"Count comparisons within the union of `A′ × B′`. The following restrictions together cost
`O(n³LS^{−0.85})`. Use the middle range in both target orders. For fixed rectangle pair and side
pair use the source sides just defined and the original target sides at the source depths. Use
(5.4)–(5.5) with one partial bijection at each motion. For either order and each of its two
matches impose the following conditions.
 • Require `A_g ≤ S^D`, with `A_g` as in §5.2. Restrict matches to repeated incidences at label
   pairs with mass ratio within `S^D`.
 • Require at least `k_gS^{−D}` such matches in the indicated side pair at this motion.
Here `g` denotes the motion of the order in question. The first restriction costs
`O(n³LS^{−D/4} + n³rS^{6D}/K₀)` per side pair by Section 5. For the second count at most
`k_g²S^{−D}` comparisons per motion and use (2.1). [...] The target labels used have mass in
`[S^{−7D}/r, S^{7D}/r]`, giving at most `rS^{7D}` choices per side. Let `v_i(g)` count the
restricted matches at source label `i` divided by `k_g`. The partial bijection and the definition
of `A_g` give `∑_i v_i(g)² ≤ S^{8D}/r` (11.5). Thus the second restriction requires `≥ rS^{−10D}`
different label pairs." (Section 11.4)

Section 5.2 defines `A_g = ∑_{l_g(i,j) ≥ 2} l_g(i,j)²/(k_g² √(μ_iν_j))` and proves
`∑_g k_g² A_g ≪ Bn³L` (5.4) ((5.4) and (5.5) are `sum_lopsided_rep_le`, `LopsidedMatches.lean`).

THIS FILE (Claude). A source side `X` with labels `ℓ`, a target side `W` with labels `ℓ′`,
populations counted in points, the ratio `T` (the manuscript's `S^D`), `n = |P|` and
`k_g = |matchSet P g|`:
* `rstMatch X W ℓ ℓ′ T g`: **the restricted matches** of `g`: repeated, with source and target
  populations within the ratio `T`.
* `motWt X W ℓ ℓ′ g`: `n A_g/k_g²`, the sum of `l_x/√(μ_x ν_x)` over the repeated matches `x`,
  `l_x` the number of matches in the cell of `x`; `sum_motWt_le`: (5.4) for these weights,
  `∑_g motWt ≤ 2c|X||W|`.
* `Restricted P X W ℓ ℓ′ T g x`: the conditions at the match `x` of `g`: `n · motWt ≤ T k_g²`
  (that is `A_g ≤ T`), at least `k_g/T` restricted matches, and `x` one of them.
* `card_unrestricted_le`: **the cost of the restrictions**: in a family of comparisons, each with
  a motion in the middle range and a source point matched from `X` into `W`, and at most
  `|S| k_g` members at each motion `g` with the source point in `S`, those failing the conditions
  number at most `2cn|X||W|/T + √(2n/√T · 2cn²)√Γ + (2n/w)(Γ/K₀) + Γ/T`, when the source
  populations are at least `w`, `∑ k_g² ≤ Γ` in the middle range and the internal comparisons of
  any `Y ⊆ P` number at most `c|Y|³` ((2.1)).
* `sum_rst_le`, `sum_rst_le_of_restricted`: **(11.5)**: `∑_i l_i² ≤ T w₁ motWt ≤ T² w₁ k_g²/n`
  over the restricted cells, `w₁` the largest source population.
* `card_rst_image_ge`: **the number of label pairs**: under the conditions the restricted
  matches occupy at least `n/(T⁴ w₁)` source labels.
-/
import ArithmeticRigidity.AssertionB.ComparingMasses

open Finset

namespace ArithmeticRigidity.AssertionB

section Restrictions

variable {K : IntermediateField ℚ ℂ} {Λ Λ' : Type*} [DecidableEq Λ] [DecidableEq Λ']

/-- **The restricted matches** of the motion `g = (u, t)` from `X` into `W` (Section 11.4:
"Restrict matches to repeated incidences at label pairs with mass ratio within `S^D`"): the
matches `x` whose cell has at least 2 matches and whose source and target populations are within
the ratio `T`. -/
noncomputable def rstMatch (X W : Finset K) (ℓ : K → Λ) (ℓ' : K → Λ') (T : ℝ) (g : K × K) :
    Finset K :=
  (X.filter fun x => g.1 * x + g.2 ∈ W).filter fun x =>
    2 ≤ #(labMatches X W ℓ g (ℓ x)) ∧
      ¬ Lopsided T (labelPop X ℓ x) (labelPop W ℓ' (g.1 * x + g.2))

theorem mem_rstMatch {X W : Finset K} {ℓ : K → Λ} {ℓ' : K → Λ'} {T : ℝ} {g : K × K} {x : K} :
    x ∈ rstMatch X W ℓ ℓ' T g ↔ x ∈ X ∧ g.1 * x + g.2 ∈ W ∧ 2 ≤ #(labMatches X W ℓ g (ℓ x)) ∧
      ¬ Lopsided T (labelPop X ℓ x) (labelPop W ℓ' (g.1 * x + g.2)) := by
  simp only [rstMatch, mem_filter, and_assoc]

/-- **The weight of a motion**, `n A_g/k_g²` with `A_g` of Section 5.2: the sum of
`l_x/√(μ_x ν_x)` over the repeated matches `x` (`repLop` at the ratio `0` holds all of them),
with `l_x` the number of matches in the cell of `x` and the populations in points. -/
noncomputable def motWt (X W : Finset K) (ℓ : K → Λ) (ℓ' : K → Λ') (g : K × K) : ℝ :=
  ∑ x ∈ repLop X W ℓ ℓ' 0 g, (#(labMatches X W ℓ g (ℓ x)) : ℝ) /
    √((labelPop X ℓ x : ℝ) * labelPop W ℓ' (g.1 * x + g.2))

/-- **The conditions of Section 11.4** at the match `x` of the motion `g`: `A_g ≤ T` (that is
`n · motWt ≤ T k_g²`), at least `k_g/T` restricted matches, and `x` one of them. -/
def Restricted (P X W : Finset K) (ℓ : K → Λ) (ℓ' : K → Λ') (T : ℝ) (g : K × K) (x : K) : Prop :=
  (#P : ℝ) * motWt X W ℓ ℓ' g ≤ T * (#(matchSet P g.1 g.2) : ℝ) ^ 2 ∧
    (#(matchSet P g.1 g.2) : ℝ) ≤ T * #(rstMatch X W ℓ ℓ' T g) ∧ x ∈ rstMatch X W ℓ ℓ' T g

noncomputable instance (P X W : Finset K) (ℓ : K → Λ) (ℓ' : K → Λ') (T : ℝ) (g : K × K)
    (x : K) : Decidable (Restricted P X W ℓ ℓ' T g x) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

variable {X W : Finset K} {ℓ : K → Λ} {ℓ' : K → Λ'} {T : ℝ} {g : K × K}

/-- The restricted matches are repeated matches. -/
theorem rstMatch_subset_repLop : rstMatch X W ℓ ℓ' T g ⊆ repLop X W ℓ ℓ' 0 g := by
  intro x hx
  obtain ⟨hxX, hxW, h2, -⟩ := mem_rstMatch.1 hx
  refine mem_repLop.2 ⟨hxX, hxW, h2, Or.inl ?_⟩
  have h := labelPop_pos (ℓ := ℓ) hxX
  rw [zero_mul]
  exact_mod_cast h

theorem motWt_nonneg : 0 ≤ motWt X W ℓ ℓ' g := sum_nonneg fun _ _ => by positivity

/-- **(5.4) for the weights**: over motions with `|u| = 1` and the partial bijection,
`∑_g motWt ≤ 2c|X||W|`, if the internal comparisons of every subset `Y` of `X` and of `W` number
at most `c|Y|³`. -/
theorem sum_motWt_le {c : ℝ} (hc : 0 ≤ c)
    (hcX : ∀ Y ⊆ X, (#(cmpBetween Y.offDiag Y.offDiag) : ℝ) ≤ c * #Y ^ 3)
    (hcW : ∀ Y ⊆ W, (#(cmpBetween Y.offDiag Y.offDiag) : ℝ) ≤ c * #Y ^ 3)
    (G : Finset (K × K)) (hG : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 ∧ LabelBij X W ℓ ℓ' g) :
    ∑ g ∈ G, motWt X W ℓ ℓ' g ≤ 2 * c * #X * #W :=
  (sum_le_sum fun g hg => sum_l_div_wt_le (T := 0) (hG g hg).2).trans
    (sum_cells_le hc hcX hcW G fun g hg => (hG g hg).1)

/-- The matches of `g` from `X` into `W` are matches of `g` in `P`. -/
theorem card_matches_le {P : Finset K} (hX : X ⊆ P) (hW : W ⊆ P) (g : K × K) :
    #(X.filter fun x => g.1 * x + g.2 ∈ W) ≤ #(matchSet P g.1 g.2) := by
  refine card_le_card fun x hx => ?_
  obtain ⟨hxX, hxW⟩ := mem_filter.1 hx
  exact mem_filter.2 ⟨hX hxX, hW hxW⟩

/-- A family counted by its motions and source points: if the source point of each member of
`Q ⊆ 𝒬` lies in `F g`, `g` its motion, then `|Q| ≤ ∑_g |F g| k_g`. -/
theorem card_le_sum_sel {α : Type*} {P : Finset K} {𝒬 Q : Finset α} (hQ : Q ⊆ 𝒬)
    (μ : α → K × K) (sel : α → K)
    (hfib : ∀ (g : K × K) (S : Finset K),
      #((𝒬.filter fun q => μ q = g).filter fun q => sel q ∈ S) ≤ #S * #(matchSet P g.1 g.2))
    (F : K × K → Finset K) (hF : ∀ q ∈ Q, sel q ∈ F (μ q)) :
    #Q ≤ ∑ g ∈ Q.image μ, #(F g) * #(matchSet P g.1 g.2) := by
  rw [card_eq_sum_card_image μ Q]
  refine sum_le_sum fun g _ => ?_
  refine (card_le_card ?_).trans (hfib g (F g))
  intro q hq
  obtain ⟨hqQ, hg⟩ := mem_filter.1 hq
  exact mem_filter.2 ⟨mem_filter.2 ⟨hQ hqQ, hg⟩, hg ▸ hF q hqQ⟩

/-- The restricted matches are a union of cells: the cell of a restricted match consists of
restricted matches. -/
theorem labMatches_subset_rstMatch (hpb : LabelBij X W ℓ ℓ' g) {x : K}
    (hx : x ∈ rstMatch X W ℓ ℓ' T g) : labMatches X W ℓ g (ℓ x) ⊆ rstMatch X W ℓ ℓ' T g := by
  obtain ⟨hxX, hxW, h2, hlop⟩ := mem_rstMatch.1 hx
  intro y hy
  obtain ⟨hyX, hyW, hyx⟩ := mem_labMatches.1 hy
  have hpop : labelPop X ℓ y = labelPop X ℓ x := labelPop_eq_of_eq hyx
  have hpop' : labelPop W ℓ' (g.1 * y + g.2) = labelPop W ℓ' (g.1 * x + g.2) :=
    labelPop_eq_of_eq ((hpb y hyX x hxX hyW hxW).1 hyx)
  refine mem_rstMatch.2 ⟨hyX, hyW, ?_, ?_⟩
  · rw [hyx]; exact h2
  · rw [hpop, hpop']; exact hlop

/-- The restricted matches with the label of a restricted match form its cell. -/
theorem rstMatch_filter_eq (hpb : LabelBij X W ℓ ℓ' g) {x : K}
    (hx : x ∈ rstMatch X W ℓ ℓ' T g) :
    (rstMatch X W ℓ ℓ' T g).filter (fun y => ℓ y = ℓ x) = labMatches X W ℓ g (ℓ x) := by
  ext y
  constructor
  · intro hy
    obtain ⟨hy, hyx⟩ := mem_filter.1 hy
    obtain ⟨hyX, hyW, -, -⟩ := mem_rstMatch.1 hy
    exact mem_labMatches.2 ⟨hyX, hyW, hyx⟩
  · intro hy
    exact mem_filter.2 ⟨labMatches_subset_rstMatch hpb hx hy, (mem_labMatches.1 hy).2.2⟩

/-- **(11.5)** (Section 11.4: "The partial bijection and the definition of `A_g` give
`∑_i v_i(g)² ≤ S^{8D}/r`"): over the restricted matches, `∑ l_x ≤ T w₁ motWt`, where `w₁` bounds
the source populations; `∑_x l_x` over the restricted matches is `∑_i l_i²` over their cells. -/
theorem sum_rst_le (hT : 1 ≤ T) {w₁ : ℝ} (hw₁0 : 0 ≤ w₁)
    (hw₁ : ∀ x ∈ X, (labelPop X ℓ x : ℝ) ≤ w₁) :
    ∑ x ∈ rstMatch X W ℓ ℓ' T g, (#(labMatches X W ℓ g (ℓ x)) : ℝ) ≤
      T * w₁ * motWt X W ℓ ℓ' g := by
  have hterm : ∀ x ∈ rstMatch X W ℓ ℓ' T g, (#(labMatches X W ℓ g (ℓ x)) : ℝ) ≤
      T * w₁ * ((#(labMatches X W ℓ g (ℓ x)) : ℝ) /
        √((labelPop X ℓ x : ℝ) * labelPop W ℓ' (g.1 * x + g.2))) := by
    intro x hx
    obtain ⟨hxX, hxW, -, hlop⟩ := mem_rstMatch.1 hx
    unfold Lopsided at hlop
    push Not at hlop
    obtain ⟨h1, h2⟩ := hlop
    have ha : (0 : ℝ) < labelPop X ℓ x := by exact_mod_cast labelPop_pos hxX
    have hb : (0 : ℝ) < labelPop W ℓ' (g.1 * x + g.2) := by exact_mod_cast labelPop_pos hxW
    have hs : 0 < √((labelPop X ℓ x : ℝ) * labelPop W ℓ' (g.1 * x + g.2)) :=
      Real.sqrt_pos.2 (mul_pos ha hb)
    have hsq : √((labelPop X ℓ x : ℝ) * labelPop W ℓ' (g.1 * x + g.2)) ≤ T * w₁ := by
      have hw := hw₁ x hxX
      rw [Real.sqrt_le_left (by positivity)]
      have e1 : (labelPop W ℓ' (g.1 * x + g.2) : ℝ) ≤ T * labelPop X ℓ x := h2
      have e3 : (labelPop X ℓ x : ℝ) ^ 2 ≤ w₁ ^ 2 := pow_le_pow_left₀ ha.le hw 2
      have e4 : T ≤ T ^ 2 := by nlinarith
      calc (labelPop X ℓ x : ℝ) * labelPop W ℓ' (g.1 * x + g.2)
          ≤ (labelPop X ℓ x : ℝ) * (T * labelPop X ℓ x) := mul_le_mul_of_nonneg_left e1 ha.le
        _ = T * (labelPop X ℓ x : ℝ) ^ 2 := by ring
        _ ≤ T * w₁ ^ 2 := mul_le_mul_of_nonneg_left e3 (by linarith)
        _ ≤ T ^ 2 * w₁ ^ 2 := mul_le_mul_of_nonneg_right e4 (sq_nonneg _)
        _ = (T * w₁) ^ 2 := by ring
    rw [mul_div_assoc', le_div_iff₀ hs]
    exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _) |>.trans_eq (by ring)
  calc ∑ x ∈ rstMatch X W ℓ ℓ' T g, (#(labMatches X W ℓ g (ℓ x)) : ℝ)
      ≤ ∑ x ∈ rstMatch X W ℓ ℓ' T g, T * w₁ * ((#(labMatches X W ℓ g (ℓ x)) : ℝ) /
          √((labelPop X ℓ x : ℝ) * labelPop W ℓ' (g.1 * x + g.2))) := sum_le_sum hterm
    _ = T * w₁ * ∑ x ∈ rstMatch X W ℓ ℓ' T g, (#(labMatches X W ℓ g (ℓ x)) : ℝ) /
          √((labelPop X ℓ x : ℝ) * labelPop W ℓ' (g.1 * x + g.2)) := by rw [mul_sum]
    _ ≤ T * w₁ * motWt X W ℓ ℓ' g := by
        have hTw : 0 ≤ T * w₁ := mul_nonneg (by linarith) hw₁0
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg rstMatch_subset_repLop
          fun _ _ _ => by positivity) hTw

/-- **Cauchy–Schwarz on the cells**: `|rstMatch|² ≤ #(source labels) · ∑_x l_x`. -/
theorem sq_card_rst_le (hpb : LabelBij X W ℓ ℓ' g) :
    (#(rstMatch X W ℓ ℓ' T g) : ℝ) ^ 2 ≤
      #((rstMatch X W ℓ ℓ' T g).image ℓ) *
        ∑ x ∈ rstMatch X W ℓ ℓ' T g, (#(labMatches X W ℓ g (ℓ x)) : ℝ) := by
  set R := rstMatch X W ℓ ℓ' T g with hR
  have hsum : ∑ x ∈ R, (#(labMatches X W ℓ g (ℓ x)) : ℝ) =
      ∑ i ∈ R.image ℓ, (#(R.filter fun y => ℓ y = i) : ℝ) ^ 2 := by
    rw [← sum_fiberwise_of_maps_to (g := ℓ) (t := R.image ℓ) (fun x hx => mem_image_of_mem ℓ hx)]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hi
    rw [sum_congr rfl (g := fun _ => (#(R.filter fun y => ℓ y = ℓ x₀) : ℝ)) fun x hx => by
      obtain ⟨hxR, hxl⟩ := mem_filter.1 hx
      rw [← rstMatch_filter_eq hpb hxR, hxl], sum_const, nsmul_eq_mul, sq]
  have hcard : (#R : ℝ) = ∑ i ∈ R.image ℓ, (#(R.filter fun y => ℓ y = i) : ℝ) := by
    rw [← Nat.cast_sum, card_eq_sum_card_image ℓ R]
  rw [hsum, hcard]
  exact sq_sum_le_card_mul_sum_sq

/-- The restricted matches are at most `k_g` in number. -/
theorem card_rst_le {P : Finset K} (hX : X ⊆ P) (hW : W ⊆ P) :
    #(rstMatch X W ℓ ℓ' T g) ≤ #(matchSet P g.1 g.2) :=
  (card_le_card fun x hx => by
    obtain ⟨hxX, hxW, -, -⟩ := mem_rstMatch.1 hx
    exact mem_filter.2 ⟨hxX, hxW⟩).trans (card_matches_le hX hW g)

/-- **(11.5) under the conditions**: `∑_x l_x ≤ T² w₁ k_g²/n` over the restricted matches. -/
theorem sum_rst_le_of_restricted {P : Finset K} (hT : 1 ≤ T) {w₁ : ℝ}
    (hw₁ : ∀ x ∈ X, (labelPop X ℓ x : ℝ) ≤ w₁) (hP : 0 < #P) {x : K}
    (hR : Restricted P X W ℓ ℓ' T g x) :
    ∑ y ∈ rstMatch X W ℓ ℓ' T g, (#(labMatches X W ℓ g (ℓ y)) : ℝ) ≤
      T ^ 2 * w₁ * (#(matchSet P g.1 g.2) : ℝ) ^ 2 / #P := by
  have hP' : (0 : ℝ) < #P := by exact_mod_cast hP
  have hxX : x ∈ X := (mem_rstMatch.1 hR.2.2).1
  have hw0 : 0 ≤ w₁ := le_trans (Nat.cast_nonneg _) (hw₁ x hxX)
  have h := sum_rst_le (ℓ' := ℓ') (W := W) (g := g) hT hw0 hw₁
  rw [le_div_iff₀ hP']
  have h1 := hR.1
  have hTw : 0 ≤ T * w₁ := mul_nonneg (by linarith) hw0
  calc (∑ y ∈ rstMatch X W ℓ ℓ' T g, (#(labMatches X W ℓ g (ℓ y)) : ℝ)) * #P
      ≤ T * w₁ * motWt X W ℓ ℓ' g * #P := mul_le_mul_of_nonneg_right h hP'.le
    _ = T * w₁ * (#P * motWt X W ℓ ℓ' g) := by ring
    _ ≤ T * w₁ * (T * (#(matchSet P g.1 g.2) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h1 hTw
    _ = T ^ 2 * w₁ * (#(matchSet P g.1 g.2) : ℝ) ^ 2 := by ring

/-- **The number of label pairs** (Section 11.4: "Thus the second restriction requires
`≥ rS^{−10D}` different label pairs."): under the conditions, with `k_g > 0`, the restricted
matches occupy at least `n/(T⁴ w₁)` source labels. -/
theorem card_rst_image_ge {P : Finset K} (hT : 1 ≤ T) (hpb : LabelBij X W ℓ ℓ' g) {w₁ : ℝ}
    (hw₁ : ∀ x ∈ X, (labelPop X ℓ x : ℝ) ≤ w₁) (hP : 0 < #P) (hk : 0 < #(matchSet P g.1 g.2))
    {x : K} (hR : Restricted P X W ℓ ℓ' T g x) :
    (#P : ℝ) ≤ T ^ 4 * w₁ * #((rstMatch X W ℓ ℓ' T g).image ℓ) := by
  have hP' : (0 : ℝ) < #P := by exact_mod_cast hP
  have hk' : (0 : ℝ) < #(matchSet P g.1 g.2) := by exact_mod_cast hk
  have hT0 : 0 < T := by linarith
  have hsq := sq_card_rst_le (T := T) hpb
  have hsum := sum_rst_le_of_restricted hT hw₁ hP hR
  have h2 := hR.2.1
  set R := rstMatch X W ℓ ℓ' T g with hRdef
  set k : ℝ := ((#(matchSet P g.1 g.2) : ℕ) : ℝ) with hkdef
  have hR0 : (0 : ℝ) < #R := by
    by_contra h0
    push Not at h0
    have : k ≤ 0 := h2.trans (by nlinarith)
    linarith
  have hI0 : (0 : ℝ) ≤ #(R.image ℓ) := Nat.cast_nonneg _
  -- `k² ≤ T² |R|²` and `|R|² ≤ |I| ∑ l ≤ |I| T² w₁ k²/n`
  have hk2 : k ^ 2 ≤ T ^ 2 * (#R : ℝ) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hk'.le h2 2
  have hR2 : (#R : ℝ) ^ 2 * #P ≤ #(R.image ℓ) * (T ^ 2 * w₁ * k ^ 2) := by
    have := mul_le_mul_of_nonneg_left hsum hI0
    rw [mul_div_assoc'] at this
    have h' := hsq.trans this
    rwa [le_div_iff₀ hP'] at h'
  have hw0 : 0 ≤ w₁ := by
    obtain ⟨y, hy⟩ := card_pos.1 (Nat.cast_pos.1 hR0)
    exact le_trans (Nat.cast_nonneg _) (hw₁ y (mem_rstMatch.1 hy).1)
  have hfin : (#R : ℝ) ^ 2 * #P ≤ (#R : ℝ) ^ 2 * (T ^ 4 * w₁ * #(R.image ℓ)) := by
    calc (#R : ℝ) ^ 2 * #P ≤ #(R.image ℓ) * (T ^ 2 * w₁ * k ^ 2) := hR2
      _ ≤ #(R.image ℓ) * (T ^ 2 * w₁ * (T ^ 2 * (#R : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk2 ?_) hI0
          positivity
      _ = (#R : ℝ) ^ 2 * (T ^ 4 * w₁ * #(R.image ℓ)) := by ring
  exact le_of_mul_le_mul_left hfin (by positivity)

end Restrictions

section Cost

variable {K : IntermediateField ℚ ℂ} {Λ : Type*} [DecidableEq Λ] {X W : Finset K}
  {ℓ ℓ' : K → Λ} {T : ℝ}

/-- **The cost of the restrictions** (Section 11.4: "The first restriction costs
`O(n³LS^{−D/4} + n³rS^{6D}/K₀)` per side pair by Section 5. For the second count at most
`k_g²S^{−D}` comparisons per motion and use (2.1)."): for a family `𝒬`, each member with a motion
`μ q` in the middle range and a source point `sel q ∈ X` matched into `W`, with at most `|S| k_g`
members at each motion `g` whose source point lies in `S`, the members failing the conditions
number at most `2cn|X||W|/T + √(2n/√T · 2cn²)√Γ + (2n/w)(Γ/K₀) + Γ/T`, when the source
populations are at least `w`. -/
theorem card_unrestricted_le {α : Type*} {P : Finset K} {c Γ K₀ w : ℝ} (hT : 1 ≤ T)
    (hc : 0 ≤ c) (hK₀ : 0 < K₀) (hw : 0 < w) (hX : X ⊆ P) (hW : W ⊆ P)
    (hpop : ∀ x ∈ X, w ≤ labelPop X ℓ x)
    (hcP : ∀ Y ⊆ P, (#(cmpBetween Y.offDiag Y.offDiag) : ℝ) ≤ c * #Y ^ 3)
    (hΓ : ∀ G : Finset (K × K), (∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 ∧ MidRange P K₀ g) →
      ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) ^ 2 ≤ Γ)
    (𝒬 : Finset α) (μ : α → K × K) (sel : α → K)
    (hsel : ∀ q ∈ 𝒬, sel q ∈ X ∧ (μ q).1 * sel q + (μ q).2 ∈ W)
    (hmot : ∀ q ∈ 𝒬, ‖((μ q).1 : ℂ)‖ = 1 ∧ MidRange P K₀ (μ q) ∧ LabelBij X W ℓ ℓ' (μ q))
    (hfib : ∀ (g : K × K) (S : Finset K),
      #((𝒬.filter fun q => μ q = g).filter fun q => sel q ∈ S) ≤ #S * #(matchSet P g.1 g.2)) :
    (#(𝒬.filter fun q => ¬ Restricted P X W ℓ ℓ' T (μ q) (sel q)) : ℝ) ≤
      2 * c * #P * #X * #W / T +
        (√((#P + #P) / √T * (2 * c * #P * #P)) * √Γ + (#P + #P) / w * (Γ / K₀)) + Γ / T := by
  classical
  have hT0 : 0 < T := by linarith
  have hcX : ∀ Y ⊆ X, (#(cmpBetween Y.offDiag Y.offDiag) : ℝ) ≤ c * #Y ^ 3 :=
    fun Y hY => hcP Y (hY.trans hX)
  have hcW : ∀ Y ⊆ W, (#(cmpBetween Y.offDiag Y.offDiag) : ℝ) ≤ c * #Y ^ 3 :=
    fun Y hY => hcP Y (hY.trans hW)
  -- the three ways to fail
  set Q₁ := 𝒬.filter fun q => T * (#(matchSet P (μ q).1 (μ q).2) : ℝ) ^ 2 <
    #P * motWt X W ℓ ℓ' (μ q) with hQ₁
  set Q₂ := 𝒬.filter fun q => sel q ∉ rstMatch X W ℓ ℓ' T (μ q) with hQ₂
  set Q₃ := 𝒬.filter fun q => T * (#(rstMatch X W ℓ ℓ' T (μ q)) : ℝ) <
    #(matchSet P (μ q).1 (μ q).2) ∧ sel q ∈ rstMatch X W ℓ ℓ' T (μ q) with hQ₃
  have hsub : (𝒬.filter fun q => ¬ Restricted P X W ℓ ℓ' T (μ q) (sel q)) ⊆ Q₁ ∪ Q₂ ∪ Q₃ := by
    intro q hq
    obtain ⟨hq, hn⟩ := mem_filter.1 hq
    unfold Restricted at hn
    by_cases h1 : (#P : ℝ) * motWt X W ℓ ℓ' (μ q) ≤ T * (#(matchSet P (μ q).1 (μ q).2) : ℝ) ^ 2
    · by_cases h3 : sel q ∈ rstMatch X W ℓ ℓ' T (μ q)
      · have h2 : ¬ ((#(matchSet P (μ q).1 (μ q).2) : ℝ) ≤ T * #(rstMatch X W ℓ ℓ' T (μ q))) :=
          fun h2 => hn ⟨h1, h2, h3⟩
        exact mem_union_right _ (mem_filter.2 ⟨hq, not_le.1 h2, h3⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hq, h3⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hq, not_le.1 h1⟩))
  -- the first: all comparisons at motions with a large weight
  have hQ₁card : (#Q₁ : ℝ) ≤ 2 * c * #P * #X * #W / T := by
    have h := card_le_sum_sel (Q := Q₁) (filter_subset _ 𝒬) μ sel hfib
      (fun g => X.filter fun x => g.1 * x + g.2 ∈ W) fun q hq =>
        mem_filter.2 (hsel q (mem_filter.1 hq).1)
    have h' : (#Q₁ : ℝ) ≤ ∑ g ∈ Q₁.image μ, (#P : ℝ) * motWt X W ℓ ℓ' g / T := by
      refine (by exact_mod_cast h : (#Q₁ : ℝ) ≤ ∑ g ∈ Q₁.image μ,
        ((#(X.filter fun x => g.1 * x + g.2 ∈ W) : ℕ) : ℝ) * #(matchSet P g.1 g.2)).trans
          (sum_le_sum fun g hg => ?_)
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
      have hlt := (mem_filter.1 hq).2
      have hm : ((#(X.filter fun x => (μ q).1 * x + (μ q).2 ∈ W) : ℕ) : ℝ) ≤
          #(matchSet P (μ q).1 (μ q).2) := by exact_mod_cast card_matches_le hX hW (μ q)
      rw [le_div_iff₀ hT0]
      have hFk : ((#(X.filter fun x => (μ q).1 * x + (μ q).2 ∈ W) : ℕ) : ℝ) *
          #(matchSet P (μ q).1 (μ q).2) ≤ (#(matchSet P (μ q).1 (μ q).2) : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)
      calc ((#(X.filter fun x => (μ q).1 * x + (μ q).2 ∈ W) : ℕ) : ℝ) *
            #(matchSet P (μ q).1 (μ q).2) * T
          ≤ (#(matchSet P (μ q).1 (μ q).2) : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_right hFk hT0.le
        _ = T * (#(matchSet P (μ q).1 (μ q).2) : ℝ) ^ 2 := by ring
        _ ≤ #P * motWt X W ℓ ℓ' (μ q) := hlt.le
    have hsum := sum_motWt_le hc hcX hcW (Q₁.image μ) fun g hg => by
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
      exact ⟨(hmot q (mem_filter.1 hq).1).1, (hmot q (mem_filter.1 hq).1).2.2⟩
    calc (#Q₁ : ℝ) ≤ ∑ g ∈ Q₁.image μ, (#P : ℝ) * motWt X W ℓ ℓ' g / T := h'
      _ = #P / T * ∑ g ∈ Q₁.image μ, motWt X W ℓ ℓ' g := by
          rw [mul_sum]
          exact sum_congr rfl fun g _ => by ring
      _ ≤ #P / T * (2 * c * #X * #W) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * c * #P * #X * #W / T := by ring
  -- the second: matches that are not restricted, by (5.4)–(5.5) and the singletons
  have hQ₂card : (#Q₂ : ℝ) ≤
      √((#P + #P) / √T * (2 * c * #P * #P)) * √Γ + (#P + #P) / w * (Γ / K₀) := by
    have h := card_le_sum_sel (Q := Q₂) (filter_subset _ 𝒬) μ sel hfib
      (fun g => repLop X W ℓ ℓ' T g ∪ singBig X W ℓ ℓ' w g) ?_
    · have h' : (#Q₂ : ℝ) ≤ ∑ g ∈ Q₂.image μ,
          (#(repLop X W ℓ ℓ' T g ∪ singBig X W ℓ ℓ' w g) : ℝ) * #(matchSet P g.1 g.2) := by
        exact_mod_cast h
      refine h'.trans (sum_lop_matches_le hT0 hc hK₀ hw hX hW hcP hΓ _ fun g hg => ?_)
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
      exact hmot q (mem_filter.1 hq).1
    · intro q hq
      obtain ⟨hq𝒬, hnr⟩ := mem_filter.1 hq
      obtain ⟨hx, hgx⟩ := hsel q hq𝒬
      by_cases h2 : 2 ≤ #(labMatches X W ℓ (μ q) (ℓ (sel q)))
      · refine mem_union_left _ (mem_repLop.2 ⟨hx, hgx, h2, ?_⟩)
        by_contra hlop
        exact hnr (mem_rstMatch.2 ⟨hx, hgx, h2, hlop⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨hx, hgx⟩, by omega,
          Or.inl (hpop _ hx)⟩)
  -- the third: too few restricted matches
  have hQ₃card : (#Q₃ : ℝ) ≤ Γ / T := by
    have h := card_le_sum_sel (Q := Q₃) (filter_subset _ 𝒬) μ sel hfib
      (fun g => rstMatch X W ℓ ℓ' T g) fun q hq => (mem_filter.1 hq).2.2
    have h' : (#Q₃ : ℝ) ≤ ∑ g ∈ Q₃.image μ, (#(matchSet P g.1 g.2) : ℝ) ^ 2 / T := by
      refine (by exact_mod_cast h : (#Q₃ : ℝ) ≤ ∑ g ∈ Q₃.image μ,
        ((#(rstMatch X W ℓ ℓ' T g) : ℕ) : ℝ) * #(matchSet P g.1 g.2)).trans
          (sum_le_sum fun g hg => ?_)
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
      have hlt := (mem_filter.1 hq).2.1
      rw [le_div_iff₀ hT0]
      calc ((#(rstMatch X W ℓ ℓ' T (μ q)) : ℕ) : ℝ) * #(matchSet P (μ q).1 (μ q).2) * T
          = (T * #(rstMatch X W ℓ ℓ' T (μ q))) * #(matchSet P (μ q).1 (μ q).2) := by ring
        _ ≤ (#(matchSet P (μ q).1 (μ q).2) : ℝ) * #(matchSet P (μ q).1 (μ q).2) :=
            mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg _)
        _ = (#(matchSet P (μ q).1 (μ q).2) : ℝ) ^ 2 := by ring
    have hΓ' := hΓ (Q₃.image μ) fun g hg => by
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
      exact ⟨(hmot q (mem_filter.1 hq).1).1, (hmot q (mem_filter.1 hq).1).2.1⟩
    calc (#Q₃ : ℝ) ≤ ∑ g ∈ Q₃.image μ, (#(matchSet P g.1 g.2) : ℝ) ^ 2 / T := h'
      _ = (∑ g ∈ Q₃.image μ, (#(matchSet P g.1 g.2) : ℝ) ^ 2) / T := by rw [sum_div]
      _ ≤ Γ / T := div_le_div_of_nonneg_right hΓ' hT0.le
  calc (#(𝒬.filter fun q => ¬ Restricted P X W ℓ ℓ' T (μ q) (sel q)) : ℝ)
      ≤ #Q₁ + #Q₂ + #Q₃ := by
        have h1 := card_le_card hsub
        have h2 := card_union_le (Q₁ ∪ Q₂) Q₃
        have h3 := card_union_le Q₁ Q₂
        have h : #(𝒬.filter fun q => ¬ Restricted P X W ℓ ℓ' T (μ q) (sel q)) ≤
            #Q₁ + #Q₂ + #Q₃ := by omega
        exact_mod_cast h
    _ ≤ _ := by linarith

end Cost

end ArithmeticRigidity.AssertionB
