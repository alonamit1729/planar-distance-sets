/-
Estimates (5.4) and (5.5) of Price's manuscript (Hexagon 2612.03581v1) for labels with a partial
bijection, in the form that Sections 11.2 and 11.4 use them.

Section 5.2: "Give `P′` source labels `i` in an abelian group and let `μ_i` be their populations
divided by `n`. Give `P′` any of at most `B` systems of target labels with masses `ν_j` in the
same units. ... For each motion `g` of interest choose one target system. Write `l_g(i, j)` for
its number of matches in this cell product on `P′`, and assume the incident cell pairs have
degrees at most `b` on both sides. Put `A_g = ∑_{l_g(i,j) ≥ 2} l_g(i,j)²/(k_g² √(μ_iν_j))`. Use
`k_g` on the original `P` throughout. Then `∑_g k_g² A_g ≪ Bn³L` (5.4). Indeed for fixed labels
on the two sides and a fixed target system, the sum over motions of `l_g(i,j)(l_g(i,j) − 1)`
counts comparisons of segments internal to the respective cells. It is `O(n³L(μ_iν_j)^{3/2})` by
Cauchy–Schwarz in length and (2.1) on each cell. Use `l² ≤ 2l(l − 1)` for `l ≥ 2` and sum. For
`T > 1`, the cell pairs with mass ratio outside `[1/T, T]` have `∑ √(μ_iν_j) ≤ 2b/√T` at any one
motion. For those of multiplicity `≥ 2`, Cauchy–Schwarz bounds the total of their matches by
`k_g √(2bA_g) T^{−1/4}`. A comparison at this motion containing one such match has at most `2k_g`
choices of position and other match. Thus, using (5.4) and Section 2, their total comparison cost
is `≪ n³L√(Bb) T^{−1/4}` (5.5). In the range `k_g ≥ K₀ ≥ 2`, singleton cell pairs for which
either mass is `≥ v` cost `O(bn³/(vK₀))`, since there are at most `2b/v` of them at a motion."

Section 11.1 supplies the partial bijection: "Thus each motion gives a partial bijection on those
labels, irrespective of the target's own depth choices."

THIS FILE (Claude). Points of a field `K ⊆ ℂ`, a source side `X` with labels `ℓ` and a target
side `W` with labels `ℓ'`, populations counted in points, one target system and degrees 1 (the
partial bijection):
* `labelPop X ℓ x`: the points of `X` with the label of `x`; `labMatches X W ℓ g i`: the matches
  of `g = (u, t)` from `X` into `W` with source label `i` (the cell pair of `i` at `g`);
  `LabelBij`: the partial bijection of labels at `g`; `Lopsided T a b`: the ratio of `a` and `b`
  is outside `[1/T, T]`.
* `repLop`: the matches of `g` in cell pairs of multiplicity at least 2 with lopsided populations;
  `singBig`: the matches alone in their cell pair with a population of at least `w`.
* `sum_lopsided_rep_le`: **(5.4) and (5.5)**,
  `∑_g |repLop_g| k_g ≤ √((|X| + |W|)/√T · 2c|X||W|) √Γ` when the internal comparisons of every
  subset `Y` of `X` and of `W` number at most `c|Y|³` and `∑_g k_g² ≤ Γ`. The proof is the
  manuscript's, with the weights `√(μ_iν_j)` carried by the points of the cells.
* `card_singBig_le`: **the singletons**, `|singBig_g| ≤ (|X| + |W|)/w` at each motion.
-/
import ArithmeticRigidity.AssertionB.ComparisonCounts

open Finset

namespace ArithmeticRigidity.AssertionB

/-- A sum over `s` of a function of `φ x`, divided by the size of the fiber of `x`, is the sum over
the image of `φ`. -/
theorem sum_div_card_fiber {α β : Type*} [DecidableEq β] (s : Finset α) (φ : α → β)
    (F : β → ℝ) :
    ∑ x ∈ s, F (φ x) / #(s.filter fun y => φ y = φ x) = ∑ b ∈ s.image φ, F b := by
  rw [← sum_fiberwise_of_maps_to (g := φ) (t := s.image φ) (fun x hx => mem_image_of_mem φ hx)]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hb
  have hpos' : 0 < #(s.filter fun y => φ y = φ x₀) :=
    card_pos.2 ⟨x₀, mem_filter.2 ⟨hx₀, rfl⟩⟩
  have hpos : (0 : ℝ) < #(s.filter fun y => φ y = φ x₀) := by exact_mod_cast hpos'
  rw [sum_congr rfl (g := fun _ => F (φ x₀) / #(s.filter fun y => φ y = φ x₀))
    fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
  field_simp

/-- Cauchy–Schwarz with positive weights: `(∑ f)² ≤ (∑ f²/g)(∑ g)`. -/
theorem sq_sum_le_div_mul_sum {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 < g i) :
    (∑ i ∈ s, f i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2 / g i) * ∑ i ∈ s, g i := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hpos : 0 < ∑ i ∈ s, g i := sum_pos hg hs
  have h := sq_sum_div_le_sum_sq_div s f hg
  rwa [div_le_iff₀ hpos] at h

/-- `√(ab) ≤ (a + b)/√T` when the ratio of `a` and `b` is outside `[1/T, T]`. -/
theorem sqrt_mul_le_of_lopsided {T a b : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : T * b < a ∨ T * a < b) : √(a * b) ≤ (a + b) / √T := by
  have hsT : 0 < √T := Real.sqrt_pos.2 hT
  rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt hT.le, le_div_iff₀ hT]
  rcases h with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h.le ha]
  · nlinarith [mul_le_mul_of_nonneg_left h.le hb]

section Labels

variable {K : IntermediateField ℚ ℂ} {Λ Λ' : Type*} [DecidableEq Λ] [DecidableEq Λ']

/-- The population of the label of `x` on the side `X`: the points of `X` with the label of
`x`. -/
def labelPop (X : Finset K) (ℓ : K → Λ) (x : K) : ℕ := #(X.filter fun x' => ℓ x' = ℓ x)

/-- The matches of the motion `g = (u, t)` from `X` into `W` with the source label `i`. -/
noncomputable def labMatches (X W : Finset K) (ℓ : K → Λ) (g : K × K) (i : Λ) : Finset K :=
  X.filter fun x => g.1 * x + g.2 ∈ W ∧ ℓ x = i

/-- **The partial bijection of labels** at the motion `g = (u, t)`: two matches of `g` from `X`
into `W` have the same source label exactly when their images have the same target label. -/
def LabelBij (X W : Finset K) (ℓ : K → Λ) (ℓ' : K → Λ') (g : K × K) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, g.1 * x + g.2 ∈ W → g.1 * x' + g.2 ∈ W →
    (ℓ x = ℓ x' ↔ ℓ' (g.1 * x + g.2) = ℓ' (g.1 * x' + g.2))

omit [DecidableEq Λ] [DecidableEq Λ'] in
/-- A partial bijection of labels stays one on subsets. -/
theorem LabelBij.mono {X W X' W' : Finset K} {ℓ : K → Λ} {ℓ' : K → Λ'} {g : K × K}
    (h : LabelBij X W ℓ ℓ' g) (hX : X' ⊆ X) (hW : W' ⊆ W) : LabelBij X' W' ℓ ℓ' g :=
  fun x hx x' hx' hgx hgx' => h x (hX hx) x' (hX hx') (hW hgx) (hW hgx')

/-- **Lopsided populations**: the ratio of `a` and `b` is outside `[1/T, T]`. -/
def Lopsided (T : ℝ) (a b : ℕ) : Prop := T * b < a ∨ T * a < b

noncomputable instance (T : ℝ) (a b : ℕ) : Decidable (Lopsided T a b) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The matches of `g` from `X` into `W` in cell pairs of multiplicity at least 2 whose
populations are lopsided at the ratio `T`. -/
noncomputable def repLop (X W : Finset K) (ℓ : K → Λ) (ℓ' : K → Λ') (T : ℝ) (g : K × K) :
    Finset K :=
  (X.filter fun x => g.1 * x + g.2 ∈ W).filter fun x =>
    2 ≤ #(labMatches X W ℓ g (ℓ x)) ∧
      Lopsided T (labelPop X ℓ x) (labelPop W ℓ' (g.1 * x + g.2))

/-- The matches of `g` from `X` into `W` alone in their cell pair, with a source or a target
population of at least `w`. -/
noncomputable def singBig (X W : Finset K) (ℓ : K → Λ) (ℓ' : K → Λ') (w : ℝ) (g : K × K) :
    Finset K :=
  (X.filter fun x => g.1 * x + g.2 ∈ W).filter fun x =>
    #(labMatches X W ℓ g (ℓ x)) ≤ 1 ∧
      (w ≤ labelPop X ℓ x ∨ w ≤ labelPop W ℓ' (g.1 * x + g.2))

/-- The members of a cell of matches. -/
theorem mem_labMatches {X W : Finset K} {ℓ : K → Λ} {g : K × K} {i : Λ} {x : K} :
    x ∈ labMatches X W ℓ g i ↔ x ∈ X ∧ g.1 * x + g.2 ∈ W ∧ ℓ x = i := by
  simp only [labMatches, mem_filter]

/-- A point of `X` has a positive population in `X`. -/
theorem labelPop_pos {X : Finset K} {ℓ : K → Λ} {x : K} (hx : x ∈ X) : 0 < labelPop X ℓ x :=
  card_pos.2 ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩

/-- Points with the same label have the same population. -/
theorem labelPop_eq_of_eq {X : Finset K} {ℓ : K → Λ} {x y : K} (h : ℓ x = ℓ y) :
    labelPop X ℓ x = labelPop X ℓ y := by
  simp only [labelPop, h]

/-- The classes of distinct labels are disjoint: their sizes add up to at most `|X|`. -/
theorem sum_card_label_le (X : Finset K) (ℓ : K → Λ) (S : Finset Λ) :
    ∑ i ∈ S, #(X.filter fun x => ℓ x = i) ≤ #X := by
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.2 fun i _ => filter_subset _ _)
  · intro i _ j _ hij
    exact disjoint_filter.2 fun x _ h1 h2 => hij (h1.symm.trans h2)

/-- The labels of `X` with a population of at least `w` number at most `|X|/w`. -/
theorem mul_card_big_labels_le (X : Finset K) (ℓ : K → Λ) (w : ℝ) :
    w * #((X.image ℓ).filter fun i => w ≤ #(X.filter fun x => ℓ x = i)) ≤ #X := by
  set S := (X.image ℓ).filter fun i => w ≤ #(X.filter fun x => ℓ x = i) with hS
  have h2 : (∑ i ∈ S, (#(X.filter fun x => ℓ x = i) : ℝ)) ≤ #X := by
    exact_mod_cast sum_card_label_le X ℓ S
  calc w * #S = ∑ i ∈ S, w := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ S, (#(X.filter fun x => ℓ x = i) : ℝ) :=
        sum_le_sum fun i hi => (mem_filter.1 hi).2
    _ ≤ #X := h2

/-- **The singletons** (Section 5.2: "singleton cell pairs for which either mass is `≥ v` ...
there are at most `2b/v` of them at a motion"): at a motion with the partial bijection, the
matches alone in their cell pair with a source or a target population of at least `w > 0` number
at most `(|X| + |W|)/w`. -/
theorem card_singBig_le {X W : Finset K} {ℓ : K → Λ} {ℓ' : K → Λ'} {g : K × K}
    (hpb : LabelBij X W ℓ ℓ' g) {w : ℝ} (hw : 0 < w) :
    (#(singBig X W ℓ ℓ' w g) : ℝ) ≤ (#X + #W) / w := by
  classical
  set S := singBig X W ℓ ℓ' w g with hSdef
  set S₁ := S.filter fun x => w ≤ labelPop X ℓ x with hS₁
  set S₂ := S.filter fun x => w ≤ labelPop W ℓ' (g.1 * x + g.2) with hS₂
  have hmemS : ∀ x ∈ S, x ∈ X ∧ g.1 * x + g.2 ∈ W ∧ #(labMatches X W ℓ g (ℓ x)) ≤ 1 := by
    intro x hx
    rw [hSdef, singBig, mem_filter, mem_filter] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2.1⟩
  have hS : S ⊆ S₁ ∪ S₂ := by
    intro x hx
    have h := hx
    rw [hSdef, singBig, mem_filter] at h
    rcases h.2.2 with h' | h'
    · exact mem_union_left _ (mem_filter.2 ⟨hx, h'⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hx, h'⟩)
  -- the points of `S` are alone in their source label
  have huniq : ∀ x ∈ S, ∀ y ∈ S, ℓ x = ℓ y → x = y := by
    intro x hx y hy hxy
    obtain ⟨hxX, hxW, hx1⟩ := hmemS x hx
    obtain ⟨hyX, hyW, -⟩ := hmemS y hy
    exact card_le_one.1 hx1 x (mem_labMatches.2 ⟨hxX, hxW, rfl⟩) y
      (mem_labMatches.2 ⟨hyX, hyW, hxy.symm⟩)
  have h1 : (#S₁ : ℝ) ≤ #X / w := by
    have hc : #S₁ ≤ #((X.image ℓ).filter fun i => w ≤ #(X.filter fun x => ℓ x = i)) := by
      refine card_le_card_of_injOn ℓ (fun x hx => ?_) fun x hx y hy h =>
        huniq x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 h
      obtain ⟨hxS, hxw⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_image_of_mem ℓ (hmemS x hxS).1, hxw⟩
    have hb := mul_card_big_labels_le X ℓ w
    rw [le_div_iff₀ hw]
    have : (#S₁ : ℝ) ≤ #((X.image ℓ).filter fun i => w ≤ #(X.filter fun x => ℓ x = i)) := by
      exact_mod_cast hc
    nlinarith
  have h2 : (#S₂ : ℝ) ≤ #W / w := by
    have hc : #S₂ ≤ #((W.image ℓ').filter fun j => w ≤ #(W.filter fun y => ℓ' y = j)) := by
      refine card_le_card_of_injOn (fun x => ℓ' (g.1 * x + g.2)) (fun x hx => ?_)
        fun x hx y hy h => ?_
      · obtain ⟨hxS, hxw⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨mem_image_of_mem ℓ' (hmemS x hxS).2.1, hxw⟩
      · have hxS := (mem_filter.1 hx).1
        have hyS := (mem_filter.1 hy).1
        obtain ⟨hxX, hxW, -⟩ := hmemS x hxS
        obtain ⟨hyX, hyW, -⟩ := hmemS y hyS
        exact huniq x hxS y hyS ((hpb x hxX y hyX hxW hyW).2 h)
    have hb := mul_card_big_labels_le W ℓ' w
    rw [le_div_iff₀ hw]
    have : (#S₂ : ℝ) ≤ #((W.image ℓ').filter fun j => w ≤ #(W.filter fun y => ℓ' y = j)) := by
      exact_mod_cast hc
    nlinarith
  have h3 : (#S : ℝ) ≤ #S₁ + #S₂ := by
    exact_mod_cast (card_le_card hS).trans (card_union_le _ _)
  rw [add_div]
  linarith

/-- The members of the lopsided repeated matches. -/
theorem mem_repLop {X W : Finset K} {ℓ : K → Λ} {ℓ' : K → Λ'} {T : ℝ} {g : K × K} {x : K} :
    x ∈ repLop X W ℓ ℓ' T g ↔ x ∈ X ∧ g.1 * x + g.2 ∈ W ∧ 2 ≤ #(labMatches X W ℓ g (ℓ x)) ∧
      Lopsided T (labelPop X ℓ x) (labelPop W ℓ' (g.1 * x + g.2)) := by
  simp only [repLop, mem_filter, and_assoc]

/-- The matches of one source label go into one target label: they are the matches from that
class into the class of the image. -/
theorem labMatches_eq_cell {X W : Finset K} {ℓ : K → Λ} {ℓ' : K → Λ'} {g : K × K}
    (hpb : LabelBij X W ℓ ℓ' g) {x : K} (hx : x ∈ X) (hgx : g.1 * x + g.2 ∈ W) :
    labMatches X W ℓ g (ℓ x) = (X.filter fun y => ℓ y = ℓ x).filter fun y =>
      g.1 * y + g.2 ∈ W.filter fun y' => ℓ' y' = ℓ' (g.1 * x + g.2) := by
  ext y
  simp only [mem_labMatches, mem_filter]
  constructor
  · rintro ⟨hy, hgy, hyx⟩
    exact ⟨⟨hy, hyx⟩, hgy, (hpb y hy x hx hgy hgx).1 hyx⟩
  · rintro ⟨⟨hy, hyx⟩, hgy, -⟩
    exact ⟨hy, hgy, hyx⟩

/-- The whole cell pair of a point of `repLop` lies in `repLop`. -/
theorem repLop_filter_eq {X W : Finset K} {ℓ : K → Λ} {ℓ' : K → Λ'} {T : ℝ} {g : K × K}
    (hpb : LabelBij X W ℓ ℓ' g) {x : K} (hx : x ∈ repLop X W ℓ ℓ' T g) :
    (repLop X W ℓ ℓ' T g).filter (fun y => ℓ y = ℓ x) = labMatches X W ℓ g (ℓ x) := by
  obtain ⟨hxX, hxW, h2, hlop⟩ := mem_repLop.1 hx
  ext y
  rw [mem_filter, mem_labMatches, mem_repLop]
  constructor
  · rintro ⟨⟨hy, hgy, -, -⟩, hyx⟩
    exact ⟨hy, hgy, hyx⟩
  · rintro ⟨hy, hgy, hyx⟩
    have hν : ℓ' (g.1 * y + g.2) = ℓ' (g.1 * x + g.2) := (hpb y hy x hxX hgy hxW).1 hyx
    refine ⟨⟨hy, hgy, ?_, ?_⟩, hyx⟩
    · rw [hyx]; exact h2
    · rw [labelPop_eq_of_eq hyx, labelPop_eq_of_eq hν]; exact hlop

/-- The same cell pair, read by the target label. -/
theorem repLop_filter_eq' {X W : Finset K} {ℓ : K → Λ} {ℓ' : K → Λ'} {T : ℝ} {g : K × K}
    (hpb : LabelBij X W ℓ ℓ' g) {x : K} (hx : x ∈ repLop X W ℓ ℓ' T g) :
    (repLop X W ℓ ℓ' T g).filter (fun y => ℓ' (g.1 * y + g.2) = ℓ' (g.1 * x + g.2)) =
      labMatches X W ℓ g (ℓ x) := by
  rw [← repLop_filter_eq hpb hx]
  obtain ⟨hxX, hxW, -, -⟩ := mem_repLop.1 hx
  refine filter_congr fun y hy => ?_
  obtain ⟨hyX, hyW, -, -⟩ := mem_repLop.1 hy
  exact (hpb y hyX x hxX hyW hxW).symm

/-- **The lopsided weights at one motion** (Section 5.2: "the cell pairs with mass ratio outside
`[1/T, T]` have `∑ √(μ_iν_j) ≤ 2b/√T` at any one motion"), carried by the points of the cells:
`∑_x √(μ_xν_x)/l_x ≤ (|X| + |W|)/√T` over `repLop`, `l_x` the size of the cell pair of `x`. -/
theorem sum_wt_div_le {X W : Finset K} {ℓ : K → Λ} {ℓ' : K → Λ'} {T : ℝ} {g : K × K}
    (hT : 0 < T) (hpb : LabelBij X W ℓ ℓ' g) :
    ∑ x ∈ repLop X W ℓ ℓ' T g, √((labelPop X ℓ x : ℝ) * labelPop W ℓ' (g.1 * x + g.2)) /
      #(labMatches X W ℓ g (ℓ x)) ≤ (#X + #W) / √T := by
  classical
  have h1 : ∀ x ∈ repLop X W ℓ ℓ' T g,
      √((labelPop X ℓ x : ℝ) * labelPop W ℓ' (g.1 * x + g.2)) / #(labMatches X W ℓ g (ℓ x)) ≤
      ((labelPop X ℓ x : ℝ) / #((repLop X W ℓ ℓ' T g).filter fun y => ℓ y = ℓ x) +
        (labelPop W ℓ' (g.1 * x + g.2) : ℝ) / #((repLop X W ℓ ℓ' T g).filter fun y =>
          ℓ' (g.1 * y + g.2) = ℓ' (g.1 * x + g.2))) / √T := by
    intro x hx
    obtain ⟨-, -, h2, hlop⟩ := mem_repLop.1 hx
    rw [repLop_filter_eq hpb hx, repLop_filter_eq' hpb hx]
    have hl : (0 : ℝ) < #(labMatches X W ℓ g (ℓ x)) := by
      have : (2 : ℝ) ≤ #(labMatches X W ℓ g (ℓ x)) := by exact_mod_cast h2
      linarith
    have hsT : 0 < √T := Real.sqrt_pos.2 hT
    have h := sqrt_mul_le_of_lopsided hT (Nat.cast_nonneg (labelPop X ℓ x))
      (Nat.cast_nonneg (labelPop W ℓ' (g.1 * x + g.2))) hlop
    calc √((labelPop X ℓ x : ℝ) * labelPop W ℓ' (g.1 * x + g.2)) / #(labMatches X W ℓ g (ℓ x))
        ≤ (((labelPop X ℓ x : ℝ) + labelPop W ℓ' (g.1 * x + g.2)) / √T) /
            #(labMatches X W ℓ g (ℓ x)) := div_le_div_of_nonneg_right h hl.le
      _ = _ := by field_simp
  have hX : ∑ x ∈ repLop X W ℓ ℓ' T g,
      (labelPop X ℓ x : ℝ) / #((repLop X W ℓ ℓ' T g).filter fun y => ℓ y = ℓ x) ≤ #X := by
    have h := sum_div_card_fiber (repLop X W ℓ ℓ' T g) ℓ
      (fun i => (#(X.filter fun x' => ℓ x' = i) : ℝ))
    rw [show (∑ x ∈ repLop X W ℓ ℓ' T g,
        (labelPop X ℓ x : ℝ) / #((repLop X W ℓ ℓ' T g).filter fun y => ℓ y = ℓ x)) =
        ∑ x ∈ repLop X W ℓ ℓ' T g, (#(X.filter fun x' => ℓ x' = ℓ x) : ℝ) /
          #((repLop X W ℓ ℓ' T g).filter fun y => ℓ y = ℓ x) from rfl, h]
    exact_mod_cast sum_card_label_le X ℓ _
  have hW : ∑ x ∈ repLop X W ℓ ℓ' T g, (labelPop W ℓ' (g.1 * x + g.2) : ℝ) /
      #((repLop X W ℓ ℓ' T g).filter fun y => ℓ' (g.1 * y + g.2) = ℓ' (g.1 * x + g.2)) ≤
      #W := by
    have h := sum_div_card_fiber (repLop X W ℓ ℓ' T g) (fun x => ℓ' (g.1 * x + g.2))
      (fun j => (#(W.filter fun y => ℓ' y = j) : ℝ))
    rw [show (∑ x ∈ repLop X W ℓ ℓ' T g, (labelPop W ℓ' (g.1 * x + g.2) : ℝ) /
        #((repLop X W ℓ ℓ' T g).filter fun y => ℓ' (g.1 * y + g.2) = ℓ' (g.1 * x + g.2))) =
        ∑ x ∈ repLop X W ℓ ℓ' T g, (#(W.filter fun y => ℓ' y = ℓ' (g.1 * x + g.2)) : ℝ) /
          #((repLop X W ℓ ℓ' T g).filter fun y => ℓ' (g.1 * y + g.2) = ℓ' (g.1 * x + g.2))
        from rfl, h]
    exact_mod_cast sum_card_label_le W ℓ' _
  calc _ ≤ ∑ x ∈ repLop X W ℓ ℓ' T g,
        ((labelPop X ℓ x : ℝ) / #((repLop X W ℓ ℓ' T g).filter fun y => ℓ y = ℓ x) +
          (labelPop W ℓ' (g.1 * x + g.2) : ℝ) / #((repLop X W ℓ ℓ' T g).filter fun y =>
            ℓ' (g.1 * y + g.2) = ℓ' (g.1 * x + g.2))) / √T := sum_le_sum h1
    _ = (∑ x ∈ repLop X W ℓ ℓ' T g,
          (labelPop X ℓ x : ℝ) / #((repLop X W ℓ ℓ' T g).filter fun y => ℓ y = ℓ x) +
        ∑ x ∈ repLop X W ℓ ℓ' T g, (labelPop W ℓ' (g.1 * x + g.2) : ℝ) /
          #((repLop X W ℓ ℓ' T g).filter fun y => ℓ' (g.1 * y + g.2) = ℓ' (g.1 * x + g.2))) /
          √T := by rw [← sum_div, sum_add_distrib]
    _ ≤ (#X + #W) / √T := by
        gcongr

/-- **The repeated lopsided matches of one motion, by cells** (Section 5.2: "Use
`l² ≤ 2l(l − 1)` for `l ≥ 2`"): `∑_x l_x/√(μ_xν_x)` over `repLop` is at most the sum over the
cell pairs `(i, j)` of `2 l_g(i, j)(l_g(i, j) − 1)/√(μ_iν_j)`. -/
theorem sum_l_div_wt_le {X W : Finset K} {ℓ : K → Λ} {ℓ' : K → Λ'} {T : ℝ} {g : K × K}
    (hpb : LabelBij X W ℓ ℓ' g) :
    ∑ x ∈ repLop X W ℓ ℓ' T g, (#(labMatches X W ℓ g (ℓ x)) : ℝ) /
        √((labelPop X ℓ x : ℝ) * labelPop W ℓ' (g.1 * x + g.2)) ≤
      ∑ p ∈ (X.image ℓ) ×ˢ (W.image ℓ'), 2 * (#(((X.filter fun x => ℓ x = p.1).filter fun x =>
        g.1 * x + g.2 ∈ W.filter fun y => ℓ' y = p.2).offDiag) : ℝ) /
        √((#(X.filter fun x => ℓ x = p.1) : ℝ) * #(W.filter fun y => ℓ' y = p.2)) := by
  classical
  have hmaps : ∀ x ∈ repLop X W ℓ ℓ' T g,
      (ℓ x, ℓ' (g.1 * x + g.2)) ∈ (X.image ℓ) ×ˢ (W.image ℓ') := by
    intro x hx
    obtain ⟨hxX, hxW, -, -⟩ := mem_repLop.1 hx
    exact mem_product.2 ⟨mem_image_of_mem ℓ hxX, mem_image_of_mem ℓ' hxW⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun p _ => ?_
  rcases ((repLop X W ℓ ℓ' T g).filter fun x => (ℓ x, ℓ' (g.1 * x + g.2)) = p).eq_empty_or_nonempty
    with hF0 | ⟨x₀, hx₀⟩
  · rw [hF0, sum_empty]
    positivity
  have hconst : ∀ x ∈ (repLop X W ℓ ℓ' T g).filter (fun x => (ℓ x, ℓ' (g.1 * x + g.2)) = p),
      labMatches X W ℓ g (ℓ x) = (X.filter fun x => ℓ x = p.1).filter (fun x =>
        g.1 * x + g.2 ∈ W.filter fun y => ℓ' y = p.2) ∧
      labelPop X ℓ x = #(X.filter fun x => ℓ x = p.1) ∧
      labelPop W ℓ' (g.1 * x + g.2) = #(W.filter fun y => ℓ' y = p.2) := by
    intro x hx
    obtain ⟨hxR, hxp⟩ := mem_filter.1 hx
    obtain ⟨hxX, hxW, -, -⟩ := mem_repLop.1 hxR
    have h1 : ℓ x = p.1 := congrArg Prod.fst hxp
    have h2 : ℓ' (g.1 * x + g.2) = p.2 := congrArg Prod.snd hxp
    refine ⟨?_, ?_, ?_⟩
    · rw [labMatches_eq_cell hpb hxX hxW, h1, h2]
    · simp only [labelPop, h1]
    · simp only [labelPop, h2]
  obtain ⟨hx₀R, -⟩ := mem_filter.1 hx₀
  obtain ⟨-, -, h2₀, -⟩ := mem_repLop.1 hx₀R
  obtain ⟨hM₀, -, -⟩ := hconst x₀ hx₀
  set Mp := (X.filter fun x => ℓ x = p.1).filter (fun x =>
    g.1 * x + g.2 ∈ W.filter fun y => ℓ' y = p.2) with hMp
  have hM2 : (2 : ℝ) ≤ #Mp := by rw [← hM₀]; exact_mod_cast h2₀
  have hsub : (repLop X W ℓ ℓ' T g).filter (fun x => (ℓ x, ℓ' (g.1 * x + g.2)) = p) ⊆ Mp := by
    intro x hx
    rw [← (hconst x hx).1]
    obtain ⟨hxR, hxp⟩ := mem_filter.1 hx
    obtain ⟨hxX, hxW, -, -⟩ := mem_repLop.1 hxR
    exact mem_labMatches.2 ⟨hxX, hxW, rfl⟩
  have hoff : (#Mp.offDiag : ℝ) = #Mp * #Mp - #Mp := by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  have hs : 0 ≤ √((#(X.filter fun x => ℓ x = p.1) : ℝ) * #(W.filter fun y => ℓ' y = p.2)) :=
    Real.sqrt_nonneg _
  calc ∑ x ∈ (repLop X W ℓ ℓ' T g).filter (fun x => (ℓ x, ℓ' (g.1 * x + g.2)) = p),
        (#(labMatches X W ℓ g (ℓ x)) : ℝ) / √((labelPop X ℓ x : ℝ) * labelPop W ℓ' (g.1 * x + g.2))
      = ∑ x ∈ (repLop X W ℓ ℓ' T g).filter (fun x => (ℓ x, ℓ' (g.1 * x + g.2)) = p),
          (#Mp : ℝ) /
            √((#(X.filter fun x => ℓ x = p.1) : ℝ) * #(W.filter fun y => ℓ' y = p.2)) := by
        refine sum_congr rfl fun x hx => ?_
        obtain ⟨h1, h2, h3⟩ := hconst x hx
        rw [h1, h2, h3]
    _ = #((repLop X W ℓ ℓ' T g).filter (fun x => (ℓ x, ℓ' (g.1 * x + g.2)) = p)) *
          ((#Mp : ℝ) / √((#(X.filter fun x => ℓ x = p.1) : ℝ) * #(W.filter fun y => ℓ' y = p.2))) :=
        by rw [sum_const, nsmul_eq_mul]
    _ ≤ #Mp * ((#Mp : ℝ) / √((#(X.filter fun x => ℓ x = p.1) : ℝ) *
          #(W.filter fun y => ℓ' y = p.2))) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by positivity)
    _ ≤ 2 * (#Mp.offDiag : ℝ) /
          √((#(X.filter fun x => ℓ x = p.1) : ℝ) * #(W.filter fun y => ℓ' y = p.2)) := by
        rw [hoff, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by nlinarith) hs

/-- **Estimate (5.4)** with one target system (Section 5.2: "the sum over motions of
`l_g(i,j)(l_g(i,j) − 1)` counts comparisons of segments internal to the respective cells. It is
`O(n³L(μ_iν_j)^{3/2})` by Cauchy–Schwarz in length and (2.1) on each cell"): summed over motions
with `|u| = 1`, the cell sums of `sum_l_div_wt_le` are at most `2c|X||W|`. -/
theorem sum_cells_le {X W : Finset K} {ℓ : K → Λ} {ℓ' : K → Λ'} {c : ℝ} (hc : 0 ≤ c)
    (hcX : ∀ Y ⊆ X, (#(cmpBetween Y.offDiag Y.offDiag) : ℝ) ≤ c * #Y ^ 3)
    (hcW : ∀ Y ⊆ W, (#(cmpBetween Y.offDiag Y.offDiag) : ℝ) ≤ c * #Y ^ 3)
    (G : Finset (K × K)) (hG : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1) :
    ∑ g ∈ G, ∑ p ∈ (X.image ℓ) ×ˢ (W.image ℓ'), 2 * (#(((X.filter fun x => ℓ x = p.1).filter
        fun x => g.1 * x + g.2 ∈ W.filter fun y => ℓ' y = p.2).offDiag) : ℝ) /
        √((#(X.filter fun x => ℓ x = p.1) : ℝ) * #(W.filter fun y => ℓ' y = p.2)) ≤
      2 * c * #X * #W := by
  classical
  rw [sum_comm]
  have hterm : ∀ p ∈ (X.image ℓ) ×ˢ (W.image ℓ'),
      ∑ g ∈ G, 2 * (#(((X.filter fun x => ℓ x = p.1).filter
        fun x => g.1 * x + g.2 ∈ W.filter fun y => ℓ' y = p.2).offDiag) : ℝ) /
        √((#(X.filter fun x => ℓ x = p.1) : ℝ) * #(W.filter fun y => ℓ' y = p.2)) ≤
      2 * c * ((#(X.filter fun x => ℓ x = p.1) : ℝ) * #(W.filter fun y => ℓ' y = p.2)) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    obtain ⟨x, hx, hxp⟩ := mem_image.1 hp1
    obtain ⟨y, hy, hyp⟩ := mem_image.1 hp2
    have ha : (0 : ℝ) < #(X.filter fun x => ℓ x = p.1) := by
      exact_mod_cast card_pos.2 ⟨x, mem_filter.2 ⟨hx, hxp⟩⟩
    have hb : (0 : ℝ) < #(W.filter fun y => ℓ' y = p.2) := by
      exact_mod_cast card_pos.2 ⟨y, mem_filter.2 ⟨hy, hyp⟩⟩
    set a := (#(X.filter fun x => ℓ x = p.1) : ℝ) with hadef
    set b := (#(W.filter fun y => ℓ' y = p.2) : ℝ) with hbdef
    have hab : 0 < a * b := mul_pos ha hb
    have hs : 0 < √(a * b) := Real.sqrt_pos.2 hab
    have h1 := sum_offDiag_matches_le (X.filter fun x => ℓ x = p.1)
      (W.filter fun y => ℓ' y = p.2) G hG
    have h2 := card_cmp_le_of_energy hc (hcX _ (filter_subset (fun x => ℓ x = p.1) X))
      (hcW _ (filter_subset (fun y => ℓ' y = p.2) W))
    have h3 : ∑ g ∈ G, (#(((X.filter fun x => ℓ x = p.1).filter
        fun x => g.1 * x + g.2 ∈ W.filter fun y => ℓ' y = p.2).offDiag) : ℝ) ≤
          c * (a * b) * √(a * b) := by
      refine le_trans ?_ h2
      exact_mod_cast h1
    calc ∑ g ∈ G, 2 * (#(((X.filter fun x => ℓ x = p.1).filter
          fun x => g.1 * x + g.2 ∈ W.filter fun y => ℓ' y = p.2).offDiag) : ℝ) / √(a * b)
        = 2 / √(a * b) * ∑ g ∈ G, (#(((X.filter fun x => ℓ x = p.1).filter
          fun x => g.1 * x + g.2 ∈ W.filter fun y => ℓ' y = p.2).offDiag) : ℝ) := by
          rw [mul_sum]
          refine sum_congr rfl fun g _ => ?_
          ring
      _ ≤ 2 / √(a * b) * (c * (a * b) * √(a * b)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 * c * (a * b) := by
          field_simp
  calc ∑ p ∈ (X.image ℓ) ×ˢ (W.image ℓ'), ∑ g ∈ G, 2 * (#(((X.filter fun x => ℓ x = p.1).filter
        fun x => g.1 * x + g.2 ∈ W.filter fun y => ℓ' y = p.2).offDiag) : ℝ) /
        √((#(X.filter fun x => ℓ x = p.1) : ℝ) * #(W.filter fun y => ℓ' y = p.2))
      ≤ ∑ p ∈ (X.image ℓ) ×ˢ (W.image ℓ'),
          2 * c * ((#(X.filter fun x => ℓ x = p.1) : ℝ) * #(W.filter fun y => ℓ' y = p.2)) :=
        sum_le_sum hterm
    _ = 2 * c * ((∑ i ∈ X.image ℓ, (#(X.filter fun x => ℓ x = i) : ℝ)) *
          ∑ j ∈ W.image ℓ', (#(W.filter fun y => ℓ' y = j) : ℝ)) := by
        rw [← mul_sum, sum_product, sum_mul_sum]
    _ = 2 * c * #X * #W := by
        have hX : (#X : ℝ) = ∑ i ∈ X.image ℓ, (#(X.filter fun x => ℓ x = i) : ℝ) := by
          exact_mod_cast card_eq_sum_card_image ℓ X
        have hW : (#W : ℝ) = ∑ j ∈ W.image ℓ', (#(W.filter fun y => ℓ' y = j) : ℝ) := by
          exact_mod_cast card_eq_sum_card_image ℓ' W
        rw [← hX, ← hW]
        ring

/-- Cauchy–Schwarz at one motion, with the weights `√(μ_xν_x)/l_x` carried by the points of
`repLop`. -/
theorem sq_card_repLop_le {X W : Finset K} {ℓ : K → Λ} {ℓ' : K → Λ'} {T : ℝ} {g : K × K} :
    (#(repLop X W ℓ ℓ' T g) : ℝ) ^ 2 ≤
      (∑ x ∈ repLop X W ℓ ℓ' T g, (#(labMatches X W ℓ g (ℓ x)) : ℝ) /
        √((labelPop X ℓ x : ℝ) * labelPop W ℓ' (g.1 * x + g.2))) *
      ∑ x ∈ repLop X W ℓ ℓ' T g, √((labelPop X ℓ x : ℝ) * labelPop W ℓ' (g.1 * x + g.2)) /
        #(labMatches X W ℓ g (ℓ x)) := by
  have hpos : ∀ x ∈ repLop X W ℓ ℓ' T g,
      0 < √((labelPop X ℓ x : ℝ) * labelPop W ℓ' (g.1 * x + g.2)) /
        #(labMatches X W ℓ g (ℓ x)) := by
    intro x hx
    obtain ⟨hxX, hxW, h2, -⟩ := mem_repLop.1 hx
    have h1 : (0 : ℝ) < labelPop X ℓ x := by exact_mod_cast labelPop_pos hxX
    have h1' : (0 : ℝ) < labelPop W ℓ' (g.1 * x + g.2) := by exact_mod_cast labelPop_pos hxW
    have h2' : (0 : ℝ) < #(labMatches X W ℓ g (ℓ x)) := by
      have : (2 : ℝ) ≤ #(labMatches X W ℓ g (ℓ x)) := by exact_mod_cast h2
      linarith
    exact div_pos (Real.sqrt_pos.2 (mul_pos h1 h1')) h2'
  have h := sq_sum_le_div_mul_sum (repLop X W ℓ ℓ' T g) (fun _ => (1 : ℝ)) _ hpos
  simp only [one_pow, one_div_div, sum_const, nsmul_eq_mul, mul_one] at h
  exact h

/-- **Estimates (5.4) and (5.5)** with one target system and the partial bijection (Section 5.2:
"For those of multiplicity `≥ 2`, Cauchy–Schwarz bounds the total of their matches by
`k_g √(2bA_g) T^{−1/4}`. ... their total comparison cost is `≪ n³L√(Bb) T^{−1/4}`"): for motions
`g = (u, t)` with `|u| = 1` and the partial bijection of labels, the repeated matches at lopsided
populations satisfy `∑_g |repLop_g| k_g ≤ √((|X| + |W|)/√T · 2c|X||W|) √Γ`, if the internal
comparisons of every subset `Y` of `X` and of `W` number at most `c|Y|³` and `∑_g k_g² ≤ Γ`. -/
theorem sum_lopsided_rep_le {X W : Finset K} {ℓ : K → Λ} {ℓ' : K → Λ'} {T c Γ : ℝ}
    (hT : 0 < T) (hc : 0 ≤ c)
    (hcX : ∀ Y ⊆ X, (#(cmpBetween Y.offDiag Y.offDiag) : ℝ) ≤ c * #Y ^ 3)
    (hcW : ∀ Y ⊆ W, (#(cmpBetween Y.offDiag Y.offDiag) : ℝ) ≤ c * #Y ^ 3)
    (G : Finset (K × K)) (hG : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 ∧ LabelBij X W ℓ ℓ' g)
    (k : K × K → ℝ) (hΓ : ∑ g ∈ G, k g ^ 2 ≤ Γ) :
    ∑ g ∈ G, (#(repLop X W ℓ ℓ' T g) : ℝ) * k g ≤
      √((#X + #W) / √T * (2 * c * #X * #W)) * √Γ := by
  classical
  have hS1nn : ∀ g, 0 ≤ ∑ x ∈ repLop X W ℓ ℓ' T g, (#(labMatches X W ℓ g (ℓ x)) : ℝ) /
      √((labelPop X ℓ x : ℝ) * labelPop W ℓ' (g.1 * x + g.2)) :=
    fun g => sum_nonneg fun x _ => by positivity
  have hsq : ∀ g ∈ G, (#(repLop X W ℓ ℓ' T g) : ℝ) ^ 2 ≤
      (∑ x ∈ repLop X W ℓ ℓ' T g, (#(labMatches X W ℓ g (ℓ x)) : ℝ) /
        √((labelPop X ℓ x : ℝ) * labelPop W ℓ' (g.1 * x + g.2))) * ((#X + #W) / √T) :=
    fun g hg => sq_card_repLop_le.trans
      (mul_le_mul_of_nonneg_left (sum_wt_div_le hT (hG g hg).2) (hS1nn g))
  have hS1sum : ∑ g ∈ G, ∑ x ∈ repLop X W ℓ ℓ' T g, (#(labMatches X W ℓ g (ℓ x)) : ℝ) /
      √((labelPop X ℓ x : ℝ) * labelPop W ℓ' (g.1 * x + g.2)) ≤ 2 * c * #X * #W :=
    (sum_le_sum fun g hg => sum_l_div_wt_le (hG g hg).2).trans
      (sum_cells_le hc hcX hcW G fun g hg => (hG g hg).1)
  have hr : ∑ g ∈ G, (#(repLop X W ℓ ℓ' T g) : ℝ) ^ 2 ≤
      (#X + #W) / √T * (2 * c * #X * #W) := by
    have h0 : 0 ≤ ((#X : ℝ) + #W) / √T := by positivity
    calc _ ≤ ∑ g ∈ G, (∑ x ∈ repLop X W ℓ ℓ' T g, (#(labMatches X W ℓ g (ℓ x)) : ℝ) /
          √((labelPop X ℓ x : ℝ) * labelPop W ℓ' (g.1 * x + g.2))) * ((#X + #W) / √T) :=
          sum_le_sum hsq
      _ = (∑ g ∈ G, ∑ x ∈ repLop X W ℓ ℓ' T g, (#(labMatches X W ℓ g (ℓ x)) : ℝ) /
          √((labelPop X ℓ x : ℝ) * labelPop W ℓ' (g.1 * x + g.2))) * ((#X + #W) / √T) := by
          rw [sum_mul]
      _ ≤ (2 * c * #X * #W) * ((#X + #W) / √T) := mul_le_mul_of_nonneg_right hS1sum h0
      _ = _ := by ring
  calc ∑ g ∈ G, (#(repLop X W ℓ ℓ' T g) : ℝ) * k g
      ≤ √(∑ g ∈ G, (#(repLop X W ℓ ℓ' T g) : ℝ) ^ 2) * √(∑ g ∈ G, k g ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √((#X + #W) / √T * (2 * c * #X * #W)) * √Γ :=
        mul_le_mul (Real.sqrt_le_sqrt hr) (Real.sqrt_le_sqrt hΓ) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)

end Labels

end ArithmeticRigidity.AssertionB
