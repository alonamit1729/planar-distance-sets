/-
The incidence theorem of Stevens and de Zeeuw for Cartesian products, the named hypothesis of test 1
of Section 15.2 of Price's manuscript (Hexagon 2612.03581v1).

Section 15.2, test 1: "There are at most `2rS^{40000}` reduced affine maps satisfying (15.5).
Otherwise select `N = ⌈rS^{40000}⌉` of their lines against `D × E`, padding the sets to size `⌈r⌉`.
This is possible since `r ≤ 2pS^{1000−C}`, so also `⌈r⌉N ≪ p²` and `⌈r⌉³ ≤ N³`. By Stevens and
de Zeeuw [13, Theorem 4] the incidences are `O(r^{5/4}N^{3/4} + N)`, contradicting `N·rS^{−8000}`
by `r ≥ S^B`."

S. Stevens and F. de Zeeuw, An improved point-line incidence bound over arbitrary fields, Bull.
Lond. Math. Soc. 49 (2017), 842–858, arXiv:1609.06284v4, Theorem 4: "Let `A, B ⊂ F` be sets with
`|A| = a`, `|B| = b`, `a ≤ b` and `ab² ≤ n³`. Let `L` be a finite set of lines of size `n`. If `F`
has positive characteristic `p`, assume `an ≪ p²`. Then `I(A × B, L) ≪ a^{3/4}b^{1/2}n^{3/4} + n`."
There `x ≪ y` means `x ≤ cy` for an absolute constant `c > 0`, and
`I(P, L) = |{(q, ℓ) ∈ P × L : q ∈ ℓ}|`.

THIS FILE (Claude).
* `gridInc A B Ls`: the incidences `I(A × B, L)` of the grid `A × B` with the lines `y = sx + t`,
  `(s, t) ∈ Ls`: the pairs of a point of the grid and a line through it.
* `SdZBound c₀ C`, `StevensDeZeeuw`: **the named hypothesis**, Theorem 4 for lines that are not
  vertical, in the weakest form used: there are constants `c₀ > 0` and `C` such that for every
  field `F` of characteristic `p`, sets `A, B ⊆ F` and a set of `n` lines with `|A| ≤ |B|`,
  `|A||B|² ≤ n³` and `|A|n ≤ c₀p²`, `I(A × B, L) ≤ C(|A|^{3/4}|B|^{1/2}n^{3/4} + n)`. (In
  characteristic zero the condition `|A|n ≤ 0` leaves only empty cases; the theorem is needed
  here over residue fields only.) It is not proved in this library.
* `sum_le_gridInc`: each line `l` meets the grid at least `|{x ∈ A : l(x) ∈ B}|` times.
* `exists_pad`: a set of at most `M ≤ p` elements of a field of characteristic `p` extends to one
  of exactly `M` elements (the padding; the field holds the `p` elements `0, 1, …, p − 1`).
* `card_lt_of_sdz`: **the count of test 1 in a field**: if every line of `Ls` meets `D × E` in at
  least `m` points, `|D|, |E| ≤ M ≤ p`, `M ≤ N`, `MN ≤ c₀p²` and
  `C(M^{3/4}M^{1/2}N^{3/4} + N) < Nm`, then there are fewer than `N` lines: otherwise `N` of
  them against the padded sets contradict the hypothesis.
* `sdz_arith`: the numbers of test 1 make the last condition hold: with `Λ = S^{2000}`,
  `M ≤ 2r`, `N ≥ rΛ^{20}`, `m ≥ r/Λ⁴`, `r ≥ Λ⁵` and `Λ ≥ 6 max(C, 1)`.
-/
import ArithmeticRigidity.AssertionB.ResidueFields

open Finset

namespace ArithmeticRigidity.AssertionB

section Grid

/-- **The incidences of a grid with lines**: the pairs of a point of `A × B` and a line
`y = sx + t`, `(s, t) ∈ Ls`, through it (`I(A × B, L)` of Stevens and de Zeeuw). -/
def gridInc {F : Type*} [Field F] [DecidableEq F] (A B : Finset F) (Ls : Finset (F × F)) : ℕ :=
  #(((A ×ˢ B) ×ˢ Ls).filter fun q => q.1.2 = q.2.1 * q.1.1 + q.2.2)

/-- **Theorem 4 of Stevens and de Zeeuw with the constants `c₀` and `C`**, for lines that are not
vertical: for every field `F` of characteristic `p`, sets `A, B ⊆ F` and a set `Ls` of `n` lines
`y = sx + t` with `|A| ≤ |B|`, `|A||B|² ≤ n³` and `|A|n ≤ c₀p²`,
`I(A × B, L) ≤ C(|A|^{3/4}|B|^{1/2}n^{3/4} + n)`. -/
def SdZBound (c₀ C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] (A B : Finset F) (Ls : Finset (F × F)),
    #A ≤ #B → #A * #B ^ 2 ≤ #Ls ^ 3 → (#A : ℝ) * #Ls ≤ c₀ * (ringChar F : ℝ) ^ 2 →
    (gridInc A B Ls : ℝ) ≤
      C * ((#A : ℝ) ^ (3 / 4 : ℝ) * (#B : ℝ) ^ (1 / 2 : ℝ) * (#Ls : ℝ) ^ (3 / 4 : ℝ) + #Ls)

/-- **The theorem of Stevens and de Zeeuw** (Bull. Lond. Math. Soc. 49 (2017), Theorem 4), the
named hypothesis of test 1 of Section 15.2: there are absolute constants `c₀ > 0` and `C` with
`SdZBound c₀ C`. It is not proved in this library. -/
def StevensDeZeeuw : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, SdZBound c₀ C

/-- Each line `l` of `Ls` meets the grid `A × B` at least `|{x ∈ A : l(x) ∈ B}|` times. -/
theorem sum_le_gridInc {F : Type*} [Field F] [DecidableEq F] (A B : Finset F)
    (Ls : Finset (F × F)) :
    ∑ l ∈ Ls, #(A.filter fun x => l.1 * x + l.2 ∈ B) ≤ gridInc A B Ls := by
  have h : ∑ l ∈ Ls, #(A.filter fun x => l.1 * x + l.2 ∈ B) =
      #((Ls ×ˢ A).filter fun q => q.1.1 * q.2 + q.1.2 ∈ B) := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun l _ => card_filter _ _
  rw [h]
  refine card_le_card_of_injOn (fun q => ((q.2, q.1.1 * q.2 + q.1.2), q.1)) ?_ ?_
  · intro q hq
    have hq' := mem_filter.1 hq
    obtain ⟨hl, hx⟩ := mem_product.1 hq'.1
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_product.2 ⟨hx, hq'.2⟩, hl⟩, rfl⟩
  · intro q _ q' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1.1

/-- **Padding**: a set of at most `M` elements of a field of characteristic `p ≥ M` extends to a
set of exactly `M` elements (the field holds the `p` distinct elements `0, 1, …, p − 1`). -/
theorem exists_pad {F : Type*} [Field F] [DecidableEq F] (D : Finset F) {M : ℕ} (hD : #D ≤ M)
    (hM : M ≤ ringChar F) : ∃ D' : Finset F, D ⊆ D' ∧ #D' = M := by
  have hU : #((range (ringChar F)).image (Nat.cast : ℕ → F)) = ringChar F := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj h
    have h' : (i : F) = j := h
    rw [CharP.natCast_eq_natCast F (ringChar F)] at h'
    exact Nat.ModEq.eq_of_lt_of_lt h' (mem_range.1 (mem_coe.1 hi)) (mem_range.1 (mem_coe.1 hj))
  have hle : M ≤ #(D ∪ (range (ringChar F)).image (Nat.cast : ℕ → F)) := by
    calc M ≤ ringChar F := hM
      _ = #((range (ringChar F)).image (Nat.cast : ℕ → F)) := hU.symm
      _ ≤ _ := card_le_card subset_union_right
  obtain ⟨D', h1, -, h2⟩ := exists_subsuperset_card_eq subset_union_left hD hle
  exact ⟨D', h1, h2⟩

/-- **The count of test 1 in a field** (Section 15.2): if every line of `Ls` meets `D × E` in at
least `m` points, `|D|, |E| ≤ M ≤ p`, `M ≤ N`, `MN ≤ c₀p²` and
`C(M^{3/4}M^{1/2}N^{3/4} + N) < Nm`, there are fewer than `N` lines: otherwise `N` of them and
the sets padded to `M` elements contradict Theorem 4 of Stevens and de Zeeuw. -/
theorem card_lt_of_sdz {c₀ C : ℝ} (hS : SdZBound c₀ C) {F : Type} [Field F] [DecidableEq F]
    {D E : Finset F} {Ls : Finset (F × F)} {M N : ℕ} {m : ℝ} (hD : #D ≤ M) (hE : #E ≤ M)
    (hMp : M ≤ ringChar F) (hMN : M ≤ N) (hc : (M : ℝ) * N ≤ c₀ * (ringChar F : ℝ) ^ 2)
    (hm : ∀ l ∈ Ls, m ≤ #(D.filter fun x => l.1 * x + l.2 ∈ E))
    (hbig : C * ((M : ℝ) ^ (3 / 4 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) + N) <
      N * m) : #Ls < N := by
  by_contra hcon
  obtain ⟨Ls', hLs', hcard⟩ := exists_subset_card_eq (not_lt.1 hcon)
  obtain ⟨D', hDD', hD'⟩ := exists_pad D hD hMp
  obtain ⟨E', hEE', hE'⟩ := exists_pad E hE hMp
  have hmono : ∀ l ∈ Ls', m ≤ #(D'.filter fun x => l.1 * x + l.2 ∈ E') := by
    intro l hl
    refine (hm l (hLs' hl)).trans ?_
    have hsub : D.filter (fun x => l.1 * x + l.2 ∈ E) ⊆ D'.filter fun x => l.1 * x + l.2 ∈ E' :=
      fun x hx => mem_filter.2 ⟨hDD' (mem_filter.1 hx).1, hEE' (mem_filter.1 hx).2⟩
    exact_mod_cast card_le_card hsub
  have h1 : (N : ℝ) * m ≤ gridInc D' E' Ls' := by
    have hsum := sum_le_gridInc D' E' Ls'
    calc (N : ℝ) * m = ∑ l ∈ Ls', m := by rw [sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ l ∈ Ls', (#(D'.filter fun x => l.1 * x + l.2 ∈ E') : ℝ) := sum_le_sum hmono
      _ ≤ gridInc D' E' Ls' := by exact_mod_cast hsum
  have hcube : #D' * #E' ^ 2 ≤ #Ls' ^ 3 := by
    rw [hD', hE', hcard]
    calc M * M ^ 2 = M ^ 3 := by ring
      _ ≤ N ^ 3 := Nat.pow_le_pow_left hMN 3
  have h2 := hS F D' E' Ls' (by rw [hD', hE']) hcube (by rw [hD', hcard]; exact hc)
  rw [hD', hE', hcard] at h2
  linarith

/-- `(y^{k/4})⁴ = y^k` for `y ≥ 0`. -/
theorem rpow_div_four_pow {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    (y ^ ((k : ℝ) / 4)) ^ 4 = y ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy, ← Real.rpow_natCast]
  norm_num

/-- **The numbers of test 1** (Section 15.2): with `Λ = S^{2000}`, `M ≤ 2r`, `N ≥ rΛ^{20}`,
`m ≥ r/Λ⁴` (the incidences of one line), `r ≥ Λ⁵` and `Λ ≥ 6 max(C, 1)`, the bound of Stevens and
de Zeeuw is below `Nm`: `M^{3/4}M^{1/2}N^{3/4} ≤ 3rN/Λ⁵`. -/
theorem sdz_arith {C Λ r m : ℝ} {M N : ℕ} (hΛ : 6 * max C 1 ≤ Λ) (hr : Λ ^ 5 ≤ r)
    (hM : (M : ℝ) ≤ 2 * r) (hN : r * Λ ^ 20 ≤ N) (hm : r / Λ ^ 4 ≤ m) :
    C * ((M : ℝ) ^ (3 / 4 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) + N) <
      N * m := by
  have hC' : 1 ≤ max C 1 := le_max_right _ _
  have hΛ0 : 0 < Λ := by linarith
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hN0 : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hN
  have hM0 : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  obtain ⟨X, hX⟩ : ∃ X, X = (M : ℝ) ^ (3 / 4 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) *
      (N : ℝ) ^ (3 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← hX]
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hX4 : X ^ 4 = (M : ℝ) ^ 5 * (N : ℝ) ^ 3 := by
    have e1 := rpow_div_four_pow hM0 3
    have e2 := rpow_div_four_pow hM0 2
    have e3 := rpow_div_four_pow hN0.le 3
    rw [show ((3 : ℕ) : ℝ) / 4 = 3 / 4 by norm_num] at e1 e3
    rw [show ((2 : ℕ) : ℝ) / 4 = 1 / 2 by norm_num] at e2
    rw [hX, mul_pow, mul_pow, e1, e2, e3]
    ring
  have hXY : X ≤ 3 * r * N / Λ ^ 5 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    rw [hX4, div_pow, le_div_iff₀ (by positivity)]
    have h2r : (M : ℝ) ^ 5 ≤ (2 * r) ^ 5 := pow_le_pow_left₀ hM0 hM 5
    calc (M : ℝ) ^ 5 * (N : ℝ) ^ 3 * (Λ ^ 5) ^ 4
        ≤ (2 * r) ^ 5 * (N : ℝ) ^ 3 * (Λ ^ 5) ^ 4 := by
          have : 0 ≤ (N : ℝ) ^ 3 * (Λ ^ 5) ^ 4 := by positivity
          nlinarith
      _ = 32 * r ^ 4 * (N : ℝ) ^ 3 * (r * Λ ^ 20) := by ring
      _ ≤ 32 * r ^ 4 * (N : ℝ) ^ 3 * N :=
          mul_le_mul_of_nonneg_left hN (by positivity)
      _ ≤ 81 * r ^ 4 * (N : ℝ) ^ 3 * N := by
          have : 0 ≤ r ^ 4 * (N : ℝ) ^ 3 * N := by positivity
          nlinarith
      _ = (3 * r * N) ^ 4 := by ring
  have e1 : max C 1 * (3 * r * N / Λ ^ 5) ≤ r * N / (2 * Λ ^ 4) := by
    calc max C 1 * (3 * r * N / Λ ^ 5) = 6 * max C 1 * (r * N / (2 * Λ ^ 5)) := by ring
      _ ≤ Λ * (r * N / (2 * Λ ^ 5)) := mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = r * N / (2 * Λ ^ 4) := by field_simp
  have e2 : max C 1 * N < r * N / (2 * Λ ^ 4) := by
    have h2 : 2 * max C 1 * Λ ^ 4 < r := by
      calc 2 * max C 1 * Λ ^ 4 < Λ * Λ ^ 4 :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = Λ ^ 5 := by ring
        _ ≤ r := hr
    rw [lt_div_iff₀ (by positivity)]
    calc max C 1 * N * (2 * Λ ^ 4) = 2 * max C 1 * Λ ^ 4 * N := by ring
      _ < r * N := mul_lt_mul_of_pos_right h2 hN0
  calc C * (X + N) ≤ max C 1 * (X + N) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 1 * (3 * r * N / Λ ^ 5 + N) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = max C 1 * (3 * r * N / Λ ^ 5) + max C 1 * N := by ring
    _ < r * N / (2 * Λ ^ 4) + r * N / (2 * Λ ^ 4) := add_lt_add_of_le_of_lt e1 e2
    _ = N * (r / Λ ^ 4) := by field_simp; ring
    _ ≤ N * m := mul_le_mul_of_nonneg_left hm hN0.le

end Grid

end ArithmeticRigidity.AssertionB
