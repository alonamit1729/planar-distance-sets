/-
The overlap of a set with a rotated copy: estimate (22.4) of Price's manuscript
(Hexagon 2612.03581v1, Section 22.2), with explicit constants.

Let `V` be a finite subset of a number field `K` of degree `d`, with `|V - V| ≤ e^b |V|`,
such that `2(V - V)` contains an arithmetic progression of length `N` with a nonzero step.
Then for every `u` and `t` in `K`

  `|V ∩ (uV + t)| ≤ |V| · exp(2b + (15/7) log 2 − min(log N, h(u)) / (14 d))`,

where `h(u) = log N(den u) + ∑_σ log⁺|σ u|` is the height of the manuscript. For `b ≥ 1`
the right side is at most `|V| exp(4b − min(log N, h(u)) / (14 d))`, which is (22.4) with
the constants `C = 4` and `c = 1/14`. The manuscript states it for rotations (`u ū = 1`);
the proof does not use that.

The proof follows the manuscript.

* Additive part (any field). Through the overlap, Ruzsa's triangle inequality gives
  `|V - uV| · |V ∩ (uV + t)| ≤ |V - V|²`. So `S = V ∪ uV` has small difference set, the
  Plünnecke–Ruzsa inequality bounds `4S - 3S`, and Ruzsa's covering lemma covers
  `2A + uA`, where `A = V - V`, by `Q` translates of `A`. Iterating, the sum
  `∑_{i<j} u^i (2A)` is covered by `Q^j` translates of `A` (`rotSum_card_le`).
* Arithmetic part. If `u` satisfies no integer relation `∑ e_i u^i = 0` with all
  `|e_i| < T` (`SmallFree u T`), then the `T^j` sums `∑_{i<j} u^i (a + k_i s)`,
  `0 ≤ k_i < T`, are distinct (`pow_le_card_rotSum`). Hence `T ≤ Q`, which is
  `overlap_pow_le`: `T · |V ∩ (uV + t)|^7 ≤ 4^7 K₀^14 |V|^7` when `|V - V| ≤ K₀ |V|`.
* `SmallFree u T` holds when `T^d` is at most the norm of the denominator ideal of `u`
  (`smallFree_of_pow_le_absNorm`: the leading coefficient of a relation clears the
  denominator), and when `T ≤ |σ u|` for some embedding `σ` (`smallFree_of_le_norm`: the
  leading term dominates). One of the two gives `T ≥ e^{h(u)/(2d)} / 2`
  (`exists_smallFree_of_height`).

The manuscript uses the constant coefficient of the primitive minimal polynomial and
Gauss's lemma for the first case; the leading coefficient of the relation itself does the
same work and needs neither.

The denominator ideal is defined here as `{x ∈ 𝓞 K : x u ∈ 𝓞 K}`. In the manuscript it is
the product of the prime ideals at which `u` has negative order, with those orders made
positive. The two ideals are equal, by unique factorization of ideals in `𝓞 K`; that
equality is not proved in this file.

The last section applies the estimate as Section 25.2 of the manuscript does, to
`U = P - P` for a finite set of points `P` with `|U| ≤ e^κ |P|`. The ordered pairs of
segments of `P` with displacement ratio `u ≠ 0` (`ratioPairs P u`) number at most
`|P|³ exp(11κ − min(log N, h(u)) / (14 d))` when `2U` contains a progression of length `N`
(`card_ratioPairs_le_of_kappa`). In the ranges of the manuscript, a list of at most
`exp(R^1.1)` ratios of height at least `R²` accounts for at most `|P|³ exp(−R^1.8)` such
pairs (`sum_card_ratioPairs_le_explicit`). This is the final step common to the two cases
of Section 25.2.
-/
import Mathlib

open Finset
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

/-! ### The arithmetic condition -/

section SmallFree

variable {K : Type*} [Field K]

/-- `u` satisfies no nontrivial relation `∑ e_i u^i = 0` with integers `|e_i| < T`. -/
def SmallFree (u : K) (T : ℕ) : Prop :=
  ∀ (j : ℕ) (e : ℕ → ℤ), (∀ i, |e i| < (T : ℤ)) →
    ∑ i ∈ range j, (e i : K) * u ^ i = 0 → ∀ i < j, e i = 0

theorem SmallFree.mono {u : K} {T T' : ℕ} (h : SmallFree u T) (hT : T' ≤ T) :
    SmallFree u T' :=
  fun j e he hsum => h j e (fun i => (he i).trans_le (by exact_mod_cast hT)) hsum

theorem smallFree_one (u : K) : SmallFree u 1 := by
  intro j e he _ i _
  have h1 : |e i| < 1 := by simpa using he i
  exact Int.abs_lt_one_iff.1 h1

/-- If the leading term dominates at one embedding, there is no relation: `T ≤ |σ u|`. -/
theorem smallFree_of_le_norm {u : K} (σ : K →+* ℂ) {T : ℕ} (hT : (T : ℝ) ≤ ‖σ u‖) :
    SmallFree u T := by
  intro j
  induction j with
  | zero => intro e _ _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ j ih =>
    intro e he hsum i hi
    by_cases hej : e j = 0
    · rw [sum_range_succ, hej] at hsum
      simp only [Int.cast_zero, zero_mul, add_zero] at hsum
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact ih e he hsum i h
      · rw [h]; exact hej
    · exfalso
      set x : ℝ := ‖σ u‖ with hx
      have hx0 : 0 ≤ x := norm_nonneg _
      -- apply σ to the relation
      have hσ : ∑ i ∈ range (j + 1), (e i : ℂ) * (σ u) ^ i = 0 := by
        have := congrArg σ hsum
        simpa [map_sum, map_mul, map_pow] using this
      rw [sum_range_succ] at hσ
      have htop : (e j : ℂ) * (σ u) ^ j = -∑ i ∈ range j, (e i : ℂ) * (σ u) ^ i := by
        linear_combination hσ
      -- sizes of the coefficients
      have hcoef : ∀ i, |(e i : ℝ)| ≤ (T : ℝ) - 1 := by
        intro i
        have h1 : |e i| ≤ (T : ℤ) - 1 := by have := he i; omega
        have h2 : ((|e i| : ℤ) : ℝ) ≤ (((T : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast h1
        simpa using h2
      have hej1 : (1 : ℝ) ≤ |(e j : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |e j| := Int.one_le_abs hej
        have h2 : ((1 : ℤ) : ℝ) ≤ ((|e j| : ℤ) : ℝ) := by exact_mod_cast h1
        simpa using h2
      have hT2 : (2 : ℝ) ≤ T := by linarith [hcoef j]
      have hx2 : (2 : ℝ) ≤ x := hT2.trans hT
      -- the leading term
      have hlead : x ^ j ≤ ‖(e j : ℂ) * (σ u) ^ j‖ := by
        rw [norm_mul, norm_pow, ← hx]
        have : ‖(e j : ℂ)‖ = |(e j : ℝ)| := by
          rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
        rw [this]
        calc x ^ j = 1 * x ^ j := (one_mul _).symm
          _ ≤ |(e j : ℝ)| * x ^ j := by gcongr
      -- the lower terms
      have hlow : ‖∑ i ∈ range j, (e i : ℂ) * (σ u) ^ i‖ ≤
          ((T : ℝ) - 1) * ∑ i ∈ range j, x ^ i := by
        calc ‖∑ i ∈ range j, (e i : ℂ) * (σ u) ^ i‖
            ≤ ∑ i ∈ range j, ‖(e i : ℂ) * (σ u) ^ i‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ range j, ((T : ℝ) - 1) * x ^ i := by
              refine sum_le_sum fun i _ => ?_
              rw [norm_mul, norm_pow, ← hx]
              have : ‖(e i : ℂ)‖ = |(e i : ℝ)| := by
                rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
              rw [this]
              exact mul_le_mul_of_nonneg_right (hcoef i) (pow_nonneg hx0 i)
          _ = ((T : ℝ) - 1) * ∑ i ∈ range j, x ^ i := by rw [mul_sum]
      have hgeom : (∑ i ∈ range j, x ^ i) * (x - 1) = x ^ j - 1 := geom_sum_mul x j
      have hsum0 : 0 ≤ ∑ i ∈ range j, x ^ i := sum_nonneg fun i _ => pow_nonneg hx0 i
      have hcontra : x ^ j ≤ x ^ j - 1 := by
        calc x ^ j ≤ ‖(e j : ℂ) * (σ u) ^ j‖ := hlead
          _ = ‖∑ i ∈ range j, (e i : ℂ) * (σ u) ^ i‖ := by rw [htop, norm_neg]
          _ ≤ ((T : ℝ) - 1) * ∑ i ∈ range j, x ^ i := hlow
          _ ≤ (x - 1) * ∑ i ∈ range j, x ^ i := by gcongr
          _ = x ^ j - 1 := by rw [mul_comm]; exact hgeom
      linarith

end SmallFree

/-! ### The additive part -/

section Additive

variable {K : Type*} [Field K] [DecidableEq K]

/-- The sets `∑_{i<j} u^i (A + A)`: `Σ_0 = {0}` and `Σ_{j+1} = (A + A) + u Σ_j`. -/
def rotSum (u : K) (A : Finset K) : ℕ → Finset K
  | 0 => {0}
  | j + 1 => (A + A) + (rotSum u A j).image (fun x => u * x)

/-- If `2A + uA` is covered by the translates of `A` by `F`, then `∑_{i<j} u^i (2A)` is
covered by `|F|^j` translates of `A`. -/
theorem rotSum_card_le {u : K} {A F : Finset K} (hA : (0 : K) ∈ A)
    (hF : (A + A) + A.image (fun x => u * x) ⊆ F + A) (j : ℕ) :
    #(rotSum u A j) ≤ #F ^ j * #A := by
  have key : ∀ j : ℕ, ∃ G : Finset K, #G ≤ #F ^ j ∧ rotSum u A j ⊆ G + A := by
    intro j
    induction j with
    | zero =>
      refine ⟨{0}, by simp, ?_⟩
      intro x hx
      have hx0 : x = 0 := by simpa [rotSum] using hx
      rw [hx0]
      exact mem_add.2 ⟨0, by simp, 0, hA, by simp⟩
    | succ j ih =>
      obtain ⟨G, hG, hsub⟩ := ih
      refine ⟨G.image (fun x => u * x) + F, ?_, ?_⟩
      · calc #(G.image (fun x => u * x) + F) ≤ #(G.image (fun x => u * x)) * #F :=
              card_add_le
          _ ≤ #G * #F := Nat.mul_le_mul_right _ card_image_le
          _ ≤ #F ^ j * #F := Nat.mul_le_mul_right _ hG
          _ = #F ^ (j + 1) := (pow_succ _ _).symm
      · intro x hx
        simp only [rotSum] at hx
        obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 hx
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
        obtain ⟨g, hg, a₃, ha₃, rfl⟩ := mem_add.1 (hsub hw)
        have hmem : y + u * a₃ ∈ F + A :=
          hF (mem_add.2 ⟨y, hy, u * a₃, mem_image.2 ⟨a₃, ha₃, rfl⟩, rfl⟩)
        obtain ⟨f, hf, a', ha', hfa⟩ := mem_add.1 hmem
        refine mem_add.2 ⟨u * g + f, mem_add.2 ⟨u * g, mem_image.2 ⟨g, hg, rfl⟩, f, hf, rfl⟩,
          a', ha', ?_⟩
        linear_combination hfa
  obtain ⟨G, hG, hsub⟩ := key j
  calc #(rotSum u A j) ≤ #(G + A) := card_le_card hsub
    _ ≤ #G * #A := card_add_le
    _ ≤ #F ^ j * #A := Nat.mul_le_mul_right _ hG

/-- The point `∑_{i<j} u^i (a + k_i s)`. -/
def rotPt (u a s : K) (j : ℕ) (k : ℕ → ℕ) : K :=
  ∑ i ∈ range j, u ^ i * (a + (k i : K) * s)

omit [DecidableEq K] in
theorem rotPt_succ (u a s : K) (j : ℕ) (k : ℕ → ℕ) :
    rotPt u a s (j + 1) k = (a + (k 0 : K) * s) + u * rotPt u a s j (fun i => k (i + 1)) := by
  unfold rotPt
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, one_mul]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring

theorem rotPt_mem {u a s : K} {A : Finset K} {T : ℕ}
    (hprog : ∀ k < T, a + (k : K) * s ∈ A + A) :
    ∀ (j : ℕ) (k : ℕ → ℕ), (∀ i < j, k i < T) → rotPt u a s j k ∈ rotSum u A j := by
  intro j
  induction j with
  | zero => intro k _; simp [rotPt, rotSum]
  | succ j ih =>
    intro k hk
    rw [rotPt_succ]
    simp only [rotSum]
    exact mem_add.2 ⟨_, hprog _ (hk 0 (Nat.succ_pos j)), _,
      mem_image.2 ⟨_, ih _ (fun i hi => hk (i + 1) (Nat.succ_lt_succ hi)), rfl⟩, rfl⟩

/-- The sums along the progression are distinct, so `∑_{i<j} u^i (2A)` has at least `T^j`
elements. -/
theorem pow_le_card_rotSum {u a s : K} {A : Finset K} {T : ℕ} (hs : s ≠ 0)
    (hprog : ∀ k < T, a + (k : K) * s ∈ A + A) (hfree : SmallFree u T) (j : ℕ) :
    T ^ j ≤ #(rotSum u A j) := by
  rcases Nat.eq_zero_or_pos T with hT0 | hTpos
  · rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; simp [rotSum]
    · rw [hT0, zero_pow hj.ne']; exact Nat.zero_le _
  -- the extension of a tuple by zero
  let ext : (Fin j → Fin T) → ℕ → ℕ := fun f i => if h : i < j then (f ⟨i, h⟩ : ℕ) else 0
  have hext : ∀ f i, ext f i < T := by
    intro f i
    simp only [ext]
    split_ifs with h
    · exact (f ⟨i, h⟩).2
    · exact hTpos
  have hcard : Fintype.card (Fin j → Fin T) = T ^ j := by simp
  rw [← hcard, ← card_univ]
  refine card_le_card_of_injOn (fun f => rotPt u a s j (ext f))
    (fun f _ => rotPt_mem hprog j (ext f) (fun i _ => hext f i)) ?_
  intro f _ f' _ hff'
  simp only at hff'
  -- the relation between the two tuples
  have hrel : ∑ i ∈ range j, (((ext f i : ℤ) - (ext f' i : ℤ) : ℤ) : K) * u ^ i = 0 := by
    have h1 : s * ∑ i ∈ range j, (((ext f i : ℤ) - (ext f' i : ℤ) : ℤ) : K) * u ^ i =
        rotPt u a s j (ext f) - rotPt u a s j (ext f') := by
      unfold rotPt
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      push_cast
      ring
    rw [hff', sub_self] at h1
    exact (mul_eq_zero.1 h1).resolve_left hs
  have hzero := hfree j (fun i => (ext f i : ℤ) - (ext f' i : ℤ)) (fun i => by
    have h1 := hext f i
    have h2 := hext f' i
    rw [abs_lt]
    constructor <;> omega) hrel
  funext i
  have hi := hzero i i.2
  have h3 : ext f i = ext f' i := by omega
  simp only [ext, i.2, ↓reduceDIte] at h3
  exact Fin.ext h3

/-- If `T^j ≤ F^j c` for every `j`, then `T ≤ F`. -/
theorem le_of_forall_pow_le_pow_mul {T F c : ℕ} (h : ∀ j : ℕ, T ^ j ≤ F ^ j * c) : T ≤ F := by
  by_contra hlt
  rw [not_le] at hlt
  rcases Nat.eq_zero_or_pos F with hF | hF
  · have := h 1
    rw [hF] at this
    simp only [pow_one, zero_mul, Nat.le_zero] at this
    omega
  · have hFr : (0 : ℝ) < F := by exact_mod_cast hF
    have hj := h (c * F)
    have hj' : ((T : ℝ)) ^ (c * F) ≤ (F : ℝ) ^ (c * F) * c := by exact_mod_cast hj
    have hT : (F : ℝ) + 1 ≤ T := by exact_mod_cast hlt
    have hpow : ((F : ℝ) + 1) ^ (c * F) ≤ (T : ℝ) ^ (c * F) :=
      pow_le_pow_left₀ (by positivity) hT _
    have hbern : 1 + ((c * F : ℕ) : ℝ) * (1 / (F : ℝ)) ≤ (1 + 1 / (F : ℝ)) ^ (c * F) :=
      one_add_mul_le_pow (by have : (0 : ℝ) ≤ 1 / (F : ℝ) := by positivity
                             linarith) _
    have hsplit : ((F : ℝ) + 1) ^ (c * F) = (F : ℝ) ^ (c * F) * (1 + 1 / (F : ℝ)) ^ (c * F) := by
      rw [← mul_pow]
      congr 1
      field_simp
    have hval : 1 + ((c * F : ℕ) : ℝ) * (1 / (F : ℝ)) = 1 + (c : ℝ) := by
      push_cast
      field_simp
    have hFpow : (0 : ℝ) < (F : ℝ) ^ (c * F) := by positivity
    have : (F : ℝ) ^ (c * F) * (1 + (c : ℝ)) ≤ (F : ℝ) ^ (c * F) * c := by
      calc (F : ℝ) ^ (c * F) * (1 + (c : ℝ))
          ≤ (F : ℝ) ^ (c * F) * (1 + 1 / (F : ℝ)) ^ (c * F) := by
            rw [← hval]; gcongr
        _ = ((F : ℝ) + 1) ^ (c * F) := hsplit.symm
        _ ≤ (T : ℝ) ^ (c * F) := hpow
        _ ≤ (F : ℝ) ^ (c * F) * c := hj'
    have := le_of_mul_le_mul_left this hFpow
    linarith

/-- **The overlap bound, additive form.** If `|V - V| ≤ K₀ |V|`, the set `2(V - V)`
contains the progression `a + k s`, `k < T`, with `s ≠ 0`, and `u` has no integer relation
with coefficients below `T`, then `T · |V ∩ (uV + t)|^7 ≤ 4^7 K₀^14 |V|^7`. -/
theorem overlap_pow_le {V : Finset K} {u t a s : K} {T : ℕ} {K₀ : ℝ}
    (hK₀ : (#(V - V) : ℝ) ≤ K₀ * #V) (hs : s ≠ 0)
    (hprog : ∀ k < T, a + (k : K) * s ∈ (V - V) + (V - V)) (hfree : SmallFree u T) :
    (T : ℝ) * (#(V ∩ V.image (fun x => u * x + t)) : ℝ) ^ 7 ≤
      4 ^ 7 * K₀ ^ 14 * (#V : ℝ) ^ 7 := by
  set W : Finset K := V.image (fun x => u * x + t) with hW
  set O : Finset K := V ∩ W with hO
  set uV : Finset K := V.image (fun x => u * x) with huV
  set A : Finset K := V - V with hA
  rcases Nat.eq_zero_or_pos #O with ho | ho
  · rw [ho]
    have : (0 : ℝ) ≤ 4 ^ 7 * K₀ ^ 14 * (#V : ℝ) ^ 7 := by
      have h14 : (0 : ℝ) ≤ K₀ ^ 14 := by positivity
      positivity
    simpa using this
  have hOne : O.Nonempty := card_pos.1 ho
  have hVne : V.Nonempty := hOne.mono inter_subset_left
  have hm : 0 < #V := card_pos.2 hVne
  have hom : #O ≤ #V := card_le_card inter_subset_left
  have hmr : (0 : ℝ) < #V := by exact_mod_cast hm
  have hor : (0 : ℝ) < #O := by exact_mod_cast ho
  have homr : (#O : ℝ) ≤ #V := by exact_mod_cast hom
  have h0A : (0 : K) ∈ A := by
    obtain ⟨v, hv⟩ := hVne
    exact mem_sub.2 ⟨v, hv, v, hv, sub_self v⟩
  -- `K₀ ≥ 1`
  have hVA : #V ≤ #A := card_le_card_sub_right hVne
  have hK1 : 1 ≤ K₀ := by
    have h1 : (#V : ℝ) ≤ K₀ * #V := le_trans (by exact_mod_cast hVA) hK₀
    by_contra hlt
    rw [not_le] at hlt
    nlinarith
  -- Step 1: the triangle inequality through the overlap
  have hstep1 : #(V - uV) * #O ≤ #A * #A := by
    have h1 := ruzsa_triangle_inequality_sub_sub_sub V O uV
    have h2 : #(V - O) ≤ #A := card_le_card (sub_subset_sub_left inter_subset_left)
    have h3 : #(uV - O) ≤ #A := by
      have hsub : uV - O ⊆ A.image (fun z => u * z - t) := by
        intro x hx
        obtain ⟨y, hy, z, hz, rfl⟩ := mem_sub.1 hx
        obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
        obtain ⟨z', hz', rfl⟩ := mem_image.1 (mem_of_mem_inter_right hz)
        exact mem_image.2 ⟨y' - z', mem_sub.2 ⟨y', hy', z', hz', rfl⟩, by ring⟩
      exact (card_le_card hsub).trans card_image_le
    calc #(V - uV) * #O ≤ #(V - O) * #(uV - O) := h1
      _ ≤ #A * #A := Nat.mul_le_mul h2 h3
  -- Step 2: the difference set of `S = V ∪ uV`
  set S : Finset K := V ∪ uV with hS
  have hSne : S.Nonempty := hVne.mono subset_union_left
  have hstep2 : #(S - S) ≤ 2 * #A + 2 * #(V - uV) := by
    have huu : #(uV - uV) ≤ #A := by
      have hsub : uV - uV ⊆ A.image (fun z => u * z) := by
        intro x hx
        obtain ⟨y, hy, z, hz, rfl⟩ := mem_sub.1 hx
        obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
        obtain ⟨z', hz', rfl⟩ := mem_image.1 hz
        exact mem_image.2 ⟨y' - z', mem_sub.2 ⟨y', hy', z', hz', rfl⟩, by ring⟩
      exact (card_le_card hsub).trans card_image_le
    have hneg : #(uV - V) = #(V - uV) := by
      rw [← card_neg (V - uV), neg_sub]
    have hsplit : S - S ⊆ (A ∪ (V - uV)) ∪ ((uV - V) ∪ (uV - uV)) := by
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_sub.1 hx
      rcases mem_union.1 hy with hy | hy <;> rcases mem_union.1 hz with hz | hz
      · exact mem_union_left _ (mem_union_left _ (mem_sub.2 ⟨y, hy, z, hz, rfl⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_sub.2 ⟨y, hy, z, hz, rfl⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_sub.2 ⟨y, hy, z, hz, rfl⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_sub.2 ⟨y, hy, z, hz, rfl⟩))
    calc #(S - S) ≤ #((A ∪ (V - uV)) ∪ ((uV - V) ∪ (uV - uV))) := card_le_card hsplit
      _ ≤ #(A ∪ (V - uV)) + #((uV - V) ∪ (uV - uV)) := card_union_le _ _
      _ ≤ (#A + #(V - uV)) + (#(uV - V) + #(uV - uV)) :=
          Nat.add_le_add (card_union_le _ _) (card_union_le _ _)
      _ ≤ 2 * #A + 2 * #(V - uV) := by rw [hneg]; omega
  -- Step 3: Plünnecke–Ruzsa
  have hstep3 : (#(4 • S - 3 • S) : ℝ) ≤ ((#(S - S) : ℝ) / #S) ^ 7 * #S := by
    have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hSne S 4 3
    have h' : ((#(4 • S - 3 • S) : ℚ≥0) : ℝ) ≤
        (((#(S - S) : ℚ≥0) / #S) ^ (4 + 3) * #S : ℚ≥0) := by exact_mod_cast h
    simpa using h'
  -- Step 4: `2A + uA + V ⊆ 4S - 3S`
  set X : Finset K := (A + A) + A.image (fun x => u * x) with hX
  have hstep4 : X + V ⊆ 4 • S - 3 • S := by
    have h4 : (4 : ℕ) • S = S + S + S + S := by
      rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, add_nsmul, add_nsmul, add_nsmul, one_nsmul]
    have h3 : (3 : ℕ) • S = S + S + S := by
      rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, add_nsmul, add_nsmul, one_nsmul]
    rw [h4, h3]
    intro x hx
    obtain ⟨y, hy, v₇, hv₇, rfl⟩ := mem_add.1 hx
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := mem_add.1 hy
    obtain ⟨y₃, hy₃, y₄, hy₄, rfl⟩ := mem_add.1 hy₁
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := mem_sub.1 hy₃
    obtain ⟨v₃, hv₃, v₄, hv₄, rfl⟩ := mem_sub.1 hy₄
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hy₂
    obtain ⟨v₅, hv₅, v₆, hv₆, rfl⟩ := mem_sub.1 hw
    have hVS : ∀ {v}, v ∈ V → v ∈ S := fun hv => mem_union_left _ hv
    have huS : ∀ {v}, v ∈ V → u * v ∈ S := fun hv => mem_union_right _ (mem_image.2 ⟨_, hv, rfl⟩)
    refine mem_sub.2 ⟨v₁ + v₃ + v₇ + u * v₅,
      add_mem_add (add_mem_add (add_mem_add (hVS hv₁) (hVS hv₃)) (hVS hv₇)) (huS hv₅),
      v₂ + v₄ + u * v₆, add_mem_add (add_mem_add (hVS hv₂) (hVS hv₄)) (huS hv₆), ?_⟩
    ring
  -- Step 5: the covering
  set Q : ℝ := (4 * K₀ ^ 2 * #V / #O) ^ 7 with hQ
  have hcov : (#(X + V) : ℝ) ≤ Q * #V := by
    have hσ : (#V : ℝ) ≤ #S := by exact_mod_cast card_le_card (subset_union_left (s₁ := V))
    have hσ0 : (0 : ℝ) < #S := hmr.trans_le hσ
    have hAr : (#A : ℝ) ≤ K₀ * #V := hK₀
    have h1r : (#(V - uV) : ℝ) * #O ≤ (K₀ * #V) * (K₀ * #V) := by
      have : ((#(V - uV) * #O : ℕ) : ℝ) ≤ ((#A * #A : ℕ) : ℝ) := by exact_mod_cast hstep1
      push_cast at this
      calc (#(V - uV) : ℝ) * #O ≤ (#A : ℝ) * #A := this
        _ ≤ (K₀ * #V) * (K₀ * #V) := by gcongr
    have hVuV : (#(V - uV) : ℝ) ≤ K₀ ^ 2 * (#V : ℝ) ^ 2 / #O := by
      rw [le_div_iff₀ hor]
      calc (#(V - uV) : ℝ) * #O ≤ (K₀ * #V) * (K₀ * #V) := h1r
        _ = K₀ ^ 2 * (#V : ℝ) ^ 2 := by ring
    have hD : (#(S - S) : ℝ) ≤ 4 * K₀ ^ 2 * (#V : ℝ) ^ 2 / #O := by
      have h2r : (#(S - S) : ℝ) ≤ 2 * #A + 2 * #(V - uV) := by exact_mod_cast hstep2
      have hK2 : K₀ ≤ K₀ ^ 2 := by nlinarith
      have hA2 : (#A : ℝ) ≤ K₀ ^ 2 * (#V : ℝ) ^ 2 / #O := by
        rw [le_div_iff₀ hor]
        calc (#A : ℝ) * #O ≤ (K₀ * #V) * #V := by gcongr
          _ ≤ (K₀ ^ 2 * #V) * #V := by gcongr
          _ = K₀ ^ 2 * (#V : ℝ) ^ 2 := by ring
      calc (#(S - S) : ℝ) ≤ 2 * #A + 2 * #(V - uV) := h2r
        _ ≤ 2 * (K₀ ^ 2 * (#V : ℝ) ^ 2 / #O) + 2 * (K₀ ^ 2 * (#V : ℝ) ^ 2 / #O) := by gcongr
        _ = 4 * K₀ ^ 2 * (#V : ℝ) ^ 2 / #O := by ring
    have hD0 : (0 : ℝ) ≤ #(S - S) := by positivity
    calc (#(X + V) : ℝ) ≤ #(4 • S - 3 • S) := by exact_mod_cast card_le_card hstep4
      _ ≤ ((#(S - S) : ℝ) / #S) ^ 7 * #S := hstep3
      _ = (#(S - S) : ℝ) ^ 7 / (#S : ℝ) ^ 6 := by field_simp
      _ ≤ (#(S - S) : ℝ) ^ 7 / (#V : ℝ) ^ 6 := by gcongr
      _ ≤ (4 * K₀ ^ 2 * (#V : ℝ) ^ 2 / #O) ^ 7 / (#V : ℝ) ^ 6 := by gcongr
      _ = Q * #V := by rw [hQ]; field_simp
  obtain ⟨F, -, hFQ, hFcov⟩ := ruzsa_covering_add hVne hcov
  -- Steps 6 and 7: the two counts of `∑_{i<j} u^i (2A)`
  have hall : ∀ j : ℕ, T ^ j ≤ #F ^ j * #A := fun j =>
    (pow_le_card_rotSum hs hprog hfree j).trans (rotSum_card_le h0A hFcov j)
  have hTF : T ≤ #F := le_of_forall_pow_le_pow_mul hall
  have hTQ : (T : ℝ) ≤ Q := le_trans (by exact_mod_cast hTF) hFQ
  calc (T : ℝ) * (#O : ℝ) ^ 7 ≤ Q * (#O : ℝ) ^ 7 := by gcongr
    _ = 4 ^ 7 * K₀ ^ 14 * (#V : ℝ) ^ 7 := by rw [hQ]; field_simp

end Additive

/-! ### Number fields: the denominator ideal and the height -/

section NumberField

open NumberField Module

variable (K : Type*) [Field K] [NumberField K]

/-- The denominator ideal of `u`: the integers `x` of `K` such that `x u` is an integer. -/
def denIdeal (u : K) : Ideal (𝓞 K) where
  carrier := {x | IsIntegral ℤ ((x : K) * u)}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    have h : ((a + b : 𝓞 K) : K) * u = (a : K) * u + (b : K) * u := by push_cast; ring
    rw [h]
    exact ha.add hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    have h : ((0 : 𝓞 K) : K) * u = 0 := by simp
    rw [h]
    exact isIntegral_zero
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have h : ((c • x : 𝓞 K) : K) * u = (c : K) * ((x : K) * u) := by
      rw [smul_eq_mul]; push_cast; ring
    rw [h]
    exact (RingOfIntegers.isIntegral_coe c).mul hx

variable {K}

omit [NumberField K] in
theorem mem_denIdeal {u : K} {x : 𝓞 K} : x ∈ denIdeal K u ↔ IsIntegral ℤ ((x : K) * u) :=
  Iff.rfl

theorem denIdeal_ne_bot (u : K) : denIdeal K u ≠ ⊥ := by
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := 𝓞 K) u
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyK : algebraMap (𝓞 K) K y ≠ 0 := by
    intro h
    exact hy0 ((map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).1 h)
  have hmem : y ∈ denIdeal K u := by
    rw [mem_denIdeal]
    have h : (y : K) * u = (x : K) := by
      rw [← hxy]
      exact mul_div_cancel₀ _ hyK
    rw [h]
    exact RingOfIntegers.isIntegral_coe x
  intro hbot
  rw [hbot] at hmem
  exact hy0 ((Submodule.mem_bot _).1 hmem)

/-- The leading coefficient of an integer relation satisfied by `u` clears the denominator
of `u`, so the norm of the denominator ideal is at most its `d`-th power. -/
theorem absNorm_denIdeal_le {u : K} {j : ℕ} {e : ℕ → ℤ} (hej : e j ≠ 0)
    (hsum : ∑ i ∈ range (j + 1), (e i : K) * u ^ i = 0) :
    Ideal.absNorm (denIdeal K u) ≤ (e j).natAbs ^ finrank ℚ K := by
  classical
  set p : Polynomial ℤ := ∑ i ∈ range (j + 1), Polynomial.monomial i (e i) with hp
  have hcoeff : ∀ n, p.coeff n = if n < j + 1 then e n else 0 := by
    intro n
    rw [hp, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq (range (j + 1)) n (fun i => e i)]
    simp only [mem_range]
  have hdeg : p.natDegree = j := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hcoeff, ite_eq_right (by omega)]
    · rw [hcoeff, ite_eq_left (by omega)]
      exact hej
  have hlead : p.leadingCoeff = e j := by
    rw [Polynomial.leadingCoeff, hdeg, hcoeff, ite_eq_left (by omega)]
  have haeval : Polynomial.aeval u p = 0 := by
    rw [hp, map_sum]
    simp only [Polynomial.aeval_monomial]
    simpa using hsum
  have hint : IsIntegral ℤ (p.leadingCoeff • u) := isIntegral_leadingCoeff_smul p u haeval
  have hmem : ((e j : ℤ) : 𝓞 K) ∈ denIdeal K u := by
    rw [mem_denIdeal]
    rw [hlead, zsmul_eq_mul] at hint
    simpa using hint
  have hle : Ideal.span {((e j : ℤ) : 𝓞 K)} ≤ denIdeal K u :=
    (Ideal.span_singleton_le_iff_mem _).2 hmem
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_singleton] at hdvd
  have hnorm : (Algebra.norm ℤ ((e j : ℤ) : 𝓞 K)).natAbs = (e j).natAbs ^ finrank ℚ K := by
    have h : ((e j : ℤ) : 𝓞 K) = algebraMap ℤ (𝓞 K) (e j) := by simp
    rw [h, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow]
  rw [hnorm] at hdvd
  exact Nat.le_of_dvd (pow_pos (Int.natAbs_pos.2 hej) _) hdvd

/-- If `T^d` is at most the norm of the denominator ideal, there is no relation. -/
theorem smallFree_of_pow_le_absNorm {u : K} {T : ℕ}
    (hT : T ^ finrank ℚ K ≤ Ideal.absNorm (denIdeal K u)) : SmallFree u T := by
  intro j
  induction j with
  | zero => intro e _ _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ j ih =>
    intro e he hsum i hi
    by_cases hej : e j = 0
    · rw [sum_range_succ, hej] at hsum
      simp only [Int.cast_zero, zero_mul, add_zero] at hsum
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact ih e he hsum i h
      · rw [h]; exact hej
    · exfalso
      have h1 := absNorm_denIdeal_le hej hsum
      have h2 : (e j).natAbs < T := by
        have h := he j
        rw [Int.abs_eq_natAbs] at h
        exact_mod_cast h
      have hd : finrank ℚ K ≠ 0 := (finrank_pos).ne'
      have h3 : (e j).natAbs ^ finrank ℚ K < T ^ finrank ℚ K := Nat.pow_lt_pow_left h2 hd
      omega

variable (K) in
/-- The height of the manuscript: `h(u) = log N(den u) + ∑_σ log⁺ |σ u|`, the sum over all
embeddings of `K` into `ℂ`. -/
noncomputable def rotHeight (u : K) : ℝ :=
  Real.log (Ideal.absNorm (denIdeal K u)) + ∑ σ : K →+* ℂ, Real.posLog ‖σ u‖

theorem rotHeight_nonneg (u : K) : 0 ≤ rotHeight K u := by
  unfold rotHeight
  have h1 : 0 ≤ Real.log (Ideal.absNorm (denIdeal K u)) := Real.log_natCast_nonneg _
  have h2 : 0 ≤ ∑ σ : K →+* ℂ, Real.posLog ‖σ u‖ :=
    sum_nonneg fun σ _ => Real.posLog_nonneg
  linarith

/-- Every `u` has no integer relation with coefficients below some `T ≥ e^{h(u)/(2d)} / 2`:
either the denominator or one embedding carries a share `h(u)/(2d)` of the height. -/
theorem exists_smallFree_of_height (u : K) :
    ∃ T : ℕ, 1 ≤ T ∧ Real.exp (rotHeight K u / (2 * finrank ℚ K)) / 2 ≤ T ∧ SmallFree u T := by
  set d : ℕ := finrank ℚ K with hd
  have hdpos : 0 < d := finrank_pos
  have hdr : (0 : ℝ) < d := by exact_mod_cast hdpos
  set Nd : ℕ := Ideal.absNorm (denIdeal K u) with hNd
  have hNd1 : 1 ≤ Nd :=
    Nat.one_le_iff_ne_zero.2 fun h => denIdeal_ne_bot u (Ideal.absNorm_eq_zero_iff.1 h)
  have hNdr : (1 : ℝ) ≤ Nd := by exact_mod_cast hNd1
  set ℓ : ℝ := Real.log Nd with hℓ
  set Sg : ℝ := ∑ σ : K →+* ℂ, Real.posLog ‖σ u‖ with hSg
  have hh : rotHeight K u = ℓ + Sg := rfl
  have hℓ0 : 0 ≤ ℓ := Real.log_natCast_nonneg _
  have key : ∀ x : ℝ, 1 ≤ x → x / 2 ≤ (⌊x⌋₊ : ℝ) ∧ 1 ≤ ⌊x⌋₊ := by
    intro x hx
    have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    have h2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
    have h3 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h1
    exact ⟨by linarith, h1⟩
  by_cases hc : Sg ≤ ℓ
  · -- the denominator carries half of the height
    set x : ℝ := (Nd : ℝ) ^ ((1 : ℝ) / d) with hx
    have hx1 : 1 ≤ x := Real.one_le_rpow hNdr (by positivity)
    obtain ⟨hfl, hfl1⟩ := key x hx1
    refine ⟨⌊x⌋₊, hfl1, ?_, smallFree_of_pow_le_absNorm ?_⟩
    · have hexp : Real.exp (rotHeight K u / (2 * d)) ≤ x := by
        rw [hx, Real.rpow_def_of_pos (by linarith), ← hℓ]
        apply Real.exp_le_exp.2
        rw [hh, div_le_iff₀ (by positivity)]
        have h : ℓ * (1 / (d : ℝ)) * (2 * d) = 2 * ℓ := by field_simp
        rw [h]
        linarith
      linarith
    · have h1 : ((⌊x⌋₊ : ℝ)) ^ d ≤ x ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) d
      have h2 : x ^ d = Nd := by
        rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        have h : (1 : ℝ) / d * (d : ℝ) = 1 := by field_simp
        rw [h, Real.rpow_one]
      have h3 : ((⌊x⌋₊ ^ d : ℕ) : ℝ) ≤ (Nd : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h3
  · -- one embedding carries a share of the other half
    rw [not_le] at hc
    have hcard : Fintype.card (K →+* ℂ) = d := NumberField.Embeddings.card K ℂ
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : K →+* ℂ, Sg / d ≤ Real.posLog ‖σ₀ u‖ := by
      by_contra hne
      have hne' : ∀ σ : K →+* ℂ, Real.posLog ‖σ u‖ < Sg / d := by
        intro σ
        by_contra h
        exact hne ⟨σ, not_lt.1 h⟩
      have hnonempty : (univ : Finset (K →+* ℂ)).Nonempty := by
        rw [univ_nonempty_iff]
        exact Fintype.card_pos_iff.1 (by rw [hcard]; exact hdpos)
      have hlt := sum_lt_sum_of_nonempty hnonempty (fun σ _ => hne' σ)
      rw [sum_const, card_univ, hcard, nsmul_eq_mul] at hlt
      have h2 : (d : ℝ) * (Sg / d) = Sg := by field_simp
      rw [h2] at hlt
      exact lt_irrefl _ hlt
    set x : ℝ := ‖σ₀ u‖ with hx
    have hx0 : 0 ≤ x := norm_nonneg _
    by_cases hx1 : 1 ≤ x
    · obtain ⟨hfl, hfl1⟩ := key x hx1
      refine ⟨⌊x⌋₊, hfl1, ?_, smallFree_of_le_norm σ₀ (Nat.floor_le hx0)⟩
      have hpl : Real.posLog x = Real.log x :=
        Real.posLog_eq_log (by rw [abs_of_nonneg hx0]; exact hx1)
      have hexp : Real.exp (rotHeight K u / (2 * d)) ≤ x := by
        rw [← Real.exp_log (by linarith : (0 : ℝ) < x)]
        apply Real.exp_le_exp.2
        rw [← hpl]
        refine le_trans ?_ hσ₀
        rw [hh, div_le_div_iff₀ (by positivity) hdr]
        nlinarith
      linarith
    · exfalso
      rw [not_le] at hx1
      have hpl : Real.posLog x = 0 :=
        (Real.posLog_eq_zero_iff x).2 (by rw [abs_of_nonneg hx0]; exact hx1.le)
      rw [hpl] at hσ₀
      have hSg0 : Sg ≤ 0 := by
        by_contra hpos
        rw [not_le] at hpos
        have : 0 < Sg / d := div_pos hpos hdr
        linarith
      linarith

variable [DecidableEq K]

/-- **Estimate (22.4) of the manuscript, with explicit constants.** If `|V - V| ≤ e^b |V|`
and `2(V - V)` contains a progression of length `N ≥ 1` with nonzero step, then for all `u`
and `t` in `K`

  `|V ∩ (uV + t)| ≤ |V| exp(2b + (15/7) log 2 − min(log N, h(u)) / (14 d))`. -/
theorem overlap_le_of_height {V : Finset K} (u t : K) {a s : K} {N : ℕ} {b : ℝ}
    (hb : (#(V - V) : ℝ) ≤ Real.exp b * #V) (hs : s ≠ 0) (hN : 1 ≤ N)
    (hprog : ∀ k < N, a + (k : K) * s ∈ (V - V) + (V - V)) :
    (#(V ∩ V.image (fun x => u * x + t)) : ℝ) ≤
      #V * Real.exp (2 * b + 15 / 7 * Real.log 2
        - min (Real.log N) (rotHeight K u) / (14 * finrank ℚ K)) := by
  set d : ℕ := finrank ℚ K with hd
  have hdpos : 0 < d := finrank_pos
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
  obtain ⟨Tu, hTu1, hTu, hfreeu⟩ := exists_smallFree_of_height u
  set T : ℕ := min N Tu with hT
  have hT1 : 1 ≤ T := le_min hN hTu1
  have hfree : SmallFree u T := hfreeu.mono (min_le_right _ _)
  have hprogT : ∀ k < T, a + (k : K) * s ∈ (V - V) + (V - V) :=
    fun k hk => hprog k (lt_of_lt_of_le hk (min_le_left _ _))
  have hmain := overlap_pow_le (t := t) hb hs hprogT hfree
  set o : ℝ := (#(V ∩ V.image (fun x => u * x + t)) : ℝ) with ho
  set m : ℝ := (#V : ℝ) with hm
  set μ : ℝ := min (Real.log N) (rotHeight K u) with hμ
  have ho0 : 0 ≤ o := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hμ0 : 0 ≤ μ := le_min (Real.log_natCast_nonneg N) (rotHeight_nonneg u)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  -- `exp(μ/(2d)) ≤ 2T`
  have hX : Real.exp (μ / (2 * d)) ≤ 2 * T := by
    have hTr : (T : ℝ) = min (N : ℝ) (Tu : ℝ) := by rw [hT]; exact Nat.cast_min _ _
    rw [hTr]
    rcases le_total (N : ℝ) (Tu : ℝ) with hle | hle
    · rw [min_eq_left hle]
      have h1 : μ / (2 * d) ≤ Real.log N :=
        (div_le_self hμ0 (by linarith)).trans (min_le_left _ _)
      have h2 : Real.exp (μ / (2 * d)) ≤ N := by
        calc Real.exp (μ / (2 * d)) ≤ Real.exp (Real.log N) := Real.exp_le_exp.2 h1
          _ = N := Real.exp_log hNr
      linarith
    · rw [min_eq_right hle]
      have h1 : Real.exp (μ / (2 * d)) ≤ Real.exp (rotHeight K u / (2 * d)) := by
        apply Real.exp_le_exp.2
        have h : μ ≤ rotHeight K u := min_le_right _ _
        gcongr
      linarith
  set X : ℝ := Real.exp (μ / (2 * d)) with hXdef
  have hXpos : 0 < X := Real.exp_pos _
  set E : ℝ := Real.exp (2 * b + 15 / 7 * Real.log 2 - μ / (14 * d)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  -- `E^7 = e^{14 b} 2^15 / X`
  have hE7 : E ^ 7 = Real.exp b ^ 14 * 2 ^ 15 / X := by
    have h7 : ((7 : ℕ) : ℝ) * (2 * b + 15 / 7 * Real.log 2 - μ / (14 * d)) =
        ((14 : ℕ) : ℝ) * b + ((15 : ℕ) : ℝ) * Real.log 2 - μ / (2 * d) := by
      push_cast
      field_simp
      ring
    rw [hE, ← Real.exp_natCast_mul, h7, Real.exp_sub, Real.exp_add, Real.exp_natCast_mul,
      Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  have h1 : o ^ 7 * X ≤ m ^ 7 * (Real.exp b ^ 14 * 2 ^ 15) := by
    calc o ^ 7 * X ≤ o ^ 7 * (2 * T) := by gcongr
      _ = 2 * (T * o ^ 7) := by ring
      _ ≤ 2 * (4 ^ 7 * Real.exp b ^ 14 * m ^ 7) := by gcongr
      _ = m ^ 7 * (Real.exp b ^ 14 * 2 ^ 15) := by ring
  have h2 : o ^ 7 ≤ (m * E) ^ 7 := by
    rw [mul_pow, hE7, ← mul_div_assoc, le_div_iff₀ hXpos]
    exact h1
  exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hm0 hE0) h2

/-- **Estimate (22.4) in the form of the manuscript**, with the constants `C = 4` and
`c = 1/14`: for `b ≥ 1`, `|V ∩ (uV + t)| ≤ |V| exp(4b − min(log N, h(u)) / (14 d))`. -/
theorem overlap_le_of_height' {V : Finset K} (u t : K) {a s : K} {N : ℕ} {b : ℝ} (hb1 : 1 ≤ b)
    (hb : (#(V - V) : ℝ) ≤ Real.exp b * #V) (hs : s ≠ 0) (hN : 1 ≤ N)
    (hprog : ∀ k < N, a + (k : K) * s ∈ (V - V) + (V - V)) :
    (#(V ∩ V.image (fun x => u * x + t)) : ℝ) ≤
      #V * Real.exp (4 * b - min (Real.log N) (rotHeight K u) / (14 * finrank ℚ K)) := by
  refine (overlap_le_of_height u t hb hs hN hprog).trans ?_
  have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  gcongr
  linarith

/-! ### Comparisons with a given displacement ratio

This is how Section 25.2 of the manuscript uses the estimate: a comparison of two segments
of `P` with displacement ratio `u` is fixed by its source displacement, which lies in
`U ∩ u⁻¹ U` for `U = P - P`, and by the first points of the two segments. -/

/-- The ordered pairs of segments `((p, q), (p', q'))` of `P` with `p' - q' = u (p - q)`. -/
def ratioPairs (P : Finset K) (u : K) : Finset ((K × K) × (K × K)) :=
  ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun c => c.2.1 - c.2.2 = u * (c.1.1 - c.1.2))

omit [NumberField K] in
theorem card_ratioPairs_le {P : Finset K} {u : K} (hu : u ≠ 0) :
    #(ratioPairs P u) ≤ #((P - P) ∩ (P - P).image (fun x => u * x)) * #P ^ 2 := by
  have hinj : Set.InjOn (fun c : (K × K) × (K × K) => ((c.2.1 - c.2.2, c.1.1), c.2.1))
      (ratioPairs P u : Set ((K × K) × (K × K))) := by
    rintro ⟨⟨p, q⟩, ⟨p', q'⟩⟩ hc ⟨⟨r, t⟩, ⟨r', t'⟩⟩ hc' h
    simp only [ratioPairs, coe_filter, mem_product, Set.mem_ofPred_eq] at hc hc'
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hq' : q' = t' := by rw [h3] at h1; linear_combination -h1
    have hq : q = t := by
      have e1 := hc.2
      have e2 := hc'.2
      have h4 : u * (p - q) = u * (r - t) := by rw [← e1, ← e2]; exact h1
      have h5 : p - q = r - t := mul_left_cancel₀ hu h4
      rw [h2] at h5
      linear_combination -h5
    simp only [Prod.mk.injEq]
    exact ⟨⟨h2, hq⟩, ⟨h3, hq'⟩⟩
  have hmaps : Set.MapsTo (fun c : (K × K) × (K × K) => ((c.2.1 - c.2.2, c.1.1), c.2.1))
      (ratioPairs P u : Set ((K × K) × (K × K)))
      ((((P - P) ∩ (P - P).image (fun x => u * x)) ×ˢ P) ×ˢ P : Finset ((K × K) × K)) := by
    rintro ⟨⟨p, q⟩, ⟨p', q'⟩⟩ hc
    simp only [ratioPairs, coe_filter, mem_product, Set.mem_ofPred_eq] at hc
    obtain ⟨⟨⟨hp, hq⟩, ⟨hp', hq'⟩⟩, hrel⟩ := hc
    simp only [coe_product, coe_inter, Set.mem_prod, Set.mem_inter_iff, mem_coe]
    refine ⟨⟨⟨sub_mem_sub hp' hq', ?_⟩, hp⟩, hp'⟩
    exact mem_image.2 ⟨p - q, sub_mem_sub hp hq, hrel.symm⟩
  calc #(ratioPairs P u)
      ≤ #((((P - P) ∩ (P - P).image (fun x => u * x)) ×ˢ P) ×ˢ P) :=
        card_le_card_of_injOn _ hmaps hinj
    _ = #((P - P) ∩ (P - P).image (fun x => u * x)) * #P ^ 2 := by
        rw [card_product, card_product]; ring

/-- The comparisons of segments of `P` whose displacement ratio is a given `u` of large
height are few: with `U = P - P`, `|U - U| ≤ e^b |U|` and a progression of length `N` in
`2(U - U)`, their number is at most `|U| exp(4b − min(log N, h(u)) / (14 d)) · |P|²`. -/
theorem card_ratioPairs_le_of_height {P : Finset K} {u : K} (hu : u ≠ 0) {a s : K} {N : ℕ}
    {b : ℝ} (hb1 : 1 ≤ b)
    (hb : (#((P - P) - (P - P)) : ℝ) ≤ Real.exp b * #(P - P)) (hs : s ≠ 0) (hN : 1 ≤ N)
    (hprog : ∀ k < N, a + (k : K) * s ∈ ((P - P) - (P - P)) + ((P - P) - (P - P))) :
    (#(ratioPairs P u) : ℝ) ≤
      #(P - P) * Real.exp (4 * b - min (Real.log N) (rotHeight K u) / (14 * finrank ℚ K))
        * (#P : ℝ) ^ 2 := by
  have h1 : (#(ratioPairs P u) : ℝ) ≤
      (#((P - P) ∩ (P - P).image (fun x => u * x)) : ℝ) * (#P : ℝ) ^ 2 := by
    exact_mod_cast card_ratioPairs_le hu
  have h2 := overlap_le_of_height' (V := P - P) u 0 hb1 hb hs hN hprog
  simp only [add_zero] at h2
  calc (#(ratioPairs P u) : ℝ)
      ≤ (#((P - P) ∩ (P - P).image (fun x => u * x)) : ℝ) * (#P : ℝ) ^ 2 := h1
    _ ≤ #(P - P) * Real.exp (4 * b - min (Real.log N) (rotHeight K u) / (14 * finrank ℚ K))
        * (#P : ℝ) ^ 2 := by gcongr

omit [NumberField K] in
/-- If `|P - P| ≤ e^κ |P|` then `U = P - P` has `|U - U| ≤ e^{4κ} |U|`
(Plünnecke–Ruzsa). -/
theorem card_sub_sub_sub_le {P : Finset K} {κ : ℝ} (hP : P.Nonempty)
    (hκ : (#(P - P) : ℝ) ≤ Real.exp κ * #P) :
    (#((P - P) - (P - P)) : ℝ) ≤ Real.exp (4 * κ) * #(P - P) := by
  have hn : (0 : ℝ) < #P := by exact_mod_cast card_pos.2 hP
  have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hP P 2 2
  have h' : ((#(2 • P - 2 • P) : ℚ≥0) : ℝ) ≤
      (((#(P - P) : ℚ≥0) / #P) ^ (2 + 2) * #P : ℚ≥0) := by exact_mod_cast h
  have h'' : (#(2 • P - 2 • P) : ℝ) ≤ ((#(P - P) : ℝ) / #P) ^ 4 * #P := by simpa using h'
  have hset : (P - P) - (P - P) = 2 • P - 2 • P := by
    rw [two_nsmul]
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_sub.1 hx
      obtain ⟨p, hp, q, hq, rfl⟩ := mem_sub.1 hy
      obtain ⟨p', hp', q', hq', rfl⟩ := mem_sub.1 hz
      exact mem_sub.2 ⟨p + q', add_mem_add hp hq', q + p', add_mem_add hq hp', by ring⟩
    · intro hx
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_sub.1 hx
      obtain ⟨p, hp, q', hq', rfl⟩ := mem_add.1 hy
      obtain ⟨q, hq, p', hp', rfl⟩ := mem_add.1 hz
      exact mem_sub.2 ⟨p - q, sub_mem_sub hp hq, p' - q', sub_mem_sub hp' hq', by ring⟩
  rw [hset]
  have hratio : (#(P - P) : ℝ) / #P ≤ Real.exp κ := by
    rw [div_le_iff₀ hn]; exact hκ
  have hratio0 : (0 : ℝ) ≤ (#(P - P) : ℝ) / #P := by positivity
  have hPU : (#P : ℝ) ≤ #(P - P) := by exact_mod_cast card_le_card_sub_right hP
  calc (#(2 • P - 2 • P) : ℝ) ≤ ((#(P - P) : ℝ) / #P) ^ 4 * #P := h''
    _ ≤ (Real.exp κ) ^ 4 * #(P - P) := by gcongr
    _ = Real.exp (4 * κ) * #(P - P) := by
        rw [← Real.exp_natCast_mul]; norm_num

/-- Section 25.2 of the manuscript, for one ratio, in the manuscript's parameters. With
`U = P - P`, `|U| ≤ e^κ |P|`, `κ ≥ 1` and a progression of length `N` in `2U`, the
comparisons of segments of `P` with displacement ratio `u ≠ 0` number at most
`|P|³ exp(11κ − min(log N, h(u)) / (14 d))`. -/
theorem card_ratioPairs_le_of_kappa {P : Finset K} {u : K} (hu : u ≠ 0) {a s : K} {N : ℕ}
    {κ : ℝ} (hκ1 : 1 ≤ κ) (hκ : (#(P - P) : ℝ) ≤ Real.exp κ * #P) (hs : s ≠ 0)
    (hN : 1 ≤ N) (hprog : ∀ k < N, a + (k : K) * s ∈ (P - P) + (P - P)) :
    (#(ratioPairs P u) : ℝ) ≤ (#P : ℝ) ^ 3 *
      Real.exp (11 * κ - min (Real.log N) (rotHeight K u) / (14 * finrank ℚ K)) := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp [ratioPairs]
  have hb := card_sub_sub_sub_le hP hκ
  have hprog' : ∀ k < N,
      a + (k : K) * s ∈ ((P - P) - (P - P)) + ((P - P) - (P - P)) := by
    intro k hk
    obtain ⟨y, hy, z, hz, hyz⟩ := mem_add.1 (hprog k hk)
    obtain ⟨p, hp⟩ := hP
    have h0 : (0 : K) ∈ P - P := mem_sub.2 ⟨p, hp, p, hp, sub_self p⟩
    rw [← hyz]
    exact add_mem_add (mem_sub.2 ⟨y, hy, 0, h0, sub_zero y⟩)
      (mem_sub.2 ⟨z, hz, 0, h0, sub_zero z⟩)
  have h1 : (#(ratioPairs P u) : ℝ) ≤
      (#((P - P) ∩ (P - P).image (fun x => u * x)) : ℝ) * (#P : ℝ) ^ 2 := by
    exact_mod_cast card_ratioPairs_le hu
  have h2 := overlap_le_of_height (V := P - P) u 0 hb hs hN hprog'
  simp only [add_zero] at h2
  have hlog2 : Real.log 2 ≤ 0.7 := by
    have := Real.log_two_lt_d9; linarith
  set m := min (Real.log N) (rotHeight K u) / (14 * finrank ℚ K) with hm
  have hexp : Real.exp (2 * (4 * κ) + 15 / 7 * Real.log 2 - m) * Real.exp κ ≤
      Real.exp (11 * κ - m) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith
  calc (#(ratioPairs P u) : ℝ)
      ≤ (#((P - P) ∩ (P - P).image (fun x => u * x)) : ℝ) * (#P : ℝ) ^ 2 := h1
    _ ≤ (#(P - P) * Real.exp (2 * (4 * κ) + 15 / 7 * Real.log 2 - m)) * (#P : ℝ) ^ 2 := by
        gcongr
    _ ≤ ((Real.exp κ * #P) * Real.exp (2 * (4 * κ) + 15 / 7 * Real.log 2 - m))
          * (#P : ℝ) ^ 2 := by gcongr
    _ = (#P : ℝ) ^ 3 * (Real.exp (2 * (4 * κ) + 15 / 7 * Real.log 2 - m) * Real.exp κ) := by
        ring
    _ ≤ (#P : ℝ) ^ 3 * Real.exp (11 * κ - m) := by gcongr

/-- Section 25.2 of the manuscript, the common final step: the ratios of a list `Us` whose
height is at least `H` contribute at most `|Us| · |P|³ exp(11κ − min(log N, H) / (14 d))`
comparisons in total. -/
theorem sum_card_ratioPairs_le {P Us : Finset K} {a s : K} {N : ℕ} {κ H : ℝ} (hκ1 : 1 ≤ κ)
    (hκ : (#(P - P) : ℝ) ≤ Real.exp κ * #P) (hs : s ≠ 0) (hN : 1 ≤ N)
    (hprog : ∀ k < N, a + (k : K) * s ∈ (P - P) + (P - P))
    (hUs : ∀ u ∈ Us, u ≠ 0 ∧ H ≤ rotHeight K u) :
    (∑ u ∈ Us, (#(ratioPairs P u) : ℝ)) ≤ #Us * ((#P : ℝ) ^ 3 *
      Real.exp (11 * κ - min (Real.log N) H / (14 * finrank ℚ K))) := by
  have hd : (0 : ℝ) < 14 * finrank ℚ K := by
    have : 0 < finrank ℚ K := finrank_pos
    positivity
  calc (∑ u ∈ Us, (#(ratioPairs P u) : ℝ))
      ≤ ∑ _u ∈ Us, ((#P : ℝ) ^ 3 *
          Real.exp (11 * κ - min (Real.log N) H / (14 * finrank ℚ K))) := by
        refine Finset.sum_le_sum fun u hu => ?_
        obtain ⟨hu0, huH⟩ := hUs u hu
        refine (card_ratioPairs_le_of_kappa hu0 hκ1 hκ hs hN hprog).trans ?_
        have hmin : min (Real.log N) H ≤ min (Real.log N) (rotHeight K u) :=
          min_le_min_left _ huH
        have hle : 11 * κ - min (Real.log N) (rotHeight K u) / (14 * finrank ℚ K) ≤
            11 * κ - min (Real.log N) H / (14 * finrank ℚ K) := by
          have := div_le_div_of_nonneg_right hmin hd.le
          linarith
        have hP3 : (0 : ℝ) ≤ (#P : ℝ) ^ 3 := by positivity
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle) hP3
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The same in the manuscript's ranges: at most `exp(R^1.1)` ratios of height at least
`R²`, `κ ≤ R^0.005`, degree at most `R^0.1`, a progression of length at least `exp(R²)`.
For `R ≥ 182^10` their comparisons number at most `|P|³ exp(−R^1.8)`, which is
`o(ω |P|³ R^(-100))` whenever `1/ω` is at most a fixed power of `R`. -/
theorem sum_card_ratioPairs_le_explicit {P Us : Finset K} {a s : K} {N : ℕ} {κ R : ℝ}
    (hR : (182 : ℝ) ^ 10 ≤ R) (hκ1 : 1 ≤ κ) (hκR : κ ≤ R ^ (0.005 : ℝ))
    (hκ : (#(P - P) : ℝ) ≤ Real.exp κ * #P) (hd : (finrank ℚ K : ℝ) ≤ R ^ (0.1 : ℝ))
    (hs : s ≠ 0) (hN : Real.exp (R ^ 2) ≤ N)
    (hprog : ∀ k < N, a + (k : K) * s ∈ (P - P) + (P - P))
    (hUs : ∀ u ∈ Us, u ≠ 0 ∧ R ^ 2 ≤ rotHeight K u)
    (hcard : (#Us : ℝ) ≤ Real.exp (R ^ (1.1 : ℝ))) :
    (∑ u ∈ Us, (#(ratioPairs P u) : ℝ)) ≤ (#P : ℝ) ^ 3 * Real.exp (-R ^ (1.8 : ℝ)) := by
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le (by positivity) hR
  have hR1 : (1 : ℝ) ≤ R := le_trans (by norm_num) hR
  have hx : (182 : ℝ) ≤ R ^ (0.1 : ℝ) := by
    have h1 : ((182 : ℝ) ^ (10 : ℕ)) ^ (0.1 : ℝ) ≤ R ^ (0.1 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hR (by norm_num)
    have h2 : ((182 : ℝ) ^ (10 : ℕ)) ^ (0.1 : ℝ) = 182 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [h2] at h1
  have h19 : R ^ (1.9 : ℝ) = R ^ (1.8 : ℝ) * R ^ (0.1 : ℝ) := by
    rw [← Real.rpow_add hR0]; norm_num
  have h2 : R ^ 2 = R ^ (1.9 : ℝ) * R ^ (0.1 : ℝ) := by
    rw [← Real.rpow_add hR0, ← Real.rpow_natCast]; norm_num
  have h11 : R ^ (1.1 : ℝ) ≤ R ^ (1.8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
  have h0005 : R ^ (0.005 : ℝ) ≤ R ^ (1.8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
  have h18pos : 0 < R ^ (1.8 : ℝ) := Real.rpow_pos_of_pos hR0 _
  have h19pos : 0 < R ^ (1.9 : ℝ) := Real.rpow_pos_of_pos hR0 _
  have hdpos : (0 : ℝ) < finrank ℚ K := by
    have : 0 < finrank ℚ K := finrank_pos
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hN
  have hN1 : 1 ≤ N := by
    have : 0 < N := by exact_mod_cast hNpos
    exact this
  have hlogN : R ^ 2 ≤ Real.log N := (Real.le_log_iff_exp_le hNpos).2 hN
  have hsave : R ^ (1.9 : ℝ) / 14 ≤ R ^ 2 / (14 * finrank ℚ K) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity), h2]
    nlinarith [mul_le_mul_of_nonneg_left hd h19pos.le]
  have hmul : R ^ (1.8 : ℝ) * 182 ≤ R ^ (1.8 : ℝ) * R ^ (0.1 : ℝ) :=
    mul_le_mul_of_nonneg_left hx h18pos.le
  have hP3 : (0 : ℝ) ≤ (#P : ℝ) ^ 3 := by positivity
  have hmain := sum_card_ratioPairs_le (K := K) hκ1 hκ hs hN1 hprog hUs
  rw [min_eq_right hlogN] at hmain
  calc (∑ u ∈ Us, (#(ratioPairs P u) : ℝ))
      ≤ #Us * ((#P : ℝ) ^ 3 * Real.exp (11 * κ - R ^ 2 / (14 * finrank ℚ K))) := hmain
    _ ≤ Real.exp (R ^ (1.1 : ℝ)) * ((#P : ℝ) ^ 3 *
          Real.exp (11 * R ^ (0.005 : ℝ) - R ^ (1.9 : ℝ) / 14)) := by
        gcongr
    _ = (#P : ℝ) ^ 3 * Real.exp (R ^ (1.1 : ℝ) + (11 * R ^ (0.005 : ℝ) - R ^ (1.9 : ℝ) / 14)) := by
        rw [Real.exp_add]; ring
    _ ≤ (#P : ℝ) ^ 3 * Real.exp (-R ^ (1.8 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hP3
        apply Real.exp_le_exp.2
        rw [h19]
        linarith

end NumberField

end ArithmeticRigidity.AssertionB
