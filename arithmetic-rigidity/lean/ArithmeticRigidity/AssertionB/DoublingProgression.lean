/-
Section 5.1 of Price's manuscript (Hexagon 2612.03581v1): estimate (5.3), the proper
progression of a set with small doubling, and with it the hypotheses (22.1) of
Proposition 22.1 from a bound for the difference set alone.

"For `U` finite with `κ ≥ 1`, `|U − U| ≤ e^κ |U|`, we will repeatedly use a proper symmetric
coset progression

`B = H + {∑ x_i β_i : x_i ∈ ℤ, |x_i| ≤ M_i} ⊆ 2(U − U)`, `U ⊆ A + 2B`, `A ⊆ U`,
`r ≪ κ⁶`, `|log(|B|/|U|)| + log(2|A|) ≪ κ⁶ log(2 + κ)`. (5.3)

Here `H` is a finite subgroup, trivial in torsion-free groups, the `M_i` are positive
integers, and properness means the parametrization including `H` is injective. Use the
Bogolyubov–Ruzsa theorem of Sanders [10, Theorem 1.1] with `U`, `−U` to get the progression,
rank and lower bound on `|B|`. The upper bounds on `|B|`, `|U + B|` follow by (5.2), and the
cover follows by (5.1)."

Here (5.1) is Ruzsa's covering lemma and (5.2) the Plünnecke–Ruzsa inequality; both are in
Mathlib. The theorem of Sanders is not, and it is a hypothesis here.

* `SandersBR K C`: **the Bogolyubov–Ruzsa theorem of Sanders** (T. Sanders, On the
  Bogolyubov–Ruzsa lemma, Anal. PDE 5 (2012), Theorem 1.1) for the additive group of the
  field `K`, with the constant `C`. The theorem: "Suppose that `G` is an Abelian group and
  `A, S ⊂ G` are finite non-empty sets such that `|A + S| ≤ K min{|A|, |S|}`. Then
  `(A − A) + (S − S)` contains a proper symmetric `d(K)`-dimensional coset progression `M`
  of size `exp(−h(K)) |A + S|`. Moreover, we may take `d(K) = O(log⁶ 2K)` and
  `h(K) = O(log⁶ 2K log 2 log 2K)`." A symmetric coset progression is a set
  `H + {x_1 l_1 + ⋯ + x_d l_d : |l_i| ≤ L_i}` with `H` a finite subgroup, and it is proper
  when the parametrization is injective. The additive group of a field of characteristic
  zero has no torsion, so there `H = 0`, and the theorem says that `SandersBR K C` holds
  with an absolute constant `C`. The widths `L_i` may be zero in `SandersBR`, which makes
  the hypothesis weaker.
* `Sanders`: the statement that `SandersBR ℂ C` holds for some `C ≥ 0`. `SandersBR.comap`:
  it gives `SandersBR K C` for every field `K` with a homomorphism into `ℂ`.
* `card_nsmul_sub_nsmul_le`: (5.2) in the form `|mU − nU| ≤ e^{(m+n)κ} |U|` when
  `|U − U| ≤ e^κ |U|`.
* `exists_cover_of_large_subset`: **the cover and the sizes of (5.3)** in any abelian
  group, for any set `B ⊆ 2(U − U)` with `|B| ≥ e^{−h} |U|`: there is `A ⊆ U` with
  `U ⊆ A + (B − B)`, `|log(|B|/|U|)| ≤ max(4κ, h)` and `log(2|A|) ≤ log 2 + 5κ + h`. That
  `B` is a progression is not used.
* `neg_prog`, `prog_sub_prog`: a progression is symmetric, so `B − B = B + B = 2B`.
  `prog_comp_of_width_zero`: the generators of width 0 can be dropped.
  `ne_zero_of_injOn`: a generator of positive width of a proper progression is not 0.
* `exists_progression_of_doubling`: **estimate (5.3)** with its constants: for
  `s = κ + log 2`, a proper progression `B` with `M_i ≥ 1`, `β_i ≠ 0`, `B ⊆ 2(U − U)`,
  `U ⊆ A + 2B`, `A ⊆ U`, `r ≤ C s⁶` and
  `|log(|B|/|U|)| + log(2|A|) ≤ 9κ + log 2 + 2 C s⁶ log(2s)`.
  `exists_progression_of_doubling'`: for `κ ≥ 1` these are `r ≤ 25 C κ⁶` and
  `(100 C + 10) κ⁶ log(2 + κ)`, the form of the manuscript.
  `exists_progression_of_doubling_pow`: if `κ ≤ t` and `225 C + 20 ≤ t³`, then
  `r + |log(|B|/|U|)| + log(2|A|) ≤ t^10`.
* `exists_progressionHyp_of_doubling`: **the hypotheses (22.1) from the doubling bound**:
  if `|P − P| ≤ exp(R^0.001) |P|`, `R ≥ 1` and `225 C + 20 ≤ R^0.003`, there are `β`, `M`
  and `A ⊆ P` with `ProgressionHyp P β M A R`.
* `admitsBox_of_doubling`, `admitsBox_of_guthKatz_of_sanders`: **Proposition 22.1 with the
  doubling bound in place of (22.1)**: the statement of `admitsBox_of_guthKatz`
  (`BoxFromRotations.lean`) with the hypothesis `|P − P| ≤ exp(R^0.001) |P|` in place of
  the progression, on the theorems of Guth and Katz and of Sanders.

In the manuscript the progression of (22.1) is that of (21.1), and the proof of
Proposition 21.1 ends: "Relabeling sizes and taking a fresh proper progression from (5.3)
now proves (21.1)." The bound for the difference set comes there from Proposition 18.1.
Section 31.1 takes the data of (22.1) from (5.3) in the same way.

Not covered: (5.3) for a group with torsion, where `H` is not trivial (Section 12.1 uses
it in a finite group), and for groups that are not given inside a field.
-/
import ArithmeticRigidity.AssertionB.BoxFromRotations

open Finset Module NumberField
open scoped Pointwise NNRat

namespace ArithmeticRigidity.AssertionB

/-! ### The cover and the sizes, in an abelian group -/

section Group

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- **The Plünnecke–Ruzsa inequality** (5.2) in the form used here: if `|U − U| ≤ e^κ |U|`
then `|mU − nU| ≤ e^{(m+n)κ} |U|`. -/
theorem card_nsmul_sub_nsmul_le {U : Finset G} {κ : ℝ} (hU : U.Nonempty)
    (hκ : (#(U - U) : ℝ) ≤ Real.exp κ * #U) (m n : ℕ) :
    (#(m • U - n • U) : ℝ) ≤ Real.exp ((m + n : ℕ) * κ) * #U := by
  have hn : (0 : ℝ) < #U := by exact_mod_cast card_pos.2 hU
  have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hU U m n
  have h' : ((#(m • U - n • U) : ℚ≥0) : ℝ) ≤
      (((#(U - U) : ℚ≥0) / #U) ^ (m + n) * #U : ℚ≥0) := by exact_mod_cast h
  have h'' : (#(m • U - n • U) : ℝ) ≤ ((#(U - U) : ℝ) / #U) ^ (m + n) * #U := by
    simpa using h'
  have hq : (#(U - U) : ℝ) / #U ≤ Real.exp κ := by rwa [div_le_iff₀ hn]
  calc (#(m • U - n • U) : ℝ) ≤ ((#(U - U) : ℝ) / #U) ^ (m + n) * #U := h''
    _ ≤ Real.exp κ ^ (m + n) * #U := by gcongr
    _ = Real.exp ((m + n : ℕ) * κ) * #U := by rw [Real.exp_natCast_mul]

/-- `(U − U) + (U − U) = 2U − 2U`. -/
theorem sub_add_sub_eq_nsmul (U : Finset G) : (U - U) + (U - U) = 2 • U - 2 • U := by
  rw [two_nsmul, sub_add_sub_comm]

/-- `U + ((U − U) + (U − U)) = 3U − 2U`. -/
theorem add_sub_add_sub_eq_nsmul (U : Finset G) :
    U + ((U - U) + (U - U)) = 3 • U - 2 • U := by
  have h3 : (3 : ℕ) • U = U + (U + U) := by
    rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, add_nsmul, add_nsmul, one_nsmul, add_assoc]
  rw [h3, two_nsmul, sub_add_sub_comm, ← add_sub_assoc]

/-- **The cover and the sizes of (5.3).** If `|U − U| ≤ e^κ |U|`, and `B ⊆ 2(U − U)` has
`|B| ≥ e^{−h} |U|`, then some `A ⊆ U` has `U ⊆ A + (B − B)`, with
`|log(|B|/|U|)| ≤ max(4κ, h)` and `log(2|A|) ≤ log 2 + 5κ + h`. -/
theorem exists_cover_of_large_subset {U B : Finset G} {κ h : ℝ} (hU : U.Nonempty)
    (hκ : (#(U - U) : ℝ) ≤ Real.exp κ * #U) (hB : B ⊆ (U - U) + (U - U))
    (hlarge : Real.exp (-h) * #U ≤ #B) :
    ∃ A ⊆ U, A.Nonempty ∧ U ⊆ A + (B - B) ∧
      |Real.log (#B / #U)| ≤ max (4 * κ) h ∧
      Real.log (2 * #A) ≤ Real.log 2 + 5 * κ + h := by
  have hn : (0 : ℝ) < #U := by exact_mod_cast card_pos.2 hU
  have hBpos : (0 : ℝ) < #B := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hn) hlarge
  have hBne : B.Nonempty := card_pos.1 (by exact_mod_cast hBpos)
  have hB4 : (#B : ℝ) ≤ Real.exp (4 * κ) * #U := by
    have h1 := card_nsmul_sub_nsmul_le hU hκ 2 2
    rw [← sub_add_sub_eq_nsmul] at h1
    have h2 : (#B : ℝ) ≤ #((U - U) + (U - U)) := by exact_mod_cast card_le_card hB
    have h3 : ((2 + 2 : ℕ) : ℝ) * κ = 4 * κ := by norm_num
    rw [h3] at h1
    exact h2.trans h1
  have hUB : (#(U + B) : ℝ) ≤ Real.exp (5 * κ + h) * #B := by
    have h1 := card_nsmul_sub_nsmul_le hU hκ 3 2
    rw [← add_sub_add_sub_eq_nsmul] at h1
    have h2 : (#(U + B) : ℝ) ≤ #(U + ((U - U) + (U - U))) := by
      exact_mod_cast card_le_card (add_subset_add_left hB)
    have h3 : ((3 + 2 : ℕ) : ℝ) * κ = 5 * κ := by norm_num
    rw [h3] at h1
    have h4 : (#U : ℝ) ≤ Real.exp h * #B := by
      have h5 := mul_le_mul_of_nonneg_left hlarge (Real.exp_pos h).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h5
    calc (#(U + B) : ℝ) ≤ Real.exp (5 * κ) * #U := h2.trans h1
      _ ≤ Real.exp (5 * κ) * (Real.exp h * #B) :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ = Real.exp (5 * κ + h) * #B := by rw [Real.exp_add, mul_assoc]
  obtain ⟨F, hFU, hFK, hFcov⟩ := ruzsa_covering_add hBne hUB
  have hFne : F.Nonempty := by
    obtain ⟨u, hu⟩ := hU
    obtain ⟨a, ha, -, -, -⟩ := mem_add.1 (hFcov hu)
    exact ⟨a, ha⟩
  refine ⟨F, hFU, hFne, hFcov, ?_, ?_⟩
  · rw [abs_le]
    constructor
    · have h1 : Real.exp (-h) ≤ #B / #U := by rwa [le_div_iff₀ hn]
      have h2 : -h ≤ Real.log (#B / #U) := (Real.le_log_iff_exp_le (div_pos hBpos hn)).2 h1
      linarith [le_max_right (4 * κ) h]
    · have h1 : (#B : ℝ) / #U ≤ Real.exp (4 * κ) := by rwa [div_le_iff₀ hn]
      exact ((Real.log_le_iff_le_exp (div_pos hBpos hn)).2 h1).trans (le_max_left _ _)
  · have hF0 : (0 : ℝ) < #F := by exact_mod_cast card_pos.2 hFne
    have h1 : 2 * (#F : ℝ) ≤ 2 * Real.exp (5 * κ + h) :=
      mul_le_mul_of_nonneg_left hFK (by norm_num)
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, ← add_assoc] at h2

end Group

/-! ### Progressions -/

section Progression

variable {K : Type*} [CommRing K] [DecidableEq K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A progression is symmetric. -/
theorem neg_prog (β : ι → K) (M : ι → ℕ) : -prog β M = prog β M := by
  have key : ∀ y ∈ prog β M, -y ∈ prog β M := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_prog.1 hy
    refine mem_prog.2 ⟨-x, fun i => by rw [Pi.neg_apply, abs_neg]; exact hx i, ?_⟩
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.neg_apply, Int.cast_neg, neg_mul]
  ext y
  rw [Finset.mem_neg]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact key z hz
  · intro hy
    exact ⟨-y, key y hy, neg_neg y⟩

/-- For a progression `B`, `B − B = B + B`. -/
theorem prog_sub_prog (β : ι → K) (M : ι → ℕ) : prog β M - prog β M = prog β M + prog β M := by
  rw [sub_eq_add_neg, neg_prog]

omit [DecidableEq K] in
/-- A generator of positive width of a proper progression is not zero. -/
theorem ne_zero_of_injOn {β : ι → K} {M : ι → ℕ}
    (hinj : Set.InjOn (fun x : ι → ℤ => ∑ i, (x i : K) * β i) (intBox M : Set (ι → ℤ)))
    {i : ι} (hM : 1 ≤ M i) : β i ≠ 0 := by
  intro h0
  have h1 : (Pi.single i 1 : ι → ℤ) ∈ (intBox M : Set (ι → ℤ)) := by
    rw [Finset.mem_coe, mem_intBox]
    intro j
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, abs_one]
      exact_mod_cast hM
    · rw [Pi.single_eq_of_ne hj, abs_zero]
      exact_mod_cast Nat.zero_le _
  have h2 : (0 : ι → ℤ) ∈ (intBox M : Set (ι → ℤ)) := by
    rw [Finset.mem_coe, mem_intBox]
    intro j
    rw [Pi.zero_apply, abs_zero]
    exact_mod_cast Nat.zero_le _
  have heq : (fun x : ι → ℤ => ∑ j, (x j : K) * β j) (Pi.single i 1) =
      (fun x : ι → ℤ => ∑ j, (x j : K) * β j) 0 := by
    have hz : ∀ x : ι → ℤ, (∀ j, j ≠ i → x j = 0) → ∑ j, (x j : K) * β j = 0 := by
      intro x hx
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = i
      · rw [hj, h0, mul_zero]
      · rw [hx j hj, Int.cast_zero, zero_mul]
    beta_reduce
    rw [hz (Pi.single i 1) fun j hj => Pi.single_eq_of_ne hj _, hz 0 fun j _ => rfl]
  have h3 := congrFun (hinj h1 h2 heq) i
  rw [Pi.single_eq_same, Pi.zero_apply] at h3
  exact one_ne_zero h3

variable {ι' : Type*} [Fintype ι'] [DecidableEq ι']

omit [DecidableEq K] [DecidableEq ι] [DecidableEq ι'] in
/-- A sum over the larger index set is the sum over the smaller one when the vector
vanishes outside its image. -/
theorem sum_comp_of_injective (β : ι → K) {f : ι' → ι} (hf : Function.Injective f)
    {l : ι → ℤ} (hl : ∀ i, i ∉ Set.range f → l i = 0) :
    ∑ j, (l (f j) : K) * β (f j) = ∑ i, (l i : K) * β i :=
  Fintype.sum_of_injective f hf _ _
    (fun i hi => by rw [hl i hi, Int.cast_zero, zero_mul]) fun _ => rfl

/-- **The generators of width 0 can be dropped.** If `f` is injective and every index
outside its image has width 0, the progression of `β ∘ f` and `M ∘ f` is that of `β` and
`M`, and it is proper if that one is. -/
theorem prog_comp_of_width_zero (β : ι → K) (M : ι → ℕ) {f : ι' → ι}
    (hf : Function.Injective f) (h0 : ∀ i, i ∉ Set.range f → M i = 0) :
    prog (β ∘ f) (M ∘ f) = prog β M ∧
      (Set.InjOn (fun x : ι → ℤ => ∑ i, (x i : K) * β i) (intBox M : Set (ι → ℤ)) →
        Set.InjOn (fun x : ι' → ℤ => ∑ j, (x j : K) * (β ∘ f) j)
          (intBox (M ∘ f) : Set (ι' → ℤ))) := by
  -- the extension of a vector by zero
  have hext : ∀ l' : ι' → ℤ, (∀ j, |l' j| ≤ (M (f j) : ℤ)) →
      (∀ i, |Function.extend f l' 0 i| ≤ (M i : ℤ)) ∧
      (∀ i, i ∉ Set.range f → Function.extend f l' 0 i = 0) ∧
      ∀ j, Function.extend f l' 0 (f j) = l' j := by
    intro l' hl'
    refine ⟨fun i => ?_, fun i hi => ?_, fun j => hf.extend_apply l' 0 j⟩
    · by_cases hi : i ∈ Set.range f
      · obtain ⟨j, rfl⟩ := hi
        rw [hf.extend_apply]
        exact hl' j
      · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, abs_zero]
        exact_mod_cast Nat.zero_le _
    · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply]
  have hzero : ∀ l : ι → ℤ, (∀ i, |l i| ≤ (M i : ℤ)) → ∀ i, i ∉ Set.range f → l i = 0 := by
    intro l hl i hi
    have h1 := hl i
    rw [h0 i hi] at h1
    exact abs_eq_zero.1 (le_antisymm (by exact_mod_cast h1) (abs_nonneg _))
  refine ⟨?_, ?_⟩
  · ext y
    rw [mem_prog, mem_prog]
    constructor
    · rintro ⟨l', hl', rfl⟩
      obtain ⟨h1, h2, h3⟩ := hext l' hl'
      refine ⟨Function.extend f l' 0, h1, ?_⟩
      rw [← sum_comp_of_injective β hf h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h3, Function.comp_apply]
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l ∘ f, fun j => hl (f j), sum_comp_of_injective β hf (hzero l hl)⟩
  · intro hinj l₁ hl₁ l₂ hl₂ heq
    rw [Finset.mem_coe, mem_intBox] at hl₁ hl₂
    obtain ⟨h1, h2, h3⟩ := hext l₁ hl₁
    obtain ⟨h1', h2', h3'⟩ := hext l₂ hl₂
    have hsum : ∀ l' : ι' → ℤ, (∀ i, i ∉ Set.range f → Function.extend f l' 0 i = 0) →
        (∀ j, Function.extend f l' 0 (f j) = l' j) →
        ∑ i, ((Function.extend f l' 0 i : ℤ) : K) * β i = ∑ j, (l' j : K) * (β ∘ f) j := by
      intro l' ha hb
      rw [← sum_comp_of_injective β hf ha]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hb, Function.comp_apply]
    have hE : Function.extend f l₁ 0 = Function.extend f l₂ 0 := by
      refine hinj (by rw [Finset.mem_coe, mem_intBox]; exact h1)
        (by rw [Finset.mem_coe, mem_intBox]; exact h1') ?_
      beta_reduce
      rw [hsum l₁ h2 h3, hsum l₂ h2' h3']
      exact heq
    funext j
    rw [← h3 j, ← h3' j, hE]

end Progression

/-! ### The theorem of Sanders, and estimate (5.3) -/

section Sanders

variable {K : Type*} [Field K] [DecidableEq K]

/-- **The Bogolyubov–Ruzsa theorem of Sanders** for the additive group of the field `K`,
with the constant `C`: if `A` and `S` are finite and not empty and
`|A + S| ≤ Q min(|A|, |S|)`, then `(A − A) + (S − S)` contains a proper progression
`{∑ l_i x_i : |l_i| ≤ N_i}` of rank `r ≤ C log⁶(2Q)` and of size at least
`exp(−C log⁶(2Q) log(2 log(2Q))) |A + S|`. It is a hypothesis in this project. -/
def SandersBR (K : Type*) [Field K] [DecidableEq K] (C : ℝ) : Prop :=
  ∀ (A S : Finset K) (Q : ℝ), A.Nonempty → S.Nonempty →
    (#(A + S) : ℝ) ≤ Q * min (#A : ℝ) #S →
    ∃ (r : ℕ) (x : Fin r → K) (N : Fin r → ℕ),
      (r : ℝ) ≤ C * Real.log (2 * Q) ^ 6 ∧
      Set.InjOn (fun l : Fin r → ℤ => ∑ i, (l i : K) * x i) (intBox N : Set (Fin r → ℤ)) ∧
      prog x N ⊆ (A - A) + (S - S) ∧
      Real.exp (-(C * Real.log (2 * Q) ^ 6 * Real.log (2 * Real.log (2 * Q)))) * #(A + S) ≤
        #(prog x N)

/-- **The theorem of Sanders** for finite sets of complex numbers, with some constant. -/
def Sanders : Prop := ∃ C : ℝ, 0 ≤ C ∧ SandersBR ℂ C

/-- The image of a difference of finite sets under a ring homomorphism. -/
theorem image_sub_ringHom {K' : Type*} [Field K'] [DecidableEq K'] (f : K →+* K')
    (s t : Finset K) : (s - t).image f = s.image f - t.image f :=
  Finset.image_image₂_distrib <| map_sub f

/-- The theorem of Sanders for a field `K'` gives it for every field `K` with a
homomorphism into `K'`. -/
theorem SandersBR.comap {K' : Type*} [Field K'] [DecidableEq K'] {C : ℝ}
    (h : SandersBR K' C) (f : K →+* K') : SandersBR K C := by
  intro A S Q hA hS hQ
  have hf := f.injective
  have hadd : (A + S).image f = A.image f + S.image f := Finset.image_add f
  have hcard : #(A.image f + S.image f) = #(A + S) := by
    rw [← hadd, card_image_of_injective _ hf]
  obtain ⟨r, x, N, hr, hinj, hsub, hsize⟩ := h (A.image f) (S.image f) Q (hA.image f)
    (hS.image f) (by
      rw [hcard, card_image_of_injective _ hf, card_image_of_injective _ hf]
      exact hQ)
  have htarget : (A.image f - A.image f) + (S.image f - S.image f) =
      ((A - A) + (S - S)).image f := by
    rw [Finset.image_add, image_sub_ringHom, image_sub_ringHom]
  rw [htarget] at hsub
  have hx : ∀ i, 1 ≤ N i → ∃ b : K, f b = x i := by
    intro i hi
    have hmem : x i ∈ prog x N := by
      refine mem_prog.2 ⟨Pi.single i 1, fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj
          rw [Pi.single_eq_same, abs_one]
          exact_mod_cast hi
        · rw [Pi.single_eq_of_ne hj, abs_zero]
          exact_mod_cast Nat.zero_le _
      · rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same, Int.cast_one, one_mul]
        · intro j _ hj
          rw [Pi.single_eq_of_ne hj, Int.cast_zero, zero_mul]
        · intro hi'
          exact absurd (Finset.mem_univ i) hi'
    obtain ⟨b, -, hb⟩ := mem_image.1 (hsub hmem)
    exact ⟨b, hb⟩
  choose! b hb using hx
  let β : Fin r → K := fun i => if 1 ≤ N i then b i else 0
  have hβ : ∀ l : Fin r → ℤ, (∀ i, |l i| ≤ (N i : ℤ)) →
      f (∑ i, (l i : K) * β i) = ∑ i, (l i : K') * x i := by
    intro l hl
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_intCast]
    by_cases hi : 1 ≤ N i
    · have h1 : β i = b i := by simp only [β, hi, ↓reduceIte]
      rw [h1, hb i hi]
    · have hN : N i = 0 := by omega
      have h1 := hl i
      rw [hN] at h1
      have h2 : l i = 0 := abs_eq_zero.1 (le_antisymm (by exact_mod_cast h1) (abs_nonneg _))
      rw [h2, Int.cast_zero, zero_mul, zero_mul]
  have himage : (prog β N).image f = prog x N := by
    ext y
    rw [mem_image, mem_prog]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨l, hl, rfl⟩ := mem_prog.1 hz
      exact ⟨l, hl, (hβ l hl).symm⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨_, mem_prog.2 ⟨l, hl, rfl⟩, hβ l hl⟩
  refine ⟨r, β, N, hr, ?_, ?_, ?_⟩
  · intro l hl l' hl' heq
    rw [Finset.mem_coe, mem_intBox] at hl hl'
    refine hinj (by rw [Finset.mem_coe, mem_intBox]; exact hl)
      (by rw [Finset.mem_coe, mem_intBox]; exact hl') ?_
    beta_reduce at heq ⊢
    rw [← hβ l hl, ← hβ l' hl', heq]
  · intro y hy
    have h1 : f y ∈ prog x N := by
      rw [← himage]
      exact mem_image_of_mem f hy
    obtain ⟨z, hz, hzy⟩ := mem_image.1 (hsub h1)
    rwa [← hf hzy]
  · rw [← himage, card_image_of_injective _ hf, hcard] at hsize
    exact hsize

/-- **Estimate (5.3).** If `|U − U| ≤ e^κ |U|`, there are a proper progression `B` with
positive widths and nonzero generators, and a set `A ⊆ U`, with `B ⊆ 2(U − U)` and
`U ⊆ A + 2B`, of rank `r ≤ C s⁶` and with
`|log(|B|/|U|)| + log(2|A|) ≤ 9κ + log 2 + 2 C s⁶ log(2s)`, where `s = κ + log 2`. -/
theorem exists_progression_of_doubling {C : ℝ} (hC : 0 ≤ C) (hS : SandersBR K C)
    {U : Finset K} {κ : ℝ} (hU : U.Nonempty) (hκ : (#(U - U) : ℝ) ≤ Real.exp κ * #U) :
    ∃ (r : ℕ) (β : Fin r → K) (M : Fin r → ℕ) (A : Finset K),
      (∀ i, 1 ≤ M i) ∧ (∀ i, β i ≠ 0) ∧
      Set.InjOn (fun x : Fin r → ℤ => ∑ i, (x i : K) * β i) (intBox M : Set (Fin r → ℤ)) ∧
      prog β M ⊆ (U - U) + (U - U) ∧ U ⊆ A + (prog β M + prog β M) ∧ A ⊆ U ∧ A.Nonempty ∧
      (r : ℝ) ≤ C * (κ + Real.log 2) ^ 6 ∧
      |Real.log (#(prog β M) / #U)| + Real.log (2 * #A) ≤
        9 * κ + Real.log 2 +
          2 * (C * (κ + Real.log 2) ^ 6 * Real.log (2 * (κ + Real.log 2))) := by
  have hn : (0 : ℝ) < #U := by exact_mod_cast card_pos.2 hU
  have hUU : (#U : ℝ) ≤ #(U - U) := by exact_mod_cast card_le_card_sub_self
  have hκ0 : 0 ≤ κ := by
    have h1 : (1 : ℝ) * #U ≤ Real.exp κ * #U := by rw [one_mul]; exact hUU.trans hκ
    have h2 : (1 : ℝ) ≤ Real.exp κ := le_of_mul_le_mul_right h1 hn
    rwa [Real.one_le_exp_iff] at h2
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hsum : U + -U = U - U := (sub_eq_add_neg U U).symm
  obtain ⟨r, x, N, hr, hinj, hsub, hsize⟩ := hS U (-U) (Real.exp κ) hU hU.neg (by
    rw [hsum, card_neg, min_self]
    exact hκ)
  have hlog : Real.log (2 * Real.exp κ) = κ + Real.log 2 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, add_comm]
  rw [hlog, hsum] at hsize
  rw [hlog] at hr
  rw [neg_sub_neg] at hsub
  set s : ℝ := κ + Real.log 2 with hs
  have hs1 : (1 : ℝ) ≤ 2 * s := by linarith
  set h : ℝ := C * s ^ 6 * Real.log (2 * s) with hh
  have hh0 : 0 ≤ h := by
    have : 0 ≤ Real.log (2 * s) := Real.log_nonneg hs1
    positivity
  have hlarge : Real.exp (-h) * #U ≤ #(prog x N) :=
    (mul_le_mul_of_nonneg_left hUU (Real.exp_pos _).le).trans hsize
  obtain ⟨A, hAU, hAne, hcov, hlogB, hlogA⟩ := exists_cover_of_large_subset hU hκ hsub hlarge
  rw [prog_sub_prog] at hcov
  -- drop the generators of width 0
  let e := Fintype.equivFin {i : Fin r // 1 ≤ N i}
  let f : Fin (Fintype.card {i : Fin r // 1 ≤ N i}) → Fin r := fun j => (e.symm j).1
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have h0 : ∀ i, i ∉ Set.range f → N i = 0 := by
    intro i hi
    by_contra hne
    have h1 : 1 ≤ N i := Nat.one_le_iff_ne_zero.2 hne
    refine hi ⟨e ⟨i, h1⟩, ?_⟩
    simp only [f, Equiv.symm_apply_apply]
  obtain ⟨hprog, hinj'⟩ := prog_comp_of_width_zero x N hf h0
  have hpos : ∀ j, 1 ≤ (N ∘ f) j := fun j => (e.symm j).2
  refine ⟨_, x ∘ f, N ∘ f, A, hpos, fun j => ne_zero_of_injOn (hinj' hinj) (hpos j),
    hinj' hinj, ?_, ?_, hAU, hAne, ?_, ?_⟩
  · rw [hprog]
    exact hsub
  · rw [hprog]
    exact hcov
  · have h1 : Fintype.card {i : Fin r // 1 ≤ N i} ≤ r := by
      have := Fintype.card_subtype_le fun i : Fin r => 1 ≤ N i
      rwa [Fintype.card_fin] at this
    exact (by exact_mod_cast h1 : ((Fintype.card {i : Fin r // 1 ≤ N i} : ℕ) : ℝ) ≤ r).trans hr
  · rw [hprog]
    have h1 : max (4 * κ) h ≤ 4 * κ + h := max_le (by linarith) (by linarith)
    linarith

/-- For `κ ≥ 1` and `s = κ + log 2`: `s⁶ ≤ 25 κ⁶`, `log(2s) ≤ 2 log(2 + κ)`,
`log(2 + κ) ≥ 1`. -/
theorem doubling_arith {κ : ℝ} (hκ : 1 ≤ κ) :
    (κ + Real.log 2) ^ 6 ≤ 25 * κ ^ 6 ∧
      Real.log (2 * (κ + Real.log 2)) ≤ 2 * Real.log (2 + κ) ∧ 1 ≤ Real.log (2 + κ) := by
  have hl2 : Real.log 2 ≤ 0.7 := by
    have := Real.log_two_lt_d9
    linarith
  have hl0 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : κ + Real.log 2 ≤ 1.7 * κ := by linarith
    calc (κ + Real.log 2) ^ 6 ≤ (1.7 * κ) ^ 6 := pow_le_pow_left₀ (by linarith) h1 6
      _ = (1.7 : ℝ) ^ 6 * κ ^ 6 := mul_pow _ _ _
      _ ≤ 25 * κ ^ 6 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · have h1 : 2 * (κ + Real.log 2) ≤ (2 + κ) ^ 2 := by nlinarith
    have h2 := Real.log_le_log (by linarith) h1
    rwa [Real.log_pow, Nat.cast_ofNat] at h2
  · rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith

/-- **Estimate (5.3) in the form of the manuscript**, for `κ ≥ 1`: `r ≤ 25 C κ⁶` and
`|log(|B|/|U|)| + log(2|A|) ≤ (100 C + 10) κ⁶ log(2 + κ)`. -/
theorem exists_progression_of_doubling' {C : ℝ} (hC : 0 ≤ C) (hS : SandersBR K C)
    {U : Finset K} {κ : ℝ} (hU : U.Nonempty) (hκ1 : 1 ≤ κ)
    (hκ : (#(U - U) : ℝ) ≤ Real.exp κ * #U) :
    ∃ (r : ℕ) (β : Fin r → K) (M : Fin r → ℕ) (A : Finset K),
      (∀ i, 1 ≤ M i) ∧ (∀ i, β i ≠ 0) ∧
      Set.InjOn (fun x : Fin r → ℤ => ∑ i, (x i : K) * β i) (intBox M : Set (Fin r → ℤ)) ∧
      prog β M ⊆ (U - U) + (U - U) ∧ U ⊆ A + (prog β M + prog β M) ∧ A ⊆ U ∧ A.Nonempty ∧
      (r : ℝ) ≤ 25 * C * κ ^ 6 ∧
      |Real.log (#(prog β M) / #U)| + Real.log (2 * #A) ≤
        (100 * C + 10) * κ ^ 6 * Real.log (2 + κ) := by
  obtain ⟨r, β, M, A, h1, h2, h3, h4, h5, h6, h7, hr, hsz⟩ :=
    exists_progression_of_doubling hC hS hU hκ
  obtain ⟨ha, hb, hc⟩ := doubling_arith hκ1
  have hl2 : Real.log 2 ≤ 0.7 := by
    have := Real.log_two_lt_d9
    linarith
  have hκ6 : κ ≤ κ ^ 6 := by
    calc κ = κ ^ 1 := (pow_one κ).symm
      _ ≤ κ ^ 6 := pow_le_pow_right₀ hκ1 (by norm_num)
  have hκ60 : (0 : ℝ) ≤ κ ^ 6 := by positivity
  have hs0 : (0 : ℝ) ≤ (κ + Real.log 2) ^ 6 := by positivity
  have hlog0 : 0 ≤ Real.log (2 * (κ + Real.log 2)) :=
    Real.log_nonneg (by
      have := Real.log_two_gt_d9
      linarith)
  refine ⟨r, β, M, A, h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
  · calc (r : ℝ) ≤ C * (κ + Real.log 2) ^ 6 := hr
      _ ≤ C * (25 * κ ^ 6) := mul_le_mul_of_nonneg_left ha hC
      _ = 25 * C * κ ^ 6 := by ring
  · have hmain : C * (κ + Real.log 2) ^ 6 * Real.log (2 * (κ + Real.log 2)) ≤
        C * (25 * κ ^ 6) * (2 * Real.log (2 + κ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha hC) hb hlog0 (by positivity)
    have hsmall : 9 * κ + Real.log 2 ≤ 10 * κ ^ 6 * Real.log (2 + κ) := by
      have h10 : 10 * κ ^ 6 * 1 ≤ 10 * κ ^ 6 * Real.log (2 + κ) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      linarith
    calc |Real.log (#(prog β M) / #U)| + Real.log (2 * #A)
        ≤ 9 * κ + Real.log 2 +
          2 * (C * (κ + Real.log 2) ^ 6 * Real.log (2 * (κ + Real.log 2))) := hsz
      _ ≤ 10 * κ ^ 6 * Real.log (2 + κ) +
          2 * (C * (25 * κ ^ 6) * (2 * Real.log (2 + κ))) := by linarith
      _ = (100 * C + 10) * κ ^ 6 * Real.log (2 + κ) := by ring

/-- **Estimate (5.3) with one parameter.** If `|U − U| ≤ e^t |U|` with `t ≥ 1` and
`225 C + 20 ≤ t³`, then the progression and the set `A` of (5.3) have
`r + |log(|B|/|U|)| + log(2|A|) ≤ t^10`. -/
theorem exists_progression_of_doubling_pow {C : ℝ} (hC : 0 ≤ C) (hS : SandersBR K C)
    {U : Finset K} {t : ℝ} (hU : U.Nonempty) (ht1 : 1 ≤ t) (ht : 225 * C + 20 ≤ t ^ 3)
    (hκ : (#(U - U) : ℝ) ≤ Real.exp t * #U) :
    ∃ (r : ℕ) (β : Fin r → K) (M : Fin r → ℕ) (A : Finset K),
      (∀ i, 1 ≤ M i) ∧ (∀ i, β i ≠ 0) ∧
      Set.InjOn (fun x : Fin r → ℤ => ∑ i, (x i : K) * β i) (intBox M : Set (Fin r → ℤ)) ∧
      prog β M ⊆ (U - U) + (U - U) ∧ U ⊆ A + (prog β M + prog β M) ∧ A ⊆ U ∧ A.Nonempty ∧
      (r : ℝ) + |Real.log (#(prog β M) / #U)| + Real.log (2 * #A) ≤ t ^ 10 := by
  obtain ⟨r, β, M, A, h1, h2, hinj, hsub, hcov, hAU, hAne, hr, hsz⟩ :=
    exists_progression_of_doubling' hC hS hU ht1 hκ
  refine ⟨r, β, M, A, h1, h2, hinj, hsub, hcov, hAU, hAne, ?_⟩
  have hlog : Real.log (2 + t) ≤ 2 * t := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + t by linarith)
    linarith
  have ht6 : (0 : ℝ) ≤ t ^ 6 := by positivity
  have ht67 : t ^ 6 ≤ t ^ 7 := pow_le_pow_right₀ ht1 (by norm_num)
  have hA : (100 * C + 10) * t ^ 6 * Real.log (2 + t) ≤ (100 * C + 10) * t ^ 6 * (2 * t) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have hB : 25 * C * t ^ 6 ≤ 25 * C * t ^ 7 := mul_le_mul_of_nonneg_left ht67 (by positivity)
  have hE : (100 * C + 10) * t ^ 6 * (2 * t) = (200 * C + 20) * t ^ 7 := by ring
  calc (r : ℝ) + |Real.log (#(prog β M) / #U)| + Real.log (2 * #A)
      ≤ 25 * C * t ^ 7 + (200 * C + 20) * t ^ 7 := by linarith
    _ = (225 * C + 20) * t ^ 7 := by ring
    _ ≤ t ^ 3 * t ^ 7 := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = t ^ 10 := by ring

/-- **The hypotheses (22.1) from the doubling bound.** If `|P − P| ≤ exp(R^0.001) |P|`,
`R ≥ 1` and `225 C + 20 ≤ R^0.003`, then there are a progression and a set `A ⊆ P` that
satisfy (22.1) with the parameter `R`. -/
theorem exists_progressionHyp_of_doubling {C : ℝ} (hC : 0 ≤ C) (hS : SandersBR K C)
    {P : Finset K} {R : ℝ} (hR1 : 1 ≤ R) (hR : 225 * C + 20 ≤ R ^ (0.003 : ℝ))
    (hP : P.Nonempty) (hdoub : (#(P - P) : ℝ) ≤ Real.exp (R ^ (0.001 : ℝ)) * #P) :
    ∃ (r : ℕ) (β : Fin r → K) (M : Fin r → ℕ) (A : Finset K),
      ProgressionHyp P β M A R ∧ A ⊆ P := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = R ^ (0.001 : ℝ) := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by
    rw [ht]
    exact Real.one_le_rpow hR1 (by norm_num)
  have h3 : t ^ 3 = R ^ (0.003 : ℝ) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hR0]
    norm_num
  have h10 : t ^ 10 = R ^ (0.01 : ℝ) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hR0]
    norm_num
  have h5 : t ≤ R ^ (0.005 : ℝ) := by
    rw [ht]
    exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
  rw [← ht] at hdoub
  rw [← h3] at hR
  obtain ⟨r, β, M, A, h1, h2, hinj, hsub, hcov, hAP, -, hrank⟩ :=
    exists_progression_of_doubling_pow hC hS hP ht1 hR hdoub
  refine ⟨r, β, M, A, ⟨h1, h2, hinj, hsub, hcov, ?_, ?_⟩, hAP⟩
  · exact hdoub.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h5) (Nat.cast_nonneg _))
  · rw [Fintype.card_fin, ← h10]
    exact hrank

end Sanders

/-! ### Proposition 22.1 with the doubling bound in place of the progression -/

section Headline

/-- **Proposition 22.1, first conclusion, with the doubling bound in place of (22.1).**
The statement of `admitsBox_of_guthKatz` in which the progression, its cover and its sizes
are replaced by the bound `|P − P| ≤ exp(R^0.001) |P|`, for a number field `K` for which the
theorem of Sanders holds with the constant `Csa`. -/
theorem admitsBox_of_doubling.{u, w} (hGK : GuthKatz) {Csa : ℝ} (hCsa : 0 ≤ Csa)
    (Cs C₀ C₁ c₂ A₁ : ℝ) {ε : ℝ} (hε : 0 < ε) (hC₁ : 0 < C₁) :
    ∃ R₀ : ℝ, ∀ (K : Type u) [Field K] [NumberField K] [DecidableEq K] (γ : Type w)
      [DecidableEq γ] (emb : K →+* ℂ) (P : Finset K) (R ω θ D : ℝ)
      (pass S : Finset (K × K)) (col : K × K → γ) (T : Finset K),
      SandersBR K Csa → R₀ ≤ R → R ≤ Real.log (2 * #P) ^ (0.01 : ℝ) →
      (finrank ℚ K : ℝ) ≤ A₁ * Real.log R ^ 2 →
      (#(P - P) : ℝ) ≤ Real.exp (R ^ (0.001 : ℝ)) * #P →
      SieveHyp emb P R ω C₁ C₀ θ c₂ D pass S col T →
      D ≤ Cs * #P / Real.sqrt (Real.log (2 * #P)) →
      ∀ b : ℝ, b * C₁ ≤ θ - ε →
        ∃ S' ⊆ P.image emb, b * #P ≤ #S' ∧
          AdmitsBoxCounted S' #P (R ^ 20) (rotFieldC emb P R) := by
  obtain ⟨R₀, hR₀⟩ := admitsBox_of_guthKatz.{u, 0, w} hGK Cs C₀ C₁ c₂ A₁ hε hC₁
  refine ⟨max R₀ (max 1 ((225 * Csa + 20) ^ ((0.003 : ℝ)⁻¹))), ?_⟩
  intro K _ _ _ γ _ emb P R ω θ D pass S col T hSa hR hRL hdeg hdoub hsieve hD b hb
  have hR₀' : R₀ ≤ R := (le_max_left _ _).trans hR
  have hR1 : 1 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hR3 : (225 * Csa + 20) ^ ((0.003 : ℝ)⁻¹) ≤ R :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have h0 : (0 : ℝ) ≤ 225 * Csa + 20 := by positivity
  have hthr : 225 * Csa + 20 ≤ R ^ (0.003 : ℝ) := by
    calc 225 * Csa + 20 = ((225 * Csa + 20) ^ ((0.003 : ℝ)⁻¹)) ^ (0.003 : ℝ) :=
          (Real.rpow_inv_rpow h0 (by norm_num)).symm
      _ ≤ R ^ (0.003 : ℝ) := Real.rpow_le_rpow (by positivity) hR3 (by norm_num)
  have hP : P.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, card_empty, Nat.cast_zero, mul_zero, Real.log_zero,
      Real.zero_rpow (by norm_num)] at hRL
    linarith
  obtain ⟨r, β, M, A, hprog, -⟩ :=
    exists_progressionHyp_of_doubling hCsa hSa hR1 hthr hP hdoub
  exact hR₀ K (Fin r) γ emb P β M A R ω θ D pass S col T hR₀' hRL hdeg hprog hsieve hD b hb

/-- **Proposition 22.1, first conclusion, on the theorems of Guth and Katz and of Sanders**,
with the doubling bound in place of (22.1). -/
theorem admitsBox_of_guthKatz_of_sanders.{u, w} (hGK : GuthKatz) (hSa : Sanders)
    (Cs C₀ C₁ c₂ A₁ : ℝ) {ε : ℝ} (hε : 0 < ε) (hC₁ : 0 < C₁) :
    ∃ R₀ : ℝ, ∀ (K : Type u) [Field K] [NumberField K] [DecidableEq K] (γ : Type w)
      [DecidableEq γ] (emb : K →+* ℂ) (P : Finset K) (R ω θ D : ℝ)
      (pass S : Finset (K × K)) (col : K × K → γ) (T : Finset K),
      R₀ ≤ R → R ≤ Real.log (2 * #P) ^ (0.01 : ℝ) →
      (finrank ℚ K : ℝ) ≤ A₁ * Real.log R ^ 2 →
      (#(P - P) : ℝ) ≤ Real.exp (R ^ (0.001 : ℝ)) * #P →
      SieveHyp emb P R ω C₁ C₀ θ c₂ D pass S col T →
      D ≤ Cs * #P / Real.sqrt (Real.log (2 * #P)) →
      ∀ b : ℝ, b * C₁ ≤ θ - ε →
        ∃ S' ⊆ P.image emb, b * #P ≤ #S' ∧
          AdmitsBoxCounted S' #P (R ^ 20) (rotFieldC emb P R) := by
  obtain ⟨Csa, hCsa, hS⟩ := hSa
  obtain ⟨R₀, hR₀⟩ := admitsBox_of_doubling.{u, w} hGK hCsa Cs C₀ C₁ c₂ A₁ hε hC₁
  exact ⟨R₀, fun K _ _ _ γ _ emb P R ω θ D pass S col T =>
    hR₀ K γ emb P R ω θ D pass S col T (hS.comap emb)⟩

end Headline

end ArithmeticRigidity.AssertionB
