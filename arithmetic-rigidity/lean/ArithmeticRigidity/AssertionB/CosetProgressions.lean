/-
Estimate (5.3) of Price's manuscript (Hexagon 2612.03581v1) in an abelian group with torsion, as
Section 12.1 uses it, and the coordinates without long directions.

"For `U` finite with `κ ≥ 1`, `|U − U| ≤ e^κ |U|`, we will repeatedly use a proper symmetric
coset progression `B = H + {∑ x_i β_i : x_i ∈ ℤ, |x_i| ≤ M_i} ⊆ 2(U − U)`, `U ⊆ A + 2B`,
`A ⊆ U`, `r ≪ κ⁶`, `|log(|B|/|U|)| + log(2|A|) ≪ κ⁶ log(2 + κ)`. (5.3) Here `H` is a finite
subgroup, trivial in torsion-free groups, the `M_i` are positive integers, and properness means
the parametrization including `H` is injective. Use the Bogolyubov–Ruzsa theorem of Sanders
[10, Theorem 1.1] with `U`, `−U` to get the progression, rank and lower bound on `|B|`."
(Section 5.1)

"12.1. Long directions. Use the extraction (11.1). For each source label set `X = X_ρ` take the
progression of (5.3) in its finite additive group,
`B = H₀ + {∑_{j=1}^k a_j z_j : a_j ∈ ℤ, |a_j| ≤ M_j} ⊆ 2(X − X)`, `X ⊆ A + 2B`.
We have `k + log(2|A|) ≪_C (1 + w)⁷`. [...] For the joint test let `M` be the product of all the
rational primes in the list. Call a generator long if `M_j ≥ M`. In each scalar coordinate at
least one long generator or element of `H₀` is nonzero. Otherwise its projection has log size at
most `log |A| + k log(5M) = o(H)`, contrary to Section 11." (Section 12.1)

THIS FILE (Claude).
* `cprog β M`: the progression `{∑ l_i β_i : |l_i| ≤ M_i}` in an abelian group (integer
  multiples); `IsSubgroupSet H`: a finite set containing `0` and the differences of its elements.
* `SandersAb C`: **the Bogolyubov–Ruzsa theorem of Sanders** (T. Sanders, On the Bogolyubov–Ruzsa
  lemma, Anal. PDE 5 (2012), Theorem 1.1) in every abelian group, with the constant `C`. It is a
  hypothesis of the project; `SandersGroups` says that it holds for some `C ≥ 0`.
* `eq_zero_of_mem_complex`, `sandersBR_of_sandersAb`, `sanders_of_sandersGroups`: a finite
  subgroup of `ℂ` is `0`, so `SandersAb C` gives the statement `SandersBR ℂ C` used so far, and
  `SandersGroups` gives `Sanders`. With this file one hypothesis on Sanders's theorem remains.
* `exists_cosetProg_of_doubling`: **estimate (5.3) in an abelian group**: a subgroup `H`, a
  progression `P` of rank `r ≤ C s⁶`, `s = κ + log 2`, with `H + P ⊆ 2(U − U)`, and `A ⊆ U` with
  `U ⊆ A + ((H + P) − (H + P))` and `log(2|A|) ≤ log 2 + 5κ + C s⁶ log(2s)`.
* `card_image_le_of_short`: **a coordinate without long directions**: if an additive map `π`
  kills `H` and every generator of width at least `Mℓ`, then `|π U| ≤ |A| (4Mℓ + 1)^r`, at
  most `|A| (5Mℓ)^r` as in the manuscript when `Mℓ ≥ 1`.
-/
import ArithmeticRigidity.AssertionB.DoublingProgression

open Finset
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

section CosetProg

variable {G : Type*} [AddCommGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The progression `{∑_i l_i β_i : |l_i| ≤ M_i}` of an abelian group. -/
def cprog [DecidableEq G] (β : ι → G) (M : ι → ℕ) : Finset G :=
  (intBox M).image fun l => ∑ i, l i • β i

theorem mem_cprog [DecidableEq G] {β : ι → G} {M : ι → ℕ} {y : G} :
    y ∈ cprog β M ↔ ∃ l : ι → ℤ, (∀ i, |l i| ≤ M i) ∧ ∑ i, l i • β i = y := by
  simp only [cprog, mem_image, mem_intBox]

/-- A finite set that contains `0` and the differences of its elements: a finite subgroup. -/
def IsSubgroupSet (H : Finset G) : Prop := 0 ∈ H ∧ ∀ a ∈ H, ∀ b ∈ H, a - b ∈ H

theorem IsSubgroupSet.neg_mem {H : Finset G} (hH : IsSubgroupSet H) {a : G} (ha : a ∈ H) :
    -a ∈ H := by
  have := hH.2 0 hH.1 a ha
  rwa [zero_sub] at this

theorem IsSubgroupSet.add_mem {H : Finset G} (hH : IsSubgroupSet H) {a b : G} (ha : a ∈ H)
    (hb : b ∈ H) : a + b ∈ H := by
  have := hH.2 a ha (-b) (hH.neg_mem hb)
  rwa [sub_neg_eq_add] at this

theorem IsSubgroupSet.nsmul_mem {H : Finset G} (hH : IsSubgroupSet H) {a : G} (ha : a ∈ H)
    (n : ℕ) : n • a ∈ H := by
  induction n with
  | zero => rw [zero_smul]; exact hH.1
  | succ n ih => rw [succ_nsmul]; exact hH.add_mem ih ha

theorem IsSubgroupSet.zsmul_mem {H : Finset G} (hH : IsSubgroupSet H) {a : G} (ha : a ∈ H)
    (n : ℤ) : n • a ∈ H := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [natCast_zsmul]; exact hH.nsmul_mem ha k
  · rw [neg_smul, natCast_zsmul]; exact hH.neg_mem (hH.nsmul_mem ha k)

theorem IsSubgroupSet.sum_mem {H : Finset G} (hH : IsSubgroupSet H) {κ : Type*} (s : Finset κ)
    {f : κ → G} (hf : ∀ i ∈ s, f i ∈ H) : ∑ i ∈ s, f i ∈ H := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact hH.1
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact hH.add_mem (hf i (mem_insert_self i s)) (ih fun j hj => hf j (mem_insert_of_mem hj))

/-- The negation of a difference set. -/
theorem neg_sub_neg_finset [DecidableEq G] (U : Finset G) : -U - -U = U - U := by
  ext y
  simp only [mem_sub, mem_neg]
  constructor
  · rintro ⟨a, ⟨a', ha', rfl⟩, b, ⟨b', hb', rfl⟩, rfl⟩
    exact ⟨b', hb', a', ha', by abel⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨-b, ⟨b, hb, rfl⟩, -a, ⟨a, ha, rfl⟩, by abel⟩

end CosetProg

/-- **The Bogolyubov–Ruzsa theorem of Sanders** in every abelian group, with the constant `C`
(T. Sanders, On the Bogolyubov–Ruzsa lemma, Anal. PDE 5 (2012), Theorem 1.1: "Suppose that `G`
is an Abelian group and `A, S ⊂ G` are finite non-empty sets such that
`|A + S| ≤ K min{|A|, |S|}`. Then `(A − A) + (S − S)` contains a proper symmetric
`d(K)`-dimensional coset progression `M` of size `exp(−h(K)) |A + S|`. Moreover, we may take
`d(K) = O(log⁶ 2K)` and `h(K) = O(log⁶ 2K log 2 log 2K)`."). A coset progression is a set
`H + {x_1 l_1 + ⋯ + x_d l_d : |l_i| ≤ L_i}` with `H` a subgroup, here a finite one since it lies
in a finite set, and it is proper when the parametrization by `H` and the box is injective.
The widths may be zero here, which makes the statement weaker. A hypothesis of the project. -/
def SandersAb (C : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A S : Finset G) (Q : ℝ), A.Nonempty →
    S.Nonempty → (#(A + S) : ℝ) ≤ Q * min (#A : ℝ) #S →
    ∃ (H : Finset G) (r : ℕ) (x : Fin r → G) (N : Fin r → ℕ), IsSubgroupSet H ∧
      (r : ℝ) ≤ C * Real.log (2 * Q) ^ 6 ∧
      Set.InjOn (fun p : G × (Fin r → ℤ) => p.1 + ∑ i, p.2 i • x i)
        ((H ×ˢ intBox N : Finset (G × (Fin r → ℤ))) : Set (G × (Fin r → ℤ))) ∧
      H + cprog x N ⊆ (A - A) + (S - S) ∧
      Real.exp (-(C * Real.log (2 * Q) ^ 6 * Real.log (2 * Real.log (2 * Q)))) * #(A + S) ≤
        #(H + cprog x N)

/-- **The theorem of Sanders in abelian groups**, with some constant. -/
def SandersGroups : Prop := ∃ C : ℝ, 0 ≤ C ∧ SandersAb C

/-- A finite subgroup of the additive group of `ℂ` is `{0}`: the multiples of a nonzero element
are all distinct. -/
theorem eq_zero_of_mem_complex {H : Finset ℂ} (hH : IsSubgroupSet H) {h : ℂ} (hh : h ∈ H) :
    h = 0 := by
  by_contra h0
  have hinj : Function.Injective fun n : ℕ => n • h := by
    intro m n e
    simp only [nsmul_eq_mul] at e
    exact_mod_cast mul_right_cancel₀ h0 e
  have hinf : (H : Set ℂ).Infinite :=
    Set.infinite_of_injective_forall_mem hinj fun n => hH.nsmul_mem hh n
  exact hinf H.finite_toSet

/-- **`SandersAb` gives the statement for `ℂ` used so far** (`SandersBR`): in `ℂ` the subgroup
is `0` and the coset progression is a progression. -/
theorem sandersBR_of_sandersAb {C : ℝ} (hC : SandersAb C) : SandersBR ℂ C := by
  intro A S Q hA hS hQ
  obtain ⟨H, r, x, N, hH, hr, hinj, hsub, hsize⟩ := hC ℂ A S Q hA hS hQ
  have hH0 : H = {0} := by
    ext y
    rw [mem_singleton]
    exact ⟨fun hy => eq_zero_of_mem_complex hH hy, fun hy => hy ▸ hH.1⟩
  have hprog : cprog x N = prog x N := by
    unfold cprog prog
    refine image_congr fun l _ => ?_
    simp only [zsmul_eq_mul]
  have hHP : H + cprog x N = prog x N := by
    rw [← hprog]
    ext y
    rw [hH0, mem_add]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [mem_singleton.1 ha, zero_add]
      exact hb
    · intro hy
      exact ⟨0, mem_singleton_self 0, y, hy, zero_add y⟩
  rw [hHP] at hsub hsize
  refine ⟨r, x, N, hr, ?_, hsub, hsize⟩
  intro l hl l' hl' e
  have h1 : ((0 : ℂ), l) ∈ ((H ×ˢ intBox N : Finset (ℂ × (Fin r → ℤ))) : Set _) := by
    rw [coe_product]
    exact ⟨hH.1, hl⟩
  have h2 : ((0 : ℂ), l') ∈ ((H ×ˢ intBox N : Finset (ℂ × (Fin r → ℤ))) : Set _) := by
    rw [coe_product]
    exact ⟨hH.1, hl'⟩
  have e' : (0 : ℂ) + ∑ i, l i • x i = 0 + ∑ i, l' i • x i := by
    simp only [zsmul_eq_mul, zero_add]
    exact e
  exact congrArg Prod.snd (hinj h1 h2 e')

/-- **`SandersGroups` gives `Sanders`.** -/
theorem sanders_of_sandersGroups (h : SandersGroups) : Sanders := by
  obtain ⟨C, hC0, hC⟩ := h
  exact ⟨C, hC0, sandersBR_of_sandersAb hC⟩

section Estimate

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- **Estimate (5.3) in an abelian group**, with `H` a finite subgroup: from the theorem of
Sanders with `U`, `−U`, a coset progression `H + P ⊆ 2(U − U)` of rank `r ≤ C s⁶`,
`s = κ + log 2`, and `A ⊆ U` with `U ⊆ A + ((H + P) − (H + P))` and
`log(2|A|) ≤ log 2 + 5κ + C s⁶ log(2s)`. -/
theorem exists_cosetProg_of_doubling {C : ℝ} (hS : SandersAb C) {U : Finset G}
    (hU : U.Nonempty) {κ : ℝ} (hκ : (#(U - U) : ℝ) ≤ Real.exp κ * #U) :
    ∃ (H : Finset G) (r : ℕ) (β : Fin r → G) (M : Fin r → ℕ) (A : Finset G), IsSubgroupSet H ∧
      H + cprog β M ⊆ (U - U) + (U - U) ∧ A ⊆ U ∧
      U ⊆ A + ((H + cprog β M) - (H + cprog β M)) ∧
      (r : ℝ) ≤ C * (κ + Real.log 2) ^ 6 ∧
      Real.log (2 * #A) ≤ Real.log 2 + 5 * κ +
        C * (κ + Real.log 2) ^ 6 * Real.log (2 * (κ + Real.log 2)) := by
  have hn : (0 : ℝ) < #U := by exact_mod_cast hU.card_pos
  have hUneg : (-U).Nonempty := hU.neg
  have hcardneg : #(-U) = #U := card_neg U
  have hUU : U + -U = U - U := (sub_eq_add_neg U U).symm
  have hQ : (#(U + -U) : ℝ) ≤ Real.exp κ * min (#U : ℝ) #(-U) := by
    rw [hUU, hcardneg, min_self]
    exact hκ
  obtain ⟨H, r, x, N, hH, hr, -, hsub, hsize⟩ := hS G U (-U) (Real.exp κ) hU hUneg hQ
  have hlog : Real.log (2 * Real.exp κ) = κ + Real.log 2 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos κ).ne', Real.log_exp]
    ring
  rw [hlog] at hr hsize
  rw [neg_sub_neg_finset] at hsub
  rw [hUU] at hsize
  have hUle : (#U : ℝ) ≤ #(U - U) := by exact_mod_cast card_le_card_sub_left hU
  have hlarge : Real.exp (-(C * (κ + Real.log 2) ^ 6 * Real.log (2 * (κ + Real.log 2)))) * #U ≤
      #(H + cprog x N) :=
    le_trans (mul_le_mul_of_nonneg_left hUle (Real.exp_pos _).le) hsize
  obtain ⟨A, hAU, -, hcov, -, hA⟩ := exists_cover_of_large_subset hU hκ hsub hlarge
  exact ⟨H, r, x, N, A, hH, hsub, hAU, hcov, hr, hA⟩

end Estimate

section Short

variable {G G' : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup G'] [DecidableEq G']

/-- **A coordinate without long directions** (Section 12.1: "Otherwise its projection has log size
at most `log |A| + k log(5M)`"): if an additive map `π` kills the subgroup `H` and every
generator of width at least `Mℓ`, then `|π U| ≤ |A| (4Mℓ + 1)^r` for every `U` covered by
`A + (B − B)`, `B = H + P`. -/
theorem card_image_le_of_short (π : G →+ G') {H : Finset G} {r : ℕ} (β : Fin r → G)
    (M : Fin r → ℕ) (Mℓ : ℕ) (hπH : ∀ h ∈ H, π h = 0)
    (hlong : ∀ j, Mℓ ≤ M j → π (β j) = 0) {U A : Finset G}
    (hU : U ⊆ A + ((H + cprog β M) - (H + cprog β M))) :
    #(U.image π) ≤ #A * (4 * Mℓ + 1) ^ r := by
  classical
  -- the short generators, projected
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin r → G', γ = fun j => if Mℓ ≤ M j then 0 else π (β j) :=
    ⟨_, rfl⟩
  have hsub : U.image π ⊆ A.image π + cprog γ (fun _ => 2 * (Mℓ - 1)) := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
    obtain ⟨a, ha, w, hw, rfl⟩ := mem_add.1 (hU hu)
    obtain ⟨b, hb, b', hb', rfl⟩ := mem_sub.1 hw
    obtain ⟨h, hh, p, hp, rfl⟩ := mem_add.1 hb
    obtain ⟨h', hh', p', hp', rfl⟩ := mem_add.1 hb'
    obtain ⟨l, hl, rfl⟩ := mem_cprog.1 hp
    obtain ⟨l', hl', rfl⟩ := mem_cprog.1 hp'
    refine mem_add.2 ⟨π a, mem_image_of_mem _ ha, _, mem_cprog.2
      ⟨fun j => if Mℓ ≤ M j then 0 else l j - l' j, fun j => ?_, rfl⟩, ?_⟩
    · dsimp only
      by_cases hj : Mℓ ≤ M j
      · rw [ite_eq_left hj, abs_zero]
        positivity
      · rw [ite_eq_right hj]
        have h1 := hl j
        have h2 := hl' j
        have h3 : (M j : ℤ) ≤ Mℓ - 1 := by omega
        have h4 : |l j - l' j| ≤ |l j| + |l' j| := abs_sub _ _
        push_cast
        have h5 : 1 ≤ Mℓ := by omega
        rw [Nat.cast_sub h5]
        push_cast
        linarith
    · rw [map_add, map_sub, map_add, map_add, hπH h hh, hπH h' hh', zero_add, zero_add,
        map_sum, map_sum, ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [hγ]
      by_cases hj : Mℓ ≤ M j
      · simp only [ite_eq_left hj, smul_zero, map_zsmul, hlong j hj, sub_self]
      · simp only [ite_eq_right hj, map_zsmul, sub_smul]
  have hcard : #(cprog γ fun _ => 2 * (Mℓ - 1)) ≤ (4 * Mℓ + 1) ^ r := by
    refine card_image_le.trans ?_
    rw [card_intBox, prod_const, card_univ, Fintype.card_fin]
    have h5 : 2 * (2 * (Mℓ - 1)) + 1 ≤ 4 * Mℓ + 1 := by omega
    exact Nat.pow_le_pow_left h5 r
  calc #(U.image π) ≤ #(A.image π + cprog γ fun _ => 2 * (Mℓ - 1)) := card_le_card hsub
    _ ≤ #(A.image π) * #(cprog γ fun _ => 2 * (Mℓ - 1)) := card_add_le
    _ ≤ #A * (4 * Mℓ + 1) ^ r := Nat.mul_le_mul card_image_le hcard

end Short

end ArithmeticRigidity.AssertionB
