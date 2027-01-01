/-
Section 12.2 of Price's manuscript (Hexagon 2612.03581v1): the spans `V_i` of child digits, the
relative unit `s` and the atom bound (12.4).

"12.2. Two independent directions. For the joint test write `V_i` for the `F_{p_i}`-span of the
pairs of child digits of the long generators and subgroup elements over `p_i`. It is a subspace
of a pair of residue fields, with both projections nonzero. [...] Draw a uniform comparison of
`M`, with motion `g`. Its relative diagonal unit `s = G_{g₀}^{−1} G_g` satisfies (11.7). In each
pair its first residues are `s_i = (v_i, v_i^{−1})`, since the changes of units cancel and the
original multipliers act by reciprocal factors. Thus on `I`, prescribing just one of the two
first entries at every position prescribes both first-residue multipliers of `g` there. By
(12.3) and the size of `M`, the atom probabilities of this subvector are at most
`S^{O_C(1)} q_I^{−1/2}`, `q_I = ∏_{i ∈ I} p_i`.

If `V_i` has dimension one, it is spanned by a vector nonzero in both entries. Any `s_i`
preserving it has `v_i² = 1`. In fact both factors must act by the same scalar from `F_{p_i}`.
Hence the probability of simultaneous preservation on a specified sublist `I` of
one-dimensional spaces is `≤ 2^b S^{O_C(1)} q_I^{−1/2}`. Since `4^b ≤ S` eventually, summing over
sublists with `q_I` above a sufficiently large fixed power shows that there is an `s` for which
the product of primes over all preserved one-dimensional spaces is at most `S^{O_C(1)}`.

Fix that choice in `B + sB`. Its children include the product of `V_i + s_i V_i`, with dimension
at least two in every position outside the indicated exceptions. We can therefore take
`N ≥ S^{−O_C(1)} q_I²` in (12.2)–(12.3) simultaneously for every `I`. The same parents were
omitted, so (12.3) still applies to all of `M`. Drawing `s` anew under the original uniform
comparison law gives `max_v Pr{s_I = v} ≤ S^{O_C(1)}/q_I` (12.4). Here `s_I` uses either entry
in each position of `I`." (Section 12.2)

THIS FILE (Claude) proves the algebra and the probability step, with the probabilities written as
counts over the finite set `M` and all powers `S^{O_C(1)}` one constant `K`. The spaces `V_i` are
additive subgroups of `F_i × F_i` (an additive subgroup of an `F_p`-vector space is a subspace);
"dimension one" is `|V_i| = p_i`.
* `twistHom w`: the action `(x, y) ↦ (w x, w⁻¹ y)` of `s_i = (w, w⁻¹)` on a pair of residues.
* `exists_card_eq_pow`, `prime_le_card`: `|V| = p^k`, and `|V| ≥ p` for `V ≠ 0`.
* `card_sup_twist`: **a line is preserved only if `w² = 1`**: if both projections of `V` are
  nonzero and `w² ≠ 1`, then `|V + s V| ≥ p²`.
* `count_pm_le`: the comparisons whose units are `±1` on every position of `I`, at most
  `2^{|I|}` atoms.
* `exists_good_unit`: **the choice of `s`**: if the atoms on `I` have probability at most
  `K / √(∏_{i ∈ I} |V_i|)` (the bound (12.3) for `B`), some `m₀ ∈ M` has
  `∏ p_i < (2 · 4^{|ι|} K)²` over the one-dimensional `V_i` that its unit preserves.
* `atom_bound`: **(12.4)**: if moreover for every `m₀ ∈ M` the atoms have probability at most
  `K / √(∏_{i ∈ I} |V_i + s_{m₀} V_i|)` (the bound (12.3) for `B + s_{m₀}B`), then every atom on
  `I` has probability at most `2 · 4^{|ι|} K² / q_I`.
-/
import ArithmeticRigidity.AssertionB.Collision

open Finset

namespace ArithmeticRigidity.AssertionB

section OnePlace

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} [hp : Fact p.Prime]
  [CharP F p]

/-- The action `(x, y) ↦ (w x, w⁻¹ y)` of the unit `(w, w⁻¹)` on a pair of residues. -/
def twistHom (w : F) : (F × F) →+ (F × F) where
  toFun v := (w * v.1, w⁻¹ * v.2)
  map_zero' := by simp
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, mul_add]
    rfl

omit [Fintype F] [DecidableEq F] [hp : Fact p.Prime] [CharP F p] in
theorem twistHom_apply (w : F) (v : F × F) : twistHom w v = (w * v.1, w⁻¹ * v.2) := rfl

omit [DecidableEq F] in
/-- The order of an additive subgroup of `F × F` is a power of `p`. -/
theorem exists_card_eq_pow (V : AddSubgroup (F × F)) : ∃ k : ℕ, Nat.card V = p ^ k := by
  obtain ⟨n, -, hn⟩ := FiniteField.card F p
  have h1 : Nat.card V ∣ Nat.card (F × F) := V.card_addSubgroup_dvd_card
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := F), hn, ← pow_add] at h1
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).1 h1
  exact ⟨k, hk⟩

omit [DecidableEq F] in
/-- A nonzero additive subgroup of `F × F` has at least `p` elements. -/
theorem prime_le_card {V : AddSubgroup (F × F)} (hV : V ≠ ⊥) : p ≤ Nat.card V := by
  obtain ⟨k, hk⟩ := exists_card_eq_pow (p := p) V
  rw [hk]
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · exfalso
    rw [h0, pow_zero] at hk
    exact hV (AddSubgroup.card_eq_one.1 hk)
  · exact Nat.le_self_pow hpos.ne' p

omit [DecidableEq F] in
/-- **A line is preserved only if `w² = 1`** (Section 12.2): if both projections of `V` are
nonzero, `w ≠ 0` and `w² ≠ 1`, then `V + (w, w⁻¹)V` has at least `p²` elements. If `|V| ≥ p²`
this is clear. Otherwise `|V| = p`, every nonzero element spans `V` and has both entries
nonzero, and `(w, w⁻¹)V = V` would make `w` and `w⁻¹` the same integer multiple. -/
theorem card_sup_twist {V : AddSubgroup (F × F)} (hV1 : ∃ v ∈ V, v.1 ≠ 0)
    (hV2 : ∃ v ∈ V, v.2 ≠ 0) {w : F} (hw0 : w ≠ 0) (hw : w ^ 2 ≠ 1) :
    p ^ 2 ≤ Nat.card ↥(V ⊔ V.map (twistHom w)) := by
  obtain ⟨v₀, hv₀, hv₀1⟩ := hV1
  have hVne : V ≠ ⊥ := by
    intro h
    rw [h, AddSubgroup.mem_bot] at hv₀
    exact hv₀1 (by rw [hv₀]; rfl)
  have hle : Nat.card V ≤ Nat.card ↥(V ⊔ V.map (twistHom w)) :=
    AddSubgroup.card_le_of_le le_sup_left
  obtain ⟨k, hk⟩ := exists_card_eq_pow (p := p) V
  have hp1 : 1 < p := hp.out.one_lt
  by_cases hk2 : 2 ≤ k
  · calc p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hk2
      _ = Nat.card V := hk.symm
      _ ≤ _ := hle
  -- `|V| = p`
  have hk1 : k = 1 := by
    have : k ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hk
      exact hVne (AddSubgroup.card_eq_one.1 hk)
    omega
  rw [hk1, pow_one] at hk
  -- `V` is generated by `v₀`
  have hzm : AddSubgroup.zmultiples v₀ = V := by
    have hle' : AddSubgroup.zmultiples v₀ ≤ V := (AddSubgroup.zmultiples_le).2 hv₀
    have hne : AddSubgroup.zmultiples v₀ ≠ ⊥ := by
      intro h
      have : v₀ ∈ AddSubgroup.zmultiples v₀ := AddSubgroup.mem_zmultiples v₀
      rw [h, AddSubgroup.mem_bot] at this
      exact hv₀1 (by rw [this]; rfl)
    have hdvd : Nat.card (AddSubgroup.zmultiples v₀) ∣ Nat.card V :=
      AddSubgroup.card_dvd_of_le hle'
    rw [hk] at hdvd
    have hc : Nat.card (AddSubgroup.zmultiples v₀) = p := by
      rcases (Nat.dvd_prime hp.out).1 hdvd with h1 | h1
      · exact absurd (AddSubgroup.card_eq_one.1 h1) hne
      · exact h1
    exact AddSubgroup.eq_of_le_of_card_ge hle' (by rw [hc, hk])
  -- the second entry of `v₀` is nonzero
  have hv₀2 : v₀.2 ≠ 0 := by
    obtain ⟨v₁, hv₁, hv₁2⟩ := hV2
    rw [← hzm, AddSubgroup.mem_zmultiples_iff] at hv₁
    obtain ⟨j, rfl⟩ := hv₁
    intro h0
    apply hv₁2
    rw [Prod.smul_snd, h0, smul_zero]
  -- the twist of `v₀` is not in `V`
  have hnot : twistHom w v₀ ∉ V := by
    intro hmem
    rw [← hzm, AddSubgroup.mem_zmultiples_iff] at hmem
    obtain ⟨j, hj⟩ := hmem
    have e1 : (j : F) * v₀.1 = w * v₀.1 := by
      have := congrArg Prod.fst hj
      rw [Prod.smul_fst, zsmul_eq_mul, twistHom_apply] at this
      exact this
    have e2 : (j : F) * v₀.2 = w⁻¹ * v₀.2 := by
      have := congrArg Prod.snd hj
      rw [Prod.smul_snd, zsmul_eq_mul, twistHom_apply] at this
      exact this
    have f1 : (j : F) = w := mul_right_cancel₀ hv₀1 e1
    have f2 : (j : F) = w⁻¹ := mul_right_cancel₀ hv₀2 e2
    have hww : w = w⁻¹ := f1.symm.trans f2
    apply hw
    rw [sq]
    calc w * w = w * w⁻¹ := by rw [← hww]
      _ = 1 := mul_inv_cancel₀ hw0
  -- so `V` is strictly smaller than the join
  have hlt : V < V ⊔ V.map (twistHom w) := by
    refine lt_of_le_of_ne le_sup_left fun h => hnot ?_
    rw [h]
    exact AddSubgroup.mem_sup_right (AddSubgroup.mem_map_of_mem _ hv₀)
  obtain ⟨j, hj⟩ := exists_card_eq_pow (p := p) (V ⊔ V.map (twistHom w))
  have hcard_lt : Nat.card V < Nat.card ↥(V ⊔ V.map (twistHom w)) :=
    AddSubgroup.card_lt_of_lt hlt
  rw [hk, hj] at hcard_lt
  rw [hj]
  have hj2 : 2 ≤ j := by
    by_contra hj2
    have : j ≤ 1 := by omega
    have := Nat.pow_le_pow_right hp.out.pos this
    rw [pow_one] at this
    omega
  exact Nat.pow_le_pow_right hp.out.pos hj2

end OnePlace

section Places

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

omit [∀ i, Fintype (F i)] in
/-- **The comparisons whose units are `±1` on every position of `I`**: at most `2^{|I|}` atoms
of the restriction to `I`, each with at most `c` comparisons. -/
theorem count_pm_le {α : Type*} (M : Finset α) (w : α → ∀ i, F i) (I : Finset ι) {c : ℝ}
    (hc : ∀ v : ∀ i, F i, (#(M.filter fun m => restrTo I (w m) = restrTo I v) : ℝ) ≤ c) :
    (#(M.filter fun m => ∀ i ∈ I, w m i ^ 2 = 1) : ℝ) ≤ 2 ^ #I * c := by
  -- the possible restrictions
  obtain ⟨Sg, hSg⟩ : ∃ Sg : Finset (∀ i, F i), Sg = Fintype.piFinset fun i =>
      if i ∈ I then ({1, -1} : Finset (F i)) else {0} := ⟨_, rfl⟩
  have hSgcard : #Sg ≤ 2 ^ #I := by
    rw [hSg, Fintype.card_piFinset]
    calc ∏ i, #(if i ∈ I then ({1, -1} : Finset (F i)) else {0})
        ≤ ∏ i, (if i ∈ I then 2 else 1) := by
          refine prod_le_prod fun i _ => ?_
          by_cases hi : i ∈ I
          · rw [ite_eq_left hi, ite_eq_left hi]
            exact card_le_two
          · rw [ite_eq_right hi, ite_eq_right hi, card_singleton]
      _ = 2 ^ #I := by
          rw [prod_ite, prod_const_one, mul_one, prod_const]
          congr 1
          rw [filter_mem_eq_inter, univ_inter]
  have hmaps : ∀ m ∈ M.filter (fun m => ∀ i ∈ I, w m i ^ 2 = 1), restrTo I (w m) ∈ Sg := by
    intro m hm
    have h := (mem_filter.1 hm).2
    rw [hSg, Fintype.mem_piFinset]
    intro i
    rw [restrTo_apply]
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi, ite_eq_left hi]
      have h2 := sq_eq_one_iff.1 (h i hi)
      simp only [mem_insert, mem_singleton]
      exact h2
    · rw [ite_eq_right hi, ite_eq_right hi]
      exact mem_singleton_self 0
  calc (#(M.filter fun m => ∀ i ∈ I, w m i ^ 2 = 1) : ℝ)
      = ∑ v ∈ Sg, (#((M.filter fun m => ∀ i ∈ I, w m i ^ 2 = 1).filter
          fun m => restrTo I (w m) = v) : ℝ) := by
        rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    _ ≤ ∑ v ∈ Sg, c := by
        refine sum_le_sum fun v hv => ?_
        have hvv : restrTo I v = v := by
          rw [hSg, Fintype.mem_piFinset] at hv
          funext i
          rw [restrTo_apply]
          by_cases hi : i ∈ I
          · rw [ite_eq_left hi]
          · rw [ite_eq_right hi]
            have := hv i
            rw [ite_eq_right hi, mem_singleton] at this
            exact this.symm
        calc (#((M.filter fun m => ∀ i ∈ I, w m i ^ 2 = 1).filter
              fun m => restrTo I (w m) = v) : ℝ)
            ≤ #(M.filter fun m => restrTo I (w m) = restrTo I v) := by
              rw [hvv]
              exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
          _ ≤ c := hc v
    _ = #Sg * c := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ #I * c := by
        have hc0 : 0 ≤ c := (Nat.cast_nonneg _).trans (hc 0)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSgcard) hc0

/-- **The choice of the unit `s`** (Section 12.2): if every atom of the restriction of `w` to
any `I` has at most `K |M| / √(∏_{i ∈ I} |V_i|)` elements of `M` (the bound (12.3) for `B`),
then some `m₀ ∈ M` has `∏ p_i < (2 · 4^{|ι|} K)²` over the positions where `V_i` is
one-dimensional (`|V_i| < p_i²`) and `w m₀ i = ±1`. Otherwise every comparison lies in one of the
events "`w m i² = 1` on all of `I`" with `q_I ≥ (2 · 4^{|ι|} K)²`; each has at most
`2^{|ι|} K |M| / √q_I` elements by `count_pm_le`, and there are at most `2^{|ι|}` of them. -/
theorem exists_good_unit {α : Type*} {M : Finset α} (hM : M.Nonempty) (w : α → ∀ i, F i)
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] [∀ i, CharP (F i) (p i)]
    (V : ∀ i, AddSubgroup (F i × F i)) (hV : ∀ i, V i ≠ ⊥) {K : ℝ} (hK : 0 < K)
    (hpre : ∀ (I : Finset ι) (v : ∀ i, F i),
      (#(M.filter fun m => restrTo I (w m) = restrTo I v) : ℝ) ≤
        K * #M / Real.sqrt (∏ i ∈ I, (Nat.card (V i) : ℝ))) :
    ∃ m₀ ∈ M, (∏ i ∈ univ.filter (fun i => Nat.card (V i) < p i ^ 2 ∧ w m₀ i ^ 2 = 1),
      (p i : ℝ)) < (2 * 4 ^ Fintype.card ι * K) ^ 2 := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (2 * 4 ^ Fintype.card ι * K) ^ 2 := ⟨_, rfl⟩
  rw [← hT]
  by_contra hcon
  push Not at hcon
  obtain ⟨E, hE⟩ : ∃ E : α → Finset ι, ∀ m, E m =
      univ.filter (fun i => Nat.card (V i) < p i ^ 2 ∧ w m i ^ 2 = 1) := ⟨_, fun _ => rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have hsqT : Real.sqrt T = 2 * 4 ^ Fintype.card ι * K := by
    rw [hT]; exact Real.sqrt_sq (by positivity)
  obtain ⟨P, hP⟩ : ∃ P : Finset (Finset ι), P = (univ.powerset).filter
      (fun I => T ≤ ∏ i ∈ I, (p i : ℝ)) := ⟨_, rfl⟩
  have hmaps : ∀ m ∈ M, E m ∈ P := by
    intro m hm
    rw [hP, mem_filter, mem_powerset, hE]
    exact ⟨subset_univ _, hcon m hm⟩
  have hM0 : (0 : ℝ) < #M := by exact_mod_cast hM.card_pos
  -- each event
  have hpart : ∀ I ∈ P, (#(M.filter fun m => E m = I) : ℝ) ≤
      2 ^ Fintype.card ι * (K * #M / Real.sqrt T) := by
    intro I hI
    rw [hP, mem_filter] at hI
    have hVI : T ≤ ∏ i ∈ I, (Nat.card (V i) : ℝ) := hI.2.trans (prod_le_prod₀
      (fun i _ => Nat.cast_nonneg _) fun i _ => by exact_mod_cast prime_le_card (hV i))
    calc (#(M.filter fun m => E m = I) : ℝ)
        ≤ #(M.filter fun m => ∀ i ∈ I, w m i ^ 2 = 1) := by
          refine Nat.cast_le.2 (card_le_card fun m hm => ?_)
          rw [mem_filter] at hm ⊢
          refine ⟨hm.1, fun i hi => ?_⟩
          rw [← hm.2, hE, mem_filter] at hi
          exact hi.2.2
      _ ≤ 2 ^ #I * (K * #M / Real.sqrt T) := by
          refine count_pm_le M w I fun v => (hpre I v).trans ?_
          exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hT0)
            (Real.sqrt_le_sqrt hVI)
      _ ≤ 2 ^ Fintype.card ι * (K * #M / Real.sqrt T) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_right₀ (by norm_num) (card_le_univ I)
  have hsum : (#M : ℝ) ≤ #P * (2 ^ Fintype.card ι * (K * #M / Real.sqrt T)) := by
    calc (#M : ℝ) = ∑ I ∈ P, (#(M.filter fun m => E m = I) : ℝ) := by
          rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
      _ ≤ ∑ I ∈ P, 2 ^ Fintype.card ι * (K * #M / Real.sqrt T) := sum_le_sum hpart
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hPcard : (#P : ℝ) ≤ 2 ^ Fintype.card ι := by
    have : #P ≤ 2 ^ Fintype.card ι := by
      rw [hP]
      calc #((univ : Finset ι).powerset.filter fun I => T ≤ ∏ i ∈ I, (p i : ℝ))
          ≤ #(univ : Finset ι).powerset := card_filter_le _ _
        _ = 2 ^ Fintype.card ι := by rw [card_powerset, card_univ]
    exact_mod_cast this
  rw [hsqT] at hsum
  have h4 : (4 : ℝ) ^ Fintype.card ι = 2 ^ Fintype.card ι * 2 ^ Fintype.card ι := by
    rw [← mul_pow]; norm_num
  have h2 : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  have hhalf : (#M : ℝ) ≤ #M / 2 := by
    calc (#M : ℝ)
        ≤ #P * (2 ^ Fintype.card ι * (K * #M / (2 * 4 ^ Fintype.card ι * K))) := hsum
      _ ≤ 2 ^ Fintype.card ι * (2 ^ Fintype.card ι * (K * #M / (2 * 4 ^ Fintype.card ι * K))) :=
          mul_le_mul_of_nonneg_right hPcard (by positivity)
      _ = #M / 2 := by
          rw [h4]
          field_simp
  linarith

/-- **(12.4) for one unit** (Section 12.2): let `u` be a unit whose square is `1` only at
one-dimensional positions with `∏ p_i ≤ T`. If every atom of the restriction of `w` to any `I`
has at most `K |M| / √(∏_{i ∈ I} |V_i + u V_i|)` elements of `M` (the bound (12.3) for `B + uB`),
then it has at most `K √T |M| / q_I`: each `|V_i + u V_i|` is at least `p_i²`, except at the
exceptional positions, where it is at least `p_i`. -/
theorem atom_bound_of_unit {α : Type*} (M : Finset α) (w : α → ∀ i, F i)
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] [∀ i, CharP (F i) (p i)]
    (V : ∀ i, AddSubgroup (F i × F i)) (hV1 : ∀ i, ∃ v ∈ V i, v.1 ≠ 0)
    (hV2 : ∀ i, ∃ v ∈ V i, v.2 ≠ 0) {u : ∀ i, F i} (hu0 : ∀ i, u i ≠ 0) {K T : ℝ} (hK : 0 ≤ K)
    (hgood : (∏ i ∈ univ.filter (fun i => Nat.card (V i) < p i ^ 2 ∧ u i ^ 2 = 1),
      (p i : ℝ)) ≤ T)
    (hatom : ∀ (I : Finset ι) (v : ∀ i, F i),
      (#(M.filter fun m => restrTo I (w m) = restrTo I v) : ℝ) ≤
        K * #M / Real.sqrt (∏ i ∈ I, (Nat.card ↥(V i ⊔ (V i).map (twistHom (u i))) : ℝ)))
    (I : Finset ι) (v : ∀ i, F i) :
    (#(M.filter fun m => restrTo I (w m) = restrTo I v) : ℝ) ≤
      K * Real.sqrt T * #M / ∏ i ∈ I, (p i : ℝ) := by
  obtain ⟨E, hE⟩ : ∃ E : Finset ι, E =
      univ.filter (fun i => Nat.card (V i) < p i ^ 2 ∧ u i ^ 2 = 1) := ⟨_, rfl⟩
  rw [← hE] at hgood
  have hVne : ∀ i, V i ≠ ⊥ := fun i h => by
    obtain ⟨x, hx, hx1⟩ := hV1 i
    rw [h, AddSubgroup.mem_bot] at hx
    exact hx1 (by rw [hx]; rfl)
  -- the lower bound at each position
  have hlow : ∀ i, (p i : ℝ) ^ 2 ≤ Nat.card ↥(V i ⊔ (V i).map (twistHom (u i))) *
      (if i ∈ E then (p i : ℝ) else 1) := by
    intro i
    have hle : Nat.card (V i) ≤ Nat.card ↥(V i ⊔ (V i).map (twistHom (u i))) :=
      AddSubgroup.card_le_of_le le_sup_left
    by_cases hi : i ∈ E
    · rw [ite_eq_left hi, sq]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast (prime_le_card (hVne i)).trans hle
    · rw [ite_eq_right hi, mul_one]
      have : p i ^ 2 ≤ Nat.card ↥(V i ⊔ (V i).map (twistHom (u i))) := by
        rw [hE, mem_filter] at hi
        simp only [mem_univ, true_and, not_and_or, not_lt] at hi
        rcases hi with h | h
        · exact h.trans hle
        · exact card_sup_twist (hV1 i) (hV2 i) (hu0 i) h
      exact_mod_cast this
  -- the products
  have hprod : (∏ i ∈ I, (p i : ℝ)) ^ 2 ≤
      (∏ i ∈ I, (Nat.card ↥(V i ⊔ (V i).map (twistHom (u i))) : ℝ)) * T := by
    calc (∏ i ∈ I, (p i : ℝ)) ^ 2 = ∏ i ∈ I, (p i : ℝ) ^ 2 := by rw [prod_pow]
      _ ≤ ∏ i ∈ I, ((Nat.card ↥(V i ⊔ (V i).map (twistHom (u i))) : ℝ) *
          (if i ∈ E then (p i : ℝ) else 1)) :=
          prod_le_prod₀ (fun i _ => by positivity) fun i _ => hlow i
      _ = (∏ i ∈ I, (Nat.card ↥(V i ⊔ (V i).map (twistHom (u i))) : ℝ)) *
          ∏ i ∈ I, (if i ∈ E then (p i : ℝ) else 1) := prod_mul_distrib
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => Nat.cast_nonneg _)
          have h1 : ∀ i, (1 : ℝ) ≤ if i ∈ E then (p i : ℝ) else 1 := fun i => by
            by_cases hi : i ∈ E
            · rw [ite_eq_left hi]
              exact_mod_cast (Fact.out : (p i).Prime).one_lt.le
            · rw [ite_eq_right hi]
          calc ∏ i ∈ I, (if i ∈ E then (p i : ℝ) else 1)
              ≤ ∏ i, (if i ∈ E then (p i : ℝ) else 1) :=
                prod_le_prod_of_subset_of_one_le₀ (subset_univ I)
                  (fun i _ => zero_le_one.trans (h1 i)) fun i _ _ => h1 i
            _ = ∏ i ∈ E, (p i : ℝ) := Fintype.prod_ite_mem E _
            _ ≤ T := hgood
  have hQ0 : 0 < ∏ i ∈ I, (p i : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast (Fact.out : (p i).Prime).pos
  have hP0 : 0 < ∏ i ∈ I, (Nat.card ↥(V i ⊔ (V i).map (twistHom (u i))) : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast Nat.card_pos
  have hkey : ∏ i ∈ I, (p i : ℝ) ≤
      Real.sqrt (∏ i ∈ I, (Nat.card ↥(V i ⊔ (V i).map (twistHom (u i))) : ℝ)) *
        Real.sqrt T := by
    rw [← Real.sqrt_mul hP0.le, ← Real.sqrt_sq hQ0.le]
    exact Real.sqrt_le_sqrt hprod
  refine (hatom I v).trans ?_
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 hP0) hQ0]
  calc K * #M * ∏ i ∈ I, (p i : ℝ)
      ≤ K * #M * (Real.sqrt (∏ i ∈ I, (Nat.card ↥(V i ⊔ (V i).map (twistHom (u i))) : ℝ)) *
          Real.sqrt T) := mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = K * Real.sqrt T * #M *
          Real.sqrt (∏ i ∈ I, (Nat.card ↥(V i ⊔ (V i).map (twistHom (u i))) : ℝ)) := by ring

/-- **(12.4)** (Section 12.2): choose `m₀` by `exists_good_unit` and apply `atom_bound_of_unit`
to its unit: if the atoms have at most `K |M| / √(∏_{i ∈ I} |V_i|)` elements (the bound (12.3)
for `B`) and, for every `m₀ ∈ M`, at most `K |M| / √(∏_{i ∈ I} |V_i + s_{m₀} V_i|)` (the bound
(12.3) for `B + s_{m₀} B`), then every atom of the restriction to `I` has at most
`2 · 4^{|ι|} K² |M| / q_I` elements. -/
theorem atom_bound {α : Type*} {M : Finset α} (hM : M.Nonempty) (w : α → ∀ i, F i)
    (hw0 : ∀ m ∈ M, ∀ i, w m i ≠ 0)
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] [∀ i, CharP (F i) (p i)]
    (V : ∀ i, AddSubgroup (F i × F i)) (hV1 : ∀ i, ∃ v ∈ V i, v.1 ≠ 0)
    (hV2 : ∀ i, ∃ v ∈ V i, v.2 ≠ 0) {K : ℝ} (hK : 0 < K)
    (hpre : ∀ (I : Finset ι) (v : ∀ i, F i),
      (#(M.filter fun m => restrTo I (w m) = restrTo I v) : ℝ) ≤
        K * #M / Real.sqrt (∏ i ∈ I, (Nat.card (V i) : ℝ)))
    (hjoin : ∀ m₀ ∈ M, ∀ (I : Finset ι) (v : ∀ i, F i),
      (#(M.filter fun m => restrTo I (w m) = restrTo I v) : ℝ) ≤
        K * #M / Real.sqrt (∏ i ∈ I, (Nat.card ↥(V i ⊔ (V i).map (twistHom (w m₀ i))) : ℝ)))
    (I : Finset ι) (v : ∀ i, F i) :
    (#(M.filter fun m => restrTo I (w m) = restrTo I v) : ℝ) ≤
      2 * 4 ^ Fintype.card ι * K ^ 2 * #M / ∏ i ∈ I, (p i : ℝ) := by
  have hVne : ∀ i, V i ≠ ⊥ := fun i h => by
    obtain ⟨x, hx, hx1⟩ := hV1 i
    rw [h, AddSubgroup.mem_bot] at hx
    exact hx1 (by rw [hx]; rfl)
  obtain ⟨m₀, hm₀, hgood⟩ := exists_good_unit hM w p V hVne hK hpre
  have h := atom_bound_of_unit M w p V hV1 hV2 (hw0 m₀ hm₀) hK.le hgood.le (hjoin m₀ hm₀) I v
  rw [Real.sqrt_sq (by positivity)] at h
  calc _ ≤ _ := h
    _ = _ := by ring

end Places

end ArithmeticRigidity.AssertionB
