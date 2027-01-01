/-
The growth argument of Section 14.2 of Price's manuscript (Hexagon 2612.03581v1), for any finite
group acting on a finite set, with Tao's theorem as a named hypothesis.

Section 14.2: "Suppose for a contradiction that the set in (14.2) has size at least `rP^δ` along a
subsequence for fixed `δ > 0`. We detail a growth argument in order to keep track of (14.3). First
take `S_0` to be the maps in question. At each fixed step a proportion `P^{−o(ϵ)}` of the ordered
pairs `g, h ∈ S_j` have `g^{−1}h ∈ S_{j+1}`, where for `j ≥ 1`
  `S_j = {g : ⟨gf, f⟩ ≥ rη_j}`
with `η_j = P^{−o(ϵ)}` positive. In fact at `j = 0`, (14.4) and Cauchy–Schwarz give a lower bound
`(ηr/2)²/‖b‖₂²` for the average inner product of `gf, hf`. For later `j` use `r²η_j²/‖f‖₂²`. Take
half of this lower bound as the new threshold, and use (14.3) to bound each inner product from
above. All functions here are real. ... Since `|S_{j+1}| ≥ |S_j|P^{−o(ϵ)}` with the stated
simultaneous control, every size is at least `rP^{δ−o(1)}`. Among `1 ≤ j < h` there is therefore a
step with
  `|S_{j+1}|/|S_j| ≤ (|S_h|/|S_1|)^{1/(h−1)} ≤ P^{(2m+o(1))/(h−1)} = P^{o(1)}`.
Here `|S_{j+1}|` is bounded below by the number of the selected pairs divided by `|S_j|`, since
fixing the product `g^{−1}h` and one factor determines the other."
The manuscript then applies Tao's theorem (see `TaoBSG.lean`) with `S_j^{−1} = S_j`, `S_j` and the
selected pairs.

THIS FILE (Claude), for a finite group `G` acting on a finite set:
* `cor u w g = ∑_x u(x) w(gx)`, the correlation `⟨gu, w⟩` for `(gu)(y) = u(g⁻¹y)`;
  `sum_pairs_cor` (the sum of `⟨h⁻¹g u, u⟩` over pairs of `S` is `‖∑_{g∈S} gu‖²`),
  `sum_cor_sq_le` (Cauchy–Schwarz against `w`), `cor_le` (`⟨gu, u⟩ ≤ ‖u‖²`), `cor_inv`
  (`⟨g⁻¹u, u⟩ = ⟨gu, u⟩`, the reality of the correlation).
* `card_corPairs`: **one step**: if `⟨gu, w⟩ ≥ α₀ ≥ 0` on `S`, the pairs with
  `⟨h⁻¹g u, u⟩ ≥ β = α₀²/(2‖w‖²)` (half the lower bound for the average) number at least
  `|S|²β/‖u‖²`.
* `card_pairs_le_of_mem`: pairs of `S` with `h⁻¹g ∈ S'` number at most `|S'||S|`.
* `exists_small_ratio`: if `s_n ≤ K^n s_0`, some step has `s_{k+1} ≤ K s_k`.
* `nthr`, `levThr`, `levSet`: the thresholds `β_0 = α₀²/(2‖w‖²)`, `β_{k+1} = β_k²/(2‖u‖²)` and
  the sets `S_{k+1} = {g : ⟨gu, u⟩ ≥ β_k}`; `nthr_ge` bounds the thresholds below;
  `card_levSet_zero`, `card_levSet_succ`, `card_levSet_ge`: `|S_{k+1}| ≥ |S|(θ/‖u‖²)^{k+1}` while
  the thresholds stay `≥ θ`.
* `approxGroup_of_cor`: **the growth argument with Tao's theorem**: given an upper bound `U` for
  the last set `S_{n+1}` with `U ≤ K^n|S|θ/‖u‖²` and `‖u‖² ≤ Kθ`, some step `k < n` grows by at
  most `K`, and Tao's theorem applied to `S_{k+1}` (symmetric), itself and its good pairs gives a
  symmetric `H ∋ 1` with `H H ⊆ Y H`, `|Y| ≤ CK^C + 1`, `|H| ≤ CK^C|S_{k+1}| + 1` and
  `|S_{k+1}| ≤ CK^C|S_{k+1} ∩ xH|`.
Differences from the manuscript: the thresholds are written through the exact lower bounds
(`α₀` for the first step; the manuscript's `ηr/2` from (14.4)) and the bound `‖u‖²` for every
inner product, in place of the forms `rη_j` with `η_j = P^{−o(ϵ)}`; the upper bound `U` for the
last set is a hypothesis here (proved for affine maps in `AffineMaps.lean`).
-/
import ArithmeticRigidity.AssertionB.TaoBSG

open Finset
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

/-! ### Correlations under a group action -/

section Growth

variable {G α : Type*} [Group G] [MulAction G α] [Fintype α]

/-- The correlation `⟨g u, w⟩ = ∑_x u(x) w(gx)`, where `(g u)(y) = u(g⁻¹ y)`. -/
def cor (u w : α → ℝ) (g : G) : ℝ := ∑ x, u x * w (g • x)

theorem cor_eq_sum_inv (u w : α → ℝ) (g : G) : cor u w g = ∑ y, u (g⁻¹ • y) * w y := by
  unfold cor
  exact Fintype.sum_equiv (MulAction.toPerm g) (fun x => u x * w (g • x))
    (fun y => u (g⁻¹ • y) * w y) (fun x => by simp)

theorem sum_sq_smul (u : α → ℝ) (g : G) : ∑ x, u (g • x) ^ 2 = ∑ x, u x ^ 2 :=
  Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun x => by simp)

theorem cor_sq_le (u w : α → ℝ) (g : G) :
    cor u w g ^ 2 ≤ (∑ x, u x ^ 2) * ∑ x, w x ^ 2 := by
  unfold cor
  calc (∑ x, u x * w (g • x)) ^ 2 ≤ (∑ x, u x ^ 2) * ∑ x, w (g • x) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ x, u x ^ 2) * ∑ x, w x ^ 2 := by rw [sum_sq_smul]

theorem cor_le (u : α → ℝ) (g : G) : cor u u g ≤ ∑ x, u x ^ 2 := by
  have h := cor_sq_le u u g
  have h0 : 0 ≤ ∑ x, u x ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  rw [← pow_two] at h
  exact abs_le_of_sq_le_sq' h h0 |>.2

theorem cor_inv (u : α → ℝ) (g : G) : cor u u g⁻¹ = cor u u g := by
  rw [cor_eq_sum_inv, inv_inv]
  unfold cor
  exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)

theorem sum_pairs_cor (u : α → ℝ) (S : Finset G) :
    ∑ g ∈ S, ∑ h ∈ S, cor u u (h⁻¹ * g) = ∑ y, (∑ g ∈ S, u (g⁻¹ • y)) ^ 2 := by
  have key : ∀ g h : G, cor u u (h⁻¹ * g) = ∑ y, u (g⁻¹ • y) * u (h⁻¹ • y) := by
    intro g h
    unfold cor
    exact Fintype.sum_equiv (MulAction.toPerm g) (fun x => u x * u ((h⁻¹ * g) • x))
      (fun y => u (g⁻¹ • y) * u (h⁻¹ • y)) (fun x => by simp [mul_smul])
  simp_rw [key]
  calc ∑ g ∈ S, ∑ h ∈ S, ∑ y, u (g⁻¹ • y) * u (h⁻¹ • y)
      = ∑ g ∈ S, ∑ y, ∑ h ∈ S, u (g⁻¹ • y) * u (h⁻¹ • y) :=
        Finset.sum_congr rfl (fun g _ => Finset.sum_comm)
    _ = ∑ y, ∑ g ∈ S, ∑ h ∈ S, u (g⁻¹ • y) * u (h⁻¹ • y) := Finset.sum_comm
    _ = ∑ y, (∑ g ∈ S, u (g⁻¹ • y)) ^ 2 := by
        simp_rw [pow_two, Finset.sum_mul_sum]

theorem sum_cor_sq_le (u w : α → ℝ) (S : Finset G) :
    (∑ g ∈ S, cor u w g) ^ 2 ≤ (∑ g ∈ S, ∑ h ∈ S, cor u u (h⁻¹ * g)) * ∑ y, w y ^ 2 := by
  rw [sum_pairs_cor]
  have : ∑ g ∈ S, cor u w g = ∑ y, (∑ g ∈ S, u (g⁻¹ • y)) * w y := by
    simp_rw [cor_eq_sum_inv, Finset.sum_mul]
    exact Finset.sum_comm
  rw [this]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end Growth


section Steps

variable {G α : Type*} [Group G] [Fintype G] [DecidableEq G] [MulAction G α] [Fintype α]

/-- The maps `g` with `⟨g u, u⟩ ≥ β`. -/
noncomputable def corSet (u : α → ℝ) (β : ℝ) : Finset G := univ.filter (fun g => β ≤ cor u u g)

omit [Fintype G] in
/-- The good pairs `(g, h)` of `S`: those with `⟨h⁻¹ g u, u⟩ ≥ β`. -/
noncomputable def corPairs (u : α → ℝ) (S : Finset G) (β : ℝ) : Finset (G × G) :=
  (S ×ˢ S).filter (fun p => β ≤ cor u u (p.2⁻¹ * p.1))

omit [Fintype G] [DecidableEq G] in
/-- **One step of the growth argument of §14.2**: if `⟨g u, w⟩ ≥ α₀ ≥ 0` for every `g ∈ S`, then
`#S² β ≤ #(good pairs) ‖u‖²` for `β = α₀²/(2‖w‖²)`. -/
theorem card_corPairs (u w : α → ℝ) (S : Finset G) {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
    (hS : ∀ g ∈ S, α₀ ≤ cor u w g) (hQ : 0 < ∑ y, w y ^ 2) :
    (#S : ℝ) ^ 2 * (α₀ ^ 2 / (2 * ∑ y, w y ^ 2)) ≤
      #(corPairs u S (α₀ ^ 2 / (2 * ∑ y, w y ^ 2))) * ∑ x, u x ^ 2 := by
  set Q := ∑ y, w y ^ 2 with hQdef
  set Φ := ∑ x, u x ^ 2 with hΦdef
  set β := α₀ ^ 2 / (2 * Q) with hβdef
  have hβ : 0 ≤ β := by positivity
  set T := ∑ g ∈ S, ∑ h ∈ S, cor u u (h⁻¹ * g) with hTdef
  have h1 : ((#S : ℝ) * α₀) ^ 2 ≤ T * Q := by
    have hsum : (#S : ℝ) * α₀ ≤ ∑ g ∈ S, cor u w g := by
      have := Finset.card_nsmul_le_sum S (cor u w) α₀ hS
      simpa [nsmul_eq_mul] using this
    calc ((#S : ℝ) * α₀) ^ 2 ≤ (∑ g ∈ S, cor u w g) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsum 2
      _ ≤ T * Q := sum_cor_sq_le u w S
  have h2 : T = ∑ p ∈ S ×ˢ S, cor u u (p.2⁻¹ * p.1) := by
    rw [Finset.sum_product]
  have h3 : ∑ p ∈ S ×ˢ S, cor u u (p.2⁻¹ * p.1) ≤
      #(corPairs u S β) * Φ + (#S : ℝ) ^ 2 * β := by
    rw [← Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun p => β ≤ cor u u (p.2⁻¹ * p.1))]
    have hg : ∑ p ∈ (S ×ˢ S).filter (fun p => β ≤ cor u u (p.2⁻¹ * p.1)),
        cor u u (p.2⁻¹ * p.1) ≤ #(corPairs u S β) * Φ := by
      have := Finset.sum_le_card_nsmul ((S ×ˢ S).filter (fun p => β ≤ cor u u (p.2⁻¹ * p.1)))
        (fun p => cor u u (p.2⁻¹ * p.1)) Φ (fun p _ => cor_le u (p.2⁻¹ * p.1))
      simpa [nsmul_eq_mul, corPairs] using this
    have hb : ∑ p ∈ (S ×ˢ S).filter (fun p => ¬ β ≤ cor u u (p.2⁻¹ * p.1)),
        cor u u (p.2⁻¹ * p.1) ≤ (#S : ℝ) ^ 2 * β := by
      calc _ ≤ ∑ p ∈ (S ×ˢ S).filter (fun p => ¬ β ≤ cor u u (p.2⁻¹ * p.1)), β :=
            Finset.sum_le_sum (fun p hp => le_of_lt (not_le.1 (Finset.mem_filter.1 hp).2))
        _ ≤ ∑ p ∈ S ×ˢ S, β := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => hβ)
        _ = (#S : ℝ) ^ 2 * β := by rw [Finset.sum_const, Finset.card_product]; ring
    linarith
  have h4 : 2 * ((#S : ℝ) ^ 2 * β) ≤ T := by
    have : 2 * ((#S : ℝ) ^ 2 * β) * Q = ((#S : ℝ) * α₀) ^ 2 := by
      rw [hβdef]; field_simp
    exact le_of_mul_le_mul_right (by rw [this]; exact h1) hQ
  linarith

omit [Fintype G] [MulAction G α] [Fintype α] in
/-- Pairs `(g, h)` of `S` with `h⁻¹ g ∈ S'` number at most `#S' #S`. -/
theorem card_pairs_le_of_mem {S S' : Finset G} {P : Finset (G × G)} (hP : P ⊆ S ×ˢ S)
    (hP' : ∀ p ∈ P, p.2⁻¹ * p.1 ∈ S') : #P ≤ #S' * #S := by
  have hsub : P ⊆ (S' ×ˢ S).image (fun q => (q.2 * q.1, q.2)) := by
    intro p hp
    rw [Finset.mem_image]
    refine ⟨(p.2⁻¹ * p.1, p.2),
      Finset.mem_product.2 ⟨hP' p hp, (Finset.mem_product.1 (hP hp)).2⟩, ?_⟩
    simp
  calc #P ≤ #((S' ×ˢ S).image (fun q => (q.2 * q.1, q.2))) := Finset.card_le_card hsub
    _ ≤ #(S' ×ˢ S) := Finset.card_image_le
    _ = #S' * #S := Finset.card_product _ _

end Steps

/-- **Pigeonhole on ratios**: if `s_n ≤ K^n s_0` with `n > 0`, some step has `s_{k+1} ≤ K s_k`. -/
theorem exists_small_ratio {s : ℕ → ℝ} {K : ℝ} {n : ℕ} (hn : 0 < n) (hK : 0 ≤ K)
    (h : s n ≤ K ^ n * s 0) : ∃ k < n, s (k + 1) ≤ K * s k := by
  by_contra hcon
  push Not at hcon
  have key : ∀ k, k + 1 ≤ n → K ^ (k + 1) * s 0 < s (k + 1) := by
    intro k
    induction k with
    | zero => intro h1; simpa using hcon 0 (by omega)
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hcon (k + 1) (by omega)
      calc K ^ (k + 1 + 1) * s 0 = K * (K ^ (k + 1) * s 0) := by ring
        _ ≤ K * s (k + 1) := mul_le_mul_of_nonneg_left h1.le hK
        _ < s (k + 1 + 1) := h2
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  linarith [key k le_rfl]

/-- The thresholds of §14.2: `β₀ = β`, `β_{n+1} = β_n²/(2Φ)`. -/
noncomputable def nthr (β Φ : ℝ) : ℕ → ℝ
  | 0 => β
  | n + 1 => nthr β Φ n ^ 2 / (2 * Φ)

theorem nthr_nonneg {β Φ : ℝ} (hβ : 0 ≤ β) (hΦ : 0 ≤ Φ) : ∀ n, 0 ≤ nthr β Φ n
  | 0 => hβ
  | n + 1 => by simp only [nthr]; exact div_nonneg (sq_nonneg _) (by positivity)

/-- A lower bound for the thresholds: if `β ≥ rγ` and `Φ ≤ rΦ'`, then
`β_n ≥ r · 2Φ' · (γ/(2Φ'))^{2^n}`. -/
theorem nthr_ge {β Φ r γ Φ' : ℝ} (hr : 0 < r) (hγ : 0 ≤ γ) (hΦ' : 0 < Φ') (hΦ : 0 < Φ)
    (hβ : r * γ ≤ β) (hΦΦ' : Φ ≤ r * Φ') :
    ∀ n, r * (2 * Φ') * (γ / (2 * Φ')) ^ (2 ^ n) ≤ nthr β Φ n
  | 0 => by
      simp only [nthr, pow_zero, pow_one]
      rw [show r * (2 * Φ') * (γ / (2 * Φ')) = r * γ by field_simp]
      exact hβ
  | n + 1 => by
      have ih := nthr_ge hr hγ hΦ' hΦ hβ hΦΦ' n
      have h0 : 0 ≤ r * (2 * Φ') * (γ / (2 * Φ')) ^ (2 ^ n) := by positivity
      simp only [nthr]
      calc r * (2 * Φ') * (γ / (2 * Φ')) ^ (2 ^ (n + 1))
          = (r * (2 * Φ') * (γ / (2 * Φ')) ^ (2 ^ n)) ^ 2 / (2 * (r * Φ')) := by
            rw [pow_succ, pow_mul]; field_simp
        _ ≤ nthr β Φ n ^ 2 / (2 * (r * Φ')) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 ih 2) (by positivity)
        _ ≤ nthr β Φ n ^ 2 / (2 * Φ) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

section Levels

variable {G α : Type*} [Group G] [Fintype G] [DecidableEq G] [MulAction G α] [Fintype α]

/-- The thresholds `β_k` of §14.2 for the source `u` and the first target `w`:
`β₀ = α₀²/(2‖w‖²)` and `β_{k+1} = β_k²/(2‖u‖²)`. -/
noncomputable def levThr (u w : α → ℝ) (α₀ : ℝ) (k : ℕ) : ℝ :=
  nthr (α₀ ^ 2 / (2 * ∑ y, w y ^ 2)) (∑ x, u x ^ 2) k

omit [Fintype G] [DecidableEq G] in
theorem levThr_succ (u w : α → ℝ) (α₀ : ℝ) (k : ℕ) :
    levThr u w α₀ (k + 1) = levThr u w α₀ k ^ 2 / (2 * ∑ x, u x ^ 2) := rfl

omit [Fintype G] [DecidableEq G] [MulAction G α] in
theorem levThr_nonneg (u w : α → ℝ) {α₀ : ℝ} (k : ℕ) : 0 ≤ levThr u w α₀ k :=
  nthr_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) k

/-- The level sets `S_{k+1} = {g : ⟨g u, u⟩ ≥ β_k}` of §14.2. -/
noncomputable def levSet (u w : α → ℝ) (α₀ : ℝ) (k : ℕ) : Finset G :=
  corSet u (levThr u w α₀ k)

omit [DecidableEq G] in
theorem mem_levSet {u w : α → ℝ} {α₀ : ℝ} {k : ℕ} {g : G} :
    g ∈ (levSet u w α₀ k : Finset G) ↔ levThr u w α₀ k ≤ cor u u g := by
  simp [levSet, corSet]

omit [DecidableEq G] in
theorem inv_mem_levSet {u w : α → ℝ} {α₀ : ℝ} {k : ℕ} {g : G}
    (hg : g ∈ (levSet u w α₀ k : Finset G)) : g⁻¹ ∈ (levSet u w α₀ k : Finset G) := by
  rw [mem_levSet] at hg ⊢
  rwa [cor_inv]

/-- **The first step of §14.2**: `#S β₀ ≤ #S₁ ‖u‖²`. -/
theorem card_levSet_zero (u w : α → ℝ) (S : Finset G) {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
    (hS : ∀ g ∈ S, α₀ ≤ cor u w g) (hQ : 0 < ∑ y, w y ^ 2) :
    (#S : ℝ) * levThr u w α₀ 0 ≤ #(levSet u w α₀ 0 : Finset G) * ∑ x, u x ^ 2 := by
  have h1 := card_corPairs u w S hα₀ hS hQ
  have h2 : #(corPairs u S (α₀ ^ 2 / (2 * ∑ y, w y ^ 2))) ≤
      #(levSet u w α₀ 0 : Finset G) * #S :=
    card_pairs_le_of_mem (Finset.filter_subset _ _) (fun p hp => by
      rw [mem_levSet]; exact (Finset.mem_filter.1 hp).2)
  have h2' : (#(corPairs u S (α₀ ^ 2 / (2 * ∑ y, w y ^ 2))) : ℝ) ≤
      #(levSet u w α₀ 0 : Finset G) * #S := by exact_mod_cast h2
  have hΦ : 0 ≤ ∑ x, u x ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rcases Nat.eq_zero_or_pos #S with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, zero_mul]; positivity
  · have hpos' : (0 : ℝ) < #S := by exact_mod_cast hpos
    have : (#S : ℝ) * ((#S : ℝ) * levThr u w α₀ 0) ≤
        (#S : ℝ) * (#(levSet u w α₀ 0 : Finset G) * ∑ x, u x ^ 2) := by
      calc (#S : ℝ) * ((#S : ℝ) * levThr u w α₀ 0) = (#S : ℝ) ^ 2 * levThr u w α₀ 0 := by ring
        _ ≤ _ := h1
        _ ≤ (#(levSet u w α₀ 0 : Finset G) * #S) * ∑ x, u x ^ 2 :=
            mul_le_mul_of_nonneg_right h2' hΦ
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hpos'

/-- **A later step of §14.2**: `#S_{k+1} β_{k+1} ≤ #S_{k+2} ‖u‖²`. -/
theorem card_levSet_succ (u w : α → ℝ) {α₀ : ℝ} (k : ℕ) (hΦ : 0 < ∑ x, u x ^ 2) :
    (#(levSet u w α₀ k : Finset G) : ℝ) * levThr u w α₀ (k + 1) ≤
      #(levSet u w α₀ (k + 1) : Finset G) * ∑ x, u x ^ 2 := by
  set L := (levSet u w α₀ k : Finset G)
  have h1 := card_corPairs u u L (levThr_nonneg u w k) (fun g hg => mem_levSet.1 hg) hΦ
  rw [← levThr_succ] at h1
  have h2 : #(corPairs u L (levThr u w α₀ (k + 1))) ≤
      #(levSet u w α₀ (k + 1) : Finset G) * #L :=
    card_pairs_le_of_mem (Finset.filter_subset _ _) (fun p hp => by
      rw [mem_levSet]; exact (Finset.mem_filter.1 hp).2)
  have h2' : (#(corPairs u L (levThr u w α₀ (k + 1))) : ℝ) ≤
      #(levSet u w α₀ (k + 1) : Finset G) * #L := by exact_mod_cast h2
  rcases Nat.eq_zero_or_pos #L with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, zero_mul]; positivity
  · have hpos' : (0 : ℝ) < #L := by exact_mod_cast hpos
    have : (#L : ℝ) * ((#L : ℝ) * levThr u w α₀ (k + 1)) ≤
        (#L : ℝ) * (#(levSet u w α₀ (k + 1) : Finset G) * ∑ x, u x ^ 2) := by
      calc (#L : ℝ) * ((#L : ℝ) * levThr u w α₀ (k + 1))
          = (#L : ℝ) ^ 2 * levThr u w α₀ (k + 1) := by ring
        _ ≤ _ := h1
        _ ≤ (#(levSet u w α₀ (k + 1) : Finset G) * #L) * ∑ x, u x ^ 2 :=
            mul_le_mul_of_nonneg_right h2' hΦ.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hpos'

/-- **Sizes of the level sets**: `#S_{k+1} ≥ #S (θ/‖u‖²)^{k+1}` while all thresholds are `≥ θ`. -/
theorem card_levSet_ge (u w : α → ℝ) (S : Finset G) {α₀ θ : ℝ} (hα₀ : 0 ≤ α₀)
    (hS : ∀ g ∈ S, α₀ ≤ cor u w g) (hQ : 0 < ∑ y, w y ^ 2) (hΦ : 0 < ∑ x, u x ^ 2)
    (hθ : 0 ≤ θ) {n : ℕ} (hθn : ∀ l ≤ n, θ ≤ levThr u w α₀ l) :
    ∀ k ≤ n, (#S : ℝ) * (θ / ∑ x, u x ^ 2) ^ (k + 1) ≤ #(levSet u w α₀ k : Finset G) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h := card_levSet_zero u w S hα₀ hS hQ
    have h' : (#S : ℝ) * θ ≤ #(levSet u w α₀ 0 : Finset G) * ∑ x, u x ^ 2 :=
      (mul_le_mul_of_nonneg_left (hθn 0 (Nat.zero_le _)) (by positivity)).trans h
    rw [zero_add, pow_one, ← mul_div_assoc, div_le_iff₀ hΦ]
    exact h'
  | succ k ih =>
    intro hk
    have h := card_levSet_succ (G := G) u w (α₀ := α₀) k hΦ
    have hprev := ih (by omega)
    have h' : (#(levSet u w α₀ k : Finset G) : ℝ) * θ ≤
        #(levSet u w α₀ (k + 1) : Finset G) * ∑ x, u x ^ 2 :=
      (mul_le_mul_of_nonneg_left (hθn (k + 1) hk) (by positivity)).trans h
    have hθΦ : 0 ≤ θ / ∑ x, u x ^ 2 := div_nonneg hθ hΦ.le
    calc (#S : ℝ) * (θ / ∑ x, u x ^ 2) ^ (k + 1 + 1)
        = ((#S : ℝ) * (θ / ∑ x, u x ^ 2) ^ (k + 1)) * (θ / ∑ x, u x ^ 2) := by ring
      _ ≤ (#(levSet u w α₀ k : Finset G) : ℝ) * (θ / ∑ x, u x ^ 2) :=
          mul_le_mul_of_nonneg_right hprev hθΦ
      _ ≤ #(levSet u w α₀ (k + 1) : Finset G) := by
          rw [← mul_div_assoc, div_le_iff₀ hΦ]; exact h'

/-- **The growth argument of §14.2 with Tao's theorem**: from a set `S` of maps with
`⟨g u, w⟩ ≥ α₀`, the level sets `S_{k+1} = {g : ⟨g u, u⟩ ≥ β_k}` grow by at most `K` at some
step `k < n` (when the last one has at most `U ≤ K^n #S θ/‖u‖²` elements), and Tao's theorem
applied to `S_{k+1}`, its inverse (equal to it) and its good pairs gives a symmetric set `H ∋ 1`
with `H H ⊆ Y H`, `#Y, #H` small, and a left translate `x H` holding a large part of `S_{k+1}`. -/
theorem approxGroup_of_cor {C : ℝ} (hT : TaoBSGBound C) {G α : Type} [Group G] [Fintype G]
    [DecidableEq G] [MulAction G α] [Fintype α] (u w : α → ℝ) (S : Finset G) {α₀ θ K U : ℝ}
    {n : ℕ} (hn : 0 < n) (hα₀ : 0 ≤ α₀) (hS : ∀ g ∈ S, α₀ ≤ cor u w g) (hSne : S.Nonempty)
    (hQ : 0 < ∑ y, w y ^ 2) (hΦ : 0 < ∑ x, u x ^ 2) (hθ : 0 < θ)
    (hθn : ∀ l ≤ n, θ ≤ levThr u w α₀ l) (hK : 1 ≤ K) (hKθ : ∑ x, u x ^ 2 ≤ K * θ)
    (hU : (#(levSet u w α₀ n : Finset G) : ℝ) ≤ U)
    (hKU : U ≤ K ^ n * (#S * (θ / ∑ x, u x ^ 2))) :
    ∃ k < n, ∃ (H Y : Finset G) (x : G),
      1 ∈ H ∧ H⁻¹ = H ∧ H * H ⊆ Y * H ∧ (#Y : ℝ) ≤ C * K ^ C + 1 ∧
      (#H : ℝ) ≤ C * K ^ C * #(levSet u w α₀ k : Finset G) + 1 ∧
      (#(levSet u w α₀ k : Finset G) : ℝ) ≤
        C * K ^ C * #((levSet u w α₀ k : Finset G) ∩ x • H) ∧
      (#S : ℝ) * (θ / ∑ x, u x ^ 2) ^ (k + 1) ≤ #(levSet u w α₀ k : Finset G) := by
  have hlow := card_levSet_ge u w S hα₀ hS hQ hΦ hθ.le hθn
  have hθΦ : 0 ≤ θ / ∑ x, u x ^ 2 := div_nonneg hθ.le hΦ.le
  have hS0 : (0 : ℝ) < #S := by exact_mod_cast hSne.card_pos
  obtain ⟨k, hk, hratio⟩ := exists_small_ratio
    (s := fun k => (#(levSet u w α₀ k : Finset G) : ℝ)) (K := K) hn (by linarith) (by
      calc (#(levSet u w α₀ n : Finset G) : ℝ) ≤ U := hU
        _ ≤ K ^ n * (#S * (θ / ∑ x, u x ^ 2)) := hKU
        _ ≤ K ^ n * #(levSet u w α₀ 0 : Finset G) :=
            mul_le_mul_of_nonneg_left (by simpa using hlow 0 (Nat.zero_le _))
              (by positivity))
  set L := (levSet u w α₀ k : Finset G) with hLdef
  have hLlow := hlow k hk.le
  have hLpos : (0 : ℝ) < #L :=
    lt_of_lt_of_le (mul_pos hS0 (pow_pos (div_pos hθ hΦ) _)) hLlow
  have hLne : L.Nonempty := Finset.card_pos.1 (by exact_mod_cast hLpos)
  set good := corPairs u L (levThr u w α₀ (k + 1)) with hgood
  set E := good.image (fun p => (p.2⁻¹, p.1)) with hEdef
  have hEsub : E ⊆ L ×ˢ L := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
    have hp' := (Finset.mem_product.1 (Finset.mem_filter.1 hp).1)
    exact Finset.mem_product.2 ⟨inv_mem_levSet hp'.2, hp'.1⟩
  have hEcard : #E = #good := Finset.card_image_of_injective _ (fun p q hpq => by
    simp only [Prod.mk.injEq, inv_inj] at hpq
    exact Prod.ext hpq.2 hpq.1)
  have h1 := card_corPairs u u L (levThr_nonneg u w k) (fun g hg => mem_levSet.1 hg) hΦ
  rw [← levThr_succ] at h1
  have hAB : (#L : ℝ) * #L ≤ K * #E := by
    rw [hEcard]
    have hθk := hθn (k + 1) (by omega)
    have h2 : (#L : ℝ) ^ 2 * θ ≤ #good * ∑ x, u x ^ 2 :=
      (mul_le_mul_of_nonneg_left hθk (by positivity)).trans h1
    have h3 : (#good : ℝ) * ∑ x, u x ^ 2 ≤ #good * (K * θ) :=
      mul_le_mul_of_nonneg_left hKθ (by positivity)
    have h4 : (#L : ℝ) ^ 2 * θ ≤ (K * #good) * θ := by nlinarith
    have := le_of_mul_le_mul_right h4 hθ
    nlinarith
  have hprod : (#(E.image fun e => e.1 * e.2) : ℝ) ≤ K * Real.sqrt (#L * #L) := by
    rw [Real.sqrt_mul_self (by positivity)]
    have hsub : E.image (fun e => e.1 * e.2) ⊆ (levSet u w α₀ (k + 1) : Finset G) := by
      intro z hz
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
      rw [mem_levSet]
      exact (Finset.mem_filter.1 hp).2
    calc (#(E.image fun e => e.1 * e.2) : ℝ) ≤ #(levSet u w α₀ (k + 1) : Finset G) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ K * #L := hratio
  obtain ⟨H, Y, x, -, hinv, hHY, hY, hH, hA⟩ :=
    hT G L L E K hK hLne hLne hEsub hAB hprod
  obtain ⟨hinv', hHY'⟩ := approx_insert_one hinv hHY
  rw [Real.sqrt_mul_self (by positivity)] at hH
  have hCK : 0 ≤ C * K ^ C := by
    by_contra hneg
    push Not at hneg
    have : C * K ^ C * #(L ∩ x • H) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (by positivity)
    linarith
  refine ⟨k, hk, insert 1 H, insert 1 Y, x, Finset.mem_insert_self _ _, hinv', hHY', ?_, ?_, ?_,
    hLlow⟩
  · have : (#(insert 1 Y) : ℝ) ≤ #Y + 1 := by exact_mod_cast Finset.card_insert_le _ _
    linarith
  · have : (#(insert 1 H) : ℝ) ≤ #H + 1 := by exact_mod_cast Finset.card_insert_le _ _
    linarith
  · have hsub : L ∩ x • H ⊆ L ∩ x • insert 1 H :=
      Finset.inter_subset_inter_left (Finset.smul_finset_subset_smul_finset
        (Finset.subset_insert _ _))
    have : (#(L ∩ x • H) : ℝ) ≤ #(L ∩ x • insert 1 H) := by exact_mod_cast Finset.card_le_card hsub
    calc (#L : ℝ) ≤ C * K ^ C * #(L ∩ x • H) := hA
      _ ≤ C * K ^ C * #(L ∩ x • insert 1 H) := mul_le_mul_of_nonneg_left this hCK

end Levels

end ArithmeticRigidity.AssertionB
