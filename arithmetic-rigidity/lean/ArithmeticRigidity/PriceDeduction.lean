/-
Theorem C of the paper: the deduction from Price's assertions, formalized.

Paper: `arithmetic-rigidity/hexagon/part1.tex`, Section `qr:sub:pricemain` (Theorems
`qr:thm:main`, `qr:thm:headline`, first assertion) with what it uses from Section
`qr:sec:box` (Definition `qr:def:box`, Lemma `qr:lem:boxMS`, Theorem `qr:thm:B2`, item 1) and
Definition `qr:def:MSstar`. The main result is `theoremC_of_inputs`, Nothing in this file is assumed: there is no `sorry`.

THE CHAIN OF STEPS

1. `cSq_le_one`: `c_□ ≤ 1`, so that `c < 0.9 c_□` allows constants
   `c/α < κ₀ < c_□`, `c/κ₀ < α < c₀ < 0.9`, `c/α < θ < 1`, `c < c₁ < 1` (`theoremC_core`).
2. `liesInField_of_P1`: (P1), after a similarity that moves two points of `P` to `0, 1`, puts
   `P` in a conjugation-stable field of degree at most `100 W²`.
3. `bounded_box` (Theorem `qr:thm:B2`, item 1): (P2) gives `S₀ ⊆ P`, `|S₀| ≥ c₀ n`, in a box
   of parameter `L^δ`, enlarged to `T₀ = L^{δ₀/2}` (`admitsBox_mono`); `descent` iterates
   (P3), `T ↦ √T`, down to a parameter `≤ T_*`, where `T_*` depends only on the constants;
   the result is `S ⊆ P` with `|S| ≥ α n` in a box of parameter `T_*`.
4. `finite_fields` (Hermite): the fields of boxes of parameter `T_*` form a finite set.
5. `nonreal_of_box`: the field of the box of `S` is not real, because a collinear set of `m`
   points has at least `(m - 1)/2` distances (`card_le_of_real`).
6. `box_modelSet` (Lemma `qr:lem:boxMS`): `φ(S) ⊆ M(𝔞₁, R)`, `𝔞₁ = M⁻¹ 𝔞`, with
   `|S| ≥ e^{-T} M^{-d} ∏ R_σ / N𝔞₁`; here `M = ⌊e^T⌋!` instead of the least common multiple.
7. `msat_scale`, `msat_uniform` (the remark after Definition `qr:def:MSstar`): `MS*` is
   invariant under `𝔞 ↦ x 𝔞`, and the class group is finite, so the threshold `n₁` of `MS*`
   can be taken uniform in the ideal. `field_step`: for each field `K₀ ≠ ℚ(ω)`, large sets in
   a box of parameter `T_*` with field `K₀` have `D(S) ≥ κ₀ |S| / √(log |S|)`.
8. `theoremC_core`: the thresholds of 7 are bounded over the finite list of 4; for large `n`
   the bound of 7 contradicts `D(P) ≤ c n / √(log 2n)` (`final_contra`, uses `c < α κ₀`), so
   the field of the box is `ℚ(ω)`, and `similar_of_large_subset_in_Qω` (`Geometry.lean`)
   puts all of `P` in the triangular lattice.

Differences from the paper's proof. The field `K(P)`, field robustness (Theorem
`qr:thm:robust`), Lemma `qr:lem:boxfield`, and items 2 and 3 of Theorem `qr:thm:B2` are not
needed for the first assertion of Theorem `qr:thm:headline` and are not formalized. The
degree bound `(log T_*)³` of the final box is not used (the finite list of fields only needs
the bound for the discriminant). The starting parameter is `L^{δ₀/2}` with `L` of `P`, not
of the subset.

ISSUES WITH THE STATEMENTS (none required changing a statement)

(1) The numerical input. The deduction needs `c_□ ≤ 1` (the paper: "since `c < 0.9 c_□` and
    `c_□ < 1`"): with `1 < c_□` the range `c < 0.9 c_□` would contain `c ≥ 0.9`, for which
    (P2) and (P3) give nothing (`α < c₀ < 0.9` and `c/α ≤ θ < 1`). `Gap`, and now
    `Constants.lean`, give only `c_□ < 1.066`. `cSq_le_one` below proves `c_□ ≤ 1` (Euler
    factors over `n ≡ 3 (mod 4)`, `n ≥ 7`, bounded by a telescoping product; `c_□² ≤ 0.97`).
    It belongs in `Constants.lean`. Of `Gap` only the second and third conjuncts are used
    (`κ_{ℚ(i)} = c_□`, and `κ_K ≥ 1.066` otherwise); `0 < c_△`, `c_△ < c_□`, `c_□ < 1.066`
    and `κ_{ℚ(ω)} = c_△` are not used.
(2) `MSstar` gives a threshold `n₁` that depends on the ideal `𝔞` (as in Definition
    `qr:def:MSstar`), while the ideal of a box is arbitrary. The paper's remark that `n₁`
    depends only on the class of `𝔞` is proved here (`msat_scale`, `msat_uniform`), with the
    finiteness of the class group from Mathlib. No change.
(3) `PriceP1` is stated for sets that contain `0` and `1`; `liesInField_of_P1` normalizes.
    `PriceP3` allows any real `C₀`, `T_θ`; the proof uses `max C₀ 0` and `T_* ≥ e`.
    `FewDistances c` with `c ≤ 0` is impossible for `n ≥ 2` (`not_fewDistances_of_nonpos`).
-/
import ArithmeticRigidity.Price
import ArithmeticRigidity.Geometry

open NumberField

namespace ArithmeticRigidity

namespace PriceDeduction

/-! ### The constant `c_□ ≤ 1` -/

/-- The Euler factor `(1 - n⁻²)⁻¹`. -/
noncomputable def fac (n : ℕ) : ℝ := (1 - (n : ℝ) ^ (-2 : ℤ))⁻¹

lemma fac_eq {n : ℕ} (hn : 2 ≤ n) :
    fac n = (n : ℝ) ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) + 1)) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (n : ℝ) + 1 ≠ 0 := by linarith
  have h4 : (n : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (n : ℝ) ^ 2 - 1 = ((n : ℝ) - 1) * ((n : ℝ) + 1) := by ring
    rw [this]; exact mul_ne_zero h1 h3
  unfold fac
  rw [zpow_neg, zpow_ofNat]
  field_simp
  ring

lemma one_le_fac {n : ℕ} (hn : 2 ≤ n) : 1 ≤ fac n := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [fac_eq hn, le_div_iff₀ (by nlinarith)]
  nlinarith

/-- The comparison function for the telescoping bound over `n ≡ 3 (mod 4)`. -/
noncomputable def hh (x : ℝ) : ℝ := (4 * x - 11) / (4 * x - 12)

lemma one_le_hh {x : ℝ} (hx : 7 ≤ x) : 1 ≤ hh x := by
  unfold hh
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma fac_mul_hh {n : ℕ} (hn : 7 ≤ n) : fac n * hh ((n : ℝ) + 4) ≤ hh n := by
  have h7 : (7 : ℝ) ≤ n := by exact_mod_cast hn
  rw [fac_eq (by omega)]
  unfold hh
  have a1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have a2 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have a3 : (0 : ℝ) < 4 * ((n : ℝ) + 4) - 12 := by linarith
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (mul_pos a1 a2) a3) (by linarith)]
  have e : (4 * (n : ℝ) - 11) * (((n : ℝ) - 1) * ((n : ℝ) + 1) * (4 * ((n : ℝ) + 4) - 12)) -
      (n : ℝ) ^ 2 * (4 * ((n : ℝ) + 4) - 11) * (4 * (n : ℝ) - 12) = 28 * n + 44 := by ring
  linarith

lemma prod_range_fac_le (k : ℕ) :
    (∏ i ∈ Finset.range k, fac (7 + 4 * i)) * hh ((7 : ℝ) + 4 * k) ≤ 17 / 16 := by
  induction k with
  | zero => simp [hh]; norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have h := fac_mul_hh (n := 7 + 4 * k) (by omega)
    have hp : 0 ≤ ∏ i ∈ Finset.range k, fac (7 + 4 * i) :=
      Finset.prod_nonneg fun i _ => zero_le_one.trans (one_le_fac (by omega))
    have e : ((7 + 4 * k : ℕ) : ℝ) + 4 = 7 + 4 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    have e' : ((7 + 4 * k : ℕ) : ℝ) = 7 + 4 * (k : ℝ) := by push_cast; ring
    rw [e, e'] at h
    calc _ = (∏ i ∈ Finset.range k, fac (7 + 4 * i)) *
          (fac (7 + 4 * k) * hh (7 + 4 * ((k + 1 : ℕ) : ℝ))) := by ring
      _ ≤ (∏ i ∈ Finset.range k, fac (7 + 4 * i)) * hh (7 + 4 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left h hp
      _ ≤ 17 / 16 := ih

lemma prod_fac_le_tail (t : Finset ℕ) (ht : ∀ n ∈ t, n % 4 = 3 ∧ 7 ≤ n) :
    ∏ n ∈ t, fac n ≤ 17 / 16 := by
  set k : ℕ := t.sup id + 1 with hk
  have hsub : t ⊆ (Finset.range k).image fun i => 7 + 4 * i := by
    intro n hn
    have h1 : n ≤ t.sup id := Finset.le_sup (f := id) hn
    obtain ⟨h4, h7⟩ := ht n hn
    exact Finset.mem_image.mpr ⟨(n - 7) / 4, Finset.mem_range.mpr (by omega), by omega⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hp : 0 ≤ ∏ i ∈ Finset.range k, fac (7 + 4 * i) :=
    Finset.prod_nonneg fun i _ => zero_le_one.trans (one_le_fac (by omega))
  calc ∏ n ∈ t, fac n ≤ ∏ n ∈ (Finset.range k).image fun i => 7 + 4 * i, fac n := by
        apply Finset.prod_le_prod_of_subset_of_one_le₀ hsub
        · exact fun n hn => zero_le_one.trans (one_le_fac (by have := (ht n hn).2; omega))
        · intro n hn _
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hn
          exact one_le_fac (by omega)
    _ = ∏ i ∈ Finset.range k, fac (7 + 4 * i) :=
        Finset.prod_image fun i _ j _ h => by omega
    _ ≤ (∏ i ∈ Finset.range k, fac (7 + 4 * i)) * hh ((7 : ℝ) + 4 * k) :=
        le_mul_of_one_le_right hp (one_le_hh (by linarith))
    _ ≤ 17 / 16 := prod_range_fac_le k

lemma prod_fac_le (t : Finset ℕ) (ht : ∀ n ∈ t, n = 3 ∨ (n % 4 = 3 ∧ 7 ≤ n)) :
    ∏ n ∈ t, fac n ≤ 153 / 128 := by
  have h2 : ∀ n ∈ t, 2 ≤ n := fun n hn => by rcases ht n hn with h | h <;> omega
  have f3 : fac 3 = 9 / 8 := by rw [fac_eq (by norm_num)]; norm_num
  calc ∏ n ∈ t, fac n ≤ ∏ n ∈ insert 3 (t.erase 3), fac n := by
        apply Finset.prod_le_prod_of_subset_of_one_le₀
        · intro n hn
          by_cases h : n = 3
          · simp [h]
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hn⟩)
        · exact fun n hn => zero_le_one.trans (one_le_fac (h2 n hn))
        · intro n hn _
          rcases Finset.mem_insert.mp hn with h | h
          · exact h ▸ one_le_fac (by norm_num)
          · exact one_le_fac (h2 n (Finset.mem_of_mem_erase h))
    _ = fac 3 * ∏ n ∈ t.erase 3, fac n := Finset.prod_insert (Finset.notMem_erase 3 t)
    _ ≤ 9 / 8 * (17 / 16) := by
        rw [f3]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply prod_fac_le_tail
        intro n hn
        obtain ⟨hne, hnt⟩ := Finset.mem_erase.mp hn
        rcases ht n hnt with h | h
        · exact absurd h hne
        · exact h
    _ = 153 / 128 := by norm_num

lemma eulerProd_four_le : eulerProd 4 3 ≤ 153 / 128 := by
  have e : eulerProd 4 3 = ∏' p : {p : ℕ // p.Prime ∧ p % 4 = 3}, fac p := rfl
  rw [e]
  by_cases hm : Multipliable fun p : {p : ℕ // p.Prime ∧ p % 4 = 3} => fac p
  · refine hm.tprod_le_of_prod_le fun s => ?_
    have e : ∏ i ∈ s, fac i = ∏ n ∈ s.map (Function.Embedding.subtype _), fac n := by
      rw [Finset.prod_map]; rfl
    rw [e]
    apply prod_fac_le
    intro n hn
    obtain ⟨p, -, rfl⟩ := Finset.mem_map.mp hn
    have hp := p.2.1
    have hr := p.2.2
    simp only [Function.Embedding.subtype_apply]
    by_contra hcon
    push Not at hcon
    have h3 := hcon.1
    have h7 : (p : ℕ) < 7 := by
      by_contra h; exact absurd (hcon.2 hr) (by omega)
    have := hp.two_le
    omega
  · rw [tprod_eq_one_of_not_multipliable hm]; norm_num

/-- `c_□ ≤ 1` (in fact `c_□ = 0.97303…`). The paper uses `c_□ < 1` in the choice of the
constants in the proof of Theorem `qr:thm:headline`. -/
theorem cSq_le_one : cSq ≤ 1 := by
  unfold cSq
  have h4 := eulerProd_four_le
  have hpi := Real.pi_gt_d2
  apply Real.sqrt_le_one.mpr
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  nlinarith

/-! ### Elementary facts -/

/-- Everything is large when `n` is large. -/
theorem large_n (X : ℝ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    X ≤ n ∧ X ≤ Real.log (2 * n) ∧ X ≤ Real.log (Real.log (2 * n)) := by
  refine ⟨⌈Real.exp (Real.exp (max X 0))⌉₊, fun n hn => ?_⟩
  set Y := max X 0 with hY
  have hXY : X ≤ Y := le_max_left _ _
  have hn' : Real.exp (Real.exp Y) ≤ n := Nat.ceil_le.mp hn
  have hY1 : Y ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
  have hY2 : Real.exp Y ≤ Real.exp (Real.exp Y) := by
    linarith [Real.add_one_le_exp (Real.exp Y)]
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn'
  have hlog : Real.exp Y ≤ Real.log (2 * n) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith
  have hloglog : Y ≤ Real.log (Real.log (2 * n)) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hlog)]; exact hlog
  exact ⟨by linarith, by linarith, by linarith⟩

theorem not_fewDistances_of_nonpos {c : ℝ} (hc : c ≤ 0) {P : Finset ℂ} (hn : 2 ≤ P.card) :
    ¬ FewDistances c P := by
  intro hF
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hn
  have hD : 0 < D P := Finset.card_pos.mpr ⟨_, mem_distSet.mpr ⟨p, hp, q, hq, hpq, rfl⟩⟩
  unfold FewDistances at hF
  have h1 : c * P.card / Real.sqrt (Real.log (2 * P.card)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc (Nat.cast_nonneg _))
      (Real.sqrt_nonneg _)
  have h2 : (0 : ℝ) < D P := by exact_mod_cast hD
  linarith

/-- Hermite's theorem: the fields of boxes of parameter `T` form a finite set (paper, proof
of Theorem `qr:thm:main`, the list `𝓛(T_*)`). -/
theorem finite_fields (T : ℝ) :
    {K₀ : IntermediateField ℚ ℂ | ∃ S : Finset ℂ, AdmitsBoxWithField S T K₀}.Finite := by
  have h := NumberField.finite_of_discr_bdd ℂ ⌈Real.exp T⌉₊
  refine (h.image Subtype.val).subset ?_
  rintro K₀ ⟨S, hfin, -, a, b, -, 𝔞, -, R, -, hdata⟩
  refine ⟨⟨K₀, hfin⟩, ?_, rfl⟩
  have h1 := hdata.1
  have : NumberField K₀ := numberFieldOfFinite K₀ hfin
  have h2 : |(NumberField.discr K₀ : ℝ)| ≤ Real.exp T := by
    rcases eq_or_lt_of_le (abs_nonneg (NumberField.discr K₀ : ℝ)) with h0 | h0
    · rw [← h0]; exact (Real.exp_pos T).le
    · exact (Real.log_le_iff_le_exp h0).mp h1
  have h3 : ((|NumberField.discr K₀| : ℤ) : ℝ) ≤ ((⌈Real.exp T⌉₊ : ℕ) : ℝ) := by
    push_cast
    exact h2.trans (Nat.le_ceil _)
  show |NumberField.discr K₀| ≤ ((⌈Real.exp T⌉₊ : ℕ) : ℤ)
  exact_mod_cast h3

/-- A set of `m` points on the real line has at least `(m - 1) / 2` distances. -/
theorem card_le_of_real (T : Finset ℂ) (hT : ∀ z ∈ T, z.im = 0) : T.card ≤ 2 * D T + 1 := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  by_contra hcon
  push Not at hcon
  have hmaps : ∀ s ∈ T.erase x₀, dist s x₀ ∈ distSet T := fun s hs =>
    mem_distSet.mpr ⟨s, Finset.mem_of_mem_erase hs, x₀, hx₀, Finset.ne_of_mem_erase hs, rfl⟩
  have hc : (distSet T).card * 2 < (T.erase x₀).card := by
    rw [Finset.card_erase_of_mem hx₀]
    have : (distSet T).card = D T := rfl
    omega
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hc
  obtain ⟨s₁, s₂, s₃, h₁, h₂, h₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp hy
  simp only [Finset.mem_filter, Finset.mem_erase] at h₁ h₂ h₃
  have key : ∀ s ∈ T, dist s x₀ = |s.re - x₀.re| := by
    intro s hs
    rw [Complex.dist_eq]
    have : s - x₀ = ((s.re - x₀.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hT s hs, hT x₀ hx₀]
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  have hre : ∀ s t, s ∈ T → t ∈ T → s ≠ t → s.re ≠ t.re := fun s t hs ht hne h =>
    hne (Complex.ext h (by rw [hT s hs, hT t ht]))
  have e1 := (key s₁ h₁.1.2).symm.trans h₁.2
  have e2 := (key s₂ h₂.1.2).symm.trans h₂.2
  have e3 := (key s₃ h₃.1.2).symm.trans h₃.2
  have a12 := abs_eq_abs.mp (e1.trans e2.symm)
  have a13 := abs_eq_abs.mp (e1.trans e3.symm)
  have r12 := hre s₁ s₂ h₁.1.2 h₂.1.2 h12
  have r13 := hre _ _ h₁.1.2 h₃.1.2 h13
  have r23 := hre _ _ h₂.1.2 h₃.1.2 h23
  rcases a12 with a | a
  · exact r12 (by linarith)
  rcases a13 with b | b
  · exact r13 (by linarith)
  · exact r23 (by linarith)

theorem similarity_injective {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    Function.Injective fun z : ℂ => a * z + b := fun x y hxy => by
  have : a * (x - y) = 0 := by
    have h : a * x + b = a * y + b := hxy
    linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h ha
  · exact sub_eq_zero.mp h

/-- The field of a box of a set with few distances is not real (paper, proof of Theorem
`qr:thm:main`: "It is not real"). -/
theorem nonreal_of_box {S : Finset ℂ} {T : ℝ} {K₀ : IntermediateField ℚ ℂ}
    (h : AdmitsBoxWithField S T K₀) (hS : 2 * D S + 1 < S.card) : ∃ z ∈ K₀, z.im ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hfinK, -, a, b, ha, 𝔞, -, R, -, hdata⟩ := h
  have := card_le_of_real (S.image fun z => a * z + b) (by
    intro w hw; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    exact hcon _ (hdata.2.2 z hz).1)
  rw [D_image_similarity S a b ha,
    Finset.card_image_of_injective _ (similarity_injective ha b)] at this
  omega


theorem fewDistances_mono' {c c' : ℝ} {P : Finset ℂ} (h : c ≤ c') (hP : FewDistances c P) :
    FewDistances c' P := by
  unfold FewDistances at *
  refine hP.trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)

/-! ### Boxes: enlarging the parameter -/

theorem admitsBoxWithField_mono {S : Finset ℂ} {T T' : ℝ} (h : T ≤ T')
    {K₀ : IntermediateField ℚ ℂ} (hb : AdmitsBoxWithField S T K₀) :
    AdmitsBoxWithField S T' K₀ := by
  obtain ⟨hfin, hconj, a, b, ha, 𝔞, h𝔞, R, hR, h1, h2, h3⟩ := hb
  have : NumberField K₀ := numberFieldOfFinite K₀ hfin
  refine ⟨hfin, hconj, a, b, ha, 𝔞, h𝔞, R, hR, h1.trans h, h2.trans ?_, fun z hz => ?_⟩
  · have hN : (0 : ℝ) ≤ ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ) := by
      exact_mod_cast FractionalIdeal.absNorm_nonneg 𝔞
    have he : Real.exp T ≤ Real.exp T' := Real.exp_le_exp.mpr h
    gcongr
  · obtain ⟨hmem, hσ, m, hm1, hm2, hm3⟩ := h3 z hz
    exact ⟨hmem, hσ, m, hm1, hm2.trans (Real.exp_le_exp.mpr h), hm3⟩

theorem admitsBox_mono {S : Finset ℂ} {T T' : ℝ} (h : T ≤ T') {d : ℕ}
    (hb : AdmitsBox S T d) : AdmitsBox S T' d := by
  obtain ⟨K₀, hd, hK⟩ := hb
  exact ⟨K₀, hd, admitsBoxWithField_mono h hK⟩

/-! ### Subsets and similar copies -/

theorem fewDistances_subset {c θ : ℝ} {P Q : Finset ℂ} (hQP : Q ⊆ P) (hF : FewDistances c P)
    (hc : 0 ≤ c) (h : c * P.card ≤ θ * Q.card) (hQ : 1 ≤ Q.card) : FewDistances θ Q := by
  unfold FewDistances at *
  have hD : (D Q : ℝ) ≤ D P := by exact_mod_cast D_mono hQP
  have hcard : (Q.card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card hQP
  have hQ1 : (1 : ℝ) ≤ Q.card := by exact_mod_cast hQ
  have hl1 : 0 < Real.log (2 * Q.card) := Real.log_pos (by linarith)
  have hl2 : Real.log (2 * Q.card) ≤ Real.log (2 * P.card) :=
    Real.log_le_log (by linarith) (by linarith)
  have hs1 : 0 < Real.sqrt (Real.log (2 * Q.card)) := Real.sqrt_pos.mpr hl1
  calc (D Q : ℝ) ≤ D P := hD
    _ ≤ c * P.card / Real.sqrt (Real.log (2 * P.card)) := hF
    _ ≤ c * P.card / Real.sqrt (Real.log (2 * Q.card)) :=
        div_le_div_of_nonneg_left (by positivity) hs1 (Real.sqrt_le_sqrt hl2)
    _ ≤ θ * Q.card / Real.sqrt (Real.log (2 * Q.card)) := div_le_div_of_nonneg_right h hs1.le

/-- (P1) for sets that are not normalized: a similarity moves two points to `0` and `1`. The
constant `C` in the bound on distances is `1` in (P1); the argument is the same for every `C`. -/
theorem liesInField_of_P1 {C : ℝ} {nA : ℕ}
    (h1 : ∀ P : Finset ℂ, nA ≤ P.card → FewDistances C P → (0 : ℂ) ∈ P → (1 : ℂ) ∈ P →
      FiniteDimensional ℚ (IntermediateField.adjoin ℚ (P : Set ℂ)) ∧
      ConjStable (IntermediateField.adjoin ℚ (P : Set ℂ)) ∧
      (Module.finrank ℚ (IntermediateField.adjoin ℚ (P : Set ℂ)) : ℝ) ≤ 100 * Wof P ^ 2)
    (P : Finset ℂ) (hn : nA ≤ P.card) (h2 : 2 ≤ P.card) (hF : FewDistances C P) :
    LiesInFieldOfDegLE P (100 * Wof P ^ 2) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h2
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
  have ha : (q - p)⁻¹ ≠ 0 := inv_ne_zero hqp
  have hcard : (P.image fun z => (q - p)⁻¹ * z + -p * (q - p)⁻¹).card = P.card :=
    Finset.card_image_of_injective _ (similarity_injective ha _)
  have h0 : (0 : ℂ) ∈ P.image fun z => (q - p)⁻¹ * z + -p * (q - p)⁻¹ :=
    Finset.mem_image.mpr ⟨p, hp, by ring⟩
  have h1' : (1 : ℂ) ∈ P.image fun z => (q - p)⁻¹ * z + -p * (q - p)⁻¹ :=
    Finset.mem_image.mpr ⟨q, hq, by field_simp; ring⟩
  have hF' : FewDistances C (P.image fun z => (q - p)⁻¹ * z + -p * (q - p)⁻¹) := by
    unfold FewDistances
    rw [D_image_similarity P _ _ ha, hcard]
    exact hF
  obtain ⟨hfin, hconj, hdeg⟩ := h1 _ (hcard ▸ hn) hF' h0 h1'
  have hW : Wof (P.image fun z => (q - p)⁻¹ * z + -p * (q - p)⁻¹) = Wof P := by
    unfold Wof Lof; rw [hcard]
  rw [hW] at hdeg
  exact ⟨_, _, ha, _, hfin, hconj, hdeg, fun z hz =>
    IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz))⟩

/-! ### Theorem B2, item 1: a box of bounded parameter -/

/-- The iteration of (P3) (paper, proof of Theorem `qr:thm:B2`, Step 1). The invariant is
`|Q| ≥ N (1 - (C₀/15) / (log T)⁴)`: the losses of the earlier steps form a geometric series
with ratio `1/16`. -/
theorem descent {δ₀ θ C₀ Tθ Tstar s : ℝ}
    (h3 : ∀ (P : Finset ℂ) (T : ℝ) (d : ℕ), FewDistances θ P → AdmitsBox P T d →
      (d : ℝ) ≤ Real.log T ^ 3 → Tθ ≤ T → T ≤ Lof P ^ δ₀ →
      ∃ S ⊆ P, (P.card : ℝ) * (1 - C₀ / Real.log T ^ 4) ≤ S.card ∧
        AdmitsBoxDegLE S (Real.sqrt T) (Real.log (Real.sqrt T) ^ 3))
    (hC₀ : 0 ≤ C₀) (hTθ : Tθ ≤ Tstar) (he : Real.exp 1 ≤ Tstar)
    (hs : 16 / 15 * C₀ / Real.log Tstar ^ 4 ≤ s) (hs1 : s ≤ 1)
    {N T₀ : ℝ} (hN : 0 ≤ N) {P₀ : Finset ℂ}
    (hgood : ∀ Q ⊆ P₀, N * (1 - s) ≤ Q.card → FewDistances θ Q ∧ T₀ ≤ Lof Q ^ δ₀) :
    ∀ (k : ℕ) (Q : Finset ℂ) (T : ℝ) (d : ℕ), Q ⊆ P₀ → Tstar < T → T ≤ T₀ →
      Real.log T ≤ 2 ^ k * Real.log Tstar → AdmitsBox Q T d → (d : ℝ) ≤ Real.log T ^ 3 →
      N * (1 - C₀ / 15 / Real.log T ^ 4) ≤ Q.card →
      ∃ S ⊆ Q, N * (1 - s) ≤ S.card ∧ AdmitsBoxDegLE S Tstar (Real.log Tstar ^ 3) := by
  have hTpos : 0 < Tstar := lt_of_lt_of_le (Real.exp_pos 1) he
  have hu1 : 1 ≤ Real.log Tstar := by rw [Real.le_log_iff_exp_le hTpos]; exact he
  intro k
  induction k with
  | zero =>
    intro Q T d _ hT _ hk
    exfalso
    have : Real.log Tstar < Real.log T := Real.log_lt_log hTpos hT
    rw [pow_zero, one_mul] at hk
    linarith
  | succ k ih =>
    intro Q T d hQ hT hT₀ hk hbox hd hcard
    have hTp : 0 < T := hTpos.trans hT
    have huT : Real.log Tstar < Real.log T := Real.log_lt_log hTpos hT
    have hu0 : 0 < Real.log T := by linarith
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = C₀ / Real.log T ^ 4 := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have hxs : 16 / 15 * x ≤ s := by
      refine le_trans ?_ hs
      rw [hx, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact div_le_div_of_nonneg_left hC₀ (by positivity)
        (pow_le_pow_left₀ (by linarith) huT.le 4)
    have hcard' : N * (1 - x / 15) ≤ Q.card := by
      have : C₀ / 15 / Real.log T ^ 4 = x / 15 := by rw [hx]; ring
      rwa [this] at hcard
    have hQgood := hgood Q hQ (le_trans (mul_le_mul_of_nonneg_left (by linarith) hN) hcard')
    obtain ⟨Q₁, hQ₁, hQ₁card, d₁, hd₁, hbox₁⟩ :=
      h3 Q T d hQgood.1 hbox hd (hTθ.trans hT.le) (hT₀.trans hQgood.2)
    rw [← hx] at hQ₁card
    have hlogsqrt : Real.log (Real.sqrt T) = Real.log T / 2 := Real.log_sqrt hTp.le
    have hQ₁card' : N * (1 - 16 / 15 * x) ≤ Q₁.card := by
      have hx1 : x ≤ 1 := by linarith
      have h1 : N * (1 - x / 15) * (1 - x) ≤ Q.card * (1 - x) :=
        mul_le_mul_of_nonneg_right hcard' (by linarith)
      have h2 : N * (1 - x / 15) * (1 - x) - N * (1 - 16 / 15 * x) = N * (x ^ 2 / 15) := by ring
      have h3 : 0 ≤ N * (x ^ 2 / 15) := by positivity
      linarith
    rcases le_or_gt (Real.sqrt T) Tstar with hcase | hcase
    · refine ⟨Q₁, hQ₁, le_trans (mul_le_mul_of_nonneg_left (by linarith) hN) hQ₁card', d₁, ?_,
        admitsBox_mono hcase hbox₁⟩
      refine hd₁.trans (pow_le_pow_left₀ ?_
        (Real.log_le_log (Real.sqrt_pos.mpr hTp) hcase) 3)
      rw [hlogsqrt]; linarith
    · have hsq1 : 1 ≤ Real.sqrt T := by
        have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        linarith
      have hsqT : Real.sqrt T ≤ T := by nlinarith [Real.mul_self_sqrt hTp.le]
      obtain ⟨S, hS, hScard, hSbox⟩ := ih Q₁ (Real.sqrt T) d₁ (hQ₁.trans hQ) hcase
        (hsqT.trans hT₀) (by rw [hlogsqrt]; rw [pow_succ] at hk; linarith) hbox₁ hd₁ (by
          rw [hlogsqrt]
          have : C₀ / 15 / (Real.log T / 2) ^ 4 = 16 / 15 * x := by
            rw [hx]; field_simp; ring
          rw [this]; exact hQ₁card')
      exact ⟨S, hS.trans hQ₁, hScard, hSbox⟩

/-- Theorem `qr:thm:B2`, item 1: a subset of proportion `α` in a box of bounded parameter. -/
theorem bounded_box {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (h1 : PriceP1) (h2 : PriceP2 δ₀) (h3 : PriceP3 δ₀)
    {c c₁ c₀ θ α : ℝ} (hc : 0 < c) (hc1 : c ≤ c₁) (hc1' : c₁ < 1) (hα : 0 < α)
    (hαc₀ : α < c₀) (hc₀ : c₀ < 0.9) (hθ : θ < 1) (hcθ : c ≤ θ * α) :
    ∃ (Tstar : ℝ) (n₀ : ℕ), ∀ P : Finset ℂ, n₀ ≤ P.card → FewDistances c P →
      ∃ S ⊆ P, α * P.card ≤ S.card ∧ AdmitsBoxDegLE S Tstar (Real.log Tstar ^ 3) := by
  obtain ⟨nA, hA1⟩ := h1
  obtain ⟨δ, hδ, hδ', n₁, hP2⟩ := h2 c₁ hc1' c₀ hc₀
  obtain ⟨C₀', Tθ, hP3'⟩ := h3 θ hθ
  obtain ⟨C₀, hC₀def⟩ : ∃ C₀ : ℝ, C₀ = max C₀' 0 := ⟨_, rfl⟩
  have hC₀ : 0 ≤ C₀ := hC₀def ▸ le_max_right _ _
  have hP3 : ∀ (P : Finset ℂ) (T : ℝ) (d : ℕ), FewDistances θ P → AdmitsBox P T d →
      (d : ℝ) ≤ Real.log T ^ 3 → Tθ ≤ T → T ≤ Lof P ^ δ₀ →
      ∃ S ⊆ P, (P.card : ℝ) * (1 - C₀ / Real.log T ^ 4) ≤ S.card ∧
        AdmitsBoxDegLE S (Real.sqrt T) (Real.log (Real.sqrt T) ^ 3) := by
    intro P T d a b c e f
    obtain ⟨S, hS, hcard, hb⟩ := hP3' P T d a b c e f
    refine ⟨S, hS, le_trans ?_ hcard, hb⟩
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have : C₀' / Real.log T ^ 4 ≤ C₀ / Real.log T ^ 4 :=
      div_le_div_of_nonneg_right (hC₀def ▸ le_max_left _ _) (by positivity)
    linarith
  have hθ0 : 0 < θ := by
    by_contra h
    push Not at h
    nlinarith
  have hc₀pos : 0 < c₀ := hα.trans hαc₀
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 - α / c₀ := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs, sub_pos, div_lt_one hc₀pos]; exact hαc₀
  have hs1 : s ≤ 1 := by rw [hs]; have := div_pos hα hc₀pos; linarith
  have hsc : (1 - s) * c₀ = α := by rw [hs]; field_simp; ring
  obtain ⟨Tstar, hTstar⟩ : ∃ Tstar : ℝ, Tstar = max (Real.exp (max 1 (16 / 15 * C₀ / s))) Tθ :=
    ⟨_, rfl⟩
  have he' : Real.exp (max 1 (16 / 15 * C₀ / s)) ≤ Tstar := hTstar ▸ le_max_left _ _
  have he : Real.exp 1 ≤ Tstar := le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) he'
  have hTθ : Tθ ≤ Tstar := hTstar ▸ le_max_right _ _
  have hTpos : 0 < Tstar := lt_of_lt_of_le (Real.exp_pos 1) he
  have hlogT : max 1 (16 / 15 * C₀ / s) ≤ Real.log Tstar := by
    rw [Real.le_log_iff_exp_le hTpos]; exact he'
  have hu1 : 1 ≤ Real.log Tstar := le_trans (le_max_left _ _) hlogT
  have hsT : 16 / 15 * C₀ / Real.log Tstar ^ 4 ≤ s := by
    have h1 : 16 / 15 * C₀ / s ≤ Real.log Tstar := le_trans (le_max_right _ _) hlogT
    have h2 : Real.log Tstar ≤ Real.log Tstar ^ 4 := by
      calc Real.log Tstar = Real.log Tstar ^ 1 := (pow_one _).symm
        _ ≤ Real.log Tstar ^ 4 := pow_le_pow_right₀ hu1 (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hs0] at h1
    nlinarith
  obtain ⟨n₂, hn₂⟩ := large_n (max (max (2 / α) (max 4 (-2 * Real.log α)))
    (max (800 / δ₀ ^ 3) (2 * Real.log Tstar / δ₀ + 1)))
  refine ⟨Tstar, max (max nA n₁) (max n₂ 2), fun P hn hF => ?_⟩
  have hnA : nA ≤ P.card := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1 : n₁ ≤ P.card := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : 2 ≤ P.card := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨hXn, hXL, hXW⟩ :=
    hn₂ P.card (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have hXL' : max (max (2 / α) (max 4 (-2 * Real.log α)))
    (max (800 / δ₀ ^ 3) (2 * Real.log Tstar / δ₀ + 1)) ≤ Lof P := hXL
  have hXW' : max (max (2 / α) (max 4 (-2 * Real.log α)))
    (max (800 / δ₀ ^ 3) (2 * Real.log Tstar / δ₀ + 1)) ≤ Wof P := hXW
  have hαn : 2 ≤ α * P.card := by
    have : 2 / α ≤ P.card := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hXn
    rw [div_le_iff₀ hα] at this; linarith
  have hL4 : 4 ≤ Lof P :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hXL'
  have hLα : -2 * Real.log α ≤ Lof P :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hXL'
  have hW1 : 800 / δ₀ ^ 3 ≤ Wof P :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hXW'
  have hW2 : 2 * Real.log Tstar / δ₀ + 1 ≤ Wof P :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hXW'
  have hnpos : (0 : ℝ) < P.card := by
    have : (2 : ℝ) ≤ P.card := by exact_mod_cast hn2
    linarith
  have hLpos : 0 < Lof P := by linarith
  have hW0 : 0 ≤ Wof P := le_trans (by positivity) hW1
  -- Step 0: (P1) and (P2)
  have hlies := liesInField_of_P1 hA1 P hnA hn2 (fewDistances_mono' (hc1.trans hc1'.le) hF)
  obtain ⟨S₀, hS₀P, hS₀card, d₀, hd₀, hbox₀⟩ := hP2 P hn1 (fewDistances_mono' hc1 hF) hlies
  have hlogT₀ : Real.log (Lof P ^ (δ₀ / 2)) = δ₀ / 2 * Wof P := Real.log_rpow hLpos _
  have hT₀1 : Lof P ^ δ ≤ Lof P ^ (δ₀ / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hd₀' : (d₀ : ℝ) ≤ Real.log (Lof P ^ (δ₀ / 2)) ^ 3 := by
    rw [hlogT₀]
    refine hd₀.trans ?_
    have h8 : 800 ≤ δ₀ ^ 3 * Wof P := by
      rw [div_le_iff₀ (by positivity)] at hW1; linarith
    have : (δ₀ / 2 * Wof P) ^ 3 - 100 * Wof P ^ 2 =
        Wof P ^ 2 * ((δ₀ ^ 3 * Wof P - 800) / 8) := by ring
    have : 0 ≤ Wof P ^ 2 * ((δ₀ ^ 3 * Wof P - 800) / 8) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have hT₀pos : 0 < Lof P ^ (δ₀ / 2) := Real.rpow_pos_of_pos hLpos _
  have hT₀star : Tstar < Lof P ^ (δ₀ / 2) := by
    rw [← Real.log_lt_log_iff hTpos hT₀pos, hlogT₀]
    have : 2 * Real.log Tstar / δ₀ < Wof P := by linarith
    rw [div_lt_iff₀ hδ₀] at this
    linarith
  -- the sets met in the iteration
  have hgood : ∀ Q ⊆ S₀, (S₀.card : ℝ) * (1 - s) ≤ Q.card →
      FewDistances θ Q ∧ Lof P ^ (δ₀ / 2) ≤ Lof Q ^ δ₀ := by
    intro Q hQ hQcard
    have hQα : α * P.card ≤ Q.card := by
      have h1s : 0 ≤ 1 - s := by linarith
      calc α * P.card = (1 - s) * (c₀ * P.card) := by rw [← hsc]; ring
        _ ≤ (1 - s) * S₀.card := mul_le_mul_of_nonneg_left hS₀card h1s
        _ = S₀.card * (1 - s) := mul_comm _ _
        _ ≤ Q.card := hQcard
    have hQ1 : 1 ≤ Q.card := by
      have : (1 : ℝ) ≤ Q.card := by linarith
      exact_mod_cast this
    constructor
    · refine fewDistances_subset (hQ.trans hS₀P) hF hc.le ?_ hQ1
      calc c * P.card ≤ θ * α * P.card := mul_le_mul_of_nonneg_right hcθ hnpos.le
        _ = θ * (α * P.card) := by ring
        _ ≤ θ * Q.card := mul_le_mul_of_nonneg_left hQα hθ0.le
    · have h1 : Real.sqrt (Lof P) ≤ Lof Q := by
        have ha : Real.log α + Lof P ≤ Lof Q := by
          have e : Real.log α + Lof P = Real.log (α * (2 * P.card)) := by
            rw [Real.log_mul hα.ne' (by positivity)]; rfl
          rw [e]
          exact Real.log_le_log (by positivity) (by linarith)
        have hb : Real.sqrt (Lof P) ≤ Lof P / 2 := by
          rw [Real.sqrt_le_iff]
          exact ⟨by linarith, by nlinarith⟩
        linarith
      calc Lof P ^ (δ₀ / 2) = (Real.sqrt (Lof P)) ^ δ₀ := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]; congr 1; ring
        _ ≤ Lof Q ^ δ₀ := Real.rpow_le_rpow (Real.sqrt_nonneg _) h1 hδ₀.le
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Real.log (Lof P ^ (δ₀ / 2)) ≤ 2 ^ k * Real.log Tstar := by
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.log (Lof P ^ (δ₀ / 2)))
    refine ⟨k, hk.le.trans ?_⟩
    have h2k : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
    have : (0 : ℝ) ≤ 2 ^ k := by positivity
    nlinarith
  obtain ⟨S, hS, hScard, hSbox⟩ := descent hP3 hC₀ hTθ he hsT hs1 (N := S₀.card)
    (Nat.cast_nonneg _) hgood k S₀ (Lof P ^ (δ₀ / 2)) d₀ subset_rfl hT₀star le_rfl hk
    (admitsBox_mono hT₀1 hbox₀) hd₀' (by
      have : 0 ≤ C₀ / 15 / Real.log (Lof P ^ (δ₀ / 2)) ^ 4 := by positivity
      have h0 : (0 : ℝ) ≤ S₀.card := Nat.cast_nonneg _
      nlinarith)
  refine ⟨S, hS.trans hS₀P, ?_, hSbox⟩
  have h1s : 0 ≤ 1 - s := by linarith
  calc α * P.card = (1 - s) * (c₀ * P.card) := by rw [← hsc]; ring
    _ ≤ (1 - s) * S₀.card := mul_le_mul_of_nonneg_left hS₀card h1s
    _ = S₀.card * (1 - s) := mul_comm _ _
    _ ≤ S.card := hScard


/-! ### From a box to a model set, and the dense-subset bound -/

/-- The product of the absolute values of the conjugates is the absolute norm. -/
theorem prod_norm_embeddings (K₀ : Type*) [Field K₀] [NumberField K₀] (x : K₀) :
    ∏ σ : K₀ →+* ℂ, ‖σ x‖ = |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  have h := congr(‖$(Algebra.norm_eq_prod_embeddings ℚ ℂ x)‖)
  rw [norm_prod, ← Fintype.prod_equiv (RingHom.equivRatAlgHom K₀ ℂ)
    (fun f => ‖f x‖) (fun φ => ‖φ x‖) fun _ => by simp [RingHom.equivRatAlgHom_apply]] at h
  rw [← h]
  simp

/-- The conclusion of `MS*` for one ideal, one `δ'` and one threshold `n₁`. -/
def MSat (K₀ : IntermediateField ℚ ℂ) [NumberField K₀] (κ' δ' : ℝ)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K₀)) K₀) (n₁ : ℕ) : Prop :=
  ∀ (R : (K₀ →+* ℂ) → ℝ) (S : Finset ℂ), IsRadii K₀ R →
    (S : Set ℂ) ⊆ modelSet K₀ 𝔞 R → n₁ ≤ S.card →
    δ' * (∏ σ : K₀ →+* ℂ, R σ) / ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ) ≤ S.card →
    κ' * S.card / Real.sqrt (Real.log S.card) ≤ D S

/-- `MS*` is invariant under `𝔞 ↦ x 𝔞` (paper, after Definition `qr:def:MSstar`). -/
theorem msat_scale (K₀ : IntermediateField ℚ ℂ) [NumberField K₀] {κ' δ' : ℝ}
    {𝔠 : FractionalIdeal (nonZeroDivisors (𝓞 K₀)) K₀} {n₁ : ℕ} (x : K₀) (hx : x ≠ 0)
    (h : MSat K₀ κ' δ' 𝔠 n₁) :
    MSat K₀ κ' δ' (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K₀)) x * 𝔠) n₁ := by
  intro R S hR hS hn hδ
  have hxC : (x : ℂ) ≠ 0 := fun h0 => hx (Subtype.ext h0)
  have hσx : ∀ σ : K₀ →+* ℂ, 0 < ‖σ x‖ := fun σ => norm_pos_iff.mpr ((map_ne_zero σ).mpr hx)
  have key := h (fun σ => R σ / ‖σ x‖) (S.image fun z => (x : ℂ)⁻¹ * z + 0) ?radii ?sub ?card
    ?dens
  · rwa [D_image_similarity S _ 0 (inv_ne_zero hxC),
      Finset.card_image_of_injective _ (similarity_injective (inv_ne_zero hxC) 0)] at key
  case radii =>
    refine ⟨fun σ => div_pos (hR.1 σ) (hσx σ), fun σ => ?_⟩
    simp only
    rw [hR.2 σ, ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj]
  case sub =>
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    obtain ⟨hzK, hzI, hzσ⟩ := hS (Finset.mem_coe.mpr hz)
    obtain ⟨y, hy, hzy⟩ := FractionalIdeal.mem_singleton_mul.mp hzI
    have hzy' : z = (x : ℂ) * (y : ℂ) := congrArg Subtype.val hzy
    have e : (x : ℂ)⁻¹ * z + 0 = (y : ℂ) := by
      rw [hzy']; field_simp; ring
    have gen : ∀ w : ℂ, w = (y : ℂ) → ∃ hw : w ∈ K₀, (⟨w, hw⟩ : K₀) ∈ 𝔠 ∧
        ∀ σ : K₀ →+* ℂ, ‖σ ⟨w, hw⟩‖ ≤ R σ / ‖σ x‖ := by
      rintro _ rfl
      refine ⟨y.2, hy, fun σ => ?_⟩
      rw [le_div_iff₀ (hσx σ), mul_comm, ← norm_mul, ← map_mul]
      have := hzσ σ
      rwa [hzy] at this
    exact gen _ e
  case card =>
    rwa [Finset.card_image_of_injective _ (similarity_injective (inv_ne_zero hxC) 0)]
  case dens =>
    rw [Finset.card_image_of_injective _ (similarity_injective (inv_ne_zero hxC) 0)]
    rw [map_mul, FractionalIdeal.absNorm_span_singleton] at hδ
    simp only [Finset.prod_div_distrib]
    rw [prod_norm_embeddings]
    push_cast at hδ
    convert hδ using 1
    ring

/-- The threshold of `MS*` can be chosen uniformly in the ideal: the statement is invariant
under `𝔞 ↦ x 𝔞`, and the class group is finite. -/
theorem msat_uniform (K₀ : IntermediateField ℚ ℂ) [NumberField K₀] (κ' δ' : ℝ)
    (h : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K₀)) K₀, 𝔞 ≠ 0 →
      ∃ n₁, MSat K₀ κ' δ' 𝔞 n₁) :
    ∃ n₁, ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K₀)) K₀, 𝔞 ≠ 0 →
      MSat K₀ κ' δ' 𝔞 n₁ := by
  classical
  have hrep : ∀ C : ClassGroup (𝓞 K₀), ∃ I : (FractionalIdeal (nonZeroDivisors (𝓞 K₀)) K₀)ˣ,
      ClassGroup.mk K₀ I = C := fun C =>
    ClassGroup.induction (K := K₀) (P := fun C => ∃ I, ClassGroup.mk K₀ I = C)
      (fun I => ⟨I, rfl⟩) C
  choose rep hrep using hrep
  choose n hn using fun C => h (rep C : FractionalIdeal _ _) (rep C).ne_zero
  refine ⟨Finset.univ.sup n, fun 𝔞 h𝔞 => ?_⟩
  obtain ⟨J, hJ⟩ : ∃ J : (FractionalIdeal (nonZeroDivisors (𝓞 K₀)) K₀)ˣ,
      (J : FractionalIdeal _ _) = 𝔞 := ⟨Units.mk0 𝔞 h𝔞, rfl⟩
  have h1 : ClassGroup.mk K₀ (J * (rep (ClassGroup.mk K₀ J))⁻¹) = 1 := by
    rw [map_mul, map_inv, hrep]; exact mul_inv_cancel _
  obtain ⟨x, hx⟩ := (ClassGroup.mk_eq_one_iff.mp h1).principal
  have hx' : (↑(J * (rep (ClassGroup.mk K₀ J))⁻¹) :
      FractionalIdeal (nonZeroDivisors (𝓞 K₀)) K₀) =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K₀)) x :=
    FractionalIdeal.coeToSubmodule_injective
      (hx.trans (FractionalIdeal.coeToSubmodule_spanSingleton _ _).symm)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx'
    exact (J * (rep (ClassGroup.mk K₀ J))⁻¹).ne_zero hx'
  have h𝔞eq : 𝔞 = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K₀)) x *
      (↑(rep (ClassGroup.mk K₀ J)) : FractionalIdeal (nonZeroDivisors (𝓞 K₀)) K₀) := by
    rw [← hx', ← hJ, ← Units.val_mul, inv_mul_cancel_right]
  rw [h𝔞eq]
  have := msat_scale K₀ x hx0 (hn (ClassGroup.mk K₀ J))
  exact fun R S hR hS hcard hd =>
    this R S hR hS (le_trans (Finset.le_sup (Finset.mem_univ _)) hcard) hd

/-- The common denominator of a box of parameter `T`: every integer `1 ≤ m ≤ e^T` divides
`⌊e^T⌋!`. (The paper takes the least common multiple; any common multiple will do.) -/
noncomputable def boxM (T : ℝ) : ℕ := (⌊Real.exp T⌋₊).factorial

theorem boxM_pos (T : ℝ) : 0 < boxM T := Nat.factorial_pos _

/-- Lemma `qr:lem:boxMS`: a set in a box lies, after the similarity of the box, in the model
set `M(𝔞₁, R)`, `𝔞₁ = M⁻¹ 𝔞`, and has at least `δ' ∏ R_σ / N𝔞₁` points,
`δ' = e^{-T} M^{-d}`. -/
theorem box_modelSet (K₀ : IntermediateField ℚ ℂ) [NumberField K₀] {S : Finset ℂ} {T : ℝ}
    {a b : ℂ} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K₀)) K₀} (h𝔞 : 𝔞 ≠ 0)
    {R : (K₀ →+* ℂ) → ℝ} (hdata : IsBoxData S T a b K₀ 𝔞 R) :
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K₀)) ((boxM T : K₀)⁻¹) * 𝔞 ≠ 0 ∧
    ((S.image fun z => a * z + b : Finset ℂ) : Set ℂ) ⊆ modelSet K₀
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K₀)) ((boxM T : K₀)⁻¹) * 𝔞) R ∧
    Real.exp (-T) / (boxM T : ℝ) ^ Module.finrank ℚ K₀ * (∏ σ : K₀ →+* ℂ, R σ) /
      ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K₀))
        ((boxM T : K₀)⁻¹) * 𝔞) : ℚ) : ℝ) ≤ S.card := by
  have hM0 : (boxM T : K₀) ≠ 0 := Nat.cast_ne_zero.mpr (boxM_pos T).ne'
  have hMpos : (0 : ℝ) < boxM T := by exact_mod_cast boxM_pos T
  have hne : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K₀)) ((boxM T : K₀)⁻¹) * 𝔞 ≠ 0 :=
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (inv_ne_zero hM0)) h𝔞
  refine ⟨hne, ?_, ?_⟩
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    obtain ⟨hmem, hσ, m, hm1, hm2, hm3⟩ := hdata.2.2 z hz
    refine ⟨hmem, ?_, hσ⟩
    have hmM : m ∣ boxM T := Nat.dvd_factorial (by omega) (Nat.le_floor hm2)
    obtain ⟨q, hq⟩ := hmM
    rw [FractionalIdeal.mem_singleton_mul]
    refine ⟨(boxM T : K₀) * ⟨a * z + b, hmem⟩, ?_, by field_simp⟩
    have h1 : q • ((m : K₀) * ⟨a * z + b, hmem⟩) ∈ (𝔞 : Submodule (𝓞 K₀) K₀) :=
      Submodule.smul_of_tower_mem _ q hm3
    have e : (boxM T : K₀) * ⟨a * z + b, hmem⟩ = q • ((m : K₀) * ⟨a * z + b, hmem⟩) := by
      rw [hq, nsmul_eq_mul]; push_cast; ring
    rw [e]
    exact h1
  · have hnorm : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton
        (nonZeroDivisors (𝓞 K₀)) ((boxM T : K₀)⁻¹) * 𝔞) : ℚ) : ℝ) =
        ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ) / (boxM T : ℝ) ^ Module.finrank ℚ K₀ := by
      have e1 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K₀)) ((boxM T : K₀)⁻¹) =
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K₀)) (boxM T : K₀))⁻¹ :=
        map_inv₀ _ _
      have : (boxM T : K₀) = algebraMap ℚ K₀ (boxM T : ℚ) := (map_natCast _ _).symm
      rw [e1, map_mul, map_inv₀, FractionalIdeal.absNorm_span_singleton, this,
        Algebra.norm_algebraMap]
      push_cast
      rw [abs_of_nonneg (by positivity)]
      ring
    have hN : (0 : ℝ) < ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ) := by
      have h0 : FractionalIdeal.absNorm 𝔞 ≠ 0 := by
        rwa [Ne, FractionalIdeal.absNorm_eq_zero_iff]
      have h1 : 0 ≤ FractionalIdeal.absNorm 𝔞 := FractionalIdeal.absNorm_nonneg 𝔞
      exact_mod_cast lt_of_le_of_ne h1 (Ne.symm h0)
    rw [hnorm]
    have h2 := hdata.2.1
    have hMd : (0 : ℝ) < (boxM T : ℝ) ^ Module.finrank ℚ K₀ := by positivity
    rw [div_le_iff₀ (div_pos hN hMd)]
    have e : (S.card : ℝ) * (((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ) /
        (boxM T : ℝ) ^ Module.finrank ℚ K₀) = Real.exp (-T) / (boxM T : ℝ) ^ Module.finrank ℚ K₀ *
        (S.card * Real.exp T * ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ)) := by
      have : Real.exp (-T) * Real.exp T = 1 := by rw [← Real.exp_add]; simp
      calc (S.card : ℝ) * (((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ) /
            (boxM T : ℝ) ^ Module.finrank ℚ K₀)
          = (Real.exp (-T) * Real.exp T) * ((S.card : ℝ) *
            (((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ) / (boxM T : ℝ) ^ Module.finrank ℚ K₀)) := by
            rw [this, one_mul]
        _ = _ := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- For one field `K₀`: sets in a box of parameter `T` with field `K₀`, not real and not
`ℚ(ω)`, satisfy the lower bound of `MS*` once they are large. -/
theorem field_step (κ : CField → ℝ) (hA : DenseSubsetBoundGeneral κ)
    (hgap : ∀ K : CField, K.K ≠ Qω → cSq ≤ κ K) {κ₀ : ℝ} (hκ₀ : κ₀ < cSq) (T : ℝ)
    (K₀ : IntermediateField ℚ ℂ) :
    ∃ n₁ : ℕ, ∀ S : Finset ℂ, n₁ ≤ S.card → AdmitsBoxWithField S T K₀ →
      (∃ z ∈ K₀, z.im ≠ 0) → K₀ ≠ Qω →
      κ₀ * S.card / Real.sqrt (Real.log S.card) ≤ D S := by
  by_cases hK : FiniteDimensional ℚ K₀ ∧ ConjStable K₀ ∧ (∃ z ∈ K₀, z.im ≠ 0) ∧ K₀ ≠ Qω
  swap
  · refine ⟨0, fun S _ hbox hnr hQ => ?_⟩
    obtain ⟨hfin, hconj, -⟩ := hbox
    exact absurd ⟨hfin, hconj, hnr, hQ⟩ hK
  obtain ⟨hfin, hconj, hnr, hQ⟩ := hK
  have hMS : MSstar ⟨K₀, hfin, hconj, hnr⟩ κ₀ :=
    hA ⟨K₀, hfin, hconj, hnr⟩ κ₀ (lt_of_lt_of_le hκ₀ (hgap ⟨K₀, hfin, hconj, hnr⟩ hQ))
  have : NumberField K₀ := numberFieldOfFinite K₀ hfin
  have hMS' : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K₀)) K₀, 𝔞 ≠ 0 → ∀ δ' : ℝ, 0 < δ' →
      ∃ n₁, MSat K₀ κ₀ δ' 𝔞 n₁ := hMS
  have hδ : 0 < Real.exp (-T) / (boxM T : ℝ) ^ Module.finrank ℚ K₀ := by
    have : (0 : ℝ) < boxM T := by exact_mod_cast boxM_pos T
    positivity
  obtain ⟨n₁, hn₁⟩ := msat_uniform K₀ κ₀ _ fun 𝔞 h𝔞 => hMS' 𝔞 h𝔞 _ hδ
  refine ⟨n₁, fun S hS hbox _ _ => ?_⟩
  obtain ⟨hfin', -, a, b, ha, 𝔞, h𝔞, R, hR, hdata⟩ := hbox
  obtain ⟨h𝔞₁, hsub, hcount⟩ := box_modelSet K₀ h𝔞 hdata
  have key := hn₁ _ h𝔞₁ R (S.image fun z => a * z + b) hR hsub
    (by rwa [Finset.card_image_of_injective _ (similarity_injective ha b)])
    (by rwa [Finset.card_image_of_injective _ (similarity_injective ha b)])
  rwa [D_image_similarity S a b ha,
    Finset.card_image_of_injective _ (similarity_injective ha b)] at key

/-! ### The final comparison -/

/-- `κ₀ |S| / √(log |S|) ≤ c n / √(log 2n)` is impossible when `|S| ≥ α n` and `c < α κ₀`. -/
theorem final_contra {κ₀ c α n s : ℝ} (hκ : 0 < κ₀) (hcα : c < α * κ₀) (hn : 0 < n)
    (hs1 : α * n ≤ s) (hs2 : s ≤ n) (hs : 2 ≤ s)
    (h : κ₀ * s / Real.sqrt (Real.log s) ≤ c * n / Real.sqrt (Real.log (2 * n))) : False := by
  have hlogs : 0 < Real.log s := Real.log_pos (by linarith)
  have hlogle : Real.log s ≤ Real.log (2 * n) := Real.log_le_log (by linarith) (by linarith)
  have hsq : 0 < Real.sqrt (Real.log s) := Real.sqrt_pos.mpr hlogs
  have hsq2 : 0 < Real.sqrt (Real.log (2 * n)) := Real.sqrt_pos.mpr (hlogs.trans_le hlogle)
  have h1 : κ₀ * s / Real.sqrt (Real.log (2 * n)) ≤ κ₀ * s / Real.sqrt (Real.log s) :=
    div_le_div_of_nonneg_left (by positivity) hsq (Real.sqrt_le_sqrt hlogle)
  have h2 : κ₀ * s ≤ c * n := (div_le_div_iff_of_pos_right hsq2).mp (h1.trans h)
  nlinarith [mul_le_mul_of_nonneg_left hs1 hκ.le]

/-! ### Theorem C -/

/-- Theorem `qr:thm:headline`, first assertion, from the form of the gap that it uses:
`κ_K ≥ c_□` for every field other than `ℚ(ω)`. -/
theorem theoremC_core (hP : PriceHypothesis) (κ : CField → ℝ)
    (hA : DenseSubsetBoundGeneral κ) (hgap : ∀ K : CField, K.K ≠ Qω → cSq ≤ κ K) :
    RigidityBelow' (0.9 * cSq) := by
  intro c hc
  rcases le_or_gt c 0 with hc0 | hc0
  · exact ⟨2, fun P hn hF => absurd hF (not_fewDistances_of_nonpos hc0 hn)⟩
  obtain ⟨δ₀, hδ₀, h1, h2, h3⟩ := hP
  have hS1 := cSq_le_one
  -- the constants
  obtain ⟨κ₀, hκ₀1, hκ₀2⟩ : ∃ κ₀ : ℝ, c / 0.9 < κ₀ ∧ κ₀ < cSq :=
    exists_between (by rw [div_lt_iff₀ (by norm_num)]; linarith)
  have hκ₀pos : 0 < κ₀ := lt_trans (by positivity) hκ₀1
  have hcκ : c < 0.9 * κ₀ := by
    rw [div_lt_iff₀ (by norm_num)] at hκ₀1; linarith
  obtain ⟨α, hα1, hα2⟩ : ∃ α : ℝ, c / κ₀ < α ∧ α < 0.9 :=
    exists_between (by rw [div_lt_iff₀ hκ₀pos]; linarith)
  have hαpos : 0 < α := lt_trans (by positivity) hα1
  have hcακ : c < α * κ₀ := by rwa [div_lt_iff₀ hκ₀pos] at hα1
  have hcα : c < α := by nlinarith
  obtain ⟨c₀, hc₀1, hc₀2⟩ := exists_between hα2
  obtain ⟨θ, hθ1, hθ2⟩ : ∃ θ : ℝ, c / α < θ ∧ θ < 1 :=
    exists_between (by rw [div_lt_one hαpos]; exact hcα)
  have hcθ : c ≤ θ * α := by
    rw [div_lt_iff₀ hαpos] at hθ1; exact hθ1.le
  -- the bounded box
  obtain ⟨Tstar, n₀, hbox⟩ := bounded_box hδ₀ h1 h2 h3 (c := c) (c₁ := (c + 1) / 2) hc0
    (by linarith) (by linarith) hαpos hc₀1 hc₀2 hθ2 hcθ
  -- the finite list of fields and the thresholds of `MS*`
  have hfin := finite_fields Tstar
  choose f hf using fun K₀ => field_step κ hA hgap hκ₀2 Tstar K₀
  set N₁ : ℕ := hfin.toFinset.sup f with hN₁
  obtain ⟨n₂, hn₂⟩ := large_n (max ((N₁ + 4) / α) ((4 * c / α) ^ 2 + 1))
  refine ⟨max n₀ n₂, fun P hn hF => ?_⟩
  obtain ⟨hX1, hX2, -⟩ := hn₂ P.card (le_trans (le_max_right _ _) hn)
  have hX1' : (N₁ + 4) / α ≤ P.card := le_trans (le_max_left _ _) hX1
  have hX2' : (4 * c / α) ^ 2 + 1 ≤ Real.log (2 * P.card) := le_trans (le_max_right _ _) hX2
  have hαn : (N₁ : ℝ) + 4 ≤ α * P.card := by
    rw [div_le_iff₀ hαpos] at hX1'; linarith
  obtain ⟨S, hSP, hScard, d, -, K₀, -, hK₀⟩ := hbox P (le_trans (le_max_left _ _) hn) hF
  have hSle : (S.card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card hSP
  have hnpos : (0 : ℝ) < P.card := by
    have : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    nlinarith
  have hDSP : (D S : ℝ) ≤ D P := by exact_mod_cast D_mono hSP
  have hFD : (D P : ℝ) ≤ c * P.card / Real.sqrt (Real.log (2 * P.card)) := hF
  -- `2 D(P) + 1 < |S|`
  have h2D : 2 * (D P : ℝ) + 1 < S.card := by
    have hsq : 4 * c / α < Real.sqrt (Real.log (2 * P.card)) := by
      apply (Real.lt_sqrt (by positivity)).mpr
      linarith
    have hsq0 : 0 < Real.sqrt (Real.log (2 * P.card)) := lt_trans (by positivity) hsq
    have h4 : c * P.card / Real.sqrt (Real.log (2 * P.card)) ≤ α * P.card / 4 := by
      rw [div_le_iff₀ hsq0]
      rw [div_lt_iff₀ hαpos] at hsq
      nlinarith
    have : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    linarith
  have h2D' : 2 * D P + 1 < S.card := by exact_mod_cast h2D
  by_cases hQ : K₀ = Qω
  · subst hQ
    obtain ⟨hfinK, -, a, b, ha, 𝔞, -, R, -, hdata⟩ := hK₀
    exact similar_of_large_subset_in_Qω P S a b ha hSP (fun z hz => (hdata.2.2 z hz).1)
      (by omega)
  · exfalso
    have hDS : 2 * D S + 1 < S.card := by
      have := D_mono hSP
      omega
    have hN : f K₀ ≤ S.card := by
      have h1 : f K₀ ≤ N₁ := Finset.le_sup (f := f) (hfin.mem_toFinset.mpr ⟨S, hK₀⟩)
      have h2 : (N₁ : ℝ) ≤ S.card := by
        have : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
        linarith
      exact h1.trans (by exact_mod_cast h2)
    have hms := hf K₀ S hN hK₀ (nonreal_of_box hK₀ hDS) hQ
    refine final_contra hκ₀pos hcακ hnpos hScard hSle ?_ (hms.trans (hDSP.trans hFD))
    have : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    linarith

/-- Theorem C (deduction), the statement of `theoremC_of_inputs` in `Price.lean`. -/
theorem theoremC_of_inputs (hP : PriceHypothesis) (κ : CField → ℝ)
    (hA : DenseSubsetBoundGeneral κ) (hB : Gap κ) : RigidityBelow' (0.9 * cSq) := by
  have hQi : ∀ K : CField, K.K = Qi → κ K = cSq := hB.2.1
  have hother : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → 1.066 ≤ κ K := hB.2.2
  refine theoremC_core hP κ hA fun K hK => ?_
  by_cases hi : K.K = Qi
  · exact (hQi K hi).ge
  · have := hother K hK hi
    have := cSq_le_one
    norm_num at *
    linarith

end PriceDeduction

/-- Theorem C (`qr:thm:introC`, `qr:thm:headline`, first sentence). Depends on
`price_P1`, `price_P2_P3` (PRICE) and `paper_dense_subsets_general` (PAPER) only. -/
theorem theoremC : RigidityBelow' (0.9 * cSq) := by
  obtain ⟨κ, hA, hB⟩ := paper_dense_subsets_general
  exact PriceDeduction.theoremC_of_inputs price_hypothesis κ hA hB

end ArithmeticRigidity
