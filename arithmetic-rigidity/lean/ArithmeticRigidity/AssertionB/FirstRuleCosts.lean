/-
The cost of one first-rule group in Section 15.3 of Price's manuscript (Hexagon 2612.03581v1).

Section 15.1: "Call classes of mass `> D₀S^{−1000}` heavy. For motions unit at every place of this
test let `l_g` count point matches on `P′` between heavy classes. In the stated ranges we claim
`∑_g k_g l_g ≪ n³LS^{−500}` (15.4). This bound is for a fixed test, partition and orientation."

Section 15.3: "(1) If in any partition the classes of mass `> D₀S^{−200}` have total mass at least
`S^{−100}`, choose one such partition and remove the union of its indicated classes as one
group." ... "For a first-rule group, nonunits at any one prescribed place contribute
`O(n³LS^{−B})` for `f ≥ 2`. ... For `f = 1` the cost is `O(n³/K_*)` by the first moment. On unit
motions count matches to heavy targets by (15.4), since their source is heavy. For the others the
target mass is at most `S^{−800}` times the source mass. Use (5.5) on repeated incidences between
the corresponding classes with this ratio, at cost `O(n³LS^{−200})` for their counts times
`f ≤ k_g`. Singleton incidences here number at most `J_*` per motion, since each source label has
only one image."

Section 5.2: "For `T > 1`, the cell pairs with mass ratio outside `[1/T, T]` have
`∑ √(μ_i ν_j) ≤ 2b/√T` at any one motion. For those of multiplicity `≥ 2`, Cauchy–Schwarz bounds
the total of their matches by `k_g √(2bA_g) T^{−1/4}`." (5.5)

THIS FILE (Claude):
* `heavyMatches hK a W Z ε m g`: the matches `l_g` of (15.4), from classes of `W` for `Z` of more
  than `m` points into classes of `W` for the target partition `zshift ε Z` of more than `m`
  points.
* `sum_le_filter_add`: a sum over motions is at most the sum over those that are units at every
  place of `J` plus, for each place, the sum over those that are not units there.
* `sq_sum_le_sum_div_mul`: Cauchy–Schwarz with weights (Sedrakyan).
* `light_cost`: the mass-ratio estimate (5.5) in the form of Section 15.3: matches from classes of
  more than `m_b` points into classes of at most `m_h` points, under motions that are units at
  every place of `Z`, cost `∑ e f ≤ √(2cn³√m_h/√m_b) √Γ + (n/m_b) Γ₁`.
* `rule1_cost`: the cost of a first-rule group, `Inc` (the bound (15.4)) plus the light part plus
  `|J|(2c(2√m_d n)² + Γ₁)` for the nonunits, `m_d` the largest class for one coordinate at one
  place of the test (individual diffuseness).
-/
import ArithmeticRigidity.AssertionB.GroupCosts

open Finset NumberField IsDedekindDomain

namespace ArithmeticRigidity.AssertionB

/-- Split a sum of nonnegative terms over motions: those with the property `Q b` for every
`b ∈ J`, and for each `b ∈ J` those without it. -/
theorem sum_le_filter_add {ι β : Type*} (M : Finset ι) (J : Finset β) (Q : β → ι → Prop)
    [∀ b, DecidablePred (Q b)] (h : ι → ℝ) (hh : ∀ i ∈ M, 0 ≤ h i) :
    ∑ i ∈ M, h i ≤ ∑ i ∈ M.filter (fun i => ∀ b ∈ J, Q b i), h i +
      ∑ b ∈ J, ∑ i ∈ M.filter (fun i => ¬ Q b i), h i := by
  rw [← sum_filter_add_sum_filter_not M (fun i => ∀ b ∈ J, Q b i)]
  refine add_le_add le_rfl ?_
  calc ∑ i ∈ M.filter (fun i => ¬ ∀ b ∈ J, Q b i), h i
      ≤ ∑ i ∈ M.filter (fun i => ¬ ∀ b ∈ J, Q b i), ∑ b ∈ J, (if ¬ Q b i then h i else 0) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hiM, hi⟩ := mem_filter.1 hi
        push Not at hi
        obtain ⟨b, hb, hQ⟩ := hi
        have h0 : ∀ b' ∈ J, 0 ≤ (if ¬ Q b' i then h i else 0) := fun b' _ => by
          split_ifs <;> first | exact le_rfl | exact hh i hiM
        calc h i = (if ¬ Q b i then h i else 0) := by simp [hQ]
          _ ≤ _ := single_le_sum (f := fun b' => if ¬ Q b' i then h i else 0) h0 hb
    _ ≤ ∑ i ∈ M, ∑ b ∈ J, (if ¬ Q b i then h i else 0) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => ?_
        refine sum_nonneg fun b _ => ?_
        split_ifs <;> first | exact le_rfl | exact hh i hi
    _ = ∑ b ∈ J, ∑ i ∈ M.filter (fun i => ¬ Q b i), h i := by
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [sum_filter]

/-- Cauchy–Schwarz with positive weights: `(∑ f)² ≤ (∑ f²/g)(∑ g)`. -/
theorem sq_sum_le_sum_div_mul {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 < g i) :
    (∑ i ∈ s, f i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2 / g i) * ∑ i ∈ s, g i := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hpos : 0 < ∑ i ∈ s, g i := sum_pos hg hs
  have h := sq_sum_div_le_sum_sq_div s f hg
  rwa [div_le_iff₀ hpos] at h

section Heavy

variable {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K)
  (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K)

/-- The matches `l_g` of (15.4): the points `x` of `W` that the motion `g` of orientation `ε` maps
into `W`, with more than `m` points in the class of `x` for `Z` and more than `m` points in the
class of the image for the target partition `zshift ε Z`. -/
noncomputable def heavyMatches (W : Finset K) (Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2))
    (ε : Fin 2) (m : ℝ) (g : K × K) : Finset K :=
  (omatch hK W ε g).filter fun x => m < #(zcls hK a W Z x) ∧
    m < #(zcls hK a W (zshift ε Z) (g.1 * coordHom hK ε x + g.2))

variable {hK a} {z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

/-- **The mass-ratio estimate** (5.5) in the form of Section 15.3 ("For the others the target mass
is at most `S^{−800}` times the source mass. Use (5.5) on repeated incidences between the
corresponding classes with this ratio, at cost `O(n³LS^{−200})` for their counts times
`f ≤ k_g`. Singleton incidences here number at most `J_*` per motion, since each source label has
only one image."): for motions with `|u| = 1` that are units at every place of `Z`, the matches
from `G` (the points of `W` in classes for `Z` of more than `m_b > 0` points) into points of `W`
whose class for `zshift ε Z` has at most `m_h` points satisfy, with `f = k_g(W)`,
`∑ k_g(P₀)² ≤ Γ` and `∑ k_g(P₀) ≤ Γ₁`, `∑ e f ≤ √(2cn³ √m_h/√m_b) √Γ + (n/m_b)Γ₁`,
`c = C(4 + 6 log 2n)`. -/
theorem light_cost {C mb mh Γ Γ₁ : ℝ} {n : ℕ} (hC : 0 ≤ C)
    (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C) {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {P₀ W : Finset K} (hWP : W ⊆ P₀) (hP₀ : #P₀ ≤ n) (haZ : ∀ q ∈ Z, ∀ c, a q.1 c ≠ 0)
    (hmb : 0 < mb) (ε : Fin 2) (M : Finset (K × K))
    (hM : ∀ g ∈ M, ‖(g.1 : ℂ)‖ = 1 ∧ ∀ q ∈ Z, OUnit a q.1 ε g.1)
    (hΓ : ∑ g ∈ M, (#(omatch hK P₀ ε g) : ℝ) ^ 2 ≤ Γ)
    (hΓ₁ : ∑ g ∈ M, (#(omatch hK P₀ ε g) : ℝ) ≤ Γ₁) :
    ∑ g ∈ M, (#((ointo hK (W.filter fun x => mb < #(zcls hK a W Z x)) W ε g).filter fun x =>
        (#(zcls hK a W (zshift ε Z) (g.1 * coordHom hK ε x + g.2)) : ℝ) ≤ mh) : ℝ) *
        #(omatch hK W ε g) ≤
      √(2 * (C * (4 + 6 * Real.log (2 * n))) * n ^ 3 * (√mh / √mb)) * √Γ + n / mb * Γ₁ := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = C * (4 + 6 * Real.log (2 * n)) := ⟨_, rfl⟩
  rw [← hc]
  have hc0 : 0 ≤ c := by
    have := log_two_mul_nonneg n
    rw [hc]; positivity
  have hWn : #W ≤ n := (card_le_card hWP).trans hP₀
  have hWn' : (#W : ℝ) ≤ n := by exact_mod_cast hWn
  have haZ' : ∀ q ∈ Z, a q.1 q.2 ≠ 0 := fun q hq => haZ q hq q.2
  -- the big classes, the light matches from each, and their repeated part
  obtain ⟨𝒢, h𝒢⟩ : ∃ 𝒢 : Finset (Finset K),
      𝒢 = (zclasses hK a W Z).filter fun D => mb < (#D : ℝ) := ⟨_, rfl⟩
  have h𝒢sub : 𝒢 ⊆ zclasses hK a W Z := h𝒢 ▸ filter_subset _ _
  have h𝒢big : ∀ D ∈ 𝒢, mb < (#D : ℝ) := fun D hD => by
    rw [h𝒢] at hD; exact (mem_filter.1 hD).2
  have h𝒢sum : ∑ D ∈ 𝒢, (#D : ℝ) ≤ #W := by
    exact_mod_cast sum_card_le_of_subset_zclasses (hK := hK) (a := a) h𝒢sub
  obtain ⟨S, hS⟩ : ∃ S : Finset K → K × K → Finset K, S = fun D g =>
      (ointo hK D W ε g).filter fun x =>
        (#(zcls hK a W (zshift ε Z) (g.1 * coordHom hK ε x + g.2)) : ℝ) ≤ mh := ⟨_, rfl⟩
  -- (1) the repeated light matches from one big class, summed over motions
  have hrep : ∀ D ∈ 𝒢, ∑ g ∈ M, (#((S D g).offDiag) : ℝ) ≤
      c * ((#D : ℝ) * √(#D : ℝ) * (√mh * n)) := by
    intro D hD
    have hDcl := h𝒢sub hD
    have hDn : #D ≤ n := by
      obtain ⟨x, -, rfl⟩ := mem_image.1 hDcl
      exact (card_le_card (zcls_subset W _ x)).trans hWn
    obtain ⟨ℰ, hℰ⟩ : ∃ ℰ : Finset (Finset K),
        ℰ = (zclasses hK a W (zshift ε Z)).filter fun E => (#E : ℝ) ≤ mh := ⟨_, rfl⟩
    have hℰn : ∀ E ∈ ℰ, #E ≤ n := by
      intro E hE
      rw [hℰ] at hE
      obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_filter.1 hE).1
      exact (card_le_card (zcls_subset W _ x)).trans hWn
    have h := sum_offDiag_le_families (hK := hK) hC hGK
      (fun D' hD' => by rw [mem_singleton.1 hD']; exact hDn) hℰn ε M
      (fun g hg => (hM g hg).1) (fun g => S D g) (fun g hg hne => by
        have hsub : S D g ⊆ ointo hK D W ε g := by rw [hS]; exact filter_subset _ _
        obtain ⟨w₀, hw₀, hsub'⟩ := exists_target_unit haZ hDcl (hM g hg).1 (hM g hg).2 hsub hne
        refine ⟨D, mem_singleton_self D, _, ?_, hsub'⟩
        rw [hℰ]
        refine mem_filter.2 ⟨zcls_mem_zclasses (mem_ointo.1 (hsub hw₀)).2, ?_⟩
        have := hw₀
        rw [hS] at this
        exact (mem_filter.1 this).2)
    rw [sum_singleton, ← hc] at h
    refine h.trans ?_
    have hsumE : ∑ E ∈ ℰ, (#E : ℝ) * √(#E : ℝ) ≤ √mh * n := by
      have h1 : ∀ E ∈ ℰ, (#E : ℝ) * √(#E : ℝ) ≤ √mh * #E := by
        intro E hE
        rw [hℰ] at hE
        rw [mul_comm]
        gcongr
        exact (mem_filter.1 hE).2
      refine (sum_le_sum h1).trans ?_
      rw [← mul_sum]
      have h2 : ∑ E ∈ ℰ, (#E : ℝ) ≤ #W := by
        have := sum_card_le_of_subset_zclasses (hK := hK) (a := a) (W := W) (Z := zshift ε Z)
          (𝒮 := ℰ) (by rw [hℰ]; exact filter_subset _ _)
        exact_mod_cast this
      have : 0 ≤ √mh := Real.sqrt_nonneg _
      calc √mh * ∑ E ∈ ℰ, (#E : ℝ) ≤ √mh * #W := by gcongr
        _ ≤ √mh * n := by gcongr
    have hDD : 0 ≤ (#D : ℝ) * √(#D : ℝ) := by positivity
    gcongr
  -- (2) the light matches of one motion: at most the repeated part plus one per big class
  obtain ⟨rep, hrepdef⟩ : ∃ rep : K × K → ℝ, rep = fun g =>
      ∑ D ∈ 𝒢.filter (fun D => 2 ≤ #(S D g)), (#(S D g) : ℝ) := ⟨_, rfl⟩
  have hlight : ∀ g, (#((ointo hK (W.filter fun x => mb < #(zcls hK a W Z x)) W ε g).filter
      fun x => (#(zcls hK a W (zshift ε Z) (g.1 * coordHom hK ε x + g.2)) : ℝ) ≤ mh) : ℝ) ≤
      rep g + #𝒢 := by
    intro g
    have hsub : ((ointo hK (W.filter fun x => mb < #(zcls hK a W Z x)) W ε g).filter
        fun x => (#(zcls hK a W (zshift ε Z) (g.1 * coordHom hK ε x + g.2)) : ℝ) ≤ mh) ⊆
        𝒢.biUnion fun D => S D g := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      obtain ⟨hxG, hxW⟩ := mem_ointo.1 hx1
      obtain ⟨hxW', hxbig⟩ := mem_filter.1 hxG
      refine mem_biUnion.2 ⟨zcls hK a W Z x, ?_, ?_⟩
      · rw [h𝒢]
        exact mem_filter.2 ⟨zcls_mem_zclasses hxW', hxbig⟩
      · rw [hS]
        exact mem_filter.2 ⟨mem_ointo.2 ⟨self_mem_zcls haZ' hxW', hxW⟩, hx2⟩
    have h1 : (#((ointo hK (W.filter fun x => mb < #(zcls hK a W Z x)) W ε g).filter
        fun x => (#(zcls hK a W (zshift ε Z) (g.1 * coordHom hK ε x + g.2)) : ℝ) ≤ mh) : ℝ) ≤
        ∑ D ∈ 𝒢, (#(S D g) : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    refine h1.trans ?_
    rw [← sum_filter_add_sum_filter_not 𝒢 (fun D => 2 ≤ #(S D g)), hrepdef]
    refine add_le_add le_rfl ?_
    calc ∑ D ∈ 𝒢.filter (fun D => ¬ 2 ≤ #(S D g)), (#(S D g) : ℝ)
        ≤ ∑ D ∈ 𝒢.filter (fun D => ¬ 2 ≤ #(S D g)), (1 : ℝ) := by
          refine sum_le_sum fun D hD => ?_
          have := (mem_filter.1 hD).2
          exact_mod_cast (by omega : #(S D g) ≤ 1)
      _ ≤ ∑ D ∈ 𝒢, (1 : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => zero_le_one
      _ = #𝒢 := by rw [sum_const, nsmul_one]
  -- (3) the square of the repeated part, by Cauchy–Schwarz with weights `|D|`
  have hDpos : ∀ D ∈ 𝒢, (0 : ℝ) < #D := fun D hD => hmb.trans (h𝒢big D hD)
  have hrepsq : ∀ g, rep g ^ 2 ≤ (∑ D ∈ 𝒢, 2 * (#((S D g).offDiag) : ℝ) / #D) * n := by
    intro g
    rw [hrepdef]
    refine (sq_sum_le_sum_div_mul _ _ (fun D => (#D : ℝ))
      fun D hD => hDpos D (mem_filter.1 hD).1).trans ?_
    have hnn : 0 ≤ ∑ D ∈ 𝒢, 2 * (#((S D g).offDiag) : ℝ) / #D :=
      sum_nonneg fun D hD => div_nonneg (by positivity) (hDpos D hD).le
    refine mul_le_mul ?_ ?_ (sum_nonneg fun D hD => (hDpos D (mem_filter.1 hD).1).le) hnn
    · refine le_trans (sum_le_sum fun D hD => ?_) (sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) fun D hD _ => div_nonneg (by positivity) (hDpos D hD).le)
      have h2 : (2 : ℝ) ≤ #(S D g) := by exact_mod_cast (mem_filter.1 hD).2
      have hsq : (#(S D g) : ℝ) ^ 2 ≤ 2 * (#((S D g).offDiag) : ℝ) := by
        rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
        nlinarith
      exact div_le_div_of_nonneg_right hsq (hDpos D (mem_filter.1 hD).1).le
    · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun D hD _ =>
        (hDpos D hD).le).trans (h𝒢sum.trans hWn')
  -- (4) summed over the motions
  have hsqrtD : ∀ D ∈ 𝒢, √(#D : ℝ) ≤ #D / √mb := by
    intro D hD
    have hs : 0 < √mb := Real.sqrt_pos.2 hmb
    rw [le_div_iff₀ hs]
    calc √(#D : ℝ) * √mb ≤ √(#D : ℝ) * √(#D : ℝ) := by
          gcongr
          exact (h𝒢big D hD).le
      _ = #D := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hsumrep : ∑ g ∈ M, rep g ^ 2 ≤ 2 * c * n ^ 3 * (√mh / √mb) := by
    calc ∑ g ∈ M, rep g ^ 2
        ≤ ∑ g ∈ M, (∑ D ∈ 𝒢, 2 * (#((S D g).offDiag) : ℝ) / #D) * n :=
          sum_le_sum fun g _ => hrepsq g
      _ = n * ∑ D ∈ 𝒢, 2 / #D * ∑ g ∈ M, (#((S D g).offDiag) : ℝ) := by
          rw [← sum_mul, sum_comm, mul_comm]
          congr 1
          refine sum_congr rfl fun D _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun g _ => ?_
          ring
      _ ≤ n * ∑ D ∈ 𝒢, 2 / #D * (c * ((#D : ℝ) * √(#D : ℝ) * (√mh * n))) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun D hD => ?_) (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left (hrep D hD) (div_nonneg zero_le_two (hDpos D hD).le)
      _ = 2 * c * n ^ 2 * √mh * ∑ D ∈ 𝒢, √(#D : ℝ) := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun D hD => ?_
          have := (hDpos D hD).ne'
          field_simp
      _ ≤ 2 * c * n ^ 2 * √mh * (n / √mb) := by
          have h1 : ∑ D ∈ 𝒢, √(#D : ℝ) ≤ n / √mb := by
            calc ∑ D ∈ 𝒢, √(#D : ℝ) ≤ ∑ D ∈ 𝒢, (#D : ℝ) / √mb := sum_le_sum hsqrtD
              _ = (∑ D ∈ 𝒢, (#D : ℝ)) / √mb := by rw [sum_div]
              _ ≤ n / √mb := by gcongr; exact h𝒢sum.trans hWn'
          have : 0 ≤ 2 * c * n ^ 2 * √mh := by positivity
          gcongr
      _ = 2 * c * n ^ 3 * (√mh / √mb) := by ring
  -- (5) the number of big classes
  have hcard𝒢 : (#𝒢 : ℝ) ≤ n / mb := by
    rw [le_div_iff₀ hmb]
    calc (#𝒢 : ℝ) * mb = ∑ D ∈ 𝒢, mb := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ D ∈ 𝒢, (#D : ℝ) := sum_le_sum fun D hD => (h𝒢big D hD).le
      _ ≤ n := h𝒢sum.trans hWn'
  -- (6) assembly
  have hf : ∀ g ∈ M, (#(omatch hK W ε g) : ℝ) ≤ #(omatch hK P₀ ε g) := fun g _ => by
    exact_mod_cast card_le_card (omatch_mono hWP ε g)
  have hf2 : ∑ g ∈ M, (#(omatch hK W ε g) : ℝ) ^ 2 ≤ Γ :=
    (sum_le_sum fun g hg => by have := hf g hg; gcongr).trans hΓ
  have hf1 : ∑ g ∈ M, (#(omatch hK W ε g) : ℝ) ≤ Γ₁ := (sum_le_sum hf).trans hΓ₁
  have hrep0 : ∀ g, 0 ≤ rep g := fun g => by
    rw [hrepdef]; exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  calc _ ≤ ∑ g ∈ M, (rep g + #𝒢) * (#(omatch hK W ε g) : ℝ) :=
        sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hlight g) (Nat.cast_nonneg _)
    _ = ∑ g ∈ M, rep g * (#(omatch hK W ε g) : ℝ) +
          #𝒢 * ∑ g ∈ M, (#(omatch hK W ε g) : ℝ) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun g _ => ?_
        ring
    _ ≤ √(∑ g ∈ M, rep g ^ 2) * √(∑ g ∈ M, (#(omatch hK W ε g) : ℝ) ^ 2) + n / mb * Γ₁ := by
        refine add_le_add (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) ?_
        have h1 : 0 ≤ ∑ g ∈ M, (#(omatch hK W ε g) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
        calc (#𝒢 : ℝ) * ∑ g ∈ M, (#(omatch hK W ε g) : ℝ)
            ≤ n / mb * ∑ g ∈ M, (#(omatch hK W ε g) : ℝ) := by
              gcongr
          _ ≤ n / mb * Γ₁ := by
              have : 0 ≤ (n : ℝ) / mb := div_nonneg (Nat.cast_nonneg _) hmb.le
              gcongr
    _ ≤ √(2 * c * n ^ 3 * (√mh / √mb)) * √Γ + n / mb * Γ₁ := by
        gcongr

/-- `|s|² ≤ 2|s|(|s| − 1) + |s|`. -/
theorem sq_card_le_offDiag {α : Type*} [DecidableEq α] (s : Finset α) :
    (#s : ℝ) ^ 2 ≤ 2 * (#s.offDiag : ℝ) + #s := by
  rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  have h : (#s : ℝ) ≤ #s * #s := by
    rcases Nat.eq_zero_or_pos #s with h0 | hpos
    · rw [h0]; simp
    · have : (1 : ℝ) ≤ #s := by exact_mod_cast hpos
      nlinarith
  nlinarith

/-- **The cost of a first-rule group** (Section 15.3: "For a first-rule group, nonunits at any
one prescribed place contribute `O(n³LS^{−B})` for `f ≥ 2`. ... For `f = 1` the cost is
`O(n³/K_*)` by the first moment. On unit motions count matches to heavy targets by (15.4), since
their source is heavy. For the others the target mass is at most `S^{−800}` times the source mass.
Use (5.5) ..."). For the group `G` of the points of `W` in classes of more than `m_b > 0` points
for a partition `Z` of the test (places in `J`), with `m_h ≤ m_b` the heavy threshold, every class
of `W` for one coordinate at a place of `J` of at most `m_d` points, `∑ k_g(P₀)² ≤ Γ`,
`∑ k_g(P₀) ≤ Γ₁`, and `Inc` the bound (15.4) on the motions that are units at every place of
`J`: `∑ e f ≤ Inc + (√(2cn³√m_h/√m_b) √Γ + (n/m_b)Γ₁) + |J|(2c(2√m_d n)² + Γ₁)`. -/
theorem rule1_cost {C mb mh md Γ Γ₁ Inc : ℝ} {n : ℕ} (hC : 0 ≤ C)
    (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C) {J : Finset (HeightOneSpectrum (𝓞 K))}
    {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)} (hZJ : ∀ q ∈ Z, q.1 ∈ J)
    {P₀ W : Finset K} (hWP : W ⊆ P₀) (hP₀ : #P₀ ≤ n) (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0)
    (hW : ∀ x ∈ W, ∀ 𝔭 ∈ J, ∀ c, NInt hK a z₀ 𝔭 c x) (hmb : 0 < mb) (hmhb : mh ≤ mb)
    (hmd : ∀ 𝔭 ∈ J, ∀ c, ∀ x ∈ W, (#(zcls hK a W {(𝔭, c)} x) : ℝ) ≤ md)
    (ε : Fin 2) (M : Finset (K × K)) (hu : ∀ g ∈ M, ‖(g.1 : ℂ)‖ = 1)
    (hΓ : ∑ g ∈ M, (#(omatch hK P₀ ε g) : ℝ) ^ 2 ≤ Γ)
    (hΓ₁ : ∑ g ∈ M, (#(omatch hK P₀ ε g) : ℝ) ≤ Γ₁)
    (hInc : ∑ g ∈ M.filter (fun g => ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1),
      (#(omatch hK P₀ ε g) : ℝ) * #(heavyMatches hK a W Z ε mh g) ≤ Inc) :
    ∑ g ∈ M, (#(ointo hK (W.filter fun x => mb < #(zcls hK a W Z x)) W ε g) : ℝ) *
        #(omatch hK W ε g) ≤
      Inc + (√(2 * (C * (4 + 6 * Real.log (2 * n))) * n ^ 3 * (√mh / √mb)) * √Γ + n / mb * Γ₁) +
        #J * (2 * (C * (4 + 6 * Real.log (2 * n)) * ((2 * (√md * n)) * (2 * (√md * n)))) +
          Γ₁) := by
  classical
  have hWn : #W ≤ n := (card_le_card hWP).trans hP₀
  have hWn' : (#W : ℝ) ≤ n := by exact_mod_cast hWn
  have hc0 : 0 ≤ C * (4 + 6 * Real.log (2 * n)) := by
    have := log_two_mul_nonneg n
    positivity
  have hf : ∀ g ∈ M, (#(omatch hK W ε g) : ℝ) ≤ #(omatch hK P₀ ε g) := fun g _ => by
    exact_mod_cast card_le_card (omatch_mono hWP ε g)
  have hf1 : ∀ M' ⊆ M, ∑ g ∈ M', (#(omatch hK W ε g) : ℝ) ≤ Γ₁ := fun M' hM' =>
    ((sum_le_sum_of_subset_of_nonneg hM' fun _ _ _ => Nat.cast_nonneg _).trans
      (sum_le_sum hf)).trans hΓ₁
  have hGW : (W.filter fun x => mb < #(zcls hK a W Z x)) ⊆ W := filter_subset _ _
  refine (sum_le_filter_add M J (fun 𝔭 g => OUnit a 𝔭 ε g.1) _
    fun g _ => by positivity).trans ?_
  refine add_le_add ?_ ?_
  · -- motions that are units at every place of the test
    have hMu : M.filter (fun g => ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1) ⊆ M := filter_subset _ _
    have hl := light_cost (hK := hK) hC hGK hWP hP₀
      (fun q hq c => ha q.1 (hZJ q hq) c) hmb ε (M.filter fun g => ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1)
      (fun g hg => ⟨hu g (hMu hg), fun q hq => (mem_filter.1 hg).2 q.1 (hZJ q hq)⟩)
      ((sum_le_sum_of_subset_of_nonneg hMu fun _ _ _ => sq_nonneg _).trans hΓ)
      ((sum_le_sum_of_subset_of_nonneg hMu fun _ _ _ => Nat.cast_nonneg _).trans hΓ₁)
      (mh := mh)
    have hsplit : ∀ g ∈ M.filter (fun g => ∀ 𝔭 ∈ J, OUnit a 𝔭 ε g.1),
        (#(ointo hK (W.filter fun x => mb < #(zcls hK a W Z x)) W ε g) : ℝ) *
          #(omatch hK W ε g) ≤
        (#(omatch hK P₀ ε g) : ℝ) * #(heavyMatches hK a W Z ε mh g) +
          (#((ointo hK (W.filter fun x => mb < #(zcls hK a W Z x)) W ε g).filter fun x =>
            (#(zcls hK a W (zshift ε Z) (g.1 * coordHom hK ε x + g.2)) : ℝ) ≤ mh) : ℝ) *
            #(omatch hK W ε g) := by
      intro g hg
      set O := ointo hK (W.filter fun x => mb < #(zcls hK a W Z x)) W ε g with hO
      have hcard := card_filter_add_card_filter_not (s := O) (fun x =>
        mh < (#(zcls hK a W (zshift ε Z) (g.1 * coordHom hK ε x + g.2)) : ℝ))
      have hheavy : #(O.filter fun x =>
          mh < (#(zcls hK a W (zshift ε Z) (g.1 * coordHom hK ε x + g.2)) : ℝ)) ≤
          #(heavyMatches hK a W Z ε mh g) := by
        refine card_le_card fun x hx => ?_
        obtain ⟨hxO, hxh⟩ := mem_filter.1 hx
        obtain ⟨hxG, hxW⟩ := mem_ointo.1 hxO
        obtain ⟨hxW', hxb⟩ := mem_filter.1 hxG
        exact mem_filter.2 ⟨mem_omatch.2 ⟨hxW', hxW⟩, hmhb.trans_lt hxb, hxh⟩
      have hlight : #(O.filter fun x =>
          ¬ mh < (#(zcls hK a W (zshift ε Z) (g.1 * coordHom hK ε x + g.2)) : ℝ)) ≤
          #(O.filter fun x =>
            (#(zcls hK a W (zshift ε Z) (g.1 * coordHom hK ε x + g.2)) : ℝ) ≤ mh) := by
        refine card_le_card fun x hx => ?_
        obtain ⟨hxO, hxh⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨hxO, not_lt.1 hxh⟩
      have hO' : (#O : ℝ) ≤ #(heavyMatches hK a W Z ε mh g) + #(O.filter fun x =>
          (#(zcls hK a W (zshift ε Z) (g.1 * coordHom hK ε x + g.2)) : ℝ) ≤ mh) := by
        have : #O ≤ #(heavyMatches hK a W Z ε mh g) + #(O.filter fun x =>
            (#(zcls hK a W (zshift ε Z) (g.1 * coordHom hK ε x + g.2)) : ℝ) ≤ mh) := by
          rw [← hcard]
          exact add_le_add hheavy hlight
        exact_mod_cast this
      have hfg := hf g (hMu hg)
      have h0 : (0 : ℝ) ≤ #(omatch hK W ε g) := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ #(heavyMatches hK a W Z ε mh g) := Nat.cast_nonneg _
      calc (#O : ℝ) * #(omatch hK W ε g)
          ≤ (#(heavyMatches hK a W Z ε mh g) + #(O.filter fun x =>
            (#(zcls hK a W (zshift ε Z) (g.1 * coordHom hK ε x + g.2)) : ℝ) ≤ mh)) *
              #(omatch hK W ε g) := mul_le_mul_of_nonneg_right hO' h0
        _ ≤ _ := by nlinarith
    refine (sum_le_sum hsplit).trans ?_
    rw [sum_add_distrib]
    exact add_le_add hInc hl
  · -- motions that are not units at some place of the test
    have hone : ∀ 𝔭 ∈ J, ∑ g ∈ M.filter (fun g => ¬ OUnit a 𝔭 ε g.1),
        (#(ointo hK (W.filter fun x => mb < #(zcls hK a W Z x)) W ε g) : ℝ) *
          #(omatch hK W ε g) ≤
        2 * (C * (4 + 6 * Real.log (2 * n)) * ((2 * (√md * n)) * (2 * (√md * n)))) + Γ₁ := by
      intro 𝔭 h𝔭
      have hMn : M.filter (fun g => ¬ OUnit a 𝔭 ε g.1) ⊆ M := filter_subset _ _
      have hoff := sum_offDiag_nonunit_le (hK := hK) (z₀ := z₀) hC hGK hWn (ha 𝔭 h𝔭)
        (fun x hx => hW x hx 𝔭 h𝔭) (hmd 𝔭 h𝔭) ε (M.filter fun g => ¬ OUnit a 𝔭 ε g.1)
        (fun g hg => ⟨hu g (hMn hg), (mem_filter.1 hg).2⟩)
      calc ∑ g ∈ M.filter (fun g => ¬ OUnit a 𝔭 ε g.1),
            (#(ointo hK (W.filter fun x => mb < #(zcls hK a W Z x)) W ε g) : ℝ) *
              #(omatch hK W ε g)
          ≤ ∑ g ∈ M.filter (fun g => ¬ OUnit a 𝔭 ε g.1),
              (2 * (#((omatch hK W ε g).offDiag) : ℝ) + #(omatch hK W ε g)) := by
            refine sum_le_sum fun g _ => ?_
            have he : (#(ointo hK (W.filter fun x => mb < #(zcls hK a W Z x)) W ε g) : ℝ) ≤
                #(omatch hK W ε g) := by
              exact_mod_cast card_le_card (ointo_mono hGW subset_rfl ε g)
            have h0 : (0 : ℝ) ≤ #(omatch hK W ε g) := Nat.cast_nonneg _
            calc _ ≤ (#(omatch hK W ε g) : ℝ) * #(omatch hK W ε g) :=
                  mul_le_mul_of_nonneg_right he h0
              _ = (#(omatch hK W ε g) : ℝ) ^ 2 := by ring
              _ ≤ _ := sq_card_le_offDiag _
        _ = 2 * ∑ g ∈ M.filter (fun g => ¬ OUnit a 𝔭 ε g.1), (#((omatch hK W ε g).offDiag) : ℝ) +
              ∑ g ∈ M.filter (fun g => ¬ OUnit a 𝔭 ε g.1), (#(omatch hK W ε g) : ℝ) := by
            rw [sum_add_distrib, mul_sum]
        _ ≤ 2 * (C * (4 + 6 * Real.log (2 * n)) * ((2 * (√md * #W)) * (2 * (√md * #W)))) +
              Γ₁ := add_le_add (by linarith) (hf1 _ hMn)
        _ ≤ _ := by gcongr
    calc ∑ 𝔭 ∈ J, ∑ g ∈ M.filter (fun g => ¬ OUnit a 𝔭 ε g.1),
          (#(ointo hK (W.filter fun x => mb < #(zcls hK a W Z x)) W ε g) : ℝ) *
            #(omatch hK W ε g)
        ≤ ∑ 𝔭 ∈ J, (2 * (C * (4 + 6 * Real.log (2 * n)) * ((2 * (√md * n)) * (2 * (√md * n)))) +
            Γ₁) := sum_le_sum hone
      _ = _ := by rw [sum_const, nsmul_eq_mul]

end Heavy

end ArithmeticRigidity.AssertionB
