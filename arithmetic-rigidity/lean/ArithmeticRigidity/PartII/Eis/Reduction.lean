import ArithmeticRigidity.PartII.ReductionProofs
import ArithmeticRigidity.PartII.Eis.EisInt

/-!
# Part II, Section 2 for `ℤ[ω]`: the dual lattice and the Reduction Lemma

The changes of `ds:sec:eis`, paragraph "The dual lattice and the torus":

* `dualTri = (2/√-3) ℤ[ω]`, the dual lattice of `ℤ[ω]` for `⟨θ, z⟩ = Re(θ z̄)`
  (`mem_dualTri_iff`: `θ ∈ dualTri ↔ ⟨θ, z⟩ ∈ ℤ` for all `z ∈ ℤ[ω]`);
* `majorArcs`: within `K/√X` of some `a/q`, `a ∈ dualTri`, `q ∈ ℤ[ω]`, `0 < N(q) ≤ Q`;
* `ReductionLemma`: the statement of `ds:lem:red` for `ℤ[ω]`, and its proof
  `reductionLemma_proof`, which is the Gaussian one (`PartII/ReductionProofs.lean`) with the
  integral over the torus `ℂ/𝒪⋆` written as the integral of `f(x u₁ + y u₂)` over `[0,1]²`,
  where `u₁ = 1 + i/√3`, `u₂ = 2i/√3` is the basis of `𝒪⋆` dual to `1, ω`.

As the paper says, the lemma and its proof are unchanged. No `sorry`, no `axiom`.
-/

namespace ArithmeticRigidity.PartII.Eis.RedProof

open Complex MeasureTheory Set
open ArithmeticRigidity ArithmeticRigidity.PartII
open ArithmeticRigidity.PartII.RedProof (e_add e_zero conj_e norm_e ip_add_right ip_neg_right
  ip_zero_right continuous_ip continuous_e continuous_e_ip continuous_e_neg_ip usq isCompact_usq
  integral_exp_int)

/-! ## The dual lattice -/

/-- `u₁ = 1 + i/√3`: `⟨u₁, 1⟩ = 1`, `⟨u₁, ω⟩ = 0`. -/
noncomputable def u1 : ℂ := ⟨1, 1 / Real.sqrt 3⟩

/-- `u₂ = 2i/√3`: `⟨u₂, 1⟩ = 0`, `⟨u₂, ω⟩ = 1`. -/
noncomputable def u2 : ℂ := ⟨0, 2 / Real.sqrt 3⟩

/-- The dual lattice `𝒪⋆ = (2/√-3) ℤ[ω]`. -/
def dualTri : Set ℂ := {θ | ∃ z ∈ triLattice, θ = 2 / (Real.sqrt 3 * I) * z}

private theorem sqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

private theorem sqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity

theorem ip_coord (x y : ℝ) (a b : ℤ) :
    ip ((x : ℂ) * u1 + y * u2) ((a : ℂ) + b * ω) = a * x + b * y := by
  have h3 := sqrt3_sq
  have h0 := sqrt3_ne
  unfold ip u1 u2 ω
  simp
  field_simp
  nlinarith [h3]

/-- `(2/√-3)(a + bω) = b u₁ - a u₂`. -/
theorem two_div_mul (a b : ℤ) :
    2 / (Real.sqrt 3 * I) * ((a : ℂ) + b * ω) = (b : ℂ) * u1 + ((-a : ℤ) : ℂ) * u2 := by
  have h3 := sqrt3_sq
  have h0 := sqrt3_ne
  have hI : (Real.sqrt 3 * I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast h0) I_ne_zero
  rw [div_mul_eq_mul_div, div_eq_iff hI]
  apply Complex.ext <;> simp [u1, u2, ω] <;> field_simp <;> nlinarith [h3]

theorem mem_dualTri_iff_coord {θ : ℂ} :
    θ ∈ dualTri ↔ ∃ m n : ℤ, θ = (m : ℂ) * u1 + n * u2 := by
  constructor
  · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩
    exact ⟨b, -a, two_div_mul a b⟩
  · rintro ⟨m, n, rfl⟩
    refine ⟨((-n : ℤ) : ℂ) + m * ω, ⟨-n, m, by push_cast; ring⟩, ?_⟩
    have := two_div_mul (-n) m
    push_cast at this ⊢
    rw [this]; ring

/-- `𝒪⋆` is the dual lattice of `ℤ[ω]` for the scalar product `⟨θ, z⟩ = Re(θ z̄)`. -/
theorem mem_dualTri_iff {θ : ℂ} :
    θ ∈ dualTri ↔ ∀ z ∈ triLattice, ∃ k : ℤ, ip θ z = k := by
  rw [mem_dualTri_iff_coord]
  constructor
  · rintro ⟨m, n, rfl⟩ _ ⟨a, b, rfl⟩
    refine ⟨a * m + b * n, ?_⟩
    have := ip_coord m n a b
    push_cast at this ⊢
    rw [this]
  · intro h
    obtain ⟨m, hm⟩ := h 1 ⟨1, 0, by simp⟩
    obtain ⟨n, hn⟩ := h ω ⟨0, 1, by simp⟩
    refine ⟨m, n, ?_⟩
    have h3 := sqrt3_sq
    have h0 := sqrt3_ne
    unfold ip at hm hn
    simp [ω] at hm hn
    apply Complex.ext
    · simp [u1, u2]; linarith
    · simp [u1, u2]
      field_simp
      nlinarith [h3]

/-- The major arcs `𝔐(Q, K; X)` of `ℤ[ω]`: within `K/√X` of some `a/q`, `a ∈ 𝒪⋆`, `q ∈ ℤ[ω]`,
`0 < N(q) ≤ Q`. -/
def majorArcs (Q K X : ℝ) : Set ℂ :=
  {θ | ∃ a ∈ dualTri, ∃ q ∈ triLattice, 0 < N q ∧ N q ≤ Q ∧ ‖θ - a / q‖ ≤ K / Real.sqrt X}

/-- Statement of Lemma `ds:lem:red` (Reduction), for `𝒪 = ℤ[ω]`. -/
def ReductionLemma : Prop :=
  ∀ (R : ℝ) (S : Finset ℂ) (μ : ℂ →₀ ℝ) (Q K ε : ℝ), 0 < R →
    (S : Set ℂ) ⊆ latticeDisc triLattice R →
    (∀ z, 0 ≤ μ z) → (∀ z ∈ μ.support, z ∈ triLattice) → (μ.sum fun _ w => w) = 1 →
    1 ≤ Q → 1 ≤ K → 0 < ε →
    (∀ θ ∈ majorArcs Q K (4 * R ^ 2), 1 - ‖hat μ θ‖ ^ 2 ≤ ε) →
    (∀ θ, θ ∉ majorArcs Q K (4 * R ^ 2) →
      ∑ n ∈ normsUpTo triLattice (4 * R ^ 2), ‖Sn triLattice n θ‖ / r triLattice n
        ≤ ε * normCount triLattice (4 * R ^ 2)) →
    (∀ z, 0 ≤ smooth S μ z ∧ smooth S μ z ≤ 1) ∧
    ∃ err : ℕ → ℝ, (∀ n, 0 ≤ err n) ∧
      ∑ n ∈ normsUpTo triLattice (4 * R ^ 2), err n / r triLattice n
        ≤ ε * S.card * normCount triLattice (4 * R ^ 2) ∧
      ∀ n ∈ normsUpTo triLattice (4 * R ^ 2),
        (∑ᶠ d ∈ Phi triLattice n, autoConv (smooth S μ) d)
          - ε * S.card * r triLattice n - err n ≤ T S n

/-! ## The integral over the torus `ℂ/𝒪⋆`, as an integral over the unit square -/

/-- `∫_𝕋 f`, as the integral of `f(x u₁ + y u₂)` over `[0,1]²`. -/
noncomputable def avg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) : E :=
  ∫ p in usq, f ((p.1 : ℂ) * u1 + p.2 * u2)

theorem isCompact_usq : IsCompact usq := isCompact_Icc.prod isCompact_Icc

theorem integrableOn_usq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
    (hf : Continuous f) : IntegrableOn (fun p : ℝ × ℝ => f ((p.1 : ℂ) * u1 + p.2 * u2)) usq := by
  have : Continuous fun p : ℝ × ℝ => f ((p.1 : ℂ) * u1 + p.2 * u2) := hf.comp (by fun_prop)
  exact this.continuousOn.integrableOn_compact isCompact_usq

theorem avg_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℂ → E}
    (hf : Continuous f) (hg : Continuous g) : avg (fun θ => f θ + g θ) = avg f + avg g :=
  integral_add (integrableOn_usq hf) (integrableOn_usq hg)

theorem avg_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℂ → E}
    (hf : Continuous f) (hg : Continuous g) : avg (fun θ => f θ - g θ) = avg f - avg g :=
  integral_sub (integrableOn_usq hf) (integrableOn_usq hg)

theorem avg_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    (s : Finset ι) {f : ι → ℂ → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    avg (fun θ => ∑ i ∈ s, f i θ) = ∑ i ∈ s, avg (f i) :=
  integral_finsetSum s fun i hi => integrableOn_usq (hf i hi)

theorem avg_const_mul (c : ℂ) (f : ℂ → ℂ) : avg (fun θ => c * f θ) = c * avg f :=
  integral_const_mul c _

theorem avg_const_mul_real (c : ℝ) (f : ℂ → ℝ) : avg (fun θ => c * f θ) = c * avg f :=
  integral_const_mul c _

theorem avg_mul_const_real (c : ℝ) (f : ℂ → ℝ) : avg (fun θ => f θ * c) = avg f * c :=
  integral_mul_const c _

theorem avg_mono {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ θ, f θ ≤ g θ) :
    avg f ≤ avg g :=
  integral_mono (integrableOn_usq hf) (integrableOn_usq hg) fun _ => h _

theorem avg_re {f : ℂ → ℂ} (hf : Continuous f) : avg (fun θ => (f θ).re) = (avg f).re :=
  Complex.reCLM.integral_comp_comm (integrableOn_usq hf)

/-- Orthogonality of characters. -/
theorem avg_e_coord (a b : ℤ) :
    avg (fun θ => e (ip θ ((a : ℂ) + b * ω))) = if a = 0 ∧ b = 0 then 1 else 0 := by
  unfold avg usq
  have h : ∀ p : ℝ × ℝ, e (ip ((p.1 : ℂ) * u1 + p.2 * u2) ((a : ℂ) + b * ω))
      = Complex.exp (2 * Real.pi * I * a * p.1) * Complex.exp (2 * Real.pi * I * b * p.2) := by
    intro p
    rw [ip_coord, ← Complex.exp_add]
    unfold e
    congr 1; push_cast; ring
  simp_rw [h]
  rw [Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x : ℝ => Complex.exp (2 * Real.pi * I * a * x))
      (fun y : ℝ => Complex.exp (2 * Real.pi * I * b * y)),
    integral_exp_int, integral_exp_int]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

theorem avg_e {w : ℂ} (hw : w ∈ triLattice) :
    avg (fun θ => e (ip θ w)) = if w = 0 then 1 else 0 := by
  obtain ⟨a, b, rfl⟩ := hw
  rw [avg_e_coord]
  have : ((a : ℂ) + b * ω = 0) ↔ (a = 0 ∧ b = 0) := by
    constructor
    · intro h
      have h0 := sqrt3_ne
      have h2 := congrArg Complex.im h
      have h1 := congrArg Complex.re h
      simp [ω] at h1 h2
      subst h2
      simp at h1
      exact ⟨h1, rfl⟩
    · rintro ⟨rfl, rfl⟩; simp
  simp only [this]

theorem sub_mem_triLattice' {x y d : ℂ} (hx : x ∈ triLattice) (hy : y ∈ triLattice)
    (hd : d ∈ triLattice) : x - y + d ∈ triLattice := by
  obtain ⟨a, b, rfl⟩ := hx
  obtain ⟨a', b', rfl⟩ := hy
  obtain ⟨a'', b'', rfl⟩ := hd
  exact ⟨a - a' + a'', b - b' + b'', by push_cast; ring⟩


/-! ## Trigonometric polynomials -/

/-- `\hat f(θ) = Σ_{z ∈ A} c(z) e(-⟨θ, z⟩)`. -/
noncomputable def P (A : Finset ℂ) (c : ℂ → ℝ) (θ : ℂ) : ℂ := ∑ z ∈ A, (c z : ℂ) * e (-ip θ z)

theorem continuous_P (A : Finset ℂ) (c : ℂ → ℝ) : Continuous (P A c) := by
  unfold P
  exact continuous_finsetSum _ fun z _ => continuous_const.mul (continuous_e_neg_ip z)

theorem normSq_P (A : Finset ℂ) (c : ℂ → ℝ) (θ : ℂ) :
    ((‖P A c θ‖ ^ 2 : ℝ) : ℂ)
      = ∑ z ∈ A, ∑ z' ∈ A, ((c z : ℂ) * c z') * e (ip θ (z' - z)) := by
  have h : ((‖P A c θ‖ ^ 2 : ℝ) : ℂ) = P A c θ * (starRingEnd ℂ) (P A c θ) := by
    rw [Complex.mul_conj']; push_cast; rfl
  rw [h]
  unfold P
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [map_mul, conj_e, Complex.conj_ofReal, neg_neg, sub_eq_add_neg, ip_add_right, ip_neg_right,
    e_add]
  ring

/-- `∫_𝕋 |\hat f|² e(⟨θ, d⟩) = Σ_{z, z'} c(z) c(z') [z = z' + d]`. -/
theorem avg_normSq_P_mul_e {A : Finset ℂ} (hA : (A : Set ℂ) ⊆ triLattice) (c : ℂ → ℝ) {d : ℂ}
    (hd : d ∈ triLattice) :
    avg (fun θ => ((‖P A c θ‖ ^ 2 : ℝ) : ℂ) * e (ip θ d))
      = ∑ z ∈ A, ∑ z' ∈ A, if z = z' + d then ((c z : ℂ) * c z') else 0 := by
  have h : ∀ θ, ((‖P A c θ‖ ^ 2 : ℝ) : ℂ) * e (ip θ d)
      = ∑ z ∈ A, ∑ z' ∈ A, ((c z : ℂ) * c z') * e (ip θ (z' - z + d)) := by
    intro θ
    rw [normSq_P, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [ip_add_right θ (z' - z) d, e_add]; ring
  simp_rw [h]
  rw [avg_finset_sum]
  · refine Finset.sum_congr rfl fun z hz => ?_
    rw [avg_finset_sum]
    · refine Finset.sum_congr rfl fun z' hz' => ?_
      rw [avg_const_mul, avg_e (sub_mem_triLattice' (hA hz') (hA hz) hd)]
      have hiff : (z' - z + d = 0) ↔ (z = z' + d) :=
        ⟨fun h0 => by linear_combination -h0, fun h0 => by rw [h0]; ring⟩
      by_cases hzz : z = z' + d
      · simp [hzz]
      · simp [hzz, hiff]
    · intro z' _
      exact continuous_const.mul (continuous_e_ip _)
  · intro z _
    exact continuous_finsetSum _ fun z' _ => continuous_const.mul (continuous_e_ip _)

/-! ## The Fourier transforms of `μ`, `1_S` and `F = 1_S * μ` -/

section Main

open _root_.Classical

theorem hat_eq_P (μ : ℂ →₀ ℝ) (θ : ℂ) : hat μ θ = P μ.support μ θ := rfl

theorem norm_hat_le_one {μ : ℂ →₀ ℝ} (hμ0 : ∀ z, 0 ≤ μ z) (hμ1 : (μ.sum fun _ w => w) = 1)
    (θ : ℂ) : ‖hat μ θ‖ ≤ 1 := by
  rw [hat_eq_P]; unfold P
  calc ‖∑ z ∈ μ.support, (μ z : ℂ) * e (-ip θ z)‖
      ≤ ∑ z ∈ μ.support, ‖(μ z : ℂ) * e (-ip θ z)‖ := norm_sum_le _ _
    _ = ∑ z ∈ μ.support, μ z := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (hμ0 z)]
    _ = 1 := hμ1

/-- A finite set that contains the support of `F = 1_S * μ`. -/
noncomputable def U (S : Finset ℂ) (μ : ℂ →₀ ℝ) : Finset ℂ :=
  (S ×ˢ μ.support).image fun p => p.1 + p.2

theorem mem_U {S : Finset ℂ} {μ : ℂ →₀ ℝ} {u : ℂ} :
    u ∈ U S μ ↔ ∃ s ∈ S, ∃ w ∈ μ.support, s + w = u := by
  unfold U
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨s, w, ⟨hs, hw⟩, rfl⟩; exact ⟨s, hs, w, hw, rfl⟩
  · rintro ⟨s, hs, w, hw, rfl⟩; exact ⟨s, w, ⟨hs, hw⟩, rfl⟩

theorem U_subset {S : Finset ℂ} {μ : ℂ →₀ ℝ} (hS : (S : Set ℂ) ⊆ triLattice)
    (hμ : ∀ z ∈ μ.support, z ∈ triLattice) : (U S μ : Set ℂ) ⊆ triLattice := by
  intro u hu
  obtain ⟨s, hs, w, hw, rfl⟩ := mem_U.mp hu
  obtain ⟨a, b, h1⟩ := hS hs
  obtain ⟨a', b', h2⟩ := hμ w hw
  exact ⟨a + a', b + b', by rw [h1, h2]; push_cast; ring⟩

theorem smooth_eq (S : Finset ℂ) (μ : ℂ →₀ ℝ) (z : ℂ) :
    smooth S μ z = ∑ w ∈ μ.support, if z - w ∈ S then μ w else 0 := rfl

theorem smooth_eq_zero {S : Finset ℂ} {μ : ℂ →₀ ℝ} {z : ℂ} (h : z ∉ U S μ) :
    smooth S μ z = 0 := by
  rw [smooth_eq]
  refine Finset.sum_eq_zero fun w hw => ?_
  have : z - w ∉ S := fun hz => h (mem_U.mpr ⟨z - w, hz, w, hw, by ring⟩)
  simp [this]

theorem smooth_bounds {S : Finset ℂ} {μ : ℂ →₀ ℝ} (hμ0 : ∀ z, 0 ≤ μ z)
    (hμ1 : (μ.sum fun _ w => w) = 1) (z : ℂ) : 0 ≤ smooth S μ z ∧ smooth S μ z ≤ 1 := by
  rw [smooth_eq]
  constructor
  · refine Finset.sum_nonneg fun w _ => ?_
    split_ifs
    · exact hμ0 w
    · exact le_rfl
  · calc (∑ w ∈ μ.support, if z - w ∈ S then μ w else 0)
        ≤ ∑ w ∈ μ.support, μ w := by
          refine Finset.sum_le_sum fun w _ => ?_
          split_ifs
          · exact le_rfl
          · exact hμ0 w
      _ = 1 := hμ1

/-- `\hat F = \hat 1_S · \hat μ`. -/
theorem P_smooth (S : Finset ℂ) (μ : ℂ →₀ ℝ) (θ : ℂ) :
    P (U S μ) (smooth S μ) θ = P S (fun _ => 1) θ * hat μ θ := by
  rw [hat_eq_P]; unfold P
  have h1 : ∀ u ∈ U S μ, ((smooth S μ u : ℝ) : ℂ) * e (-ip θ u)
      = ∑ w ∈ μ.support, if u - w ∈ S then (μ w : ℂ) * e (-ip θ u) else 0 := by
    intro u _
    rw [smooth_eq]; push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_mul_sum, Finset.sum_comm, Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [← Finset.sum_filter]
  have hfil : (U S μ).filter (fun u => u - w ∈ S) = S.image (fun s => s + w) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, h⟩; exact ⟨u - w, h, by ring⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨mem_U.mpr ⟨s, hs, w, hw, rfl⟩, by simpa using hs⟩
  rw [hfil, Finset.sum_image (fun x _ y _ h => by simpa using h)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ip_add_right, neg_add, e_add]; push_cast; ring

theorem autoConv_smooth (S : Finset ℂ) (μ : ℂ →₀ ℝ) (d : ℂ) :
    autoConv (smooth S μ) d
      = ∑ u ∈ U S μ, ∑ u' ∈ U S μ, if u = u' + d then smooth S μ u * smooth S μ u' else 0 := by
  unfold autoConv
  rw [finsum_eq_sum_of_support_subset (s := U S μ)]
  · refine Finset.sum_congr rfl fun u _ => ?_
    have h : ∀ u', (if u = u' + d then smooth S μ u * smooth S μ u' else 0)
        = if u' = u - d then smooth S μ u * smooth S μ u' else 0 := by
      intro u'
      have hiff : (u = u' + d) ↔ (u' = u - d) :=
        ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
      by_cases hu : u = u' + d
      · rw [if_pos hu, if_pos (hiff.mp hu)]
      · rw [if_neg hu, if_neg (fun h' => hu (hiff.mpr h'))]
    rw [Finset.sum_congr rfl fun u' _ => h u', Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [smooth_eq_zero hmem, mul_zero]
  · intro u hu
    by_contra hmem
    apply hu
    show smooth S μ u * smooth S μ (u - d) = 0
    rw [smooth_eq_zero (by simpa using hmem), zero_mul]

theorem Phi_finite (n : ℕ) : (Phi triLattice n).Finite := by
  refine (latticeDisc_tri_finite (Real.sqrt n)).subset ?_
  rintro d ⟨hd, hN⟩
  refine ⟨hd, ?_⟩
  rw [N_eq] at hN
  rw [← hN, Real.sqrt_sq (norm_nonneg _)]

theorem Sn_eq (n : ℕ) (θ : ℂ) :
    Sn triLattice n θ = ∑ d ∈ (Phi_finite n).toFinset, e (ip θ d) :=
  finsum_mem_eq_finite_toFinset_sum _ (Phi_finite n)

theorem r_eq (n : ℕ) : r triLattice n = (Phi_finite n).toFinset.card :=
  Set.ncard_eq_toFinset_card _ (Phi_finite n)

theorem norm_Sn_le (n : ℕ) (θ : ℂ) : ‖Sn triLattice n θ‖ ≤ r triLattice n := by
  rw [Sn_eq, r_eq]
  calc ‖∑ d ∈ (Phi_finite n).toFinset, e (ip θ d)‖
      ≤ ∑ d ∈ (Phi_finite n).toFinset, ‖e (ip θ d)‖ := norm_sum_le _ _
    _ = (Phi_finite n).toFinset.card := by simp [norm_e]

theorem continuous_Sn (n : ℕ) : Continuous (Sn triLattice n) := by
  have : Sn triLattice n = fun θ => ∑ d ∈ (Phi_finite n).toFinset, e (ip θ d) :=
    funext (Sn_eq n)
  rw [this]
  exact continuous_finsetSum _ fun d _ => continuous_e_ip d

/-- `T_n = Σ_{d ∈ Φ_n} #{(z, z') ∈ S² : z = z' + d}`. -/
theorem T_eq {S : Finset ℂ} (hS : (S : Set ℂ) ⊆ triLattice) (n : ℕ) :
    ((T S n : ℕ) : ℂ)
      = ∑ d ∈ (Phi_finite n).toFinset, ∑ z ∈ S, ∑ z' ∈ S, if z = z' + d then (1 : ℂ) else 0 := by
  rw [Finset.sum_comm]
  have h : ∀ z ∈ S, (∑ d ∈ (Phi_finite n).toFinset, ∑ z' ∈ S, if z = z' + d then (1 : ℂ) else 0)
      = ∑ z' ∈ S, if N (z - z') = n then (1 : ℂ) else 0 := by
    intro z hz
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' hz' => ?_
    have h1 : ∀ d, (if z = z' + d then (1 : ℂ) else 0) = if d = z - z' then (1 : ℂ) else 0 := by
      intro d
      have hiff : (z = z' + d) ↔ (d = z - z') :=
        ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
      by_cases hd : z = z' + d
      · rw [if_pos hd, if_pos (hiff.mp hd)]
      · rw [if_neg hd, if_neg (fun h' => hd (hiff.mpr h'))]
    rw [Finset.sum_congr rfl fun d _ => h1 d, Finset.sum_ite_eq']
    have h2 : (z - z' ∈ (Phi_finite n).toFinset) ↔ N (z - z') = n := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨sub_mem_triLattice z (hS hz) z' (hS hz'), h⟩⟩
    by_cases hN : N (z - z') = n
    · rw [if_pos hN, if_pos (h2.mpr hN)]
    · rw [if_neg hN, if_neg (fun h' => hN (h2.mp h'))]
  rw [Finset.sum_congr rfl h]
  unfold T
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  split_ifs <;> simp

/-! ## The weights -/

/-- `|\hat 1_S(θ)|²`. -/
noncomputable def Wf (S : Finset ℂ) (θ : ℂ) : ℝ := ‖P S (fun _ => 1) θ‖ ^ 2

/-- `|\hat μ(θ)|²`. -/
noncomputable def mf (μ : ℂ →₀ ℝ) (θ : ℂ) : ℝ := ‖hat μ θ‖ ^ 2

/-- `h_n = max(0, (1 - |\hat μ|²) |S_n| - ε r(n))`. -/
noncomputable def hf (μ : ℂ →₀ ℝ) (ε : ℝ) (n : ℕ) (θ : ℂ) : ℝ :=
  max 0 ((1 - mf μ θ) * ‖Sn triLattice n θ‖ - ε * r triLattice n)

theorem continuous_Wf (S : Finset ℂ) : Continuous (Wf S) := by
  unfold Wf; exact ((continuous_P _ _).norm).pow 2

theorem continuous_mf (μ : ℂ →₀ ℝ) : Continuous (mf μ) := by
  have : mf μ = fun θ => ‖P μ.support μ θ‖ ^ 2 := rfl
  rw [this]; exact ((continuous_P _ _).norm).pow 2

theorem continuous_hf (μ : ℂ →₀ ℝ) (ε : ℝ) (n : ℕ) : Continuous (hf μ ε n) := by
  unfold hf
  exact continuous_const.max
    (((continuous_const.sub (continuous_mf μ)).mul (continuous_Sn n).norm).sub continuous_const)

theorem Wf_nonneg (S : Finset ℂ) (θ : ℂ) : 0 ≤ Wf S θ := by unfold Wf; positivity

theorem mf_bounds {μ : ℂ →₀ ℝ} (hμ0 : ∀ z, 0 ≤ μ z) (hμ1 : (μ.sum fun _ w => w) = 1) (θ : ℂ) :
    0 ≤ mf μ θ ∧ mf μ θ ≤ 1 := by
  unfold mf
  have := norm_hat_le_one hμ0 hμ1 θ
  have h0 := norm_nonneg (hat μ θ)
  exact ⟨by positivity, by nlinarith⟩

/-- `∫_𝕋 |\hat 1_S|² e(⟨θ, d⟩) = #{(z, z') ∈ S² : z = z' + d}`. -/
theorem avg_Wf_mul_e {S : Finset ℂ} (hS : (S : Set ℂ) ⊆ triLattice) {d : ℂ}
    (hd : d ∈ triLattice) :
    avg (fun θ => ((Wf S θ : ℝ) : ℂ) * e (ip θ d))
      = ∑ z ∈ S, ∑ z' ∈ S, if z = z' + d then (1 : ℂ) else 0 := by
  unfold Wf
  rw [avg_normSq_P_mul_e hS _ hd]
  simp

/-- Parseval: `∫_𝕋 |\hat 1_S|² = |S|`. -/
theorem avg_Wf {S : Finset ℂ} (hS : (S : Set ℂ) ⊆ triLattice) : avg (Wf S) = S.card := by
  have h := avg_Wf_mul_e hS (d := 0) ⟨0, 0, by simp⟩
  have h1 : (fun θ => ((Wf S θ : ℝ) : ℂ) * e (ip θ 0)) = fun θ => ((Wf S θ : ℝ) : ℂ) := by
    funext θ; rw [ip_zero_right, e_zero, mul_one]
  rw [h1] at h
  have h2 : avg (fun θ => (((Wf S θ : ℝ) : ℂ)).re) = (avg fun θ => ((Wf S θ : ℝ) : ℂ)).re :=
    avg_re (Complex.continuous_ofReal.comp (continuous_Wf S))
  simp only [Complex.ofReal_re] at h2
  have h3 : avg (Wf S) = avg (fun θ => Wf S θ) := rfl
  rw [h3, h2, h]
  simp

/-- `∫_𝕋 |\hat F|² e(⟨θ, d⟩) = (F * F̃)(d)`, with `|\hat F|² = |\hat 1_S|² |\hat μ|²`. -/
theorem avg_Wf_mf_mul_e {S : Finset ℂ} {μ : ℂ →₀ ℝ} (hS : (S : Set ℂ) ⊆ triLattice)
    (hμ : ∀ z ∈ μ.support, z ∈ triLattice) {d : ℂ} (hd : d ∈ triLattice) :
    avg (fun θ => ((Wf S θ * mf μ θ : ℝ) : ℂ) * e (ip θ d))
      = ((autoConv (smooth S μ) d : ℝ) : ℂ) := by
  have h1 : ∀ θ, Wf S θ * mf μ θ = ‖P (U S μ) (smooth S μ) θ‖ ^ 2 := by
    intro θ; unfold Wf mf; rw [P_smooth, norm_mul]; ring
  simp_rw [h1]
  rw [avg_normSq_P_mul_e (U_subset hS hμ) _ hd, autoConv_smooth]
  push_cast
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
  split_ifs <;> simp

/-- The identity of the proof: `T_n - Σ_{d ∈ Φ_n} (F * F̃)(d) = ∫_𝕋 |\hat 1_S|² (1 - |\hat μ|²) S_n`
(real parts). -/
theorem T_sub_eq {S : Finset ℂ} {μ : ℂ →₀ ℝ} (hS : (S : Set ℂ) ⊆ triLattice)
    (hμ : ∀ z ∈ μ.support, z ∈ triLattice) (n : ℕ) :
    (T S n : ℝ) - ∑ᶠ d ∈ Phi triLattice n, autoConv (smooth S μ) d
      = avg (fun θ => Wf S θ * (1 - mf μ θ) * (Sn triLattice n θ).re) := by
  set G : ℂ → ℂ := fun θ => ((Wf S θ * (1 - mf μ θ) : ℝ) : ℂ) * Sn triLattice n θ with hG
  have cG : Continuous G :=
    (Complex.continuous_ofReal.comp ((continuous_Wf S).mul
      (continuous_const.sub (continuous_mf μ)))).mul (continuous_Sn n)
  have c1 : ∀ d : ℂ, Continuous fun θ => ((Wf S θ : ℝ) : ℂ) * e (ip θ d) := fun d =>
    (Complex.continuous_ofReal.comp (continuous_Wf S)).mul (continuous_e_ip d)
  have c2 : ∀ d : ℂ, Continuous fun θ => ((Wf S θ * mf μ θ : ℝ) : ℂ) * e (ip θ d) := fun d =>
    (Complex.continuous_ofReal.comp ((continuous_Wf S).mul (continuous_mf μ))).mul
      (continuous_e_ip d)
  have hGs : ∀ θ, G θ = ∑ d ∈ (Phi_finite n).toFinset,
      (((Wf S θ : ℝ) : ℂ) * e (ip θ d) - ((Wf S θ * mf μ θ : ℝ) : ℂ) * e (ip θ d)) := by
    intro θ
    rw [hG]
    simp only
    rw [Sn_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast; ring
  have hC : (((T S n : ℝ) - ∑ᶠ d ∈ Phi triLattice n, autoConv (smooth S μ) d : ℝ) : ℂ)
      = avg G := by
    have : G = fun θ => ∑ d ∈ (Phi_finite n).toFinset,
      (((Wf S θ : ℝ) : ℂ) * e (ip θ d) - ((Wf S θ * mf μ θ : ℝ) : ℂ) * e (ip θ d)) := funext hGs
    rw [this, avg_finset_sum (f := fun d θ => ((Wf S θ : ℝ) : ℂ) * e (ip θ d)
        - ((Wf S θ * mf μ θ : ℝ) : ℂ) * e (ip θ d)) _ fun d _ => (c1 d).sub (c2 d),
      finsum_mem_eq_finite_toFinset_sum _ (Phi_finite n)]
    rw [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_natCast,
      T_eq hS, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdL : d ∈ triLattice := ((Phi_finite n).mem_toFinset.mp hd).1
    rw [avg_sub (c1 d) (c2 d), avg_Wf_mul_e hS hdL, avg_Wf_mf_mul_e hS hμ hdL]
  have hre := avg_re cG
  rw [← hC, Complex.ofReal_re] at hre
  rw [← hre]
  congr 1
  funext θ
  rw [hG]
  simp only
  rw [Complex.re_ofReal_mul]

/-! ## The Reduction Lemma -/

/-- **Lemma `ds:lem:red` (Reduction).** -/
theorem reductionLemma_proof : ReductionLemma := by
  intro R S μ Q K ε _ hS hμ0 hμL hμ1 _ _ hε hmaj hmin
  have hSL : (S : Set ℂ) ⊆ triLattice := hS.trans fun z hz => hz.1
  refine ⟨smooth_bounds hμ0 hμ1, ?_⟩
  have hNorm : ∀ n θ, 0 ≤ ‖Sn triLattice n θ‖ := fun n θ => norm_nonneg _
  have hr0 : ∀ n, (0 : ℝ) ≤ r triLattice n := fun n => Nat.cast_nonneg _
  -- the pointwise bound for `Σ_n h_n / r(n)`
  have key : ∀ θ, ∑ n ∈ normsUpTo triLattice (4 * R ^ 2), hf μ ε n θ / r triLattice n
      ≤ ε * normCount triLattice (4 * R ^ 2) := by
    intro θ
    obtain ⟨hm0, hm1⟩ := mf_bounds hμ0 hμ1 θ
    by_cases hθ : θ ∈ majorArcs Q K (4 * R ^ 2)
    · have hz : ∀ n ∈ normsUpTo triLattice (4 * R ^ 2), hf μ ε n θ / r triLattice n = 0 := by
        intro n _
        have h1 : 1 - mf μ θ ≤ ε := hmaj θ hθ
        have h2 : (1 - mf μ θ) * ‖Sn triLattice n θ‖ ≤ ε * r triLattice n :=
          mul_le_mul h1 (norm_Sn_le n θ) (hNorm n θ) hε.le
        have : hf μ ε n θ = 0 := by
          unfold hf; exact max_eq_left (by linarith)
        rw [this, zero_div]
      rw [Finset.sum_eq_zero hz]
      positivity
    · refine le_trans (Finset.sum_le_sum fun n _ => ?_) (hmin θ hθ)
      refine div_le_div_of_nonneg_right ?_ (hr0 n)
      unfold hf
      refine max_le (hNorm n θ) ?_
      nlinarith [hNorm n θ, mul_nonneg hε.le (hr0 n)]
  refine ⟨fun n => avg (fun θ => Wf S θ * hf μ ε n θ), ?_, ?_, ?_⟩
  · intro n
    unfold avg
    exact integral_nonneg fun p => mul_nonneg (Wf_nonneg _ _) (le_max_left _ _)
  · have cWh : ∀ n, Continuous fun θ => Wf S θ * hf μ ε n θ := fun n =>
      (continuous_Wf S).mul (continuous_hf μ ε n)
    have e1 : ∀ n, avg (fun θ => Wf S θ * hf μ ε n θ) / r triLattice n
        = avg (fun θ => Wf S θ * hf μ ε n θ * ((r triLattice n : ℝ))⁻¹) := by
      intro n; rw [avg_mul_const_real, div_eq_mul_inv]
    rw [Finset.sum_congr rfl fun n _ => e1 n,
      ← avg_finset_sum (f := fun n θ => Wf S θ * hf μ ε n θ * ((r triLattice n : ℝ))⁻¹) _
        fun n _ => (cWh n).mul continuous_const]
    calc avg (fun θ => ∑ n ∈ normsUpTo triLattice (4 * R ^ 2),
            Wf S θ * hf μ ε n θ * ((r triLattice n : ℝ))⁻¹)
        ≤ avg (fun θ => Wf S θ * (ε * normCount triLattice (4 * R ^ 2))) := by
          refine avg_mono (continuous_finsetSum _ fun n _ => (cWh n).mul continuous_const)
            ((continuous_Wf S).mul continuous_const) fun θ => ?_
          have : ∑ n ∈ normsUpTo triLattice (4 * R ^ 2),
              Wf S θ * hf μ ε n θ * ((r triLattice n : ℝ))⁻¹
              = Wf S θ * ∑ n ∈ normsUpTo triLattice (4 * R ^ 2),
                hf μ ε n θ / r triLattice n := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (key θ) (Wf_nonneg _ _)
      _ = ε * S.card * normCount triLattice (4 * R ^ 2) := by
          rw [avg_mul_const_real, avg_Wf hSL]; ring
  · intro n _
    have hT := T_sub_eq hSL hμL n
    have hb : avg (fun θ => Wf S θ * (-(ε * r triLattice n)) - Wf S θ * hf μ ε n θ)
        ≤ avg (fun θ => Wf S θ * (1 - mf μ θ) * (Sn triLattice n θ).re) := by
      refine avg_mono
        (((continuous_Wf S).mul continuous_const).sub
          ((continuous_Wf S).mul (continuous_hf μ ε n)))
        (((continuous_Wf S).mul (continuous_const.sub (continuous_mf μ))).mul
          (Complex.continuous_re.comp (continuous_Sn n))) fun θ => ?_
      obtain ⟨hm0, hm1⟩ := mf_bounds hμ0 hμ1 θ
      have h1 : (1 - mf μ θ) * ‖Sn triLattice n θ‖ - ε * r triLattice n ≤ hf μ ε n θ :=
        le_max_right _ _
      have h2 : -‖Sn triLattice n θ‖ ≤ (Sn triLattice n θ).re :=
        (abs_le.mp (Complex.abs_re_le_norm _)).1
      have h3 : -((1 - mf μ θ) * ‖Sn triLattice n θ‖)
          ≤ (1 - mf μ θ) * (Sn triLattice n θ).re := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left (h3.trans' (neg_le_neg (sub_le_iff_le_add.mp h1)))
        (Wf_nonneg S θ)
      nlinarith [h4]
    rw [avg_sub (f := fun θ => Wf S θ * (-(ε * r triLattice n)))
      (g := fun θ => Wf S θ * hf μ ε n θ) ((continuous_Wf S).mul continuous_const)
      ((continuous_Wf S).mul (continuous_hf μ ε n)), avg_mul_const_real, avg_Wf hSL] at hb
    beta_reduce
    linarith

end Main

end ArithmeticRigidity.PartII.Eis.RedProof
