import ArithmeticRigidity.PartII.Eis.LemmaRTypeI

/-!
# Part II, Section 5 for `ℤ[ω]`: small denominators in the proof of Lemma R

Port of the second half of `PartII/LemmaRTypeI.lean` to the Eisenstein integers: the reduction
of `SmallTypeI` to the class sums, the complete sum, and the reduction of the class sums to sums
over cosets.
-/

open Finset

namespace ArithmeticRigidity.PartII.Eis.LemmaRTypeI

open ArithmeticRigidity ArithmeticRigidity.PartII
open ArithmeticRigidity.PartII.Eis.RedProof (dualTri u1 u2 ip_coord mem_dualTri_iff_coord
  mem_dualTri_iff two_div_mul)
open ArithmeticRigidity.PartII.LemmaRTypeI (e_int e_eq_one e_nat_mul orth1)
open ArithmeticRigidity.PartII.LemmaRProof (primesIn primorialBelow gMul FundamentalLemma J
  BesselDecay JTrivial J_norm_le MertensProduct gQ)

open _root_.Classical Eis.FibreSums Eis.LemmaRProof

noncomputable section

/-! ## Small denominators: the reduction of `SmallTypeI` to `ds:eq:classmain` and the complete sum -/

/-- The representative `r + s ω` of a residue class. -/
def xi (x : ℕ × ℕ) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * ω

/-- The point `r u₁ + s u₂` of the dual lattice: `⟨dxi (r, s)/p, u + vω⟩ = (ru + sv)/p`. -/
def dxi (x : ℕ × ℕ) : ℂ := (x.1 : ℂ) * u1 + (x.2 : ℂ) * u2

/-- `(2/√3) J(β, Y)`: the main term of a sum over `ℤ[ω]` (density `2/√3`). -/
def JE (β : ℂ) (Y : ℝ) : ℂ := ((2 / Real.sqrt 3 : ℝ) : ℂ) * J β Y

theorem norm_JE (β : ℂ) (Y : ℝ) : ‖JE β Y‖ = 2 / Real.sqrt 3 * ‖J β Y‖ := by
  unfold JE
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by have := sqrt3_pos; positivity)]

/-- `ds:eq:classmain`: for `ℓ ≤ (log Y)³`, a set `𝒬'` of split primes not dividing `ℓ`,
`|β| ≤ 3 Y^{-1/8}` and every class `ξ` modulo `ℓ`,
`∑_{0 < N(y) ≤ Y, y ≡ ξ (ℓ)} ϑ_{λ,𝒬'}(y) e(⟨β, y⟩)
= (2/√3) J(β, Y) ℓ⁻² ∑_d λ_d g(d) + O(Y^{391/400}/ℓ)`
(the paper's error term is `Δ(√Y + Y|β|)/ℓ + Δ²`). -/
def ClassMain : Prop :=
  ∃ C Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ lam : ℕ → ℝ, (∀ d, |lam d| ≤ 1) →
    (∀ d : ℕ, Y ^ (1 / 10 : ℝ) ≤ d → lam d = 0) →
    ∀ Q' : Finset ℕ, (∀ p ∈ Q', IsSplit p) → ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ Real.log Y ^ 3 →
    (∀ p ∈ Q', ¬ p ∣ ℓ) → ∀ β : ℂ, ‖β‖ ≤ 3 * Y ^ (-(1 / 8 : ℝ)) →
    ∀ x ∈ Finset.range ℓ ×ˢ Finset.range ℓ,
      ‖∑ y ∈ (ballFin Y).filter (fun y => cls ℓ y = x), ((theta lam Q' y : ℝ) : ℂ) * e (ip β y)
          - JE β Y / (ℓ : ℂ) ^ 2
            * ((∑ d ∈ (∏ p ∈ Q', p).divisors, lam d * gMul (gQ Q') d : ℝ) : ℂ)‖
        ≤ C * Y ^ (391 / 400 : ℝ) / ℓ

/-- The complete sum: `|c_𝓡(a/q)| ≤ ℓ² V_{𝒬₁} N(q)^{-1/2}`, `ℓ = N(q)`, for `a, q` coprime and a
set `𝒬₁` of split primes dividing `ℓ`; `𝓡` is the set of classes `ξ` modulo `ℓ` with
`ρ_{𝒬₁}(ξ) = 1`, so that `|𝓡| = ℓ² V_{𝒬₁}`. -/
def CompleteSum : Prop :=
  ∀ (a q : ℂ) (Q₁ : Finset ℕ), a ∈ dualTri → q ∈ triLattice → q ≠ 0 → EisCoprime a q →
    (∀ p ∈ Q₁, IsSplit p ∧ p ∣ natNorm q) →
    ‖∑ x ∈ Finset.range (natNorm q) ×ˢ Finset.range (natNorm q),
        ((rho Q₁ (xi x) : ℝ) : ℂ) * e (ip (a / q) (xi x))‖
      ≤ (natNorm q : ℝ) ^ 2 * VQ Q₁ * (N q) ^ (-(1 / 2 : ℝ))

theorem natNorm_xi (x : ℕ × ℕ) :
    (natNorm (xi x) : ℤ) = (x.1 : ℤ) ^ 2 - (x.1 : ℤ) * x.2 + (x.2 : ℤ) ^ 2 := by
  have h := natNorm_tri (x.1 : ℤ) (x.2 : ℤ)
  simpa [xi] using h

theorem xi_cls {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (u v : ℤ) :
    xi (cls ℓ ((u : ℂ) + v * ω))
      = ((u % (ℓ : ℤ) : ℤ) : ℂ) + ((v % (ℓ : ℤ) : ℤ) : ℂ) * ω := by
  have hd0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  have hcls : cls ℓ ((u : ℂ) + v * ω) = ((u % (ℓ : ℤ)).toNat, (v % (ℓ : ℤ)).toNat) :=
    cls_tri ℓ u v
  rw [hcls]
  unfold xi
  have h1 : (((u % (ℓ : ℤ)).toNat : ℕ) : ℤ) = u % ℓ := Int.toNat_of_nonneg (Int.emod_nonneg u hd0)
  have h2 : (((v % (ℓ : ℤ)).toNat : ℕ) : ℤ) = v % ℓ := Int.toNat_of_nonneg (Int.emod_nonneg v hd0)
  have h1' : (((u % (ℓ : ℤ)).toNat : ℕ) : ℂ) = ((u % (ℓ : ℤ) : ℤ) : ℂ) := by
    rw [← h1]; norm_cast
  have h2' : (((v % (ℓ : ℤ)).toNat : ℕ) : ℂ) = ((v % (ℓ : ℤ) : ℤ) : ℂ) := by
    rw [← h2]; norm_cast
  simp only [h1', h2']

theorem dvd_natNorm_cls {p ℓ : ℕ} (hp : p ∣ ℓ) (hℓ : 1 ≤ ℓ) {y : ℂ} (hy : y ∈ triLattice) :
    p ∣ natNorm y ↔ p ∣ natNorm (xi (cls ℓ y)) := by
  obtain ⟨u, v, rfl⟩ := hy
  rw [xi_cls hℓ, ← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast (m := p), natNorm_tri,
    natNorm_tri]
  have hmod : (u % (ℓ : ℤ)) ^ 2 - (u % (ℓ : ℤ)) * (v % (ℓ : ℤ)) + (v % (ℓ : ℤ)) ^ 2
      ≡ u ^ 2 - u * v + v ^ 2 [ZMOD (p : ℤ)] :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hp)
      ((((Int.mod_modEq u ℓ).pow 2).sub ((Int.mod_modEq u ℓ).mul (Int.mod_modEq v ℓ))).add
        ((Int.mod_modEq v ℓ).pow 2))
  rw [← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
  exact ⟨fun h => hmod.trans h, fun h => hmod.symm.trans h⟩

theorem e_cls {a q : ℂ} (ha : a ∈ dualTri) (hq : q ∈ triLattice) (hq0 : q ≠ 0)
    {y : ℂ} (hy : y ∈ triLattice) (hℓ : 1 ≤ natNorm q) :
    e (ip (a / q) y) = e (ip (a / q) (xi (cls (natNorm q) y))) := by
  obtain ⟨u, v, rfl⟩ := hy
  rw [xi_cls hℓ]
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t = ((u / (natNorm q : ℤ) : ℤ) : ℂ)
      + ((v / (natNorm q : ℤ) : ℤ) : ℂ) * ω := ⟨_, rfl⟩
  have htl : t ∈ triLattice := ⟨_, _, ht⟩
  have hdecomp : (u : ℂ) + v * ω
      = (((u % (natNorm q : ℤ) : ℤ) : ℂ) + ((v % (natNorm q : ℤ) : ℤ) : ℂ) * ω)
        + ((natNorm q : ℤ) : ℂ) * t := by
    have hu := Int.emod_add_mul_ediv u (natNorm q : ℤ)
    have hv := Int.emod_add_mul_ediv v (natNorm q : ℤ)
    have hu' : (u : ℂ) = ((u % (natNorm q : ℤ) : ℤ) : ℂ)
        + ((natNorm q : ℤ) : ℂ) * ((u / (natNorm q : ℤ) : ℤ) : ℂ) := by exact_mod_cast hu.symm
    have hv' : (v : ℂ) = ((v % (natNorm q : ℤ) : ℤ) : ℂ)
        + ((natNorm q : ℤ) : ℂ) * ((v / (natNorm q : ℤ) : ℤ) : ℂ) := by exact_mod_cast hv.symm
    rw [ht]
    conv_lhs => rw [hu', hv']
    ring
  have hd : a * (starRingEnd ℂ) q * (starRingEnd ℂ) t ∈ dualTri := by
    have := mul_mem_dualTri (gauss_mul (gauss_conj hq) (gauss_conj htl)) ha
    have e0 : a * (starRingEnd ℂ) q * (starRingEnd ℂ) t
        = (starRingEnd ℂ) q * (starRingEnd ℂ) t * a := by ring
    rwa [e0]
  obtain ⟨m, hm⟩ := mem_dualTri_iff.mp hd 1 ⟨1, 0, by simp⟩
  have hint : ip (a / q) (((natNorm q : ℤ) : ℂ) * t) = (m : ℝ) := by
    rw [← hm]
    unfold ip
    have e1 : a / q * (starRingEnd ℂ) (((natNorm q : ℤ) : ℂ) * t)
        = a * (starRingEnd ℂ) q * (starRingEnd ℂ) t := by
      rw [natNorm_cast_eq hq, map_mul, map_mul, Complex.conj_conj]
      field_simp
    rw [e1]
    simp
  rw [hdecomp, RedProof.ip_add_right, hint, e_add, e_int, mul_one]

theorem rho_cls {Q₁ : Finset ℕ} {ℓ : ℕ} (hQ₁ : ∀ p ∈ Q₁, p ∣ ℓ) (hℓ : 1 ≤ ℓ) {y : ℂ}
    (hy : y ∈ triLattice) : rho Q₁ y = rho Q₁ (xi (cls ℓ y)) := by
  unfold rho
  refine if_congr ⟨fun h p hp hd => h p hp ((dvd_natNorm_cls (hQ₁ p hp) hℓ hy).mpr hd),
    fun h p hp hd => h p hp ((dvd_natNorm_cls (hQ₁ p hp) hℓ hy).mp hd)⟩ rfl rfl

theorem rho_abs_le (Q : Finset ℕ) (y : ℂ) : |rho Q y| ≤ 1 := by
  unfold rho; split_ifs <;> simp

set_option maxHeartbeats 1000000 in
/-- `SmallTypeI` from `ds:eq:classmain` and the bound for the complete sum (`ds:eq:classes`,
`ds:eq:smallq`). -/
theorem smallTypeI_of (hCM : ClassMain) (hCS : CompleteSum) : SmallTypeI := by
  obtain ⟨C, Y₀, hCM⟩ := hCM
  refine ⟨|C| * 1200 ^ 3, max Y₀ 6561, fun Y hY lam hlam hsupp Q hQ φ a q hap hq => ?_⟩
  have hY0 : Y₀ ≤ Y := le_trans (le_max_left _ _) hY
  have hY256 : 6561 ≤ Y := le_trans (le_max_right _ _) hY
  have hYpos : 0 < Y := by linarith
  obtain ⟨hal, hql, hq0, hcop, hqL, hβ⟩ := hap
  have hNq1 : 1 ≤ N q := gauss_one_le_N hql hq0
  have hℓN : (natNorm q : ℝ) = N q := natNorm_eq hql
  have hℓ1 : 1 ≤ natNorm q := by
    have : (1 : ℝ) ≤ (natNorm q : ℝ) := by rw [hℓN]; exact hNq1
    exact_mod_cast this
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = natNorm q := ⟨_, rfl⟩
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : Finset ℕ, Q₁ = Q.filter fun p => p ∣ natNorm q := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q' : Finset ℕ, Q' = Q.filter fun p => ¬ p ∣ natNorm q := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β : ℂ, β = φ - a / q := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ∑ d ∈ (∏ p ∈ Q', p).divisors, lam d * gMul (gQ Q') d := ⟨_, rfl⟩
  rw [← hQ₁, ← hQ', ← hβdef, ← hG]
  rw [← hℓ] at hℓ1 hℓN
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hQ₁s : ∀ p ∈ Q₁, IsSplit p ∧ p ∣ natNorm q := by
    intro p hp
    rw [hQ₁] at hp
    exact ⟨hQ p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hQ₁d : ∀ p ∈ Q₁, p ∣ ℓ := fun p hp => by rw [hℓ]; exact (hQ₁s p hp).2
  have hQ's : ∀ p ∈ Q', IsSplit p := by
    intro p hp
    rw [hQ'] at hp
    exact hQ p (Finset.mem_filter.mp hp).1
  have hQ'd : ∀ p ∈ Q', ¬ p ∣ ℓ := by
    intro p hp
    rw [hQ'] at hp
    rw [hℓ]
    exact (Finset.mem_filter.mp hp).2
  -- `β` is small
  have hβs : ‖β‖ ≤ 3 * Y ^ (-(1 / 8 : ℝ)) := by
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Y ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
    have hX0 : 0 < X := hX ▸ Real.rpow_pos_of_pos hYpos _
    have hX8 : X ^ 8 = Y := by
      rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; norm_num
    have hX2 : 3 ≤ X := by
      by_contra hc
      push Not at hc
      have : X ^ 8 < 3 ^ 8 := pow_lt_pow_left₀ hc hX0.le (by norm_num)
      norm_num at this
      linarith
    have hL : X - 1 < (Lpar Y : ℝ) := by
      unfold Lpar; rw [← hX]
      have := Nat.lt_floor_add_one X
      linarith
    have hLpos : 0 < (Lpar Y : ℝ) := by linarith
    have hq1 : 1 ≤ ‖q‖ := by
      rw [N_eq] at hNq1
      nlinarith [norm_nonneg q]
    rw [Real.rpow_neg hYpos.le, ← hX, hβdef]
    calc ‖φ - a / q‖ ≤ 2 / ((Lpar Y : ℝ) * ‖q‖) := hβ
      _ ≤ 2 / (2 * X / 3) := by
          refine div_le_div₀ (by norm_num) le_rfl (by positivity) ?_
          nlinarith
      _ = 3 * X⁻¹ := by field_simp
  -- the pointwise identity
  have hpt : ∀ y ∈ ballFin Y, ((rho Q₁ y * theta lam Q' y : ℝ) : ℂ) * e (ip φ y)
      = (((rho Q₁ (xi (cls ℓ y)) : ℝ) : ℂ) * e (ip (a / q) (xi (cls ℓ y))))
        * (((theta lam Q' y : ℝ) : ℂ) * e (ip β y)) := by
    intro y hy
    have hyl : y ∈ triLattice := (mem_ballFin.mp hy).1
    have h1 : rho Q₁ y = rho Q₁ (xi (cls ℓ y)) := rho_cls hQ₁d hℓ1 hyl
    have h2 : e (ip φ y) = e (ip (a / q) (xi (cls ℓ y))) * e (ip β y) := by
      have e1 : ip φ y = ip (a / q) y + ip β y := by
        rw [hβdef]; unfold ip
        rw [← Complex.add_re, ← add_mul]; congr 2; ring
      rw [e1, e_add, hℓ, ← e_cls hal hql hq0 hyl (hℓ ▸ hℓ1)]
    rw [h2, ← h1]
    push_cast
    ring
  obtain ⟨w, hw⟩ : ∃ w : ℕ × ℕ → ℂ, w = fun x =>
      ((rho Q₁ (xi x) : ℝ) : ℂ) * e (ip (a / q) (xi x)) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℂ, M = JE β Y / (ℓ : ℂ) ^ 2 * ((G : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨Sx, hSx⟩ : ∃ Sx : ℕ × ℕ → ℂ, Sx = fun x =>
      ∑ y ∈ (ballFin Y).filter (fun y => cls ℓ y = x),
        ((theta lam Q' y : ℝ) : ℂ) * e (ip β y) := ⟨_, rfl⟩
  have hsum : ∑ y ∈ ballFin Y, ((rho Q₁ y * theta lam Q' y : ℝ) : ℂ) * e (ip φ y)
      = M * ∑ x ∈ Finset.range ℓ ×ˢ Finset.range ℓ, w x
        + ∑ x ∈ Finset.range ℓ ×ˢ Finset.range ℓ, w x * (Sx x - M) := by
    rw [Finset.sum_congr rfl hpt,
      ← Finset.sum_fiberwise_of_maps_to (g := fun y => cls ℓ y) (fun y _ => cls_mem hℓ1 y),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 : ∑ y ∈ (ballFin Y).filter (fun y => cls ℓ y = x),
        (((rho Q₁ (xi (cls ℓ y)) : ℝ) : ℂ) * e (ip (a / q) (xi (cls ℓ y))))
          * (((theta lam Q' y : ℝ) : ℂ) * e (ip β y)) = w x * Sx x := by
      rw [hw, hSx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [(Finset.mem_filter.mp hy).2]
    rw [e1]; ring
  have hwn : ∀ x, ‖w x‖ ≤ 1 := by
    intro x
    rw [hw]
    simp only [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact rho_abs_le _ _
  have hE : ∀ x ∈ Finset.range ℓ ×ˢ Finset.range ℓ, ‖w x * (Sx x - M)‖
      ≤ C * Y ^ (391 / 400 : ℝ) / ℓ := by
    intro x hx
    have h := hCM Y hY0 lam hlam hsupp Q' hQ's ℓ hℓ1 (by rw [hℓN]; exact hq) hQ'd β hβs x hx
    rw [← hG, ← hM] at h
    rw [norm_mul, hSx]
    calc ‖w x‖ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hwn x) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h
  have hc := hCS a q Q₁ hal hql hq0 hcop hQ₁s
  rw [← hℓ] at hc
  have hc' : ‖∑ x ∈ Finset.range ℓ ×ˢ Finset.range ℓ, w x‖
      ≤ (ℓ : ℝ) ^ 2 * VQ Q₁ * (N q) ^ (-(1 / 2 : ℝ)) := by rw [hw]; exact hc
  have hMn : ‖M‖ = 2 / Real.sqrt 3 * ‖J β Y‖ / (ℓ : ℝ) ^ 2 * |G| := by
    rw [hM, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, norm_JE]
  have hlogY : Real.log Y ^ 3 ≤ 1200 ^ 3 * Y ^ (1 / 400 : ℝ) := by
    have h1 := Real.log_le_rpow_div hYpos.le (show (0 : ℝ) < 1 / 1200 by norm_num)
    have h0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
    have h2 : Real.log Y ≤ 1200 * Y ^ (1 / 1200 : ℝ) := by
      calc Real.log Y ≤ Y ^ (1 / 1200 : ℝ) / (1 / 1200) := h1
        _ = 1200 * Y ^ (1 / 1200 : ℝ) := by ring
    have h3 := pow_le_pow_left₀ h0 h2 3
    have e3 : (1200 * Y ^ (1 / 1200 : ℝ)) ^ 3 = 1200 ^ 3 * Y ^ (1 / 400 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (Y ^ (1 / 1200 : ℝ)), ← Real.rpow_mul hYpos.le]
      norm_num
    rw [e3] at h3
    exact h3
  have hC0 : C ≤ |C| := le_abs_self C
  have hY39 : 0 ≤ Y ^ (391 / 400 : ℝ) := Real.rpow_nonneg hYpos.le _
  have herr : ((Finset.range ℓ ×ˢ Finset.range ℓ).card : ℝ) * (C * Y ^ (391 / 400 : ℝ) / ℓ)
      ≤ |C| * 1200 ^ 3 * Y ^ (49 / 50 : ℝ) := by
    have hcard : ((Finset.range ℓ ×ˢ Finset.range ℓ).card : ℝ) = (ℓ : ℝ) * ℓ := by
      rw [Finset.card_product, Finset.card_range]; push_cast; ring
    have e1 : (ℓ : ℝ) * ℓ * (C * Y ^ (391 / 400 : ℝ) / ℓ) = ℓ * (C * Y ^ (391 / 400 : ℝ)) := by
      field_simp
    have hℓle : (ℓ : ℝ) ≤ 1200 ^ 3 * Y ^ (1 / 400 : ℝ) := by
      rw [hℓN]; exact hq.trans hlogY
    have e2 : Y ^ (1 / 400 : ℝ) * Y ^ (391 / 400 : ℝ) = Y ^ (49 / 50 : ℝ) := by
      rw [← Real.rpow_add hYpos]; norm_num
    rw [hcard, e1]
    calc (ℓ : ℝ) * (C * Y ^ (391 / 400 : ℝ)) ≤ (ℓ : ℝ) * (|C| * Y ^ (391 / 400 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC0 hY39) hℓpos.le
      _ ≤ (1200 ^ 3 * Y ^ (1 / 400 : ℝ)) * (|C| * Y ^ (391 / 400 : ℝ)) :=
          mul_le_mul_of_nonneg_right hℓle (by positivity)
      _ = |C| * 1200 ^ 3 * (Y ^ (1 / 400 : ℝ) * Y ^ (391 / 400 : ℝ)) := by ring
      _ = |C| * 1200 ^ 3 * Y ^ (49 / 50 : ℝ) := by rw [e2]
  have hmain : ‖M‖ * ((ℓ : ℝ) ^ 2 * VQ Q₁ * (N q) ^ (-(1 / 2 : ℝ)))
      = 2 / Real.sqrt 3 * (VQ Q₁ * (N q) ^ (-(1 / 2 : ℝ)) * ‖J β Y‖ * |G|) := by
    rw [hMn]; field_simp
  rw [hsum]
  calc ‖M * ∑ x ∈ Finset.range ℓ ×ˢ Finset.range ℓ, w x
        + ∑ x ∈ Finset.range ℓ ×ˢ Finset.range ℓ, w x * (Sx x - M)‖
      ≤ ‖M‖ * ‖∑ x ∈ Finset.range ℓ ×ˢ Finset.range ℓ, w x‖
        + ∑ x ∈ Finset.range ℓ ×ˢ Finset.range ℓ, ‖w x * (Sx x - M)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_le _ _))
        rw [norm_mul]
    _ ≤ ‖M‖ * ((ℓ : ℝ) ^ 2 * VQ Q₁ * (N q) ^ (-(1 / 2 : ℝ)))
        + ((Finset.range ℓ ×ˢ Finset.range ℓ).card : ℝ) * (C * Y ^ (391 / 400 : ℝ) / ℓ) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)) ?_
        have := Finset.sum_le_sum hE
        rwa [Finset.sum_const, nsmul_eq_mul] at this
    _ ≤ _ := by rw [hmain]; linarith

/-- Lemma R from the classical statements and the two remaining steps for small denominators;
the sums of type I for large denominators (`TypeIBound`) are proved. -/
theorem lemmaR_of_classical' (hF : FundamentalLemma) (hM : MertensProduct)
    (hM4 : HRProof.MertensOneModThree) (hSm : SmallTypeI) (hB : BesselDecay) : FibreSums.LemmaR :=
  lemmaR_of_classical hF hM hM4 typeIBound hSm hB

theorem lemmaR_of_classMain (hF : FundamentalLemma) (hM : MertensProduct)
    (hM4 : HRProof.MertensOneModThree) (hCM : ClassMain) (hCS : CompleteSum) (hB : BesselDecay) :
    FibreSums.LemmaR :=
  lemmaR_of_classical hF hM hM4 typeIBound (smallTypeI_of hCM hCS) hB

/-! ## The complete sum `c_𝓡(a/q)` -/

theorem xi_mem (x : ℕ × ℕ) : xi x ∈ triLattice := ⟨x.1, x.2, by simp [xi]⟩

theorem nat_mem (n : ℕ) : (n : ℂ) ∈ triLattice := ⟨n, 0, by simp⟩

theorem dxi_mem (x : ℕ × ℕ) : dxi x ∈ dualTri :=
  mem_dualTri_iff_coord.mpr ⟨x.1, x.2, by simp [dxi]⟩

theorem add_mem_dualTri {x y : ℂ} (hx : x ∈ dualTri) (hy : y ∈ dualTri) : x + y ∈ dualTri := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨z', hz', rfl⟩ := hy
  exact ⟨z + z', gauss_add hz hz', by ring⟩

theorem ip_xi (θ : ℂ) (x : ℕ × ℕ) : ip θ (xi x) = ip θ 1 * x.1 + ip θ ω * x.2 := by
  have h := ip_tri θ (x.1 : ℤ) (x.2 : ℤ)
  unfold xi
  simpa using h

/-- Coordinates in the basis `u₁, u₂` of the dual lattice. -/
theorem ip_one_coord (x y : ℝ) : ip ((x : ℂ) * u1 + y * u2) 1 = x := by
  have h := ip_coord x y 1 0
  simpa using h

theorem ip_omega_coord (x y : ℝ) : ip ((x : ℂ) * u1 + y * u2) ω = y := by
  have h := ip_coord x y 0 1
  simpa using h

theorem dual_coord_inj {x y x' y' : ℝ}
    (h : (x : ℂ) * u1 + y * u2 = (x' : ℂ) * u1 + y' * u2) : x = x' ∧ y = y' := by
  have h1 := congrArg (fun z => ip z 1) h
  have h2 := congrArg (fun z => ip z ω) h
  simp only [ip_one_coord, ip_omega_coord] at h1 h2
  exact ⟨h1, h2⟩

/-- Orthogonality on the box modulo `m`. -/
theorem box_sum_e {m : ℕ} (hm : 1 ≤ m) (s t : ℤ) (θ : ℂ)
    (hθ : (m : ℂ) * θ = (s : ℂ) * u1 + (t : ℂ) * u2) :
    ∑ x ∈ Finset.range m ×ˢ Finset.range m, e (ip θ (xi x))
      = (if (m : ℤ) ∣ s then (m : ℂ) else 0) * (if (m : ℤ) ∣ t then (m : ℂ) else 0) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm0c : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
  have hθ' : θ = (((s : ℝ) / m : ℝ) : ℂ) * u1 + (((t : ℝ) / m : ℝ) : ℂ) * u2 := by
    apply mul_left_cancel₀ hm0c
    rw [hθ]; push_cast; field_simp
  have hre : ip θ 1 = (s : ℝ) / m := by rw [hθ', ip_one_coord]
  have him : ip θ ω = (t : ℝ) / m := by rw [hθ', ip_omega_coord]
  rw [← orth1 hm s, ← orth1 hm t, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [ip_xi, hre, him, e_add]

/-- `c_Q(θ) = ∑_{ξ mod m} ρ_Q(ξ) e(⟨θ, ξ⟩)`. -/
def cQ (m : ℕ) (Q : Finset ℕ) (θ : ℂ) : ℂ :=
  ∑ x ∈ Finset.range m ×ˢ Finset.range m, ((rho Q (xi x) : ℝ) : ℂ) * e (ip θ (xi x))

/-- Reduction of a pair of integers modulo `p`. -/
def red (p : ℕ) (c1 c2 : ℤ) : ℕ × ℕ := ((c1 % (p : ℤ)).toNat, (c2 % (p : ℤ)).toNat)

theorem red_mem {p : ℕ} (hp : 1 ≤ p) (c1 c2 : ℤ) :
    red p c1 c2 ∈ Finset.range p ×ˢ Finset.range p := by
  have hd0 : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hdp : (0 : ℤ) < p := by exact_mod_cast hp
  have h1 := Int.emod_nonneg c1 hd0
  have h2 := Int.emod_lt_of_pos c1 hdp
  have h3 := Int.emod_nonneg c2 hd0
  have h4 := Int.emod_lt_of_pos c2 hdp
  simp only [red, Finset.mem_product, Finset.mem_range]
  omega

theorem ip_xi_div (κ : ℕ × ℕ) (p : ℕ) (u v : ℤ) :
    ip (dxi κ / (p : ℂ)) ((u : ℂ) + v * ω) = ((κ.1 : ℝ) * u + κ.2 * v) / p := by
  have e1 : dxi κ / (p : ℂ) = (((κ.1 : ℝ) / p : ℝ) : ℂ) * u1 + (((κ.2 : ℝ) / p : ℝ) : ℂ) * u2 := by
    unfold dxi; push_cast; ring
  rw [e1, ip_coord]; ring

theorem chi_red {p : ℕ} (hp : 1 ≤ p) (c1 c2 u v : ℤ) :
    e (ip (dxi (red p c1 c2) / (p : ℂ)) ((u : ℂ) + v * ω))
      = e (((c1 * u + c2 * v : ℤ) : ℝ) / p) := by
  have hd0 : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  rw [ip_xi_div]
  have h1 : (((c1 % (p : ℤ)).toNat : ℕ) : ℝ) = ((c1 % (p : ℤ) : ℤ) : ℝ) := by
    have := Int.toNat_of_nonneg (Int.emod_nonneg c1 hd0)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  have h2 : (((c2 % (p : ℤ)).toNat : ℕ) : ℝ) = ((c2 % (p : ℤ) : ℤ) : ℝ) := by
    have := Int.toNat_of_nonneg (Int.emod_nonneg c2 hd0)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  have g1 : ((c1 : ℤ) : ℝ) = ((c1 % (p : ℤ) : ℤ) : ℝ) + (p : ℝ) * ((c1 / (p : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv c1 p).symm
  have g2 : ((c2 : ℤ) : ℝ) = ((c2 % (p : ℤ) : ℤ) : ℝ) + (p : ℝ) * ((c2 / (p : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv c2 p).symm
  have e1 : (((c1 * u + c2 * v : ℤ) : ℝ)) / p
      = (((red p c1 c2).1 : ℝ) * u + (red p c1 c2).2 * v) / p
        + (((c1 / (p : ℤ)) * u + (c2 / (p : ℤ)) * v : ℤ) : ℝ) := by
    simp only [red, h1, h2]
    push_cast
    rw [g1, g2]
    field_simp
    ring
  rw [e1, e_add, e_int, mul_one]

theorem red_inj {p : ℕ} (hp : 1 ≤ p) {c1 c2 d1 d2 : ℤ} (h : red p c1 c2 = red p d1 d2) :
    c1 % (p : ℤ) = d1 % (p : ℤ) ∧ c2 % (p : ℤ) = d2 % (p : ℤ) := by
  have hd0 : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have h1 := Int.emod_nonneg c1 hd0
  have h2 := Int.emod_nonneg c2 hd0
  have h3 := Int.emod_nonneg d1 hd0
  have h4 := Int.emod_nonneg d2 hd0
  simp only [red, Prod.mk.injEq] at h
  omega

theorem toNat_emod_cast {p : ℕ} (hp : 1 ≤ p) (c : ℤ) :
    (((c % (p : ℤ)).toNat : ℕ) : ℂ) = (c : ℂ) - (p : ℂ) * ((c / (p : ℤ) : ℤ) : ℂ) := by
  have hd0 : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have h1 : (((c % (p : ℤ)).toNat : ℕ) : ℤ) = c % p := Int.toNat_of_nonneg (Int.emod_nonneg c hd0)
  have h2 : (((c % (p : ℤ)).toNat : ℕ) : ℤ) = c - p * (c / p) := by
    rw [h1]; have := Int.emod_add_mul_ediv c p; linarith
  exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) h2

/-- The number of `k < p` with `k (a, b) ≡ κ (mod p)`. -/
def lineCount (p : ℕ) (a b : ℤ) (κ : ℕ × ℕ) : ℕ :=
  ((Finset.range p).filter (fun k : ℕ => red p ((k : ℤ) * a) ((k : ℤ) * b) = κ)).card

theorem line_inj {p : ℕ} {a : ℤ} (hP : Prime (p : ℤ)) (hpa : ¬ (p : ℤ) ∣ a) {k k' : ℕ}
    (hk : k < p) (hk' : k' < p) (h : ((k : ℤ) * a) % (p : ℤ) = ((k' : ℤ) * a) % (p : ℤ)) :
    k = k' := by
  have h1 : (p : ℤ) ∣ (k : ℤ) * a - k' * a :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
  rw [← sub_mul] at h1
  have h2 := (hP.dvd_or_dvd h1).resolve_right hpa
  have h3 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; omega)
  omega

theorem lineCount_le_one {p : ℕ} {a : ℤ} (hP : Prime (p : ℤ)) (hpa : ¬ (p : ℤ) ∣ a) (hp : 1 ≤ p)
    (b : ℤ) (κ : ℕ × ℕ) : lineCount p a b κ ≤ 1 := by
  unfold lineCount
  rw [Finset.card_le_one]
  intro k hk k' hk'
  rw [Finset.mem_filter, Finset.mem_range] at hk hk'
  exact line_inj hP hpa hk.1 hk'.1 (red_inj hp (hk.2.trans hk'.2.symm)).1

theorem lineCount_zero {p : ℕ} {a : ℤ} (hP : Prime (p : ℤ)) (hpa : ¬ (p : ℤ) ∣ a) (hp : 1 ≤ p)
    (b : ℤ) : lineCount p a b (0, 0) = 1 := by
  refine le_antisymm (lineCount_le_one hP hpa hp b _) ?_
  unfold lineCount
  refine Finset.card_pos.mpr ⟨0, ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, by simp [red]⟩

theorem lineCount_pos {p : ℕ} {a b : ℤ} {κ : ℕ × ℕ} (h : lineCount p a b κ ≠ 0) :
    ∃ k : ℕ, k < p ∧ red p ((k : ℤ) * a) ((k : ℤ) * b) = κ := by
  unfold lineCount at h
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  rw [Finset.mem_filter, Finset.mem_range] at hk
  exact ⟨k, hk⟩

theorem line_sum {p : ℕ} (hp : 1 ≤ p) (a b : ℤ) (F : ℕ × ℕ → ℂ) :
    ∑ κ ∈ Finset.range p ×ˢ Finset.range p, (lineCount p a b κ : ℂ) * F κ
      = ∑ k ∈ Finset.range p, F (red p ((k : ℤ) * a) ((k : ℤ) * b)) := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun k : ℕ => red p ((k : ℤ) * a) ((k : ℤ) * b)) (fun k _ => red_mem hp _ _)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have h1 : ∀ k ∈ (Finset.range p).filter
      (fun k : ℕ => red p ((k : ℤ) * a) ((k : ℤ) * b) = κ),
      F (red p ((k : ℤ) * a) ((k : ℤ) * b)) = F κ := by
    intro k hk
    rw [(Finset.mem_filter.mp hk).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The frequencies on the line of `π = A + Bω`, `N(π) = p`, have denominator `π̄`:
if `κ ≡ k (B, -A) (mod p)` then `π̄ · (κ₁ u₁ + κ₂ u₂)/p ∈ 𝒪⋆`. -/
theorem line_mem {p : ℕ} (hp : 1 ≤ p) {A B : ℤ} (hAB : A ^ 2 - A * B + B ^ 2 = (p : ℤ))
    {κ : ℕ × ℕ} (h : lineCount p B (-A) κ ≠ 0) :
    (((A - B : ℤ) : ℂ) + ((-B : ℤ) : ℂ) * ω) * (dxi κ / (p : ℂ)) ∈ dualTri := by
  obtain ⟨k, -, hk⟩ := lineCount_pos h
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  obtain ⟨τ, hτ⟩ : ∃ τ : ℂ, τ = ((((k : ℤ) * B) / (p : ℤ) : ℤ) : ℂ) * u1
      + ((((k : ℤ) * (-A)) / (p : ℤ) : ℤ) : ℂ) * u2 := ⟨_, rfl⟩
  have hτl : τ ∈ dualTri := mem_dualTri_iff_coord.mpr ⟨_, _, hτ⟩
  have h2 := two_div_mul A B
  have hx : dxi κ = (k : ℂ) * (2 / (Real.sqrt 3 * Complex.I) * ((A : ℂ) + B * ω))
      - (p : ℂ) * τ := by
    rw [← hk, hτ, h2]
    unfold dxi red
    simp only [toNat_emod_cast hp]
    push_cast
    ring
  have hc : (((A - B : ℤ) : ℂ) + ((-B : ℤ) : ℂ) * ω) * ((A : ℂ) + B * ω) = (p : ℂ) := by
    have h1 := congrArg (fun z : ℤ => (z : ℂ)) hAB
    push_cast at h1 ⊢
    linear_combination h1 + (-(B : ℂ) ^ 2) * ω_sq
  have key : (((A - B : ℤ) : ℂ) + ((-B : ℤ) : ℂ) * ω) * (dxi κ / (p : ℂ))
      = 2 / (Real.sqrt 3 * Complex.I) * (k : ℂ)
        - (((A - B : ℤ) : ℂ) + ((-B : ℤ) : ℂ) * ω) * τ := by
    rw [hx, mul_div_assoc', div_eq_iff hp0]
    linear_combination ((k : ℂ) * (2 / (Real.sqrt 3 * Complex.I))) * hc
  rw [key]
  exact sub_mem_dualTri ⟨k, nat_mem k, rfl⟩ (mul_mem_dualTri ⟨_, _, rfl⟩ hτl)

theorem line_excl {p : ℕ} {a c c' : ℤ} (hP : Prime (p : ℤ)) (hpa : ¬ (p : ℤ) ∣ a)
    (hcc : ¬ (p : ℤ) ∣ c - c') (hp : 1 ≤ p) {κ : ℕ × ℕ} (hκ : κ ≠ (0, 0))
    (h1 : lineCount p a c κ ≠ 0) (h2 : lineCount p a c' κ ≠ 0) : False := by
  obtain ⟨k, hk, hkκ⟩ := lineCount_pos h1
  obtain ⟨k', hk', hkκ'⟩ := lineCount_pos h2
  obtain ⟨e1, e2⟩ := red_inj hp (hkκ.trans hkκ'.symm)
  have hkk := line_inj hP hpa hk hk' e1
  subst hkk
  have h3 : (p : ℤ) ∣ (k : ℤ) * c - (k : ℤ) * c' :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e2)
  have e3 : (k : ℤ) * c - (k : ℤ) * c' = (k : ℤ) * (c - c') := by ring
  rw [e3] at h3
  have h4 := (hP.dvd_or_dvd h3).resolve_right hcc
  have h5 := Int.eq_zero_of_abs_lt_dvd h4 (by rw [abs_lt]; omega)
  have h6 : k = 0 := by exact_mod_cast h5
  apply hκ
  rw [← hkκ, h6]
  simp [red]

theorem split_dvd_iff {p : ℕ} {a b : ℤ} (hP : Prime (p : ℤ)) (hab : a ^ 2 - a * b + b ^ 2 = p)
    (hpb : ¬ (p : ℤ) ∣ b) (u v : ℤ) :
    (p : ℤ) ∣ u ^ 2 - u * v + v ^ 2 ↔
      ((p : ℤ) ∣ b * u + (-a) * v ∨ (p : ℤ) ∣ b * u + (-(b - a)) * v) := by
  have hprod : (b * u + (-a) * v) * (b * u + (-(b - a)) * v)
      = b ^ 2 * (u ^ 2 - u * v + v ^ 2) - v ^ 2 * p := by
    rw [← hab]; ring
  constructor
  · intro h
    have h1 : (p : ℤ) ∣ (b * u + (-a) * v) * (b * u + (-(b - a)) * v) := by
      rw [hprod]; exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_left _ _)
    exact hP.dvd_or_dvd h1
  · intro h
    have h1 : (p : ℤ) ∣ (b * u + (-a) * v) * (b * u + (-(b - a)) * v) := by
      rcases h with h | h
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right h _
    have h2 : (p : ℤ) ∣ b ^ 2 * (u ^ 2 - u * v + v ^ 2) := by
      have e : b ^ 2 * (u ^ 2 - u * v + v ^ 2)
          = (b * u + (-a) * v) * (b * u + (-(b - a)) * v) + v ^ 2 * p := by rw [hprod]; ring
      rw [e]; exact dvd_add h1 (dvd_mul_left _ _)
    rcases hP.dvd_or_dvd h2 with h3 | h3
    · exact absurd (hP.dvd_of_dvd_pow h3) hpb
    · exact h3

theorem split_dvd_both {p : ℕ} {a b : ℤ} (hP : Prime (p : ℤ)) (hpb : ¬ (p : ℤ) ∣ b)
    (hp2ab : ¬ (p : ℤ) ∣ 2 * a - b) (u v : ℤ) :
    ((p : ℤ) ∣ b * u + (-a) * v ∧ (p : ℤ) ∣ b * u + (-(b - a)) * v) ↔
      ((p : ℤ) ∣ u ∧ (p : ℤ) ∣ v) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hd : (p : ℤ) ∣ (2 * a - b) * v := by
      have e : (2 * a - b) * v = (b * u + (-(b - a)) * v) - (b * u + (-a) * v) := by ring
      rw [e]; exact dvd_sub h2 h1
    have hv := (hP.dvd_or_dvd hd).resolve_left hp2ab
    have hs : (p : ℤ) ∣ b * u := by
      have e : b * u = (b * u + (-a) * v) + a * v := by ring
      rw [e]; exact dvd_add h1 (dvd_mul_of_dvd_right hv _)
    exact ⟨(hP.dvd_or_dvd hs).resolve_left hpb, hv⟩
  · rintro ⟨h1, h2⟩
    exact ⟨dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _),
      dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)⟩

set_option maxHeartbeats 2000000 in
/-- The Fourier expansion modulo `p` of `1 - 1_{p ∣ N(ξ)}`, for a split prime `p = ϖ ϖ̄`, with
the size of its coefficients: `(1 - 1/p)²` at `0`, at most `(1 - 1/p)²/√p` on the two lines
(where the frequency has denominator `ϖ` or `ϖ̄`), at most `(1 - 1/p)²/p` elsewhere. The
frequencies are the points `(κ₁ u₁ + κ₂ u₂)/p` of `p⁻¹𝒪⋆`. -/
theorem local_expand {p : ℕ} (hp : IsSplit p) : ∃ (w : ℕ × ℕ → ℝ) (Dp : ℕ × ℕ → ℂ),
    (∀ κ ∈ Finset.range p ×ˢ Finset.range p, Dp κ ∈ triLattice ∧ Dp κ ≠ 0 ∧
      Dp κ * (dxi κ / (p : ℂ)) ∈ dualTri ∧ |w κ| * ‖Dp κ‖ ≤ (1 - 1 / (p : ℝ)) ^ 2) ∧
    ∀ ξ ∈ triLattice, (((if p ∣ natNorm ξ then 0 else 1 : ℝ)) : ℂ)
      = ∑ κ ∈ Finset.range p ×ˢ Finset.range p, (w κ : ℂ) * e (ip (dxi κ / (p : ℂ)) ξ) := by
  obtain ⟨a, b, hab, hpa, hpb, hpab, hp3, hp2ab⟩ := split_rep hp
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.1
  have hab' : (b - a) ^ 2 - (b - a) * b + b ^ 2 = (p : ℤ) := by rw [← hab]; ring
  have hp5 := two_le_split hp
  have hcc : ¬ (p : ℤ) ∣ -a - -(b - a) := by
    intro h
    apply hp2ab
    have e : 2 * a - b = -(-a - -(b - a)) := by ring
    rw [e]; exact (dvd_neg).mpr h
  have hp1 : 1 ≤ p := by omega
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by
    have : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    linarith
  have hp0c : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have habR : (a : ℝ) ^ 2 - a * b + (b : ℝ) ^ 2 = (p : ℝ) := by exact_mod_cast hab
  have hnorm1 : ‖((a - b : ℤ) : ℂ) + ((-b : ℤ) : ℂ) * ω‖ ^ 2 = (p : ℝ) := by
    rw [← N_eq, N_tri]; push_cast; linear_combination habR
  have hnorm2 : ‖((b - a - b : ℤ) : ℂ) + ((-b : ℤ) : ℂ) * ω‖ ^ 2 = (p : ℝ) := by
    rw [← N_eq, N_tri]; push_cast; linear_combination habR
  have hnle : ∀ n : ℝ, 0 ≤ n → n ^ 2 = (p : ℝ) → n ≤ (p : ℝ) - 1 := by
    intro n hn hn2
    by_contra hc
    push Not at hc
    nlinarith
  refine ⟨fun κ => (if κ = (0, 0) then 1 else 0) - (lineCount p b (-a) κ : ℝ) / p
      - (lineCount p b (-(b - a)) κ : ℝ) / p + 1 / (p : ℝ) ^ 2,
    fun κ => if κ = (0, 0) then 1 else if lineCount p b (-a) κ ≠ 0 then
        ((a - b : ℤ) : ℂ) + ((-b : ℤ) : ℂ) * ω
      else if lineCount p b (-(b - a)) κ ≠ 0 then ((b - a - b : ℤ) : ℂ) + ((-b : ℤ) : ℂ) * ω
      else (p : ℂ),
    ?_, ?_⟩
  · intro κ _
    by_cases h0 : κ = (0, 0)
    · simp only [h0, if_true, lineCount_zero hP hpb hp1]
      refine ⟨⟨1, 0, by simp⟩, one_ne_zero, ?_, ?_⟩
      · have : dxi (0, 0) = 0 := by simp [dxi]
        rw [this, zero_div, mul_zero]; exact ⟨0, ⟨0, 0, by simp⟩, by simp⟩
      · rw [norm_one, mul_one]
        have e1 : (1 : ℝ) - ((1 : ℕ) : ℝ) / p - ((1 : ℕ) : ℝ) / p + 1 / (p : ℝ) ^ 2
            = (1 - 1 / (p : ℝ)) ^ 2 := by push_cast; field_simp; ring
        rw [e1, abs_of_nonneg (sq_nonneg _)]
    · by_cases h1 : lineCount p b (-a) κ ≠ 0
      · have hn1 : lineCount p b (-a) κ = 1 := by
          have := lineCount_le_one hP hpb hp1 (-a) κ; omega
        have hn2 : lineCount p b (-(b - a)) κ = 0 := by
          by_contra h2; exact line_excl hP hpb hcc hp1 h0 h1 h2
        simp only [h0, if_false, h1, if_true, hn1, hn2]
        have hD0 : ((a - b : ℤ) : ℂ) + ((-b : ℤ) : ℂ) * ω ≠ 0 := by
          intro h; rw [h, norm_zero] at hnorm1; nlinarith
        refine ⟨⟨_, _, rfl⟩, hD0, line_mem hp1 hab h1, ?_⟩
        have hn := hnle _ (norm_nonneg _) hnorm1
        have e1 : (0 : ℝ) - ((1 : ℕ) : ℝ) / p - ((0 : ℕ) : ℝ) / p + 1 / (p : ℝ) ^ 2
            = -(((p : ℝ) - 1) / (p : ℝ) ^ 2) := by push_cast; field_simp; ring
        rw [e1, abs_neg, abs_of_nonneg (by apply div_nonneg <;> nlinarith)]
        have e2 : (1 - 1 / (p : ℝ)) ^ 2 = ((p : ℝ) - 1) / (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by
          field_simp
        rw [e2]
        exact mul_le_mul_of_nonneg_left hn (by apply div_nonneg <;> nlinarith)
      · by_cases h2 : lineCount p b (-(b - a)) κ ≠ 0
        · have hn1 : lineCount p b (-a) κ = 0 := by omega
          have hn2 : lineCount p b (-(b - a)) κ = 1 := by
            have := lineCount_le_one hP hpb hp1 (-(b - a)) κ; omega
          simp only [h0, if_false, h1, h2, if_true, hn1, hn2]
          have hD0 : ((b - a - b : ℤ) : ℂ) + ((-b : ℤ) : ℂ) * ω ≠ 0 := by
            intro h; rw [h, norm_zero] at hnorm2; nlinarith
          refine ⟨⟨_, _, rfl⟩, hD0, line_mem hp1 hab' h2, ?_⟩
          have hn := hnle _ (norm_nonneg _) hnorm2
          have e1 : (0 : ℝ) - ((0 : ℕ) : ℝ) / p - ((1 : ℕ) : ℝ) / p + 1 / (p : ℝ) ^ 2
              = -(((p : ℝ) - 1) / (p : ℝ) ^ 2) := by push_cast; field_simp; ring
          rw [e1, abs_neg, abs_of_nonneg (by apply div_nonneg <;> nlinarith)]
          have e2 : (1 - 1 / (p : ℝ)) ^ 2 = ((p : ℝ) - 1) / (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by
            field_simp
          rw [e2]
          exact mul_le_mul_of_nonneg_left hn (by apply div_nonneg <;> nlinarith)
        · have hn1 : lineCount p b (-a) κ = 0 := by omega
          have hn2 : lineCount p b (-(b - a)) κ = 0 := by omega
          have hDv : (if κ = (0, 0) then (1 : ℂ) else if lineCount p b (-a) κ ≠ 0 then
              ((a - b : ℤ) : ℂ) + ((-b : ℤ) : ℂ) * ω else if lineCount p b (-(b - a)) κ ≠ 0 then
              ((b - a - b : ℤ) : ℂ) + ((-b : ℤ) : ℂ) * ω else (p : ℂ)) = (p : ℂ) := by
            rw [if_neg h0, if_neg h1, if_neg h2]
          simp only [hDv]
          simp only [h0, if_false, hn1, hn2]
          refine ⟨nat_mem p, hp0c, ?_, ?_⟩
          · have : (p : ℂ) * (dxi κ / (p : ℂ)) = dxi κ := by field_simp
            rw [this]; exact dxi_mem κ
          · have e1 : (0 : ℝ) - ((0 : ℕ) : ℝ) / p - ((0 : ℕ) : ℝ) / p + 1 / (p : ℝ) ^ 2
                = 1 / (p : ℝ) ^ 2 := by push_cast; ring
            rw [e1, abs_of_nonneg (by positivity), Complex.norm_natCast]
            have e2 : 1 / (p : ℝ) ^ 2 * (p : ℝ) = (p : ℝ) / (p : ℝ) ^ 2 := by ring
            have e3 : (1 - 1 / (p : ℝ)) ^ 2 = ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 := by field_simp
            rw [e2, e3]
            exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  · rintro ξ ⟨u, v, rfl⟩
    have hsplit : ∀ κ : ℕ × ℕ,
        ((((if κ = (0, 0) then 1 else 0) - (lineCount p b (-a) κ : ℝ) / p
          - (lineCount p b (-(b - a)) κ : ℝ) / p + 1 / (p : ℝ) ^ 2 : ℝ)) : ℂ)
          * e (ip (dxi κ / (p : ℂ)) ((u : ℂ) + v * ω))
        = (if κ = (0, 0) then e (ip (dxi κ / (p : ℂ)) ((u : ℂ) + v * ω)) else 0)
          - (1 / (p : ℂ)) * ((lineCount p b (-a) κ : ℂ)
              * e (ip (dxi κ / (p : ℂ)) ((u : ℂ) + v * ω)))
          - (1 / (p : ℂ)) * ((lineCount p b (-(b - a)) κ : ℂ)
              * e (ip (dxi κ / (p : ℂ)) ((u : ℂ) + v * ω)))
          + (1 / (p : ℂ) ^ 2) * e (ip (dxi κ / (p : ℂ)) ((u : ℂ) + v * ω)) := by
      intro κ
      generalize e (ip (dxi κ / (p : ℂ)) ((u : ℂ) + v * ω)) = E
      split_ifs <;> push_cast <;> ring
    have hA0 : ∑ κ ∈ Finset.range p ×ˢ Finset.range p,
        (if κ = (0, 0) then e (ip (dxi κ / (p : ℂ)) ((u : ℂ) + v * ω)) else 0) = 1 := by
      rw [Finset.sum_ite_eq', if_pos (by simp; omega)]
      have : dxi (0, 0) = 0 := by simp [dxi]
      rw [this, zero_div, ip_zero, e_zero]
    have hA1 : ∀ c' : ℤ, ∑ κ ∈ Finset.range p ×ˢ Finset.range p, (lineCount p b c' κ : ℂ)
          * e (ip (dxi κ / (p : ℂ)) ((u : ℂ) + v * ω))
        = if (p : ℤ) ∣ b * u + c' * v then (p : ℂ) else 0 := by
      intro c'
      rw [line_sum hp1 b c' (fun κ => e (ip (dxi κ / (p : ℂ)) ((u : ℂ) + v * ω))),
        ← orth1 hp1]
      refine Finset.sum_congr rfl fun k _ => ?_
      beta_reduce
      rw [chi_red hp1]
      congr 1
      push_cast
      ring
    have hA3 : ∑ κ ∈ Finset.range p ×ˢ Finset.range p,
          e (ip (dxi κ / (p : ℂ)) ((u : ℂ) + v * ω))
        = (if (p : ℤ) ∣ u then (p : ℂ) else 0) * (if (p : ℤ) ∣ v then (p : ℂ) else 0) := by
      rw [← orth1 hp1 u, ← orth1 hp1 v, Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
      rw [ip_xi_div, ← e_add]
      congr 1
      ring
    have hF3 : p ∣ natNorm ((u : ℂ) + v * ω) ↔ (p : ℤ) ∣ u ^ 2 - u * v + v ^ 2 := by
      rw [← natNorm_tri, Int.natCast_dvd_natCast]
    have hA := split_dvd_iff hP hab hpb u v
    have hB := split_dvd_both hP hpb hp2ab u v
    have hT : (if (p : ℤ) ∣ u then (p : ℂ) else 0) * (if (p : ℤ) ∣ v then (p : ℂ) else 0)
        = if ((p : ℤ) ∣ b * u + (-a) * v ∧ (p : ℤ) ∣ b * u + (-(b - a)) * v)
            then (p : ℂ) ^ 2 else 0 := by
      rw [if_congr hB rfl rfl]
      by_cases hu : (p : ℤ) ∣ u <;> by_cases hv : (p : ℤ) ∣ v <;> simp [hu, hv, sq]
    rw [Finset.sum_congr rfl (fun κ _ => hsplit κ), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hA0, hA1 (-a), hA1 (-(b - a)), hA3, hT, if_congr (hF3.trans hA) rfl rfl]
    by_cases hX : (p : ℤ) ∣ b * u + (-a) * v <;>
      by_cases hZ : (p : ℤ) ∣ b * u + (-(b - a)) * v <;>
      simp only [hX, hZ, true_or, or_true, or_self, true_and, and_true, and_self, false_and,
        and_false, if_true, if_false, false_or, or_false] <;>
      simp [hp0c]

theorem rho_insert {p : ℕ} {Q : Finset ℕ} (y : ℂ) :
    rho (insert p Q) y = rho Q y * (if p ∣ natNorm y then 0 else 1) := by
  unfold rho
  simp only [Finset.forall_mem_insert]
  by_cases h1 : p ∣ natNorm y <;> by_cases h2 : ∀ q ∈ Q, ¬ q ∣ natNorm y <;> simp [h1, h2]

theorem ip_add_left (θ θ' z : ℂ) : ip (θ + θ') z = ip θ z + ip θ' z := by
  unfold ip; rw [add_mul, Complex.add_re]

theorem box_uniq {p P : ℕ} (hcop : Nat.Coprime P p) {θ : ℂ} {κ κ' : ℕ × ℕ}
    (hκ : κ ∈ Finset.range p ×ˢ Finset.range p) (hκ' : κ' ∈ Finset.range p ×ˢ Finset.range p)
    (h1 : (P : ℂ) * (θ + dxi κ / (p : ℂ)) ∈ dualTri)
    (h2 : (P : ℂ) * (θ + dxi κ' / (p : ℂ)) ∈ dualTri) (hp : 1 ≤ p) : κ' = κ := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  obtain ⟨s, t, hst⟩ := mem_dualTri_iff_coord.mp (sub_mem_dualTri h2 h1)
  have h3 : (((P : ℝ) * ((κ'.1 : ℝ) - κ.1) : ℝ) : ℂ) * u1
        + (((P : ℝ) * ((κ'.2 : ℝ) - κ.2) : ℝ) : ℂ) * u2
      = (((p : ℝ) * s : ℝ) : ℂ) * u1 + (((p : ℝ) * t : ℝ) : ℂ) * u2 := by
    have h4 : (P : ℂ) * (dxi κ' - dxi κ) = (p : ℂ) * ((s : ℂ) * u1 + t * u2) := by
      rw [← hst]; field_simp; ring
    unfold dxi at h4
    push_cast
    linear_combination h4
  obtain ⟨hre, him⟩ := dual_coord_inj h3
  have hre' : (P : ℤ) * ((κ'.1 : ℤ) - κ.1) = p * s := by exact_mod_cast hre
  have him' : (P : ℤ) * ((κ'.2 : ℤ) - κ.2) = p * t := by exact_mod_cast him
  have hco : IsCoprime (p : ℤ) (P : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  have d1 : (p : ℤ) ∣ (κ'.1 : ℤ) - κ.1 := hco.dvd_of_dvd_mul_left ⟨s, hre'⟩
  have d2 : (p : ℤ) ∣ (κ'.2 : ℤ) - κ.2 := hco.dvd_of_dvd_mul_left ⟨t, him'⟩
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hκ hκ'
  have z1 := Int.eq_zero_of_abs_lt_dvd d1 (by rw [abs_lt]; omega)
  have z2 := Int.eq_zero_of_abs_lt_dvd d2 (by rw [abs_lt]; omega)
  exact Prod.ext (by omega) (by omega)

set_option maxHeartbeats 2000000 in
/-- If `c_Q(θ) ≠ 0` then `P_Q θ ∈ 𝒪⋆`, and there is `D ∈ ℤ[ω]` with `D θ ∈ 𝒪⋆` and
`|c_Q(θ)| |D| ≤ m² V_Q`. Induction on `Q`, one prime at a time, by the local Fourier expansion:
of the `p²` frequencies `θ + κ/p` at most one contributes. -/
theorem cQ_claim {m : ℕ} (hm : 1 ≤ m) : ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p ∧ p ∣ m) →
    ∀ θ : ℂ, (m : ℂ) * θ ∈ dualTri → cQ m Q θ ≠ 0 →
      ((∏ p ∈ Q, p : ℕ) : ℂ) * θ ∈ dualTri ∧
      ∃ D ∈ triLattice, D ≠ 0 ∧ D * θ ∈ dualTri ∧
        ‖cQ m Q θ‖ * ‖D‖ ≤ (m : ℝ) ^ 2 * VQ Q := by
  intro Q
  induction Q using Finset.induction_on with
  | empty =>
    intro _ θ hθ hne
    obtain ⟨s, t, hst⟩ := mem_dualTri_iff_coord.mp hθ
    have hc : cQ m ∅ θ = ∑ x ∈ Finset.range m ×ˢ Finset.range m, e (ip θ (xi x)) := by
      unfold cQ
      refine Finset.sum_congr rfl fun x _ => ?_
      have h1 : rho ∅ (xi x) = 1 := by simp [rho]
      rw [h1]; simp
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hne' := hne
    rw [hc, box_sum_e hm s t θ hst] at hne'
    have hs : (m : ℤ) ∣ s := by
      by_contra h; rw [if_neg h, zero_mul] at hne'; exact hne' rfl
    have ht : (m : ℤ) ∣ t := by
      by_contra h; rw [if_neg h, mul_zero] at hne'; exact hne' rfl
    have hθl : θ ∈ dualTri := by
      obtain ⟨s', rfl⟩ := hs
      obtain ⟨t', rfl⟩ := ht
      refine mem_dualTri_iff_coord.mpr ⟨s', t', ?_⟩
      apply mul_left_cancel₀ hm0
      rw [hst]; push_cast; ring
    refine ⟨by simpa using hθl, 1, ⟨1, 0, by simp⟩, one_ne_zero, by simpa using hθl, ?_⟩
    rw [norm_one, mul_one, hc]
    have hV : VQ ∅ = 1 := by simp [VQ]
    rw [hV, mul_one]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_e, Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul,
      mul_one]
    push_cast
    nlinarith
  | insert p Q hpS ih =>
    intro hQ θ hθ hne
    obtain ⟨hp, hpm⟩ := hQ p (Finset.mem_insert_self p Q)
    have hQ' : ∀ q ∈ Q, IsSplit q ∧ q ∣ m := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    have hp1 : 1 ≤ p := hp.1.pos
    have hp0c : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    obtain ⟨w, Dp, hw, hexp⟩ := local_expand hp
    have hcop : Nat.Coprime (∏ q ∈ Q, q) p :=
      Nat.Coprime.prod_left fun q hq =>
        (Nat.coprime_primes (hQ' q hq).1.1 hp.1).mpr (fun h => hpS (h ▸ hq))
    have hrec : cQ m (insert p Q) θ = ∑ κ ∈ Finset.range p ×ˢ Finset.range p,
        (w κ : ℂ) * cQ m Q (θ + dxi κ / (p : ℂ)) := by
      unfold cQ
      have h1 : ∀ x ∈ Finset.range m ×ˢ Finset.range m,
          ((rho (insert p Q) (xi x) : ℝ) : ℂ) * e (ip θ (xi x))
          = ∑ κ ∈ Finset.range p ×ˢ Finset.range p, (w κ : ℂ) *
              (((rho Q (xi x) : ℝ) : ℂ) * e (ip (θ + dxi κ / (p : ℂ)) (xi x))) := by
        intro x _
        rw [rho_insert, Complex.ofReal_mul, hexp (xi x) (xi_mem x), mul_assoc, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [ip_add_left, e_add]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [Finset.mul_sum]
    have hmθ' : ∀ κ' : ℕ × ℕ, (m : ℂ) * (θ + dxi κ' / (p : ℂ)) ∈ dualTri := by
      intro κ'
      obtain ⟨m', rfl⟩ := hpm
      have e1 : ((p * m' : ℕ) : ℂ) * (θ + dxi κ' / (p : ℂ))
          = ((p * m' : ℕ) : ℂ) * θ + (m' : ℂ) * dxi κ' := by
        push_cast; field_simp
      rw [e1]
      exact add_mem_dualTri hθ (mul_mem_dualTri (nat_mem m') (dxi_mem κ'))
    rw [hrec] at hne
    obtain ⟨κ, hκ, hκne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hcne : cQ m Q (θ + dxi κ / (p : ℂ)) ≠ 0 := right_ne_zero_of_mul hκne
    obtain ⟨hP, D', hD'l, hD'0, hD'θ, hbd⟩ := ih hQ' _ (hmθ' κ) hcne
    have huniq : ∀ κ' ∈ Finset.range p ×ˢ Finset.range p, κ' ≠ κ →
        (w κ' : ℂ) * cQ m Q (θ + dxi κ' / (p : ℂ)) = 0 := by
      intro κ' hκ' hne'
      by_contra h0
      obtain ⟨hP', -⟩ := ih hQ' _ (hmθ' κ') (right_ne_zero_of_mul h0)
      exact hne' (box_uniq hcop hκ hκ' hP hP' hp1)
    rw [hrec, Finset.sum_eq_single κ huniq (fun h => absurd hκ h)]
    obtain ⟨hDl, hD0, hDx, hwb⟩ := hw κ hκ
    refine ⟨?_, D' * Dp κ, gauss_mul hD'l hDl, mul_ne_zero hD'0 hD0, ?_, ?_⟩
    · rw [Finset.prod_insert hpS]
      have e1 : ((p * ∏ q ∈ Q, q : ℕ) : ℂ) * θ
          = (p : ℂ) * (((∏ q ∈ Q, q : ℕ) : ℂ) * (θ + dxi κ / (p : ℂ)))
            - ((∏ q ∈ Q, q : ℕ) : ℂ) * dxi κ := by
        push_cast; field_simp; ring
      rw [e1]
      exact sub_mem_dualTri (mul_mem_dualTri (nat_mem p) hP)
        (mul_mem_dualTri (nat_mem _) (dxi_mem κ))
    · have e1 : D' * Dp κ * θ
          = Dp κ * (D' * (θ + dxi κ / (p : ℂ))) - D' * (Dp κ * (dxi κ / (p : ℂ))) := by ring
      rw [e1]
      exact sub_mem_dualTri (mul_mem_dualTri hDl hD'θ) (mul_mem_dualTri hD'l hDx)
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hV : VQ (insert p Q) = (1 - 1 / (p : ℝ)) ^ 2 * VQ Q := by
        unfold VQ; rw [Finset.prod_insert hpS]
      rw [hV]
      calc |w κ| * ‖cQ m Q (θ + dxi κ / (p : ℂ))‖ * (‖D'‖ * ‖Dp κ‖)
          = (|w κ| * ‖Dp κ‖) * (‖cQ m Q (θ + dxi κ / (p : ℂ))‖ * ‖D'‖) := by ring
        _ ≤ (1 - 1 / (p : ℝ)) ^ 2 * ((m : ℝ) ^ 2 * VQ Q) :=
            mul_le_mul hwb hbd (by positivity) (by positivity)
        _ = _ := by ring

/-- **The complete sum** (`CompleteSum`), proved: `|c_𝓡(a/q)| ≤ ℓ² V_{𝒬₁} N(q)^{-1/2}`. -/
theorem completeSum : CompleteSum := by
  intro a q Q₁ hal hql hq0 hcop hQ₁
  have hNq1 : 1 ≤ N q := gauss_one_le_N hql hq0
  have hℓN : (natNorm q : ℝ) = N q := natNorm_eq hql
  have hℓ1 : 1 ≤ natNorm q := by
    have : (1 : ℝ) ≤ (natNorm q : ℝ) := by rw [hℓN]; exact hNq1
    exact_mod_cast this
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hrpow : (N q) ^ (-(1 / 2 : ℝ)) = 1 / ‖q‖ := by
    rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, N_eq, Real.sqrt_sq hqpos.le, one_div]
  show ‖cQ (natNorm q) Q₁ (a / q)‖ ≤ _
  rw [hrpow]
  have hV0 : 0 ≤ VQ Q₁ := Eis.LemmaRProof.VQ_nonneg Q₁
  by_cases hc0 : cQ (natNorm q) Q₁ (a / q) = 0
  · rw [hc0, norm_zero]; positivity
  have hmθ : ((natNorm q : ℕ) : ℂ) * (a / q) ∈ dualTri := by
    have e1 : ((natNorm q : ℕ) : ℂ) * (a / q) = a * (starRingEnd ℂ) q := by
      have h := natNorm_cast_eq hql
      push_cast at h
      rw [h]; field_simp
    rw [e1, mul_comm]; exact mul_mem_dualTri (gauss_conj hql) hal
  obtain ⟨-, D, hDl, hD0, hDθ, hbd⟩ := cQ_claim hℓ1 Q₁ hQ₁ (a / q) hmθ hc0
  have hDa : D * a = D * (a / q) * q := by field_simp
  obtain ⟨t, ht, hDt⟩ := gauss_euclid hal hql hDl hDθ hcop hDa
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hDt
    exact hD0 hDt
  have h1 := gauss_one_le_N ht ht0
  rw [N_eq] at h1
  have ht1 : 1 ≤ ‖t‖ := by nlinarith [norm_nonneg t]
  have hDq : ‖q‖ ≤ ‖D‖ := by
    rw [hDt, norm_mul]; nlinarith
  have hcn := norm_nonneg (cQ (natNorm q) Q₁ (a / q))
  rw [mul_one_div, le_div_iff₀ hqpos]
  calc ‖cQ (natNorm q) Q₁ (a / q)‖ * ‖q‖ ≤ ‖cQ (natNorm q) Q₁ (a / q)‖ * ‖D‖ :=
        mul_le_mul_of_nonneg_left hDq hcn
    _ ≤ _ := hbd

/-- `SmallTypeI` from `ds:eq:classmain` alone. -/
theorem smallTypeI_of_classMain (hCM : ClassMain) : SmallTypeI := smallTypeI_of hCM completeSum


end

end ArithmeticRigidity.PartII.Eis.LemmaRTypeI
