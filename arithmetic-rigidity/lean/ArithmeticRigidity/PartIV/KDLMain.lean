/-
# Part IV, Proposition `nc:prop:F`, Step 1: Hilbert 90 at `p` with precision (`KDG.LocalH90`),
and the density of `κ(K^{1,(M)})` in `Γ⁺`

Paper: `hexagon/part4.tex`, lines 2572-2582 (first claim of Step 1 of the proof of `nc:prop:F`).

## Proved (axioms `propext`, `Classical.choice`, `Quot.sound`; no hypotheses left)

* `kapP_eq_gOf`: if `0 ≠ x ∈ 𝒪_K` and `a' ∈ 𝒪_{K,p}`, `a' τ(a') = 1`, `a' x = τ(x)` in `𝒪_{K,p}`,
  then `τx/x` is a unit at the primes above `p` and `κ_p(τx/x)` is the multiplication by `a'`.
* **`localH90 : 𝔞 ≠ 0 → KDG.LocalH90 K 𝔞`**.
* **`kapDense : 𝔞 ≠ 0 → PFX.KapDense K 𝔞`**, **`kapSep : 𝔞 ≠ 0 → PFX.KapSep K 𝔞`**,
  **`xiAvgStep : 𝔞 ≠ 0 → PFW.XiAvgStep K 𝔞`**.

Proof of `localH90`: `g ∈ 𝒪¹_{K,p}` is the multiplication by some `a`, `a τ(a) = 1`
(`KDL.exists_gOf`); a neighbourhood of `g` contains the multiplications by all `a' ≡ a mod p^n`
of norm one (`KDL.gOf_mem_nhds`); `KDL.h90_prec` gives `u ∈ 𝒪_{K,p}` and `N`; `x₀ ∈ 𝒪_K` is an
approximation of `u` modulo `p^N` (`KDL.exists_dg_approx`).

## ISSUES

1. Convention: `κ_p(s)` is the multiplication by `s` and `LocalH90` uses `s = τx/x`, so the
   element of `𝒪_{K,p}` is `a' = τ(x)/x`; consistent with `PFW.kapP` and `KDG.kapDense`.
2. No error found in the paper. The paper's two cases (`K_v` a field; `K_v = F_v × F_v`,
   `u = (1, t)`) are treated uniformly, without decomposing `𝒪_K ⊗ ℤ_p` (see `KDLUnit.lean`).
3. `𝔞 ≠ 0` is used (a nonzero element of `𝔞` to compare valuations; for `𝔞 = 0` the group
   `Loc.GU` is trivial and the statement is not needed).
-/
import ArithmeticRigidity.PartIV.KDLStruct
import ArithmeticRigidity.PartIV.KDLUnit
import ArithmeticRigidity.PartIV.KDGMain
import ArithmeticRigidity.PartIV.PFXMain

open NumberField FractionalIdeal
open scoped Classical nonZeroDivisors Topology

namespace ArithmeticRigidity
namespace PartIV
namespace KDL

open PartIII Loc FibAd PFW

noncomputable section

set_option linter.unusedSectionVars false

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}
variable {p : ℕ} [hp : Fact p.Prime]

/-- Multiplication by `0 ≠ x ∈ 𝒪_K` is injective on `𝔞_p`. -/
theorem actAK_dg_cancel {x : 𝓞 K.K} (hx : x ≠ 0) {z z' : AHatP K 𝔞 p}
    (h : actAK K 𝔞 p (dg p (basisK K) x) z = actAK K 𝔞 p (dg p (basisK K) x) z') : z = z' := by
  obtain ⟨β, n, hn, hxβ⟩ := exists_mul_eq_int hx
  have h1 : ∀ w : AHatP K 𝔞 p,
      actAK K 𝔞 p (dg p (basisK K) β) (actAK K 𝔞 p (dg p (basisK K) x) w) = (n : ℤ_[p]) • w := by
    intro w
    rw [← actAK_mulK, mulK_diag, mul_comm, hxβ]
    have : ((n : ℤ) : 𝓞 K.K) = n • (1 : 𝓞 K.K) := by simp
    rw [this, dg_zsmul, actAK_smul_left]
    congr 1
    exact actAK_oneK K 𝔞 p w
  have h2 := congrArg (actAK K 𝔞 p (dg p (basisK K) β)) h
  rw [h1, h1] at h2
  exact smul_right_injective_pi p (Int.cast_ne_zero.2 hn) h2

/-- If `a' x = τ(x)` in `𝒪_{K,p}` with `a' τ(a') = 1`, then `τx/x` is a unit above `p` and
`κ_p(τx/x)` is the multiplication by `a'`. -/
theorem kapP_eq_gOf (h𝔞 : 𝔞 ≠ 0) {x : 𝓞 K.K} (hx : x ≠ 0) {a' : RK K p}
    (h' : mulK K p a' (conjK K p a') = oneK K p)
    (hax : mulK K p a' (dg p (basisK K) x) = dg p (basisK K) (tauO K x)) :
    UnitAt (K := K) p (tau K (x : K.K) / (x : K.K)) ∧
      kapP K 𝔞 p (tau K (x : K.K) / (x : K.K)) = gOf 𝔞 a' h' := by
  have hxK : (x : K.K) ≠ 0 := fun h => hx (RingOfIntegers.ext (by simpa using h))
  have hτK : tau K (x : K.K) ≠ 0 := fun h => hxK (by simpa using h)
  have hτx : tauO K x ≠ 0 := fun h => hτK (by rw [← coe_tauO, h]; rfl)
  set s : K.K := tau K (x : K.K) / (x : K.K) with hs
  have hs0 : s ≠ 0 := div_ne_zero hτK hxK
  have hsx : tau K (x : K.K) = s * (x : K.K) := by rw [hs, div_mul_cancel₀ _ hxK]
  have hs1 : relNorm K s = 1 := by
    apply (incl K).injective
    rw [incl_relNorm, map_one, hs, map_div₀, tau_tau]
    field_simp
  have key : ∀ y : (𝔞 : Submodule (𝓞 K.K) K.K),
      actAK K 𝔞 p a' (dg p (basisA K 𝔞) (x • y)) = dg p (basisA K 𝔞) (tauO K x • y) := by
    intro y
    rw [← actAK_diag, ← actAK_mulK, hax, actAK_diag]
  have hax' : mulK K p (conjK K p a') (dg p (basisK K) (tauO K x)) = dg p (basisK K) x := by
    have := congrArg (conjK K p) hax
    rwa [conjK_mulK, conjK_diag, conjK_diag, tauO_tauO] at this
  have key' : ∀ y : (𝔞 : Submodule (𝓞 K.K) K.K),
      actAK K 𝔞 p (conjK K p a') (dg p (basisA K 𝔞) (tauO K x • y)) = dg p (basisA K 𝔞) (x • y) := by
    intro y
    rw [← actAK_diag, ← actAK_mulK, hax', actAK_diag]
  have hU : UnitAt (K := K) p s := by
    intro v hv
    obtain ⟨d, hd, hd0⟩ : ∃ d ∈ 𝔞, d ≠ 0 := by
      obtain ⟨z, hz, hzI⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger h𝔞
      exact ⟨_, hzI, fun h => hz ((IsFractionRing.injective (𝓞 K.K) K.K) (by rw [h, map_zero]))⟩
    let d₀ : (𝔞 : Submodule (𝓞 K.K) K.K) := ⟨d, hd⟩
    have c1 : ((x • d₀ : (𝔞 : Submodule (𝓞 K.K) K.K)) : K.K) = (x : K.K) * d := by
      rw [Submodule.coe_smul, Algebra.smul_def]
    have c2 : ((tauO K x • d₀ : (𝔞 : Submodule (𝓞 K.K) K.K)) : K.K) = s * ((x : K.K) * d) := by
      rw [Submodule.coe_smul, Algebra.smul_def, ← mul_assoc, ← hsx]; rfl
    have n1 : ((x • d₀ : (𝔞 : Submodule (𝓞 K.K) K.K)) : K.K) ≠ 0 := by
      rw [c1]; exact mul_ne_zero hxK hd0
    have n2 : ((tauO K x • d₀ : (𝔞 : Submodule (𝓞 K.K) K.K)) : K.K) ≠ 0 := by
      rw [c2]; exact mul_ne_zero hs0 (mul_ne_zero hxK hd0)
    have h1 := PFO.count_le_of_actAK K 𝔞 p h𝔞 (x • d₀) (tauO K x • d₀) n1 n2 a' (key d₀).symm v hv
    have h2 := PFO.count_le_of_actAK K 𝔞 p h𝔞 (tauO K x • d₀) (x • d₀) n2 n1 (conjK K p a')
      (key' d₀).symm v hv
    rw [c1, c2, PFC.count_span_mul hs0 (mul_ne_zero hxK hd0)] at h1 h2
    omega
  refine ⟨hU, ?_⟩
  apply PFU.actGU_ext
  intro y
  let y₁ : (𝔞 : Submodule (𝓞 K.K) K.K) := y
  show actGU K 𝔞 p (dg p (basisA K 𝔞) y₁) _ = actGU K 𝔞 p (dg p (basisA K 𝔞) y₁) _
  have e1 := kapP_spec (𝔞 := 𝔞) p hs1 hU (x • y₁)
    (tauO K x • y₁) (by
      rw [Submodule.coe_smul, Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def,
        ← mul_assoc, ← hsx]; rfl)
  have e2 : actGU K 𝔞 p (dg p (basisA K 𝔞) (x • y₁)) (gOf 𝔞 a' h')
      = dg p (basisA K 𝔞) (tauO K x • y₁) := by
    rw [actGU_gOf, key]
  have e3 : actGU K 𝔞 p (dg p (basisA K 𝔞) (x • y₁))
        (kapP K 𝔞 p s)
      = actGU K 𝔞 p (dg p (basisA K 𝔞) (x • y₁)) (gOf 𝔞 a' h') :=
    e1.trans e2.symm
  rw [← actAK_diag] at e3
  have c1 := U1P_commute (actGU_mem_U1P (kapP K 𝔞 p s)) (dg p (basisK K) x)
    (dg p (basisA K 𝔞) y₁)
  have c2 := U1P_commute (actGU_mem_U1P (gOf 𝔞 a' h')) (dg p (basisK K) x)
    (dg p (basisA K 𝔞) y₁)
  exact actAK_dg_cancel hx (c1.symm.trans (e3.trans c2))

/-- **Hilbert 90 at `p`, with precision** (Step 1 of `nc:prop:F`, lines 2575-2578, at the places
above `p`). -/
theorem localH90 (h𝔞 : 𝔞 ≠ 0) : KDG.LocalH90 K 𝔞 := by
  intro p _ g W hW hgW
  obtain ⟨a, h, rfl⟩ := exists_gOf g
  obtain ⟨n, hn⟩ := gOf_mem_nhds a h (hW.mem_nhds hgW)
  obtain ⟨u, N, hu⟩ := h90_prec (toR a) h n
  obtain ⟨x₀, e₀, hx₀⟩ := exists_dg_approx u N
  refine ⟨x₀, N, fun x hx ⟨y, hy⟩ => ?_⟩
  have hxe : dgR K p x = u + PP K p ^ N * (e₀ + dgR K p y) := by
    have : x = x₀ + (p : 𝓞 K.K) ^ N * y := by rw [← hy]; ring
    rw [this, map_add, map_mul, dgR_p_pow, hx₀]; ring
  obtain ⟨a', f, ha'1, ha'2, ha'3⟩ := hu _ _ hxe
  have hax : mulK K p (ofR a') (dg p (basisK K) x) = dg p (basisK K) (tauO K x) := by
    have := ha'2
    rw [conjR_dgR] at this
    exact this
  obtain ⟨hU, hk⟩ := kapP_eq_gOf (𝔞 := 𝔞) h𝔞 hx (h' := ha'1) hax
  refine ⟨hU, ?_⟩
  rw [hk]
  exact hn (ofR a') ha'1 ⟨ofR f, by rw [ha'3, PP_pow_mul]; rfl⟩

/-- **`κ(K^{1,(M)})` is dense in `Γ⁺`** (first claim of Step 1 of `nc:prop:F`). -/
theorem kapDense (h𝔞 : 𝔞 ≠ 0) : PFX.KapDense K 𝔞 := KDG.kapDense (localH90 h𝔞)

/-- A continuous character of `Γ⁺` that is trivial on `κ(K^{1,(M)})` is trivial. -/
theorem kapSep (h𝔞 : 𝔞 ≠ 0) : PFX.KapSep K 𝔞 := KDG.kapSep (localH90 h𝔞)

/-- `PFW.XiAvgStep` (Steps 2-5 of `nc:prop:F` from Hecke's theorem `PFW.HeckeThick`). -/
theorem xiAvgStep (h𝔞 : 𝔞 ≠ 0) : PFW.XiAvgStep K 𝔞 := PFX.xiAvgStep_of_kapSep K 𝔞 (kapSep h𝔞)

end
end KDL
end PartIV
end ArithmeticRigidity
