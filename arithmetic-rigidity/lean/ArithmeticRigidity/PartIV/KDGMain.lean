/-
# Part IV, Proposition `nc:prop:F`, Step 1: `κ(K^{1,(M)})` is dense in `Γ⁺` (`PFX.KapDense`)

Paper: `hexagon/part4.tex`, lines 2572-2582 (first claim of Step 1).

## Proved (axioms `propext`, `Classical.choice`, `Quot.sound`)

* **`kapDense : LocalH90 K 𝔞 → PFX.KapDense K 𝔞`** and `kapSep : LocalH90 K 𝔞 → PFX.KapSep K 𝔞`.
  Proof: a basic open set of `Γ⁺ = K¹_ℝ × ∏_{p ∣ M} 𝒪¹_{K,p}` is `V × ∏ W_p`. `LocalH90` gives
  `x_p ∈ 𝒪_K`, `N_p`; the Chinese remainder theorem in `𝒪_K` gives `y₀ ≡ x_p mod p^{N_p}`;
  `KDG.exists_qR_eq` gives `u ∈ K_ℝ^×` with `τu/u = γ_∞`, `KDG.exists_approx_cong` gives
  `y ∈ y₀ + (∏ p^{N_p})𝒪_K` and `m` with `y/m` so close to `u` that `τy/y ∈ V`. Then
  `s = τy/y ∈ K^{1,(M)}` and `κ(s) ∈ V × ∏ W_p`.

## Hypothesis (P)

* `LocalH90 K 𝔞` (Hilbert 90 at `p` with precision; the paper's "for a field `K_v` this is
  (H90)" and "`(t, t⁻¹) = τu/u`, `u = (1, t)`" at the places above `p`, together with the
  openness of `𝖳₀` in `𝖳`): for `g ∈ 𝒪¹_{K,p}` (`Loc.GU`) and an open `W ∋ g` there are
  `x₀ ∈ 𝒪_K` and `N` such that every `x ∈ 𝒪_K`, `x ≠ 0`, `x ≡ x₀ mod p^N` has `τx/x` a unit at
  the primes above `p` and `κ_p(τx/x) ∈ W`. It is the only input left; it is local at one `p`.

## ISSUES

1. No issue in the paper. The paper's route (`K¹` dense in `𝖳`, then intersect with the open
   subgroup `𝖳₀`) is replaced by a direct one; `Γ⁺` here is `𝖳₀` (`PFWGroup.lean`, ISSUES 1).
2. `PFW.kapP` has the junk value `1` when `s` is not a unit above `p`, so `LocalH90` must give
   "`τx/x` is a unit above `p`" (`v_𝔓(x) = v_{τ𝔓}(x)` for `𝔓 ∣ p`) as well as `κ_p(τx/x) ∈ W`;
   it does not follow from the second.
3. `KapDense` holds as stated for every `M ≥ 1`; `K ≠ F` (`CField.not_real`) is used at infinity
   (for a real field `κ(K¹) = {±1}` would not be dense).
-/
import ArithmeticRigidity.PartIV.KDGArch

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace KDG

open PartIII FibM HaarOne PFW Hecke Loc FibP

noncomputable section

set_option linter.unusedSectionVars false

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- **(P) Hilbert 90 at `p`, with precision** (Step 1 of `nc:prop:F`, lines 2575-2578, at the
places above `p`): for `g ∈ 𝒪¹_{K,p}` and an open `W ∋ g` there are `x₀ ∈ 𝒪_K` and `N` such that
every `0 ≠ x ∈ 𝒪_K` with `x ≡ x₀ mod p^N` has `τx/x` a unit at the primes above `p` and
`κ_p(τx/x) ∈ W`. -/
def LocalH90 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : GU K 𝔞 p) (W : Set (GU K 𝔞 p)), IsOpen W → g ∈ W →
    ∃ (x₀ : 𝓞 K.K) (N : ℕ), ∀ x : 𝓞 K.K, x ≠ 0 → ((p : 𝓞 K.K) ^ N ∣ x - x₀) →
      UnitAt (K := K) p (tau K (x : K.K) / (x : K.K)) ∧
        kapP K 𝔞 p (tau K (x : K.K) / (x : K.K)) ∈ W

variable {K 𝔞}

theorem isCoprime_span_pow {p q : Nat.Primes} (h : p ≠ q) (a b : ℕ) :
    IsCoprime (Ideal.span {(((p : ℕ) : 𝓞 K.K)) ^ a}) (Ideal.span {(((q : ℕ) : 𝓞 K.K)) ^ b}) := by
  rw [Ideal.isCoprime_span_singleton_iff]
  have h1 : Nat.Coprime (p : ℕ) (q : ℕ) :=
    (Nat.coprime_primes p.2 q.2).2 fun e => h (Subtype.ext e)
  have h2 : IsCoprime ((p : ℕ) : ℤ) ((q : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 h1
  have h3 := (h2.map (Int.castRingHom (𝓞 K.K))).pow (m := a) (n := b)
  simpa using h3

/-- **`κ(K^{1,(M)})` is dense in `Γ⁺`** (Step 1 of `nc:prop:F`), from Hilbert 90 at the primes
`p ∣ M`. -/
theorem kapDense (h : LocalH90 K 𝔞) : PFX.KapDense K 𝔞 := by
  intro M hM
  rw [dense_iff_inter_open]
  rintro O hO ⟨⟨γ, g⟩, hγg⟩
  obtain ⟨V, W', hV, hW', hγV, hgW', hVW⟩ := isOpen_prod_iff.1 hO γ g hγg
  obtain ⟨I, W, hW, hsub⟩ := isOpen_pi_iff.1 hW' g hgW'
  have hloc : ∀ p : primesDvd M hM, ∃ (x₀ : 𝓞 K.K) (N : ℕ), ∀ x : 𝓞 K.K, x ≠ 0 →
      (((((p : Nat.Primes) : ℕ) : 𝓞 K.K)) ^ N ∣ x - x₀) →
      UnitAt (K := K) ((p : Nat.Primes) : ℕ) (tau K (x : K.K) / (x : K.K)) ∧
        (p ∈ I → kapP K 𝔞 ((p : Nat.Primes) : ℕ) (tau K (x : K.K) / (x : K.K)) ∈ W p) := by
    intro p
    by_cases hp : p ∈ I
    · obtain ⟨x₀, N, hx⟩ := h ((p : Nat.Primes) : ℕ) (g p) (W p) (hW p hp).1 (hW p hp).2
      exact ⟨x₀, N, fun x hx0 hd => ⟨(hx x hx0 hd).1, fun _ => (hx x hx0 hd).2⟩⟩
    · obtain ⟨x₀, N, hx⟩ := h ((p : Nat.Primes) : ℕ) (g p) Set.univ isOpen_univ trivial
      exact ⟨x₀, N, fun x hx0 hd => ⟨(hx x hx0 hd).1, fun hh => absurd hh hp⟩⟩
  choose x₀ N hx using hloc
  -- CRT
  obtain ⟨y₀, hy₀⟩ := Ideal.exists_forall_sub_mem_ideal
    (I := fun p : primesDvd M hM => Ideal.span {((((p : Nat.Primes) : ℕ) : 𝓞 K.K)) ^ N p})
    (fun p q hpq => isCoprime_span_pow (fun e => hpq (Subtype.ext e)) _ _) x₀
  set L : ℕ := ∏ p : primesDvd M hM, ((p : Nat.Primes) : ℕ) ^ N p with hLdef
  have hL : 0 < L := Finset.prod_pos fun p _ => pow_pos p.1.2.pos _
  -- the archimedean component
  obtain ⟨u, hu, hqu⟩ := exists_qR_eq K γ
  have hS := isOpen_qR_preimage K hV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS u ⟨hu, by rw [hqu]; exact hγV⟩
  obtain ⟨m, z, hm, hz⟩ := exists_approx_cong K u y₀ hL hε
  set y : 𝓞 K.K := y₀ + (L : 𝓞 K.K) * z with hy
  set xK : K.K := (y : K.K) / (m : K.K) with hxK
  obtain ⟨hn, hqV⟩ := hball (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hz))
  have hxK0 : xK ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hn
    exact hn rfl
  have hmK : (m : K.K) ≠ 0 := by exact_mod_cast hm.ne'
  have hyK0 : (y : K.K) ≠ 0 := fun h0 => hxK0 (by rw [hxK, h0, zero_div])
  have hy0 : y ≠ 0 := fun h0 => hyK0 (by rw [h0]; rfl)
  have hs : tau K xK / xK = tau K (y : K.K) / (y : K.K) := by
    rw [hxK, map_div₀, map_natCast]
    field_simp
  have hdvd : ∀ p : primesDvd M hM, ((((p : Nat.Primes) : ℕ) : 𝓞 K.K)) ^ N p ∣ y - x₀ p := by
    intro p
    have h1 : ((((p : Nat.Primes) : ℕ) : 𝓞 K.K)) ^ N p ∣ y₀ - x₀ p :=
      Ideal.mem_span_singleton.1 (hy₀ p)
    have h2 : ((p : Nat.Primes) : ℕ) ^ N p ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    have h3 : ((((p : Nat.Primes) : ℕ) : 𝓞 K.K)) ^ N p ∣ (L : 𝓞 K.K) := by
      have := (Nat.cast_dvd_cast (α := 𝓞 K.K) h2)
      simpa using this
    have e : y - x₀ p = (y₀ - x₀ p) + (L : 𝓞 K.K) * z := by rw [hy]; ring
    rw [e]
    exact dvd_add h1 (Dvd.dvd.mul_right h3 z)
  refine ⟨kap K 𝔞 M hM (tau K (y : K.K) / (y : K.K)), hVW ⟨?_, hsub ?_⟩, _, ⟨?_, ?_⟩, rfl⟩
  · show kapInf K (tau K (y : K.K) / (y : K.K)) ∈ V
    rw [← hs, ← qR_mixedEmbedding K hxK0 hn]
    exact hqV
  · intro p hp
    exact (hx p y hy0 (hdvd p)).2 hp
  · exact (PF.hilbert90 K _).2 ⟨y, hyK0, rfl⟩
  · intro q hq
    exact (hx ⟨q, (mem_primesDvd hM q).2 hq⟩ y hy0 (hdvd _)).1

theorem kapSep (h : LocalH90 K 𝔞) : PFX.KapSep K 𝔞 := PFX.kapSep_of_kapDense (kapDense h)

end
end KDG
end PartIV
end ArithmeticRigidity
