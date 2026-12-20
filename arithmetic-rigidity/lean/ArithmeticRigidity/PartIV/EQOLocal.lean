/-
# Part IV, Section `nc:sec:EQ`: the symbols `η_v`, `v ∈ Ram ∩ V`, are constant on a local cell

Paper: `hexagon/part4.tex`, lines 1070 to 1101 (local cells; Lemma `nc:lem:cellmeasure`, first
sentence). See the header of `EQOChain.lean`.

Proved here (axioms `propext`, `Classical.choice`, `Quot.sound`):
`locConst : LocalSymbols K → LocConst K 𝔞`, with `N₀ = L + max_v f_v` (`f_v` from (N):
`η_v = 1` on `1 + 𝔭_v^{f_v}`), and the bookkeeping behind it:

* `lam_memPow`: `Λ ⊆ 𝔭_v^N 𝔫₀` for `v ∈ V`;
* `qIdeal_le`: `𝔮' ⊆ 𝔭_v` for `v ∈ V` (if `ν₀` is outside the tail and `N ≥ L`), so a unit modulo
  `𝔮'` is a unit at `v` (`unit_notMem`);
* `val_lt`: for `w ∈ 𝔭_v^N 𝔫₀` and `ν₀ ∈ 𝔫₀ ∖ 𝔭_v^L 𝔫₀`: `|w|_v q_v^{-L} < |ν₀|_v q_v^{-N}`, that is,
  `v(w/ν₀) > N - L`: the paper's `k_v = N e_v - a_v` (here bounded below by `N - L + 1`);
* `unitRep_memPow_iff`: if `ν ≡ u ν₀` modulo `Λ` with `u` a unit modulo `𝔮'`, then
  `v(ν) = v(ν₀)` at every `v ∈ V` (one inclusion of "the cell of `ν₀` is `C(a, c)`").
-/
import ArithmeticRigidity.PartIV.EQORam

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQO

open PartIII EQ EQS

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

variable {K 𝔞}

/-- `Λ ⊆ 𝔭_v^N 𝔫₀` if the rational prime `p ∣ M` lies in `𝔭_v`. -/
theorem lam_memPow {M N : ℕ} {v : PrimeF K} {p : Nat.Primes} (hp : (p : ℕ) ∣ M)
    (hpv : ((p : ℕ) : 𝓞 K.F) ∈ v.asIdeal) {w : K.F} (hw : w ∈ lamSet K 𝔞 M N) :
    MemPow K 𝔞 v N w := by
  obtain ⟨w', hw', rfl⟩ := hw p hp
  have := memPow_nsmul K 𝔞 hpv N (⟨w', hw'⟩ : N0 K 𝔞)
  simpa using this

theorem memPow_smul {v : PrimeF K} {j : ℕ} {ν : K.F} (a : 𝓞 K.F) (h : MemPow K 𝔞 v j ν) :
    MemPow K 𝔞 v j (a • ν) :=
  Submodule.smul_mem ((((v.asIdeal ^ j : Ideal (𝓞 K.F)) : FIF K) * n0 K 𝔞 : FIF K) :
    Submodule (𝓞 K.F) K.F) a h

theorem memPow_of_mem_pow {v : PrimeF K} {j : ℕ} {a : 𝓞 K.F} (ha : a ∈ v.asIdeal ^ j) {ν : K.F}
    (hν : ν ∈ n0 K 𝔞) : MemPow K 𝔞 v j (a • ν) := by
  rw [Algebra.smul_def]
  exact FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal _).2 ⟨a, ha, rfl⟩) hν

/-- If `x ∉ 𝔭_v` and `x ν ∈ 𝔭_v^j 𝔫₀` then `ν ∈ 𝔭_v^j 𝔫₀`, for `ν ∈ 𝔫₀`. -/
theorem memPow_of_smul {v : PrimeF K} {j : ℕ} {x : 𝓞 K.F} (hx : x ∉ v.asIdeal) {ν : K.F}
    (hν : ν ∈ n0 K 𝔞) (h : MemPow K 𝔞 v j (x • ν)) : MemPow K 𝔞 v j ν := by
  obtain ⟨y, i, hi, hyi⟩ := v.isMaximal.exists_inv hx
  have h1 : (1 - y * x) ^ j ∈ v.asIdeal ^ j := by
    have : 1 - y * x = i := by rw [← hyi]; ring
    rw [this]; exact Ideal.pow_mem_pow hi j
  obtain ⟨c, hc⟩ : y * x ∣ 1 - (1 - y * x) ^ j := by
    have := sub_dvd_pow_sub_pow (1 : 𝓞 K.F) (1 - y * x) j
    rwa [one_pow, sub_sub_cancel] at this
  have h2 : ν = (c * y) • (x • ν) + ((1 - y * x) ^ j) • ν := by
    rw [← mul_smul, ← add_smul]
    have : c * y * x + (1 - y * x) ^ j = 1 := by
      have e : c * y * x = 1 - (1 - y * x) ^ j := by rw [hc]; ring
      rw [e]; ring
    rw [this, one_smul]
  rw [h2]
  exact memPow_add K 𝔞 (memPow_smul _ h) (memPow_of_mem_pow h1 hν)

/-- `𝔮' ⊆ 𝔭_v` for `v ∈ V`, if `ν₀ ∉ 𝔭_v^L 𝔫₀` and `N ≥ L`. -/
theorem qIdeal_le {M N L : ℕ} (hLN : L ≤ N) {v : PrimeF K} {p : Nat.Primes} (hp : (p : ℕ) ∣ M)
    (hpv : ((p : ℕ) : 𝓞 K.F) ∈ v.asIdeal) {ν₀ : K.F} (hν₀ : ν₀ ∈ n0 K 𝔞)
    (hL : ¬ MemPow K 𝔞 v L ν₀) : qIdeal K 𝔞 M N ν₀ ≤ v.asIdeal := by
  intro x hx
  by_contra hxv
  exact hL (memPow_anti K 𝔞 hLN (memPow_of_smul hxv hν₀ (lam_memPow hp hpv hx)))

/-- A unit modulo `𝔮'` is a unit at every `v ∈ V`. -/
theorem unit_notMem {M N L : ℕ} (hLN : L ≤ N) {v : PrimeF K} {p : Nat.Primes} (hp : (p : ℕ) ∣ M)
    (hpv : ((p : ℕ) : 𝓞 K.F) ∈ v.asIdeal) {ν₀ : K.F} (hν₀ : ν₀ ∈ n0 K 𝔞)
    (hL : ¬ MemPow K 𝔞 v L ν₀) {u : 𝓞 K.F}
    (hu : IsUnit (Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) u)) : u ∉ v.asIdeal := by
  intro huv
  obtain ⟨g, hg⟩ := hu.exists_right_inv
  obtain ⟨u', rfl⟩ := Ideal.Quotient.mk_surjective g
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀)), Ideal.Quotient.eq] at hg
  have h1 := qIdeal_le hLN hp hpv hν₀ hL hg
  have h2 : (1 : 𝓞 K.F) ∈ v.asIdeal := by
    have := Ideal.sub_mem _ (Ideal.mul_mem_right u' _ huv) h1
    rwa [sub_sub_cancel] at this
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h2)

/-- One inclusion of "the cell of `ν₀` is the local cell `C(a, c)`": if `ν ≡ u ν₀` modulo `Λ` with
`u` a unit modulo `𝔮'`, then `ν ∈ 𝔭_v^j 𝔫₀ ↔ ν₀ ∈ 𝔭_v^j 𝔫₀` for all `j` and all `v ∈ V`. -/
theorem unitRep_memPow_iff {M N L : ℕ} (hLN : L ≤ N) {v : PrimeF K} {p : Nat.Primes}
    (hp : (p : ℕ) ∣ M) (hpv : ((p : ℕ) : 𝓞 K.F) ∈ v.asIdeal) {ν₀ : K.F} (hν₀ : ν₀ ∈ n0 K 𝔞)
    (hL : ¬ MemPow K 𝔞 v L ν₀) {u : 𝓞 K.F}
    (hu : IsUnit (Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) u)) {ν : K.F}
    (h : ν - u • ν₀ ∈ lamSet K 𝔞 M N) (j : ℕ) : MemPow K 𝔞 v j ν ↔ MemPow K 𝔞 v j ν₀ := by
  have huv := unit_notMem hLN hp hpv hν₀ hL hu
  have hw := lam_memPow hp hpv h
  have hν₀N : ¬ MemPow K 𝔞 v N ν₀ := fun h' => hL (memPow_anti K 𝔞 hLN h')
  have hνN : ¬ MemPow K 𝔞 v N ν := by
    intro h'
    have h2 : MemPow K 𝔞 v N (u • ν₀) := by
      have := memPow_sub K 𝔞 h' hw
      rwa [sub_sub_cancel] at this
    exact hν₀N (memPow_of_smul huv hν₀ h2)
  by_cases hj : j ≤ N
  · have hwj := memPow_anti K 𝔞 hj hw
    constructor
    · intro h'
      have h2 : MemPow K 𝔞 v j (u • ν₀) := by
        have := memPow_sub K 𝔞 h' hwj
        rwa [sub_sub_cancel] at this
      exact memPow_of_smul huv hν₀ h2
    · intro h'
      have := memPow_add K 𝔞 hwj (memPow_smul u h')
      rwa [sub_add_cancel] at this
  · have hNj : N ≤ j := by omega
    exact ⟨fun h' => absurd (memPow_anti K 𝔞 hNj h') hνN,
      fun h' => absurd (memPow_anti K 𝔞 hNj h') hν₀N⟩

/-- `v(w) - v(ν₀) > N - L` for `w ∈ 𝔭_v^N 𝔫₀` and `ν₀ ∈ 𝔫₀ ∖ 𝔭_v^L 𝔫₀`, in terms of the valuation
`|·|_v` of `F`: `|w|_v q_v^{-L} < |ν₀|_v q_v^{-N}`. -/
theorem val_lt (h𝔞 : 𝔞 ≠ 0) {v : PrimeF K} {N L : ℕ} {w ν₀ : K.F} (hw : w ∈ n0 K 𝔞)
    (hν₀ : ν₀ ∈ n0 K 𝔞) (hwN : MemPow K 𝔞 v N w) (hL : ¬ MemPow K 𝔞 v L ν₀) :
    v.valuation K.F w * WithZero.exp (-(L : ℤ)) < v.valuation K.F ν₀ * WithZero.exp (-(N : ℤ)) := by
  have hν₀0 : ν₀ ≠ 0 := by
    rintro rfl
    exact hL (FractionalIdeal.zero_mem _)
  have hvν₀ : v.valuation K.F ν₀ ≠ 0 := (Valuation.ne_zero_iff _).2 hν₀0
  have hpos : (0 : WithZero (Multiplicative ℤ)) < v.valuation K.F ν₀ * WithZero.exp (-(N : ℤ)) :=
    pos_iff_ne_zero.2 (mul_ne_zero hvν₀ WithZero.exp_ne_zero)
  by_cases hw0 : w = 0
  · rw [hw0, map_zero, zero_mul]; exact hpos
  obtain ⟨𝔪w, h𝔪w⟩ := exists_mIdeal K 𝔞 h𝔞 hw
  obtain ⟨𝔪₀, h𝔪₀⟩ := exists_mIdeal K 𝔞 h𝔞 hν₀
  have h1 : 𝔪w ≤ v.asIdeal ^ N := (mem_prime_mul_iff K 𝔞 h𝔞 h𝔪w _).1 hwN
  have h2 : ¬ 𝔪₀ ≤ v.asIdeal ^ L := fun h => hL ((mem_prime_mul_iff K 𝔞 h𝔞 h𝔪₀ _).2 h)
  obtain ⟨m, hm, hmL⟩ := Set.not_subset.1 h2
  have h3 : FractionalIdeal.spanSingleton (𝓞 K.F)⁰ w * (𝔪₀ : FIF K) =
      FractionalIdeal.spanSingleton (𝓞 K.F)⁰ ν₀ * (𝔪w : FIF K) := by
    rw [← h𝔪w, ← h𝔪₀]; ring
  have h4 : w * (m : K.F) ∈ FractionalIdeal.spanSingleton (𝓞 K.F)⁰ ν₀ * (𝔪w : FIF K) := by
    rw [← h3]
    exact FractionalIdeal.mem_singleton_mul.2
      ⟨(m : K.F), (FractionalIdeal.mem_coeIdeal _).2 ⟨m, hm, rfl⟩, rfl⟩
  obtain ⟨m', hm', hwm⟩ := FractionalIdeal.mem_singleton_mul.1 h4
  obtain ⟨m'', hm'', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hm'
  have e1 : v.valuation K.F w * v.valuation K.F (m : K.F) =
      v.valuation K.F ν₀ * v.valuation K.F (algebraMap (𝓞 K.F) K.F m'') := by
    rw [← map_mul, ← map_mul, hwm]
  have e2 : v.valuation K.F (algebraMap (𝓞 K.F) K.F m'') ≤ WithZero.exp (-(N : ℤ)) := by
    rw [v.valuation_of_algebraMap]
    exact (v.intValuation_le_pow_iff_mem m'' N).2 (h1 hm'')
  have e3 : WithZero.exp (-(L : ℤ)) < v.valuation K.F (m : K.F) := by
    rw [v.valuation_of_algebraMap]
    exact not_le.1 fun h => hmL ((v.intValuation_le_pow_iff_mem m L).1 h)
  have hvw : (0 : WithZero (Multiplicative ℤ)) < v.valuation K.F w :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hw0)
  calc v.valuation K.F w * WithZero.exp (-(L : ℤ))
      < v.valuation K.F w * v.valuation K.F (m : K.F) := mul_lt_mul_of_pos_left e3 hvw
    _ = v.valuation K.F ν₀ * v.valuation K.F (algebraMap (𝓞 K.F) K.F m'') := e1
    _ ≤ v.valuation K.F ν₀ * WithZero.exp (-(N : ℤ)) := mul_le_mul_right e2 _

/-- The level `f_v` of `η_v` at a ramified prime: `η_v = 1` on `{a : |a - 1|_v ≤ q_v^{-f_v}}`
(from (N)); `0` at the other primes. -/
def fLevel (hLS : LocalSymbols K) (v : PrimeF K) : ℕ :=
  if h : IsRamPrime K v then (-(WithZero.log ((hLS v).2.2 h).2.2.choose)).toNat else 0

theorem fLevel_spec (hLS : LocalSymbols K) {v : PrimeF K} (h : IsRamPrime K v)
    {a : v.adicCompletion K.F} (ha : Valued.v (a - 1) ≤ WithZero.exp (-(fLevel hLS v : ℤ))) :
    IsLocalNorm K v a := by
  have hspec := ((hLS v).2.2 h).2.2.choose_spec
  refine hspec.2 a (ha.trans ?_)
  unfold fLevel
  rw [dif_pos h]
  conv_rhs => rw [← WithZero.exp_log hspec.1]
  rw [WithZero.exp_le_exp]
  have := Int.self_le_toNat (-(WithZero.log ((hLS v).2.2 h).2.2.choose))
  omega

/-- **`η_v` is constant on the local cell** for `v ∈ Ram ∩ V`: Lemma `nc:lem:cellmeasure`, first
sentence, with `N₀ = L + max_{v ∈ V} f_v`. -/
theorem locConst (hLS : LocalSymbols K) : LocConst K 𝔞 := by
  intro M L hM
  have hfin := finite_divM K hM
  refine ⟨L + ∑ v ∈ hfin.toFinset, fLevel hLS v, fun N hN ν₀ hν₀ v hv => ?_⟩
  have hvV : v ∈ hfin.toFinset := hfin.mem_toFinset.2 hv.2
  have hf : L + fLevel hLS v ≤ N := by
    have := Finset.single_le_sum (f := fun v => fLevel hLS v) (fun _ _ => Nat.zero_le _) hvV
    exact le_trans (Nat.add_le_add_left this L) hN
  have hLN : L ≤ N := le_trans (Nat.le_add_right _ _) hf
  obtain ⟨p, hp, hpv⟩ := exists_prime_of_divM K hM hv.2
  have hL := hν₀ v hv.2
  have hν₀0 : (ν₀ : K.F) ≠ 0 := by
    intro h0
    rw [h0] at hL
    exact hL (FractionalIdeal.zero_mem _)
  have h𝔞 : 𝔞 ≠ 0 := by
    rintro rfl
    exact hν₀0 (n0_zero_eq K _ ν₀.2)
  refine ⟨fun h0 => hL (memPow_anti K 𝔞 hLN (lam_memPow hp hpv h0)), fun u ν hu h => ?_⟩
  have huv := unit_notMem hLN hp hpv ν₀.2 hL hu
  have hu0 : (u : K.F) ≠ 0 := by
    intro h0
    have : u = 0 := by exact_mod_cast h0
    rw [this] at huv
    exact huv (zero_mem _)
  have hvu : v.valuation K.F (u : K.F) = 1 := by
    have h2 : v.valuation K.F (u : K.F) ≤ 1 := v.valuation_le_one u
    have h3 : ¬ v.valuation K.F (u : K.F) < 1 := fun h' => huv ((v.valuation_lt_one_iff_mem u).1 h')
    exact le_antisymm h2 (not_lt.1 h3)
  set w : K.F := ν - u • (ν₀ : K.F) with hwdef
  have hwn : w ∈ n0 K 𝔞 := by
    obtain ⟨w', hw', hww⟩ := h p hp
    rw [hww]
    have := Submodule.smul_mem (n0 K 𝔞 : Submodule (𝓞 K.F) K.F) (((p : ℕ) ^ N : ℕ) : 𝓞 K.F) hw'
    rwa [Nat.cast_smul_eq_nsmul] at this
  have hlt := val_lt h𝔞 hwn ν₀.2 (lam_memPow hp hpv h) hL
  have hunz : (u : K.F) * (ν₀ : K.F) ≠ 0 := mul_ne_zero hu0 hν₀0
  have hvν₀ : v.valuation K.F (ν₀ : K.F) ≠ 0 := (Valuation.ne_zero_iff _).2 hν₀0
  -- `|w/(u ν₀)|_v ≤ q_v^{-f_v}`
  have hratio : v.valuation K.F (w / ((u : K.F) * (ν₀ : K.F))) ≤
      WithZero.exp (-(fLevel hLS v : ℤ)) := by
    rw [map_div₀, map_mul, hvu, one_mul]
    refine (div_le_iff₀ (pos_iff_ne_zero.2 hvν₀)).2 ?_
    have h5 : v.valuation K.F w * WithZero.exp (-(L : ℤ)) * WithZero.exp (L : ℤ) <
        v.valuation K.F (ν₀ : K.F) * WithZero.exp (-(N : ℤ)) * WithZero.exp (L : ℤ) :=
      mul_lt_mul_of_pos_right hlt (pos_iff_ne_zero.2 WithZero.exp_ne_zero)
    rw [mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, mul_one, mul_assoc,
      ← WithZero.exp_add] at h5
    refine h5.le.trans ?_
    rw [mul_comm]
    refine mul_le_mul_left (WithZero.exp_le_exp.2 ?_) _
    omega
  have hνeq : ν = (1 + w / ((u : K.F) * (ν₀ : K.F))) * ((u : K.F) * (ν₀ : K.F)) := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hunz, hwdef, Algebra.smul_def]
    show ν = (u : K.F) * (ν₀ : K.F) + (ν - (u : K.F) * (ν₀ : K.F))
    ring
  set a : K.F := 1 + w / ((u : K.F) * (ν₀ : K.F)) with hadef
  have hloc : IsLocalNorm K v (a : v.adicCompletion K.F) := by
    refine fLevel_spec hLS hv.1 ?_
    have e1 : (a : v.adicCompletion K.F) - 1 =
        ((w / ((u : K.F) * (ν₀ : K.F)) : K.F) : v.adicCompletion K.F) := by
      rw [coe_eq_emb, coe_eq_emb, hadef, map_add, map_one, add_sub_cancel_left]
    rw [e1]
    exact (v.valuedAdicCompletion_eq_valuation' _).trans_le hratio
  have ha0 : a ≠ 0 := by
    intro h0
    have h6 : w / ((u : K.F) * (ν₀ : K.F)) = -1 := by
      rw [hadef] at h0; linear_combination h0
    have h10 : v.valuation K.F w < v.valuation K.F (ν₀ : K.F) := by
      have h11 : v.valuation K.F (ν₀ : K.F) * WithZero.exp (-(N : ℤ)) ≤
          v.valuation K.F (ν₀ : K.F) * WithZero.exp (-(L : ℤ)) :=
        mul_le_mul_right (WithZero.exp_le_exp.2 (by omega)) _
      exact lt_of_mul_lt_mul_right (hlt.trans_le h11) zero_le
    have h9 : w = -((u : K.F) * (ν₀ : K.F)) := by
      rw [div_eq_iff hunz] at h6; rw [h6]; ring
    rw [h9, Valuation.map_neg, map_mul, hvu, one_mul] at h10
    exact lt_irrefl _ h10
  have hMul := etaMul_of_localSymbols K hLS
  have hηa : eta K v a = 1 := by unfold eta; rw [if_pos hloc]
  rw [hνeq, hMul v hv.1 a _ ha0 hunz, hηa, one_mul, hMul v hv.1 _ _ hu0 hν₀0]

end
end EQO
end PartIV
end ArithmeticRigidity
