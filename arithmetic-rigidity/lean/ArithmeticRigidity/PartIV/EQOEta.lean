/-
# Part IV, Proposition `nc:prop:onecell`, Step 4: `η_Ram` is not trivial on units prime to `𝔠`

Paper: `hexagon/part4.tex`, proof of Proposition `nc:prop:onecell`, Step 4 ("for `r ≥ 1` the two
families are disjoint, since `η_v` is ramified for `v ∈ Ram`"). See the header of `EQOChain.lean`.

Proved here (axioms `propext`, `Classical.choice`, `Quot.sound`):

* `exists_integer_near`: `𝒪_F` is dense in `𝒪_v`;
* `isUnit_mk_of_notMem`: `u` is a unit modulo `𝔠 ≠ 0` if it lies in no prime containing `𝔠`;
* `etaRamSurj : LocalSymbols K → EtaRamSurj K`: if `Ram ≠ ∅`, then for every nonzero ideal `𝔠`
  there is `u ∈ 𝒪_F` prime to `𝔠` with `η_Ram(u) = -1` (a unit of `𝒪_{v₀}` that is not a norm,
  approximated at `v₀`, and `u ≡ 1` to high order at the other primes of `Ram` and at the primes
  dividing `𝔠`: the Chinese remainder theorem).
-/
import ArithmeticRigidity.PartIV.EQOLocal

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQO

open PartIII EQ EQS

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

theorem coe_sub' (v : PrimeF K) (a b : K.F) :
    ((a - b : K.F) : v.adicCompletion K.F) = (a : v.adicCompletion K.F) - b := by
  rw [coe_eq_emb, coe_eq_emb, coe_eq_emb, map_sub]

/-- `𝒪_F` is dense in `𝒪_v`. -/
theorem exists_integer_near (v : PrimeF K) {u₀ : v.adicCompletion K.F} (hu₀ : Valued.v u₀ ≤ 1)
    (k : ℕ) : ∃ y : 𝓞 K.F,
      Valued.v ((((y : 𝓞 K.F) : K.F) : v.adicCompletion K.F) - u₀) ≤ WithZero.exp (-(k : ℤ)) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K.F
  set t : v.adicCompletion K.F := ((π ^ k : K.F) : v.adicCompletion K.F) with ht
  have hvt : Valued.v t = WithZero.exp (-(k : ℤ)) := by
    rw [ht, v.valuedAdicCompletion_eq_valuation', map_pow, hπ, ← WithZero.exp_nsmul]
    congr 1; simp
  have ht0 : Valued.v t ≠ 0 := by rw [hvt]; exact WithZero.exp_ne_zero
  have hcont : Continuous fun a : v.adicCompletion K.F => a - u₀ + t := by fun_prop
  have hn : {a : v.adicCompletion K.F | Valued.v (a - u₀ + t) = Valued.v t} ∈ 𝓝 u₀ := by
    have h1 := Valued.locally_const ht0
    have h2 : (fun a : v.adicCompletion K.F => a - u₀ + t) u₀ = t := by simp
    rw [← h2] at h1
    have := hcont.continuousAt.preimage_mem_nhds h1
    simpa using this
  have hd : DenseRange (algebraMap K.F (v.adicCompletion K.F)) := v.denseRange_algebraMap K.F
  obtain ⟨_, ha, a, rfl⟩ := mem_closure_iff_nhds.1 (hd u₀) _ hn
  have ha' : Valued.v ((a : v.adicCompletion K.F) - u₀ + t) = Valued.v t := ha
  have hau : Valued.v ((a : v.adicCompletion K.F) - u₀) ≤ WithZero.exp (-(k : ℤ)) := by
    have e : (a : v.adicCompletion K.F) - u₀ = ((a : v.adicCompletion K.F) - u₀ + t) - t := by ring
    rw [e]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [ha', max_self, hvt]
  have hexp1 : WithZero.exp (-(k : ℤ)) ≤ (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  have hva : v.valuation K.F a ≤ 1 := by
    rw [← v.valuedAdicCompletion_eq_valuation']
    have e : (a : v.adicCompletion K.F) = ((a : v.adicCompletion K.F) - u₀) + u₀ := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le (hau.trans hexp1) hu₀)
  obtain ⟨y, hy⟩ := v.exists_valuation_sub_lt_of_integer hva
    (Units.mk0 (WithZero.exp (-(k : ℤ))) WithZero.exp_ne_zero)
  refine ⟨y, ?_⟩
  have e : (((y : 𝓞 K.F) : K.F) : v.adicCompletion K.F) - u₀ =
      ((((y : 𝓞 K.F) : K.F) - a : K.F) : v.adicCompletion K.F) + ((a : v.adicCompletion K.F) - u₀) := by
    rw [coe_sub']; ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ hau)
  rw [v.valuedAdicCompletion_eq_valuation']
  exact hy.le

/-- `u` is a unit modulo `𝔠 ≠ 0` if it lies in no prime containing `𝔠`. -/
theorem isUnit_mk_of_notMem {𝔠 : Ideal (𝓞 K.F)} (h𝔠 : 𝔠 ≠ ⊥) {u : 𝓞 K.F}
    (h : ∀ v : PrimeF K, 𝔠 ≤ v.asIdeal → u ∉ v.asIdeal) : IsUnit (Ideal.Quotient.mk 𝔠 u) := by
  have htop : Ideal.span {u} ⊔ 𝔠 = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have hm0 : m ≠ ⊥ := fun h0 => h𝔠 (le_bot_iff.1 (h0 ▸ le_sup_right.trans hle))
    exact h ⟨m, hm.isPrime, hm0⟩ (le_sup_right.trans hle)
      (hle (Ideal.mem_sup_left (Ideal.subset_span rfl)))
  have h1 : (1 : 𝓞 K.F) ∈ Ideal.span {u} ⊔ 𝔠 := by rw [htop]; trivial
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 h1
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk 𝔠 b) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk 𝔠), Ideal.Quotient.eq]
  have : u * b - 1 = -c := by rw [← hac]; ring
  rw [this]
  exact neg_mem hc

/-- An element of `F` close to a unit of `𝒪_v` that is not a norm (`v ∈ Ram`) is a unit at `v` and
not a norm. -/
theorem eta_eq_neg_one_of_near (hLS : LocalSymbols K) {v : PrimeF K} (hv : IsRamPrime K v)
    {u₀ : v.adicCompletion K.F} (hu₀ : Valued.v u₀ = 1) (hn : ¬ IsLocalNorm K v u₀) {a : K.F}
    (ha : Valued.v ((a : v.adicCompletion K.F) - u₀) ≤ WithZero.exp (-((fLevel hLS v + 1 : ℕ) : ℤ))) :
    eta K v a = -1 ∧ v.valuation K.F a = 1 := by
  have hlt : WithZero.exp (-((fLevel hLS v + 1 : ℕ) : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; push_cast; omega
  have hle : WithZero.exp (-((fLevel hLS v + 1 : ℕ) : ℤ)) ≤ WithZero.exp (-(fLevel hLS v : ℤ)) := by
    rw [WithZero.exp_le_exp]; push_cast; omega
  have hva : Valued.v (a : v.adicCompletion K.F) = 1 := by
    rw [← hu₀]
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [hu₀]; exact ha.trans_lt hlt
  have hu0 : u₀ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hu₀; exact zero_ne_one hu₀
  have ha0 : (a : v.adicCompletion K.F) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hva; exact zero_ne_one hva
  have hq : IsLocalNorm K v ((a : v.adicCompletion K.F) * u₀⁻¹) := by
    refine fLevel_spec hLS hv ?_
    have e : (a : v.adicCompletion K.F) * u₀⁻¹ - 1 = ((a : v.adicCompletion K.F) - u₀) * u₀⁻¹ := by
      field_simp
    rw [e, map_mul, map_inv₀, hu₀, inv_one, mul_one]
    exact ha.trans hle
  have hmul := ((hLS v).2.2 hv).2.1 ((a : v.adicCompletion K.F) * u₀⁻¹) u₀
    (mul_ne_zero ha0 (inv_ne_zero hu0)) hu0
  rw [inv_mul_cancel_right₀ hu0] at hmul
  refine ⟨?_, by rw [← v.valuedAdicCompletion_eq_valuation']; exact hva⟩
  unfold eta
  rw [if_neg fun h => hn ((hmul.1 h).1 hq)]

/-- **`η_Ram` is not trivial on the units prime to `𝔠`** (Step 4 of Proposition `nc:prop:onecell`:
the two families of main terms are disjoint if `r ≥ 1`). -/
theorem etaRamSurj (hLS : LocalSymbols K) : EtaRamSurj K := by
  intro 𝔠 h𝔠 Rf hRf hne
  obtain ⟨v₀, hv₀⟩ := hne
  have hram : ∀ v ∈ Rf, IsRamPrime K v := fun v hv => by
    have : v ∈ (Rf : Set (PrimeF K)) := hv
    rwa [hRf] at this
  obtain ⟨u₀, hu₀, hn⟩ := ((hLS v₀).2.2 (hram v₀ hv₀)).1
  obtain ⟨y, hy⟩ := exists_integer_near K v₀ hu₀.le (fLevel hLS v₀ + 1)
  have hfin : {v : PrimeF K | v.asIdeal ∣ 𝔠}.Finite := Ideal.finite_factors h𝔠
  set s : Finset (PrimeF K) := Rf ∪ hfin.toFinset with hs
  obtain ⟨u, hu⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s)
    (fun v : PrimeF K => v.asIdeal) (fun v => fLevel hLS v + 1) (fun v _ => v.prime)
    (fun v _ w _ hvw h => hvw (HeightOneSpectrum.ext h))
    (fun v : s => if v.1 = v₀ then y else 1)
  have hv₀s : v₀ ∈ s := Finset.mem_union_left _ hv₀
  -- at `v₀`
  have h0 := hu v₀ hv₀s
  simp only [if_true] at h0
  have hnear : Valued.v ((((u : 𝓞 K.F) : K.F) : v₀.adicCompletion K.F) - u₀) ≤
      WithZero.exp (-((fLevel hLS v₀ + 1 : ℕ) : ℤ)) := by
    have e : (((u : 𝓞 K.F) : K.F) : v₀.adicCompletion K.F) - u₀ =
        ((((u - y : 𝓞 K.F) : 𝓞 K.F) : K.F) : v₀.adicCompletion K.F) +
          ((((y : 𝓞 K.F) : K.F) : v₀.adicCompletion K.F) - u₀) := by
      have : (((u - y : 𝓞 K.F) : 𝓞 K.F) : K.F) = (u : K.F) - (y : K.F) := by push_cast; rfl
      rw [this, coe_sub']; ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ hy)
    rw [v₀.valuedAdicCompletion_eq_valuation']
    show v₀.valuation K.F (algebraMap (𝓞 K.F) K.F (u - y)) ≤ _
    rw [v₀.valuation_of_algebraMap]
    exact (v₀.intValuation_le_pow_iff_mem _ _).2 h0
  obtain ⟨hη₀, hval₀⟩ := eta_eq_neg_one_of_near K hLS (hram v₀ hv₀) hu₀ hn hnear
  -- at the other primes of `s`
  have hother : ∀ v ∈ s, v ≠ v₀ → u - 1 ∈ v.asIdeal ^ (fLevel hLS v + 1) := by
    intro v hv hne
    have := hu v hv
    simpa [hne] using this
  have hnot : ∀ v ∈ s, u ∉ v.asIdeal := by
    intro v hv huv
    by_cases hvv : v = v₀
    · subst hvv
      have : v.valuation K.F (algebraMap (𝓞 K.F) K.F u) < 1 := (v.valuation_lt_one_iff_mem u).2 huv
      exact absurd hval₀ this.ne
    · have h1 : u - 1 ∈ v.asIdeal := by
        have := hother v hv hvv
        rw [pow_succ] at this
        exact Ideal.mul_le_right this
      have h2 : (1 : 𝓞 K.F) ∈ v.asIdeal := by
        have := Ideal.sub_mem _ huv h1
        rwa [sub_sub_cancel] at this
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h2)
  refine ⟨u, isUnit_mk_of_notMem K h𝔠 fun v hv => hnot v ?_, ?_⟩
  · exact Finset.mem_union_right _ (hfin.mem_toFinset.2 (Ideal.dvd_iff_le.2 hv))
  · unfold etaJ
    rw [← Finset.mul_prod_erase Rf _ hv₀, hη₀, Finset.prod_eq_one, mul_one]
    intro v hv
    have hvR := Finset.mem_of_mem_erase hv
    have hvne := Finset.ne_of_mem_erase hv
    unfold eta
    rw [if_pos]
    refine fLevel_spec hLS (hram v hvR) ?_
    have e : (((u : 𝓞 K.F) : K.F) : v.adicCompletion K.F) - 1 =
        ((((u - 1 : 𝓞 K.F) : 𝓞 K.F) : K.F) : v.adicCompletion K.F) := by
      have : (((u - 1 : 𝓞 K.F) : 𝓞 K.F) : K.F) = (u : K.F) - (1 : K.F) := by push_cast; rfl
      rw [this, coe_sub']
      congr 1
    rw [e, v.valuedAdicCompletion_eq_valuation']
    show v.valuation K.F (algebraMap (𝓞 K.F) K.F (u - 1)) ≤ _
    rw [v.valuation_of_algebraMap]
    refine ((v.intValuation_le_pow_iff_mem _ _).2 (hother v (Finset.mem_union_left _ hvR) hvne)).trans ?_
    rw [WithZero.exp_le_exp]; push_cast; omega

end
end EQO
end PartIV
end ArithmeticRigidity
