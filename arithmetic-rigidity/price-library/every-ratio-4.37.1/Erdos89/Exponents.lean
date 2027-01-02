module

public import Erdos89.Conjugation

@[expose] public section

/-!
# Finitely many exponent patterns for a given length

Large primes in a fixed length ideal have bounded total multiplicity.
All medium exchanged pairs have forced allocations after sieving. Thus
the remaining data fit on a bounded set of primes with bounded exponents.
-/

noncomputable section
open Finset NumberField Erdos89.Sieve
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

open scoped nonZeroDivisors

theorem sizeI_of_dvd {J : NZ K} {I : Ideal (𝓞 K)} (hd : I ∣ J.val) :
    (Ideal.absNorm I : ℝ) ≤ sizeI J :=
  Nat.cast_le.mpr (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors J)
    (map_dvd Ideal.absNorm hd))

theorem ord_log_le (J : NZ K) (p : Place K) :
    (ord p J.val:ℝ) * Real.log (primeSize p) ≤ Real.log (sizeI J) := by
  have hh := sizeI_of_dvd (J := J) (pow_multiplicity_dvd p.asIdeal J.val)
  rw [map_pow,Nat.cast_pow] at hh
  rw [← Real.log_pow]
  exact Real.log_le_log (pow_pos (primeSize_pos _) _) hh

theorem ord_ext {I J : Ideal (𝓞 K)} (hi : I ≠ 0) (hj : J ≠ 0) (h : ∀ p, ord p I = ord p J) :
    I = J := by
  refine (Ideal.finprod_heightOneSpectrum_pow_multiplicity hi).symm.trans
    (Eq.trans ?_ (Ideal.finprod_heightOneSpectrum_pow_multiplicity hj))
  exact finprod_congr (fun p => congrArg (p.asIdeal ^ ·) (h p))

def large (J : NZ K) (Y : ℝ) := (places K (sizeI J)).filter
  (fun p => Y < Real.log (primeSize p) ∧ p.asIdeal ∣ J.val)

theorem mem_large {p : Place K} {J : NZ K} {Y : ℝ} :
    p ∈ large J Y ↔ Y < Real.log (primeSize p) ∧ p.asIdeal ∣ J.val := by
  rw [large,mem_filter,mem_places]
  exact ⟨And.right,fun h => ⟨sizeI_of_dvd h.2,h⟩⟩

theorem card_large {J : NZ K} {Y : ℝ} {m : ℕ} (hy : 0 < Y)
    (h : Real.log (sizeI J) ≤ m * Y) : (large J Y).card ≤ m := by
  have hf : (large J Y).filter (fun p => p.asIdeal ∣ J.val) = large J Y :=
    filter_true_of_mem (fun p hp => (mem_large.mp hp).2)
  have hh := sum_log_primes_dvd J (large J Y)
  rw [hf] at hh
  have ha := sum_le_sum (s := large J Y) (fun p hp => (mem_large.mp hp).1.le)
  rw [sum_const,nsmul_eq_mul] at ha
  exact Nat.cast_le (α:=ℝ) |>.mp ((mul_le_mul_iff_left₀ hy).mp ((ha.trans hh).trans h))

def markers (τ : Exchange K) (E : ℕ) (J : NZ K) (Y : ℝ) :=
  large J Y ∪ (τ.side Y ∩ places K (2^E))

structure Compatible (τ : Exchange K) (E : ℕ) (J : NZ K) (Y : ℝ)
    (I : Ideal (𝓞 K)) : Prop where
  nz : I ≠ 0
  ord_eq : ∀ p, ord p J.val = ord p I + ord (τ.act p) I
  clean : ∀ p ∈ τ.side Y, ord p I < powers E p

variable {τ : Exchange K} {E : ℕ} {J : NZ K} {Y : ℝ} {I I' : Ideal (𝓞 K)}

theorem Compatible.bound (hi : Compatible τ E J Y I) {m : ℕ} (hy : 0 < Y)
    (h : Real.log (sizeI J) ≤ m * Y) (p) (hp : p ∈ markers τ E J Y) :
    ord p I < m+E+1 := by
  rcases mem_union.mp hp with hp|hp
  · have hh : (ord p J.val:ℝ) * Y ≤ m * Y :=
      ((mul_le_mul_of_nonneg_left (mem_large.mp hp).1.le
        (Nat.cast_nonneg _)).trans (ord_log_le J p)).trans h
    have h1 := Nat.cast_le (α:=ℝ) |>.mp ((mul_le_mul_iff_left₀ hy).mp hh)
    rw [hi.ord_eq] at h1
    omega
  · obtain ⟨hs,hx⟩ := mem_inter.mp hp
    have hh := hi.clean p hs
    rw [powers,if_pos (mem_places.mp hx)] at hh
    omega

theorem Compatible.unique (hi : Compatible τ E J Y I) (hi' : Compatible τ E J Y I')
    (hs : ∀ p ∈ markers τ E J Y, ord p I = ord p I') : I = I' := by
  have he (p) (hp : p ∈ τ.side Y) : ord p I = ord p I' := by
    by_cases h : primeSize p ≤ 2^E
    · exact hs p (mem_union_right _ (mem_inter.mpr ⟨hp,mem_places.mpr h⟩))
    have ha := hi.clean p hp
    have hb := hi'.clean p hp
    rw [powers,if_neg h] at ha hb
    omega
  apply ord_ext hi.nz hi'.nz
  intro p
  have ha := hi.ord_eq p
  have hb := hi'.ord_eq p
  by_cases hp : Real.log (primeSize p) ≤ Y
  · rcases τ.cases hp with h|h|h
    · exact he p h
    · rw [h] at ha hb
      omega
    · have hh := he _ h
      omega
  · by_cases hd : p.asIdeal ∣ J.val
    · exact hs p (mem_union_left _ (mem_large.mpr ⟨lt_of_not_ge hp,hd⟩))
    have hz : ord p J.val = 0 := multiplicity_eq_zero_of_not_dvd hd
    omega

def possibilities (K : Type) [Field K] [NumberField K] (m E : ℕ) :=
  (m+E+1)^(m+(places K (2^E)).card)

theorem card_compatible {m : ℕ} (hy : 0 < Y) (h : Real.log (sizeI J) ≤ m * Y)
    {S : Finset (Ideal (𝓞 K))} (hs : ∀ I ∈ S, Compatible τ E J Y I) :
    S.card ≤ possibilities K m E := by
  let T := markers τ E J Y
  let f : S → T → Fin (m+E+1) := fun I p =>
    ⟨ord p.val I.val,(hs _ I.property).bound hy h _ p.property⟩
  have hf : Function.Injective f := by
    intro I I' he
    exact Subtype.ext ((hs _ I.property).unique (hs _ I'.property)
      (fun p hp => congrArg Fin.val (congrFun he ⟨p,hp⟩)))
  have hh := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hh
  have ht : T.card ≤ m+(places K (2^E)).card :=
    (card_union_le ..).trans (Nat.add_le_add (card_large hy h) (card_le_card inter_subset_right))
  exact hh.trans (Nat.pow_le_pow_right (Nat.succ_pos _) ht)

end Erdos89.Lattice
