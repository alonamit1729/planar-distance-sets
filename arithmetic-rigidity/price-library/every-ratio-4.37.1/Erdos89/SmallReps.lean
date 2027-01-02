module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio-4.37.1) for Lean 4.37.1 and its Mathlib (2027-01-02).

public import Erdos89.Packing
public import Erdos89.Gram

@[expose] public section

/-!
# Short simultaneous representatives

Use an integral basis and reduce its coefficients modulo the positive
integer N. For a system of powers of distinct prime ideals one can take
N to be the norm of the product ideal.
-/

noncomputable section
open Finset NumberField IsDedekindDomain
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

/-- A bound for all the basis widths, fixed once K is fixed. -/
def width (K : Type) [Field K] [NumberField K] : ℝ :=
  ∑ σ : K →+* ℂ, ∑ i, ‖emb σ (RingOfIntegers.basis K i)‖

theorem width_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ width K :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

theorem reduce_basis (x : 𝓞 K) {N : ℕ} (hN : 0 < N) :
    ∃ y ∈ box K (width K * N), ∃ z : 𝓞 K, x = y + N * z := by
  let b := RingOfIntegers.basis K
  let c := fun i => (b.repr x) i
  let a := fun i => c i % (N:ℤ)
  let d := fun i => c i / (N:ℤ)
  have h (i) : a i + (N:ℤ) * d i = c i := Int.emod_add_mul_ediv .. 
  have hp : (0:ℤ) < N := by exact_mod_cast hN
  refine ⟨∑ i, (a i : 𝓞 K) * b i,?_,∑ i, (d i : 𝓞 K) * b i,?_⟩
  · apply mem_box.mpr
    intro σ
    rw [map_sum]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ i, ‖emb σ (b i)‖ * N := by
        refine sum_le_sum fun i _ => ?_
        rw [map_mul,map_intCast,norm_mul,Complex.norm_intCast,mul_comm]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have ha : 0 ≤ a i := Int.emod_nonneg (c i) hp.ne'
        rw [abs_of_nonneg (by exact_mod_cast ha : (0:ℝ) ≤ a i)]
        exact_mod_cast (Int.emod_lt_of_pos (c i) hp).le
      _ ≤ _ := by
        rw [← sum_mul]
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact single_le_sum (f := fun τ => ∑ i, ‖emb τ (b i)‖)
          (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ σ)
  · rw [mul_sum,← sum_add_distrib]
    apply (b.sum_repr x).symm.trans
    apply sum_congr rfl
    intro i _
    change c i • b i = _
    rw [zsmul_eq_mul,← h i,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    ring

abbrev Place (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

/-- A coordinate is a prime ideal, with a possibly higher power as modulus. -/
def modulus (e : Place K → ℕ) (p : Place K) := p.asIdeal ^ e p

theorem modulus_ne_zero (e : Place K → ℕ) (p : Place K) : modulus e p ≠ 0 :=
  pow_ne_zero _ p.prime.ne_zero

def normQ (e : Place K → ℕ) (p : Place K) : ℝ := Ideal.absNorm (modulus e p)

theorem normQ_pos (e : Place K → ℕ) (p : Place K) : 0 < normQ e p := by
  apply Nat.cast_pos.mpr
  exact Nat.pos_of_ne_zero fun h => modulus_ne_zero e p (Ideal.absNorm_eq_zero_iff.mp h)

theorem one_le_normQ (e : Place K → ℕ) (p : Place K) : 1 ≤ normQ e p := by
  have hh := Nat.cast_pos.mp (normQ_pos e p)
  unfold normQ
  exact_mod_cast (show 1 ≤ Ideal.absNorm (modulus e p) from hh)

def Res (e : Place K → ℕ) (p : Place K) := 𝓞 K ⧸ modulus e p

instance (e : Place K → ℕ) (p : Place K) : CommRing (Res e p) :=
  inferInstanceAs (CommRing (𝓞 K ⧸ modulus e p))

instance (e : Place K → ℕ) (p : Place K) : Fintype (Res e p) :=
  @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot _ (modulus_ne_zero e p))

theorem card_res (e : Place K → ℕ) (p : Place K) :
    (Fintype.card (Res e p) : ℝ) = normQ e p := by
  rw [← Nat.card_eq_fintype_card]
  unfold normQ Res
  rw [Ideal.absNorm_eq_natCard]

def residue (e : Place K → ℕ) (p : Place K) (x : 𝓞 K) : Res e p :=
  Ideal.Quotient.mk (modulus e p) x

theorem residue_add (e : Place K → ℕ) (p : Place K) (x y : 𝓞 K) :
    residue e p (x+y) = residue e p x + residue e p y :=
  map_add (Ideal.Quotient.mk _) _ _

theorem residue_eq (e : Place K → ℕ) (p : Place K) (x y : 𝓞 K) :
    residue e p x = residue e p y ↔ x-y ∈ modulus e p := Ideal.Quotient.eq

theorem prod_normQ (e : Place K → ℕ) (S : Finset (Place K)) :
    ∏ i ∈ S, normQ e i = (Ideal.absNorm (∏ i ∈ S, modulus e i) : ℝ) := by
  rw [map_prod,Nat.cast_prod]
  rfl

theorem exists_short_rep (e : Place K → ℕ) (S : Finset (Place K))
    (a : Sieve.Tuple (Res e) S) :
    ∃ y ∈ box K (width K * ∏ i ∈ S, normQ e i), ∀ i : S, residue e i y = a i := by
  have hcop : Pairwise (Function.onFun IsCoprime (fun i : S => modulus e i)) :=
    fun i j hij => HeightOneSpectrum.isCoprime_pow_of_ne _ _ (fun h => hij (Subtype.ext h)) _ _
  obtain ⟨x,hx⟩ := Ideal.pi_quotient_surjective hcop a
  let I := ∏ i ∈ S, modulus e i
  have hN : 0 < Ideal.absNorm I := by
    exact Nat.pos_of_ne_zero fun h => (prod_ne_zero_iff.mpr fun i _ => modulus_ne_zero e i)
      (show I = 0 from Ideal.absNorm_eq_zero_iff.mp h)
  obtain ⟨y,hy,z,hz⟩ := reduce_basis x hN
  rw [prod_normQ]
  refine ⟨y,hy,fun i => ?_⟩
  apply Eq.trans _ (hx i)
  apply (residue_eq e i _ _).mpr
  have hi : I ≤ modulus e i := Ideal.dvd_iff_le.mp (dvd_prod_of_mem _ i.property)
  apply hi
  rw [hz, show y - (y + (Ideal.absNorm I : 𝓞 K) * z) =
    -((Ideal.absNorm I : 𝓞 K) * z) by ring]
  exact I.neg_mem (I.mul_mem_right _ (Ideal.absNorm_mem I))

end Erdos89.Lattice
