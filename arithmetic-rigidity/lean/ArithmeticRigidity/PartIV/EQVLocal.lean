/-
# Part IV: a character of `(𝒪_F/𝔮)^×` is a local character (`EQV.PhiLocal`)

Paper: `hexagon/part4.tex`, Step 2 of the proof of Proposition `nc:prop:onecell` ("`α = φ η_J` is
a local character on `V ∪ J`"), used there without proof. See `EQVFinal.lean`.

`phiLocal K : PhiLocal K` (no hypothesis; axioms `propext`, `Classical.choice`, `Quot.sound`): for
a nonzero ideal `𝔮` with set `V` of prime divisors and a character `φ` of `(𝒪_F/𝔮)^×` there is a
local character `φ_V` on `V` (continuous characters of finite order of the `F_v^×`, `v ∈ V`) with
`φ_V(a) = φ(a mod 𝔮)` for `a ∈ 𝒪_F` prime to `𝔮`.

Construction: `k` with `(∏_{v ∈ V} 𝔭_v)^k ⊆ 𝔮` (`prodP_pow_le`), so that congruences modulo all
`𝔭_v^k` give congruences modulo `𝔮` (`mk_eq_of`); a uniformizer `ϖ_v ∈ F` and the unit part
`x ϖ_v^{-ord x}` of `x ∈ F_v^×` (`uPart`); `c_v(x) ∈ 𝒪_F` congruent to the unit part of `x` modulo
`𝔭_v^k 𝒪_v` and to `1` modulo `𝔭_w^k`, `w ∈ V ∖ {v}` (`cOf`: density of `𝒪_F` in `𝒪_v` and the
Chinese remainder theorem); `φ_v(x) = φ(c_v(x) mod 𝔮)` (`fHom`, `phiChar`). `φ_v` is trivial on
`1 + 𝔭_v^k 𝒪_v`, hence continuous; its order divides `#(𝒪_F/𝔮)^×`.
-/
import ArithmeticRigidity.PartIV.EQVBridge

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQV

open PartIII EQ EQS EQO EQW

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField}

/-! ## 1. Congruences modulo `𝔮` from congruences modulo the `𝔭_v^k`, `v ∈ V` -/

/-- An exponent `k ≥ 1` with `(∏_{v ∈ V} 𝔭_v)^k ⊆ 𝔮`. -/
def kExp (𝔮 : Ideal (𝓞 K.F)) : ℕ :=
  Multiset.card (UniqueFactorizationMonoid.normalizedFactors 𝔮) + 1

theorem pow_card_le_prod (P : Ideal (𝓞 K.F)) (s : Multiset (Ideal (𝓞 K.F)))
    (h : ∀ p ∈ s, P ≤ p) : P ^ Multiset.card s ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    rw [Multiset.card_cons, Multiset.prod_cons, pow_succ']
    exact Ideal.mul_mono (h p (Multiset.mem_cons_self p s))
      (ih fun q hq => h q (Multiset.mem_cons_of_mem hq))

theorem prodP_pow_le {𝔮 : Ideal (𝓞 K.F)} (h𝔮 : 𝔮 ≠ ⊥) {V : Finset (PrimeF K)}
    (hV : ∀ v : PrimeF K, 𝔮 ≤ v.asIdeal ↔ v ∈ V) : prodP K V ^ kExp 𝔮 ≤ 𝔮 := by
  have h1 : ∀ p ∈ UniqueFactorizationMonoid.normalizedFactors 𝔮, prodP K V ≤ p := by
    intro p hp
    have hpr := UniqueFactorizationMonoid.prime_of_normalized_factor p hp
    have hle : 𝔮 ≤ p := Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp)
    have hv : (⟨p, Ideal.isPrime_of_prime hpr, hpr.ne_zero⟩ : PrimeF K) ∈ V := (hV _).1 hle
    exact Ideal.prod_le_inf.trans (Finset.inf_le hv)
  calc prodP K V ^ kExp 𝔮 ≤ prodP K V ^ Multiset.card (UniqueFactorizationMonoid.normalizedFactors 𝔮) :=
        Ideal.pow_le_pow_right (Nat.le_succ _)
    _ ≤ (UniqueFactorizationMonoid.normalizedFactors 𝔮).prod := pow_card_le_prod _ _ h1
    _ = 𝔮 := Ideal.prod_normalizedFactors_eq_self h𝔮

theorem mk_eq_of {𝔮 : Ideal (𝓞 K.F)} (h𝔮 : 𝔮 ≠ ⊥) {V : Finset (PrimeF K)}
    (hV : ∀ v : PrimeF K, 𝔮 ≤ v.asIdeal ↔ v ∈ V) {a a' : 𝓞 K.F}
    (h : ∀ w ∈ V, a - a' ∈ w.asIdeal ^ kExp 𝔮) :
    Ideal.Quotient.mk 𝔮 a = Ideal.Quotient.mk 𝔮 a' := by
  rw [Ideal.Quotient.eq]
  apply prodP_pow_le h𝔮 hV
  unfold prodP
  rw [← Finset.prod_pow, ← IsDedekindDomain.HeightOneSpectrum.inf_pow_eq_prod V
    (fun _ => kExp 𝔮) (fun w : PrimeF K => w) (fun w _ w' _ hne => hne)]
  rw [Submodule.mem_finsetInf]
  exact h

/-! ## 2. Valuations, unit parts -/

theorem mem_pow_iff (v : PrimeF K) (k : ℕ) (a : 𝓞 K.F) :
    a ∈ v.asIdeal ^ k ↔
      Valued.v (FinitePlace.embedding v ((a : 𝓞 K.F) : K.F)) ≤ WithZero.exp (-(k : ℤ)) := by
  rw [EQC.val_emb]
  show _ ↔ v.valuation K.F (algebraMap (𝓞 K.F) K.F a) ≤ _
  rw [v.valuation_of_algebraMap]
  exact (v.intValuation_le_pow_iff_mem a k).symm

theorem val_int_le (v : PrimeF K) (a : 𝓞 K.F) :
    Valued.v (FinitePlace.embedding v ((a : 𝓞 K.F) : K.F)) ≤ 1 := by
  rw [EQC.val_emb]
  exact v.valuation_le_one a

/-- A uniformizer of `v` in `F`, as a unit of `F_v`. -/
def piU (v : PrimeF K) : (v.adicCompletion K.F)ˣ :=
  Units.mk0 (FinitePlace.embedding v (v.valuation_exists_uniformizer K.F).choose) (by
    intro h
    have h1 := (v.valuation_exists_uniformizer K.F).choose_spec
    rw [← EQC.val_emb, h, map_zero] at h1
    exact WithZero.exp_ne_zero h1.symm)

theorem val_piU (v : PrimeF K) :
    Valued.v ((piU v : (v.adicCompletion K.F)ˣ) : v.adicCompletion K.F) = WithZero.exp (-1 : ℤ) := by
  unfold piU
  rw [Units.val_mk0, EQC.val_emb]
  exact (v.valuation_exists_uniformizer K.F).choose_spec

/-- The unit part `x ϖ^{-ord x}` of `x ∈ F_v^×`. -/
def uPart (v : PrimeF K) (x : (v.adicCompletion K.F)ˣ) : (v.adicCompletion K.F)ˣ :=
  x * piU v ^ (WithZero.log (Valued.v (x : v.adicCompletion K.F)))

theorem val_ne_zero (v : PrimeF K) (x : (v.adicCompletion K.F)ˣ) :
    Valued.v (x : v.adicCompletion K.F) ≠ 0 := (Valuation.ne_zero_iff _).2 x.ne_zero

theorem val_uPart (v : PrimeF K) (x : (v.adicCompletion K.F)ˣ) :
    Valued.v ((uPart v x : (v.adicCompletion K.F)ˣ) : v.adicCompletion K.F) = 1 := by
  unfold uPart
  rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, val_piU, ← WithZero.exp_zsmul]
  nth_rewrite 1 [← WithZero.exp_log (val_ne_zero v x)]
  rw [← WithZero.exp_add, ← WithZero.exp_zero]
  congr 1
  simp

theorem uPart_mul (v : PrimeF K) (x y : (v.adicCompletion K.F)ˣ) :
    uPart v (x * y) = uPart v x * uPart v y := by
  unfold uPart
  rw [Units.val_mul, map_mul, WithZero.log_mul (val_ne_zero v x) (val_ne_zero v y), zpow_add,
    mul_mul_mul_comm]

theorem uPart_of_val {v : PrimeF K} {x : (v.adicCompletion K.F)ˣ}
    (h : Valued.v (x : v.adicCompletion K.F) = 1) : uPart v x = x := by
  unfold uPart
  rw [h, WithZero.log_one, zpow_zero, mul_one]

/-! ## 3. The integer `c_v(x)`: `≡ x ϖ^{-ord x}` at `v`, `≡ 1` at the other primes of `V` -/

theorem exists_approx (V : Finset (PrimeF K)) (v : PrimeF K) (k : ℕ) {u : v.adicCompletion K.F}
    (hu : Valued.v u ≤ 1) :
    ∃ a : 𝓞 K.F, Valued.v (FinitePlace.embedding v ((a : 𝓞 K.F) : K.F) - u) ≤
        WithZero.exp (-(k : ℤ)) ∧ ∀ w ∈ V, w ≠ v → a - 1 ∈ w.asIdeal ^ k := by
  obtain ⟨a₀, ha₀⟩ := EQC.exists_int_approx v hu k
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := insert v V)
    (fun w : PrimeF K => w.asIdeal) (fun _ => k) (fun w _ => w.prime)
    (fun w _ w' _ hne heq => hne (HeightOneSpectrum.ext heq))
    (fun i => if i.1 = v then a₀ else 1)
  refine ⟨y, ?_, fun w hw hwv => ?_⟩
  · have h1 := hy v (Finset.mem_insert_self v V)
    simp only [if_true] at h1
    have h2 := (mem_pow_iff v k (y - a₀)).1 h1
    have e : FinitePlace.embedding v ((y : 𝓞 K.F) : K.F) - u =
        FinitePlace.embedding v (((y - a₀ : 𝓞 K.F) : 𝓞 K.F) : K.F) +
          (FinitePlace.embedding v ((a₀ : 𝓞 K.F) : K.F) - u) := by
      show FinitePlace.embedding v (algebraMap (𝓞 K.F) K.F y) - u =
        FinitePlace.embedding v (algebraMap (𝓞 K.F) K.F (y - a₀)) +
          (FinitePlace.embedding v (algebraMap (𝓞 K.F) K.F a₀) - u)
      rw [map_sub, map_sub]; ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le h2 ha₀)
  · have h1 := hy w (Finset.mem_insert_of_mem hw)
    simpa [hwv] using h1

/-- `c_v(x) ∈ 𝒪_F`. -/
def cOf (𝔮 : Ideal (𝓞 K.F)) (V : Finset (PrimeF K)) (v : PrimeF K)
    (x : (v.adicCompletion K.F)ˣ) : 𝓞 K.F :=
  (exists_approx V v (kExp 𝔮) (val_uPart v x).le).choose

theorem cOf_spec (𝔮 : Ideal (𝓞 K.F)) (V : Finset (PrimeF K)) (v : PrimeF K)
    (x : (v.adicCompletion K.F)ˣ) :
    Valued.v (FinitePlace.embedding v ((cOf 𝔮 V v x : 𝓞 K.F) : K.F) -
        ((uPart v x : (v.adicCompletion K.F)ˣ) : v.adicCompletion K.F)) ≤
      WithZero.exp (-(kExp 𝔮 : ℤ)) ∧ ∀ w ∈ V, w ≠ v → cOf 𝔮 V v x - 1 ∈ w.asIdeal ^ kExp 𝔮 :=
  (exists_approx V v (kExp 𝔮) (val_uPart v x).le).choose_spec

/-- The class of `c_v(x)` modulo `𝔮` is determined by its two properties. -/
theorem mk_cOf {𝔮 : Ideal (𝓞 K.F)} (h𝔮 : 𝔮 ≠ ⊥) {V : Finset (PrimeF K)}
    (hV : ∀ v : PrimeF K, 𝔮 ≤ v.asIdeal ↔ v ∈ V) (v : PrimeF K) (x : (v.adicCompletion K.F)ˣ)
    {b : 𝓞 K.F}
    (hb1 : Valued.v (FinitePlace.embedding v ((b : 𝓞 K.F) : K.F) -
        ((uPart v x : (v.adicCompletion K.F)ˣ) : v.adicCompletion K.F)) ≤
      WithZero.exp (-(kExp 𝔮 : ℤ)))
    (hb2 : ∀ w ∈ V, w ≠ v → b - 1 ∈ w.asIdeal ^ kExp 𝔮) :
    Ideal.Quotient.mk 𝔮 (cOf 𝔮 V v x) = Ideal.Quotient.mk 𝔮 b := by
  apply mk_eq_of h𝔮 hV
  intro w hw
  obtain ⟨h1, h2⟩ := cOf_spec 𝔮 V v x
  by_cases hwv : w = v
  · subst hwv
    rw [mem_pow_iff]
    have e : FinitePlace.embedding w (((cOf 𝔮 V w x - b : 𝓞 K.F) : 𝓞 K.F) : K.F) =
        (FinitePlace.embedding w ((cOf 𝔮 V w x : 𝓞 K.F) : K.F) -
          ((uPart w x : (w.adicCompletion K.F)ˣ) : w.adicCompletion K.F)) -
        (FinitePlace.embedding w ((b : 𝓞 K.F) : K.F) -
          ((uPart w x : (w.adicCompletion K.F)ˣ) : w.adicCompletion K.F)) := by
      show FinitePlace.embedding w (algebraMap (𝓞 K.F) K.F (cOf 𝔮 V w x - b)) =
        (FinitePlace.embedding w (algebraMap (𝓞 K.F) K.F (cOf 𝔮 V w x)) - _) -
          (FinitePlace.embedding w (algebraMap (𝓞 K.F) K.F b) - _)
      rw [map_sub, map_sub]; ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le h1 hb1)
  · have h3 := Ideal.sub_mem _ (h2 w hw hwv) (hb2 w hw hwv)
    have e : cOf 𝔮 V v x - b = cOf 𝔮 V v x - 1 - (b - 1) := by ring
    rw [e]; exact h3

theorem nhds_one_mem (v : PrimeF K) (f : ℕ) :
    {u : (v.adicCompletion K.F)ˣ |
      Valued.v ((u : v.adicCompletion K.F) - 1) < WithZero.exp (-(f : ℤ))} ∈
      𝓝 (1 : (v.adicCompletion K.F)ˣ) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K.F
  have hx0 : Valued.v (FinitePlace.embedding v (π ^ f)) = WithZero.exp (-(f : ℤ)) := by
    rw [EQC.val_emb, map_pow, hπ, ← WithZero.exp_nsmul]
    simp
  have hne : (Valued.v : Valuation (v.adicCompletion K.F) _).restrict
      (FinitePlace.embedding v (π ^ f)) ≠ 0 := by
    intro h
    have := congrArg MonoidWithZeroHom.ValueGroup₀.embedding h
    rw [Valuation.embedding_restrict, hx0, map_zero] at this
    exact WithZero.exp_ne_zero this
  have h1 : {y : v.adicCompletion K.F | Valued.v (y - 1) < WithZero.exp (-(f : ℤ))} ∈
      𝓝 (1 : v.adicCompletion K.F) := by
    rw [Valued.mem_nhds]
    refine ⟨Units.mk0 _ hne, fun y hy => ?_⟩
    have hy' := (Valuation.restrict_lt_iff_lt_embedding _).1 hy
    rw [Units.val_mk0, Valuation.embedding_restrict, hx0] at hy'
    exact hy'
  exact (Units.continuous_val.continuousAt (x := (1 : (v.adicCompletion K.F)ˣ))).preimage_mem_nhds h1

/-! ## 4. The local character -/

/-- `x ↦ φ(c_v(x) mod 𝔮)` on `F_v^×`. -/
def fHom {𝔮 : Ideal (𝓞 K.F)} (h𝔮 : 𝔮 ≠ ⊥) {V : Finset (PrimeF K)}
    (hV : ∀ v : PrimeF K, 𝔮 ≤ v.asIdeal ↔ v ∈ V) (φ : MulChar (𝓞 K.F ⧸ 𝔮) ℂ) (v : PrimeF K) :
    (v.adicCompletion K.F)ˣ →* ℂ where
  toFun x := φ (Ideal.Quotient.mk 𝔮 (cOf 𝔮 V v x))
  map_one' := by
    show φ (Ideal.Quotient.mk 𝔮 (cOf 𝔮 V v 1)) = 1
    rw [mk_cOf h𝔮 hV v 1 (b := 1) ?_ ?_, map_one, map_one]
    · rw [uPart_of_val (by rw [Units.val_one, map_one])]
      have : FinitePlace.embedding v (((1 : 𝓞 K.F)) : K.F) -
          ((1 : (v.adicCompletion K.F)ˣ) : v.adicCompletion K.F) = 0 := by simp
      rw [this, map_zero]
      simp
    · intro w _ _
      simp
  map_mul' x y := by
    show φ (Ideal.Quotient.mk 𝔮 (cOf 𝔮 V v (x * y))) =
      φ (Ideal.Quotient.mk 𝔮 (cOf 𝔮 V v x)) * φ (Ideal.Quotient.mk 𝔮 (cOf 𝔮 V v y))
    rw [mk_cOf h𝔮 hV v (x * y) (b := cOf 𝔮 V v x * cOf 𝔮 V v y) ?_ ?_, map_mul, map_mul]
    · obtain ⟨hx1, -⟩ := cOf_spec 𝔮 V v x
      obtain ⟨hy1, -⟩ := cOf_spec 𝔮 V v y
      rw [uPart_mul, Units.val_mul]
      have e : FinitePlace.embedding v (((cOf 𝔮 V v x * cOf 𝔮 V v y : 𝓞 K.F) : 𝓞 K.F) : K.F) -
          ((uPart v x : (v.adicCompletion K.F)ˣ) : v.adicCompletion K.F) *
            ((uPart v y : (v.adicCompletion K.F)ˣ) : v.adicCompletion K.F) =
          FinitePlace.embedding v ((cOf 𝔮 V v x : 𝓞 K.F) : K.F) *
            (FinitePlace.embedding v ((cOf 𝔮 V v y : 𝓞 K.F) : K.F) -
              ((uPart v y : (v.adicCompletion K.F)ˣ) : v.adicCompletion K.F)) +
          ((uPart v y : (v.adicCompletion K.F)ˣ) : v.adicCompletion K.F) *
            (FinitePlace.embedding v ((cOf 𝔮 V v x : 𝓞 K.F) : K.F) -
              ((uPart v x : (v.adicCompletion K.F)ˣ) : v.adicCompletion K.F)) := by
        show FinitePlace.embedding v (algebraMap (𝓞 K.F) K.F (cOf 𝔮 V v x * cOf 𝔮 V v y)) - _ =
          FinitePlace.embedding v (algebraMap (𝓞 K.F) K.F (cOf 𝔮 V v x)) *
            (FinitePlace.embedding v (algebraMap (𝓞 K.F) K.F (cOf 𝔮 V v y)) - _) + _ *
            (FinitePlace.embedding v (algebraMap (𝓞 K.F) K.F (cOf 𝔮 V v x)) - _)
        rw [map_mul, map_mul]; ring
      rw [e]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        calc _ ≤ 1 * WithZero.exp (-(kExp 𝔮 : ℤ)) := mul_le_mul' (val_int_le v _) hy1
          _ = _ := one_mul _
      · rw [map_mul, val_uPart, one_mul]
        exact hx1
    · intro w hw hwv
      have h1 := (cOf_spec 𝔮 V v x).2 w hw hwv
      have h2 := (cOf_spec 𝔮 V v y).2 w hw hwv
      have e : cOf 𝔮 V v x * cOf 𝔮 V v y - 1 =
          cOf 𝔮 V v x * (cOf 𝔮 V v y - 1) + (cOf 𝔮 V v x - 1) := by ring
      rw [e]
      exact add_mem (Ideal.mul_mem_left _ _ h2) h1

theorem fHom_apply {𝔮 : Ideal (𝓞 K.F)} (h𝔮 : 𝔮 ≠ ⊥) {V : Finset (PrimeF K)}
    (hV : ∀ v : PrimeF K, 𝔮 ≤ v.asIdeal ↔ v ∈ V) (φ : MulChar (𝓞 K.F ⧸ 𝔮) ℂ) (v : PrimeF K)
    (x : (v.adicCompletion K.F)ˣ) :
    fHom h𝔮 hV φ v x = φ (Ideal.Quotient.mk 𝔮 (cOf 𝔮 V v x)) := rfl

/-- **The local character `φ_V`** of a character `φ` of `(𝒪_F/𝔮)^×`. -/
def phiChar {𝔮 : Ideal (𝓞 K.F)} (h𝔮 : 𝔮 ≠ ⊥) {V : Finset (PrimeF K)}
    (hV : ∀ v : PrimeF K, 𝔮 ≤ v.asIdeal ↔ v ∈ V) (φ : MulChar (𝓞 K.F ⧸ 𝔮) ℂ) :
    LocalChar K V where
  comp v := (fHom h𝔮 hV φ v).toHomUnits
  cont v _ := by
    apply continuous_of_continuousAt_one
    have hmem := nhds_one_mem v (kExp 𝔮)
    refine ContinuousAt.congr (f := fun _ => 1) continuousAt_const ?_
    filter_upwards [hmem] with x hx
    symm
    apply Units.ext
    rw [MonoidHom.coe_toHomUnits, Units.val_one, fHom_apply]
    have hle : WithZero.exp (-(kExp 𝔮 : ℤ)) ≤ 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    have hv1 : Valued.v (x : v.adicCompletion K.F) = 1 := by
      have := Valuation.map_one_add_of_lt (v := (Valued.v : Valuation (v.adicCompletion K.F) _))
        (x := (x : v.adicCompletion K.F) - 1) (lt_of_lt_of_le hx hle)
      rwa [add_sub_cancel] at this
    rw [mk_cOf h𝔮 hV v x (b := 1) ?_ ?_, map_one, map_one]
    · rw [uPart_of_val hv1]
      have : FinitePlace.embedding v (((1 : 𝓞 K.F)) : K.F) - (x : v.adicCompletion K.F) =
          1 - (x : v.adicCompletion K.F) := by simp
      rw [this, Valuation.map_sub_swap]
      exact hx.le
    · intro w _ _
      simp
  finOrder v _ := by
    have : Finite (𝓞 K.F ⧸ 𝔮) := Ideal.finiteQuotientOfFreeOfNeBot _ h𝔮
    refine ⟨Nat.card (𝓞 K.F ⧸ 𝔮)ˣ, Nat.card_pos, ?_⟩
    refine MonoidHom.ext fun x => Units.ext ?_
    rw [MonoidHom.pow_apply, MonoidHom.one_apply, Units.val_pow_eq_pow_val,
      MonoidHom.coe_toHomUnits, Units.val_one, fHom_apply]
    have hne : φ (Ideal.Quotient.mk 𝔮 (cOf 𝔮 V v x)) ≠ 0 :=
      ((fHom h𝔮 hV φ v).toHomUnits x).ne_zero
    have hu : IsUnit (Ideal.Quotient.mk 𝔮 (cOf 𝔮 V v x)) := by
      by_contra h
      exact hne (φ.map_nonunit h)
    obtain ⟨g, hg⟩ := hu
    rw [← hg, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one, map_one]

theorem phiChar_eval {𝔮 : Ideal (𝓞 K.F)} (h𝔮 : 𝔮 ≠ ⊥) {V : Finset (PrimeF K)}
    (hV : ∀ v : PrimeF K, 𝔮 ≤ v.asIdeal ↔ v ∈ V) (φ : MulChar (𝓞 K.F ⧸ 𝔮) ℂ) (ν : K.Fˣ)
    (a : 𝓞 K.F) (ha : ((a : 𝓞 K.F) : K.F) = (ν : K.F)) (hu : IsUnit (Ideal.Quotient.mk 𝔮 a)) :
    (phiChar h𝔮 hV φ).eval K ν = φ (Ideal.Quotient.mk 𝔮 a) := by
  unfold LocalChar.eval
  have h1 : ∀ v ∈ V, (((phiChar h𝔮 hV φ).comp v
      (Units.map (FinitePlace.embedding v).toMonoidHom ν) : ℂˣ) : ℂ) =
      φ (Ideal.Quotient.mk 𝔮 (cOf 𝔮 V v (Units.map (FinitePlace.embedding v).toMonoidHom ν))) :=
    fun v _ => rfl
  rw [Finset.prod_congr rfl h1, ← map_prod, ← map_prod]
  congr 1
  apply mk_eq_of h𝔮 hV
  intro w hw
  rw [← Ideal.Quotient.eq, map_prod, Finset.prod_eq_single w]
  · rw [Ideal.Quotient.eq, mem_pow_iff]
    obtain ⟨h2, -⟩ := cOf_spec 𝔮 V w (Units.map (FinitePlace.embedding w).toMonoidHom ν)
    have hnot : a ∉ w.asIdeal := EQC.not_mem_of_isUnit ((hV w).2 hw) hu
    have hval : Valued.v ((Units.map (FinitePlace.embedding w).toMonoidHom ν :
        (w.adicCompletion K.F)ˣ) : w.adicCompletion K.F) = 1 := by
      show Valued.v (FinitePlace.embedding w (ν : K.F)) = 1
      rw [EQC.val_emb, ← ha]
      show w.valuation K.F (algebraMap (𝓞 K.F) K.F a) = 1
      rw [w.valuation_of_algebraMap]
      exact le_antisymm (w.intValuation_le_one a)
        (not_lt.1 fun h => hnot ((w.intValuation_lt_one_iff_mem a).1 h))
    rw [uPart_of_val hval] at h2
    have e : FinitePlace.embedding w (((cOf 𝔮 V w
        (Units.map (FinitePlace.embedding w).toMonoidHom ν) - a : 𝓞 K.F) : 𝓞 K.F) : K.F) =
        FinitePlace.embedding w ((cOf 𝔮 V w
          (Units.map (FinitePlace.embedding w).toMonoidHom ν) : 𝓞 K.F) : K.F) -
        ((Units.map (FinitePlace.embedding w).toMonoidHom ν :
          (w.adicCompletion K.F)ˣ) : w.adicCompletion K.F) := by
      show FinitePlace.embedding w (algebraMap (𝓞 K.F) K.F (cOf 𝔮 V w _ - a)) =
        FinitePlace.embedding w (algebraMap (𝓞 K.F) K.F (cOf 𝔮 V w _)) -
          FinitePlace.embedding w (ν : K.F)
      rw [map_sub, map_sub, ← ha]
    rw [e]
    exact h2
  · intro v hv hvw
    rw [← map_one (Ideal.Quotient.mk (w.asIdeal ^ kExp 𝔮)), Ideal.Quotient.eq]
    exact (cOf_spec 𝔮 V v _).2 w hw (Ne.symm hvw)
  · intro h
    exact absurd hw h

/-- **A character of `(𝒪_F/𝔮)^×` is a local character on the primes dividing `𝔮`.** -/
theorem phiLocal (K : CField) : PhiLocal K := fun _ h𝔮 _ hV φ =>
  ⟨phiChar h𝔮 hV φ, fun ν a ha hu => phiChar_eval h𝔮 hV φ ν a ha hu⟩

end
end EQV
end PartIV
end ArithmeticRigidity
