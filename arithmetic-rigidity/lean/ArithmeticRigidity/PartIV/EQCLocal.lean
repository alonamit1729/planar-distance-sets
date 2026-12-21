/-
# Part IV, Lemma `nc:lem:char`: the local part

Paper: `hexagon/part4.tex`, Lemma `nc:lem:char` (proof of (ii), first half). See `EQCMain.lean`.

* `exists_cond`: a continuous character of finite order of `F_v^×` is trivial on `1 + 𝔭_v^f`
  for some `f ≥ 1` (no small subgroups of the circle, `Hecke.eq_one_of_pow_near`);
* `fId α = ∏_{v ∈ V'} 𝔭_v^{f_v}`, `omf α`: the character of `(𝒪_F/𝔣)^×` defined by `α`;
* `isGrossenOn`: Lemma `nc:lem:char`(ii), first statement;
* `exists_int_approx`: `𝒪_F` is dense in `𝒪_v`.

No hypotheses. No issues.
-/
import ArithmeticRigidity.PartIV.EQOLemmas
import ArithmeticRigidity.PartIV.HeckeLevel

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQC

open PartIII EQ EQS EQO

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField}

/-- `v(u - 1) ≤ c < 1` is stable under powers. -/
theorem val_pow_sub_one_le {v : PrimeF K} {c : WithZero (Multiplicative ℤ)} (hc : c < 1)
    {u : v.adicCompletion K.F} (hu : Valued.v (u - 1) ≤ c) (k : ℕ) :
    Valued.v (u ^ k - 1) ≤ c := by
  have hu1 : Valued.v u = 1 := by
    have : u = 1 + (u - 1) := by ring
    rw [this]
    exact Valuation.map_one_add_of_lt _ (hu.trans_lt hc)
  induction k with
  | zero => simp
  | succ k ih =>
    have e : u ^ (k + 1) - 1 = u ^ k * (u - 1) + (u ^ k - 1) := by ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ih)
    rw [map_mul, map_pow, hu1, one_pow, one_mul]
    exact hu

/-- A continuous character of finite order of `F_v^×` is trivial on `1 + 𝔭_v^f` for some
`f ≥ 1`. -/
theorem exists_cond {V' : Finset (PrimeF K)} (α : LocalChar K V') {v : PrimeF K} (hv : v ∈ V') :
    ∃ f : ℕ, 1 ≤ f ∧ ∀ u : (v.adicCompletion K.F)ˣ,
      Valued.v ((u : v.adicCompletion K.F) - 1) ≤ WithZero.exp (-(f : ℤ)) → α.comp v u = 1 := by
  obtain ⟨n, hn, hpow⟩ := α.finOrder v hv
  have hnorm : ∀ u, ‖((α.comp v u : ℂˣ) : ℂ)‖ = 1 := by
    intro u
    have h1 : ((α.comp v u : ℂˣ) : ℂ) ^ n = 1 := by
      have := congrArg (fun φ : (v.adicCompletion K.F)ˣ →* ℂˣ => ((φ u : ℂˣ) : ℂ)) hpow
      simpa using this
    exact Complex.norm_eq_one_of_pow_eq_one h1 hn.ne'
  have hOopen : IsOpen {z : ℂˣ | ‖(z : ℂ) - 1‖ < 1} :=
    isOpen_lt ((Units.continuous_val.sub continuous_const).norm) continuous_const
  have hO : (α.comp v) ⁻¹' {z : ℂˣ | ‖(z : ℂ) - 1‖ < 1} ∈ 𝓝 (1 : (v.adicCompletion K.F)ˣ) :=
    (α.cont v hv).continuousAt.preimage_mem_nhds (hOopen.mem_nhds (by simp))
  rw [Units.isEmbedding_val₀.nhds_eq_comap, Filter.mem_comap] at hO
  obtain ⟨t, ht, hsub⟩ := hO
  rw [Units.val_one, Valued.mem_nhds] at ht
  obtain ⟨γ, hγ⟩ := ht
  set g : WithZero (Multiplicative ℤ) := MonoidWithZeroHom.ValueGroup₀.embedding γ.val with hg
  have hg0 : g ≠ 0 := by
    rw [hg]
    exact (map_ne_zero _).2 γ.ne_zero
  have hγ' : ∀ y : v.adicCompletion K.F, Valued.v (y - 1) < g → y ∈ t := fun y hy =>
    hγ ((Valuation.restrict_lt_iff_lt_embedding _).2 hy)
  set m : ℤ := WithZero.log g with hm
  have hγe : g = WithZero.exp m := (WithZero.exp_log hg0).symm
  refine ⟨(1 - m).toNat + 1, by omega, fun u hu => ?_⟩
  have hlt : WithZero.exp (-(((1 - m).toNat + 1 : ℕ) : ℤ)) < g := by
    rw [hγe, WithZero.exp_lt_exp]
    push_cast
    have := Int.self_le_toNat (1 - m)
    omega
  have hc1 : WithZero.exp (-(((1 - m).toNat + 1 : ℕ) : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    push_cast
    omega
  have hall : ∀ k : ℕ, ‖((α.comp v u : ℂˣ) : ℂ) ^ (2 ^ k) - 1‖ < 1 := by
    intro k
    have hmem : (u ^ (2 ^ k) : (v.adicCompletion K.F)ˣ) ∈ (α.comp v) ⁻¹' {z : ℂˣ | ‖(z : ℂ) - 1‖ < 1} := by
      apply hsub
      apply hγ'
      rw [Units.val_pow_eq_pow_val]
      exact (val_pow_sub_one_le hc1 hu _).trans_lt hlt
    simpa using hmem
  exact Units.ext (Hecke.eq_one_of_pow_near (hnorm u) hall)

/-! ## The conductor -/

/-- An exponent `f_v ≥ 1` with `α_v` trivial on `1 + 𝔭_v^{f_v}` (`1` for `v ∉ V'`). -/
def cond {V' : Finset (PrimeF K)} (α : LocalChar K V') (v : PrimeF K) : ℕ :=
  if hv : v ∈ V' then (exists_cond α hv).choose else 1

theorem cond_pos {V' : Finset (PrimeF K)} (α : LocalChar K V') (v : PrimeF K) : 1 ≤ cond α v := by
  unfold cond
  split_ifs with hv
  · exact (exists_cond α hv).choose_spec.1
  · exact le_rfl

theorem cond_spec {V' : Finset (PrimeF K)} (α : LocalChar K V') {v : PrimeF K} (hv : v ∈ V')
    (u : (v.adicCompletion K.F)ˣ)
    (hu : Valued.v ((u : v.adicCompletion K.F) - 1) ≤ WithZero.exp (-(cond α v : ℤ))) :
    α.comp v u = 1 := by
  unfold cond at hu
  simp only [hv, ↓reduceDIte] at hu
  exact (exists_cond α hv).choose_spec.2 u hu

/-- `𝔣 = ∏_{v ∈ V'} 𝔭_v^{f_v}`. -/
def fId {V' : Finset (PrimeF K)} (α : LocalChar K V') : Ideal (𝓞 K.F) :=
  ∏ v ∈ V', v.asIdeal ^ cond α v

theorem fId_le_pow {V' : Finset (PrimeF K)} (α : LocalChar K V') {v : PrimeF K} (hv : v ∈ V') :
    fId α ≤ v.asIdeal ^ cond α v :=
  Ideal.prod_le_inf.trans (Finset.inf_le hv)

theorem fId_le {V' : Finset (PrimeF K)} (α : LocalChar K V') {v : PrimeF K} (hv : v ∈ V') :
    fId α ≤ v.asIdeal :=
  (fId_le_pow α hv).trans (Ideal.pow_le_self (by have := cond_pos α v; omega))

theorem fId_ne_bot {V' : Finset (PrimeF K)} (α : LocalChar K V') : fId α ≠ ⊥ := by
  unfold fId
  rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
  intro v _
  exact pow_ne_zero _ v.ne_bot

theorem suppOn_fId {V' : Finset (PrimeF K)} (α : LocalChar K V') : SuppOn K V' (fId α) := by
  refine ⟨fId_ne_bot α, fun w hw => ?_⟩
  unfold fId at hw
  obtain ⟨v, hv, hle⟩ := (Ideal.IsPrime.prod_le w.isPrime).1 hw
  have h1 : v.asIdeal ≤ w.asIdeal := Ideal.IsPrime.le_of_pow_le hle
  have h2 : v.asIdeal = w.asIdeal := v.isMaximal.eq_of_le w.isPrime.ne_top h1
  have : v = w := HeightOneSpectrum.ext h2
  rwa [← this]

/-! ## The local characters on `F^×` -/

/-- `F^× → F_v^×`. -/
def embU (v : PrimeF K) : K.Fˣ →* (v.adicCompletion K.F)ˣ :=
  Units.map (FinitePlace.embedding v).toMonoidHom

/-- `α_v` on `F^×`. -/
def aF {V' : Finset (PrimeF K)} (α : LocalChar K V') (v : PrimeF K) : K.Fˣ →* ℂˣ :=
  (α.comp v).comp (embU v)

theorem eval_eq {V' : Finset (PrimeF K)} (α : LocalChar K V') (ν : K.Fˣ) :
    α.eval K ν = ∏ v ∈ V', ((aF α v ν : ℂˣ) : ℂ) := rfl

theorem val_emb (v : PrimeF K) (x : K.F) :
    Valued.v (FinitePlace.embedding v x) = v.valuation K.F x :=
  v.valuedAdicCompletion_eq_valuation' x

/-- If `a ≡ b` modulo `𝔭_v^f`, `b ∉ 𝔭_v`, and `α_v` is trivial on `1 + 𝔭_v^f`, then
`α_v(a) = α_v(b)`. -/
theorem aF_congr_of {V' : Finset (PrimeF K)} (α : LocalChar K V') {v : PrimeF K} {f : ℕ}
    (hf : ∀ u : (v.adicCompletion K.F)ˣ,
      Valued.v ((u : v.adicCompletion K.F) - 1) ≤ WithZero.exp (-(f : ℤ)) → α.comp v u = 1)
    {ν μ : K.Fˣ} {a b : 𝓞 K.F} (ha : ((a : 𝓞 K.F) : K.F) = ν) (hb : ((b : 𝓞 K.F) : K.F) = μ)
    (hbv : b ∉ v.asIdeal) (hab : a - b ∈ v.asIdeal ^ f) : aF α v ν = aF α v μ := by
  have h1 : aF α v (ν / μ) = 1 := by
    apply hf
    have e : (((embU v (ν / μ) : (v.adicCompletion K.F)ˣ)) : v.adicCompletion K.F) - 1 =
        FinitePlace.embedding v ((((a - b : 𝓞 K.F) : K.F)) / ((b : 𝓞 K.F) : K.F)) := by
      have hμ : (μ : K.F) ≠ 0 := μ.ne_zero
      have : ((ν / μ : K.Fˣ) : K.F) - 1 = (((a - b : 𝓞 K.F) : K.F)) / ((b : 𝓞 K.F) : K.F) := by
        have hb0 : ((b : 𝓞 K.F) : K.F) ≠ 0 := hb ▸ hμ
        have e0 : ((a - b : 𝓞 K.F) : K.F) = (a : K.F) - (b : K.F) := map_sub (algebraMap (𝓞 K.F) K.F) a b
        rw [Units.val_div_eq_div_val, ← ha, ← hb, e0, sub_div, div_self hb0]
      rw [← this, map_sub, map_one]
      rfl
    rw [e, val_emb, map_div₀]
    have hb1 : v.valuation K.F ((b : 𝓞 K.F) : K.F) = 1 := by
      rw [show ((b : 𝓞 K.F) : K.F) = algebraMap (𝓞 K.F) K.F b from rfl, v.valuation_of_algebraMap]
      exact (v.intValuation_eq_one_iff_mem_primeCompl b).2 hbv
    rw [hb1, div_one, show (((a - b : 𝓞 K.F)) : K.F) = algebraMap (𝓞 K.F) K.F (a - b) from rfl,
      v.valuation_of_algebraMap]
    exact (v.intValuation_le_pow_iff_mem _ _).2 hab
  have h2 : ν = μ * (ν / μ) := by rw [mul_div_cancel]
  rw [h2, map_mul, h1, mul_one]

theorem aF_congr {V' : Finset (PrimeF K)} (α : LocalChar K V') {v : PrimeF K} (hv : v ∈ V')
    {ν μ : K.Fˣ} {a b : 𝓞 K.F} (ha : ((a : 𝓞 K.F) : K.F) = ν) (hb : ((b : 𝓞 K.F) : K.F) = μ)
    (hbv : b ∉ v.asIdeal) (hab : a - b ∈ fId α) : aF α v ν = aF α v μ :=
  aF_congr_of α (cond_spec α hv) ha hb hbv (fId_le_pow α hv hab)

/-! ## The character of `(𝒪_F/𝔣)^×` -/

theorem not_mem_of_isUnit {𝔪 : Ideal (𝓞 K.F)} {v : PrimeF K} (h𝔪 : 𝔪 ≤ v.asIdeal) {a : 𝓞 K.F}
    (ha : IsUnit (Ideal.Quotient.mk 𝔪 a)) : a ∉ v.asIdeal := by
  intro hav
  obtain ⟨y, hy⟩ := ha.exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, ← map_one (Ideal.Quotient.mk 𝔪), Ideal.Quotient.eq] at hy
  have h1 : (1 : 𝓞 K.F) ∈ v.asIdeal := by
    have h2 := h𝔪 hy
    have h3 : a * b ∈ v.asIdeal := Ideal.mul_mem_right _ _ hav
    have : (1 : 𝓞 K.F) = a * b - (a * b - 1) := by ring
    rw [this]
    exact Ideal.sub_mem _ h3 h2
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem isUnit_mk_of_coprime {𝔪 : Ideal (𝓞 K.F)} {a : 𝓞 K.F}
    (h : IsCoprime (Ideal.span {a}) 𝔪) : IsUnit (Ideal.Quotient.mk 𝔪 a) := by
  rw [Ideal.isCoprime_iff_exists] at h
  obtain ⟨i, hi, j, hj, hij⟩ := h
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hi
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk 𝔪 c) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk 𝔪), Ideal.Quotient.eq]
  have : a * c - 1 = -j := by rw [← hij]; ring
  rw [this]
  exact neg_mem hj

theorem not_mem_of_coprime {𝔪 : Ideal (𝓞 K.F)} {v : PrimeF K} (h𝔪 : 𝔪 ≤ v.asIdeal) {a : 𝓞 K.F}
    (h : IsCoprime (Ideal.span {a}) 𝔪) : a ∉ v.asIdeal :=
  not_mem_of_isUnit h𝔪 (isUnit_mk_of_coprime h)

/-- A lift of a unit of `𝒪_F/𝔣` to `F^×`. -/
def lift {V' : Finset (PrimeF K)} (α : LocalChar K V') (x : (𝓞 K.F ⧸ fId α)ˣ) : K.Fˣ :=
  if h : (((Quotient.out (x : 𝓞 K.F ⧸ fId α) : 𝓞 K.F)) : K.F) ≠ 0 then Units.mk0 _ h else 1

theorem out_not_mem {V' : Finset (PrimeF K)} (α : LocalChar K V') {v : PrimeF K} (hv : v ∈ V')
    (x : (𝓞 K.F ⧸ fId α)ˣ) : (Quotient.out (x : 𝓞 K.F ⧸ fId α) : 𝓞 K.F) ∉ v.asIdeal := by
  apply not_mem_of_isUnit (fId_le α hv)
  rw [Ideal.Quotient.mk_out]
  exact x.isUnit

theorem lift_coe {V' : Finset (PrimeF K)} (α : LocalChar K V') {v : PrimeF K} (hv : v ∈ V')
    (x : (𝓞 K.F ⧸ fId α)ˣ) :
    (((Quotient.out (x : 𝓞 K.F ⧸ fId α) : 𝓞 K.F)) : K.F) = lift α x := by
  have h0 : (((Quotient.out (x : 𝓞 K.F ⧸ fId α) : 𝓞 K.F)) : K.F) ≠ 0 := by
    intro h
    have h' : (Quotient.out (x : 𝓞 K.F ⧸ fId α) : 𝓞 K.F) = 0 := by exact_mod_cast h
    exact out_not_mem α hv x (h' ▸ zero_mem _)
  unfold lift
  simp only [h0, ne_eq, not_false_eq_true, ↓reduceDIte]
  rfl

theorem aF_lift {V' : Finset (PrimeF K)} (α : LocalChar K V') {v : PrimeF K} (hv : v ∈ V')
    (x : (𝓞 K.F ⧸ fId α)ˣ) {ν : K.Fˣ} {a : 𝓞 K.F} (ha : ((a : 𝓞 K.F) : K.F) = ν)
    (hx : Ideal.Quotient.mk (fId α) a = x) : aF α v (lift α x) = aF α v ν := by
  refine (aF_congr α hv ha (lift_coe α hv x) (out_not_mem α hv x) ?_).symm
  rw [← Ideal.Quotient.eq, hx, Ideal.Quotient.mk_out]

/-- `α` on `(𝒪_F/𝔣)^×`. -/
def unitHom {V' : Finset (PrimeF K)} (α : LocalChar K V') : (𝓞 K.F ⧸ fId α)ˣ →* ℂˣ where
  toFun x := ∏ v ∈ V', aF α v (lift α x)
  map_one' := by
    refine Finset.prod_eq_one fun v hv => ?_
    rw [aF_lift α hv 1 (ν := 1) (a := 1) (by simp) (by simp), map_one]
  map_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [← map_mul]
    refine aF_lift α hv (x * y) (ν := lift α x * lift α y)
      (a := Quotient.out (x : 𝓞 K.F ⧸ fId α) * Quotient.out (y : 𝓞 K.F ⧸ fId α)) ?_ ?_
    · rw [Units.val_mul, ← lift_coe α hv x, ← lift_coe α hv y]
      exact map_mul _ _ _
    · rw [map_mul, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out]
      rfl

/-- `ω_f`: the character of `(𝒪_F/𝔣)^×` defined by `α`. -/
def omf {V' : Finset (PrimeF K)} (α : LocalChar K V') : MulChar (𝓞 K.F ⧸ fId α) ℂ :=
  MulChar.ofUnitHom (unitHom α)

theorem omf_apply {V' : Finset (PrimeF K)} (α : LocalChar K V') {ν : K.Fˣ} {a : 𝓞 K.F}
    (ha : ((a : 𝓞 K.F) : K.F) = ν) (hu : IsUnit (Ideal.Quotient.mk (fId α) a)) :
    omf α (Ideal.Quotient.mk (fId α) a) = α.eval K ν := by
  obtain ⟨x, hx⟩ := hu
  rw [← hx, omf, MulChar.ofUnitHom_coe, eval_eq]
  show ((∏ v ∈ V', aF α v (lift α x) : ℂˣ) : ℂ) = _
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun v hv => ?_
  rw [aF_lift α hv x ha hx.symm]

/-- **Lemma `nc:lem:char`(ii), first statement.** -/
theorem isGrossenOn {V' : Finset (PrimeF K)} (α : LocalChar K V') {υ : Ideal (𝓞 K.F) → ℂ}
    {ωinf : mixedSpace K.F → ℂ} (hυ : IsIdealChar K.F υ) (hω : IsInfChar0 K ωinf)
    (h : ∀ ν : K.Fˣ, ∀ a : 𝓞 K.F, ((a : 𝓞 K.F) : K.F) = (ν : K.F) → (∀ v ∈ V', a ∉ v.asIdeal) →
        υ (Ideal.span {a}) = α.eval K ν * ωinf (mixedEmbedding K.F (ν : K.F))) :
    IsGrossenOn K V' υ := by
  refine ⟨fId α, suppOn_fId α, hυ, omf α, ωinf, hω.1, fun a ha hc => ?_⟩
  have ha' : ((a : 𝓞 K.F) : K.F) ≠ 0 := by exact_mod_cast ha
  rw [h (Units.mk0 _ ha') a rfl (fun v hv => not_mem_of_coprime (fId_le α hv) hc),
    omf_apply α (ν := Units.mk0 _ ha') rfl (isUnit_mk_of_coprime hc)]
  rfl

/-! ## Approximation in `𝒪_v` -/

/-- `𝒪_F` is dense in `𝒪_v`. -/
theorem exists_int_approx (v : PrimeF K) {u : v.adicCompletion K.F} (hu : Valued.v u ≤ 1)
    (f : ℕ) : ∃ a : 𝓞 K.F,
      Valued.v (FinitePlace.embedding v ((a : 𝓞 K.F) : K.F) - u) ≤ WithZero.exp (-(f : ℤ)) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K.F
  have hx0 : Valued.v (FinitePlace.embedding v (π ^ f)) = WithZero.exp (-(f : ℤ)) := by
    rw [val_emb, map_pow, hπ, ← WithZero.exp_nsmul]
    simp
  have hne : (Valued.v : Valuation (v.adicCompletion K.F) _).restrict
      (FinitePlace.embedding v (π ^ f)) ≠ 0 := by
    intro h
    have := congrArg MonoidWithZeroHom.ValueGroup₀.embedding h
    rw [Valuation.embedding_restrict, hx0, map_zero] at this
    exact WithZero.exp_ne_zero this
  have hnh : {y : v.adicCompletion K.F | Valued.v (y - u) < WithZero.exp (-(f : ℤ))} ∈ 𝓝 u := by
    rw [Valued.mem_nhds]
    refine ⟨Units.mk0 _ hne, fun y hy => ?_⟩
    have hy' := (Valuation.restrict_lt_iff_lt_embedding _).1 hy
    rw [Units.val_mk0, Valuation.embedding_restrict, hx0] at hy'
    exact hy'
  obtain ⟨b, hb⟩ := (HeightOneSpectrum.denseRange_algebraMap (K := K.F) v).mem_nhds hnh
  have hb' : Valued.v (FinitePlace.embedding v b - u) < WithZero.exp (-(f : ℤ)) := hb
  have hb1 : v.valuation K.F b ≤ 1 := by
    rw [← val_emb]
    have e : FinitePlace.embedding v b = (FinitePlace.embedding v b - u) + u := by ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le (hb'.le.trans ?_) hu)
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hb1
    (Units.mk0 (WithZero.exp (-(f : ℤ))) WithZero.exp_ne_zero)
  refine ⟨a, ?_⟩
  have e : FinitePlace.embedding v ((a : 𝓞 K.F) : K.F) - u =
      FinitePlace.embedding v (algebraMap (𝓞 K.F) K.F a - b) + (FinitePlace.embedding v b - u) := by
    rw [map_sub]
    show FinitePlace.embedding v (algebraMap (𝓞 K.F) K.F a) - u = _
    ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ hb'.le)
  rw [val_emb]
  exact ha.le

end
end EQC
end PartIV
end ArithmeticRigidity
