/-
# Part IV: norms of units at inert and tamely ramified primes ((LC) of `part3.tex`, proved)

The two hypotheses of `normKneserLevel_of_unitNorms` (`NKLevelMain.lean`) are statements about
the fibre over `1` of `N : 𝒪_K/𝔭^k𝒪_K → 𝒪_F/𝔭^k`. This file proves them at all primes at which
some relative trace is a unit, that is, at the inert and the tamely ramified primes:

* `ncard_fibSet_one_succ` (**lifting**): if `Tr(v₀) ∉ 𝔭`, the number of solutions of `N z = 1`
  grows from level `k ≥ 1` to level `k+1` by at most `#(𝒪_K/𝔭^{k+1}𝒪_K)/(q #(𝒪_K/𝔭^k𝒪_K))`
  (the map `w ↦ Tr(x₀ τw)`, `𝔭^k𝒪_K → 𝔭^k/𝔭^{k+1}`, is onto);
* `unitFibreBound_of_one`: so the bound at level 1 gives the bound at all levels;
* `unitFibreBound_one_inert`: level 1, inert: `𝒪_K/𝔓 = k + k g` (`g` a generator of the cyclic
  group `(𝒪_K/𝔓)^×`), so `#(𝒪_K/𝔓) = q²`, and `x τx = 1` has at most `q + 1` solutions
  (`x = y/τy`: Hilbert 90 for finite fields, by counting);
* `unitFibreBound_one_ramified`: level 1, ramified: `N z ≡ 1` forces `z ≡ ±1 (𝔓)`;
* **`unitNormsInert : UnitNormsInert K`** (no hypothesis);
* `unitNormsRamified_of_wild : UnitNormsWild K → UnitNormsRamified K`;
* **`normKneserLevel_of_wild : UnitNormsWild K → NormKneserLevel K`**, and
  `normKneserLevel_of_two_unramified` (unconditional if no prime above 2 ramifies in `K/F`).

The one remaining hypothesis is (L) `UnitNormsWild K`: for a ramified prime `𝔭 ∣ 2` and `k ≥ 1`,
at most `2 q^k` classes of `𝒪_K/𝔭^k𝒪_K` have norm `≡ 1 (𝔭^k)` (local class field theory for a
wildly ramified quadratic extension: the norms of units have index 2). The lifting argument does
not apply there: all traces lie in `𝔭`, and the number of lifts of a solution depends on the
level relative to the conductor.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.NKLevelMain

open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace NKLevel

open PartIII PartII.NormKneser

noncomputable section

attribute [local instance] numberField_K numberField_F

/-! ## Norms and traces of elements of `I 𝒪_K` -/

theorem relTraceO_zero (K : CField) : relTraceO K 0 = 0 := by
  apply RingOfIntegers.ext; apply Subtype.ext; simp [relTrace]

theorem relNormO_zero (K : CField) : relNormO K 0 = 0 := by
  apply RingOfIntegers.ext; simp

theorem relNormO_one (K : CField) : relNormO K 1 = 1 := by
  apply RingOfIntegers.ext; simp

theorem relTraceO_sub (K : CField) (z w : 𝓞 K.K) :
    relTraceO K (z - w) = relTraceO K z - relTraceO K w := by
  apply RingOfIntegers.ext; apply Subtype.ext; simp [relTrace]; ring

/-- `Tr(z x τw) ∈ I J` for `w ∈ I𝒪_K`, `x ∈ J𝒪_K`. -/
theorem trace_mem_mul (K : CField) (I J : Ideal (𝓞 K.F)) {w x : 𝓞 K.K}
    (hw : w ∈ I.map (inclO K)) (hx : x ∈ J.map (inclO K)) (z : 𝓞 K.K) :
    relTraceO K (z * x * tauO K w) ∈ I * J := by
  induction hx using Submodule.span_induction generalizing z with
  | mem y hy =>
    obtain ⟨b, hb, rfl⟩ := hy
    have : z * inclO K b * tauO K w = inclO K b * (z * tauO K w) := by ring
    rw [this, relTraceO_incl_mul, mul_comm b]
    exact Ideal.mul_mem_mul ((mem_of_mem_map K I hw).2 z) hb
  | zero => rw [mul_zero, zero_mul, relTraceO_zero]; exact Ideal.zero_mem _
  | add a b _ _ ha hb =>
    have : z * (a + b) * tauO K w = z * a * tauO K w + z * b * tauO K w := by ring
    rw [this, relTraceO_add]
    exact Ideal.add_mem _ (ha z) (hb z)
  | smul c a _ ha =>
    have : z * (c • a) * tauO K w = (z * c) * a * tauO K w := by rw [smul_eq_mul]; ring
    rw [this]
    exact ha (z * c)

/-- `N(w) ∈ I²` for `w ∈ I𝒪_K`. -/
theorem norm_mem_sq (K : CField) (I : Ideal (𝓞 K.F)) {w : 𝓞 K.K} (hw : w ∈ I.map (inclO K)) :
    relNormO K w ∈ I * I := by
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hb, rfl⟩ := hy
    rw [relNormO_inclO, pow_two]
    exact Ideal.mul_mem_mul hb hb
  | zero => rw [relNormO_zero]; exact Ideal.zero_mem _
  | add a b ha' hb' ha hb =>
    rw [relNormO_add]
    refine Ideal.add_mem _ (Ideal.add_mem _ ha ?_) hb
    have := trace_mem_mul K I I hb' ha' 1
    rwa [one_mul] at this
  | smul c a _ ha =>
    rw [smul_eq_mul, relNormO_mul]
    exact Ideal.mul_mem_left _ _ ha

theorem card_eq_card_mul_card_ker {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite G]
    (f : G →+ H) (hf : Function.Surjective f) :
    Nat.card G = Nat.card H * Nat.card f.ker := by
  classical
  let σ : H → G := Function.surjInv hf
  have hσ : ∀ h, f (σ h) = h := Function.surjInv_eq hf
  let e : G ≃ H × f.ker :=
    { toFun := fun g => (f g, ⟨g - σ (f g), by rw [AddMonoidHom.mem_ker, map_sub, hσ, sub_self]⟩)
      invFun := fun p => σ p.1 + p.2
      left_inv := fun g => by simp
      right_inv := fun p => by
        have h2 : f (p.2 : G) = 0 := p.2.2
        ext
        · simp [hσ, h2]
        · simp [hσ, h2] }
  rw [Nat.card_congr e, Nat.card_prod]

/-! ## Lifting solutions of `N z = 1` from level `k` to level `k + 1` (tame case) -/

section Lift

variable (K : CField) (𝔭 : PrimeF K)

/-- (T): the norm of a lift. -/
theorem norm_lift_sub (k : ℕ) (hk : 0 < k) {z x0 w : 𝓞 K.K}
    (hz : relNormO K z - 1 ∈ 𝔭.asIdeal ^ (k + 1))
    (hzx : z - x0 ∈ (𝔭.asIdeal ^ k).map (inclO K)) (hw : w ∈ (𝔭.asIdeal ^ k).map (inclO K)) :
    relNormO K (z + w) - 1 - relTraceO K (x0 * tauO K w) ∈ 𝔭.asIdeal ^ (k + 1) := by
  have hle : 𝔭.asIdeal ^ k * 𝔭.asIdeal ^ k ≤ 𝔭.asIdeal ^ (k + 1) := by
    rw [← pow_add]; exact Ideal.pow_le_pow_right (by omega)
  have h1 : relTraceO K ((z - x0) * tauO K w) ∈ 𝔭.asIdeal ^ (k + 1) := by
    have := trace_mem_mul K _ _ hw hzx 1
    rw [one_mul] at this
    exact hle this
  have h2 : relNormO K w ∈ 𝔭.asIdeal ^ (k + 1) := hle (norm_mem_sq K _ hw)
  have e : relNormO K (z + w) - 1 - relTraceO K (x0 * tauO K w)
      = (relNormO K z - 1) + relTraceO K ((z - x0) * tauO K w) + relNormO K w := by
    have : (z - x0) * tauO K w = z * tauO K w - x0 * tauO K w := by ring
    rw [relNormO_add, this, relTraceO_sub]; ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.add_mem _ hz h1) h2

/-- (E): every class of `𝔭^k / 𝔭^{k+1}` is a value of `w ↦ Tr(x₀ τw)` on `𝔭^k 𝒪_K`, if some
trace is a unit at `𝔭`. -/
theorem exists_trace_eq (k : ℕ) {v0 x0 : 𝓞 K.K} (hv0 : relTraceO K v0 ∉ 𝔭.asIdeal)
    (hx0 : relNormO K x0 - 1 ∈ 𝔭.asIdeal) {c : 𝓞 K.F} (hc : c ∈ 𝔭.asIdeal ^ k) :
    ∃ w ∈ (𝔭.asIdeal ^ k).map (inclO K),
      relTraceO K (x0 * tauO K w) - c ∈ 𝔭.asIdeal ^ (k + 1) := by
  have hNx : relNormO K x0 ∉ 𝔭.asIdeal := by
    intro h
    have : (1 : 𝓞 K.F) ∈ 𝔭.asIdeal := by
      have e : (1 : 𝓞 K.F) = relNormO K x0 - (relNormO K x0 - 1) := by ring
      rw [e]; exact Ideal.sub_mem _ h hx0
    exact 𝔭.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)
  have hprod : relTraceO K v0 * relNormO K x0 ∉ 𝔭.asIdeal := fun h =>
    (𝔭.isPrime.mem_or_mem h).elim hv0 hNx
  obtain ⟨u, i, hi, hui⟩ := 𝔭.isMaximal.exists_inv hprod
  refine ⟨inclO K (c * u) * tauO K v0 * x0, ?_, ?_⟩
  · rw [mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ hc))
  · have e1 : x0 * tauO K (inclO K (c * u) * tauO K v0 * x0)
        = inclO K (c * u * relNormO K x0) * v0 := by
      rw [map_mul, map_mul, tauO_inclO, tauO_tauO, map_mul (inclO K) (c * u), inclO_relNormO]
      ring
    rw [e1, relTraceO_incl_mul]
    have e2 : c * u * relNormO K x0 * relTraceO K v0 - c = -(c * i) := by
      have : c * u * relNormO K x0 * relTraceO K v0
          = c * (u * (relTraceO K v0 * relNormO K x0) + i) - c * i := by ring
      rw [this, hui]; ring
    rw [e2, pow_succ]
    exact neg_mem (Ideal.mul_mem_mul hc hi)

/-- **Lifting**: if some trace is a unit at `𝔭` (inert or tamely ramified `𝔭`), the number of
solutions of `N z = 1` grows from level `k ≥ 1` to level `k + 1` by at most the factor
`#(𝒪_K/𝔭^{k+1}𝒪_K) / (q · #(𝒪_K/𝔭^k𝒪_K))`. -/
theorem ncard_fibSet_one_succ (k : ℕ) (hk : 0 < k) {v0 : 𝓞 K.K}
    (hv0 : relTraceO K v0 ∉ 𝔭.asIdeal) :
    (fibSet K (𝔭.asIdeal ^ (k + 1)) 1).ncard * Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal)
        * Nat.card (𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K))
      ≤ (fibSet K (𝔭.asIdeal ^ k) 1).ncard
        * Nat.card (𝓞 K.K ⧸ (𝔭.asIdeal ^ (k + 1)).map (inclO K)) := by
  classical
  have hfinA := finite_quotK K (pow_ne_zero (k + 1) 𝔭.ne_bot)
  have hfinA' := finite_quotK K (pow_ne_zero k 𝔭.ne_bot)
  have hfinB := finite_quotF K (pow_ne_zero (k + 1) 𝔭.ne_bot)
  have hB : 𝔭.asIdeal ^ (k + 1) ≤ 𝔭.asIdeal ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
  have hA : (𝔭.asIdeal ^ (k + 1)).map (inclO K) ≤ (𝔭.asIdeal ^ k).map (inclO K) :=
    Ideal.map_mono hB
  have hle1 : 𝔭.asIdeal ^ (k + 1) ≤ 𝔭.asIdeal := Ideal.pow_le_self (Nat.succ_ne_zero k)
  set ρA := Ideal.Quotient.factor hA with hρA
  set ρB := Ideal.Quotient.factor hB with hρB
  set X := fibSet K (𝔭.asIdeal ^ (k + 1)) 1 with hX
  set C : Set (𝓞 K.F ⧸ 𝔭.asIdeal ^ (k + 1)) := {c | ρB c = 0} with hC
  -- `#C = q`
  have hCcard : C.ncard = Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal) := by
    have h1 := card_eq_card_mul_card_ker ρB.toAddMonoidHom (Ideal.Quotient.factor_surjective hB)
    rw [card_quot_pow, card_quot_pow, pow_succ] at h1
    have hq : 0 < Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal) := by
      have := finite_quotF K 𝔭.ne_bot
      exact Nat.card_pos
    have h2 : Nat.card ρB.toAddMonoidHom.ker = Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal) :=
      (Nat.eq_of_mul_eq_mul_left (pow_pos hq k) h1).symm
    rw [← h2, ← Nat.card_coe_set_eq]
    rfl
  -- choices
  have ex0 : ∀ ζ : 𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K), ∃ x0 : 𝓞 K.K,
      (∃ x, Ideal.Quotient.mk _ x = ζ ∧ relNormO K x - 1 ∈ 𝔭.asIdeal ^ (k + 1)) →
      (Ideal.Quotient.mk _ x0 = ζ ∧ relNormO K x0 - 1 ∈ 𝔭.asIdeal ^ (k + 1)) := by
    intro ζ
    by_cases h : ∃ x, Ideal.Quotient.mk _ x = ζ ∧ relNormO K x - 1 ∈ 𝔭.asIdeal ^ (k + 1)
    · obtain ⟨x, hx⟩ := h
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose x0 hx0 using ex0
  have ec : ∀ cb : 𝓞 K.F ⧸ 𝔭.asIdeal ^ (k + 1), ∃ c : 𝓞 K.F,
      ρB cb = 0 → (c ∈ 𝔭.asIdeal ^ k ∧ Ideal.Quotient.mk _ c = cb) := by
    intro cb
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective cb
    refine ⟨c, fun h => ⟨?_, rfl⟩⟩
    rw [hρB, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at h
    exact h
  choose cl hcl using ec
  have ew : ∀ (ζ : 𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K))
      (cb : 𝓞 K.F ⧸ 𝔭.asIdeal ^ (k + 1)), ∃ w : 𝓞 K.K,
      (∃ x, Ideal.Quotient.mk _ x = ζ ∧ relNormO K x - 1 ∈ 𝔭.asIdeal ^ (k + 1)) → ρB cb = 0 →
      (w ∈ (𝔭.asIdeal ^ k).map (inclO K) ∧
        relTraceO K (x0 ζ * tauO K w) - cl cb ∈ 𝔭.asIdeal ^ (k + 1)) := by
    intro ζ cb
    by_cases h : (∃ x, Ideal.Quotient.mk _ x = ζ ∧ relNormO K x - 1 ∈ 𝔭.asIdeal ^ (k + 1))
        ∧ ρB cb = 0
    · obtain ⟨w, hw1, hw2⟩ := exists_trace_eq K 𝔭 k hv0 (hle1 (hx0 ζ h.1).2) (hcl cb h.2).1
      exact ⟨w, fun _ _ => ⟨hw1, hw2⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose wl hwl using ew
  let g : (𝓞 K.K ⧸ (𝔭.asIdeal ^ (k + 1)).map (inclO K)) × (𝓞 K.F ⧸ 𝔭.asIdeal ^ (k + 1)) →
      (𝓞 K.K ⧸ (𝔭.asIdeal ^ (k + 1)).map (inclO K)) :=
    fun p => p.1 + Ideal.Quotient.mk _ (wl (ρA p.1) p.2)
  -- the key properties of `g`
  have hg : ∀ p ∈ X ×ˢ C, ρA (g p) = ρA p.1 ∧ normModI K (𝔭.asIdeal ^ (k + 1)) (g p) = 1 + p.2
      ∧ normModI K (𝔭.asIdeal ^ k) (ρA p.1) = 1 := by
    rintro ⟨zb, cb⟩ ⟨hz, hc⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective zb
    have hz' : Ideal.Quotient.mk (𝔭.asIdeal ^ (k + 1)) (relNormO K z) = 1 := hz
    have hz1 : relNormO K z - 1 ∈ 𝔭.asIdeal ^ (k + 1) := by
      rw [← map_one (Ideal.Quotient.mk (𝔭.asIdeal ^ (k + 1)))] at hz'
      exact Ideal.Quotient.eq.1 hz'
    have hc0 : ρB cb = 0 := hc
    have hex : ∃ x, Ideal.Quotient.mk ((𝔭.asIdeal ^ k).map (inclO K)) x
        = ρA (Ideal.Quotient.mk _ z) ∧ relNormO K x - 1 ∈ 𝔭.asIdeal ^ (k + 1) :=
      ⟨z, by rw [hρA, Ideal.Quotient.factor_mk], hz1⟩
    obtain ⟨hx1, hx2⟩ := hx0 _ hex
    obtain ⟨hc1, hc2⟩ := hcl cb hc0
    obtain ⟨hw1, hw2⟩ := hwl _ cb hex hc0
    have hzx : z - x0 (ρA (Ideal.Quotient.mk _ z)) ∈ (𝔭.asIdeal ^ k).map (inclO K) := by
      rw [← Ideal.Quotient.eq, hx1, hρA, Ideal.Quotient.factor_mk]
    refine ⟨?_, ?_, ?_⟩
    · show ρA (Ideal.Quotient.mk _ z + Ideal.Quotient.mk _ (wl _ cb)) = _
      rw [map_add]
      have : ρA (Ideal.Quotient.mk _ (wl (ρA (Ideal.Quotient.mk _ z)) cb)) = 0 := by
        rw [hρA, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
        rw [hρA] at hw1; exact hw1
      rw [this, add_zero]
    · show normModI K (𝔭.asIdeal ^ (k + 1))
        (Ideal.Quotient.mk _ z + Ideal.Quotient.mk _ (wl _ cb)) = 1 + cb
      have h3 := norm_lift_sub K 𝔭 k hk hz1 hzx hw1
      have h4 : Ideal.Quotient.mk (𝔭.asIdeal ^ (k + 1))
          (relNormO K (z + wl (ρA (Ideal.Quotient.mk _ z)) cb))
          = Ideal.Quotient.mk (𝔭.asIdeal ^ (k + 1)) (1 + cl cb) := by
        rw [Ideal.Quotient.eq]
        have e : relNormO K (z + wl (ρA (Ideal.Quotient.mk _ z)) cb) - (1 + cl cb)
            = (relNormO K (z + wl (ρA (Ideal.Quotient.mk _ z)) cb) - 1
                - relTraceO K (x0 (ρA (Ideal.Quotient.mk _ z))
                  * tauO K (wl (ρA (Ideal.Quotient.mk _ z)) cb)))
              + (relTraceO K (x0 (ρA (Ideal.Quotient.mk _ z))
                  * tauO K (wl (ρA (Ideal.Quotient.mk _ z)) cb)) - cl cb) := by ring
        rw [e]
        exact Ideal.add_mem _ h3 hw2
      rw [← map_add, normModI_mk, h4, map_add, map_one, hc2]
    · show normModI K (𝔭.asIdeal ^ k) (ρA (Ideal.Quotient.mk _ z)) = 1
      rw [hρA, Ideal.Quotient.factor_mk, normModI_mk,
        ← map_one (Ideal.Quotient.mk (𝔭.asIdeal ^ k)), Ideal.Quotient.eq]
      exact hB hz1
  set T : Set (𝓞 K.K ⧸ (𝔭.asIdeal ^ (k + 1)).map (inclO K)) :=
    ρA ⁻¹' (fibSet K (𝔭.asIdeal ^ k) 1) with hT
  have h1 : (X ×ˢ C).ncard ≤ T.ncard := by
    refine Set.ncard_le_ncard_of_injOn g ?_ ?_ (Set.toFinite _)
    · intro p hp
      obtain ⟨e1, _, e3⟩ := hg p hp
      show normModI K (𝔭.asIdeal ^ k) (ρA (g p)) = 1
      rw [e1]; exact e3
    · intro p hp p' hp' hpp
      obtain ⟨e1, e2, _⟩ := hg p hp
      obtain ⟨e1', e2', _⟩ := hg p' hp'
      have hρ : ρA p.1 = ρA p'.1 := by rw [← e1, ← e1', hpp]
      have hc : p.2 = p'.2 := by
        have : (1 : 𝓞 K.F ⧸ 𝔭.asIdeal ^ (k + 1)) + p.2 = 1 + p'.2 := by rw [← e2, ← e2', hpp]
        exact add_left_cancel this
      have hz : p.1 = p'.1 := by
        have h' : p.1 + Ideal.Quotient.mk _ (wl (ρA p.1) p.2)
            = p'.1 + Ideal.Quotient.mk _ (wl (ρA p'.1) p'.2) := hpp
        rw [hρ, hc] at h'
        exact add_right_cancel h'
      exact Prod.ext hz hc
  rw [Set.ncard_prod, hCcard] at h1
  have h2 := ncard_mul_card_le ρA.toAddMonoidHom (Ideal.Quotient.factor_surjective hA) T
  have h3 : (ρA.toAddMonoidHom '' T).ncard ≤ (fibSet K (𝔭.asIdeal ^ k) 1).ncard := by
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨z, hz, rfl⟩
    exact hz
  calc _ ≤ T.ncard * Nat.card (𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K)) :=
        Nat.mul_le_mul_right _ h1
    _ ≤ (ρA.toAddMonoidHom '' T).ncard
          * Nat.card (𝓞 K.K ⧸ (𝔭.asIdeal ^ (k + 1)).map (inclO K)) := h2
    _ ≤ _ := Nat.mul_le_mul_right _ h3

end Lift


/-- In the tame case `UnitFibreBound` at level `1` implies it at all levels `k ≥ 1`. -/
theorem unitFibreBound_of_one (K : CField) (𝔭 : PrimeF K) {v0 : 𝓞 K.K}
    (hv0 : relTraceO K v0 ∉ 𝔭.asIdeal) (d : ℝ) (hd : 0 ≤ d) (h1 : UnitFibreBound K 𝔭 1 d) :
    ∀ k, 0 < k → UnitFibreBound K 𝔭 k d := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h1
  | succ k hk ih =>
    have hk' : 0 < k := hk
    unfold UnitFibreBound at ih ⊢
    have e : ∀ j, Nat.card {z : 𝓞 K.K ⧸ (𝔭.asIdeal ^ j).map (inclO K) //
        normModI K (𝔭.asIdeal ^ j) z = 1} = (fibSet K (𝔭.asIdeal ^ j) 1).ncard :=
      fun j => Nat.card_coe_set_eq (fibSet K (𝔭.asIdeal ^ j) 1)
    rw [e] at ih ⊢
    have hfinA := finite_quotK K (pow_ne_zero k 𝔭.ne_bot)
    have hApos : (0 : ℝ) < Nat.card (𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K)) := by
      exact_mod_cast Nat.card_pos
    have hlift := ncard_fibSet_one_succ K 𝔭 k hk' hv0
    have hliftR : ((fibSet K (𝔭.asIdeal ^ (k + 1)) 1).ncard : ℝ) * Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal)
          * Nat.card (𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K))
        ≤ ((fibSet K (𝔭.asIdeal ^ k) 1).ncard : ℝ)
          * Nat.card (𝓞 K.K ⧸ (𝔭.asIdeal ^ (k + 1)).map (inclO K)) := by exact_mod_cast hlift
    have hB : (Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal ^ (k + 1)) : ℝ)
        = Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal ^ k) * Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal) := by
      rw [card_quot_pow, card_quot_pow, pow_succ]; push_cast; ring
    rw [hB]
    set U' := ((fibSet K (𝔭.asIdeal ^ (k + 1)) 1).ncard : ℝ)
    set U := ((fibSet K (𝔭.asIdeal ^ k) 1).ncard : ℝ)
    set a := (Nat.card (𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K)) : ℝ)
    set a' := (Nat.card (𝓞 K.K ⧸ (𝔭.asIdeal ^ (k + 1)).map (inclO K)) : ℝ)
    set b := (Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal ^ k) : ℝ)
    set q := (Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal) : ℝ)
    have hb : 0 ≤ b := Nat.cast_nonneg _
    have ha' : 0 ≤ a' := Nat.cast_nonneg _
    refine le_of_mul_le_mul_right ?_ hApos
    calc U' * (d * (b * q)) * a = (d * b) * (U' * q * a) := by ring
      _ ≤ (d * b) * (U * a') := mul_le_mul_of_nonneg_left hliftR (mul_nonneg hd hb)
      _ = (U * (d * b)) * a' := by ring
      _ ≤ a * a' := mul_le_mul_of_nonneg_right ih ha'
      _ = a' * a := mul_comm _ _

/-! ## Tamely ramified primes -/

/-- Level 1 at a ramified prime: `N z ≡ 1` forces `z ≡ ±1` modulo `𝔓`. -/
theorem unitFibreBound_one_ramified (K : CField) (𝔭 : PrimeF K) (D : NonSplitData K 𝔭 2 1)
    (hram : ∀ x : 𝓞 K.K, tauO K x - x ∈ D.𝔓.asIdeal) : UnitFibreBound K 𝔭 1 (1 / 2) := by
  unfold UnitFibreBound
  have e : Nat.card {z : 𝓞 K.K ⧸ (𝔭.asIdeal ^ 1).map (inclO K) //
      normModI K (𝔭.asIdeal ^ 1) z = 1} = (fibSet K (𝔭.asIdeal ^ 1) 1).ncard :=
    Nat.card_coe_set_eq (fibSet K (𝔭.asIdeal ^ 1) 1)
  rw [e, D.card_quotK 1, D.card_quotF 1]
  have hfin := finite_quotK K (pow_ne_zero 1 𝔭.ne_bot)
  have hle : (𝔭.asIdeal ^ 1).map (inclO K) ≤ D.𝔓.asIdeal := by
    rw [D.map_pow_eq]; exact Ideal.pow_le_self (by norm_num)
  have key := ncard_mul_card_le (Ideal.Quotient.factor hle).toAddMonoidHom
    (Ideal.Quotient.factor_surjective hle) (fibSet K (𝔭.asIdeal ^ 1) 1)
  rw [D.card_quotK 1] at key
  have himg : (Ideal.Quotient.factor hle).toAddMonoidHom '' (fibSet K (𝔭.asIdeal ^ 1) 1)
      ⊆ {1, -1} := by
    rintro _ ⟨zq, hzq, rfl⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective zq
    have hz : Ideal.Quotient.mk (𝔭.asIdeal ^ 1) (relNormO K z) = 1 := hzq
    rw [← map_one (Ideal.Quotient.mk (𝔭.asIdeal ^ 1)), Ideal.Quotient.eq, pow_one] at hz
    have h1 : z * tauO K z - 1 ∈ D.𝔓.asIdeal := by
      have := (incl_mem_iff K D.lies _).2 hz
      rwa [map_sub, inclO_relNormO, map_one] at this
    have h2 : (z - 1) * (z + 1) ∈ D.𝔓.asIdeal := by
      have : (z - 1) * (z + 1) = (z * tauO K z - 1) - z * (tauO K z - z) := by ring
      rw [this]
      exact Ideal.sub_mem _ h1 (Ideal.mul_mem_left _ _ (hram z))
    show (Ideal.Quotient.factor hle) (Ideal.Quotient.mk _ z) ∈ ({1, -1} : Set _)
    rw [Ideal.Quotient.factor_mk]
    rcases D.𝔓.isPrime.mem_or_mem h2 with h | h
    · left
      rw [← map_one (Ideal.Quotient.mk D.𝔓.asIdeal), Ideal.Quotient.eq]; exact h
    · right
      show _ = -1
      rw [← map_one (Ideal.Quotient.mk D.𝔓.asIdeal), ← map_neg, Ideal.Quotient.eq]
      have : z - -1 = z + 1 := by ring
      rw [this]; exact h
  have h2 : ((Ideal.Quotient.factor hle).toAddMonoidHom '' (fibSet K (𝔭.asIdeal ^ 1) 1)).ncard
      ≤ 2 := le_trans (Set.ncard_le_ncard himg (Set.toFinite _)) (Set.ncard_insert_le _ _ |>.trans
        (by simp))
  have hn := D.n_pos
  have hU : (fibSet K (𝔭.asIdeal ^ 1) 1).ncard ≤ 2 * D.n := by
    have h3 : (fibSet K (𝔭.asIdeal ^ 1) 1).ncard * D.n ≤ 2 * D.n ^ (2 * 1) :=
      le_trans key (Nat.mul_le_mul_right _ h2)
    have h4 : (fibSet K (𝔭.asIdeal ^ 1) 1).ncard * D.n ≤ (2 * D.n) * D.n := by
      calc _ ≤ 2 * D.n ^ (2 * 1) := h3
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h4 hn
  have hUR : ((fibSet K (𝔭.asIdeal ^ 1) 1).ncard : ℝ) ≤ 2 * D.n := by exact_mod_cast hU
  have hqn : (D.q : ℝ) ≤ D.n := by
    have := D.card_le
    rw [pow_one] at this
    exact_mod_cast this
  have hq0 : (0 : ℝ) ≤ D.q := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
  push_cast
  calc ((fibSet K (𝔭.asIdeal ^ 1) 1).ncard : ℝ) * (1 / 2 * (D.q : ℝ) ^ 1)
      ≤ (2 * D.n) * (1 / 2 * (D.q : ℝ) ^ 1) := mul_le_mul_of_nonneg_right hUR (by positivity)
    _ = D.n * D.q := by ring
    _ ≤ D.n * D.n := mul_le_mul_of_nonneg_left hqn hn0
    _ = (D.n : ℝ) ^ (2 * 1) := by ring

/-- **Tamely ramified primes** (`2 ∉ 𝔭`): the norms of units have index at most 2 at every
level. -/
theorem unitFibreBound_ramified_tame (K : CField) (𝔭 : PrimeF K) (D : NonSplitData K 𝔭 2 1)
    (hram : ∀ x : 𝓞 K.K, tauO K x - x ∈ D.𝔓.asIdeal) (h2 : (2 : 𝓞 K.F) ∉ 𝔭.asIdeal) :
    ∀ k, 0 < k → UnitFibreBound K 𝔭 k (1 / 2) := by
  have hv0 : relTraceO K 1 ∉ 𝔭.asIdeal := by
    have : relTraceO K 1 = 2 := by
      have e2 : (2 : 𝓞 K.F) = 1 + 1 := by norm_num
      rw [e2]
      apply RingOfIntegers.ext; apply Subtype.ext; simp [relTrace]
    rw [this]; exact h2
  exact unitFibreBound_of_one K 𝔭 hv0 _ (by norm_num) (unitFibreBound_one_ramified K 𝔭 D hram)


/-! ## Inert primes: the norm of the residue fields -/

section Inert

variable (K : CField) (𝔭 : PrimeF K) (D : NonSplitData K 𝔭 1 2)

/-- Level 1 at an inert prime: `#(𝒪_K/𝔓) = q²` and `N z = 1` has at most `q + 1` solutions in
`𝒪_K/𝔓` (the norm of finite fields `𝔽_{q²}^× → 𝔽_q^×` is onto). -/
theorem unitFibreBound_one_inert {w : 𝓞 K.K} (hw : tauO K w - w ∉ D.𝔓.asIdeal) :
    UnitFibreBound K 𝔭 1 ((D.q : ℝ) / (D.q + 1)) := by
  classical
  have hPmax : D.𝔓.asIdeal.IsMaximal := D.𝔓.isMaximal
  have h𝔭max : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  let _ : Field (𝓞 K.K ⧸ D.𝔓.asIdeal) := Ideal.Quotient.field D.𝔓.asIdeal
  have hfinL : Finite (𝓞 K.K ⧸ D.𝔓.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ D.𝔓.ne_bot
  have hfink : Finite (𝓞 K.F ⧸ 𝔭.asIdeal) := finite_quotF K 𝔭.ne_bot
  have hleφ : 𝔭.asIdeal ≤ D.𝔓.asIdeal.comap (inclO K) := by rw [D.lies]
  have hleτ : D.𝔓.asIdeal ≤ D.𝔓.asIdeal.comap (tauO K) := fun x hx => D.stable x hx
  set φ := Ideal.quotientMap D.𝔓.asIdeal (inclO K) hleφ with hφ
  set τb := Ideal.quotientMap D.𝔓.asIdeal (tauO K) hleτ with hτb
  have hφinj : Function.Injective φ := by
    apply Ideal.quotientMap_injective'
    rw [D.lies]
  have hτφ : ∀ c, τb (φ c) = φ c := by
    intro c
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [hφ, hτb, Ideal.quotientMap_mk, Ideal.quotientMap_mk, tauO_inclO]
  have hττ : ∀ x, τb (τb x) = x := by
    intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hτb, Ideal.quotientMap_mk, Ideal.quotientMap_mk, tauO_tauO]
  have hτinj : Function.Injective τb := fun a b h => by rw [← hττ a, ← hττ b, h]
  have hquad : ∀ x : 𝓞 K.K, Ideal.Quotient.mk D.𝔓.asIdeal x * Ideal.Quotient.mk D.𝔓.asIdeal x
      = φ (Ideal.Quotient.mk _ (relTraceO K x)) * Ideal.Quotient.mk D.𝔓.asIdeal x
        - φ (Ideal.Quotient.mk _ (relNormO K x)) := by
    intro x
    rw [hφ, Ideal.quotientMap_mk, Ideal.quotientMap_mk, inclO_relTraceO, inclO_relNormO,
      ← map_mul, ← map_mul, ← map_sub]
    congr 1; ring
  -- (i) `𝒪_K/𝔓 = k + k g`
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (𝓞 K.K ⧸ D.𝔓.asIdeal)ˣ)
  obtain ⟨g0, hg0⟩ := Ideal.Quotient.mk_surjective (g : 𝓞 K.K ⧸ D.𝔓.asIdeal)
  have hgq := hquad g0
  rw [hg0] at hgq
  have hpow : ∀ j : ℕ, ∃ a b : 𝓞 K.F ⧸ 𝔭.asIdeal,
      (g : 𝓞 K.K ⧸ D.𝔓.asIdeal) ^ j = φ a + φ b * g := by
    intro j
    induction j with
    | zero => exact ⟨1, 0, by simp⟩
    | succ j ih =>
      obtain ⟨a, b, hab⟩ := ih
      refine ⟨-(b * Ideal.Quotient.mk _ (relNormO K g0)),
        a + b * Ideal.Quotient.mk _ (relTraceO K g0), ?_⟩
      rw [pow_succ, hab, map_neg, map_mul, map_add, map_mul]
      calc (φ a + φ b * (g : 𝓞 K.K ⧸ D.𝔓.asIdeal)) * g
          = φ a * g + φ b * ((g : 𝓞 K.K ⧸ D.𝔓.asIdeal) * g) := by ring
        _ = _ := by rw [hgq]; ring
  have hall : ∀ x : 𝓞 K.K ⧸ D.𝔓.asIdeal, ∃ a b : 𝓞 K.F ⧸ 𝔭.asIdeal, x = φ a + φ b * g := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, 0, by simp [hx]⟩
    · obtain ⟨j, hj⟩ := Submonoid.mem_powers_iff _ _ |>.1 (hg (Units.mk0 x hx))
      obtain ⟨a, b, hab⟩ := hpow j
      refine ⟨a, b, ?_⟩
      rw [← hab]
      have := congrArg (fun u : (𝓞 K.K ⧸ D.𝔓.asIdeal)ˣ => (u : 𝓞 K.K ⧸ D.𝔓.asIdeal)) hj
      simpa using this.symm
  have hn_le : D.n ≤ D.q ^ 2 := by
    have hsurj : Function.Surjective
        (fun p : (𝓞 K.F ⧸ 𝔭.asIdeal) × (𝓞 K.F ⧸ 𝔭.asIdeal) =>
          φ p.1 + φ p.2 * (g : 𝓞 K.K ⧸ D.𝔓.asIdeal)) := by
      intro x
      obtain ⟨a, b, hab⟩ := hall x
      exact ⟨(a, b), hab.symm⟩
    have := Nat.card_le_card_of_surjective _ hsurj
    rw [Nat.card_prod] at this
    show Nat.card (𝓞 K.K ⧸ D.𝔓.asIdeal) ≤ _
    rw [pow_two]; exact this
  -- (ii) the solutions of `x τx = 1`
  set V : Set (𝓞 K.K ⧸ D.𝔓.asIdeal) := {x | x * τb x = 1} with hV
  set θ : 𝓞 K.K ⧸ D.𝔓.asIdeal := Ideal.Quotient.mk _ w with hθ
  have hθ' : τb θ - θ ≠ 0 := by
    rw [hθ, hτb, Ideal.quotientMap_mk, ← map_sub, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact hw
  have ey : ∀ x : 𝓞 K.K ⧸ D.𝔓.asIdeal, ∃ y : 𝓞 K.K ⧸ D.𝔓.asIdeal,
      x ∈ V → (y ≠ 0 ∧ y = x * τb y) := by
    intro x
    by_cases hxV : x ∈ V
    · have hxV' : x * τb x = 1 := hxV
      by_cases h1 : 1 + x = 0
      · refine ⟨τb θ - θ, fun _ => ⟨hθ', ?_⟩⟩
        have hx : x = -1 := by rw [← add_eq_zero_iff_eq_neg']; exact h1
        rw [hx, map_sub, hττ]; ring
      · refine ⟨1 + x, fun _ => ⟨h1, ?_⟩⟩
        rw [map_add, map_one, mul_add, hxV', mul_one, add_comm]
    · exact ⟨0, fun h => absurd h hxV⟩
  choose y hy using ey
  set kstar : Set (𝓞 K.F ⧸ 𝔭.asIdeal) := {c | c ≠ 0} with hkstar
  have hinj : (V ×ˢ kstar).ncard ≤ ({u : 𝓞 K.K ⧸ D.𝔓.asIdeal | u ≠ 0}).ncard := by
    have hrel : ∀ p ∈ V ×ˢ kstar, φ p.2 * y p.1 ≠ 0 ∧
        φ p.2 * y p.1 = p.1 * τb (φ p.2 * y p.1) := by
      rintro ⟨x, c⟩ ⟨hx, hc⟩
      obtain ⟨hy1, hy2⟩ := hy x hx
      have hc' : φ c ≠ 0 := by
        intro h0
        apply hc
        apply hφinj
        rw [h0, map_zero]
      refine ⟨mul_ne_zero hc' hy1, ?_⟩
      show φ c * y x = x * τb (φ c * y x)
      rw [map_mul, hτφ]
      calc φ c * y x = φ c * (x * τb (y x)) := by rw [← hy2]
        _ = _ := by ring
    refine Set.ncard_le_ncard_of_injOn
      (fun p : (𝓞 K.K ⧸ D.𝔓.asIdeal) × (𝓞 K.F ⧸ 𝔭.asIdeal) => φ p.2 * y p.1) ?_ ?_
      (Set.toFinite _)
    · intro p hp
      exact (hrel p hp).1
    · rintro ⟨x, c⟩ hp ⟨x', c'⟩ hp' hpp
      obtain ⟨h1, h2⟩ := hrel _ hp
      obtain ⟨h1', h2'⟩ := hrel _ hp'
      have hpp' : φ c * y x = φ c' * y x' := hpp
      simp only at h1 h2 h1' h2'
      have hx : x = x' := by
        have hτu : τb (φ c * y x) ≠ 0 := fun h0 => h1 (hτinj (by rw [h0, map_zero]))
        have h2'' : φ c * y x = x' * τb (φ c * y x) := by
          rw [hpp']; exact h2'
        have : (x - x') * τb (φ c * y x) = 0 := by
          rw [sub_mul, ← h2, ← h2'', sub_self]
        rcases mul_eq_zero.1 this with h | h
        · exact sub_eq_zero.1 h
        · exact absurd h hτu
      subst hx
      have hy1 := (hy x hp.1).1
      have hc : φ c = φ c' := mul_right_cancel₀ hy1 hpp'
      exact Prod.ext rfl (hφinj hc)
  have hkcard : kstar.ncard = D.q - 1 := by
    have : kstar = ({0} : Set (𝓞 K.F ⧸ 𝔭.asIdeal))ᶜ := by ext c; simp [hkstar]
    rw [this, Set.ncard_compl, Set.ncard_singleton]
    rfl
  have hucard : ({u : 𝓞 K.K ⧸ D.𝔓.asIdeal | u ≠ 0}).ncard = D.n - 1 := by
    have : {u : 𝓞 K.K ⧸ D.𝔓.asIdeal | u ≠ 0} = ({0} : Set (𝓞 K.K ⧸ D.𝔓.asIdeal))ᶜ := by
      ext c; simp
    rw [this, Set.ncard_compl, Set.ncard_singleton]
    rfl
  rw [Set.ncard_prod, hkcard, hucard] at hinj
  have hq2 : 2 ≤ D.q := by
    have : Nontrivial (𝓞 K.F ⧸ 𝔭.asIdeal) := Ideal.Quotient.nontrivial_iff.2 𝔭.isPrime.ne_top
    exact Finite.one_lt_card
  have hVcard : V.ncard ≤ D.q + 1 := by
    have h1 : V.ncard * (D.q - 1) ≤ (D.q + 1) * (D.q - 1) := by
      refine le_trans hinj ?_
      have : D.n - 1 ≤ D.q ^ 2 - 1 := Nat.sub_le_sub_right hn_le 1
      refine le_trans this (le_of_eq ?_)
      have gen : ∀ q : ℕ, 2 ≤ q → q ^ 2 - 1 = (q + 1) * (q - 1) := by
        intro q hq
        obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        apply Nat.sub_eq_of_eq_add
        ring
      exact gen _ hq2
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  -- the fibre at level 1
  unfold UnitFibreBound
  have e : Nat.card {z : 𝓞 K.K ⧸ (𝔭.asIdeal ^ 1).map (inclO K) //
      normModI K (𝔭.asIdeal ^ 1) z = 1} = (fibSet K (𝔭.asIdeal ^ 1) 1).ncard :=
    Nat.card_coe_set_eq (fibSet K (𝔭.asIdeal ^ 1) 1)
  rw [e, D.card_quotK 1, D.card_quotF 1]
  have hfin := finite_quotK K (pow_ne_zero 1 𝔭.ne_bot)
  have hle : (𝔭.asIdeal ^ 1).map (inclO K) ≤ D.𝔓.asIdeal := by
    rw [D.map_pow_eq]; exact Ideal.pow_le_self (by norm_num)
  have key := ncard_mul_card_le (Ideal.Quotient.factor hle).toAddMonoidHom
    (Ideal.Quotient.factor_surjective hle) (fibSet K (𝔭.asIdeal ^ 1) 1)
  rw [D.card_quotK 1] at key
  have himg : (Ideal.Quotient.factor hle).toAddMonoidHom '' (fibSet K (𝔭.asIdeal ^ 1) 1) ⊆ V := by
    rintro _ ⟨zq, hzq, rfl⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective zq
    have hz : Ideal.Quotient.mk (𝔭.asIdeal ^ 1) (relNormO K z) = 1 := hzq
    rw [← map_one (Ideal.Quotient.mk (𝔭.asIdeal ^ 1)), Ideal.Quotient.eq, pow_one] at hz
    have h1 : z * tauO K z - 1 ∈ D.𝔓.asIdeal := by
      have := (incl_mem_iff K D.lies _).2 hz
      rwa [map_sub, inclO_relNormO, map_one] at this
    show (Ideal.Quotient.factor hle) (Ideal.Quotient.mk _ z)
      * τb ((Ideal.Quotient.factor hle) (Ideal.Quotient.mk _ z)) = 1
    rw [Ideal.Quotient.factor_mk, hτb, Ideal.quotientMap_mk, ← map_mul,
      ← map_one (Ideal.Quotient.mk D.𝔓.asIdeal), Ideal.Quotient.eq]
    exact h1
  have hn := D.n_pos
  have hU : (fibSet K (𝔭.asIdeal ^ 1) 1).ncard ≤ D.q + 1 := by
    have h3 : (fibSet K (𝔭.asIdeal ^ 1) 1).ncard * D.n ≤ V.ncard * D.n := by
      have e11 : D.n ^ (1 * 1) = D.n := by norm_num
      rw [e11] at key
      exact le_trans key (Nat.mul_le_mul_right _ (Set.ncard_le_ncard himg (Set.toFinite _)))
    exact le_trans (Nat.le_of_mul_le_mul_right h3 hn) hVcard
  have hUR : ((fibSet K (𝔭.asIdeal ^ 1) 1).ncard : ℝ) ≤ D.q + 1 := by exact_mod_cast hU
  have hqn : (D.q : ℝ) ^ 2 ≤ D.n := by exact_mod_cast D.card_le
  have hq0 : (0 : ℝ) < D.q := by exact_mod_cast D.q_pos
  push_cast
  calc ((fibSet K (𝔭.asIdeal ^ 1) 1).ncard : ℝ) * ((D.q : ℝ) / (D.q + 1) * (D.q : ℝ) ^ 1)
      ≤ ((D.q : ℝ) + 1) * ((D.q : ℝ) / (D.q + 1) * (D.q : ℝ) ^ 1) :=
        mul_le_mul_of_nonneg_right hUR (by positivity)
    _ = (D.q : ℝ) ^ 2 := by field_simp
    _ ≤ D.n := hqn
    _ = (D.n : ℝ) ^ (1 * 1) := by simp

end Inert


/-! ## The norm Kneser inequality from the wild case alone -/

theorem relTraceO_one (K : CField) : relTraceO K 1 = 2 := by
  have e2 : (2 : 𝓞 K.F) = 1 + 1 := by norm_num
  rw [e2]
  apply RingOfIntegers.ext; apply Subtype.ext; simp [relTrace]

theorem qv_eq_card (K : CField) (𝔭 : PrimeF K) : qv K 𝔭 = Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal) := by
  rw [qv, Ideal.absNorm_apply, Submodule.cardQuot_apply]

/-- **(LC), unramified case, proved**: `UnitNormsInert K` holds for every `K`. -/
theorem unitNormsInert (K : CField) : UnitNormsInert K := by
  intro 𝔭 k hk hkind
  obtain ⟨D, w, hw⟩ := nonSplitData_inert K 𝔭 hkind
  have hd : localDensity K 𝔭 = (D.q : ℝ) / (D.q + 1) := by
    simp only [localDensity, hkind, qv_eq_card]
    rfl
  rw [hd]
  have hv0 : ∃ v0, relTraceO K v0 ∉ 𝔭.asIdeal := by
    by_contra hcon
    push Not at hcon
    apply hw
    have h1 : (2 : 𝓞 K.K) ∈ D.𝔓.asIdeal := by
      have := (incl_mem_iff K D.lies _).2 (hcon 1)
      rwa [relTraceO_one, map_ofNat] at this
    have h2 : w + tauO K w ∈ D.𝔓.asIdeal := by
      have := (incl_mem_iff K D.lies _).2 (hcon w)
      rwa [inclO_relTraceO] at this
    have : tauO K w - w = (w + tauO K w) - 2 * w := by ring
    rw [this]
    exact Ideal.sub_mem _ h2 (Ideal.mul_mem_right _ _ h1)
  obtain ⟨v0, hv0⟩ := hv0
  have hq0 : (0 : ℝ) ≤ D.q := Nat.cast_nonneg _
  exact unitFibreBound_of_one K 𝔭 hv0 _ (by positivity) (unitFibreBound_one_inert K 𝔭 D hw) k hk

/-- (L) **Norms of units at the ramified primes above 2** (wild ramification): the statement of
`UnitNormsRamified` for the primes `𝔭 ∣ 2` only. This is (LC) of `part3.tex`
(`[𝒪_v^× : N 𝒪_{K,v}^×] = 2` for a ramified quadratic extension `K_v/F_v` of a finite extension
`F_v` of `ℚ_2`), at finite level: at most `2 q^k` elements of `𝒪_K/𝔭^k𝒪_K` have norm `≡ 1`
modulo `𝔭^k`. -/
def UnitNormsWild (K : CField) : Prop :=
  ∀ (𝔭 : PrimeF K) (k : ℕ), 0 < k → kindOf K 𝔭 = .ramified → (2 : 𝓞 K.F) ∈ 𝔭.asIdeal →
    UnitFibreBound K 𝔭 k (1 / 2)

/-- `UnitNormsRamified K` from its wild case: the tame case is proved. -/
theorem unitNormsRamified_of_wild (K : CField) (h : UnitNormsWild K) : UnitNormsRamified K := by
  intro 𝔭 k hk hkind
  have hd : localDensity K 𝔭 = 1 / 2 := by simp only [localDensity, hkind]
  rw [hd]
  by_cases h2 : (2 : 𝓞 K.F) ∈ 𝔭.asIdeal
  · exact h 𝔭 k hk hkind h2
  · obtain ⟨D, hram⟩ := nonSplitData_ramified K 𝔭 hkind
    exact unitFibreBound_ramified_tame K 𝔭 D hram h2 k hk

/-- **Theorem `cm:thm:NK`** (norm Kneser inequality at the finite places, `NormKneserLevel K`)
for every `K/F`, from the single hypothesis `UnitNormsWild K` on the ramified primes above 2. -/
theorem normKneserLevel_of_wild (K : CField) (h : UnitNormsWild K) : NormKneserLevel K :=
  normKneserLevel_of_unitNorms K (unitNormsInert K) (unitNormsRamified_of_wild K h)

/-- **Theorem `cm:thm:NK`, unconditionally**, when no prime of `F` above 2 ramifies in `K`. -/
theorem normKneserLevel_of_two_unramified (K : CField)
    (h : ∀ 𝔭 : PrimeF K, kindOf K 𝔭 = .ramified → (2 : 𝓞 K.F) ∉ 𝔭.asIdeal) :
    NormKneserLevel K :=
  normKneserLevel_of_wild K fun 𝔭 _ _ hkind h2 => absurd h2 (h 𝔭 hkind)

end

end NKLevel
end PartIV
end ArithmeticRigidity
