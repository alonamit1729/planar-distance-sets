/-
# Part IV: the local factor at a split prime (Definition `cm:def:local`, `v` split)

For a prime `𝔭` of `F` with a prime `P` of `K` above it such that `τP ≠ P`
(`IsSplitPrime K 𝔭`), and every `k`:

* `pow_inf_conj_pow`: `P^k ∩ τP^k = 𝔭^k 𝒪_K`;
* `mem_pow_of_incl_mem`, `exists_sub_mem_pow`, `exists_quot_equiv`: `𝒪_F / 𝔭^k ≅ 𝒪_K / P^k`;
* **`splitStructure_of_isSplitPrime`**: `𝒪_K / 𝔭^k 𝒪_K ≅ 𝒪_F/𝔭^k × 𝒪_F/𝔭^k` with the norm equal
  to the product of the coordinates (`SplitStructure K 𝔭 k`).

The proofs are elementary (no ramification theory): with `t ∈ P`, `τt ∉ P` the trace
`c = t + τt` is a unit modulo `𝔭`, and for `x ∈ P ∩ τP` one has `x c² ∈ 𝔭 𝒪_K`.
No `sorry`, no axioms beyond the three standard ones.
-/
import ArithmeticRigidity.PartIV.NKLevelLocal

open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace NKLevel

open PartIII PartII.NormKneser

noncomputable section

attribute [local instance] numberField_K numberField_F

/-! ## Conjugate ideals -/

/-- `τ(P)`, as `τ⁻¹(P)` (`τ` is an involution). -/
def conjIdeal (K : CField) (P : Ideal (𝓞 K.K)) : Ideal (𝓞 K.K) := P.comap (tauO K)

theorem mem_conjIdeal (K : CField) {P : Ideal (𝓞 K.K)} {x : 𝓞 K.K} :
    x ∈ conjIdeal K P ↔ tauO K x ∈ P := Iff.rfl

theorem conjIdeal_conjIdeal (K : CField) (P : Ideal (𝓞 K.K)) :
    conjIdeal K (conjIdeal K P) = P := by
  ext x; simp [mem_conjIdeal, tauO_tauO]

theorem tauO_surjective (K : CField) : Function.Surjective (tauO K) :=
  fun x => ⟨tauO K x, tauO_tauO K x⟩

theorem conjIdeal_isMaximal (K : CField) {P : Ideal (𝓞 K.K)} (hP : P.IsMaximal) :
    (conjIdeal K P).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective (tauO K) (tauO_surjective K)

theorem tauO_mem_conj_pow (K : CField) {P : Ideal (𝓞 K.K)} {x : 𝓞 K.K} (k : ℕ) (hx : x ∈ P ^ k) :
    tauO K x ∈ conjIdeal K P ^ k := by
  have h1 : P.map (tauO K) ≤ conjIdeal K P := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    show tauO K (tauO K y) ∈ P
    rwa [tauO_tauO]
  have h2 : tauO K x ∈ (P ^ k).map (tauO K) := Ideal.mem_map_of_mem _ hx
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono h1 k h2

theorem tauO_mem_pow (K : CField) {P : Ideal (𝓞 K.K)} {x : 𝓞 K.K} (k : ℕ)
    (hx : x ∈ conjIdeal K P ^ k) : tauO K x ∈ P ^ k := by
  have := tauO_mem_conj_pow K k hx
  rwa [conjIdeal_conjIdeal] at this

/-- If `c ∉ 𝔭` (maximal) and `a c ∈ 𝔭^k` then `a ∈ 𝔭^k`. -/
theorem mem_pow_of_mul_mem {A : Type*} [CommRing A] {𝔭 : Ideal A} (h𝔭 : 𝔭.IsMaximal) {a c : A}
    (k : ℕ) (hc : c ∉ 𝔭) (h : a * c ∈ 𝔭 ^ k) : a ∈ 𝔭 ^ k := by
  have h1 : Ideal.span {c} ⊔ 𝔭 = ⊤ := by
    by_contra hne
    have := h𝔭.eq_of_le hne le_sup_right
    exact hc (this ▸ Ideal.mem_sup_left (Ideal.subset_span rfl))
  have h2 : Ideal.span {c} ⊔ 𝔭 ^ k = ⊤ := Ideal.sup_pow_eq_top h1
  have h3 : (1 : A) ∈ Ideal.span {c} ⊔ 𝔭 ^ k := by rw [h2]; trivial
  obtain ⟨r, m, hm, hrm⟩ := Ideal.mem_span_singleton_sup.1 h3
  have : a = r * (a * c) + a * m := by
    calc a = a * 1 := (mul_one a).symm
      _ = a * (r * c + m) := by rw [hrm]
      _ = _ := by ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ hm)

/-! ## A split prime: `P ≠ τP` over `𝔭` -/

section Split

variable (K : CField) {P : Ideal (𝓞 K.K)} {𝔭 : Ideal (𝓞 K.F)}

theorem trace_notMem (hover : P.comap (inclO K) = 𝔭) {t : 𝓞 K.K} (ht : t ∈ P)
    (ht' : tauO K t ∉ P) : relTraceO K t ∉ 𝔭 := by
  intro h
  rw [← hover, Ideal.mem_comap, inclO_relTraceO] at h
  exact ht' ((Ideal.add_mem_iff_right _ ht).1 h)

theorem comap_conj (hover : P.comap (inclO K) = 𝔭) : (conjIdeal K P).comap (inclO K) = 𝔭 := by
  rw [← hover]
  ext a
  simp only [Ideal.mem_comap, mem_conjIdeal, tauO_inclO]

/-- `P ∩ τP ⊆ 𝔭 𝒪_K` at a split prime. -/
theorem inf_conj_le_map (h𝔭 : 𝔭.IsMaximal) (hover : P.comap (inclO K) = 𝔭) {t : 𝓞 K.K}
    (ht : t ∈ P) (ht' : tauO K t ∉ P) : P ⊓ conjIdeal K P ≤ 𝔭.map (inclO K) := by
  intro x hx
  obtain ⟨hxP, hxQ⟩ := hx
  have hxQ' : tauO K x ∈ P := hxQ
  set c := relTraceO K t with hc
  have hcn : c ∉ 𝔭 := trace_notMem K hover ht ht'
  obtain ⟨c', i, hi, hci⟩ := h𝔭.exists_inv hcn
  have memJ : ∀ r : 𝓞 K.F, inclO K r ∈ P → inclO K r ∈ 𝔭.map (inclO K) := by
    intro r hr
    exact Ideal.mem_map_of_mem _ (by rw [← hover]; exact hr)
  -- three elements of `𝔭 𝒪_K`
  have h1 : x + tauO K x ∈ 𝔭.map (inclO K) := by
    rw [← inclO_relTraceO]
    apply memJ
    rw [inclO_relTraceO]
    exact P.add_mem hxP hxQ'
  have h2 : x * t + tauO K x * tauO K t ∈ 𝔭.map (inclO K) := by
    have e : inclO K (relTraceO K (x * t)) = x * t + tauO K x * tauO K t := by
      rw [inclO_relTraceO, map_mul]
    rw [← e]
    apply memJ
    rw [e]
    exact P.add_mem (P.mul_mem_left _ ht) (P.mul_mem_right _ hxQ')
  have h3 : t * tauO K t ∈ 𝔭.map (inclO K) := by
    rw [← inclO_relNormO]
    apply memJ
    rw [inclO_relNormO]
    exact P.mul_mem_right _ ht
  have h4 : x * (t - tauO K t) ∈ 𝔭.map (inclO K) := by
    have : x * (t - tauO K t) = (x * t + tauO K x * tauO K t) - (x + tauO K x) * tauO K t := by ring
    rw [this]
    exact Ideal.sub_mem _ h2 (Ideal.mul_mem_right _ _ h1)
  have h5 : x * inclO K c ^ 2 ∈ 𝔭.map (inclO K) := by
    have : x * inclO K c ^ 2 = x * (t - tauO K t) * (t - tauO K t) + 4 * x * (t * tauO K t) := by
      rw [hc, inclO_relTraceO]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h4) (Ideal.mul_mem_left _ _ h3)
  have h6 : inclO K c' * inclO K c + inclO K i = 1 := by
    rw [← map_mul, ← map_add, hci, map_one]
  have h7 : x = (x * inclO K c ^ 2) * inclO K c' ^ 2
      + inclO K i * (x * (2 * inclO K c' * inclO K c + inclO K i)) := by
    calc x = x * (inclO K c' * inclO K c + inclO K i) ^ 2 := by rw [h6]; ring
      _ = _ := by ring
  rw [h7]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h5)
    (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hi))

theorem sup_conj_eq_top (hP : P.IsMaximal) {t : 𝓞 K.K} (ht : t ∈ P) (ht' : tauO K t ∉ P) :
    P ⊔ conjIdeal K P = ⊤ := by
  refine Ideal.IsMaximal.coprime_of_ne hP (conjIdeal_isMaximal K hP) ?_
  intro h
  apply ht'
  have : t ∈ conjIdeal K P := h ▸ ht
  exact this

/-- `P^k ∩ τP^k = 𝔭^k 𝒪_K` at a split prime. -/
theorem pow_inf_conj_pow (hP : P.IsMaximal) (h𝔭 : 𝔭.IsMaximal) (hover : P.comap (inclO K) = 𝔭)
    {t : 𝓞 K.K} (ht : t ∈ P) (ht' : tauO K t ∉ P) (k : ℕ) :
    P ^ k ⊓ conjIdeal K P ^ k = (𝔭 ^ k).map (inclO K) := by
  have hco : P ⊔ conjIdeal K P = ⊤ := sup_conj_eq_top K hP ht ht'
  have hcok : IsCoprime (P ^ k) (conjIdeal K P ^ k) :=
    IsCoprime.pow (Ideal.isCoprime_iff_sup_eq.2 hco)
  apply le_antisymm
  · rw [← Ideal.mul_eq_inf_of_isCoprime hcok, ← mul_pow,
      Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.2 hco), Ideal.map_pow]
    exact Ideal.pow_right_mono (inf_conj_le_map K h𝔭 hover ht ht') k
  · rw [Ideal.map_pow]
    refine le_inf (Ideal.pow_right_mono ?_ k) (Ideal.pow_right_mono ?_ k)
    · rw [Ideal.map_le_iff_le_comap, hover]
    · rw [Ideal.map_le_iff_le_comap, comap_conj K hover]

/-- `𝒪_F ∩ P^k = 𝔭^k` at a split prime. -/
theorem mem_pow_of_incl_mem (hP : P.IsMaximal) (h𝔭 : 𝔭.IsMaximal)
    (hover : P.comap (inclO K) = 𝔭) {t : 𝓞 K.K} (ht : t ∈ P) (ht' : tauO K t ∉ P) (k : ℕ)
    {a : 𝓞 K.F} (ha : inclO K a ∈ P ^ k) : a ∈ 𝔭 ^ k := by
  have h1 : inclO K a ∈ conjIdeal K P ^ k := by
    have := tauO_mem_conj_pow K k ha
    rwa [tauO_inclO] at this
  have h2 : inclO K a ∈ (𝔭 ^ k).map (inclO K) := by
    rw [← pow_inf_conj_pow K hP h𝔭 hover ht ht' k]
    exact ⟨ha, h1⟩
  have h3 := (mem_of_mem_map K (𝔭 ^ k) h2).2 t
  rw [tauO_inclO, mul_comm, relTraceO_incl_mul] at h3
  exact mem_pow_of_mul_mem h𝔭 k (trace_notMem K hover ht ht') h3

/-- `𝒪_F → 𝒪_K / P^k` is onto at a split prime. -/
theorem exists_sub_mem_pow (hP : P.IsMaximal) {t : 𝓞 K.K} (ht : t ∈ P) (ht' : tauO K t ∉ P)
    (k : ℕ) (z : 𝓞 K.K) : ∃ a : 𝓞 K.F, z - inclO K a ∈ P ^ k := by
  have hco : P ^ k ⊔ conjIdeal K P ^ k = ⊤ :=
    Ideal.pow_sup_pow_eq_top (sup_conj_eq_top K hP ht ht')
  have h1 : (1 : 𝓞 K.K) ∈ P ^ k ⊔ conjIdeal K P ^ k := by rw [hco]; trivial
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 h1
  refine ⟨relTraceO K (z * v), ?_⟩
  rw [inclO_relTraceO]
  have h2 : tauO K (z * v) ∈ P ^ k := tauO_mem_pow K k (Ideal.mul_mem_left _ _ hv)
  have : z - (z * v + tauO K (z * v)) = z * u - tauO K (z * v) := by
    calc z - (z * v + tauO K (z * v)) = z * 1 - (z * v + tauO K (z * v)) := by rw [mul_one]
      _ = z * (u + v) - (z * v + tauO K (z * v)) := by rw [huv]
      _ = _ := by ring
  rw [this]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hu) h2


/-- `𝒪_F / 𝔭^k ≅ 𝒪_K / P^k` at a split prime. -/
theorem exists_quot_equiv (hP : P.IsMaximal) (h𝔭 : 𝔭.IsMaximal)
    (hover : P.comap (inclO K) = 𝔭) {t : 𝓞 K.K} (ht : t ∈ P) (ht' : tauO K t ∉ P) (k : ℕ) :
    ∃ φ : (𝓞 K.F ⧸ 𝔭 ^ k) ≃+* (𝓞 K.K ⧸ P ^ k),
      ∀ a, φ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (inclO K a) := by
  have hle : 𝔭 ^ k ≤ (P ^ k).comap (inclO K) := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    refine Ideal.pow_right_mono ?_ k
    rw [Ideal.map_le_iff_le_comap, hover]
  refine ⟨RingEquiv.ofBijective (Ideal.quotientMap (P ^ k) (inclO K) hle) ⟨?_, ?_⟩, fun a => rfl⟩
  · apply Ideal.quotientMap_injective'
    intro a ha
    exact mem_pow_of_incl_mem K hP h𝔭 hover ht ht' k ha
  · intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := exists_sub_mem_pow K hP ht ht' k z
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    exact (Ideal.Quotient.eq.2 ha).symm

/-- The split structure: `𝒪_K / 𝔭^k 𝒪_K ≅ 𝒪_F/𝔭^k × 𝒪_F/𝔭^k`, with the norm as product. -/
theorem splitStructure_aux (hP : P.IsMaximal) (h𝔭 : 𝔭.IsMaximal)
    (hover : P.comap (inclO K) = 𝔭) {t : 𝓞 K.K} (ht : t ∈ P) (ht' : tauO K t ∉ P) (k : ℕ) :
    ∃ e : (𝓞 K.K ⧸ (𝔭 ^ k).map (inclO K)) ≃+ (𝓞 K.F ⧸ 𝔭 ^ k) × (𝓞 K.F ⧸ 𝔭 ^ k),
      ∀ z, normModI K (𝔭 ^ k) z = (e z).1 * (e z).2 := by
  have hQ : (conjIdeal K P).IsMaximal := conjIdeal_isMaximal K hP
  have hoverQ := comap_conj K hover
  have htQ : tauO K t ∈ conjIdeal K P := by rw [mem_conjIdeal, tauO_tauO]; exact ht
  have htQ' : tauO K (tauO K t) ∉ conjIdeal K P := by rw [tauO_tauO]; exact ht'
  obtain ⟨φP, hφP⟩ := exists_quot_equiv K hP h𝔭 hover ht ht' k
  obtain ⟨φQ, hφQ⟩ := exists_quot_equiv K hQ h𝔭 hoverQ htQ htQ' k
  have hco : IsCoprime (P ^ k) (conjIdeal K P ^ k) :=
    IsCoprime.pow (Ideal.isCoprime_iff_sup_eq.2 (sup_conj_eq_top K hP ht ht'))
  obtain ⟨e0, he0⟩ : ∃ e0 : (𝓞 K.K ⧸ (𝔭 ^ k).map (inclO K)) ≃+*
      (𝓞 K.K ⧸ P ^ k) × (𝓞 K.K ⧸ conjIdeal K P ^ k),
      ∀ x : 𝓞 K.K, e0 (Ideal.Quotient.mk _ x) = (Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ x) :=
    ⟨(Ideal.quotEquivOfEq (pow_inf_conj_pow K hP h𝔭 hover ht ht' k).symm).trans
      (Ideal.quotientInfEquivQuotientProd _ _ hco), fun x => rfl⟩
  refine ⟨e0.toAddEquiv.trans (AddEquiv.prodCongr φP.symm.toAddEquiv φQ.symm.toAddEquiv), ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (φP.symm (Ideal.Quotient.mk _ x))
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (φQ.symm (Ideal.Quotient.mk _ x))
  have e1 : (e0.toAddEquiv.trans (AddEquiv.prodCongr φP.symm.toAddEquiv φQ.symm.toAddEquiv))
      (Ideal.Quotient.mk _ x) = (Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ b) := by
    show (φP.symm (e0 (Ideal.Quotient.mk _ x)).1, φQ.symm (e0 (Ideal.Quotient.mk _ x)).2) = _
    rw [he0, ha, hb]
  rw [e1, normModI_mk]
  show _ = Ideal.Quotient.mk (𝔭 ^ k) a * Ideal.Quotient.mk (𝔭 ^ k) b
  rw [← map_mul, Ideal.Quotient.eq]
  have ha' : x - inclO K a ∈ P ^ k := by
    have : φP (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ x := by
      rw [ha, RingEquiv.apply_symm_apply]
    rw [hφP] at this
    exact Ideal.Quotient.eq.1 this.symm
  have hb' : x - inclO K b ∈ conjIdeal K P ^ k := by
    have : φQ (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ x := by
      rw [hb, RingEquiv.apply_symm_apply]
    rw [hφQ] at this
    exact Ideal.Quotient.eq.1 this.symm
  have hb'' : tauO K x - inclO K b ∈ P ^ k := by
    have := tauO_mem_pow K k hb'
    rwa [map_sub, tauO_inclO] at this
  apply mem_pow_of_incl_mem K hP h𝔭 hover ht ht' k
  have : inclO K (relNormO K x - a * b)
      = (x - inclO K a) * tauO K x + inclO K a * (tauO K x - inclO K b) := by
    rw [map_sub, inclO_relNormO, map_mul]; ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha') (Ideal.mul_mem_left _ _ hb'')

end Split

/-- **The split structure holds at every split prime** (Definition `cm:def:local`:
`K_v = F_v × F_v`, `N(x₁, x₂) = x₁x₂`). -/
theorem splitStructure_of_isSplitPrime (K : CField) (𝔭 : PrimeF K) (h : IsSplitPrime K 𝔭)
    (k : ℕ) : SplitStructure K 𝔭 k := by
  obtain ⟨𝔓, hover, hns⟩ := h
  have : ∃ t ∈ 𝔓.asIdeal, tauO K t ∉ 𝔓.asIdeal := by
    by_contra hcon
    push Not at hcon
    apply hns
    intro x hx
    exact ⟨tauO K x, hcon x hx, rfl⟩
  obtain ⟨t, ht, ht'⟩ := this
  exact splitStructure_aux K 𝔓.isMaximal 𝔭.isMaximal hover ht ht' k

theorem isSplitPrime_of_kindOf (K : CField) (𝔭 : PrimeF K) (h : kindOf K 𝔭 = .split) :
    IsSplitPrime K 𝔭 := by
  classical
  by_contra hns
  unfold kindOf at h
  rw [if_neg hns] at h
  split_ifs at h

/-- The split structure at the primes of kind `split` (first hypothesis of `localTwoSet_of`). -/
theorem splitStructure_of_kindOf (K : CField) (𝔭 : PrimeF K) (k : ℕ) (_hk : 0 < k)
    (h : kindOf K 𝔭 = .split) : SplitStructure K 𝔭 k :=
  splitStructure_of_isSplitPrime K 𝔭 (isSplitPrime_of_kindOf K 𝔭 h) k

end

end NKLevel
end PartIV
end ArithmeticRigidity
