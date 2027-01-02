module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.Simultaneous

@[expose] public section

/-!
# The two conjugations on complex embeddings

The input field need only be stable under complex conjugation. In particular
we can select orbits before knowing whether it is a number field.
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion Real

namespace Places

variable {K : Subfield ℂ} (hK : Stable K)

/-- Conjugate in the domain. -/
def invol : K →+* K :=
  ((starRingEnd ℂ).comp K.subtype).codRestrict K (fun z => hK _ z.property)

theorem twice : Function.Involutive (invol hK) :=
  fun z => Subtype.ext (Complex.conj_conj (z : ℂ))

/-- Precomposition sends a rotation to its reciprocal. -/
def pre (σ : K →+* ℂ) := σ.comp (invol hK)

/-- Postcomposition pairs the two places of a complex conjugate pair. -/
def post (σ : K →+* ℂ) := (starRingEnd ℂ).comp σ

@[simp] theorem pre_pre (σ : K →+* ℂ) : pre hK (pre hK σ) = σ :=
  RingHom.ext fun z => congrArg σ (twice hK z)

@[simp] theorem post_post (σ : K →+* ℂ) : post (post σ) = σ :=
  RingHom.ext fun z => Complex.conj_conj (σ z)

theorem pre_post (σ : K →+* ℂ) : pre hK (post σ) = post (pre hK σ) := rfl

theorem pre_multiplier (σ : K →+* ℂ) {g : Motion} (hu : ‖g.u‖ = 1) :
    multiplier (pre hK σ) g = (multiplier σ g)⁻¹ := by
  have he : invol hK (into K g.u) = (into K g.u)⁻¹ := by
    by_cases hm : g.u ∈ K
    · apply Subtype.ext
      change conj (into K g.u : ℂ) = (into K g.u : ℂ)⁻¹
      rw [into_coe hm,Complex.inv_eq_conj hu]
    simp [into,hm]
  change σ (invol hK (into K g.u)) = _
  rw [he,map_inv₀]
  rfl

theorem post_multiplier (σ : K →+* ℂ) (g : Motion) :
    multiplier (post σ) g = conj (multiplier σ g) := rfl

theorem real_multiplier {σ : K →+* ℂ} (h : post σ = σ) (g : Motion) :
    (multiplier σ g).im = 0 :=
  Complex.conj_eq_iff_im.mp (congrArg (fun τ => multiplier τ g) h)

theorem compact_multiplier {σ : K →+* ℂ} (h : pre hK σ = post σ) {g : Motion}
    (hu : ‖g.u‖ = 1) (hg : g.u ∈ K) : ‖multiplier σ g‖ = 1 := by
  have hn : into K g.u ≠ 0 := by
    intro e
    have hr := into_coe hg
    rw [e] at hr
    simp [← hr] at hu
  have he := pre_multiplier hK σ hu
  rw [h,post_multiplier] at he
  have ht := Complex.mul_conj (multiplier σ g)
  rw [he,mul_inv_cancel₀ (show multiplier σ g ≠ 0 from fun e => hn (σ.injective (e.trans (map_zero σ).symm))),Complex.normSq_eq_norm_sq] at ht
  have hr : (1:ℝ) = ‖multiplier σ g‖^2 := by exact_mod_cast ht
  nlinarith [norm_nonneg (multiplier σ g)]

/-- A fixed embedding for precomposition forces all the generators to be ±1.
Hence all embeddings agree. -/
theorem uniqueness {P : Finset ℂ} {H : ℝ}
    {σ : coord P H →+* ℂ} (hσ : pre stable_coord σ = σ)
    (σ₁ σ₂ : coord P H →+* ℂ) : σ₁ = σ₂ := by
  have ht : coord P H ≤ (σ₁.eqLocusField σ₂).map (coord P H).subtype := by
    apply Subfield.closure_le.mpr
    rintro u ⟨z,hz,hg,rfl⟩
    let v : coord P H := ⟨(ofPair z).u,Subfield.subset_closure ⟨z,hz,hg,rfl⟩⟩
    have hv : invol stable_coord v = v := σ.injective (DFunLike.congr_fun hσ v)
    have he : conj (v:ℂ) = (v:ℂ) := congrArg Subtype.val hv
    have hu : ‖(v:ℂ)‖ = 1 := hg.1
    have he' : v*v = 1 := by
      apply Subtype.ext
      change (v:ℂ)*(v:ℂ) = 1
      simpa only [he,Complex.normSq_eq_norm_sq,hu,one_pow,Complex.ofReal_one]
        using Complex.mul_conj (v:ℂ)
    refine Subfield.mem_map.mpr ⟨v,?_,rfl⟩
    change σ₁ v = σ₂ v
    rcases mul_self_eq_one_iff.mp he' with hv | hv <;> simp [hv]
  apply RingHom.ext
  intro v
  obtain ⟨w,hw,he⟩ := Subfield.mem_map.mp (ht v.property)
  exact (show w = v from Subtype.ext he) ▸ (show σ₁ w = σ₂ w from hw)

def orbit (σ : K →+* ℂ) : Finset (K →+* ℂ) :=
  {σ,post σ,pre hK σ,post (pre hK σ)}

theorem self (σ : K →+* ℂ) : σ ∈ orbit hK σ := by simp [orbit]

theorem card_le (σ : K →+* ℂ) : (orbit hK σ).card ≤ 4 := by
  unfold orbit
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  exact (card_insert_le ..).trans (by simp)

theorem post_orbit (σ : K →+* ℂ) : orbit hK (post σ) = orbit hK σ := by
  ext z
  simp only [orbit,mem_insert,mem_singleton,pre_post,post_post]
  tauto

theorem pre_orbit (σ : K →+* ℂ) : orbit hK (pre hK σ) = orbit hK σ := by
  ext z
  simp only [orbit,mem_insert,mem_singleton,pre_pre]
  tauto

theorem orbit_eq {σ τ : K →+* ℂ} (h : τ ∈ orbit hK σ) :
    orbit hK τ = orbit hK σ := by
  simp only [orbit,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · rfl
  · apply post_orbit
  · apply pre_orbit
  · rw [post_orbit,pre_orbit]

theorem disjoint {σ τ : K →+* ℂ} (h : τ ∉ orbit hK σ) :
    Disjoint (orbit hK σ) (orbit hK τ) := by
  refine disjoint_left.mpr fun x hx hy => h ?_
  rw [← orbit_eq hK hx, orbit_eq hK hy]
  exact self hK τ

theorem representatives {m : ℕ} (S : Finset (K →+* ℂ)) (hs : 4*m ≤ S.card) :
    ∃ U ⊆ S, U.card = m ∧ (U : Set _).PairwiseDisjoint (orbit hK) := by
  induction m generalizing S with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨σ,hσ⟩ := card_pos.mp (show 0 < S.card by omega)
    have hc : 4*m ≤ (S \ orbit hK σ).card := by
      have := card_sdiff_add_card S (orbit hK σ)
      have := card_le_card (subset_union_left (s₁:=S) (s₂:=orbit hK σ))
      have := card_le hK σ
      omega
    obtain ⟨U,hu,hc,hd⟩ := ih _ hc
    refine ⟨insert σ U,insert_subset hσ (hu.trans sdiff_subset),?_,?_⟩
    · rw [card_insert_of_notMem (fun h => (mem_sdiff.mp (hu h)).2 (self hK σ)),hc]
    rw [coe_insert]
    exact hd.insert fun τ ht _ => disjoint hK (mem_sdiff.mp (hu ht)).2

theorem select {m : ℕ} (S : Finset (K →+* ℂ)) (hs : 16*m ≤ S.card)
    (color : (K →+* ℂ) → Fin 4) :
    ∃ (U : Finset (K →+* ℂ)) (j : Fin 4), U ⊆ S ∧ U.card = m ∧
      (U : Set _).PairwiseDisjoint (orbit hK) ∧ ∀ σ ∈ U, color σ = j := by
  obtain ⟨V,hv,hc,hd⟩ := representatives hK (m:=4*m) S (by omega)
  obtain ⟨j,_,hj⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s:=V) (f:=color) (fun _ _ => mem_univ _) univ_nonempty
    (n:=m) (by simpa using hc.ge)
  obtain ⟨U,hu,he⟩ := exists_subset_card_eq hj
  have hu' := hu.trans (filter_subset _ _)
  exact ⟨U,j,hu'.trans hv,he,hd.subset hu',fun _ h => (mem_filter.mp (hu h)).2⟩

end Places
end Erdos89.Scale

end

/-!
# Simultaneous coordinates from a single lift

Use enough embeddings for four times the desired number of orbits. The
choice of type can then depend on the retained family of motions itself.
In this way small deviations hold for all the retained motions, and
large ones come with actual witnesses, without a further exceptional set.
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion Real

variable {P S : Finset ℂ} {K : Subfield ℂ} {q C : ℝ}

theorem Large.family_with_lift (h : Large P.card q C) (hp : ratio P ≤ exp q) (hC : SparseCount C)
    (f : Lift P K) (ho : Over P K) (A : Finset (K →+* ℂ)) (ha : Cap A.card q)
    (he : ∀ E ∈ conflicts A, ¬Over P E) :
    ∃ (a : A → Coordinate P) (S : Finset ℂ) (G : Motion → Prop),
      (∀ i : A, (a i).slope = multiplier i.val) ∧
      (∀ i : A, ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ, ∀ x, (a i).val x = (i.val (f.val x)-c)/r) ∧
      Family P q a S G ∧
      ((P \ S).card:ℝ) ≤ exp (-5*q)*P.card ∧
      Supply S G (exp (-16*q)*P.card^2) (exp (24*q)*P.card^3) := by
  choose a T hb using fun i : A => h.normalize hp hC (f.coordinate i.val)
  have hs (i : A) : (a i).slope = multiplier i.val := (hb i).2.1
  have hw : Cap (Fintype.card A) q := by simpa using ha
  obtain ⟨S,hS,ht,hl,hb'⟩ := h.common hw (fun i => (hb i).1)
  let G₀ := fun g => Middle P (middle q) g ∧ separates A g.u
  have hg : Supply S G₀ _ _ := (h.separation hp hC ho A ha he).mono hS (fun _ hg => hg)
    le_rfl le_rfl
  let G := fun g => G₀ g ∧ ∀ i, Band q ((a i).slope g)
  refine ⟨a,S,G,hs,fun i => (hb i).2.2,⟨hS,fun i _ hx => (hb i).1.bounded _ (ht i hx),?_,?_,
    fun _ hh => hh.1.1,?_,fun _ hh => hh.2⟩,hl,?_⟩
  · intro i y hy c
    exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (ht i))))
      ((hb i).1.disk y hy c)
  · exact fun i y hy => ((hb i).1.slopes y hy).mono (ht i) le_rfl
  · intro g hh i j hij
    simp only [hs] at hij
    exact Subtype.ext (multiplier_inj hh.1.2 i.property j.property hij)
  apply (hg.inter hb').mono Subset.rfl (fun _ hh => hh) _ (by simp)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  cap_bound
  rw [max_self];linarith [h.size]

theorem Regime.simultaneous_lift (h : Regime P q C)
    (A : Finset (coord P (middle q) →+* ℂ)) (hd : Size q A) :
    ∃ (f : Lift P (coord P (middle q))) (a : A → Coordinate P) (S : Finset ℂ) (G : Motion → Prop),
      Simultaneous P q A a S G ∧
      (∀ i : A, ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ, ∀ x, (a i).val x = (i.val (f.val x)-c)/r) := by
  have hh : Cap A.card q := by
    unfold Size at hd
    rw [Fintype.card_coe] at hd
    exact hd.mono (by linarith [h.ge])
  have he (E) (hE : E ∈ conflicts A) : ¬Over P E := by
    obtain ⟨⟨σ,τ⟩,hm,rfl⟩ := mem_image.mp hE
    exact not_over_equalizer σ τ (mem_offDiag.mp hm).2.2
  obtain ⟨f⟩ := lift_of_over h.over
  obtain ⟨a,S,G,hm,hv,hf,hl,hs⟩ := h.family_with_lift h.ratio_le h.incidences f h.over A hh he
  obtain ⟨U,_,hu,H,_,ht⟩ := h.flag hd hf hl hs univ
  rw [card_univ,Fintype.card_coe] at ht
  exact ⟨f,a,U,H,⟨hm,hd,hu.trans (mul_le_mul_of_nonneg_right
    (h.point_loss hd univ) (Nat.cast_nonneg _)),ht⟩,hv⟩

namespace Places

/-- A compact pair may be exact, or compact to the given tolerance.
A non-real pair with real multipliers to tolerance is treated separately. -/
def Kind (G : Motion → Prop) (δ : ℝ) (σ : K →+* ℂ) (j : Fin 4) : Prop :=
  (j = 0 ∧ post σ = σ) ∨
  (j = 1 ∧ post σ ≠ σ ∧ ∀ g, G g → |‖multiplier σ g‖ - 1| ≤ δ) ∨
  (j = 2 ∧ post σ ≠ σ ∧ (∃ g, G g ∧ δ < |‖multiplier σ g‖ - 1|) ∧
    ∀ g, G g → |(multiplier σ g).im| ≤ δ) ∨
  (j = 3 ∧ post σ ≠ σ ∧ (∃ g, G g ∧ δ < |‖multiplier σ g‖ - 1|) ∧
    ∃ g, G g ∧ δ < |(multiplier σ g).im|)

theorem kind_exists (G : Motion → Prop) (δ : ℝ) (σ : K →+* ℂ) :
    ∃ j, Kind G δ σ j := by
  by_cases he : post σ = σ
  · exact ⟨0,Or.inl ⟨rfl,he⟩⟩
  by_cases hc : ∀ g, G g → |‖multiplier σ g‖ - 1| ≤ δ
  · exact ⟨1,Or.inr (Or.inl ⟨rfl,he,hc⟩)⟩
  push Not at hc
  by_cases hr : ∀ g, G g → |(multiplier σ g).im| ≤ δ
  · exact ⟨2,Or.inr (Or.inr (Or.inl ⟨rfl,he,hc,hr⟩))⟩
  push Not at hr
  exact ⟨3,Or.inr (Or.inr (Or.inr ⟨rfl,he,hc,hr⟩))⟩

def count (n : ℕ) := ⌈W n ^ 2⌉₊

theorem count_bounds {n : ℕ} (h : Large n q C) :
    1 ≤ count n ∧ (count n:ℝ) ≤ 2*W n ^ 2 ∧ 32*W n ^ 2 ≤ W n ^ 10 := by
  have hw : 100 ≤ W n := by rw [W,h.log,Real.log_exp];linarith [h.size]
  have h₂ : 1 ≤ W n ^ 2 := one_le_pow₀ (by linarith)
  refine ⟨Nat.ceil_pos.mpr (by linarith),?_,?_⟩
  · unfold count
    linarith [Nat.ceil_lt_add_one (sq_nonneg (W n))]
  rw [show (10:ℕ) = 8+2 by rfl,pow_add]
  exact mul_le_mul_of_nonneg_right ((show (32:ℝ) ≤ 100^8 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) hw _)) (sq_nonneg _)

theorem union_bound (hK : Stable K) (V : Finset (K →+* ℂ)) :
    (V.biUnion (orbit hK)).card ≤ 4*V.card := by
  apply card_biUnion_le.trans
  simpa [mul_comm] using sum_le_sum (s:=V) (fun σ _ => card_le hK σ)

/-- Orbit data and simultaneous affine coordinates on a large subset. -/
structure Chosen (P : Finset ℂ) (q δ : ℝ) (hK : Stable K)
    (U A : Finset (K →+* ℂ)) (j : Fin 4) (f : Lift P K) (a : A → Coordinate P)
    (S : Finset ℂ) (G : Motion → Prop) : Prop where
  number : U.card = count P.card
  separate : (U : Set _).PairwiseDisjoint (orbit hK)
  included : ∀ σ ∈ U, orbit hK σ ⊆ A
  free : ∀ σ : K →+* ℂ, pre hK σ ≠ σ
  same : ∀ σ ∈ U, Kind G δ σ j
  sim : Simultaneous P q A a S G
  affine : ∀ i : A, ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ, ∀ x, (a i).val x = (i.val (f.val x)-c)/r

theorem choose (h : Regime P q C) (hd : ¬FieldModel P (100 * W P.card ^ 2))
    (δ : ℝ) :
    ∃ (U A : Finset (coord P (middle q) →+* ℂ)) (j : Fin 4)
      (f : Lift P (coord P (middle q))) (a : A → Coordinate P)
      (S : Finset ℂ) (G : Motion → Prop),
      Chosen P q δ stable_coord U A j f a S G := by
  obtain ⟨S,hs⟩ := many_embeddings stable_coord h.over hd
  obtain ⟨h₁,h₂,h₃⟩ := count_bounds h.toLarge
  have hs' : 4*(4*count P.card) ≤ S.card := by
    have hr : (4:ℝ)*(4*count P.card) ≤ S.card := by
      rw [hs];push_cast
      linarith [Nat.lt_floor_add_one (100*W P.card ^ 2)]
    exact_mod_cast hr
  obtain ⟨V,_,hv,hv'⟩ := representatives stable_coord S hs'
  let A := V.biUnion (orbit stable_coord)
  have ha : Size q A := by
    apply h.dim
    rw [Fintype.card_coe]
    have ht : A.card ≤ 4*(4*count P.card) := hv ▸ union_bound stable_coord V
    have ht' : (A.card:ℝ) ≤ 4*(4*count P.card) := by exact_mod_cast ht
    linarith
  obtain ⟨f,a,T,G,sim,ha'⟩ := h.simultaneous_lift A ha
  choose color hc using kind_exists (K:=coord P (middle q)) G δ
  obtain ⟨j,_,hj⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s:=V) (f:=color) (fun _ _ => mem_univ _) univ_nonempty
    (n:=count P.card) (by simpa using hv.ge)
  obtain ⟨U,hU,he⟩ := exists_subset_card_eq hj
  have hu := hU.trans (filter_subset _ _)
  refine ⟨U,A,j,f,a,T,G,he,hv'.subset hu,?_,?_,?_,sim,ha'⟩
  · intro σ hσ τ hτ
    exact mem_biUnion.mpr ⟨σ,hu hσ,hτ⟩
  · intro σ he
    obtain ⟨x,_,y,_,hx⟩ := one_lt_card.mp (show 1 < S.card by omega)
    exact hx (uniqueness he x y)
  · intro σ hσ
    rw [← (mem_filter.mp (hU hσ)).2]
    exact hc σ

end Places
end Erdos89.Scale

end

/-!
# Witnesses on a retained family of affine actions

The exceptional set of segments can be removed first. The bound for a
prescribed slope applies directly to any remaining subfamily of comparisons.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P S : Finset ℂ} {R : Finset Comparison} {q C v y : ℝ} {G : Motion → Prop}
    {ι : Type*} [Fintype ι] {a : ι → Coordinate P}

theorem Supply.rich (hs : Supply S G (expense q P) v) (h : Regime P q C)
    (hv : Limit P q v) (hp : S ⊆ P) (hh : P.card ≤ 2*S.card) :
    ∃ R ⊆ all S, (∀ z ∈ R, G (ofPair z)) ∧ toll P < (R.card:ℝ) := by
  by_contra! hn
  have hd := h.cutoff_small hh
  apply (h.product hd hd).not_ge
  apply hs.small h hp hv h.limit_toll Subset.rfl
  intro R hr ht
  exact hn _ hr (fun z hz => (ht z hz).2.2)

theorem Simultaneous.limit {K : Subfield ℂ} {A : Finset (K →+* ℂ)} {a : A → Coordinate P}
    (ha : Simultaneous P q A a S G) (h : Large P.card q C) :
    Limit P q (totalCost P q A.card) := by
  have ht := h.total_cost ha.size univ
  rw [card_univ,Fintype.card_coe] at ht
  exact le_trans (le_add_of_nonneg_right (show 0 ≤ 3*toll P by unfold toll; positivity)) ht

theorem Simultaneous.rich {K : Subfield ℂ} {A : Finset (K →+* ℂ)} {a : A → Coordinate P}
    (ha : Simultaneous P q A a S G) (h : Regime P q C) :
    ∃ R ⊆ all S, (∀ z ∈ R, G (ofPair z)) ∧ toll P < (R.card:ℝ) := by
  have hp := ha.state.family.sub
  have := h.retained hp ha.loss
  exact ha.state.supply.rich h (ha.limit h.toLarge) hp (by omega)

theorem Large.close_of_dist {u : ℂ} {g : Motion} {b : Coordinate P}
    (h : Large P.card q C) (hy : Range q y) (hu : exp (-y) ≤ ‖u‖)
    (he : ‖b.slope g - u‖ ≤ exp (-402*y)) : Close b u (precision y) g := by
  have hp := (exp_pos _).trans_le hu
  have hn := norm_pos_iff.mp hp
  have hr : 32*(precision y:ℝ) ≤ exp (400*y) := by
    linarith [h.round hy,Nat.cast_nonneg (α:=ℝ) (precision y)]
  unfold Close
  rw [div_sub_one hn, norm_div,← mul_div_assoc,div_le_iff₀ hp,one_mul]
  apply (mul_le_mul hr he (norm_nonneg _) (exp_pos _).le).trans
  rw [← Real.exp_add]
  apply le_trans _ hu
  rw [exp_le_exp]
  linarith [large_level h.size hy.1,h.size]

omit [Fintype ι] in
theorem Family.few (hf : Family P q a S G) (h : Large P.card q C) (hy : Range q y)
    (hr : R ⊆ all S) (hg : ∀ z ∈ R, G (ofPair z))
    (i : ι) (u : ℂ) (hu : exp (-y) ≤ ‖u‖)
    (he : ∀ z ∈ R, ‖(a i).slope (ofPair z) - u‖ ≤ exp (-402*y)) :
    (R.card:ℝ) ≤ exp (-100*y)*toll P := by
  have hw := motion_fibers hr (G:=R.image ofPair) (fun _ hz => mem_image_of_mem _ hz)
    (fun _ => S ×ˢ S) (fun _ => S ×ˢ S)
    (fun _ hz => (mem_matchesOf.mp (left_mem (hr hz))).1)
    (fun _ hz => (mem_matchesOf.mp (right_mem (hr hz))).1)
  simp_rw [pop_full,← sq] at hw
  apply hw.trans
  apply hf.slopes i y hy u (norm_pos_iff.mp ((exp_pos _).trans_le hu))
  rintro _ hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact ⟨hf.mid _ (hg _ hz), h.close_of_dist hy hu (he _ hz)⟩

/-- Avoid many prescribed disks at once, even on a much smaller collection
of comparisons. -/
theorem Family.avoid (hf : Family P q a S G) (h : Large P.card q C)
    (hd : Size q ι) (hy : Range q y)
    (hr : R ⊆ all S) (hg : ∀ z ∈ R, G (ofPair z))
    (hb : exp (-10*y)*toll P < (R.card:ℝ))
    (U : ι → Finset ℂ) (hu : ∀ i, ((U i).card:ℝ) ≤ exp y)
    (hn : ∀ i, ∀ u ∈ U i, exp (-y) ≤ ‖u‖) :
    ∃ z ∈ R, ∀ i, ∀ u ∈ U i, exp (-402*y) < ‖(a i).slope (ofPair z)-u‖ := by
  let B (i : ι) (u : ℂ) :=
    R.filter fun z => ‖(a i).slope (ofPair z)-u‖ ≤ exp (-402*y)
  have hc (i) : (((U i).biUnion (B i)).card:ℝ) ≤ exp y * (exp (-100*y)*toll P) := by
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_right (hu i) (by unfold toll; positivity))
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro u huu
    exact hf.few h hy ((filter_subset _ _).trans hr) (fun _ hz => hg _ (mem_filter.mp hz).1)
      i u (hn _ _ huu) (fun _ hz => (mem_filter.mp hz).2)
  by_contra! hh
  have hs : R ⊆ univ.biUnion (fun i => (U i).biUnion (B i)) := by
    intro z hz
    obtain ⟨i,u,hu,he⟩ := hh _ hz
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hz,he⟩⟩⟩
  apply hb.not_ge
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  apply (union_real _ hc).trans
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by unfold toll; positivity)
  unfold Size at hd
  cap_bound
  linarith [large_level h.size hy.1,h.size]

/-- One motion separates every eigenvalue from both 1 and -1. -/
theorem Family.gaps (hf : Family P q a S G) (h : Large P.card q C)
    (hd : Size q ι) (hy : Range q y)
    (hr : R ⊆ all S) (hg : ∀ z ∈ R, G (ofPair z)) (hb : toll P < (R.card:ℝ)) :
    ∃ g, G g ∧ ∀ i, exp (-804*y) < ‖(a i).slope g ^ 2 - 1‖ := by
  have hy' := large_level h.size hy.1
  have ht : exp (-10*y)*toll P < (R.card:ℝ) :=
    lt_of_le_of_lt (mul_le_of_le_one_left (by unfold toll; positivity)
      (exp_le_one_iff.mpr (by linarith [h.size]))) hb
  let U := ({1,-1} : Finset ℂ)
  have hu : (U.card:ℝ) ≤ exp y := by
    have : U.card ≤ 2 := (card_insert_le ..).trans (by simp)
    apply (Nat.cast_le.mpr this).trans
    push_cast
    linarith [h.size,Real.add_one_le_exp y]
  have hn : ∀ u ∈ U, exp (-y) ≤ ‖u‖ := by
    have hw : exp (-y) ≤ 1 := exp_le_one_iff.mpr (by linarith [h.size])
    intro u hm
    simp only [U,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl <;> simpa using hw
  obtain ⟨z,hz,he⟩ := hf.avoid h hd hy hr hg ht (fun _ => U) (fun _ => hu) (fun _ => hn)
  refine ⟨ofPair z,hg _ hz,fun i => ?_⟩
  have h₁ := he i 1 (by simp [U])
  have h₂ := he i (-1) (by simp [U])
  rw [sub_neg_eq_add] at h₂
  rw [show -804*y = -402*y + -402*y by ring,Real.exp_add,
    show (a i).slope (ofPair z)^2-1 =
      ((a i).slope (ofPair z)-1)*((a i).slope (ofPair z)+1) by ring, norm_mul]
  exact (mul_lt_mul_of_pos_right h₁ (exp_pos _)).trans
    (mul_lt_mul_of_pos_left h₂ ((exp_pos _).trans h₁))

end Erdos89.Scale

end

/-!
# A difference with small, nonzero eigenvalues

The slope vector is binned once, jointly over all the embeddings. Inside
a single large bin the prescribed-slope bound still rules out a much
smaller disk in each coordinate.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P S : Finset ℂ} {R : Finset Comparison} {q C v y t : ℝ} {G : Motion → Prop}
    {ι : Type*} [Fintype ι] {a : ι → Coordinate P}

def bins (a : ι → Coordinate P) (t : ℝ) (z : Comparison) (i : ι × Bool) :=
  Axes.plane.cell ((exp (2*t):ℂ) * (a i.1).slope (ofPair z)) i.2

omit [Fintype ι] in
theorem bins_near {z z' : Comparison} (ht : 1 ≤ t) (hb : bins a t z = bins a t z') (i : ι) :
    ‖(a i).slope (ofPair z)-(a i).slope (ofPair z')‖ ≤ exp (-t) := by
  have he := Axes.plane.near (x:= (exp (2*t):ℂ) * (a i).slope (ofPair z))
    (y:=(exp (2*t):ℂ) * (a i).slope (ofPair z')) (funext fun b => congrFun hb (i,b))
  rw [← mul_sub,norm_mul,Complex.norm_real,norm_of_nonneg (exp_pos _).le] at he
  apply le_of_mul_le_mul_left _ (exp_pos (2*t))
  rw [← Real.exp_add,show 2*t + -t = t by ring]
  exact he.trans (by linarith [Real.add_one_le_exp t])

omit [Fintype ι] in
theorem Family.bin_scale (hf : Family P q a S G) (h : Large P.card q C)
    (ht : level q 1 ≤ t) {z : Comparison} (hg : G (ofPair z)) (i : ι) :
    ‖(exp (2*t):ℂ) * (a i).slope (ofPair z)‖ ≤ exp (3*t) := by
  rw [norm_mul,Complex.norm_real,norm_of_nonneg (exp_pos _).le]
  have hm : Cap ‖(a i).slope (ofPair z)‖ (level q 1) :=
    ⟨norm_nonneg _,((hf.band _ hg i).relax h).1⟩
  cap_bound
  linarith

theorem Family.bins_card (hf : Family P q a S G) (h : Large P.card q C)
    (hd : Size q ι) (ht : level q 1 ≤ t) (hy : 10*level q 1*t ≤ y)
    (hg : ∀ z ∈ R, G (ofPair z)) : ((R.image (bins a t)).card:ℝ) ≤ exp y := by
  let m := ⌈exp (4*t)⌉₊
  have ht' : 1000 ≤ t := by
    linarith [h.size,h.level_ge (le_refl (1:ℝ))]
  have hb : exp (3*t) + exp (3*t) + 1 ≤ m := by
    apply le_trans _ (Nat.le_ceil _)
    cap_bound
    rw [max_self,max_eq_left (by linarith : 0 ≤ 3*t+1)]
    linarith
  apply (grid_card (m:=m) ?_).trans
  · have hc : Cap (m:ℝ) (4*t+1) := (Cap.unit _).ceil (by linarith)
    have he : 2*(m:ℝ)+1 ≤ exp (5*t) := by
      cap_bound
      rw [max_eq_left (by linarith : 0 ≤ 100 + (4*t+1))]
      linarith
    unfold gridCount
    apply (pow_le_pow_left₀ (by positivity) he _).trans
    rw [← Real.exp_nat_mul,exp_le_exp,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,
      Nat.cast_ofNat]
    have hd' : (Fintype.card ι:ℝ) ≤ level q 1 := by simpa [level] using hd.le
    apply le_trans _ hy
    nlinarith [mul_le_mul_of_nonneg_right hd' (show 0 ≤ t by linarith)]
  intro x hx x' hx' i
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨z',hz',rfl⟩ := mem_image.mp hx'
  exact (Axes.plane.gap _ _ i.2).trans
    ((add_le_add_left (norm_sub_le_of_le (hf.bin_scale h ht (hg _ hz) i.1)
      (hf.bin_scale h ht (hg _ hz') i.1)) 1).trans hb)

theorem heavy_fiber {α β : Type*} [DecidableEq β] (f : α → β) {X : Finset α} {b K : ℝ}
    (hb : 0 ≤ b) (hc : ((X.image f).card:ℝ) ≤ K) (h : K*b < (X.card:ℝ)) :
    ∃ u, b < ((X.filter fun x => f x = u).card:ℝ) := by
  by_contra! hn
  apply h.not_ge
  apply le_trans _ (mul_le_mul_of_nonneg_right hc hb)
  conv_lhs => rw [card_eq_sum_card_fiberwise (f:=f) (t:=X.image f)
    (fun _ hx => mem_image_of_mem _ hx), Nat.cast_sum]
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun u _ => hn u)

/-- Select the two motions from any collection containing over n³
comparisons. This leaves room for the label tests at the terminal grid. -/
theorem Family.difference (hf : Family P q a S G) (h : Large P.card q C)
    (hd : Size q ι) (ht : level q 1 ≤ t) (hy : 10*level q 1*t ≤ y) (hy' : Range q y)
    (hr : R ⊆ all S) (hg : ∀ z ∈ R, G (ofPair z)) (hb : toll P < (R.card:ℝ)) :
    ∃ z ∈ R, ∃ z' ∈ R, ∀ i, exp (-402*y) < ‖(a i).slope (ofPair z')-(a i).slope (ofPair z)‖ ∧
      ‖(a i).slope (ofPair z')-(a i).slope (ofPair z)‖ ≤ exp (-t) := by
  have ht' : 1 ≤ t := by linarith [h.level_ge (le_refl (1:ℝ)),h.size]
  have hy₁ : level q 1 ≤ y := by nlinarith only [hy,ht',level_pos q 1]
  have hy₂ : 0 < y := (level_pos _ _).trans_le hy₁
  have he : exp y * (exp (-10*y)*toll P) < (R.card:ℝ) := by
    rw [← mul_assoc,← Real.exp_add]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by unfold toll; positivity)
      (exp_le_one_iff.mpr (by linarith))) hb
  obtain ⟨u,hu⟩ := heavy_fiber (X:=R) (b:=exp (-10*y)*toll P) (bins a t) (by unfold toll; positivity)
    (hf.bins_card h hd ht hy hg) he
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.cast_pos.mp (lt_trans
    (show (0:ℝ) < exp (-10*y)*toll P by have := h.pos; unfold toll; positivity) hu))
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  let U (i : ι) := ({(a i).slope (ofPair z)} : Finset ℂ)
  have hs (i) : ((U i).card:ℝ) ≤ exp y := by simpa [U] using Real.one_le_exp hy₂.le
  have hn (i) : ∀ w ∈ U i, exp (-y) ≤ ‖w‖ := by
    intro w hw
    obtain rfl := mem_singleton.mp hw
    apply le_of_mul_le_mul_right _ (exp_pos (level q 1))
    rw [← Real.exp_add]
    exact (exp_le_one_iff.mpr (by linarith)).trans ((hf.band _ (hg z hz) i).relax h).2
  obtain ⟨z',hz₁,hw⟩ := hf.avoid h hd hy' ((filter_subset (fun z => bins a t z = u) R).trans hr)
    (fun _ hz => hg _ (mem_filter.mp hz).1) hu U hs hn
  obtain ⟨hz₁,hz₂⟩ := mem_filter.mp hz₁
  exact ⟨z,hz,z',hz₁,fun i =>
    ⟨hw i _ (mem_singleton_self _),bins_near (a:=a) (z:=z') (z':=z) ht' (hz₂.trans hz'.symm) i⟩⟩

theorem Simultaneous.difference {K : Subfield ℂ} {A : Finset (K →+* ℂ)} {a : A → Coordinate P}
    (ha : Simultaneous P q A a S G) (h : Regime P q C) :
    ∃ g g', G g ∧ G g' ∧ ∀ i : A,
      exp (-level q 94) < ‖multiplier i.val g'-multiplier i.val g‖ ∧
      ‖multiplier i.val g'-multiplier i.val g‖ ≤ exp (-level q 90) := by
  have he : 10*level q 1*level q 90 ≤ level q 93 := by
    rw [mul_assoc,← level_add]
    linarith [h.step (show (1:ℝ)+90+1 ≤ 93 by norm_num),level_pos q (1+90)]
  obtain ⟨R,hr,hg,hb⟩ := ha.rich h
  obtain ⟨z,hz,z',hz',hu⟩ := ha.state.family.difference h.toLarge ha.size
    (h.level_mono (by norm_num)) he (h.level_range (by norm_num) (by norm_num)) hr hg hb
  refine ⟨_,_,hg z hz,hg z' hz',fun i => ?_⟩
  have hi := hu i
  rw [ha.mul] at hi
  exact ⟨lt_of_le_of_lt (exp_le_exp.mpr (by
    linarith [h.step (show (93:ℝ)+1 ≤ 94 by norm_num),level_pos q 93])) hi.1,hi.2⟩

end Erdos89.Scale

end
