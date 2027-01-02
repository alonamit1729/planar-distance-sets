module

public import Erdos89.MaxProjection

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

variable {α : Type*} [DecidableEq α] {E D : Finset α}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {X Y : α → Space F} {g : Moves F} {J I : Finset ι} {i : ι}
    {N r w A d Z W : ℝ} {b : ℕ}

variable {B Q : ℝ}

/-- A family of sets of possible point matches. Its members may overlap. -/
structure Lists (E : Finset α) (N w : ℝ) (L : Finset (Finset (α × α))) : Prop where
  sub : ∀ D ∈ L, D ⊆ E ×ˢ E
  small : ∀ D ∈ L, (D.card:ℝ) ≤ N^2/w^80
  total : ∑ D ∈ L, (D.card:ℝ) ≤ N^2*w^2

def Covered (E : Finset α) (X Y : α → Space F) (N r Z w : ℝ) :=
  ∃ L, Lists E N w L ∧ ∀ g : Moves F, N^2/(r*Z) ≤ (fit E X Y g univ).card →
    ∃ D ∈ L, fit E X Y g univ ⊆ D

lemma Lists.indexed {β : Type*} [DecidableEq β] (U : Finset β)
    (idx : β → Finset (α × α))
    (hs : ∀ u ∈ U, idx u ⊆ E ×ˢ E) (hb : ∀ u ∈ U, ((idx u).card:ℝ) ≤ N^2/w^80)
    (ht : ∑ u ∈ U, ((idx u).card:ℝ) ≤ N^2*w^2) : Lists E N w (U.image idx) := by
  constructor
  · intro D hD
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hD
    exact hs u hu
  · intro D hD
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hD
    exact hb u hu
  · exact (sum_image_le_of_nonneg (fun _ _ => Nat.cast_nonneg _)).trans ht

lemma root100 (hw : 0 < w) : (w^100)^((1:ℝ)/100) = w := by
  rw [← rpow_natCast_mul hw.le]
  norm_num

lemma fit_all (E : Finset α) (X Y : α → Space F) (g : Moves F) :
    fit E X Y g univ = compatible E X Y g ∅ := by
  ext p
  simp only [fit,mem_filter,compatible_empty,funext_iff,act_coord,mem_univ,forall_true_left]

structure Family (E : Finset α) (X Y : α → Space F)
    (N r Z B Q d w A : ℝ) (b : ℕ) : Prop where
  n : 0 < N
  pos : 0 < r
  test : 0 < Z
  high : 1 ≤ B
  price : 10 ≤ A
  large : B ≤ A
  wpos : 1 ≤ w
  dim : 2*Fintype.card ι ≤ b
  cheap : B ≤ w
  list : (2:ℝ)^Fintype.card ι ≤ w
  loss : Z*d^Fintype.card ι < B
  threshold : Z*d^Fintype.card ι ≤ Q
  fee : Q ≤ A
  start : 2*(5:ℝ)^Fintype.card ι ≤ d
  slack : d ≤ A
  small : w^100 ≤ r*B
  big : r*B ≤ moduli F univ
  primes : ∀ i, w^100 ≤ (ringChar (F i):ℝ)
  distinct : Function.Injective fun i => ringChar (F i)
  top : r ≤ (w^100)^b
  interval : Fintype.card ι ≥ 2 → ∀ i, (ringChar (F i):ℝ) ≤ (w^100)^2
  ready : Adequate b A (w^100)
  src : Measures E X N r (w^100) B
  tgt : Measures E Y N r (w^100) B
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

variable {α : Type*} [DecidableEq α] {E D : Finset α}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {X Y : α → Space F} {g : Moves F} {J I : Finset ι} {i : ι}
    {N r w A d Z W : ℝ} {b : ℕ}

variable {B Q : ℝ}

namespace Family
variable (h : Family E X Y N r Z B Q d w A b)
include h

lemma Bpos : 0 < B := zero_lt_one.trans_le h.high
lemma width_scale : 0 < w := zero_lt_one.trans_le h.wpos
lemma base : 1 ≤ w^100 := one_le_pow₀ h.wpos
lemma dpos : 1 ≤ d := by
  linarith [h.start,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5) (n:=Fintype.card ι)]

lemma width_top (hJ : J.Nonempty) : width F r B J ≤ (w^100)^b := by
  by_cases he : J = univ
  · subst J; simpa [width] using h.top
  rw [width,if_neg he]
  have hi : J ⊂ univ := ssubset_univ_iff.mpr he
  have hj := card_lt_card hi
  rw [card_univ] at hj
  exact (div_le_self (moduli_pos F _).le h.high).trans (moduli_le h.base
    (h.interval (by have := card_pos.mpr hJ; omega)) (by have := h.dim; omega))

lemma width_bot (hJ : J.Nonempty) : w^80 ≤ width F r B J := by
  have he : w^100 ≤ width F r B J * B := by
    unfold width
    split
    · exact h.small
    · rw [div_mul_cancel₀ _ h.Bpos.ne']
      exact moduli_ge h.base h.primes hJ
  apply le_of_mul_le_mul_right _ h.Bpos
  refine le_trans ?_ he
  exact (mul_le_mul_of_nonneg_left h.cheap (by have := h.width_scale; positivity)).trans
    (by rw [← pow_succ]; exact pow_le_pow_right₀ h.wpos (by decide))

lemma section_count (hJ : J.Nonempty) :
    ((redSlice E (down X J) (down Y J) N (width F r B J) Q d).card:ℝ) ≤
      width F r B J * w := by
  have hm : Fintype.card J ≤ Fintype.card ι := by rw [Fintype.card_coe]; exact card_le_univ _
  have hr := width_pos F h.pos h.Bpos J
  have hu := h.ready (Fintype.card J) (by have := h.dim; omega) _ hr (h.width_top hJ)
  have hd : 2*(5:ℝ)^Fintype.card J ≤ d := le_trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hm) (by norm_num)) h.start
  have he : Function.Injective (fun i => ringChar (partF F J i)) :=
    fun _ _ hv => Subtype.ext (h.distinct hv)
  have hg := redSlice_count (F:=partF F J) h.n hr (zero_lt_one.trans_le h.base) h.price
    (lt_of_lt_of_le (by have := h.test; have := h.dpos; positivity) h.threshold)
    h.fee hu (fun i => h.primes i) he hd h.slack
    (h.src.down h.n h.big h.Bpos (by linarith [h.price]) h.large J)
    (h.tgt.down h.n h.big h.Bpos (by linarith [h.price]) h.large J)
  rwa [root100 h.width_scale] at hg

lemma comp_bound (J : Finset ι) (g : Moves (partF F J)) :
    ((compatible E (down X J) (down Y J) g ∅).card:ℝ) ≤ N^2 / width F r B J :=
  compatible_bound h.src.card h.n (width_pos F h.pos h.Bpos J)
    (h.tgt.down h.n h.big h.Bpos (by linarith [h.price]) h.large J).full _ _

lemma section_sum (hJ : J.Nonempty) :
    ∑ g ∈ redSlice E (down X J) (down Y J) N (width F r B J) Q d,
      ((compatible E (down X J) (down Y J) g ∅).card:ℝ) ≤ N^2*w := by
  have hr := width_pos F h.pos h.Bpos J
  refine (sum_le_card_nsmul _ _ _ (fun g _ => h.comp_bound J g)).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (h.section_count hJ) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

end Family
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

variable {α : Type*} [DecidableEq α] {E D : Finset α}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {X Y : α → Space F} {g : Moves F} {J I : Finset ι} {i : ι}
    {N r w A d Z W : ℝ} {b : ℕ}

variable {B Q : ℝ}

namespace Family
variable (h : Family E X Y N r Z B Q d w A b)
include h

theorem cover : Covered E X Y N r Z w := by
  let I := (univ : Finset (Finset ι)).filter Finset.Nonempty
  let R := fun J => redSlice E (down X J) (down Y J) N (width F r B J) Q d
  let D := I.sigma R
  let idx := fun p : (J : Finset ι) × Moves (partF F J) =>
    compatible E (down X p.1) (down Y p.1) p.2 ∅
  refine ⟨D.image idx,Lists.indexed _ _ (fun _ _ => filter_subset _ _) ?_ ?_,?_⟩
  · rintro ⟨J,g⟩ hg
    have hJ : J.Nonempty := (mem_filter.mp (mem_sigma.mp hg).1).2
    exact (h.comp_bound J g).trans (div_le_div_of_nonneg_left
      (sq_nonneg _) (by have := h.width_scale; positivity) (h.width_bot hJ))
  · have hi : (I.card:ℝ) ≤ w := by
      refine le_trans (Nat.cast_le.mpr (card_le_univ _)) ?_
      simpa only [Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat] using h.list
    unfold D
    rw [sum_sigma]
    have hh (J) (hJ : J ∈ I) := h.section_sum (J:=J) (mem_filter.mp hJ).2
    refine (sum_le_card_nsmul _ _ _ hh).trans ?_
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hi (by have := h.width_scale; positivity)).trans
      (by apply le_of_eq; ring)
  · intro g hg
    obtain ⟨J,hJ,hg'⟩ := choose_projection h.src.card h.n h.pos h.test
      h.dpos h.loss h.threshold h.big hg
    refine ⟨_,mem_image.mpr ⟨⟨J,pick g J⟩,mem_sigma.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hJ⟩,hg'⟩,rfl⟩,?_⟩
    change fit _ _ _ _ _ ⊆ compatible _ _ _ _ _
    rw [fit_down]
    exact fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,fun i _ =>
      (mem_filter.mp hp).2 _ (mem_univ i)⟩

end Family
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

variable {α : Type*} [DecidableEq α] {E D : Finset α}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {X Y : α → Space F} {g : Moves F} {J I : Finset ι} {i : ι}
    {N r w A d Z W : ℝ} {b : ℕ}

variable {B Q : ℝ}

def RestrictedCover (E : Finset α) (X Y : α → Space F) (N r Z w : ℝ)
    (Good : Moves F → Prop) :=
  ∃ L, Lists E N w L ∧ ∀ g : Moves F, Good g →
    N^2/(r*Z) ≤ (fit E X Y g univ).card → ∃ D ∈ L, fit E X Y g univ ⊆ D

lemma Covered.restrict (h : Covered E X Y N r Z w) (Good : Moves F → Prop) :
    RestrictedCover E X Y N r Z w Good := by
  obtain ⟨D,hD,he⟩ := h
  exact ⟨D,hD,fun _ _ => he _⟩

lemma twin_cover {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {X Y : α → Space (Twin K)} (hn : 0 < N) (hr : 0 < r) (hw : 1 ≤ w)
    (ha : 10 ≤ A) (hz : 0 < Z) (hz' : Z ≤ A) (hu : Ready 2 A (w^100) r)
    (hp : w^100 ≤ (ringChar K:ℝ)) (hm : w^80 ≤ r) (ht : r ≤ ringChar K*A)
    (hx : Bounds E X N r (w^100) A) (hy : Bounds E Y N r (w^100) A)
    (hf : ∀ i : Bool, Limited E X (univ.erase i) r (N*A)) :
    RestrictedCover E X Y N r Z w Reciprocal := by
  let R := (univ : Finset (Moves (Twin K))).filter fun g =>
    N^2/(r*Z) ≤ (fit E X Y g univ).card ∧ Reciprocal g
  let idx := fun g => compatible E X Y g ∅
  have hw' : 0 < w := by linarith
  have hR : (R.card:ℝ) ≤ r*w := by
    rw [← root100 hw']
    refine reciprocal_count hu ha hp ht (hx.caps hn hr (by positivity) (by linarith))
      (hy.caps hn hr (by positivity) (by linarith)) (fun i => density_slice hn hr (hf i)) ?_
    intro g hg
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hg).2
    rw [fit_all] at h₁
    refine ⟨?_,h₂⟩
    rw [corr_value]
    calc
      _ ≤ r/Z := div_le_div_of_nonneg_left hr.le hz hz'
      _ = (r/N)^2 * (N^2/(r*Z)) := by field_simp
      _ ≤ _ := by gcongr
  have hh (g) : ((idx g).card:ℝ) ≤ N^2/r := compatible_bound hx.card hn hr hy.full _ _
  refine ⟨R.image idx,Lists.indexed _ _ (fun _ _ => filter_subset _ _)
    (fun g _ => (hh g).trans (div_le_div_of_nonneg_left
      (sq_nonneg _) (by positivity) hm)) ?_,?_⟩
  · refine (sum_le_card_nsmul R _ _ (fun g _ => hh g)).trans ?_
    rw [nsmul_eq_mul]
    calc
      _ ≤ (r*w)*(N^2/r) := by gcongr
      _ = N^2*w := by field_simp
      _ ≤ N^2*w^2 := by gcongr; nlinarith
  · intro g he hg
    exact ⟨idx g,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hg,he⟩),
      le_of_eq (fit_all _ _ _ _)⟩
end Erdos89.Classes

end
