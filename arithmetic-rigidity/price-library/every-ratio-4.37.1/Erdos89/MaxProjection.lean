module

public import Erdos89.AffineCount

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

def density (E : Finset α) (X : α → Space F) (N r : ℝ) (u : Space F) :=
  (r/N) * freq E X u

def compatible (E : Finset α) (X Y : α → Space F) (g : Moves F) (I : Finset ι) :=
  (E ×ˢ E).filter (fun p => Agrees I (g • (X p.1)) (Y p.2))

lemma density_nn (E : Finset α) (X : α → Space F) (hn : 0 < N) (hr : 0 < r) (x) :
    0 ≤ density E X N r x := mul_nonneg (by positivity) (freq_nonneg _ _ _)

lemma density_sum (E : Finset α) (X : α → Space F) (N r : ℝ) (f : Space F → ℝ) :
    ∑ u, density E X N r u * f u = r/N * ∑ x ∈ E, f (X x) := by
  simp only [density,mul_assoc,← mul_sum]
  congr 1
  rw [← sum_fiberwise E X]
  refine sum_congr rfl fun u _ => ?_
  unfold freq
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

lemma agrees_action (g : Moves F) (I : Finset ι) (x y : Space F) :
    Agrees I x y ↔ Agrees I (g • x) (g • y) := by
  constructor
  · intro h i hi
    rw [act_coord,act_coord,h i hi]
  · intro h i hi
    exact (MulAction.toPerm (g i)).injective (h i hi)

lemma look_density (E : Finset α) (Y : α → Space F) (N r : ℝ)
    (g : Moves F) (I : Finset ι) (x : Space F) :
    look I (pull g (density E Y N r)) x =
      r/N * ∑ y ∈ E, if Agrees I (g • x) (Y y) then (1:ℝ) else 0 := by
  let p := fun u => if Agrees I (g • x) u then (1:ℝ) else 0
  apply Eq.trans _ (density_sum E Y N r p)
  simp only [look,pull,sum_filter]
  apply Fintype.sum_equiv (MulAction.toPerm g)
  intro y
  change _ = density E Y N r (g • y) * p (g • y)
  simp only [p,← agrees_action,mul_ite,mul_zero,mul_one]

theorem projection_value (E : Finset α) (X Y : α → Space F) (N r : ℝ)
    (g : Moves F) (I : Finset ι) :
    probed I (density E X N r) (density E Y N r) g =
      (r/N)^2 * (compatible E X Y g I).card := by
  rw [probed,dot,density_sum,sq,mul_assoc]
  simp_rw [look_density,← mul_sum]
  unfold compatible
  rw [← sum_boole,sum_product]

lemma corr_value (E : Finset α) (X Y : α → Space F) (N r : ℝ) (g : Moves F) :
    corr (density E Y N r) (density E X N r) g =
      (r/N)^2 * (compatible E X Y g ∅).card := by
  rw [← probed_empty,projection_value]

lemma compatible_empty {p : α × α} :
    p ∈ compatible E X Y g ∅ ↔ p ∈ E ×ˢ E ∧ g • X p.1 = Y p.2 := by
  simp only [compatible,mem_filter,agrees_empty]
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

def Constant (X : α → Space F) (D : Finset α) (J : Finset ι) :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ i ∈ J, X x i = X y i

def Limited (E : Finset α) (X : α → Space F) (J : Finset ι) (k B : ℝ) :=
  ∀ D ⊆ E, Constant X D J → D.card*k ≤ B

lemma Limited.weaken {k k' B B' : ℝ} (h : Limited E X I k B)
    (h₁ : I ⊆ J) (h₂ : k' ≤ k) (h₃ : B ≤ B') : Limited E X J k' B' := by
  intro D hD hX
  exact (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans ((h D hD
    (fun _ hx _ hy _ hi => hX _ hx _ hy _ (h₁ hi))).trans h₃)

lemma Limited.sub {k B : ℝ} (h : Limited E X I k B) (hD : D ⊆ E) :
    Limited D X I k B := fun _ hd => h _ (hd.trans hD)

lemma Limited.each (h : Limited E X univ r N) (u : Space F) :
    freq E X u * r ≤ N :=
  h (E.filter fun x => X x = u) (filter_subset ..) (fun _ hx _ hy i _ =>
    congrFun ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) i)

lemma compatible_bound (hE : (E.card:ℝ) ≤ N) (hn : 0 < N) (hr : 0 < r)
    (h : Limited E Y univ r N) (X : α → Space F) (g : Moves F) :
    ((compatible E X Y g ∅).card:ℝ) ≤ N^2/r := by
  have he : ∀ x ∈ compatible E X Y g ∅, Prod.fst x ∈ E :=
    fun p hp => (mem_product.mp (compatible_empty.mp hp).1).1
  rw [sq,mul_div_assoc]
  refine Spatial.count_by he hE (div_nonneg hn.le hr.le) ?_
  intro B hB hx
  rw [le_div_iff₀ hr]
  have hi : Set.InjOn Prod.snd ↑B := fun p hp q hq h => Prod.ext (hx _ hp _ hq) h
  rw [← card_image_of_injOn hi]
  apply h
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (compatible_empty.mp (hB hp)).1).2
  · intro x hu y hv i _
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    apply congrFun
    rw [← (compatible_empty.mp (hB hp)).2,← (compatible_empty.mp (hB hq)).2,hx p hp q hq]

lemma density_block (hn : 0 < N) (hr : 0 < r) (E : Finset α) (X : α → Space F)
    (B : Finset (Space F)) :
    blockMass (density E X N r) B = r/N * (E.filter fun x => X x ∈ B).card := by
  have he := density_sum E X N r (fun u => if u ∈ B then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,nsmul_eq_mul] at he
  unfold blockMass
  simpa only [abs_of_nonneg (density_nn E X hn hr _),mul_one] using he

lemma density_slice (hn : 0 < N) (hr : 0 < r)
    (h : Limited E X (univ.erase i) r (N*A)) :
    SliceBound (density E X N r) i A := by
  intro x
  let e := fun y : F i => x + Pi.single i y
  have hi : Function.Injective e := (add_right_injective x).comp (Pi.single_injective i)
  change ∑ y, |density E X N r (e y)| ≤ A
  rw [← sum_image (f:=fun y => |density E X N r y|) hi.injOn]
  rw [show (∑ y ∈ univ.image e, |density E X N r y|) = _ from density_block hn hr E X _,
    div_mul_eq_mul_div,div_le_iff₀ hn,mul_comm r,mul_comm A]
  refine h _ (filter_subset _ _) ?_
  intro a ha b hb j hj
  obtain ⟨u,_,hu⟩ := mem_image.mp (mem_filter.mp ha).2
  obtain ⟨v,_,hv⟩ := mem_image.mp (mem_filter.mp hb).2
  rw [← hu,← hv]
  simp [e,Pi.single_eq_of_ne (mem_erase.mp hj).1]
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

structure Bounds (E : Finset α) (X : α → Space F) (N r W A : ℝ) : Prop where
  card : (E.card:ℝ) ≤ N
  full : Limited E X univ r N
  fix : ∀ i, Limited E X {i} W (N*A)
  erase : ∀ i, Limited E X (univ.erase i) r (N*((ringChar (F i):ℝ)*A))

theorem Bounds.caps (h : Bounds E X N r W A)
    (hn : 0 < N) (hr : 0 < r) (hw : 0 < W) (ha : 1 ≤ A) :
    Caps (density E X N r) r W A := by
  intro B M ht
  let D := E.filter fun x => X x ∈ B
  have hs : D ⊆ E := filter_subset _ _
  have hb : ∀ x ∈ D, X x ∈ B := fun _ h => (mem_filter.mp h).2
  rw [density_block hn hr,div_mul_eq_mul_div,div_le_iff₀ hn,mul_comm r,mul_comm _ N]
  cases ht with
  | any =>
    have hc : (D.card:ℝ) ≤ N := (Nat.cast_le.mpr (card_le_card hs)).trans h.card
    exact (mul_le_mul_of_nonneg_right hc hr.le).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hr.le ha) hn.le)
  | one he =>
    have hh := h.full D hs (fun x hx y hy i _ => congrFun (he _ (hb x hx) _ (hb y hy)) i)
    rw [one_mul]
    exact hh.trans (le_mul_of_one_le_right hn.le ha)
  | fix i he =>
    have hh := h.fix i D hs (by
      intro x hx y hy j hj
      obtain rfl := mem_singleton.mp hj
      exact he _ (hb _ hx) _ (hb _ hy))
    rw [show N*(r/W*A) = (N*A)*r/W by ring,le_div_iff₀ hw,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hh hr.le
  | rest i he =>
    exact h.erase i D hs (fun _ hx _ hy j hj =>
      he _ (hb _ hx) _ (hb _ hy) j (mem_erase.mp hj).1.symm)

def redSlice (E : Finset α) (X Y : α → Space F) (N r H d : ℝ) :=
  (univ : Finset (Moves F)).filter (fun g =>
    N^2/(r*H) ≤ ((compatible E X Y g ∅).card:ℝ) ∧
      ∀ I : Finset ι, I.Nonempty →
        ((compatible E X Y g I).card:ℝ) ≤
          moduli F I * (((compatible E X Y g ∅).card:ℝ)/d))

lemma redSlice_count (hn : 0 < N) (hr : 0 < r) (hw : 0 < W)
    (ha : 10 ≤ A) (hh : 0 < Z) (hh' : Z ≤ A) (hu : Ready (Fintype.card ι) A W r)
    (hp : ∀ i, W ≤ (ringChar (F i):ℝ)) (hchar : Function.Injective (fun i => ringChar (F i)))
    (hd : 2*(5:ℝ)^Fintype.card ι ≤ d) (hd' : d ≤ A)
    (hx : Bounds E X N r W A) (hy : Bounds E Y N r W A) :
    ((redSlice E X Y N r Z d).card:ℝ) ≤ r * W^((1:ℝ)/100) := by
  refine affine_count hu ha hp hchar (hx.caps hn hr hw (by linarith))
    (density_nn _ _ hn hr) (hy.caps hn hr hw (by linarith)) (density_nn _ _ hn hr) hd hd' ?_
  intro g hg
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hg).2
  constructor
  · rw [corr_value]
    calc
      _ ≤ r/Z := div_le_div_of_nonneg_left hr.le hh hh'
      _ = (r/N)^2 * (N^2/(r*Z)) := by field_simp
      _ ≤ _ := by gcongr
  · intro I hi
    rw [projection_value,corr_value]
    refine (mul_le_mul_of_nonneg_left (h₂ I hi) (sq_nonneg _)).trans ?_
    exact le_of_eq (by ring)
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

abbrev partF (F : ι → Type*) (J : Finset ι) := fun i : J => F i
abbrev down (X : α → Space F) (J : Finset ι) : α → Space (partF F J) := fun x i => X x i
abbrev pick (g : Moves F) (J : Finset ι) : Moves (partF F J) := fun i => g i

def fit (E : Finset α) (X Y : α → Space F) (g : Moves F) (J : Finset ι) :=
  (E ×ˢ E).filter fun p => ∀ i ∈ J, g i • X p.1 i = Y p.2 i

lemma fit_down (E : Finset α) (X Y : α → Space F) (g : Moves F) (J : Finset ι) :
    compatible E (down X J) (down Y J) (pick g J) ∅ = fit E X Y g J := by
  ext p
  rw [compatible_empty,fit,mem_filter]
  simp only [funext_iff,act_coord,down,pick,Subtype.forall]

lemma fit_sublist (E : Finset α) (X Y : α → Space F) (g : Moves F)
    (J : Finset ι) (I : Finset J) :
    compatible E (down X J) (down Y J) (pick g J) I =
      fit E X Y g (J \ I.image Subtype.val) := by
  ext p
  rw [compatible,fit,mem_filter,mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    exact h ⟨i,hi⟩ (fun he => hi' (mem_image_of_mem Subtype.val he))
  · intro h i hi
    exact h _ (mem_sdiff.mpr ⟨i.2,by
      intro he
      obtain ⟨j,hj,he⟩ := mem_image.mp he
      exact hi (Subtype.ext he ▸ hj)⟩)

lemma down_limited {k B : ℝ} {D : Finset J} (h : Limited E X (D.image Subtype.val) k B) :
    Limited E (down X J) D k B := by
  intro U hu hc
  apply h _ hu
  intro x hx y hy i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact hc _ hx _ hy j hj

lemma univ_down (J : Finset ι) : (univ : Finset J).image Subtype.val = J := by
  ext i
  simp

lemma erase_down (J : Finset ι) (i : J) :
    ((univ : Finset J).erase i).image Subtype.val = J.erase i.val := by
  ext j
  simp only [mem_image,mem_erase,mem_univ,and_true]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨fun e => hk (Subtype.ext e),k.2⟩
  · rintro ⟨h,h'⟩
    exact ⟨⟨j,h'⟩,fun e => h (congrArg Subtype.val e),rfl⟩

lemma moduli_down (F : ι → Type*) [∀ i, Field (F i)] (J : Finset ι) (D : Finset J) :
    moduli (partF F J) D = moduli F (D.image Subtype.val) := by
  unfold moduli
  rw [prod_image Subtype.val_injective.injOn]

lemma moduli_remove (F : ι → Type*) [∀ i, Field (F i)] (J : Finset ι) (D : Finset J) :
    moduli (partF F J) D * moduli F (J \ D.image Subtype.val) = moduli F J := by
  rw [moduli_down,mul_comm]
  refine prod_sdiff ?_
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact j.2

lemma moduli_erase (F : ι → Type*) [∀ i, Field (F i)] (hj : i ∈ J) :
    (ringChar (F i):ℝ) * moduli F (J.erase i) = moduli F J := mul_prod_erase J (fun i => (ringChar (F i):ℝ)) hj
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

structure Measures (E : Finset α) (X : α → Space F) (N r W B : ℝ) : Prop where
  card : (E.card:ℝ) ≤ N
  full : Limited E X univ r N
  fix : ∀ i, Limited E X {i} W (N*B)
  proper : ∀ J : Finset ι, J ≠ univ → Limited E X J (moduli F J) (N*B)

def width (F : ι → Type*) [∀ i, Field (F i)] (r B : ℝ) (J : Finset ι) :=
  if J = univ then r else moduli F J / B

variable {B : ℝ}

lemma width_pos (F : ι → Type*) [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (hr : 0 < r) (hB : 0 < B) (J : Finset ι) : 0 < width F r B J := by
  unfold width; split
  · exact hr
  · exact div_pos (moduli_pos F _) hB

lemma width_mod (hr : r*B ≤ moduli F univ) (hB : 0 < B) (J : Finset ι) :
    width F r B J * B ≤ moduli F J := by
  by_cases he : J = univ
  · subst J; simpa [width] using hr
  · simp only [width,if_neg he,div_mul_cancel₀ _ hB.ne',le_rfl]

lemma Measures.down (v : Measures E X N r W B) (hN : 0 < N)
    (hr : r*B ≤ moduli F univ) (hB : 0 < B) (h₁ : 1 ≤ A) (ha : B ≤ A) (J : Finset ι) :
    Bounds E (Classes.down X J) N (width F r B J) W A := by
  refine ⟨v.card,down_limited ?_,?_,?_⟩
  · rw [univ_down]
    by_cases he : J = univ
    · subst J; simpa [width] using v.full
    rw [width,if_neg he]
    intro D hD hd
    rw [← mul_div_assoc,div_le_iff₀ hB]
    exact v.proper J he _ hD hd
  · intro i
    apply down_limited
    rw [image_singleton]
    exact (v.fix _).weaken Subset.rfl le_rfl (mul_le_mul_of_nonneg_left ha hN.le)
  · intro i
    apply down_limited
    rw [erase_down]
    intro D hD hx
    have he : J.erase i.val ≠ univ := fun he => notMem_erase i.val J (he.symm ▸ mem_univ _)
    have hh := v.proper _ he D hD hx
    have hp := prime_pos (F i)
    have ht := width_mod hr hB J
    rw [← moduli_erase F i.2] at ht
    have hd : D.card * width F r B J ≤ N * (ringChar (F i):ℝ) := by
      apply le_of_mul_le_mul_right _ hB
      calc
        _ = (D.card:ℝ) * (width F r B J * B) := mul_assoc _ _ _
        _ ≤ D.card * ((ringChar (F i):ℝ) * moduli F (J.erase i.val)) :=
          mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
        _ = D.card * moduli F (J.erase i.val) * (ringChar (F i):ℝ) := by ring
        _ ≤ N*B*(ringChar (F i):ℝ) := mul_le_mul_of_nonneg_right hh hp.le
        _ = _ := by ring
    exact hd.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp.le h₁) hN.le)

lemma moduli_ge {U : ℝ} (h : 1 ≤ U) (hp : ∀ i, U ≤ (ringChar (F i):ℝ))
    (hJ : J.Nonempty) : U ≤ moduli F J := by
  obtain ⟨i,hi⟩ := hJ
  rw [← moduli_erase F hi]
  exact (hp i).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (one_le_prod₀ (fun j _ => h.trans (hp j))))

lemma moduli_le {U : ℝ} (h : 1 ≤ U) (hp : ∀ i, (ringChar (F i):ℝ) ≤ U^2)
    (hJ : 2*J.card ≤ b) : moduli F J ≤ U^b := by
  calc
    _ ≤ ∏ _i ∈ J, U^2 := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hp i)
    _ = U^(2*J.card) := by rw [prod_const,pow_mul]
    _ ≤ _ := pow_le_pow_right₀ h hJ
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

def rank (E : Finset α) (X Y : α → Space F) (g : Moves F) (d : ℝ) (J : Finset ι) :=
  (fit E X Y g J).card * moduli F J / d^J.card

lemma rank_zero (E : Finset α) (X Y : α → Space F) (g : Moves F) (d : ℝ) :
    rank E X Y g d ∅ = (E.card:ℝ)^2 := by
  simp [rank,fit,moduli,sq]

lemma rank_sub (hd : 1 ≤ d) (h : ∀ I, rank E X Y g d I ≤ rank E X Y g d J)
    (I : Finset J) (hi : I.Nonempty) :
    (compatible E (down X J) (down Y J) (pick g J) I).card ≤
      moduli (partF F J) I * (((compatible E (down X J) (down Y J) (pick g J) ∅).card:ℝ)/d) := by
  rw [fit_sublist,fit_down]
  let K := J \ I.image Subtype.val
  have he : K.card + I.card = J.card := by
    have ht : I.image Subtype.val ⊆ J := by
      intro i hi
      obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      exact i.2
    simpa [card_image_of_injective _ Subtype.val_injective] using card_sdiff_add_card_eq_card ht
  have hd' : 0 < d := by linarith
  have hh := h K
  rw [rank,rank,← moduli_remove F J I,← he,pow_add,
    div_le_div_iff₀ (by positivity) (by positivity)] at hh
  have hp := moduli_pos F K
  have ht : 0 < moduli F K*d^K.card := by positivity
  rw [← mul_div_assoc,le_div_iff₀ hd']
  refine le_trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ hd (card_pos.mpr hi).ne') (Nat.cast_nonneg _)) ?_
  apply le_of_mul_le_mul_right _ ht
  unfold K at *
  linarith only [hh]

lemma rank_main (_hn : 0 < N) (hr : 0 < r) (hz : 0 < Z) (hd : 1 ≤ d)
    (h : ∀ I, rank E X Y g d I ≤ rank E X Y g d J)
    (hh : N^2/(r*Z) ≤ (fit E X Y g univ).card) :
    N^2 * moduli F univ ≤
      (fit E X Y g J).card * moduli F J * r * (Z*d^Fintype.card ι) := by
  have hd' : 0 < d := by linarith
  have he := h univ
  rw [rank,rank,card_univ] at he
  have hp := moduli_pos F J
  have ha := div_le_self (by positivity : 0 ≤ (fit E X Y g J).card * moduli F J)
    (one_le_pow₀ hd (n:=J.card))
  have hb := (div_le_iff₀ (by positivity)).mp (he.trans ha)
  have hc := (div_le_iff₀ (by positivity)).mp hh
  linarith only [mul_le_mul_of_nonneg_right hc (moduli_pos F univ).le,
    mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ r*Z)]

theorem choose_projection (hE : (E.card:ℝ) ≤ N)
    (hn : 0 < N) (hr : 0 < r) (hz : 0 < Z) (hd : 1 ≤ d)
    (hb : Z*d^Fintype.card ι < B) (hb' : Z*d^Fintype.card ι ≤ Q)
    (hm : r*B ≤ moduli F univ) (hh : N^2/(r*Z) ≤ (fit E X Y g univ).card) :
    ∃ J : Finset ι, J.Nonempty ∧ pick g J ∈
      redSlice E (down X J) (down Y J) N (width F r B J) Q d := by
  obtain ⟨J,_,he⟩ := exists_max_image univ (rank E X Y g d) (univ_nonempty)
  have h := fun I => he I (mem_univ _)
  have hl := rank_main hn hr hz hd h hh
  have hd' : 0 < d := by linarith
  have h₀ : 0 < Z*d^Fintype.card ι := by positivity
  have hB := h₀.trans hb
  have hQ := h₀.trans_le hb'
  let f := ((fit E X Y g J).card:ℝ)
  have hq := moduli_pos F J
  have ha : N^2*B ≤ f * moduli F J * (Z*d^Fintype.card ι) := by
    apply le_of_mul_le_mul_right _ hr
    unfold f
    linarith only [hl,mul_le_mul_of_nonneg_left hm (sq_nonneg N)]
  refine ⟨J,?_,mem_filter.mpr ⟨mem_univ _,?_,rank_sub hd h⟩⟩
  · by_contra! hn'
    subst J
    simp [f,fit,moduli] at ha
    have hh' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hE 2) h₀.le
    nlinarith only [ha,hh',mul_lt_mul_of_pos_left hb (sq_pos_of_pos hn)]
  · rw [fit_down,div_le_iff₀ (mul_pos (width_pos F hr hB J) hQ)]
    have hf : 0 ≤ f := Nat.cast_nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb' (width_pos F hr hB J).le) hf)
    unfold width
    by_cases hJ : J = univ
    · rw [if_pos hJ]
      apply le_of_mul_le_mul_right _ hq
      rw [← hJ] at hl
      linarith only [hl]
    · rw [if_neg hJ]
      unfold f at *
      field_simp
      linarith only [ha]
end Erdos89.Classes

end
