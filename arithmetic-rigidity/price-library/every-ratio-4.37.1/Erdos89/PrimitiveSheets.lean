module

public import Erdos89.MediumMoments

@[expose] public section

noncomputable section
open Finset Real Filter NumberField
open scoped Classical Pointwise nonZeroDivisors

namespace Erdos89.Rotation.Signal.Wide.Terminal.Rebox

open Erdos89.Progress Erdos89.Lattice Erdos89.FinitePlace Growth Descent Initial
open Bonferroni
set_option maxHeartbeats 1000000

variable {P U V : Finset ℂ} {D : Finset Segment} {X : ℝ} {F : StableField}
    {S₀ T₀ : Finset (Place F.K)}
    {m n : ℕ} {x : ℂ} {K C H Y : ℝ} {a₁ : WindowData P F X}

/-! ## Flatness with several denominator classes

The product clearing the progression need not fit the radius bound of the
box. Take its gcd with each point's old denominator. This keeps the radius
bound and ensures all the new tests see a unit denominator. -/

theorem gcd_clears (hx : IsIntegral ℤ ((m:ℂ)*x)) (hy : x ∈ multiples F n) :
    IsIntegral ℤ (((m.gcd n):ℂ)*x) := by
  have hn : IsIntegral ℤ ((n:ℂ)*x) := by
    obtain ⟨v,hv⟩ := multiply_iff.mp hy
    change F.evalC v = (n:ℂ)*x at hv
    rw [← hv]
    exact (RingOfIntegers.isIntegral_coe v).map (RingHom.toIntAlgHom F.K.subtype)
  have e := congrArg (fun z : ℤ => (z:ℂ)) (Nat.gcd_eq_gcd_ab m n)
  push_cast at e
  have e' : (m.gcd n:ℂ)*x =
      (m.gcdA n:ℂ)*((m:ℂ)*x) + (m.gcdB n:ℂ)*((n:ℂ)*x) := by rw [e]; ring
  rw [e']
  exact ((isIntegral_intCast _).mul hx).add ((isIntegral_intCast _).mul hn)

def reducedRoom (a₁ : WindowData P F X) : Room P F (exp (3*old X)) :=
  let r := a₁.ctx.room
  { r with
    den := fun x => Nat.gcd (r.den x) a₁.mult
    pos := fun _ hx => Nat.gcd_pos_of_pos_left _ (r.pos _ hx)
    den_le := fun x hx =>
      (Nat.cast_le.mpr (Nat.le_of_dvd (r.pos _ hx) (Nat.gcd_dvd_left _ _))).trans (r.den_le x hx)
    ok := fun _ hx => gcd_clears (r.ok _ hx) (a₁.all_pt _ hx) }

def UnitDen (rm : Room P F H) (S : Finset (Place F.K)) :=
  ∀ x ∈ P, ∀ p ∈ S, ¬prime p ∣ rm.den x

theorem reduced_units (hm : Medium a₁ T₀) (hy : High (exp (3*old X)) Y)
    (hs : Range S₀ (L P.card) Y) :
    UnitDen (reducedRoom a₁) (T₀ ∪ S₀) := by
  intro x hx p hp
  rcases mem_union.mp hp with h|h
  · intro hd
    exact a₁.usable_unit (hm.test _ h).1 (hd.trans (Nat.gcd_dvd_right _ _))
  let rm := reducedRoom a₁
  have hh : (rm.den x:ℝ) < (prime p:ℝ) :=
    (rm.den_le x hx).trans_lt ((exp_le_exp.mpr (by linarith [rm.lower])).trans_lt
      (rm.high_unit hy (hs _ h).1))
  exact Nat.not_dvd_of_pos_of_lt (rm.pos x hx) (Nat.cast_lt.mp hh)

/-- Transport a flatness bound along equality on the part really tested. -/
theorem change_samples {f g : Segment → Place F.K → ℝ}
    (hf : Flat D f S₀ K C (fun _ => 1)) (he : ∀ s ∈ D, ∀ p ∈ S₀, f s p = g s p)
    (hc : C ≤ H) :
    Flat D g S₀ K H (fun _ => 1) := by
  intro A B ha hb hd 𝒟 h𝒟 hp y hy
  have hs := hf A B ha hb hd 𝒟 h𝒟 hp y hy
  refine le_trans (le_of_eq ?_) (hs.trans ?_)
  · refine sum_congr rfl fun T hT => ?_
    have ht := (mem_powerset.mp (h𝒟 hT)).trans hb
    have ha' (s) (h : s ∈ D) : (∏ p ∈ A, g s p) = ∏ p ∈ A, f s p :=
      prod_congr rfl fun p h' => (he s h _ (ha h')).symm
    have ht' (s) (h : s ∈ D) : (∏ p ∈ T, g s p) = ∏ p ∈ T, f s p :=
      prod_congr rfl fun p h' => (he s h _ (ht h')).symm
    exact congrArg abs (congrArg₂ (· - ·)
      (sum_congr rfl fun s h => by simp only [ha' s h,ht' s h])
      (congrArg (· * _) (sum_congr rfl fun s h => by rw [ha' s h])))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (prob_pos _).le) (exp_pos _).le

theorem collect_flat {β : Type} [DecidableEq β] {tags : Finset β} {g : Segment → β}
    (ht : ∀ s ∈ D, g s ∈ tags)
    (hf : ∀ i ∈ tags, Flat (D.filter fun s => g s = i) (mark F) S₀ K C (fun _ => 1)) :
    Flat D (mark F) S₀ K (tags.card*C) (fun _ => 1) := by
  intro A B ha hb hd 𝒟 h𝒟 hp y hy
  let w (s : Segment) := (1:ℝ) * ∏ p ∈ A, mark F s p
  let term (i : β) (T : Finset (Place F.K)) :=
    (∑ s ∈ D with g s = i, w s * ∏ p ∈ T, mark F s p) -
      (∑ s ∈ D with g s = i, w s) * ∏ p ∈ T, chance p
  have hh (i) (hi : i ∈ tags) :
      ∑ T ∈ 𝒟, |term i T| ≤ (C*Wide.prob A)*exp (volume B - y) :=
    hf i hi A B ha hb hd 𝒟 h𝒟 hp y hy
  change totalError w (mark F) (∑ s ∈ D, w s) chance 𝒟 D ≤ _
  unfold totalError
  apply le_trans (b := ∑ T ∈ 𝒟, ∑ i ∈ tags, |term i T|)
  · refine sum_le_sum fun T _ => ?_
    rw [← sum_fiberwise_of_maps_to ht (fun s => w s * ∏ p ∈ T, mark F s p),
      ← sum_fiberwise_of_maps_to ht w, sum_mul,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  rw [sum_comm]
  exact (sum_le_sum hh).trans (by rw [sum_const,nsmul_eq_mul]; exact le_of_eq (by ring))

def sheetCost (H : ℝ) (P U V : Finset ℂ) :=
  exp (L P.card + 4*(4*H)^2)*((U.card:ℝ)+V.card)

def allCost (H : ℝ) (P U V : Finset ℂ) :=
  ((names H ×ˢ names H).card:ℝ) * sheetCost H P U V

theorem unit_sheet (rm : Room P F H) (hh : Ample P H) (ht : UnitDen rm S₀)
    (hu : U ⊆ P) (hv : V ⊆ P) {i : ℕ × ℕ} (hi : i ∈ names H ×ˢ names H) :
    Flat ((U ×ˢ V).filter fun s => rm.tag s = i) (mark F) S₀ (L P.card/16)
      (sheetCost H P U V) (fun _ => 1) := by
  rw [rm.tag_split]
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
  let n := i.1*i.2
  have hp : 0 < n := Nat.mul_pos (names_prop hi₁).1 (names_prop hi₂).1
  have hl : (n:ℝ) ≤ exp (3*H) := by
    unfold n
    rw [Nat.cast_mul]
    apply (mul_le_mul (names_prop hi₁).2 (names_prop hi₂).2 (Nat.cast_nonneg _) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith [rm.lower]
  have ha₁ : i.1 ∣ n := dvd_mul_right _ _
  have ha₂ : i.2 ∣ n := dvd_mul_left _ _
  have hb := (rm.span hh).pair (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole hu hx ha₁ hl) (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole hv hx ha₂ hl)
  have hn : 0 ≤ L P.card/16 := by linarith [(rm.span hh).large]
  have he : logN (1 : NZ F.K).val + L P.card/16 ≤ L P.card/16 := by
    change logN (1 : Ideal (𝓞 F.K)) + _ ≤ _
    rw [logN,map_one,Nat.cast_one,log_one,zero_add]
  have hr := (hb.regular (free_unit S₀) hn he).flat
  rw [sizeI_one,inv_one,one_mul] at hr
  have ec : collision (F:=F) 1 (dil n) (dil n) = fun _ => 1 :=
    funext fun x => unit_collision _ _ x
  rw [ec] at hr
  apply change_samples hr
  · intro s hs p hP
    obtain ⟨hx,hy⟩ := mem_product.mp hs
    obtain ⟨hx₀,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy₀,hy'⟩ := mem_filter.mp hy
    apply sample_of_unit (rm.field (hu hx₀)) (rm.field (hv hy₀))
      (whole_in (rm.sheet_whole hu hx ha₁ hl))
      (whole_in (rm.sheet_whole hv hy ha₂ hl)) hp
    intro hd
    rcases (natPrime p).dvd_mul.mp hd with hd|hd
    · exact ht _ (hu hx₀) _ hP (hx'.symm ▸ hd)
    exact ht _ (hv hy₀) _ hP (hy'.symm ▸ hd)
  · apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply (sqrt_le_add _ _).trans
    exact add_le_add (Nat.cast_le.mpr (card_le_card (rm.range_sheet _ _)))
      (Nat.cast_le.mpr (card_le_card (rm.range_sheet _ _)))

theorem flat_box (rm : Room P F H) (hh : Ample P H) (ht : UnitDen rm S₀)
    (hu : U ⊆ P) (hv : V ⊆ P) :
    Flat (U ×ˢ V) (mark F) S₀ (L P.card/16) (allCost H P U V) (fun _ => 1) :=
  collect_flat (fun _ hs => rm.pair_name (product_subset_product hu hv hs))
    (fun _ hi => unit_sheet rm hh ht hu hv hi)

theorem allCost_lower (rm : Room P F H) (hh : Ample P H) (U V : Finset ℂ) :
    10 * basicCost P U V ≤ allCost H P U V := by
  have h1 : 1 ≤ ((names H ×ˢ names H).card:ℝ) := by
    have he : 1 ∈ names H := mem_Icc.mpr ⟨le_rfl,Nat.le_floor
      (by rw [Nat.cast_one]; exact one_le_exp_iff.mpr rm.lower.le)⟩
    exact Nat.one_le_cast.mpr (card_pos.mpr ⟨(1,1),mem_product.mpr ⟨he,he⟩⟩)
  unfold basicCost allCost sheetCost
  apply le_trans _ (le_mul_of_one_le_left (by positivity) h1)
  rw [exp_add,exp_length (rm.populated hh),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h : 5 ≤ exp (4*(4*H)^2) := by nlinarith [rm.min,add_one_le_exp (4*(4*H)^2)]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) P.card)]

theorem allCost_upper (rm : Room P F H) (hh : Ample P H) (hy : High H Y) (U V : Finset ℂ) :
    exp (-Y/2) * allCost H P U V ≤ exp (-Y/3) * basicCost P U V := by
  unfold allCost sheetCost basicCost
  linarith only [mul_le_mul_of_nonneg_right (rm.pair_error hh hy)
    (show 0 ≤ (U.card:ℝ)+V.card by positivity)]

end Erdos89.Rotation.Signal.Wide.Terminal.Rebox
