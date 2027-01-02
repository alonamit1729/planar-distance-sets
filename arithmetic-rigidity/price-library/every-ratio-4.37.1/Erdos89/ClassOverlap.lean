module

public import Erdos89.CommonInteger

@[expose] public section

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

def rect (M : ι → ℕ) (j : ℕ) := sides (fun i => j * M i)

theorem rect_mem {f : ι → ℤ} :
    f ∈ rect M j ↔ ∀ i, |(f i:ℝ)| ≤ (j:ℝ)*M i := by
  rw [rect, mem_sides]
  simp only [interval, mem_Icc, ← abs_le]
  exact forall_congr' fun i => by norm_cast

theorem rect_sub {f g : ι → ℤ} (hf : f ∈ rect M i) (hg : g ∈ rect M j) :
    f-g ∈ rect M (i+j) := by
  apply rect_mem.mpr
  intro l
  rw [Pi.sub_apply, Int.cast_sub, Nat.cast_add, add_mul]
  exact (abs_sub _ _).trans (add_le_add (rect_mem.mp hf l) (rect_mem.mp hg l))

theorem rect_add {f g : ι → ℤ} (hf : f ∈ rect M i) (hg : g ∈ rect M j) :
    f+g ∈ rect M (i+j) := by
  apply rect_mem.mpr
  intro l
  rw [Pi.add_apply, Int.cast_add, Nat.cast_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (rect_mem.mp hf l) (rect_mem.mp hg l))

theorem rect_mono (h : i ≤ j) : rect M i ⊆ rect M j :=
  fun _ hx => rect_mem.mpr fun l => (rect_mem.mp hx l).trans (by gcongr)

theorem rect_four {f : ι → ℤ} : f ∈ rect M 4 ↔ ∀ i, |(f i:ℝ)| ≤ 4*M i := by
  simpa using (rect_mem (f := f) (M := M) (j := 4))

theorem rect_size (h : 0 < j) :
    (rect M j).card ≤ j^Fintype.card ι * (sides M).card := by
  rw [rect, card_sides, card_sides, ← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_le_prod fun i _ => ?_
  rw [mul_add, mul_one, mul_left_comm j 2]
  exact Nat.add_le_add_left h _

theorem rect_bound (h : Proper B β M) (hj : 0 < j) :
    ((rect M j).card:ℝ) ≤ exp ((j:ℝ)*Fintype.card ι) * B.card := by
  have he := rect_size (M := M) hj
  rw [h.size] at he
  apply (Nat.cast_le.mpr he : ((rect M j).card:ℝ) ≤ ↑(j^Fintype.card ι * B.card)).trans
  rw [Nat.cast_mul, Nat.cast_pow, mul_comm (j:ℝ), exp_nat_mul]
  gcongr
  exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

theorem ints_sub (F : StableField) (x y : ι → ℤ) :
    ints F (x-y) = ints F x - ints F y := by ext i; simp [ints]

theorem ints_add (F : StableField) (x y : ι → ℤ) :
    ints F (x+y) = ints F x + ints F y := by ext i; simp [ints]


end Project
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Pivot
variable (p₀ : Project.Model F β M a Z) {x₀ : ι → 𝓞 F.K}

def tag (x : ι → ℤ) := p₀.project (ints F x)
def tags := (rect M 4).image p₀.tag
def pieces := ((rect M 8).filter (fun x => p₀.tag x = 0)).image (form β)

theorem tag_sub (x y : ι → ℤ) : p₀.tag (x-y) = p₀.tag x - p₀.tag y := by
  rw [tag, ints_sub, map_sub]; rfl

theorem tag_add (x y : ι → ℤ) : p₀.tag (x+y) = p₀.tag x + p₀.tag y := by
  rw [tag, ints_add, map_add]; rfl

theorem tag_consistent (ha : 21 ≤ a) {x y : ι → ℤ}
    (hx : x ∈ rect M 20) (hy : y ∈ rect M 20) (he : form β x = form β y) :
    p₀.tag x = p₀.tag y := by
  have ht : ((20:ℕ):ℝ) ≤ exp 20 := by norm_num; linarith [add_one_le_exp 20]
  have hh := p₀.equal_project (integer_size (rect_mem.mp hy) ht)
    (integer_size (rect_mem.mp hx) ht) (by linarith) (by rw [integer_value,integer_value,he])
  rwa [cast_integer, cast_integer] at hh

theorem tags_mem {x : ι → ℤ} (hx : x ∈ rect M 4) :
    p₀.tag x ∈ p₀.tags := mem_image_of_mem _ hx

theorem representative :
    ∃ f : (ι → F.K) → (ι → ℤ), ∀ z ∈ p₀.tags, f z ∈ rect M 4 ∧ p₀.tag (f z) = z := by
  have h : ∀ z ∈ p₀.tags, ∃ x ∈ rect M 4, p₀.tag x = z := fun z hz => mem_image.mp hz
  choose! f hf using h
  exact ⟨f,hf⟩

theorem piece_mem {x y : ι → ℤ} (hx : x ∈ rect M 4) (hy : y ∈ rect M 4)
    (he : p₀.tag x = p₀.tag y) :
    form β x - form β y ∈ p₀.pieces := by
  rw [← form_sub]
  have hx' : x-y ∈ rect M 8 := by simpa only [Nat.reduceAdd] using rect_sub hx hy
  unfold pieces
  apply mem_image_of_mem
  exact mem_filter.mpr ⟨hx', by rw [tag_sub,he,sub_self]⟩

theorem piece_zero : 0 ∈ p₀.pieces := by
  have hx : (0:ι → ℤ) ∈ rect M 4 := rect_four.mpr fun i => by simp
  simpa using p₀.piece_mem hx hx rfl

theorem piece_diff (hv : v ∈ p₀.pieces - p₀.pieces) :
    ∃ x ∈ rect M 16, p₀.tag x = 0 ∧ form β x = v := by
  obtain ⟨u,hu,w,hw,rfl⟩ := mem_sub.mp hv
  unfold pieces at hu hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨hy,hf⟩ := mem_filter.mp hy
  have hx' : x-y ∈ rect M 16 := by simpa only [Nat.reduceAdd] using rect_sub hx hy
  exact ⟨x-y,hx',by rw [tag_sub,he,hf,sub_self], form_sub β x y⟩


end Pivot

end Project
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Pivot
variable (p₀ : Project.Model F β M a Z) {x₀ : ι → 𝓞 F.K}

theorem piece_lower (hp : Proper B β M) :
    B.card ≤ p₀.tags.card * p₀.pieces.card := by
  obtain ⟨f,hf⟩ := p₀.representative
  rw [← card_product]
  apply card_le_card_of_surjOn (fun d : (ι → F.K) × ℂ => form β (f d.1) + d.2)
  intro b hb
  have hb' : b ∈ (sides M).image (form β) := by rw [hp.image]; exact hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb'
  have hx' : x ∈ rect M 4 := rect_mono (i := 1) (by decide) (by simpa [rect] using hx)
  have ht := p₀.tags_mem hx'
  obtain ⟨he,hs⟩ := hf _ ht
  exact ⟨(p₀.tag x,form β x-form β (f (p₀.tag x))),
    mem_product.mpr ⟨ht,p₀.piece_mem hx' he hs.symm⟩, add_sub_cancel ..⟩

theorem piece_upper (ha : 21 ≤ a) :
    p₀.tags.card * (p₀.pieces-p₀.pieces).card ≤ (rect M 20).card := by
  obtain ⟨f,hf⟩ := p₀.representative
  let g : (ι → F.K) × ℂ → ℂ := fun x => form β (f x.1) + x.2
  let S := p₀.tags ×ˢ (p₀.pieces-p₀.pieces)
  have he : ∀ x ∈ S, ∃ y ∈ rect M 20, p₀.tag y = x.1 ∧ form β y = g x := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_product.mp hx
    obtain ⟨hx,ht⟩ := hf _ hx
    obtain ⟨y,hy,hu,hv⟩ := p₀.piece_diff hy
    refine ⟨f x.1 + y,by simpa only [Nat.reduceAdd] using rect_add hx hy,?_,?_⟩
    · rw [tag_add,ht,hu,add_zero]
    · rw [form_add,hv]
  rw [← card_product]
  refine (card_le_card_of_injOn (s := S) (t := (rect M 20).image (form β)) g ?_ ?_).trans card_image_le
  · intro x hx
    obtain ⟨y,hy,_,he⟩ := he x hx
    exact mem_image.mpr ⟨y,hy,he⟩
  intro x hx y hy hxy
  obtain ⟨l,hl,ht,hu⟩ := he x hx
  obtain ⟨r,hr,ht',hv⟩ := he y hy
  have h : x.1 = y.1 := ht.symm.trans
    ((p₀.tag_consistent ha hl hr (hu.trans (hxy.trans hv.symm))).trans ht')
  unfold g at hxy
  rw [h] at hxy
  exact Prod.ext h (add_left_cancel hxy)


end Pivot

end Project
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Pivot
variable (p₀ : Project.Model F β M a Z) {x₀ : ι → 𝓞 F.K}

theorem pieces_sub :
    p₀.pieces ⊆ p₀.pieces-p₀.pieces := by
  intro x hx
  exact mem_sub.mpr ⟨_,hx,0,p₀.piece_zero,sub_zero x⟩

theorem piece_bound (ha : 21 ≤ a) (hp : Proper B β M) :
    (p₀.tags.card:ℝ) * (p₀.pieces-p₀.pieces).card ≤
      exp (20*(Fintype.card ι:ℝ)) * B.card := by
  have hi : (p₀.tags.card:ℝ) * (p₀.pieces-p₀.pieces).card ≤ (rect M 20).card :=
    by exact_mod_cast p₀.piece_upper ha
  exact hi.trans (by simpa using rect_bound hp (show 0 < 20 by decide))

theorem piece_small (ha : 21 ≤ a) (hp : Proper B β M) :
    Additive.Small p₀.pieces (20*Fintype.card ι+1) := by
  refine ⟨by omega,⟨_,p₀.piece_zero⟩,?_⟩
  have hn : (0:ℝ) < p₀.tags.card := by
    have ht : (0:ι → ℤ) ∈ rect M 4 := rect_four.mpr fun i => by simp
    exact_mod_cast card_pos.mpr ⟨_,p₀.tags_mem ht⟩
  have hl : (B.card:ℝ) ≤ p₀.tags.card * (p₀.pieces.card:ℝ) := by
    exact_mod_cast p₀.piece_lower hp
  apply le_of_mul_le_mul_left _ hn
  refine (p₀.piece_bound ha hp).trans ?_
  rw [mul_left_comm (p₀.tags.card:ℝ)]
  push_cast
  gcongr
  linarith

theorem piece_run {o : ι} (ho : o ∉ short M Z) (hp : Proper B β M) :
    Run (region p₀.pieces 1) (M o) := by
  refine ⟨β o,hp.nonzero o,?_⟩
  intro i
  rw [region, one_nsmul]
  apply p₀.pieces_sub
  let x : ι → ℤ := Pi.single o (i.val:ℤ)
  have hx : x ∈ rect M 8 := by
    apply rect_mono (i := 1) (by decide)
    rw [rect, mem_sides]
    intro j
    simp only [interval, mem_Icc, x, Pi.single_apply, one_mul]
    split
    · subst j; omega
    · omega
  have hz : p₀.tag x = 0 := by
    apply p₀.project_long
    apply (mask_zero _).mpr
    intro j hj
    have hne : j ≠ o := by rintro rfl; contradiction
    simp [ints,x,hne]
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hz⟩,by simp [x,form_single]⟩


end Pivot

end Project
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Shift
variable (q : Shift F β M h z) (q' : Shift F β M h t)
    (p₀ : Model F β M a Z) {x₀ y₀ : ι → ℤ} {v₀ : ι → F.K}

theorem sub_piece (hu : q.Has p₀ v₀ u) (hv : q.Has p₀ v₀ v) : u-v ∈ p₀.pieces := by
  obtain ⟨x,hx,rfl,h⟩ := hu
  obtain ⟨y,hy,rfl,h'⟩ := hv
  rw [add_sub_add_left_eq_sub]
  exact p₀.piece_mem (rect_four.mpr hx) (rect_four.mpr hy)
    (add_left_cancel (h.trans h'.symm))

theorem overlap {o : ι} (ho : o ∉ short M Z) (hp : Proper B β M)
    (ha : 21 ≤ a) (hl : h+(h+5)+H+1 ≤ a)
    (hu : Limited F u H) (hn : u ≠ 0)
    (hc : 10 ≤ C) (hm : exp (C/4) ≤ M o) (hs : ¬Limited F u C)
    (hv : ∀ v ∈ V, q.Has p₀ v₀ v ∧ Rep β M t (u*v))
    (ht : Shift F β M h t) :
    (V.card:ℝ) ≤ exp (7*(20*(Fintype.card ι:ℝ)+1)-C/4)*p₀.pieces.card := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp; positivity
  have hy : ∀ v ∈ V, ht.Has p₀ (pick F u • v₀) (u*v) := fun v h =>
    q.partners ht p₀ hu (by linarith) (hv v h).1 (hv v h).2
  let f := fun v : ℂ => v-x
  have h1 : V.image f ⊆ p₀.pieces := by
    intro y h
    obtain ⟨v,hv',rfl⟩ := mem_image.mp h
    exact q.sub_piece p₀ (hv v hv').1 (hv _ hx).1
  have h2 : ∀ y ∈ V.image f, u*y + 0 ∈ p₀.pieces := by
    intro y h
    obtain ⟨v,hv',rfl⟩ := mem_image.mp h
    rw [add_zero, show f v=v-x from rfl, mul_sub]
    exact ht.sub_piece p₀ (hy v hv') (hy x hx)
  have hh := Rotation.overlap (p₀.piece_small ha hp) (p₀.piece_run ho hp)
    h1 h2 hu.mem hn hc hm hs
  have hf : Function.Injective f := fun _ _ e => sub_left_inj.mp e
  rw [card_image_of_injective _ hf] at hh
  norm_num at hh
  exact hh


end Shift

end Project
end Erdos89.Rotation

end
