module

public import Erdos89.Model
public import Erdos89.Progression

@[expose] public section

/-!
# Transporting a proper coset progression
-/
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}

variable {f : G → H} {v : G}

theorem subset_extend (A : Finset G) (v : G) (m : ℕ) : A ⊆ extend A v m :=
  fun b hb => mem_extend.mpr ⟨0,by simp [interval],b,hb,by simp⟩

theorem PartialAdd.nat (h : PartialAdd f A) (hn : ∀ i : ℕ, i ≤ n → i • v ∈ A) :
    f (n • v) = n • f v := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih =>
    have hv : v ∈ A := by simpa using hn 1 (by omega)
    rw [succ_nsmul,h.add _ (hn _ (by omega)) _ hv,ih (fun i hi => hn _ (by omega)),succ_nsmul]
    simpa [← succ_nsmul] using hn (n+1) le_rfl

theorem PartialAdd.int (h : PartialAdd f A) {i : ℤ} (hi : i ∈ interval m)
    (hv : ∀ j ∈ interval m, j • v ∈ A) : f (i • v) = i • f v := by
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg i
  · rw [natCast_zsmul,natCast_zsmul]
    apply h.nat
    intro j hj
    rw [← natCast_zsmul]
    apply hv
    simp only [interval,mem_Icc] at hi ⊢
    omega
  have hz : (0:G) ∈ A := by simpa using hv 0 (by simp [interval])
  have hi' : ∀ j : ℕ, j ≤ n → j • v ∈ A := by
    intro j hj
    rw [← natCast_zsmul]
    apply hv
    simp only [interval,mem_Icc] at hi ⊢
    omega
  have hm := hv _ hi
  rw [neg_smul,natCast_zsmul] at hm
  rw [neg_smul,neg_smul,natCast_zsmul,natCast_zsmul,← h.nat hi']
  apply eq_neg_of_add_eq_zero_left
  rw [← h.add _ hm _ (hi' _ le_rfl) (by simpa),neg_add_cancel,h.zero]

theorem PartialAdd.extend_image (h : PartialAdd f (extend A v m)) (ha : 0 ∈ A) :
    (extend A v m).image f = extend (A.image f) (f v) m := by
  have hv : ∀ j ∈ interval m, j • v ∈ extend A v m :=
    fun j hj => mem_extend.mpr ⟨j,hj,0,ha,add_zero _⟩
  have he (i) (hi : i ∈ interval m) (a) (hx : a ∈ A) :
      f (i • v + a) = i • f v + f a := by
    rw [h.add _ (hv _ hi) _ (subset_extend _ _ _ hx)
      (mem_extend.mpr ⟨i,hi,a,hx,rfl⟩),h.int hi hv]
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,a,ha,rfl⟩ := mem_extend.mp hz
    exact mem_extend.mpr ⟨i,hi,f a,mem_image_of_mem _ ha,(he i hi a ha).symm⟩
  intro hx
  obtain ⟨i,hi,b,hb,rfl⟩ := mem_extend.mp hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨_,mem_extend.mpr ⟨i,hi,a,ha,rfl⟩,he i hi a ha⟩

theorem Boxed.transport (hb : Boxed n A) (hf : PartialAdd f A) :
    Boxed n (A.image f) := by
  induction hb with
  | @base B hz h =>
    refine .base (by simpa [hf.zero] using mem_image_of_mem f hz) ?_
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    refine mem_image.mpr ⟨x-y,h x hx y hy,eq_sub_iff_add_eq.mpr ?_⟩
    rw [← hf.add _ (h x hx y hy) _ hy (by simpa),sub_add_cancel]
  | @step k B v m h he ih =>
    have hm := hf.mono (subset_extend _ _ _)
    rw [hf.extend_image h.zero_mem]
    refine .step _ _ (ih hm) ?_
    rw [← hf.extend_image h.zero_mem,card_image_iff.mpr hf.inj,card_image_iff.mpr hm.inj,he]

end Erdos89.Additive
