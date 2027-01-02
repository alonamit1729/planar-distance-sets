module

public import Erdos89.Rounding

@[expose] public section

/-!
# A two-sided Freiman model on the difference region
-/
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}


theorem diff_sum (A B : Finset G) (n : ℕ) : n • (A-B) = n • A - n • B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,ih,succ_nsmul,succ_nsmul]
    ext x
    constructor
    · intro hx
      obtain ⟨_,ha₀,_,hb₀,rfl⟩ := mem_add.mp hx
      obtain ⟨a,ha,b,hb',rfl⟩ := mem_sub.mp ha₀
      obtain ⟨c,hc,d,hd,rfl⟩ := mem_sub.mp hb₀
      exact mem_sub.mpr ⟨_,add_mem_add ha hc,_,add_mem_add hb' hd, by abel⟩
    intro hx
    obtain ⟨_,ha₀,_,hb₀,rfl⟩ := mem_sub.mp hx
    obtain ⟨a,ha,c,hc,rfl⟩ := mem_add.mp ha₀
    obtain ⟨b,hb,d,hd,rfl⟩ := mem_add.mp hb₀
    exact mem_add.mpr ⟨_,sub_mem_sub ha hb,_,sub_mem_sub hc hd, by abel⟩

theorem image_diff (f : G →+ H) (A : Finset G) : (A-A).image f = A.image f - A.image f := by
  ext x
  constructor
  · intro hx
    obtain ⟨_,ha₀,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp ha₀
    rw [map_sub]
    exact sub_mem_sub (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  intro hx
  obtain ⟨_,ha₀,_,hb₀,rfl⟩ := mem_sub.mp hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ha₀
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hb₀
  exact mem_image.mpr ⟨_,sub_mem_sub ha hb,map_sub f _ _⟩

theorem zero_diff (ha : A.Nonempty) : 0 ∈ A-A := by
  obtain ⟨a,ha⟩ := ha
  simpa using sub_mem_sub ha ha

theorem diff_comb {a b c : G} (ha : a ∈ n • (A-A)) (hb : b ∈ m • (A-A))
    (hc : c ∈ M • (A-A)) : a+b-c ∈ (n+m+M) • (A-A) := by
  rw [add_nsmul,add_nsmul,sub_eq_add_neg (a+b)]
  refine add_mem_add (add_mem_add ha hb) ?_
  rw [diff_sum] at hc ⊢
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hc
  rw [neg_sub]
  exact sub_mem_sub hy hx

theorem Detects.round_graph (hg : Detects G) (A : Finset G)
    (hm : 3*((12 • (A-A)).card+1) ≤ M) :
    ∃ C : Finset (G × ZMod M), C.image Prod.fst ⊆ A ∧
      A.card ≤ (C.image Prod.fst).card * 64 ∧
      ∀ z ∈ 12 • (C-C), z.1 = 0 ↔ z.2 = 0 := by
  obtain ⟨u,hu⟩ := hg.avoid _ hm
  obtain ⟨C,hc,hs,y,hy⟩ := round_fiber A u M
  refine ⟨C,hc,hs,?_⟩
  intro z hz
  have hz₁ : z.1 ∈ 12 • (A-A) := by
    have h₁ := mem_image_of_mem (AddMonoidHom.fst G (ZMod M)) hz
    rw [image_nsmul,image_diff] at h₁
    exact nsmul_subset_nsmul_left (sub_subset_sub hc hc) h₁
  rw [diff_sum] at hz
  obtain ⟨k,hk,he⟩ := round_test hy z hz
  constructor
  · intro e
    rw [e,map_zero,zero_sub,abs_neg] at he
    have hh : |k| < (1:ℤ) := by exact_mod_cast he
    have hk' : k = 0 := by have := abs_lt.mp hh; omega
    rw [← hk,hk',Int.cast_zero]
  intro e
  rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd] at hk
  obtain ⟨a,rfl⟩ := hk
  push_cast at he
  by_contra hn
  exact he.asymm (hu _ hz₁ hn a)

end Erdos89.Additive
