module

public import Erdos89.CenterAll

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {G X : Type*} [Group G] [DecidableEq G] [Fintype X] [MulAction G X]
    {A B S H : Finset G} {g h : G} {f a b : X → ℝ} {r K L M Z : ℝ} {n : ℕ}

variable [Fintype G]

lemma Cluster.include_subgroup (U : Subgroup G) {H B : Finset U} {x : U}
    (c : Cluster H B x K) :
    Cluster (H.image U.subtype) (B.image U.subtype) x.val K := by
  refine ⟨mem_image.mpr ⟨_,c.unit,rfl⟩,?_,?_,?_⟩
  · intro g hg
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
    exact mem_image.mpr ⟨_,c.symm _ hu,rfl⟩
  · intro g hg
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
    exact mem_image.mpr ⟨_,c.sub _ hu,rfl⟩
  · intro n
    rw [← image_pow,card_image_of_injOn U.subtype_injective.injOn,
      card_image_of_injOn U.subtype_injective.injOn]
    exact c.size n

theorem sub_corr_group (U : Subgroup G) (hU : ∀ g ∈ S, g ∈ U)
    (hr : 0 < r) (hk : 10 ≤ K) (hf : sqMass f ≤ r*K) (hb : sqMass b ≤ r*K)
    (hs : ∀ g ∈ S, r/K ≤ corr b f g) (hs' : r ≤ (S.card:ℝ)) (hz : Z ≤ L)
    (hu : ((rich G f r Z).card:ℝ) ≤ r^2 * L^10) (n : ℕ)
    (hK : K^(6^(n+1)) ≤ Z) (hm : r*L^11 < L^n) :
    ∃ B ⊆ rich G f r Z, (S.card:ℝ)/L^69 ≤ B.card ∧
      ∃ H x, Cluster H B x (L^96) ∧ ∀ g ∈ H, g ∈ U := by
  let D := (univ : Finset U).filter (fun u => u.val ∈ S)
  have hd : D.card = S.card := by
    refine card_bij (fun u _ => u.val) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => Subtype.ext h) ?_
    intro g hg
    exact ⟨⟨g,hU _ hg⟩,mem_filter.mpr ⟨mem_univ _,hg⟩,rfl⟩
  have he : ∀ g ∈ D, r/K ≤ corr b f g := fun _ h => hs _ (mem_filter.mp h).2
  have hu' : ((rich U f r Z).card:ℝ) ≤ r^2*L^10 := by
    refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn U.subtype ?_
      U.subtype_injective.injOn)) hu
    exact fun _ h => mem_rich.mpr ((mem_rich (G:=U)).mp h)
  obtain ⟨B,hB,hb,H,x,c⟩ := corr_group hr hk hf hb he (by rwa [hd]) hz hu' n hK hm
  refine ⟨B.image U.subtype,?_,?_,H.image U.subtype,x.val,c.include_subgroup U,?_⟩
  · intro g hg
    obtain ⟨u,hh,rfl⟩ := mem_image.mp hg
    exact mem_rich.mpr ((mem_rich (G:=U)).mp (hB hh))
  · rwa [card_image_of_injOn U.subtype_injective.injOn,← hd]
  · intro g hg
    obtain ⟨u,_,rfl⟩ := mem_image.mp hg
    exact u.property

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

variable {l : ℕ}

/-- The two separate scales needed for energy and cardinality losses. -/
structure Costs (m n l : ℕ) (P T L Z K A r : ℝ) : Prop where
  base : 10 ≤ K
  dim : (m:ℝ) ≤ Z
  pos : 0 < r
  nonneg : 0 ≤ A
  iter : K^(6^(l+1)) ≤ Z
  small : Z ≤ L
  middle : A ≤ L
  main : L^2 ≤ T
  lift : A*2^m ≤ T
  thin : T^9 ≤ P
  step : r*L^11 < L^l
  budget : (L^96)^(total n m+1) ≤ T
  limit : r^2 * L^10 ≤ T^n

variable (u : Costs (Fintype.card ι) n l P T L Z K A r)

lemma Costs.kz (u : Costs m n l P T L Z K A r) : K ≤ Z :=
  le_trans (le_self_pow₀ (by linarith [u.base]) (by positivity)) u.iter
lemma Costs.z_floor (u : Costs m n l P T L Z K A r) : 10 ≤ Z := u.base.trans u.kz
lemma Costs.big (u : Costs m n l P T L Z K A r) : 10 ≤ L := u.z_floor.trans u.small
lemma Costs.lt (u : Costs m n l P T L Z K A r) : L ≤ T :=
  le_trans (le_self_pow₀ (by linarith [u.big]) (by decide)) u.main
lemma Costs.zt (u : Costs m n l P T L Z K A r) : Z^2 ≤ T :=
  (pow_le_pow_left₀ (by linarith [u.z_floor]) u.small _).trans u.main
lemma Costs.top (u : Costs m n l P T L Z K A r) : 10 ≤ T := u.big.trans u.lt

include u

theorem Costs.extract (U : Subgroup (Moves F)) (hU : ∀ g ∈ S, g ∈ U)
    (hc : Caps f r P A) (hf : sqMass f ≤ r*K) (hb : sqMass b ≤ r*K)
    (hS : ∀ g ∈ S, r/K ≤ corr b f g) (hS' : r ≤ (S.card:ℝ)) :
    ∃ B H z, (S.card:ℝ)/L^69 ≤ B.card ∧ B ⊆ rich (Moves F) f r Z ∧
      Strong H B z (L^96) T n f r ∧ ∀ g ∈ H, g ∈ U := by
  have hl : 1 ≤ L := by linarith [u.big]
  have hl' : 0 < L := by linarith
  have hr := u.pos
  have ht : L^9 ≤ P := (pow_le_pow_left₀ hl'.le u.lt _).trans u.thin
  have hh := hc.thin hr u.big (u.dim.trans u.small) ht u.middle
  have hz : 0 < Z := by linarith [u.z_floor]
  have hu := hh.rich_upper u.small hz
  obtain ⟨B,hB,hs,H,z,c,hH⟩ := sub_corr_group U hU hr u.base hf hb hS hS'
    u.small hu l u.iter u.step
  have he : (B.card:ℝ) ≤ T^n := (Nat.cast_le.mpr (card_le_card hB)).trans (hu.trans u.limit)
  have hp : 0 < (B.card:ℝ) := lt_of_lt_of_le (div_pos (hr.trans_le hS') (by positivity)) hs
  refine ⟨B,H,z,hs,hB,⟨⟨c,u.top,he,?_⟩,?_,hr,hp,?_⟩,hH⟩
  · intro k hk
    exact (c.size k).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ (one_le_pow₀ hl) (Nat.add_le_add_right hk _)).trans u.budget) hp.le)
  · exact fun _ hg => mem_rich.mpr ((div_le_div_of_nonneg_left hr.le hz
      (u.small.trans u.lt)).trans (mem_rich.mp (hB hg)))
  · exact hh.total.trans (mul_le_mul_of_nonneg_left u.lt hr.le)

theorem Costs.count (U : Subgroup (Moves F)) (hU : ∀ g ∈ S, g ∈ U)
    (hc : Caps f r P A) (hf : sqMass f ≤ r*K) (hb : sqMass b ≤ r*K)
    (hS : ∀ g ∈ S, r/K ≤ corr b f g)
    (hd : ∀ H B z, Strong H B z (L^96) T n f r → (∀ g ∈ H, g ∈ U) →
      ∃ I V c, Bands H I V c T n ∧ (I.Nonempty → Quiet f r Z)) :
    (S.card:ℝ) ≤ r*T^(82+2*Fintype.card ι) := by
  have hl : 0 < L := by linarith [u.big]
  have ht : 1 ≤ T := by linarith [u.top]
  have hr := u.pos
  by_cases hS' : r ≤ (S.card:ℝ)
  · obtain ⟨B,H,z,hs,hB,w,hH⟩ := u.extract U hU hc hf hb hS hS'
    obtain ⟨I,V,c,d,hq⟩ := hd H B z w hH
    have h : Prepared f r P A Z :=
      ⟨hr,u.z_floor,u.dim,hc,hf.trans (mul_le_mul_of_nonneg_left u.kz hr.le)⟩
    obtain ⟨a,b,v⟩ := h.guard w.toControl d hB hq u.nonneg u.lift u.zt u.thin
    have hh := (div_le_iff₀ (by positivity)).mp (hs.trans (v.bound w.many))
    apply hh.trans
    calc
      _ ≤ r*T^(13+2*Fintype.card ι) * T^69 := by gcongr; exact u.lt
      _ = _ := by rw [mul_assoc,← pow_add,show 13+2*Fintype.card ι+69 =
          82+2*Fintype.card ι by omega]
  · exact (le_of_not_ge hS').trans (le_mul_of_one_le_right hr.le (one_le_pow₀ ht))

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

variable {l : ℕ}

theorem Costs.quiet_count (u : Costs (Fintype.card ι) n l P T L Z K A r)
    (hc : Caps f r P A) (hf : sqMass f ≤ r*K) (hb : sqMass b ≤ r*K)
    (hS : ∀ g ∈ S, r/K ≤ corr b f g)
    (hp : ∀ i, T^4 < (ringChar (F i):ℝ))
    (hd : Function.Injective (fun i => ringChar (F i)))
    (hq : Quiet f r Z) : (S.card:ℝ) ≤ r*T^(82+2*Fintype.card ι) := by
  refine u.count ⊤ (fun _ _ => Subgroup.mem_top _) hc hf hb hS ?_
  intro H B z w _
  have ht : 0 < T := by linarith [u.top]
  have ha := u.middle.trans u.lt
  have h' := hc.up u.pos (lt_of_lt_of_le (by positivity) u.thin) ha
  have h (i) (hi : Active H T i) : ∃ V, Direction H n i V := by
    refine w.direction hi (w.toControl.distinct hd) (by positivity) (h'.slice i) ?_
    have hv := (hp i)
    have hv' : 0 < (ringChar (F i):ℝ) := lt_trans (by positivity) hv
    linarith only [mul_lt_mul_of_pos_right hv hv']
  obtain ⟨I,V,c,d⟩ := w.frame h
  exact ⟨I,V,c,d,fun _ => hq⟩

theorem Costs.twin_count {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {f b : Space (Twin E) → ℝ} {S : Finset (Moves (Twin E))}
    (u : Costs 2 n l P T L Z K A r)
    (hc : Caps f r P A) (hf : sqMass f ≤ r*K) (hb : sqMass b ≤ r*K)
    (hS : ∀ g ∈ S, r/K ≤ corr b f g) (hU : ∀ g ∈ S, Reciprocal g)
    (hp : T^4 < (ringChar E:ℝ)) (hr : T^3 * (r*T) < (ringChar E:ℝ)^2)
    (hs : ∀ i, SliceBound f i T) : (S.card:ℝ) ≤ r*T^86 := by
  have u' : Costs (Fintype.card Bool) n l P T L Z K A r := by simpa
  change (S.card:ℝ) ≤ r*T^(82+2*Fintype.card Bool)
  refine u'.count (reciprocal E) hU hc hf hb hS ?_
  intro H B z w h
  have he := w.reciprocal_inactive h hr hp hs
  choose c hc using fun i => inactive_few (he i) w.scale
  exact ⟨∅,fun _ => {0},c,⟨w.scale,w.c.unit,by simp,fun i _ => ⟨rfl,hc i⟩⟩,by simp⟩

end Erdos89.Symmetry

end
