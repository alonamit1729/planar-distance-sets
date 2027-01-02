module

public import Erdos89.PopularDiff

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Spatial
namespace BSG

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {X : Finset α} {Y : Finset β} {R : Finset (α × β)} {K M : ℝ}

def left (R : Finset (α × β)) (X : Finset α) (y : β) :=
  X.filter fun x => (x,y) ∈ R
def common (R : Finset (α × β)) (Y : Finset β) (p : α × α) :=
  Y.filter fun y => (p.1,y) ∈ R ∧ (p.2,y) ∈ R
def bad (R : Finset (α × β)) (Y : Finset β) (t : ℝ) (p : α × α) :=
  ((common R Y p).card:ℝ) < t
def faults (R : Finset (α × β)) (X : Finset α) (Y : Finset β) (t : ℝ) :=
  (X ×ˢ X).filter (bad R Y t)

theorem left_sum (hr : R ⊆ X ×ˢ Y) :
    ∑ y ∈ Y, ((left R X y).card:ℝ) = R.card := by
  have he : (X ×ˢ Y).filter (· ∈ R) = R := by
    ext x; simp only [mem_filter,and_iff_right_iff_imp]; exact fun h => hr h
  conv_rhs => rw [← he]
  simp only [left,card_filter,Nat.cast_sum]
  rw [sum_product_right]

theorem fault_sum {t : ℝ} (R : Finset (α × β)) (X : Finset α) (Y : Finset β) (ht : 0 ≤ t) :
    ∑ y ∈ Y, ((faults R (left R X y) Y t).card:ℝ) ≤ (X.card:ℝ)^2*t := by
  let S := faults R X Y t
  have he (y : β) : faults R (left R X y) Y t =
      S.filter (fun p => (p.1,y) ∈ R ∧ (p.2,y) ∈ R) := by
    ext p; simp only [faults,S,left,mem_filter,mem_product]; tauto
  have hh : (∑ y ∈ Y, ((faults R (left R X y) Y t).card:ℝ)) =
      ∑ p ∈ S, ((common R Y p).card:ℝ) := by
    simp only [he,common,card_filter,Nat.cast_sum]
    rw [sum_comm]
  rw [hh]
  apply (sum_le_card_nsmul S _ t (fun p hp => le_of_lt (mem_filter.mp hp).2)).trans
  rw [nsmul_eq_mul]
  have hs : S.card ≤ X.card^2 := (card_filter_le ..).trans_eq (by rw [card_product,sq])
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) ht

theorem neighborhood (hm : 0 < M) (hk : 10 ≤ K)
    (hx : (X.card:ℝ) ≤ M*K) (hy : (Y.card:ℝ) ≤ M*K) (hr : R ⊆ X ×ˢ Y)
    (he : M^2/K ≤ R.card) :
    ∃ U ⊆ X, M/K^3 ≤ U.card ∧ ((faults R U Y (M/K^10)).card:ℝ) ≤ (U.card:ℝ)^2/100 := by
  have hk' : 0 < K := by linarith
  let t := M/K^10
  let d := M/K^3
  have hd : 0 < d := by unfold d; positivity
  have ht : 0 < t := by unfold t; positivity
  let U := left R X
  let E (y) : ℝ := (faults R (U y) Y t).card
  have hE (y) : 0 ≤ E y := Nat.cast_nonneg _
  have hh : ∑ y ∈ Y, (d + 100*E y/d) < ∑ y ∈ Y, ((U y).card:ℝ) := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,← mul_sum]
    apply lt_of_lt_of_le _ (he.trans_eq (left_sum hr).symm)
    calc
      _ ≤ M*K*d + 100*((M*K)^2*t)/d := by
        have hs : (∑ y ∈ Y, E y) ≤ (M*K)^2*t :=
          (fault_sum R X Y ht.le).trans (by gcongr)
        gcongr
      _ = M^2/K * (1/K+100/K^4) := by unfold d t; field_simp
      _ < M^2/K := by
        apply mul_lt_of_lt_one_right (by positivity)
        have hh₁ := div_le_div_of_nonneg_left zero_le_one (by norm_num) hk
        have hh₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 100)
          (by norm_num) (pow_le_pow_left₀ (by norm_num) hk 4)
        norm_num at hh₁ hh₂ ⊢
        linarith
  obtain ⟨y,hy',h⟩ := exists_lt_of_sum_lt hh
  have h₁ : d ≤ ((U y).card:ℝ) := le_trans
    (le_add_of_nonneg_right (by have := hE y; positivity)) h.le
  refine ⟨U y,filter_subset ..,h₁,?_⟩
  have h₂ : 100*E y/d ≤ ((U y).card:ℝ) := by linarith
  rw [le_div_iff₀ (by norm_num),mul_comm,sq]
  exact ((div_le_iff₀ hd).mp h₂).trans (mul_le_mul_of_nonneg_left h₁ (by positivity))

end BSG
end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Spatial
namespace BSG

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {X : Finset α} {Y : Finset β} {R : Finset (α × β)} {K M : ℝ}

def damaged (R : Finset (α × β)) (U : Finset α) (Y : Finset β) (t : ℝ) (x : α) :=
  U.filter fun z => bad R Y t (x,z)

theorem fault_rows (R : Finset (α × β)) (U : Finset α) (Y : Finset β) (t : ℝ) :
    ∑ x ∈ U, ((damaged R U Y t x).card:ℝ) = (faults R U Y t).card := by
  simp only [damaged,faults,card_filter,Nat.cast_sum,sum_product]

theorem core {t : ℝ} (hu : ((faults R X Y t).card:ℝ) ≤ (X.card:ℝ)^2/100)
    (hx : 0 < (X.card:ℝ)) :
    ∃ A ⊆ X, (X.card:ℝ)/2 ≤ A.card ∧ ∀ x ∈ A, ∀ y ∈ A,
      ∃ Z ⊆ X, (X.card:ℝ)/2 ≤ Z.card ∧
        ∀ z ∈ Z, t ≤ ((common R Y (x,z)).card:ℝ) ∧ t ≤ ((common R Y (y,z)).card:ℝ) := by
  let D := damaged R X Y t
  let A := X.filter fun x => ((D x).card:ℝ) ≤ (X.card:ℝ)/4
  have ha (x) (h : x ∈ A) : ((D x).card:ℝ) ≤ (X.card:ℝ)/4 := (mem_filter.mp h).2
  refine ⟨A,filter_subset ..,?_,?_⟩
  · have hd : ((X\A).card:ℝ)*(X.card/4:ℝ) ≤ (X.card:ℝ)^2/100 := by
      rw [← nsmul_eq_mul,← sum_const]
      apply le_trans _ ((fault_rows R X Y t).le.trans hu)
      refine le_trans (b:= ∑ x ∈ X\A, ((D x).card:ℝ)) (sum_le_sum fun x h =>
        le_of_not_ge fun he => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,he⟩)) ?_
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
    have hh : (X.card:ℝ) ≤ ((X\A).card:ℝ)+A.card :=
      by exact_mod_cast (card_le_card_sdiff_add_card (s:=X) (t:=A))
    apply le_of_mul_le_mul_left _ hx
    linarith [mul_le_mul_of_nonneg_left hh hx.le,sq_nonneg (X.card:ℝ)]
  intro x hx y hy
  let B := D x ∪ D y
  have hh : (X.card:ℝ) ≤ ((X\B).card:ℝ)+(D x).card+(D y).card := by
    rw [add_assoc]
    exact_mod_cast (card_le_card_sdiff_add_card (s:=X) (t:=B)).trans
      (Nat.add_le_add_left (card_union_le ..) _)
  refine ⟨X\B,sdiff_subset,by linarith [ha x hx,ha y hy],?_⟩
  intro z hz
  obtain ⟨hz,hb⟩ := mem_sdiff.mp hz
  exact ⟨le_of_not_gt fun h => hb (mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)),
    le_of_not_gt fun h => hb (mem_union_right _ (mem_filter.mpr ⟨hz,h⟩))⟩

end BSG
end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Spatial
namespace BSG

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {X : Finset α} {Y : Finset β} {R : Finset (α × β)} {K M : ℝ}

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {D A B : Finset G}

def report (x y : G) (p : (_ : G) × G × G) : (G × G) × G × G :=
  ((x-p.2.1,p.1-p.2.1),(p.1-p.2.2,y-p.2.2))

def balance (p : (G × G) × G × G) : G := p.1.1 - p.1.2 + (p.2.1 - p.2.2)

def four (D : Finset G) := (D ×ˢ D) ×ˢ D ×ˢ D

omit [DecidableEq G] in
theorem report_inj (x y : G) : Function.Injective (report x y) := by
  rintro ⟨z,a,b⟩ ⟨w,c,d⟩ h
  obtain ⟨e,f⟩ := Prod.mk.inj h
  obtain ⟨ha,hz⟩ := Prod.mk.inj e
  obtain ⟨_,hb⟩ := Prod.mk.inj f
  have ea : a = c := sub_right_inj.mp ha
  have eb : b = d := sub_right_inj.mp hb
  subst c d
  have ew : z = w := sub_left_inj.mp hz
  subst w; rfl

theorem walk_count {R : Finset (G × G)} {x y : G} {t : ℝ} (ht : 0 ≤ t)
    (hd : R.image deltaOf ⊆ D)
    (hc : ∀ z ∈ A, t ≤ ((common R B (x,z)).card:ℝ) ∧ t ≤ ((common R B (y,z)).card:ℝ)) :
    A.card*t^2 ≤ ((atKey (four D) balance (x-y)).card:ℝ) := by
  let S := A.sigma fun z => common R B (x,z) ×ˢ common R B (y,z)
  have hs : A.card*t^2 ≤ (S.card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const,show S = _ from rfl,card_sigma,Nat.cast_sum]
    refine sum_le_sum fun z hz => ?_
    rw [card_product,Nat.cast_mul,sq]
    exact mul_le_mul (hc z hz).1 (hc z hz).2 ht (Nat.cast_nonneg _)
  apply hs.trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (report x y) _ (report_inj x y).injOn
  rintro ⟨z,a,b⟩ hp
  have hh := mem_product.mp (mem_sigma.mp hp).2
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hh.1).2
  obtain ⟨h₃,h₄⟩ := (mem_filter.mp hh.2).2
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
    ⟨hd (mem_image_of_mem deltaOf h₁),hd (mem_image_of_mem deltaOf h₂)⟩,mem_product.mpr
    ⟨hd (mem_image_of_mem deltaOf h₄),hd (mem_image_of_mem deltaOf h₃)⟩⟩,?_⟩
  simp only [balance,report]
  abel

theorem extract {R : Finset (G × G)} (hm : 0 < M) (hk : 10 ≤ K)
    (ha : (A.card:ℝ) ≤ M*K) (hb : (B.card:ℝ) ≤ M*K) (hr : R ⊆ A ×ˢ B)
    (he : M^2/K ≤ R.card) (hd : ((R.image deltaOf).card:ℝ) ≤ M*K) :
    ∃ S ⊆ A, M/K^4 ≤ S.card ∧ ((S-S).card:ℝ) ≤ M*K^28 := by
  have hk' : 0 < K := by linarith
  obtain ⟨U,hu,hu',hc⟩ := neighborhood hm hk ha hb hr he
  obtain ⟨S,hs,h₁,h₂⟩ := core hc (lt_of_lt_of_le (by positivity) hu')
  have hh : M/K^4 ≤ (U.card:ℝ)/2 := by
    apply le_trans _ (div_le_div_of_nonneg_right hu' (by norm_num : (0:ℝ) ≤ 2))
    field_simp; linarith
  refine ⟨S,hs.trans hu,hh.trans h₁,?_⟩
  let D := R.image deltaOf
  have ht : (S-S).card*(M/K^4*(M/K^10)^2) ≤ ((four D).card:ℝ) := by
    apply count_popular (f:=balance)
    intro d h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp h
    obtain ⟨Z,_,hz,hz'⟩ := h₂ x hx y hy
    exact (mul_le_mul_of_nonneg_right (hh.trans hz) (sq_nonneg _)).trans
      (walk_count (by positivity) Subset.rfl hz')
  apply le_of_mul_le_mul_right _ (show 0 < M/K^4*(M/K^10)^2 by positivity)
  apply ht.trans
  simp only [four,card_product,Nat.cast_mul]
  calc
    _ ≤ M*K*(M*K)*(M*K*(M*K)) := by unfold D; gcongr
    _ = _ := by field_simp

end BSG
end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

def Lump (F m : ℝ) (X : Finset Label) :=
  m/F^20000 ≤ X.card ∧ ((X-X).card:ℝ) ≤ m*F^140000

theorem Cluster.lump (ht : Cluster P n Z F m) (q : Quota n b F) (hz : F^400 ≤ Z)
    (hf : Few P n b) (hs : Dense P n b 16) :
    ∃ X ⊆ labels P (Z^100)⁻¹, Lump F m X := by
  have hm := one_pos.trans_le ht.min
  have hh : 1 ≤ F := by linarith [ht.wide]
  have hk : 10 ≤ F^5000 := (show 10 ≤ F by linarith [ht.wide]).trans
    (le_self_pow₀ hh (by decide))
  have hl := ht.label_cap.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hh (by decide : 48 ≤ 5000)) hm.le)
  obtain ⟨R,hr,he,h⟩ := ht.diff_graph q hz hf hs
  obtain ⟨S,hs,ha,hd⟩ := BSG.extract hm hk hl hl hr he
    (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by decide)) hm.le))
  rw [← pow_mul] at ha hd
  exact ⟨S,hs,ha,hd⟩

def Pieces (P : Finset ℂ) (v F m : ℝ) (I : Finset (Finset Label)) :=
  (∀ X ∈ I, X ⊆ labels P v ∧ Lump F m X) ∧ Set.PairwiseDisjoint (I : Set (Finset Label)) id

theorem maximal_pieces (P : Finset ℂ) (v F m : ℝ) :
    ∃ I, Pieces P v F m I ∧ ∀ J, Pieces P v F m J → J.card ≤ I.card := by
  let T := ((labels P v).powerset.powerset).filter (Pieces P v F m)
  have hn : T.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨by simp,?_⟩⟩
    simp [Pieces]
  obtain ⟨I,hI,h⟩ := exists_max_image T Finset.card hn
  exact ⟨I,(mem_filter.mp hI).2,fun J hJ =>
    h J (mem_filter.mpr ⟨mem_powerset.mpr fun _ hx =>
      mem_powerset.mpr (hJ.1 _ hx).1,hJ⟩)⟩

theorem Pieces.small (h : Pieces P (Z^100)⁻¹ F m I) (ht : Cluster P n Z F m) :
    (I.card:ℝ) ≤ F^20048 := by
  have hm := one_pos.trans_le ht.min
  have hf := ht.Fpos
  have hs : I.biUnion id ⊆ labels P (Z^100)⁻¹ := by
    intro a ha
    obtain ⟨X,hx,ha⟩ := mem_biUnion.mp ha
    exact (h.1 X hx).1 ha
  have he := (Nat.cast_le.mpr (card_le_card hs)).trans ht.label_cap
  rw [card_biUnion h.2,Nat.cast_sum] at he
  have hb := (sum_le_sum fun _ hx => (h.1 _ hx).2.1).trans he
  rw [sum_const,nsmul_eq_mul] at hb
  apply le_of_mul_le_mul_right _ (show 0 < m/F^20000 by positivity)
  exact hb.trans_eq (by field_simp)

theorem Pieces.insert (h : Pieces P v F m I) (hx : X ⊆ labels P v)
    (hl : Lump F m X) (hd : Disjoint X (I.biUnion id)) : Pieces P v F m (insert X I) := by
  constructor
  · intro Y hy
    rcases mem_insert.mp hy with rfl|h'
    · exact ⟨hx,hl⟩
    exact h.1 _ h'
  rw [coe_insert,Set.pairwiseDisjoint_insert]
  exact ⟨h.2,fun Y hy _ => disjoint_left.mpr fun _ hx' hy' =>
    disjoint_left.mp hd hx' (mem_biUnion.mpr ⟨Y,hy,hy'⟩)⟩

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

structure Covered (P : Finset ℂ) (n b : ℕ) (Z F m : ℝ) (I : Finset (Finset Label)) : Prop where
  cluster : Cluster P n Z F m
  few : Few P n b
  dense : Dense P n b 16
  cover : labels P (Z^100)⁻¹ ⊆ I.biUnion id
  lumps : ∀ X ∈ I, Lump F m X ∧ (X.card:ℝ) ≤ m*F^48
  number : (I.card:ℝ) ≤ F^20048

theorem Cluster.cover (ht : Cluster P n Z F m) (q : Quota n b F) (hz : F^400 ≤ Z)
    (hf : Few P n b) (hs : Dense P n b 64) :
    ∃ E ⊆ P, ∃ I, Covered E n b Z F m I := by
  let v := (Z^100)⁻¹
  obtain ⟨I,hI,hi⟩ := maximal_pieces P v F m
  let D := I.biUnion id
  let T := P.filter fun x => label v x ∉ D
  let E := P.filter fun x => label v x ∈ D
  have hT : Whole v T P := by
    convert Whole.choose P v (· ∉ D) using 1
    ext; simp [T]
  have he : Whole v E P := by
    convert Whole.choose P v (· ∈ D) using 1
    ext; simp [E]
  have hh : ¬Dense T n b 16 := by
    intro h
    obtain ⟨X,hx,hl⟩ := (ht.subset hT).lump q hz (hf.sub hT.sub) h
    have hd : Disjoint X D := by
      apply disjoint_left.mpr
      intro a ha had
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hx ha)
      exact (mem_filter.mp hx).2 had
    have h₀ : X ∉ I := by
      intro hx'
      have hm := one_pos.trans_le ht.min
      have hf := ht.Fpos
      have hp : 0 < (X.card:ℝ) := lt_of_lt_of_le (by positivity) hl.1
      obtain ⟨a,ha⟩ := card_pos.mp (Nat.cast_pos.mp hp)
      exact disjoint_left.mp hd ha (mem_biUnion.mpr ⟨X,hx',ha⟩)
    have h₁ := hi _ (hI.insert (hx.trans (image_mono _ hT.sub)) hl hd)
    rw [card_insert_of_notMem h₀] at h₁
    omega
  refine ⟨E,he.sub,I,ht.subset he,hf.sub he.sub,?_,?_,?_,hI.small ht⟩
  · have hc : (E.card:ℝ)+(T.card:ℝ) = P.card := by
      exact_mod_cast card_filter_add_card_filter_not (s:=P) (fun x => label v x ∈ D)
    unfold Dense at hh hs ⊢
    push Not at hh
    have he' : (T.card:ℝ) ≤ E.card := by
      by_contra! hn
      have hw : (P.card:ℝ) ≤ 2*T.card := by linarith
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) q.pos.le]
    have hw : (P.card:ℝ) ≤ 2*E.card := by linarith
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) q.pos.le]
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hx).2
  · exact fun X hx => ⟨(hI.1 X hx).2,(Nat.cast_le.mpr (card_le_card
      (hI.1 X hx).1)).trans ht.label_cap⟩

theorem Traffic.cover (ht : Traffic P n Z F) (q : Quota n b F) (hz : F^400 ≤ Z)
    (hf : Few P n b) (hs : Dense P n b 256) :
    ∃ E ⊆ P, ∃ m I, Covered E n b Z F m I := by
  obtain ⟨m,E,hE,he,hd⟩ := ht.get_cluster hf q hz hs
  obtain ⟨A,ha,I,hI⟩ := he.cover q hz (hf.sub hE) hd
  exact ⟨A,ha.trans hE,m,I,hI⟩

end Erdos89.Spatial

end
