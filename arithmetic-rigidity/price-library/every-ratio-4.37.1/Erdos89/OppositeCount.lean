module

public import Erdos89.PlaneCount

@[expose] public section

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

namespace Mesh

variable {Q : ℕ}

abbrev Tick (Q : ℕ) := Fin 3 × Fin (20*Q+1)
abbrev Code (Q : ℕ) := Tick Q → Bool

def bar (j : Tick Q) : Poly := X j.1 - C ((j.2.val:ℝ)/Q - 10)
def grid (Q : ℕ) : Poly := ∏ j : Tick Q, bar j

theorem degree (Q : ℕ) : (grid Q).totalDegree ≤ 63*Q+3 := by
  apply (totalDegree_finsetProd ..).trans
  calc
    _ ≤ ∑ _ : Tick Q, (1:ℕ) := by
      apply sum_le_sum
      intro i _
      exact (totalDegree_sub ..).trans (by rw [totalDegree_X,totalDegree_C]; decide)
    _ ≤ _ := by simp [Tick]; omega

theorem nz (Q : ℕ) : grid Q ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j _ h
  have h := congrArg totalDegree (sub_eq_zero.mp h)
  simp only [totalDegree_X,totalDegree_C,one_ne_zero] at h

def box (c : Code Q) : Set V := ⋂ i : Tick Q,
  if c i then {x | 0 < eval x (bar i)} else {x | eval x (bar i) < 0}

theorem op (c : Code Q) : IsOpen (box c) := by
  apply isOpen_iInter_of_finite
  intro i
  split
  · exact isOpen_lt continuous_const (bar i).continuous_eval
  · exact isOpen_lt (bar i).continuous_eval continuous_const

theorem side {c : Code Q} {x : V} (hx : x ∈ box c) (i : Tick Q) :
    (c i = true ↔ 0 < eval x (bar i)) ∧ (c i = false ↔ eval x (bar i) < 0) := by
  have e := Set.mem_iInter.mp hx i
  cases h : c i
  · have h' : eval x (bar i) < 0 := by simpa [h] using e
    simp [h',not_lt_of_ge h'.le]
  · have h' : 0 < eval x (bar i) := by simpa [h] using e
    simp [h',not_lt_of_ge h'.le]

theorem dis (a b : Code Q) (h : a ≠ b) : Disjoint (box a) (box b) := by
  refine Set.disjoint_left.mpr fun x ha hb => h ?_
  funext i
  simpa using ((side ha i).1.trans (side hb i).1.symm)

theorem cover (x : V) : eval x (grid Q) ≠ 0 ↔ ∃ c : Code Q, x ∈ box c := by
  unfold grid
  rw [map_prod,prod_ne_zero_iff]
  constructor
  · intro h
    refine ⟨fun i => decide (0 < eval x (bar i)), Set.mem_iInter.mpr fun i => ?_⟩
    rcases lt_or_gt_of_ne (h i (mem_univ i)) with h'|h'
    · simp [not_lt_of_ge h'.le,h']
    · simp [h']
  · rintro ⟨c,hc⟩ i _
    cases h : c i
    · exact ((side hc i).2.mp h).ne
    · exact ((side hc i).1.mp h).ne'

theorem width {x y : V} {c : Code Q} (hq : 0 < Q) (hx : x ∈ box c) (hy : y ∈ box c)
    (hb : ‖x‖ ≤ 10) (i : Fin 3) : x i - y i ≤ 1/(Q:ℝ) := by
  have hq' : (0:ℝ) < Q := by exact_mod_cast hq
  have hm := abs_le.mp (show |x i| ≤ 10 from (norm_le_pi_norm x i).trans hb)
  let k := ⌊(x i+10)*Q⌋₊
  have ht : (k:ℝ) ≤ (x i+10)*Q := Nat.floor_le (mul_nonneg (by linarith) hq'.le)
  have hs : (x i+10)*Q < k+1 := Nat.lt_floor_add_one _
  have hk : k ≤ 20*Q := by
    have : (k:ℝ) ≤ 20*Q := ht.trans (by nlinarith)
    exact_mod_cast this
  let j : Tick Q := (i,⟨k,by omega⟩)
  have he : 0 ≤ eval x (bar j) := by
    rw [bar,map_sub,eval_X,eval_C]
    exact sub_nonneg.mpr (sub_le_iff_le_add.mpr ((div_le_iff₀ hq').mpr ht))
  have hp : c j = true := Bool.eq_true_of_not_eq_false fun h =>
    he.not_gt ((side hx j).2.mp h)
  have hu := (side hy j).1.mp hp
  rw [bar,map_sub,eval_X,eval_C] at hu
  change 0 < y i - ((k:ℝ)/Q-10) at hu
  have hw := (div_lt_iff₀ hq').mp (show (k:ℝ)/Q < y i+10 by linarith)
  rw [le_div_iff₀ hq']
  linarith

end Mesh

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}

namespace Flags

variable {F : Flags α γ} {P : Poly} {g : Gate P}

structure Fine (F : Flags α γ) (S : Finset α) (L : Finset Ray) (d : ℕ) where
  wall : Poly
  nz : wall ≠ 0
  deg : wall.totalDegree ≤ 67*d
  j : ℕ
  cell : Fin j × Mesh.Code d → Finset α
  rays : Fin j × Mesh.Code d → Finset Ray
  cover : S.card ≤ (S.filter (fun r => eval (F.x r) wall = 0)).card +
    ∑ i, (cell i).card
  sub (i : Fin j × Mesh.Code d) : cell i ⊆ S
  cap (i : Fin j × Mesh.Code d) : (cell i).card*d^3 ≤ 60^3*S.card
  hit (i : Fin j × Mesh.Code d) : ∀ r ∈ cell i, ∀ l ∈ L, l.On (F.x r) → l ∈ rays i
  meet (i : Fin j × Mesh.Code d) : rays i ⊆ L
  separate {i k : Fin j × Mesh.Code d} {r s : α} : r ∈ cell i → s ∈ cell k → F.x r = F.x s → i = k
  load : ∑ i, (rays i).card ≤ L.card*(68*d)
  near {i : Fin j × Mesh.Code d} {r s : α} : r ∈ cell i → s ∈ cell i →
    ‖F.x r‖ ≤ 10 → ‖F.x s‖ ≤ 10 → ‖F.x r - F.x s‖ ≤ 1/(d:ℝ)

theorem fine_exists (F : Flags α γ) (S : Finset α) (L : Finset Ray)
    {d : ℕ} (hd : 0 < d) : Nonempty (Fine F S L d) := by
  obtain ⟨j,A,hA,ha,_,hh,V',hv,hv',hc',hb⟩ := Weighted.budget F.x S d hd
  let P := A * Mesh.grid d
  have hP : P ≠ 0 := mul_ne_zero hA (Mesh.nz _)
  have he : P.totalDegree ≤ 67*d :=
    (totalDegree_mul ..).trans (by have := Mesh.degree d; omega)
  let U (i : Fin (2^j) × Mesh.Code d) := V' i.1 ∩ Mesh.box i.2
  have ho (i) : IsOpen (U i) := (hv i.1).inter (Mesh.op _)
  have hx (i k) (h : i ≠ k) : Disjoint (U i) (U k) := by
    by_cases h' : i.1 = k.1
    · exact (Mesh.dis _ _ (fun e => h (Prod.ext h' e))).mono
        Set.inter_subset_right Set.inter_subset_right
    · exact (hv' _ _ h').mono Set.inter_subset_left Set.inter_subset_left
  have hc (x) : eval x P ≠ 0 ↔ ∃ i, x ∈ U i := by
    simp only [P,map_mul,mul_ne_zero_iff,hc',Mesh.cover,Prod.exists,U,Set.mem_inter_iff]
    aesop
  let W (i : Fin (2^j) × Mesh.Code d) := S.filter fun r => F.x r ∈ U i
  let M (i : Fin (2^j) × Mesh.Code d) := L.filter fun l => ∃ t, l.atT t ∈ U i
  refine ⟨P,hP,he,2^j,W,M,?_,fun _ => filter_subset ..,?_,?_,fun _ => filter_subset ..,?_,?_,?_⟩
  · have h : S ⊆ (S.filter (fun r => eval (F.x r) P = 0)) ∪ univ.biUnion W := by
      intro r hr
      by_cases h : eval (F.x r) P = 0
      · exact mem_union_left _ (mem_filter.mpr ⟨hr,h⟩)
      obtain ⟨i,hi⟩ := (hc _).mp h
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hr,hi⟩⟩)
    exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  · intro i
    calc
      _ ≤ (W i).card*(60^3*2^j) := Nat.mul_le_mul_left _ hh
      _ = 60^3*(2^j*(W i).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (card_le_card
        (show W i ⊆ S.filter (fun r => F.x r ∈ V' i.1) from
          fun r hr => mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.1⟩))).trans (hb i.1))
  · intro i r hr l hl h
    exact mem_filter.mpr ⟨hl,F.x r 0,by rw [h]; exact (mem_filter.mp hr).2⟩
  · intro i k r s hr hs e
    by_contra h
    exact Set.disjoint_left.mp (hx i k h) (mem_filter.mp hr).2
      (show F.x r ∈ U k by rw [e]; exact (mem_filter.mp hs).2)
  · exact (OMA.total_line_region_count L U ho hx P hc Ray.b Ray.v).trans
      (Nat.mul_le_mul_left _ (by omega))
  · intro i r s hr hs h₁ h₂
    have hu := (mem_filter.mp hr).2.2
    have hw := (mem_filter.mp hs).2.2
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
    exact ⟨by linarith [Mesh.width hd hw hu h₂ k],Mesh.width hd hu hw h₁ k⟩

variable {d : ℕ} (c : Fine F S L d)

theorem Fine.valid (h : F.Valid S L B) (i : Fin c.j × Mesh.Code d) : F.Valid (c.cell i) (c.rays i) B :=
  h.restrict (c.sub i) (fun r hr =>
    c.hit i r hr _ (h.left _ (c.sub i hr)) (h.hit _ (c.sub i hr)))
    fun r hr => c.hit i r hr _ (h.right _ (c.sub i hr)) (h.hit' _ (c.sub i hr))

end Flags

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}

namespace Flags

variable {F : Flags α γ} {P : Poly} {g : Gate P}

def lines (F : Flags α γ) (T : Finset α) : Finset Ray := T.image F.a ∪ T.image F.b

variable {d C U k : ℕ} {G : Flags α δ}

structure Opposed (F : Flags α γ) (G : Flags α δ) (S : Finset α) (L : Finset Ray)
    (B d k U : ℕ) : Prop where
  front : F.Valid S L B
  back : G.Valid S (G.lines S) B
  turn : ∃ φ : Ray → Ray, ∀ r ∈ S, φ (F.a r) = G.a r ∧ φ (F.b r) = G.b r
  key : ∀ r ∈ S, ∀ s ∈ S, G.key r = G.key s → F.x r = F.x s
  bounded : ∀ r ∈ S, ‖F.x r‖ ≤ 10
  size : AtMost S F.first k
  size' : AtMost S F.second k
  size'' : AtMost S G.rent k
  strip : ∀ T ⊆ S, (∀ r ∈ T, ∀ s ∈ T, ‖F.x r - F.x s‖ ≤ 1/(d:ℝ)) →
    ∀ r ∈ T, (family (G.lines T) (G.x r)).card ≤ U

variable (H : Opposed F G S L B d k U) (c : Fine F S L d)
include H

theorem Opposed.small (i : Fin c.j × Mesh.Code d) :
    (G.lines (c.cell i)).card ≤ (c.rays i).card := by
  obtain ⟨φ,hφ⟩ := H.turn
  apply le_trans _ (card_image_le (s := c.rays i) (f := φ))
  apply card_le_card
  intro y hy
  have sub := c.sub i
  have a := c.valid H.front i
  rcases mem_union.mp hy with h|h
  · obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,a.left _ hr,(hφ r (sub hr)).1⟩
  · obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,a.right _ hr,(hφ r (sub hr)).2⟩

theorem Opposed.cost :
    ∑ i, ((c.cell i).image G.rent).card ≤ (S.image G.rent).card := by
  have hp : (↑(univ : Finset (Fin c.j × Mesh.Code d)) : Set (Fin c.j × Mesh.Code d)).PairwiseDisjoint
      (fun i => (c.cell i).image G.rent) := by
    intro i _ j _ h
    apply disjoint_left.mpr
    intro y hi hj
    obtain ⟨r,hr,he⟩ := mem_image.mp hi
    obtain ⟨s,hs,hf⟩ := mem_image.mp hj
    exact h (c.separate hr hs (H.key _ (c.sub _ hr) _ (c.sub _ hs)
      (congrArg Prod.fst (he.trans hf.symm))))
  rw [← card_biUnion hp]
  apply card_le_card
  intro y hy
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
  exact image_mono G.rent (c.sub i) hi

theorem Opposed.light (st : ST C) (hu : U ≤ R) (hk : k ≤ R)
    (i : Fin c.j × Mesh.Code d) (hm : (c.rays i).card ≤ R^2) :
    (c.cell i).card ≤ (Nat.log 2 U+1) *
      ((50000000*C+400)*R*(c.rays i).card + 2*B*((c.cell i).image G.rent).card) := by
  have ht := c.sub i
  have ha := H.back.restrict (M := G.lines (c.cell i)) ht
    (fun r hr => mem_union_left _ (mem_image_of_mem _ hr))
    (fun r hr => mem_union_right _ (mem_image_of_mem _ hr))
  have hv := H.strip _ ht (fun r hr s hs =>
    c.near hr hs (H.bounded r (ht hr)) (H.bounded s (ht hs)))
  have hc : AtMost (c.cell i) G.rent R :=
    fun T hT e => (H.size'' T (hT.trans ht) e).trans hk
  apply (ha.dyadic st hv hu ((H.small c i).trans hm) hc).trans
  have := H.small c i
  gcongr

end Flags

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}

namespace Flags

variable {F : Flags α γ} {P : Poly} {g : Gate P}

variable {d C U k : ℕ} {G : Flags α δ}

theorem heavy_cells {n d R : ℕ} {v m : β → ℕ} (I : Finset β)
    (hd : 0 < d) (hR : 10000*n ≤ R*d)
    (h : ∀ i ∈ I, v i*d^3 ≤ 60^3*b)
    (h' : ∀ i ∈ I, R^2 < m i)
    (hm : ∑ i ∈ I, m i ≤ n^2*(68*d)) : 2 * ∑ i ∈ I, v i ≤ b := by
  by_cases hn : n = 0
  · have hi : I = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro i hi
      have hmi := (h' i hi).trans_le ((single_le_sum (f := m)
        (fun _ _ => Nat.zero_le _) hi).trans hm)
      rw [hn] at hmi
      simp at hmi)
    simp [hi]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d^3*n^2 by positivity)
  calc
    _ = 2*(∑ i ∈ I, v i*d^3)*n^2 := by rw [← sum_mul]; ring
    _ ≤ 2*(∑ _i ∈ I, 60^3*b)*n^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (sum_le_sum h))
    _ = (60^3*2)*b*I.card*n^2 := by rw [sum_const,smul_eq_mul]; ring
    _ ≤ _ := by
      have hu : I.card*R^2 ≤ n^2*(68*d) := by
        rw [← smul_eq_mul,← sum_const]
        exact (sum_le_sum fun i hi => (h' i hi).le).trans hm
      have hI : I.card*(60^3*2) ≤ d^3 := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < n^2 by positivity)
        apply Nat.le_of_mul_le_mul_right _ (show 0 < 68 by decide)
        calc
          _ ≤ I.card*(10000*n)^2 := by
            nlinarith [show 0 ≤ I.card*n^2 by omega]
          _ ≤ I.card*(R*d)^2 := by gcongr
          _ = I.card*R^2*d^2 := by ring
          _ ≤ n^2*(68*d)*d^2 := by gcongr
          _ = _ := by ring
      convert Nat.mul_le_mul_right (n^2) (Nat.mul_le_mul_left b hI) using 1 <;> ring

end Flags

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}

namespace Flags

variable {F : Flags α γ} {P : Poly} {g : Gate P}

variable {d C U k : ℕ} {G : Flags α δ}

theorem Opposed.calc_sum (H : Opposed F G S L B d k U) (c : Fine F S L d)
    (st : ST C) (hd : 0 < d) (hR : 10000*n ≤ R*d) (hu : U ≤ R)
    (hk : k ≤ R) (hl : L.card ≤ n^2) :
    S.card ≤ 2*(S.filter (fun r => eval (F.x r) c.wall = 0)).card +
    2*(Nat.log 2 U+1) *
      ((50000000*C+400)*R*(L.card*(68*d)) + 2*B*(S.image G.rent).card) := by
  let I := (univ : Finset (Fin c.j × Mesh.Code d)).filter fun i => R^2 < (c.rays i).card
  let J := (univ : Finset (Fin c.j × Mesh.Code d)).filter fun i => ¬ R^2 < (c.rays i).card
  have ha : 2*(∑ i ∈ I, (c.cell i).card) ≤ S.card := heavy_cells
    (v := fun i => (c.cell i).card) (m := fun i => (c.rays i).card)
    I hd hR (fun _ _ => c.cap _) (fun _ hi => (mem_filter.mp hi).2)
    ((sum_le_sum_of_subset (filter_subset ..)).trans
      (c.load.trans (Nat.mul_le_mul_right _ hl)))
  have hb : (∑ i ∈ J, (c.cell i).card) ≤ (Nat.log 2 U+1) *
      ((50000000*C+400)*R*(L.card*(68*d)) + 2*B*(S.image G.rent).card) := by
    calc
      _ ≤ ∑ i ∈ J, (Nat.log 2 U+1) * ((50000000*C+400)*R*(c.rays i).card +
          2*B*((c.cell i).image G.rent).card) :=
        sum_le_sum fun i hi => H.light c st hu hk i (le_of_not_gt (mem_filter.mp hi).2)
      _ ≤ _ := by
        rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _
          ((sum_le_sum_of_subset (filter_subset ..)).trans c.load))
            (Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (filter_subset ..)).trans (H.cost c))))
  have he : (∑ i ∈ I, (c.cell i).card) + ∑ i ∈ J, (c.cell i).card =
      ∑ i, (c.cell i).card := sum_filter_add_sum_filter_not ..
  have hv := c.cover
  rw [mul_assoc 2 (Nat.log 2 U + 1)]
  omega

end Flags

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}

namespace Flags

variable {F : Flags α γ} {P : Poly} {g : Gate P}

variable {d C U k : ℕ} {G : Flags α δ}

/-- The logarithmic cost depends on the width-restricted *dual* occupancy.
All incidences here refer to the indexed comparisons. -/
theorem Opposed.count {A : ℕ} (H : Opposed F G S L B d k U) (st : ST C)
    (hd : 0 < d) (hk : k*d ≤ n) (hu : U ≤ k) (hl : L.card ≤ n^2)
    (hi : (S.image F.first).card ≤ A*n^3) (hj : (S.image G.rent).card ≤ A*n^3) :
    S.card ≤ (6000 + (50000000*C+400)*3000000 + 6*A)*(B+1)*(Nat.log 2 U+1)*n^3 := by
  by_cases he : S = ∅
  · simp [he]
  have hk' : 0 < k := by
    obtain ⟨r,hr⟩ := nonempty_iff_ne_empty.mpr he
    have h := H.size {r} (singleton_subset_iff.mpr hr) (by simp)
    simp at h
    omega
  have hn : d ≤ n := (Nat.le_mul_of_pos_left d hk').trans hk
  let M := 10000*n/d + 1
  have hu' : 10000*n ≤ M*d :=
    (Nat.lt_mul_div_succ _ hd).le.trans_eq (mul_comm ..)
  have hv : M*d ≤ 11000*n := by
    dsimp [M]
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (10000*n) d
    omega
  have hkM : k ≤ M := Nat.le_of_mul_le_mul_right (hk.trans (by omega)) hd
  obtain ⟨c⟩ := fine_exists F S L hd
  have hw := H.front.wall c.nz H.size H.size'
    (fun _ _ ht h => H.front.primal ht h)
  have hx : 2*k*((19*c.wall.totalDegree+1)*L.card) ≤ 3000*n^3 := by
    calc
      _ ≤ 2*k*((19*(67*d)+1*d)*n^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.add_le_add
          (Nat.mul_le_mul_left _ c.deg) (by omega)) hl)
      _ = 2548*(k*d)*n^2 := by ring
      _ ≤ 3000*n*n^2 := by gcongr; norm_num
      _ = _ := by ring
  have hy : M*(L.card*(68*d)) ≤ 750000*n^3 := by
    calc
      _ = 68*(M*d)*L.card := by ring
      _ ≤ 68*(11000*n)*n^2 := by gcongr
      _ ≤ _ := by ring_nf; omega
  apply (H.calc_sum c st hd hu' (hu.trans hkM) hkM hl).trans
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ (hw.trans (Nat.add_le_add hx
    (Nat.mul_le_mul_left B hi)))) (Nat.mul_le_mul_left _ (Nat.add_le_add
      (show (50000000*C+400)*M*(L.card*(68*d)) ≤ (50000000*C+400)*(750000*n^3) from
        (mul_assoc ..).le.trans (Nat.mul_le_mul_left _ hy))
      (Nat.mul_le_mul_left (2*B) hj)))).trans
  ring_nf
  omega

end Flags

end Erdos89.Wall

end
