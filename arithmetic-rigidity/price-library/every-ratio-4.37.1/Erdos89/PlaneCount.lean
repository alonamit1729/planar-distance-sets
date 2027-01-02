module

public import Erdos89.WallBudget

@[expose] public section

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

/-! Adapted from the OMA bisection proof in External/GuthKatz.lean
(Apache-2.0, source revision and contributors there). Use indexed samples:
several comparisons may give the same motion point. -/

namespace Weighted

open OMA (OddZero)
variable {τ : Type*}

/-- Positive precisely when a strict majority of the sample has positive
value. The products keep the test continuous even at ties. -/
private noncomputable def majority {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  ∑ u ∈ s.powerset.filter (fun u ↦ s.card < 2*u.card), ∏ a ∈ u, max (f a) 0

private theorem majority_pos {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 < majority s f ↔ s.card < 2*(s.filter fun a ↦ 0 < f a).card := by
  classical
  unfold majority
  rw [sum_pos_iff_of_nonneg (fun _ _ ↦ prod_nonneg fun _ _ ↦ le_max_right _ _)]
  constructor
  · rintro ⟨u,hu,hp⟩
    obtain ⟨hus,hm⟩ := mem_filter.mp hu
    apply lt_of_lt_of_le hm
    gcongr
    intro a ha
    refine mem_filter.mpr ⟨mem_powerset.mp hus ha,?_⟩
    by_contra! h
    have hz := prod_eq_zero (f := fun x ↦ max (f x) 0) ha (max_eq_right h)
    linarith
  · intro h
    refine ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),h⟩,?_⟩
    exact prod_pos fun a ha ↦ (mem_filter.mp ha).2.trans_le (le_max_left _ _)

private theorem bisected_of_equal {α : Type*} (s : Finset α) (f : α → ℝ)
    (h : majority s f = majority s (fun a ↦ -f a)) :
    2*(s.filter fun a ↦ 0 < f a).card ≤ s.card ∧
    2*(s.filter fun a ↦ f a < 0).card ≤ s.card := by
  classical
  have dis : Disjoint (s.filter fun a ↦ 0 < f a) (s.filter fun a ↦ f a < 0) := by
    refine disjoint_left.mpr fun a ha hb ↦ ?_
    exact (mem_filter.mp ha).2.not_gt (mem_filter.mp hb).2
  have total := card_le_card (union_subset (filter_subset (0 < f ·) s) (filter_subset (f · < 0) s))
  rw [card_union_of_disjoint dis] at total
  have iff' := (majority_pos s f).symm.trans ((show 0 < majority s f ↔
      0 < majority s (fun a ↦ -f a) by rw [h]).trans (majority_pos s _))
  simp only [neg_pos] at iff'
  omega

/-- Simultaneously bisect m finite sets with a nonzero polynomial from any
m+1 independent polynomials. No perturbation or limiting measure is needed. -/
theorem polynomial_bisection_of_odd_zero {m r : ℕ} (θ : τ → Fin r → ℝ) (bu : OddZero m)
    (S : Fin m → Finset τ) (b : Fin (m+1) → MvPolynomial (Fin r) ℝ)
    (ind : LinearIndependent ℝ b) :
    ∃ v : Fin (m+1) → ℝ, let P := ∑ i, v i • b i
      P ≠ 0 ∧ ∀ j, 2*((S j).filter fun x ↦ 0 < eval (θ x) P).card ≤ (S j).card ∧
        2*((S j).filter fun x ↦ eval (θ x) P < 0).card ≤ (S j).card := by
  classical
  let w (v : Fin (m+1) → ℝ) (x : τ) := ∑ i, v i * eval (θ x) (b i)
  let F (v : Fin (m+1) → ℝ) (j : Fin m) := majority (S j) (w v) - majority (S j) (w (-v))
  have cont : Continuous F := by
    apply continuous_pi
    intro j
    dsimp [F, majority, w]
    fun_prop
  have odd : ∀ v, F (-v) = -F v := by intro v; ext j; simp [F]
  obtain ⟨v,hv,hzero⟩ := bu F cont odd
  refine ⟨v,?_,?_⟩
  · intro h
    apply hv
    ext i
    exact (linearIndependent_iff'.mp ind univ v h i (mem_univ i))
  · intro j
    have h := congrFun hzero j
    change majority (S j) (w v) - majority (S j) (w (-v)) = 0 at h
    have neg : w (-v) = fun a ↦ -(w v a) := by funext a; simp [w, ← sum_neg_distrib]
    rw [neg] at h
    simpa [w] using bisected_of_equal (S j) (w v) (sub_eq_zero.mp h)

abbrev Coord := Fin 3 → ℝ
abbrev Poly₃ := MvPolynomial (Fin 3) ℝ

/-- Use monomials whose three exponents are each at most d. -/
theorem polynomial_ham_sandwich {m d r : ℕ} (θ : τ → Fin r → ℝ) (bu : OddZero m) (hm : m < (d+1)^r)
    (S : Fin m → Finset τ) :
    ∃ P : MvPolynomial (Fin r) ℝ, P ≠ 0 ∧ P.totalDegree ≤ r*d ∧ ∀ j,
      2*((S j).filter fun x ↦ 0 < eval (θ x) P).card ≤ (S j).card ∧
      2*((S j).filter fun x ↦ eval (θ x) P < 0).card ≤ (S j).card := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin (m+1) ↪ (Fin r → Fin (d+1))) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  let f (i : Fin (m+1)) : Fin r →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun j ↦ (e i j).val)
  have hf : Function.Injective f := by
    intro i j h
    apply e.injective
    funext k
    exact Fin.ext (congrArg (fun s : Fin r →₀ ℕ ↦ s k) h)
  let b := (basisMonomials (Fin r) ℝ) ∘ f
  have ind : LinearIndependent ℝ b := (basisMonomials _ _).linearIndependent.comp f hf
  obtain ⟨v,hP,hb⟩ := polynomial_bisection_of_odd_zero θ bu S b ind
  refine ⟨_,hP,totalDegree_finsetSum_le ?_,hb⟩
  intro i _
  apply (totalDegree_smul_le ..).trans
  change ((basisMonomials (Fin r) ℝ) (f i)).totalDegree ≤ _
  rw [coe_basisMonomials, totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (by simp)]
  calc
    _ ≤ ∑ _ : Fin r, d := sum_le_sum fun j _ ↦ Nat.le_of_lt_succ (e i j).isLt
    _ = _ := by simp

/-- A j-stage partition: at most 2^j disjoint open sign regions cover the
complement of the zero set. A region may have several connected components. -/
def SignPartition {r : ℕ} (θ : τ → Fin r → ℝ) (S : Finset τ) (j : ℕ) (P : MvPolynomial (Fin r) ℝ) : Prop :=
  ∃ U : Fin (2^j) → Set (Fin r → ℝ), (∀ i, IsOpen (U i)) ∧
    (∀ i k, i ≠ k → Disjoint (U i) (U k)) ∧
    (∀ x, eval x P ≠ 0 ↔ ∃ i, x ∈ U i) ∧
    ∀ i, 2^j * (S.filter fun x ↦ θ x ∈ U i).card ≤ S.card

private def partitionDegree : ℕ → ℕ
  | 0 => 0
  | j+1 => partitionDegree j + 3 * 2^(j/3+1)

private theorem partition_degree_bound (j : ℕ) :
    partitionDegree j + 18 = 6 * (3+j%3) * 2^(j/3) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [partitionDegree, pow_succ]
    by_cases hr : j%3 = 2
    · rw [show (j+1)%3 = 0 by omega, show (j+1)/3 = j/3+1 by omega, pow_succ]
      rw [hr] at ih
      omega
    · rw [show (j+1)%3 = j%3+1 by omega, show (j+1)/3 = j/3 by omega]
      linarith only [ih]

private theorem partition_step_dim {r d : ℕ} {θ : τ → Fin r → ℝ} {S : Finset τ} {j : ℕ}
    {P : MvPolynomial (Fin r) ℝ}
    (part : SignPartition θ S j P) (bu : OddZero (2^j)) (hm : 2^j < (d+1)^r) :
    ∃ Q : MvPolynomial (Fin r) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ r*d ∧ SignPartition θ S (j+1) (P*Q) := by
  classical
  obtain ⟨U,ho,hd,hcov,hs⟩ := part
  let T (i : Fin (2^j)) := S.filter (fun x ↦ θ x ∈ U i)
  obtain ⟨Q,hQ,hdeg,hbis⟩ := polynomial_ham_sandwich θ bu hm T
  refine ⟨Q,hQ,hdeg,?_⟩
  let e : Fin (2^j) × Fin 2 ≃ Fin (2^(j+1)) := finProdFinEquiv
  let V (i : Fin (2^j)) (k : Fin 2) := U i ∩
    (if k = 0 then {x : Fin r → ℝ | 0 < eval x Q} else {x | eval x Q < 0})
  refine ⟨fun t ↦ V (e.symm t).1 (e.symm t).2,?_,?_,?_,?_⟩
  · intro t
    apply (ho _).inter
    split
    · exact isOpen_lt continuous_const Q.continuous_eval
    · exact isOpen_lt Q.continuous_eval continuous_const
  · intro t u htu
    obtain ⟨⟨i,k⟩,rfl⟩ := e.surjective t
    obtain ⟨⟨i',k'⟩,rfl⟩ := e.surjective u
    simp only [Equiv.symm_apply_apply]
    by_cases h : i = i'
    · subst i'
      have hkk : k ≠ k' := by rintro rfl; exact htu rfl
      fin_cases k <;> fin_cases k' <;>
        simp_all [V, Set.disjoint_left]
      all_goals intros; linarith
    · exact (hd i i' h).mono Set.inter_subset_left Set.inter_subset_left
  · intro x
    rw [map_mul, mul_ne_zero_iff, hcov]
    constructor
    · rintro ⟨⟨i,hi⟩,hx⟩
      rcases lt_or_gt_of_ne hx with hn|hp
      · exact ⟨e (i,1), by simp [V,hi,hn]⟩
      · exact ⟨e (i,0), by simp [V,hi,hp]⟩
    · rintro ⟨t,ht⟩
      obtain ⟨⟨i,k⟩,rfl⟩ := e.surjective t
      simp only [Equiv.symm_apply_apply] at ht
      refine ⟨⟨i,ht.1⟩,?_⟩
      fin_cases k
      · exact ne_of_gt (by simpa [V] using ht.2)
      · exact ne_of_lt (by simpa [V] using ht.2)
  · intro t
    obtain ⟨⟨i,k⟩,rfl⟩ := e.surjective t
    simp only [Equiv.symm_apply_apply, pow_succ, Nat.mul_assoc]
    apply le_trans _ (hs i)
    apply Nat.mul_le_mul_left
    fin_cases k
    · simpa [V,T,filter_filter] using (hbis i).1
    · simpa [V,T,filter_filter] using (hbis i).2

private theorem partition_step {θ : τ → Coord} {S : Finset τ} {j : ℕ} {P : Poly₃}
    (part : SignPartition θ S j P) (bu : OddZero (2^j)) :
    ∃ Q : Poly₃, Q ≠ 0 ∧ Q.totalDegree ≤ 3*2^(j/3+1) ∧ SignPartition θ S (j+1) (P*Q) := by
  classical
  let d := 2^(j/3+1)
  have hm : 2^j < (d+1)^3 := by
    have h : 2^j ≤ d^3 := by
      dsimp [d]
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact h.trans_lt (Nat.pow_lt_pow_left (by omega) (by decide))
  exact partition_step_dim part bu hm

/-- Polynomial partitioning of any finite sample, conditional only on the
odd-map zero theorem in the bisection dimensions. -/
theorem polynomial_partition_of_odd_zero (θ : τ → Coord) (bu : ∀ m, OddZero m) (S : Finset τ) (j : ℕ) :
    ∃ P : Poly₃, P ≠ 0 ∧ P.totalDegree ≤ 30*2^(j/3) ∧ SignPartition θ S j P := by
  classical
  suffices h : ∃ P : Poly₃, P ≠ 0 ∧ P.totalDegree ≤ partitionDegree j ∧ SignPartition θ S j P by
    obtain ⟨P,hP,hd,hpart⟩ := h
    refine ⟨P,hP,hd.trans ?_,hpart⟩
    have hb := partition_degree_bound j
    have hrem : j%3 ≤ 2 := by omega
    nlinarith [Nat.mul_le_mul_right (2^(j/3)) (Nat.mul_le_mul_left 6 (Nat.add_le_add_left hrem 3))]
  induction j with
  | zero =>
    exact ⟨1,one_ne_zero,by simp [partitionDegree],fun _ ↦ Set.univ,fun _ ↦ isOpen_univ,
      fun i k h ↦ False.elim (h (Subsingleton.elim (α := Fin 1) i k)),by simp,by simp⟩
  | succ j ih =>
    obtain ⟨P,hP,hd,hpart⟩ := ih
    obtain ⟨Q,hQ,hdeg,hnew⟩ := partition_step hpart (bu _)
    exact ⟨P*Q,mul_ne_zero hP hQ,(totalDegree_mul ..).trans (Nat.add_le_add hd hdeg),hnew⟩
/-- Prescribing a degree budget D gives between (D/60)³ and D³ sign-region
indices, with at most |S| divided by the number of indices in each region. -/
theorem budget (θ : τ → V) (S : Finset τ)
    (D : ℕ) (hD : 0 < D) : ∃ (j : ℕ) (P : MvPolynomial (Fin 3) ℝ),
    P ≠ 0 ∧ P.totalDegree ≤ D ∧ 2^j ≤ D^3 ∧ D^3 ≤ 60^3 * 2^j ∧ SignPartition θ S j P := by
  classical
  by_cases h : 30 ≤ D
  · let k := Nat.log 2 (D/30)
    have hlow := Nat.pow_log_le_self 2 (by omega : D/30 ≠ 0)
    have hhigh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (D/30)
    change 2^k ≤ D/30 at hlow
    change D/30 < 2^(k+1) at hhigh
    rw [pow_succ] at hhigh
    have lo : 30*2^k ≤ D := by omega
    have hi : D ≤ 60*2^k := by omega
    obtain ⟨P,hp,hd,hpart⟩ := polynomial_partition_of_odd_zero θ OMA.odd_zero S (k*3)
    refine ⟨k*3,P,hp,hd.trans (by simpa using lo),?_,?_,hpart⟩
    · rw [pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    · simpa [pow_mul, mul_pow] using Nat.pow_le_pow_left hi 3
  · have hpart : SignPartition θ S 0 1 :=
      ⟨fun _ ↦ Set.univ,fun _ ↦ isOpen_univ,
        fun i k hk ↦ False.elim (hk (Subsingleton.elim (α := Fin 1) i k)),by simp,by simp⟩
    refine ⟨0,1,one_ne_zero,by simp,by simpa using Nat.one_le_pow 3 D hD,?_,hpart⟩
    simpa using Nat.pow_le_pow_left (show D ≤ 60 by omega) 3


end Weighted

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}

namespace Flags

variable {F : Flags α γ} {P : Poly} {g : Gate P}

/- Projection as in External/GuthKatz.lean (OMA, Apache-2.0), for general rays. -/
private abbrev XY := ℝ × ℝ
private def projectXY (c : ℝ) (p : XY) : ℝ := p.1+c*p.2

private theorem generic_projection (T : Finset XY) :
    ∃ c : ℝ, Set.InjOn (projectXY c) T := by
  classical
  let bad := (T ×ˢ T).image fun z ↦ (z.2.1-z.1.1)/(z.1.2-z.2.2)
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset bad
  refine ⟨c,?_⟩
  intro x hx y hy he
  change x.1+c*x.2 = y.1+c*y.2 at he
  by_cases h : x.2 = y.2
  · exact Prod.ext (by linarith [show c*x.2=c*y.2 by rw [h]]) h
  · exfalso
    apply hc
    apply mem_image.mpr
    refine ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    linarith

def ST (C : ℕ) : Prop := ∀ (F : Finset Ray) (k : ℕ), 2 ≤ k → ∀ S : Finset V,
    (∀ x ∈ S, k ≤ (family F x).card) →
    S.card*k^3 ≤ C*(F.card^2 + k^2*F.card)

theorem projected : ∃ C : ℕ, 1 ≤ C ∧ ST C := by
  obtain ⟨C,hC,st⟩ := OMA.szemeredi_trotter_of_borsuk_ulam OMA.odd_zero
  have hc : 1 ≤ (⌈C⌉₊:ℝ) := hC.trans (Nat.le_ceil _)
  refine ⟨⌈C⌉₊,by exact_mod_cast hc,?_⟩
  intro F k hk S rich
  let xy (x : V) : XY := (x 1,x 2)
  let b (q : Ray) : XY := (q.b 1,q.b 2)
  let v (q : Ray) : XY := (q.v 1,q.v 2)
  let T := S.image xy ∪ F.image b ∪ F.image v
  obtain ⟨c,hc⟩ := generic_projection T
  let pt (x : V) : XY := (x 0,projectXY c (xy x))
  let line (q : Ray) : XY := (projectXY c (b q),projectXY c (v q))
  have pi' : Set.InjOn pt S := by
    intro x hx y hy he
    have hxy := hc (mem_union_left _ (mem_union_left _ (mem_image_of_mem xy hx)))
      (mem_union_left _ (mem_union_left _ (mem_image_of_mem xy hy))) (congrArg Prod.snd he)
    funext i
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg Prod.fst hxy
    · exact congrArg Prod.snd hxy
  have li : Set.InjOn line F := by
    intro q hq r hr he
    have hb := hc (mem_union_left _ (mem_union_right _ (mem_image_of_mem b hq)))
      (mem_union_left _ (mem_union_right _ (mem_image_of_mem b hr))) (congrArg Prod.fst he)
    have hv := hc (mem_union_right _ (mem_image_of_mem v hq))
      (mem_union_right _ (mem_image_of_mem v hr)) (congrArg Prod.snd he)
    have eb : q.b = r.b := by
      funext i
      fin_cases i
      · exact q.zero.trans r.zero.symm
      · exact congrArg Prod.fst hb
      · exact congrArg Prod.snd hb
    have ev : q.v = r.v := by
      funext i
      fin_cases i
      · exact q.one.trans r.one.symm
      · exact congrArg Prod.fst hv
      · exact congrArg Prod.snd hv
    cases q; cases r; congr
  have h := st (F.image line) (S.image pt) k hk (by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    apply (rich x hx).trans
    apply card_le_card_of_injOn line
    · intro q hq
      obtain ⟨hq,ht⟩ := mem_filter.mp hq
      refine mem_filter.mpr ⟨mem_image_of_mem line hq,?_⟩
      rw [← ht]
      simp only [line,pt,xy,b,v,projectXY,Ray.height]
      dsimp only [Ray.atT]
      ring
    · exact li.mono (filter_subset ..))
  rw [card_image_iff.mpr li,card_image_iff.mpr pi'] at h
  have hp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hh : (S.card:ℝ)*(k:ℝ)^3 ≤ (⌈C⌉₊:ℝ)*((F.card:ℝ)^2 + (k:ℝ)^2*F.card) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))
    field_simp at h
    nlinarith only [h]
  exact_mod_cast hh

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

/-- A polynomial partition of the indexed points, keeping the lines
incident to points in each cell. -/
structure Cut (F : Flags α γ) (S : Finset α) (L : Finset Ray) (d : ℕ) where
  wall : Poly
  nz : wall ≠ 0
  deg : wall.totalDegree ≤ d
  j : ℕ
  cell : Fin j → Finset α
  rays : Fin j → Finset Ray
  cover : S.card ≤ (S.filter (fun r => eval (F.x r) wall = 0)).card +
    ∑ i, (cell i).card
  sub (i : Fin j) : cell i ⊆ S
  cap (i : Fin j) : (cell i).card*d^3 ≤ 60^3*S.card
  hit (i : Fin j) : ∀ r ∈ cell i, ∀ l ∈ L, l.On (F.x r) → l ∈ rays i
  meet (i : Fin j) : rays i ⊆ L
  separate {i k : Fin j} {r s : α} : r ∈ cell i → s ∈ cell k → F.x r = F.x s → i = k
  load : ∑ i, (rays i).card ≤ L.card*(d+1)

theorem cut_exists (F : Flags α γ) (S : Finset α) (L : Finset Ray)
    {d : ℕ} (hd : 0 < d) : Nonempty (Cut F S L d) := by
  obtain ⟨j,P,hP,he,_,hh,U,ho,hx,hc,hb⟩ := Weighted.budget F.x S d hd
  let W (i : Fin (2^j)) := S.filter fun r => F.x r ∈ U i
  let M (i : Fin (2^j)) := L.filter fun l => ∃ t, l.atT t ∈ U i
  refine ⟨P,hP,he,2^j,W,M,?_,fun _ => filter_subset ..,?_,?_,fun _ => filter_subset ..,?_,?_⟩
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
      _ ≤ _ := Nat.mul_le_mul_left _ (hb i)
  · intro i r hr l hl h
    exact mem_filter.mpr ⟨hl,F.x r 0,by rw [h]; exact (mem_filter.mp hr).2⟩
  · intro i k r s hr hs e
    by_contra h
    exact Set.disjoint_left.mp (hx i k h) (mem_filter.mp hr).2
      (show F.x r ∈ U k by rw [e]; exact (mem_filter.mp hs).2)
  · exact (OMA.total_line_region_count L U ho hx P hc Ray.b Ray.v).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right he _))

variable {d : ℕ} (c : Cut F S L d)

theorem Cut.valid (h : F.Valid S L B) (i : Fin c.j) : F.Valid (c.cell i) (c.rays i) B :=
  h.restrict (c.sub i) (fun r hr =>
    c.hit i r hr _ (h.left _ (c.sub i hr)) (h.hit _ (c.sub i hr)))
    fun r hr => c.hit i r hr _ (h.right _ (c.sub i hr)) (h.hit' _ (c.sub i hr))

theorem Cut.same (i : Fin c.j) {r : α} (hr : r ∈ c.cell i) :
    family (c.rays i) (F.x r) = family L (F.x r) := by
  apply Subset.antisymm (filter_subset_filter _ (c.meet _))
  intro l hl
  obtain ⟨h,h'⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨c.hit i r hr l h h',h'⟩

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

/-- A cell which improves on the global ratio of comparisons to lines
has O(b²) lines. This uses the weighted partition, no line equipartition. -/
theorem few {M t s m d : ℕ} (hs : s*d^3 ≤ 60^3*t) (ht : 0 < t)
    (hm : t*m ≤ 2*s*(M*(d+1))) (hd : 0 < d) (hr : R ≤ d*b) (hM : M ≤ R^2) :
    m ≤ 1000000*b^2 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t*d^3 by positivity)
  calc
    _ = t*m*d^3 := by ring
    _ ≤ 2*s*(M*(d+1))*d^3 := by gcongr
    _ = 2*(s*d^3)*M*(d+1) := by ring
    _ ≤ 2*(60^3*t)*(d*b)^2*(2*d) := by
      have hm' : M ≤ (d*b)^2 := hM.trans (Nat.pow_le_pow_left hr 2)
      gcongr
      omega
    _ = t*d^3*(864000*b^2) := by ring
    _ ≤ _ := by gcongr; norm_num

theorem cell_saving {C M t s m d : ℕ} (h : s*b ≤ 4*C*(m^2+b^2*m))
    (hs : s*d^3 ≤ 60^3*t) (ht : 0 < t) (hb : 0 < b) (hd : 0 < d)
    (hr : R ≤ d*b) (hr' : d*b ≤ 2*R) (hM : M ≤ R^2)
    (hl : 50000000*C*R*M ≤ t) :
    2*s*(M*(d+1)) ≤ t*m := by
  rcases le_total (2*s*(M*(d+1))) (t*m) with u|u
  · exact u
  have hm := few hs ht u hd hr hM
  apply Nat.le_of_mul_le_mul_left _ hb
  calc
    _ = 2*(s*b)*M*(d+1) := by ring
    _ ≤ 2*(4*C*(m^2+b^2*m))*M*(2*d) := by gcongr; omega
    _ = 16*C*(m+b^2)*m*M*d := by ring
    _ ≤ 16*C*(1000000*b^2+b^2)*m*M*d := by gcongr
    _ = b*(16000016*C*(d*b)*M*m) := by ring
    _ ≤ b*(25000000*C*(2*R)*M*m) := by gcongr; norm_num
    _ = b*(50000000*C*R*M*m) := by ring
    _ ≤ _ := by gcongr

theorem Valid.cell {C : ℕ} (st : ST C) (h : F.Valid S L B)
    (hk : 2 ≤ b) (h₁ : ∀ r ∈ S, b ≤ (family L (F.x r)).card)
    (h₂ : ∀ r ∈ S, (family L (F.x r)).card ≤ 2*b) :
    S.card*b ≤ 4*C*(L.card^2+b^2*L.card) := by
  have u := st L b hk (S.image F.x) (by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact h₁ r hr)
  calc
    _ ≤ ((2*b)^2 * (S.image F.x).card)*b :=
      Nat.mul_le_mul_right _ ((h.per_point h₂).price Subset.rfl)
    _ = 4*((S.image F.x).card*b^3) := by ring
    _ ≤ 4*(C*(L.card^2+b^2*L.card)) := by gcongr
    _ = _ := by ring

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

variable {d C : ℕ}

theorem Cut.half (c : Cut F S L d) (st : ST C) (h : F.Valid S L B)
    (hk : 2 ≤ b) (h₁ : ∀ r ∈ S, b ≤ (family L (F.x r)).card)
    (h₂ : ∀ r ∈ S, (family L (F.x r)).card ≤ 2*b)
    (hd : 0 < d) (hr : R ≤ d*b) (hr' : d*b ≤ 2*R) (hM : L.card ≤ R^2)
    (hl : 50000000*C*R*L.card < S.card) :
    2 * ∑ i, (c.cell i).card ≤ S.card := by
  have hpos : 0 < L.card := by
    obtain ⟨r,hr⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hl)
    exact card_pos.mpr ⟨_,h.left _ hr⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < L.card*(d+1) by positivity)
  rw [mul_sum,sum_mul]
  calc
    _ ≤ ∑ i, S.card*(c.rays i).card := by
      apply sum_le_sum
      intro i _
      refine cell_saving ((c.valid h i).cell st hk ?_ ?_) (c.cap i) (by omega)
        (by omega) hd hr hr' hM hl.le
      · intro r he
        rw [c.same i he]
        exact h₁ r (c.sub _ he)
      · intro r he
        rw [c.same i he]
        exact h₂ r (c.sub _ he)
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ c.load

theorem Valid.one_range (st : ST C) (h : F.Valid S L B)
    (hk : 2 ≤ b) (h₁ : ∀ r ∈ S, b ≤ (family L (F.x r)).card)
    (h₂ : ∀ r ∈ S, (family L (F.x r)).card ≤ 2*b)
    (hb : b ≤ R) (hM : L.card ≤ R^2) (hc : AtMost S F.rent R) :
    S.card ≤ (50000000*C+400)*R*L.card + 2*B*(S.image F.rent).card := by
  by_cases hs : S.card ≤ 50000000*C*R*L.card
  · exact hs.trans (le_add_right ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_add_right _ _)))))
  let d := R/b
  have hpos : 0 < b := by omega
  have hd : 1 ≤ d := Nat.div_pos hb hpos
  have hlo : d*b ≤ R := Nat.div_mul_le_self ..
  have hhi : R ≤ (d+1)*b := (Nat.lt_mul_div_succ R hpos).le.trans_eq (mul_comm ..)
  obtain ⟨c⟩ := cut_exists F S L (show 0 < d+1 by omega)
  have hu : (d+1)*b ≤ 2*R := by rw [add_mul,one_mul]; omega
  have half := c.half st h hk h₁ h₂ (by omega) hhi hu hM (lt_of_not_ge hs)
  obtain ⟨ha,hb'⟩ := h.ranged h₂
  have hw := h.wall c.nz ha hb' (fun _ _ ht hi => h.dual ht hi hc)
  have hn : 2*(2*b)*((19*c.wall.totalDegree+1)*L.card) ≤ 160*R*L.card := by
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    have he := Nat.mul_le_mul_right b c.deg
    nlinarith only [hb,hu,he]
  have cv := c.cover
  rw [add_mul,add_mul, mul_assoc 2 B]
  rw [mul_assoc 400]
  rw [mul_assoc 160] at hn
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

theorem Valid.dyadic {C U : ℕ} (st : ST C) (h : F.Valid S L B)
    (hV : ∀ r ∈ S, (family L (F.x r)).card ≤ U)
    (hU : U ≤ R) (hM : L.card ≤ R^2) (hc : AtMost S F.rent R) :
    S.card ≤ (Nat.log 2 U + 1) *
      ((50000000*C+400)*R*L.card + 2*B*(S.image F.rent).card) := by
  let v (r : α) := (family L (F.x r)).card
  have lo (r : α) (hr : r ∈ S) : 2 ≤ v r := by
    rw [show 2 = 1+1 from rfl]
    apply one_lt_card.mpr
    exact ⟨F.a r,mem_filter.mpr ⟨h.left _ hr,h.hit _ hr⟩,
      F.b r,mem_filter.mpr ⟨h.right _ hr,h.hit' _ hr⟩,h.ne _ hr⟩
  let f (r : α) := Nat.log 2 (v r)
  let J := range (Nat.log 2 U + 1)
  have hf (r : α) (hr : r ∈ S) : f r ∈ J :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hV _ hr)))
  rw [card_eq_sum_card_fiberwise hf]
  conv_rhs => lhs; rw [← card_range (Nat.log 2 U + 1)]
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j hj
  let T := S.filter fun r => f r = j
  have hT : T ⊆ S := filter_subset ..
  rcases T.eq_empty_or_nonempty with ht|⟨r,hr⟩
  · simp [show S.filter (fun r => f r = j) = ∅ from ht]
  have h₁ (s : α) (hs : s ∈ T) : 2^j ≤ v s := by
    rw [← (mem_filter.mp hs).2]
    exact Nat.pow_log_le_self _ (by have := lo s (hT hs); omega)
  have h₂ (s : α) (hs : s ∈ T) : v s ≤ 2*2^j := by
    rw [mul_comm,← pow_succ,← (mem_filter.mp hs).2]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hj' : 2 ≤ 2^j := by
    rw [← (mem_filter.mp hr).2]
    exact le_self_pow₀ (by decide) (Nat.log_pos (by decide : 1 < 2) (lo r (hT hr))).ne'
  have hR := (h₁ r hr).trans ((hV _ (hT hr)).trans hU)
  apply ((h.mono hT).one_range st hj' h₁ h₂ hR hM (hc.mono hT)).trans
  gcongr

end Flags

end Erdos89.Wall

end
