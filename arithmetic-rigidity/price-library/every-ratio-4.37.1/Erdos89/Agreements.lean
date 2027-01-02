module

public import Erdos89.BoxClasses

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

variable {d t N r R W X : ℝ} {m n p k : ℕ} {S : Finset ℕ}

lemma logs_divisors (h : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    ∑ p ∈ S with p ∣ n+1, log (p:ℝ) ≤ log ((n:ℝ)+1) := by
  have hs : S.filter (fun p => p ∣ n+1) ⊆ (n+1).primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨h _ hp,hd,by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hs ?_).trans ?_
  · exact fun p hp _ => log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos)
  · have h' : ∀ p ∈ (n+1).primeFactors, 0 < (p:ℝ) :=
      fun p hp => by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
    rw [← log_prod (fun p hp => (h' p hp).ne')]
    apply log_le_log (prod_pos h')
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd (n+1))

lemma count_logs (h : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    ∑ p ∈ S, (↑(n/p):ℝ) * log p ≤ (n:ℝ)*log n := by
  calc
    _ = ∑ p ∈ S, ∑ a ∈ range n, if p ∣ a+1 then log p else 0 := by
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]
    _ ≤ ∑ _ ∈ range n, log (n:ℝ) := by
      rw [sum_comm]
      refine sum_le_sum fun a ha => ?_
      rw [← sum_filter]
      exact (logs_divisors h a).trans (log_le_log (by positivity)
        (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp ha)))
    _ = _ := by simp

lemma division_half (hp : 0 < p) (hn : p ≤ n) :
    (n:ℝ)*(p:ℝ)⁻¹ ≤ 2*(↑(n/p):ℝ) := by
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have hp' := Nat.div_pos hn hp
  have hh : n < p*(n/p)+p := by
    have hv := Nat.div_add_mod n p
    have := Nat.mod_lt n hp
    omega
  have hu : p ≤ p*(n/p) := Nat.le_mul_of_pos_right p hp'
  have h : n ≤ 2*(n/p)*p := by rw [mul_assoc,mul_comm (n/p)]; omega
  exact_mod_cast h

theorem interval_reciprocal (h : ∀ p ∈ S, Nat.Prime p) (ht : 1 ≤ t)
    (hs : ∀ p ∈ S, t ≤ (p:ℝ) ∧ (p:ℝ) ≤ t^2) :
    ∑ p ∈ S, (p:ℝ)⁻¹ ≤ 4 := by
  rcases S.eq_empty_or_nonempty with h0|⟨p,hp⟩
  · simp [h0]
  have hp' := h p hp
  have ht' : 1 < t := by
    by_contra! h'
    have hh := le_antisymm h' ht
    have hq := (hs p hp).2
    rw [hh,one_pow] at hq
    exact hp'.one_lt.not_ge (by exact_mod_cast hq)
  let n := ⌊t^2⌋₊
  have hn (q) (hq : q ∈ S) : q ≤ n := Nat.le_floor (hs q hq).2
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (hp'.pos.trans_le (hn p hp))
  have hl := Real.log_pos ht'
  apply le_of_mul_le_mul_left _ (mul_pos hn' hl)
  rw [mul_sum]
  have hu (p) (hp : p ∈ S) :
      n*log t*(p:ℝ)⁻¹ ≤ 2*((↑(n/p):ℝ)*log p) := by
    rw [mul_right_comm,← mul_assoc]
    exact mul_le_mul (division_half (h p hp).pos (hn _ hp))
      (log_le_log (by positivity) (hs p hp).1) hl.le (by positivity)
  refine (sum_le_sum hu).trans ?_
  rw [← mul_sum]
  have hu := log_le_log hn' (Nat.floor_le (sq_nonneg t))
  rw [log_pow] at hu
  push_cast at hu
  linarith [count_logs h n,mul_le_mul_of_nonneg_left hu hn'.le]
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

variable {d t N r R W X : ℝ} {m n p k : ℕ} {S : Finset ℕ}

variable {ι α : Type*} [DecidableEq ι] {I J : Finset ι} {A : Finset α}
    {f : ι → ℕ} {w : ι → ℝ} {q : α → ι → Prop}

def freeIndices (I : Finset ι) (f : ι → ℕ) (J : Finset ι) :=
  I.filter fun i => f i ∉ J.image f

lemma increment (h : J ⊆ I) (hi : Set.InjOn f ↑J) {i : ι}
    (h' : i ∈ freeIndices I f J) :
    insert i J ⊆ I ∧ Set.InjOn f ↑(insert i J) ∧ i ∉ J := by
  obtain ⟨hi',hn⟩ := mem_filter.mp h'
  have he : i ∉ J := fun hh => hn (mem_image_of_mem f hh)
  refine ⟨insert_subset hi' h,?_,he⟩
  rw [coe_insert,Set.injOn_insert he]
  exact ⟨hi,by rw [← coe_image]; exact hn⟩

lemma grow_bound (g : Finset ι → ℝ) (hK : 0 ≤ X) (hN : 0 ≤ N)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i ≤ W)
    (hb : ∀ J ⊆ I, Set.InjOn f ↑J → J.card = m → g J ≤ N*∏ j ∈ J, w j)
    (hg : ∀ J ⊆ I, Set.InjOn f ↑J → J.card < m →
      g J * X ≤ ∑ i ∈ freeIndices I f J, g (insert i J))
    (hj : J ⊆ I) (hi : Set.InjOn f ↑J) (hk : J.card + k = m) :
    g J * X^k ≤ (N * ∏ j ∈ J, w j) * W^k := by
  have hW := (sum_nonneg hw).trans hs
  induction k generalizing J with
  | zero =>
    simp only [Nat.add_zero] at hk
    simpa only [pow_zero,mul_one] using hb J hj hi hk
  | succ k ih =>
    have hn := prod_nonneg fun i (h : i ∈ J) => hw i (hj h)
    have h₀ := hg J hj hi (by omega)
    rw [pow_succ',← mul_assoc]
    refine (mul_le_mul_of_nonneg_right h₀ (pow_nonneg hK k)).trans ?_
    rw [sum_mul]
    have h₁ (i) (h : i ∈ freeIndices I f J) :
        g (insert i J)*X^k ≤ N * (∏ j ∈ J, w j) * W^k * w i := by
      obtain ⟨h1,h2,h3⟩ := increment hj hi h
      refine (ih h1 h2 (by rw [card_insert_of_notMem h3]; omega)).trans_eq ?_
      rw [prod_insert h3]; ring
    refine (sum_le_sum h₁).trans ?_
    rw [← mul_sum,pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i h _ => hw i h)).trans hs) (by positivity)

def Multiplicity (I : Finset ι) (f : ι → ℕ) (d : ℝ) :=
  ∀ p, ((I.filter fun i => f i = p).card:ℝ) ≤ d

lemma Multiplicity.sub (h : Multiplicity I f d) (hj : J ⊆ I) :
    Multiplicity J f d := fun p =>
  (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hj))).trans (h p)

lemma Multiplicity.count (h : Multiplicity I f d) (S : Finset ℕ) :
    ((I.filter fun i => f i ∈ S).card:ℝ) ≤ S.card*d := by
  rw [← sum_card_fiberwise_eq_card_filter,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p _ => h p
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

variable {d t N r R W X : ℝ} {m n p k : ℕ} {S : Finset ℕ}

variable {ι α : Type*} [DecidableEq ι] {I J : Finset ι} {A : Finset α}
    {f : ι → ℕ} {w : ι → ℝ} {q : α → ι → Prop}

def part (A : Finset α) (q : α → ι → Prop) (J : Finset ι) :=
  A.filter fun x => ∀ i ∈ J, q x i

lemma left_over (hd : 0 ≤ d) (hm : Multiplicity I f d) (hj : J.card < m)
    (h : X + m*d ≤ ((I.filter fun i => q x i).card:ℝ)) :
    X ≤ (((freeIndices I f J).filter fun i => q x i).card:ℝ) := by
  let T := I.filter fun i => q x i
  have hb := hm.count (J.image f)
  have hh := hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_image_le.trans hj.le)) hd)
  have hs : T ⊆ ((freeIndices I f J).filter fun i => q x i) ∪
      I.filter fun i => f i ∈ J.image f := by
    intro i hi
    obtain ⟨hi,hq⟩ := mem_filter.mp hi
    by_cases he : f i ∈ J.image f
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,he⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,he⟩,hq⟩)
  have hu := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans (card_union_le ..))
  rw [Nat.cast_add] at hu
  unfold T at hu
  linarith

theorem moment_bound (hK : 0 ≤ X) (hN : 0 ≤ N) (hd : 0 ≤ d)
    (hm : Multiplicity I f d) (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i ≤ W)
    (hb : ∀ J ⊆ I, Set.InjOn f ↑J → J.card = m →
      ((part A q J).card:ℝ) ≤ N*∏ j ∈ J, w j)
    (hg : ∀ x ∈ A, X + m*d ≤ ((I.filter fun i => q x i).card:ℝ)) :
    A.card*X^m ≤ N * W^m := by
  let g := fun J => ((part A q J).card:ℝ)
  have hg' (J) (_ : J ⊆ I) (_ : Set.InjOn f ↑J) (hj : J.card < m) :
      g J * X ≤ ∑ i ∈ freeIndices I f J, g (insert i J) := by
    unfold g
    rw [← nsmul_eq_mul,← sum_const]
    have h1 (x) (hx : x ∈ part A q J) := left_over hd hm hj (hg x (mem_filter.mp hx).1)
    refine (sum_le_sum h1).trans ?_
    rw [Spatial.swap_counts]
    refine sum_le_sum fun i _ => Nat.cast_le.mpr (card_le_card ?_)
    intro x hx
    obtain ⟨hx,hq⟩ := mem_filter.mp hx
    obtain ⟨ha,ha'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨ha,by simpa using And.intro hq ha'⟩
  have hh := grow_bound g hK hN hw hs hb hg' (empty_subset _) (by simp) (Nat.zero_add m)
  simpa [g,part] using hh

lemma Multiplicity.weight (hm : Multiplicity I f d) (hd : 0 ≤ d)
    (ht : 1 ≤ t) (hf : ∀ i ∈ I, Nat.Prime (f i))
    (h : ∀ i ∈ I, t ≤ (f i:ℝ) ∧ (f i:ℝ) ≤ t^2) :
    ∑ i ∈ I, (f i:ℝ)⁻¹ ≤ 4*d := by
  have hq : ∑ p ∈ I.image f, (p:ℝ)⁻¹ ≤ 4 := by
    apply interval_reciprocal _ ht
    · rintro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact h i hi
    · rintro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact hf i hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq hd)
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi),sum_mul]
  refine sum_le_sum fun p _ => ?_
  calc
    _ = (I.filter fun i => f i = p).card*(p:ℝ)⁻¹ := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hm p) (by positivity)
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

variable {s z : Segment} {D B' : Finset Segment} {d X : ℝ} {k l : ℕ} {v : ℝ}

lemma card_cover {α β : Type*} {D : Finset α} {I : Finset β} (q : α → β → Prop)
    (h : ∀ x ∈ D, ∃ i ∈ I, q x i) :
    (D.card:ℝ) ≤ ∑ i ∈ I, ((D.filter fun x => q x i).card:ℝ) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    sum_cover q (p:=fun _ => 1) (fun _ => zero_le_one) h

def relates (T : Pair P F) (p : Place F.K) (s : Segment) (b : Bool) :=
  (T b).residue p s.1 = (T b).residue p s.2

def touched (axes : ι → Pair P F) (ps : ι → Place F.K) (s : Segment) (i : ι) :=
  ∃ b, relates (axes i) (ps i) s b

def twice (axes : ι → Pair P F) (ps : ι → Place F.K) (s : Segment) (i : ι) :=
  ∀ b, relates (axes i) (ps i) s b

lemma pairs_count (hd : D ⊆ E ×ˢ E) (he : E ⊆ P) (hr : 0 ≤ R)
    (h : ∀ A ⊆ D, (∀ x ∈ A, ∀ y ∈ A, x.1 = y.1) → ((A.image Prod.snd).card:ℝ) ≤ R) :
    (D.card:ℝ) ≤ P.card * R := by
  refine Spatial.count_by (f:=Prod.fst) (I:=P)
    (fun x hx => he (mem_product.mp (hd hx)).1) le_rfl hr ?_
  intro A ha hc
  have inj : Set.InjOn Prod.snd ↑A := fun x hx y hy heq =>
    Prod.ext (hc _ hx _ hy) heq
  simpa only [card_image_of_injOn inj] using h _ ha hc

lemma snd_sub (hd : D ⊆ E ×ˢ E) : D.image Prod.snd ⊆ E :=
  image_subset_iff.mpr fun s hs => (mem_product.mp (hd hs)).2

lemma snd_same (hd : ∀ s ∈ D, relates T p s b)
    (hh : ∀ x ∈ D, ∀ y ∈ D, x.1 = y.1) :
    ∀ x ∈ D.image Prod.snd, ∀ y ∈ D.image Prod.snd, (T b).residue p x = (T b).residue p y := by
  intro x hx y hy
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
  exact (hd s hs).symm.trans ((congrArg ((T b).residue p) (hh _ hs _ ht)).trans (hd t ht))

lemma Both.count (h : Both E T p Z) (hd : D ⊆ E ×ˢ E) (he : E ⊆ P)
    (hz : 0 < Z) (hh : ∀ s ∈ D, ∀ b, relates T p s b) :
    (D.card:ℝ) ≤ (P.card:ℝ)^2/Z^2*(prime p:ℝ)⁻¹ := by
  have hp : 0 < (prime p:ℝ) := Nat.cast_pos.mpr (natPrime _).pos
  rw [show (P.card:ℝ)^2/Z^2*(prime p:ℝ)⁻¹ =
    P.card*(P.card/((prime p:ℝ)*Z^2)) by field_simp]
  refine pairs_count hd he (by positivity) ?_
  intro A ha hc
  apply (le_div_iff₀ (by positivity : 0 < (prime p:ℝ)*Z^2)).mpr
  apply h false _ (snd_sub (ha.trans hd))
  exact fun x hx y hy b _ => snd_same (fun s hs => hh s (ha hs) (side false b)) hc x hx y hy
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

variable {s z : Segment} {D B' : Finset Segment} {d X : ℝ} {k l : ℕ} {v : ℝ}

lemma by_options {α β : Type*} {D : Finset α} {I : Finset β} (q : α → β → Prop)
    (h : ∀ x ∈ D, ∃ i ∈ I, q x i)
    (hc : ∀ i ∈ I, ∀ A ⊆ D, (∀ x ∈ A, q x i) → (A.card:ℝ) ≤ X) :
    (D.card:ℝ) ≤ I.card*X := by
  rw [← nsmul_eq_mul,← sum_const]
  exact (card_cover q h).trans (sum_le_sum fun i hi =>
    hc i hi _ (filter_subset _ _) (fun _ h' => (mem_filter.mp h').2))

set_option maxHeartbeats 50000 in
lemma JointCap.count (h : JointCap E axes ps J M Z) (hd : D ⊆ E ×ˢ E)
    (he : E ⊆ P) (hq : prodP ps J ≤ M)
    (hh : ∀ s ∈ D, ∀ i ∈ J, touched axes ps s i) :
    (D.card:ℝ) ≤ (2:ℝ)^J.card * ((P.card:ℝ)^2*Z^500/prodP ps J) := by
  let q := fun (s : Segment) (c : J → Bool) =>
    ∀ i : J, relates (axes i) (ps i) s (c i)
  have h1 (s) (hs : s ∈ D) : ∃ c ∈ univ, q s c := by
    choose c hc using fun i : J => hh s hs i i.property
    exact ⟨c,mem_univ _,hc⟩
  have hp := prime_product_pos ps J
  have hc (c : J → Bool) (_ : c ∈ univ) (B : Finset Segment) (hb : B ⊆ D) (hB : ∀ s ∈ B, q s c) :
      (B.card:ℝ) ≤ (P.card:ℝ)^2*Z^500/prodP ps J := by
    rw [show (P.card:ℝ)^2*Z^500/prodP ps J = P.card*(P.card*Z^500/prodP ps J) by ring]
    refine pairs_count (hb.trans hd) he (by positivity) ?_
    intro A ha hm
    have hs := snd_sub (ha.trans (hb.trans hd))
    apply (le_div_iff₀ hp).mpr
    rw [← min_eq_left hq]
    refine h _ hs ?_
    intro i hi
    exact ⟨c ⟨i,hi⟩,snd_same (fun s hs => hB _ (ha hs) ⟨i,hi⟩) hm⟩
  simpa [Fintype.card_fun] using by_options q h1 hc

lemma block_weight (h : Multiplicity I (fun i => prime (ps i)) d) (hd : 0 ≤ d)
    (hv : 1 ≤ v) :
    ∑ i ∈ block I ps v M, (prime (ps i):ℝ)⁻¹ ≤ 4*d := by
  apply (h.sub (filter_subset _ _)).weight hd (one_le_pow₀ hv (n:=100)) (fun _ _ => natPrime _)
  intro i hi
  obtain ⟨_,hp,ht,_⟩ := mem_filter.mp hi
  rw [← pow_mul]
  exact ⟨hp,ht⟩

lemma block_product (hj : J ⊆ block I ps v M) (hk : (v^200)^J.card ≤ M) :
    prodP ps J ≤ M := by
  refine le_trans ?_ hk
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun _ hi => (mem_filter.mp (hj hi)).2.2.1

lemma block_single (hj : J ⊆ block I ps v M) (hk : J.card = 1) :
    prodP ps J ≤ M := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp hk
  rw [prodP,prod_singleton]
  exact (mem_filter.mp (hj (mem_singleton_self i))).2.2.2

lemma many_hits (h : Many E axes ps (block I ps v M) m M Z) (he : E ⊆ P)
    (hd : 0 ≤ d) (hm : Multiplicity I (fun i => prime (ps i)) d) (hv : 1 ≤ v)
    (hx : 0 ≤ X) (hk : k ≤ m) (hl : k = 1 ∨ (v^200)^k ≤ M)
    (hD : D ⊆ E ×ˢ E)
    (h' : ∀ s ∈ D, X+k*d ≤ (((block I ps v M).filter (touched axes ps s)).card:ℝ)) :
    D.card*X^k ≤ (2:ℝ)^k*((P.card:ℝ)^2*Z^500)*(4*d)^k := by
  refine moment_bound hx (by positivity) hd (hm.sub (filter_subset _ _))
    (fun _ _ => by positivity) (block_weight hm hd hv) ?_ h'
  intro J hj hh hc
  have hq : prodP ps J ≤ M := by
    rcases hl with hl|hl
    · exact block_single hj (hc.trans hl)
    · exact block_product hj (by rwa [hc])
  have h₁ := (h J hj (hc.le.trans hk) hh).count ((filter_subset _ _).trans hD)
    he hq (fun s hs => (mem_filter.mp hs).2)
  rw [hc] at h₁
  rw [prod_inv_distrib,← div_eq_mul_inv,mul_div_assoc (2^k)]
  exact h₁
end Erdos89.Classes

end
