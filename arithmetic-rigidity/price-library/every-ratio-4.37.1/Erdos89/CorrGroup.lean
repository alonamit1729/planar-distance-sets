module

public import Erdos89.NormalizePlaces

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

open Spatial.BSG

variable {G : Type*} [Group G] [DecidableEq G]
    {A B D H S : Finset G} {x y z : G} {k m n : ℕ} {K M t r : ℝ}
    {R : Finset (G × G)}

def quotKey (p : G × G) := p.1 / p.2

def report (x y : G) (p : (_ : G) × G × G) : (G × G) × G × G :=
  ((x/p.2.1,p.1/p.2.1),(p.1/p.2.2,y/p.2.2))

def balance (p : (G × G) × G × G) : G := p.1.1 / p.1.2 * (p.2.1 / p.2.2)

def four (D : Finset G) := (D ×ˢ D) ×ˢ D ×ˢ D

omit [DecidableEq G] in
theorem report_inj (x y : G) : Function.Injective (report x y) := by
  rintro ⟨z,a,b⟩ ⟨w,c,d⟩ h
  obtain ⟨e,f⟩ := Prod.mk.inj h
  obtain ⟨ha,hz⟩ := Prod.mk.inj e
  obtain ⟨_,hb⟩ := Prod.mk.inj f
  have ea : a = c := div_right_inj.mp ha
  have eb : b = d := div_right_inj.mp hb
  subst c d
  have ew : z = w := div_left_inj.mp hz
  subst w; rfl

theorem walk_count {R : Finset (G × G)} {x y : G} {t : ℝ} (ht : 0 ≤ t)
    (hd : R.image quotKey ⊆ D)
    (hc : ∀ z ∈ A, t ≤ ((common R B (x,z)).card:ℝ) ∧ t ≤ ((common R B (y,z)).card:ℝ)) :
    A.card*t^2 ≤ ((atKey (four D) balance (x/y)).card:ℝ) := by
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
    ⟨hd (mem_image_of_mem quotKey h₁),hd (mem_image_of_mem quotKey h₂)⟩,mem_product.mpr
    ⟨hd (mem_image_of_mem quotKey h₄),hd (mem_image_of_mem quotKey h₃)⟩⟩,?_⟩
  simp only [balance,report]
  simp [div_eq_mul_inv,mul_assoc]

theorem extract {R : Finset (G × G)} (hm : 0 < M) (hk : 10 ≤ K)
    (ha : (A.card:ℝ) ≤ M*K) (hb : (B.card:ℝ) ≤ M*K) (hr : R ⊆ A ×ˢ B)
    (he : M^2/K ≤ R.card) (hd : ((R.image quotKey).card:ℝ) ≤ M*K) :
    ∃ S ⊆ A, M/K^4 ≤ S.card ∧ ((S/S).card:ℝ) ≤ M*K^28 := by
  have hk' : 0 < K := by linarith
  obtain ⟨U,hu,hu',hc⟩ := neighborhood hm hk ha hb hr he
  obtain ⟨S,hs,h₁,h₂⟩ := core hc (lt_of_lt_of_le (by positivity) hu')
  have hh : M/K^4 ≤ (U.card:ℝ)/2 := by
    apply le_trans _ (div_le_div_of_nonneg_right hu' (by norm_num : (0:ℝ) ≤ 2))
    field_simp; linarith
  refine ⟨S,hs.trans hu,hh.trans h₁,?_⟩
  let D := R.image quotKey
  have ht : (S/S).card*(M/K^4*(M/K^10)^2) ≤ ((four D).card:ℝ) := by
    apply count_popular (f:=balance)
    intro d h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp h
    obtain ⟨Z,_,hz,hz'⟩ := h₂ x hx y hy
    exact (mul_le_mul_of_nonneg_right (hh.trans hz) (sq_nonneg _)).trans
      (walk_count (by positivity) Subset.rfl hz')
  apply le_of_mul_le_mul_right _ (show 0 < M/K^4*(M/K^10)^2 by positivity)
  apply ht.trans
  simp only [four,card_product,Nat.cast_mul]
  calc
    _ ≤ M*K*(M*K)*(M*K*(M*K)) := by unfold D; gcongr
    _ = _ := by field_simp

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

open Spatial.BSG

variable {G : Type*} [Group G] [DecidableEq G]
    {A B D H S : Finset G} {x y z : G} {k m n : ℕ} {K M t r : ℝ}
    {R : Finset (G × G)}

def starters (A : Finset G) (x : G) := A.filter fun z => z*x ∈ A

def overlap (A : Finset G) (x : G) := ((starters A x).card : ℝ)

theorem overlap_le (A : Finset G) (x : G) : overlap A x ≤ A.card :=
  Nat.cast_le.mpr (card_filter_le ..)

theorem overlap_flip (A : Finset G) (x : G) : overlap A x ≤ overlap A x⁻¹ := by
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (· * x) _ (mul_left_injective _).injOn
  intro y hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).2,by simpa using (mem_filter.mp hy).1⟩

theorem overlap_energy (A : Finset G) :
    (A.card:ℝ)^4 ≤ (A/A).card * ∑ x ∈ A, ∑ y ∈ A, overlap A (x⁻¹*y) := by
  have h := comparisons_cs (S := A ×ˢ A) (f := quotKey) (B := A / A) fun p hp =>
    mem_div.mpr ⟨_,(mem_product.mp hp).1,_,(mem_product.mp hp).2,rfl⟩
  let T := A.sigma fun x => A.sigma fun y => starters A (x⁻¹*y)
  have he : (comparisons (A ×ˢ A) quotKey).card ≤ T.card := by
    let f := fun p : (G × G) × G × G =>
      (⟨p.1.1,⟨p.2.1,p.1.2⟩⟩ : (_ : G) × (_ : G) × G)
    have h₁ : ∀ p ∈ comparisons (A ×ˢ A) quotKey,
        p.1.2 * (p.1.1⁻¹*p.2.1) = p.2.2 := by
      rintro ⟨⟨a,b⟩,c,d⟩ hp
      have h₂ : a/b = c/d := (mem_comparisons.mp hp).2.2
      have h₃ : c = (a/b)*d := by rw [h₂]; simp
      change b*(a⁻¹*c) = d
      rw [h₃]
      simp [div_eq_mul_inv,← mul_assoc]
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨ha,hb,_⟩ := mem_comparisons.mp hp
      exact mem_sigma.mpr ⟨(mem_product.mp ha).1,mem_sigma.mpr ⟨(mem_product.mp hb).1,
        mem_filter.mpr ⟨(mem_product.mp ha).2,(h₁ p hp).symm ▸ (mem_product.mp hb).2⟩⟩⟩
    · rintro ⟨⟨a,b⟩,c,d⟩ hp ⟨⟨x,y⟩,u,v⟩ hq he
      simp [f] at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact Prod.ext rfl (Prod.ext rfl ((h₁ _ hp).symm.trans (h₁ _ hq)))
  have hc := Nat.cast_le (α := ℝ) |>.mpr (h.trans (Nat.mul_le_mul_left _ he))
  simp only [T,card_sigma,card_product,Nat.cast_mul,Nat.cast_sum,Nat.cast_pow] at hc
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul,sq (A.card:ℝ)]
  exact hc

theorem many_starters (hp : 0 < (A.card:ℝ)) (hk : 2 ≤ K)
    (hd : ((A/A).card:ℝ) ≤ A.card*K) :
    ∃ x ∈ A, (A.card:ℝ) / K^2 ≤
      ((A.filter fun y => (A.card:ℝ) / K^2 ≤ overlap A (x⁻¹*y)).card:ℝ) := by
  let t := (A.card:ℝ) / K^2
  have ht : 0 < t := by unfold t; positivity
  have hn (x : G) : 0 ≤ ∑ y ∈ A, overlap A (x⁻¹*y) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hr : ∃ x ∈ A, 2*A.card*t ≤ ∑ y ∈ A, overlap A (x⁻¹*y) := by
    by_contra! h
    have hs := sum_lt_sum_of_nonempty (card_pos.mp (Nat.cast_pos.mp hp)) h
    rw [sum_const,nsmul_eq_mul] at hs
    have h₁ := (overlap_energy A).trans (mul_le_mul_of_nonneg_right hd
      (sum_nonneg fun x _ => hn x))
    have hk' : 0 < K := by linarith
    apply (h₁.trans_lt (mul_lt_mul_of_pos_left hs (by positivity))).not_ge
    unfold t
    field_simp
    linarith
  obtain ⟨x,hx,he⟩ := hr
  refine ⟨x,hx,?_⟩
  let p := fun y => t ≤ overlap A (x⁻¹*y)
  rw [← sum_filter_add_sum_filter_not A p] at he
  have h₁ := sum_le_card_nsmul (A.filter p) (fun y => overlap A (x⁻¹*y)) A.card
    (fun y _ => overlap_le _ _)
  have h₂ := sum_le_card_nsmul (A.filter (fun y => ¬p y)) (fun y => overlap A (x⁻¹*y)) t
    (fun _ hy => le_of_not_ge (mem_filter.mp hy).2)
  rw [nsmul_eq_mul] at h₁ h₂
  change t ≤ ((A.filter p).card:ℝ)
  apply le_of_mul_le_mul_right _ hp
  linarith only [he,h₁,h₂,mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_filter_le A (fun y => ¬p y))) ht.le]

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

open Spatial.BSG

variable {G : Type*} [Group G] [DecidableEq G]
    {A B D H S : Finset G} {x y z : G} {k m n : ℕ} {K M t r : ℝ}
    {R : Finset (G × G)}

def popular (A : Finset G) (t : ℝ) := (A⁻¹*A).filter fun g => t ≤ overlap A g

theorem popular_symm (hx : x ∈ popular A t) : x⁻¹ ∈ popular A t := by
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨?_,he.trans (overlap_flip _ _)⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hx
  obtain ⟨a,ha',rfl⟩ := mem_inv.mp ha
  rw [mul_inv_rev,inv_inv]
  exact mul_mem_mul (inv_mem_inv hb) ha'

theorem popular_one (hp : A.Nonempty) (ht : t ≤ A.card) : 1 ∈ popular A t := by
  obtain ⟨a,ha⟩ := hp
  exact mem_filter.mpr ⟨mem_mul.mpr ⟨_,inv_mem_inv ha,_,ha,inv_mul_cancel _⟩,
    by simpa [overlap,starters] using ht⟩

theorem popular_mul (A B : Finset G) (t : ℝ) :
    ((B*popular A t*A⁻¹).card:ℝ) * t ≤ (B*A⁻¹).card * (A/A).card := by
  rw [← Nat.cast_mul,← card_product]
  apply count_popular (f := fun p => p.1*p.2)
  intro g hg
  obtain ⟨b,hb,y,hy,rfl⟩ := mem_mul.mp hg
  obtain ⟨c,hc,x,hx,rfl⟩ := mem_mul.mp hb
  obtain ⟨d,hd,rfl⟩ := mem_inv.mp hy
  apply (mem_filter.mp hx).2.trans
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun a => (c*a⁻¹,a*x/d)) ?_ ?_
  · intro a ha
    obtain ⟨ha,hax⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mul_mem_mul hc (inv_mem_inv ha),
      mem_div.mpr ⟨_,hax,_,hd,rfl⟩⟩,by simp [div_eq_mul_inv,mul_assoc]⟩
  · intro a _ b _ h
    exact inv_injective (mul_left_cancel (congrArg Prod.fst h : c*a⁻¹ = c*b⁻¹))

theorem popular_power (hp : 0 < (A.card:ℝ)) (hk : 2 ≤ K)
    (hd : ((A/A).card:ℝ) ≤ A.card*K) (n : ℕ) :
    (((popular A (A.card/K^2))^n).card:ℝ) ≤ A.card * (K^3)^n := by
  have hk' : 0 < K := by linarith
  let t := A.card/K^2
  let H := popular A t
  have h (n : ℕ) : ((H^n*A⁻¹).card:ℝ) ≤ A.card * (K^3)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply le_of_mul_le_mul_right _ (show 0 < t by unfold t; positivity)
      rw [pow_succ H]
      apply (popular_mul A (H^n) t).trans
      apply le_trans (mul_le_mul ih hd (Nat.cast_nonneg _) (by positivity))
      unfold t
      rw [pow_succ' (K^3)]
      apply le_of_eq
      field_simp
  exact (Nat.cast_le.mpr (card_le_card_mul_right
    (show (A⁻¹).Nonempty from card_pos.mp (by rw [card_inv]; exact Nat.cast_pos.mp hp)))).trans
      (h n)

/-- A translate of H contains B. Powers of H have controlled cardinality. -/
structure Cluster (H B : Finset G) (x : G) (K : ℝ) : Prop where
  unit : 1 ∈ H
  symm : ∀ g ∈ H, g⁻¹ ∈ H
  sub : ∀ g ∈ B, x⁻¹*g ∈ H
  size : ∀ n : ℕ, ((H^n).card:ℝ) ≤ B.card * K^(n+1)

theorem popular_cluster (hp : 0 < (A.card:ℝ)) (hk : 2 ≤ K)
    (hd : ((A/A).card:ℝ) ≤ A.card*K) :
    ∃ B ⊆ A, (A.card:ℝ)/K^2 ≤ B.card ∧ ∃ H x, Cluster H B x (K^3) := by
  obtain ⟨x,hx,he⟩ := many_starters hp hk hd
  have hk' : 0 < K := by linarith
  let t := (A.card:ℝ) / K^2
  let B := A.filter fun y => t ≤ overlap A (x⁻¹*y)
  have ht : t ≤ A.card := div_le_self hp.le (one_le_pow₀ (by linarith))
  refine ⟨B,filter_subset _ _,he,popular A t,x,popular_one ⟨_,hx⟩ ht,
    fun _ => popular_symm,?_,?_⟩
  · intro y hy
    exact mem_filter.mpr ⟨mul_mem_mul (inv_mem_inv hx) (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  · intro n
    have hh : (A.card:ℝ) ≤ B.card * K^2 := (div_le_iff₀ (by positivity)).mp he
    refine (popular_power hp hk hd n).trans ?_
    rw [pow_succ' (K^3),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) (by decide)) (Nat.cast_nonneg _))) (by positivity)

theorem bs_group (hp : 0 < (S.card:ℝ)) (hk : 10 ≤ K)
    (hr : R ⊆ S ×ˢ S) (he : (S.card:ℝ)^2/K ≤ R.card)
    (hd : ((R.image quotKey).card:ℝ) ≤ S.card*K) :
    ∃ B ⊆ S, (S.card:ℝ)/K^68 ≤ B.card ∧ ∃ H x, Cluster H B x (K^96) := by
  have hk' : 1 ≤ K := by linarith
  have hk'' : 0 < K := by linarith
  have hs := le_mul_of_one_le_right hp.le hk'
  obtain ⟨A,ha,ha',hd'⟩ := extract hp hk hs hs hr he hd
  have hk32 : 2 ≤ K^32 := (show 2 ≤ K by linarith).trans (le_self_pow₀ hk' (by decide))
  have hd32 : ((A/A).card:ℝ) ≤ A.card*K^32 := by
    refine hd'.trans (le_trans ?_ (mul_le_mul_of_nonneg_right ha' (by positivity)))
    apply le_of_eq
    field_simp
  obtain ⟨B,hb,hb',H,x,hh⟩ := popular_cluster (lt_of_lt_of_le (by positivity) ha') hk32 hd32
  refine ⟨B,hb.trans ha,?_,H,x,by rw [← pow_mul] at hh; exact hh⟩
  refine le_trans ?_ ((div_le_div_of_nonneg_right ha' (sq_nonneg _)).trans hb')
  apply le_of_eq; field_simp

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {G X : Type*} [Group G] [DecidableEq G] [Fintype X] [MulAction G X]
    {A B S H : Finset G} {g h : G} {f a b : X → ℝ} {r K L M Z : ℝ} {n : ℕ}

def sqMass (f : X → ℝ) := ∑ x, f x ^ 2
def mass (f : X → ℝ) := ∑ x, |f x|
def corr (f b : X → ℝ) (g : G) := ∑ x, f (g • x) * b x

lemma sqMass_nn (f : X → ℝ) : 0 ≤ sqMass f := sum_nonneg fun _ _ => sq_nonneg _

lemma perm_sum (g : G) (f : X → ℝ) : ∑ x, f (g • x) = ∑ x, f x :=
  Fintype.sum_equiv (MulAction.toPerm g) _ _ fun _ => rfl

lemma corr_inv (f b : X → ℝ) (g : G) : corr f b g⁻¹ = corr b f g := by
  unfold corr
  rw [← perm_sum g (fun x => f (g⁻¹ • x) * b x)]
  simp only [inv_smul_smul,mul_comm]

lemma corr_div (f b : X → ℝ) (g h : G) :
    corr f b (g / h) = ∑ x, f (g • x) * b (h • x) := by
  unfold corr
  rw [← perm_sum h (fun x => f ((g/h) • x)*b x)]
  simp [div_eq_mul_inv,mul_smul]

lemma corr_cs (f b : X → ℝ) (g : G) : corr f b g ^ 2 ≤ sqMass f * sqMass b := by
  refine (sum_mul_sq_le_sq_mul_sq univ (fun x => f (g • x)) b).trans ?_
  rw [perm_sum g (fun x => f x ^ 2)]
  exact le_rfl

lemma self_corr_le (f : X → ℝ) (g : G) : corr f f g ≤ sqMass f := by
  nlinarith [corr_cs f f g,sqMass_nn f]

lemma pair_energy (S : Finset G) (f b : X → ℝ) :
    (∑ g ∈ S, corr f b g)^2 ≤ (∑ p ∈ S ×ˢ S, corr f f (quotKey p)) * sqMass b := by
  let w := fun x => ∑ g ∈ S, f (g • x)
  have hc : (∑ g ∈ S, corr f b g) = ∑ x, w x * b x := by
    simp only [corr,w,sum_mul]
    rw [sum_comm]
  have hd : (∑ p ∈ S ×ˢ S, corr f f (quotKey p)) = ∑ x, w x ^ 2 := by
    simp only [sum_product,quotKey,corr_div,w,sq,sum_mul,mul_sum]
    simp_rw [sum_comm (s := S) (t := (univ : Finset X))]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
  rw [hc,hd]
  exact sum_mul_sq_le_sq_mul_sq univ w b

lemma pair_lower (hr : 0 < r) (hk : 0 < K) (hb : sqMass b ≤ r*K)
    (hs : ∀ g ∈ S, r/K ≤ corr f b g) :
    S.card^2 * (r / K^3) ≤ ∑ p ∈ S ×ˢ S, corr f f (quotKey p) := by
  have h : (S.card:ℝ) * (r/K) ≤ ∑ g ∈ S, corr f b g := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum hs
  have hh := pair_energy S f b
  have hh' : 0 ≤ ∑ p ∈ S ×ˢ S, corr f f (quotKey p) := by
    rw [sum_product]
    simp only [quotKey,corr_div]
    simp_rw [sum_comm (s := S) (t := (univ : Finset X))]
    refine sum_nonneg fun x _ => ?_
    simp_rw [← mul_sum,← sum_mul]
    exact mul_self_nonneg _
  apply le_of_mul_le_mul_right _ (show 0 < r*K by positivity)
  calc
    _ = ((S.card:ℝ)*(r/K))^2 := by field_simp
    _ ≤ (∑ g ∈ S, corr f b g)^2 := by gcongr
    _ ≤ _ := hh.trans (mul_le_mul_of_nonneg_left hb hh')

variable [Fintype G]

def rich (G : Type*) [Group G] [Fintype G] [MulAction G X] (f : X → ℝ) (r K : ℝ) :=
  (univ : Finset G).filter (fun g => r/K ≤ corr f f g)

lemma mem_rich : g ∈ rich G f r K ↔ r/K ≤ corr f f g := by simp [rich]

theorem rich_step (hr : 0 < r) (hk : 10 ≤ K) (hf : sqMass f ≤ r*K) (hb : sqMass b ≤ r*K)
    (hs : ∀ g ∈ S, r/K ≤ corr f b g) :
    ∃ R ⊆ S ×ˢ S, (S.card:ℝ)^2 / K^6 ≤ R.card ∧ R.image quotKey ⊆ rich G f r (K^6) := by
  have hk' : 0 < K := by linarith
  let T := S ×ˢ S
  let good := fun p : G × G => r/K^6 ≤ corr f f (quotKey p)
  let R := T.filter good
  refine ⟨R,filter_subset _ _,?_,?_⟩
  · have hc : ∑ p ∈ T, corr f f (quotKey p) ≤ T.card * (r/K^6) + R.card * (r*K) := by
      rw [← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const]
      unfold R
      rw [sum_filter,← sum_add_distrib]
      refine sum_le_sum fun p _ => ?_
      by_cases hp : good p
      · rw [if_pos hp]
        exact ((self_corr_le f _).trans hf).trans (le_add_of_nonneg_left (by positivity))
      · rw [if_neg hp,add_zero]
        exact le_of_not_ge hp
    rw [show T = S ×ˢ S from rfl,card_product,Nat.cast_mul,← sq] at hc
    have h := (pair_lower hr hk' hb hs).trans hc
    have hh : (r/K^6) + (1/K^6)*(r*K) ≤ r/K^3 := by
      field_simp
      nlinarith [show K^2 ≤ K^3 from pow_le_pow_right₀ (by linarith) (by decide)]
    apply le_of_mul_le_mul_right _ (show 0 < r*K by positivity)
    have hh' := (mul_le_mul_of_nonneg_left hh (sq_nonneg (S.card:ℝ))).trans h
    rw [mul_add,← mul_assoc,← div_eq_mul_one_div] at hh'
    exact (le_of_add_le_add_left hh')
  · intro g hg
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    exact mem_rich.mpr (mem_filter.mp hp).2

theorem first_rich (hr : 0 < r) (hk : 10 ≤ K) (hf : sqMass f ≤ r*K) (hb : sqMass b ≤ r*K)
    (hs : ∀ g ∈ S, r/K ≤ corr f b g) (hp : 0 < (S.card:ℝ)) :
    (S.card:ℝ) / K^6 ≤ (rich G f r (K^6)).card := by
  obtain ⟨R,hR,he,hd⟩ := rich_step hr hk hf hb hs
  apply le_of_mul_le_mul_right _ hp
  rw [div_mul_eq_mul_div,← sq]
  apply he.trans
  rw [← Nat.cast_mul,← card_product]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun p => (quotKey p,p.2)) (fun p h => mem_product.mpr
    ⟨hd (mem_image_of_mem quotKey h),(mem_product.mp (hR h)).2⟩) ?_
  rintro ⟨x,y⟩ _ ⟨z,w⟩ _ h
  obtain ⟨hx,rfl⟩ := Prod.mk.inj h
  exact Prod.ext (div_left_inj.mp hx) rfl

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {G X : Type*} [Group G] [DecidableEq G] [Fintype X] [MulAction G X]
    {A B S H : Finset G} {g h : G} {f a b : X → ℝ} {r K L M Z : ℝ} {n : ℕ}

variable [Fintype G]

lemma ten_pow {K : ℝ} (hk : 10 ≤ K) {n : ℕ} (hn : n ≠ 0) : 10 ≤ K^n :=
  hk.trans (le_self_pow₀ (by linarith) hn)

theorem grow_loop (hr : 0 < r) (hk : 10 ≤ K) (hf : sqMass f ≤ r*K)
    (hz : Z ≤ L) (hu : ((rich G f r Z).card:ℝ) ≤ M) (n : ℕ)
    (hK : K^(6^n) ≤ Z)
    (hp : 0 < ((rich G f r K).card:ℝ))
    (hm : M < ((rich G f r K).card:ℝ) * L^n) :
    ∃ B ⊆ rich G f r Z, ((rich G f r K).card:ℝ)/L^68 ≤ B.card ∧
      ∃ H x, Cluster H B x (L^96) := by
  induction n generalizing K with
  | zero =>
    simp only [pow_zero,pow_one,mul_one] at hK hm
    refine False.elim (not_le.mpr hm (le_trans (Nat.cast_le.mpr (card_le_card ?_)) hu))
    exact fun g h => mem_rich.mpr ((div_le_div_of_nonneg_left hr.le (by linarith) hK).trans
      (mem_rich.mp h))
  | succ n ih =>
    rw [pow_succ',pow_mul] at hK
    have hk6 := ten_pow hk (by decide : (6:ℕ) ≠ 0)
    have hk6' : K^6 ≤ Z := (le_self_pow₀ (by linarith) (by positivity : (6:ℕ)^n ≠ 0)).trans hK
    have hk' : K ≤ K^6 := le_self_pow₀ (by linarith) (by decide)
    have hl : 10 ≤ L := hk6.trans (hk6'.trans hz)
    have hl' : 0 < L := by linarith
    by_cases hh : ((rich G f r (K^6)).card:ℝ) ≤ (rich G f r K).card*L
    · obtain ⟨R,hR,he,hd⟩ := rich_step hr hk hf hf
        (S:=rich G f r K) (fun g hg => mem_rich.mp hg)
      obtain ⟨B,hb,ht⟩ := bs_group hp hl hR
        ((div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (hk6'.trans hz)).trans he)
        ((Nat.cast_le.mpr (card_le_card hd)).trans hh)
      refine ⟨B,fun g h => mem_rich.mpr ((div_le_div_of_nonneg_left hr.le (by linarith)
        (hk'.trans hk6')).trans (mem_rich.mp (hb h))),ht⟩
    · have hh' : ((rich G f r K).card:ℝ) * L < (rich G f r (K^6)).card := lt_of_not_ge hh
      rw [pow_succ' L,← mul_assoc] at hm
      obtain ⟨B,hb,he,hd⟩ := ih hk6 (hf.trans (mul_le_mul_of_nonneg_left hk' hr.le)) hK
        (lt_trans (by positivity) hh')
        (hm.trans_le (mul_le_mul_of_nonneg_right hh'.le (by positivity)))
      exact ⟨B,hb,(div_le_div_of_nonneg_right
        ((le_mul_of_one_le_right hp.le (by linarith)).trans hh'.le) (by positivity)).trans he,hd⟩

theorem corr_group (hr : 0 < r) (hk : 10 ≤ K) (hf : sqMass f ≤ r*K) (hb : sqMass b ≤ r*K)
    (hs : ∀ g ∈ S, r/K ≤ corr b f g) (hs' : r ≤ (S.card:ℝ)) (hz : Z ≤ L)
    (hu : ((rich G f r Z).card:ℝ) ≤ r^2 * L^10) (n : ℕ)
    (hK : K^(6^(n+1)) ≤ Z) (hm : r*L^11 < L^n) :
    ∃ B ⊆ rich G f r Z, (S.card:ℝ)/L^69 ≤ B.card ∧ ∃ H x, Cluster H B x (L^96) := by
  have h₁ : 0 < (S⁻¹.card:ℝ) := by rw [card_inv]; exact hr.trans_le hs'
  have hh := first_rich hr hk hf hb (S:=S⁻¹) (by
    intro g hg
    obtain ⟨x,hx,rfl⟩ := mem_inv.mp hg
    rw [corr_inv]
    exact hs x hx) h₁
  rw [card_inv] at hh
  rw [pow_succ',pow_mul] at hK
  have hk6 := ten_pow hk (by decide : (6:ℕ) ≠ 0)
  have hl : K^6 ≤ L := ((le_self_pow₀ (by linarith)
    (by positivity : (6:ℕ)^n ≠ 0)).trans hK).trans hz
  have hl' : 0 < L := by linarith
  have hs'' := (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hl).trans hh
  have ht := (div_le_div_of_nonneg_right hs' hl'.le).trans hs''
  have ht' : r^2 * L^10 < ((rich G f r (K^6)).card:ℝ) * L^n := by
    calc
      _ = r/L * (r*L^11) := by field_simp
      _ < r/L * L^n := by gcongr
      _ ≤ _ := by gcongr
  obtain ⟨B,hB,hB',hH⟩ := grow_loop hr hk6 (hf.trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (by linarith) (by decide)) hr.le)) hz hu n hK
    (lt_of_lt_of_le (by positivity) ht) ht'
  refine ⟨B,hB,?_,hH⟩
  rw [show (S.card:ℝ)/L^69 = S.card/L/L^68 by field_simp]
  exact (div_le_div_of_nonneg_right hs'' (by positivity)).trans hB'

end Erdos89.Symmetry

end
