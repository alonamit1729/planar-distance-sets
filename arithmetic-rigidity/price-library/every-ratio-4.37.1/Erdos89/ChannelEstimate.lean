module

public import Erdos89.MatchEntropy

@[expose] public section

/-!
# Adding random variables with prescribed conditional distributions
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89

variable {Ω α β γ δ : Type*}

namespace Law

variable (p : Law Ω) {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {W : Ω → δ}
    {x : Ω} {i : α} {r : ℝ}



def branches (r : Ω → Law α) (x : Ω) := (r x).space.image (Prod.mk x)

@[simp] theorem mem_branches {r : Ω → Law α} {z : Ω × α} :
    z ∈ branches r x ↔ z.1 = x ∧ z.2 ∈ (r x).space := by
  obtain ⟨y,a⟩ := z
  simp [branches,eq_comm,and_comm]

theorem branches_sum (r : Ω → Law α) (f : Ω × α → ℝ) :
    ∑ z ∈ p.space.biUnion (branches r), f z =
      ∑ x ∈ p.space, ∑ a ∈ (r x).space, f (x,a) := by
  have hd : (p.space : Set Ω).PairwiseDisjoint (branches r) := by
    intro x _ y _ h
    apply disjoint_left.mpr
    exact fun z hx hy => h ((mem_branches.mp hx).1.symm.trans (mem_branches.mp hy).1)
  rw [sum_biUnion hd]
  apply sum_congr rfl
  intro x _
  exact sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)

def extend (r : Ω → Law α) : Law (Ω × α) where
  space := p.space.biUnion (branches r)
  wt z := p.wt z.1 * (r z.1).wt z.2
  pos z h := by
    obtain ⟨x,hx,hz⟩ := mem_biUnion.mp h
    obtain ⟨rfl,h⟩ := mem_branches.mp hz
    exact mul_pos (p.pos _ hx) ((r _).pos _ h)
  total := by
    rw [branches_sum]
    simp only [← mul_sum,total,mul_one]

variable {r₀ : Ω → Law α} {z : Ω × α}

@[simp] theorem mem_extend : z ∈ (p.extend r₀).space ↔
    z.1 ∈ p.space ∧ z.2 ∈ (r₀ z.1).space := by
  simp only [extend,mem_biUnion,mem_branches]
  aesop

theorem avg_extend (r : Ω → Law α) (f : Ω × α → ℝ) :
    (p.extend r).avg f = p.avg (fun x => (r x).avg (fun y => f (x,y))) := by
  simp only [avg,extend,branches_sum,mul_sum,mul_assoc]

theorem avg_fst (r : Ω → Law α) (f : Ω → ℝ) :
    (p.extend r).avg (fun z => f z.1) = p.avg f := by
  simp only [avg_extend,avg_const]

theorem mass_indicator (X : Ω → α) (i : α) :
    p.mass X i = p.avg (fun x => if X x = i then 1 else 0) := by
  simp only [mass,fiber,sum_filter,avg,mul_ite,mul_one,mul_zero]

@[simp] theorem mass_fst (r : Ω → Law β) (X : Ω → α) (i : α) :
    (p.extend r).mass (fun z => X z.1) i = p.mass X i := by
  rw [mass_indicator, mass_indicator]
  exact p.avg_fst r (fun x => if X x = i then 1 else 0)

@[simp] theorem ent_fst (r : Ω → Law β) (X : Ω → α) :
    (p.extend r).ent (fun z => X z.1) = p.ent X := by
  simp only [ent,p.mass_fst,p.avg_extend,avg_const]

@[simp] theorem cond_fst (r : Ω → Law γ) (X : Ω → α) (Y : Ω → β) :
    (p.extend r).cond (fun z => X z.1) (fun z => Y z.1) = p.cond X Y := by
  exact congrArg₂ (· - ·) (p.ent_fst r (joint X Y)) (p.ent_fst r Y)

theorem ent_id : p.ent id = p.avg (fun x => -log (p.wt x)) := by
  apply p.avg_congr
  intro x hx
  have he : p.fiber id x = {x} := by
    ext a
    simp only [mem_fiber,id_eq,mem_singleton]
    exact and_iff_right_of_imp (by rintro rfl; exact hx)
  simp only [mass,id_eq,he,sum_singleton]

theorem ent_extend (r : Ω → Law α) :
    (p.extend r).ent id = p.ent id + p.avg (fun x => (r x).ent id) := by
  simp only [ent_id]
  rw [← p.avg_fst r (fun x => -log (p.wt x)),← p.avg_extend r (fun z => -log ((r z.1).wt z.2)),
    ← avg_add]
  apply avg_congr
  intro z hz
  obtain ⟨hx,ha⟩ := p.mem_extend.mp hz
  change -log (p.wt z.1*(r z.1).wt z.2) = _
  rw [log_mul (p.pos _ hx).ne' ((r z.1).pos _ ha).ne']
  abel

theorem kernel_entropy (r : Ω → Law α) :
    (p.extend r).cond Prod.snd Prod.fst = p.avg (fun x => (r x).ent id) := by
  have he : (p.extend r).ent Prod.fst = p.ent id := p.ent_fst r id
  rw [cond,ent_swap,he]
  change (p.extend r).ent id - _ = _
  rw [ent_extend,add_sub_cancel_left]

end Law
end Erdos89

end

/-!
# Entropy under a shift depending on an observed label
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89

variable {Ω α β γ δ : Type*}

namespace Law

variable (p : Law Ω) {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {W : Ω → δ}
    {x : Ω} {i : α} {r : ℝ}



theorem entropy_of_injective {X : Ω → α} (h : Function.Injective X) :
    p.ent X = p.ent id := p.ent_congr (by simp [h.eq_iff])

theorem cond_congr {X' : Ω → γ}
    (h : ∀ x ∈ p.space, ∀ y ∈ p.space, Y x = Y y → (X x = X y ↔ X' x = X' y)) :
    p.cond X Y = p.cond X' Y := by
  apply congrArg (· - p.ent Y)
  apply p.ent_congr
  intro x hx y hy
  simp only [joint,Prod.mk.injEq]
  exact ⟨fun ⟨hx',he⟩ => ⟨(h _ hx _ hy he).mp hx',he⟩,
    fun ⟨hx',he⟩ => ⟨(h _ hx _ hy he).mpr hx',he⟩⟩

theorem det_cond {X' : Ω → γ}
    (h : ∀ x ∈ p.space, ∀ y ∈ p.space, Y x = Y y → X x = X y → X' x = X' y) :
    p.cond X' Y ≤ p.cond X Y := by
  refine sub_le_sub ?_ le_rfl
  exact p.ent_mono fun x hx y hy e =>
    Prod.ext (h _ hx _ hy (Prod.mk.inj e).2 (Prod.mk.inj e).1) (Prod.mk.inj e).2

theorem cond_kernel {r : Ω → Law α} (F : β → Law α) (Y : Ω → β)
    (hr : ∀ x ∈ p.space, r x = F (Y x)) :
    (p.extend r).cond Prod.snd (fun z => Y z.1) = p.avg (fun x => (r x).ent id) := by
  have hb := (p.extend r).cond_mono (Y:=Prod.fst) (Z:=fun z => Y z.1) Prod.snd
    (fun _ _ _ _ e => congrArg Y e)
  rw [p.kernel_entropy] at hb
  refine le_antisymm ?_ hb
  have hh := (p.extend r).cond_coding (X:=Prod.snd) (Y:=fun z => Y z.1)
    (F:=fun a j => (F j).wt a) zero_lt_one
  rw [log_one] at hh
  refine (hh ?_ ?_).trans ?_
  · intro z hz
    obtain ⟨hx,ha⟩ := p.mem_extend.mp hz
    rw [← hr _ hx]
    exact (r z.1).pos _ ha
  · intro j _
    rw [← (F j).total]
    apply sum_le_sum_of_subset_of_nonneg _ (fun a ha _ => ((F j).pos _ ha).le)
    intro a ha
    obtain ⟨z,hz,rfl,rfl⟩ := (p.extend r).mem_after.mp ha
    obtain ⟨hx,ha⟩ := p.mem_extend.mp hz
    rw [← hr _ hx]
    exact ha
  rw [zero_add,avg_extend]
  apply le_of_eq
  apply p.avg_congr
  intro x hx
  dsimp only
  rw [← hr _ hx,ent_id]

theorem entropy_kernel {r : Ω → Law α} (F : β → Law α) (Y : Ω → β)
    (hr : ∀ x ∈ p.space, r x = F (Y x)) :
    (p.extend r).ent (fun z => (z.2,Y z.1)) =
      p.ent Y + p.avg (fun x => (r x).ent id) := by
  exact (chain _ Prod.snd (fun z => Y z.1)).trans
    (congrArg₂ (· + ·) (p.ent_fst r _) (p.cond_kernel F Y hr))

theorem shift_cond [AddCommGroup α] (r : Ω → Law α) (X : Ω → α) (Y : Ω → β)
    (F : β → Law α) (hr : ∀ x ∈ p.space, r x = F (Y x)) :
    p.cond X Y ≤ (p.extend r).cond (fun z => X z.1+z.2) (fun z => Y z.1) := by
  let q := p.extend r
  let U := fun z : Ω × α => X z.1 + z.2
  let V := fun z : Ω × α => Y z.1
  have ha : q.ent (joint Prod.snd (joint U V)) =
      q.ent (fun z => (z.2,joint X Y z.1)) := by
    apply q.ent_congr
    intro x _ y _
    simp only [joint,U,V,Prod.mk.injEq]
    by_cases h : x.2 = y.2 <;> simp [h]
  have he := p.entropy_kernel (r:=r) (fun j : α × β => F j.2) (joint X Y) hr
  have hk := p.cond_kernel F Y hr
  have hu := q.cond_mono Prod.snd (Y:=joint U V) (Z:=V)
    (fun _ _ _ _ e => congrArg Prod.snd e)
  rw [cond,ha,he,hk] at hu
  change _ ≤ q.ent (joint U V) - q.ent V
  rw [show q.ent V = p.ent Y from p.ent_fst _ _,cond]
  linarith

end Law
end Erdos89

end

/-!
# Two observations of an integer grid label

Draw Y by adding independent noise. The second shift may depend on Y
and the rounded motion label V, and is applied to the original fine
label F. The resulting joint entropy has a direct lower bound, without
a continuity estimate for entropy or a boundary exception.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Law

namespace Noise

variable {Ω α β γ δ : Type*} [AddCommGroup α]
    (p : Law Ω) (F : Ω → α) (v : Law α) (Q : γ → α → Law α)
    (V : Ω → γ) (C : Ω → β)


def first := p.extend (fun _ => v)

def y (z : Ω × α) := F z.1 + z.2

def kernel (z : Ω × α) := Q (V z.1) (y F z)

def second := (first p v).extend (kernel F Q V)

def k (z : (Ω × α) × α) := F z.1.1 + z.2

def out (z : (Ω × α) × α) := (y F z.1,k F z)

omit [AddCommGroup α] in
@[simp] theorem mem_first {z : Ω × α} :
    z ∈ (first p v).space ↔ z.1 ∈ p.space ∧ z.2 ∈ v.space := p.mem_extend

@[simp] theorem mem_second {z : (Ω × α) × α} :
    z ∈ (second p F v Q V).space ↔ z.1 ∈ (first p v).space ∧ z.2 ∈ (kernel F Q V z.1).space :=
  (first p v).mem_extend

omit [AddCommGroup α] in
theorem ent_first (X : Ω → β) : (first p v).ent (fun z => X z.1) = p.ent X :=
  p.ent_fst _ _

theorem ent_second (X : Ω × α → β) :
    (second p F v Q V).ent (fun z => X z.1) = (first p v).ent X :=
  (first p v).ent_fst _ _

theorem avg_second (f : Ω × α → β) (g : β → ℝ) :
    (second p F v Q V).avg (fun z => g (f z.1)) = (first p v).avg (fun z => g (f z)) :=
  (first p v).avg_fst _ (fun z => g (f z))

theorem first_cost :
    (first p v).cond (y F) Prod.fst = v.ent id := by
  have h := p.kernel_entropy (fun _ => v)
  rw [avg_const] at h
  apply Eq.trans _ h
  apply cond_congr
  intro a _ b _ e
  simp [y,e]

theorem ent_exact :
    (second p F v Q V).cond (out F) (fun z => z.1.1) =
      v.ent id + (first p v).avg (fun z => (kernel F Q V z).ent id) := by
  let r := second p F v Q V
  have h₁ : r.ent (joint (out F) (fun z => z.1.1)) = r.ent id := by
    apply r.entropy_of_injective
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨x,y'⟩,d⟩ h
    simp only [joint,out,y,k,Prod.mk.injEq] at h
    rcases h with ⟨⟨h₁,h₂⟩,rfl⟩
    rw [add_left_cancel h₁,add_left_cancel h₂]
  have h₂ : r.ent (fun z => z.1.1) = p.ent id :=
    (ent_second p F v Q V Prod.fst).trans (ent_first p v id)
  rw [cond,h₁,h₂,show r.ent id = _ from (first p v).ent_extend (kernel F Q V),
    show (first p v).ent id = _ from p.ent_extend (fun _ => v),p.avg_const]
  abel

theorem second_gain :
    (first p v).cond (fun z => F z.1) (joint (y F) (fun z => (C z.1,V z.1))) ≤
      (second p F v Q V).cond (k F) (fun z => y F z.1) := by
  let D := joint (y F) (fun z => (C z.1,V z.1))
  apply le_trans ((first p v).shift_cond (kernel F Q V) (fun z => F z.1) D
    (fun j => Q j.2.2 j.1) (by intros; rfl))
  exact cond_mono _ _ (fun _ _ _ _ e => (Prod.mk.inj e).1)

theorem first_gain :
    p.cond F (joint C V) + v.ent id ≤
      (first p v).cond (y F) (fun z => C z.1) +
      (first p v).cond (fun z => F z.1) (joint (y F) (fun z => (C z.1,V z.1))) := by
  let r := first p v
  let X := fun z : Ω × α => F z.1
  let D := fun z : Ω × α => (C z.1,V z.1)
  have h₁ := r.cond_inter X D (y F)
  have he : r.cond X (joint D (y F)) = r.cond X (joint (y F) D) := by
    apply r.cond_eq <;> intro a _ b _ e <;> exact Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1
  rw [he] at h₁
  have h₂ := r.cond_mono (y F) (Y:=D) (Z:=fun z => C z.1)
    (fun _ _ _ _ e => (Prod.mk.inj e).1)
  have h₃ : v.ent id ≤ r.cond (y F) (joint X D) :=
    (first_cost p F v).symm.trans_le (r.cond_mono (y F) (Y:=Prod.fst) (Z:=joint X D)
      (fun _ _ _ _ e => congrArg (joint F (joint C V)) e))
  rw [show r.cond X D = p.cond F (joint C V) from p.cond_fst (fun _ => v) F (joint C V)] at h₁
  exact (add_le_add le_rfl h₃).trans (by rw [← h₁,add_comm]; exact add_le_add h₂ le_rfl)

/-- Only the relative entropy deficit inside the coarse cell is lost. -/
theorem ent_lower {d : ℝ}
    (hd : (first p v).cond (y F) (fun z => C z.1) ≤ p.cond F (joint C V) + d) :
    (first p v).ent (y F) + v.ent id - d ≤ (second p F v Q V).ent (out F) := by
  let r := second p F v Q V
  let Y := fun z : (Ω × α) × α => y F z.1
  have he : r.ent (out F) = (first p v).ent (y F) + r.cond (k F) Y := by
    change r.ent (joint Y (k F)) = _
    rw [r.ent_swap,r.chain,show r.ent Y = _ from ent_second p F v Q V (y F)]
  rw [he]
  linarith only [hd,first_gain p F v V C,second_gain p F v Q V C]

end Noise
end Erdos89.Law

end

/-!
# A dual test for the smoothing channel

A test uses an arbitrary reference weight at each observed pair of
labels. The contribution of the small noise to the conditional entropy
then cancels by a pointwise inequality.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Law

namespace Noise

variable {Ω α β γ δ : Type*} [AddCommGroup α]
    (p : Law Ω) (F : Ω → α) (v : Law α) (Q : γ → α → Law α)
    (V : Ω → γ) (C : Ω → β)


def cost (F : Ω → α) (Q : γ → α → Law α) (V : Ω → γ) (z : (Ω × α) × α) :=
  -log ((kernel F Q V z.1).wt z.2)

theorem channel_cost :
    (second p F v Q V).cond (out F) (fun z => z.1.1) =
      v.ent id + (second p F v Q V).avg (cost F Q V) := by
  rw [ent_exact,second,avg_extend]
  simp only [cost,ent_id]

/-- Dual estimate for the conditional output entropy. Only the observed
weights and the sum over possible outputs of the reference are relevant. -/
theorem dual (G : Ω → δ) (W : (Ω × α) × α → ℝ) (gain : Ω × α → ℝ)
    (R : α × α → δ → ℝ) {B : ℝ} (hB : 0 < B)
    (hR : ∀ g ∈ p.values G,
      ∑ i ∈ (second p F v Q V).after (out F) (fun z => G z.1.1) g, R i g ≤ B)
    (hw : ∀ z ∈ (second p F v Q V).space, 0 < W z)
    (hp : ∀ z ∈ (second p F v Q V).space,
      exp (gain z.1) * ((kernel F Q V z.1).wt z.2)^2 ≤
        R (out F z) (G z.1.1) * W z ^ 2) :
    (second p F v Q V).cond (out F) (fun z => G z.1.1) + (first p v).avg gain +
        2*v.ent id ≤ log B +
      2*((second p F v Q V).cond (out F) (fun z => z.1.1) +
          (second p F v Q V).avg (fun z => log (W z))) := by
  let r := second p F v Q V
  let J := fun z : (Ω × α) × α => G z.1.1
  let L := fun z => -log (R (out F z) (J z))
  have hq (z) (hz : z ∈ r.space) : 0 < (kernel F Q V z.1).wt z.2 :=
    (kernel F Q V z.1).pos _ ((mem_second p F v Q V).mp hz).2
  have ht (z) (hz : z ∈ r.space) : 0 < R (out F z) (J z) :=
    pos_of_mul_pos_left ((mul_pos (exp_pos _) (pow_pos (hq _ hz) _)).trans_le (hp _ hz))
      (sq_nonneg _)
  have hc : r.cond (out F) J ≤ log B + r.avg L := by
    apply r.cond_coding (F:=R) hB ht
    intro g hg
    apply hR
    obtain ⟨z,hz,rfl⟩ := r.mem_values.mp hg
    exact p.val_mem G ((mem_first p v).mp ((mem_second p F v Q V).mp hz).1).1
  have he : r.avg L + (first p v).avg gain ≤
      2*(r.avg (cost F Q V) + r.avg (fun z => log (W z))) := by
    rw [← (first p v).avg_fst (kernel F Q V) gain]
    change r.avg L + r.avg (fun z => gain z.1) ≤ _
    rw [← r.avg_add,← r.avg_add,← r.avg_mul]
    apply r.avg_mono
    intro z hz
    have hl := log_le_log (mul_pos (exp_pos _) (pow_pos (hq _ hz) _)) (hp _ hz)
    change _ ≤ log (R (out F z) (J z) * W z ^ 2) at hl
    rw [log_mul (exp_pos _).ne' (pow_pos (hq _ hz) _).ne',log_exp,
      log_mul (ht _ hz).ne' (pow_pos (hw _ hz) _).ne',log_pow,log_pow] at hl
    push_cast at hl
    change -log (R (out F z) (J z)) + _ ≤ 2*(-log ((kernel F Q V z.1).wt z.2) + _)
    linarith only [hl]
  rw [channel_cost]
  linarith only [hc,he]

end Noise
end Erdos89.Law

end

/-!
# The integrated incidence bound for two discrete observations
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Motion
open Law Law.Noise

variable {α β γ : Type*} [AddCommGroup α] {P : Finset ℂ} {H C b h d e : ℝ} {N : ℕ}
    {p : Law Comparison} {F : Comparison → α} {v : Law α}
    {Q : γ → α → Law α} {V : Comparison → γ} {J : Comparison → β}
    {u : α × α → Segment → ℝ} {R : α × α → Motion → ℝ} {s : Comparison × α → ℝ}


def loss (n N : ℕ) (C t : ℝ) :=
  log (fee n N C) + log (16*C*n^3*L n) + 3*log n - 2*t

theorem SparseCount.integrated (hC : SparseCount C) (hc : 0 < C)
    (hh : 2 ≤ H) (hn : 0 < P.card) (hz : p.space ⊆ all P)
    (ha : ∀ x ∈ p.space, Middle P H (ofPair x))
    (hn' : exp (6*(N:ℝ)) ≤ H) (hb : 0 < b)
    (hd : (Noise.first p v).cond (y F) (fun z => J z.1) ≤ p.cond F (joint J V) + d)
    (hu : ∀ i ∈ (Noise.second p F v Q V).values (out F),
      ∀ a ∈ P ×ˢ P, b ≤ u i a ∧ u i a ≤ b*exp N)
    (hs : ∑ i ∈ (Noise.second p F v Q V).values (out F), fourth P (u i) ≤
      P.card^2 * exp (v.ent id+h))
    (hR : ∀ g ∈ p.values ofPair,
      ∑ i ∈ (Noise.second p F v Q V).after (out F) (fun z => ofPair z.1.1) g, R i g ≤ exp e)
    (hp : ∀ z ∈ (Noise.second p F v Q V).space,
      exp (s z.1 - v.ent id) * ((kernel F Q V z.1).wt z.2)^2 ≤
        R (out F z) (ofPair z.1.1) * ((u (out F z) (left z.1.1))^3)^2) :
    (Noise.first p v).ent (y F)/2 + (Noise.first p v).avg s ≤
      loss P.card N C (p.ent id) + e + d/2 + 3*h/2 := by
  let r := Noise.second p F v Q V
  let Z := fun z : (Comparison × α) × α => z.1.1
  have hz' (z) (hz : z ∈ r.space) : Z z ∈ p.space :=
    ((mem_first p v).mp ((mem_second p F v Q V).mp hz).1).1
  have hx (z) (h : z ∈ r.space) : Z z ∈ all P := hz (hz' z h)
  have h₁ := hC.channel (Z:=Z) hc hh hn hx (fun z h => ha _ (hz' z h))
    hn' hb hu (by positivity) hs
  have hw (z) (h : z ∈ r.space) : 0 < (u (out F z) (left z.1.1))^3 :=
    pow_pos (hb.trans_le (hu _ (r.val_mem _ h) _
      (mem_matchesOf.mp (left_mem (hx z h))).1).1) _
  have h₂ := Noise.dual p F v Q V ofPair (fun z => (u (out F z) (left z.1.1))^3)
    (fun z => s z - v.ent id) R (exp_pos e) hR hw hp
  have h₃ := Noise.ent_lower p F v Q V J hd
  have he : r.ent Z = p.ent id :=
    (ent_second p F v Q V Prod.fst).trans (ent_first p v id)
  rw [he,log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp] at h₁
  rw [log_exp,avg_sub,avg_const] at h₂
  push_cast at h₁
  unfold loss
  simp only [Z,Function.comp_def] at h₁
  linarith only [h₁,h₂,h₃]

end Erdos89.Motion

end
