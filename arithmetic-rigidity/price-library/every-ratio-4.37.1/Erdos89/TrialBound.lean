module

public import Erdos89.ProductChannel

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

open Law
variable {Ω γ α : Type}

open Law.Noise
variable [Fintype γ]

variable {L : ChartGrid K ι} {D : Widths} {o : γ → ℕ}

namespace Widths

theorem expanded_card (D : Widths) (hi : Fintype.card ι ≤ 4) :
    ((tileCube ι (D.R + 2*D.U)).card:ℝ) ≤ exp D.δ * D.V ι := by
  have he : 4*(D.U:ℝ) + 1 ≤ D.E := by
    have h := D.Uhi
    unfold E
    cap_bound
    rw [max_eq_left (by linarith [D.wp])]
    linarith [D.wide,D.high]
  have hp : 0 < D.E := exp_pos _
  apply le_trans _ (D.expand hi)
  rw [tileCube_card]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _) _

end Widths

namespace Ticket

variable (B : Ticket L D)

theorem narrow_weight {y x f : Tile ι} (he : ‖point (x-y)‖ ≤ (D.R:ℝ)+D.U)
    (hp : B.weight y (x-f) ^ 4 ≠ 0) :
    y-f ∈ tileCube ι (D.R + 2*D.U) := by
  have hh := (B.weight_nn y (x-f)).lt_of_ne fun hz => hp (by rw [← hz]; norm_num)
  obtain ⟨z,hz,h₀⟩ := L.energy_range D (B.test y) hh
  have hu := mem_tileCube.mp (ChartGrid.in_second (B.ready y) hz h₀)
  rw [mem_tileCube,show y-f = (x-f)-(x-y) by abel,point_sub]
  push_cast
  exact (norm_sub_le_of_le hu he).trans (by linarith)

theorem fourth (f : Tile ι) (F : Finset (Tile ι × Tile ι))
    (hf : ∀ z ∈ F, ‖point (z.2-z.1)‖ ≤ (D.R:ℝ)+D.U) :
    ∑ z ∈ F, B.weight z.1 (z.2-f)^4 ≤ exp D.δ * D.V ι := by
  let E := F.filter fun z => z.1-f ∈ tileCube ι (D.R+2*D.U)
  have he : ∑ z ∈ E, B.weight z.1 (z.2-f)^4 = ∑ z ∈ F, B.weight z.1 (z.2-f)^4 :=
    Finset.sum_filter_of_ne (fun z hz h => B.narrow_weight (hf z hz) h)
  let Y := E.image Prod.fst
  have hc : Y.card ≤ (tileCube ι (D.R+2*D.U)).card := by
    apply Finset.card_le_card_of_injOn (fun y => y-f)
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hz).2
    exact fun _ _ _ _ h => sub_left_inj.mp h
  rw [← he,← Finset.sum_fiberwise_of_maps_to
    (show ∀ z ∈ E, z.1 ∈ Y from fun z hz => Finset.mem_image_of_mem Prod.fst hz)]
  apply le_trans _ ((Nat.cast_le.mpr hc).trans (D.expanded_card L.size))
  conv_rhs => rw [← mul_one (Y.card:ℝ),← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro y _
  let Z := E.filter fun z => z.1 = y
  let g := fun z : Tile ι × Tile ι => z.2-f
  have hi : InjOn g (Z:Set (Tile ι × Tile ι)) := by
    intro z hz w hw h
    exact Prod.ext ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm)
      (sub_left_inj.mp h)
  apply le_trans _ (B.weight_budget y (Z.image g))
  rw [Finset.sum_image hi]
  exact Finset.sum_le_sum fun z hz => by rw [(Finset.mem_filter.mp hz).2]

end Ticket

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

open Law
variable {Ω γ α : Type}

open Law.Noise
variable [Fintype γ]

variable {L : ChartGrid K ι} {D : Widths} {o : γ → ℕ}

namespace Policy
variable (B : Policy L D o)

theorem intensity_budget (f : Panel γ ι) (F : Finset (Output γ ι))
    (h : ∀ z ∈ F, ∀ i, ‖point (z.2 i-z.1 i)‖ ≤ (D.R:ℝ)+D.U) :
    ∑ z ∈ F, B.intensity z f^4 ≤ exp ((D.firstLaw γ ι).ent id + Fintype.card γ*D.δ) := by
  have hp := D.Vp ι
  have he : exp ((D.firstLaw γ ι).ent id + Fintype.card γ*D.δ) =
      (exp D.δ * D.V ι)^Fintype.card γ := by
    rw [D.entropy,add_comm,exp_add,exp_nat_mul,exp_nat_mul,exp_log hp,mul_pow]
  rw [he]
  simp only [intensity,← Finset.prod_pow]
  apply path_sum F o pick _ (by positivity) (fun _ _ _ _ he' => pick_inj he')
  intro i z _ E hE hx
  let g := fun w : Tile ι × Tile ι => (B.get i z.1).weight w.1 (w.2-f i)^4
  refine ⟨g,?_,fun _ _ => pow_nonneg ((B.get i z.1).weight_nn _ _) _,?_⟩
  · intro w hw
    rw [B.get_eq (z:=w.1) (w:=z.1) (fun j hj => congrArg Prod.fst (hx w hw j hj))]
    rfl
  apply (B.get i z.1).fourth (f i)
  intro v hv
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  exact h w (hE hw) i

def clipped (N : ℕ) (z : Output γ ι) (f : Panel γ ι) :=
  max (exp (-(N:ℝ))) (B.intensity z f)

theorem clipped_range (N : ℕ) (z : Output γ ι) (f : Panel γ ι) :
    exp (-(N:ℝ)) ≤ B.clipped N z f ∧ B.clipped N z f ≤ exp (-(N:ℝ))*exp N := by
  rw [← exp_add,neg_add_cancel,exp_zero]
  exact ⟨le_max_left _ _,max_le (exp_le_one_iff.mpr (by simp)) (B.intensity_le _ _)⟩

theorem clipped_budget (f : Panel γ ι) (F : Finset (Output γ ι))
    (h : ∀ z ∈ F, ∀ i, ‖point (z.2 i-z.1 i)‖ ≤ (D.R:ℝ)+D.U)
    {N : ℕ} (hN : (F.card:ℝ) ≤ exp N) :
    ∑ z ∈ F, B.clipped N z f^4 ≤
      exp ((D.firstLaw γ ι).ent id + (1+Fintype.card γ*D.δ)) := by
  have hs (z : Output γ ι) : B.clipped N z f ^ 4 ≤
      exp (-(N:ℝ))^4 + B.intensity z f^4 := by
    unfold clipped
    rcases max_choice (exp (-(N:ℝ))) (B.intensity z f) with he|he <;> rw [he] <;>
      linarith only [pow_nonneg (B.intensity_nn z f) 4,pow_nonneg (exp_pos (-(N:ℝ))).le 4]
  have hc : (F.card:ℝ)*exp (-(N:ℝ))^4 ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_right hN (by positivity))
    rw [← exp_nat_mul,← exp_add,exp_le_one_iff]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) N]
  apply le_trans (Finset.sum_le_sum fun z _ => hs z)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  apply le_trans (add_le_add hc (B.intensity_budget f F h))
  rw [show ∀ x y : ℝ, x + (1+y) = 1+(x+y) by intros; ring,exp_add 1]
  have hu := one_le_exp_iff.mpr (add_nonneg ((D.firstLaw γ ι).ent_nonneg id)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card γ)) D.dp.le))
  nlinarith only [hu,Real.exp_one_gt_d9]

end Policy

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

open Law
variable {Ω γ α : Type}

open Law.Noise
variable [Fintype γ]

variable {L : ChartGrid K ι} {D : Widths} {o : γ → ℕ}

open Motion
variable {β : Type} {p : Law Comparison} {f : ℂ → Stream γ ι}
    {t : Motion → γ → K} {V : Comparison → β}

def paired (f : ℂ → Stream γ ι) (a : Segment) : Panel γ ι :=
  fun i => (f a.1 i, f a.2 i)

def fine (f : ℂ → Stream γ ι) (x : Comparison) := paired f (left x)

structure Trial (L : ChartGrid K ι) (D : Widths) (o : γ → ℕ) (p : Law Comparison)
    (f : ℂ → Stream γ ι) (t : Motion → γ → K) (V : Comparison → β) : Prop where
  ordered : Function.Injective o
  regular : ∀ x ∈ p.space, ∀ i, L.Regular D (t (ofPair x) i)
  code : ∀ x ∈ p.space, ∀ z ∈ p.space, V x = V z →
    ∀ i, ‖t (ofPair x) i - t (ofPair z) i‖ ≤ exp (-2000*D.k)
  motion : ∀ x ∈ p.space, ∀ z ∈ p.space, ofPair x = ofPair z →
    ∀ i, (∀ j, o j < o i → ‖point (fine f x j - fine f z j)‖ ≤ 2*D.R) →
      ‖normal (t (ofPair x) i) (L.center (fine f x i - fine f z i))‖ ≤ exp (5*D.k)

namespace Trial

variable (h : Trial L D o p f t V)
include h

theorem representatives :
    ∃ u : β → γ → K, (∀ j i, ‖u j i‖ ≤ D.L) ∧
      ∀ z ∈ p.space, ∀ i, Coded D (t (ofPair z) i) (u (V z) i) := by
  have he (j : β) : ∃ u : γ → K, (∀ i, ‖u i‖ ≤ D.L) ∧
      ∀ z ∈ p.space, V z = j → ∀ i, Coded D (t (ofPair z) i) (u i) := by
    by_cases hj : j ∈ p.values V
    · obtain ⟨x,hx,rfl⟩ := p.mem_values.mp hj
      exact ⟨t (ofPair x),fun i => (h.regular x hx i).norm,fun z hz he i =>
        ⟨(h.regular _ hz i).norm,(h.regular _ hx i).norm,h.code _ hz _ hx he i⟩⟩
    exact ⟨0,fun i => by rw [Pi.zero_apply,norm_zero]; exact (exp_pos _).le,
      fun z hz he => False.elim (hj (p.mem_values.mpr ⟨z,hz,he⟩))⟩
  choose u hu he' using he
  exact ⟨u,hu,fun z hz => he' _ z hz rfl⟩

theorem predict :
    ∃ b : Motion → γ → Panel γ ι → Row K,
      ∀ z ∈ (first p (D.firstLaw γ ι)).space, ∀ i,
      ‖L.off (t (ofPair z.1) i) (b (ofPair z.1) i (before o i (y (fine f) z)))
        (fine f z.1 i)‖ ≤ D.S*exp (-500*D.k) := by
  let q := first p (D.firstLaw γ ι)
  let obs := fun (i : γ) (z : Comparison × Panel γ ι) => before o i (y (fine f) z)
  have aux (g : Motion) (i : γ) (a : Panel γ ι) : ∃ b : Row K,
      ∀ z ∈ q.space, ofPair z.1 = g → obs i z = a →
      ‖L.off (t (ofPair z.1) i) b (fine f z.1 i)‖ ≤ D.S*exp (-500*D.k) := by
    let P := fun z : Comparison × Panel γ ι =>
      z ∈ q.space ∧ ofPair z.1 = g ∧ obs i z = a
    by_cases hv : ∃ w, P w
    · obtain ⟨w,hw,rfl,rfl⟩ := hv
      obtain ⟨hw,hv⟩ := (mem_first p (D.firstLaw γ ι)).mp hw
      refine ⟨normal (t (ofPair w.1) i) (L.center (fine f w.1 i)),?_⟩
      intro z hz he hu
      obtain ⟨hz,hv'⟩ := (mem_first p (D.firstLaw γ ι)).mp hz
      rw [ChartGrid.off,← he,← map_sub,← L.center_sub]
      apply le_trans (h.motion _ hz _ hw he i _) Coded.small
      intro j hj
      have hh : fine f z.1 j + z.2 j = fine f w.1 j + w.2 j :=
        (before_eq o).mp hu j hj
      rw [show fine f z.1 j - fine f w.1 j = w.2 j - z.2 j by
        apply sub_eq_sub_iff_add_eq_add.mpr; rw [hh,add_comm],point_sub,two_mul]
      exact norm_sub_le_of_le (mem_tileCube.mp (D.first_mem.mp hv j))
        (mem_tileCube.mp (D.first_mem.mp hv' j))
    exact ⟨0,fun z hz hg ha => False.elim (hv ⟨z,hz,hg,ha⟩)⟩
  choose b hb using aux
  exact ⟨b,fun z hz i => hb _ _ _ z hz rfl rfl⟩

end Trial

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

open Law
variable {Ω γ α : Type}

open Law.Noise
variable [Fintype γ]

variable {L : ChartGrid K ι} {D : Widths} {o : γ → ℕ}

open Motion
variable {β : Type} {p : Law Comparison} {f : ℂ → Stream γ ι}
    {t : Motion → γ → K} {V : Comparison → β}

namespace Trial
variable (h : Trial L D o p f t V)

def Capacity (D : Widths) (p : Law Comparison) (f : ℂ → Stream γ ι) (N : ℕ) :=
  ∀ F : Finset (Output γ ι),
    (∀ z ∈ F, ∃ x ∈ p.space, ∃ v ∈ panels γ ι D.R, ∃ a ∈ panels γ ι D.U,
      z = (fine f x+v, fine f x+a)) → (F.card:ℝ) ≤ exp N

theorem aggregate (B : Policy L D o) (P : Finset ℂ) (F : Finset (Output γ ι))
    {N : ℕ} (hN : (F.card:ℝ) ≤ exp N)
    (hh : ∀ z ∈ F, ∀ i, ‖point (z.2 i-z.1 i)‖ ≤ (D.R:ℝ)+D.U)
    (f : ℂ → Stream γ ι) :
    ∑ z ∈ F, fourth P (fun a => B.clipped N z (paired f a)) ≤
      P.card^2 * exp ((D.firstLaw γ ι).ent id + (1+Fintype.card γ*D.δ)) := by
  simp only [fourth]
  rw [Finset.sum_comm]
  have hh' := Finset.sum_le_card_nsmul (P ×ˢ P) _ _
    (fun a _ => B.clipped_budget (paired f a) F hh hN)
  rwa [Finset.card_product,nsmul_eq_mul,Nat.cast_mul,← sq] at hh'

include h

theorem lower {A : Menu K} {c : ℝ} (hg : BlockGap A D.L D.δ c) (hA : A.Fits D.L) :
    ∃ B : Policy L D o,
      (∀ z ∈ (first p (D.firstLaw γ ι)).space, ∀ i,
        0 < (B.get i (y (fine f) z)).cost (y (fine f) z i) (t (ofPair z.1) i)) ∧
      Fintype.card γ * c ≤
        (first p (D.firstLaw γ ι)).ent (y (fine f))/2 +
        (first p (D.firstLaw γ ι)).avg (fun z => B.total (y (fine f) z) (t (ofPair z.1))) +
        Fintype.card γ * (D.W/D.L) + p.info Scale.Sample.source Scale.Sample.target := by
  obtain ⟨B,h₁,h₂⟩ := Policy.choose hg hA (p:=first p (D.firstLaw γ ι))
    (s:=fun z => t (ofPair z.1))
    (fun z hz => h.regular _ ((mem_first _ _).mp hz).1) h.ordered (y (fine f))
  refine ⟨B,h₁,h₂.trans (add_le_add le_rfl ?_)⟩
  exact noise_info D p (fine f) _ _ (fun _ _ _ _ he => congrArg f he)
    (fun _ _ _ _ he => congrArg f he)

theorem upper {P : Finset ℂ} {H C d : ℝ} {N : ℕ}
    (hC : SparseCount C) (hc : 0 < C) (hh : 2 ≤ H) (hn : 0 < P.card)
    (hz : p.space ⊆ Motion.all P) (ha : ∀ x ∈ p.space, Middle P H (ofPair x))
    (hn' : exp (6*(N:ℝ)) ≤ H) (hN : Capacity D p f N)
    {α : Type} (J : Comparison → α)
    (hd : (first p (D.firstLaw γ ι)).cond (y (fine f)) (fun z => J z.1) ≤
      p.cond (fine f) (joint J V) + d)
    (B : Policy L D o) (hB : ∀ z ∈ (first p (D.firstLaw γ ι)).space, ∀ i,
        0 < (B.get i (y (fine f) z)).cost (y (fine f) z i) (t (ofPair z.1) i)) :
    (first p (D.firstLaw γ ι)).ent (y (fine f))/2 +
        (first p (D.firstLaw γ ι)).avg (fun z => B.total (y (fine f) z) (t (ofPair z.1))) ≤
      loss P.card N C (p.ent id) + Fintype.card γ * (19*D.δ) + d/2 +
        3*(1+Fintype.card γ*D.δ)/2 := by
  obtain ⟨u,hu,hc'⟩ := h.representatives
  obtain ⟨b,hb⟩ := h.predict
  let Q := fun j => B.law (hu j)
  let v := D.firstLaw γ ι
  let F := fine f
  let r := second p F v Q V
  let s := fun z => B.total (y F z) (t (ofPair z.1))
  let R := fun z g => B.response (t g) (b g) z
  have step (z) (h' : z ∈ r.space) :
      Policy.Possible L D o (t (ofPair z.1.1)) (b (ofPair z.1.1)) (out F z) ∧
      exp (s z.1 - v.ent id) * (kernel F Q V z.1).wt z.2 ^ 2 ≤
        R (out F z) (ofPair z.1.1) * (B.intensity (out F z) (F z.1.1)^3)^2 := by
    obtain ⟨hy,hk⟩ := (mem_second p F v Q V).mp h'
    obtain ⟨hx,hv⟩ := (mem_first p v).mp hy
    exact B.product_step (hc' _ hx) hv hk (hB _ hy) _ (hb _ hy)
  apply hC.integrated (N:=N) (V:=V) (J:=J) (s:=s) (Q:=Q) (R:=R)
    (u:=fun z a => B.clipped N z (paired f a)) hc hh hn hz ha hn' (exp_pos (-(N:ℝ))) hd
  · exact fun _ _ _ _ => B.clipped_range _ _ _
  · apply aggregate B P _ (hN _ ?_) _ f
    · intro z hz'
      obtain ⟨w,hw,rfl⟩ := r.mem_values.mp hz'
      obtain ⟨hy,hk⟩ := (mem_second p F v Q V).mp hw
      obtain ⟨hx,hv⟩ := (mem_first p v).mp hy
      exact ⟨_,hx,_,hv,_,B.draw_bound (hu:=hu (V w.1.1)) (z:=y F w.1) hk,rfl⟩
    intro z hz' i
    obtain ⟨w,hw,rfl⟩ := r.mem_values.mp hz'
    exact ((step w hw).1 i).1
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := p.mem_values.mp hg
    apply B.response_budget (fun i => (h.regular x hx i).norm)
    intro z hz'
    obtain ⟨w,hw,he,rfl⟩ := r.mem_after.mp hz'
    rw [← he]
    exact (step w hw).1
  · intro z hz'
    apply (step z hz').2.trans
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_nonneg (B.intensity_nn _ _) _)
        (pow_le_pow_left₀ (B.intensity_nn _ _) (le_max_right _ _) _) _)
      (B.response_nn _ _ _)

end Trial

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

open Law
variable {Ω γ α : Type}

open Law.Noise
variable [Fintype γ]

theorem int_diameter (F : Finset ℤ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a ∈ F, ∀ b ∈ F, (a:ℝ)-b ≤ r) : (F.card:ℝ) ≤ r+1 := by
  rcases F.eq_empty_or_nonempty with rfl|hn
  · rw [Finset.card_empty,Nat.cast_zero]; linarith
  obtain ⟨a,ha,h₁⟩ := F.exists_min_image id hn
  obtain ⟨b,hb,h₂⟩ := F.exists_max_image id hn
  have hs : F ⊆ Finset.Icc a b := fun x hx => Finset.mem_Icc.mpr ⟨h₁ x hx,h₂ x hx⟩
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_card hs))
  have he : (((Finset.Icc a b).card:ℤ):ℝ) = ((b+1-a:ℤ):ℝ) :=
    congrArg (Int.cast : ℤ → ℝ) (Int.card_Icc_of_le a b ((h₁ _ hb).trans (by simp)))
  push_cast at he
  linarith only [he,h b hb a ha]

theorem many_axes (F : Finset α) (p : α → ι → ℤ) (hi : Function.Injective p)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ F, ∀ y ∈ F, ∀ i, (p x i:ℝ)-p y i ≤ r) :
    (F.card:ℝ) ≤ (r+1)^Fintype.card ι := by
  let S := fun i => F.image fun z => p z i
  have hc : F.card ≤ (Fintype.piFinset S).card :=
    Finset.card_le_card_of_injOn p
      (fun _ hz => Fintype.mem_piFinset.mpr fun _ => Finset.mem_image_of_mem _ hz) hi.injOn
  apply le_trans (Nat.cast_le.mpr hc)
  rw [Fintype.card_piFinset,Nat.cast_prod,← Finset.card_univ,← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
  intro i _
  apply int_diameter _ hr
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  exact h _ hx _ hy i

def axesCount (γ ι : Type) [Fintype γ] [Fintype ι] := Fintype.card γ * (2 * Fintype.card ι)

def flatten (z : Panel γ ι) (i : γ × (ι ⊕ ι)) : ℤ :=
  Sum.elim (z i.1).1 (z i.1).2 i.2

omit [Fintype γ] [Fintype ι] in
theorem flatten_inj : Function.Injective (flatten (γ:=γ) (ι:=ι)) := by
  intro z w h
  exact funext fun i => Prod.ext (funext fun j => congrFun h (i,.inl j))
    (funext fun j => congrFun h (i,.inr j))

theorem panel_count {F : Finset (Panel γ ι)} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ F, ∀ y ∈ F, ∀ i, ‖point (x i - y i)‖ ≤ r) :
    (F.card:ℝ) ≤ (r+1)^axesCount γ ι := by
  rw [show axesCount γ ι = Fintype.card (γ × (ι ⊕ ι)) by
    rw [axesCount,Fintype.card_prod,Fintype.card_sum,two_mul]]
  apply many_axes F _ flatten_inj hr
  rintro x hx y hy ⟨i,j|j⟩
  · have hu := (norm_le_pi_norm (value (x i - y i).1) j).trans
      ((norm_fst_le (point (x i - y i))).trans (h x hx y hy i))
    simp only [Real.norm_eq_abs,value,Prod.fst_sub,Pi.sub_apply,Int.cast_sub] at hu
    exact (le_abs_self _).trans hu
  have hu := (norm_le_pi_norm (value (x i - y i).2) j).trans
    ((norm_snd_le (point (x i - y i))).trans (h x hx y hy i))
  simp only [Real.norm_eq_abs,value,Prod.snd_sub,Pi.sub_apply,Int.cast_sub] at hu
  exact (le_abs_self _).trans hu

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

open Law
variable {Ω γ α : Type}

open Law.Noise
variable [Fintype γ]

theorem jitter_diameter {v w f g : Tile ι} {m : ℕ}
    (hv : v ∈ tileCube ι m) (hw : w ∈ tileCube ι m)
    {r : ℝ} (h : ‖point (f-g)‖ ≤ r) :
    ‖point ((f+v)-(g+w))‖ ≤ r+2*m := by
  rw [add_sub_add_comm,point_add,point_sub v w,two_mul]
  exact (norm_add_le _ _).trans (add_le_add h
    (norm_sub_le_of_le (mem_tileCube.mp hv) (mem_tileCube.mp hw)))

namespace Widths

variable (D : Widths)

theorem budget :
    exp D.w + 1 + 2*(D.R:ℝ) + 1 ≤ exp (D.w+D.δ) := by
  have hr := D.Rhi
  have h : 2*(D.R:ℝ)+2 ≤ exp D.w * D.δ := by
    rw [δ,← exp_add]
    cap_bound
    rw [max_eq_left (by linarith [D.wp])]
    linarith [D.wide,D.high]
  rw [exp_add]
  linarith only [h,mul_le_mul_of_nonneg_left (add_one_le_exp D.δ) (exp_pos D.w).le]

theorem jitter_cost {p : Law Ω} {X : Ω → Panel γ ι} {J : Ω → α}
    (h : ∀ x ∈ p.space, ∀ z ∈ p.space, J x = J z →
      ∀ i, ‖point (X x i - X z i)‖ ≤ exp D.w+1) :
    (first p (D.firstLaw γ ι)).cond (y X) (fun z => J z.1) ≤
      axesCount γ ι*(D.w+D.δ) := by
  let q := first p (D.firstLaw γ ι)
  apply le_trans (q.cond_card (exp_pos (axesCount γ ι*(D.w+D.δ))) _) (log_exp _).le
  intro j _
  rw [exp_nat_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) D.budget _)
  apply panel_count (by positivity)
  intro a ha b hb i
  obtain ⟨x,hx,ex,rfl⟩ := q.mem_after.mp ha
  obtain ⟨z,hz,ez,rfl⟩ := q.mem_after.mp hb
  obtain ⟨hx,hv⟩ := (mem_first p (D.firstLaw γ ι)).mp hx
  obtain ⟨hz,hw⟩ := (mem_first p (D.firstLaw γ ι)).mp hz
  exact jitter_diameter (D.first_mem.mp hv i) (D.first_mem.mp hw i)
    (h _ hx _ hz (ex.trans ez.symm) i)

theorem U_le : D.U ≤ D.R :=
  Nat.ceil_mono (exp_le_exp.mpr (by linarith [D.wp]))

theorem big_budget {M : ℝ} (hm : D.w ≤ M) :
    exp M + 1 + 2*(D.R:ℝ)+1 ≤ exp (M+200) := by
  have hr := D.Rhi
  cap_bound
  simp only [max_eq_left (show 0 ≤ M by linarith [D.wp])]
  simp only [max_eq_left (show 100+(D.w/2+1) ≤ M+1 by linarith [D.high,D.wide])]
  rw [max_eq_left (by linarith [D.wp])]
  linarith

end Widths

theorem capacity_of_diameter {D : Widths} {p : Law Comparison}
    {f : ℂ → Stream γ ι} {M : ℝ} {N : ℕ} (hm : D.w ≤ M)
    (hh : ∀ x ∈ p.space, ∀ z ∈ p.space, ∀ i, ‖point (fine f x i - fine f z i)‖ ≤ exp M+1)
    (hN : 2*axesCount γ ι*(M+200) ≤ (N:ℝ)) : Trial.Capacity D p f N := by
  intro F hF
  have count (g : Output γ ι → Panel γ ι) (m : ℕ) (h : m ≤ D.R)
      (hg : ∀ z ∈ F, ∃ x ∈ p.space, ∃ v ∈ panels γ ι m, g z = fine f x+v) :
      ((F.image g).card:ℝ) ≤ exp (axesCount γ ι*(M+200)) := by
    rw [exp_nat_mul]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) (D.big_budget hm) _)
    apply panel_count (by positivity)
    intro u hu v hv i
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨a,ha,u,hu,eu⟩ := hg _ hz
    obtain ⟨b,hb,v,hv,ev⟩ := hg _ hw
    rw [eu,ev]
    apply le_trans (jitter_diameter (mem_panels.mp hu i) (mem_panels.mp hv i) (hh a ha b hb i))
    gcongr
  have h₁ := count Prod.fst D.R le_rfl (by
    intro z hz
    obtain ⟨x,hx,v,hv,a,_,rfl⟩ := hF _ hz
    exact ⟨_,hx,_,hv,rfl⟩)
  have h₂ := count Prod.snd D.U D.U_le (by
    intro z hz
    obtain ⟨x,hx,v,_,a,ha,rfl⟩ := hF _ hz
    exact ⟨_,hx,_,ha,rfl⟩)
  have hs : F ⊆ F.image Prod.fst ×ˢ F.image Prod.snd := fun z hz =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_card hs))
  rw [Finset.card_product,Nat.cast_mul]
  apply le_trans (mul_le_mul h₁ h₂ (by positivity) (by positivity))
  rw [← exp_add,exp_le_exp]
  linarith

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

open Law
variable {Ω γ α : Type}

open Law.Noise
variable [Fintype γ]

variable {L : ChartGrid K ι} {D : Widths} {o : γ → ℕ}

open Motion
variable {β : Type} {p : Law Comparison} {f : ℂ → Stream γ ι}
    {t : Motion → γ → K} {V : Comparison → β}

namespace Trial
variable (h : Trial L D o p f t V)

include h in
theorem bound {A : Menu K} {c : ℝ} (hg : BlockGap A D.L D.δ c) (hA : A.Fits D.L)
    {P : Finset ℂ} {H C : ℝ} {N : ℕ}
    (hC : SparseCount C) (hc : 0 < C) (hh : 2 ≤ H) (hn : 0 < P.card)
    (hz : p.space ⊆ Motion.all P) (ha : ∀ x ∈ p.space, Middle P H (ofPair x))
    (hn' : exp (6*(N:ℝ)) ≤ H) (hN : Capacity D p f N)
    {α : Type} (J : Comparison → α)
    (hJ : ∀ x ∈ p.space, ∀ z ∈ p.space, J x = J z →
      ∀ i, ‖point (fine f x i - fine f z i)‖ ≤ exp D.w+1)
    (hd : axesCount γ ι * D.w - 1 ≤ p.cond (fine f) (joint J V)) :
    Fintype.card γ * (c - (30*D.δ + D.W/D.L)) ≤
      loss P.card N C (p.ent id) + p.info Scale.Sample.source Scale.Sample.target + 2 := by
  obtain ⟨B,hB,hl⟩ := h.lower hg hA
  have hu := h.upper hC hc hh hn hz ha hn' hN J (d:=1+axesCount γ ι * D.δ)
    ((D.jitter_cost hJ).trans (by linarith only [hd])) B hB
  have hn'' : (axesCount γ ι:ℝ) ≤ Fintype.card γ * 8 := by
    rw [axesCount,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    gcongr
    exact_mod_cast (show 2*Fintype.card ι ≤ 8 by have := L.size; omega)
  linarith only [hl,hu,mul_le_mul_of_nonneg_right hn'' D.dp.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card γ)) D.dp.le]

end Trial

end Erdos89.Pencil

end
