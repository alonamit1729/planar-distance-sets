module

public import Erdos89.ReferenceBudget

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

/-- A product of local weights can be summed one coordinate at a time.
The weight at a given coordinate may use the entire past. -/
theorem path_sum [Fintype γ] [DecidableEq α] (F : Finset Ω) (o : γ → ℕ)
    (c : γ → Ω → α) (g : Ω → γ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hi : ∀ z ∈ F, ∀ w ∈ F, (∀ i, c i z = c i w) → z = w)
    (hs : ∀ (i : γ) (z : Ω), z ∈ F → ∀ E : Finset Ω, E ⊆ F →
      (∀ w ∈ E, ∀ j, o j < o i → c j w = c j z) →
      ∃ f : α → ℝ, (∀ w ∈ E, g w i = f (c i w)) ∧
        (∀ x ∈ E.image (c i), 0 ≤ f x) ∧ ∑ x ∈ E.image (c i), f x ≤ B) :
    ∑ z ∈ F, ∏ i, g z i ≤ B^Fintype.card γ := by
  suffices h : ∀ (s : Finset γ) (E : Finset Ω), E ⊆ F →
      (∀ z ∈ E, ∀ w ∈ E, ∀ j ∉ s, c j z = c j w) →
      ∑ z ∈ E, ∏ i ∈ s, g z i ≤ B^s.card by
    exact h Finset.univ F (Finset.Subset.refl _)
      (fun _ _ _ _ _ h => False.elim (h (Finset.mem_univ _)))
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro E hE h
    rcases s.eq_empty_or_nonempty with rfl|hne
    · have hc : E.card ≤ 1 := Finset.card_le_one.mpr (fun z hz w hw =>
        hi _ (hE hz) _ (hE hw) (fun j => h z hz w hw j (Finset.notMem_empty _)))
      simpa using (show (E.card:ℝ) ≤ 1 by exact_mod_cast hc)
    rcases E.eq_empty_or_nonempty with rfl|⟨z,hz⟩
    · rw [Finset.sum_empty]; exact pow_nonneg hB _
    obtain ⟨i,his,ho⟩ := Finset.exists_min_image s o hne
    obtain ⟨f,hf,hf₀,hf₁⟩ := hs i z (hE hz) E hE (fun w hw j hj =>
      h w hw z hz j (fun hm => (ho j hm).not_gt hj))
    have hm (w) (hw : w ∈ E) := Finset.mem_image_of_mem (c i) hw
    rw [← Finset.sum_fiberwise_of_maps_to hm,← Finset.card_erase_add_one his,pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_right hf₁ (pow_nonneg hB _))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x hx
    let X := E.filter (fun w => c i w = x)
    have hw : X ⊆ E := Finset.filter_subset _ _
    have h' := ih _ (Finset.erase_ssubset his) X (hw.trans hE) (by
      intro u hu v hv j hj
      by_cases he : j = i
      · subst j; exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
      exact h _ (hw hu) _ (hw hv) j (fun hj' => hj (Finset.mem_erase.mpr ⟨he,hj'⟩)))
    apply le_trans _ (mul_le_mul_of_nonneg_left h' (hf₀ _ hx))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w hw'
    rw [← Finset.mul_prod_erase _ _ his,hf w (hw hw'),(Finset.mem_filter.mp hw').2]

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

abbrev Panel (γ ι : Type) := γ → Tile ι
abbrev Stream (γ ι : Type) := γ → Index ι
abbrev Output (γ ι : Type) := Panel γ ι × Panel γ ι

def sideA (x : Panel γ ι) : Stream γ ι := fun i => (x i).1
def sideB (x : Panel γ ι) : Stream γ ι := fun i => (x i).2

def pick (i : γ) (z : Output γ ι) : Tile ι × Tile ι := (z.1 i,z.2 i)

omit [Fintype γ] [Fintype ι] in
theorem pick_inj {z w : Output γ ι} (h : ∀ i, pick i z = pick i w) : z = w :=
  Prod.ext (funext fun i => congrArg Prod.fst (h i)) (funext fun i => congrArg Prod.snd (h i))

omit [Fintype γ] [Fintype ι] in
theorem sides_inj {x y : Panel γ ι} (h₁ : sideA x = sideA y) (h₂ : sideB x = sideB y) :
    x = y := funext (fun i => Prod.ext (congrFun h₁ i) (congrFun h₂ i))

def lawPi (p : γ → Law α) : Law (γ → α) where
  space := Fintype.piFinset fun i => (p i).space
  wt z := ∏ i, (p i).wt (z i)
  pos _ hz := Finset.prod_pos fun i _ => (p i).pos _ (Fintype.mem_piFinset.mp hz i)
  total := by
    rw [← Finset.prod_univ_sum (fun i => (p i).space) (fun i => (p i).wt)]
    simp [Law.total]

theorem lawPi_mem {p : γ → Law α} {z : γ → α} :
    z ∈ (lawPi p).space ↔ ∀ i, z i ∈ (p i).space :=
  Fintype.mem_piFinset

def panels (γ ι : Type) [Fintype γ] [Fintype ι] (m : ℕ) : Finset (Panel γ ι) :=
  Fintype.piFinset fun _ => tileCube ι m

def streams (γ ι : Type) [Fintype γ] [Fintype ι] (m : ℕ) : Finset (Stream γ ι) :=
  Fintype.piFinset fun _ => signedCube ι m

theorem panels_ne (γ ι : Type) [Fintype γ] [Fintype ι] (m : ℕ) : (panels γ ι m).Nonempty :=
  Fintype.piFinset_nonempty.mpr fun _ =>
    (signedCube_ne ι m).product (signedCube_ne ι m)

theorem panels_card (γ ι : Type) [Fintype γ] [Fintype ι] (m : ℕ) :
    (panels γ ι m).card = (tileCube ι m).card ^ Fintype.card γ := by
  simp [panels,Fintype.card_piFinset]

theorem streams_card (γ ι : Type) [Fintype γ] [Fintype ι] (m : ℕ) :
    (panels γ ι m).card = (streams γ ι m).card ^ 2 := by
  simp [panels_card,streams,tileCube,Fintype.card_piFinset,mul_pow,sq]

theorem mem_panels {y : Panel γ ι} {m : ℕ} :
    y ∈ panels γ ι m ↔ ∀ i, y i ∈ tileCube ι m := Fintype.mem_piFinset

namespace Widths

variable (D : Widths)

def firstLaw (γ ι : Type) [Fintype γ] [Fintype ι] : Law (Panel γ ι) :=
  Law.uniform _ (panels_ne γ ι D.R)

theorem first_mem {v : Panel γ ι} : v ∈ (D.firstLaw γ ι).space ↔
    ∀ i, v i ∈ tileCube ι D.R := mem_panels

theorem entropy (γ ι : Type) [Fintype γ] [Fintype ι] :
    (D.firstLaw γ ι).ent id = Fintype.card γ * log (D.V ι) := by
  rw [firstLaw,Law.ent_uniform,panels_card,Nat.cast_pow,log_pow,V]

theorem ent_sides (γ ι : Type) [Fintype γ] [Fintype ι] :
    (D.firstLaw γ ι).ent id = 2 * log (streams γ ι D.R).card := by
  rw [firstLaw,Law.ent_uniform,streams_card,Nat.cast_pow,log_pow,Nat.cast_ofNat]

end Widths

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

variable {β : Type}

/-- The independent jitter on the two sides costs no mutual information. -/
theorem noise_info (D : Widths) (p : Law Ω)
    (F : Ω → Panel γ ι) (X : Ω → α) (Y : Ω → β)
    (hl : p.Determines X (sideA ∘ F)) (hr : p.Determines Y (sideB ∘ F)) :
    (first p (D.firstLaw γ ι)).info (sideA ∘ y F) (sideB ∘ y F) ≤ p.info X Y := by
  let v := D.firstLaw γ ι
  let q := first p v
  let a : Ω × Panel γ ι → Stream γ ι := fun z => sideA z.2
  let b : Ω × Panel γ ι → Stream γ ι := fun z => sideB z.2
  let l := joint a (fun z => X z.1)
  let r := joint b (fun z => Y z.1)
  have h₁ : q.Determines l (sideA ∘ y F) := by
    intro z hz w hw he
    obtain ⟨ha,he'⟩ := Prod.mk.inj he
    have hx := hl z.1 ((mem_first p v).mp hz).1 w.1 ((mem_first p v).mp hw).1 he'
    change sideA (F z.1) + a z = sideA (F w.1) + a w
    exact congrArg₂ (· + ·) hx ha
  have h₂ : q.Determines r (sideB ∘ y F) := by
    intro z hz w hw he
    obtain ⟨hb,he'⟩ := Prod.mk.inj he
    have hx := hr z.1 ((mem_first p v).mp hz).1 w.1 ((mem_first p v).mp hw).1 he'
    change sideB (F z.1) + b z = sideB (F w.1) + b w
    exact congrArg₂ (· + ·) hx hb
  apply le_trans (q.info_mono h₁ h₂)
  have hs (z) (hz : z ∈ q.space) (i : γ) :=
    Finset.mem_product.mp ((D.first_mem.mp ((mem_first p v).mp hz).2) i)
  have ha : q.ent a ≤ log (streams γ ι D.R).card :=
    q.ent_upper (fun z hz => Fintype.mem_piFinset.mpr fun i => (hs z hz i).1)
  have hb : q.ent b ≤ log (streams γ ι D.R).card :=
    q.ent_upper (fun z hz => Fintype.mem_piFinset.mpr fun i => (hs z hz i).2)
  have hl' : q.ent l ≤ q.ent a + p.ent X :=
    (q.subadd _ _).trans_eq (congrArg _ (ent_first p v X))
  have hr' : q.ent r ≤ q.ent b + p.ent Y :=
    (q.subadd _ _).trans_eq (congrArg _ (ent_first p v Y))
  have he : q.ent (joint l r) = p.ent (joint X Y) + v.ent id := by
    have h := p.entropy_kernel (r:=fun _ => v) (fun _ => v) (joint X Y) (fun _ _ => rfl)
    rw [p.avg_const] at h
    apply Eq.trans _ h
    apply q.ent_congr
    intro z _ w _
    simp only [joint,l,r,a,b,Prod.mk.injEq]
    exact ⟨fun ⟨⟨ha,hx⟩,hb,hy⟩ => ⟨sides_inj ha hb,hx,hy⟩,
      fun ⟨hv,hx,hy⟩ => ⟨⟨congrArg _ hv,hx⟩,congrArg _ hv,hy⟩⟩
  rw [info,info,he,show v.ent id = _ from D.ent_sides γ ι]
  linarith only [hl',hr',ha,hb]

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

variable {β : Type} (p : Law Ω) (o : γ → ℕ)

def before [Zero α] (i : γ) (z : γ → α) : γ → α :=
  fun j => if o j < o i then z j else 0

omit [Fintype γ] in
theorem before_eq [Zero α] {z w : γ → α} {i : γ} :
    before o i z = before o i w ↔ ∀ j, o j < o i → z j = w j := by
  constructor
  · intro h j hj
    simpa [before,hj] using congrFun h j
  intro h
  ext1 j
  unfold before
  split
  · apply h; assumption
  rfl

theorem entropy_chain [Zero α] (ho : Function.Injective o) (Z : Ω → γ → α) :
    ∑ i, p.cond (fun z => Z z i) (before o i ∘ Z) = p.ent Z := by
  let showAt := fun (s : Finset γ) (z : Ω) (i : γ) => if i ∈ s then Z z i else 0
  suffices h : ∀ s : Finset γ, (∀ i ∈ s, ∀ j, o j < o i → j ∈ s) →
      ∑ i ∈ s, p.cond (fun z => Z z i) (before o i ∘ Z) = p.ent (showAt s) by
    simpa only [showAt,Finset.mem_univ,if_true] using h Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simp only [Finset.sum_empty,showAt,Finset.notMem_empty,if_false,p.ent_const]
    obtain ⟨i,hi,hm⟩ := s.exists_max_image o hne
    have h' (j) : j ∈ s.erase i ↔ o j < o i := by
      rw [Finset.mem_erase]
      exact ⟨fun ⟨hn,hj⟩ => lt_of_le_of_ne (hm _ hj) (fun h => hn (ho h)),
        fun h => ⟨by rintro rfl; exact lt_irrefl _ h,hs _ hi _ h⟩⟩
    have he : showAt (s.erase i) = before o i ∘ Z := by
      funext z j
      simp only [showAt,before,Function.comp_apply,h']
    rw [← Finset.sum_erase_add _ _ hi,ih _ (Finset.erase_ssubset hi)
      (fun j hj k hk => (h' _).mpr (hk.trans ((h' _).mp hj))),he,← p.chain]
    apply p.ent_congr
    intro z _ w _
    simp only [joint,Prod.mk.injEq,Function.comp_apply,before_eq]
    constructor
    · rintro ⟨ei,e⟩
      ext1 j
      unfold showAt
      split
      · by_cases hji : j = i
        · subst j; exact ei
        exact e j ((h' j).mp (Finset.mem_erase.mpr ⟨hji,by assumption⟩))
      rfl
    intro e
    exact ⟨by simpa [showAt,hi] using congrFun e i,fun j hj => by
      simpa [showAt,hs i hi j hj] using congrFun e j⟩

theorem side_entropy [Zero α] [Zero β] (ho : Function.Injective o) (Z : Ω → γ → α)
    (a : α → β) :
    ∑ i, p.cond (fun z => a (Z z i)) (before o i ∘ Z) ≤ p.ent (fun z i => a (Z z i)) := by
  rw [← entropy_chain p o ho (fun z i => a (Z z i))]
  apply Finset.sum_le_sum
  intro i _
  apply p.cond_mono
  intro z _ w _ h
  exact (before_eq o).mpr fun j hj => congrArg a ((before_eq o).mp h j hj)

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

/-- At step i the test and its bin budget can depend on the previous observations. -/
structure Policy (L : ChartGrid K ι) (D : Widths) (o : γ → ℕ) where
  table : γ → Panel γ ι → Ticket L D

namespace Policy

variable (B : Policy L D o)

def get (i : γ) (z : Panel γ ι) := B.table i (before o i z)

def total (z : Panel γ ι) (t : γ → K) := ∑ i, (B.get i z).earn (z i) (t i)

omit [Fintype γ] in
theorem get_eq {z w : Panel γ ι} {i : γ} (h : ∀ j, o j < o i → z j = w j) :
    B.get i z = B.get i w := by rw [get,get,(before_eq o).mpr h]

theorem one_step {A : Menu K} {c : ℝ} (hg : BlockGap A D.L D.δ c) (hA : A.Fits D.L)
    {p : Law Ω} {s : Ω → K} (hr : ∀ x ∈ p.space, L.Regular D (s x))
    (X : Ω → Tile ι) (Y : Ω → α) :
    ∃ T : α → Ticket L D,
      (∀ x ∈ p.space, 0 < (T (Y x)).cost (X x) (s x)) ∧
      c ≤ p.cond X Y/2 + p.avg (fun x => (T (Y x)).earn (X x) (s x)) + D.W/D.L +
        (p.cond (fun x => (X x).1) Y + p.cond (fun x => (X x).2) Y - p.cond X Y) := by
  have hsub (j : α) : (p.given Y j).space ⊆ p.space := by
    by_cases hj : j ∈ p.values Y
    · rw [p.given_space hj]
      exact Finset.filter_subset _ _
    simp [Law.given,hj]
  choose T ht h using fun j => Ticket.exists_good hg hA (p:=p.given Y j) (X:=X)
    (fun x hx => hr x (hsub j hx))
  refine ⟨T,fun x hx => ht _ x ?_,?_⟩
  · rw [p.given_space (p.val_mem Y hx)]
    exact p.fiber_mem _ hx
  have hu := (p.marginal Y).le_avg (fun j _ => h j)
  simp only [info,Law.avg_add,Law.avg_sub,Law.avg_div,Law.avg_const,p.entropy_given] at hu
  exact le_trans hu (by
    rw [p.avg_given]
    exact le_rfl)

theorem choose {A : Menu K} {c : ℝ} (hg : BlockGap A D.L D.δ c) (hA : A.Fits D.L)
    {p : Law Ω} {s : Ω → γ → K} (hr : ∀ x ∈ p.space, ∀ i, L.Regular D (s x i))
    (ho : Function.Injective o) (X : Ω → Panel γ ι) :
    ∃ B : Policy L D o,
      (∀ x ∈ p.space, ∀ i, 0 < (B.get i (X x)).cost (X x i) (s x i)) ∧
      Fintype.card γ * c ≤ p.ent X/2 + p.avg (fun x => B.total (X x) (s x)) +
        Fintype.card γ * (D.W/D.L) + p.info (sideA ∘ X) (sideB ∘ X) := by
  choose T ht h using fun i => one_step hg hA (p:=p) (fun x hx => hr x hx i)
    (fun x => X x i) (before o i ∘ X)
  refine ⟨⟨T⟩,fun x hx i => ht i x hx,?_⟩
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.sum_div,entropy_chain p o ho X] at hu
  have h₁ := side_entropy p o ho X Prod.fst
  have h₂ := side_entropy p o ho X Prod.snd
  apply hu.trans
  rw [info]
  have hm : joint (sideA ∘ X) (sideB ∘ X) = fun z => (sideA (X z),sideB (X z)) := rfl
  have he : p.ent (joint (sideA ∘ X) (sideB ∘ X)) = p.ent X := by
    apply p.ent_congr
    intro x _ y _
    rw [hm,Prod.mk.injEq]
    exact ⟨fun ⟨a,b⟩ => sides_inj a b,fun h' => by rw [h']; simp⟩
  simp only [total,Law.avg_sum,get,Function.comp_apply,he]
  exact add_le_add le_rfl (sub_le_sub (add_le_add h₁ h₂) le_rfl)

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

namespace Policy
variable (B : Policy L D o)

def law {u : γ → K} (hu : ∀ i, ‖u i‖ ≤ D.L) (z : Panel γ ι) : Law (Panel γ ι) :=
  lawPi fun i => (B.get i z).draw (z i) (hu i)

def intensity (z : Output γ ι) (f : Panel γ ι) :=
  ∏ i, (B.get i z.1).weight (z.1 i) (z.2 i - f i)

def response (t : γ → K) (b : γ → Panel γ ι → Row K) (z : Output γ ι) :=
  ∏ i, (B.get i z.1).refWt (t i) (b i (before o i z.1)) (z.1 i) (z.2 i)

def Possible (L : ChartGrid K ι) (D : Widths) (o : γ → ℕ)
    (t : γ → K) (b : γ → Panel γ ι → Row K) (z : Output γ ι) :=
  ∀ i, L.plausible D (t i) (b i (before o i z.1)) (z.1 i) (z.2 i)

theorem intensity_nn (z : Output γ ι) (f : Panel γ ι) : 0 ≤ B.intensity z f :=
  Finset.prod_nonneg fun i _ => (B.get i _).weight_nn _ _

theorem intensity_le (z : Output γ ι) (f : Panel γ ι) : B.intensity z f ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => (B.get i _).weight_nn _ _)
    (fun i _ => (B.get i _).weight_le _ _)

theorem response_nn (t : γ → K) (b : γ → Panel γ ι → Row K) (z : Output γ ι) :
    0 ≤ B.response t b z := Finset.prod_nonneg fun i _ => (B.get i _).ref_nn _ _ _ _

theorem response_budget {t : γ → K} (ht : ∀ i, ‖t i‖ ≤ D.L) (b : γ → Panel γ ι → Row K)
    (F : Finset (Output γ ι)) (h : ∀ z ∈ F, Possible L D o t b z) :
    ∑ z ∈ F, B.response t b z ≤ exp (Fintype.card γ * (19*D.δ)) := by
  rw [exp_nat_mul]
  unfold response
  apply path_sum F o pick _ (exp_pos _).le (fun _ _ _ _ he => pick_inj he)
  intro i z _ E hE hp
  let f := fun w : Tile ι × Tile ι =>
    (B.get i z.1).refWt (t i) (b i (before o i z.1)) w.1 w.2
  have he (w) (hw : w ∈ E) : before o i w.1 = before o i z.1 :=
    (before_eq o).mpr (fun j hj => congrArg Prod.fst (hp w hw j hj))
  refine ⟨f,?_,fun _ _ => (B.get i z.1).ref_nn _ _ _ _,?_⟩
  · intro w hw
    simp only [f,pick,get,he w hw]
  apply (B.get i z.1).reference_sum (ht i) _
  intro x hx
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
  rw [← he w hw]
  exact h w (hE hw) i

theorem draw_bound {u : γ → K} {hu : ∀ i, ‖u i‖ ≤ D.L} {z a : Panel γ ι}
    (h : a ∈ (B.law hu z).space) : a ∈ panels γ ι D.U :=
  mem_panels.mpr fun i => (B.get i z).draw_mem (lawPi_mem.mp h i)

theorem product_step {v a f : Panel γ ι} {t u : γ → K} (h : ∀ i, Coded D (t i) (u i))
    (hv : v ∈ (D.firstLaw γ ι).space)
    (ha : a ∈ (B.law (fun i => (h i).rep) (f+v)).space)
    (hp : ∀ i, 0 < (B.get i (f+v)).cost ((f+v) i) (t i))
    (b : γ → Panel γ ι → Row K)
    (hb : ∀ i, ‖L.off (t i) (b i (before o i (f+v))) (f i)‖ ≤ D.S*exp (-500*D.k)) :
    Possible L D o t b (f+v,f+a) ∧
      exp (B.total (f+v) t - (D.firstLaw γ ι).ent id) *
        (B.law (fun i => (h i).rep) (f+v)).wt a ^ 2 ≤
        B.response t b (f+v,f+a) * (B.intensity (f+v,f+a) f ^ 3)^2 := by
  have hs (i) := (B.get i (f+v)).step (h i) (D.first_mem.mp hv i)
    (lawPi_mem.mp ha i) (hp i) (hb i)
  refine ⟨fun i => (hs i).1,?_⟩
  have hh := Finset.prod_le_prod₀ (s:=Finset.univ)
    (fun i _ => mul_nonneg (div_pos (exp_pos _) (D.Vp ι)).le (sq_nonneg _))
    (fun i _ => (hs i).2)
  simp only [Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Finset.prod_pow] at hh
  simp only [Widths.entropy,exp_sub,exp_nat_mul,exp_log (D.Vp ι),total,exp_sum,
    law,lawPi,response,intensity,Pi.add_apply,add_sub_cancel_left]
  exact hh

end Policy

end Erdos89.Pencil

end
