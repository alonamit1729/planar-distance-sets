module

public import Erdos89.DigitVolume

@[expose] public section

/-!
# Diameter propagation for the terminal grid

The later grid has a much larger covering budget. The argument runs
at levels 158 through 162, still inside the interval of available slope tests.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}


variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

variable {α : Type*} [DecidableEq α] {F : ℂ → α} {R : Finset Comparison}

def terminalGap (q : ℝ) := exp (1000*level q 160)

theorem terminal_close (h : Large N q C) {x x' y y' z₁ z₂ : ℂ}
    (hd : 1 ≤ D) (hl : terminalGap q * D ≤ ‖x‖)
    (h₁ : ‖y-z₁*x‖ ≤ D) (h₂ : ‖y'-z₂*x'‖ ≤ D)
    (hx : ‖x-x'‖ ≤ 2*exp (level q 160)) (hy : ‖y-y'‖ ≤ 2*exp (level q 160))
    (h₃ : Band q z₂) :
    32*(precision (level q 160):ℝ) * ‖z₁/z₂ - 1‖ ≤ 1 :=
  close_ratios (mul_pos (exp_pos _) (by linarith)) hl (by positivity)
    h₁ h₂ hx hy (h₃.relax h).1 (h₃.relax h).2
    (h.compare_scale (h.level_range (by norm_num) (by norm_num)) (h.level_mono (by norm_num)) hd)

omit [DecidableEq α] in
theorem terminal_delta {r s : Segment}
    (h : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖z x-z y‖ ≤ exp (level q 160))
    (hr : r ∈ S.offDiag) (hs : s ∈ S.offDiag)
    (he : (F r.1,F r.2) = (F s.1,F s.2)) :
    ‖delta z r - delta z s‖ ≤ 2*exp (level q 160) := by
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hr
  obtain ⟨hu,hv,_⟩ := mem_offDiag.mp hs
  rw [delta,delta,sub_sub_sub_comm,two_mul]
  exact norm_sub_le_of_le (h _ hx _ hu (Prod.mk.inj he).1)
    (h _ hy _ hv (Prod.mk.inj he).2)

omit [Fintype ι] in
theorem Family.terminal_count (ha : Family P q a S G) (h : Large P.card q C)
    (hc : Cap (S.image F).card (level q 159))
    (ht : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖z x-z y‖ ≤ exp (level q 160))
    (hd : 1 ≤ D) (hr : R ⊆ all S) (hg : ∀ t ∈ R, G (ofPair t))
    (hl : ∀ t ∈ R, terminalGap q * D ≤ ‖delta z t.1‖)
    (hm : ∀ t ∈ R, ‖delta z t.2 - (a i).slope (ofPair t) * delta z t.1‖ ≤ D) :
    (R.card:ℝ) ≤ toll P := by
  let y := level q 160
  let B := R.image (code F)
  have hb : (B.card:ℝ) ≤ exp (4*y) := by
    apply (Nat.cast_le.mpr (code_count hr F)).trans
    rw [Nat.cast_pow]
    cap_bound
    unfold y;linarith [h.level_mono (show (159:ℝ) ≤ 160 by norm_num)]
  have hx (p) (hp : p ∈ B) :
      ((R.filter fun t => code F t = p).card:ℝ) ≤ exp (-100*y)*P.card^3 := by
    obtain ⟨r,hr',rfl⟩ := mem_image.mp hp
    let c := (a i).slope (ofPair r)
    have he := ha.band _ (hg _ hr') i
    have hs := ha.slopes i y (h.level_range (by norm_num) (by norm_num)) c he.ne
    apply (count_motions ((filter_subset _ _).trans hr)).trans
    apply hs
    intro g hg'
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hg'
    obtain ⟨ht',h₁⟩ := mem_filter.mp ht'
    have hx := mem_comparisons.mp (hr ht')
    have hy := mem_comparisons.mp (hr hr')
    refine ⟨ha.mid _ (hg _ ht'),terminal_close h hd (hl _ ht') (hm _ ht') (hm _ hr')
      (terminal_delta ht hx.1 hy.1 (Prod.mk.inj h₁).1)
      (terminal_delta ht hx.2.1 hy.2.1 (Prod.mk.inj h₁).2) he⟩
  apply (fibers (f:=code F) (fun _ hz => mem_image_of_mem _ hz) hx).trans
  rw [← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
  rw [← exp_add,exp_le_one_iff]
  linarith [show 0 < y from level_pos ..]


theorem Family.terminal_edges (ha : Family P q a S G) (h : Regime P q C)
    (hs : Supply S G (expense q P) v) (hv : Limit P q v)
    (hc : Cap (S.image F).card (level q 159))
    (ht : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖along a f x-along a f y‖ ≤ exp (level q 160))
    (hu : U ⊆ S) (hd : 1 ≤ D) (hm : ∀ g, G g → osc a U (residual a g i f) ≤ D) :
    ((longEdges U (along a f) (terminalGap q*D)).card:ℝ) ≤ exp (-11*q)*P.card^2 := by
  apply hs.small h ha.sub hv h.limit_toll ((filter_subset _ _).trans
    (product_subset_product hu hu))
  intro R hr hh
  apply ha.terminal_count h.toLarge hc ht hd hr (fun _ hz => (hh _ hz).2.2)
    (fun _ hz => (mem_filter.mp (hh _ hz).1).2) (i:=i)
  intro t ht
  have hz := comparisons_mono (offDiag_mono ha.sub) _ (hr ht)
  have h₁ := mem_product.mp (mem_filter.mp (hh _ ht).1).1
  change ‖(along a f (left t).2 - along a f (right t).2) -
    (a i).slope (ofPair t) * (along a f (left t).1 - along a f (right t).1)‖ ≤ _
  rw [← along_residual (left_mem hz) (right_mem hz)]
  exact (le_osc _ _ h₁.1 h₁.2).trans (hm _ (hh _ ht).2.2)

def terminalDiameter (q : ℝ) (ι : Type*) [Fintype ι] :=
  (3:ℝ)^(Fintype.card ι)*2*terminalGap q

theorem terminal_diam_ge (q : ℝ) (ι : Type*) [Fintype ι] : 1 ≤ terminalDiameter q ι :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (by norm_num)) (one_le_exp_iff.mpr
    (mul_nonneg (by norm_num) (level_pos ..).le))

theorem Family.terminal_propagate (ha : Family P q a E G) (h : Regime P q C)
    (hs : Supply E G (expense q P) v) (hv : Limit P q v)
    (hc : Cap (E.image F).card (level q 159))
    (hh : ∀ g, G g → g ∈ A)
    (hd : 0 ≤ D) (hm : multiplierCost q ^ I.card * D ≤ exp (level q 160)) :
    ∃ U ⊆ E, ((E \ U).card:ℝ) ≤ I.card*(Fintype.card ι * (exp (-5*q)*P.card)) ∧
      ∀ f ∈ rows I, Tracks a E A F f I.card D → osc a U f ≤ terminalDiameter q ι ^ I.card := by
  induction I using Finset.induction_on generalizing D with
  | empty =>
    refine ⟨E,Subset.rfl,by simp,?_⟩
    intro f hf _
    rw [rows_empty hf];simp [osc]
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at hm ⊢
    rw [pow_succ,mul_assoc] at hm
    have hb : 1 ≤ multiplierCost q := le_add_of_nonneg_right (exp_pos _).le
    obtain ⟨U,hu,hU,hu'⟩ := ih (mul_nonneg (by linarith) hd) hm
    let Good := fun f => f ∈ rows (insert i I) ∧ Tracks a E A F f (I.card+1) D
    let d := terminalDiameter q ι ^ I.card
    have hd' : 1 ≤ d := one_le_pow₀ (terminal_diam_ge ..)
    have hm' : D ≤ exp (level q 160) := by
      apply le_trans _ hm
      rw [← mul_assoc,← pow_succ]
      exact le_mul_of_one_le_left hd (one_le_pow₀ hb)
    have hrow (f) (hf : Good f) :
        f ∈ rows (insert i I) ∧ Nearly a U (exp (-5*q)*P.card) (2*(terminalGap q*d)) f := by
      have hp : 0 < terminalGap q := exp_pos _
      have hdp : 0 < d := by linarith
      refine ⟨hf.1,crop (by positivity) (by positivity) ?_⟩
      apply le_trans _ (cropCost q P h.posq.le)
      apply ha.terminal_edges h hs hv hc _ hu hd' (i:=i)
      · intro g hg
        exact hu' _ (rows_residual hf.1)
          (hf.2.residual (hh _ hg) ((ha.band _ hg i).relax h.toLarge).1)
      intro x hx y hy he
      exact (hf.2 _ (word_self ..) x hx y hy he).trans hm'
    have hgp : 0 < terminalGap q := exp_pos _
    have hd'' : 0 < d := by linarith
    obtain ⟨V,hv,hV,ht⟩ := combine Good (by positivity) (by positivity) hrow
    refine ⟨V,hv.trans hu,?_,?_⟩
    · apply (loss_trans hu hv hU hV).trans
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (card_le_univ _)) (by positivity))
    intro f hf hf'
    apply (ht _ ⟨hf,hf'⟩).trans
    rw [pow_succ']
    apply le_trans _ (le_of_eq (show (3:ℝ)^(Fintype.card ι)*(2*(terminalGap q*d)) =
      terminalDiameter q ι * terminalDiameter q ι ^ I.card by unfold d terminalDiameter;ring))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_le_univ _))
      (by positivity)


theorem Size.terminal_cost (hs : Size q ι) (h : Large N q C) (I : Finset ι) :
    terminalDiameter q ι ^ I.card ≤ exp (level q 162) := by
  have h₁ : terminalDiameter q ι ≤ exp (level q 161) := by
    have h₂ := hs.pow h univ (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
    rw [card_univ] at h₂
    unfold terminalDiameter terminalGap
    cap_bound
    linarith [h.size,h.level_ge (show (1:ℝ) ≤ 2 by norm_num),
      h.level_mono (show (2:ℝ) ≤ 160 by norm_num),
      h.step (show (160:ℝ)+1 ≤ 161 by norm_num)]
  exact (pow_le_pow_left₀ (zero_le_one.trans (terminal_diam_ge ..)) h₁ I.card).trans
    ((hs.power h I 161).out (h.level_mono (by norm_num)))

theorem terminal_tracks (h : Large N q C) (hs : Size q ι) (hf : f ∈ rows I)
    (hh : ∀ b ∈ words a A f I.card, Cap (occupied E (along a b)) (level q 158)) :
    ∃ (B : Finset (ι → ℂ)) (F : ℂ → B → Label), Cap (E.image F).card (level q 159) ∧
      Tracks a E A F f I.card (3^I.card * 2) := by
  obtain ⟨B,hB,hk,ht⟩ := select_along a _ I (fun b hb => word_support hf
    (show b ∈ words a A f I.card from hb))
  let X := fun b : B => squares (along a b.val)
  let F := fun x b => X b x
  refine ⟨B,F,?_,?_⟩
  · have hu : E.image F ⊆ Fintype.piFinset (fun b : B => E.image (X b)) := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hx
    refine ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (card_le_card hu)).trans ?_⟩
    rw [Fintype.card_piFinset,Nat.cast_prod]
    apply le_trans (b := ∏ _b : B, exp (level q 158))
    · exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        (fun b _ => (hh _ (hB b.property)).le)
    rw [prod_const,card_univ,Fintype.card_coe]
    apply (pow_le_pow_right₀ (one_le_exp_iff.mpr (level_pos _ _).le) hk).trans
    exact (hs.power h I 158).out (h.level_mono (by norm_num))
  intro b hb x _ y _ he
  exact ht _ _ 2 (by norm_num) (fun u hu => Axes.plane.near (congrFun he ⟨u,hu⟩)) b hb

end Erdos89.Scale

end

/-!
# Real coordinates for the terminal grid

Only the selected embedding indices I need to be decoded. Neither a
basis of eigenvectors nor a bound on the decoding coefficients is needed.
The same real chart works for both orders of the target endpoints.
-/

noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical

namespace Erdos89.Scale

open Motion

variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}

/-- A pulled-back complex row as a function on real coordinates. -/
def readRow (e : ι → (κ → ℝ) →ₗ[ℝ] ℂ) (b : ι → ℂ) (x : κ → ℝ) :=
  b ⬝ᵥ fun i => e i x

structure Encoding (a : ι → Coordinate P) (I : Finset ι)
    (z : ℂ → κ → ℝ) (M : Motion → Module.End ℝ (κ → ℝ))
    (e : ι → (κ → ℝ) →ₗ[ℝ] ℂ) (G : Motion → Prop) : Prop where
  complete : ∀ l : (κ → ℝ) →ₗ[ℝ] ℝ, ∃ b ∈ rows I, ∀ x, readRow e b x = (l x:ℂ)
  lifts : ∀ i ∈ I, ∀ x y, e i (z x-z y) = (a i).val x - (a i).val y
  linear : ∀ g, G g → ∀ i ∈ I, ∀ x, e i (M g x) = (a i).slope g * e i x

omit [Fintype κ] in
theorem read_sub (e : ι → (κ → ℝ) →ₗ[ℝ] ℂ) (b : ι → ℂ) (x y : κ → ℝ) :
    readRow e b (x-y) = readRow e b x-readRow e b y := by
  simp only [readRow,dotProduct,map_sub,mul_sub,sum_sub_distrib]

omit [Fintype κ] in
theorem Encoding.injective (h : Encoding a I z M e G) {x y : κ → ℝ}
    (he : ∀ i ∈ I, e i x = e i y) : x = y := by
  ext j
  obtain ⟨b,hb,ht⟩ := h.complete (LinearMap.proj j)
  apply Complex.ofReal_injective
  change ((LinearMap.proj (φ:=fun _ : κ => ℝ) (R:=ℝ) j x:ℝ):ℂ) = _
  have hv : readRow e b x = readRow e b y := by
    apply sum_congr rfl
    intro i _
    dsimp only
    by_cases hi : i ∈ I
    · rw [he i hi]
    rw [hb i hi,zero_mul,zero_mul]
  exact (ht x).symm.trans (hv.trans (ht y))

omit [Fintype κ] in
theorem Encoding.along (h : Encoding a I z M e G) (hb : b ∈ rows I) (x y : ℂ) :
    readRow e b (z x-z y) = Scale.along a b x-Scale.along a b y := by
  rw [Scale.along,Scale.along,← dotProduct_sub]
  apply sum_congr rfl
  intro i _
  dsimp only
  by_cases hi : i ∈ I
  · rw [h.lifts _ hi];rfl
  rw [hb i hi,zero_mul,zero_mul]

omit [Fintype κ] in
theorem Encoding.move (h : Encoding a I z M e G) (hb : b ∈ rows I) (hg : G g)
    (x : κ → ℝ) : readRow e (moved a g b) x = readRow e b (M g x) := by
  apply sum_congr rfl
  intro i _
  dsimp only
  by_cases hi : i ∈ I
  · rw [h.linear _ hg _ hi]
    exact mul_assoc ..
  simp only [moved,hb i hi,zero_mul]

theorem Encoding.spectrum (h : Encoding a I z M e G) {g' : Motion} (hg : G g) (hg' : G g') :
    Digits.Spectrum (M g-M g') (fun i : I => e i.val)
      (fun i : I => (a i.val).slope g - (a i.val).slope g') where
  separates _ _ he := h.injective fun i hi => he ⟨i,hi⟩
  intertwine i x := by
    rw [LinearMap.sub_apply,map_sub,h.linear g hg _ i.property,
      h.linear g' hg' _ i.property,sub_mul]

def dilate (z : ℂ → κ → ℝ) (T : ℝ) (x : ℂ) := exp T • z x

def stamps (z : ℂ → κ → ℝ) (T : ℝ) := (Axes.realAxes κ).cell ∘ dilate z T

def distortion (q : ℝ) := 4*exp (level q 1)

theorem distortion_pos (q : ℝ) : 0 < distortion q := by unfold distortion;positivity

/-- The chart is measured in unscaled coordinates. T is the log resolution. -/
structure Chart (a : ι → Coordinate P) (I : Finset ι)
    (z : ℂ → κ → ℝ) (M : Motion → Module.End ℝ (κ → ℝ))
    (e : ι → (κ → ℝ) →ₗ[ℝ] ℂ) (G : Motion → Prop)
    (q T : ℝ) (S : Finset ℂ) : Prop extends Encoding a I z M e G where
  size : Size q κ
  index : I.Nonempty
  low : level q 400 ≤ T
  high : T ≤ level q 9000
  bound : ∀ x ∈ S, ∀ y ∈ S, ‖z x-z y‖ ≤ exp (T / level q 100)
  thick : ∀ l : (κ → ℝ) →L[ℝ] ℝ, ‖l‖ = 1 →
    ∃ x ∈ S, ∃ y ∈ S, exp (-level q 170) ≤ |l (z x-z y)|
  upper : ∀ g, G g → ∀ x, ‖M g x‖ ≤ distortion q * ‖x‖
  lower : ∀ g, G g → ∀ x, ‖x‖ ≤ distortion q * ‖M g x‖
  close : ∀ g, G g → ∀ h, G h →
    (∀ i ∈ I, ‖(a i).slope g-(a i).slope h‖ ≤ exp (-level q 90)) →
    ∀ x, ‖(M g-M h) x‖ ≤ exp (-level q 89)*‖x‖

theorem Chart.acts (h : Chart a I z M e G q T S) (hs : S ⊆ P) (hg : G g) :
    Axes.Acts S (dilate z T) (dilate z T) g (M g).toAddMonoidHom (distortion q) := by
  refine ⟨(distortion_pos _).le,h.upper _ hg,h.lower _ hg,?_⟩
  intro x hx y hy
  change exp T • z x.2 - exp T • z y.2 = M g (exp T • z x.1 - exp T • z y.1)
  rw [← smul_sub,← smul_sub,map_smul]
  congr 1
  apply h.injective
  intro i hi
  have hu : matchesOf (S ×ˢ S) g ⊆ matchesOf (P ×ˢ P) g :=
    filter_subset_filter _ (product_subset_product hs hs)
  rw [h.lifts _ hi,h.linear _ hg _ hi,h.lifts _ hi,(a i).rel g _ (hu hx) _ (hu hy)]

theorem Chart.opposite (h : Chart a I z M e G q T S) (hs : S ⊆ P)
    {p : Comparison} (hp : p ∈ all S) (hg : G (ofPair p)) :
    Axes.Acts S (dilate z T) (dilate z T) (ofPair (Erdos89.Motion.opposite p))
      (-(M (ofPair p)).toAddMonoidHom) (distortion q) := by
  refine ⟨(distortion_pos _).le,fun x => by
      rw [AddMonoidHom.neg_apply,norm_neg];exact h.upper _ hg _,
    fun x => by rw [AddMonoidHom.neg_apply,norm_neg];exact h.lower _ hg _,?_⟩
  intro x hx y hy
  change exp T • z x.2 - exp T • z y.2 =
    -(M (ofPair p) (exp T • z x.1 - exp T • z y.1))
  rw [← smul_sub,← smul_sub,map_smul,← smul_neg]
  congr 1
  apply h.injective
  intro i hi
  have hu : matchesOf (S ×ˢ S) (ofPair (Erdos89.Motion.opposite p)) ⊆
      matchesOf (P ×ˢ P) (ofPair (Erdos89.Motion.opposite p)) :=
    filter_subset_filter _ (product_subset_product hs hs)
  rw [h.lifts _ hi,map_neg,h.linear _ hg _ hi,h.lifts _ hi,(a i).rel _ _ (hu hx) _ (hu hy),
    (a i).opp (comparisons_mono (offDiag_mono hs) _ hp),neg_mul]

end Erdos89.Scale

end

/-!
# Regularizing the real terminal grid
-/

noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical

namespace Erdos89.Scale

open Motion

variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}

theorem Size.real_count {N : ℕ} (hs : Size q κ) (h : Large N q C) {j : ℝ} (hj : 1 ≤ j) :
    Cap (gridCount κ ⌈exp (level q j)⌉₊) (level q (j+3/2)) := by
  refine ⟨zero_le_one.trans (gridCount_one _ _),
    le_trans ?_ (hs.grid_count h hj).le⟩
  unfold gridCount
  rw [Fintype.card_prod,Fintype.card_bool]
  exact pow_le_pow_right₀ (by simp) (by omega)

theorem Large.distortion {N : ℕ} (h : Large N q C) :
    2*Scale.distortion q + 4 ≤ exp (level q (3/2)) := by
  have ht : 1000*level q 1 ≤ level q (3/2) := by
    unfold level;cap_bound;linarith [h.size]
  unfold Scale.distortion
  cap_bound
  rw [max_def]
  split <;> linarith [h.size,h.level_ge (show (1:ℝ) ≤ 1 by norm_num)]

theorem Chart.pos (c : Chart a I z M e G q T S) : 0 < T := (level_pos ..).trans_le c.low

theorem Chart.diam (c : Chart a I z M e G q T S) (h : Large P.card q C)
    {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    ‖dilate z T x - dilate z T y‖ ≤ exp (2*T) := by
  unfold dilate
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  apply (mul_le_mul_of_nonneg_left (c.bound _ hx _ hy) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp,two_mul]
  exact add_le_add le_rfl (div_le_self c.pos.le
    (by linarith [h.level_ge (show (1:ℝ) ≤ 100 by norm_num),h.size]))

theorem Chart.count (c : Chart a I z M e G q T S) (h : Large P.card q C) :
    Cap (S.image (stamps z T)).card (level q 9004) := by
  refine ⟨Nat.cast_nonneg _, le_trans (grid_card ?_)
    ((c.size.real_count h (show (1:ℝ) ≤ 9002 by norm_num)).out (h.level_mono (by norm_num)))⟩
  intro t ht u hu i
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
  apply ((Axes.realAxes κ).gap _ _ i).trans
  apply le_trans _ (Nat.le_ceil _)
  apply (add_le_add (c.diam h hx hy) le_rfl).trans
  cap_bound
  rw [max_eq_left (by linarith [c.pos] : 0 ≤ 2*T)]
  linarith [h.step (show (9000:ℝ)+1 ≤ 9002 by norm_num),
    h.level_ge (show (1:ℝ) ≤ 9000 by norm_num),h.size,c.high]

/-- All the motion tests can be recorded with a finite motion set. -/
structure TerminalGrid (P S E : Finset ℂ) (G : Motion → Prop)
    (A : Finset Motion) (z : ℂ → κ → ℝ) (q T v : ℝ) : Prop where
  sub : E ⊆ S
  loss : ((S \ E).card:ℝ) ≤ exp (-10*q) * P.card
  many : 3*P.card ≤ 4*E.card
  uniform : Uniform P E (stamps z T) (growth q)
  good : ∀ g ∈ A, G g
  covers : ∀ g ∈ A, Covers P E (stamps z T) q (growth q) g
  visible : ∀ g ∈ A, Visible P E q g
  supply : Supply E (· ∈ A) (expense q P) v
  limit : Limit P q v

theorem Chart.grid (c : Chart a I z M e G q T S) (h : Regime P q C)
    (ha : Family P q a S G) (hn : 7*P.card ≤ 8*S.card)
    (hs : Supply S G (expense q P) v) (hv : Limit P q (v + 2*toll P)) :
    ∃ E A, TerminalGrid P S E G A z q T (v+2*toll P) := by
  let d := (Axes.realAxes κ).data S (dilate z T) (dilate z T)
  let m := ⌈exp (level q (3/2))⌉₊
  let b := gridCount κ m
  have hb : Cap b (level q 3) := (c.size.real_count h.toLarge
    (show (1:ℝ) ≤ 3/2 by norm_num)).mono (h.level_mono (by norm_num))
  have he : Cap (d.rows.card:ℝ) (level q 9004) := c.count h.toLarge
  have hk : b*d.rows.card*growth q ≤ middle q ^ 2 := by
    unfold middle growth
    rw [← Real.exp_nat_mul]
    cap_bound
    have h₁ : level q 9004 * 100 ≤ exp (8*q) := by
      unfold level;cap_bound;linarith [h.size]
    linarith [h.level_mono (show (3:ℝ) ≤ 9004 by norm_num),
      h.level_mono (show (5:ℝ) ≤ 9004 by norm_num),level_pos q 3]
  have hm : 2*distortion q+4 ≤ m := h.distortion.trans (Nat.le_ceil _)
  have h₀ (g) (hg : G g) := hk.trans (ha.mid g hg).2.1
  have hr (p) (_hp : p ∈ all S) (hg : G (ofPair p)) :
      d.Ready P b (growth q) (ofPair p) :=
    ⟨(c.acts ha.sub hg).valence (m:=m) (Axes.realAxes κ) (by linarith only [hm]),h₀ _ hg⟩
  have hq : d.Qualified P b (growth q) (regularSet S G) := by
    refine Axes.grid_qualified (S:=regularSet S G) (z:=dilate z T) (w:=dilate z T)
      (filter_subset _ _) (fun g => (M g).toAddMonoidHom)
      (fun p hp => ⟨c.acts ha.sub (mem_filter.mp hp).2.1,
        c.opposite ha.sub (mem_filter.mp hp).1 (mem_filter.mp hp).2.1⟩)
      (Axes.realAxes κ) hm ?_
    intro p hp g hg
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hp
    rcases mem_insert.mp hg with rfl|ht
    · exact h₀ _ h₁
    rw [mem_singleton.mp ht]
    exact h₀ _ h₂
  have hv' : Limit P q v :=
    le_trans (le_add_of_nonneg_right (show 0 ≤ 2*toll P by unfold toll;positivity)) hv
  obtain ⟨E,he',hl,hu,H,hh,hf⟩ := hs.uniform (d:=d) h ha.sub hv' hb (gridCount_one _ _) hq
    (by change P.card ≤ 2*S.card;omega) hr
  let A := ((all E).image ofPair).filter H
  have hg (g) (hg : g ∈ A) := hh _ (mem_filter.mp hg).2
  refine ⟨E,A,he',hl,h.shrink he' hn hl,hu,fun g t => (hg _ t).1,
    fun g t => (hg _ t).2.1,fun g t => (hg _ t).2.2,?_,hv⟩
  obtain ⟨F,hF,hR⟩ := hf
  refine ⟨F,hF,fun R hR' hh' => hR _ hR' (fun p hp h₁ => hh' p hp ?_)⟩
  exact mem_filter.mpr ⟨mem_image_of_mem _ (comparisons_mono sdiff_subset _ (hR' hp)),h₁⟩

theorem TerminalGrid.nonempty (d : TerminalGrid P S E G A z q T v) (h : Large P.card q C) :
    E.Nonempty := card_pos.mp (by have := d.many; have := h.pos; omega)

end Erdos89.Scale

end
