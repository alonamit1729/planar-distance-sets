module

public import Erdos89.PhysicalChart
public import Erdos89.Integral

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale.Physical
open Motion Spatial

variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}

def Test (a : Coordinate P) (q : ℝ) (E : Finset ℂ) :=
  ∀ j : ℕ, level q 400 ≤ j → (j:ℝ) ≤ level q 8000 → ∀ t : Label,
    ((E.filter fun x => label (exp j)⁻¹ (a.val x) = t).card:ℝ) ≤ exp (-1.9*j)*P.card

theorem Data.collect (d : Data P S a q G) (h : Regime P q C) :
    ∃ E ⊆ S, ((P \ E).card:ℝ) ≤ 2*exp (-q)*P.card ∧ Test a q E := by
  let J := (range (⌊level q 8000⌋₊ + 1)).filter fun j : ℕ => level q 400 ≤ j
  have hJ (j : ℕ) : j ∈ J ↔ level q 400 ≤ j ∧ (j:ℝ) ≤ level q 8000 := by
    simp only [J,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (level_pos ..).le,and_comm]
  have h₀ : (J.card:ℝ) ≤ exp (2*q) := by
    apply le_trans (Nat.cast_le.mpr (card_filter_le ..))
    rw [card_range,Nat.cast_add,Nat.cast_one]
    apply le_trans (add_le_add (Nat.floor_le (level_pos q 8000).le) le_rfl)
    unfold level; cap_bound
    rw [max_eq_left (by linarith [h.size] : 0 ≤ 8000*q/10000)]
    linarith [h.size]
  choose! B hb hl hc using fun j (hj : j ∈ J) => d.pop h ((hJ j).mp hj).1
    (((hJ j).mp hj).2.trans (h.level_mono (by norm_num)))
  let D := J.biUnion (fun j => S \ B j)
  let E := S \ D
  have he : E ⊆ S := sdiff_subset
  refine ⟨E,he,?_,?_⟩
  · have h₁ : (D.card:ℝ) ≤ exp (-q)*P.card := by
      apply (Nat.cast_le.mpr card_biUnion_le).trans
      rw [Nat.cast_sum]
      apply (sum_le_sum hl).trans
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply (mul_le_mul_of_nonneg_right h₀ (exp_pos _).le).trans
      rw [← exp_add,exp_le_exp]; linarith [h.size]
    have h₂ : S \ E ⊆ D := fun x hx => by
      obtain ⟨h₃,h₄⟩ := mem_sdiff.mp hx
      exact Classical.byContradiction fun h' => h₄ (mem_sdiff.mpr ⟨h₃,h'⟩)
    have hs := d.state.family.sub
    linarith [loss_card hs,loss_card he,loss_card (he.trans hs),d.loss,
      (Nat.cast_le.mpr (card_le_card h₂)).trans h₁]
  · intro j hj hj' t
    have hJ' := (hJ j).mpr ⟨hj,hj'⟩
    have h₂ : E ⊆ B j := by
      intro x hx
      obtain ⟨hx,hd⟩ := mem_sdiff.mp hx
      exact Classical.byContradiction fun h' => hd (mem_biUnion.mpr
        ⟨j,hJ',mem_sdiff.mpr ⟨hx,h'⟩⟩)
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h₂))).trans (hc j hJ' t)

end Erdos89.Scale.Physical

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale.Physical
open Motion Spatial

variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}

variable {r : ℝ}

def sh (q : ℝ) := 400*firstLevel q

theorem select_index (h : Large n q C) (hr : exp (-level q 8000) ≤ r)
    (hs : r < exp (-level q 410)) :
    ∃ j : ℕ, level q 400 ≤ j ∧ (j:ℝ) ≤ level q 8000 ∧ exp (sh q)*r ≤ (exp j)⁻¹ ∧
      49*exp (-1.9*j) ≤ r^(1.75:ℝ) := by
  have hp := (exp_pos _).trans_le hr
  have ha := (le_log_iff_exp_le hp).mpr hr
  have hb := (log_lt_iff_lt_exp hp).mpr hs
  have hd : 0 < sh q := by
    have := h.posq
    unfold sh firstLevel
    positivity
  have hd' : sh q ≤ level q 400 := by
    unfold sh
    linarith [h.first_small,h.level_mono (show (1:ℝ) ≤ 400 by norm_num),level_pos q 400]
  have hh := h.step (show (400:ℝ)+1 ≤ 410 by norm_num)
  have ht := h.tall (show (1:ℝ) ≤ 400 by norm_num)
  let j := ⌊-log r-sh q⌋₊
  have h₁ : (j:ℝ) ≤ -log r-sh q := Nat.floor_le (by linarith)
  have h₂ : -log r-sh q < (j:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨j,by linarith,by linarith,?_,?_⟩
  · rw [← Real.exp_neg,← Real.log_le_iff_le_exp (by positivity),log_mul (exp_pos _).ne' hp.ne',
      log_exp]
    linarith
  · have hc : (49:ℝ) ≤ exp (level q 400) := by linarith [Real.add_one_le_exp (level q 400)]
    apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
    rw [← Real.exp_add,Real.rpow_def_of_pos hp,exp_le_exp]
    linarith

theorem Test.spread (hE : Test a q E) (h : Regime P q C) (hs : E ⊆ P)
    {f : ℂ → ℂ} (hf : ∀ x, a.val x = (exp (sh q)) • f x) :
    Spatial.Spread (E.image f) (P.card * spreadF q) (exp (-level q 8000)) 1.75 := by
  intro x r hr
  have hp := (exp_pos _).trans_le hr
  by_cases h₀ : exp (-level q 410) ≤ r
  · have hh : 1 ≤ spreadF q*r^(1.75:ℝ) := by
      rw [spreadF,Real.rpow_def_of_pos hp,← Real.exp_add,Real.one_le_exp_iff]
      linarith [(le_log_iff_exp_le hp).mpr h₀,h.step (show (410:ℝ)+1 ≤ 450 by norm_num),
        level_pos q 410]
    rw [mul_assoc]
    exact le_trans (Nat.cast_le.mpr ((card_filter_le ..).trans
      (card_image_le.trans (card_le_card hs)))) (le_mul_of_one_le_right (by positivity) hh)
  obtain ⟨j,hj,hj',hjr,hk⟩ := select_index h.toLarge hr (not_le.mp h₀)
  let D := E.filter fun y => ‖f y - x‖ ≤ r
  have hd : disk (E.image f) x r ⊆ D.image f := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hy,hz'⟩)
  let v := (exp j)⁻¹
  have ht : ((D.image (fun z => label v (a.val z))).card:ℝ) ≤ 49 := by
    apply le_trans (cells_few a.val (m:=2) (by unfold v; positivity) ?_) (by norm_num)
    intro y hy z hz
    rw [hf,hf,← smul_sub,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    have h₁ := (mem_filter.mp hy).2
    have h₂ := (mem_filter.mp hz).2
    have h₃ : ‖f y - f z‖ ≤ 2*r := by
      linarith [norm_sub_le_norm_sub_add_norm_sub (f y) x (f z),norm_sub_rev x (f z)]
    push_cast
    unfold v
    linarith [mul_le_mul_of_nonneg_left h₃ (exp_pos (sh q)).le]
  have h₁ : (D.card:ℝ) ≤ 49*(exp (-1.9*j)*P.card) := by
    refine occupancy ht (by positivity) (fun y _ =>
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
        (show D ⊆ E from filter_subset ..)))).trans (hE j hj hj' _))
  apply (Nat.cast_le.mpr ((card_le_card hd).trans card_image_le)).trans
  apply h₁.trans
  have h₂ : 1 ≤ spreadF q := Real.one_le_exp (level_pos ..).le
  rw [← mul_assoc,mul_comm _ (P.card:ℝ)]
  exact (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h₂) (by positivity))

end Erdos89.Scale.Physical

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale.Physical
open Motion Spatial

variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}

theorem initial (h : Regime P q C) :
    ∃ E ⊆ P, ((P \ E).card:ℝ) ≤ 2*exp (-q)*P.card ∧
      ∃ d c : ℂ, d ≠ 0 ∧ (∀ x ∈ E.image (direct d c), ‖x‖ ≤ 1) ∧
        Spatial.Spread (E.image (direct d c)) (P.card * spreadF q)
          (exp (-level q 8000)) 1.75 := by
  obtain ⟨S,a,G,hS⟩ := get_data h
  obtain ⟨E,he,hl,hE⟩ := hS.collect h
  obtain ⟨d,c,hd,ha⟩ := hS.affine
  let v : ℂ := exp (sh q)
  have hv : v ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  have hf (x) : a.val x = exp (sh q) • direct (d/v) (c/v) x := by
    rw [ha,Complex.real_smul,direct]
    change _ = v * _
    field_simp
  have he' := he.trans hS.state.family.sub
  refine ⟨E,he',hl,d/v,c/v,div_ne_zero hd hv,?_,hE.spread h he' hf⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have hb : ‖a.val y‖ ≤ exp (sh q) := hS.state.family.bounded true y (he hy)
  rw [hf,norm_smul,Real.norm_of_nonneg (exp_pos _).le] at hb
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (exp_pos (sh q))


end Erdos89.Scale.Physical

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

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

theorem thin_enough (hn : Large n q C) (hb : exp (3*q) ≤ b) (hd : ¬Dense E n b 256) :
    (E.card:ℝ) ≤ exp (-q)*n := by
  have h₀ : 256 ≤ exp q := by linarith [hn.size,Real.add_one_le_exp q]
  by_contra! hh
  apply hd
  unfold Dense
  calc
    _ ≤ exp q*(n:ℝ)^2 := by gcongr
    _ = exp (3*q) * (exp (-q)*n)^2 := by
      rw [mul_pow,← mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
      norm_num
      ring_nf; simp
    _ ≤ _ := by gcongr

theorem Spread.extend (hs : Spread P (n*F) (Z^100)⁻¹ 1.75)
    (sc : ScaleOK n Z F) (ht : exp T = Z^100)
    (hZ : exp (T/100) = Z)
    (he : E ⊆ P) (hf : ∀ x ∈ E, people P (Z^100)⁻¹ (label (Z^100)⁻¹ x) ≤ n/Z^177) :
    Spread E (n*F) (exp (-(1.01*T))) 1.75 := by
  intro x r hr
  have hn := sc.npos
  have hz := sc.pos
  have hf' := sc.Fpos
  have ht' : 0 ≤ T := one_le_exp_iff.mp (ht.symm ▸ one_le_pow₀ sc.one)
  rcases le_total (Z^100)⁻¹ r with hu|hu
  · exact hs.mono he x r hu
  let D := disk E x r
  let v := (Z^100)⁻¹
  have hm : ((D.image (label v)).card:ℝ) ≤ 49 := by
    refine le_trans (cells_few id (m:=2) (T:=D) sc.tiny ?_) (by norm_num)
    intro y hy z hz'
    apply (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
    have hy' := (mem_filter.mp hy).2
    have hz'' := (mem_filter.mp hz').2
    simp only [id_eq,Nat.cast_ofNat]
    linarith [norm_sub_rev x z]
  have hd : D ⊆ P := (filter_subset ..).trans he
  have h₁ : (D.card:ℝ) ≤ 49*(n/Z^177) := by
    exact occupancy hm (by positivity) (fun y hy =>
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hd))).trans
        (hf y (mem_filter.mp hy).1))
  apply h₁.trans
  rw [div_eq_mul_inv,mul_comm _ (_ * _),mul_right_comm]
  apply mul_le_mul (by have := sc.wide; gcongr; linarith) _ (by positivity) (by positivity)
  refine le_trans ?_ (rpow_le_rpow (exp_pos _).le hr (by norm_num : (0:ℝ) ≤ 1.75))
  rw [← hZ,← Real.exp_nat_mul,← exp_neg,← Real.exp_mul,exp_le_exp]
  norm_num
  linarith

theorem extend_one (hn : Large n q C) (hq : Quota n b (spreadF q))
    (hb : exp (3*q) ≤ b) (ht : level q 7000 ≤ T) (hu : 3.3*T ≤ log n)
    (hp : P.card ≤ n) (hd : ∀ x ∈ P, ‖x‖ ≤ 1) (hf : Few P n b)
    (hs : Spread P (n*spreadF q) (exp (-T)) 1.75) :
    ∃ E ⊆ P, ((P \ E).card:ℝ) ≤ exp (-q)*n ∧
      Spread E (n*spreadF q) (exp (-(1.01*T))) 1.75 := by
  let Z := exp (T/100)
  let v := (Z^100)⁻¹
  have hz : exp T = Z^100 := by
    unfold Z
    rw [← exp_nat_mul]; congr 1; norm_num; ring
  rw [exp_neg,hz] at hs
  have sc : ScaleOK n Z (spreadF q) := by
    refine ⟨by linarith [hq.big,hq.ratio],?_,?_,?_⟩
    · unfold spreadF Z
      rw [exp_le_exp]
      linarith [hn.step (show (450:ℝ)+1 ≤ 7000 by norm_num),level_pos q 450]
    · rw [hn.log,spreadF,exp_le_exp]
      linarith [hn.level_ge (show (1:ℝ) ≤ 450 by norm_num),hn.size]
    · unfold Z
      rw [← exp_nat_mul,← le_log_iff_exp_le hq.npos]
      norm_num
      linarith
  let B := P.filter fun x => (n:ℝ)/Z^177 ≤ people P v (label v x)
  have hB : Whole v B P := Whole.choose P v (fun t => n/Z^177 ≤ people P v t)
  have hT : Traffic B n Z (spreadF q) := by
    refine ⟨sc,fun _ h => hd _ (hB.sub h),(card_le_card hB.sub).trans hp,hs.mono hB.sub,?_⟩
    intro t ht'
    rw [hB.exact ht']
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht'
    exact (mem_filter.mp hx).2
  have hlog : level q 3000 ≤ b := by
    apply le_trans _ hb; unfold level; rw [exp_le_exp]; linarith [hn.size]
  have hl := thin_enough hn hb (hT.impossible hn hq hlog ht hz (hf.sub hB.sub))
  refine ⟨P \ B,sdiff_subset,?_,hs.extend sc hz rfl sdiff_subset ?_⟩
  · apply le_trans _ hl
    exact Nat.cast_le.mpr (card_le_card fun x hx => by
      obtain ⟨hx,hh⟩ := mem_sdiff.mp hx
      exact Classical.byContradiction fun h => hh (mem_sdiff.mpr ⟨hx,h⟩))
  · intro x hx
    obtain ⟨hx,hb⟩ := mem_sdiff.mp hx
    exact le_of_not_ge fun h => hb (mem_filter.mpr ⟨hx,h⟩)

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

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

theorem iterate_spread (hn : Large n q C) (hq : Quota n b (spreadF q))
    (hb : exp (3*q) ≤ b) (hp : P.card ≤ n) (hd : ∀ x ∈ P, ‖x‖ ≤ 1) (hf : Few P n b)
    (hs : Spread P (n*spreadF q) (exp (-level q 8000)) 1.75)
    (j : ℕ) (hu : 3.3*T ≤ log n) (ht : T ≤ level q 8000*(1.01:ℝ)^j) :
    ∃ E ⊆ P, ((P \ E).card:ℝ) ≤ j*exp (-q)*n ∧
      Spread E (n*spreadF q) (exp (-T)) 1.75 := by
  induction j generalizing T with
  | zero =>
    simp only [pow_zero,mul_one] at ht
    refine ⟨P,Subset.rfl,by simp,fun x r hr => hs x r ?_⟩
    exact (exp_le_exp.mpr (neg_le_neg ht)).trans hr
  | succ j ih =>
    by_cases hw : T ≤ level q 8000
    · refine ⟨P,Subset.rfl,by simp; positivity,fun x r hr => hs x r ?_⟩
      exact (exp_le_exp.mpr (neg_le_neg hw)).trans hr
    have h₀ : level q 7000 ≤ T/1.01 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1.01)]
      linarith [lt_of_not_ge hw,hn.step (show (7000:ℝ)+1 ≤ 8000 by norm_num),level_pos q 7000]
    have h₁ : 3.3*(T/1.01) ≤ log n := by
      rw [← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ) < 1.01)]
      linarith [lt_of_not_ge hw,level_pos q 8000]
    have h₂ : T/1.01 ≤ level q 8000*(1.01:ℝ)^j := by
      rw [pow_succ,← mul_assoc] at ht
      rwa [div_le_iff₀ (by norm_num : (0:ℝ) < 1.01)]
    obtain ⟨E,he,hl,hs⟩ := ih h₁ h₂
    obtain ⟨B,hB,hb',hs'⟩ := extend_one hn hq hb h₀ h₁
      ((card_le_card he).trans hp) (fun _ h => hd _ (he h)) (hf.sub he) hs
    rw [mul_div_cancel₀ _ (by norm_num : (1.01:ℝ) ≠ 0)] at hs'
    refine ⟨B,hB.trans he,?_,hs'⟩
    push_cast
    linarith [loss_card he,loss_card hB,loss_card (hB.trans he)]

def manySteps (q : ℝ) := ⌈20000*q⌉₊

theorem manySteps_enough (hn : Large n q C) :
    log n / 3.3 ≤ level q 8000 * (1.01:ℝ)^(manySteps q) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn.pos
  have hl : log n ≤ exp (100*q) := by
    rw [← hn.log]; exact Real.log_le_log hp (show (n:ℝ) ≤ 2*n by linarith)
  have h₁ : 1 ≤ level q 8000 := by linarith [hn.tall (show (1:ℝ) ≤ 8000 by norm_num)]
  apply le_trans (b:=exp (100*q)) (by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3.3)]; linarith [exp_pos (100*q)])
  apply le_trans _ (le_mul_of_one_le_left (by positivity) h₁)
  conv_rhs => lhs; rw [← exp_log (by norm_num : (0:ℝ) < 1.01)]
  rw [← exp_nat_mul,exp_le_exp]
  have h₂ : 1/200 ≤ Real.log (1.01:ℝ) := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 1.01)]
  have h₃ : 20000*q ≤ (manySteps q:ℝ) := Nat.le_ceil _
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (manySteps q))]

theorem manySteps_loss (hn : Large n q C) :
    ((manySteps q:ℝ)+2)*exp (-q) ≤ exp (-q/2) := by
  have h := hn.very_small
  have hq := hn.posq
  have he : Cap (manySteps q:ℝ) (q/4) := by
    have h₀ : Cap (20000*q) (q/8) := by cap_bound; linarith [hn.size]
    exact (h₀.ceil (by positivity)).mono (by linarith [hn.size])
  cap_bound
  rw [max_def]
  split <;> linarith [hn.size]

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

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

theorem Regime_quota (h : Regime P q C) (hc : 1 ≤ C)
    (hr : Cap (1024*credit+64) q) (hm : LowCost M) (hm' : 1 ≤ M) (hM : M ≤ exp q) :
    ∃ b, Quota P.card b (spreadF q) ∧ exp (3*q) ≤ b ∧ Few P P.card b := by
  let b := ⌈exp (3*q)⌉₊
  have hb : exp (3*q) ≤ b := Nat.le_ceil _
  have hb' : Cap (b:ℝ) (4*q) := ((Cap.unit _).ceil
    (show 0 ≤ 3*q by linarith [h.size])).mono (by linarith [h.size])
  have hbp : Cap ((b:ℝ)^10) (40*q) := by cap_bound; linarith [h.size]
  have hq : exp q ≤ b := (exp_le_exp.mpr (by linarith [h.size])).trans hb
  refine ⟨b,⟨?_,?_,?_,?_,⟨C,hc,h.incidences,h.const.le.trans hq,?_⟩,
    ⟨M,hm',hm,hM.trans hq⟩⟩,hb,?_⟩
  · linarith [h.size,Real.add_one_le_exp q]
  · rw [h.card]; exact hbp.le.trans (exp_le_exp.mpr (by linarith [h.big,h.size]))
  · exact hb'.le.trans (exp_le_exp.mpr (by
      linarith [h.level_ge (show (1:ℝ) ≤ 450 by norm_num),h.size]))
  · rw [spreadF,log_exp,level]
    exact (exp_le_exp.mpr (by linarith [h.size])).trans hq
  · have := h.const
    apply le_trans _ hb
    cap_bound
    linarith [h.size]
  · have hv := h.distances h.ratio_le
    unfold Few
    conv_rhs => rw [h.card]
    cap_bound
    linarith [h.size]

theorem to_root (hn : Large n q C) (hF : 1 ≤ F)
    (hp : P.card ≤ n)
    (hs : Spread P (n*F) (exp (-(log n / 3.3))) 1.75) :
    Spread P (n*F) (√n)⁻¹ 1.05 := by
  let Z := exp (log n / 330)
  have hz : 1 ≤ Z := one_le_exp (by linarith [hn.big,hn.size])
  have he : exp (-(log n / 3.3)) = (Z^100)⁻¹ := by
    rw [exp_neg]
    unfold Z
    rw [← exp_nat_mul]
    norm_num
    ring_nf
  have hg : √(n:ℝ) = Z^165 := by
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn.pos
    unfold Z
    rw [← exp_nat_mul]
    conv_lhs => rw [← exp_log hn',← Real.exp_half]
    norm_num; ring_nf
  rw [he] at hs
  rw [hg]
  exact scale_spread hz hF hp hs

theorem extended (h : Regime P q C) (hc : 1 ≤ C)
    (hr : Cap (1024*credit+64) q) (hm : LowCost M) (hm' : 1 ≤ M) (hM : M ≤ exp q) :
    ∃ E ⊆ P, ((P \ E).card:ℝ) ≤ exp (-q/2)*P.card ∧
      ∃ d c : ℂ, d ≠ 0 ∧ (∀ x ∈ E.image (direct d c), ‖x‖ ≤ 1) ∧
        Spread (E.image (direct d c)) (P.card*spreadF q) (√P.card)⁻¹ 1.05 := by
  obtain ⟨b,hq,hb,hf⟩ := Regime_quota h hc hr hm hm' hM
  obtain ⟨U,hu,hl,d,c,hd,hp,hs⟩ := Physical.initial h
  let F := direct d c
  have hk : (U.image F).card = U.card := card_image_of_injective _ (direct_injective hd c)
  have h₁ : Few (U.image F) P.card b := by
    unfold Few
    rw [show distinctDistances (U.image F) = _ from distinctDistances_direct hd c U]
    exact hf.sub hu
  have h₂ : (U.image F).card ≤ P.card := hk.trans_le (card_le_card hu)
  have h₃ : 3.3*(log P.card / 3.3) ≤ log P.card := by
    rw [mul_div_cancel₀ _ (by norm_num : (3.3:ℝ) ≠ 0)]
  obtain ⟨B,hB,hL,hS⟩ := iterate_spread h.toLarge hq hb h₂ hp h₁ hs (manySteps q)
    h₃ (manySteps_enough h.toLarge)
  let E := U.filter fun x => F x ∈ B
  have he : E ⊆ U := filter_subset ..
  have he' : E.image F = B := by
    refine Subset.antisymm (image_subset_iff.mpr fun x hx => (mem_filter.mp hx).2) ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hB hy)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hy⟩)
  have he'' : (B.card:ℝ) = E.card := by
    rw [← he',card_image_of_injective _ (direct_injective hd c)]
  refine ⟨E,he.trans hu,?_,d,c,hd,?_⟩
  · have hv := mul_le_mul_of_nonneg_right (manySteps_loss h.toLarge)
      (Nat.cast_nonneg (α:=ℝ) P.card)
    have hv' := loss_card hB
    rw [hk] at hv'
    linarith [loss_card hu,loss_card (he.trans hu)]
  · change (∀ x ∈ E.image F, ‖x‖ ≤ 1) ∧ Spread (E.image F) _ _ _
    rw [he']
    exact ⟨fun _ h' => hp _ (hB h'),to_root h.toLarge hq.oneF ((card_le_card hB).trans h₂) hS⟩


end Erdos89.Spatial

end
