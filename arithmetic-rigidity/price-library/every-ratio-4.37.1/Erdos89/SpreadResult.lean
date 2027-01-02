module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.LastScale

@[expose] public section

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

def push (d c : ℂ) : Segment → Segment := Prod.map (direct d c) (direct d c)
def carry (d c : ℂ) : Comparison → Comparison := Prod.map (push d c) (push d c)

variable {d c : ℂ}

theorem push_inj (hd : d ≠ 0) (c : ℂ) : Function.Injective (push d c) :=
  (direct_injective hd c).prodMap (direct_injective hd c)

theorem push_mem (hd : d ≠ 0) (c : ℂ) (hp : p ∈ P.offDiag) :
    push d c p ∈ (P.image (direct d c)).offDiag := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp hp
  exact mem_offDiag.mpr ⟨mem_image_of_mem _ h₁,mem_image_of_mem _ h₂,
    (direct_injective hd c).ne h₃⟩

theorem push_vec (d c : ℂ) (p : Segment) : vec (push d c p) = d*vec p := by
  simp [push,direct,vec,mul_sub]

theorem carry_mem (hd : d ≠ 0) (c : ℂ) (hz : z ∈ All P) :
    carry d c z ∈ All (P.image (direct d c)) := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_comparisons.mp hz
  refine mem_comparisons.mpr ⟨push_mem hd c h₁,push_mem hd c h₂,?_⟩
  simpa [lengthOf,carry,push,dist_direct] using congrArg (fun x => ‖d‖ * x) h₃

theorem push_cap (hd : d ≠ 0) (c : ℂ) (hp : LineCap P b p) :
    LineCap (P.image (direct d c)) b (push d c p) := by
  unfold LineCap
  apply le_trans _ hp
  apply le_trans _ (card_image_le (f:=direct d c) (s:=P.filter (Spin.Joined p)))
  apply card_le_card
  intro x hx
  obtain ⟨hx,t,he⟩ := mem_filter.mp hx
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  apply mem_image_of_mem
  refine mem_filter.mpr ⟨hx',t,mul_left_cancel₀ hd ?_⟩
  rw [push_vec] at he
  simp only [push,Prod.map_fst,direct] at he
  linear_combination he

theorem twist_prod (i : Bool) (x y : ℂ) : twist i (x*y) = twist i x * twist i y := by
  cases i <;> simp [twist]

theorem carry_slope (hd : d ≠ 0) (c : ℂ) (hz : z ∈ All P) (i : Bool) :
    (move i (carry d c z)).u * twist i d = d*(move i z).u := by
  have hh : twist i (vec z.1) ≠ 0 := by
    have hv : vec z.1 ≠ 0 := sub_ne_zero.mpr (mem_offDiag.mp (mem_comparisons.mp hz).1).2.2.symm
    exact norm_ne_zero_iff.mp (by rw [twist_norm]; exact norm_ne_zero_iff.mpr hv)
  apply mul_right_cancel₀ hh
  have he := send_vec i (carry_mem hd c hz)
  change vec (push d c z.2) = _ * twist i (vec (push d c z.1)) at he
  rw [push_vec,push_vec,twist_prod,send_vec i hz] at he
  rw [mul_assoc,mul_assoc]
  exact he.symm

theorem carry_send (hd : d ≠ 0) (c : ℂ) (hz : z ∈ All P) (i : Bool) (x : ℂ) :
    send i (move i (carry d c z)) (direct d c x) = direct d c (send i (move i z) x) := by
  have he := send_sub i (move i (carry d c z)) (direct d c x) (carry d c z).1.1
  rw [send_fst] at he
  change _ - direct d c z.2.1 = _ * twist i (direct d c x - direct d c z.1.1) at he
  have he' := send_sub i (move i z) x z.1.1
  rw [send_fst] at he'
  rw [show direct d c x - direct d c z.1.1 = d*(x-z.1.1) by simp [direct,mul_sub],
    twist_prod,← mul_assoc,carry_slope hd c hz,mul_assoc,← he'] at he
  rw [sub_eq_iff_eq_add.mp he]
  unfold direct
  ring

theorem carry_freq (hd : d ≠ 0) (c : ℂ) (hz : z ∈ All P) (i : Bool) :
    Spin.freq i (P.image (direct d c)) (move i (carry d c z)) ≤ Spin.freq i P (move i z) := by
  apply le_trans _ (card_image_le (f:=direct d c) (s:=dom i P (move i z)))
  apply card_le_card
  intro y hy
  obtain ⟨hy,h⟩ := mem_filter.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [carry_send hd c hz] at h
  obtain ⟨t,ht,he⟩ := mem_image.mp h
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,(direct_injective hd c he) ▸ ht⟩)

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

def LowOn (E : Finset ℂ) (n : ℕ) (F M : ℝ) :=
  ∀ U ⊆ E, ∀ (A : Finset Comparison) (B : ℕ), A ⊆ All U →
    (∀ r ∈ A, LineCap U B r.1) →
    (∀ r ∈ A, ∀ i, (Spin.freq i U (move i r):ℝ) ≤ √n * F^50) →
    (A.card:ℝ) ≤ M*(B+1)*(1+log F)*n^3

theorem LowCost.original (hm : LowCost M) (h : LowScale (√n) F n)
    {d c : ℂ} (hd : d ≠ 0) (he : E.card ≤ n) (hp : ∀ x ∈ E.image (direct d c), ‖x‖ ≤ 1)
    (hs : Spread (E.image (direct d c)) (n*F) (√n)⁻¹ 1.05) :
    LowOn E n F M := by
  intro U hu A B ha hl hf
  have hi : Function.Injective (carry d c) :=
    (push_inj hd c).prodMap (push_inj hd c)
  have h₁ := image_mono (direct d c) hu
  rw [← card_image_of_injective A hi]
  apply hm h (card_image_le.trans ((card_le_card hu).trans he))
    (fun _ hx => hp _ (h₁ hx)) (hs.mono h₁)
  · exact image_subset_iff.mpr (fun z hz => carry_mem hd c (ha hz))
  · intro z hz'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hz'
    exact push_cap hd c (hl z hz)
  · intro z hz' i
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hz'
    exact (Nat.cast_le.mpr (carry_freq hd c (ha hz) i)).trans (hf z hz i)

theorem root_scale (h : Large n q C) : LowScale (√n) (spreadF q) n := by
  have h₀ : 100 ≤ spreadF q := by
    unfold spreadF
    linarith [Real.add_one_le_exp (level q 450),h.tall (show (1:ℝ) ≤ 450 by norm_num)]
  refine ⟨h₀,Real.le_sqrt_of_sq_le ?_,(Real.sq_sqrt (Nat.cast_nonneg _)).le,?_⟩
  · conv_rhs => rw [h.card]
    unfold spreadF
    rw [← pow_mul,← exp_nat_mul,exp_le_exp]
    norm_num
    apply le_trans _ h.scale.le
    unfold level; cap_bound; linarith [h.size]
  · rw [h.log,spreadF,exp_le_exp]
    linarith [h.level_ge (show (1:ℝ) ≤ 450 by norm_num),h.size]

open Filter

def fieldSpread (n : ℕ) := spreadF (W n / 100)

/-- Spatial spread and the two-motion estimate, valid on all subsets
of the surviving points in the original coordinates. -/
theorem spread_result :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n →
      ratio P ≤ Real.exp (W n / 100) →
    ∃ E ⊆ P, ((P \ E).card:ℝ) ≤ exp (-W n/200)*n ∧
      LowOn E n (fieldSpread n) M ∧
      ∃ d c : ℂ, d ≠ 0 ∧ (∀ x ∈ E.image (direct d c), ‖x‖ ≤ 1) ∧
        Spread (E.image (direct d c)) (n*fieldSpread n) (√n)⁻¹ 1.05 := by
  obtain ⟨M,hM,hm⟩ := low_cost
  obtain ⟨C,hC,hc⟩ := sparse_count
  have ht := Real.tendsto_exp_atTop.comp
    (tendsto_W.atTop_div_const (show (0:ℝ)<100 by norm_num))
  refine ⟨M,hM,?_⟩
  filter_upwards [Scale.eventually_large C (by linarith),
    ht.eventually_ge_atTop M,ht.eventually_ge_atTop (1024*credit+64)] with n hn h₁ h₂
  rintro P rfl hp
  have hr : Regime P (W P.card/100) C :=
    ⟨hn,hp,hc⟩
  obtain ⟨E,he,hl,d,c,hd,hE,hs⟩ := extended hr hC ⟨by have := credit_pos; positivity,h₂⟩ hm hM h₁
  exact ⟨E,he,by convert hl using 2; ring_nf,hm.original (root_scale hn) hd (card_le_card he)
    hE hs,d,c,hd,hE,hs⟩


end Erdos89.Spatial

end
