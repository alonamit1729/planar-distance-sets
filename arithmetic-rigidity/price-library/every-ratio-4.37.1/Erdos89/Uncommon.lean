module

public import Erdos89.SumSupport

@[expose] public section

/-!
# The cost of less frequent sums

The source sum of a comparison is tested only through the cell labels and
the direct motion in the other ordering. This permits the use of a single
weighted allowance per original motion.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

variable [Add ι]

def Popular (P : Finset ℂ) (T : ℝ) (p : Segment) : Prop :=
  P.card * d.sizeX (d.X p.1) ≤ T^12 * d.conv (d.total p)

/-- Cover certificate for a fixed motion g and a selection of comparisons. -/
def Lists (b : ℝ) (S : Finset Comparison) : Prop :=
  ∃ L : ι × κ → Finset ι, (∀ c ∈ d.rows ×ˢ d.cols, ((L c).card:ℝ) ≤ b) ∧
    ∀ z ∈ S, ∀ c ∈ d.edges (ofPair (opposite z)), d.total z.1 ∈ L c

variable {d} {S : Finset Comparison}

theorem Lists.mono {U : Finset Comparison} (h : d.Lists b S) (hu : U ⊆ S) : d.Lists b U := by
  obtain ⟨L,hL,he⟩ := h
  exact ⟨L,hL,fun _ hz => he _ (hu hz)⟩

theorem allowance_conv (ht : 1 ≤ T) (hL : d.Lists b S)
    (hopp : ∀ z ∈ S, d.Good P T (opposite z))
    (hbad : ∀ z ∈ S, ¬d.Popular P T z.1) :
    T^8 * (∑ s ∈ S.image (fun z => d.total z.1), d.conv s) ≤ b * (d.U.card:ℝ)^2 := by
  obtain ⟨L,hl,he⟩ := hL
  rw [mul_sum]
  apply le_trans _ (d.allowance_le hl (S.image (fun z => d.total z.1)))
  apply sum_le_sum
  intro s hs
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
  have h₁ : P.card * d.sizeX (d.X z.1.1) ≤ T^4 * d.volume (ofPair (opposite z)) :=
    (hopp z hz).coverage
  have h₂ := d.volume_le_allowance (he _ hz)
  have h₃ := lt_of_not_ge (hbad z hz)
  have ht' : 0 < T := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < T^4 by positivity)
  exact le_trans (by linarith) (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ T^4))

theorem uncommon_one (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hs : S ⊆ all d.U) (hk : 0 < mass P g) (hv : d.Valence b g)
    (hg : ∀ z ∈ S, ofPair z = g)
    (hL : d.Lists b S) (hx : ∀ z ∈ S, d.Good P T z)
    (hy : ∀ z ∈ S, d.Good P T (backwards z))
    (hopp : ∀ z ∈ S, d.Good P T (opposite z))
    (hbad : ∀ z ∈ S, ¬d.Popular P T z.1) :
    (S.card:ℝ)*T^2 ≤ b^3 * (mass P g)^2 := by
  let f := fun z : Comparison => d.total z.1
  let A := d.kept P T g
  let B := S.image f
  have hf : ∀ z ∈ S, f z ∈ B := fun _ h => mem_image_of_mem _ h
  have h₁ (s : ι) : freq S f s * (P.card:ℝ)^2 ≤ (b * mass P g * T^3)^2 * d.conv s := by
    apply le_trans _ (kept_sum_bound ht hb hk hv s)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun z => (left z,right z))
    · intro z hz
      obtain ⟨hz',he⟩ := mem_filter.mp hz
      have hz : z ∈ S := hz'
      have hm := hg z hz
      subst g
      have h' := hy z hz
      unfold Good at h'
      rw [backwards_motion (hs hz)] at h'
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨left_mem (hs hz),hx z hz⟩,
        mem_filter.mpr ⟨right_mem (hs hz),h'⟩⟩,he⟩
    · exact fun _ _ _ _ h => congrArg (fun z => (left z,right z)) h
  have h₂ := sum_le_sum (s:=B) (fun s _ => h₁ s)
  rw [← sum_mul,← mul_sum,freq_sum hf] at h₂
  have h₃ : T^8 * (∑ s ∈ B, d.conv s) ≤ b * (P.card:ℝ)^2 := by
    apply (allowance_conv ht hL hopp hbad).trans
    have hb' : 0 < b := by linarith
    gcongr
  have hn' : (0:ℝ) < P.card := by exact_mod_cast hn
  have hT : 0 < T := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < (P.card:ℝ)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg T),
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg (b*mass P g))]

end Cells
end Erdos89
