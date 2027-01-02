module

public import Erdos89.Triangular

@[expose] public section

/-!
# Bi-Lipschitz action in the adapted frame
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

def complexAxes (ι : Type*) [Fintype ι] : Axes (ι → ℂ) (ι × Bool) where
  coord i := AddMonoidHom.mk' (fun z => Axes.plane.coord i.2 (z i.1))
    (fun _ _ => map_add _ _ _)
  proj i z := (Axes.plane.proj i.2 (z i.1)).trans (norm_le_pi_norm z _)
  norm z r hr h := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*r)).mpr
    fun i => Axes.plane.norm _ _ hr (fun j => h (i,j))

theorem dot_norm (c t : ι → ℂ) : ‖c ⬝ᵥ t‖ ≤ Fintype.card ι * ‖c‖ * ‖t‖ := by
  rw [dotProduct,mul_assoc,← card_univ,← nsmul_eq_mul,← sum_const]
  apply (norm_sum_le ..).trans
  exact sum_le_sum fun i _ => by
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)

theorem Coordinate.opp (a : Coordinate P) {t : Comparison} (ht : t ∈ all P) :
    a.slope (ofPair (opposite t)) = - a.slope (ofPair t) := by
  obtain ⟨h₁,h₂,hn⟩ := mem_offDiag.mp (mem_comparisons.mp ht).1
  have hne : a.val t.1.1 - a.val t.1.2 ≠ 0 :=
    sub_ne_zero.mpr (fun e => hn (a.inj h₁ h₂ e))
  apply mul_right_cancel₀ hne
  rw [neg_mul,← a.eq ht,neg_sub]
  exact (a.eq (opposite_mem ht)).symm

def transform (a : ι → Coordinate P) (g : Motion) (c : ι → ι → ℂ) :
    (ι → ℂ) →+ (ι → ℂ) :=
  AddMonoidHom.mk' (fun t j => (a j).slope g * t j + c j ⬝ᵥ t) (by
    intro x y
    ext1 j
    simp only [Pi.add_apply,dotProduct_add,mul_add]
    abel)

variable {R : ℝ} {c : ι → ι → ℂ}

theorem transform_bounds (hr : 1 ≤ R)
    (hh : ∀ i, ‖(a i).slope g‖ ≤ R ∧ 1 ≤ ‖(a i).slope g‖ * R)
    (hc : ∀ i, Fintype.card ι * ‖c i‖ * (2*R) ≤ 1) (t : ι → ℂ) :
    ‖transform a g c t‖ ≤ 2*R*‖t‖ ∧ ‖t‖ ≤ 2*R*‖transform a g c t‖ := by
  have hr' : 0 < R := by linarith
  have he (i) : 2*R * ‖c i ⬝ᵥ t‖ ≤ ‖t‖ := by
    linarith only [mul_le_mul_of_nonneg_left (dot_norm (c i) t) (show 0 ≤ 2*R by positivity),
      mul_le_mul_of_nonneg_right (hc i) (norm_nonneg t)]
  constructor
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    have h₁ := mul_le_mul (hh i).1 (norm_le_pi_norm t i) (norm_nonneg _) hr'.le
    have h₂ := le_mul_of_one_le_left (norm_nonneg (c i ⬝ᵥ t)) (show 1 ≤ 2*R by linarith)
    linarith only [h₁,h₂,he i,le_mul_of_one_le_left (norm_nonneg t) hr]
  have h₁ : ‖t‖ ≤ R*‖transform a g c t‖ + ‖t‖/2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have h₂ := le_mul_of_one_le_left (norm_nonneg (t i)) (hh i).2
    have h₃ : ‖(a i).slope g * t i‖ ≤ ‖transform a g c t‖ + ‖c i ⬝ᵥ t‖ := by
      apply le_trans _ (add_le_add (norm_le_pi_norm (transform a g c t) i) le_rfl)
      change _ ≤ ‖(a i).slope g * t i + c i ⬝ᵥ t‖ + _
      simpa using norm_sub_le ((a i).slope g * t i + c i ⬝ᵥ t) (c i ⬝ᵥ t)
    rw [norm_mul] at h₃
    linarith only [h₂,he i,mul_le_mul_of_nonneg_left h₃ hr'.le]
  linarith


theorem transform_eq (he : ∀ i, Describes a w (residual a g i (w i)) (c i))
    {s t : Segment} (ht : t ∈ matchesOf (P ×ˢ P) g)
    (hs : s ∈ matchesOf (P ×ˢ P) g) :
    samples a w t.2 - samples a w s.2 =
      transform a g c (samples a w t.1 - samples a w s.1) := by
  ext1 i
  change along a (w i) t.2 - along a (w i) s.2 =
    (a i).slope g * (along a (w i) t.1 - along a (w i) s.1)
      + c i ⬝ᵥ (samples a w t.1 - samples a w s.1)
  rw [dotProduct_sub,← he i,← he i (s.1),along_residual ht hs]
  ring

theorem Frame.actions (h : Frame a S I G B D w) (hs : S ⊆ P)
    (hd : 0 < D) (hr : 1 ≤ R)
    (hh : ∀ g, G g → ∀ i, ‖(a i).slope g‖ ≤ R ∧ 1 ≤ ‖(a i).slope g‖ * R)
    (hk : Fintype.card ι * (3^I.card * B) * (2*R) ≤ D) :
    ∃ F : Motion → ((ι → ℂ) →+ (ι → ℂ)),
    ∀ t ∈ all S, G (ofPair t) →
      Axes.Acts S (samples a w) (samples a w) (ofPair t) (F (ofPair t)) (2*R) ∧
      Axes.Acts S (samples a w) (samples a w) (ofPair (opposite t)) (-(F (ofPair t))) (2*R) := by
  choose! m hm he hm' using h.near
  refine ⟨fun g => transform a g (m g),?_⟩
  intro t ht hg
  let g := ofPair t
  have hl (j) : Fintype.card ι * ‖m g j‖ * (2*R) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hd
    have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hm' g hg j) (Nat.cast_nonneg (Fintype.card ι): (0:ℝ) ≤ _))
      (show 0 ≤ 2*R by linarith)
    linarith only [h₁,hk]
  have hb := transform_bounds hr (hh _ hg) hl
  have hu {x : Segment} {g : Motion} (hx : x ∈ matchesOf (S ×ˢ S) g) :
      x ∈ matchesOf (P ×ˢ P) g :=
    filter_subset_filter _ (product_subset_product hs hs) hx
  refine ⟨⟨by linarith,fun x => (hb x).1,fun x => (hb x).2,
    fun _ hx _ hy => transform_eq (he _ hg) (hu hx) (hu hy)⟩,by linarith,
    fun x => by rw [AddMonoidHom.neg_apply,norm_neg];exact (hb x).1,
    fun x => by rw [AddMonoidHom.neg_apply,norm_neg];exact (hb x).2,?_⟩
  intro x hx y hy
  have ht' := comparisons_mono (offDiag_mono hs) _ ht
  ext1 i
  rw [AddMonoidHom.neg_apply,Pi.neg_apply]
  change along a (w i) x.2 - along a (w i) y.2 =
    -((a i).slope g * (along a (w i) x.1 - along a (w i) y.1)
      + m g i ⬝ᵥ (samples a w x.1 - samples a w y.1))
  have hneg : moved a (ofPair (opposite t)) (w i) = -moved a g (w i) := by
    ext1 j
    simp [moved,(a j).opp ht',g]
  rw [along_moved (hu hx) (hu hy),hneg,dotProduct_sub,← he _ hg i,← he _ hg i y.1,
    residual,along_sub,along_sub,along_smul,along_smul]
  simp only [along,neg_dotProduct]
  ring

end Erdos89.Scale
