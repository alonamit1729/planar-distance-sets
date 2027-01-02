module

public import Erdos89.Motions
public import Erdos89.External.GuthKatz

@[expose] public section

/-!
# Rich direct motions

For a motion g(z) = uz + v, with |u| = 1 and u ≠ 1, the associated point has
height −Im(u)/(1−Re(u)). At this height the two horizontal coordinates of
the Elekes–Sharir line do not depend on z. This gives the motion form of
the incidence bound. Translations are accounted for by the first moment.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

abbrev coords : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

def height (g : Motion) : ℝ := -g.u.im / (1 - g.u.re)

def motionPoint (g : Motion) : OMA.Space :=
  (g.height, g.v.re + g.height * g.v.im, g.v.im - g.height * g.v.re)

private theorem height_equations {g : Motion} (h : ‖g.u‖ = 1) (hn : g.u ≠ 1) :
    1 + g.u.re + g.height * g.u.im = 0 ∧
    g.u.im + g.height * (1 - g.u.re) = 0 := by
  have hsq : g.u.re * g.u.re + g.u.im * g.u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq,h,one_pow]
  have hz : 1 - g.u.re ≠ 0 := by
    intro he
    apply hn
    apply Complex.ext
    · change g.u.re = 1
      linarith
    · change g.u.im = 0
      have h1 : g.u.re = 1 := by linarith
      rw [h1] at hsq
      nlinarith
  unfold height
  constructor
  · field_simp
    linarith
  · rw [div_mul_cancel₀ _ hz]
    ring

/-- Incidence for *every* source point, including those outside P. -/
theorem motionPoint_incident {g : Motion} (h : ‖g.u‖ = 1) (hn : g.u ≠ 1) (x : ℂ) :
    (OMA.esLine (coords x) (coords (g.act x))).Contains g.motionPoint := by
  obtain ⟨hx,hy⟩ := height_equations h hn
  change (g.height, x.re + (g.act x).re + g.height * ((g.act x).im - x.im),
      x.im + (g.act x).im + g.height * (x.re - (g.act x).re)) =
    (g.height, g.v.re + g.height * g.v.im, g.v.im - g.height * g.v.re)
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [act,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    linear_combination x.re * hx - x.im * hy
  · simp only [act,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    linear_combination x.im * hx + x.re * hy

theorem motionPoint_inj {G : Finset Motion}
    (hg : ∀ g ∈ G, ‖g.u‖ = 1 ∧ g.u ≠ 1) :
    Set.InjOn motionPoint (G : Set Motion) := by
  intro g h₁ j h₂ e
  have same (x : ℂ) : g.act x = j.act x := by
    have a := motionPoint_incident (hg g h₁).1 (hg g h₁).2 x
    have b := motionPoint_incident (hg j h₂).1 (hg j h₂).2 x
    rw [e] at a
    have w := a.trans b.symm
    let t := j.height
    change (t,x.re + (g.act x).re + t * ((g.act x).im - x.im),
      x.im + (g.act x).im + t * (x.re - (g.act x).re)) =
      (t,x.re + (j.act x).re + t * ((j.act x).im - x.im),
      x.im + (j.act x).im + t * (x.re - (j.act x).re)) at w
    obtain ⟨wx,wy⟩ := Prod.mk.inj (Prod.mk.inj w).2
    have hz : 1 + t^2 ≠ 0 := by positivity
    apply Complex.ext
    · apply mul_left_cancel₀ hz
      linear_combination wx - t * wy
    · apply mul_left_cancel₀ hz
      linear_combination wy + t * wx
  exact eq_of_agree zero_ne_one (same 0) (same 1)

theorem k_le_incident (P : Finset ℂ) {g : Motion} (h : ‖g.u‖ = 1) (hn : g.u ≠ 1) :
    k P g ≤ (OMA.incidentPairs (P.image coords) g.motionPoint).card := by
  apply card_le_card_of_injOn (fun z => (coords z,coords (g.act z)))
  · intro z hz
    obtain ⟨hz,hz'⟩ := mem_domain.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem coords hz,mem_image_of_mem coords hz'⟩,motionPoint_incident h hn z⟩
  · intro z _ w _ e
    exact coords.injective (congrArg Prod.fst e)

theorem translation_count (P : Finset ℂ) {m : ℕ} (hm : m ≤ P.card)
    (G : Finset Motion) (hg : ∀ g ∈ G, g.u = 1) (hk : ∀ g ∈ G, m ≤ k P g) :
    G.card * m ^ 2 ≤ P.card ^ 3 := by
  have ht : G.card * m ≤ P.card ^ 2 := calc
    _ = ∑ _g ∈ G, m := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ g ∈ G, k P g := sum_le_sum hk
    _ ≤ _ := first_moment P G 1 hg
  rw [pow_succ P.card 2, sq m, ← mul_assoc]
  exact Nat.mul_le_mul ht hm

/-- The finite rich motion theorem for the complex plane, including translations. -/
def RichMotions : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (P : Finset ℂ) (G : Finset Motion) (m : ℕ),
    2 ≤ m → m ≤ P.card → (∀ g ∈ G, ‖g.u‖ = 1) → (∀ g ∈ G, m ≤ k P g) →
    (G.card : ℝ) * (m : ℝ) ^ 2 ≤ K * (P.card : ℝ) ^ 3

theorem rich_motions : RichMotions := by
  obtain ⟨K,hK,base⟩ := OMA.rich_points
  refine ⟨K+1,by positivity,fun P G m h2 hm hg hk => ?_⟩
  let H := G.filter fun g => g.u ≠ 1
  let T := G.filter fun g => g.u = 1
  have hH : ∀ g ∈ H, ‖g.u‖ = 1 ∧ g.u ≠ 1 := fun g h =>
    ⟨hg g (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have hcoords := card_image_of_injective P coords.injective
  have hrich := base (P.image coords) m h2 (hcoords.symm ▸ hm) (H.image motionPoint) (by
    intro p hp
    obtain ⟨g,gh,rfl⟩ := mem_image.mp hp
    exact (hk g (mem_filter.mp gh).1).trans (k_le_incident P (hH g gh).1 (hH g gh).2))
  rw [card_image_iff.mpr (motionPoint_inj hH),hcoords] at hrich
  have hT : (T.card : ℝ) * (m : ℝ)^2 ≤ (P.card : ℝ)^3 := by
    exact_mod_cast translation_count P hm T (fun _ h => (mem_filter.mp h).2)
      (fun g h => hk g (mem_filter.mp h).1)
  have hcard : T.card + H.card = G.card := card_filter_add_card_filter_not .. 
  rw [← hcard, Nat.cast_add]
  linarith only [hrich,hT]

end Erdos89.Motion
