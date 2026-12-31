module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Passing approximate image covers to the difference of two maps
-/

@[expose] public section
open scoped Pointwise
namespace Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    {ε ρ : ℝ}

/-- Closed thickening of the differences of finite centers. -/
def thickDifference (X : Finset E) (ρ : ℝ) : Set E :=
  {v | ∃ a ∈ X - X, ‖v - a‖ ≤ ρ}

omit [NormedSpace ℝ E] in
private theorem flip_mem_difference {X : Finset E} {x : E} (hx : x ∈ X - X) : -x ∈ X - X := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hx
  rw [neg_sub]
  exact sub_mem_sub hv hu

private theorem image_error {X F : Finset E} {M : E →ₗ[ℝ] E}
    (hf : ∀ x ∈ X, ∃ f ∈ F, ∃ a ∈ X - X, ‖M x - (f + a)‖ ≤ 2 * ε)
    (x y : E) (hx : x ∈ X) (hy : y ∈ X) :
    ∃ c ∈ F - F, ∃ u ∈ X - X, ∃ v ∈ X - X,
      ‖M (x-y) - (c + (u+v))‖ ≤ 4 * ε := by
  obtain ⟨f,hf',a,ha,hea⟩ := hf x hx
  obtain ⟨g,hg,b,hb,heb⟩ := hf y hy
  refine ⟨f-g,sub_mem_sub hf' hg,a,ha,-b,flip_mem_difference hb,?_⟩
  rw [map_sub,show M x - M y - (f-g+(a + -b)) = (M x-(f+a))-(M y-(g+b)) by abel]
  exact (norm_sub_le _ _).trans (by linarith only [hea,heb])

/-- Given a cover of four differences and an error net, construct both
one-step covers. Only the difference of the two maps has to be short. -/
theorem covers_thickDifference (X F G U W : Finset E) (M L : E →ₗ[ℝ] E)
    (hx : X.Nonempty) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hf : ∀ x ∈ X, ∃ f ∈ F, ∃ a ∈ X - X, ‖M x - (f + a)‖ ≤ 2 * ε)
    (hg : ∀ x ∈ X, ∃ g ∈ G, ∃ a ∈ X - X, ‖L x - (g + a)‖ ≤ 2 * ε)
    (hd : ∀ z, ‖(M-L) z‖ ≤ ‖z‖)
    (hu : 4 • (X-X) ⊆ U + (X-X))
    (hw : ∀ z : E, ‖z‖ ≤ 2 * ρ + 8 * ε → ∃ w ∈ W, ‖z - w‖ ≤ ρ) :
    let C := X.thickDifference ρ
    (∀ x ∈ C + C, ∃ a ∈ U + W, x - a ∈ C) ∧
    (∀ x ∈ C, ∃ b ∈ ((F-F)-(G-G)) + (U + W), (M-L) x - b ∈ C) := by
  intro C
  have h4 (x y z u : E) (h₁ : x ∈ X-X) (h₂ : y ∈ X-X) (h₃ : z ∈ X-X)
      (h₄ : u ∈ X-X) : x+y+(z+u) ∈ 4 • (X-X) := by
    rw [show 4 = 2 + 2 from rfl,add_nsmul,two_nsmul]
    exact add_mem_add (add_mem_add h₁ h₂) (add_mem_add h₃ h₄)
  have hcov {z v : E} (hv : v ∈ 4 • (X-X)) (he : ‖z-v‖ ≤ 2*ρ + 8*ε) :
      ∃ a ∈ U + W, z - a ∈ C := by
    obtain ⟨b,hb,u,hu',rfl⟩ := mem_add.mp (hu hv)
    obtain ⟨w,hw',hw₀⟩ := hw _ he
    exact ⟨b+w,add_mem_add hb hw',u,hu',by rwa [show z-(b+w)-u = z-(b+u)-w by abel]⟩
  constructor
  · intro x hx'
    obtain ⟨y,⟨u,hu',heu⟩,z,⟨v,hv,hev⟩,rfl⟩ := Set.mem_add.mp hx'
    obtain ⟨a,ha⟩ := hx
    have hz : (0 : E) ∈ X-X := mem_sub.mpr ⟨a,ha,a,ha,sub_self a⟩
    refine hcov (h4 _ _ _ _ hu' hv hz hz) ?_
    rw [show y+z-(u+v+(0+0)) = (y-u)+(z-v) by abel]
    exact (norm_add_le _ _).trans (by linarith only [heu,hev,hε])
  · rintro x ⟨v,hv,he⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sub.mp hv
    obtain ⟨f,hf',a,ha,b,hb,he₁⟩ := image_error hf y z hy hz
    obtain ⟨g,hg',c,hc,d,hd',he₂⟩ := image_error hg y z hy hz
    obtain ⟨w,hw',hw₁⟩ := hcov (z := (M-L) x - (f-g))
      (h4 _ _ _ _ ha hb (flip_mem_difference hc) (flip_mem_difference hd')) (by
      have he₀ := (hd _).trans he
      rw [show (M-L) x - (f-g) - (a+b+(-c + -d)) =
        (M-L) (x-(y-z)) + ((M (y-z)-(f+(a+b))) - (L (y-z)-(g+(c+d)))) by
          simp only [LinearMap.sub_apply,map_sub]; abel]
      refine (norm_add_le _ _).trans (add_le_add he₀ ((norm_sub_le _ _).trans
        (add_le_add he₁ he₂)) |>.trans ?_)
      linarith only [hρ])
    exact ⟨f-g+w,add_mem_add (sub_mem_sub hf' hg') hw',by rw [← sub_sub]; exact hw₁⟩

end Finset
