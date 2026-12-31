module
public import Reusable.Topology.AntipodalSupport
public import Reusable.Topology.AntipodalParity
import Mathlib.Tactic.Linarith

/-! # The mod-two obstruction on a cross-polytope

Inductively cone both hemispheres of the preceding coordinate subsphere
to one new vertex. Each step gives the boundary identity on all cochains.
Only on small lists do we need the recursion for the test cochains.
-/
public section
namespace Antipodal
open Finset
variable {I : Type} [Fintype I]

/-- A sequence of local primitives for antipodal symmetrization detects
a nonzero boundary evaluation in every available dimension. -/
theorem exists_evaluation (h : ℕ → List (I → ℝ) → ZMod 2) (hh : h 0 [] = 1)
    (n : ℕ) (S : Finset I) (hs : S.card = n + 1) (ε : ℝ) (he : 0 < ε)
    (step : ∀ k s, Small S ε s → symm (h (k+1)) s = cob (h k) s) :
    ∃ T : (List (I → ℝ) → ZMod 2) →+ ZMod 2, Carried T S ε ∧
      (∀ c, T (symm (cob c)) = 0) ∧ T (cob (h n)) = 1 := by
  classical
  induction n generalizing S ε with
  | zero =>
    obtain ⟨a,rfl⟩ := card_eq_one.mp hs
    obtain ⟨x,hx⟩ := onFace_singleton a
    let T := AddMonoidHom.mk' (fun c : List (I → ℝ) → ZMod 2 => c [x])
      (fun _ _ => rfl)
    refine ⟨T,?_,?_,?_⟩
    · intro c hc
      apply hc [x]
      intro y hy z hz
      rw [List.mem_singleton] at hy hz
      subst y
      subst z
      exact ⟨hx, by rwa [dist_self]⟩
    · intro c
      change symm (cob c) [x] = 0
      simp only [symm,Pi.add_apply,List.map_cons,List.map_nil,cob,add_zero,ZModModule.add_self]
    · change cob (h 0) [x] = 1
      simp only [cob, add_zero,hh]
  | succ n ih =>
    obtain ⟨a,U,ha,rfl,hu⟩ := card_eq_succ.mp hs
    have hstep (k s) (ht : Small U (ε/2) s) :
        symm (h (k+1)) s = cob (h k) s := by
      apply step
      intro x hx y hy
      obtain ⟨⟨hn,hz⟩,hd⟩ := ht x hx y hy
      exact ⟨⟨hn,fun i hi => hz i (fun h => hi (mem_insert_of_mem h))⟩, by linarith⟩
    obtain ⟨T,ht,hz,hone⟩ := ih U hu (ε/2) (half_pos he) hstep
    obtain ⟨V,hv,hb⟩ := ht.cone ha he hz
    refine ⟨V,hv,?_,?_⟩
    · intro c
      rw [symm_cob,hb,symm_symm,map_zero]
    · rw [hb, ht.congr (hstep n), hone]

/-- A signed labelling with antipodal signs and locally compatible
labels on a coordinate sphere needs at least as many indices as the
ambient coordinate space. -/
theorem card_le_of_compatible {J : Type} [Fintype J] (L : (I → ℝ) → J × Bool)
    (ε : ℝ) (he : 0 < ε) (hl : ∀ s, Small univ ε s → Compatible L s) :
    Fintype.card I ≤ Fintype.card J := by
  by_contra! hn
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq
    (show Fintype.card J + 1 ≤ (univ : Finset I).card by rwa [card_univ])
  obtain ⟨h,h₀,hstep,hend⟩ := exists_parity L
  have hcomp (s : List (I → ℝ)) (ht : Small S ε s) : Compatible L s := by
    apply hl
    intro x hx y hy
    obtain ⟨⟨hm,_⟩,hd⟩ := ht x hx y hy
    exact ⟨⟨hm,fun i hi => False.elim (hi (mem_univ i))⟩,hd⟩
  obtain ⟨T,ht,_,hv⟩ := exists_evaluation h h₀ _ S hs ε he
    (fun k s h => hstep k s (hcomp _ h))
  have hz := ht (cob (h (Fintype.card J))) (fun s h => hend s (hcomp _ h))
  exact zero_ne_one (hz.symm.trans hv)

end Antipodal
