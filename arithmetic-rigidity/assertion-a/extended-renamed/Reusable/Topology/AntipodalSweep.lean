module

public import Reusable.Topology.AntipodalPrism
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Transporting a mod-two cycle to a point

We work with additive functionals on list cochains, so triangulations
with multiplicities need no representation by quotient types.
-/

@[expose] public section
open Finset
namespace Antipodal
variable {X : Type*} [Neg X]

/-- Addition of the antipodal pullback. -/
def symm (c : List X → ZMod 2) : List X → ZMod 2 :=
  c + fun l => c (l.map Neg.neg)

theorem symm_add (c d : List X → ZMod 2) : symm (c + d) = symm c + symm d := by
  funext l
  simp only [symm, Pi.add_apply]
  ac_rfl

theorem symm_cob (c : List X → ZMod 2) : symm (cob c) = cob (symm c) := by
  unfold symm
  rw [cob_add]
  exact congrArg (cob c + ·) (funext (fun s => (cob_pullback _ _ s).symm))

theorem symm_symm {X : Type*} [InvolutiveNeg X] (c : List X → ZMod 2) : symm (symm c) = 0 := by
  funext s
  have h : (s.map Neg.neg).map Neg.neg = s := by simp [List.map_map]
  simp only [symm,Pi.add_apply,h,Pi.zero_apply]
  rw [add_comm (c (s.map Neg.neg)), ZModModule.add_self]

/-- Sum the prisms of all successive maps against the symmetrized input. -/
def sweep (T : (List X → ZMod 2) →+ ZMod 2) (N : ℕ) (f : ℕ → X → X) :
    (List X → ZMod 2) →+ ZMod 2 :=
  AddMonoidHom.mk' (fun c => ∑ i ∈ range N, T (symm (prism (f i) (f (i+1)) c)))
    (by intros; simp only [prism_add,symm_add,map_add,sum_add_distrib])

/-- The boundary of the swept chain is the symmetrized input, provided
that this input cycle vanishes on coboundaries, the maps start at the
identity and the last one is constant. -/
theorem sweep_cob (T : (List X → ZMod 2) →+ ZMod 2)
    (hz : ∀ c, T (symm (cob c)) = 0) (N : ℕ) (f : ℕ → X → X)
    (v : X) (h0 : f 0 = id) (hn : f N = fun _ => v) (c : List X → ZMod 2) :
    sweep T N f (cob c) = T (symm c) := by
  let F := fun i => T (symm (fun s => c (s.map (f i))))
  have hstep (i : ℕ) :
      T (symm (prism (f i) (f (i+1)) (cob c))) = F (i+1) - F i := by
    have e : cob (prism (f i) (f (i+1)) c) + prism (f i) (f (i+1)) (cob c) =
        (fun s => c (s.map (f i))) + (fun s => c (s.map (f (i+1)))) :=
      funext (prism_cob _ _ _)
    rw [← zero_add (T _), ← hz (prism (f i) (f (i+1)) c), ← map_add, ← symm_add,
        e, symm_add, map_add, ZModModule.sub_eq_add, add_comm]
  have hN : F N = 0 := by
    unfold F
    rw [hn]
    have hh : symm (fun s : List X => c (s.map (fun _ => v))) = 0 := by
      funext s
      simp only [symm, Pi.add_apply, List.map_map, Function.comp_def, ZModModule.add_self]
      rfl
    rw [hh,map_zero]
  have hstart : F 0 = T (symm c) := by simp [F,h0]
  change ∑ i ∈ range N, T (symm (prism (f i) (f (i+1)) (cob c))) = _
  simp_rw [hstep]
  rw [sum_range_sub, hN, hstart, ZModModule.sub_eq_add, zero_add]

end Antipodal
