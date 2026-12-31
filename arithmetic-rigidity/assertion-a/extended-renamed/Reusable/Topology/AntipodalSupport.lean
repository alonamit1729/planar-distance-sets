module

public import Reusable.Topology.AntipodalCone
public import Reusable.Topology.AntipodalSweep
import Mathlib.Analysis.Normed.Module.Basic

/-! # Support control for successive mod-two prisms -/

@[expose] public section
open Finset
namespace Antipodal
variable {I : Type} [Fintype I]

/-- Lists of small diameter on a coordinate subsphere. -/
def Small (S : Finset I) (ε : ℝ) (s : List (I → ℝ)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, OnFace S x ∧ dist x y < ε

/-- A chain supported on lists of small diameter. -/
def Carried (T : (List (I → ℝ) → ZMod 2) →+ ZMod 2) (S : Finset I) (ε : ℝ) : Prop :=
  ∀ c, (∀ s, Small S ε s → c s = 0) → T c = 0

theorem Carried.congr {T : (List (I → ℝ) → ZMod 2) →+ ZMod 2} {S : Finset I}
    {ε : ℝ} (ht : Carried T S ε) {c d : List (I → ℝ) → ZMod 2}
    (h : ∀ s, Small S ε s → c s = d s) : T c = T d := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact ht _ (fun s hs => sub_eq_zero.mpr (h s hs))

theorem Small.neg {S : Finset I} {ε : ℝ} {s : List (I → ℝ)} (h : Small S ε s) :
    Small S ε (s.map Neg.neg) := by
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
  obtain ⟨⟨ha,hb⟩,hd⟩ := h x hx y hy
  exact ⟨⟨by simpa using ha,fun i hi => by simp [hb i hi]⟩,by rw [dist_eq_norm, neg_sub_neg, ← dist_eq_norm, dist_comm]; exact hd⟩

/-- The symmetrized input may be coned off in one extra coordinate.
The tolerance for each stage is half that of its successor. -/
theorem Carried.cone [DecidableEq I] {S : Finset I} {a : I} (ha : a ∉ S)
    {ε : ℝ} (he : 0 < ε) {T : (List (I → ℝ) → ZMod 2) →+ ZMod 2}
    (ht : Carried T S (ε/2)) (hz : ∀ c, T (symm (cob c)) = 0) :
    ∃ U : (List (I → ℝ) → ZMod 2) →+ ZMod 2, Carried U (insert a S) ε ∧
      ∀ c, U (cob c) = T (symm c) := by
  obtain ⟨N,f,v,h0,hn,hf⟩ := exists_cone S a ha ε he
  refine ⟨sweep T N f, ?_, sweep_cob T hz N f v h0 hn⟩
  intro c hc
  change ∑ i ∈ range N, T (symm (prism (f i) (f (i+1)) c)) = 0
  refine sum_eq_zero fun i hi => ?_
  have hp (s : List (I → ℝ)) (hs : Small S (ε/2) s) :
      prism (f i) (f (i+1)) c s = 0 := by
    apply prism_eq_zero
    intro t _ h
    apply hc
    intro u hu w hw
    obtain ⟨x,hx,hux⟩ := h u hu
    obtain ⟨y,hy,hwy⟩ := h w hw
    have hx' := (hs x hx y hy).1
    have hy' := (hs y hy x hx).1
    have step := hf i (mem_range.mp hi) x y hx' hy' (hs x hx y hy).2
    rcases hux with rfl | rfl <;> rcases hwy with rfl | rfl <;>
      exact step _ (by simp) _ (by simp)
  apply ht
  intro s hs
  simp only [symm, Pi.add_apply, hp s hs, hp _ hs.neg, zero_add]

end Antipodal
