module

public import Reusable.Topology.AntipodalPrism

/-!
# Cochains adapted to a signed labelling

An arbitrary representative index of each finite index set fixes an
orientation for compatible lists. Its choice is stable whenever a deletion
preserves the set of indices. A deletion dropping an index is invisible
to the coboundary one step earlier.
-/

public section
namespace Antipodal

variable {X J : Type*} {L : X → J × Bool} {s t : List X}

private noncomputable def indices (L : X → J × Bool) (s : List X) : Finset J := by
  classical
  exact (s.map fun x => (L x).1).toFinset

private theorem mem_indices {i : J} :
    i ∈ indices L s ↔ ∃ x ∈ s, (L x).1 = i := by
  classical
  simp only [indices, List.mem_toFinset, List.mem_map]

private theorem indices_mono (L : X → J × Bool) (ht : t ⊆ s) :
    indices L t ⊆ indices L s := by
  intro i hi
  obtain ⟨x,hx,he⟩ := mem_indices.mp hi
  exact mem_indices.mpr ⟨x,ht hx,he⟩

private theorem inherit_labels [Neg X] (h : Compatible L s) (ht : t ⊆ s) :
    Compatible L t :=
  ⟨fun x hx => h.1 x (ht hx), fun x hx y hy => h.2 x (ht hx) y (ht hy)⟩

private noncomputable def pick (u : Finset J) : Option J := by
  classical
  exact if h : u.Nonempty then some h.choose else none

private def positive (L : X → J × Bool) (s : List X) : Prop :=
  ∃ x ∈ s, pick (indices L s) = some (L x).1 ∧ (L x).2 = true

private theorem exists_chosen (L : X → J × Bool) (hs : s ≠ []) :
    ∃ x ∈ s, pick (indices L s) = some (L x).1 := by
  classical
  obtain ⟨x,hx⟩ := s.exists_mem_of_ne_nil hs
  have h : (indices L s).Nonempty := ⟨(L x).1, mem_indices.mpr ⟨x,hx,rfl⟩⟩
  obtain ⟨y,hy,he⟩ := mem_indices.mp h.choose_spec
  exact ⟨y,hy, by rw [pick, dite_eq_left h, he]⟩

variable [Neg X]

private theorem positive_restrict (h : Compatible L s) (ht : t ⊆ s)
    (he : indices L t = indices L s) :
    positive L t ↔ positive L s := by
  constructor
  · rintro ⟨x,hx,hi,hpos⟩
    exact ⟨x,ht hx,he ▸ hi,hpos⟩
  · rintro ⟨x,hx,hi,hpos⟩
    have hj : (L x).1 ∈ indices L t := he.symm ▸ mem_indices.mpr ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hyx⟩ := mem_indices.mp hj
    exact ⟨y,hy,by rw [he,hyx,hi], (h.2 y (ht hy) x hx hyx).trans hpos⟩

private theorem positive_flip (h : Compatible L s) (hs : s ≠ []) :
    positive L (s.map Neg.neg) ↔ ¬ positive L s := by
  have he : indices L (s.map Neg.neg) = indices L s := by
    ext i
    simp only [mem_indices, List.mem_map]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,hi⟩
      exact ⟨x,hx,by simpa only [h.1 x hx] using hi⟩
    · rintro ⟨x,hx,hi⟩
      exact ⟨-x,⟨x,hx,rfl⟩,by rw [h.1 x hx]; exact hi⟩
  constructor
  · rintro ⟨z,hz,hiz,hpz⟩ ⟨y,hy,hiy,hpy⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    rw [he,h.1 x hx] at hiz
    have hxy := h.2 x hx y hy (Option.some.inj (hiz.symm.trans hiy))
    simp [h.1 x hx,hxy,hpy] at hpz
  · intro hn
    obtain ⟨x,hx,hi⟩ := exists_chosen L hs
    have hneg : (L x).2 ≠ true := fun hp => hn ⟨x,hx,hi,hp⟩
    exact ⟨-x,List.mem_map.mpr ⟨x,hx,rfl⟩,by rw [he,h.1 x hx]; exact hi,
      by simpa [h.1 x hx] using hneg⟩


open scoped Classical in
private noncomputable def weight (L : X → J × Bool) : ℕ → List X → ZMod 2
  | 0 => fun _ => 1
  | n + 1 => fun s => if positive L s then cob (weight L n) s else 0

private theorem weight_split (n : ℕ) (h : Compatible L s) :
    weight L (n+1) s + weight L (n+1) (s.map Neg.neg) = cob (weight L n) s := by
  classical
  suffices hz : ∀ m, ∀ u : List X, Compatible L u →
      cob (weight L m) (u.map Neg.neg) = cob (weight L m) u by
    by_cases hs : s = []
    · simp [hs, weight, cob]
    simp only [weight, positive_flip h hs, hz n s h]
    by_cases hp : positive L s <;> simp [hp]
  intro m
  induction m with
  | zero =>
    intro u _
    rw [← cob_pullback Neg.neg]
    rfl
  | succ m ih =>
    intro u hu
    let c := weight L (m+1)
    let f := fun t : List X => c (t.map Neg.neg)
    have he : cob (c + f) u = cob (cob (weight L m)) u := by
      apply cob_congr
      intro t ht
      change weight L (m+1) t + weight L (m+1) (t.map Neg.neg) = _
      by_cases hnil : t = []
      · simp [hnil, weight, cob]
      have hc := inherit_labels hu ht
      simp only [weight, positive_flip hc hnil, ih t hc]
      by_cases hp : positive L t <;> simp [hp]
    rw [cob_cob, Pi.zero_apply, cob_add, Pi.add_apply] at he
    change cob c u + cob (fun t => c (t.map Neg.neg)) u = 0 at he
    rw [cob_pullback Neg.neg] at he
    exact add_left_cancel (he.trans (CharTwo.add_self_eq_zero _).symm)

private theorem weight_vanish (n : ℕ) (h : Compatible L s)
    (hn : (indices L s).card ≤ n) : cob (weight L n) s = 0 := by
  classical
  induction n generalizing s with
  | zero =>
    have hs : s = [] := by
      by_contra hne
      obtain ⟨x,hx⟩ := s.exists_mem_of_ne_nil hne
      exact (Nat.not_lt.mpr hn) (Finset.card_pos.mpr ⟨(L x).1, mem_indices.mpr ⟨x,hx,rfl⟩⟩)
    rw [hs, cob]
  | succ n ih =>
    let f : List X → ZMod 2 := if positive L s then cob (weight L n) else 0
    have he : cob (weight L (n+1)) s = cob f s := by
      apply cob_congr
      intro t ht
      simp only [weight]
      unfold f
      by_cases heq : indices L t = indices L s
      · rw [positive_restrict h ht heq]
        split <;> rfl
      · have hlt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨indices_mono L ht, heq⟩)
        have hz := ih (inherit_labels h ht) (Nat.le_of_lt_succ (hlt.trans_le hn))
        split_ifs <;> simp [hz]
    rw [he]
    unfold f
    split
    · rw [cob_cob, Pi.zero_apply]
    · have hz : cob (0 : List X → ZMod 2) = 0 := by
        simpa only [cob_cob (weight L n)] using cob_cob (cob (weight L n))
      rw [hz, Pi.zero_apply]

/-- An antipodal labelling produces mod-two cochains splitting the
coboundary on every compatible list. After as many steps as unsigned
labels, the coboundary vanishes. Lists may have repeated vertices. -/
theorem exists_parity [Fintype J] (L : X → J × Bool) :
    ∃ h : ℕ → List X → ZMod 2, h 0 [] = 1 ∧
      (∀ n s, Compatible L s → h (n+1) s + h (n+1) (s.map Neg.neg) = cob (h n) s) ∧
      ∀ s, Compatible L s → cob (h (Fintype.card J)) s = 0 :=
  ⟨weight L, rfl, fun n _ h => weight_split n h,
    fun _ h => weight_vanish _ h (Finset.card_le_univ _)⟩

end Antipodal
