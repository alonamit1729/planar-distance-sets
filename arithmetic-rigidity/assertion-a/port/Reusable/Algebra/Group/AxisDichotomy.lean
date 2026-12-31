module

public import Mathlib.Algebra.Group.Prod

/-!
# Additive self-maps fixing or annihilating the axes and the diagonal

A dichotomy on each coordinate axis and on the diagonal extends to the
whole square. No commutativity, linearity, or continuity assumption is needed.
-/

public section

namespace AddMonoidHom

variable {E : Type*} [AddLeftCancelMonoid E]

/-- If every element on either axis or on the diagonal is fixed or killed,
an additive map on a square is identically zero or the identity. -/
theorem eq_zero_or_eq_id_of_axes_diagonal (T : E × E →+ E × E)
    (hl : ∀ u, T (u, 0) = 0 ∨ T (u, 0) = (u, 0))
    (hr : ∀ u, T (0, u) = 0 ∨ T (0, u) = (0, u))
    (hd : ∀ u, T (u, u) = 0 ∨ T (u, u) = (u, u)) :
    T = 0 ∨ T = .id _ := by
  have hsum (u v : E) : T (u, v) = T (u, 0) + T (0, v) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  by_cases h : ∀ u, T (u, 0) = 0
  · left
    apply AddMonoidHom.ext
    rintro ⟨u,v⟩
    change T (u,v) = 0
    rw [hsum, h, zero_add]
    rcases hr v with hv | hv
    · exact hv
    rw [hv]
    have hvd := hd v
    rw [hsum, h, zero_add, hv] at hvd
    rcases hvd with hz | hi
    · exact hz
    · have hv0 : v = 0 := (congrArg Prod.fst hi).symm
      rw [hv0, Prod.mk_zero_zero]
  · right
    obtain ⟨u,hu⟩ := not_forall.mp h
    have hfix (x : E) : T (x, 0) = (x,0) := by
      rcases hl x with hx | hx
      · have hs := hl (u + x)
        rw [show (u + x, (0:E)) = (u,0) + (x,0) by rw [Prod.mk_add_mk,zero_add],
          map_add, hx, add_zero] at hs
        have he := hs.resolve_left hu
        rw [(hl u).resolve_left hu] at he
        have hx0 : x = 0 := add_eq_left.mp (congrArg Prod.fst he).symm
        rw [hx0, Prod.mk_zero_zero, map_zero]
      exact hx
    apply AddMonoidHom.ext
    rintro ⟨x,y⟩
    rw [hsum,hfix,AddMonoidHom.id_apply]
    rcases hr y with hy | hy
    · have hd' := hd y
      rw [hsum,hfix,hy,add_zero] at hd'
      have hy0 : y = 0 := hd'.elim (fun he => congrArg Prod.fst he)
        (fun he => (congrArg Prod.snd he).symm)
      rw [hy,add_zero,hy0]
    · rw [hy, Prod.mk_add_mk, add_zero, zero_add]

end AddMonoidHom
