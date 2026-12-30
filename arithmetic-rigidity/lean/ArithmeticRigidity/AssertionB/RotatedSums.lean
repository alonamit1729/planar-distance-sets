/-
Sums of rotated copies of the progression: Section 22.3 of Price's manuscript
(Hexagon 2612.03581v1), second paragraph.

"For each significant `u`, the overlap at the defining motion and the triangle estimate
give `|P - uP| ≤ n e^{O(R⁴)}`. Along a product of at most `d²` such rotations the
logarithmic Ruzsa distance is `O(d² R⁴)`. Therefore the union of the `v_j P`'s has
difference set of size `≤ n e^{O((d+2)² R⁴)}` by another triangle estimate. As
`B ⊂ 2(P - P)`, (5.2) with `O(d)` summands gives `|∑_j v_j B| ≤ n e^{O((d+2)⁴ R⁴)}`."

Here `P` is a finite subset of a field with `|P - P| ≤ K₀ |P|`, a significant rotation is
a `u` for which some motion `z ↦ u z + t` maps at least `n e^{-ρ}` points of `P` into `P`
(`ρ = R⁴` in the manuscript), and the `v_j` are products of at most `D` significant
rotations (`D = d²`).

* `card_sub_image_mul_card_inter_le`: `|P - uP| · |P ∩ (uP + t)| ≤ |P - P|²`.
* `card_sub_image_mul_le`: `|P - uvP| · |P| ≤ |P - uP| · |P - vP|` for `u ≠ 0`.
* `card_sub_image_prod_le`: along a product of `k` elements with `|P - uP| ≤ Δ |P|`,
  `|P - (u₁ ⋯ u_k) P| ≤ K₀ Δ^k |P|`.
* `card_biUnion_sub_le`: for `S = ⋃_{v ∈ vs} vP` with `|P - vP| ≤ Γ |P|`,
  `|S - S| ≤ |vs|² Γ² |P|`.
* `card_sum_image_le`: for `B ⊆ 2(P - P)`,
  `|∑_{v ∈ vs} vB| ≤ (|vs|² Γ²)^{4|vs|} · |vs| · |P|`.
* `card_sum_image_le_of_overlap`: the same from the overlaps, with
  `Γ = K₀ (K₀² e^ρ)^D`.
* `card_sum_image_le_explicit`: with `K₀ = e^κ`, `κ ≤ R⁴`, `ρ = R⁴`, `D = d²` and at most
  `d` multipliers, `|∑_j v_j B| ≤ n exp(40 d³ R⁴)`.

The tools are Ruzsa's triangle inequality and the Plünnecke–Ruzsa inequality, both from
Mathlib. The field need not be a number field, and the `u` need not be rotations.
-/
import ArithmeticRigidity.AssertionB.Overlap

open Finset
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

section RotatedSums

variable {K : Type*} [Field K] [DecidableEq K]

/-- The triangle inequality through the overlap: `|V - uV| · |V ∩ (uV + t)| ≤ |V - V|²`. -/
theorem card_sub_image_mul_card_inter_le (V : Finset K) (u t : K) :
    #(V - V.image (fun x => u * x)) * #(V ∩ V.image (fun x => u * x + t)) ≤
      #(V - V) * #(V - V) := by
  set uV := V.image (fun x => u * x) with huV
  set O := V ∩ V.image (fun x => u * x + t) with hO
  have h1 := ruzsa_triangle_inequality_sub_sub_sub V O uV
  have h2 : #(V - O) ≤ #(V - V) := card_le_card (sub_subset_sub_left inter_subset_left)
  have h3 : #(uV - O) ≤ #(V - V) := by
    have hsub : uV - O ⊆ (V - V).image (fun z => u * z - t) := by
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_sub.1 hx
      obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
      obtain ⟨z', hz', rfl⟩ := mem_image.1 (mem_of_mem_inter_right hz)
      exact mem_image.2 ⟨y' - z', mem_sub.2 ⟨y', hy', z', hz', rfl⟩, by ring⟩
    exact (card_le_card hsub).trans card_image_le
  calc #(V - uV) * #O ≤ #(V - O) * #(uV - O) := h1
    _ ≤ #(V - V) * #(V - V) := Nat.mul_le_mul h2 h3

/-- Ruzsa's triangle inequality for dilates: `|P - uvP| · |P| ≤ |P - uP| · |P - vP|`. -/
theorem card_sub_image_mul_le (P : Finset K) {u : K} (hu : u ≠ 0) (v : K) :
    #(P - P.image (fun x => u * v * x)) * #P ≤
      #(P - P.image (fun x => u * x)) * #(P - P.image (fun x => v * x)) := by
  have h := ruzsa_triangle_inequality_sub_sub_sub P (P.image (fun x => u * x))
    (P.image (fun x => u * v * x))
  have hcard : #(P.image (fun x => u * x)) = #P :=
    card_image_of_injective _ (mul_right_injective₀ hu)
  have hsub : P.image (fun x => u * v * x) - P.image (fun x => u * x) ⊆
      (P - P.image (fun x => v * x)).image (fun z => -(u * z)) := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sub.1 hx
    obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
    obtain ⟨z', hz', rfl⟩ := mem_image.1 hz
    exact mem_image.2 ⟨z' - v * y',
      mem_sub.2 ⟨z', hz', v * y', mem_image.2 ⟨y', hy', rfl⟩, rfl⟩, by ring⟩
  rw [hcard] at h
  exact h.trans (Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_image_le))

/-- `|vP - wP| · |P| ≤ |P - vP| · |P - wP|`. -/
theorem card_image_sub_image_mul_le (P : Finset K) (v w : K) :
    #(P.image (fun x => v * x) - P.image (fun x => w * x)) * #P ≤
      #(P - P.image (fun x => v * x)) * #(P - P.image (fun x => w * x)) := by
  have h := ruzsa_triangle_inequality_sub_sub_sub (P.image (fun x => v * x)) P
    (P.image (fun x => w * x))
  have e1 : #(P.image (fun x => v * x) - P) = #(P - P.image (fun x => v * x)) := by
    rw [← card_neg (P - P.image (fun x => v * x)), neg_sub]
  have e2 : #(P.image (fun x => w * x) - P) = #(P - P.image (fun x => w * x)) := by
    rw [← card_neg (P - P.image (fun x => w * x)), neg_sub]
  rw [e1, e2] at h
  exact h

/-- Along a product of `k` elements `u` with `|P - uP| ≤ Δ |P|`, the distance grows at most
by the factor `Δ^k`. -/
theorem card_sub_image_prod_le {P : Finset K} (hP : P.Nonempty) {K₀ Δ : ℝ}
    (hK₀ : (#(P - P) : ℝ) ≤ K₀ * #P) :
    ∀ us : List K,
      (∀ u ∈ us, u ≠ 0 ∧ (#(P - P.image (fun x => u * x)) : ℝ) ≤ Δ * #P) →
      (#(P - P.image (fun x => us.prod * x)) : ℝ) ≤ K₀ * Δ ^ us.length * #P
  | [], _ => by simpa using hK₀
  | u :: us, h => by
      have hu := h u (List.mem_cons_self ..)
      have ih := card_sub_image_prod_le hP hK₀ us
        (fun w hw => h w (List.mem_cons_of_mem _ hw))
      have hn : (0 : ℝ) < #P := by exact_mod_cast card_pos.2 hP
      have hB := card_sub_image_mul_le P hu.1 us.prod
      have hB' : (#(P - P.image (fun x => u * us.prod * x)) : ℝ) * #P ≤
          (#(P - P.image (fun x => u * x)) : ℝ) *
            #(P - P.image (fun x => us.prod * x)) := by exact_mod_cast hB
      have hΔn : 0 ≤ Δ * #P := le_trans (Nat.cast_nonneg _) hu.2
      have h1 : (#(P - P.image (fun x => u * us.prod * x)) : ℝ) * #P ≤
          (Δ * #P) * (K₀ * Δ ^ us.length * #P) :=
        hB'.trans (mul_le_mul hu.2 ih (Nat.cast_nonneg _) hΔn)
      rw [List.prod_cons, List.length_cons]
      refine le_of_mul_le_mul_right ?_ hn
      calc (#(P - P.image (fun x => u * us.prod * x)) : ℝ) * #P
          ≤ (Δ * #P) * (K₀ * Δ ^ us.length * #P) := h1
        _ = K₀ * Δ ^ (us.length + 1) * #P * #P := by ring

/-- The difference set of a union of dilates. -/
theorem card_biUnion_sub_le {P : Finset K} (hP : P.Nonempty) {vs : Finset K} {Γ : ℝ}
    (hΓ : ∀ v ∈ vs, (#(P - P.image (fun x => v * x)) : ℝ) ≤ Γ * #P) :
    (#(vs.biUnion (fun v => P.image (fun x => v * x)) -
        vs.biUnion (fun v => P.image (fun x => v * x))) : ℝ) ≤
      (#vs : ℝ) ^ 2 * Γ ^ 2 * #P := by
  set S := vs.biUnion (fun v => P.image (fun x => v * x)) with hS
  have hn : (0 : ℝ) < #P := by exact_mod_cast card_pos.2 hP
  have hsub : S - S ⊆ vs.biUnion (fun v => vs.biUnion (fun w =>
      P.image (fun x => v * x) - P.image (fun x => w * x))) := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sub.1 hx
    obtain ⟨v, hv, hyv⟩ := mem_biUnion.1 hy
    obtain ⟨w, hw, hzw⟩ := mem_biUnion.1 hz
    exact mem_biUnion.2 ⟨v, hv, mem_biUnion.2 ⟨w, hw, mem_sub.2 ⟨y, hyv, z, hzw, rfl⟩⟩⟩
  have hpair : ∀ v ∈ vs, ∀ w ∈ vs,
      (#(P.image (fun x => v * x) - P.image (fun x => w * x)) : ℝ) ≤ Γ ^ 2 * #P := by
    intro v hv w hw
    have h := card_image_sub_image_mul_le P v w
    have h' : (#(P.image (fun x => v * x) - P.image (fun x => w * x)) : ℝ) * #P ≤
        (#(P - P.image (fun x => v * x)) : ℝ) * #(P - P.image (fun x => w * x)) := by
      exact_mod_cast h
    have hΓn : 0 ≤ Γ * #P := le_trans (Nat.cast_nonneg _) (hΓ v hv)
    refine le_of_mul_le_mul_right ?_ hn
    calc (#(P.image (fun x => v * x) - P.image (fun x => w * x)) : ℝ) * #P
        ≤ (Γ * #P) * (Γ * #P) := h'.trans (mul_le_mul (hΓ v hv) (hΓ w hw) (Nat.cast_nonneg _) hΓn)
      _ = Γ ^ 2 * #P * #P := by ring
  have hcount : #(S - S) ≤ ∑ v ∈ vs, ∑ w ∈ vs,
      #(P.image (fun x => v * x) - P.image (fun x => w * x)) :=
    (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun v _ => card_biUnion_le))
  calc (#(S - S) : ℝ) ≤ ((∑ v ∈ vs, ∑ w ∈ vs,
        #(P.image (fun x => v * x) - P.image (fun x => w * x)) : ℕ) : ℝ) := by
        exact_mod_cast hcount
    _ = ∑ v ∈ vs, ∑ w ∈ vs,
        (#(P.image (fun x => v * x) - P.image (fun x => w * x)) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _v ∈ vs, ∑ _w ∈ vs, Γ ^ 2 * #P :=
        sum_le_sum fun v hv => sum_le_sum fun w hw => hpair v hv w hw
    _ = (#vs : ℝ) ^ 2 * Γ ^ 2 * #P := by
        simp only [sum_const, nsmul_eq_mul]; ring

/-- The sum of the dilates of `B ⊆ 2(P - P)` lies in `2k S - 2k S`, where `S` is the union
of the dilates of `P`. -/
theorem sum_image_subset {P B : Finset K} {vs : Finset K} (hB : B ⊆ (P - P) + (P - P))
    (ws : Finset K) (hws : ws ⊆ vs) :
    ∑ v ∈ ws, B.image (fun x => v * x) ⊆
      (2 * #ws) • vs.biUnion (fun v => P.image (fun x => v * x)) -
        (2 * #ws) • vs.biUnion (fun v => P.image (fun x => v * x)) := by
  set S := vs.biUnion (fun v => P.image (fun x => v * x)) with hS
  induction ws using Finset.induction_on with
  | empty => simp
  | insert a ws ha ih =>
    rw [Finset.sum_insert ha, card_insert_of_notMem ha]
    have haS : B.image (fun x => a * x) ⊆ 2 • S - 2 • S := by
      intro y hy
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
      obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := mem_add.1 (hB hb)
      obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := mem_sub.1 hb₁
      obtain ⟨p₃, hp₃, p₄, hp₄, rfl⟩ := mem_sub.1 hb₂
      have hmem : ∀ {p}, p ∈ P → a * p ∈ S := fun hp =>
        mem_biUnion.2 ⟨a, hws (mem_insert_self a ws), mem_image.2 ⟨_, hp, rfl⟩⟩
      rw [two_nsmul]
      exact mem_sub.2 ⟨a * p₁ + a * p₃, add_mem_add (hmem hp₁) (hmem hp₃),
        a * p₂ + a * p₄, add_mem_add (hmem hp₂) (hmem hp₄), by ring⟩
    have ih' := ih (fun x hx => hws (mem_insert_of_mem hx))
    have e : 2 + 2 * #ws = 2 * (#ws + 1) := by ring
    have hstep : (2 • S - 2 • S) + ((2 * #ws) • S - (2 * #ws) • S) =
        (2 * (#ws + 1)) • S - (2 * (#ws + 1)) • S := by
      rw [sub_add_sub_comm, ← add_nsmul, e]
    rw [← hstep]
    exact add_subset_add haS ih'

/-- **The sum of the dilates of `B`.** If `|P - vP| ≤ Γ |P|` for every `v` in a nonempty
set `vs` of nonzero multipliers, and `B ⊆ 2(P - P)`, then
`|∑_{v ∈ vs} vB| ≤ (|vs|² Γ²)^{4|vs|} · |vs| · |P|`. -/
theorem card_sum_image_le {P B : Finset K} {vs : Finset K} {Γ : ℝ} (hP : P.Nonempty)
    (hvs : vs.Nonempty) (hv0 : ∀ v ∈ vs, v ≠ 0)
    (hΓ : ∀ v ∈ vs, (#(P - P.image (fun x => v * x)) : ℝ) ≤ Γ * #P)
    (hB : B ⊆ (P - P) + (P - P)) :
    (#(∑ v ∈ vs, B.image (fun x => v * x)) : ℝ) ≤
      ((#vs : ℝ) ^ 2 * Γ ^ 2) ^ (4 * #vs) * (#vs * #P) := by
  set S := vs.biUnion (fun v => P.image (fun x => v * x)) with hS
  set m := #vs with hm
  have hSsub := sum_image_subset hB vs (Subset.refl vs)
  obtain ⟨v₀, hv₀⟩ := hvs
  have hSge : #P ≤ #S := by
    have hsub : P.image (fun x => v₀ * x) ⊆ S :=
      subset_biUnion_of_mem (fun v => P.image (fun x => v * x)) hv₀
    calc #P = #(P.image (fun x => v₀ * x)) :=
          (card_image_of_injective _ (mul_right_injective₀ (hv0 v₀ hv₀))).symm
      _ ≤ #S := card_le_card hsub
  have hSle : #S ≤ m * #P := by
    calc #S ≤ ∑ v ∈ vs, #(P.image (fun x => v * x)) := card_biUnion_le
      _ ≤ ∑ _v ∈ vs, #P := sum_le_sum fun v _ => card_image_le
      _ = m * #P := by rw [sum_const, smul_eq_mul]
  have hSpos : 0 < #S := lt_of_lt_of_le (card_pos.2 hP) hSge
  have hSne : S.Nonempty := card_pos.1 hSpos
  have hSr : (0 : ℝ) < #S := by exact_mod_cast hSpos
  have hdiff := card_biUnion_sub_le hP hΓ
  have hpl : (#((2 * m) • S - (2 * m) • S) : ℝ) ≤
      ((#(S - S) : ℝ) / #S) ^ (2 * m + 2 * m) * #S := by
    have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hSne S (2 * m) (2 * m)
    have h' : ((#((2 * m) • S - (2 * m) • S) : ℚ≥0) : ℝ) ≤
        (((#(S - S) : ℚ≥0) / #S) ^ (2 * m + 2 * m) * #S : ℚ≥0) := by exact_mod_cast h
    simpa using h'
  have hcoef : (0 : ℝ) ≤ (m : ℝ) ^ 2 * Γ ^ 2 := by positivity
  have hratio : (#(S - S) : ℝ) / #S ≤ (m : ℝ) ^ 2 * Γ ^ 2 := by
    rw [div_le_iff₀ hSr]
    calc (#(S - S) : ℝ) ≤ (m : ℝ) ^ 2 * Γ ^ 2 * #P := hdiff
      _ ≤ (m : ℝ) ^ 2 * Γ ^ 2 * #S :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hSge) hcoef
  have hSle' : (#S : ℝ) ≤ m * #P := by exact_mod_cast hSle
  have e : 2 * m + 2 * m = 4 * m := by ring
  calc (#(∑ v ∈ vs, B.image (fun x => v * x)) : ℝ)
      ≤ (#((2 * m) • S - (2 * m) • S) : ℝ) := by exact_mod_cast card_le_card hSsub
    _ ≤ ((#(S - S) : ℝ) / #S) ^ (2 * m + 2 * m) * #S := hpl
    _ ≤ ((m : ℝ) ^ 2 * Γ ^ 2) ^ (4 * m) * (m * #P) := by
        rw [e]
        have h0 : (0 : ℝ) ≤ (#(S - S) : ℝ) / #S := by positivity
        exact mul_le_mul (pow_le_pow_left₀ h0 hratio _) hSle' (Nat.cast_nonneg _)
          (pow_nonneg hcoef _)

/-- A multiplier `u ≠ 0` with a motion `z ↦ u z + t` that maps at least `|P| e^{-ρ}` points
of `P` into `P` has `|P - uP| ≤ K₀² e^ρ |P|`. -/
theorem card_sub_image_le_of_overlap {P : Finset K} (hP : P.Nonempty) {K₀ ρ : ℝ}
    (hK₀ : (#(P - P) : ℝ) ≤ K₀ * #P) (u t : K)
    (ht : (#P : ℝ) * Real.exp (-ρ) ≤ #(P ∩ P.image (fun x => u * x + t))) :
    (#(P - P.image (fun x => u * x)) : ℝ) ≤ K₀ ^ 2 * Real.exp ρ * #P := by
  have hn : (0 : ℝ) < #P := by exact_mod_cast card_pos.2 hP
  have h := card_sub_image_mul_card_inter_le P u t
  have h' : (#(P - P.image (fun x => u * x)) : ℝ) * #(P ∩ P.image (fun x => u * x + t)) ≤
      (#(P - P) : ℝ) * #(P - P) := by exact_mod_cast h
  have ha : (0 : ℝ) ≤ #(P - P.image (fun x => u * x)) := Nat.cast_nonneg _
  have h1 : (#(P - P.image (fun x => u * x)) : ℝ) * (#P * Real.exp (-ρ)) ≤
      (K₀ * #P) * (K₀ * #P) :=
    (mul_le_mul_of_nonneg_left ht ha).trans
      (h'.trans (mul_le_mul hK₀ hK₀ (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) hK₀)))
  have he : Real.exp (-ρ) * Real.exp ρ = 1 := by rw [← Real.exp_add]; simp
  refine le_of_mul_le_mul_right ?_ hn
  calc (#(P - P.image (fun x => u * x)) : ℝ) * #P
      = (#(P - P.image (fun x => u * x)) : ℝ) * (#P * Real.exp (-ρ)) * Real.exp ρ := by
        rw [mul_assoc, mul_assoc, he, mul_one]
    _ ≤ (K₀ * #P) * (K₀ * #P) * Real.exp ρ :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos ρ).le
    _ = K₀ ^ 2 * Real.exp ρ * #P * #P := by ring

/-- **The sum of the dilates of `B`, from the overlaps.** Every `v ∈ vs` is a product of at
most `D` nonzero multipliers, each with a motion that maps at least `|P| e^{-ρ}` points of
`P` into `P`. Then `|∑_{v ∈ vs} vB| ≤ (|vs|² Γ²)^{4|vs|} · |vs| · |P|` with
`Γ = K₀ (K₀² e^ρ)^D`. -/
theorem card_sum_image_le_of_overlap {P B : Finset K} {vs : Finset K} {K₀ ρ : ℝ} {D : ℕ}
    (hP : P.Nonempty) (hvs : vs.Nonempty) (hρ : 0 ≤ ρ) (hK₀ : (#(P - P) : ℝ) ≤ K₀ * #P)
    (hsig : ∀ v ∈ vs, ∃ us : List K, us.length ≤ D ∧ us.prod = v ∧ ∀ u ∈ us, u ≠ 0 ∧
      ∃ t : K, (#P : ℝ) * Real.exp (-ρ) ≤ #(P ∩ P.image (fun x => u * x + t)))
    (hB : B ⊆ (P - P) + (P - P)) :
    (#(∑ v ∈ vs, B.image (fun x => v * x)) : ℝ) ≤
      ((#vs : ℝ) ^ 2 * (K₀ * (K₀ ^ 2 * Real.exp ρ) ^ D) ^ 2) ^ (4 * #vs) * (#vs * #P) := by
  have hn : (0 : ℝ) < #P := by exact_mod_cast card_pos.2 hP
  have hK1 : 1 ≤ K₀ := by
    have h1 : (#P : ℝ) ≤ #(P - P) := by exact_mod_cast card_le_card_sub_right hP
    have h2 : (1 : ℝ) * #P ≤ K₀ * #P := by rw [one_mul]; exact h1.trans hK₀
    exact le_of_mul_le_mul_right h2 hn
  have hΔ1 : 1 ≤ K₀ ^ 2 * Real.exp ρ :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) (Real.one_le_exp hρ)
  refine card_sum_image_le hP hvs ?_ ?_ hB
  · intro v hv
    obtain ⟨us, -, rfl, hus⟩ := hsig v hv
    exact List.prod_ne_zero (fun h0 => (hus 0 h0).1 rfl)
  · intro v hv
    obtain ⟨us, hlen, rfl, hus⟩ := hsig v hv
    have h := card_sub_image_prod_le hP hK₀ (Δ := K₀ ^ 2 * Real.exp ρ) us (fun u hu =>
      ⟨(hus u hu).1, by
        obtain ⟨t, ht⟩ := (hus u hu).2
        exact card_sub_image_le_of_overlap hP hK₀ u t ht⟩)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hn.le)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΔ1 hlen) (le_trans zero_le_one hK1)

/-- **Section 22.3 of the manuscript, with its parameters.** Let `|P - P| ≤ e^κ |P|` with
`κ ≤ R⁴`, let `B ⊆ 2(P - P)`, and let `vs` be a set of at most `d` multipliers, each a
product of at most `d²` nonzero multipliers `u` for which some motion `z ↦ u z + t` maps at
least `|P| e^{-R⁴}` points of `P` into `P`. Then `|∑_{v ∈ vs} vB| ≤ |P| exp(40 d³ R⁴)`.
The manuscript states the bound as `n e^{O((d+2)⁴ R⁴)}`. -/
theorem card_sum_image_le_explicit {P B : Finset K} {vs : Finset K} {κ R : ℝ} {d : ℕ}
    (hP : P.Nonempty) (hvs : vs.Nonempty) (hd : #vs ≤ d) (hR : 1 ≤ R) (hκ : κ ≤ R ^ 4)
    (hK₀ : (#(P - P) : ℝ) ≤ Real.exp κ * #P)
    (hsig : ∀ v ∈ vs, ∃ us : List K, us.length ≤ d ^ 2 ∧ us.prod = v ∧ ∀ u ∈ us, u ≠ 0 ∧
      ∃ t : K, (#P : ℝ) * Real.exp (-R ^ 4) ≤ #(P ∩ P.image (fun x => u * x + t)))
    (hB : B ⊆ (P - P) + (P - P)) :
    (#(∑ v ∈ vs, B.image (fun x => v * x)) : ℝ) ≤
      #P * Real.exp (40 * (d : ℝ) ^ 3 * R ^ 4) := by
  have hn : (0 : ℝ) < #P := by exact_mod_cast card_pos.2 hP
  set ρ : ℝ := R ^ 4 with hρdef
  have hρ1 : 1 ≤ ρ := one_le_pow₀ hR
  have hκ0 : 0 ≤ κ := by
    have h1 : (#P : ℝ) ≤ #(P - P) := by exact_mod_cast card_le_card_sub_right hP
    have h2 : (1 : ℝ) * #P ≤ Real.exp κ * #P := by rw [one_mul]; exact h1.trans hK₀
    exact Real.one_le_exp_iff.1 (le_of_mul_le_mul_right h2 hn)
  have hmain := card_sum_image_le_of_overlap (D := d ^ 2) hP hvs (le_trans zero_le_one hρ1)
    hK₀ hsig hB
  set m : ℕ := #vs with hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast card_pos.2 hvs
  have hmd : (m : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := hm1.trans hmd
  -- `Γ = exp g`
  set g : ℝ := κ + ((d ^ 2 : ℕ) : ℝ) * (2 * κ + ρ) with hg
  have hΓ : Real.exp κ * (Real.exp κ ^ 2 * Real.exp ρ) ^ (d ^ 2) = Real.exp g := by
    have e1 : Real.exp κ ^ 2 * Real.exp ρ = Real.exp (2 * κ + ρ) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [e1, ← Real.exp_natCast_mul, ← Real.exp_add]
  rw [hΓ] at hmain
  have hg0 : 0 ≤ g := by positivity
  have hmexp : (m : ℝ) ≤ Real.exp ((m : ℝ) - 1) := by
    have := Real.add_one_le_exp ((m : ℝ) - 1)
    linarith
  have hbase : (m : ℝ) ^ 2 * Real.exp g ^ 2 ≤ Real.exp (2 * ((m : ℝ) - 1) + 2 * g) := by
    have h1 : (m : ℝ) ^ 2 ≤ Real.exp ((m : ℝ) - 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hmexp 2
    have e2 : Real.exp (2 * ((m : ℝ) - 1) + 2 * g) =
        Real.exp ((m : ℝ) - 1) ^ 2 * Real.exp g ^ 2 := by
      rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [e2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hpow : ((m : ℝ) ^ 2 * Real.exp g ^ 2) ^ (4 * m) ≤
      Real.exp (((4 * m : ℕ) : ℝ) * (2 * ((m : ℝ) - 1) + 2 * g)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) hbase _
  have hexpo : ((4 * m : ℕ) : ℝ) * (2 * ((m : ℝ) - 1) + 2 * g) + ((m : ℝ) - 1) ≤
      40 * (d : ℝ) ^ 3 * ρ := by
    push_cast
    have hd2 : (m : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hmd 2
    have hgle : g ≤ ρ + 3 * (d : ℝ) ^ 2 * ρ := by
      rw [hg]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left hκ (sq_nonneg (d : ℝ))]
    have h1 : (m : ℝ) * g ≤ d * (ρ + 3 * (d : ℝ) ^ 2 * ρ) :=
      mul_le_mul hmd hgle hg0 (by linarith)
    have h2 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 * ρ := by
      have : (d : ℝ) ^ 2 * 1 ≤ (d : ℝ) ^ 2 * (d * ρ) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      nlinarith
    have h3 : (d : ℝ) * ρ ≤ (d : ℝ) ^ 3 * ρ := by
      have : (d : ℝ) * 1 ≤ d * (d : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hd1) (by linarith)
      nlinarith
    nlinarith
  calc (#(∑ v ∈ vs, B.image (fun x => v * x)) : ℝ)
      ≤ ((m : ℝ) ^ 2 * Real.exp g ^ 2) ^ (4 * m) * (m * #P) := hmain
    _ ≤ Real.exp (((4 * m : ℕ) : ℝ) * (2 * ((m : ℝ) - 1) + 2 * g)) *
          (Real.exp ((m : ℝ) - 1) * #P) :=
        mul_le_mul hpow (mul_le_mul_of_nonneg_right hmexp hn.le) (by positivity)
          (Real.exp_pos _).le
    _ = #P * Real.exp (((4 * m : ℕ) : ℝ) * (2 * ((m : ℝ) - 1) + 2 * g) + ((m : ℝ) - 1)) := by
        rw [Real.exp_add]; ring
    _ ≤ #P * Real.exp (40 * (d : ℝ) ^ 3 * ρ) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexpo) hn.le

end RotatedSums

end ArithmeticRigidity.AssertionB
