module
public import Application.JetGlobalData
public import Application.EqualCapIncidence
import Application.QuadricBasisRange
import Application.TwoPivot
import Application.LineVanishing
import all Application.TwoRichCharge
import Reusable.Combinatorics.PairCharge
import Mathlib.Tactic.Ring

/-! # Counting flat and nonflat intersections together

The two label systems need not be disjoint on the lines. Count the
points witnessed by a quadric pair first. At each remaining point every
unexceptional pair has a common plane label.
-/

public section
namespace PriceEntropy.Wall
open Finset MvPolynomial

private def lineSet (q : Fin 10 → ℝ) : Set (ℂ × ℂ) :=
  {l | cut l (quad q) = 0}

private theorem lineSet_scale {c : ℝ} (hc : c ≠ 0) (q : Fin 10 → ℝ) :
    lineSet (c • q) = lineSet q := by
  ext l
  change cut l (quad (c • q)) = 0 ↔ cut l (quad q) = 0
  rw [map_smul, MvPolynomial.smul_eq_C_mul]
  simp only [cut, map_mul, aeval_C, Polynomial.algebraMap_apply, mul_eq_zero,
    Polynomial.C_eq_zero, show algebraMap ℝ ℝ c = c from rfl, hc, false_or]

private theorem plane_count {L : Finset (ℂ × ℂ)} {h : ℕ} (hp : PlaneCap L h)
    (w : ℂ × ℂ → Fin 3 → ℝ) (J : Finset (ℂ × ℂ)) (hj : J ⊆ L)
    (hv : ∀ l ∈ J, Valid w l) (he : ∀ l ∈ J, ∀ k ∈ J, label w l = label w k) :
    J.card ≤ h := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨l,hl⟩
  · simp
  have hh := hp (label w l).1 (hv l hl).1 (label w l).2 J hj (by
    intro k hk t
    rw [he l hl k hk]
    exact (hv k hk).2 t)
  exact_mod_cast hh

private theorem quadric_count {L : Finset (ℂ × ℂ)} {h : ℕ}
    (hq : RealQuadricCap L h) (q : ℂ × ℂ → Fin 10 → ℝ)
    (J : Finset (ℂ × ℂ)) (hj : J ⊆ L)
    (hv : ∀ l ∈ J, q l ≠ 0 ∧ l ∈ lineSet (q l))
    (he : ∀ l ∈ J, ∀ k ∈ J, lineSet (q l) = lineSet (q k)) :
    J.card ≤ h := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨l,hl⟩
  · simp
  have hh := hq (q l) (quad_ne _ (hv l hl).1) J hj (by
    intro k hk t
    have h0 : cut k (quad (q l)) = 0 := by
      change k ∈ lineSet (q l)
      rw [he l hl k hk]
      exact (hv k hk).2
    have hv' := cut_eval k (quad (q l)) t
    rw [h0, Polynomial.eval_zero, quad_eval] at hv'
    exact hv'.symm)
  exact_mod_cast hh

/-- The single nonflat covering property suffices for the two-rich estimate
under the plane and real quadric caps. The coefficient obtained is
`3 * (3 + C) + 2`, with all losses uniform in the set of points. -/
theorem QuadricCover.two_rich {C : ℕ} (cover : QuadricCover C) :
    ∃ K : ℝ, 0 ≤ K ∧ EqualCapTwoRich K := by
  classical
  refine ⟨((3*(3+C)+2 : ℕ) : ℝ), Nat.cast_nonneg _, ?_⟩
  intro h L B hh hn hp hq hr
  obtain ⟨F,hf,hd,hL⟩ := exists_vanishing hh L hn
  obtain ⟨G,a,T,w,ht,hcross⟩ := pivot_pair hf hd L hL
  obtain ⟨U,q,hu,hs⟩ := cover (3*h) (by omega) G a L
    (fun l hl => ⟨(ht l hl).1,(ht l hl).2.1⟩)
  let V := L.filter fun l => q l ≠ 0 ∧ l ∈ lineSet (q l)
  have hv : V ⊆ L := filter_subset _ _
  let R := B.filter fun p => ∃ l ∈ V, ∃ k ∈ V, l ≠ k ∧
    lineSet (q l) = lineSet (q k) ∧ pt l p.2 = p ∧ pt k p.2 = p
  have hR : R.card ≤ h * L.card := by
    have hpair := card_mul_two_le_of_incident_pair_class R V (fun p l => pt l p.2 = p)
      (fun l => lineSet (q l)) (fun _ hb => (mem_filter.mp hb).2) (h := h)
      (fun J hj => quadric_count hq q J (hj.trans hv) fun l hl => (mem_filter.mp (hj hl)).2)
      (fun _ _ _ _ hne _ _ _ _ _ => common_point_unique hne)
    calc
      _ ≤ R.card * 2 := Nat.le_mul_of_pos_right _ (by decide)
      _ ≤ V.card * (h - 1) := hpair
      _ ≤ L.card * h := Nat.mul_le_mul (card_le_card hv) (Nat.sub_le _ _)
      _ = _ := Nat.mul_comm _ _
  have hrest : (B \ R).card ≤ ((3+C)*(3*h)+h)*L.card := by
    refine two_rich_charge L (B \ R) (fun p hB => hr p (mem_sdiff.mp hB).1)
      (fun l => T l ∪ U l) ?_ (label w) (Valid w) (plane_count hp w) ?_
    · intro l hl
      rw [Nat.add_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add (ht l hl).2.2 (hu l hl))
    intro p hB l hl k hk hne hpl hpk hel hek
    obtain ⟨htl,hul⟩ := not_or.mp (mt mem_union.mpr hel)
    obtain ⟨htk,huk⟩ := not_or.mp (mt mem_union.mpr hek)
    obtain ⟨he,ha,hg,hcase⟩ := hcross p l hl k hk hne hpl hpk htl htk
    rcases hcase with hflat|hm
    · exact hflat
    obtain ⟨n₁,n₂,c₁,c₂,c,hc,heq⟩ := hs p l hl k hk hne hpl hpk hul huk he ha hg hm
    obtain ⟨hb,hno⟩ := mem_sdiff.mp hB
    exfalso
    refine hno (mem_filter.mpr ⟨hb,l,mem_filter.mpr ⟨hl,n₁,c₁⟩,k,
      mem_filter.mpr ⟨hk,n₂,c₂⟩,hne,?_,hpl,hpk⟩)
    rw [heq, lineSet_scale hc]
  have htotal : B.card ≤ (3*(3+C)+2)*h^3 := by
    refine (card_le_card_sdiff_add_card.trans (Nat.add_le_add hrest hR)).trans ?_
    rw [hn]
    exact le_of_eq (by ring)
  exact_mod_cast htotal

end PriceEntropy.Wall
