module

public import Erdos89.FieldProjection
public import Erdos89.MotionCosts

@[expose] public section

/-!
# Points on a line over a stable subfield

If there are more than twice as many points on the line as distances,
each outside point is equidistant from three points on the line. Their
circumcenter belongs to that same line over the subfield.
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Beck

variable {P : Finset ℂ} {E : Subfield ℂ} {f : ℂ →ₗ[E] ℂ} {g : Motion}

theorem norm_bisector {z w : ℂ} (h : ‖z‖ = ‖z-w‖) :
    z * conj w + conj z * w = w * conj w := by
  have he : z * conj z = (z-w)*conj (z-w) := by
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  rw [map_sub] at he
  linear_combination he

theorem center_mem (he : Stable E) {z w : ℂ} (hw : w ∈ E) (hw' : w ≠ 0) (hw'' : w ≠ 1)
    (h₁ : ‖z‖ = ‖z-1‖) (h₂ : ‖z‖ = ‖z-w‖) : z ∈ E := by
  have h := norm_bisector h₁
  rw [map_one,mul_one,mul_one,mul_one] at h
  have h' := norm_bisector h₂
  have hmul : z * (conj w - w) = w * (conj w-1) := by
    linear_combination h' - w*h
  have hn : conj w - w ≠ 0 := by
    intro he
    rw [he,mul_zero] at hmul
    have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul.symm).resolve_left hw')
    exact hw'' ((sub_eq_zero.mp he).symm.trans h1)
  have hcw := he w hw
  rw [← (div_eq_iff hn).mpr hmul.symm]
  exact E.div_mem (E.mul_mem hw (E.sub_mem hcw E.one_mem)) (E.sub_mem hcw hw)

theorem center_ratio (he : Stable E) {a b c z : ℂ} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hw : (c-a)/(b-a) ∈ E)
    (h₁ : dist z a = dist z b) (h₂ : dist z a = dist z c) : (z-a)/(b-a) ∈ E := by
  have hn := sub_ne_zero.mpr hab.symm
  apply center_mem he hw (div_ne_zero (sub_ne_zero.mpr hac.symm) hn)
  · intro h
    exact hbc (sub_left_injective ((div_eq_one_iff_eq hn).mp h).symm)
  · rw [div_sub_one hn,sub_sub_sub_cancel_right,norm_div,norm_div,← dist_eq_norm,
      ← dist_eq_norm,h₁,dist_eq_norm z b]
  · rw [← sub_div,sub_sub_sub_cancel_right,norm_div,norm_div,← dist_eq_norm,
      ← dist_eq_norm,h₂,dist_eq_norm z c]

theorem on_graph {a b c : ℂ} (ha : g.act a = f a) (hb : g.act b = f b)
    (hab : a ≠ b) (hc : (c-a)/(b-a) ∈ E) : g.act c = f c := by
  have hh := parallel_of_ratio (f:=f) (sub_ne_zero.mpr hab.symm) hc
  rw [map_sub,map_sub,← ha,← hb] at hh
  apply mul_right_cancel₀ (sub_ne_zero.mpr hab.symm)
  unfold Motion.act at hh ⊢
  linear_combination -hh

theorem section_cap (hP : 2 ≤ P.card) (hf : Faithful P f) (he : Stable E) (hp : ¬Over P E) (g : Motion) :
    (sectionOf P f g).card ≤ 2*distinctDistances P := by
  by_contra! hh
  have hlarge : 1 < (sectionOf P f g).card := by
    have hD := distinctDistances_pos hP
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hlarge
  have hba := sub_ne_zero.mpr hab.symm
  apply hp
  refine ⟨(b-a)⁻¹,-((b-a)⁻¹*a),inv_ne_zero hba,?_⟩
  intro z hz
  rw [← sub_eq_add_neg,← mul_sub,inv_mul_eq_div]
  apply hf.line ha hb
  by_contra h
  have hd : ∀ x ∈ sectionOf P f g, dist z x ∈ distanceSet P := by
    intro x hx
    exact mem_distanceSet.mpr ⟨z,hz,x,(mem_section.mp hx).1,fun heq => h (heq.symm ▸ hx),rfl⟩
  have hct : (sectionOf P f g).card ≤ 2 * (distanceSet P).card := by
    apply card_le_mul_card_image_of_maps_to hd
    intro d _
    by_contra! hm
    obtain ⟨x,hx,y,hy,w,hw,hxy,hxw,hyw⟩ := two_lt_card.mp hm
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    have hz' := center_ratio he hxy hxw hyw (hf.line hx hy hw)
      (hx'.trans hy'.symm) (hx'.trans hw'.symm)
    exact h (mem_section.mpr ⟨hz,on_graph (mem_section.mp hx).2 (mem_section.mp hy).2 hxy hz'⟩)
  exact hh.not_ge hct

theorem join_parallel {p q : Segment} (hp : vec p ≠ 0) (hq : vec q ≠ 0)
    (h : vec q / vec p ∈ E) :
    (join f q).u = f (vec p) / vec p := by
  change (f q.2-f q.1) / vec q = _
  rw [← map_sub,div_eq_div_iff hq hp]
  exact parallel_of_ratio hp h

def thin (P : Finset ℂ) (f : ℂ → ℂ) (t : ℕ) :=
  P.offDiag.filter fun p => (sectionOf P f (join f p)).card < 8*t

theorem thin_comparisons {t : ℕ} {S : Finset Comparison} (hs : S ⊆ Motion.all P)
    (hf : ∀ z ∈ S, z.2 ∈ thin P f t) (he : ∀ z ∈ S, (Motion.ofPair z).u ∈ E) :
    S.card ≤ 8*t*P.card^3 := by
  have hh (z : Comparison) (hz : z ∈ S) :
      (z.1,z.2.1) ∈ (P ×ˢ P) ×ˢ P := by
    obtain ⟨hx,hy,-⟩ := mem_comparisons.mp (hs hz)
    exact mem_product.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp hx).1,(mem_offDiag.mp hx).2.1⟩,
      (mem_offDiag.mp hy).1⟩
  have hu (z : Comparison) (hz : z ∈ S) :
      (join f z.2).u = f (vec z.1) / vec z.1 :=
    join_parallel (vec_ne_zero (mem_comparisons.mp (hs hz)).1)
      (vec_ne_zero (mem_comparisons.mp (hs hz)).2.1) (he z hz)
  rw [show P.card^3 = ((P ×ˢ P) ×ˢ P).card by rw [card_product,card_product]; ring]
  apply card_le_mul_card_image_of_maps_to (f:=fun z : Comparison => (z.1,z.2.1)) hh
  intro p _
  let U := S.filter fun z => (z.1,z.2.1) = p
  obtain h|⟨a,ha⟩ := U.eq_empty_or_nonempty
  · change U.card ≤ _
    simp [h]
  obtain ⟨ha',hp⟩ := mem_filter.mp ha
  apply le_trans _ (mem_filter.mp (hf a ha')).2.le
  apply card_le_card_of_injOn (fun z : Comparison => z.2.2)
  · intro z hz
    obtain ⟨hz',he'⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (he'.trans hp.symm)
    have hj : join f z.2 = join f a.2 := by
      have heq : (join f z.2).u = (join f a.2).u := by rw [hu _ hz',hu _ ha',h₁]
      have hval (w : Segment) : (join f w).v = f w.1 - (join f w).u * w.1 := rfl
      have hv : (join f z.2).v = (join f a.2).v := by rw [hval,hval,heq,h₂]
      exact (show ∀ b c : Motion, b.u = c.u → b.v = c.v → b = c from
        by rintro ⟨_,_⟩ ⟨_,_⟩ h₁ h₂; exact (Motion.mk.injEq _ _ _ _).mpr ⟨h₁,h₂⟩) _ _ heq hv
    rw [← hj]
    exact (mem_offDiag.mp (join_hits (mem_comparisons.mp (hs hz')).2.1 f)).2.1
  · intro z hz w hw hzw
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
    exact Prod.ext h₁ (Prod.ext h₂ hzw)

/-- Segment and comparison exclusions for a single proper field. -/
theorem field_exclusions (hP : 2 ≤ P.card) (he : Stable E) (hp : ¬Over P E)
    {t : ℕ} (ht : 0 < t) :
    ∃ T ⊆ P.offDiag,
      (P.offDiag.card:ℝ) ≤ T.card + (192 * P.card^2 / t +
        2*(distinctDistances P:ℝ)*(P.card*t)) ∧
      ∀ S ⊆ Motion.all P, (∀ z ∈ S, z.2 ∈ T) → (∀ z ∈ S, (Motion.ofPair z).u ∈ E) →
        S.card ≤ 8*t*P.card^3 := by
  obtain ⟨f,hf⟩ := projection P E
  refine ⟨thin P f t,filter_subset ..,?_,fun _ hs hh he => thin_comparisons hs hh he⟩
  have h := rich_pairs (P:=P) (card_pos.mp (by omega)) ht (section_cap hP hf he hp)
  push_cast at h
  apply le_trans _ (add_le_add le_rfl h)
  unfold thin
  exact_mod_cast (show P.offDiag.card ≤ _ from
    (by simpa only [not_lt] using
      (card_filter_add_card_filter_not (s:=P.offDiag) (fun p =>
        (sectionOf P f (join f p)).card < 8*t)).symm.le))

end Erdos89.Beck
