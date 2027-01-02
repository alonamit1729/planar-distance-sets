module

public import Erdos89.EqualLength

@[expose] public section

/-!
# The terminal distinct-distance bound

For each fixed field and fixed balanced-box constant, the lower count
for sieved pairs and the upper count for each distance have constants
independent of n. The finite-field-list reduction then removes the
dependence on the individual field in a box of bounded parameters.
-/

noncomputable section
open Finset NumberField Filter
open scoped Classical

namespace Erdos89
open Erdos89.Lattice

theorem StableField.count_kept (F : StableField) {H C ρ : ℝ} (hh : 0 < H) (hρ : 0 < ρ)
    {n : ℕ} (hn : 0 < n) (hy : 0 < height H n) (hc : (2*C) ^ Module.finrank ℚ F.K ≤ (n:ℝ))
    {P A T : Finset (𝓞 F.K)} (hP : P.card = n)
    (hbox : P ⊆ box F.K (C * scale (Module.finrank ℚ F.K) n))
    (ha : A ⊆ P) (ht : T ⊆ P) (hat : Disjoint A T)
    (haway : ∀ x ∈ A, ∀ y ∈ T, Away (ρ * scale (Module.finrank ℚ F.K) n) (x-y))
    (E : ℕ) :
    (kept (powers E) (F.mirror.side (height H n)) A T).card ≤
      n * (F.lengthCost (2*C) ρ H E * distinctDistances (P.image F.evalC)) := by
  let U := kept (powers E) (F.mirror.side (height H n)) A T
  let diff : 𝓞 F.K × 𝓞 F.K → 𝓞 F.K := fun a => a.1 - a.2
  let V := U.image diff
  have hUV : U.card ≤ n * V.card := by
    apply card_le_mul_card_image_of_maps_to (f := diff) (fun a ha => mem_image_of_mem _ ha)
    intro v _
    apply le_trans _ hP.le
    apply card_le_card_of_injOn Prod.fst
    · exact fun a h => ha (mem_kept.mp (mem_filter.mp h).1).1
    · intro a h b h' he
      have hd := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
      change a.1 - a.2 = b.1 - b.2 at hd
      change a.1 = b.1 at he
      rw [he] at hd
      exact Prod.ext he (sub_right_injective hd)
  apply hUV.trans
  apply Nat.mul_le_mul_left
  unfold distinctDistances
  apply card_le_mul_card_image_of_maps_to (f := fun v => ‖F.evalC v‖)
  · intro v hv
    obtain ⟨a,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨hx,hy',-⟩ := mem_kept.mp hu
    have he : a.1 ≠ a.2 := fun e => disjoint_left.mp hat hx (e.symm ▸ hy')
    exact mem_distanceSet.mpr ⟨_,mem_image_of_mem _ (ha hx),_,mem_image_of_mem _ (ht hy'),
      F.evalC_injective.ne he,by rw [dist_eq_norm]; exact congrArg norm (map_sub _ _ _).symm⟩
  · intro r _
    apply F.few_vectors hh hρ hn hy hc
    · intro v hv
      obtain ⟨a,hu,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
      obtain ⟨hx,hy',hclean⟩ := mem_kept.mp hu
      refine ⟨?_,haway _ hx _ hy',hclean⟩
      rw [mul_assoc,two_mul]
      exact sub_box (hbox (ha hx)) (hbox (ht hy'))
    · exact fun _ hv _ hw => (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm

private theorem ratio_of_counts {P : Finset ℂ} {n M k : ℕ} (hn : 0 < n) (hp : P.card = n)
    {c : ℝ} (hlo : c * n^2 ≤ (k:ℝ) * Real.sqrt (Real.log n))
    (hhi : k ≤ n * (M * distinctDistances P)) :
    c / (M+1:ℝ) ≤ ratio P := by
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt (Real.log n) ≤ Real.sqrt (L n) :=
    Real.sqrt_le_sqrt (Real.log_le_log hpos (by linarith))
  have hk : (k:ℝ) ≤ (n:ℝ)*(((M:ℝ)+1)*distinctDistances P) := by
    exact_mod_cast hhi.trans (Nat.mul_le_mul_left n
      (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  have h := hlo.trans (mul_le_mul hk hs (Real.sqrt_nonneg _) (by positivity))
  rw [ratio,hp,div_le_div_iff₀ (by positivity) hpos]
  apply (mul_le_mul_iff_left₀ hpos).mp
  linarith only [h]

theorem integral_bound (F : StableField) : IntegralBound F := by
  intro C hC
  have hc := one_pos.le.trans hC
  obtain ⟨α,ρ,hα,hρ,hsep⟩ := separated F.K hc
  obtain ⟨E,H,c,-,hH,hc',hsurv⟩ := survivors F.mirror hc hα
  have hh := one_pos.trans_le hH
  let M := F.lengthCost (2*C) ρ H E
  refine ⟨c / (M+1:ℝ),by positivity,?_⟩
  filter_upwards [hsep,hsurv,eventually_gt_atTop (0:ℕ),
    (height_top hh).eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
      ((2*C)^Module.finrank ℚ F.K)] with n h₁ h₂ hn hy hlarge P hP hp
  have hbox := box_of_balanced hp
  rw [hP] at hbox
  obtain ⟨A,T,ha,ht,hat,hsize,haway⟩ := h₁ P hP hbox
  have hu := union_subset ha ht
  have hlo := h₂ A T hat ((card_le_card hu).trans hP.le) (hu.trans hbox) hsize
  have hhi := F.count_kept hh hρ hn hy hlarge hP hbox ha ht hat haway E
  exact ratio_of_counts hn ((card_image_of_injective P F.evalC_injective).trans hP) hlo hhi

theorem fixed_box_bound : FixedBoxBound := fixed_box_of_integral integral_bound

/-- It suffices to prove the structural assertions A, B and C. -/
theorem planar_of_structure (hA : Degree) (hB : FirstBox)
    {δ₀ C : ℝ} (hδ₀ : 0 < δ₀) (hC : 0 ≤ C) (himp : Improvement δ₀ C) : PlanarBound :=
  planar_of_fixed_box hA hB hδ₀ hC himp fixed_box_bound

end Erdos89
