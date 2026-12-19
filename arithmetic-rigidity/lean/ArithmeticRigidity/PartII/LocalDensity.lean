import ArithmeticRigidity.PartII.LocalGlobal
import ArithmeticRigidity.PartII.Equality

/-!
# Part II: the `ν`-measure of a residue class as a product of local densities

`nuNorm_normClass`: for local factors `Λ_1, …, Λ_r` and a class `s` of `∏ ℤ/p_i^{k_i}`,
`ν(N(G) ∩ s) = ∏_i δ_i(s_i)`, where `δ_i(s_i) = p_i^{-k_i}` at a split factor and
`δ_i(s_i) = #{z ∈ Λ_i/p_i^{k_i} : N(z) = s_i} / p_i^{2k_i}` at an inert or ramified factor
(Lemma `ds:lem:local`(b): the image of Haar measure under `N` is `ν`).

No `sorry`, no `axiom`.
-/

open Finset Filter

namespace ArithmeticRigidity.PartII.LocalGlobal

open ArithmeticRigidity.PartII.NormKneser

noncomputable section

/-- The local density of the class `s` modulo `p^k`: `ν(N(Λ) ∩ (s + p^k ℤ_p))`. -/
def locDens (L : LocalFactor) (k : ℕ) (s : ZMod (L.p ^ k)) : ℝ :=
  if L.kind = .split then 1 / (L.p : ℝ) ^ k
  else ((univ.filter fun z => L.norm k z = s).card : ℝ) / ((L.p : ℝ) ^ k * (L.p : ℝ) ^ k)

/-- The norm classes modulo `p^{k+j}` above the class `s` modulo `p^k`. -/
def normsAbove (L : LocalFactor) (k j : ℕ) (s : ZMod (L.p ^ k)) : Finset (ZMod (L.p ^ (k + j))) :=
  (univ.image (L.norm (k + j))).filter fun t =>
    ZMod.castHom (pow_dvd_pow L.p (Nat.le_add_right k j)) (ZMod (L.p ^ k)) t = s

/-- The number of classes modulo `p^{k+j}` above a class modulo `p^k`. -/
theorem card_castHom_fibre (p : ℕ) [hp : Fact p.Prime] (k j : ℕ) (s : ZMod (p ^ k)) :
    (univ.filter fun t : ZMod (p ^ (k + j)) =>
      ZMod.castHom (pow_dvd_pow p (Nat.le_add_right k j)) (ZMod (p ^ k)) t = s).card = p ^ j := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : NeZero (p ^ (k + j)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have h := card_preimage_mul
    (ZMod.castHom (pow_dvd_pow p (Nat.le_add_right k j)) (ZMod (p ^ k))).toAddMonoidHom
    (ZMod.ringHom_surjective _) {s}
  simp only [Finset.mem_singleton, Finset.card_singleton, ZMod.card, one_mul] at h
  have hpk : 0 < p ^ k := pow_pos hp.out.pos k
  exact Nat.eq_of_mul_eq_mul_right hpk (h.trans (by ring))

theorem locDens_split_factor (L : LocalFactor) (h : L.kind = .split) (k j : ℕ)
    (s : ZMod (L.p ^ k)) :
    ((normsAbove L k j s).card : ℝ) / (L.density * (L.p : ℝ) ^ (k + j)) = locDens L k s := by
  have hp0 : (0 : ℝ) < L.p := by exact_mod_cast L.hp.out.pos
  have himg : univ.image (L.norm (k + j)) = univ :=
    Finset.image_univ_of_surjective (L.lem_local_a_split h (k + j))
  have hd : L.density = 1 := by simp [LocalFactor.density, h]
  unfold normsAbove locDens
  rw [himg, card_castHom_fibre, ite_eq_left_of_eq_true _ _ (eq_true h), hd, one_mul, pow_add]
  push_cast
  field_simp

theorem locDens_tendsto (L : LocalFactor) (hv : L.Valid) (k : ℕ) (s : ZMod (L.p ^ k)) :
    Tendsto (fun j : ℕ => ((normsAbove L k j s).card : ℝ) / (L.density * (L.p : ℝ) ^ (k + j)))
      atTop (nhds (locDens L k s)) := by
  by_cases h : L.kind = .split
  · exact tendsto_const_nhds.congr fun j => (locDens_split_factor L h k j s).symm
  · have h1 := (L.lem_local_b_pushforward hv h k s).comp
      (tendsto_atTop_mono (fun j => Nat.le_add_left j k) tendsto_id)
    unfold locDens
    rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    refine h1.congr fun j => ?_
    simp only [Function.comp_apply, normsAbove, ZMod.castHom_apply]
    congr!

variable {r : ℕ} (L : Fin r → LocalFactor)

/-- The norm classes at level `k + j` above the class `s` are a product set. -/
theorem image_lift_normClass (k : Fin r → ℕ) (s : Tgt L k) (j : ℕ) :
    (lift L k j (univ.filter fun z => normL L k z = s)).image (normL L _)
      = Fintype.piFinset fun i => normsAbove (L i) (k i) j (s i) := by
  ext t
  simp only [Finset.mem_image, Fintype.mem_piFinset, normsAbove, Finset.mem_filter, mem_univ,
    true_and, NormKneser.mem_lift]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    refine ⟨⟨x i, rfl⟩, ?_⟩
    have := congrFun hx i
    rw [← this]
    exact ((L i).norm_castHom (Nat.le_add_right (k i) j) (x i)).symm
  · intro h
    have hs := fun i => (h i).2
    have h1 := fun i => (h i).1
    choose x hx using h1
    refine ⟨x, ?_, funext hx⟩
    funext i
    have := (L i).norm_castHom (Nat.le_add_right (k i) j) (x i)
    rw [hx i, hs i] at this
    exact this

/-- **The `ν`-measure of a residue class** is the product of the local densities. -/
theorem nuNorm_normClass (hv : ∀ i, (L i).Valid) (k : Fin r → ℕ) (s : Tgt L k) :
    nuNorm L k (univ.filter fun z => normL L k z = s) = ∏ i, locDens (L i) (k i) (s i) := by
  set Z := univ.filter fun z => normL L k z = s with hZ
  have h1 : Tendsto (fun j : ℕ => (((lift L k j Z).image (normL L _)).card : ℝ)
      * weight L (fun i => k i + j)) atTop (nhds (nuNorm L k Z)) :=
    tendsto_atTop_ciInf (fun a b hab => nuNorm_term_mono L k hab Z) (nuNorm_bddBelow L k Z)
  have h2 : Tendsto (fun j : ℕ => ∏ i, ((normsAbove (L i) (k i) j (s i)).card : ℝ)
      / ((L i).density * ((L i).p : ℝ) ^ (k i + j))) atTop
      (nhds (∏ i, locDens (L i) (k i) (s i))) :=
    tendsto_finsetProd _ fun i _ => locDens_tendsto (L i) (hv i) (k i) (s i)
  refine tendsto_nhds_unique h1 (h2.congr fun j => ?_)
  rw [hZ, image_lift_normClass, Fintype.card_piFinset]
  unfold weight
  push_cast
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [mul_one_div]

end

end ArithmeticRigidity.PartII.LocalGlobal
