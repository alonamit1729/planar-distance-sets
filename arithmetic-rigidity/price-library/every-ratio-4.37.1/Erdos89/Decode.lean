module

public import Erdos89.ChartDensity

@[expose] public section

/-!
# A real form of a family of complex rows

A square family is tested by expansion of arbitrary complex rows.
This also proves independence on every subset on which the original
rows are faithful. In particular, identities of real linear maps can be
tested just on matched differences.
-/
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

def combineRows (w : κ → ι → ℂ) (c : κ → ℂ) := ∑ j, c j • w j

omit [Fintype ι] in
theorem combine_at (w : κ → ι → ℂ) (c : κ → ℂ) (i : ι) :
    combineRows w c i = ∑ j, c j * w j i := by simp [combineRows,Finset.sum_apply]

omit [Fintype ι] in
theorem combine_mem (hw : ∀ j, w j ∈ rows I) (c : κ → ℂ) : combineRows w c ∈ rows I :=
  (rows _).sum_mem fun j _ => (rows _).smul_mem _ (hw j)

theorem combine_along (a : ι → Coordinate P) (w : κ → ι → ℂ) (c : κ → ℂ) (x : ℂ) :
    along a (combineRows w c) x = ∑ j, c j * along a (w j) x := by
  simp only [along,dotProduct,combine_at,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

omit [Fintype ι] in
theorem combine_inj (hcard : Fintype.card κ = I.card)
    (he : ∀ b ∈ rows I, ∃ c, combineRows w c = b) :
    Function.Injective (combineRows w) := by
  let F : (κ → ℂ) →ₗ[ℂ] (I → ℂ) :=
    { toFun := fun c i => combineRows w c i.val
      map_add' := by intros;ext1;simp [combine_at,add_mul,sum_add_distrib]
      map_smul' := by intros;ext1;simp [combine_at,mul_assoc,mul_sum] }
  have hf : Function.Surjective F := by
    intro b
    let t (i : ι) := if hi : i ∈ I then b ⟨i,hi⟩ else 0
    have ht : t ∈ rows I := fun _ hi => dif_neg hi
    obtain ⟨c,hc⟩ := he _ ht
    refine ⟨c,funext fun i => ?_⟩
    change combineRows w c i.val = b i
    rw [hc]
    simp [t]
  have hd : Module.finrank ℂ (κ → ℂ) = Module.finrank ℂ (I → ℂ) := by
    simp [hcard]
  intro u v huv
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hf
    (show F u = F v from funext fun i => congrFun huv i.val)

/-- Taking real parts after translation is independent of the translation
on the rows used here. -/
def RealRow (a : ι → Coordinate P) (b : ι → ℂ) :=
  ∀ x y, conj (along a b x - along a b y) = along a b x - along a b y

def realMap (a : ι → Coordinate P) (w : κ → ι → ℂ) (x : ℂ) (j : κ) :=
  (along a (w j) x).re

omit [Fintype κ] in
theorem realMap_diff (hw : ∀ j, RealRow a (w j)) (x y : ℂ) (j : κ) :
    ((realMap a w x - realMap a w y) j : ℂ) = along a (w j) x - along a (w j) y := by
  rw [← Complex.conj_eq_iff_re.mp (hw j x y)]
  rfl

def readings (c : κ → ℂ) : (κ → ℝ) →ₗ[ℝ] ℂ where
  toFun x := ∑ j, c j * (x j : ℂ)
  map_add' := by intros;simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro r x
    simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,RingHom.id_apply,
      Complex.real_smul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem readings_apply (c : κ → ℂ) (x : κ → ℝ) :
    readings c x = ∑ j, c j * (x j : ℂ) := rfl

theorem readings_row (hw : ∀ j, RealRow a (w j)) (c : κ → ℂ) (x y : ℂ) :
    readings c (realMap a w x-realMap a w y) =
    along a (combineRows w c) x - along a (combineRows w c) y := by
  simp only [readings_apply,realMap_diff hw,mul_sub,sum_sub_distrib,combine_along]

theorem readings_all (l : (κ → ℝ) →ₗ[ℝ] ℂ) :
    ∃ c, ∀ x, l x = readings c x := by
  let B := Pi.basisFun ℝ κ
  refine ⟨fun j => l (B j),fun x => ?_⟩
  conv_lhs => rw [← B.sum_repr x,map_sum]
  rw [readings_apply]
  exact sum_congr rfl fun i _ => by
    rw [map_smul,Complex.real_smul,mul_comm]
    rfl

structure RealBasis (a : ι → Coordinate P) (I : Finset ι)
    (w : κ → ι → ℂ) : Prop where
  card : Fintype.card κ = I.card
  sub : ∀ j, w j ∈ rows I
  real : ∀ j, RealRow a (w j)
  expand : ∀ b ∈ rows I, ∃ c, combineRows w c = b

theorem RealBasis.ext (h : RealBasis a I w) (hs : Faithful a S I)
    (l l' : (κ → ℝ) →ₗ[ℝ] ℂ)
    (he : ∀ x ∈ S, ∀ y ∈ S, l (realMap a w x-realMap a w y) =
      l' (realMap a w x-realMap a w y)) : l = l' := by
  obtain ⟨c,hc⟩ := readings_all (l-l')
  have hb : osc a S (combineRows w c) = 0 := by
    apply le_antisymm _ (osc_nonneg ..)
    apply osc_le le_rfl
    intro x hx y hy
    rw [← readings_row h.real,← hc,LinearMap.sub_apply,he _ hx _ hy,sub_self,norm_zero]
  have hz : c = 0 := by
    apply combine_inj h.card h.expand
    rw [hs _ (combine_mem h.sub _) hb]
    simp [combineRows]
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro x
  rw [hc,hz]
  simp [readings_apply]

theorem RealBasis.lift (h : RealBasis a I w) :
    ∃ e : ι → (κ → ℝ) →ₗ[ℝ] ℂ, ∀ i ∈ I, ∀ x y,
      e i (realMap a w x-realMap a w y) = (a i).val x - (a i).val y := by
  have hs (i) (hi : i ∈ I) : Pi.single i (1:ℂ) ∈ rows I := by
    intro j hj
    simp [show j ≠ i by rintro rfl; contradiction]
  choose! t ht using fun i hi => h.expand _ (hs i hi)
  refine ⟨fun i => readings (t i),fun i hi x y => ?_⟩
  rw [readings_row h.real,ht _ hi]
  simp [along]

end Erdos89.Scale

end

/-!
# Decoding the normalized chart from the match equations
-/

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

def readMap (e : ι → (κ → ℝ) →ₗ[ℝ] ℂ) (b : ι → ℂ) : (κ → ℝ) →ₗ[ℝ] ℂ where
  toFun := readRow e b
  map_add' := by intros;simp [readRow,dotProduct,mul_add,sum_add_distrib]
  map_smul' := by
    intro r x
    simp only [readRow,dotProduct,map_smul,Complex.real_smul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem State.domain_faithful (hs : State a univ q S G v) (hg : G g) (I : Finset ι) :
    Faithful a (domain S g) I := by
  apply Faithful.mono _ (subset_univ I)
  intro b hb he
  apply hs.faithful _ hb
  have ht := hs.detect (domain S g) (filter_subset _ _) ((hs.visible _ hg).domain_probe hg Subset.rfl) b hb
  rw [he,mul_zero] at ht
  exact le_antisymm ht (osc_nonneg ..)

def MatchAction (S : Finset ℂ) (G : Motion → Prop) (z : ℂ → κ → ℝ)
    (M : Motion → Module.End ℝ (κ → ℝ)) :=
  ∀ g, G g → ∀ x ∈ domain S g, ∀ y ∈ domain S g, z (g.act x) - z (g.act y) = M g (z x-z y)

theorem RealBasis.encoding (hw : RealBasis a I w) (hs : State a univ q S G v)
    (hm : MatchAction S G (realMap a w) M) :
    ∃ e, Encoding a I (realMap a w) M e G := by
  obtain ⟨e,he⟩ := hw.lift
  refine ⟨e,?_,he,?_⟩
  · intro l
    let L := Complex.ofRealCLM.toLinearMap.comp l
    obtain ⟨c,hc⟩ := readings_all L
    have hb := combine_mem hw.sub c
    refine ⟨_,hb,?_⟩
    have hh : readMap e (combineRows w c) = L := by
      apply hw.ext (hs.faithful.mono (subset_univ I))
      intro x _ y _
      rw [hc,readings_row hw.real,along,along,← dotProduct_sub]
      apply sum_congr rfl
      intro i _
      dsimp only [Pi.sub_apply]
      by_cases hi : i ∈ I
      · rw [he _ hi]
      rw [hb i hi,zero_mul,zero_mul]
    exact fun x => DFunLike.congr_fun hh x
  intro g hg i hi
  have hh : (e i).comp (M g) = (a i).slope g • e i := by
    apply hw.ext (hs.domain_faithful hg I)
    intro x hx y hy
    have ht (x) (hx : x ∈ domain S g) : (x,g.act x) ∈ matchesOf (P ×ˢ P) g :=
      mem_matchesOf.mpr ⟨mem_product.mpr
        ⟨hs.family.sub (mem_domain.mp hx).1,hs.family.sub (mem_domain.mp hx).2⟩,rfl⟩
    rw [LinearMap.comp_apply,← hm _ hg _ hx _ hy,he _ hi,LinearMap.smul_apply,he _ hi]
    exact (a i).rel _ _ (ht _ hx) _ (ht _ hy)
  exact fun x => DFunLike.congr_fun hh x

theorem readings_bound (c : κ → ℂ) (x : κ → ℝ) :
    ‖readings c x‖ ≤ Fintype.card κ * ‖c‖ * ‖x‖ := by
  rw [readings_apply,mul_assoc]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ (‖c‖*‖x‖) ?_).trans_eq
  · rw [card_univ,nsmul_eq_mul]
  intro j _
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul (norm_le_pi_norm c j) (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _)

theorem RealBasis.diameter (hw : RealBasis a I w) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ j, osc a S (w j) ≤ B)
    (x : ℂ) (hx : x ∈ S) (y : ℂ) (hy : y ∈ S) :
    ‖realMap a w x-realMap a w y‖ ≤ B := by
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro j
  rw [← Complex.norm_real,realMap_diff hw.real]
  exact (le_osc _ _ hx hy).trans (hb _)

theorem RealBasis.thick (hw : RealBasis a I w)
    (hc : ∀ b ∈ rows I, ∃ c, combineRows w c = b ∧ ‖c‖ ≤ osc a S b)
    (hd : Size q κ) (h : Large P.card q C)
    (l : (κ → ℝ) →L[ℝ] ℝ) (hl : ‖l‖ = 1) :
    ∃ x ∈ S, ∃ y ∈ S, exp (-level q 170) ≤ |l (realMap a w x - realMap a w y)| := by
  obtain ⟨c,hc'⟩ := readings_all (Complex.ofRealCLM.toLinearMap.comp l.toLinearMap)
  have ht (x) : |l x| = ‖readings c x‖ := by
    rw [← hc']
    exact (Complex.norm_real _).symm
  have h₁ : 1 ≤ Fintype.card κ * ‖c‖ := by
    rw [← hl]
    apply l.opNorm_le_bound (by positivity)
    intro x
    rw [Real.norm_eq_abs,ht]
    exact readings_bound _ _
  have h₂ : ‖c‖ ≤ osc a S (combineRows w c) := by
    obtain ⟨b,hb,hb'⟩ := hc _ (combine_mem hw.sub c)
    rw [combine_inj hw.card hw.expand hb] at hb'
    exact hb'
  by_contra! hn
  have h₃ : osc a S (combineRows w c) ≤ exp (-level q 170) := by
    apply osc_le (exp_pos _).le
    intro x hx y hy
    rw [← readings_row hw.real,← ht]
    exact (hn x hx y hy).le
  have h₄ : Fintype.card κ * exp (-level q 170) < 1 := by
    rw [← exp_zero]
    unfold Size at hd
    cap_bound
    linarith [h.level_ge (show (1:ℝ) ≤ 170 by norm_num),h.size]
  exact h₄.not_ge (h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans h₃) (Nat.cast_nonneg _)))

end Erdos89.Scale

end
