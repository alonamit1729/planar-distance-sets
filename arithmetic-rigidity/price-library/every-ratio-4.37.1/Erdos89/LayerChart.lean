module

public import Erdos89.Decode

@[expose] public section

/-!
# Ordered layers of real rows

Rows within a layer are conditioned together modulo the earlier layers.
Magnifying an earlier layer does not affect its internal motion matrix.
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

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

/-- Residuals of the action in a given layer belong to the earlier rows. -/
structure Layer (a : ι → Coordinate P) (S : Finset ℂ) (G : Motion → Prop)
    (J I : Finset ι) (L : ℝ) (u : β → ι → ℂ) (b : Motion → β → β → ℂ) : Prop where
  card : Fintype.card β = I.card
  sub : ∀ j, u j ∈ rows (J ∪ I)
  real : ∀ j, RealRow a (u j)
  size : ∀ j, osc a S (u j) ≤ L
  expand : ∀ f ∈ rows (J ∪ I), ∃ c, f - combineRows u c ∈ rows J ∧ ‖c‖ ≤ osc a S f
  action : ∀ g, G g → ∀ j, moved a g (u j) - combineRows u (b g j) ∈ rows J
  coeff : ∀ g, G g → ∀ j, ‖b g j‖ ≤ L

def past (t : γ → ℕ) (R : γ → Finset ι) (m : ℕ) := (univ.filter fun i => t i < m).biUnion R

omit [Fintype ι] in
theorem in_past {j : ι} : j ∈ past t R m ↔ ∃ i, t i < m ∧ j ∈ R i := by
  simp [past]

omit [Fintype ι] in
theorem past_mono {n : ℕ} (h : m ≤ n) : past t R m ⊆ past t R n := by
  intro j hj
  obtain ⟨i,hi,hj⟩ := in_past.mp hj
  exact in_past.mpr ⟨i,hi.trans_le h,hj⟩

omit [Fintype ι] in
theorem past_succ (ht : Function.Injective t) (R : γ → Finset ι) (i : γ) :
    past t R (t i + 1) = past t R (t i) ∪ R i := by
  ext j
  rw [mem_union,in_past,in_past]
  constructor
  · rintro ⟨b,hb,hj⟩
    rcases (Nat.lt_succ_iff.mp hb).eq_or_lt with h|h
    · exact Or.inr (ht h ▸ hj)
    exact Or.inl ⟨b,h,hj⟩
  rintro (⟨b,hb,hj⟩|hj)
  · exact ⟨b,by omega,hj⟩
  exact ⟨i,by omega,hj⟩

def stretch (W : γ → β → ι → ℂ) (t : γ → ℕ) (D : ℝ) (i : γ × β) :=
  ((D^(Fintype.card γ-t i.1):ℝ):ℂ) • W i.1 i.2

/-- c has support in the first m layers. -/
def Earlier (t : γ → ℕ) (m : ℕ) (c : γ × β → ℂ) :=
  ∀ i, m ≤ t i.1 → c i = 0

def place (i : γ) (u : β → ℂ) (b : γ × β) : ℂ := if b.1 = i then u b.2 else 0

omit [Fintype ι] in
theorem place_combine (u : β → ℂ) (i : γ) :
    combineRows (stretch W t D) (place i u) =
      ((D^(Fintype.card γ-t i):ℝ):ℂ) • combineRows (W i) u := by
  ext1 x
  simp only [combine_at,Fintype.sum_prod_type,place,stretch,Pi.smul_apply,smul_eq_mul]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp only [if_true,mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm ..
  intro j _ hj
  simp [hj]

theorem combine_size (w : β → ι → ℂ) {c : β → ℂ} (h : ∀ i, osc a S (w i) ≤ L) :
    osc a S (combineRows w c) ≤ Fintype.card β * ‖c‖ * L := by
  rw [mul_assoc,← card_univ,← nsmul_eq_mul]
  unfold osc combineRows
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_card_nsmul
  intro i _
  rw [map_smul,norm_smul]
  exact mul_le_mul (norm_le_pi_norm c i) (h _) (norm_nonneg _) (norm_nonneg _)

omit [Fintype ι] in
theorem combine_add (w : κ → ι → ℂ) (u c : κ → ℂ) :
    combineRows w (u+c) = combineRows w u + combineRows w c := by
  simp only [combineRows,Pi.add_apply,add_smul,sum_add_distrib]

omit [Fintype ι] in
theorem combine_smul (w : κ → ι → ℂ) (u : κ → ℂ) (r : ℂ) :
    combineRows w (r • u) = r • combineRows w u := by
  simp only [combineRows,Pi.smul_apply,smul_eq_mul,smul_smul,smul_sum]

theorem RealRow.scale {r : ℝ} (h : RealRow a b) : RealRow a ((r:ℂ) • b) := by
  intro x y
  rw [along_smul,along_smul,← mul_sub,map_mul,Complex.conj_ofReal,h]

/-- A compatible ordering, with a bound on the cost of one layer. -/
structure ListData (a : ι → Coordinate P) (S : Finset ℂ) (G : Motion → Prop)
    (t : γ → ℕ) (R : γ → Finset ι) (W : γ → β → ι → ℂ)
    (B : γ → Motion → β → β → ℂ) (L D : ℝ) : Prop where
  inj : Function.Injective t
  lt : ∀ i, t i < Fintype.card γ
  disjoint : ∀ i j, i ≠ j → Disjoint (R i) (R j)
  layers : ∀ i, Layer a S G (past t R (t i)) (R i) L (W i) (B i)
  large : 1 ≤ L
  room : 1 + Fintype.card β * L ≤ D

theorem ListData.card (h : ListData a S G t R W B L D) :
    Fintype.card (γ × β) = (past t R (Fintype.card γ)).card := by
  have he : univ.filter (fun i => t i < Fintype.card γ) = univ :=
    filter_true_of_mem fun i _ => h.lt i
  rw [past,he,card_biUnion (fun i _ j _ hij => h.disjoint i j hij)]
  simp only [← fun i => (h.layers i).card,Fintype.card_prod,sum_const,card_univ,smul_eq_mul]

theorem ListData.sub (h : ListData a S G t R W B L D) (j : γ × β) :
    stretch W t D j ∈ rows (past t R (Fintype.card γ)) := by
  have hs := (h.layers j.1).sub j.2
  rw [← past_succ h.inj] at hs
  exact (rows _).smul_mem _ (rows_mono (past_mono (h.lt j.1)) hs)

theorem ListData.one (h : ListData a S G t R W B L D) : 1 ≤ D := by
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans h.large))) h.room

end Layers
end Erdos89.Scale

end

/-!
# Coefficient control through an ordered family of layers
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

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

theorem ListData.index (h : ListData a S G t R W B L D)
    (hm : m < Fintype.card γ) : ∃ i, t i = m := by
  let u : γ → Fin (Fintype.card γ) := fun i => ⟨t i,h.lt i⟩
  have hu : Function.Bijective u := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ he => h.inj (congrArg Fin.val he),by simp⟩
  obtain ⟨i,hi⟩ := hu.surjective ⟨m,hm⟩
  exact ⟨i,congrArg Fin.val hi⟩

theorem ListData.expansion (h : ListData a S G t R W B L D)
    (hm : m ≤ Fintype.card γ) (hf : f ∈ rows (past t R m)) :
    ∃ c, combineRows (stretch W t D) c = f ∧ Earlier t m c ∧
      D^(Fintype.card γ+1-m) * ‖c‖ ≤ osc a S f := by
  induction m generalizing f with
  | zero =>
    have he : f = 0 := by
      ext1 i
      exact hf i (by simp [in_past])
    subst f
    exact ⟨0,by simp [combineRows],fun _ _ => rfl,by simp [osc]⟩
  | succ m ih =>
    obtain ⟨i,rfl⟩ := h.index hm
    rw [past_succ h.inj] at hf
    obtain ⟨u,hu,hb⟩ := (h.layers i).expand f hf
    obtain ⟨c,hc,hc',hcost⟩ := ih (Nat.le_of_succ_le hm) hu
    let r := D^(Fintype.card γ-t i)
    have hp : 0 < D := zero_lt_one.trans_le h.one
    have hr : 0 < r := by unfold r;positivity
    have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    let e := (r:ℂ)⁻¹ • place i u
    have he : combineRows (stretch W t D) e = combineRows (W i) u := by
      rw [show e = (r:ℂ)⁻¹ • place i u from rfl,combine_smul,place_combine]
      exact inv_smul_smul₀ hr' _
    have hw : r * ‖c‖ ≤ osc a S f := by
      have hc₁ : osc a S (f - combineRows (W i) u) ≤ D*osc a S f := by
        apply (osc_sub ..).trans
        apply (add_le_add le_rfl (combine_size _ (h.layers i).size)).trans
        apply le_trans _ (mul_le_mul_of_nonneg_right h.room (osc_nonneg ..))
        rw [add_mul,one_mul]
        have hh := mul_le_mul_of_nonneg_left hb
          (show (0:ℝ) ≤ Fintype.card β * L from
            mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans h.large))
        linarith only [hh]
      rw [show Fintype.card γ+1 - t i = Fintype.card γ-t i + 1 by omega,
        pow_succ',mul_assoc] at hcost
      exact le_of_mul_le_mul_left (hcost.trans hc₁) hp
    refine ⟨c+e,by rw [combine_add,hc,he,sub_add_cancel],?_,?_⟩
    · intro j hj
      have hne : j.1 ≠ i := fun eq => by rw [eq] at hj; omega
      simp [Pi.add_apply,hc' j (by omega),e,place,hne]
    rw [Nat.add_sub_add_right]
    apply (le_div_iff₀' hr).mp
    apply (pi_norm_le_iff_of_nonneg (div_nonneg (osc_nonneg ..) hr.le)).mpr
    intro j
    rw [Pi.add_apply]
    by_cases hj : j.1 = i
    · rw [hc' j (by rw [hj]),zero_add]
      simp only [e,place,Pi.smul_apply,if_pos hj,norm_smul,norm_inv,Complex.norm_real,
        Real.norm_of_nonneg hr.le,div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans hb) (by positivity)
    simp only [e,place,Pi.smul_apply,if_neg hj,smul_zero,add_zero]
    exact (norm_le_pi_norm c j).trans ((le_div_iff₀' hr).mpr hw)

theorem ListData.bounded (h : ListData a S G t R W B L D)
    (hf : f ∈ rows (past t R (Fintype.card γ))) :
    ∃ c, combineRows (stretch W t D) c = f ∧ ‖c‖ ≤ osc a S f := by
  obtain ⟨c,hc,_,hb⟩ := h.expansion le_rfl hf
  exact ⟨c,hc,(le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h.one)).trans hb⟩

theorem ListData.basis (h : ListData a S G t R W B L D) :
    RealBasis a (past t R (Fintype.card γ)) (stretch W t D) := by
  refine ⟨h.card,h.sub,fun j => RealRow.scale ((h.layers j.1).real j.2),fun b hb => ?_⟩
  obtain ⟨c,hc,_⟩ := h.bounded hb
  exact ⟨c,hc⟩

theorem ListData.size (h : ListData a S G t R W B L D) (j : γ × β) :
    osc a S (stretch W t D j) ≤ D^(Fintype.card γ)*L := by
  have hn : 0 ≤ D := zero_le_one.trans h.one
  rw [stretch,osc_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (pow_le_pow_right₀ h.one (Nat.sub_le ..)) ((h.layers j.1).size _)
    (osc_nonneg ..) (by positivity)

end Layers
end Erdos89.Scale

end

/-!
# The exact action in the stretched coordinates

Each row differs from its action in the current layer by a small linear
function of the earlier coordinates. The formula holds on every match.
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

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

def matrix (b : κ → κ → ℂ) : Module.End ℝ (κ → ℝ) :=
  LinearMap.pi (fun i => Complex.reLm.comp (readings (b i)))

theorem matrix_apply (b : κ → κ → ℂ) (x : κ → ℝ) (i : κ) :
    matrix b x i = (readings (b i) x).re := rfl

def part (x : γ × β → ℝ) (i : γ) (j : β) := x (i,j)

omit [Fintype γ] [Fintype β] in
theorem part_apply (x : γ × β → ℝ) (i : γ) (j : β) : part x i j = x (i,j) := rfl

theorem part_norm (x : γ × β → ℝ) (i : γ) : ‖part x i‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j => norm_le_pi_norm x (i,j)

theorem read_place (i : γ) (u : β → ℂ) (x : γ × β → ℝ) :
    readings (place i u) x = readings u (part x i) := by
  rw [readings_apply,readings_apply,Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [place,part]
  intro j _ hj
  simp [place,hj]

theorem read_add (u v : κ → ℂ) (x : κ → ℝ) :
    readings (u+v) x = readings u x + readings v x := by
  simp only [readings_apply,Pi.add_apply,add_mul,sum_add_distrib]

/-- The small error at a layer depends only on strictly earlier layers. -/
structure Stair (t : γ → ℕ) (G : Motion → Prop)
    (B : γ → Motion → β → β → ℂ) (M : Motion → Module.End ℝ (γ × β → ℝ)) (ε : ℝ) : Prop where
  close : ∀ g, G g → ∀ i x, ‖part (M g x) i - matrix (B i g) (part x i)‖ ≤ ε * ‖x‖
  lower : ∀ g, G g → ∀ i x, (∀ j, t j < t i → part x j = 0) →
    part (M g x) i = matrix (B i g) (part x i)

def assembled (B : γ → Motion → β → β → ℂ) (Q : Motion → γ × β → γ × β → ℂ)
    (g : Motion) : Module.End ℝ (γ × β → ℝ) :=
  matrix (fun r => place r.1 (B r.1 g r.2) + Q g r)

theorem assemble_stair {Q : Motion → γ × β → γ × β → ℂ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hq : ∀ g, G g → ∀ r, Earlier t (t r.1) (Q g r) ∧
      Fintype.card (γ × β) * ‖Q g r‖ ≤ ε) (B : γ → Motion → β → β → ℂ) :
    Stair t G B (assembled B Q) ε := by
  have he (g : Motion) (i) (x) (j) :
      part (assembled B Q g x) i j = matrix (B i g) (part x i) j + (readings (Q g (i,j)) x).re := by
    rw [part_apply,assembled,matrix_apply,read_add,read_place,Complex.add_re]
    rfl
  constructor
  · intro g hg i x
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hε (norm_nonneg _))).mpr
    intro j
    rw [Pi.sub_apply,he,add_sub_cancel_left,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((readings_bound _ _).trans
      (mul_le_mul_of_nonneg_right (hq g hg (i,j)).2 (norm_nonneg _)))
  intro g hg i x hx
  ext1 j
  have hz : readings (Q g (i,j)) x = 0 := by
    rw [readings_apply]
    apply sum_eq_zero
    rintro ⟨k,l⟩ _
    by_cases hh : t k < t i
    · have h₁ : x (k,l) = 0 := congrFun (hx k hh) l
      rw [h₁,Complex.ofReal_zero,mul_zero]
    rw [(hq g hg (i,j)).1 (k,l) (le_of_not_gt hh),zero_mul]
  rw [he,hz,Complex.zero_re,add_zero]

theorem matrix_action {u : Motion → κ → κ → ℂ} (hw : ∀ j, RealRow a (w j))
    (hp : S ⊆ P) (hu : ∀ g, G g → ∀ j, combineRows w (u g j) = moved a g (w j)) :
    MatchAction S G (realMap a w) (fun g => matrix (u g)) := by
  intro g hg x hx y hy
  have ht (x) (hx : x ∈ domain S g) : (x,g.act x) ∈ matchesOf (P ×ˢ P) g :=
    mem_matchesOf.mpr ⟨mem_product.mpr
      ⟨hp (mem_domain.mp hx).1,hp (mem_domain.mp hx).2⟩,rfl⟩
  ext1 i
  rw [matrix_apply,readings_row hw,hu _ hg,← along_moved (ht _ hx) (ht _ hy)]
  rfl

omit [Fintype ι] in
theorem move_smul (a : ι → Coordinate P) (g : Motion) (r : ℂ) (f : ι → ℂ) :
    moved a g (r • f) = r • moved a g f := by
  ext1 i
  simp only [moved,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem ListData.row (h : ListData a S G t R W B L D) (hs : State a univ q S G v)
    (hN : Large P.card q C) (hg : G g) (r : γ × β) :
    ∃ c : γ × β → ℂ, Earlier t (t r.1) c ∧
      D * ‖c‖ ≤ exp (level q 17)*L + Fintype.card β*L*L ∧
      combineRows (stretch W t D) (place r.1 (B r.1 g r.2) + c) =
        moved a g (stretch W t D r) := by
  let i := r.1
  let j := r.2
  have hl := h.layers i
  let y := moved a g (W i j) - combineRows (W i) (B i g j)
  have hy : y ∈ rows (past t R (t i)) := hl.action g hg j
  obtain ⟨c,hc,hc',he⟩ := h.expansion (h.lt i).le hy
  let l := D^(Fintype.card γ - t i)
  have hp : 0 ≤ l := pow_nonneg (zero_le_one.trans h.one) _
  refine ⟨(l:ℂ) • c,fun b hb => by rw [Pi.smul_apply,hc' b hb,smul_zero],?_,?_⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hp,← mul_assoc]
    have hh := h.lt i
    rw [show Fintype.card γ + 1 - t i = Fintype.card γ - t i + 1 by omega,pow_succ'] at he
    apply he.trans
    apply (osc_sub ..).trans
    have hb := (hs.action hN).bound hN (hs.family.band _ hg) hg
      (rows_mono (subset_univ _) (hl.sub j))
    apply add_le_add (hb.trans (mul_le_mul_of_nonneg_left (hl.size _) (exp_pos _).le))
    apply (combine_size _ hl.size).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hl.coeff _ hg _) (Nat.cast_nonneg _))
      (zero_le_one.trans h.large)
  rw [combine_add,place_combine,combine_smul,hc,stretch,move_smul]
  change (l:ℂ) • combineRows (W i) (B i g j) + (l:ℂ) • y = (l:ℂ) • moved a g (W i j)
  rw [← smul_add]
  unfold y
  rw [add_sub_cancel]

theorem ListData.action (h : ListData a S G t R W B L D) (hs : State a univ q S G v)
    (hN : Large P.card q C) {ε : ℝ} (hε : 0 ≤ ε)
    (hk : Fintype.card (γ × β) * (exp (level q 17)*L + Fintype.card β*L*L) ≤ D * ε) :
    ∃ M, MatchAction S G (realMap a (stretch W t D)) M ∧ Stair t G B M ε := by
  choose! Q hQ hb hu using fun g hg => h.row hs hN (g:=g) hg
  refine ⟨assembled B Q,matrix_action h.basis.real hs.family.sub hu,
    assemble_stair hε (fun g hg r => ⟨hQ g hg r,?_⟩) _⟩
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le h.one)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hb g hg r) (Nat.cast_nonneg _)).trans hk

end Layers
end Erdos89.Scale

end

/-!
# Local distortion bounds survive assembly

Both the forward and the reverse estimates use the supremum norm.
The reverse estimate absorbs the earlier coordinates all at once.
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

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

structure LocalBounds (a : ι → Coordinate P) (G : Motion → Prop)
    (q : ℝ) (I : Finset ι) (H : Motion → β → β → ℂ) : Prop where
  upper : ∀ g, G g → ∀ x, ‖matrix (H g) x‖ ≤ 3 * exp (level q 1) * ‖x‖
  lower : ∀ g, G g → ∀ x, ‖x‖ ≤ 3 * exp (level q 1) * ‖matrix (H g) x‖
  close : ∀ g, G g → ∀ h, G h →
    (∀ i ∈ I, ‖(a i).slope g - (a i).slope h‖ ≤ exp (-level q 90)) →
    ∀ x, ‖matrix (H g) x - matrix (H h) x‖ ≤ exp (-level q 89) / 2 * ‖x‖

theorem all_parts {x : γ × β → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ i, ‖part x i‖ ≤ r) : ‖x‖ ≤ r := by
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  rintro ⟨i,j⟩
  exact (norm_le_pi_norm (part x i) j).trans (hp i)

variable {A : Motion → Module.End ℝ (γ × β → ℝ)}
    {H : Motion → β → β → ℂ}

omit [Fintype ι] in
theorem Stair.upper (h : Stair t G B A (exp (-level q 140)))
    (hl : ∀ i, LocalBounds a G q (R i) (B i)) (hg : G g) (x : γ × β → ℝ) :
    ‖A g x‖ ≤ distortion q * ‖x‖ := by
  apply all_parts (mul_nonneg (distortion_pos _).le (norm_nonneg _))
  intro i
  have he := norm_le_norm_add_norm_sub (matrix (B i g) (part x i)) (part (A g x) i)
  rw [norm_sub_rev] at he
  apply he.trans
  apply (add_le_add (((hl i).upper _ hg _).trans
    (mul_le_mul_of_nonneg_left (part_norm x i) (by positivity))) (h.close _ hg i x)).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold distortion
  linarith [exp_le_exp.mpr (show -level q 140 ≤ level q 1 from
    (neg_nonpos.mpr (level_pos ..).le).trans (level_pos ..).le)]

theorem absorb {N : ℕ} (hN : Large N q C) :
    3 * exp (level q 1) * exp (-level q 140) ≤ 1/4 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  apply le_trans _ exp_zero.le
  cap_bound
  linarith [hN.step (show (1:ℝ)+1 ≤ 140 by norm_num),hN.tall (le_refl 1)]

omit [Fintype ι] in
theorem Stair.bound_below (h : Stair t G B A (exp (-level q 140)))
    (hl : ∀ i, LocalBounds a G q (R i) (B i)) (hN : Large P.card q C)
    (hg : G g) (x : γ × β → ℝ) :
    ‖x‖ ≤ distortion q * ‖A g x‖ := by
  have hv : ‖x‖ ≤ 3 * exp (level q 1) * (‖A g x‖ + exp (-level q 140) * ‖x‖) := by
    apply all_parts (by positivity)
    intro i
    apply ((hl i).lower _ hg _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_le_norm_add_norm_sub _ _).trans
      (add_le_add (part_norm _ _) (h.close g hg i x))
  unfold distortion
  rw [mul_add,← mul_assoc] at hv
  linarith [mul_le_mul_of_nonneg_right (absorb hN) (norm_nonneg x)]

theorem delta_room {N : ℕ} (hN : Large N q C) {r : ℝ} (hr : 90 ≤ r) :
    4 * exp (-level q r) ≤ exp (-level q 89) := by
  cap_bound
  linarith [hN.step (show (89:ℝ)+1 ≤ r by linarith),hN.tall (show (1:ℝ) ≤ 89 by norm_num)]

omit [Fintype ι] in
theorem Stair.bound_diff (h : Stair t G B A (exp (-level q 140)))
    (hl : ∀ i, LocalBounds a G q (R i) (B i)) (hN : Large P.card q C)
    (ht : ∀ i, t i < Fintype.card γ)
    {g' : Motion} (hg : G g) (hg' : G g')
    (hd : ∀ i ∈ past t R (Fintype.card γ),
      ‖(a i).slope g-(a i).slope g'‖ ≤ exp (-level q 90)) (x : γ × β → ℝ) :
    ‖(A g-A g') x‖ ≤ exp (-level q 89)*‖x‖ := by
  apply all_parts (by positivity)
  intro i
  have hm := (hl i).close _ hg _ hg' (fun j hj => hd j (in_past.mpr ⟨i,ht i,hj⟩)) (part x i)
  have hb := hm.trans (mul_le_mul_of_nonneg_left (part_norm _ _) (by positivity))
  let y := matrix (B i g) (part x i)
  let z := matrix (B i g') (part x i)
  have he : part ((A g - A g') x) i =
      (part (A g x) i - y) - (part (A g' x) i - z) + (y - z) := by
    change part (A g x) i - part (A g' x) i = _
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le_of_le (h.close _ hg _ x) (h.close _ hg' _ x)) hb).trans
  linarith [mul_le_mul_of_nonneg_right (delta_room hN (show (90:ℝ) ≤ 140 by norm_num))
    (norm_nonneg x)]

end Layers
end Erdos89.Scale

end

/-!
# A terminal chart from bounded layers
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

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

theorem size_of_inj (hd : Size q ι) (f : κ → ι) (hf : Function.Injective f) : Size q κ :=
  ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (Fintype.card_le_of_injective f hf)).trans hd.le⟩

theorem Size_level (hd : Size q ι) : (Fintype.card ι:ℝ) ≤ level q 1 := by
  rw [level,one_mul]
  exact hd.le

theorem q_le_one (q : ℝ) : q/10000 ≤ level q 1 := by
  rw [level,one_mul]
  linarith [add_one_le_exp (q/10000)]

variable {N : ℕ}

theorem large_room (hN : Large N q C) (hp : 250 ≤ p) (hβ : Size q β) :
    1 + Fintype.card β * exp (level q (p-10)) ≤ exp (level q p) := by
  unfold Size at hβ
  cap_bound
  rw [max_def]
  split <;> linarith [hN.step (show p-10+1 ≤ p by linarith),q_le_one q,
    hN.level_mono (show 1 ≤ p-10 by linarith),hN.tall (le_refl 1)]

theorem layer_error (hN : Large N q C) (hp : 250 ≤ p) (hβ : Size q β)
    (hk : Size q (γ × β)) :
    Fintype.card (γ × β) *
      (exp (level q 17) * exp (level q (p-10)) +
        Fintype.card β * exp (level q (p-10)) * exp (level q (p-10))) ≤
      exp (level q p) * exp (-level q 140) := by
  unfold Size at hβ hk
  rw [← exp_add (level q p)]
  cap_bound
  rw [max_def]
  have hup {k : ℝ} (hk : k ≤ 140) := hN.level_mono (show k ≤ p-10 by linarith)
  split <;> linarith [hN.step (show p-10+1 ≤ p by linarith),q_le_one q,hup (le_refl 140),
    hup (show (1:ℝ) ≤ 140 by norm_num),hup (show (17:ℝ) ≤ 140 by norm_num),
    hN.tall (le_refl 1)]

theorem layer_total (hN : Large N q C) (hd : Size q γ) (p : ℝ) :
    exp (level q p)^Fintype.card γ * exp (level q (p-10)) ≤
      exp (level q (p+200) / level q 100) := by
  rw [← exp_nat_mul,← exp_add,exp_le_exp,show p+200 = p+100+100 by ring,
    level_add q (p+100),mul_div_cancel_right₀ _ (level_pos ..).ne']
  have hm := mul_le_mul_of_nonneg_right (Size_level hd) (level_pos q p).le
  rw [mul_comm (level q 1),← level_add] at hm
  linarith [hN.step (show p+1+1 ≤ p+100 by linarith),
    hN.level_mono (show p-10 ≤ p+1 by linarith),level_pos q (p+1)]

theorem make_chart [Nonempty γ] [Nonempty β] (hN : Large P.card q C)
    (hd : Size q ι) (hs : State a univ q S G v) (hp : 250 ≤ p) (hp' : p ≤ 2100)
    (ht : Function.Injective t) (ht' : ∀ i, t i < Fintype.card γ)
    (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hw : ∀ i, Layer a S G (past t R (t i)) (R i) (exp (level q (p-10))) (W i) (B i))
    (hl : ∀ i, LocalBounds a G q (R i) (B i)) :
    ∃ z M e, Chart (κ:=γ × β) a (past t R (Fintype.card γ)) z M e G q (level q (p+200)) S ∧
      Stair t G B M (exp (-level q 140)) := by
  obtain ⟨i⟩ := ‹Nonempty γ›
  obtain ⟨j⟩ := ‹Nonempty β›
  have hb : Size q β := by
    unfold Size
    rw [(hw i).card]
    exact hd.sub _
  have h : ListData a S G t R W B (exp (level q (p-10))) (exp (level q p)) :=
    ⟨ht,ht',hr,hw,one_le_exp (level_pos ..).le,large_room hN hp hb⟩
  have hk : Size q (γ × β) := by
    unfold Size
    rw [h.card]
    exact hd.sub _
  have hγ := size_of_inj hk (fun b : γ => (b,j)) (fun _ _ h => (Prod.mk.inj h).1)
  obtain ⟨A,ha,hst⟩ := h.action hs hN (exp_pos _).le (layer_error hN hp hb hk)
  obtain ⟨e,he⟩ := h.basis.encoding hs ha
  refine ⟨_,A,e,⟨he,hk,?_,hN.level_mono (by linarith),hN.level_mono (by linarith),
    h.basis.diameter (exp_pos _).le (fun k => (h.size k).trans (layer_total hN hγ _)),
    h.basis.thick (fun _ hf => h.bounded hf) hk hN,
    fun _ hg => hst.upper hl hg,fun _ hg => hst.bound_below hl hN hg,
    fun _ hg _ hg' hh => hst.bound_diff hl hN ht' hg hg' hh⟩,hst⟩
  rw [← card_pos,← h.card]
  exact Fintype.card_pos

end Layers
end Erdos89.Scale

end
