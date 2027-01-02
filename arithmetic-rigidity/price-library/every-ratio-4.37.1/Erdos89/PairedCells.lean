module

public import Erdos89.MassMismatch

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

structure Whole (v : ℝ) (E P : Finset ℂ) : Prop where
  sub : E ⊆ P
  closed : ∀ x ∈ E, ∀ y ∈ P, label v x = label v y → y ∈ E

theorem Whole.pieces (he : Whole v E P) (hl : l ∈ labels E v) :
    piece E v l = piece P v l := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
  refine Subset.antisymm (filter_subset_filter _ he.sub) fun y hy => ?_
  obtain ⟨hy,he'⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨he.closed _ hx _ hy he'.symm,he'⟩

theorem Whole.exact (he : Whole v E P) (hl : l ∈ labels E v) :
    people E v l = people P v l := by rw [people,people,he.pieces hl]

theorem Whole.choose (P : Finset ℂ) (v : ℝ) (p : Label → Prop) :
    Whole v (P.filter fun x => p (label v x)) P :=
  ⟨filter_subset ..,fun _ hx _ hy h => mem_filter.mpr ⟨hy,h ▸ (mem_filter.mp hx).2⟩⟩

theorem Traffic.whole (ht : Traffic P n Z F) (he : Whole (Z^100)⁻¹ E P) :
    Traffic E n Z F where
  toScaleOK := ht.toScaleOK
  unit := fun _ h => ht.unit _ (he.sub h)
  card := (card_le_card he.sub).trans ht.card
  spread := ht.spread.mono he.sub
  heavy a ha := by
    rw [he.exact ha]
    exact ht.heavy _ (image_mono _ he.sub ha)

structure Cluster (P : Finset ℂ) (n : ℕ) (Z F m : ℝ) : Prop extends Traffic P n Z F where
  min : 1 ≤ m
  max : m ≤ Z^177
  bounds : ∀ a ∈ labels P (Z^100)⁻¹,
    n/(m*F^48) ≤ people P (Z^100)⁻¹ a ∧ people P (Z^100)⁻¹ a ≤ n*F^48/m

theorem Cluster.subset (ht : Cluster P n Z F m) (he : Whole (Z^100)⁻¹ E P) :
    Cluster E n Z F m where
  toTraffic := ht.whole he
  min := ht.min
  max := ht.max
  bounds a ha := by
    rw [he.exact ha]
    exact ht.bounds _ (image_mono _ he.sub ha)

theorem Cluster.label_cap (ht : Cluster P n Z F m) :
    ((labels P (Z^100)⁻¹).card:ℝ) ≤ m*F^48 := by
  have hh := sum_le_sum (fun a ha => (ht.bounds a ha).1)
  rw [sum_const,nsmul_eq_mul,people_sum] at hh
  have hm := one_pos.trans_le ht.min
  have hn := ht.npos
  have hf := ht.Fpos
  apply le_of_mul_le_mul_right _ (show 0 < n/(m*F^48) by positivity)
  exact hh.trans ((Nat.cast_le.mpr ht.card).trans_eq (by field_simp))

def Dense (P : Finset ℂ) (n b : ℕ) (d : ℝ) :=
  d*(n:ℝ)^2 ≤ b*(P.card:ℝ)^2

theorem Traffic.get_cluster (ht : Traffic P n Z F) (hf : Few P n b)
    (q : Quota n b F) (hz : F^400 ≤ Z) (hs : Dense P n b 256) :
    ∃ (m : ℝ) (E : Finset ℂ), E ⊆ P ∧ Cluster E n Z F m ∧ Dense E n b 64 := by
  let v := (Z^100)⁻¹
  have hn := q.npos
  have hb := q.pos
  have hF := q.posF
  have hZ := ht.pos
  have h₀ := ht.uneven hf q hz
  have hP : P.Nonempty := by
    by_contra! h
    rw [Dense,h,card_empty,Nat.cast_zero] at hs
    nlinarith
  unfold Dense at hs
  have hh : ((misses P v F).card:ℝ) ≤ P.card*((P.card:ℝ)/2) := by
    apply h₀.le.trans
    rw [div_le_iff₀ hb]
    linarith [sq_nonneg (n:ℝ)]
  obtain ⟨x,hx,hd⟩ := near_weight P (similar P v F) (P.card/2) hP hh
  let a := label v x
  let k := people P v a
  let p (c : Label) := ratioOK (F^48) k (people P v c)
  let B := P.filter fun x => p (label v x)
  have hw : Whole v B P := Whole.choose P v p
  have ha : a ∈ labels P v := mem_image_of_mem _ hx
  have hk : 0 < k := people_pos ha
  refine ⟨n/k,B,hw.sub,⟨ht.whole hw,?_,?_,?_⟩,?_⟩
  · exact (one_le_div hk).mpr (Nat.cast_le.mpr ((card_filter_le ..).trans ht.card))
  · rw [div_le_iff₀ hk,mul_comm]
    exact (div_le_iff₀ (show 0 < Z^177 by positivity)).mp (ht.heavy a ha)
  · intro c hc
    rw [hw.exact hc]
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
    have h' : ratioOK (F^48) k (people P v (label v y)) := (mem_filter.mp hy).2
    constructor
    · apply le_trans (b:= k/F^48) (le_of_eq (by field_simp))
      rw [div_le_iff₀ (by positivity),mul_comm]; exact h'.1
    exact h'.2.trans_eq (by field_simp)
  · have h₁ : (P.card:ℝ) ≤ 2*B.card := by
      have he := card_filter_add_card_filter_not (s:=P) (fun y => similar P v F x y)
      have he' : (B.card:ℝ) + ((P.filter fun y => ¬similar P v F x y).card:ℝ) = P.card :=
        by exact_mod_cast he
      linarith
    unfold Dense
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2) hb.le]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

def hot (i : Bool) (P : Finset ℂ) (v F m : ℝ) (g : Motion) :=
  (links i P v g).filter (fun l => mass i P g*F^60/m < attend i P v g l)
def ordinary (i : Bool) (P : Finset ℂ) (v F m : ℝ) (g : Motion) :=
  (dom i P g).filter fun x => mark i v g x ∉ hot i P v F m g

theorem Cluster.gross_upper (ht : Cluster P n Z F m) {T : Finset Link}
    (he : T ⊆ links i P (Z^100)⁻¹ g) :
    gross P (Z^100)⁻¹ T ≤ T.card*(n*F^48/m) := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  have h := mem_product.mp (link_mem (he hp))
  have hf := ht.Fpos
  have hm := one_pos.trans_le ht.min
  apply Real.sqrt_le_iff.mpr
  rw [sq]
  exact ⟨by positivity,mul_le_mul (ht.bounds _ h.1).2 (ht.bounds _ h.2).2
    (people_nn ..) (by positivity)⟩

theorem Cluster.hot_cost (ht : Cluster P n Z F m) (hg : ‖g.u‖ = 1) (hb : Big i P n Z F g) :
    (((dom i P g) \ ordinary i P (Z^100)⁻¹ F m g).card:ℝ) ≤ 2*mass i P g/F^3 := by
  let v := (Z^100)⁻¹
  let T := hot i P v F m g
  have he : T ⊆ links i P v g := filter_subset ..
  have hm := one_pos.trans_le ht.min
  have hf := ht.Fpos
  have hz := ht.pos
  have hn := ht.npos
  have hk : 0 < mass i P g := lt_trans (by positivity) hb.1
  have hc : (T.card:ℝ) ≤ m/F^60 := by
    have hh := sum_le_sum (s:=T) (fun p hp => (mem_filter.mp hp).2.le)
    rw [sum_const,nsmul_eq_mul] at hh
    have ha := hh.trans ((sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => attend_nn ..)).trans_eq
      (attend_sum i P v g))
    apply le_of_mul_le_mul_right _ (show 0 < mass i P g*F^60/m by positivity)
    exact ha.trans_eq (by field_simp)
  have hh : gross P v T ≤ n/F^7 := by
    apply (ht.gross_upper he).trans
    apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
    have h₁ : 1 ≤ F^5 := one_le_pow₀ (by linarith [ht.wide])
    field_simp
    exact h₁
  apply le_trans _ (ht.thin hg hb he hh)
  let D := (dom i P g) \ ordinary i P v F m g
  have hd : ∀ x ∈ D, mark i v g x ∈ T := fun x hx => by
    obtain ⟨hx,h'⟩ := mem_sdiff.mp hx
    exact of_not_not (fun h => h' (mem_filter.mpr ⟨hx,h⟩))
  rw [card_eq_sum_card_fiberwise hd,Nat.cast_sum]
  exact sum_le_sum fun _ _ => Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ (show D ⊆ dom i P g from sdiff_subset)))

theorem Cluster.ordinary_size (ht : Cluster P n Z F m) (hg : ‖g.u‖ = 1)
    (hb : Big i P n Z F g) :
    mass i P g/2 ≤ ((ordinary i P (Z^100)⁻¹ F m g).card:ℝ) := by
  let U := ordinary i P (Z^100)⁻¹ F m g
  have he : ((dom i P g).card:ℝ) ≤ (((dom i P g)\U).card:ℝ)+U.card :=
    by exact_mod_cast (card_le_card_sdiff_add_card (s:=dom i P g) (t:=U))
  have hf := ht.Fpos
  have hs : 2*mass i P g/F^3 ≤ mass i P g/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hp : 4 ≤ F^3 := (by linarith [ht.wide] : 4 ≤ F).trans
      (le_self_pow₀ (by linarith [ht.wide]) (by decide))
    linarith [mul_le_mul_of_nonneg_left hp (mass_nn i P g)]
  change mass i P g ≤ _ at he
  change _ ≤ (U.card:ℝ)
  have hh : (((dom i P g)\U).card:ℝ) ≤ mass i P g/2 := (ht.hot_cost hg hb).trans hs
  linarith

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

theorem Cluster.ordinary_bound (ht : Cluster P n Z F m) (hg : ‖g.u‖ = 1)
    (i : Bool) (a : Label) :
    (((ordinary i P (Z^100)⁻¹ F m g).filter fun x => label (Z^100)⁻¹ x = a).card:ℝ)
      ≤ mass i P g*F^61/m := by
  let v := (Z^100)⁻¹
  let D := (ordinary i P v F m g).filter fun x => label v x = a
  let T := D.image (mark i v g)
  have hs : D ⊆ dom i P g := (filter_subset ..).trans (filter_subset ..)
  have he : T ⊆ links i P v g := image_mono _ hs
  have hf := ht.Fpos
  have hm := one_pos.trans_le ht.min
  have hn := mass_nn i P g
  have hc : (T.card:ℝ) ≤ 49 := by
    apply le_trans _ (footprint ht.tiny hg i true P a)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    refine mem_filter.mpr ⟨he hp,?_⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hx).2
  have hh : ∀ x ∈ D, mark i v g x ∈ T := fun x hx => mem_image_of_mem _ hx
  rw [card_eq_sum_card_fiberwise hh,Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (mass i P g*F^60/m) ?_).trans ?_
  · intro p hp
    apply (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))).trans
    have h₀ := he hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact le_of_not_gt fun h =>
      (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mpr ⟨h₀,h⟩)
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (hc.trans (by linarith [ht.wide] : (49:ℝ) ≤ F))
    (by positivity)).trans_eq (by ring)

theorem Cluster.sites (ht : Cluster P n Z F m) (hg : ‖g.u‖ = 1) (hb : Big i P n Z F g) :
    m/F^62 ≤ ((labels (dom i P g) (Z^100)⁻¹).card:ℝ) := by
  let v := (Z^100)⁻¹
  let U := ordinary i P v F m g
  let k := mass i P g
  have hf := ht.Fpos
  have hn := ht.npos
  have hz := ht.pos
  have hk : 0 < k := lt_trans (by positivity) hb.1
  have hm := one_pos.trans_le ht.min
  have he : (U.card:ℝ) ≤ (labels (dom i P g) v).card*(k*F^61/m) := by
    rw [← people_sum U v]
    refine (sum_le_card_nsmul _ _ (k*F^61/m) (fun a _ => ht.ordinary_bound hg i a)).trans ?_
    rw [nsmul_eq_mul]
    have hs : labels U v ⊆ labels (dom i P g) v := image_mono _ (filter_subset ..)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < k*F^61/m by positivity)
  apply le_trans _ ((ht.ordinary_size hg hb).trans he)
  change _ ≤ k/2
  field_simp
  linarith [ht.wide]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

theorem some_way {α : Type*} {D : Finset α} (p : Bool → α → Prop)
    (h : ∀ x ∈ D, ∃ t, p t x) :
    ∃ (t : Bool) (B : Finset α), B ⊆ D ∧ (∀ x ∈ B, p t x) ∧ (D.card:ℝ) ≤ 2*B.card := by
  let S (t : Bool) := D.filter (p t)
  have hs : D ⊆ S true ∪ S false := by
    intro x hx
    obtain ⟨t,h⟩ := h x hx
    cases t
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
  have ht := (card_le_card hs).trans (card_union_le ..)
  obtain ⟨t,ht⟩ : ∃ t, D.card ≤ 2*(S t).card := by
    by_cases h : (S true).card ≤ (S false).card
    · exact ⟨false,by omega⟩
    exact ⟨true,by omega⟩
  exact ⟨t,S t,filter_subset ..,fun _ h => (mem_filter.mp h).2,by exact_mod_cast ht⟩

theorem select_motion (q : Quota n b F) (ht : Traffic P n Z F) (ha : A ⊆ All P)
    (hv : ∀ z ∈ A, Pass P n Z F z) (hA : 50*b^5*n^3 ≤ (A.card:ℝ)) :
    ∃ (i j : Bool) (g : Motion) (D : Finset Comparison), D ⊆ A ∧
      (∀ z ∈ D, move i z = g ∧ Big j P n Z F (move j (opposite z))) ∧
      ‖g.u‖ = 1 ∧ Big i P n Z F g ∧ mass i P g ^2 / F^2 ≤ D.card := by
  obtain ⟨i,B,hB,h₁,h₁'⟩ := some_way (fun i z => Big i P n Z F (move i z))
    (fun z hz => (hv z hz).1)
  obtain ⟨j,T,hT,h₂,h₂'⟩ := some_way (fun j z => Big j P n Z F (move j (opposite z)))
    (fun z hz => (hv z (hB hz)).2)
  have hf := q.posF
  have hh : ∃ g ∈ T.image (move i), mass i P g ^2 / F^2 ≤ (fiber i T g).card := by
    by_contra! he
    have hc := marked_spin ((hT.trans hB).trans ha) i (by positivity : 0 ≤ 1/F^2)
      (fun g hg => (he g hg).le.trans_eq (by ring))
    have h₀ : (T.card:ℝ) ≤ 32*n^3 := by
      apply hc.trans
      apply le_trans (b:=1/F^2*(2*(16*F*n^3*F)))
      · have hh := q.energy ht.card
        have hl := ht.logs
        have hr := q.ratio
        have := log_scale_nonneg n
        gcongr
        exact hh.trans (by gcongr)
      exact le_of_eq (by field_simp; ring)
    have hl : 1000 ≤ (b:ℝ)^5 := q.big.trans (le_self_pow₀ q.one (by decide))
    linarith only [hA,h₁',h₂',h₀,mul_le_mul_of_nonneg_right hl (pow_nonneg q.npos.le 3),
      pow_pos q.npos 3]
  obtain ⟨g,hg,hg'⟩ := hh
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  exact ⟨i,j,_,fiber i T (move i z),fun _ h => hB (hT (mem_fiber.mp h).1),
    fun _ h => ⟨(mem_fiber.mp h).2,h₂ _ (mem_fiber.mp h).1⟩,
    unit_move _ (ha (hB (hT hz))),h₁ _ (hT hz),hg'⟩

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

abbrev bothLabels (v : ℝ) (p : Segment) : Link := (label v p.1,label v p.2)

theorem Cluster.pair_count (ht : Cluster P n Z F m) (hg : ‖g.u‖ = 1)
    (hb : Big i P n Z F g) (hs : S ⊆ dom i P g ×ˢ dom i P g)
    (hS : mass i P g ^2 / F^2 ≤ S.card) :
    m^2/F^125 ≤ ((S.image (bothLabels (Z^100)⁻¹)).card:ℝ) := by
  let v := (Z^100)⁻¹
  let D := dom i P g
  let k := mass i P g
  let U := ordinary i P v F m g
  let R := S ∩ (U ×ˢ U)
  have hz := ht.pos
  have hf := ht.Fpos
  have hm := one_pos.trans_le ht.min
  have hn := ht.npos
  have hk : 0 < k := lt_trans (by positivity) hb.1
  have hd : S ⊆ R ∪ ((D \ U) ×ˢ D) ∪ (D ×ˢ (D \ U)) := by
    intro p hp
    have hh : p.1 ∈ D ∧ p.2 ∈ D := mem_product.mp (hs hp)
    simp only [R,mem_union,mem_inter,mem_product,mem_sdiff,hp,hh,true_and]
    tauto
  have hR : k^2/F^3 ≤ R.card := by
    have hc : (S.card:ℝ) ≤ (R.card:ℝ)+((D\U).card:ℝ)*k+k*((D\U).card:ℝ) := by
      have he := (card_le_card hd).trans ((card_union_le ..).trans
        (Nat.add_le_add_right (card_union_le ..) _))
      rw [card_product,card_product] at he
      change _ ≤ _ + _ * (D.card:ℝ) + (D.card:ℝ) * _
      exact_mod_cast he
    have hh : ((D\U).card:ℝ) ≤ 2*k/F^3 := ht.hot_cost hg hb
    change k^2/F^2 ≤ _ at hS
    have h₁ : 5*(k^2/F^3) ≤ k^2/F^2 := by field_simp; linarith [ht.wide]
    have h₂ : ((D\U).card:ℝ)*k ≤ 2*(k^2/F^3) :=
      (mul_le_mul_of_nonneg_right hh hk.le).trans_eq (by ring)
    linarith
  have hc : (R.card:ℝ) ≤ (S.image (bothLabels v)).card*(k*F^61/m)^2 := by
    have hi := image_mono (bothLabels v) (show R ⊆ S from inter_subset_left)
    refine occupancy (Nat.cast_le.mpr (card_le_card hi)) (sq_nonneg _) fun p hp => ?_
    have hh : R.filter (fun y => bothLabels v y = bothLabels v p) ⊆
        (U.filter (fun x => label v x = label v p.1)) ×ˢ
        (U.filter (fun y => label v y = label v p.2)) := by
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_inter.mp hy).2
      exact mem_product.mpr ⟨mem_filter.mpr ⟨ha,congrArg Prod.fst he⟩,
        mem_filter.mpr ⟨hb,congrArg Prod.snd he⟩⟩
    apply (Nat.cast_le.mpr (card_le_card hh)).trans
    rw [card_product,Nat.cast_mul,sq]
    exact mul_le_mul (ht.ordinary_bound hg i _) (ht.ordinary_bound hg i _) (by positivity)
      (by have := mass_nn i P g; positivity)
  apply le_of_mul_le_mul_right _ (show 0 < (k*F^61/m)^2 by positivity)
  exact le_trans (le_of_eq (by field_simp)) (hR.trans hc)

structure Sample (P : Finset ℂ) (n : ℕ) (Z F m : ℝ) (i j : Bool) (g : Motion)
    (A : Finset Comparison) : Prop where
  good : A ⊆ All P
  fixed : ∀ z ∈ A, move i z = g
  other : ∀ z ∈ A, Big j P n Z F (move j (opposite z))
  unit : ‖g.u‖ = 1
  many : m^2/F^125 ≤ A.card
  inj : Set.InjOn (fun z : Comparison => bothLabels (Z^100)⁻¹ z.1) A

theorem Cluster.sample (ht : Cluster P n Z F m) (q : Quota n b F) (hz : F^400 ≤ Z)
    (hf : Few P n b) (hs : S ⊆ P ×ˢ P) (hS : (n:ℝ)^2/b ≤ S.card) :
    ∃ i j g A, Sample P n Z F m i j g A ∧ ∀ z ∈ A, z.1 ∈ S := by
  obtain ⟨T,hT,h₁,h₂,ht'⟩ := q.both ht.toTraffic hz hf hs hS
  obtain ⟨i,j,g,D,hD,hd,hg,hb,hm⟩ := select_motion q ht.toTraffic h₁ h₂ ht'
  have he : fiber i D g = D := filter_eq_self.mpr (fun z hz => (hd z hz).1)
  have hs' := fiber_first (hD.trans h₁) i g
  have hi := source_inj (hD.trans h₁) i g
  rw [he] at hi hs'
  have hh := ht.pair_count hg hb hs' ((card_image_iff.mpr hi).symm ▸ hm)
  rw [image_image] at hh
  obtain ⟨A,ha,hj,hA⟩ := exists_subset_injOn_image_eq_of_surjOn
    (f:=bothLabels (Z^100)⁻¹ ∘ Prod.fst) (D : Set Comparison)
    (D.image (bothLabels (Z^100)⁻¹ ∘ Prod.fst)) (fun _ h => by simpa using h)
  rw [← hA,card_image_iff.mpr hj] at hh
  exact ⟨i,j,g,A,⟨fun _ h => h₁ (hD (ha h)),fun _ h => (hd _ (ha h)).1,
    fun _ h => (hd _ (ha h)).2,hg,hh,hj⟩,
    fun _ h => (mem_comparisons.mp (hT (hD (ha h)))).1⟩

end Erdos89.Spatial

end
