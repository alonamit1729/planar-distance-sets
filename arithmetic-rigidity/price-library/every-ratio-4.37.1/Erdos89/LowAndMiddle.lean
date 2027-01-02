module

public import Erdos89.MotionMean

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

def flipX (i : Bool) (a : Segment) : Segment := (twist i a.1,a.2)
theorem flip_inj (i : Bool) : Function.Injective (flipX i) :=
  Function.LeftInverse.injective (g:=flipX i) (fun a => by simp [flipX])

def mass (i : Bool) (P : Finset ℂ) (g : Motion) : ℝ := Spin.freq i P g

theorem mass_nn (i : Bool) (P : Finset ℂ) (g : Motion) : 0 ≤ mass i P g :=
  Nat.cast_nonneg _

theorem mass_ub (i : Bool) (P : Finset ℂ) (g : Motion) : mass i P g ≤ P.card :=
  Nat.cast_le.mpr (card_filter_le ..)

theorem mass_ge (i : Bool) (hz : z ∈ All P) : 2 ≤ mass i P (move i z) :=
  by unfold mass; exact_mod_cast freq_two i hz

theorem cluster_pop {E : Finset Segment} (he : E ⊆ P ×ˢ P)
    (h : ∀ x ∈ dom i P g, (x,send i g x) ∈ E) :
    pop (E.image (flipX i)) g = mass i P g := by
  unfold pop mass Spin.freq
  congr 1
  apply card_bij' (fun a _ => twist i a.1)
    (fun x _ => (twist i x,send i g x))
  · intro a ha
    obtain ⟨ha,he'⟩ := mem_matchesOf.mp ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    have hm := mem_product.mp (he hp)
    simp only [flipX,twist_twice]
    have e : send i g p.1 = p.2 := he'
    exact mem_filter.mpr ⟨hm.1,e.symm ▸ hm.2⟩
  · intro x hx
    exact mem_matchesOf.mpr ⟨mem_image_of_mem (flipX i) (h x hx),rfl⟩
  · intro a ha
    simp only [twist_twice,send,(mem_matchesOf.mp ha).2]
  · exact fun x _ => twist_twice i x

theorem pool_sub (i : Bool) (h : E ⊆ P) :
    E.image (twist i) ⊆ pool i P := (image_mono _ h).trans subset_union_right

theorem cluster_sub {T : Finset Segment} (i : Bool) (he : T ⊆ P ×ˢ P) :
    T.image (flipX i) ⊆ pool i P ×ˢ pool i P := by
  intro a ha
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨hx,hy⟩ := mem_product.mp (he hp)
  exact mem_product.mpr ⟨pool_sub i Subset.rfl (mem_image_of_mem _ hx),mem_union_left _ hy⟩

theorem fiber_first (ha : A ⊆ All P) (i : Bool) (g : Motion) :
    (fiber i A g).image Prod.fst ⊆ dom i P g ×ˢ dom i P g := by
  intro p hp
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
  obtain ⟨hz',rfl⟩ := mem_fiber.mp hz
  exact mem_product.mpr ⟨fst_mem i (ha hz'),snd_mem i (ha hz')⟩

theorem compare_sum (ha : A ⊆ All P) (i : Bool) :
    (A.card:ℝ) ≤ ∑ g ∈ A.image (move i), mass i P g ^2 := by
  rw [card_eq_sum_card_fiberwise (s:=A) (t:=A.image (move i)) (f:=move i)
    (fun _ hz => mem_image_of_mem _ hz),Nat.cast_sum]
  refine sum_le_sum fun g hg => ?_
  have hh := card_le_card (fiber_first ha i g)
  rw [card_image_iff.mpr (source_inj ha i g),card_product,← sq] at hh
  unfold mass Spin.freq
  rw [← Nat.cast_pow]
  exact Nat.cast_le.mpr hh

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

abbrev Link := Label × Label
def piece (P : Finset ℂ) (v : ℝ) (a : Label) := P.filter fun x => label v x = a
def people (P : Finset ℂ) (v : ℝ) (a : Label) : ℝ := (piece P v a).card
def zone (P : Finset ℂ) (v : ℝ) (p : Link) := piece P v p.1 ×ˢ piece P v p.2
def mark (i : Bool) (v : ℝ) (g : Motion) (x : ℂ) := (label v x,label v (send i g x))
def links (i : Bool) (P : Finset ℂ) (v : ℝ) (g : Motion) :=
  (dom i P g).image (mark i v g)
def attend (i : Bool) (P : Finset ℂ) (v : ℝ) (g : Motion) (p : Link) : ℝ :=
  ((dom i P g).filter fun x => mark i v g x = p).card
def load (i : Bool) (P : Finset ℂ) (v : ℝ) (g : Motion) (p : Link) :=
  charge ((piece P v p.1).image (twist i)) (piece P v p.2) g
def tax (i : Bool) (P : Finset ℂ) (v : ℝ) (g : Motion) :=
  ∑ p ∈ links i P v g, load i P v g p

variable {a : Label} {l : Link}
theorem people_nn (P : Finset ℂ) (v : ℝ) (a : Label) : 0 ≤ people P v a := Nat.cast_nonneg _
theorem people_pos (ha : a ∈ labels P v) : 0 < people P v a := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)

theorem people_sum (P : Finset ℂ) (v : ℝ) :
    ∑ a ∈ labels P v, people P v a = (P.card:ℝ) := by
  unfold people piece labels
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem _ hx)]

theorem attend_sum (i : Bool) (P : Finset ℂ) (v : ℝ) (g : Motion) :
    ∑ p ∈ links i P v g, attend i P v g p = mass i P g := by
  unfold attend links mass Spin.freq
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem _ hx)]

theorem link_mem (hl : l ∈ links i P v g) :
    l ∈ labels P v ×ˢ labels P v := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb⟩

theorem attend_nn (i : Bool) (P : Finset ℂ) (v : ℝ) (g : Motion) (l : Link) :
    0 ≤ attend i P v g l := Nat.cast_nonneg _

theorem attend_eq (i : Bool) (P : Finset ℂ) (v : ℝ) (g : Motion) (l : Link) :
    attend i P v g l =
    pop (((piece P v l.1).image (twist i)) ×ˢ piece P v l.2) g := by
  unfold attend pop
  congr 1
  apply card_bij' (fun x _ => (twist i x,send i g x)) (fun p _ => twist i p.1)
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_matchesOf.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem _ (mem_filter.mpr ⟨ha,congrArg Prod.fst he⟩),
        mem_filter.mpr ⟨hb,congrArg Prod.snd he⟩⟩,rfl⟩
  · intro p hp
    obtain ⟨hp,he⟩ := mem_matchesOf.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨x,hx,he'⟩ := mem_image.mp ha
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := mem_filter.mp hb
    have hh : send i g x = p.2 := by rw [send,he',he]
    rw [← he',twist_twice]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hh.symm ▸ hy⟩,Prod.ext h₁ ?_⟩
    exact (congrArg (label v) hh).trans h₂
  · exact fun x _ => twist_twice i x
  · intro p hp
    simp [send,(mem_matchesOf.mp hp).2]

theorem load_nn (i : Bool) (P : Finset ℂ) (v : ℝ) (g : Motion) (l : Link) :
    0 ≤ load i P v g l := charge_nonneg ..

theorem load_mul (hl : l ∈ links i P v g) (he : 2 ≤ attend i P v g l) :
    attend i P v g l ^2 =
    load i P v g l * √(people P v l.1*people P v l.2) := by
  have h₁ := people_pos (mem_product.mp (link_mem hl)).1
  have h₂ := people_pos (mem_product.mp (link_mem hl)).2
  have h₃ : 0 < √(people P v l.1*people P v l.2) := by positivity
  unfold load charge
  rw [← attend_eq,if_pos he,card_image_of_injective _ (twist_iso i).injective]
  exact (div_mul_cancel₀ _ h₃.ne').symm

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

theorem tax_nn (i : Bool) (P : Finset ℂ) (v : ℝ) (g : Motion) :
    0 ≤ tax i P v g := sum_nonneg fun _ _ => load_nn ..

theorem tax_sum (hC : SparseCount C) (hc : 0 ≤ C)
    (hn : P.card ≤ n) (hu : ∀ g ∈ G, ‖g.u‖ = 1) (i : Bool) (v : ℝ) :
    ∑ g ∈ G, tax i P v g ≤ 64*C*L n*n^2 := by
  let T := labels P v ×ˢ labels P v
  apply le_trans (b:=∑ g ∈ G, ∑ p ∈ T, load i P v g p) (sum_le_sum fun _ _ =>
    sum_le_sum_of_subset_of_nonneg (fun _ h => link_mem h) (fun _ _ _ => load_nn ..))
  have hl : L (pool i P).card ≤ 2*L n := by
    apply (large_log ((pool_size i P).trans (Nat.mul_le_mul_left 2 hn))).trans
    by_cases hn' : n = 0
    · simp [hn',L]
    have ht : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn'
    unfold L
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
    have hs := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2*n by linarith)
    linarith
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ T, 32*C*(2*L n)*(people P v p.1*people P v p.2) := by
      refine sum_le_sum fun p _ => ?_
      have hh := hC.charge_le (P:=pool i P) hc
        (pool_sub i (show piece P v p.1 ⊆ P from filter_subset ..))
        (show piece P v p.2 ⊆ pool i P from (filter_subset ..).trans subset_union_left) hu
      rw [card_image_of_injective _ (twist_iso i).injective] at hh
      apply hh.trans
      unfold people
      gcongr
    _ = 64*C*L n*P.card^2 := by
      unfold T
      rw [← mul_sum,sum_product]
      simp only [← mul_sum,people_sum,← sum_mul]
      ring
    _ ≤ _ := by have := log_scale_nonneg n; gcongr

def gross (P : Finset ℂ) (v : ℝ) (T : Finset Link) :=
  ∑ l ∈ T, √(people P v l.1*people P v l.2)

theorem gross_nn (P : Finset ℂ) (v : ℝ) (T : Finset Link) : 0 ≤ gross P v T :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem attend_bound {T : Finset Link} (ht : T ⊆ links i P v g) :
    ∑ l ∈ T, attend i P v g l ≤ 2*T.card + √(tax i P v g*gross P v T) := by
  let b (l : Link) := √(people P v l.1*people P v l.2)
  let a (l : Link) := load i P v g l
  have hb (l) : 0 ≤ b l := sqrt_nonneg _
  have ha (l) : 0 ≤ a l := load_nn ..
  have hh (l) (hl : l ∈ T) : attend i P v g l ≤ 2 + √(a l)*√(b l) := by
    rcases le_total (attend i P v g l) 2 with h | h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    rw [← Real.sqrt_mul (ha l),← show attend i P v g l ^2 = a l*b l from load_mul (ht hl) h,
      Real.sqrt_sq (attend_nn ..)]
    linarith
  apply (sum_le_sum hh).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (T.card:ℝ)]
  apply add_le_add le_rfl
  have h₁ : ∑ l ∈ T, a l ≤ tax i P v g :=
    sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => load_nn ..)
  have hc := sum_mul_sq_le_sq_mul_sq T (fun l => √(a l)) (fun l => √(b l))
  simp only [Real.sq_sqrt (ha _),Real.sq_sqrt (hb _)] at hc
  have := tax_nn i P v g
  have := gross_nn P v T
  apply Real.le_sqrt_of_sq_le
  exact hc.trans (mul_le_mul_of_nonneg_right h₁ (gross_nn ..))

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

/-- The spatial scale is 1 / Z^100. -/
structure ScaleOK (n : ℕ) (Z F : ℝ) : Prop where
  wide : 100 ≤ F
  large : F ≤ Z
  logs : L n ≤ F
  size : Z^330 ≤ n

namespace ScaleOK
variable (sc : ScaleOK n Z F)
include sc

theorem Fpos : 0 < F := by linarith [sc.wide]
theorem largeZ : 100 ≤ Z := sc.wide.trans sc.large
theorem one : 1 ≤ Z := by linarith [sc.largeZ]
theorem pos : 0 < Z := one_pos.trans_le sc.one
theorem powbig {j k : ℕ} (h : j ≤ k) : Z^j ≤ Z^k := pow_le_pow_right₀ sc.one h
theorem powN {j : ℕ} (h : j ≤ 330) : Z^j ≤ n := (sc.powbig h).trans sc.size
theorem npos : 0 < (n:ℝ) := by simpa using lt_of_lt_of_le (zero_lt_one) (sc.powN (j:=0) (by decide))
theorem high {j : ℕ} (h : 1 ≤ j) : 100 ≤ Z^j :=
  sc.largeZ.trans (le_self_pow₀ sc.one (by omega))
theorem tiny : 0 < (Z^100)⁻¹ := inv_pos.mpr (pow_pos sc.pos _)
theorem disk : (Z^100)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ sc.one)
theorem min_mass : 2 ≤ Z^165 := by linarith [sc.high (j:=165) (by decide)]
theorem good_mass : Z^165 ≤ n/Z^96 := by
  have := sc.pos
  rw [le_div_iff₀ (by positivity),← pow_add]
  exact sc.powN (by decide)
end ScaleOK

structure Traffic (P : Finset ℂ) (n : ℕ) (Z F : ℝ) : Prop extends ScaleOK n Z F where
  unit : ∀ x ∈ P, ‖x‖ ≤ 1
  card : P.card ≤ n
  spread : Spread P (n*F) (Z^100)⁻¹ 1.75
  heavy : ∀ a ∈ labels P (Z^100)⁻¹, (n:ℝ)/Z^177 ≤ people P (Z^100)⁻¹ a

def Light (i : Bool) (P : Finset ℂ) (n : ℕ) (Z T : ℝ) (g : Motion) :=
  tax i P (Z^100)⁻¹ g ≤ T*mass i P g^2/n

def Big (i : Bool) (P : Finset ℂ) (n : ℕ) (Z T : ℝ) (g : Motion) :=
  n/Z^96 < mass i P g ∧ Light i P n Z T g

theorem zone_area (P : Finset ℂ) (v : ℝ) (l : Link) :
    ((zone P v l).card:ℝ) = people P v l.1 * people P v l.2 := by
  rw [zone,card_product,Nat.cast_mul]; rfl

theorem zones_le (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hv : 0 < v) (hg : ‖g.u‖ = 1)
    (hh : ‖h.u‖ = 1) (he : tag v g = tag v h) :
    ∑ l ∈ links i P v g, ((zone P v l).card:ℝ) ≤ (reach i P v h).card := by
  have hu : (links i P v g).biUnion (zone P v) ⊆ reach i P v h := by
    intro a ha
    obtain ⟨l,hl,ha⟩ := mem_biUnion.mp ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    obtain ⟨hy,hb⟩ := mem_product.mp ha
    obtain ⟨hy,h₁⟩ := mem_filter.mp hy
    obtain ⟨hb,h₂⟩ := mem_filter.mp hb
    exact reach_exact hv hg hh hp he hy hb h₁.symm h₂.symm
  have hd : Set.PairwiseDisjoint (links i P v g : Set Link) (zone P v) := by
    intro a _ b _ hne
    apply disjoint_left.mpr
    intro z hz hw
    have eq (l) (h : z ∈ zone P v l) : (label v z.1,label v z.2) = l :=
      Prod.ext (mem_filter.mp (mem_product.mp h).1).2 (mem_filter.mp (mem_product.mp h).2).2
    exact hne ((eq a hz).symm.trans (eq b hw))
  rw [← Nat.cast_sum,← card_biUnion hd]
  exact Nat.cast_le.mpr (card_le_card hu)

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

theorem link_volume {T m k b J : ℝ} (sc : ScaleOK n Z F)
    (hk : Z^165 ≤ k) (hJ : 0 ≤ J) (_hT : 0 ≤ T) (hb : 0 ≤ b)
    (hs : k ≤ 2*J+√(T*b)) (ht : T ≤ F*k^2/n)
    (hm : J*(n/Z^177:ℝ)^2 ≤ m) (hc : b*(n/Z^177:ℝ) ≤ m) :
    (n:ℝ)^2/Z^190 ≤ m := by
  have hz := sc.pos
  have hn := sc.npos
  have h0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  by_contra! h
  have hj : J ≤ Z^164 := by
    apply le_of_mul_le_mul_right _ (show 0 < (n/Z^177:ℝ)^2 by positivity)
    exact hm.trans (h.le.trans_eq (by field_simp))
  have hk' : 100*J ≤ k := by
    apply le_trans _ hk
    rw [show (165:ℕ)=1+164 by decide,pow_add,pow_one]
    exact mul_le_mul sc.largeZ hj hJ hz.le
  have h₁ : b ≤ n/Z^13 := by
    apply le_of_mul_le_mul_right _ (show 0 < (n/Z^177:ℝ) by positivity)
    exact hc.trans (h.le.trans_eq (by field_simp))
  have h₂ : T*b ≤ k^2/100 := by
    apply (mul_le_mul ht h₁ hb (by have := sc.Fpos; positivity)).trans
    have hf : 100*F ≤ Z^13 := by
      apply le_trans _ (sc.powbig (by decide : 2 ≤ 13))
      rw [sq]; exact mul_le_mul sc.largeZ sc.large sc.Fpos.le hz.le
    field_simp
    rwa [mul_comm]
  have hs' : √(T*b) ≤ k/2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by linarith [sq_nonneg k]⟩
  linarith

theorem Traffic.volume (ht : Traffic P n Z F) (hg : ‖g.u‖ = 1) (hh : ‖h.u‖ = 1)
    (he : tag (Z^100)⁻¹ g = tag (Z^100)⁻¹ h) (hk : Z^165 ≤ mass i P g)
    (ha : Light i P n Z F g) :
    (n:ℝ)^2/Z^190 ≤ (reach i P (Z^100)⁻¹ h).card := by
  let v := (Z^100)⁻¹
  let T := links i P v g
  have hf (l) (hl : l ∈ T) : (n/Z^177:ℝ)^2 ≤ ((zone P v l).card:ℝ) := by
    rw [zone_area,sq]
    have := ht.pos
    exact mul_le_mul (ht.heavy _ (mem_product.mp (link_mem hl)).1)
      (ht.heavy _ (mem_product.mp (link_mem hl)).2) (by positivity) (people_nn ..)
  have hd := zones_le (i:=i) ht.unit ht.tiny hg hh he
  have hs := attend_bound (i:=i) (g:=g) (v:=v) (P:=P) Subset.rfl
  rw [attend_sum] at hs
  apply link_volume ht.toScaleOK hk (Nat.cast_nonneg _) (tax_nn ..) (gross_nn ..) hs ha
  · rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum hf).trans hd
  unfold gross
  rw [sum_mul]
  apply le_trans _ hd
  refine sum_le_sum fun l hl => ?_
  rw [← zone_area]
  have hl' := Real.le_sqrt_of_sq_le (hf l hl)
  exact (mul_le_mul_of_nonneg_left hl' (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by positivity))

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

theorem ScaleOK.log_range (sc : ScaleOK n Z F) :
    1 + Real.log (n/Z^96) - Real.log (Z^165) ≤ 4*L n := by
  have hn := sc.npos
  have hz := sc.pos
  have h₁ := one_le_pow₀ (n:=96) sc.one
  have h₂ := Real.log_nonneg (one_le_pow₀ (n:=165) sc.one)
  have he := Real.log_le_log (by positivity : 0 < (n:ℝ)/Z^96) (div_le_self hn.le h₁)
  have h₃ : 1 ≤ n := Nat.cast_pos.mp hn
  linarith [log_le_L h₃,log_scale (n:=n) (by exact_mod_cast h₃)]

theorem ScaleOK.product_bound {M : ℝ} (sc : ScaleOK n Z F) (hm : (n:ℝ)^2/Z^190 ≤ M) :
    (n:ℝ)/Z^96 + 2*n/Z^165 + √M ≤ 4*(Z^95*M/n) := by
  have hn := sc.npos
  have hz := sc.pos
  have h₁ : n/Z^95 ≤ √M := by
    apply Real.le_sqrt_of_sq_le
    exact le_trans (le_of_eq (by field_simp)) hm
  have h₂ : √M ≤ Z^95*M/n := by
    rw [le_div_iff₀ hn]
    have h₃ := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp h₁)
      (Real.sqrt_nonneg M)
    rw [← mul_assoc,Real.mul_self_sqrt (le_trans (by positivity) hm)] at h₃
    rwa [mul_comm (Z^95)]
  have h₃ := div_le_div_of_nonneg_left hn.le (by positivity)
    (sc.powbig (by decide : 95 ≤ 96))
  have h₄ := div_le_div_of_nonneg_left hn.le (by positivity)
    (sc.powbig (by decide : 95 ≤ 165))
  rw [mul_div_assoc]
  linarith

def stage (i : Bool) (P : Finset ℂ) (n : ℕ) (Z F : ℝ) (g : Motion) : Prop :=
  ‖g.u‖ = 1 ∧ Z^165 ≤ mass i P g ∧ mass i P g ≤ n/Z^96 ∧ Light i P n Z F g

theorem band_bound (ht : Traffic P n Z F) (hc : SparseCount C) (hc' : 0 ≤ C)
    (hs : ∀ g ∈ G, stage i P n Z F g)
    (hh : h ∈ G) (he : ∀ g ∈ G, tag (Z^100)⁻¹ g = tag (Z^100)⁻¹ h) :
    ∑ g ∈ G, mass i P g ^ 2 ≤
      128*C*L n*Z^95/n * ((reach i P (Z^100)⁻¹ h).card:ℝ)^2 := by
  let v := (Z^100)⁻¹
  let E := reach i P v h
  let Q := E.image (flipX i)
  have hQ : Q ⊆ pool i P ×ˢ pool i P := cluster_sub i (filter_subset ..)
  have hs' (g) (hg : g ∈ G) : pop Q g = mass i P g := by
    apply cluster_pop (filter_subset ..)
    intro x hx
    have hm := mem_filter.mp hx
    exact reach_exact ht.tiny (hs g hg).1 (hs h hh).1 ht.unit (he g hg) hm.1 hm.2 rfl rfl
  have hb := (hc.band hc' hQ (fun g hg => (hs g hg).1) ht.min_mass ht.good_mass
    (fun g hg => by rw [hs' g hg]; exact ⟨(hs g hg).2.1,(hs g hg).2.2.1⟩)).1
  rw [sum_congr rfl (g:=fun g => mass i P g ^ 2) (fun g hg => by rw [hs' g hg])] at hb
  have hq : Q.card = E.card := card_image_of_injective _ (flip_inj i)
  rw [hq] at hb
  apply hb.trans
  have hl := log_scale_nonneg n
  have h₁ := hs h hh
  have hm : (n:ℝ)^2/Z^190 ≤ E.card := ht.volume h₁.1 h₁.1 rfl h₁.2.1 h₁.2.2.2
  have hp : ((pool i P).card:ℝ) ≤ 2*n := by
    exact_mod_cast (pool_size i P).trans (Nat.mul_le_mul_left 2 ht.card)
  have hz := ht.pos
  have hn := ht.npos
  have hw : 0 ≤ 1 + Real.log (n/Z^96) - Real.log (Z^165) := by
    linarith [Real.log_le_log (by positivity) ht.good_mass]
  calc
    _ ≤ 8*(C*(4*(Z^95*E.card/n))*E.card)*(4*L n) := by
      apply mul_le_mul _ ht.log_range hw (by positivity)
      have hh' := ht.product_bound hm
      gcongr
      exact le_trans (by gcongr) hh'
    _ = _ := by change _ = _ * (E.card:ℝ)^2; ring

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

theorem sum_reps {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) (w : α → ℝ) :
    ∃ B ⊆ A, Set.InjOn f B ∧
      ∑ a ∈ A, w a = ∑ b ∈ B, ∑ a ∈ A.filter (fun a => f a = f b), w a := by
  obtain ⟨B,hB,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn (f:=f) (A : Set α) (A.image f)
    (fun _ hy => by simpa using hy)
  refine ⟨B,hB,hi,?_⟩
  rw [← sum_fiberwise_of_maps_to (s:=A) (g:=f) (t:=A.image f)
    (fun _ hx => mem_image_of_mem _ hx),← he,sum_image hi]

theorem Traffic.mid_cost (ht : Traffic P n Z F) (hc : SparseCount C) (hc' : 0 ≤ C)
    (hs : ∀ g ∈ G, stage i P n Z F g) :
    ∑ g ∈ G, mass i P g^2 ≤ 1024*C*credit*n^3 := by
  obtain ⟨B,hB,hi,he⟩ := sum_reps G (tag (Z^100)⁻¹) (fun g => mass i P g ^2)
  have hb : Separated (Z^100)⁻¹ B := ⟨ht.tiny,fun g hg => (hs g (hB hg)).1,hi⟩
  have hn := ht.npos
  have hz := ht.pos
  have hf := ht.Fpos
  have hl := log_scale_nonneg n
  have cc := credit_pos
  rw [he]
  apply (sum_le_sum fun b h => band_bound ht hc hc'
    (G:=G.filter fun g => tag (Z^100)⁻¹ g = tag (Z^100)⁻¹ b)
    (i:=i) (fun _ hg => hs _ (mem_filter.mp hg).1) (mem_filter.mpr ⟨hB h,rfl⟩)
    (fun _ hg => (mem_filter.mp hg).2)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (reach_mean hb ht.unit ht.card (by linarith [ht.wide])
    ht.one ht.spread (ht.powN (by decide)) i) (by positivity)).trans
  have hw := ht.logs.trans ht.large
  calc
    _ ≤ 128*C*Z*Z^95/n * (8*Z*(credit*(n:ℝ)^4*Z^2*(Z^100)⁻¹)) := by
      have hx := ht.large
      gcongr
    _ = 1024*C*credit*n^3/Z := by field_simp; ring
    _ ≤ _ := div_le_self (by positivity) ht.one

theorem ScaleOK.expensive (ht : ScaleOK n Z F) (hc : SparseCount C) (hc' : 0 ≤ C)
    (hn : P.card ≤ n) (hu : ∀ g ∈ G, ‖g.u‖ = 1)
    (hs : ∀ g ∈ G, ¬ Light i P n Z F g) :
    ∑ g ∈ G, mass i P g^2 ≤ 64*C*n^3 := by
  have hf := ht.Fpos
  have hz := ht.npos
  have hh (g) (hg : g ∈ G) : mass i P g^2 ≤ tax i P (Z^100)⁻¹ g * n/F := by
    rw [le_div_iff₀ hf,mul_comm _ F]
    exact (div_le_iff₀ hz).mp (le_of_not_ge (hs g hg))
  apply (sum_le_sum hh).trans
  rw [← sum_div,← sum_mul]
  apply le_trans (b:=64*C*F*n^2*n/F)
  · have he := (tax_sum hc hc' hn hu i (Z^100)⁻¹).trans
      (show 64*C*L n*n^2 ≤ 64*C*F*n^2 by have := ht.logs; gcongr)
    gcongr
  exact le_of_eq (by field_simp)

theorem Traffic.eliminate (ht : Traffic P n Z F) (hc : SparseCount C) (hc' : 0 ≤ C)
    (ha : A ⊆ All P) (hs : ∀ z ∈ A, Z^165 ≤ mass i P (move i z) ∧
      ¬ Big i P n Z F (move i z)) :
    (A.card:ℝ) ≤ (1024*credit+64)*C*n^3 := by
  let G := A.image (move i)
  have hg (g) (h : g ∈ G) : ‖g.u‖ = 1 ∧ Z^165 ≤ mass i P g ∧ ¬ Big i P n Z F g := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact ⟨unit_move i (ha hz),hs z hz⟩
  apply (compare_sum ha i).trans
  rw [← sum_filter_add_sum_filter_not G (Light i P n Z F)]
  apply le_trans (b:=1024*C*credit*n^3+64*C*n^3)
  · apply add_le_add
    · apply ht.mid_cost hc hc'
      intro g h
      obtain ⟨h,h'⟩ := mem_filter.mp h
      obtain ⟨hu,hk,hb⟩ := hg g h
      exact ⟨hu,hk,le_of_not_gt (fun h₀ => hb ⟨h₀,h'⟩),h'⟩
    · exact ht.expensive hc hc' ht.card (fun g h => (hg g (mem_filter.mp h).1).1)
        (fun _ h => (mem_filter.mp h).2)
  exact le_of_eq (by ring)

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

theorem ScaleOK.low (sc : ScaleOK n Z F) (hz : F^400 ≤ Z) : LowScale (Z^165) F n where
  big := sc.wide
  wide := hz.trans (le_self_pow₀ sc.one (by decide))
  small := by rw [← pow_mul]; exact sc.size
  logs := sc.logs

theorem scale_spread (hZ : 1 ≤ Z) (hF : 1 ≤ F) (hn : P.card ≤ n)
    (h : Spread P (n*F) (Z^100)⁻¹ 1.75) : Spread P (n*F) (Z^165)⁻¹ 1.05 := by
  intro x t ht
  have hz := one_pos.trans_le hZ
  have hf := one_pos.trans_le hF
  have hp := lt_of_lt_of_le (by positivity) ht
  rcases le_total 1 t with hb|hb
  · have hc : (disk P x t).card ≤ n := (card_filter_le ..).trans hn
    exact (Nat.cast_le.mpr hc).trans
      ((le_mul_of_one_le_right (Nat.cast_nonneg _) hF).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hb (by norm_num))))
  rcases le_total (Z^100)⁻¹ t with he|he
  · exact (h x t he).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp hb (by norm_num)) (by positivity))
  have hq : disk P x t ⊆ disk P x (Z^100)⁻¹ := fun _ hy =>
    mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.trans he⟩
  apply (Nat.cast_le.mpr (card_le_card hq)).trans
  apply (spread_inv hZ hf.le h x 100 175 (by decide) (by norm_num)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (rpow_le_rpow (by positivity) ht (by norm_num : (0:ℝ) ≤ 1.05))
  rw [inv_rpow (by positivity),← rpow_natCast_mul hz.le]
  apply inv_anti₀ (by positivity)
  exact (rpow_le_rpow_of_exponent_le hZ (by norm_num : (↑(165:ℕ):ℝ)*1.05 ≤ ↑(175:ℕ))).trans_eq
    (rpow_natCast ..)

def Valid (P : Finset ℂ) (n : ℕ) (Z F : ℝ) (z : Comparison) :=
  ∃ i : Bool, Big i P n Z F (move i z)

theorem Traffic.invalid {M : ℝ} {B : ℕ} (ht : Traffic P n Z F) (hc : SparseCount C) (hc' : 0 ≤ C)
    (hz₀ : F^400 ≤ Z) (hM : LowCost M) (ha : A ⊆ All P) (hb : ∀ z ∈ A, LineCap P B z.1)
    (hs : ∀ z ∈ A, ¬ Valid P n Z F z) :
    (A.card:ℝ) ≤ (M*(B+1)*(1+log F) + 2*((1024*credit+64)*C))*n^3 := by
  let D (i : Bool) := A.filter fun z => Z^165 ≤ mass i P (move i z)
  let R := A.filter fun z => ∀ i, mass i P (move i z) < Z^165
  have hh : A ⊆ R ∪ D false ∪ D true := by
    intro z hz
    simp only [R,D,mem_union,mem_filter,hz,true_and,Bool.forall_bool]
    by_cases h : Z^165 ≤ mass false P (move false z)
    · exact Or.inl (Or.inr h)
    by_cases h' : Z^165 ≤ mass true P (move true z)
    · exact Or.inr h'
    exact Or.inl (Or.inl ⟨lt_of_not_ge h,lt_of_not_ge h'⟩)
  have hd (i : Bool) : ((D i).card:ℝ) ≤ (1024*credit+64)*C*n^3 :=
    ht.eliminate hc hc' ((filter_subset ..).trans ha) (fun z hz =>
      ⟨(mem_filter.mp hz).2,fun he => hs z (mem_filter.mp hz).1 ⟨i,he⟩⟩)
  have hs' := scale_spread ht.one (by linarith [ht.wide]) ht.card ht.spread
  have hr : (R.card:ℝ) ≤ M*(B+1)*(1+log F)*n^3 := by
    apply hM (ht.low hz₀) ht.card ht.unit hs' ((filter_subset ..).trans ha)
      (fun z hz => hb z (mem_filter.mp hz).1)
    intro z hz i
    exact ((mem_filter.mp hz).2 i).le.trans (le_mul_of_one_le_right
      (pow_nonneg ht.pos.le _) (one_le_pow₀ (by linarith [ht.wide])))
  have hl := (card_le_card hh).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))
  have hh' := Nat.cast_le (α:=ℝ) |>.mpr hl
  push_cast at hh'
  linarith only [hh',hd false,hd true,hr]

end Erdos89.Spatial

end
