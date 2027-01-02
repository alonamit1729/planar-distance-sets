module

public import Erdos89.ListPatterns

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
set_option linter.unusedSectionVars false

variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}

/-- Greedy selection in order of increasing size of the level parameter.
The chosen sets are disjoint, and every set meets an earlier chosen set. -/
lemma greedy {α β : Type*} (f : α → ℤ) (B : α → Finset β) (I : Finset α) :
    ∃ O ⊆ I, (O : Set α).PairwiseDisjoint B ∧
      ∀ i ∈ I, ∃ j ∈ O, f j ≤ f i ∧ ¬ Disjoint (B i) (B j) ∨ i ∈ O ∧ j = i := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    obtain rfl|hne := eq_empty_or_nonempty I
    · exact ⟨∅,Subset.refl _,by simp,by simp⟩
    obtain ⟨i,hi,hmin⟩ := exists_min_image I f hne
    let J := I.filter fun j => j ≠ i ∧ Disjoint (B j) (B i)
    have hs : J ⊂ I := ⟨filter_subset ..,fun h => (mem_filter.mp (h hi)).2.1 rfl⟩
    obtain ⟨O,ho,hd,he⟩ := ih J hs
    refine ⟨insert i O,insert_subset hi (ho.trans hs.1),?_,?_⟩
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl|hx'
      · rcases mem_insert.mp hy with rfl|hy
        · exact (hxy rfl).elim
        · exact (mem_filter.mp (ho hy)).2.2.symm
      rcases mem_insert.mp hy with rfl|hy
      · exact (mem_filter.mp (ho hx')).2.2
      exact hd hx' hy hxy
    intro z hz
    by_cases h : z = i
    · subst z
      exact ⟨i,mem_insert_self ..,Or.inr ⟨mem_insert_self ..,rfl⟩⟩
    by_cases hg : Disjoint (B z) (B i)
    · obtain ⟨j,hj,hj'⟩ := he z (mem_filter.mpr ⟨hz,h,hg⟩)
      exact ⟨j,mem_insert_of_mem hj,hj'.imp_right fun h' => ⟨mem_insert_of_mem h'.1,h'.2⟩⟩
    exact ⟨i,mem_insert_self ..,Or.inl ⟨hmin _ hz,hg⟩⟩

structure Gauge (P : Finset ℂ) where
  level : Segment → ℤ
  drift : Motion → ℤ
  symm : ∀ x y, level (x,y) = level (y,x)
  triangle : ∀ x ∈ P, ∀ y ∈ P, ∀ a ∈ P, x ≠ y → x ≠ a → y ≠ a →
    level (x,y) ≤ max (level (x,a)) (level (y,a)) + 2
  shift : ∀ z ∈ all P, level z.1 + drift (ofPair z) - 2 ≤ level z.2 ∧
    level z.2 ≤ level z.1 + drift (ofPair z) + 2

namespace Gauge
variable (q : Gauge P)

def Near (x y : ℂ) (r : ℤ) := x = y ∨ q.level (x,y) ≤ r

def ball (s : Segment) := P.filter fun x => q.Near s.1 x (q.level s)

lemma Near.inc {q : Gauge P} (h : q.Near x y r) (hr : r ≤ j) : q.Near x y j :=
  h.imp_right fun h => h.trans hr

lemma Near.symm {q : Gauge P} (h : q.Near x y r) : q.Near y x r :=
  h.imp Eq.symm fun h => (q.symm y x).le.trans h

lemma join (hx : x ∈ P) (hy : y ∈ P) (ha : a ∈ P)
    (h₁ : q.Near x a j) (h₂ : q.Near y a j) : q.Near x y (j+2) := by
  by_cases he : x = y
  · exact Or.inl he
  by_cases hf : x = a
  · subst a
    exact h₂.symm.inc (by omega)
  by_cases hg : y = a
  · subst a
    exact h₁.inc (by omega)
  have h := q.triangle x hx y hy a ha he hf hg
  have he' := max_le (h₁.resolve_left hf) (h₂.resolve_left hg)
  exact Or.inr (by omega)

def Good (a : ℂ) (s : Segment) :=
  q.level s - 2 ≤ q.level (s.1,a) ∧ q.level (s.1,a) ≤ q.level s + 4

def Seen (U : Finset ℂ) (s : Segment) :=
  ∃ a ∈ U, q.Good a s ∨ q.Good a s.swap

lemma seen_near (hs : s ∈ P.offDiag) (ha : a ∈ U) (ha' : a ∈ P)
    (h : q.Near s.1 a (q.level s+2)) : q.Seen U s := by
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hs
  have h' : q.Near s.2 a (q.level s+2+2) :=
    q.join hy ha' hx (Near.symm (Or.inr (by change q.level s ≤ _; omega) : q.Near s.1 s.2 (q.level s+2))) h.symm
  have he : q.level s.swap = q.level s := q.symm _ _
  refine ⟨a,ha,?_⟩
  by_cases h₁ : s.1 = a
  · subst a
    right
    unfold Good
    rw [he]
    have := q.symm s.2 s.1
    change q.level s - 2 ≤ q.level (s.2,s.1) ∧ q.level (s.2,s.1) ≤ _
    exact ⟨by simpa only [Prod.swap] using (show q.level s - 2 ≤ q.level s.swap by omega),
      by change q.level s.swap ≤ _;omega⟩
  by_cases h₂ : s.2 = a
  · subst a
    left
    change q.level s - 2 ≤ q.level s ∧ q.level s ≤ q.level s + 4
    omega
  have ht : q.level s ≤ max (q.level (s.1,a)) (q.level (s.2,a)) + 2 :=
    q.triangle _ hx _ hy _ ha' hne h₁ h₂
  have he₁ := h.resolve_left h₁
  have he₂ := h'.resolve_left h₂
  unfold Good
  rw [he]
  simp only [Prod.fst_swap]
  omega

end Gauge
end Erdos89.Levels

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
set_option linter.unusedSectionVars false

variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}

namespace Gauge
variable {q : Gauge P}

structure Net (q : Gauge P) (U : Finset ℂ) (M : ℝ) : Prop where
  size : (U.card:ℝ) ≤ M
  cover : ∀ s ∈ P.offDiag, P.card/M ≤ (q.ball s).card → q.Seen U s

lemma net (q : Gauge P) (hm : 0 < M) (hp : 0 < (P.card:ℝ)) :
    ∃ U, Net q U M := by
  let S := P.offDiag.filter fun s => P.card/M ≤ (q.ball s).card
  obtain ⟨E,he,hd,hg⟩ := greedy q.level q.ball S
  have h₁ (s) (hs : s ∈ E) := (mem_filter.mp (he hs)).1
  have h₂ : (E.biUnion q.ball) ⊆ P := by
    intro a ha
    obtain ⟨s,hs,h⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp h).1
  have h₃ : (E.card:ℝ)*(P.card/M) ≤ P.card := by
    rw [← nsmul_eq_mul,← sum_const]
    apply (sum_le_sum (g:=fun s => ((q.ball s).card:ℝ))
      (fun s hs => (mem_filter.mp (he hs)).2)).trans
    rw [← Nat.cast_sum,← card_biUnion hd]
    exact Nat.cast_le.mpr (card_le_card h₂)
  refine ⟨E.image Prod.fst,?_,?_⟩
  · apply (Nat.cast_le.mpr card_image_le).trans
    apply le_of_mul_le_mul_right _ (show 0 < (P.card:ℝ)/M by positivity)
    exact h₃.trans_eq (by field_simp)
  intro s hs hh
  obtain ⟨p,hp',he'⟩ := hg s (mem_filter.mpr ⟨hs,hh⟩)
  have hx := (mem_offDiag.mp hs).1
  have ha := (mem_offDiag.mp (h₁ _ hp')).1
  apply q.seen_near hs (mem_image_of_mem _ hp') ha
  rcases he' with ⟨hl,hc⟩|⟨_,rfl⟩
  · obtain ⟨a,h₁,h₂⟩ := not_disjoint_iff.mp hc
    obtain ⟨ha',ha''⟩ := mem_filter.mp h₁
    exact q.join hx ha ha' ha'' (Near.inc (mem_filter.mp h₂).2 hl)
  exact Or.inl rfl

lemma Net.missed (h : Net q U M) (hm : 0 < M)
    (hd : D ⊆ P.offDiag) (hx : ∀ s ∈ D, ¬q.Seen U s) :
    (D.card:ℝ) ≤ (P.card:ℝ)^2/M := by
  rw [sq,mul_div_assoc]
  apply Spatial.count_by (f:=Prod.fst) (I:=P)
    (fun s hs => (mem_offDiag.mp (hd hs)).1) le_rfl (by positivity)
  intro B hb hf
  obtain rfl|hne := eq_empty_or_nonempty B
  · rw [card_empty,Nat.cast_zero]; positivity
  obtain ⟨s,hs,hmax⟩ := exists_max_image B q.level hne
  have hh : ((q.ball s).card:ℝ) ≤ P.card/M :=
    le_of_not_ge fun h' => hx _ (hb hs) (h.cover _ (hd (hb hs)) h')
  apply le_trans _ hh
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.snd
  · intro p hp
    refine mem_filter.mpr ⟨(mem_offDiag.mp (hd (hb hp))).2.1,Or.inr ?_⟩
    rw [hf _ hs _ hp]
    exact hmax p hp
  exact fun _ hx _ hy he => Prod.ext (hf _ hx _ hy) he

def shell (q : Gauge P) (a : ℂ) (x : ℂ) := q.level (x,a)

def Light (q : Gauge P) (U : Finset ℂ) (Z : ℝ) (s : Segment) :=
  ∃ a ∈ U, q.Good a s ∧ ¬weighty P (q.shell a) (Z^8) s.1

lemma Seen.swap (h : q.Seen U s) : q.Seen U s.swap := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a,ha,he.symm⟩

def band : Finset ℤ := Icc (-4) 4

lemma band_size : (band.card:ℝ) = 9 := by rw [show band.card = 9 by decide]; norm_num

def regular (q : Gauge P) (U : Finset ℂ) (Z : ℝ) :=
  (U.biUnion fun a => occupied P (q.shell a) (Z^8)) + band

lemma regular_mem (h : q.Seen U s) (hl : ¬q.Light U Z s) (hl' : ¬q.Light U Z s.swap)
    (hs : s ∈ P.offDiag) : q.level s ∈ q.regular U Z := by
  have he (s : Segment) (hs : s.1 ∈ P) (h : ¬q.Light U Z s)
      (a : ℂ) (ha : a ∈ U) (hg : q.Good a s) : q.level s ∈ q.regular U Z := by
    have hw : weighty P (q.shell a) (Z^8) s.1 :=
      Classical.byContradiction fun h' => h ⟨a,ha,hg,h'⟩
    have ho : q.shell a s.1 ∈ occupied P (q.shell a) (Z^8) :=
      mem_filter.mpr ⟨mem_image_of_mem _ hs,hw⟩
    apply Finset.mem_add.mpr
    refine ⟨_,mem_biUnion.mpr ⟨a,ha,ho⟩,q.level s-q.shell a s.1,?_,by abel⟩
    apply mem_Icc.mpr
    unfold shell
    unfold Good at hg
    omega
  obtain ⟨a,ha,hg|hg⟩ := h
  · exact he s (mem_offDiag.mp hs).1 hl a ha hg
  · rw [show q.level s = q.level s.swap from q.symm _ _]
    exact he s.swap (mem_offDiag.mp hs).2.1 hl' a ha hg

lemma Net.regular_size (h : Net q U M) (hp : 0 < P.card) (Z : ℝ) :
    ((q.regular U Z).card:ℝ) ≤ M*Z^8*9 := by
  unfold regular
  apply (Nat.cast_le.mpr (Finset.card_add_le ..)).trans
  rw [Nat.cast_mul,band_size]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (fun a _ => occupied_card hp (q.shell a) (by positivity : 0 ≤ Z^8))).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h.size (by positivity)

end Gauge
end Erdos89.Levels

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
set_option linter.unusedSectionVars false

variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}

namespace Gauge
variable {q : Gauge P}

lemma light_pair (r : Regular P C H) (h : Local.Good P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H) (f f' : ℂ → ℤ)
    (hl : ∀ z ∈ A, ¬weighty P f (Z^8) z.1.1)
    (he : ∀ z ∈ A, ∀ w ∈ A, ofPair z = ofPair w →
      f' z.2.1 - f z.1.1 = f' w.2.1 - f w.1.1) :
    (A.card:ℝ) ≤ Local.scale P C/Z := by
  let W := P.filter fun x => ¬weighty P f (Z^8) x
  have hs (z) (hz : z ∈ A) : left z ∈ W ×ˢ P := mem_product.mpr
    ⟨mem_filter.mpr ⟨(h.sides.inside z hz).1,hl z hz⟩,(h.sides.inside z hz).2⟩
  apply one_mark r h (product_subset_product (filter_subset ..) (Subset.refl _)) hs
    (fun s => f' s.2 - f s.1) he hz hh
  intro i
  have hz' : 0 < Z := by linarith
  rw [← le_div_iff₀ (by positivity : 0 < Z^8),sq,mul_div_assoc]
  apply Spatial.count_by (f:=Prod.snd) (I:=P)
    (fun _ hx => (mem_product.mp (mem_filter.mp hx).1).2) le_rfl (by positivity)
  intro B hb hf
  obtain rfl|⟨s,hs⟩ := eq_empty_or_nonempty B
  · rw [card_empty,Nat.cast_zero]; positivity
  have hx := (mem_filter.mp (mem_product.mp (mem_filter.mp (hb hs)).1).1).2
  apply le_trans _ ((le_div_iff₀ (by positivity)).mpr (le_of_not_ge hx))
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · intro y hy
    obtain ⟨hy',he'⟩ := mem_filter.mp (hb hy)
    refine mem_filter.mpr ⟨(mem_filter.mp (mem_product.mp hy').1).1,?_⟩
    have hh := he'.trans (mem_filter.mp (hb hs)).2.symm
    dsimp only at hh
    rw [hf y hy s hs] at hh
    exact sub_right_inj.mp hh
  exact fun _ ha _ hb' he => Prod.ext he (hf _ ha _ hb')

def error (q : Gauge P) (x y : ℂ) (z : Comparison) :=
  q.shell y z.2.1 - q.shell x z.1.1 - q.drift (ofPair z)

def errors : Finset ℤ := Icc (-10) 10

lemma error_mem (hz : z ∈ all P) (hx : q.Good x z.1) (hy : q.Good y z.2) :
    q.error x y z ∈ errors := by
  apply mem_Icc.mpr
  have hh := q.shift _ hz
  unfold Good at *
  unfold error shell
  omega

lemma one_net (r : Regular P C H) (h : Local.Good P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hn : q.Net U M) (hs : ∀ z ∈ A, q.Light U Z z.1 ∧ ∃ a ∈ U, q.Good a z.2) :
    (A.card:ℝ) ≤ M^2*21*(Local.scale P C/Z) := by
  let J := (U ×ˢ U) ×ˢ errors
  have hc : (J.card:ℝ) ≤ M^2*21 := by
    simp only [J,card_product,Nat.cast_mul,show errors.card = 21 by decide,Nat.cast_ofNat]
    rw [← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn.size _) (by norm_num)
  have hu := scale_nn P r.pos
  have hz' : 0 < Z := by linarith
  apply (Classes.by_options (D:=A) (I:=J) (X:=Local.scale P C/Z)
    (fun z i => ¬weighty P (q.shell i.1.1) (Z^8) z.1.1 ∧
      q.error i.1.1 i.1.2 z = i.2) ?_ ?_).trans
  · exact mul_le_mul_of_nonneg_right hc (by positivity)
  · intro z hz
    obtain ⟨⟨x,hx,h₁,h₂⟩,y,hy,h₃⟩ := hs z hz
    exact ⟨((x,y),_),mem_product.mpr
      ⟨mem_product.mpr ⟨hx,hy⟩,error_mem (h.all hz) h₁ h₃⟩,h₂,rfl⟩
  intro i _ B hb h'
  apply light_pair r (h.mono hb) hz hh (q.shell i.1.1) (q.shell i.1.2) (fun z hz => (h' z hz).1)
  intro z hz w hw he
  have hm := (h' z hz).2.trans (h' w hw).2.symm
  unfold error at hm
  rw [he] at hm
  exact sub_left_inj.mp hm

lemma net_cost (r : Regular P C H) (h : Both P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hn : q.Net U M) (hs : ∀ z ∈ A, q.Light U Z z.1 ∧ q.Seen U z.2) :
    (A.card:ℝ) ≤ 2*(M^2*21*(Local.scale P C/Z)) := by
  let p (s : Segment) := ∃ a ∈ U, q.Good a s
  have he (z) (hz : z ∈ A) : p z.2 ∨ p (opposite z).2 := by
    obtain ⟨a,ha,hg|hg⟩ := (hs z hz).2
    · exact Or.inl ⟨a,ha,hg⟩
    · exact Or.inr ⟨a,ha,hg⟩
  rw [two_mul]
  apply Classes.card_or _ _ he
  · exact fun B hb ht => one_net r (h.direct.mono hb) hz hh hn
      (fun z hz => ⟨(hs _ (hb hz)).1,ht z hz⟩)
  intro B hb ht
  rw [← card_image_of_injective _ opposite_injective]
  apply one_net r (h.mono hb).other hz hh hn
  intro z hz
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  exact ⟨(hs z (hb hz')).1,ht z hz'⟩

end Gauge
end Erdos89.Levels

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
set_option linter.unusedSectionVars false

variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}

variable {q : ι → Gauge P} {U₀ : ι → Finset ℂ}

def price (P : Finset ℂ) (C H B M Z : ℝ) :=
  128*C*P.card^3*Real.log H + B*(2*(M^2*21*(Local.scale P C/Z)))

def loss (P : Finset ℂ) (C H B M Z : ℝ) :=
  B*((P.card:ℝ)^2/M) + 2*√(distinctDistances P * price P C H B M Z)

def Shown (q : ι → Gauge P) (U₀ : ι → Finset ℂ) (I : Finset ι) (s : Segment) :=
  ∀ i ∈ I, (q i).Seen (U₀ i) s

def Defect (q : ι → Gauge P) (U₀ : ι → Finset ℂ) (I : Finset ι) (Z : ℝ) (s : Segment) :=
  Shown q U₀ I s ∧ ∃ i ∈ I, (q i).Light (U₀ i) Z s

lemma Shown.swap (h : Shown q U₀ I s) : Shown q U₀ I s.swap :=
  fun i hi => (h i hi).swap

lemma not_shown (hn : ∀ i ∈ I, (q i).Net (U₀ i) M)
    (hi : (I.card:ℝ) ≤ B) (hm : 0 < M)
    (hd : D ⊆ P.offDiag) (h : ∀ s ∈ D, ¬Shown q U₀ I s) :
    (D.card:ℝ) ≤ B*((P.card:ℝ)^2/M) := by
  apply (Classes.by_options (D:=D) (I:=I) (X:=(P.card:ℝ)^2/M)
    (fun s i => ¬(q i).Seen (U₀ i) s) ?_ ?_).trans
  · exact mul_le_mul_of_nonneg_right hi (by positivity)
  · intro s hs
    exact Classical.byContradiction fun he => h _ hs fun i hi =>
      Classical.byContradiction fun he' => he ⟨i,hi,he'⟩
  exact fun i h B hb => (hn i h).missed hm (hb.trans hd)

lemma defect_energy (a : Regular P C H) (hn : ∀ i ∈ I, (q i).Net (U₀ i) M)
    (hi : (I.card:ℝ) ≤ B) (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hd : D ⊆ P.offDiag) (h : ∀ s ∈ D, Defect q U₀ I Z s) :
    ((comparisons D lengthOf).card:ℝ) ≤ price P C H B M Z := by
  obtain ⟨F,hf,he⟩ := end_cost (P:=P) a.sparse a.pos a.size
  let E := comparisons D lengthOf
  have hs : E ⊆ all P := comparisons_mono hd lengthOf
  have hA : Both P H (E \ F) := by
    have hc (z) (hz : z ∈ E \ F) := he _ (hs (mem_sdiff.mp hz).1) (mem_sdiff.mp hz).2
    refine ⟨⟨sdiff_subset.trans hs,fun z hz => (hc _ hz).1⟩,?_,?_⟩
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact opposite_mem (hs (mem_sdiff.mp hw).1)
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact (hc _ hw).2
  have h₁ : ((E \ F).card:ℝ) ≤ B*(2*(M^2*21*(Local.scale P C/Z))) := by
    have := scale_nn P a.pos
    have hz' : 0 < Z := by linarith
    apply (Classes.by_options (D:=E \ F) (I:=I) (X:=2*(M^2*21*(Local.scale P C/Z)))
      (fun z i => (q i).Light (U₀ i) Z z.1) ?_ ?_).trans
    · exact mul_le_mul_of_nonneg_right hi (by positivity)
    · exact fun z hz => (h _ (mem_comparisons.mp (mem_sdiff.mp hz).1).1).2
    intro i hi A ha ht
    apply Gauge.net_cost a (hA.mono ha) hz hh (hn _ hi)
    exact fun z hz => ⟨ht z hz,(h _ (mem_comparisons.mp (mem_sdiff.mp (ha hz)).1).2.1).1 i hi⟩
  have h₂ := (Nat.cast_le (α:=ℝ)).mpr (card_le_card_sdiff_add_card (s:=E) (t:=F))
  rw [Nat.cast_add] at h₂
  exact h₂.trans ((add_le_add h₁ hf).trans_eq (add_comm ..))

lemma defect_count (a : Regular P C H) (hn : ∀ i ∈ I, (q i).Net (U₀ i) M)
    (hi : (I.card:ℝ) ≤ B) (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hd : D ⊆ P.offDiag) (h : ∀ s ∈ D, Defect q U₀ I Z s) :
    (D.card:ℝ) ≤ √(distinctDistances P * price P C H B M Z) := by
  have he : D.card^2 ≤ distinctDistances P * (comparisons D lengthOf).card :=
    comparisons_cs (B:=distanceSet P) (fun s hs => mem_image_of_mem _ (hd hs))
  apply Real.le_sqrt_of_sq_le
  apply le_trans _ (mul_le_mul_of_nonneg_left (defect_energy a hn hi hz hh hd h)
    (Nat.cast_nonneg _))
  exact_mod_cast he

lemma exclusions (a : Regular P C H) (hn : ∀ i ∈ I, (q i).Net (U₀ i) M)
    (hi : (I.card:ℝ) ≤ B) (hm : 0 < M) (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hd : D ⊆ P.offDiag)
    (h : ∀ s ∈ D, ¬∀ i ∈ I, (q i).level s ∈ (q i).regular (U₀ i) Z) :
    (D.card:ℝ) ≤ loss P C H B M Z := by
  unfold loss
  rw [two_mul]
  apply Classes.card_or (fun s => ¬Shown q U₀ I s) (Shown q U₀ I) (fun s _ => or_comm.mp (Classical.em _))
  · exact fun _ he => not_shown hn hi hm (he.trans hd)
  intro E he hf
  have ho (s) (hs : s ∈ E) : Defect q U₀ I Z s ∨ Defect q U₀ I Z s.swap := by
    have hh := hf s hs
    by_contra! hc
    apply h s (he hs)
    intro i hi
    exact Gauge.regular_mem (hh _ hi) (fun h' => hc.1 ⟨hh,i,hi,h'⟩)
      (fun h' => hc.2 ⟨hh.swap,i,hi,h'⟩) (hd (he hs))
  apply Classes.card_or _ _ ho
  · exact fun _ hs => defect_count a hn hi hz hh (hs.trans (he.trans hd))
  intro S hS h'
  rw [← card_image_of_injective _ Prod.swap_injective]
  apply defect_count a hn hi hz hh
  · intro s hs
    obtain ⟨s,hs',rfl⟩ := mem_image.mp hs
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp (hd (he (hS hs')))
    exact mem_offDiag.mpr ⟨hy,hx,hne.symm⟩
  intro s hs
  obtain ⟨s,hs',rfl⟩ := mem_image.mp hs
  exact h' _ hs'

theorem levels (a : Regular P C H) (q : ι → Gauge P)
    (hi : (I.card:ℝ) ≤ B) (hm : 0 < M) (hz : 1024 ≤ Z) (hh : Z^4 ≤ H) :
    ∃ D ⊆ P.offDiag, ((P.offDiag \ D).card:ℝ) ≤ loss P C H B M Z ∧
      ∀ i ∈ I, ((D.image (q i).level).card:ℝ) ≤ M*Z^8*9 := by
  choose U hU using fun i => (q i).net hm (by exact_mod_cast a.nonempty)
  let D := P.offDiag.filter fun s => ∀ i ∈ I, (q i).level s ∈ (q i).regular (U i) Z
  refine ⟨D,filter_subset ..,?_,?_⟩
  · apply exclusions a (fun i _ => hU i) hi hm hz hh sdiff_subset
    exact fun _ hs h => (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,h⟩)
  intro i hi
  have hs : D.image (q i).level ⊆ (q i).regular (U i) Z :=
    image_subset_iff.mpr fun s hs => (mem_filter.mp hs).2 i hi
  exact (Nat.cast_le.mpr (card_le_card hs)).trans ((hU i).regular_size a.nonempty Z)
end Erdos89.Levels

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
set_option linter.unusedSectionVars false

variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}

lemma reverse_delta (X : Axis P F b) (x y : ℂ) :
    X.delta (x,y) = -X.delta (y,x) := by simp [Axis.delta]

lemma three_delta (X : Axis P F b) (x y a : ℂ) :
    X.delta (x,y) = X.delta (x,a) - X.delta (y,a) := by
  simp [Axis.delta]

lemma direct (X : Axis P F b) (hz : z ∈ all P) :
    X.delta z.2 = X.coeff X (ofPair z)*X.delta z.1 := X.moved (o:=false) X hz

lemma coeff_ne (X : Axis P F b) (hz : z ∈ all P) :
    X.coeff X (ofPair z) ≠ 0 := X.slope_ne (o:=false) X hz

def finiteLevel (X : Axis P F b) (p : Place F.K) (s : Segment) :=
  WithZero.log (val p (X.delta s))

lemma val_ne (X : Axis P F b) (p : Place F.K) (hs : s ∈ P.offDiag) :
    val p (X.delta s) ≠ 0 := (val p).ne_zero_iff.mpr (X.delta_ne hs)

def finite (X : Axis P F b) (p : Place F.K) : Gauge P where
  level := finiteLevel X p
  drift g := WithZero.log (val p (X.coeff X g))
  symm x y := by unfold finiteLevel; rw [reverse_delta,Valuation.map_neg]
  triangle x hx y hy a ha hxy hxa hya := by
    have hx₀ := val_ne X p (s:=(x,a)) (mem_offDiag.mpr ⟨hx,ha,hxa⟩)
    have hy₀ := val_ne X p (s:=(y,a)) (mem_offDiag.mpr ⟨hy,ha,hya⟩)
    have hs := val_ne X p (s:=(x,y)) (mem_offDiag.mpr ⟨hx,hy,hxy⟩)
    unfold finiteLevel
    rcases le_total (val p (X.delta (x,a))) (val p (X.delta (y,a))) with h|h
    · have he : val p (X.delta (x,y)) ≤ val p (X.delta (y,a)) := by
        rw [three_delta X x y a]; exact (val p).map_sub_le h le_rfl
      have := (WithZero.log_le_log hs hy₀).mpr he
      omega
    · have he : val p (X.delta (x,y)) ≤ val p (X.delta (x,a)) := by
        rw [three_delta X x y a]; exact (val p).map_sub_le le_rfl h
      have := (WithZero.log_le_log hs hx₀).mpr he
      omega
  shift z hz := by
    have hc := (val p).ne_zero_iff.mpr (coeff_ne X hz)
    have hs := val_ne X p (mem_comparisons.mp hz).1
    unfold finiteLevel
    rw [direct X hz,map_mul,WithZero.log_mul hc hs]
    omega

abbrev Emb (F : StableField) := F.K →+* ℂ

def archLevel (X : Axis P F b) (σ : Emb F) (s : Segment) :=
  ⌊Real.log ‖σ (X.delta s)‖⌋

lemma arch_pos (X : Axis P F b) (σ : Emb F) (hs : s ∈ P.offDiag) :
    0 < ‖σ (X.delta s)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr (X.delta_ne hs))

lemma floor_mul (hu : 0 < u) (hv : 0 < v) :
    ⌊log u⌋ + ⌊log v⌋ - 2 ≤ ⌊log (v*u)⌋ ∧ ⌊log (v*u)⌋ ≤ ⌊log u⌋ + ⌊log v⌋ + 2 := by
  rw [log_mul hv.ne' hu.ne']
  have h₁ : ((⌊log u⌋ + ⌊log v⌋ - 2 : ℤ) : ℝ) ≤ ⌊log v + log u⌋ := by
    push_cast
    linarith [Int.floor_le (log u),Int.floor_le (log v),Int.lt_floor_add_one (log v + log u)]
  have h₂ : (⌊log v + log u⌋ : ℝ) ≤ ((⌊log u⌋ + ⌊log v⌋ + 2 : ℤ) : ℝ) := by
    push_cast
    linarith [Int.lt_floor_add_one (log u),Int.lt_floor_add_one (log v),Int.floor_le (log v + log u)]
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

lemma floor_twice (hu : 0 < u) (hv : 0 < v) (h : u ≤ 2*v) :
    ⌊log u⌋ ≤ ⌊log v⌋ + 2 := by
  have he := log_le_log hu h
  rw [log_mul (by norm_num) hv.ne'] at he
  have ht : (⌊log u⌋ : ℝ) ≤ ((⌊log v⌋+2 : ℤ) : ℝ) := by
    push_cast
    linarith [Int.floor_le (log u),Int.lt_floor_add_one (log v),log_two_lt_d9]
  exact_mod_cast ht

def arch (X : Axis P F b) (σ : Emb F) : Gauge P where
  level := archLevel X σ
  drift g := ⌊Real.log ‖σ (X.coeff X g)‖⌋
  symm x y := by unfold archLevel; rw [reverse_delta,map_neg,norm_neg]
  triangle x hx y hy a ha hxy hxa hya := by
    have hx₀ := arch_pos X σ (s:=(x,a)) (mem_offDiag.mpr ⟨hx,ha,hxa⟩)
    have hy₀ := arch_pos X σ (s:=(y,a)) (mem_offDiag.mpr ⟨hy,ha,hya⟩)
    have hs := arch_pos X σ (s:=(x,y)) (mem_offDiag.mpr ⟨hx,hy,hxy⟩)
    have ht : ‖σ (X.delta (x,y))‖ ≤ ‖σ (X.delta (x,a))‖ + ‖σ (X.delta (y,a))‖ := by
      rw [three_delta X x y a,map_sub]; exact norm_sub_le ..
    unfold archLevel
    rcases le_total ‖σ (X.delta (x,a))‖ ‖σ (X.delta (y,a))‖ with h|h
    · have := floor_twice hs hy₀ (by linarith)
      omega
    · have := floor_twice hs hx₀ (by linarith)
      omega
  shift z hz := by
    have hc := norm_pos_iff.mpr ((map_ne_zero σ).mpr (coeff_ne X hz))
    have hs := arch_pos X σ (mem_comparisons.mp hz).1
    unfold archLevel
    rw [direct X hz,map_mul,norm_mul]
    exact floor_mul hs hc
end Erdos89.Levels

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
set_option linter.unusedSectionVars false

variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}

def archVector (X : Axis P F b) (s : Segment) (σ : Emb F) := archLevel X σ s

structure Lists (X : Axis P F b) (ps : ι → Place F.K) (I : Finset ι)
    (D : Finset Segment) (B : ℝ) : Prop where
  off : D ⊆ P.offDiag
  finite : ∀ i ∈ I, ((D.image fun s => val (ps i) (X.delta s)).card:ℝ) ≤ B
  arch : ((D.image (archVector X)).card:ℝ) ≤ B^(Module.finrank ℚ F.K)

variable {ps : ι → Place F.K}

lemma Lists.sub (h : Lists X ps I D B) (hs : E ⊆ D) : Lists X ps I E B :=
  ⟨hs.trans h.off,fun _ hi =>
    (Nat.cast_le.mpr (card_le_card (image_subset_image hs))).trans (h.finite _ hi),
    (Nat.cast_le.mpr (card_le_card (image_subset_image hs))).trans h.arch⟩

theorem simultaneous (r : Regular P C H) (X : Axis P F b) (ps : ι → Place F.K)
    (hi : (I.card:ℝ) + Module.finrank ℚ F.K ≤ B) (hm : 0 < M) (hz : 1024 ≤ Z)
    (hh : Z^4 ≤ H) :
    ∃ D, Lists X ps I D (M*Z^8*9) ∧ ((P.offDiag \ D).card:ℝ) ≤ loss P C H B M Z := by
  let J := I.disjSum (univ : Finset (Emb F))
  let q : ι ⊕ Emb F → Gauge P := Sum.elim (fun i => finite X (ps i)) (arch X)
  have hj : (J.card:ℝ) ≤ B := by
    unfold J
    rw [card_disjSum,card_univ,Nat.cast_add]
    simpa only [Emb,NumberField.Embeddings.card] using hi
  obtain ⟨D,hd,he,hb⟩ := levels r q hj hm hz hh
  refine ⟨D,⟨hd,?_,?_⟩,he⟩
  · intro i hi
    have hc := hb _ (inl_mem_disjSum.mpr hi)
    refine le_trans (Nat.cast_le.mpr (Classes.image_refine
      (f:=(q (Sum.inl i)).level) ?_)) hc
    intro s hs z hz' he
    change finiteLevel X (ps i) s = finiteLevel X (ps i) z at he
    exact (WithZero.exp_log (val_ne X (ps i) (hd hs))).symm.trans
      ((congrArg WithZero.exp he).trans (WithZero.exp_log (val_ne X (ps i) (hd hz'))))
  · have ha (σ : Emb F) (_ : σ ∈ univ) :
        ((D.image fun s => archVector X s σ).card:ℝ) ≤ M*Z^8*9 :=
      hb _ (inr_mem_disjSum.mpr (mem_univ σ))
    have hc := Small.tuple_bound (f:=archVector X) (by positivity) ha
    rw [card_univ,show Fintype.card (Emb F) = _ from NumberField.Embeddings.card F.K ℂ] at hc
    exact (Nat.cast_le.mpr (Classes.image_refine
      (f:=fun s => fun i : (univ : Finset (Emb F)) => archVector X s i)
      (fun _ _ _ _ hh => funext fun σ => congrFun hh ⟨σ, mem_univ _⟩))).trans hc

lemma embedding_ratio (X : Axis P F b) (hs : s ∈ P.offDiag) (hp : p ∈ P.offDiag)
    (he : archVector X s = archVector X p) (σ : Emb F) :
    ‖σ (X.delta s / X.delta p)‖ ≤ Real.exp 1 := by
  have he' : ⌊log ‖σ (X.delta s)‖⌋ = ⌊log ‖σ (X.delta p)‖⌋ := congrFun he σ
  have hh := Int.lt_floor_add_one (log ‖σ (X.delta s)‖)
  rw [he'] at hh
  have ha := arch_pos X σ hs
  have hb := arch_pos X σ hp
  rw [map_div₀,norm_div]
  apply le_of_lt
  rw [← log_lt_iff_lt_exp (by positivity),log_div ha.ne' hb.ne']
  linarith [Int.floor_le (log ‖σ (X.delta p)‖)]
end Erdos89.Levels

end
