module

public import Erdos89.Advance

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

variable {u v : ℝ} {k l : ℕ} {live : Finset ℝ}

def Windows (m : ℕ) (N Z u H M : ℝ) :=
  Window m N Z u H M ∧ ∀ w, u ≤ w → w^100 ≤ M → Window m N Z w H M

/-- The constants controlling the sizes of the lists are independent of the interval. -/
lemma windows_exponent (m : ℕ) (hm : 2 ≤ m) :
    ∃ a : ℕ, 1024 ≤ a ∧ ∀ Z N H M : ℝ,
      2048 ≤ Z → (m:ℝ)*2 ≤ Z/1024 → (2:ℝ)^m ≤ Z/1024 →
      (2:ℝ)*5^m ≤ Z → ((2:ℝ)*5^m)^m ≤ Z → (10:ℝ)^(2*(2*m)) ≤ Z →
      (Z^a)^100 ≤ M → M ≤ N → M*Z^202 ≤ H → Windows m N Z (Z^a) H M := by
  obtain ⟨e,he⟩ := adequate_exponent (2*m)
  let a := 1024*(e+1)
  have ha : 1024 ≤ a := by unfold a; omega
  refine ⟨a,ha,?_⟩
  intro Z N H M hz hd hparts hr hpow hf hl hs hH
  have hz' : 1 ≤ Z := by linarith
  have hv := le_self_pow₀ hz' (by decide : (1024:ℕ) ≠ 0)
  have hw (w : ℝ) (hw : Z^a ≤ w) (hb : w^100 ≤ M) : Window m N Z w H M := by
    have h1 := (one_le_pow₀ hz').trans hw
    refine ⟨hm,hz,(pow_le_pow_right₀ hz' ha).trans hw,hb,hs,hH,hd,hparts,hr,hpow,
      he _ _ (by linarith) ?_ (hf.trans hv) (by positivity) ?_⟩
    · push_cast; linarith
    · rw [← pow_mul]
      exact (pow_le_pow_right₀ hz' (by unfold a; omega)).trans
        (hw.trans (le_self_pow₀ h1 (by decide)))
  exact ⟨hw _ le_rfl hl,hw⟩

structure History (E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (I : Finset ι) (m : ℕ) (M Z w : ℝ) (live : Finset ℝ) : Prop where
  prefix_cap : Prefix E axes ps I (min (w^100) M) Z
  active : ∀ v ∈ live, 1 ≤ v ∧ Passed E axes ps (block I ps v M) m M Z
  pending : ∀ i ∈ I, (∀ v ∈ live, i ∉ block I ps v M) → min (w^100) M ≤ (prime (ps i):ℝ)

lemma History.next (h : History E axes ps I m M Z w live) (a : Window m P.card Z w H M)
    (ha : A ⊆ E) (hp : Prefix A axes ps I (min (w^200) M) Z)
    (hb : Passed A axes ps (block I ps w M) m M Z) :
    History A axes ps I m M Z (w^2) (insert w live) := by
  have he : (w^2)^100 = w^200 := by rw [← pow_mul]
  refine ⟨by rwa [he],?_,?_⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact ⟨a.w1,hb⟩
    · exact ⟨(h.active v hv).1,(h.active v hv).2.sub ha⟩
  · intro i hi hh
    have hl := h.pending i hi (fun v hv => hh _ (mem_insert_of_mem hv))
    rw [min_eq_left a.large] at hl
    rw [he]
    by_contra! ht
    exact hh _ (mem_insert_self _ _) (mem_filter.mpr ⟨hi,hl,
      (lt_min_iff.mp ht).1.le,(lt_min_iff.mp ht).2.le⟩)
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

variable {u v : ℝ} {k l : ℕ} {live : Finset ℝ}

structure Piece where
  sideA : Finset ℂ
  rest : Finset ℂ
  mark : ℝ
  used : Finset ℝ

def Piece.meets (j : Piece) (x y : ℂ) := x ∈ j.sideA ∧ y ∈ j.rest

structure SectionOK (U : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (I : Finset ι) (m k : ℕ) (M Z H : ℝ) (j : Piece) : Prop where
  sub : j.rest ⊆ U
  side : j.sideA ⊆ j.rest
  count : j.used.card ≤ k
  done : History j.rest axes ps I m M Z j.mark j.used
  loss : j.mark^100 < M → Window m P.card Z j.mark H M ∧
    ∀ {C o G}, Board P U C Z j.mark H o G →
      ∑ g ∈ G, num o j.sideA j.sideA g ^ 2 ≤ 4 * Local.scale P C/Z

structure Sections (U E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (I : Finset ι) (m k : ℕ) (M Z H : ℝ) (S : Finset Piece) : Prop where
  valid : ∀ j ∈ S, SectionOK U axes ps I m k M Z H j
  cover : ∀ x ∈ E, ∀ y ∈ E, ∃ j ∈ S, j.meets x y ∨ j.meets y x

lemma Sections.cons {S : Finset Piece} (h : Sections U A axes ps I m k M Z H S)
    (he : E ⊆ U) (hr : Reduced P U E A Z w H) (a : Window m P.card Z w H M)
    (hk : live.card ≤ k) (hd : History E axes ps I m M Z w live) :
    Sections U E axes ps I m k M Z H (insert ⟨E \ A,E,w,live⟩ S) := by
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact ⟨he,sdiff_subset,hk,hd,fun _ => ⟨a,fun v => hr.saving he v⟩⟩
    exact h.valid _ hj
  · intro x hx y hy
    by_cases h₁ : x ∈ A
    · by_cases h₂ : y ∈ A
      · obtain ⟨j,hj,hh⟩ := h.cover x h₁ y h₂
        exact ⟨j,mem_insert_of_mem hj,hh⟩
      exact ⟨_,mem_insert_self _ _,.inr ⟨mem_sdiff.mpr ⟨hy,h₂⟩,hx⟩⟩
    exact ⟨_,mem_insert_self _ _,.inl ⟨mem_sdiff.mpr ⟨hx,h₁⟩,hy⟩⟩

lemma Sections.finish (he : E ⊆ U) (hw : M ≤ w^100)
    (hk : live.card ≤ k) (hd : History E axes ps I m M Z w live) :
    Sections U E axes ps I m k M Z H {⟨E,E,w,live⟩} := by
  constructor
  · intro j hj
    obtain rfl := mem_singleton.mp hj
    exact ⟨he,Subset.refl _,hk,hd,fun h => (hw.not_gt h).elim⟩
  · exact fun _ hx _ hy => ⟨_,mem_singleton_self _,.inl ⟨hx,hy⟩⟩

def Complete (E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (I : Finset ι) (m k : ℕ) (M Z : ℝ) :=
  Prefix E axes ps I M Z ∧ ∃ live : Finset ℝ, live.card ≤ k ∧
    (∀ v ∈ live, 1 ≤ v ∧ Passed E axes ps (block I ps v M) m M Z) ∧
    ∀ i ∈ I, (prime (ps i):ℝ) < M → ∃ v ∈ live, i ∈ block I ps v M

lemma History.finish (h : History E axes ps I m M Z w live)
    (hw : M ≤ w^100) (hk : live.card ≤ k) : Complete E axes ps I m k M Z := by
  refine ⟨by simpa only [min_eq_right hw] using h.prefix_cap,live,hk,h.active,?_⟩
  intro i hi hp
  by_contra! h'
  have hl := h.pending _ hi h'
  rw [min_eq_right hw] at hl
  exact hp.not_ge hl
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

variable {u v : ℝ} {k l : ℕ} {live : Finset ℝ}

theorem run_windows (a : Windows m P.card Z u H M) (hu : U ⊆ P)
    (hi : Integral U axes ps I) (he : E ⊆ U) (hd : History E axes ps I m M Z w live)
    (hw : u ≤ w) (hk : live.card+l ≤ k) (hl : M ≤ (w^100)^(2^l)) :
    ∃ S B, S.card ≤ l+1 ∧ Sections U E axes ps I m k M Z H S ∧
      B ⊆ E ∧ Complete B axes ps I m k M Z ∧
      ∀ v : ℝ, 0 ≤ v → M ≤ v^100 → Reduced P U E B Z v H := by
  induction l generalizing E live w with
  | zero =>
    simp only [pow_zero,pow_one] at hl
    rw [Nat.add_zero] at hk
    exact ⟨_,E,by simp,Sections.finish he hl hk hd,Subset.refl _,
      hd.finish hl hk,fun _ _ _ => .refl⟩
  | succ l ih =>
    have hk' : live.card ≤ k := by omega
    by_cases hf : M ≤ w^100
    · exact ⟨_,E,by simp,Sections.finish he hf hk' hd,Subset.refl _,
        hd.finish hf hk',fun _ _ _ => .refl⟩
    have W := a.2 w hw (le_of_not_ge hf)
    have hp := hd.prefix_cap
    rw [min_eq_left W.large] at hp
    obtain ⟨A,hr,hp',hpass⟩ := advance W hu he hi hp
    have hl' : M ≤ ((w^2)^100)^(2^l) := by
      rw [← pow_mul,← pow_mul]
      rw [← pow_mul,pow_succ] at hl
      convert hl using 2
      ring
    have hi' : (insert w live).card+l ≤ k := by
      have := card_insert_le w live; omega
    obtain ⟨S,B,hS,hsec,hbe,hfin,hred⟩ := ih (hr.1.trans he)
      (hd.next W hr.1 hp' hpass) (hw.trans (le_self_pow₀ W.w1 (by decide))) hi' hl'
    refine ⟨_,B,(card_insert_le _ S).trans (Nat.add_le_add_right hS 1),
      hsec.cons he hr W hk' hd,hbe.trans hr.1,hfin,?_⟩
    intro v hv hc
    have hv' : w ≤ v := (pow_le_pow_iff_left₀ W.wp.le hv (by decide : 100 ≠ 0)).mp
      (W.large.trans hc)
    exact (hr.raise W.far hv').trans (hred v hv hc)

theorem large_classes {J₀ : ℝ} (a : Windows m P.card Z u H M)
    (h : Normalized P U I ps axes J₀) (hs : u^100 ≤ J₀)
    (hp : ∀ i ∈ I, u^100 ≤ (prime (ps i):ℝ)) (hk : M ≤ (u^100)^(2^k)) :
    ∃ S B, S.card ≤ k+1 ∧ Sections U U axes ps I m k M Z H S ∧
      B ⊆ U ∧ Complete B axes ps I m k M Z ∧
      ∀ v : ℝ, 0 ≤ v → M ≤ v^100 → Reduced P U U B Z v H := by
  have hh : History U axes ps I m M Z u ∅ := by
    refine ⟨?_,by simp,fun i hi _ => (min_le_left ..).trans (hp i hi)⟩
    rw [min_eq_left a.1.large]
    exact start_prefix h (Subset.refl _) a.1.z1 (pow_nonneg a.1.wp.le _) hs
  exact run_windows a h.sub h.bounded (Subset.refl _) hh le_rfl (by simp) hk

lemma normalize_sub {J₀ : ℝ} (h : Normalized P U I ps axes J₀) (he : E ⊆ U)
    (hj : 0 ≤ J₀) : Normalized P E I ps axes J₀ := by
  refine ⟨he.trans h.sub,fun _ hi => he.trans (h.bounded _ hi),?_⟩
  intro i hi b t
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hj) (h.diffuse i hi b t)
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ he))
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

lemma num_false (P : Finset ℂ) (g : Motion) : num false P P g = Motion.mass P g := rfl

lemma pop_sq (P : Finset ℂ) (g : Motion) : pop (P ×ˢ P) g = num false P P g := by
  rw [num_pop]
  have ht : twist false = id := rfl
  rw [ht,image_id]

lemma square_upper {T : Finset Comparison} (h : Local.Good P H T)
    (hs : ∀ z ∈ T, z.1 ∈ A ×ˢ A) (ht : ∀ z ∈ T, z.2 ∈ A ×ˢ A) :
    (T.card:ℝ) ≤ ∑ g ∈ T.image ofPair, num false A A g ^ 2 := by
  have h' (z) (hz : z ∈ T) := mem_product.mp (hs z hz)
  have h'' (z) (hz : z ∈ T) := mem_product.mp (ht z hz)
  simpa only [pop_sq,sq] using motion_fibers h.all (fun z hz => mem_image_of_mem ofPair hz)
    (fun _ => A ×ˢ A) (fun _ => A ×ˢ A)
    (fun z hz => mem_product.mpr ⟨(h' z hz).1,(h'' z hz).1⟩)
    (fun z hz => mem_product.mpr ⟨(h' z hz).2,(h'' z hz).2⟩)

lemma end_charge (a : Local.Regular P C H) (hz : 0 < Z) (hH : Z ≤ H)
    (hg : ∀ g ∈ G, Middle P H g) :
    H * ∑ g ∈ G, Motion.mass P g ≤ 8 * Local.scale P C / Z := by
  have hh := hz.trans_le hH
  have hc := a.pos
  have hl := log_scale (n:=P.card) (by exact_mod_cast a.nonempty)
  have hp := a.sparse.middle_first hc a.size hg
  rw [le_div_iff₀ hz]
  calc
    _ ≤ (∑ g ∈ G, Motion.mass P g) * H ^ 2 := by
      rw [mul_comm H,mul_assoc,sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH hh.le)
        (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    _ ≤ _ := hp.trans (by
      unfold Local.scale
      nlinarith [mul_le_mul_of_nonneg_right hl
        (show 0 ≤ C*(P.card:ℝ)^3 by positivity)])

lemma Reduced.cost (h : Reduced P U U A Z w H) (a : Local.Regular P C H)
    (hc : 1 ≤ C) (hu : U ⊆ P)
    (hz : 1024 ≤ Z) (hw : Z^1024 ≤ w) (hn : w^80 ≤ P.card)
    (hs : w^40 ≤ H) (hg : ∀ g ∈ G, Middle P H g) :
    ∑ g ∈ G, num false (U \ A) (U \ A) g ^ 2 ≤ 12 * Local.scale P C / Z := by
  have hz' : 1 ≤ Z := by linarith
  have hw' := (one_le_pow₀ hz').trans hw
  have hh := (le_self_pow₀ hz' (by decide : 1024 ≠ 0)).trans
    (hw.trans ((le_self_pow₀ hw' (by decide)).trans hs))
  let q := fun g => H ≤ num false U U g
  have hpc (g) : num false U U g ≤ Motion.mass P g := num_mono hu hu _ _
  have hmid : Board P U C Z w H false (G.filter q) := by
    refine ⟨a.sparse,hc,hz,hw,hn,hs,hu,fun g h => (hg _ (mem_filter.mp h).1).1,
      fun _ h => (mem_filter.mp h).2,?_⟩
    exact fun g h => (hpc g).trans ((hg _ (mem_filter.mp h).1).2.2.trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (hs.trans (le_self_pow₀ (hz'.trans hh) (by decide)))))
  have hs' := h.saving (Subset.refl _) hmid
  have h₀ : 0 < Z := by linarith
  have he := end_charge a h₀ hh hg
  rw [sum_filter] at hs'
  rw [mul_sum] at he
  refine le_trans ?_ ((add_le_add hs' he).trans_eq (by ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  split
  · exact le_add_of_nonneg_right (mul_nonneg (h₀.trans_le hh).le (Nat.cast_nonneg _))
  · rename_i h'
    have hle := num_mono (sdiff_subset (t:=A) (s:=U)) (sdiff_subset (t:=A) (s:=U)) false g
    rw [zero_add,sq]
    exact mul_le_mul (hle.trans (le_of_not_ge h')) (hle.trans (hpc g))
      (num_nn ..) (h₀.trans_le hh).le
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

lemma Reduced.few (h : Reduced P U U A Z w H) (a : Local.Regular P C H)
    (hc : 1 ≤ C) (hu : U ⊆ P)
    (hz : 1024 ≤ Z) (hw : Z^1024 ≤ w) (hn : w^80 ≤ P.card)
    (hs : w^40 ≤ H) (hR : 0 ≤ R)
    (hl : Local.RectLaw P H 1 (R^2) (12*Local.scale P C/Z)) :
    ((U \ A).card:ℝ)*R < P.card := by
  by_contra! hh
  have hb := (sdiff_subset (s:=U) (t:=A)).trans hu
  have ha : (P.card:ℝ)^2 ≤ R^2 * ((#((U \ A) ×ˢ (U \ A))):ℝ) := by
    rw [card_product,Nat.cast_mul,← sq,← mul_pow,mul_comm R]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hh _
  obtain ⟨T,ht,h1,h2,ht'⟩ := hl _ (product_subset_product hb hb) (Local.Tiled.rect _ _) ha
  exact ht'.not_ge ((square_upper ht.direct h1 h2).trans
    (h.cost a hc hu hz hw hn hs ht.direct.mid_image))

theorem box_classes {J₀ : ℝ} {k : ℕ} (a : Windows m P.card Z t H M)
    (h : Normalized P U I ps axes J₀) (hs : t^100 ≤ J₀)
    (hp : ∀ i ∈ I, t^100 ≤ (prime (ps i):ℝ)) (hk : M ≤ (t^100)^(2^k))
    (hc : 1 ≤ C) (hR : 0 ≤ R) (reg : Local.Regular P C H)
    (hl : Local.RectLaw P H 1 (R^2) (12*Local.scale P C/Z)) :
    ∃ B ⊆ U, ((U \ B).card:ℝ)*R < P.card ∧ Complete B axes ps I m k M Z := by
  obtain ⟨_,B,_,_,hb,hcomp,hred⟩ := large_classes a h hs hp hk
  let v := M^((1:ℝ)/100)
  have hm := a.1.mp
  have he : v^100 = M := by
    unfold v
    rw [← rpow_mul_natCast hm.le]
    norm_num
  have hv : 0 < v := by unfold v; positivity
  have ht : t ≤ v := (pow_le_pow_iff_left₀ a.1.wp.le hv.le (by decide : 100 ≠ 0)).mp
    (a.1.large.trans_eq he.symm)
  have hv' := a.2 v ht he.le
  exact ⟨B,hb,(hred v hv.le he.ge).few reg hc h.sub (by linarith [hv'.base])
    hv'.far hv'.room ((pow_le_pow_right₀ hv'.w1 (by decide)).trans hv'.start) hR hl,hcomp⟩
end Erdos89.Classes

end
