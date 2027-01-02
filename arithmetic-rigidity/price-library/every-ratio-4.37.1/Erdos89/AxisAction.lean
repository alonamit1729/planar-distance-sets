module

public import Erdos89.LayerChart

@[expose] public section

/-!
# Conjugation on differences of rows

The normalization and translation of a coordinate can vary with the
embedding. We only ask that conjugation take a row on the old indices
to another such row. The two rows need agree only on differences.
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

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}


def diff (a : ι → Coordinate P) (f : ι → ℂ) (x y : ℂ) := along a f x - along a f y

theorem diff_add (x y : ℂ) : diff a (f+b) x y = diff a f x y + diff a b x y := by
  simp only [diff,along_add]
  abel

theorem diff_sub (x y : ℂ) : diff a (f-b) x y = diff a f x y - diff a b x y := by
  simp only [diff,along_sub]
  abel

theorem diff_smul (x y : ℂ) : diff a (α • f) x y = α * diff a f x y := by
  simp only [diff,along_smul,mul_sub]

theorem diff_single (l : ι) (x y : ℂ) :
    diff a (Pi.single l α) x y = α * ((a l).val x - (a l).val y) := by
  simp only [diff,along,single_dotProduct,mul_sub]

def Conjugate (a : ι → Coordinate P) (f b : ι → ℂ) : Prop :=
  ∀ x y, conj (diff a f x y) = diff a b x y

def Reflects (a : ι → Coordinate P) (J : Finset ι) : Prop :=
  ∀ f ∈ rows J, ∃ b ∈ rows J, Conjugate a f b

def Pair (a : ι → Coordinate P) (l k : ι) : Prop :=
  ∃ e : ℂ, e ≠ 0 ∧ ∀ x y,
    conj ((a l).val x - (a l).val y) = e * ((a k).val x - (a k).val y)

omit [Fintype ι] in
theorem Pair.symm (hp : Pair a l k) : Pair a k l := by
  obtain ⟨e,he,hd⟩ := hp
  have ne := (map_ne_zero (starRingEnd ℂ)).mpr he
  refine ⟨(conj e)⁻¹,inv_ne_zero ne,fun x y => ?_⟩
  apply mul_left_cancel₀ ne
  rw [mul_inv_cancel_left₀ ne,← map_mul,← hd,Complex.conj_conj]

theorem Conjugate.flip (h : Conjugate a f b) : Conjugate a b f := fun x y => by
  rw [← h,Complex.conj_conj]

theorem Conjugate.add (h : Conjugate a f b) (h' : Conjugate a r s) :
    Conjugate a (f+r) (b+s) := fun x y => by
  rw [diff_add,diff_add,map_add,h,h']

theorem Conjugate.sub (h : Conjugate a f b) (h' : Conjugate a r s) :
    Conjugate a (f-r) (b-s) := fun x y => by
  rw [diff_sub,diff_sub,map_sub,h,h']

theorem Conjugate.scale (h : Conjugate a f b) (c : ℂ) :
    Conjugate a (c • f) (conj c • b) := fun x y => by
  rw [diff_smul,diff_smul,map_mul,h]

theorem Conjugate.width (h : Conjugate a f b) (S : Finset ℂ) : osc a S b = osc a S f := by
  have hv {u v} (ht : Conjugate a u v) : osc a S v ≤ osc a S u := by
    apply osc_le (osc_nonneg ..)
    intro x hx y hy
    change ‖diff a v x y‖ ≤ _
    rw [← ht,Complex.norm_conj]
    exact le_osc a u hx hy
  exact le_antisymm (hv h) (hv h.flip)

def avg (f b : ι → ℂ) := (2:ℂ)⁻¹ • (f+b)

theorem Conjugate.real (h : Conjugate a f b) : RealRow a (avg f b) := by
  intro x y
  change conj (diff a (avg f b) x y) = diff a (avg f b) x y
  unfold avg
  rw [diff_smul,diff_add,map_mul,map_add,h,h.flip,map_inv₀,map_ofNat,add_comm]

theorem osc_add (a : ι → Coordinate P) (S : Finset ℂ) (f b : ι → ℂ) :
    osc a S (f+b) ≤ osc a S f + osc a S b := by
  simp only [osc,map_add]
  exact norm_add_le .. 

theorem Conjugate.avg_le (h : Conjugate a f b) (S : Finset ℂ) :
    osc a S (avg f b) ≤ osc a S f := by
  rw [avg,osc_smul,norm_inv,Complex.norm_ofNat]
  have hh := osc_add a S f b
  rw [h.width S] at hh
  linarith

omit [Fintype ι] in
theorem single_mem {l : ι} (h : l ∈ J) (α : ℂ) : Pi.single l α ∈ rows J := by
  intro i hi
  exact Pi.single_eq_of_ne (show i ≠ l from fun e => hi (e.symm ▸ h)) _

theorem Pair.single (hp : Pair a l k) (c : ℂ) : ∃ e, Conjugate a (Pi.single l c) (Pi.single k e) := by
  obtain ⟨e,_,hd⟩ := hp
  refine ⟨conj c * e,fun x y => ?_⟩
  rw [diff_single,diff_single,map_mul,hd,mul_assoc]

theorem reflects_of_pairs (hp : ∀ l ∈ J, ∃ k ∈ J, Pair a l k) : Reflects a J := by
  intro f hf
  have hv : ∀ l ∈ J, ∃ s ∈ rows J, Conjugate a (Pi.single l (f l)) s := by
    intro l hl
    obtain ⟨k,hk,hp⟩ := hp l hl
    obtain ⟨c,hc⟩ := hp.single (f l)
    exact ⟨_,single_mem hk c,hc⟩
  choose! s hs hc using hv
  have he : f = ∑ l ∈ J, Pi.single l (f l) := by
    ext1 k
    simp [Finset.sum_apply,Pi.single_apply]
    exact hf _
  refine ⟨∑ l ∈ J, s l,(rows _).sum_mem hs,?_⟩
  conv => lhs; rw [he]
  suffices ∀ I ⊆ J, Conjugate a (∑ l ∈ I, Pi.single l (f l)) (∑ l ∈ I, s l) from
    this _ Subset.rfl
  intro I hi
  induction I using Finset.induction_on with
  | empty => intro x y; simp [diff,along]
  | @insert l I hl ih =>
    rw [sum_insert hl,sum_insert hl]
    exact (hc l (hi (mem_insert_self ..))).add (ih ((subset_insert ..).trans hi))

theorem Reflects.extend (h : Reflects a J) (hp : Pair a l k) (hf : f ∈ rows (insert l J)) :
    ∃ b ∈ rows (insert k J), Conjugate a f b := by
  have hr : f - Pi.single l (f l) ∈ rows J :=
    rows_reduce ((rows _).sub_mem hf (single_mem (mem_insert_self ..) _)) (by simp)
  obtain ⟨s,hs,hs'⟩ := h _ hr
  obtain ⟨c,hc⟩ := hp.single (f l)
  exact ⟨_,(rows _).add_mem (rows_mono (subset_insert ..) hs)
    (single_mem (mem_insert_self ..) c),by simpa only [sub_add_cancel] using hs'.add hc⟩

end Layers
end Erdos89.Scale

end

/-!
# Minimizing width over a conjugation-invariant subspace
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

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}


open scoped Pointwise

variable {V : Submodule ℂ (ι → ℂ)}

def Optimal (a : ι → Coordinate P) (S : Finset ℂ) (V : Submodule ℂ (ι → ℂ))
    (f : ι → ℂ) : Prop :=
  ∀ (c : ℂ) (b : ι → ℂ), b - c • f ∈ V → ‖c‖ * osc a S f ≤ osc a S b

theorem minimize (a : ι → Coordinate P) (S : Finset ℂ) (V : Submodule ℂ (ι → ℂ))
    (f : ι → ℂ) : ∃ r ∈ V, Optimal a S V (f - r) := by
  let R := V.map (onPairs a S)
  obtain ⟨x,hx,he⟩ := R.closed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0,R.zero_mem⟩ (onPairs a S f)
  obtain ⟨r,hr,rfl⟩ := Submodule.mem_map.mp hx
  refine ⟨r,hr,?_⟩
  intro c b hb
  by_cases h : c = 0
  · simpa only [h,norm_zero,zero_mul] using osc_nonneg a S b
  have hm : f - c⁻¹ • b ∈ V := by
    have hh := V.sub_mem hr (V.smul_mem c⁻¹ hb)
    rw [smul_sub,inv_smul_smul₀ h] at hh
    convert hh using 1
    abel
  have hh : onPairs a S (f-c⁻¹ • b) ∈ R := Submodule.mem_map.mpr ⟨_,hm,rfl⟩
  have hs := (le_of_eq he.symm).trans (Metric.infDist_le_dist_of_mem hh)
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub,sub_sub_cancel] at hs
  change osc a S (f-r) ≤ osc a S (c⁻¹ • b) at hs
  rw [osc_smul,norm_inv] at hs
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr h)).mp hs

theorem Optimal.replace (h : Optimal a S V f) (hb : b-f ∈ V) (hw : osc a S b ≤ osc a S f) :
    Optimal a S V b := by
  intro c d hd
  apply (mul_le_mul_of_nonneg_left hw (norm_nonneg c)).trans
  apply h
  simpa only [smul_sub,sub_add_sub_cancel] using V.add_mem hd (V.smul_mem c hb)

theorem Optimal.scale (h : Optimal a S V f) (c : ℂ) : Optimal a S V (c • f) := by
  intro d b hb
  rw [smul_smul] at hb
  rw [osc_smul,← mul_assoc,← norm_mul]
  exact h _ _ hb

theorem Optimal.le (h : Optimal a S V f) (hb : b - f ∈ V) : osc a S f ≤ osc a S b := by
  simpa using h 1 b (by simpa using hb)

def StableRows (a : ι → Coordinate P) (V : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ f ∈ V, ∃ b ∈ V, Conjugate a f b

theorem minimize_real (S : Finset ℂ) (hv : StableRows a V) (hf : RealRow a f) :
    ∃ r ∈ V, RealRow a r ∧ RealRow a (f-r) ∧ Optimal a S V (f-r) := by
  obtain ⟨r,hr,hop⟩ := minimize a S V f
  obtain ⟨s,hs,hc⟩ := hv _ hr
  have he : f - avg r s = avg (f-r) (f-s) := by
    unfold avg
    ext1 j
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  have hm := V.smul_mem ((2:ℂ)⁻¹) (V.add_mem hr hs)
  have hc' := Conjugate.sub (show Conjugate a f f from hf) hc
  refine ⟨avg r s,hm,hc.real,by rw [he];exact hc'.real,hop.replace ?_ ?_⟩
  · rw [sub_sub_sub_cancel_left]
    exact V.sub_mem hr hm
  rw [he]
  exact hc'.avg_le S

def extendSpace (J : Finset ι) (f : ι → ℂ) := rows J ⊔ Submodule.span ℂ {f}

omit [Fintype ι] in
theorem extend_mem : b ∈ extendSpace J f ↔ ∃ c : ℂ, b - c • f ∈ rows J := by
  rw [extendSpace,Submodule.mem_sup]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨c,by simpa⟩
  rintro ⟨c,hc⟩
  exact ⟨_,hc,_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,sub_add_cancel ..⟩

theorem Reflects.stable (h : Reflects a J) (hf : RealRow a f) :
    StableRows a (extendSpace J f) := by
  intro b hb
  obtain ⟨c,hc⟩ := extend_mem.mp hb
  obtain ⟨d,hd,he⟩ := h _ hc
  refine ⟨d + conj c • f,extend_mem.mpr ⟨conj c,by simpa⟩,?_⟩
  simpa only [sub_add_cancel] using he.add ((show Conjugate a f f from hf).scale c)

theorem Reflects.real_coeff (h : Reflects a J) (hfid : Faithful a S univ)
    (hf : RealRow a f) (hb : RealRow a b) (he : b ∈ extendSpace J f) :
    ∃ c : ℝ, b - (c:ℂ) • f ∈ rows J := by
  obtain ⟨c,hc⟩ := extend_mem.mp he
  obtain ⟨s,hs,ht⟩ := h _ hc
  have hu := (show Conjugate a b b from hb).sub ((show Conjugate a f f from hf).scale c)
  have hv : s - (b - conj c • f) = 0 := by
    apply hfid _ (rows_iff.mpr (by simp))
    apply le_antisymm _ (osc_nonneg ..)
    apply osc_le le_rfl
    intro x _ y _
    change ‖diff _ _ _ _‖ ≤ _
    rw [diff_sub,← ht,← hu,sub_self,norm_zero]
  rw [sub_eq_zero.mp hv] at hs
  refine ⟨c.re,?_⟩
  have hh : b - (c.re:ℂ) • f = avg (b - c • f) (b - conj c • f) := by
    unfold avg
    rw [sub_add_sub_comm,← add_smul,Complex.add_conj]
    ext1 j
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    push_cast
    ring
  rw [hh]
  exact (rows _).smul_mem _ ((rows _).add_mem hc hs)

end Layers
end Erdos89.Scale

end

/-!
# Unit rows and their conjugates in successive quotients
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

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}


structure UnitRow (a : ι → Coordinate P) (S : Finset ℂ) (J : Finset ι)
    (l : ι) (f : ι → ℂ) : Prop where
  off : l ∉ J
  mem : f ∈ rows (insert l J)
  width : osc a S f = 1
  opt : Optimal a S (rows J) f

theorem UnitRow.ne (h : UnitRow a S J l f) : f l ≠ 0 := by
  intro hz
  have hb := h.opt.le (b:=0) (by rw [zero_sub];exact (rows _).neg_mem (rows_reduce h.mem hz))
  rw [h.width,osc,map_zero,norm_zero] at hb
  exact zero_lt_one.not_ge hb

theorem UnitRow.bound (h : UnitRow a S J l f) (hb : b - α • f ∈ rows J) :
    ‖α‖ ≤ osc a S b := by simpa only [h.width,mul_one] using h.opt α b hb

theorem UnitRow.real_exists (hfid : Faithful a S univ) (h : Reflects a J) (hl : l ∉ J)
    (hr : ∀ x y, conj ((a l).val x - (a l).val y) = (a l).val x - (a l).val y) :
    ∃ f, UnitRow a S J l f ∧ RealRow a f := by
  let u : ι → ℂ := Pi.single l (1:ℂ)
  have hu : RealRow a u := by
    change Conjugate a u u
    intro x y
    unfold u
    rw [diff_single,one_mul,hr]
  obtain ⟨r,hm,_,he,hop⟩ := minimize_real (V:=rows J) S h hu
  have ht : u-r ∈ rows (insert l J) := (rows _).sub_mem
    (single_mem (mem_insert_self ..) _) (rows_mono (subset_insert ..) hm)
  have hn : 0 < osc a S (u-r) := by
    apply lt_of_le_of_ne (osc_nonneg ..)
    intro hh
    have hb := congrFun (hfid _ (rows_mono (subset_univ _) ht) hh.symm) l
    simp [u,hm l hl] at hb
  let c := (osc a S (u-r))⁻¹
  refine ⟨(c:ℂ) • (u-r),⟨hl,(rows _).smul_mem _ ht,?_,hop.scale _⟩,RealRow.scale he⟩
  rw [osc_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
  exact inv_mul_cancel₀ hn.ne'

theorem UnitRow.exists' (hfid : Faithful a S univ) (hl : l ∉ J) :
    ∃ f, UnitRow a S J l f := by
  obtain ⟨f,hf,hw,hc⟩ := (hfid.mono (subset_univ _)).pivot hl
  refine ⟨f,hl,hf,hw,?_⟩
  intro c b hb
  have hn : f l ≠ 0 := by
    intro e
    obtain ⟨d,hd,he⟩ := hc (Pi.single l 1) (single_mem (mem_insert_self ..) _)
    have hv := hd l hl
    simp [e] at hv
  have hmem : b ∈ rows (insert l J) := by
    simpa using (rows _).add_mem (rows_mono (subset_insert ..) hb)
      ((rows (insert l J)).smul_mem c hf)
  obtain ⟨d,hd,he⟩ := hc _ hmem
  have h₁ := hb l hl
  have h₂ := hd l hl
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero] at h₁ h₂
  rw [hw,mul_one,mul_right_cancel₀ hn (h₁.symm.trans h₂)]
  exact he

theorem UnitRow.reflect (h : UnitRow a S J l f) (hj : Reflects a J)
    (hk : k ∉ J) (hp : Pair a l k) :
    ∃ b, UnitRow a S J k b ∧ Conjugate a f b := by
  obtain ⟨b,hb,he⟩ := hj.extend hp h.mem
  refine ⟨b,⟨hk,hb,(he.width S).trans h.width,?_⟩,he⟩
  intro c r hr
  obtain ⟨s,hs,hs'⟩ := hj _ hr
  have hc := (hs'.add (he.flip.scale c))
  rw [sub_add_cancel] at hc
  have hh := h.opt (conj c) (s + conj c • f) (by simpa)
  rw [Complex.norm_conj,hc.width S,← he.width S] at hh
  exact hh

theorem UnitRow.phase (h : UnitRow a S J l f) (hc : ‖α‖ = 1) :
    UnitRow a S J l (α • f) :=
  ⟨h.off,(rows _).smul_mem _ h.mem,by rw [osc_smul,hc,one_mul,h.width],h.opt.scale _⟩

theorem UnitRow.expand (h : UnitRow a S J l f) (hb : b ∈ rows (insert l J)) :
    ∃ c : ℂ, b - c • f ∈ rows J ∧ ‖c‖ ≤ osc a S b := by
  have he : b - (b l / f l) • f ∈ rows J := by
    apply rows_reduce ((rows _).sub_mem hb ((rows _).smul_mem _ h.mem))
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ h.ne,sub_self]
  exact ⟨_,he,h.bound he⟩

structure Twins (a : ι → Coordinate P) (S : Finset ℂ) (J : Finset ι)
    (l k : ι) (f b : ι → ℂ) : Prop where
  left : UnitRow a S J l f
  right : UnitRow a S J k b
  refl : Conjugate a f b
  ne : l ≠ k

theorem twins (hfid : Faithful a S univ) (hj : Reflects a J) (hl : l ∉ J)
    (hk : k ∉ J) (hne : l ≠ k) (hp : Pair a l k) : ∃ f b, Twins a S J l k f b := by
  obtain ⟨f,hf⟩ := UnitRow.exists' hfid hl
  obtain ⟨b,hb,hc⟩ := hf.reflect hj hk hp
  exact ⟨f,b,hf,hb,hc,hne⟩

theorem Twins.left_zero (h : Twins a S J l k f b) : f k = 0 :=
  h.left.mem _ (by simp [h.ne.symm,h.right.off])

theorem Twins.right_zero (h : Twins a S J l k f b) : b l = 0 :=
  h.right.mem _ (by simp [h.ne,h.left.off])

theorem Twins.phase (h : Twins a S J l k f b) (hc : ‖α‖ = 1) :
    Twins a S J l k (α • f) (conj α • b) :=
  ⟨h.left.phase hc,h.right.phase (by rw [Complex.norm_conj,hc]),h.refl.scale _,h.ne⟩

end Layers
end Erdos89.Scale

end

/-!
# Real and imaginary axes for a conjugate pair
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

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}


def imag (f b : ι → ℂ) := avg ((-Complex.I) • f) (Complex.I • b)

omit [Fintype ι] in
theorem reconstruct (f b : ι → ℂ) :
    avg f b + Complex.I • imag f b = f := by
  ext1 j
  simp only [imag,avg,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination (b j - f j) / 2 * Complex.I_mul_I

omit [Fintype ι] in
theorem reconstruct' (f b : ι → ℂ) :
    avg f b - Complex.I • imag f b = b := by
  ext1 j
  simp only [imag,avg,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination (f j - b j) / 2 * Complex.I_mul_I

theorem Twins.rotate (h : Twins a S J l k f b) :
    Twins a S J l k ((-Complex.I) • f) (Complex.I • b) := by
  simpa using h.phase (α:=-Complex.I) (by simp)

theorem Twins.avg_size (h : Twins a S J l k f b) : osc a S (avg f b) ≤ 1 :=
  (h.refl.avg_le S).trans_eq h.left.width

theorem Twins.imag_size (h : Twins a S J l k f b) : osc a S (imag f b) ≤ 1 :=
  h.rotate.avg_size

theorem Twins.avg_real (h : Twins a S J l k f b) : RealRow a (avg f b) := h.refl.real

theorem Twins.imag_real (h : Twins a S J l k f b) : RealRow a (imag f b) := h.rotate.avg_real

theorem Twins.avg_mem (h : Twins a S J l k f b) : avg f b ∈ rows (J ∪ {l,k}) := by
  apply (rows _).smul_mem
  exact (rows _).add_mem (rows_mono (by grind) h.left.mem) (rows_mono (by grind) h.right.mem)

theorem Twins.imag_mem (h : Twins a S J l k f b) : imag f b ∈ rows (J ∪ {l,k}) :=
  h.rotate.avg_mem

theorem Twins.expand (h : Twins a S J l k f b) (hr : r ∈ rows (J ∪ {l,k})) :
    ∃ c d : ℂ, r - (c • f + d • b) ∈ rows J := by
  have hj : r ∈ rows (insert l (insert k J)) := rows_mono (by grind) hr
  let c := r l / f l
  have he : r - c • f ∈ rows (insert k J) := by
    apply rows_reduce ((rows _).sub_mem hj ((rows _).smul_mem _ (rows_mono (by grind) h.left.mem)))
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ h.left.ne,sub_self]
  obtain ⟨d,hd,_⟩ := h.right.expand he
  exact ⟨c,d,by rw [← sub_sub];exact hd⟩

omit [Fintype ι] in
theorem change_pair (f b : ι → ℂ) (c d : ℂ) :
    c • f + d • b = (c+d) • avg f b + ((c-d)*Complex.I) • imag f b := by
  conv => lhs; lhs; arg 2; rw [← reconstruct f b]
  conv => lhs; rhs; arg 2; rw [← reconstruct' f b]
  module

theorem Twins.span (h : Twins a S J l k f b) (hr : r ∈ rows (J ∪ {l,k})) :
    ∃ c d : ℂ, r - (c • avg f b + d • imag f b) ∈ rows J := by
  obtain ⟨c,d,he⟩ := h.expand hr
  rw [change_pair] at he
  exact ⟨_,_,he⟩

theorem Twins.indep (h : Twins a S J l k f b) : imag f b ∉ extendSpace J (avg f b) := by
  intro hm
  obtain ⟨c,hc⟩ := extend_mem.mp hm
  have h₁ := hc l h.left.off
  have h₂ := hc k h.right.off
  simp only [imag,avg,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    h.left_zero,h.right_zero,mul_zero,add_zero,zero_add] at h₁ h₂
  have e₁ : -Complex.I = c := by
    apply mul_right_cancel₀ h.left.ne
    linear_combination 2 * h₁
  have e₂ : Complex.I = c := by
    apply mul_right_cancel₀ h.right.ne
    linear_combination 2 * h₂
  have hv := congrArg Complex.im (e₁.trans e₂.symm)
  norm_num at hv

end Layers
end Erdos89.Scale

end

/-!
# Choosing a wide first axis

The unit complex row is the sum of two real axes with coefficients 1 and i.
At least one axis has width at least one half even modulo earlier rows.
The second pivot can be arbitrarily narrow, but the shear is bounded.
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

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}


def Broad (a : ι → Coordinate P) (S : Finset ℂ) (J : Finset ι) (f : ι → ℂ) : Prop :=
  ∀ (c : ℂ) (b : ι → ℂ), b - c • f ∈ rows J → ‖c‖ ≤ 2 * osc a S b

theorem broad_of_opt (h : Optimal a S (rows J) (f-r)) (hr : r ∈ rows J)
    (hw : 1/2 ≤ osc a S (f-r)) : Broad a S J f := by
  intro c b hb
  have hm : b - c • (f-r) ∈ rows J := by
    rw [smul_sub,← sub_add]
    exact (rows _).add_mem hb ((rows _).smul_mem _ hr)
  linarith [h c b hm,mul_le_mul_of_nonneg_left hw (norm_nonneg c)]

theorem Twins.either (h : Twins a S J l k f b) :
    Broad a S J (avg f b) ∨ Broad a S J (imag f b) := by
  obtain ⟨r,hr,hr'⟩ := minimize a S (rows J) (avg f b)
  obtain ⟨s,hs,hs'⟩ := minimize a S (rows J) (imag f b)
  rcases le_or_gt (1/2) (osc a S (avg f b-r)) with he|he
  · exact Or.inl (broad_of_opt hr' hr he)
  refine Or.inr (broad_of_opt hs' hs ?_)
  have ht : avg f b-r + Complex.I • (imag f b-s) - f ∈ rows J := by
    have hh : avg f b-r + Complex.I • (imag f b-s) - f = -(r + Complex.I • s) := by
      rw [smul_sub,sub_add_sub_comm,reconstruct]
      abel
    rw [hh]
    exact (rows _).neg_mem ((rows _).add_mem hr ((rows _).smul_mem _ hs))
  have hh := (h.left.opt.le ht).trans (osc_add ..)
  rw [osc_smul,Complex.norm_I,one_mul,h.left.width] at hh
  linarith

theorem Twins.broad (h : Twins a S J l k f b) :
    ∃ u v, Twins a S J l k u v ∧ Broad a S J (avg u v) := by
  rcases h.either with hu|hv
  · exact ⟨f,b,h,hu⟩
  exact ⟨_,_,h.rotate,hv⟩

/-- x is the first axis, u the second. The old contribution to the
second coordinate is recorded only by membership in the submodule. -/
structure Adapted (a : ι → Coordinate P) (S : Finset ℂ) (J : Finset ι)
    (x y u : ι → ℂ) (t d : ℝ) : Prop where
  broad : Broad a S J x
  size : osc a S x ≤ 1
  shear : |t| ≤ 4
  pos : 0 < d
  le : d ≤ 1
  width : osc a S u = 1
  real : RealRow a u
  vert : Optimal a S (extendSpace J x) u
  rel : y - ((t:ℂ) • x + (d:ℂ) • u) ∈ rows J

theorem adapt (hfid : Faithful a S univ) (hj : Reflects a J)
    (hx : RealRow a f) (hy : RealRow a b)
    (h₁ : osc a S f ≤ 1) (h₂ : osc a S b ≤ 1)
    (hw : Broad a S J f) (hne : b ∉ extendSpace J f) :
    ∃ u t d, Adapted a S J f b u t d := by
  obtain ⟨r,hr,hr',hb,ho⟩ := minimize_real S (hj.stable hx) hy
  obtain ⟨t,ht⟩ := hj.real_coeff hfid hx hr' hr
  let d := osc a S (b-r)
  have hp : 0 < d := by
    apply lt_of_le_of_ne (osc_nonneg ..)
    intro he
    have hh := hfid _ (rows_iff.mpr (by simp)) he.symm
    exact hne ((sub_eq_zero.mp hh).symm ▸ hr)
  have hd : d ≤ 1 := (ho.le (b:=b) (by simpa)).trans h₂
  have ht' := hw _ _ ht
  rw [Complex.norm_real,Real.norm_eq_abs] at ht'
  have hrb := osc_sub a S b (b-r)
  rw [sub_sub_cancel] at hrb
  let u := ((d⁻¹:ℝ):ℂ) • (b-r)
  refine ⟨u,t,d,hw,h₁,by unfold d at hd;linarith,hp,hd,?_,
    RealRow.scale hb,ho.scale _,?_⟩
  · unfold u
    rw [osc_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    exact inv_mul_cancel₀ hp.ne'
  unfold u
  rw [Complex.ofReal_inv,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne'),
    add_comm,← sub_sub,sub_sub_cancel]
  exact ht

end Layers
end Erdos89.Scale

end

/-!
# Bounded coordinates and action formulas for a pair of axes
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

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

variable {x y z' : ι → ℂ} {τ δ H : ℝ}


theorem Adapted.point (h : Adapted a S J x y z' τ δ) {j : ι} (hj : j ∉ J) :
    y j = τ * x j + δ * z' j := sub_eq_zero.mp (h.rel j hj)

theorem Adapted.mem (h : Adapted a S J x y z' τ δ) (hj : J ⊆ I)
    (hx : x ∈ rows I) (hy : y ∈ rows I) : z' ∈ rows I := by
  intro j he
  have hh := h.point (fun hh => he (hj hh))
  rw [hy _ he,hx _ he,mul_zero,zero_add] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (Complex.ofReal_ne_zero.mpr h.pos.ne')

theorem Adapted.coeff (h : Adapted a S J x y z' τ δ)
    (hb : b - (α • x + μ • z') ∈ rows J) :
    ‖α‖ ≤ 4 * osc a S b ∧ ‖μ‖ ≤ osc a S b := by
  have he : b - μ • z' - α • x ∈ rows J := by rw [sub_sub,add_comm];exact hb
  have hm := h.vert μ b (extend_mem.mpr ⟨α,he⟩)
  rw [h.width,mul_one] at hm
  refine ⟨(h.broad _ _ he).trans ?_,hm⟩
  have hh := osc_sub a S b (μ • z')
  rw [osc_smul,h.width,mul_one] at hh
  linarith

theorem Adapted.expand (h : Adapted a S J x y z' τ δ)
    (hb : b - (α • x + μ • y) ∈ rows J) :
    ∃ c d : ℂ, b - (c • x + d • z') ∈ rows J ∧
      ‖c‖ ≤ 4 * osc a S b ∧ ‖d‖ ≤ osc a S b := by
  have he : b - ((α + μ*τ) • x + (μ*δ) • z') ∈ rows J := by
    intro j hj
    have ht := sub_eq_zero.mp (hb j hj)
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ht,h.point hj]
    ring
  exact ⟨_,_,he,h.coeff he⟩

def EigenPair (a : ι → Coordinate P) (G : Motion → Prop) (l k : ι) : Prop :=
  ∀ g, G g → (a k).slope g = conj ((a l).slope g)

def PlaneAction (a : ι → Coordinate P) (J : Finset ι) (g : Motion)
    (x y : ι → ℂ) (c : ℂ) : Prop :=
  ∀ j ∉ J, x j * (a j).slope g = c.re * x j - c.im * y j ∧
    y j * (a j).slope g = c.im * x j + c.re * y j

theorem Twins.act (h : Twins a S J l k f b) (hp : EigenPair a G l k) (hg : G g) :
    PlaneAction a J g (avg f b) (imag f b) ((a l).slope g) := by
  intro j hj
  let c := (a l).slope g
  let u := (a j).slope g
  let x := avg f b j
  let y := imag f b j
  have hf : (x+Complex.I*y)*u = (c.re+c.im*Complex.I)*(x+Complex.I*y) := by
    have he : x + Complex.I*y = f j := congrFun (reconstruct f b) j
    rw [he,Complex.re_add_im]
    by_cases e : j = l
    · subst j;exact mul_comm ..
    rw [h.left.mem _ (by simp [hj,e]),zero_mul,mul_zero]
  have hb : (x-Complex.I*y)*u = (c.re-c.im*Complex.I)*(x-Complex.I*y) := by
    have he : x - Complex.I*y = b j := congrFun (reconstruct' f b) j
    have hc : (c.re:ℂ)-c.im*Complex.I = conj c := by
      simpa only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,sub_eq_add_neg] using congrArg (starRingEnd ℂ) (Complex.re_add_im c)
    rw [he,hc,← hp g hg]
    by_cases e : j = k
    · subst j;exact mul_comm ..
    rw [h.right.mem _ (by simp [hj,e]),zero_mul,mul_zero]
  change x*u = c.re*x-c.im*y ∧ y*u = c.im*x+c.re*y
  constructor
  · linear_combination hf/2 + hb/2 + c.im*y*Complex.I_mul_I
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination hf/2 - hb/2

def low (c : ℂ) (τ δ : ℝ) := (1+τ^2)*c.im/δ

omit [Fintype ι] in
theorem PlaneAction.adapt (h : PlaneAction a J g x y α)
    (he : ∀ j ∉ J, y j = τ * x j + δ * z' j) (hp : 0 < δ) :
    ∀ j ∉ J,
      x j * (a j).slope g =
        ((α.re-τ*α.im:ℝ):ℂ)*x j + ((-δ*α.im:ℝ):ℂ)*z' j ∧
      z' j * (a j).slope g =
        (low α τ δ:ℂ)*x j + ((α.re+τ*α.im:ℝ):ℂ)*z' j := by
  intro j hj
  obtain ⟨h₁,h₂⟩ := h j hj
  rw [he j hj] at h₁ h₂
  unfold low
  push_cast
  constructor
  · linear_combination h₁
  have hd : (δ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp
  linear_combination h₂ - (τ:ℂ) * h₁

end Layers
end Erdos89.Scale

end
