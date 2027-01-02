module

public import Erdos89.ContractingDifference

@[expose] public section

/-!
# Rounding along a contraction

If the identity is a controlled combination of positive powers of D, each
rounding error can be carried into the next m positions. The same digit
interval is used at every position. This argument does not require a
well-conditioned basis of the original progression.
-/
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Digits
open Erdos89.Additive

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Module.End ℝ V} {m N : ℕ} {A B : ℝ} {w s : ℕ → ℝ} {u : V}

structure Relation (D : Module.End ℝ V) (m : ℕ) (w : ℕ → ℝ) (A : ℝ) : Prop where
  pos : 0 < m
  nonneg : 0 ≤ A
  coeff : ∀ j < m, |w j| ≤ A
  identity : ∀ x, x = ∑ j ∈ range m, w j • ((D ^ (j+1)) x)

def Allowed (m N : ℕ) (A : ℝ) (s : ℕ → ℝ) :=
  |s 0| ≤ N ∧ ∀ j : ℕ, 0 < j → |s j| ≤ ((m-j:ℕ):ℝ)*A

def next (w s : ℕ → ℝ) (m j : ℕ) :=
  if j < m then s (j+1) + (s 0 - (⌊s 0⌋:ℝ))*w j else 0

theorem floor_mem {t : ℝ} (ht : |t| ≤ N) : ⌊t⌋ ∈ interval N := by
  rw [interval,mem_Icc]
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  constructor
  · exact Int.le_floor.mpr (by push_cast;exact h₁)
  have hh := Int.floor_le_floor h₂
  simpa using hh

theorem Allowed.bound (hs : Allowed m N A s) (hA : 0 ≤ A) (hN : (m:ℝ)*A ≤ N) (j : ℕ) :
    |s j| ≤ N := by
  by_cases hj : j = 0
  · exact hj.symm ▸ hs.1
  exact (hs.2 j (by omega)).trans
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m j) hA).trans hN)

theorem Allowed.carry (hs : Allowed m N A s) (h : Relation D m w A) (j : ℕ) :
    |next w s m j| ≤ ((m-j:ℕ):ℝ)*A := by
  unfold next
  split_ifs with hj
  · apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hr : |s 0 - (⌊s 0⌋:ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [Int.floor_le (s 0),Int.lt_floor_add_one (s 0)]
    have he : m-j = m-(j+1)+1 := by omega
    rw [he,Nat.cast_add,Nat.cast_one,add_mul]
    exact add_le_add (hs.2 _ (by omega))
      (mul_le_mul hr (h.coeff _ hj) (abs_nonneg _) zero_le_one)
  rw [abs_zero]
  exact mul_nonneg (Nat.cast_nonneg _) h.nonneg

theorem Allowed.step (hs : Allowed m N A s) (h : Relation D m w A) (hN : (m:ℝ)*A ≤ N) :
    Allowed m N A (next w s m) :=
  ⟨(hs.carry h 0).trans (by simpa using hN),fun j _ => hs.carry h j⟩

def value (D : Module.End ℝ V) (u : V) (m : ℕ) (s : ℕ → ℝ) :=
  ∑ j ∈ range m, s j • ((D ^ j) u)

theorem Allowed.zero_end (hs : Allowed m N A s) (hm : 0 < m) : s m = 0 := by
  have he := hs.2 m hm
  simpa using he

theorem Allowed.shift (hs : Allowed m N A s) (hm : 0 < m) (D : Module.End ℝ V) (u : V) :
    (∑ j ∈ range m, s (j+1) • ((D ^ (j+1)) u)) + s 0 • u = value D u m s := by
  have he := sum_range_succ' (fun j => s j • ((D ^ j) u)) m
  rw [sum_range_succ] at he
  simpa only [value,hs.zero_end hm,zero_smul,add_zero,pow_zero,Module.End.one_apply]
    using he.symm

theorem Allowed.decompose (hs : Allowed m N A s) (h : Relation D m w A) (u : V) :
    value D u m s = ⌊s 0⌋ • u + D (value D u m (next w s m)) := by
  have hh :
      D (value D u m (next w s m)) =
        (∑ j ∈ range m, s (j+1) • ((D ^ (j+1)) u)) + (s 0 - (⌊s 0⌋:ℝ)) • u := by
    unfold value
    rw [map_sum]
    conv_rhs =>
      rhs
      rw [h.identity u,smul_sum]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [map_smul, next, if_pos (mem_range.mp hj),add_smul,mul_smul,
      pow_succ',Module.End.mul_apply]
  rw [hh,← hs.shift h.pos D u,sub_smul,Int.cast_smul_eq_zsmul]
  abel

theorem pow_le {r : ℝ} (h : ∀ x, ‖D x‖ ≤ r * ‖x‖) (hr : 0 ≤ r)
    (j : ℕ) (u : V) : ‖(D^j) u‖ ≤ r^j * ‖u‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,pow_succ',mul_assoc]
    exact (h _).trans (mul_le_mul_of_nonneg_left ih hr)

theorem Allowed.size (hs : Allowed m N A s) (hA : 0 ≤ A) (hN : (m:ℝ)*A ≤ N)
    (hd : ∀ x, ‖D x‖ ≤ ‖x‖) (hu : (N:ℝ)*‖u‖ ≤ B) :
    ‖value D u m s‖ ≤ m*B := by
  unfold value
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul]
  have he (j : ℕ) : ‖(D^j) u‖ ≤ ‖u‖ := by
    simpa using pow_le (D:=D) (r:=1) (by simpa) zero_le_one j u
  apply le_trans (sum_le_card_nsmul _ _ B ?_)
  · rw [card_range]
  intro j _
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul (hs.bound hA hN j) (he j) (norm_nonneg _) (Nat.cast_nonneg _)).trans hu

def segment (u : V) (N : ℕ) : Set V := {x | ∃ t : ℝ, |t| ≤ N ∧ t • u = x}

def lineBody (D : Module.End ℝ V) (u : V) (m N : ℕ) (A : ℝ) : Set V :=
  {x | ∃ s : ℕ → ℝ, Allowed m N A s ∧ value D u m s = x}

theorem Relation.segment_subset (h : Relation D m w A) :
    segment u N ⊆ lineBody D u m N A := by
  rintro _ ⟨t,ht,rfl⟩
  let s : ℕ → ℝ := fun j => if j = 0 then t else 0
  have hs : Allowed m N A s := by
    refine ⟨by simpa [s] using ht,fun j hj => ?_⟩
    simp only [s,if_neg (ne_of_gt hj),abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) h.nonneg
  refine ⟨s,hs,?_⟩
  unfold value
  rw [sum_eq_single_of_mem 0 (mem_range.mpr h.pos)]
  · simp [s]
  intro j _ hj
  simp [s,hj]

theorem Relation.line_step (h : Relation D m w A) (hN : (m:ℝ)*A ≤ N)
    {x : V} (hx : x ∈ lineBody D u m N A) :
    ∃ i ∈ interval N, ∃ y ∈ lineBody D u m N A, x = i • u + D y := by
  obtain ⟨s,hs,rfl⟩ := hx
  exact ⟨_,floor_mem hs.1,_,⟨_,hs.step h hN,rfl⟩,hs.decompose h u⟩

end Erdos89.Digits

end

/-!
# From a proper progression to a convex body with a digit expansion

Short generators are paid for once in a covering of the progression.
Every other generator contributes its entire real segment to the body.
All steps use digits belonging to the original progression.
-/

noncomputable section
open Finset Erdos89.Additive
open scoped Classical Pointwise

namespace Erdos89.Digits

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup G] [DecidableEq G]
    {D : Module.End ℝ V} {m N k : ℕ} {A B : ℝ} {w : ℕ → ℝ} {u : V}
    {U F : Finset G} {K T : Set V} {φ : G →+ V}

theorem segment_eq (u : V) (N : ℕ) :
    segment u N = (LinearMap.toSpanSingleton ℝ V u) '' Set.Icc (-(N:ℝ)) N := by
  ext x
  simp [segment, Set.mem_image,abs_le]

theorem segment_convex : Convex ℝ (segment u N) := by
  rw [segment_eq]
  exact (convex_Icc _ _).linear_image _

theorem segment_compact : IsCompact (segment u N) := by
  rw [segment_eq]
  exact isCompact_Icc.image (show Continuous (fun t : ℝ => t • u) by fun_prop)

theorem segment_neg {x : V} (hx : x ∈ segment u N) : -x ∈ segment u N := by
  obtain ⟨t,ht,rfl⟩ := hx
  exact ⟨-t,by simpa using ht,neg_smul _ _⟩

theorem segment_zero : (0:V) ∈ segment u N := ⟨0,by simp,zero_smul ..⟩

/-- K is the part available for the lower volume estimate.
T also accommodates carries. F lists the short directions. -/
structure Body (D : Module.End ℝ V) (φ : G →+ V) (U F : Finset G)
    (K T : Set V) (b : ℝ) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  zero : 0 ∈ K
  neg : ∀ x ∈ K, -x ∈ K
  sub : K ⊆ T
  bounded : ∀ x ∈ T, ‖x‖ ≤ b
  cover : ∀ z ∈ U, ∃ f ∈ F, φ z - φ f ∈ K
  step : ∀ x ∈ T, ∃ z ∈ U, ∃ y ∈ T, x = φ z + D y

omit [DecidableEq G] in
theorem base (D : Module.End ℝ V) (φ : G →+ V) :
    Body D φ {0} {0} {0} {0} 0 := by
  exact ⟨isCompact_singleton,convex_singleton _,rfl,by simp,Set.Subset.rfl,by simp,by simp,by simp⟩

theorem Body.short (h : Body D φ U F K T B) (v : G) (n : ℕ) :
    Body D φ (extend U v n) (extend F v n) K T B := by
  refine ⟨h.compact,h.convex,h.zero,h.neg,h.sub,h.bounded,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,t,ht,rfl⟩ := mem_extend.mp hz
    obtain ⟨f,hf,he⟩ := h.cover _ ht
    exact ⟨_,mem_extend.mpr ⟨i,hi,f,hf,rfl⟩,by simpa only [map_add,add_sub_add_left_eq_sub] using he⟩
  intro x hx
  obtain ⟨z,hz,y,hy,he⟩ := h.step _ hx
  exact ⟨z,subset_extend _ _ _ hz,y,hy,he⟩

theorem Body.long (h : Body D φ U F K T B) (v : G) (n : ℕ) (hw : Relation D m w A)
    (hn : (m:ℝ)*A ≤ n) (hd : ∀ x, ‖D x‖ ≤ ‖x‖) {b : ℝ} (hb : (n:ℝ)*‖φ v‖ ≤ b) :
    Body D φ (extend U v n) F (segment (φ v) n + K) (lineBody D (φ v) m n A + T)
      (m*b+B) := by
  refine ⟨segment_compact.add h.compact,segment_convex.add h.convex,
    by simpa using Set.add_mem_add (segment_zero (u:=φ v) (N:=n)) h.zero,?_,
    Set.add_subset_add hw.segment_subset h.sub,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,c,hc,rfl⟩ := Set.mem_add.mp hx
    simpa only [neg_add] using Set.add_mem_add (segment_neg ha) (h.neg _ hc)
  · intro x hx
    obtain ⟨a,⟨s,hs,rfl⟩,c,hc,rfl⟩ := Set.mem_add.mp hx
    exact norm_add_le_of_le (hs.size hw.nonneg hn hd hb) (h.bounded _ hc)
  · intro z hz
    obtain ⟨i,hi,t,ht,rfl⟩ := mem_extend.mp hz
    obtain ⟨f,hf,he⟩ := h.cover _ ht
    refine ⟨f,hf,?_⟩
    rw [map_add,map_zsmul,add_sub_assoc]
    exact Set.add_mem_add ⟨(i:ℝ),interval_abs hi,Int.cast_smul_eq_zsmul ..⟩ he
  intro x hx
  obtain ⟨a,ha,c,hc,rfl⟩ := Set.mem_add.mp hx
  obtain ⟨i,hi,l,hl,h₁⟩ := hw.line_step hn ha
  obtain ⟨z,hz,y,hy,h₂⟩ := h.step c hc
  refine ⟨_,mem_extend.mpr ⟨i,hi,z,hz,rfl⟩,_,Set.add_mem_add hl hy,?_⟩
  rw [h₁,h₂,map_add,map_add,map_zsmul]
  abel

omit [DecidableEq G] in
theorem Body.mono (h : Body D φ U F K T B) {b : ℝ} (hb : B ≤ b) :
    Body D φ U F K T b :=
  {h with bounded := fun _ hx => (h.bounded _ hx).trans hb}

/-- The loss depends on the threshold for a long radius, not on the ratio
of the largest and smallest projected widths of the progression. -/
theorem Relation.body (h : Relation D m w A) (hd : ∀ x, ‖D x‖ ≤ ‖x‖)
    (hN : (m:ℝ)*A ≤ N) (hg : Detects G) (hu : Boxed k U) (φ : G →+ V)
    (hb : ∀ z ∈ U, ‖φ z‖ ≤ B) :
    ∃ F K T, F.card ≤ (2*N+1)^k ∧ Body D φ U F K T (k*(m:ℝ)*B) := by
  induction hu with
  | base hz hs =>
    rw [hg.singleton hz hs]
    exact ⟨{0},{0},{0},by simp,by simpa using base D φ⟩
  | @step k U v n hu _ ih =>
    obtain ⟨F,K,T,hf,ht⟩ := ih (fun z hz => hb z (subset_extend _ _ _ hz))
    have h₁ : (n:ℝ)*‖φ v‖ ≤ B := by
      have hn : (n:ℤ) ∈ interval n := by simp [interval]
      have hv := hb _ (mem_extend.mpr ⟨n,hn,0,hu.zero_mem,rfl⟩)
      simpa only [add_zero,map_zsmul,norm_zsmul ℝ,Int.cast_natCast,Real.norm_natCast] using hv
    have h₂ : 0 ≤ B := (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)).trans h₁
    by_cases hn : N ≤ n
    · refine ⟨F,segment (φ v) n + K,lineBody D (φ v) m n A + T,hf.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)),?_⟩
      have ht' := ht.long v n h (hN.trans (Nat.cast_le.mpr hn)) hd h₁
      convert ht' using 1
      push_cast
      ring
    refine ⟨extend F v n,K,T,?_,(ht.short v n).mono ?_⟩
    · have he : (extend F v n).card ≤ (2*n+1)*F.card :=
        card_image_le.trans_eq (by rw [card_product,interval_card])
      rw [pow_succ']
      exact he.trans (Nat.mul_le_mul (by omega) hf)
    push_cast
    gcongr
    linarith

end Erdos89.Digits

end

/-!
# A bounded relation from the spectrum

No spacing between different eigenvalues is required. Form the polynomial
with constant coefficient 1 having the eigenvalues and their conjugates
as roots. Taking real parts of its coefficients preserves these roots.
-/
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Digits
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*}
    {D : Module.End ℝ V} {A B : ℝ} {m : ℕ}

def factor (m : ℕ) (w : ℕ → ℂ) (a : ℂ) (j : ℕ) :=
  (if j ≤ m then w j else 0) - (if j = 0 then 0 else w (j-1) * a)

theorem factor_bound {w : ℕ → ℂ} {a : ℂ} (hw : ∀ j, ‖w j‖ ≤ B) (ha : ‖a‖ ≤ A)
    (j : ℕ) : ‖factor m w a j‖ ≤ B*(1+A) := by
  have h₁ : 0 ≤ B := (norm_nonneg _).trans (hw j)
  have h₂ : 0 ≤ A := (norm_nonneg _).trans ha
  rw [mul_add,mul_one]
  apply norm_sub_le_of_le
  · split_ifs
    · exact hw _
    simpa using h₁
  split_ifs
  · simpa using mul_nonneg h₁ h₂
  rw [norm_mul]
  exact mul_le_mul (hw _) ha (norm_nonneg _) h₁

theorem factor_eval (m : ℕ) (w : ℕ → ℂ) (a z : ℂ) :
    ∑ j ∈ range (m+1+1), factor m w a j * z^j =
      (∑ j ∈ range (m+1), w j * z^j) * (1-a*z) := by
  simp only [factor,sub_mul,sum_sub_distrib,mul_sub,mul_one]
  congr 1
  · rw [sum_range_succ,if_neg (by omega : ¬m+1 ≤ m),zero_mul,add_zero]
    refine sum_congr rfl fun j hj => ?_
    rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [sum_range_succ',if_pos rfl,zero_mul,add_zero,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,pow_succ]
  ring

theorem polynomial (F : Finset ℂ)
    (hf : ∀ z ∈ F, z ≠ 0 ∧ ‖z⁻¹‖ ≤ A) :
    ∃ w : ℕ → ℂ, w 0 = 1 ∧ (∀ j, ‖w j‖ ≤ (1+A)^F.card) ∧
      ∀ z ∈ F, (∑ j ∈ range (F.card+1), w j * z^j) = 0 := by
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,rfl,by simp,by simp⟩
  | @insert z F hz ih =>
    obtain ⟨w,h₀,hw,he⟩ := ih fun z hz => hf z (mem_insert_of_mem hz)
    obtain ⟨hne,hz'⟩ := hf _ (mem_insert_self _ _)
    rw [card_insert_of_notMem hz]
    refine ⟨factor F.card w z⁻¹,by simp [factor,h₀],?_,?_⟩
    · intro j
      rw [pow_succ]
      exact factor_bound hw hz' _
    intro u hu
    rw [factor_eval]
    rcases mem_insert.mp hu with rfl | hu
    · rw [inv_mul_cancel₀ hne,sub_self,mul_zero]
    rw [he u hu,zero_mul]

theorem real_root {w : ℕ → ℂ} {z : ℂ}
    (h : ∑ j ∈ range (m+1), w j * z^j = 0)
    (h' : ∑ j ∈ range (m+1), w j * (conj z)^j = 0) :
    ∑ j ∈ range (m+1), ((w j).re:ℂ) * z^j = 0 := by
  have hh := congrArg (starRingEnd ℂ) h'
  simp only [map_sum,map_mul,map_pow,Complex.conj_conj,map_zero] at hh
  have he := congrArg₂ (· + ·) h hh
  rw [← sum_add_distrib,zero_add] at he
  apply (mul_right_injective₀ (show (2:ℂ) ≠ 0 by norm_num))
  dsimp only
  rw [mul_zero,← he,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_mul,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_assoc]

theorem weights (F : Finset ℂ)
    (hf : ∀ z ∈ F, z ≠ 0 ∧ ‖z⁻¹‖ ≤ A)
    (hc : ∀ z ∈ F, conj z ∈ F) :
    ∃ w : ℕ → ℝ, (∀ j, |w j| ≤ (1+A)^F.card) ∧
      ∀ z ∈ F, (∑ j ∈ range F.card, (w j:ℂ) * z^(j+1)) = 1 := by
  obtain ⟨v,hv,hb,he⟩ := polynomial F hf
  refine ⟨fun j => -(v (j+1)).re,fun j => ?_,fun z hz => ?_⟩
  · rw [abs_neg]
    exact (Complex.abs_re_le_norm _).trans (hb _)
  have hr := real_root (he z hz) (he _ (hc z hz))
  rw [sum_range_succ',hv] at hr
  simp only [Complex.one_re,Complex.ofReal_one,pow_zero,mul_one] at hr
  simp only [Complex.ofReal_neg,neg_mul,sum_neg_distrib]
  exact (neg_eq_iff_add_eq_zero.mpr hr)

structure Spectrum (D : Module.End ℝ V) (f : ι → V →ₗ[ℝ] ℂ) (e : ι → ℂ) : Prop where
  separates : ∀ x y, (∀ i, f i x = f i y) → x = y
  intertwine : ∀ i x, f i (D x) = e i * f i x

variable {f : ι → V →ₗ[ℝ] ℂ} {e : ι → ℂ}

theorem Spectrum.power (h : Spectrum D f e) (i : ι) (j : ℕ) (x : V) :
    f i ((D^j) x) = e i ^ j * f i x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,h.intertwine,ih,pow_succ',mul_assoc]

theorem Spectrum.relation (h : Spectrum D f e) [Fintype ι] [Nonempty ι]
    (ha : 0 ≤ A) (he : ∀ i, (e i) ≠ 0 ∧ ‖(e i)⁻¹‖ ≤ A) :
    ∃ m ≤ 2*Fintype.card ι, ∃ w, Relation D m w ((1+A)^m) := by
  let S := univ.image e
  let F := S ∪ S.image (starRingEnd ℂ)
  have hn : S.Nonempty := univ_nonempty.image e
  have hm : F.card ≤ 2*Fintype.card ι := by
    have h₁ : S.card ≤ Fintype.card ι := card_image_le.trans_eq card_univ
    have h₂ : (S.image (starRingEnd ℂ)).card ≤ S.card := card_image_le
    exact (card_union_le _ _).trans (by omega)
  have hs : ∀ z ∈ S, z ≠ 0 ∧ ‖z⁻¹‖ ≤ A := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact he i
  have ht : ∀ z ∈ F, z ≠ 0 ∧ ‖z⁻¹‖ ≤ A := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact hs z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    simpa [norm_inv] using hs v hv
  have hc : ∀ z ∈ F, conj z ∈ F := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact mem_union_right _ (mem_image_of_mem _ hz)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    rw [Complex.conj_conj]
    exact mem_union_left _ hv
  obtain ⟨w,hw,hr⟩ := weights F ht hc
  refine ⟨F.card,hm,w,card_pos.mpr (hn.mono subset_union_left),by positivity,
    fun j _ => hw j,fun x => ?_⟩
  apply h.separates
  intro i
  have hi := hr (e i) (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  rw [map_sum]
  simp only [map_smul,Complex.real_smul,h.power,← mul_assoc,← sum_mul,hi,one_mul]

end Erdos89.Digits

end

/-!
# Uniform interior from projected covering numbers

Test the convex part of the progression against a separating functional.
The short directions and the coset representatives use only the prescribed
number of intervals.
-/

noncomputable section
open Finset Erdos89.Additive
open scoped Classical Pointwise

namespace Erdos89.Digits

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup G]
    {D : Module.End ℝ V} {m N k : ℕ} {A B r L : ℝ} {w : ℕ → ℝ}
    {X U F H : Finset G} {K T : Set V} {φ : G →+ V}

def Wide (X : Finset G) (φ : G →+ V) (L r : ℝ) :=
  ∀ f : V →L[ℝ] ℝ, ‖f‖ = 1 → ∀ C : Finset ℝ, (C.card:ℝ) ≤ L →
    ∃ x ∈ X, ∀ c ∈ C, r < |f (φ x) - c|

theorem separate {x : V} (hk : IsCompact K) (hc : Convex ℝ K)
    (hz : 0 ∈ K) (hn : ∀ y ∈ K, -y ∈ K) (hx : x ∉ K) :
    ∃ f : V →L[ℝ] ℝ, ‖f‖ = 1 ∧ ∀ y ∈ K, |f y| ≤ ‖x‖ := by
  obtain ⟨g,a,hg,ha⟩ := geometric_hahn_banach_closed_point hc hk.isClosed hx
  have he : g ≠ 0 := by
    intro he
    have := (hg 0 hz).trans ha
    simp [he] at this
  have hp := norm_pos_iff.mpr he
  let f : V →L[ℝ] ℝ := ‖g‖⁻¹ • g
  have hf : ‖f‖ = 1 := by
    unfold f
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  have ht (y) (hy : y ∈ K) : f y ≤ ‖x‖ := by
    have hl : f y ≤ f x :=
      mul_le_mul_of_nonneg_left ((hg _ hy).trans ha).le (inv_nonneg.mpr hp.le)
    apply hl.trans
    simpa only [hf,one_mul] using (le_abs_self (f x)).trans (f.le_opNorm x)
  refine ⟨f,hf,fun y hy => abs_le.mpr ⟨?_,ht _ hy⟩⟩
  simpa using neg_le_neg (ht _ (hn _ hy))

variable [DecidableEq G]

theorem Body.ball (h : Body D φ U F K T B) (hw : Wide X φ L (2*r))
    (hx : X ⊆ H + (U-U)) (hc : (H.card:ℝ) * F.card ^ 2 ≤ L) :
    Metric.closedBall 0 r ⊆ T := by
  intro x hxr
  have hx' : ‖x‖ ≤ r := by simpa using hxr
  apply h.sub
  by_contra he
  obtain ⟨f,hf,hk⟩ := separate h.compact h.convex h.zero h.neg he
  let C := (H + (F-F)).image (fun b => f (φ b))
  have hC : (C.card:ℝ) ≤ L := by
    have ht : C.card ≤ H.card * (F.card * F.card) := card_image_le.trans
      (card_add_le.trans (Nat.mul_le_mul_left _ card_sub_le))
    exact (Nat.cast_le.mpr ht).trans (by push_cast;simpa only [sq] using hc)
  obtain ⟨z,hz,hh⟩ := hw f hf C hC
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (hx hz)
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hb
  obtain ⟨i,hi,he₁⟩ := h.cover u hu
  obtain ⟨j,hj,he₂⟩ := h.cover v hv
  have ht := hh _ (mem_image_of_mem (fun b => f (φ b)) (add_mem_add ha (sub_mem_sub hi hj)))
  have h₁ := (hk _ he₁).trans hx'
  have h₂ := (hk _ he₂).trans hx'
  simp only [map_add,map_sub,add_sub_add_left_eq_sub] at ht h₁ h₂
  rw [show f (φ u) - f (φ v) - (f (φ i) - f (φ j)) =
    (f (φ u)-f (φ i)) - (f (φ v)-f (φ j)) by ring] at ht
  exact ht.not_ge ((abs_sub _ _).trans (by linarith))

/-- A progression whose permitted digits belong to a fixed difference of
sumsets and whose recurrent expansion contains a full ball. -/
theorem Relation.from_small (h : Relation D m w A) (hd : ∀ x, ‖D x‖ ≤ ‖x‖)
    (hN : (m:ℝ)*A ≤ N) (hg : Detects G)
    (hs : Small X k) (hw : Wide X φ L (2*r))
    (hc : Real.exp (9*k + loss k) * ((2*(N:ℝ)+1)^(rankBound k))^2 ≤ L)
    (hb : ∀ z ∈ 4 • X - 4 • X, ‖φ z‖ ≤ B) (hB : 0 ≤ B) :
    ∃ T : Set V, Metric.closedBall 0 r ⊆ T ∧
      (∀ x ∈ T, ‖x‖ ≤ (rankBound k:ℝ)*m*B) ∧
      ∀ x ∈ T, ∃ z ∈ 4 • X - 4 • X, ∃ y ∈ T, x = φ z + D y := by
  obtain ⟨j,hj,U,hu,hU,_,H,_,hh,hx⟩ := hs.cover hg
  obtain ⟨F,K,T,hf,ht⟩ := h.body hd hN hg hU φ (fun z hz => hb z (hu hz))
  have hf' : (F.card:ℝ) ≤ (2*(N:ℝ)+1)^(rankBound k) := by
    exact_mod_cast hf.trans (Nat.pow_le_pow_right (by omega) hj)
  refine ⟨T,ht.ball hw hx (le_trans ?_ hc),fun x hxt => (ht.bounded _ hxt).trans ?_,?_⟩
  · gcongr
  · gcongr
  intro x hxt
  obtain ⟨z,hz,y,hy,he⟩ := ht.step _ hxt
  exact ⟨z,hu hz,y,hy,he⟩

end Erdos89.Digits

end

/-!
# Covering the digit expansions

Use the matched *source* labels for Ruzsa covering. Their differences
are taken within the mesh error of target differences. Thus each step
needs only finite sumset estimates, and the errors contract.
-/

noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical Pointwise

namespace Erdos89.Digits

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup G] [DecidableEq G]
    {D M M' : Module.End ℝ V} {k : ℕ} {r a b B δ : ℝ}
    {X Y : Finset G} {T : Set V} {φ : G →+ V}

def Matched (X : Finset G) (φ : G →+ V) (M : Module.End ℝ V) (a δ : ℝ) :=
  ∃ Y ⊆ X, (X.card:ℝ) ≤ exp a * Y.card ∧
    ∀ u ∈ Y, ∀ v ∈ Y, ∃ d ∈ X-X, ‖M (φ (u-v)) - φ d‖ ≤ δ

theorem Matched.cover (h : Matched X φ M a δ) (hs : Small X k) :
    ∃ F : Finset G, (F.card:ℝ) ≤ exp (3*k+a) ∧
      ∀ x ∈ X-X, ∃ f ∈ F, ∃ d ∈ X-X, ‖M (φ x) - (M (φ f) + φ d)‖ ≤ δ := by
  obtain ⟨Y,hy,hc,ht⟩ := h
  have hn : Y.Nonempty := by
    have h₀ : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs.nonempty)
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero,mul_zero] at hc
    exact h₀.not_ge hc
  have he : ((X-X+Y).card:ℝ) ≤ exp (3*k+a) * Y.card := by
    have hi : X-X+Y ⊆ 2 • X - 1 • X := by
      intro x hx
      obtain ⟨y,hy',z,hz,rfl⟩ := mem_add.mp hx
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hy'
      rw [sub_add_eq_add_sub,two_nsmul,one_nsmul]
      exact sub_mem_sub (add_mem_add hu (hy hz)) hv
    apply (Nat.cast_le.mpr (card_le_card hi)).trans
    apply (hs.growth 2 1).trans
    rw [exp_add,mul_assoc]
    have hh : (↑(2:ℕ) + ↑(1:ℕ) : ℝ) = 3 := by norm_num
    rw [hh]
    exact mul_le_mul_of_nonneg_left hc (exp_pos _).le
  obtain ⟨F,_,hf,hu⟩ := ruzsa_covering_add hn he
  refine ⟨F,hf,fun x hx => ?_⟩
  obtain ⟨f,hf',y,hy',rfl⟩ := mem_add.mp (hu hx)
  obtain ⟨u,h₁,v,h₂,rfl⟩ := mem_sub.mp hy'
  obtain ⟨d,hd,hh⟩ := ht u h₁ v h₂
  exact ⟨f,hf',d,hd,by rw [map_add,map_add,add_sub_add_left_eq_sub];exact hh⟩

theorem sum_cover (hs : Small X k) :
    ∃ F : Finset G, (F.card:ℝ) ≤ exp (13*k) ∧ 6 • X - 6 • X ⊆ F + (X-X) := by
  have he : ((6 • X - 6 • X + X).card:ℝ) ≤ exp (13*k) * X.card := by
    have hh : 6 • X - 6 • X + X = 7 • X - 6 • X := by
      rw [sub_add_eq_add_sub,show (7:ℕ) = 6 + 1 by rfl,succ_nsmul X 6]
    rw [hh]
    convert hs.growth 7 6 using 2
    norm_num
  obtain ⟨F,_,hf,hc⟩ := ruzsa_covering_add hs.nonempty he
  exact ⟨F,hf,hc⟩

theorem sum_mem {z d e : G} (hz : z ∈ 4 • X - 4 • X) (hd : d ∈ X-X) (he : e ∈ X-X) :
    z + (d-e) ∈ 6 • X - 6 • X := by
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_sub.mp hz
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hd
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_sub.mp he
  rw [show (6:ℕ) = 4+2 by rfl,add_nsmul,two_nsmul,
    show p-q+(u-v-(s-t)) = p+(u+t) - (q+(v+s)) by abel]
  exact sub_mem_sub (add_mem_add hp (add_mem_add hu ht)) (add_mem_add hq (add_mem_add hv hs))

def Transition (X : Finset G) (φ : G →+ V) (D : Module.End ℝ V) (b δ : ℝ) :=
  ∃ F : Finset V, (F.card:ℝ) ≤ exp b ∧
    ∀ z ∈ 4 • X - 4 • X, ∀ x ∈ X-X, ∃ f ∈ F, ∃ y ∈ X-X,
      ‖φ z + D (φ x) - (f + φ y)‖ ≤ δ

theorem transition (hs : Small X k) (h₁ : Matched X φ M a δ) (h₂ : Matched X φ M' a δ) :
    Transition X φ (M-M') (19*k+2*a) (2*δ) := by
  obtain ⟨F,hf,hu⟩ := h₁.cover hs
  obtain ⟨H,hh,hv⟩ := h₂.cover hs
  obtain ⟨I,hi,hw⟩ := sum_cover hs
  let p := fun s : (G × G) × G => M (φ s.1.1) - M' (φ s.1.2) + φ s.2
  refine ⟨((F ×ˢ H) ×ˢ I).image p,?_,?_⟩
  · apply (Nat.cast_le.mpr card_image_le).trans
    rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul]
    have h := mul_le_mul (mul_le_mul hf hh (Nat.cast_nonneg _) (exp_pos _).le)
      hi (Nat.cast_nonneg _) (by positivity)
    rw [← exp_add,← exp_add] at h
    exact h.trans_eq (congrArg exp (by ring))
  intro z hz x hx
  obtain ⟨f,hf',d,hd,h₁'⟩ := hu _ hx
  obtain ⟨g,hg',e,he,h₂'⟩ := hv _ hx
  obtain ⟨i,hi',y,hy,hj⟩ := mem_add.mp (hw (sum_mem hz hd he))
  refine ⟨_,mem_image_of_mem p (a:=((f,g),i)) (mem_product.mpr ⟨mem_product.mpr ⟨hf',hg'⟩,hi'⟩),y,hy,?_⟩
  have hj' := congrArg φ hj
  simp only [map_add,map_sub] at hj'
  change ‖φ z + (M (φ x) - M' (φ x)) -
    (M (φ f) - M' (φ g) + φ i + φ y)‖ ≤ _
  rw [show φ z + (M (φ x) - M' (φ x)) - (M (φ f) - M' (φ g) + φ i + φ y) =
      (M (φ x) - (M (φ f) + φ d)) - (M' (φ x) - (M' (φ g) + φ e)) by
    rw [add_assoc (M (φ f) - M' (φ g)),hj']
    abel,two_mul]
  exact norm_sub_le_of_le h₁' h₂'

theorem Transition.iterate (h : Transition X φ D b δ)
    (hn : X.Nonempty) (hd : ∀ x, ‖D x‖ ≤ r*‖x‖) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hδ : 0 ≤ δ) (hb : ∀ x ∈ T, ‖x‖ ≤ B)
    (ht : ∀ x ∈ T, ∃ z ∈ 4 • X - 4 • X, ∃ y ∈ T, x = φ z + D y) (n : ℕ) :
    ∃ E : Finset V, (E.card:ℝ) ≤ exp (n*b) ∧
      ∀ x ∈ T, ∃ f ∈ E, ∃ u ∈ X-X, ‖x - (f + φ u)‖ ≤ 2*δ + r^n*B := by
  obtain ⟨F,hf,hu⟩ := h
  induction n with
  | zero =>
    obtain ⟨z,hz⟩ := hn
    refine ⟨{0},by simp,fun x hx => ⟨0,mem_singleton_self _,_,sub_mem_sub hz hz,?_⟩⟩
    simp only [sub_self,map_zero,add_zero,sub_zero,pow_zero,one_mul]
    linarith [hb x hx]
  | succ n ih =>
    obtain ⟨E,he,hh⟩ := ih
    let p := fun s : V × V => s.1 + D s.2
    refine ⟨(F ×ˢ E).image p,?_,?_⟩
    · apply (Nat.cast_le.mpr card_image_le).trans
      rw [card_product,Nat.cast_mul]
      apply (mul_le_mul hf he (Nat.cast_nonneg _) (exp_pos _).le).trans_eq
      rw [← exp_add,Nat.cast_succ]
      congr 1
      ring
    intro x hx
    obtain ⟨z,hz,y,hy,rfl⟩ := ht _ hx
    obtain ⟨e,he',u,h₁,h₂⟩ := hh _ hy
    obtain ⟨f,hf',v,h₃,h₄⟩ := hu _ hz _ h₁
    refine ⟨_,mem_image_of_mem p (a:=(f,e)) (mem_product.mpr ⟨hf',he'⟩),v,h₃,?_⟩
    change ‖φ z + D y - (f + D e + φ v)‖ ≤ _
    rw [show φ z + D y - (f + D e + φ v) =
      φ z + D (φ u) - (f + φ v) + D (y - (e + φ u)) by rw [map_sub,map_add];abel]
    apply (norm_add_le_of_le h₄ ((hd _).trans (mul_le_mul_of_nonneg_left h₂ hr))).trans
    rw [pow_succ']
    nlinarith only [mul_le_mul_of_nonneg_right hr' hδ]

end Erdos89.Digits

end

/-!
# A lower bound on the number of grid labels

Combine the controlled real recurrence, the expansion of the convex body
and Ruzsa covering. The only use of volume is to count a covering of one
sup-norm ball by smaller balls.
-/

noncomputable section
open Finset Erdos89.Additive Real MeasureTheory Metric
open scoped Classical Pointwise

namespace Erdos89.Digits

variable {G ι κ : Type*} [AddCommGroup G] [DecidableEq G] [Fintype ι]
    {X : Finset G} {φ : G →+ (ι → ℝ)}
    {D M M' : Module.End ℝ (ι → ℝ)} {k n m N : ℕ} {w : ℕ → ℝ}
    {r a t b B A R L δ : ℝ}

theorem volume_bound (C : Finset (ι → ℝ)) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hc : ∀ x ∈ closedBall (0:ι → ℝ) R, ∃ y ∈ C, ‖x-y‖ ≤ δ) :
    R^(Fintype.card ι) ≤ C.card * δ^(Fintype.card ι) := by
  have hs : closedBall (0:ι → ℝ) R ⊆ ⋃ y ∈ C, closedBall y δ := by
    intro x hx
    obtain ⟨y,hy,hh⟩ := hc _ hx
    exact Set.mem_iUnion₂.mpr ⟨y,hy,mem_closedBall.mpr (by rw [dist_eq_norm];exact hh)⟩
  have hh := (measure_mono (μ:=volume) hs).trans
    (measure_biUnion_finset_le C fun y => closedBall y δ)
  simp only [Real.volume_pi_closedBall _ hR,Real.volume_pi_closedBall _ hδ,sum_const,
    nsmul_eq_mul] at hh
  have he : (2*R)^(Fintype.card ι) ≤ (C.card:ℝ)*(2*δ)^(Fintype.card ι) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (C.card:ℝ)*(2*δ)^(Fintype.card ι)),
      ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    exact hh
  rw [mul_pow,mul_pow,mul_left_comm] at he
  exact le_of_mul_le_mul_left he (by positivity)

theorem Relation.volume (h : Relation (M-M') m w A)
    (hd : ∀ x, ‖(M-M') x‖ ≤ r*‖x‖) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hN : (m:ℝ)*A ≤ N) (hg : Detects G) (hs : Small X k)
    (h₁ : Matched X φ M a δ) (h₂ : Matched X φ M' a δ)
    (hw : Wide X φ L (2*R)) (hR : 0 ≤ R)
    (hc : exp (9*k + loss k) * ((2*(N:ℝ)+1)^(rankBound k))^2 ≤ L)
    (hb : ∀ z ∈ 4 • X - 4 • X, ‖φ z‖ ≤ B) (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (hn : r^n * ((rankBound k:ℝ)*m*B) ≤ δ) :
    R^(Fintype.card ι) ≤ exp (n*(19*k+2*a)+k) * X.card * (5*δ)^(Fintype.card ι) := by
  obtain ⟨T,ht,hb',he⟩ := h.from_small (fun x =>
    (hd x).trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))) hN hg hs hw hc hb hB
  obtain ⟨E,hE,hh⟩ := (transition hs h₁ h₂).iterate hs.nonempty hd hr hr'
    (by positivity) hb' he n
  let p := fun u : (ι → ℝ) × G => u.1 + φ u.2
  let C := (E ×ˢ (X-X)).image p
  have hc' : (C.card:ℝ) ≤ exp (n*(19*k+2*a)+k)*X.card := by
    apply (Nat.cast_le.mpr card_image_le).trans
    rw [card_product,Nat.cast_mul,exp_add,mul_assoc]
    exact mul_le_mul hE hs.diff (Nat.cast_nonneg _) (exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_right hc' (by positivity))
  apply volume_bound C hR (by positivity)
  intro x hx
  obtain ⟨f,hf,u,hu,hx'⟩ := hh _ (ht hx)
  exact ⟨_,mem_image_of_mem p (a:=(f,u)) (mem_product.mpr ⟨hf,hu⟩),hx'.trans (by linarith)⟩

theorem Spectrum.density [Fintype κ] [Nonempty κ] {f : κ → (ι → ℝ) →ₗ[ℝ] ℂ}
    {e : κ → ℂ} (h : Spectrum (M-M') f e) (ha : 0 ≤ A)
    (he : ∀ i, e i ≠ 0 ∧ ‖(e i)⁻¹‖ ≤ A)
    (hd : ∀ x, ‖(M-M') x‖ ≤ r*‖x‖) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hN : (2*(Fintype.card κ:ℝ))*(1+A)^(2*Fintype.card κ) ≤ N)
    (hg : Detects G) (hs : Small X k)
    (h₁ : Matched X φ M a δ) (h₂ : Matched X φ M' a δ)
    (hw : Wide X φ L (2*R)) (hR : 0 ≤ R)
    (hc : exp (9*k + loss k) * ((2*(N:ℝ)+1)^(rankBound k))^2 ≤ L)
    (hb : ∀ z ∈ 4 • X - 4 • X, ‖φ z‖ ≤ B) (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (hn : r^n * ((rankBound k:ℝ)*(2*Fintype.card κ)*B) ≤ δ)
    (ht : exp t*(5*δ) ≤ R) (hpos : 0 < δ) :
    Fintype.card ι * t ≤ log X.card + (n*(19*k+2*a)+k) := by
  obtain ⟨m,hm,w,hw'⟩ := h.relation ha he
  have hm' : (m:ℝ) ≤ 2*Fintype.card κ := by exact_mod_cast hm
  have h₃ : (m:ℝ)*(1+A)^m ≤ N := by
    apply le_trans _ hN
    exact mul_le_mul hm' (pow_le_pow_right₀ (by linarith : 1 ≤ 1+A) hm)
      (by positivity) (by positivity)
  have h₄ : r^n * ((rankBound k:ℝ)*m*B) ≤ δ := by
    apply le_trans _ hn
    gcongr
  have hh := hw'.volume hd hr hr' h₃ hg hs h₁ h₂ hw hR hc hb hB hδ h₄
  have hl := (pow_le_pow_left₀ (by positivity) ht (Fintype.card ι)).trans hh
  rw [mul_pow] at hl
  have hx : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs.nonempty)
  rw [add_comm,← exp_le_exp,exp_add,exp_nat_mul,exp_log hx]
  exact le_of_mul_le_mul_right hl (by positivity)

end Erdos89.Digits

end
