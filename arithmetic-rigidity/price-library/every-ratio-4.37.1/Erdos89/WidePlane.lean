module

public import Erdos89.TwoAngles

public import Erdos89.ChartDensity

@[expose] public section

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

abbrev Board := Bool → ℝ

def pack : ℂ →ₗ[ℝ] Board where
  toFun x j := if j then x.re else x.im
  map_add' x y := by ext i; cases i <;> simp
  map_smul' r x := by ext i; cases i <;> simp

def unpack : Board →ₗ[ℝ] ℂ where
  toFun x := x true + x false * Complex.I
  map_add' x y := by simp; ring
  map_smul' r x := by simp [Complex.real_smul]; ring

@[simp] theorem unpack_pack (x : ℂ) : unpack (pack x) = x := by
  simp [pack,unpack]

@[simp] theorem pack_unpack (x : Board) : pack (unpack x) = x := by
  ext i; cases i <;> simp [pack,unpack]

theorem pack_le (x : ℂ) : ‖pack x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  cases i
  · exact Complex.abs_im_le_norm x
  · exact Complex.abs_re_le_norm x

theorem unpack_le (x : Board) : ‖unpack x‖ ≤ 2*‖x‖ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [two_mul]
  simpa [unpack] using add_le_add (norm_le_pi_norm x true) (norm_le_pi_norm x false)

theorem via_unpack (x : Board) : ‖x‖ ≤ ‖unpack x‖ := by
  simpa using pack_le (unpack x)

def turn (c : ℂ) : Module.End ℝ Board where
  toFun x := pack (c * unpack x)
  map_add' x y := by rw [map_add,mul_add,map_add]
  map_smul' r x := by rw [map_smul,mul_smul_comm,map_smul]; rfl

@[simp] theorem unpack_turn (c : ℂ) (x : Board) : unpack (turn c x) = c * unpack x :=
  unpack_pack _

theorem turn_le (c : ℂ) (x : Board) : ‖turn c x‖ ≤ 2*‖c‖*‖x‖ := by
  apply (via_unpack _).trans
  rw [unpack_turn,norm_mul]
  linarith only [mul_le_mul_of_nonneg_left (unpack_le x) (norm_nonneg c)]

theorem turn_sub (c d : ℂ) : turn c - turn d = turn (c-d) := by
  apply LinearMap.ext
  intro x
  change pack (c*unpack x) - pack (d*unpack x) = pack ((c-d)*unpack x)
  rw [sub_mul,map_sub]

theorem turn_spectrum (c d : ℂ) :
    Spectrum (turn c - turn d) (fun _ : Unit => unpack) (fun _ => c-d) where
  separates x y h := by simpa using congrArg pack (h ())
  intertwine _ x := by rw [turn_sub,unpack_turn]

def point : Label →+ ℂ := unpack.toAddMonoidHom.comp (corner Bool)

theorem stamp_plane (T : ℝ) (x : ℂ) :
    stamps pack T x = label (exp T)⁻¹ x := by
  ext i
  cases i <;> simp [stamps,dilate,label,Axes.plane,Axes.cell,Axes.realAxes,pack,-Complex.ofReal_exp]

theorem point_error (hv : 0 < v) (x : ℂ) :
    ‖v⁻¹ • x - point (label v x)‖ ≤ 2 := by
  have h := unpack_le (dilate pack (log v⁻¹) x -
    corner Bool (stamps pack (log v⁻¹) x))
  apply le_trans _ (h.trans (show 2 * ‖dilate pack (log v⁻¹) x -
    corner Bool (stamps pack (log v⁻¹) x)‖ ≤ 2 by
      linarith [corner_bound pack (log v⁻¹) x]))
  rw [stamp_plane,dilate,exp_log (by positivity),inv_inv,map_sub,map_smul,unpack_pack]
  exact le_rfl

theorem point_delta (hv : 0 < v) (x y : ℂ) :
    ‖point (label v x - label v y) - v⁻¹ • (x-y)‖ ≤ 4 := by
  rw [norm_sub_rev,map_sub,smul_sub,sub_sub_sub_comm]
  exact (norm_sub_le ..).trans (by linarith [point_error hv x,point_error hv y])

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

def relative (i : Bool) (g h : Motion) := twist i (g.u/h.u)

theorem relative_norm (i : Bool) (hg : ‖g.u‖ = 1) (hh : ‖h.u‖ = 1) :
    ‖relative i g h‖ = 1 := by simp [relative,twist_norm,hg,hh]

theorem relative_gap (i : Bool) (g : Motion) (hh : ‖h.u‖ = 1) :
    ‖1-relative i g h‖ = ‖g.u-h.u‖ := by
  have hh' : h.u ≠ 0 := norm_ne_zero_iff.mp (by rw [hh]; norm_num)
  rw [norm_sub_rev,relative,show (1:ℂ) = twist i 1 by cases i <;> simp [twist],
    ← twist_sub,twist_norm,div_sub_one hh',norm_div,hh,div_one]

theorem linear_error (hv : 0 < v) (hg : ‖g.u‖ = 1) (i : Bool) (x y : ℂ) :
    ‖g.u * twist i (point (label v x - label v y)) -
      point (label v (send i g x) - label v (send i g y))‖ ≤ 8 := by
  have he : v⁻¹ • (send i g x - send i g y) = g.u * twist i (v⁻¹ • (x-y)) := by
    rw [send_sub,← mul_smul_comm]
    cases i <;> simp [twist]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (v⁻¹ • (send i g x - send i g y)) _).trans
  rw [show (8:ℝ) = 4+4 by norm_num]
  apply add_le_add
  · rw [he,← mul_sub,norm_mul,hg,one_mul,← twist_sub,twist_norm]
    exact point_delta hv x y
  · rw [norm_sub_rev]; exact point_delta hv _ _

theorem aligned (hv : 0 < v) (hg : ‖g.u‖ = 1) (hh : ‖h.u‖ = 1) {x' y' : ℂ}
    (he : label v (send i g x) - label v (send i h x') =
      label v (send i g y) - label v (send i h y')) :
    ‖turn (relative i g h) (corner Bool (label v x - label v y)) -
      corner Bool (label v x' - label v y')‖ ≤ 16 := by
  have hh' : h.u ≠ 0 := norm_ne_zero_iff.mp (by rw [hh]; norm_num)
  apply (via_unpack _).trans
  rw [map_sub,unpack_turn]
  let A := point (label v x - label v y)
  let B := point (label v x' - label v y')
  change ‖relative i g h * A - B‖ ≤ 16
  have htw : relative i g h * A = twist i ((g.u/h.u) * twist i A) := by
    cases i <;> simp [relative,twist]
  rw [htw,← twist_twice i B,← twist_sub,twist_norm,div_mul_eq_mul_div,div_sub' hh',
    norm_div,hh,div_one]
  have he' : label v (send i g x) - label v (send i g y) =
      label v (send i h x') - label v (send i h y') := by
    apply sub_eq_zero.mp
    rw [sub_sub_sub_comm,he,sub_self]
  have h₁ := linear_error hv hg i x y
  have h₂ := linear_error hv hh i x' y'
  rw [he'] at h₁
  apply (norm_sub_le_norm_sub_add_norm_sub _ (point (label v (send i h x') -
    label v (send i h y'))) _).trans
  rw [norm_sub_rev (point _)]
  exact le_trans (add_le_add h₁ h₂) (by norm_num)

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

theorem popular_fiber {α β : Type*} [DecidableEq β] {D : Finset α}
    {J : Finset β} {f : α → β} {r d : ℝ} (hf : ∀ a ∈ D, f a ∈ J)
    (hd : 0 < d) (hj : (J.card:ℝ) ≤ d) (hr : 0 ≤ r) (hs : r*d ≤ D.card) :
    ∃ E ⊆ D, r ≤ E.card ∧ ∀ x ∈ E, ∀ y ∈ E, f x = f y := by
  obtain h|⟨j,hj'⟩ := J.eq_empty_or_nonempty
  · have he : D = ∅ := eq_empty_of_forall_notMem fun a ha => by simpa [h] using hf a ha
    refine ⟨D,Subset.rfl,?_,?_⟩
    · rw [he,card_empty,Nat.cast_zero] at hs ⊢
      exact nonpos_of_mul_nonpos_left hs hd
    · simp [he]
  have he : ∑ _ ∈ J, r ≤ ∑ j ∈ J, ((D.filter fun x => f x = j).card:ℝ) := by
    rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,← card_eq_sum_card_fiberwise hf,mul_comm]
    exact le_trans (by gcongr) hs
  obtain ⟨j,hj,h⟩ := exists_le_of_sum_le ⟨j,hj'⟩ he
  exact ⟨_,filter_subset ..,h,fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩

theorem AnglePair.self_hit (H : AnglePair P Z F m u X Y i g h)
    (hv : 0 < (Z^100)⁻¹) (hf : 100 ≤ F) (hm : 0 < m) :
    ∃ B ⊆ X ∩ labels P (Z^100)⁻¹, m/F^250000 ≤ B.card ∧
      ∀ a ∈ B, ∀ b ∈ B, ∃ d ∈ (X ∩ labels P (Z^100)⁻¹) - (X ∩ labels P (Z^100)⁻¹),
        ‖turn (relative i g h) (corner Bool (a-b)) - corner Bool d‖ ≤ 16 := by
  let v := (Z^100)⁻¹
  let U := matched P v i g X Y
  let V := matched P v i h X Y
  choose! f hf' hf₁ hf₂ using fun a (ha : a ∈ U) => (mem_filter.mp ha).2
  choose! k hk' hk₁ hk₂ using fun a (ha : a ∈ V) => (mem_filter.mp ha).2
  let code (p : Label × Label) := label v (send i g (f p.1)) - label v (send i h (k p.2))
  have hf₀ : 0 < F := by linarith
  have ha (p) (hp : p ∈ U ×ˢ V) : code p ∈ Y-Y :=
    sub_mem_sub (hf₂ _ (mem_product.mp hp).1) (hk₂ _ (mem_product.mp hp).2)
  have hs : m/F^240000*(m*F^140000) ≤ ((U ×ˢ V).card:ℝ) := by
    rw [card_product,Nat.cast_mul]
    apply le_trans _ (mul_le_mul H.hit H.hit' (by positivity) (by positivity))
    exact le_of_eq (by field_simp)
  obtain ⟨E,he,hE,hi⟩ := popular_fiber ha (by positivity) H.right.2 (by positivity) hs
  let W := X ∩ labels P v
  have hw (p) (hp : p ∈ E) : p.1 ∈ W ∧ p.2 ∈ W := by
    obtain ⟨hu,hv⟩ := mem_product.mp (he hp)
    exact ⟨mem_inter.mpr ⟨(mem_filter.mp hu).1,mem_image.mpr ⟨_,hf' _ hu,hf₁ _ hu⟩⟩,
      mem_inter.mpr ⟨(mem_filter.mp hv).1,mem_image.mpr ⟨_,hk' _ hv,hk₁ _ hv⟩⟩⟩
  refine ⟨E.image Prod.fst, image_subset_iff.mpr (fun p hp => (hw p hp).1),?_,?_⟩
  · have hb : (E.card:ℝ) ≤ ((E.image Prod.fst).card:ℝ)*49 := by
      apply count_by (f:=Prod.fst) (fun _ h => mem_image_of_mem _ h) le_rfl (by norm_num)
      intro B hB hconst
      have h₁ (p) (hp : p ∈ B) := (mem_product.mp (he (hB hp))).2
      have hd : ((B.image (fun p => label v (k p.2))).card:ℝ) ≤ 49 := by
        have h₀ := cells_few (T:=B) (m:=2) (fun p => k p.2) hv
        apply le_trans (h₀ ?_) (by norm_num)
        intro p hp t ht
        have e := hi p (hB hp) t (hB ht)
        unfold code at e
        rw [hconst _ hp _ ht,sub_right_inj] at e
        have hl := label_diam hv e
        rwa [← dist_eq_norm,send_dist i H.second,dist_eq_norm] at hl
      have hj : Set.InjOn (fun p : Label × Label => label v (k p.2)) B := by
        intro p hp t ht ht'
        dsimp only at ht'
        rw [hk₁ _ (h₁ p hp),hk₁ _ (h₁ t ht)] at ht'
        exact Prod.ext (hconst _ hp _ ht) ht'
      rwa [card_image_iff.mpr hj] at hd
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 49 by norm_num)
    refine le_trans ?_ (hE.trans hb)
    have hF : 49 ≤ F^10000 := by
      apply le_trans _ (pow_le_pow_right₀ (show 1 ≤ F by linarith) (show 1 ≤ 10000 by decide))
      rw [pow_one]; linarith
    apply le_trans (mul_le_mul_of_nonneg_left hF (show 0 ≤ m/F^250000 by positivity))
    exact le_of_eq (by field_simp)
  · intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    refine ⟨p.2-t.2,sub_mem_sub (hw p hp).2 (hw t ht).2,?_⟩
    have hp' := mem_product.mp (he hp)
    have ht' := mem_product.mp (he ht)
    have hz := aligned (i:=i) (x:=f p.1) (y:=f t.1) (x':=k p.2) (y':=k t.2)
      hv H.first H.second (hi p hp t ht)
    rwa [hf₁ _ hp'.1,hf₁ _ ht'.1,hk₁ _ hp'.2,hk₁ _ ht'.2] at hz

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

theorem rect_decomp (x : ℂ) : pack x = x.re • pack 1 + x.im • pack Complex.I := by
  rw [← map_smul,← map_smul,← map_add]
  simp [Complex.real_smul]

theorem extract_axis (f : Board →L[ℝ] ℝ) (hf : ‖f‖ = 1) :
    ∃ l : ℂ → ℝ, (∀ x, |l x| ≤ ‖x‖) ∧
      ∀ x y, ‖x-y‖ ≤ 2*|f (pack x) - f (pack y)| + 3*|l x-l y| := by
  let a := f (pack 1)
  let b := f (pack Complex.I)
  have h (x : ℂ) : f (pack x) = x.re*a + x.im*b := by
    rw [rect_decomp,map_add,map_smul,map_smul]; rfl
  have hb : |b| ≤ 1 := by
    apply (f.le_opNorm _).trans
    rw [hf,one_mul]; exact (pack_le _).trans Complex.norm_I.le
  have ha : |a| ≤ 1 := by
    apply (f.le_opNorm _).trans
    rw [hf,one_mul]; exact (pack_le _).trans (norm_one ..).le
  have hn : 1 ≤ |a| + |b| := by
    rw [← hf]
    apply f.opNorm_le_bound (by positivity)
    intro x
    have he := h (unpack x)
    rw [pack_unpack] at he
    rw [Real.norm_eq_abs,he]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,add_mul,mul_comm |a|,mul_comm |b|]
    have h₁ : |(unpack x).re| ≤ ‖x‖ := by simpa [unpack] using norm_le_pi_norm x true
    have h₂ : |(unpack x).im| ≤ ‖x‖ := by simpa [unpack] using norm_le_pi_norm x false
    gcongr
  by_cases h₁ : 1/2 ≤ |a|
  · refine ⟨Complex.im, Complex.abs_im_le_norm, fun x y => ?_⟩
    rw [← map_sub,← map_sub,← Complex.sub_im,h]
    set z := x-y
    have hh := abs_sub (z.re*a+z.im*b) (z.im*b)
    rw [add_sub_cancel_right,abs_mul,abs_mul] at hh
    nlinarith [Complex.norm_le_abs_re_add_abs_im z,abs_nonneg z.re,abs_nonneg z.im]
  · refine ⟨Complex.re, Complex.abs_re_le_norm, fun x y => ?_⟩
    rw [← map_sub,← map_sub,← Complex.sub_re,h]
    set z := x-y
    have hh := abs_sub (z.re*a+z.im*b) (z.re*a)
    rw [add_sub_cancel_left,abs_mul,abs_mul] at hh
    have h₂ : 1/2 ≤ |b| := by linarith
    nlinarith [Complex.norm_le_abs_re_add_abs_im z,abs_nonneg z.re,abs_nonneg z.im]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

theorem strip_count (hu : 0 < u) (hu' : u ≤ 1) (hp : ∀ x ∈ P, ‖x‖ ≤ 1)
    (hd : ∀ x, ((disk P x (20*u)).card:ℝ) ≤ M) (hm : 0 ≤ M)
    {T : Finset ℂ} (hT : T ⊆ P) {l : Board →L[ℝ] ℝ} (hl : ‖l‖ = 1)
    (hsmall : ∀ x ∈ T, ∀ y ∈ T, |l (pack x) - l (pack y)| ≤ 8*u) :
    (T.card:ℝ) ≤ 7/u*M := by
  obtain ⟨f,hf,he⟩ := extract_axis l hl
  let idx (x) := ⌊f x/u⌋
  have hh (x) (hx : x ∈ T) : -1/u-1 ≤ (idx x:ℝ) ∧ (idx x:ℝ) ≤ 1/u := by
    have ht := abs_le.mp ((hf x).trans (hp _ (hT hx)))
    have h₁ := div_le_div_of_nonneg_right ht.1 hu.le
    have h₂ := div_le_div_of_nonneg_right ht.2 hu.le
    unfold idx
    constructor <;> linarith [Int.floor_le (f x/u),Int.lt_floor_add_one (f x/u)]
  have hn : 1 ≤ 1/u := (one_le_div hu).mpr hu'
  have ht : ((T.image idx).card:ℝ) ≤ 7/u := by
    apply le_trans (b:=2*(2/u+1)+1)
    · apply index_card (by positivity)
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      rw [Int.cast_sub,abs_le]
      have hh' : 2/u = 1/u+1/u := by ring
      have hx' := hh x hx
      have hy' := hh y hy
      rw [neg_div] at hx' hy'
      rw [hh']
      constructor <;> linarith [hx'.1,hx'.2,hy'.1,hy'.2]
    field_simp; linarith
  apply occupancy ht hm
  intro x hx
  apply le_trans _ (hd x)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  obtain ⟨hy,hi⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨hT hy,(he y x).trans ?_⟩
  have hgap : |f y - f x| ≤ u := by
    have h₁ := Int.floor_le (f y/u)
    have h₂ := Int.lt_floor_add_one (f y/u)
    unfold idx at hi
    rw [hi] at h₁ h₂
    rw [abs_le]
    have h₃ := Int.floor_le (f x/u)
    have h₄ := Int.lt_floor_add_one (f x/u)
    constructor <;> linarith [(le_div_iff₀ hu).mp h₁,(div_lt_iff₀ hu).mp h₂,
      (le_div_iff₀ hu).mp h₃,(div_lt_iff₀ hu).mp h₄]
  linarith [hsmall y hy x hx]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

theorem strip_gap {f : Board →L[ℝ] ℝ} (hf : ‖f‖ = 1)
    (he : exp (-T) ≤ u)
    (ha : label (exp T)⁻¹ x = a') (hb : label (exp T)⁻¹ y = b')
    (hd : |f (corner Bool a') - f (corner Bool b')| ≤ 4 * exp T * u) :
    |f (pack x) - f (pack y)| ≤ 8*u := by
  have hx := corner_bound pack T x
  have hy := corner_bound pack T y
  rw [stamp_plane,ha] at hx
  rw [stamp_plane,hb] at hy
  have h₁ := (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have h₂ := (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  rw [hf,one_mul,Real.norm_eq_abs,dilate,map_sub,map_smul,smul_eq_mul] at h₁ h₂
  have h₃ : 1 ≤ exp T * u := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)] at he
    rwa [mul_comm]
  obtain ⟨h₄,h₅⟩ := abs_le.mp h₁
  obtain ⟨h₆,h₇⟩ := abs_le.mp h₂
  obtain ⟨h₈,h₉⟩ := abs_le.mp hd
  apply le_of_mul_le_mul_left _ (exp_pos T)
  rw [← abs_of_pos (exp_pos T),← abs_mul,abs_of_pos (exp_pos T),abs_le]
  constructor <;> linarith

theorem Cluster.strips (ht : Cluster P n Z F m) (he : exp T = Z^100)
    (hu : exp (-T) ≤ u) (hu' : u ≤ 1)
    (hX : X ⊆ labels P (Z^100)⁻¹) {f : Board →L[ℝ] ℝ} (hf : ‖f‖ = 1)
    (hd : ∀ a ∈ X, ∀ b ∈ X, |f (corner Bool a) - f (corner Bool b)| ≤ 4 * exp T * u) :
    (X.card:ℝ) ≤ 2800 * m * F^49 * u^(0.75:ℝ) := by
  let E := P.filter fun x => label (Z^100)⁻¹ x ∈ X
  have hu₀ := (exp_pos _).trans_le hu
  have hv : (Z^100)⁻¹ ≤ u := by rwa [exp_neg,he] at hu
  have h₁ := ht.lift_labels (E:=E) hX (fun x hx hl => mem_filter.mpr ⟨hx,hl⟩)
  have h₂ (x) : ((disk P x (20*u)).card:ℝ) ≤ n*F*(400*u^(1.75:ℝ)) := by
    apply (ht.spread _ _ (by linarith : (Z^100)⁻¹ ≤ 20*u)).trans
    rw [Real.mul_rpow (by norm_num) hu₀.le]
    have hh : (20:ℝ)^(1.75:ℝ) ≤ 400 :=
      (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1.75:ℝ) ≤ 2)).trans
        (by norm_num)
    have := ht.Fpos
    gcongr
  have h₃ : E ⊆ P := filter_subset ..
  have h₄ := ht.Fpos
  have h₅ := strip_count hu₀ hu' ht.unit h₂ (by positivity) h₃ hf
    (fun x hx y hy => strip_gap hf hu (by rw [he]) (by rw [he])
      (hd _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2))
  have hn := ht.npos
  have hm := one_pos.trans_le ht.min
  apply le_of_mul_le_mul_right _ (show 0 < n/(m*F^48) by positivity)
  apply (h₁.trans h₅).trans_eq
  rw [show (1.75:ℝ) = 0.75+1 by norm_num,Real.rpow_add_one hu₀.ne']
  field_simp; norm_num

theorem Cluster.broad (ht : Cluster P n Z F m) (he : exp T = Z^100)
    (hu : exp (-T) ≤ u) (hu' : u ≤ 1) (hX : X ⊆ labels P (Z^100)⁻¹)
    (h : w*(2800*m*F^49*u^(0.75:ℝ)) < X.card) :
    Wide X (corner Bool) w (2*(exp T*u)) := by
  intro f hf B hB
  by_contra! h₀
  choose! k hk hk' using h₀
  have hu₀ := (exp_pos _).trans_le hu
  have hm := one_pos.trans_le ht.min
  have hp := ht.Fpos
  apply h.not_ge
  apply count_by hk hB (by positivity)
  intro A ha hh
  refine ht.strips he hu hu' (ha.trans hX) hf ?_
  intro x hx y hy
  have h₁ := hk' x (ha hx)
  have h₂ := hk' y (ha hy)
  rw [hh _ hx _ hy] at h₁
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

end Erdos89.Spatial

end
