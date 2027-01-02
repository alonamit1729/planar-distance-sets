module

public import Erdos89.TerminalGrid

@[expose] public section

/-!
# Tracking all the short words in a real chart
-/

noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical

namespace Erdos89.Scale

open Motion

variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}

theorem Large.distortion_le {N : ℕ} (h : Large N q C) :
    Scale.distortion q ≤ exp (level q 2) := by
  unfold Scale.distortion
  cap_bound
  linarith [h.step (show (1:ℝ)+1 ≤ 2 by norm_num),h.size,h.level_ge (le_refl (1:ℝ))]

theorem Chart.word (c : Chart a I z M e G q T S) (h : Large P.card q C)
    (hg : ∀ g ∈ A, G g) (hf : f ∈ rows I)
    (hl : ∀ x, ‖readRow e f x‖ ≤ exp (level q 190)*‖x‖)
    {j : ℕ} (hb : b ∈ words a A f j) (x : κ → ℝ) :
    ‖readRow e b x‖ ≤ exp (level q 2)^j * exp (level q 190)*‖x‖ := by
  induction j generalizing b x with
  | zero =>
    simp only [words,mem_singleton] at hb
    rw [hb,pow_zero,one_mul]
    exact hl x
  | succ j ih =>
    rcases word_step.mp hb with hb|⟨g,hg',t,ht,rfl⟩
    · apply (ih hb x).trans
      gcongr
      · exact one_le_exp_iff.mpr (level_pos ..).le
      · omega
    rw [c.move (word_support hf ht) (hg _ hg')]
    apply (ih ht (M g x)).trans
    have hm := (c.upper _ (hg _ hg') x).trans
      (mul_le_mul_of_nonneg_right h.distortion_le (norm_nonneg x))
    rw [pow_succ]
    apply (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq
    ring

theorem Chart.accurate (c : Chart a I z M e G q T S) (h : Large P.card q C)
    (hd : Size q ι) (hg : ∀ g ∈ A, G g) (hf : f ∈ rows I)
    (hl : ∀ x, ‖readRow e f x‖ ≤ exp (level q 190)*‖x‖)
    (hb : b ∈ words a A f I.card) :
    Accurate (stamps z T) (along a b) := by
  intro x y u t he
  have hh := cell_error (Axes.realAxes κ)
    (x:=dilate z T x) (y:=dilate z T y) (s:=dilate z T u) (t:=dilate z T t) he
  unfold dilate at hh
  rw [← smul_sub,← smul_sub,← smul_sub,norm_smul,Real.norm_of_nonneg (exp_pos _).le] at hh
  have hv := word_support hf hb
  rw [← c.along hv,← c.along hv,← read_sub]
  have hj : exp (level q 2)^I.card * exp (level q 190)*4 ≤ exp T := by
    have hp := hd.power h I 2
    cap_bound
    linarith [h.level_mono (show (2:ℝ)+1 ≤ 190 by norm_num),h.size,
      h.level_ge (show (1:ℝ) ≤ 190 by norm_num),
      h.step (show (190:ℝ)+1 ≤ 400 by norm_num),c.low]
  apply (c.word h hg hf hl hb _).trans
  apply le_of_mul_le_mul_left _ (exp_pos T)
  rw [mul_one,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans hj

theorem TerminalGrid.occupied_word (d : TerminalGrid P S E G A z q T v)
    (h : Large P.card q C) (hs : S ⊆ P)
    (hw : ∀ b ∈ words a A f I.card, Accurate (stamps z T) (along a b))
    {j : ℕ} (hj : j ≤ I.card) (hb : b ∈ words a A f j) :
    occupied E (along a b) ≤ exp (level q 6)^j * occupied E (along a f) := by
  have hx (j k : ℕ) (hk : j ≤ k) : words a A f j ⊆ words a A f k := by
    induction k, hk using Nat.le_induction with
    | base => exact Subset.rfl
    | succ _ _ ih => exact fun _ hu => word_step.mpr (Or.inl (ih hu))
  induction j generalizing b with
  | zero =>
    simp only [words,mem_singleton] at hb
    rw [hb,pow_zero,one_mul]
  | succ j ih =>
    have he := hw b (hx _ _ hj hb)
    have hj' := Nat.le_of_succ_le hj
    rw [pow_succ',mul_assoc]
    rcases word_step.mp hb with hb|⟨g,hg,u,hu,rfl⟩
    · apply (ih hj' hb).trans
      exact le_mul_of_one_le_left (by unfold occupied;positivity)
        (one_le_exp_iff.mpr (level_pos ..).le)
    have ht : 1 ≤ growth q := one_le_exp_iff.mpr (level_pos ..).le
    apply ((d.covers _ hg).step d.uniform (d.nonempty h) (d.sub.trans hs)
      ht he (d.visible _ hg)).trans
    exact mul_le_mul h.growth_cost (ih hj' hu) (Nat.cast_nonneg _) (exp_pos _).le

theorem TerminalGrid.projected (d : TerminalGrid P S E G A z q T v)
    (h : Regime P q C) (ha : Family P q a S G)
    (hd : Size q ι) (he : Detect a univ q S G)
    (hf : f ∈ rows I) (hw : ∀ b ∈ words a A f I.card, Accurate (stamps z T) (along a b))
    (ho : occupied E (along a f) ≤ exp (level q 156)) :
    osc a S f ≤ exp (level q 163) := by
  have hx (b) (hb : b ∈ words a A f I.card) :
      Cap (occupied E (along a b)) (level q 158) := by
    refine ⟨Nat.cast_nonneg _,(d.occupied_word h.toLarge ha.sub hw le_rfl hb).trans ?_⟩
    have ht : Cap (occupied E (along a f)) (level q 156) := ⟨Nat.cast_nonneg _,ho⟩
    have hp := hd.power h.toLarge I 6
    cap_bound
    linarith [h.level_mono (show (6:ℝ)+1 ≤ 156 by norm_num),
      h.step (show (156:ℝ)+1 ≤ 158 by norm_num),level_pos q 156]
  obtain ⟨B,F,hc,ht⟩ := terminal_tracks h.toLarge hd hf hx
  have ha' := ha.mono d.sub d.good
  have hm := (hd.tracking_cost h.toLarge I).trans (exp_le_exp.mpr
    (h.level_mono (show (10:ℝ) ≤ 160 by norm_num)))
  obtain ⟨U,hu,hU,hf'⟩ := ha'.terminal_propagate h d.supply d.limit hc
    (fun _ hg => hg) (by positivity) hm
  have hb := hU.trans (hd.crop_cost h.toLarge I)
  have hp : P.card ≤ 2*U.card := by
    have ht : 4*exp (-4*q) ≤ 1 := by rw [← exp_zero];cap_bound;linarith [h.size]
    have hh : 3*(P.card:ℝ) ≤ 4*E.card := by exact_mod_cast d.many
    have hu' : (P.card:ℝ) ≤ 2*U.card := by
      linarith [loss_card hu,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
    exact_mod_cast hu'
  have hv := he _ (hu.trans d.sub) (h.probe_half hp) _ (rows_mono (subset_univ _) hf)
  apply hv.trans
  apply (mul_le_mul_of_nonneg_left ((hf' f hf ht).trans (hd.terminal_cost h.toLarge I))
    (show 0 ≤ detection q from (exp_pos _).le)).trans
  unfold detection
  rw [← exp_add,exp_le_exp]
  linarith [h.level_mono (show (14:ℝ) ≤ 162 by norm_num),
    h.step (show (162:ℝ)+1 ≤ 163 by norm_num),level_pos q 162]

end Erdos89.Scale

end

/-!
# Lower bounds on all projected covering numbers of the final labels
-/
noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical

namespace Erdos89.Scale

open Motion

variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}

def corner (κ : Type*) : (κ → ℤ) →+ (κ → ℝ) :=
  AddMonoidHom.mk' (fun x i => (x i:ℝ)) (by simp [funext_iff])

theorem corner_bound (z : ℂ → κ → ℝ) (T : ℝ) (x : ℂ) :
    ‖dilate z T x - corner κ (stamps z T x)‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  change ‖dilate z T x i - (⌊dilate z T x i⌋:ℝ)‖ ≤ 1
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [Int.floor_le (dilate z T x i),Int.lt_floor_add_one (dilate z T x i)]

theorem corner_diff (z : ℂ → κ → ℝ) (T : ℝ) (x y : ℂ) :
    ‖dilate z T x - dilate z T y - corner κ (stamps z T x - stamps z T y)‖ ≤ 2 := by
  rw [map_sub,sub_sub_sub_comm]
  exact (norm_sub_le_of_le (corner_bound z T x) (corner_bound z T y)).trans (by norm_num)

theorem occupied_intervals {α : Type*} {F : Finset α} {p : ℂ → α → Prop}
    (Z : ℂ → ℂ) (hc : ∀ x ∈ E, ∃ i ∈ F, p x i)
    (hp : ∀ i ∈ F, ∀ x ∈ E, p x i → ∀ y ∈ E, p y i → ‖Z x-Z y‖ ≤ 4) :
    occupied E Z ≤ F.card * (121:ℝ) := by
  let X (i : F) := (E.filter fun x => p x i.val).image (squares Z)
  have hs : E.image (squares Z) ⊆ univ.biUnion X := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨i,hi,he⟩ := hc x hx
    exact mem_biUnion.mpr ⟨⟨i,hi⟩,mem_univ _,mem_image_of_mem _ (mem_filter.mpr ⟨hx,he⟩)⟩
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  rw [← Fintype.card_coe F]
  apply union_real X
  intro i
  apply planar_fiber
  intro x hx y hy
  exact hp i i.property x (mem_filter.mp hx).1 (mem_filter.mp hx).2 y (mem_filter.mp hy).1
    (mem_filter.mp hy).2

theorem Chart.near_projection (c : Chart a I z M e G q T S) (h : Large P.card q C)
    (l : (κ → ℝ) →L[ℝ] ℝ) (hl : ‖l‖ = 1) (x y : ℂ) (w : ℝ)
    (hx : |l (corner κ (stamps z T x)) - w| ≤ 2 * exp (T-level q 200))
    (hy : |l (corner κ (stamps z T y)) - w| ≤ 2 * exp (T-level q 200)) :
    exp (level q 190) * |l (z x-z y)| ≤ 4 := by
  have he (x) : |l (dilate z T x)-l (corner κ (stamps z T x))| ≤ 1 := by
    rw [← map_sub,← Real.norm_eq_abs]
    apply (l.le_opNorm _).trans
    rw [hl,one_mul]
    exact corner_bound ..
  have hp : 1 ≤ exp (T-level q 200) := one_le_exp_iff.mpr
    (sub_nonneg.mpr ((h.level_mono (by norm_num)).trans c.low))
  have ht : |l (dilate z T x) - l (dilate z T y)| ≤ 6 * exp (T-level q 200) := by
    have h₁ := he x
    have h₂ := he y
    rw [abs_le] at hx hy h₁ h₂ ⊢
    constructor <;> linarith
  unfold dilate at ht
  rw [← map_sub,← smul_sub,map_smul,smul_eq_mul,abs_mul,abs_of_pos (exp_pos _)] at ht
  apply le_of_mul_le_mul_left _ (exp_pos T)
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans
  have hh : exp (level q 190) * (6 * exp (T-level q 200)) ≤ exp T := by
    cap_bound
    linarith [h.level_ge (show (1:ℝ) ≤ 190 by norm_num),h.size,
      h.step (show (190:ℝ)+1 ≤ 200 by norm_num)]
  exact hh.trans (le_mul_of_one_le_right (exp_pos _).le (by norm_num))

theorem Chart.wide (c : Chart a I z M e G q T S)
    (d : TerminalGrid P S E G A z q T v) (h : Regime P q C)
    (ha : Family P q a S G) (hd : Size q ι) (he : Detect a univ q S G) :
    Digits.Wide (E.image (stamps z T)) (corner κ) (exp (level q 155))
      (2 * exp (T-level q 200)) := by
  intro l hl F hF
  by_contra! hn
  let p := fun x w => |l (corner κ (stamps z T x)) - w| ≤ 2 * exp (T-level q 200)
  have hp (x) (hx : x ∈ E) : ∃ i ∈ F, p x i := hn _ (mem_image_of_mem _ hx)
  obtain ⟨f,hf,ht⟩ := c.complete (exp (level q 190) • l.toLinearMap)
  have hu (x) : ‖readRow e f x‖ = exp (level q 190) * |l x| := by
    rw [ht,Complex.norm_real,LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    rfl
  have hw : ∀ b ∈ words a A f I.card, Accurate (stamps z T) (along a b) := by
    intro b hb
    apply c.accurate h.toLarge hd d.good hf _ hb
    intro x
    rw [hu,← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((l.le_opNorm _).trans_eq (by rw [hl,one_mul])) (exp_pos _).le
  have ho : occupied E (along a f) ≤ exp (level q 156) := by
    apply (occupied_intervals (along a f) hp ?_).trans
    · apply (mul_le_mul_of_nonneg_right hF (by norm_num : (0:ℝ) ≤ 121)).trans
      cap_bound
      linarith [h.level_ge (show (1:ℝ) ≤ 155 by norm_num),h.size,
        h.step (show (155:ℝ)+1 ≤ 156 by norm_num)]
    intro i _ x _ hx y _ hy
    rw [← c.along hf,hu]
    exact c.near_projection h.toLarge l hl x y i hx hy
  obtain ⟨x,hx,y,hy,hh⟩ := c.thick l hl
  have hl' := (le_osc a f hx hy).trans (d.projected h ha hd he hf hw ho)
  rw [← c.along hf,hu] at hl'
  have h₁ := (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans hl'
  rw [← exp_add,exp_le_exp] at h₁
  linarith [h.level_mono (show (163:ℝ) ≤ 170 by norm_num),
    h.step (show (170:ℝ)+1 ≤ 190 by norm_num),level_pos q 170]

end Erdos89.Scale

end

/-!
# The digit bounds and the two matched maps at the terminal resolution
-/
noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical

namespace Erdos89.Scale

open Motion

variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}

open scoped Pointwise

def terminalDoubling (q : ℝ) := ⌈level q 6⌉₊

theorem TerminalGrid.small (d : TerminalGrid P S E G A z q T v)
    (h : Large P.card q C) : Small (E.image (stamps z T)) (terminalDoubling q) := by
  refine ⟨Nat.ceil_pos.mpr (level_pos ..),(d.nonempty h).image _,?_⟩
  apply d.uniform.growth.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_trans _ (exp_le_exp.mpr (Nat.le_ceil (level q 6)))
  unfold growth
  cap_bound
  linarith [h.size,h.level_ge (show (1:ℝ) ≤ 5 by norm_num),
    h.step (show (5:ℝ)+1 ≤ 6 by norm_num)]

theorem diff_bound {V W : Type*} [AddCommGroup V] [DecidableEq V] [NormedAddCommGroup W]
    (φ : V →+ W) {X : Finset V} {B : ℝ} (h : ∀ x ∈ X, ∀ y ∈ X, ‖φ (x-y)‖ ≤ B)
    (n : ℕ) : ∀ x ∈ n • X - n • X, ‖φ x‖ ≤ n*B := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    rw [succ_nsmul] at hx
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_sub.mp hx
    obtain ⟨u,hu,a,ha,rfl⟩ := mem_add.mp hp
    obtain ⟨v,hv,b,hb,rfl⟩ := mem_add.mp hq
    rw [add_sub_add_comm,map_add,Nat.cast_succ,add_mul,one_mul]
    exact norm_add_le_of_le (ih _ (sub_mem_sub hu hv)) (h a ha b hb)

theorem Chart.digit_bound (c : Chart a I z M e G q T S) (h : Large P.card q C)
    (hs : E ⊆ S) :
    let X := E.image (stamps z T)
    ∀ u ∈ 4 • X - 4 • X, ‖corner κ u‖ ≤ exp (3*T) := by
  intro X u hu
  have hb (x) (hx : x ∈ X) (y) (hy : y ∈ X) :
      ‖corner κ (x-y)‖ ≤ exp (2*T) + 2 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨s,ht,rfl⟩ := mem_image.mp hy
    have hh := norm_sub_le_of_le (c.diam h (hs hp) (hs ht)) (corner_diff z T p s)
    simpa using hh
  apply (diff_bound (corner κ) hb 4 _ hu).trans
  push_cast
  cap_bound
  rw [max_def]
  split <;> linarith [c.low,h.level_ge (show (1:ℝ) ≤ 400 by norm_num),h.size]

theorem Chart.matched (c : Chart a I z M e G q T S) (d : TerminalGrid P S E G A z q T v)
    (h : Large P.card q C) (hs : S ⊆ P) (hg : g ∈ A) :
    Digits.Matched (E.image (stamps z T)) (corner κ) (M g) (level q 6) (exp (level q 2)) := by
  have hx := d.good g hg
  have hd := d.visible _ hg
  rw [Visible,← pop_full E] at hd
  have he : matchesOf (domain E g ×ˢ E) g = matchesOf (E ×ˢ E) g := by
    ext t
    simp only [mem_matchesOf,mem_product,domain,mem_filter]
    grind
  have hh : mass P g ≤ factor q * pop (domain E g ×ˢ E) g := by
    unfold pop;rw [he];exact hd
  have hu : domain E g ⊆ E := filter_subset _ _
  refine ⟨(domain E g).image (stamps z T),image_mono _ hu,?_,?_⟩
  · apply (d.covers _ hg _ hu hh).trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold growth
    cap_bound
    linarith [h.step (show (5:ℝ)+1 ≤ 6 by norm_num),level_pos q 5]
  intro u hu' t ht'
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hu'
  obtain ⟨y,hy',rfl⟩ := mem_image.mp ht'
  have ht (x) (h : x ∈ domain E g) : (x,g.act x) ∈ matchesOf (S ×ˢ S) g :=
    mem_matchesOf.mpr ⟨mem_product.mpr ⟨d.sub (hu h),d.sub (mem_domain.mp h).2⟩,rfl⟩
  refine ⟨_,sub_mem_sub (mem_image_of_mem _ (mem_domain.mp hx').2)
    (mem_image_of_mem _ (mem_domain.mp hy').2),?_⟩
  have h₁ := (c.upper _ hx _).trans (mul_le_mul_of_nonneg_left (corner_diff z T x y)
    (distortion_pos q).le)
  have h₂ := corner_diff z T (g.act x) (g.act y)
  have heq : dilate z T (g.act x) - dilate z T (g.act y) =
      M g (dilate z T x - dilate z T y) := (c.acts hs hx).diff _ (ht _ hx') _ (ht _ hy')
  rw [map_sub] at h₁
  rw [heq] at h₂
  have hw := norm_sub_le_of_le h₂ h₁
  rw [sub_sub_sub_cancel_left] at hw
  have hm := exp_le_exp.mpr (h.level_mono (show (3:ℝ)/2 ≤ 2 by norm_num))
  exact hw.trans (by linarith [h.distortion])

theorem TerminalGrid.difference (d : TerminalGrid P S E G A z q T v) (h : Regime P q C)
    (ha : Family P q a S G) (hd : Size q ι) :
    ∃ g ∈ A, ∃ g' ∈ A, ∀ i,
      exp (-level q 94) < ‖(a i).slope g-(a i).slope g'‖ ∧
      ‖(a i).slope g-(a i).slope g'‖ ≤ exp (-level q 90) := by
  have he : 10*level q 1*level q 90 ≤ level q 93 := by
    rw [mul_assoc,← level_add]
    linarith [h.step (show (1:ℝ)+90+1 ≤ 93 by norm_num),level_pos q (1+90)]
  obtain ⟨R,hr,hg,hb⟩ := d.supply.rich h d.limit (d.sub.trans ha.sub) (by have := d.many;omega)
  obtain ⟨x,hx,y,hy,hu⟩ := (ha.mono d.sub d.good).difference h.toLarge hd
    (h.level_mono (by norm_num)) he (h.level_range (by norm_num) (by norm_num)) hr hg hb
  refine ⟨_,hg _ hy,_,hg _ hx,fun i => ?_⟩
  exact ⟨lt_of_le_of_lt (exp_le_exp.mpr (by
    linarith [h.step (show (93:ℝ)+1 ≤ 94 by norm_num),level_pos q 93])) (hu i).1,(hu i).2⟩

end Erdos89.Scale

end

/-!
# Choosing the digit parameters

The exponent of the side threshold dominates both the inverse eigenvalue
cost and the cost of one application of the terminal grid test. The total
cost of the short sides fits below the projected covering numbers.
-/
noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical

namespace Erdos89.Scale

open Motion

variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}

variable {N : ℕ}

def sideCut (q : ℝ) := ⌈exp (level q 100)⌉₊
def repeats (q T : ℝ) := ⌈4*T/level q 89⌉₊

theorem Large.tall (h : Large N q C) {j : ℝ} (hj : 1 ≤ j) : 10^20 ≤ level q j := by
  linarith [h.level_ge hj,h.size]

theorem Large.terminal_k (h : Large N q C) : Cap (terminalDoubling q) (7*q/10000) := by
  exact ((Cap.unit _).ceil (show 0 ≤ 6*q/10000 by linarith [h.size])).mono
    (by linarith [h.size])

theorem Large.terminal_rank (h : Large N q C) :
    Cap (rankBound (terminalDoubling q)) (30*q/10000) := by
  have := h.terminal_k
  unfold rankBound
  push_cast
  cap_bound
  linarith [h.size]

theorem Large.terminal_loss (h : Large N q C) :
    9*(terminalDoubling q:ℝ) + loss (terminalDoubling q) ≤ level q 62 := by
  have := h.terminal_k
  have := h.terminal_rank
  unfold loss level
  cap_bound
  rw [max_def]
  split <;> linarith [h.size]

theorem Large.side_budget (h : Large N q C) :
    exp (9*(terminalDoubling q:ℝ) + loss (terminalDoubling q)) *
    ((2*(sideCut q:ℝ)+1)^rankBound (terminalDoubling q))^2 ≤ exp (level q 155) := by
  have he : 2*(sideCut q:ℝ)+1 ≤ exp (level q 101) := by
    have hh : Cap (sideCut q:ℝ) (level q 100+1) := (Cap.unit _).ceil (level_pos ..).le
    cap_bound
    rw [max_def]
    split <;> linarith [h.tall (show (1:ℝ) ≤ 100 by norm_num),h.step (show (100:ℝ)+1 ≤ 101 by norm_num)]
  have hr : Cap ((2*(sideCut q:ℝ)+1)^rankBound (terminalDoubling q)) (level q 132) := by
    refine ⟨by positivity,(pow_le_pow_left₀ (by positivity) he _).trans ?_⟩
    rw [← Real.exp_nat_mul,exp_le_exp]
    have := h.terminal_rank
    unfold level
    cap_bound
    linarith [h.size]
  cap_bound
  linarith [h.terminal_loss,h.level_mono (show (62:ℝ) ≤ 132 by norm_num),
    h.step (show (132:ℝ)+1 ≤ 155 by norm_num), level_pos q 132]

theorem Size.side_cut (hs : Size q ι) (h : Large N q C) (I : Finset ι) :
    2*(I.card:ℝ) * (1+exp (level q 94))^(2*I.card) ≤ sideCut q := by
  have he : 1+exp (level q 94) ≤ exp (level q 95) := by
    cap_bound
    rw [max_eq_right (level_pos ..).le]
    linarith [h.tall (show (1:ℝ) ≤ 94 by norm_num),h.step (show (94:ℝ)+1 ≤ 95 by norm_num)]
  have hi := hs.sub I
  have hr : Cap ((1+exp (level q 94))^(2*I.card)) (level q 97) := by
    refine ⟨by positivity,(pow_le_pow_left₀ (by positivity) he _).trans ?_⟩
    rw [← Real.exp_nat_mul,exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
    unfold level
    cap_bound
    linarith [h.size]
  apply le_trans _ (Nat.le_ceil _)
  cap_bound
  linarith [h.level_ge (show (1:ℝ) ≤ 97 by norm_num),h.size,
    h.step (show (97:ℝ)+1 ≤ 100 by norm_num)]

theorem Large.rate_half (h : Large N q C) : exp (-level q 89) ≤ 1/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),← exp_zero]
  cap_bound
  linarith [h.tall (show (1:ℝ) ≤ 89 by norm_num)]

theorem Size.final_error (hs : Size q ι) (h : Large N q C) (I : Finset ι)
    (ht : level q 400 ≤ T) :
    exp (-level q 89)^repeats q T *
      ((rankBound (terminalDoubling q):ℝ)*(2*I.card)*exp (3*T)) ≤ exp (level q 2) := by
  have he : 4*T ≤ (repeats q T:ℝ)*level q 89 :=
    (div_le_iff₀ (level_pos _ _)).mp (Nat.le_ceil _)
  have := h.terminal_rank
  have := hs.sub I
  rw [← Real.exp_nat_mul]
  cap_bound
  linarith [h.level_ge (show (1:ℝ) ≤ 400 by norm_num),h.size,level_pos q 2]

theorem Large.resolution (h : Large N q C) (T : ℝ) :
    exp (T-level q 201)*(5*exp (level q 2)) ≤ exp (T-level q 200) := by
  cap_bound
  linarith [h.tall (show (1:ℝ) ≤ 200 by norm_num),
    h.level_mono (show (2:ℝ) ≤ 200 by norm_num),h.step (show (200:ℝ)+1 ≤ 201 by norm_num)]

theorem Large.repeats_bound (h : Large N q C) (ht : level q 400 ≤ T) :
    (repeats q T:ℝ)*level q 89 ≤ 5*T := by
  have hp := (level_pos q 400).trans_le ht
  have hh := Nat.ceil_lt_add_one (show 0 ≤ 4*T/level q 89 from
    div_nonneg (by positivity) (level_pos ..).le)
  have he := mul_lt_mul_of_pos_right hh (level_pos q 89)
  rw [add_mul,div_mul_cancel₀ _ (level_pos q 89).ne'] at he
  unfold repeats
  linarith [h.level_mono (show (89:ℝ) ≤ 400 by norm_num)]

theorem Size.deficit (hs : Size q κ) (h : Large N q C) (ht : level q 400 ≤ T) :
    Fintype.card κ * level q 201 + ((repeats q T:ℝ) *
      (19*terminalDoubling q + 2*level q 6) + terminalDoubling q) ≤ T / level q 60 := by
  have hc : Fintype.card κ * level q 201 * level q 60 ≤ level q 262 := by
    unfold Size at hs
    unfold level
    cap_bound
    linarith [h.size]
  have hu : (19*(terminalDoubling q:ℝ) + 2*level q 6)*level q 60 ≤ level q 68 := by
    have := h.terminal_k
    unfold level
    cap_bound
    rw [max_def]
    split <;> linarith [h.size]
  have hb : (terminalDoubling q:ℝ)*level q 60 ≤ level q 68 := by
    have := h.terminal_k
    unfold level
    cap_bound
    linarith [h.size]
  have hd : 100*level q 68 ≤ level q 89 := by
    linarith [h.step (show (68:ℝ)+1 ≤ 89 by norm_num),level_pos q 68]
  rw [le_div_iff₀ (level_pos _ _),add_mul,add_mul,mul_assoc (repeats q T:ℝ)]
  apply le_trans (add_le_add hc (add_le_add
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) hb))
  have hh := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (repeats q T) : (0:ℝ) ≤ _)
  linarith [h.repeats_bound ht,h.step (show (262:ℝ)+1 ≤ 400 by norm_num),
    h.level_mono (show (68:ℝ) ≤ 262 by norm_num),level_pos q 262]

end Erdos89.Scale

end

/-!
# Near full occupancy at the terminal scale

Given the real chart, this proves the conclusion of the grid growth
argument, including the population bound needed for the entropy step.
It uses the finite digit expansion in place of Fourier inversion.
-/
noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical

namespace Erdos89.Scale

open Motion

variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}

theorem Chart.density (c : Chart a I z M e G q T S) (d : TerminalGrid P S E G A z q T v)
    (h : Regime P q C) (ha : Family P q a S G) (hd : Size q ι)
    (he : Detect a univ q S G) :
    Fintype.card κ * T - T/level q 60 ≤ log (E.image (stamps z T)).card := by
  have : Nonempty I := c.index.to_subtype
  obtain ⟨g,hg,g',hg',hu⟩ := d.difference h ha hd
  have hm := c.spectrum (d.good g hg) (d.good g' hg')
  have hf (i : I) : (a i.val).slope g - (a i.val).slope g' ≠ 0 ∧
      ‖((a i.val).slope g - (a i.val).slope g')⁻¹‖ ≤ exp (level q 94) := by
    have hp := (exp_pos _).trans (hu i).1
    refine ⟨norm_pos_iff.mp hp,?_⟩
    rw [norm_inv,inv_le_iff_one_le_mul₀ hp]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hu i).1.le (exp_pos _).le)
    rw [← Real.exp_add,add_neg_cancel,exp_zero]
  have hx := c.close g (d.good _ hg) g' (d.good _ hg') (fun i _ => (hu i).2)
  have hc := hd.side_cut h.toLarge I
  have hn := hd.final_error h.toLarge I c.low
  rw [← Fintype.card_coe I] at hc hn
  have h₁ := c.matched d h.toLarge ha.sub hg
  have h₂ := c.matched d h.toLarge ha.sub hg'
  have hl := hm.density (exp_pos _).le hf hx (exp_pos _).le h.rate_half hc
    (detects_grid _) (d.small h.toLarge) h₁ h₂ (c.wide d h ha hd he)
    (exp_pos _).le h.side_budget (c.digit_bound h.toLarge d.sub)
    (exp_pos _).le (exp_pos _).le hn (h.resolution T) (exp_pos _)
  linarith only [hl,c.size.deficit h.toLarge c.low]

theorem Chart.population (c : Chart a I z M e G q T S) (d : TerminalGrid P S E G A z q T v)
    (h : Regime P q C) (ha : Family P q a S G) (hd : Size q ι)
    (he : Detect a univ q S G) (t : κ → ℤ) :
    ((E.filter fun x => stamps z T x = t).card:ℝ) ≤
      exp (2*(T/level q 60) - Fintype.card κ * T) * P.card := by
  by_cases ht : t ∈ E.image (stamps z T)
  · have h₁ := c.density d h ha hd he
    have h₂ : 0 < ((E.image (stamps z T)).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨t,ht⟩)
    have h₃ : 16*level q 5 ≤ T/level q 60 := by
      rw [le_div_iff₀ (level_pos ..),mul_assoc,← level_add]
      linarith [h.step (show (5:ℝ)+60+1 ≤ 400 by norm_num),level_pos q (5+60),c.low]
    apply le_of_mul_le_mul_left _ h₂
    apply (d.uniform.flat _ ht).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold growth
    rw [← exp_nat_mul,← exp_log h₂,← exp_add,exp_le_exp]
    push_cast
    linarith
  have hz : E.filter (fun x => stamps z T x = t) = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun x hx => ht (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
  rw [hz,card_empty,Nat.cast_zero]
  positivity

variable {K : Subfield ℂ} {B : Finset (K →+* ℂ)} {a' : B → Coordinate P}
    {J : Finset B} {e' : B → (κ → ℝ) →ₗ[ℝ] ℂ}

theorem Simultaneous.terminal (s : Simultaneous P q B a' S G) (h : Regime P q C)
    (c : Chart a' J z M e' G q T S) :
    ∃ E A, TerminalGrid P S E G A z q T (totalCost P q B.card+2*toll P) ∧
      Fintype.card κ * T - T/level q 60 ≤ log (E.image (stamps z T)).card ∧
      ∀ t : κ → ℤ, ((E.filter fun x => stamps z T x = t).card:ℝ) ≤
        exp (2*(T/level q 60) - Fintype.card κ * T) * P.card := by
  have hv := h.total_cost s.size univ
  rw [card_univ,Fintype.card_coe] at hv
  have hv' : Limit P q (totalCost P q B.card + 2*toll P) := by
    apply le_trans _ hv
    gcongr
    · unfold toll;positivity
    · norm_num
  have ha := s.state.family
  have hn := h.retained ha.sub s.loss
  obtain ⟨E,A,d⟩ := c.grid h ha (by omega) s.state.supply hv'
  exact ⟨E,A,d,c.density d h ha s.size s.state.detect,
    c.population d h ha s.size s.state.detect⟩

end Erdos89.Scale

end
